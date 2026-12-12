"""Bounded, credential-free compilation of auditor input. No unsandboxed fallback.

Only pinned toolchain/package libraries and a copied Definitions source are visible.
Definitions are compiled afresh in the sandbox, so stale local oleans cannot certify
a changed definition. Candidate modules and the signing-key directory are not mounted.
"""
from __future__ import annotations
import json
import os
import platform
import resource
import shutil
import signal
import subprocess
import tempfile
import time
from pathlib import Path


_CONTENT_HASH_CACHE = {}


def runtime_libraries(root: Path, cfg: dict) -> dict:
    """Bind actual installed library bytes, including compiled dependencies.

    Digests are memoized only in this process with inode/size/mtime/ctime checks.
    Every call enumerates the trees anew: additions, removal and ordinary tampering
    invalidate evidence. This is not a defense against a privileged concurrent writer.
    """
    import hashlib
    packages = Path(root)/'.lake/packages'
    if not packages.is_dir():
        return {}
    version = cfg['lean']['toolchain'].split(':')[-1]
    roots = [(p.parent.parent.parent.parent.name, p) for p in sorted(packages.glob('*/.lake/build/lib/lean'))]
    roots.append(('Lean', Path.home()/'.elan/toolchains'/f'leanprover--lean4---{version}'/'lib/lean'))
    result = {}
    for label, directory in roots:
        digest = hashlib.sha256(); count = size = 0
        if not directory.is_dir():
            result[label] = {'missing': True}
            continue
        for path in sorted(directory.rglob('*')):
            if not path.is_file():
                continue
            st = path.stat()
            identity = (st.st_dev, st.st_ino, st.st_size, st.st_mtime_ns, st.st_ctime_ns)
            key = str(path.resolve())
            cached = _CONTENT_HASH_CACHE.get(key)
            if not cached or cached[0] != identity:
                with path.open('rb') as stream:
                    sha = hashlib.file_digest(stream, 'sha256').hexdigest()
                after = path.stat()
                if identity != (after.st_dev, after.st_ino, after.st_size, after.st_mtime_ns, after.st_ctime_ns):
                    raise OSError('library input changed while hashing: '+str(path))
                _CONTENT_HASH_CACHE[key] = (identity, sha)
            else:
                sha = cached[1]
            digest.update(json.dumps([path.relative_to(directory).as_posix(), sha], separators=(',', ':')).encode())
            count += 1; size += st.st_size
        result[label] = {'sha256': digest.hexdigest(), 'files': count, 'bytes': size}
    return result


def diagnostic_summary(output: str) -> list[str]:
    """Allowlist structured compiler facts; never export source snippets/paths."""
    import re
    unknown = sorted(set(re.findall(r"Unknown identifier [`']([A-Za-z][A-Za-z0-9_.]*)[`']", output)))
    return [f"Unknown identifier `{n}`" for n in unknown if n in {"Tendsto", "atTop", "nhds", "Filter.Tendsto", "Filter.atTop"}] or [
        "Independent specification did not compile; review its syntax, namespaces and types in the supplied environment."]


class IsolatedSpecCompiler:
    def __init__(self, root: Path, cfg: dict):
        self.root, self.cfg = Path(root).resolve(), cfg

    def run(self, source: str) -> dict:
        start = time.monotonic()
        lean = self.cfg['lean']
        version = lean['toolchain'].split(':')[-1]
        toolchain = Path.home()/'.elan/toolchains'/f'leanprover--lean4---{version}'
        exe = toolchain/'bin/lean'
        libs = sorted((self.root/'.lake/packages').glob('*/.lake/build/lib/lean'))
        unavailable = lambda why: dict(result='UNAVAILABLE', elaboration='NOT_RUN', compilation='NOT_RUN', diagnostics=why, sandbox=None)
        if not exe.is_file() or not libs:
            return unavailable('Pinned Lean or prebuilt Mathlib dependency libraries unavailable')
        if platform.system() != 'Darwin' and not shutil.which('bwrap'):
            return unavailable('No supported OS isolation (sandbox-exec on macOS or bwrap on Linux)')
        if platform.system() == 'Darwin' and not Path('/usr/bin/sandbox-exec').exists():
            return unavailable('sandbox-exec unavailable; refusing unsandboxed compilation')
        timeout = min(int(self.cfg.get('statement_audit', {}).get('compile_timeout_seconds', 120)), 600)
        with tempfile.TemporaryDirectory(prefix='hq-ispec-') as temp:
            work = Path(temp).resolve()
            (work/'HamiltonianQuantum').mkdir()
            shutil.copyfile(self.root/'HamiltonianQuantum/Definitions.lean', work/'HamiltonianQuantum/Definitions.lean')
            (work/'Spec.lean').write_text(source)
            env = {'HOME':str(work), 'TMPDIR':str(work), 'PATH':str(toolchain/'bin')+':/usr/bin:/bin',
                   'LEAN_PATH':os.pathsep.join(map(str,[work,*libs]))}
            reads = [toolchain.resolve(), *[p.resolve() for p in libs]]
            if platform.system() == 'Darwin':
                quote = lambda p: json.dumps(str(p))
                policy = '(version 1) (deny default) (allow process*) (allow sysctl-read) (allow mach-lookup) (allow file-read-metadata)\n'
                ancestors = sorted({str(a) for p in [*reads,work] for a in p.parents})
                policy += '(allow file-read* '+' '.join('(literal '+quote(a)+')' for a in ancestors)+')\n'
                policy += '(allow file-read* '+ ' '.join('(subpath '+quote(p)+')' for p in [*reads,Path('/System'),Path('/usr/lib'),Path('/dev')])+')\n'
                policy += '(allow file-read* file-write* (subpath '+quote(work)+'))\n'
                (work/'profile.sb').write_text(policy)
                prefix = ['/usr/bin/sandbox-exec','-f',str(work/'profile.sb')]
                sandbox = 'macOS Seatbelt default-deny; no network, repo or credentials'
            else:
                prefix = ['bwrap','--unshare-all','--die-with-parent','--new-session','--proc','/proc','--dev','/dev']
                for p in [*reads,Path('/usr'),Path('/lib'),Path('/lib64')]:
                    if p.exists(): prefix += ['--ro-bind',str(p),str(p)]
                prefix += ['--bind',str(work),str(work),'--chdir',str(work)]
                sandbox = 'Linux bwrap namespaces; restricted mounts; no network or credentials'

            def limits():
                resource.setrlimit(resource.RLIMIT_CPU,(timeout,timeout+1))
                resource.setrlimit(resource.RLIMIT_FSIZE,(32*1024*1024,32*1024*1024))
                resource.setrlimit(resource.RLIMIT_NOFILE,(256,256))

            logs=[]
            def run(args):
                log = work/f'log-{len(logs)}.txt'
                with log.open('w') as stream:
                    p = subprocess.Popen(prefix+[str(exe),'-M12288','-T1000000',*args],cwd=work,env=env,
                                         stdout=stream,stderr=subprocess.STDOUT,start_new_session=True,preexec_fn=limits)
                    try: rc=p.wait(timeout=max(1,timeout-(time.monotonic()-start)))
                    except subprocess.TimeoutExpired:
                        os.killpg(p.pid,signal.SIGKILL);p.wait();rc=124
                output=log.read_text(errors='replace')[:100000]
                logs.append(output.replace(str(work),'<isolated>'))
                return rc,output
            rc,out=run(['-o','HamiltonianQuantum/Definitions.olean','HamiltonianQuantum/Definitions.lean'])
            if rc:
                return dict(result='UNAVAILABLE',elaboration='NOT_RUN',compilation='NOT_RUN',diagnostics='Trusted definition compilation failed:\n'+logs[-1],sandbox=sandbox,seconds=time.monotonic()-start)
            rc,out=run(['-o','Spec.olean','Spec.lean'])
            ok=rc==0 and (work/'Spec.olean').is_file() and 'sorry' not in out
            import hashlib
            return dict(result='PASSED' if ok else 'FAILED',elaboration='PASSED' if ok else 'FAILED',
                        compilation='PASSED' if ok else 'FAILED',diagnostics=logs[-1],exit_code=rc,
                        sandbox=sandbox,seconds=round(time.monotonic()-start,3),
                        diagnostic_summary=[] if ok else diagnostic_summary(out),
                        olean_sha256=hashlib.sha256((work/'Spec.olean').read_bytes()).hexdigest() if ok else None,
                        note='One Lean invocation elaborates and emits olean; successful compilation is not equivalence or human approval.')
