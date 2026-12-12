"""One bounded verification lifecycle, dependency-aware evidence, no AI invocations.

Cache units are full imported source modules/environments, not incremental kernels.
Conditional proofs remain useful only under their written hypotheses. A certificate
is technical evidence, never a principal-investigator signature.
"""
from __future__ import annotations
import json
import re
from pathlib import Path
from core.problem import load_problem
from core.external_audit import canonical, sha256_file, sha256_text
from core.memory import _now
from core.spec_audit import SpecError, SpecAuditManager, LEAN_NAME_RE

STATES = ('NOT_RUN','PENDING','PASSED','FAILED','UNAVAILABLE','NOT_APPLICABLE','STALE')
BASE = ('scan','build','axiom_audit','kernel_replay')


def requirements(importance: str, kernels=()) -> dict:
    req = {s:True for s in (*BASE,'export','paranoid',*[f'kernel:{k}' for k in kernels])}
    req.update({s:importance != 'ordinary' for s in ('adversarial_review','independent_spec_compiled','spec_equivalence','statement_match','comparator')})
    req['proof_audit'] = importance in ('critical','final')
    req['fresh_clean_final'] = importance == 'final'
    return req


class VerificationEngine:
    def __init__(self, root, cfg, memory, verifier=None):
        self.root,self.cfg,self.memory = Path(root).resolve(),cfg,memory
        self.specs=SpecAuditManager(self.root,cfg,memory,verifier=verifier)
        self.verifier=self.specs.verifier

    def importance(self,lid):
        lemma=self.memory.get_lemma(lid)
        text=' '.join(str(lemma.get(k) or '') for k in ('id','title','statement','obligation_id'))
        names=json.loads(lemma.get('lean_theorems') or '[]')
        pack=load_problem(self.root,self.cfg);final=self.cfg['lean'].get('final_target')
        if (final and (final in names or final in text)) or any(m in text for m in pack.final_markers): return 'final'
        if (lid in pack.critical_lemmas or self.specs.critical(lemma)
                or any(s in text for s in (*pack.critical_markers,*self.cfg['lean'].get('open_targets',[])))): return 'critical'
        return 'significant' if self.specs.significance(lemma) else 'ordinary'

    def review_needed(self,lid):
        return self.importance(lid)!='ordinary'

    def graph(self,focus=None):
        graph={};errors={}
        owners={str(self.specs.candidate_path(l).resolve()):l['id'] for l in self.memory.lemmas() if self.specs.candidate_path(l)}
        for l in self.memory.lemmas():
            rev=self.memory.latest_revision(l['id'])
            refs=(rev['proposal'].get('depends_on',[]) if rev else [])
            sp=self.memory.active_spec(l['id'])
            if sp: refs+=json.loads(sp['content']).get('dependencies',[])
            path=self.specs.candidate_path(l)
            if path:
                try: local_sources=self.sources(path)
                except SpecError as exc:errors[l['id']]=str(exc);local_sources={}
                for rel in local_sources:
                    owner=owners.get(str((self.root/rel).resolve()))
                    if owner and owner!=l['id']:refs.append(owner)
            graph[l['id']]=sorted(set(refs))
        active,done=set(),set()
        def visit(n):
            if n in errors:raise SpecError(errors[n])
            if n in active: raise SpecError('circular mathematical dependency: '+n)
            if n in done:return
            active.add(n)
            for dep in graph.get(n,[]):visit(dep)
            active.remove(n);done.add(n)
        for n in ([focus] if focus else graph):visit(n)
        return graph

    def closure(self,lid):
        graph=self.graph(lid);out=set()
        def visit(n):
            if n in out:return
            out.add(n)
            for dep in graph.get(n,[]):visit(dep)
        visit(lid);return sorted(out)

    def sources(self,path):
        """Conservative full-module transitive import closure; package versions separately bound."""
        out={};active=set()
        def visit(p):
            p=p.resolve()
            if not p.is_relative_to(self.root):raise SpecError('source outside research root')
            rel=p.relative_to(self.root).as_posix()
            if rel in active:raise SpecError('circular Lean module import: '+rel)
            if rel in out:return
            if not p.is_file():raise SpecError('missing local dependency '+rel)
            active.add(rel);out[rel]=sha256_file(p)
            from agents.verifier import strip_comments
            for mod in re.findall(r'^\s*import\s+([\w.]+)',strip_comments(p.read_text()),re.M):
                if any(x in mod.lower() for x in ('grh','hqchallenge','hqfinaltarget')):
                    raise SpecError('forbidden proof dependency: '+mod)
                candidate=self.root/Path(*mod.split('.')).with_suffix('.lean')
                if candidate.is_file():visit(candidate)
                elif not (mod=='Mathlib' or mod.startswith('Mathlib.')):
                    raise SpecError('unresolved dependency: '+mod)
            active.remove(rel)
        visit(path);return out

    def inputs(self,lid):
        lemma=self.memory.get_lemma(lid)
        if not lemma:raise SpecError('unknown lemma '+lid)
        closure=self.closure(lid);sources={};dependencies={};obligations=[]
        for ref in closure:
            l=self.memory.get_lemma(ref)
            if not l:
                ob=self.memory.get_obligation(ref)
                dependencies[ref]=ob or {'unresolved_reference':ref}
                if not ob or ob['status']!='CLOSED':obligations.append(ref)
                continue
            rev=self.memory.latest_revision(ref)
            sp=self.memory.active_spec(ref)
            p=self.specs.candidate_path(l)
            if p:sources.update(self.sources(p))
            assumptions=rev['proposal'].get('assumptions',[]) if rev else []
            unresolved=[a for a in assumptions if a['kind'] in ('unproved_conjecture','target_equivalent_criterion','conditional_hypothesis')]
            if l['classification']=='conditional_result' or unresolved:
                obligations.append({'lemma':ref,'hypotheses':unresolved,'classification':l['classification']})
            dependencies[ref]={'revision':rev['revision'] if rev else None,'spec_sha256':sp['sha256'] if sp else None,
                               'assumptions':assumptions,'theorems':l.get('lean_theorems'),
                               'audits':[{k:a.get(k) for k in ('audit_id','report_sha256','status','spec_sha256')}
                                         for a in self.memory.external_audits(ref)]}
        isp=self.specs.active_ispec(lid)
        audits=[]
        for a in self.memory.external_audits(lid):
            if a['status']=='IMPORTED':
                report=Path(a['workspace'])/a['report_path']
                self.specs.ext._verify_snapshot(a)
                actual=sha256_file(report) if report.is_file() else None
                if actual!=a['report_sha256']:raise SpecError('audit report modified: '+a['audit_id'])
                audits.append({k:a[k] for k in ('audit_id','revision','spec_sha256','report_sha256','overall_verdict')})
        for ref in closure:
            for a in self.memory.external_audits(ref):
                if a['status']=='IMPORTED':
                    p=Path(a['workspace'])/a['report_path']
                    if not p.is_file() or sha256_file(p)!=a['report_sha256']:
                        raise SpecError('transitive audit artifact changed: '+a['audit_id'])
        tools={}
        from agents.verifier import _toolchain_bin
        for name in ('lean','leanchecker'):
            p=_toolchain_bin(self.cfg['lean']['toolchain'].split(':')[-1])/name
            tools[name]=sha256_file(p) if p.is_file() else None
        for key in ('lean4lean','lean4export','con_leche_compare'):
            p=self.root/self.cfg['lean'].get(key,'<missing>');tools[key]=sha256_file(p) if p.is_file() else None
        for name,argv in self.cfg['lean'].get('external_kernels',{}).items():
            exe=argv[0]
            m=re.match(r'\{toolchain_bin:([^}]+)\}/(.+)',exe)
            p=_toolchain_bin(m[1])/m[2] if m else self.root/exe
            tools[name]=sha256_file(p) if p.is_file() else None
        paranoid=_toolchain_bin(self.cfg['lean'].get('checker_toolchain','leanprover/lean4:v4.36.0').split(':')[-1])/'leanchecker-paranoid'
        tools['paranoid']=sha256_file(paranoid) if paranoid.is_file() else None
        from core.proof_audit_policy import ProofAuditPolicy
        proof_audit = ProofAuditPolicy(self.root,self.cfg,self.memory).for_lemma(lid)
        return {'lemma':lid,'importance':self.importance(lid),'sources':sources,'dependencies':dependencies,
                'unresolved_hypotheses':obligations,'candidate_names':json.loads(lemma.get('lean_theorems') or '[]'),
                'environment':self.specs.environment(),'versions':self.specs.dependency_versions(isp,lid),
                'infra':self.specs.infra.current()['infra_version'],'checker_config':self.cfg['lean'],
                'checker_hashes':tools,'library_checkout':self.library_checkout(),'independent_spec':isp['module_sha256'] if isp else None,
                'audits':audits,'reviews':self.memory.reviews(lid),
                'proof_audit_policy':{'version':proof_audit['policy_version'],
                                      'decision_sha256':sha256_text(canonical(proof_audit))}}

    def library_checkout(self):
        import subprocess
        from core.spec_compile import runtime_libraries
        state={'compiled_libraries':runtime_libraries(self.root,self.cfg)}
        for p in sorted((self.root/'.lake/packages').glob('*')):
            if not (p/'.git').exists():continue
            head=subprocess.run(['git','-C',str(p),'rev-parse','HEAD'],capture_output=True,timeout=10)
            diff=subprocess.run(['git','-C',str(p),'diff','--no-ext-diff','--no-textconv','--binary','HEAD'],capture_output=True,timeout=30)
            if head.returncode or diff.returncode:raise SpecError('cannot validate package checkout '+p.name)
            import hashlib
            state[p.name]={'head':head.stdout.decode().strip(),'tracked_diff_sha256':hashlib.sha256(diff.stdout).hexdigest()}
            untracked=subprocess.run(['git','-C',str(p),'ls-files','--others','--exclude-standard','-z','--','*.lean'],capture_output=True,timeout=30)
            if untracked.returncode:raise SpecError('cannot enumerate package source additions '+p.name)
            state[p.name]['additional_sources']={name:sha256_file(p/name) for name in untracked.stdout.decode().split('\0') if name}
        return state

    def current(self,lid):
        row=self.memory._one('SELECT * FROM technical_certificates WHERE lemma_id=? ORDER BY id DESC LIMIT 1',(lid,))
        if not row:return None
        if row['result']=='STALE':return None
        try: current=sha256_text(canonical(self.inputs(lid)))
        except (SpecError,OSError):return None
        if current!=row['input_hash']:return None
        evidence=json.loads(row['evidence'])
        for path,sha in evidence.get('artifacts',{}).items():
            p=self.root/path
            if not p.is_file() or sha256_file(p)!=sha:return None
        return row

    def certificate_diagnostic(self,lid):
        """A pending review is not a missing/failed technical certificate."""
        row=self.memory._one('SELECT * FROM technical_certificates WHERE lemma_id=? ORDER BY id DESC LIMIT 1',(lid,))
        if not row:return 'TECHNICAL_CERTIFICATE_MISSING'
        if not self.current(lid):return 'TECHNICAL_CERTIFICATE_STALE'
        evidence=json.loads(row['evidence'])
        required=evidence.get('requirements',{})
        checks=evidence.get('checks',{})
        review={'adversarial_review','proof_audit'}
        if any(checks.get(k,{}).get('status')!='PASSED' for k,v in required.items() if v and k not in review):
            return 'TECHNICAL_CHECK_FAILED'
        if any(checks.get(k,{}).get('status')!='PASSED' for k,v in required.items() if v and k in review):
            return 'REVIEW_REQUIREMENTS_PENDING'
        return 'TECHNICAL_CHECKS_PASSED' if row['result']=='PASSED' else 'TECHNICAL_CHECK_FAILED'

    def binding_changes(self, row):
        """Current validity diagnostics; the historical certificate is immutable."""
        old=json.loads(row['inputs']);changes=[]
        try:
            now=self.inputs(row['lemma_id'])
        except (SpecError,OSError) as exc:
            return [{'category':'unavailable_inputs','detail':str(exc)}]
        categories={
            'sources':'mathematical_sources', 'candidate_names':'mathematical_statement',
            'environment':'mathematical_environment', 'versions':'mathematical_environment',
            'library_checkout':'mathematical_environment',
            'reviews':'review_metadata', 'audits':'review_metadata',
            'proof_audit_policy':'verification_policy', 'infra':'infrastructure_authorization',
            'checker_config':'verification_configuration', 'checker_hashes':'verification_configuration'}
        for key in sorted(set(old)|set(now)):
            if old.get(key)==now.get(key):continue
            if key=='dependencies':
                before=old.get(key,{}) or {};after=now.get(key,{}) or {}
                mathematical=lambda deps:{k:({f:v for f,v in d.items() if f!='audits'}
                                              if isinstance(d,dict) else d) for k,d in deps.items()}
                category=('mathematical_dependencies' if mathematical(before)!=mathematical(after)
                          else 'review_metadata')
            else:category=categories.get(key,'other_bound_inputs')
            changes.append({'category':category,'field':key})
        if sha256_text(canonical(now))!=row['input_hash'] and not changes:
            changes.append({'category':'input_integrity','detail':'stored input digest mismatch'})
        for path,sha in json.loads(row['evidence']).get('artifacts',{}).items():
            p=self.root/path
            if not p.is_file() or sha256_file(p)!=sha:
                changes.append({'category':'verification_artifact','field':path})
        if row['result']=='STALE':
            changes.append({'category':'historical_invalidation','detail':'requires a new official certificate'})
        return changes

    def refresh(self):
        """Invalidate current bindings only; never rewrite certification history.

        Superseded certificates describe what was checked then. Their mismatch
        with today's inputs must not invalidate a newer, still-current package.
        """
        stale=[]
        for r in self.memory._all('SELECT * FROM technical_certificates WHERE id IN '
                                 '(SELECT MAX(id) FROM technical_certificates GROUP BY lemma_id)'):
            changes=self.binding_changes(r)
            if changes:
                reasons=', '.join(sorted({c['category'] for c in changes}))
                self.memory.invalidate_records('current certificate binding changed: '+reasons,lemma_id=r['lemma_id'])
                stale.append(r['lemma_id'])
        return sorted(set(stale))

    def verify(self,lid,fresh=False):
        # No technical renewal under changed, unauthorised infrastructure.
        self.specs.infra.require()
        inputs=self.inputs(lid);importance=inputs['importance']
        cached=self.current(lid)
        if cached and cached['result']=='PASSED' and not fresh and importance!='final':
            return dict(json.loads(cached['evidence']),cached=True,certificate_id=cached['id'])
        names=inputs['candidate_names'];lemma=self.memory.get_lemma(lid);path=self.specs.candidate_path(lemma)
        matrix=requirements(importance,self.cfg['lean'].get('external_kernels',{}));checks={k:{'status':'NOT_RUN' if v else 'NOT_APPLICABLE'} for k,v in matrix.items()}
        artifacts={};decls=[]
        def stage(name,st):
            checks[name]={'status':'PASSED' if st.ok is True else 'UNAVAILABLE' if st.ok is None else 'FAILED',
                          'detail':st.detail,'data':st.data}
            return st.ok is True
        if path and names and all(LEAN_NAME_RE.match(n) for n in names):
            mod=self.specs.module_of(path);v=self.verifier
            if stage('scan',v.stage_scan([self.root/p for p in inputs['sources']],agent=True)) and stage('build',v.stage_build([mod])):
                ast,decls=v.stage_axiom_audit(names,[mod]);stage('axiom_audit',ast)
                if ast.ok:
                    stage('kernel_replay',v.stage_kernel_replay([self.specs.module_of(self.root/p) for p in inputs['sources']]))
                    export=v.out/f'technical-{lid}-{sha256_text(canonical(inputs))[:12]}.ndjson'
                    if stage('export',v.export(mod,v.export_targets(names),export)):
                        artifacts[export.relative_to(self.root).as_posix()]=sha256_file(export)
                        kernels=v.stage_external_kernels(export)
                        for k,r in kernels.data.get('kernels',{}).items():
                            checks['kernel:'+k]={'status':'PASSED' if r['ok'] is True else 'UNAVAILABLE' if r['ok'] is None else 'FAILED','detail':r['detail']}
                        stage('paranoid',v.stage_paranoid(export))
                    if importance!='ordinary':
                        self.enhanced(lid,names,mod,checks,artifacts)
        else:checks['build']={'status':'PENDING','detail':'Complete candidate theorem names/source missing'}
        if importance=='final':
            if path and len(names)==1 and checks['axiom_audit']['status']=='PASSED':
                checks['fresh_clean_final']=self.clean_final(path,names[0],inputs,artifacts)
            else:checks['fresh_clean_final']={'status':'PENDING','detail':'Complete unconditional canonical candidate required'}
        passed=all(checks[k]['status']=='PASSED' for k,v in matrix.items() if v)
        if inputs!=self.inputs(lid):passed=False;checks['input_integrity']={'status':'STALE'}
        evidence={'checks':checks,'requirements':matrix,'artifacts':artifacts,'declarations':decls,
                  'result':'PASSED' if passed else 'PENDING','conditional':bool(inputs['unresolved_hypotheses']),
                  'unresolved_hypotheses':inputs['unresolved_hypotheses'],'human_approved':False,'cached':False}
        cid=self.memory._exec('INSERT INTO technical_certificates (lemma_id,input_hash,inputs,evidence,result,created_at) VALUES (?,?,?,?,?,?)',
                 (lid,sha256_text(canonical(inputs)),canonical(inputs),canonical(evidence),evidence['result'],_now())).lastrowid
        if importance=='ordinary':
            b=self.specs.bindings(lid,spec=self.memory.active_spec(lid),candidate=names[0] if len(names)==1 else None)
            for key,stage_name in (('KERNEL_VERIFIED','kernel_replay'),('AXIOM_AUDITED','axiom_audit')):
                status=checks[stage_name]['status']
                self.specs.record(lid,key,'PASS' if status=='PASSED' else 'FAIL' if status=='FAILED' else 'UNRESOLVED',
                                  {'detail':checks[stage_name],'certificate_id':cid,'conditional':evidence['conditional']},b)
            self.specs.record(lid,'AUTOMATED_VERIFICATION_PASSED','PASS' if passed else 'FAIL',
                              {'certificate_id':cid,'conditional':evidence['conditional'],'requirements':matrix,
                               'meaning':'proof checked under its exact hypotheses; ordinary human statement review remains required'},b)
            if passed:self.specs.record(lid,'HUMAN_REVIEW_PENDING','PENDING',{'certificate_id':cid,'batch_allowed':True},b)
        for ref in self.closure(lid):
            if ref!=lid:self.memory._exec('INSERT OR IGNORE INTO dependency_edges VALUES (?,?,?)',(lid,ref,'mathematical'))
        for p in inputs['sources']:self.memory._exec('INSERT OR IGNORE INTO dependency_edges VALUES (?,?,?)',(lid,p,'source'))
        for name in names:self.memory._exec('INSERT OR IGNORE INTO dependency_edges VALUES (?,?,?)',(lid,'lean:'+name,'declaration'))
        self.memory._exec('INSERT OR IGNORE INTO dependency_edges VALUES (?,?,?)',(lid,f'certificate:{cid}','verification'))
        for artifact in artifacts:self.memory._exec('INSERT OR IGNORE INTO dependency_edges VALUES (?,?,?)',(f'certificate:{cid}',artifact,'proof_artifact'))
        return dict(evidence,certificate_id=cid)

    def enhanced(self,lid,names,mod,checks,artifacts):
        rev=self.memory.latest_revision(lid);reviews=self.memory.reviews(lid)
        valid=[r for r in reviews if rev and r['revision']==rev['revision'] and r['verdict']=='VALID']
        checks['adversarial_review']={'status':'PASSED' if valid else 'PENDING','detail':'Requires VALID review of exact current revision'}
        isp=self.specs.active_ispec(lid)
        checks['independent_spec_compiled']={'status':'PASSED' if isp else 'PENDING'}
        st=self.specs.status_of(lid);match=st['checks'].get('INDEPENDENT_SPEC_MATCHED')
        critical=self.importance(lid) in ('critical','final')
        equivalent=match and match['valid'] and match['result']=='PASS' and (not critical or match['detail'].get('outcome') in ('MATCHED_DEFEQ','MATCHED_EQUIV'))
        checks['spec_equivalence']={'status':'PASSED' if equivalent else 'PENDING'}
        if critical:
            from core.proof_audit_policy import ProofAuditPolicy
            decision=ProofAuditPolicy(self.root,self.cfg,self.memory).for_lemma(lid)
            checks['proof_audit']={'status':decision['status'],
                                   'detail':'Finding-aware derived decision; external verdict preserved',
                                   'data':decision}
        if not equivalent or not isp or len(names)!=1:return
        cert=match['detail'].get('certificate')
        if not cert or not (self.root/cert['path']).is_file() or sha256_file(self.root/cert['path'])!=cert['sha256']:
            checks['spec_equivalence']={'status':'STALE','detail':'comparison certificate changed'};return
        # Independent technical challenge (not the human-approved HQChallenge).
        suffix=sha256_text(canonical([lid,isp['module_sha256'],names]))[:12]
        directory=self.cfg.get('statement_audit',{}).get('certificate_dir','HQComparisons').replace('/','.')
        cmod=f'{directory}.Target_{suffix}';smod=f'{directory}.TechnicalProof_{suffix}'
        target=f'HamiltonianQuantum.Research.Technical.{lid}'
        f=json.loads(isp['formalization']);ns=isp['module'].split('.')[-1]
        opens=' '.join(dict.fromkeys(['HamiltonianQuantum',*f['lean_opens']]))
        common=f'namespace HQIndependentSpec.{ns}\nopen {opens}\nset_option autoImplicit false in\ntheorem _root_.{target} :\n  '+f['lean_statement']+' :=\n'
        p=self.root/(cmod.replace('.','/')+'.lean');p.parent.mkdir(parents=True,exist_ok=True)
        p.write_text(f"import {isp['module']}\n"+common+f'sorry\nend HQIndependentSpec.{ns}\n')
        proof=self.root/(smod.replace('.','/')+'.lean')
        proof.write_text(f"import {mod}\nimport {isp['module']}\nimport {cert['module']}\n"+common+
                         f"  {cert['namespace']}.forward @{names[0]}\nend HQIndependentSpec.{ns}\n")
        v=self.verifier
        # The generated challenge is a specification with an intentional hole,
        # never an import of the candidate/proof. Its source is fixed above.
        built=v._run([v.lake,'build',cmod],timeout=self.cfg['lean']['build_timeout_seconds'])
        if built.returncode!=0 or not v.stage_build([smod]).ok:return
        ax,ds=v.stage_axiom_audit([target],[smod])
        replay=v.stage_kernel_replay([smod,isp['module'],cert['module']])
        if not ax.ok or not replay.ok:
            checks['statement_match']={'status':'FAILED','detail':'technical wrapper axiom audit/kernel replay failed'};return
        challenge=v.out/'challenge.ndjson';solution=v.out/'solution.ndjson'
        if not v.export(cmod,v.export_targets([target]),challenge).ok or not v.export(smod,v.export_targets([target]),solution).ok:return
        for name,s in [('statement_match',v.stage_statement_match(challenge,solution,[target])),('comparator',v.stage_comparator(challenge,solution,[target]))]:
            checks[name]={'status':'PASSED' if s.ok is True else 'UNAVAILABLE' if s.ok is None else 'FAILED','detail':s.detail,'data':s.data}
        artifacts[p.relative_to(self.root).as_posix()]=sha256_file(p)
        artifacts[proof.relative_to(self.root).as_posix()]=sha256_file(proof)
        artifacts[cert['path']]=cert['sha256']

    def clean_final(self,path,name,inputs,artifacts):
        """Always fresh project oleans, pinned packages, canonical isolated challenge.
        Library package cache is reused, but the exported transitive proof environment
        is replayed by independent kernels. No final certificate cache shortcut.
        """
        import copy
        import shutil
        import subprocess
        import tempfile
        from agents.verifier import LeanVerifier
        package=self.root/'.lake/packages/mathlib'
        rev=subprocess.run(['git','-C',str(package),'rev-parse','HEAD'],capture_output=True,text=True)
        dirty=subprocess.run(['git','-C',str(package),'status','--porcelain','--untracked-files=no'],capture_output=True,text=True)
        if rev.returncode or rev.stdout.strip()!=self.cfg['lean']['mathlib_commit'] or dirty.returncode or dirty.stdout.strip():
            return {'status':'FAILED','detail':'Mathlib checkout not clean/pinned'}
        if inputs['unresolved_hypotheses']:
            return {'status':'PENDING','detail':'Unresolved mathematical hypotheses in final dependency chain'}
        with tempfile.TemporaryDirectory(prefix='hq-final-') as temp:
            root=Path(temp)
            for rel in ['lakefile.toml','lake-manifest.json','lean-toolchain',*inputs['sources']]:
                dest=root/rel;dest.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(self.root/rel,dest)
            (root/'.lake').mkdir(exist_ok=True)
            (root/'.lake/packages').symlink_to(self.root/'.lake/packages',target_is_directory=True)
            cfg=copy.deepcopy(self.cfg['lean'])
            for key in ('lean4lean','lean4export','con_leche_compare'):
                cfg[key]=str((self.root/cfg[key]).resolve())
            for key,args in cfg['external_kernels'].items():
                if not args[0].startswith('{'):args[0]=str((self.root/args[0]).resolve())
            v=LeanVerifier(root,cfg);mod=self.specs.module_of(path)
            target=root/'HQComparisons/CanonicalFinal.lean';target.parent.mkdir(parents=True,exist_ok=True)
            canonical_type=self.cfg['lean'].get('final_target_type','').strip()
            target.write_text(f'import Mathlib\nset_option autoImplicit false in\ntheorem {name} : {canonical_type} := sorry\n')
            built=v._run([v.lake,'build',mod,'HQComparisons.CanonicalFinal'])
            if built.returncode:return {'status':'FAILED','detail':'fresh build failed','diagnostics':(built.stderr+built.stdout)[-4000:]}
            ax,decl=v.stage_axiom_audit([name],[mod])
            if not ax.ok or len(decl)!=1 or decl[0].get('type','').strip()!=canonical_type:
                return {'status':'FAILED','detail':'final theorem has extra hypotheses/wrong canonical target/axioms','declarations':decl}
            replay=v.stage_kernel_replay([self.specs.module_of(self.root/p) for p in inputs['sources']])
            c=v.out/'challenge.ndjson';s=v.out/'solution.ndjson'
            exports=[v.export('HQComparisons.CanonicalFinal',v.export_targets([name]),c),v.export(mod,v.export_targets([name]),s)]
            if not all(x.ok is True for x in exports):return {'status':'FAILED','detail':'fresh inert export failed'}
            results=[replay,v.stage_statement_match(c,s,[name]),v.stage_external_kernels(s),v.stage_paranoid(s)]
            self.verifier.out.mkdir(parents=True,exist_ok=True)
            for src in (c,s):shutil.copyfile(src,self.verifier.out/src.name)
            results.append(self.verifier.stage_comparator(self.verifier.out/'challenge.ndjson',self.verifier.out/'solution.ndjson',[name]))
            for src in (c,s):
                dest=self.verifier.out/f'final-fresh-{src.name}'
                shutil.copyfile(src,dest);artifacts[dest.relative_to(self.root).as_posix()]=sha256_file(dest)
            return {'status':'PASSED' if all(r.ok is True for r in results) else 'FAILED',
                    'detail':'fresh project build and canonical final-target statement; no solution announcement',
                    'checks':[{'stage':r.stage,'ok':r.ok,'detail':r.detail,'data':r.data} for r in results]}

    def reusable(self):
        result=[]
        for l in self.memory.lemmas():
            row=self.current(l['id'])
            if row and row['result']=='PASSED':
                e=json.loads(row['evidence']);result.append({'lemma':l['id'],'conditional':e['conditional'],
                    'hypotheses':e['unresolved_hypotheses'],'status':'TECHNICALLY_VERIFIED; human approval separate'})
        return result
