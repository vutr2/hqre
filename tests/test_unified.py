"""New unified lifecycle tests. Unless marked lean, compiler/checker output is MOCKED.
Real signing tests use disposable keys and anchors, never ~/.hq-approval.
"""
import copy
import json
from pathlib import Path
import pytest
from agents.verifier import StageResult
from core.approval import ApprovalManager, ApprovalError, NS_INFRA, NS_APPROVAL
from core.batch_approval import BatchApproval
from core.external_audit import AuditError, manifest_of, sha256_file
from core.spec_audit import SpecError
from core.spec_compile import IsolatedSpecCompiler, diagnostic_summary
from core.verification_engine import VerificationEngine, requirements
from spec_fixtures import make_env, cleanup, import_statement, request_json, statement_report, write_report, make_anchor, sign


@pytest.fixture
def e(tmp_path,config,monkeypatch):
    env=make_env(tmp_path,config,classification='established_identity')
    (env.root/'HamiltonianQuantum.lean').write_text('import HamiltonianQuantum.Definitions\n')
    env.proposal['assumptions']=[];env.proposal['depends_on']=[]
    env.mem.upsert_lemma(dict(env.proposal,lemma_id=env.lid),env.sid,'FORMALIZATION_PENDING')
    monkeypatch.setattr(IsolatedSpecCompiler,'run',lambda self,src:dict(result='PASSED',elaboration='PASSED',compilation='PASSED',diagnostics='MOCK'))
    yield env
    cleanup(env)


def failed(monkeypatch):
    monkeypatch.setattr(IsolatedSpecCompiler,'run',lambda self,src:dict(result='FAILED',elaboration='FAILED',compilation='FAILED',
                       diagnostics='Spec.lean:1:1: error: Unknown identifier `Tendsto`\nSECRET CANDIDATE /private/proof.lean'))


def test_import_and_compilation_are_separate_and_no_candidate_needed(e,monkeypatch):
    e.mem.update_lemma_fields(e.lid,lean_theorems='[]')
    failed(monkeypatch);r=import_statement(e)
    assert r['accepted'] and r['compilation']['result']=='FAILED'
    assert e.sm.active_ispec(e.lid) is None
    assert not any(x['check_name']=='INDEPENDENT_SPEC_MATCHED' for x in e.mem.verification_records(e.lid))
    assert e.mem.get_lemma(e.lid)['status']=='FORMALIZATION_PENDING'
    with pytest.raises(SpecError):e.sm.compare(e.lid)
    with pytest.raises(ApprovalError):ApprovalManager(e.root,e.cfg,e.mem,specs=e.sm).package(e.lid)


def test_repeated_correction_and_success_preserve_parent(e,monkeypatch):
    failed(monkeypatch);original=import_statement(e)
    old=e.mem.external_audit(original['audit_id']);report=e.ws/old['report_path'];before=sha256_file(report)
    parent=original['ispec']
    for success in (False,True):
        req=e.sm.request(e.lid,correction=True);j=request_json(e,req['audit_id'])
        assert j['correction']['parent_ispec_id']==parent
        snap=e.ws/j['snapshot_dir'];m=manifest_of(snap)
        assert m['snapshot_hash']==j['snapshot_hash']
        diagnostics=(snap/'1_frozen_specification/compiler_diagnostics.json').read_text()
        assert 'Tendsto' in diagnostics and 'SECRET' not in diagnostics and '/private/' not in diagnostics
        text='\n'.join(p.read_text() for p in snap.rglob('*') if p.is_file())
        assert 'CANDIDATE-PROOF-MARKER' not in text and 'MOCK' not in text
        if success:monkeypatch.setattr(IsolatedSpecCompiler,'run',lambda self,src:dict(result='PASSED',diagnostics='MOCK',elaboration='PASSED',compilation='PASSED'))
        write_report(e,statement_report(j));r=e.ext.import_reports(req['audit_id'])[0]
        assert r['accepted'];parent=r['ispec']
        assert r['compilation']['result']==('PASSED' if success else 'FAILED')
        assert sha256_file(report)==before
    assert e.sm.active_ispec(e.lid)['ispec_id']==parent
    assert len(e.mem.independent_specs(e.lid))==3
    assert e.mem.independent_specs(e.lid)[0]['status']=='STALE'
    duplicate=e.ext.import_reports(req['audit_id'])
    assert not duplicate or duplicate[0]['skipped']
    assert all(x['check_name']!='INDEPENDENT_SPEC_MATCHED' for x in e.mem.verification_records(e.lid))


def test_correction_field_boundaries_authorized_only_in_prior_input(e,monkeypatch):
    failed(monkeypatch)
    helper={'name':'independentBound','lean':'def independentBound : ℕ := 1'}
    statement='∀ d e : ℕ, score d e ≤ independentBound'
    r=import_statement(e,statement,helpers=[helper]);assert r['accepted']
    original=e.sm._package
    def leaking_package(*args):
        files=original(*args)
        files['1_frozen_specification/dependencies.json']=json.dumps({'leak':helper['lean']+' '+statement})
        return files
    monkeypatch.setattr(e.sm,'_package',leaking_package)
    with pytest.raises(AuditError,match='staged disclosure'):
        e.sm.request(e.lid,correction=True)
    monkeypatch.setattr(e.sm,'_package',original)
    req=e.sm.request(e.lid,correction=True)
    prior=json.loads((Path(req['snapshot'])/'1_frozen_specification/previous_independent_spec.json').read_text())
    assert prior=={'lean_opens':[],'lean_helper_definitions':[helper],'lean_statement':statement}


@pytest.mark.parametrize('tamper',['revision','spec_hash','snapshot','audit_id'])
def test_correction_stale_or_mismatch_rejected(e,monkeypatch,tamper):
    failed(monkeypatch);import_statement(e)
    req=e.sm.request(e.lid,correction=True);j=request_json(e,req['audit_id']);r=statement_report(j)
    if tamper=='revision':e.mem.upsert_lemma(dict(e.proposal,lemma_id=e.lid),e.sid,'FORMALIZATION_PENDING')
    elif tamper=='spec_hash':r['spec_sha256']='0'*64
    elif tamper=='snapshot':r['snapshot_hash']='0'*64
    else:r['audit_id']=r['audit_id'][:-6]+'abcdef'
    write_report(e,r);out=e.ext.import_reports('all')
    assert any(not a.get('accepted') and not a.get('skipped') for a in out)
    assert e.sm.active_ispec(e.lid) is None


def test_unavailable_never_activates_and_diagnostics_allowlist(e,monkeypatch):
    monkeypatch.setattr(IsolatedSpecCompiler,'run',lambda self,src:dict(result='UNAVAILABLE',diagnostics='sandbox missing'))
    r=import_statement(e);assert r['accepted'] and not e.sm.active_ispec(e.lid)
    with pytest.raises(AuditError,match='FAILED'):e.sm.request(e.lid,correction=True)
    assert 'secret' not in str(diagnostic_summary('Unknown identifier `secret_candidate` /private/secret'))


def test_compiled_spec_source_change_is_stale(e):
    r=import_statement(e);isp=e.sm.active_ispec(e.lid)
    assert isp
    (e.root/isp['module_path']).write_text('changed synthetic input')
    assert e.sm.compilation_status(isp)['result']=='STALE'
    assert e.sm.active_ispec(e.lid) is None


def test_compiled_library_mutation_invalidates_spec_and_certificate(e):
    import os
    # Synthetic runtime, never modify the installed toolchain/package libraries.
    e.cfg['lean']['toolchain']='leanprover/lean4:synthetic'
    library=e.root/'.lake/packages/dependency/.lake/build/lib/lean/Dependency.olean'
    library.parent.mkdir(parents=True);library.write_bytes(b'first')
    import_statement(e);isp=e.sm.active_ispec(e.lid)
    v=engine(e);v.verify(e.lid)
    assert v.current(e.lid) and isp
    old=library.stat();library.write_bytes(b'other')
    os.utime(library,ns=(old.st_atime_ns,old.st_mtime_ns))
    assert e.sm.compilation_status(isp)['result']=='STALE'
    assert v.current(e.lid) is None


class EvidenceVerifier:
    """Synthetic proof checker responses and export; no Lean proof is verified here."""
    def __init__(self,env,failed_stage=None):
        self.root=env.root;self.cfg=env.cfg['lean'];self.out=env.root/'verification/out';self.failed_stage=failed_stage;self.calls=[]
    def st(self,k):
        self.calls.append(k);return StageResult(k,k!=self.failed_stage,'MOCK')
    def stage_scan(self,*a,**kw):return self.st('scan')
    def stage_build(self,*a):return self.st('build')
    def stage_axiom_audit(self,names,mods):return self.st('axiom_audit'),[dict(name=n,found=True,approved=True,kind='theorem',axioms=['propext'],type='∀ d e : ℕ, HamiltonianQuantum.score d e ≤ 1') for n in names]
    def stage_kernel_replay(self,*a):return self.st('kernel_replay')
    def export_targets(self,names):return names
    def export(self,mod,names,dest):dest.parent.mkdir(parents=True,exist_ok=True);dest.write_text('MOCK INERT EXPORT');return self.st('export')
    def stage_external_kernels(self,*a):return StageResult('external_kernels',True,'MOCK',{'kernels':{k:{'ok':k!=self.failed_stage,'detail':'MOCK'} for k in self.cfg['external_kernels']}})
    def stage_paranoid(self,*a):return self.st('paranoid')


def engine(e,fail=None):return VerificationEngine(e.root,e.cfg,e.mem,EvidenceVerifier(e,fail))


def test_ordinary_evidence_reusable_without_signature(e):
    v=engine(e);r=v.verify(e.lid)
    assert r['result']=='PASSED' and not r['human_approved'] and not r['conditional']
    assert v.reusable()[0]['lemma']==e.lid
    calls=len(v.verifier.calls);assert v.verify(e.lid)['cached'] and len(v.verifier.calls)==calls
    assert e.mem.get_lemma(e.lid)['status']!='FORMALLY_VERIFIED'


@pytest.mark.parametrize('gate',['scan','build','axiom_audit','kernel_replay','export','paranoid','con-ron','nanoda'])
def test_required_failure_blocks_technical_pass(e,gate):
    assert engine(e,gate).verify(e.lid)['result']!='PASSED'


@pytest.mark.parametrize('change',['definition','proof','checker','specification','manifest','export'])
def test_changed_input_rejects_cache(e,change):
    v=engine(e);v.verify(e.lid)
    if change=='definition':(e.root/'HamiltonianQuantum/Definitions.lean').write_text('changed definition')
    elif change=='proof':(e.root/'HQResearch/L0001.lean').write_text('changed proof')
    elif change=='checker':e.cfg['lean']['external_kernels']['new-checker']=['not-installed']
    elif change=='specification':e.sm.freeze(e.lid)
    elif change=='manifest':(e.root/'lake-manifest.json').write_text('{}')
    else:next(v.verifier.out.glob('*.ndjson')).write_text('corrupted export')
    assert v.current(e.lid) is None
    assert e.lid in v.refresh()


def test_dependency_cycle_conditional_and_unrelated_preservation(e):
    v=engine(e);v.verify(e.lid)
    other=copy.deepcopy(e.proposal);other.update(lemma_id=None,title='unrelated identity',depends_on=[])
    lid,_=e.mem.upsert_lemma(other,e.sid,'FORMALIZATION_PENDING')
    assert v.current(e.lid) is not None
    other.update(lemma_id=lid,depends_on=[e.lid]);e.mem.upsert_lemma(other,e.sid,'FORMALIZATION_PENDING')
    e.proposal.update(lemma_id=e.lid,depends_on=[lid]);e.mem.upsert_lemma(e.proposal,e.sid,'FORMALIZATION_PENDING')
    with pytest.raises(SpecError,match='circular'):v.graph()
    e.proposal.update(depends_on=['OBL-ES-3'],classification='conditional_result');e.mem.upsert_lemma(e.proposal,e.sid,'FORMALIZATION_PENDING')
    inputs=v.inputs(e.lid);assert inputs['unresolved_hypotheses']


def test_transitive_dependency_change_stales_consumer(e):
    other=copy.deepcopy(e.proposal);other.update(lemma_id=None,title='dependent identity',depends_on=[e.lid])
    lid,_=e.mem.upsert_lemma(other,e.sid,'FORMALIZATION_PENDING')
    source=e.root/'HQResearch'/f'{lid}.lean';source.write_text((e.root/'HQResearch/L0001.lean').read_text())
    e.mem.update_lemma_fields(lid,lean_module=str(source.relative_to(e.root)),lean_theorems=e.mem.get_lemma(e.lid)['lean_theorems'])
    v=engine(e);v.verify(lid)
    assert v.current(lid)
    (e.root/'HQResearch/L0001.lean').write_text('changed upstream proof')
    assert v.current(lid) is None and lid in v.refresh()


def test_critical_matrix_and_final_target_never_cache_only(e):
    req=requirements('critical',['nanoda'])
    assert all(req[k] for k in ('proof_audit','adversarial_review','spec_equivalence','comparator','kernel:nanoda'))
    assert requirements('final')['fresh_clean_final']
    e.mem.update_lemma_fields(e.lid,lean_theorems='["HamiltonianQuantum.erdosStraus"]')
    assert engine(e).importance(e.lid)=='final'
    with pytest.raises(SpecError,match='forbidden'):
        (e.root/'HQResearch/L0001.lean').write_text('import HQChallenge\n')
        engine(e).inputs(e.lid)


def test_batch_exact_signature_scope_and_modified_member(e,tmp_path):
    v=engine(e);e.sm.freeze(e.lid);v.verify(e.lid)
    keys=make_anchor(tmp_path);am=ApprovalManager(e.root,e.cfg,e.mem,specs=e.sm,anchor=keys.anchor)
    reason='synthetic infrastructure reviewed'
    am.authorize_infra(reason,signature=sign(keys.pi,NS_INFRA,am.infra_authorization_message(reason)))
    batch=BatchApproval(am);view=batch.prepare([e.lid]);bid=view['batch_id']
    message=Path(view['message_file']).read_text()
    with pytest.raises(ApprovalError,match='unauthorized'):batch.sign(bid,sign(keys.rogue,NS_APPROVAL,message))
    batch.sign(bid,sign(keys.pi,NS_APPROVAL,message))
    assert am.valid_approval(e.lid)[0]
    assert am.current_approvals()[e.lid]['ispec'] is None  # ordinary human review, never pretend independent AI
    assert e.mem.get_lemma(e.lid)['status']!='FORMALLY_VERIFIED'  # full pipeline still required
    (e.root/'HQResearch/L0001.lean').write_text('changed after signature')
    assert am.valid_approval(e.lid)[0] is None


@pytest.mark.lean
def test_real_isolated_compiler_unknown_identifier_and_success(root,config):
    compiler=IsolatedSpecCompiler(root,config)
    bad=compiler.run('import Mathlib\nabbrev statement : Prop := Tendsto (fun n : ℕ => n) atTop atTop\n')
    assert bad['result']=='FAILED' and 'Tendsto' in bad['diagnostics']
    good=compiler.run('import Mathlib\nabbrev statement : Prop := Filter.Tendsto (fun n : ℕ => n) Filter.atTop Filter.atTop\n')
    assert good['result']=='PASSED',good


@pytest.mark.lean
def test_real_os_isolation_denies_external_sentinel(root,config,tmp_path):
    sentinel=tmp_path/'credential-sentinel';sentinel.write_text('DO_NOT_DISCLOSE_SYNTHETIC_SECRET')
    # Deliberately bypass policy scanner to test the OS boundary itself.
    source='import Mathlib\n#eval IO.FS.readFile '+json.dumps(str(sentinel))+'\n'
    result=IsolatedSpecCompiler(root,config).run(source)
    assert result['result']=='FAILED',result
    assert 'DO_NOT_DISCLOSE_SYNTHETIC_SECRET' not in result['diagnostics']
