"""Synthetic policy regression tests. No research DB, agents, real keys or kernels."""
import re
import copy
import json
from pathlib import Path
import pytest

from core.external_audit import canonical, sha256_file, sha256_text
from core.proof_audit_policy import ProofAuditPolicy, MATERIAL, policy_version
from core.verification_engine import VerificationEngine
from core.approval import ApprovalManager, ApprovalError
from spec_fixtures import make_env, cleanup, request_json, write_report
from test_external_audit import valid_report


@pytest.fixture
def env(tmp_path,config):
    e=make_env(tmp_path,config,obligation='OBL-ES-2')
    (e.root/'HamiltonianQuantum.lean').write_text('import HamiltonianQuantum.Definitions\n')
    e.sm.freeze(e.lid)
    # Bind full local imports in the official snapshot, not just the entry module.
    for rel in ['HQResearch/L0001.lean','HamiltonianQuantum.lean','HamiltonianQuantum/Definitions.lean']:
        dest=e.root/'audits'/e.lid/'candidate/source'/rel
        dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes((e.root/rel).read_bytes())
    yield e
    cleanup(e)


def issue(text,category='other',severity='minor'):
    return {'description':text,'category':category,'severity':severity,'location':'synthetic finding'}


def imported(e, items=None, obligations=None, verdict='ISSUES_FOUND', counterexamples=None):
    dep=e.root/'audits'/e.lid/'dependencies/library-checkout.json'
    dep.parent.mkdir(parents=True,exist_ok=True)
    dep.write_text(json.dumps({'library_checkout':VerificationEngine(e.root,e.cfg,e.mem).library_checkout(),
                              'versions':{name:sha256_file(e.root/name) for name in ('lean-toolchain','lake-manifest.json')
                                          if (e.root/name).is_file()}}))
    req=e.ext.request(e.lid);j=request_json(e,req['audit_id'])
    r=valid_report(j,'NO_ISSUES_FOUND');r['overall_verdict']=verdict
    r['proof_audit']['issues']=items or []
    r['unresolved_obligations']=obligations or []
    r['proof_audit']['counterexamples']=counterexamples or []
    write_report(e,r);assert e.ext.import_reports(req['audit_id'])[0]['accepted']
    p=ProofAuditPolicy(e.root,e.cfg,e.mem)
    a=p.template(req['audit_id'])
    a['dependency_evidence']={'snapshot_path':'3_verification/package/dependencies/library-checkout.json',
                              'pointer':'/library_checkout','pins_pointer':'/versions'}
    return p,req['audit_id'],a


def classify(e,a,rule='downstream_pi_approval',dimension='pi_approval'):
    for x in a['findings']:
        x.update(rule=rule,dimension=dimension,scope='outside_theorem_validity',
                 rationale='Explicit synthetic scope evidence: the theorem concerns only score bounds; this obligation is downstream.',
                 material_impacts={k:False for k in MATERIAL},evidence=[
                     {'kind':'file','path':'HQResearch/L0001.lean','sha256':sha256_file(e.root/'HQResearch/L0001.lean'),
                      'quote':"theorem score_le_one' (d e : ℕ)"}])
    return a


def test_valid_proof_with_mathematical_defect_remains_blocked(env):
    p,aid,a=imported(env,[issue('Unresolved strengthened hypothesis','strengthened_assumption','major')])
    classify(env,a)  # even explicit misclassification as PI procedure must fail
    d=p.evaluate(aid,a)
    assert d['status']=='PENDING' and any('cannot be relabelled' in b for b in d['blocking'])


@pytest.mark.parametrize('rule,dimension,text',[
    ('downstream_pi_approval','pi_approval','PI signature is downstream and pending'),
    ('optional_expert_review','expert_review','Optional scientific expert review is pending'),
    ('scientific_novelty','novelty','Literature novelty is not established or claimed'),
    ('downstream_research','downstream_obligation','A stronger future conjecture outside the theorem remains open'),
    ('non_material_documentation','documentation','A historical date needs a non-material clarification'),
])
def test_explicit_evidenced_nonblocking_findings_pass(env,rule,dimension,text):
    p,aid,a=imported(env,[issue(text)])
    classify(env,a,rule,dimension);d=p.register(aid,a)
    assert d['status']=='PASSED' and d['findings'][0]['status']=='NON_BLOCKING'
    row=env.mem.external_audit(aid)
    assert row['overall_verdict']=='ISSUES_FOUND' and d['external_overall_verdict']=='ISSUES_FOUND'
    assert p.for_lemma(env.lid)['status']=='PASSED'
    assert not env.mem._all('SELECT * FROM human_decisions')
    assert env.mem.get_lemma(env.lid)['status']!='FORMALLY_VERIFIED'
    am=ApprovalManager(env.root,env.cfg,env.mem,specs=env.sm)
    assert am.valid_approval(env.lid)[0] is None
    with pytest.raises(ApprovalError):am.package(env.lid)


def test_unknown_ambiguous_missing_or_duplicate_classifications_block(env):
    p,aid,a=imported(env,[issue('ambiguous statement')]);assert p.evaluate(aid,a)['status']=='PENDING'
    classify(env,a);a['findings'][0]['rule']='procedural_so_ignore'
    assert p.evaluate(aid,a)['status']=='PENDING'
    a['findings']=[];assert p.evaluate(aid,a)['status']=='PENDING'


@pytest.mark.parametrize('change',['audit_id','report_sha256','policy_version','revision','context','finding_sha256','evidence_sha'])
def test_assessment_exact_bindings(env,change):
    p,aid,a=imported(env,[issue('PI approval pending')]);classify(env,a)
    if change=='context':a['context']['sources']['HQResearch/L0001.lean']='0'*64
    elif change=='finding_sha256':a['findings'][0][change]='0'*64
    elif change=='evidence_sha':a['findings'][0]['evidence'][0]['sha256']='0'*64
    else:a[change]='incorrect'
    assert p.evaluate(aid,a)['status']=='PENDING'


@pytest.mark.parametrize('what',['report','snapshot','source','revision'])
def test_tampered_or_stale_audits_block(env,what):
    p,aid,a=imported(env,[issue('PI approval pending')]);classify(env,a)
    row=env.mem.external_audit(aid)
    if what=='report':(env.ws/row['report_path']).write_text('{}')
    elif what=='snapshot':
        import os
        path=env.ws/row['snapshot_path']/'2_candidate/proof.txt';os.chmod(path,0o644);path.write_text('changed')
    elif what=='source':(env.root/'HQResearch/L0001.lean').write_text('changed proof')
    else:env.mem.upsert_lemma(dict(env.proposal,lemma_id=env.lid),env.sid,'FORMALIZATION_PENDING')
    assert p.evaluate(aid,a)['status']=='PENDING'


def test_report_immutability_and_current_review_evidence(env):
    p,aid,a=imported(env,[issue('Revision adversarial review pending')]);classify(env,a,'current_adversarial_review','adversarial_review')
    assert p.evaluate(aid,a)['status']=='PENDING'
    review=env.mem.reviews(env.lid)[-1]
    a['findings'][0]['evidence'].append({'kind':'review','id':review['id'],'sha256':sha256_text(canonical(review))})
    row=env.mem.external_audit(aid);before=sha256_file(env.ws/row['report_path'])
    assert p.register(aid,a)['status']=='PASSED'
    assert sha256_file(env.ws/row['report_path'])==before
    assert env.mem.external_audit(aid)['report']==row['report']
    assert env.mem.external_audit(aid)['overall_verdict']=='ISSUES_FOUND'


def test_confirmations_require_explicit_resolution_not_keywords(env):
    p,aid,a=imported(env,[issue('The issue is NOT RESOLVED','logical_gap')]);classify(env,a,'auditor_resolution','mathematical_correctness')
    a['findings'][0]['auditor_status']='RESOLVED'
    assert p.evaluate(aid,a)['status']=='PENDING'


def test_auditor_resolved_finding_and_material_documentation(env):
    p,aid,a=imported(env,[issue('RESPONSE X1 — RESOLVED: previous index ambiguity','domain_error')]);classify(env,a,'auditor_resolution','formal_specification')
    a['findings'][0]['auditor_status']='RESOLVED';assert p.evaluate(aid,a)['status']=='PASSED'
    p,aid,a=imported(env,[issue('Document affects interpretation')]);classify(env,a,'non_material_documentation','documentation')
    a['findings'][0]['material_impacts']['mathematical_meaning']=True
    assert p.evaluate(aid,a)['status']=='PENDING'


def test_counterexample_and_fatal_always_block(env):
    p,aid,a=imported(env,[issue('RESPONSE X1 — RESOLVED','other','fatal')],counterexamples=['concrete counterexample'])
    classify(env,a,'auditor_resolution','mathematical_correctness');a['findings'][0]['auditor_status']='RESOLVED'
    assert p.evaluate(aid,a)['status']=='PENDING'


def test_later_pending_audit_cannot_be_hidden_by_old_pass(env):
    p,aid,a=imported(env,[issue('PI pending')]);classify(env,a);assert p.register(aid,a)['status']=='PASSED'
    env.ext.request(env.lid)
    assert p.for_lemma(env.lid)['status']=='PENDING'


def test_no_lemma_specific_exemption_and_all_comparisons_covered(env):
    source=Path('core/proof_audit_policy.py').read_text()
    assert not re.search(r"\bL\d{4}\b", source)        # no lemma-specific exemption in the policy code
    p,aid,a=imported(env,[issue('PI pending')]);classify(env,a);p.register(aid,a)
    v=VerificationEngine(env.root,env.cfg,env.mem)
    before=v.inputs(env.lid)['proof_audit_policy']
    a['findings'][0]['rationale']+=' More explicit scope.';p.register(aid,a)
    assert v.inputs(env.lid)['proof_audit_policy']!=before


@pytest.mark.parametrize('name,expected',[
    ('missing','TECHNICAL_CERTIFICATE_MISSING'),('stale','TECHNICAL_CERTIFICATE_STALE'),
    ('failed','TECHNICAL_CHECK_FAILED'),('review','REVIEW_REQUIREMENTS_PENDING'),
    ('passed','TECHNICAL_CHECKS_PASSED')])
def test_certificate_diagnostics(env,monkeypatch,name,expected):
    v=VerificationEngine(env.root,env.cfg,env.mem)
    if name!='missing':
        ev={'requirements':{'build':True,'proof_audit':True},'checks':{
            'build':{'status':'FAILED' if name=='failed' else 'PASSED'},
            'proof_audit':{'status':'PENDING' if name=='review' else 'PASSED'}}}
        env.mem._exec('INSERT INTO technical_certificates (lemma_id,input_hash,inputs,evidence,result,created_at) VALUES (?,?,?,?,?,?)',
                     (env.lid,'synthetic','{}',json.dumps(ev),'PASSED' if name=='passed' else 'PENDING','synthetic'))
        monkeypatch.setattr(v,'current',lambda lid:None if name=='stale' else {'id':1})
    assert v.certificate_diagnostic(env.lid)==expected


def test_renewal_requires_authorized_infra_before_mutating_history(env):
    from core.spec_audit import SpecError
    v=VerificationEngine(env.root,env.cfg,env.mem)
    (env.root/'core').mkdir(exist_ok=True)
    (env.root/'core/proof_audit_policy.py').write_text('changed implementation')
    with pytest.raises(SpecError,match='authorization'):
        v.verify(env.lid)
    assert not env.mem._all('SELECT * FROM technical_certificates')

@pytest.mark.parametrize('category',['false_step','counterexample','hidden_assumption','weakened_conclusion',
                                     'quantifier_error','circular_reasoning','lean_mismatch','logical_gap'])
def test_material_categories_cannot_be_waived_as_novelty(env,category):
    p,aid,a=imported(env,[issue('Unresolved material problem',category,'major')])
    classify(env,a,'scientific_novelty','novelty')
    assert p.evaluate(aid,a)['status']=='PENDING'


def test_missing_or_wrong_audited_dependency_evidence_blocks(env):
    p,aid,a=imported(env,[issue('PI pending')]);classify(env,a)
    a['dependency_evidence']=None;assert p.evaluate(aid,a)['status']=='PENDING'
    a['dependency_evidence']={'snapshot_path':'not-in-the-snapshot.json','pointer':''}
    assert p.evaluate(aid,a)['status']=='PENDING'


def test_environment_pins_require_exact_sealed_evidence(env,monkeypatch):
    (env.root/'lean-toolchain').write_text('leanprover/lean4:v4.25.0\n')
    p,aid,a=imported(env,[issue('PI pending')]);classify(env,a)
    assert p.evaluate(aid,a)['status']=='PASSED'
    # Simulate a newly changed runtime pin and a freshly drafted assessment:
    # matching the present machine is insufficient without archived evidence.
    context=a['context'].copy();context['pins']={'lean-toolchain':'f'*64}
    monkeypatch.setattr(p,'context',lambda row:context);a['context']=context
    assert p.evaluate(aid,a)['status']=='PENDING'


def test_full_coverage_includes_comparisons_and_unknown_new_obligations(env):
    p,aid,a=imported(env,obligations=[{'description':'Unknown mathematical debt','severity':'major'}])
    assert p.evaluate(aid,a)['status']=='PENDING'
    a['findings']=[];assert p.evaluate(aid,a)['status']=='PENDING'


def test_generated_approval_regions_not_a_proof_prerequisite_but_base_is_bound(env):
    from core.approval import assemble_challenge
    p,aid,a=imported(env,[issue('PI pending')]);classify(env,a)
    challenge=env.root/env.cfg['lean']['challenge_file'];base=challenge.read_text()
    # Synthetic specification region only; this is NOT human-approved or promotion-ready.
    challenge.write_text(assemble_challenge(base,[],['-- synthetic generated downstream statement\n']))
    assert p.evaluate(aid,a)['status']=='PASSED'
    assert ApprovalManager(env.root,env.cfg,env.mem,specs=env.sm).valid_approval(env.lid)[0] is None
    challenge.write_text(challenge.read_text().replace('t : True','t : False'))
    assert p.evaluate(aid,a)['status']=='PENDING'


def test_enhanced_gate_consumes_derived_decision_not_overall_verdict(env,monkeypatch):
    p,aid,a=imported(env,[issue('PI pending')]);classify(env,a);p.register(aid,a)
    v=VerificationEngine(env.root,env.cfg,env.mem)
    monkeypatch.setattr(v,'importance',lambda lid:'critical')
    checks={};v.enhanced(env.lid,[],'Synthetic',checks,{})
    assert checks['proof_audit']['status']=='PASSED'
    assert checks['proof_audit']['data']['external_overall_verdict']=='ISSUES_FOUND'
    assert checks['spec_equivalence']['status']=='PENDING'  # independent dimension stays required
    assert env.mem.get_lemma(env.lid)['status']!='FORMALLY_VERIFIED'
