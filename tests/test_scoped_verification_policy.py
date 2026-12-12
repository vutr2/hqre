"""Scoped policy regressions; synthetic DB/fixtures, no real PI keys or AI calls."""
import copy
import json
import pytest
from core.external_audit import canonical,sha256_text
from core.proof_audit_policy import finding_status,explicit_resolution
from core.approval import ApprovalManager,ApprovalError
from test_proof_audit_policy import env,imported,classify,issue
from test_unified import e,engine


@pytest.mark.parametrize('text,status',[
 ('L18-F11 CONFIRMED — mathematical correctness','CONFIRMED'),
 ('Q7-F200 CONFIRMED (evidence supplied)','CONFIRMED'),
 ('RESPONSE X1 — RESOLVED: repaired index','RESOLVED'),
 ('RESPONSE S1/S2 — CLARIFIED: hypotheses','CLARIFIED'),
 ('L18-F11 — CONFIRMED: assertion','CONFIRMED'),
 ('RESOLVED_DOCUMENTATION (independently confirmed)','RESOLVED_DOCUMENTATION'),
 ('CONFIRMED','CONFIRMED'),('ACCEPTED: argument','ACCEPTED'),
 ('RESPONSE L3 — CONFIRMED AND EXPANDED. Historical evidence','CONFIRMED'),
 ('C1 — AGREES with my scope note: historical review','AGREES'),
 ('PARTIALLY_RESOLVED (human gate remains)',None),('OPEN (defect remains)',None),
])
def test_supported_status_formats(text,status):
    assert explicit_resolution(text)==status


@pytest.mark.parametrize('text',[
 'L18--F11 CONFIRMED','L18-F CONFIRMED','L18-F11CONFIRMED',
 'L18-F11/L18-F11 CONFIRMED','NOT CONFIRMED','The issue is NOT RESOLVED',
 'CONFIRMED / OPEN','CONFIRMED — OPEN (unresolved)',
 'CONFIRMED — NOT RESOLVED','CONFIRMED?','RESOLVEDISH',
 'L18-F11 CONFIRMED\nL18-F11 OPEN',
 'CONFIRMED — result\nRESOLVED — another result',
])
def test_malformed_conflicting_statuses_fail_closed(text):
    assert finding_status(text) is None


def confirmed(e,a,kind='assertion',unresolved=False):
    classify(e,a,'auditor_resolution','mathematical_correctness')
    for item in a['findings']:
        item.update(auditor_status='CONFIRMED',scope='audited_theorem_validity',confirmation={
            'kind':kind,'unresolved_material_issue':unresolved,
            'rationale':'This synthetic assessment distinguishes a bounded assertion from an unresolved defect.',
            'remaining_gate':'technical_verification'})
    return a


def test_confirmation_is_not_automatic_resolution(env):
    p,aid,a=imported(env,[issue('Z9-F2 CONFIRMED — historical kernel evidence')])
    classify(env,a,'auditor_resolution','mathematical_correctness');a['findings'][0]['auditor_status']='CONFIRMED'
    assert p.evaluate(aid,a)['status']=='PENDING'
    confirmed(env,a,unresolved=True);assert p.evaluate(aid,a)['status']=='PENDING'
    confirmed(env,a,kind='evidence');d=p.evaluate(aid,a)
    assert d['status']=='PASSED' and d['findings'][0]['status']=='EVIDENCE_CONFIRMED'
    assert d['downstream_requirements']==['technical_verification']
    confirmed(env,a);assert p.evaluate(aid,a)['findings'][0]['status']=='SATISFIED'


@pytest.mark.parametrize('severity',['major','blocking','fatal'])
def test_unresolved_math_never_cleared_by_confirmation(env,severity):
    text='CONFIRMED — original mathematical gap remains'
    p,aid,a=(imported(env,obligations=[{'description':text,'severity':severity}]) if severity=='blocking'
             else imported(env,[issue(text,'logical_gap',severity)]))
    confirmed(env,a,unresolved=True)
    assert p.evaluate(aid,a)['status']=='PENDING'


def administrative(e,a,text):
    classify(e,a,'downstream_obligations','administrative_workflow')
    for item in a['findings']:
        item['downstream_scope']={'auditor_scope_quote':text,'complete_accounting':True,
         'no_material_defect':True,'obligations':[{
          'gate':'pi_approval','auditor_quote':'signed PI approval',
          'rationale':'The exact auditor statement limits this obligation to the downstream human signature.',
          'evidence':copy.deepcopy(item['evidence'])}],
         'segments':[{'start':0,'end':len(text),'gate':'pi_approval',
           'rationale':'The complete synthetic finding concerns the downstream signature only, not an unresolved proof defect.',
           'evidence':copy.deepcopy(item['evidence'])}]}
    return a


ADMIN='Downstream only: signed PI approval is still required; there is no mathematical defect in this finding.'


def test_explicit_scoped_blocking_administration_defers_without_approval(env):
    p,aid,a=imported(env,obligations=[{'description':ADMIN,'severity':'blocking'}])
    before=env.mem.external_audit(aid)['report'];administrative(env,a,ADMIN)
    d=p.register(aid,a)
    assert d['status']=='PASSED' and d['findings'][0]['status']=='DEFERRED'
    assert d['findings'][0]['original']['severity']=='blocking'
    assert d['downstream_requirements']==['pi_approval']
    assert env.mem.external_audit(aid)['report']==before
    assert env.mem.external_audit(aid)['overall_verdict']=='ISSUES_FOUND'
    assert not env.mem.decisions(env.lid)
    am=ApprovalManager(env.root,env.cfg,env.mem,specs=env.sm)
    assert am.valid_approval(env.lid)[0] is None
    with pytest.raises(ApprovalError):am.package(env.lid)


def test_mixed_downstream_gates_are_preserved_without_self_dependency(env):
    clauses=[('audit_assessment','Evaluate this report after import. '),
             ('technical_verification','Renew the certificate binding. '),
             ('pi_approval','Obtain signed PI approval. '),
             ('full_verification','Run approved full verification.')]
    text=''.join(s for _,s in clauses)
    env_text=text+' These are downstream requirements, not mathematical defects.'
    p,aid,a=imported(env,obligations=[{'description':env_text,'severity':'blocking'}])
    administrative(env,a,env_text);item=a['findings'][0];scope=item['downstream_scope']
    scope['obligations']=[];scope['segments']=[];start=0
    for gate,clause in clauses:
        evidence=copy.deepcopy(item['evidence'])
        why='This exact clause is assigned to its still-mandatory gate, never asserted to be completed.'
        scope['obligations'].append({'gate':gate,'auditor_quote':clause,'rationale':why,'evidence':evidence})
        scope['segments'].append({'start':start,'end':start+len(clause),'gate':gate,'rationale':why,'evidence':evidence})
        start+=len(clause)
    scope['segments'].append({'start':start,'end':len(env_text),'gate':'explanatory_context',
        'rationale':'The final sentence specifies administrative scope without asserting any gate has passed.',
        'evidence':copy.deepcopy(item['evidence'])})
    d=p.evaluate(aid,a)
    assert d['status']=='PASSED'
    assert set(d['downstream_requirements'])=={g for g,_ in clauses}
    assert d['findings'][0]['status']=='DEFERRED'
    assert not env.mem.decisions(env.lid)
    scope['segments'].pop(1)  # cannot silently omit the technical renewal clause
    assert p.evaluate(aid,a)['status']=='PENDING'


@pytest.mark.parametrize('change',['missing_scope','missing_accounting','unknown_gate','duplicate_gate',
 'missing_quote','missing_evidence','material','fatal','category','unknown_scope',
 'missing_segments','partial_segment','overlapping_segments','unknown_segment'])
def test_downstream_classification_requires_complete_bound_evidence(env,change):
    category='logical_gap' if change=='category' else 'other'
    severity='fatal' if change=='fatal' else 'major' if change=='category' else 'blocking'
    p,aid,a=(imported(env,obligations=[{'description':ADMIN,'severity':severity}]) if severity=='blocking'
             else imported(env,[issue(ADMIN,category,severity)]))
    administrative(env,a,ADMIN)
    item=a['findings'][0];scope=item['downstream_scope']
    if change=='missing_scope':del item['downstream_scope']
    elif change=='missing_accounting':scope['complete_accounting']=False
    elif change=='unknown_gate':scope['obligations'][0]['gate']='ignore_the_error'
    elif change=='duplicate_gate':scope['obligations']*=2
    elif change=='missing_quote':scope['auditor_scope_quote']='Not present in the report text at all'
    elif change=='missing_evidence':scope['obligations'][0]['evidence']=[]
    elif change=='material':item['material_impacts']['verification_integrity']=True
    elif change=='unknown_scope':item['scope']='unknown'
    elif change=='missing_segments':scope['segments']=[]
    elif change=='partial_segment':scope['segments'][0]['end']-=1
    elif change=='overlapping_segments':scope['segments']*=2
    elif change=='unknown_segment':scope['segments'][0]['gate']='ignore_proof_gap'
    assert p.evaluate(aid,a)['status']=='PENDING'


def test_confirmed_blocking_defect_not_waived(env):
    p,aid,a=imported(env,obligations=[{'description':'CONFIRMED — mathematical defect remains','severity':'blocking'}])
    confirmed(env,a)
    assert p.evaluate(aid,a)['status']=='PENDING'


@pytest.mark.parametrize('items',[
 [issue('X9 CONFIRMED — A'),issue('X9 CONFIRMED — B')],
 [issue('same unnumbered finding'),issue('same unnumbered finding')],
 [issue('L18--F11 CONFIRMED — malformed')],
 [issue('CONFIRMED / OPEN — ambiguous')],
])
def test_duplicate_or_malformed_records_rejected(env,items):
    p,aid,a=imported(env,items);confirmed(env,a)
    assert p.evaluate(aid,a)['status']=='PENDING'


def test_documentation_resolution_cannot_discharge_math(env):
    p,aid,a=imported(env,[issue('RESOLVED_DOCUMENTATION: notes repaired')])
    classify(env,a,'auditor_resolution','mathematical_correctness')
    a['findings'][0]['auditor_status']='RESOLVED_DOCUMENTATION'
    assert p.evaluate(aid,a)['status']=='PENDING'


@pytest.mark.parametrize('field',['assessment','entries','confirmation','evidence','scope','obligation','segment'])
def test_malformed_assessment_records_fail_closed(env,field):
    p,aid,a=imported(env,[issue('CONFIRMED — bounded mathematical assertion')])
    confirmed(env,a)
    if field=='assessment':a=[]
    elif field=='entries':a['findings']=['not a record']
    elif field=='confirmation':a['findings'][0]['confirmation']=[]
    elif field=='evidence':a['findings'][0]['evidence']=['not a record']
    else:
        administrative(env,a,'CONFIRMED — bounded mathematical assertion')
        if field=='scope':a['findings'][0]['downstream_scope']=[]
        elif field=='obligation':a['findings'][0]['downstream_scope']['obligations']=['bad']
        else:a['findings'][0]['downstream_scope']['segments']=['bad']
    assert p.evaluate(aid,a)['status']=='PENDING'


def test_superseded_certificate_cannot_invalidate_current_records(e,monkeypatch):
    v=engine(e);v.verify(e.lid)
    # New review metadata creates a distinct current input; both rows stay historical facts.
    e.mem.add_review(e.lid,1,{'verdict':'VALID','summary':'Synthetic additional review',
       'issues':[],'reformulates_target':False,'counterexamples':[],'lean_notes':''})
    v.verify(e.lid,fresh=True)
    rows=e.mem._all('SELECT * FROM technical_certificates')
    calls=[];monkeypatch.setattr(e.mem,'invalidate_records',lambda *args,**kw:calls.append((args,kw)))
    assert v.refresh()==[] and calls==[]
    assert e.mem._all('SELECT * FROM technical_certificates')==rows


@pytest.mark.parametrize('change,category',[
 ('source','mathematical_sources'),('review','review_metadata'),
 ('policy','verification_policy'),('infra','infrastructure_authorization'),
])
def test_current_invalidation_preserves_immutable_certificates(e,monkeypatch,change,category):
    v=engine(e);v.verify(e.lid)
    rows=e.mem._all('SELECT * FROM technical_certificates');row=rows[-1]
    if change=='source':(e.root/'HQResearch/L0001.lean').write_text('changed synthetic proof')
    else:
        old=v.inputs;updated=old(e.lid)
        if change=='review':updated['reviews']=[]
        elif change=='policy':updated['proof_audit_policy']={'version':'new synthetic policy'}
        else:updated['infra']='INFRA-new'
        monkeypatch.setattr(v,'inputs',lambda lid:updated)
    calls=[];monkeypatch.setattr(e.mem,'invalidate_records',lambda *args,**kw:calls.append((args,kw)))
    assert category in {x['category'] for x in v.binding_changes(row)}
    assert v.current(e.lid) is None and e.lid in v.refresh() and calls
    assert e.mem._all('SELECT * FROM technical_certificates')==rows


def test_dependency_metadata_distinguished_from_math(e,monkeypatch):
    v=engine(e);v.verify(e.lid);row=e.mem._all('SELECT * FROM technical_certificates')[-1]
    changed=v.inputs(e.lid);changed['dependencies'][e.lid]['audits'].append({'audit_id':'synthetic'})
    monkeypatch.setattr(v,'inputs',lambda lid:changed)
    assert 'review_metadata' in {x['category'] for x in v.binding_changes(row)}
    changed['dependencies'][e.lid]['spec_sha256']='changed mathematical statement'
    assert 'mathematical_dependencies' in {x['category'] for x in v.binding_changes(row)}
