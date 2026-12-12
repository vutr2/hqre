"""Finding-aware proof audit decisions, separate from immutable external verdicts.

Classifications are explicit researcher assessments, NOT auditor or PI decisions.
The evaluator checks their coverage, evidence and bindings; it does not pretend
that software can infer mathematical meaning from arbitrary prose. Unknown or
unsupported classifications fail closed. Technical and human gates stay separate.
"""
from __future__ import annotations

import json
import re
from pathlib import Path

from core.external_audit import (AuditError, REPORT_SCHEMA, canonical, sha256_file,
                                 sha256_text)
from core.protocol import validate

VERSION = 'proof-audit-findings/2'
# Version includes the executable policy, so changing a rule invalidates assessments.
def policy_version():
    return VERSION + ':' + sha256_file(Path(__file__))


RULES = {
    'auditor_resolution': {'mathematical_correctness', 'formal_specification', 'lean_correctness',
                           'dependency_integrity', 'documentation', 'review_scope',
                           'technical_verification', 'audit_integrity', 'reproducibility'},
    'downstream_obligations': {'administrative_workflow'},
    'downstream_pi_approval': {'pi_approval'},
    'optional_expert_review': {'expert_review'},
    'scientific_novelty': {'novelty'},
    'downstream_research': {'downstream_obligation'},
    'non_material_documentation': {'documentation'},
    'current_adversarial_review': {'adversarial_review'},
    'blocking': {'mathematical_correctness', 'formal_specification', 'lean_correctness',
                 'dependency_integrity', 'documentation', 'technical_evidence',
                 'technical_verification', 'audit_integrity', 'reproducibility', 'unknown'},
}
DOWNSTREAM_GATES = {'audit_assessment', 'technical_verification', 'pi_approval', 'full_verification'}
MATERIAL = ('mathematical_meaning', 'reproducibility', 'provenance', 'verification_integrity')
ARRAYS = ('/independent_specification/specification_issues', '/proof_audit/issues',
          '/lean_audit/issues', '/unresolved_obligations',
          '/comparison_with_internal_review/agreements', '/comparison_with_internal_review/disagreements')


def at_pointer(obj, pointer):
    for key in pointer.strip('/').split('/'):
        obj = obj[int(key)] if isinstance(obj, list) else obj[key]
    return obj


def findings(report):
    """Cover every structured finding/obligation and review comparison, even positive notes."""
    return {f'{path}/{i}': value for path in ARRAYS
            for i, value in enumerate(at_pointer(report, path))}


FINDING_ID = r'[A-Z]+\d+(?:-[A-Z]+\d+)*'
STATUS_HEADER = re.compile(
    rf'^(?:RESPONSE[ \t]+)?(?:(?P<ids>{FINDING_ID}(?:/{FINDING_ID})*)'
    r'[ \t]+(?:[—–:-][ \t]+)?)?'
    r'(?P<status>RESOLVED_DOCUMENTATION|PARTIALLY_RESOLVED|RESOLVED|CONFIRMED|'
    r'ACCEPTED|CLARIFIED|AGREES|OPEN|INFORMATIONAL)'
    r'(?=$|[ \t]*(?:[—–:.(]|$)|[ \t]+(?:AND EXPANDED\.|with[ \t]))')


def finding_status(text):
    """Parse a single anchored assertion, never infer resolution from keywords."""
    if not isinstance(text, str):
        return None
    match = STATUS_HEADER.match(text)
    if not match:
        return None
    ids = (match['ids'] or '').split('/') if match['ids'] else []
    if len(ids) != len(set(ids)):
        return None
    tail = text[match.end():].lstrip(' \t—–:')
    if re.match(r'(?:NOT\b|UNRESOLVED\b|OPEN\b|PARTIALLY_RESOLVED\b|'
                r'RESOLVED\b|CONFIRMED\b|ACCEPTED\b|CLARIFIED\b|AGREES\b)', tail):
        return None
    if any(STATUS_HEADER.match(line.strip()) for line in text.splitlines()[1:] if line.strip()):
        return None  # multiple/conflicting records packed into one field
    return {'ids': ids, 'status': match['status']}


def explicit_resolution(text):
    parsed = finding_status(text)
    return (parsed['status'] if parsed and parsed['status'] in
            {'RESOLVED', 'RESOLVED_DOCUMENTATION', 'CONFIRMED', 'ACCEPTED', 'CLARIFIED', 'AGREES'}
            else None)


class ProofAuditPolicy:
    def __init__(self, root, cfg, memory):
        self.root, self.cfg, self.memory = Path(root).resolve(), cfg, memory
        from core.external_audit import ExternalAuditManager
        self.ext = ExternalAuditManager(self.root, cfg, memory, knowledge=None)

    def path(self, row):
        # row identities come from the validated official audit registry, never a path argument.
        from core.external_audit import AUDIT_ID_RE, LEMMA_RE
        if not AUDIT_ID_RE.fullmatch(row['audit_id']) or not LEMMA_RE.fullmatch(row['lemma_id']):
            raise AuditError('invalid registered audit identity')
        return self.root/'audits'/row['lemma_id']/'proof_audit_assessments'/f"{row['audit_id']}.json"

    def context(self, row):
        from core.verification_engine import VerificationEngine
        engine = VerificationEngine(self.root, self.cfg, self.memory)
        lid = row['lemma_id']; lemma = self.memory.get_lemma(lid)
        revision = self.memory.latest_revision(lid)
        spec = self.memory.active_spec(lid)
        if not lemma or not revision or not spec:
            raise AuditError('current lemma, revision and frozen specification required')
        path = engine.specs.candidate_path(lemma)
        if not path:
            raise AuditError('complete candidate source required')
        sources = engine.sources(path)
        dependencies = {}
        for dep in engine.closure(lid):
            obj = self.memory.get_lemma(dep)
            rev = self.memory.latest_revision(dep) if obj else None
            sp = self.memory.active_spec(dep) if obj else None
            dependencies[dep] = ({'revision': rev['revision'] if rev else None,
                                  'proposal': rev['proposal'] if rev else None,
                                  'theorems': obj.get('lean_theorems'),
                                  'spec_sha256': sp['sha256'] if sp else None}
                                 if obj else self.memory.get_obligation(dep))
            if obj and engine.specs.candidate_path(obj):
                sources.update(engine.sources(engine.specs.candidate_path(obj)))
        pins = {p: sha256_file(self.root/p) for p in ('lean-toolchain', 'lake-manifest.json')
                if (self.root/p).is_file()}
        return {'lemma_id': lid, 'revision': revision['revision'], 'spec_sha256': spec['sha256'],
                'candidate_names': json.loads(lemma.get('lean_theorems') or '[]'),
                'sources': sources, 'dependencies_sha256': sha256_text(canonical(dependencies)),
                'environment': engine.specs.environment(), 'pins': pins,
                'library_checkout': engine.library_checkout()}

    def load_audit(self, audit_id):
        row = self.memory.external_audit(audit_id)
        if not row or (row.get('kind') or 'PROOF_AUDIT') != 'PROOF_AUDIT' or row['status'] != 'IMPORTED':
            raise AuditError('a current officially imported PROOF_AUDIT is required')
        self.ext._verify_snapshot(row)
        revision, proposal = self.ext.latest_revision(row['lemma_id'])
        if revision != row['revision']:
            raise AuditError('audited theorem revision is stale')
        old = json.loads(row['source_hashes'])
        now = self.ext._source_hashes(row['lemma_id'], revision, proposal)
        changed = [k for k in old if old[k] != now.get(k)]
        challenge = self.cfg['lean']['challenge_file']
        if challenge in changed:
            # Signed approvals append generated specification regions downstream.
            # They are NEVER candidate imports. Bind the approved base as the
            # existing infrastructure signature does; ApprovalManager separately
            # verifies every generated byte/signature before promotion.
            from core.approval import split_challenge
            audited = Path(row['workspace'])/row['snapshot_path']/'1_specification'/Path(challenge).name
            current = self.root/challenge
            if audited.is_file() and current.is_file() and split_challenge(audited.read_text())[0] == split_challenge(current.read_text())[0]:
                changed.remove(challenge)
        if changed:
            raise AuditError('audited sources changed: '+', '.join(changed))
        p = Path(row['workspace'])/row['report_path']
        if p.is_symlink() or not p.is_file() or sha256_file(p) != row['report_sha256']:
            raise AuditError('report integrity failure')
        report = json.loads(p.read_text()); validate(report, REPORT_SCHEMA)
        if report != json.loads(row['report']):
            raise AuditError('report differs from registered JSON')
        for key in ('audit_id', 'lemma_id', 'revision', 'snapshot_hash', 'overall_verdict'):
            if report[key] != row[key]:
                raise AuditError('report identity mismatch: '+key)
        if self.ext._consistency(report):
            raise AuditError(self.ext._consistency(report))
        context = self.context(row)
        snap_hashes = {item['sha256'] for item in json.loads(row['manifest']).values()}
        if any(h not in snap_hashes for h in context['sources'].values()):
            raise AuditError('current source/dependency absent from audited snapshot')
        frozen = Path(row['workspace'])/row['snapshot_path']/'1_specification/frozen_specification.json'
        if not frozen.is_file() or json.loads(frozen.read_text())['spec_sha256'] != context['spec_sha256']:
            raise AuditError('audited frozen specification mismatch')
        return row, report, context

    def template(self, audit_id):
        row, report, context = self.load_audit(audit_id)
        return {'schema_version': VERSION, 'policy_version': policy_version(),
                'audit_id': audit_id, 'report_sha256': row['report_sha256'],
                'lemma_id': row['lemma_id'], 'revision': row['revision'],
                'context': context, 'dependency_evidence': None, 'findings': [
                    {'pointer': ptr, 'finding_sha256': sha256_text(canonical(item)),
                     'finding_ids': [], 'dimension': 'unknown', 'rule': 'blocking',
                     'scope': 'unknown', 'rationale': '', 'evidence': []}
                    for ptr, item in findings(report).items()]}

    def _evidence(self, evidence, context):
        checked = []
        if not isinstance(evidence, list) or not all(isinstance(item, dict) for item in evidence):
            raise AuditError('evidence must be a list of structured records')
        for item in evidence:
            if item.get('kind') == 'file':
                rel = item.get('path', ''); p = self.root/rel
                if not rel or Path(rel).is_absolute() or '..' in Path(rel).parts or p.is_symlink() or not p.resolve().is_relative_to(self.root):
                    raise AuditError('evidence path must be an internal regular file')
                if not p.is_file() or p.stat().st_size > 1_000_000 or sha256_file(p) != item.get('sha256'):
                    raise AuditError('missing/stale/oversized evidence: '+rel)
                quote = item.get('quote')
                if not isinstance(quote, str) or not quote.strip() or quote not in p.read_text():
                    raise AuditError('evidence quote does not match: '+rel)
                checked.append(dict(item, audited_source=rel in context['sources']))
            elif item.get('kind') == 'review':
                reviews = self.memory.reviews(context['lemma_id'])
                review = next((r for r in reviews if r['id'] == item.get('id')), None)
                if not review or review['revision'] != context['revision'] or review['verdict'] != 'VALID' or sha256_text(canonical(review)) != item.get('sha256'):
                    raise AuditError('current revision VALID review evidence missing or changed')
                checked.append(item)
            else:
                raise AuditError('unknown evidence kind')
        if not checked or not any(x.get('audited_source') for x in checked):
            raise AuditError('finding needs evidence anchored in the audited mathematical source')
        return checked

    def _downstream(self, entry, text, context):
        """Validate an explicit scope assessment; never waive a material defect.

        These are recorded researcher judgements supported by exact auditor quotes,
        not an automatic interpretation of prose or a claim that a gate has passed.
        """
        scope = entry.get('downstream_scope', {})
        if not isinstance(scope, dict):
            raise AuditError('downstream scope must be a structured record')
        quote = scope.get('auditor_scope_quote')
        if (not isinstance(quote, str) or len(quote.strip()) < 20 or quote not in text or
                scope.get('complete_accounting') is not True or
                scope.get('no_material_defect') is not True):
            raise AuditError('explicit auditor-supported downstream scope and complete accounting required')
        obligations = scope.get('obligations')
        if not isinstance(obligations, list) or not obligations:
            raise AuditError('each downstream obligation must retain its own gate')
        gates = set()
        for obligation in obligations:
            if not isinstance(obligation, dict):
                raise AuditError('malformed downstream obligation')
            gate = obligation.get('gate'); excerpt = obligation.get('auditor_quote')
            rationale = obligation.get('rationale')
            if gate not in DOWNSTREAM_GATES or gate in gates:
                raise AuditError('unknown or duplicate downstream gate')
            if (not isinstance(excerpt, str) or len(excerpt.strip()) < 8 or excerpt not in text or
                    not isinstance(rationale, str) or len(rationale.strip()) < 40):
                raise AuditError('every downstream obligation needs an exact quote and justification')
            self._evidence(obligation.get('evidence', []), context)
            gates.add(gate)
        # Account for the entire original item, not just a convenient PI phrase
        # inside a mixed mathematical/administrative obligation.
        segments = scope.get('segments')
        if not isinstance(segments, list) or not segments:
            raise AuditError('full original finding scope coverage required')
        end = 0; covered = set()
        for segment in segments:
            if not isinstance(segment, dict):
                raise AuditError('malformed downstream scope segment')
            start, stop, gate = segment.get('start'), segment.get('end'), segment.get('gate')
            if (type(start) is not int or type(stop) is not int or start != end or
                    not start < stop <= len(text) or gate not in gates | {'explanatory_context'}):
                raise AuditError('missing, overlapping or unknown downstream scope segment')
            rationale = segment.get('rationale')
            if not isinstance(rationale, str) or len(rationale.strip()) < 40:
                raise AuditError('every original scope segment needs a justification')
            self._evidence(segment.get('evidence', []), context)
            if gate != 'explanatory_context':covered.add(gate)
            end = stop
        if end != len(text) or covered != gates:
            raise AuditError('incomplete original finding or downstream gate coverage')
        return sorted(gates)

    def evaluate(self, audit_id, assessment=None):
        from core.spec_audit import SpecError
        result = {'audit_id': audit_id, 'policy_version': policy_version(), 'status': 'PENDING',
                  'findings': [], 'blocking': [], 'downstream_requirements': [],
                  'human_approval': 'SEPARATE_REQUIRED_GATE'}
        try:
            row, report, context = self.load_audit(audit_id)
            result.update(lemma_id=row['lemma_id'], revision=row['revision'],
                          report_sha256=row['report_sha256'], context_sha256=sha256_text(canonical(context)),
                          external_overall_verdict=report['overall_verdict'], proof_verdict=report['proof_audit']['verdict'])
            if assessment is None:
                p = self.path(row)
                if not p.is_file() or p.is_symlink():
                    raise AuditError('explicit finding assessment missing')
                assessment = json.loads(p.read_text())
            result['assessment_sha256'] = sha256_text(canonical(assessment))
            if not isinstance(assessment, dict):
                raise AuditError('assessment must be a structured record')
            expected = {'schema_version': VERSION, 'policy_version': policy_version(), 'audit_id': audit_id,
                        'report_sha256': row['report_sha256'], 'lemma_id': row['lemma_id'],
                        'revision': row['revision'], 'context': context}
            if any(assessment.get(k) != v for k,v in expected.items()):
                raise AuditError('assessment audit/hash/policy/revision/dependency binding mismatch')
            # A current checkout alone does not show what the external auditor saw.
            # Require an exact library/dependency record inside its sealed snapshot.
            dep = assessment.get('dependency_evidence')
            if not isinstance(dep, dict):
                raise AuditError('audited library dependency evidence missing')
            rel = dep.get('snapshot_path', '')
            manifest = json.loads(row['manifest'])
            if not rel or rel not in manifest:
                raise AuditError('library evidence must belong to the audited snapshot')
            depfile = Path(row['workspace'])/row['snapshot_path']/rel
            if depfile.stat().st_size > 1_000_000:
                raise AuditError('oversized library dependency evidence')
            document = json.loads(depfile.read_text())
            archived = at_pointer(document, dep['pointer']) if dep.get('pointer') else document
            if archived != context['library_checkout']:
                raise AuditError('audited library dependency versions differ from the current checkout')
            # Packages may carry environment pins as hashes in a sealed technical
            # record instead of duplicating the original files. Both require exact
            # snapshot-bound evidence; an unsealed current assertion is insufficient.
            archived_pins = at_pointer(document, dep['pins_pointer']) if dep.get('pins_pointer') else {}
            snap_hashes = {item['sha256'] for item in manifest.values()}
            if any(h not in snap_hashes and archived_pins.get(name) != h
                   for name, h in context['pins'].items()):
                raise AuditError('environment pins do not match audited snapshot evidence')
            items = findings(report); entries = assessment.get('findings', [])
            if (not isinstance(entries, list) or not all(isinstance(x, dict) for x in entries) or
                    len(entries) != len(items) or {x.get('pointer') for x in entries} != set(items)):
                raise AuditError('every finding, obligation and review comparison must be classified exactly once')
            identities, records = set(), set()
            for original in items.values():
                text = original['description'] if isinstance(original, dict) else original
                digest = sha256_text(canonical(original))
                if digest in records:
                    raise AuditError('duplicated auditor finding record')
                records.add(digest)
                parsed = finding_status(text)
                header_like = re.match(
                    r'^(?:RESPONSE[ \t]+)?(?:[A-Z][A-Z0-9/-]*[ \t]+(?:[—–:-][ \t]+)?)?'
                    r'(?:RESOLVED|CONFIRMED|ACCEPTED|CLARIFIED|AGREES|OPEN|PARTIALLY_RESOLVED|INFORMATIONAL)\b', text)
                if header_like and parsed is None:
                    raise AuditError('malformed or ambiguous auditor status record')
                if parsed and parsed['ids']:
                    primary = parsed['ids'][0]
                    if primary in identities:
                        raise AuditError('duplicated or conflicting auditor finding identity: '+primary)
                    identities.add(primary)
            if report['proof_audit']['verdict'] != 'VALID' or report['proof_audit']['counterexamples']:
                result['blocking'].append('proof verdict is not VALID or counterexamples remain')
            if report['overall_verdict'] not in ('NO_ISSUES_FOUND', 'ISSUES_FOUND'):
                result['blocking'].append('fatal or inconclusive overall audit')
            if report['independent_specification']['matches_frozen_claim'] != 'yes' or not report['lean_audit']['applicable'] or report['lean_audit']['statement_matches_claim'] != 'yes':
                result['blocking'].append('specification/formal correspondence not confirmed')
            if not all(report['independent_specification'][k] for k in ('written_before_reading_proof','written_before_reading_internal_review')):
                result['blocking'].append('independent audit order not confirmed')
            for entry in entries:
                ptr = entry['pointer']; original = items[ptr]
                item = dict(original=original, **entry, status='BLOCKED')
                try:
                    if entry.get('finding_sha256') != sha256_text(canonical(original)):
                        raise AuditError('finding hash mismatch')
                    rule = entry.get('rule'); dimension = entry.get('dimension')
                    if rule not in RULES or dimension not in RULES[rule] or rule == 'blocking':
                        raise AuditError('unknown, ambiguous, unclassified or blocking finding')
                    if entry.get('scope') not in ('audited_theorem_validity','outside_theorem_validity'):
                        raise AuditError('finding scope is unknown or ambiguous')
                    if not isinstance(entry.get('rationale'),str) or len(entry['rationale'].strip()) < 40:
                        raise AuditError('explicit evidence-supported rationale required')
                    severity = original.get('severity') if isinstance(original, dict) else None
                    category = original.get('category', 'other') if isinstance(original, dict) else 'other'
                    text = original['description'] if isinstance(original,dict) else original
                    if severity == 'fatal' or (severity == 'blocking' and rule != 'downstream_obligations'):
                        raise AuditError('auditor fatal/blocking finding cannot be waived')
                    checked = self._evidence(entry.get('evidence', []), context)
                    state = 'NON_BLOCKING'
                    if rule == 'auditor_resolution':
                        status = explicit_resolution(text)
                        if not status or entry.get('auditor_status') != status:
                            raise AuditError('no matching explicit auditor resolution/confirmation')
                        if status == 'RESOLVED_DOCUMENTATION' and dimension != 'documentation':
                            raise AuditError('documentation resolution is not mathematical resolution')
                        state = 'SATISFIED'
                        if status == 'CONFIRMED':
                            confirmation = entry.get('confirmation', {})
                            if not isinstance(confirmation, dict):
                                raise AuditError('confirmation scope must be a structured record')
                            kind = confirmation.get('kind')
                            rationale = confirmation.get('rationale')
                            if (kind not in ('assertion', 'evidence', 'issue_resolution') or
                                    confirmation.get('unresolved_material_issue') is not False or
                                    not isinstance(rationale, str) or len(rationale.strip()) < 40):
                                raise AuditError('CONFIRMED requires explicit scope; unresolved issues remain blocking')
                            if kind == 'evidence':
                                gate = confirmation.get('remaining_gate')
                                if gate not in DOWNSTREAM_GATES:
                                    raise AuditError('evidence confirmation must preserve its remaining verification gate')
                                state = 'EVIDENCE_CONFIRMED'
                                result['downstream_requirements'].append(gate)
                    else:
                        if category != 'other':
                            raise AuditError('mathematical/specification category cannot be relabelled outside scope')
                        if entry.get('scope') != 'outside_theorem_validity':
                            raise AuditError('outside-validity scope not established')
                        impacts = entry.get('material_impacts')
                        if not isinstance(impacts,dict) or set(impacts) != set(MATERIAL) or any(v is not False for v in impacts.values()):
                            raise AuditError('material or insufficiently assessed finding remains blocking')
                        if rule == 'current_adversarial_review' and not any(x.get('kind')=='review' for x in checked):
                            raise AuditError('adversarial-review finding requires current VALID review evidence')
                        if rule == 'current_adversarial_review':
                            state = 'SATISFIED'
                        if rule == 'downstream_obligations':
                            gates = self._downstream(entry, text, context)
                            result['downstream_requirements'].extend(gates)
                            item['deferred_to'] = gates
                            state = 'DEFERRED'  # original blocking severity is preserved, not resolved
                    item.update(status=state, checked_evidence=checked,
                                auditor_classification={'severity':severity,'category':category},
                                internal_classification={'dimension':dimension,'rule':rule,'scope':entry['scope']})
                except (AuditError,ValueError,KeyError,TypeError,OSError) as exc:
                    item['reason'] = str(exc); result['blocking'].append(ptr+': '+str(exc))
                result['findings'].append(item)
            result['downstream_requirements'] = sorted(set(result['downstream_requirements']))
            result['status'] = 'PASSED' if not result['blocking'] else 'PENDING'
        except (AuditError,SpecError,ValueError,KeyError,TypeError,OSError) as exc:
            result['blocking'].append(str(exc))
        return result

    def for_lemma(self, lid):
        audits = [a for a in self.memory.external_audits(lid) if (a.get('kind') or 'PROOF_AUDIT')=='PROOF_AUDIT']
        if not audits:
            return {'status':'PENDING','policy_version':policy_version(),'blocking':['no proof audit']}
        # Never cherry-pick an older favourable audit over a later adverse/pending one.
        return self.evaluate(audits[-1]['audit_id'])

    def register(self, audit_id, assessment):
        row, _, _ = self.load_audit(audit_id)
        decision = self.evaluate(audit_id, assessment)
        if 'assessment_sha256' not in decision or any('binding mismatch' in b for b in decision['blocking']):
            raise AuditError('; '.join(decision['blocking']))
        p = self.path(row); p.parent.mkdir(parents=True,exist_ok=True)
        if p.exists() and json.loads(p.read_text()) != assessment:
            archive = p.parent/'history'/f'{audit_id}-{sha256_file(p)}.json'
            archive.parent.mkdir(exist_ok=True)
            archive.write_bytes(p.read_bytes())
        p.write_text(json.dumps(assessment,ensure_ascii=False,indent=2)+'\n')
        p.with_suffix('.decision.json').write_text(json.dumps(decision,ensure_ascii=False,indent=2)+'\n')
        self.memory.audit_event(audit_id,'proof_gate_assessed',
                                {'policy_version':policy_version(),'assessment_sha256':decision['assessment_sha256'],
                                 'derived_status':decision['status'],'external_verdict_unchanged':True})
        return decision
