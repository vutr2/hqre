"""One human SSH signature over a finite, exact set of versioned packages."""
import json
import secrets
from pathlib import Path
from core.approval import ApprovalError, NS_APPROVAL, package_sha
from core.external_audit import canonical
from core.memory import _now


class BatchApproval:
    def __init__(self, approvals):
        self.am=approvals;self.mem=approvals.memory

    @staticmethod
    def message(digest):
        return f'HQ-HUMAN-BATCH v1\nnamespace: {NS_APPROVAL}\nexact-packages-sha256: {digest}\n'

    def prepare(self,lids):
        lids=sorted(set(lids))
        if not lids:raise ApprovalError('empty batch')
        packages=[self.am.package(lid) for lid in lids]
        package={'schema':'hq-approval-batch/1','packages':packages,
                 'scope':'exact listed revisions and artifact hashes only; no future theorems'}
        digest=package_sha(package);bid='BATCH-'+digest[:16]+'-'+secrets.token_hex(3)
        msg=self.message(digest)
        self.mem._exec('INSERT INTO approval_batches (batch_id,package,package_sha256,message,created_at) VALUES (?,?,?,?,?)',
                      (bid,canonical(package),digest,msg,_now()))
        return self.inspect(bid)

    def inspect(self,bid):
        row=self.mem._one('SELECT * FROM approval_batches WHERE batch_id=?',(bid,))
        if not row:raise ApprovalError('unknown batch '+bid)
        package=json.loads(row['package'])
        if package_sha(package)!=row['package_sha256'] or self.message(row['package_sha256'])!=row['message']:
            raise ApprovalError('batch integrity failure')
        changes=[]
        for p in package['packages']:
            try:now=self.am.package(p['lemma_id'],p['revision'])
            except ApprovalError as exc:changes.append(str(exc));continue
            if package_sha(now)!=package_sha(p):changes.append(p['lemma_id']+': signed scope artifacts changed')
        out=self.am.state_dir('batches')
        (out/(bid+'.json')).write_text(json.dumps(package,indent=2,ensure_ascii=False)+'\n')
        (out/(bid+'.message.txt')).write_text(row['message'])
        report='Exact human approval batch '+bid+'\nSHA-256 '+row['package_sha256']+'\n'
        report+='\n'.join(f"{p['lemma_id']} r{p['revision']} {p['title']}\n  frozen={p['frozen_spec']['sha256']}\n  proof={p['candidate_proof_source']['sha256']}" for p in package['packages'])
        report+='\nChanges: '+('; '.join(changes) or 'none')+'\nSignature: '+('present (must reverify)' if row['signature'] else 'not signed')+'\n'
        (out/(bid+'.txt')).write_text(report)
        return {'batch_id':bid,'package_sha256':row['package_sha256'],'report':str(out/(bid+'.txt')),
                'message_file':str(out/(bid+'.message.txt')),'changes':changes,'packages':package['packages']}

    def sign(self,bid,signature=None,key=None):
        view=self.inspect(bid)
        if view['changes']:raise ApprovalError('batch stale: '+'; '.join(view['changes']))
        okay,problems=self.am.infra_signed_ok()
        if not okay:raise ApprovalError('signed infrastructure authorization required: '+'; '.join(problems))
        row=self.mem._one('SELECT * FROM approval_batches WHERE batch_id=?',(bid,))
        if row['signature']:raise ApprovalError('batch already signed; prepare a new batch')
        sig=signature if signature is not None else self.am.anchor.sign(row['message'],NS_APPROVAL,key)
        v=self.am.anchor.verify(row['message'],sig,NS_APPROVAL)
        if not v['ok']:raise ApprovalError('unauthorized batch signature')
        self.mem._exec('UPDATE approval_batches SET signature=?,signer=?,signer_fingerprint=?,signed_at=? WHERE batch_id=?',
                      (sig,v['principal'],v['fingerprint'],_now(),bid))
        self.am.generate_challenge()
        return {'batch_id':bid,'signed':True,'signer':v['principal'],'package_sha256':row['package_sha256']}

    def valid(self,lid,pkg_now=None):
        rows=self.mem._all('SELECT * FROM approval_batches WHERE signature IS NOT NULL ORDER BY signed_at DESC,rowid DESC')
        for row in rows:
            package=json.loads(row['package'])
            members=[p for p in package.get('packages',[]) if p['lemma_id']==lid]
            if not members:continue
            last=self.am._latest(lid,('APPROVE','REJECT'))
            if last and last['created_at']>=row['signed_at']:
                return None,['a newer individual human decision supersedes this batch']
            if package_sha(package)!=row['package_sha256'] or self.message(row['package_sha256'])!=row['message']:
                return None,['batch package/message integrity failure']
            v=self.am.anchor.verify(row['message'],row['signature'],NS_APPROVAL)
            if not v['ok']:return None,['invalid batch signature']
            try:now=pkg_now or self.am.package(lid)
            except ApprovalError as exc:return None,[str(exc)]
            if package_sha(now)!=package_sha(members[0]):return None,['approved batch member artifacts changed']
            good,problems=self.am.infra_signed_ok()
            if not good:return None,problems
            return {'decision_id':row['batch_id'],'lemma_id':lid,'revision':members[0]['revision'],
                    'signer':v['principal'],'signer_fingerprint':v['fingerprint'],'decision':'APPROVE',
                    'package':canonical(members[0]),'package_sha256':package_sha(members[0]),'created_at':row['signed_at']},[]
        return None,['no valid batch approval']

    def member_ids(self):
        return {p['lemma_id'] for row in self.mem._all('SELECT package FROM approval_batches WHERE signature IS NOT NULL')
                for p in json.loads(row['package']).get('packages',[])}
