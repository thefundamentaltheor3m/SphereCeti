"""Observation eligibility and API provenance regressions; no provider or write calls."""
from copy import deepcopy
from dataclasses import replace
import json
from pathlib import Path
import subprocess
import sys
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools/project'))
from sphereceti.config import parse_policy, parse_project, resource_text
from sphereceti.merge_checks import assess_checks, parse_checks, WORKFLOW
from sphereceti import controller_halt
from sphereceti.merge_observation import (GATES, LONGEST_WAIT, Changed, Reader, Unreadable, decide, decision_facts,
                                          observe, relevant_comment, required_contexts)
from sphereceti.review_post import GitHub, ReadFailure
from sphereceti.review_records import RecordError, assess_records
from test_review_records import result, comment, REPO


def evidence():
    context = result(); context['base'] = context['diff_base'] = context['tooling']
    policy = replace(parse_policy(resource_text('automation.toml')), mathematical_paths=('SphereCeti/Math',),
                     authorized_reviewers=('user:7',))
    scope = {k:context[k] for k in ('repository','head','base','diff_base','dependency_digest','tooling')}
    scope.update(scope='mathematical', config_attested=True)
    pr = {'number':1, 'state':'open', 'draft':False, 'merged':False, 'mergeable':True, 'mergeable_state':'clean',
          'head':{'sha':context['head'],'repo':{'full_name':REPO}}, 'base':{'sha':context['base'],'ref':'main','repo':{'full_name':REPO}},
          'user':{'id':99},'title':'Math', 'body':''}
    settings = {'schema_version':1,'workflow_id':71,'status_creator_ids':[42]}
    statuses = [{'id':i,'context':name,'state':'success','creator':{'id':42,'type':'Bot'},
                 'description':f"Approved tooling build: success; tooling {context['tooling']}"
                               if name == 'trusted-build' else 'Scope: mathematical; no merge authorization',
                 'url':f'https://api.github.com/repos/{REPO}/statuses/{context["head"]}',
                 'target_url':f'https://github.com/{REPO}/actions/runs/100/attempts/1',
                 'created_at':'2026-09-12T10:01:00Z'} for i,name in enumerate(('trusted-build','trusted-scope'),1)]
    run = {'id':100,'run_attempt':1,'workflow_id':71,'path':WORKFLOW,'event':'pull_request_target',
           'status':'completed','conclusion':'success','head_sha':context['head'],
           'repository':{'full_name':REPO},'head_repository':{'full_name':REPO},'pull_requests':[{'number':1,'head':pr['head'],'base':pr['base']}]}
    jobs = [{'id':i,'name':name,'run_id':100,'run_attempt':1,'status':'completed','conclusion':'success',
             'started_at':'2026-09-12T10:00:00Z','completed_at':'2026-09-12T10:02:00Z'}
            for i,name in enumerate(('candidate','status'),1)]
    return context,policy,scope,pr,settings,statuses,run,jobs


class DecisionTests(unittest.TestCase):
    def setUp(self):
        self.context,self.policy,self.scope,self.pr,self.settings,self.statuses,self.run,self.jobs=evidence()

    def decision(self, comments=None):
        if comments is None: comments=[comment(self.context)[0]]
        review=assess_records(comments,self.context,self.policy,lambda rev:rev==self.context['tooling'],99)
        checks=assess_checks(self.statuses,self.run,self.jobs,{**self.context,'head_repository':REPO},self.settings)
        return decide(self.context,self.scope,review,checks,self.pr,self.policy,current_main=self.context['tooling'])

    def test_future_mathematical_fixture_is_eligible_but_never_action_authority(self):
        answer=self.decision()
        self.assertEqual(answer['eligibility'],'eligible',answer)
        self.assertFalse(answer['merge_eligible']);self.assertFalse(answer['merge_allowed'])
        self.policy=replace(self.policy,merging=True)
        self.assertFalse(self.decision()['merge_allowed'])

    def test_real_empty_allowlist_and_protected_scope_require_human(self):
        for field in ('empty','protected'):
            with self.subTest(field=field):
                if field=='empty':self.policy=replace(self.policy,mathematical_paths=())
                else:self.scope['scope']='human_review'
                self.assertEqual(self.decision()['eligibility'],'human_review')

    def test_record_authentication_and_contests_are_reused(self):
        self.assertEqual(self.decision([])['eligibility'],'blocked')
        self.assertEqual(self.decision([comment(self.context,actor=900)[0]])['eligibility'],'blocked')
        stale={**self.context,'base':'4'*40}
        self.assertEqual(self.decision([comment(stale)[0]])['eligibility'],'blocked')
        for change in ({'execution_mode':'shadow'},{'completion':'partial'},{'missing_context':['roadmap']}):
            with self.subTest(change=change):
                self.assertEqual(self.decision([comment({**self.context,**change})[0]])['eligibility'],'blocked')
        c,r=comment(self.context)
        contest={'id':11,'user':{'type':'User','id':99},'issue_url':c['issue_url'],
                 'created_at':c['created_at'],'updated_at':c['updated_at'],
                 'body':'<!--sphereceti-contest:v1 '+json.dumps({'comment':10,'record':r['record_id'],'rubric':'correctness'})+'-->\nChallenge'}
        self.assertEqual(self.decision([c,contest])['eligibility'],'blocked')

    def test_current_pr_state_and_integration_base_are_required(self):
        original=deepcopy(self.pr)
        for change in ({'state':'closed'},{'merged':True},{'draft':True},{'mergeable':None},
                       {'mergeable':False},{'mergeable_state':'unknown'},{'mergeable_state':'behind'}):
            with self.subTest(change=change):
                self.pr={**deepcopy(original),**change}
                self.assertEqual(self.decision()['eligibility'],'blocked')
        self.pr=original;self.pr['base']['ref']='stack-branch'
        self.assertEqual(self.decision()['eligibility'],'blocked')
        self.pr['base']['ref']='main';self.context['diff_base']='9'*40;self.scope['diff_base']='9'*40
        self.assertEqual(self.decision()['eligibility'],'blocked')

    def test_every_scope_binding_and_current_context_is_required(self):
        original=deepcopy(self.scope)
        for key in ('repository','head','base','diff_base','dependency_digest','tooling'):
            with self.subTest(key=key):
                self.scope={**original,key:'wrong'}
                self.assertEqual(self.decision()['eligibility'],'blocked')
        self.scope=original
        for key,value in [('tooling_approved',False),('installed_tooling_matches_T',False),
                          ('missing_context',['roadmap']),('config_differences',['lakefile.toml'])]:
            old=self.context[key];self.context[key]=value
            self.assertEqual(self.decision()['eligibility'],'blocked');self.context[key]=old

    def test_same_named_forged_or_stale_status_is_not_a_check(self):
        original=deepcopy(self.statuses)
        for change in ({'state':'pending'},{'state':'failure'},{'creator':{'id':8,'type':'Bot'}},
                       {'creator':{'id':42,'type':'User'}},{'url':'https://attacker.invalid'},
                       {'target_url':f'https://github.com/{REPO}/actions/runs/100'},
                       {'target_url':f'https://github.com/{REPO}/actions/runs/100/attempts/2'},
                       {'created_at':'2026-09-11T10:01:00Z'}):
            with self.subTest(change=change):
                self.statuses=[{**original[0],**change},original[1]]
                self.assertEqual(self.decision()['eligibility'],'blocked')
        self.statuses=original+[dict(original[0],id=3,state='failure')]
        self.assertEqual(self.decision()['eligibility'],'blocked')
        self.statuses=original+[dict(original[0],id=3,creator={'id':8,'type':'Bot'})]
        self.assertEqual(self.decision()['eligibility'],'blocked')

    def test_no_configuration_missing_status_or_duplicate_inventory_cannot_pass(self):
        self.settings=parse_checks(resource_text('merge-checks.toml'))
        self.assertEqual(self.decision()['eligibility'],'blocked')
        self.statuses=[];self.assertEqual(self.decision()['eligibility'],'blocked')
        self.statuses=[{'id':1,'context':'x'}]*2
        with self.assertRaises(RecordError):self.decision()

    def test_trusted_build_must_attest_the_approved_tooling(self):
        # The association base reflects the PR's current state; the attestation binds the tooling.
        original = deepcopy(self.statuses)
        for description in ('Approved tooling build: success', f"Approved tooling build: success; tooling {'e'*40}"):
            self.statuses = deepcopy(original)
            self.statuses[0]['description'] = description
            with self.subTest(description=description):
                self.assertEqual(self.decision()['eligibility'], 'blocked')
        self.statuses = original

    def test_trusted_run_binds_tooling_through_the_pr_base(self):
        # A pull_request_target run reports the PR head as head_sha; the tooling is the PR base.
        self.assertEqual(self.run['head_sha'], self.context['head'])
        original = deepcopy(self.run)
        self.run = {**original, 'head_sha': self.context['tooling']}
        self.assertEqual(self.decision()['eligibility'], 'blocked')
        self.run = original

    def test_foreign_untrusted_workflow_rerun_or_failed_job_is_rejected(self):
        original=deepcopy(self.run)
        for change in ({'path':'.github/workflows/ci.yml'},{'event':'pull_request'},
                       {'head_sha':'9'*40},{'workflow_id':72},{'repository':{'full_name':'other/repo'}},
                       {'pull_requests':[]},{'run_attempt':2},{'conclusion':'failure'},{'status':'in_progress'}):
            with self.subTest(change=change):
                self.run={**original,**change};self.assertEqual(self.decision()['eligibility'],'blocked')
        self.run=original
        original_jobs=deepcopy(self.jobs)
        for jobs in ([],original_jobs[:1],original_jobs+original_jobs,
                     [dict(original_jobs[0],conclusion='failure'),original_jobs[1]],
                     [dict(original_jobs[0],run_attempt=2),original_jobs[1]]):
            self.jobs=jobs;self.assertEqual(self.decision()['eligibility'],'blocked')


class ReaderTests(unittest.TestCase):
    def test_only_fixed_repository_gets_and_no_payloads(self):
        client=Reader(REPO)
        with patch.object(GitHub,'call',return_value={'sha':'1'*40}) as api:
            client.call(f'repos/{REPO}/commits/main')
            with self.assertRaises(RecordError):client.call(f'repos/{REPO}/pulls/1/merge',payload={})
            with self.assertRaises(RecordError):client.call('repos/other/repo/pulls/1')
            self.assertEqual(api.call_count,1)

    def test_all_observed_api_data_is_refreshed(self):
        for old,new in [({'head':'a'},{'head':'b'}),([{'body':'approved'}],[]),
                        ({'run_attempt':1},{'run_attempt':2})]:
            client=Reader(REPO)
            with patch.object(GitHub,'call',side_effect=[old,new]):
                client.call(f'repos/{REPO}/anything')
                with self.assertRaisesRegex(RecordError,'changed'):client.revalidate()

    def test_paginated_status_and_job_inventories_must_be_complete(self):
        client=Reader(REPO)
        for data in ([],{},[None],[[{'id':1,'context':'x'}],[{'id':1,'context':'x'}]]):
            with patch.object(GitHub,'call',return_value=data),self.assertRaises(RecordError):client.statuses('2'*40)
        for data in ([],[{'total_count':2,'jobs':[{'id':1}]}],
                     [{'total_count':2,'jobs':[{'id':1}]},{'total_count':2,'jobs':[{'id':1}]}]):
            with patch.object(GitHub,'call',return_value=data),self.assertRaises(RecordError):client.jobs(1,1)
        with patch.object(GitHub,'call',return_value=[{'total_count':2,'jobs':[{'id':1}]},{'total_count':2,'jobs':[{'id':2}]}]):
            self.assertEqual(len(client.jobs(1,1)),2)

    def test_api_failure_never_becomes_empty_success(self):
        sleeps=[]
        with patch('sphereceti.review_post.subprocess.run',side_effect=OSError('offline')) as run:
            with self.assertRaises(RecordError):Reader(REPO,sleep=sleeps.append).statuses('2'*40)
        self.assertEqual((run.call_count,sleeps),(3,[5,15]))  # A lost connection is retried, then reported.

    def test_policy_rejects_floating_or_ambiguous_producers(self):
        for suffix in ('workflow_id = true\nstatus_creator_ids=[]','workflow_id = -1\nstatus_creator_ids=[]',
                       'workflow_id = 7\nstatus_creator_ids=[1,1]','workflow_id = 7\nstatus_creator_ids=[true]'):
            with self.assertRaises(ValueError):parse_checks('schema_version=1\n'+suffix)


class CliIntegrationTests(unittest.TestCase):
    def test_installed_shape_mathematical_path_without_any_provider_or_write(self):
        from merge_fixture import installed_merge_smoke
        with tempfile.TemporaryDirectory() as tmp:installed_merge_smoke(None,Path(tmp))

    def test_protected_roadmap_requires_human_without_dependency_materialization(self):
        from merge_fixture import MergeFixture
        with tempfile.TemporaryDirectory() as tmp:
            f=MergeFixture(Path(tmp))
            before=subprocess.check_output(['git','-C',str(f.repo),'status','--porcelain'])
            run=f.run();self.assertEqual(run.returncode,0,run.stderr)
            report=json.loads(run.stdout)
            self.assertEqual(report['eligibility'],'human_review')
            self.assertEqual(report['scope']['changes'],[{'path':'README.md','class':'protected'}])
            self.assertFalse((f.root/'cache/dependencies').exists())
            self.assertEqual(before,subprocess.check_output(['git','-C',str(f.repo),'status','--porcelain']))
            self.assertFalse(f.calls())

    def test_candidate_or_cwd_cannot_supply_unlanded_policy(self):
        from merge_fixture import MergeFixture
        with tempfile.TemporaryDirectory() as tmp:
            f=MergeFixture(Path(tmp),approved_policy=False)
            run=f.run();self.assertEqual(run.returncode,0,run.stderr)
            report=json.loads(run.stdout)
            self.assertEqual(report['eligibility'],'human_review')
            self.assertIn('approved main lacks policy/merge-checks.toml',report['reasons'])
            self.assertEqual(len(f.api()['calls']),4)

    def test_real_cli_refuses_head_race_and_unknown_options(self):
        from merge_fixture import MergeFixture
        with tempfile.TemporaryDirectory() as tmp:
            f=MergeFixture(Path(tmp))
            state=f.api();state['advance_at']=2;f.api_state.write_text(json.dumps(state))
            run=f.run();self.assertEqual(run.returncode,2)
            self.assertIn('changed during observation',run.stderr)
            self.assertFalse(f.calls())
            run=f.run(extra=('--merge',));self.assertEqual(run.returncode,2)

DATE='Thu, 10 Dec 2026 21:00:00 GMT'
NOW=1796936400  # DATE as a Unix time


def block(body,status='200 OK',**headers):
    """One response as `gh api --include` prints it: status line, headers, blank line, body."""
    head=''.join(f'{k.replace("_","-")}: {v}\r\n' for k,v in {'Date':DATE,**headers}.items())
    return f'HTTP/2.0 {status}\r\n{head}\r\n'+(body if isinstance(body,str) else json.dumps(body))


class RetryTests(unittest.TestCase):
    """Runs 48644672514 and 48646342637: one failed or differing re-read refused an eligible PR."""
    MAIN=f'repos/{REPO}/commits/main'

    def reader(self,*responses):
        self.sleeps=[]
        client=Reader(REPO,decision=True,sleep=self.sleeps.append,clock=lambda:NOW)
        self.api=patch.object(GitHub,'call',side_effect=list(responses))
        return client

    def test_a_transient_error_then_success_returns_the_value_and_records_the_retry(self):
        for failure,kind in ((ReadFailure('Bad Gateway',status=502),'server error 502'),
                             (ReadFailure('read tcp: connection reset by peer',kind='connection'),'connection'),
                             (ReadFailure('no response within 60 seconds',kind='timeout'),'timeout')):
            with self.subTest(kind=kind):
                client=self.reader(failure,{'sha':'1'*40})
                with self.api as api:self.assertEqual(client.call(self.MAIN),{'sha':'1'*40})
                self.assertEqual((api.call_count,self.sleeps),(2,[5]))
                self.assertEqual(client.failures,[{'read':f'GET {self.MAIN}','attempt':1,'error':str(failure),
                                                   'status':failure.status,'kind':kind,'retry_in':5}])
                self.assertEqual(len(client.reads),1)  # Only the answer is evidence.

    def test_three_failures_are_unreadable_with_the_endpoint_and_error(self):
        client=self.reader(*[ReadFailure('Service Unavailable',status=503)]*3)
        with self.api as api,self.assertRaises(Unreadable) as raised:client.call(self.MAIN)
        self.assertEqual((api.call_count,self.sleeps),(3,[5,15]))
        error=raised.exception
        self.assertEqual(str(error),f'GitHub read failed; observation is incomplete: GET {self.MAIN}: '
                                    'Service Unavailable (HTTP 503); 3 attempts')
        self.assertEqual(error.record(),{'read':f'GET {self.MAIN}','error':'Service Unavailable','status':503,
                                         'kind':'server error 503','attempts':3})
        self.assertEqual([f['attempt'] for f in client.failures],[1,2,3])
        self.assertNotIn('retry_in',client.failures[-1]);self.assertEqual(client.reads,[])

    def test_retry_after_is_honoured(self):
        for headers,wait in (({'retry-after':'42'},42),({'retry-after':'Thu, 10 Dec 2026 21:00:30 GMT','date':DATE},30),
                             ({},60)):  # A secondary limit that names no delay waits a minute.
            with self.subTest(headers=headers):
                limit=ReadFailure('You have exceeded a secondary rate limit',status=403,headers=headers)
                client=self.reader(limit,{'sha':'1'*40})
                with self.api:client.call(self.MAIN)
                self.assertEqual(self.sleeps,[wait]);self.assertEqual(client.failures[0]['kind'],'secondary rate limit')
        client=self.reader(ReadFailure('Too Many Requests',status=429,headers={'retry-after':'7'}),
                           ReadFailure('Bad Gateway',status=502,headers={'retry-after':'9'}),{'sha':'1'*40})
        with self.api:client.call(self.MAIN)
        self.assertEqual(self.sleeps,[7,9])

    def test_a_primary_limit_waits_for_a_near_reset_and_reports_a_far_one_at_once(self):
        exhausted=lambda reset:ReadFailure('API rate limit exceeded',status=403,headers={
            'x-ratelimit-remaining':'0','x-ratelimit-reset':str(reset),'date':DATE})
        client=self.reader(exhausted(NOW+30),{'sha':'1'*40})
        with self.api:client.call(self.MAIN)
        self.assertEqual(self.sleeps,[31])
        client=self.reader(exhausted(NOW+3600))
        with self.api as api,self.assertRaises(Unreadable) as raised:client.call(self.MAIN)
        self.assertEqual((api.call_count,self.sleeps),(1,[]))  # Never spins until a far reset.
        self.assertIn(f'GitHub asks to wait 3601 s, beyond the {LONGEST_WAIT} s bound; not retried',str(raised.exception))
        self.assertEqual(client.failures[0]['kind'],'primary rate limit')

    def test_definite_answers_are_not_retried(self):
        for failure in (ReadFailure('Not Found',status=404),ReadFailure('Resource not accessible',status=403),
                        ReadFailure('gh could not run (FileNotFoundError)',kind='connection'),RecordError('fixture refusal')):
            with self.subTest(failure=str(failure)):
                client=self.reader(failure)
                with self.api as api,self.assertRaises(Unreadable):client.call(self.MAIN)
                self.assertEqual((api.call_count,self.sleeps),(1,[]))


class TransportTests(unittest.TestCase):
    """`gh api --include`: the status and rate-limit headers of a failed read reach the reader."""
    def run_gh(self,stdout='',stderr='',code=0,**kwargs):
        result=subprocess.CompletedProcess([],code,stdout,stderr)
        with patch('sphereceti.review_post.subprocess.run',return_value=result) as run:
            value=Reader(REPO).read_once(f'repos/{REPO}/x',None,**kwargs)
        return value,run.call_args

    def test_bodies_and_pages_are_parsed(self):
        value,call=self.run_gh(block({'sha':'1'*40}),paginate=False)
        self.assertEqual(value,{'sha':'1'*40})
        self.assertEqual(call.args[0],['gh','api','--hostname','github.com',f'repos/{REPO}/x','--include'])
        pages=block([{'id':1}],Link='<https://api.github.com/x?page=2>; rel="next"')+'\n'+block([{'id':2}])
        value,call=self.run_gh(pages,paginate=True)
        self.assertEqual(value,[[{'id':1}],[{'id':2}]])  # The --slurp shape, one list per page.
        self.assertEqual(call.args[0][-2:],['--include','--paginate'])

    def test_a_failure_carries_github_status_and_headers(self):
        cases=((block('<html>Bad Gateway</html>','502 Bad Gateway',Retry_After='9'),'gh: HTTP 502',502,'HTTP 502'),
               (block([{'id':1}])+'\n'+block({'message':'You have exceeded a secondary rate limit'},'403 Forbidden',
                                              X_RateLimit_Remaining='4000'),
                'gh: You have exceeded a secondary rate limit (HTTP 403)',403,'You have exceeded a secondary rate limit'))
        for stdout,stderr,status,message in cases:
            with self.subTest(status=status),self.assertRaises(ReadFailure) as raised:
                self.run_gh(stdout,stderr,1,paginate=True)
            failure=raised.exception
            self.assertEqual((failure.status,str(failure),failure.kind,failure.headers['date']),(status,message,'http',DATE))
        self.assertEqual(failure.headers['x-ratelimit-remaining'],'4000')

    def test_no_response_and_unreadable_output_are_classified(self):
        for effect,kind in ((subprocess.TimeoutExpired('gh',60),'timeout'),(OSError('reset'),'connection'),
                            (FileNotFoundError('gh'),'connection')):
            with self.subTest(kind=kind),patch('sphereceti.review_post.subprocess.run',side_effect=effect), \
                    self.assertRaises(ReadFailure) as raised:
                Reader(REPO).read_once(f'repos/{REPO}/x',None,False)
            self.assertEqual((raised.exception.kind,raised.exception.status),(kind,None))
        for stdout,code in (('',1),('{"sha": "not headers"}',0),(block('<html></html>'),0)):
            with self.subTest(stdout=stdout[:20]),self.assertRaises(ReadFailure):self.run_gh(stdout,'',code,paginate=False)

    def test_the_fixed_gates_query_is_the_only_payload(self):
        client=Reader(REPO)
        with self.assertRaises(RecordError):client.call('graphql',payload={'query':GATES})
        answer={'data':{'repository':{'pullRequest':{'number':1,'headRefOid':'2'*40,'reviewDecision':'APPROVED',
                'reviewThreads':{'pageInfo':{'hasNextPage':False},'nodes':[{'isResolved':True},{'isResolved':False}]}}}}}
        result=subprocess.CompletedProcess([],0,block(answer),'')
        with patch('sphereceti.review_post.subprocess.run',return_value=result) as run:
            self.assertEqual(client.gates(1),{'head':'2'*40,'review_decision':'APPROVED','unresolved_threads':1})
        command,payload=run.call_args.args[0],json.loads(run.call_args.kwargs['input'])
        self.assertEqual(command,['gh','api','--hostname','github.com','graphql','--include','--method','POST','--input','-'])
        self.assertEqual(payload,{'query':GATES,'variables':{'owner':'thefundamentaltheor3m','name':'SphereCeti','number':1}})
        self.assertNotIn('mutation',GATES)


def pr_response(**change):
    pr={'number':1,'state':'open','merged':False,'draft':False,'mergeable':True,'mergeable_state':'clean',
        'auto_merge':None,'title':'Math','body':'','user':{'id':99,'login':'author'},'changed_files':1,
        'head':{'sha':'2'*40,'ref':'proof','repo':{'full_name':REPO}},
        'base':{'sha':'1'*40,'ref':'main','repo':{'full_name':REPO}},
        'labels':[],'updated_at':'2026-12-10T20:00:00Z','comments':3,'merge_commit_sha':'7'*40,
        'requested_reviewers':[],'node_id':'PR_1'}
    pr.update(change);return pr


class FactTests(unittest.TestCase):
    """Revalidation compares the facts the decision reads, never whole responses."""
    def revalidated(self,endpoint,old,new,*,decision=True,paginate=False):
        client=Reader(REPO,decision=decision)
        with patch.object(GitHub,'call',side_effect=[old,new]):
            client.call(f'repos/{REPO}'+(f'/{endpoint}' if endpoint else ''),paginate=paginate)
            client.revalidate()
        return client

    def test_label_timestamp_counter_and_other_irrelevant_changes_are_not_facts(self):
        record=comment(evidence()[0])[0]
        unrelated={'id':50,'body':'Nice work, thanks!','user':{'id':5,'type':'User'},'updated_at':'2026-12-10T20:00:00Z'}
        status={'id':9,'context':'trusted-build','state':'success','creator':{'id':42,'type':'Bot'},'description':'d',
                'url':'u','target_url':'t','created_at':'2026-12-10T20:00:00Z','updated_at':'2026-12-10T20:00:00Z'}
        bot_pr={'number':300,'user':{'id':controller_halt.BOT_ID,'type':'Bot'},'pull_request':{},'body':'docs cache',
                'updated_at':'2026-12-10T20:00:00Z'}
        live_branch,live_effective,live_listing,live_detail=live_rules()
        cases=(('pulls/1',pr_response(),pr_response(labels=[{'name':'area:proof'}],updated_at='2026-12-10T21:00:00Z',
                                                     comments=4,merge_commit_sha='8'*40,requested_reviewers=[{'id':7}])),
               ('issues/1/comments?per_page=100',[[record]],[[record,unrelated]]),
               ('issues/1/comments?per_page=100',[[record,unrelated]],[[record,{**unrelated,'body':'edited','updated_at':'x'}]]),
               (f"commits/{'2'*40}/statuses?per_page=100",[[status]],
                [[status,{**status,'id':10,'context':'ci/other','state':'failure'}]]),
               ('pulls/1/reviews?per_page=100',[[{'id':1,'user':{'id':7,'type':'User'},'state':'APPROVED','commit_id':'2'*40}]],
                [[{'id':1,'user':{'id':7,'type':'User'},'state':'APPROVED','commit_id':'2'*40,'body':'edited'},
                  {'id':2,'user':{'id':8,'type':'User'},'state':'COMMENTED','commit_id':'2'*40}]]),
               ('issues?creator=github-actions%5Bbot%5D&state=all&per_page=100',[[]],[[bot_pr]]),
               ('',{'full_name':REPO,'allow_squash_merge':True,'pushed_at':'a','open_issues_count':1},
                {'full_name':REPO,'allow_squash_merge':True,'pushed_at':'b','open_issues_count':2}),
               ('branches/main',{**live_branch,'commit':{'sha':'1'*40}},{**live_branch,'commit':{'sha':'3'*40}}),
               ('rulesets/21449770',{**live_detail,'updated_at':'a','_links':{}},{**live_detail,'updated_at':'b','_links':{'x':1}}),
               ('actions/runs/100',{'id':100,'status':'in_progress','updated_at':'a','run_number':5},
                {'id':100,'status':'in_progress','updated_at':'b','run_number':5}))
        for endpoint,old,new in cases:
            with self.subTest(endpoint=endpoint):
                paginate=isinstance(old,list)
                self.revalidated(endpoint,old,new,paginate=paginate)
                with self.assertRaises(Changed):self.revalidated(endpoint,old,new,decision=False,paginate=paginate)

    def test_each_setup_fact_change_is_named(self):
        branch,effective,listing,detail=live_rules()
        strict=deepcopy(detail);strict['rules'][3]['parameters']['strict_required_status_checks_policy']=True
        cases=(('',{'full_name':REPO,'allow_squash_merge':True},{'full_name':REPO,'allow_squash_merge':False},'repository settings'),
               ('',{'full_name':REPO,'allow_squash_merge':True},{'full_name':REPO},'repository settings'),
               ('branches/main',branch,{**branch,'protected':False},'branch main'),
               ('rules/branches/main?per_page=100',effective,[effective[0][:2]],'rules on main'),
               ('rulesets?includes_parents=true&per_page=100',listing,[[{**listing[0][0],'enforcement':'evaluate'}]],'rulesets'),
               ('rulesets/21449770',detail,strict,'ruleset 21449770'),
               ('rulesets/21449770',detail,{**detail,'bypass_actors':[]},'ruleset 21449770'),
               ('rulesets/21449770',detail,{**detail,'current_user_can_bypass':'always'},'ruleset 21449770'),
               ('actions/runs/100',{'id':100,'status':'in_progress'},{'id':100,'status':'completed'},'run 100'))
        for endpoint,old,new,fact in cases:
            with self.subTest(fact=fact,new=str(new)[:60]),self.assertRaises(Changed) as raised:
                self.revalidated(endpoint,old,new,paginate=isinstance(old,list))
            self.assertTrue(raised.exception.reason.startswith(f'changed: {fact}'),raised.exception.reason)

    def test_sweep_ancestry_and_git_object_facts_are_named(self):
        a,b,tree_sha='a'*40,'b'*40,'c'*40
        commit_value={'sha':a,'tree':{'sha':tree_sha},'parents':[{'sha':b}],'message':'m','author':{'date':'x'}}
        tree_value={'sha':tree_sha,'truncated':False,'tree':[{'path':'A.lean','mode':'100644','sha':b,'type':'blob','size':3}]}
        cases=(('pulls?state=open&base=main&per_page=100',[[{'number':1,'title':'x'}]],[[{'number':1,'title':'y'}]],
                [[{'number':1},{'number':2}]],'open PRs'),
               (f'compare/{a}...{b}',{'status':'ahead','merge_base_commit':{'sha':a},'ahead_by':1},
                {'status':'ahead','merge_base_commit':{'sha':a},'ahead_by':2},
                {'status':'diverged','merge_base_commit':{'sha':a}},f'compare {a[:12]}...{b[:12]}'),
               (f'git/commits/{a}',commit_value,{**commit_value,'message':'n'},{**commit_value,'parents':[]},f'commit {a[:12]}'),
               (f'git/trees/{tree_sha}?recursive=1',tree_value,{**tree_value,'url':'u'},{**tree_value,'truncated':True},
                f'tree {tree_sha[:12]}'))
        for endpoint,old,same,moved,fact in cases:
            with self.subTest(fact=fact):
                paginate=isinstance(old,list)
                self.revalidated(endpoint,old,same,paginate=paginate)  # An unread field is not a fact.
                with self.assertRaises(Changed) as raised:self.revalidated(endpoint,old,moved,paginate=paginate)
                self.assertTrue(raised.exception.reason.startswith(f'changed: {fact}'),raised.exception.reason)

    def test_a_named_change_reports_the_old_and_new_values(self):
        moved=pr_response();moved['head']['sha']='4'*40
        with self.assertRaises(Changed) as raised:self.revalidated('pulls/1',pr_response(),moved)
        self.assertEqual(raised.exception.reason,'changed: head: 222222222222 → 444444444444')
        self.assertIn('GitHub evidence changed during observation (changed: head: ',str(raised.exception))
        self.assertEqual(raised.exception.record(),[{'fact':'head','old':'2'*40,'new':'4'*40}])
        status={'id':9,'context':'trusted-build','state':'success','creator':{'id':42,'type':'Bot'}}
        with self.assertRaises(Changed) as raised:
            self.revalidated(f"commits/{'2'*40}/statuses?per_page=100",[[status]],[[{**status,'state':'failure'}]],paginate=True)
        self.assertEqual(raised.exception.reason,'changed: trusted status trusted-build: state: success → failure')

    def test_a_malformed_reread_is_a_change_never_a_pass(self):
        with self.assertRaises(Changed) as raised:self.revalidated('pulls/1',pr_response(),{'message':'Not Found'})
        self.assertTrue(raised.exception.reason.startswith('changed: pulls/1: readable → unreadable ('),raised.exception.reason)
        with self.assertRaises(Changed):
            self.revalidated('issues/1/comments?per_page=100',[[{'id':1,'body':'x'}]],[[{'id':1},{'id':1}]],paginate=True)

    def test_comment_relevance_covers_every_parser(self):
        record=comment(evidence()[0])[0]['body']
        for body in (record,'<!--sphereceti-contest:v1 {}-->\nChallenge','Thanks.\n/sphereceti contest correctness: no',
                     '   @SphereCeti contest proof', '\n\n     /sphereceti acknowledge-halt',
                     controller_halt.ACKNOWLEDGE):
            with self.subTest(body=body[:30]):self.assertTrue(relevant_comment(body))
        for body in ('Nice work','I ran sphereceti review locally',None,'see `/sphereceti` docs'):
            with self.subTest(body=body):self.assertFalse(relevant_comment(body))

    def test_an_endpoint_without_an_extractor_is_one_whole_response_fact(self):
        self.assertEqual(decision_facts(REPO,f'repos/{REPO}/branches/main/protection',None,{'url':'u'}),
                         {'response branches/main/protection':{'url':'u'}})
        with self.assertRaises(Changed) as raised:
            self.revalidated('branches/main/protection',{'url':'u','x':1},{'url':'u','x':2})
        self.assertEqual(raised.exception.reason,'changed: response branches/main/protection: x: 1 → 2')


class RequiredCheckReadTests(unittest.TestCase):
    """Halt #301: the checks main's rules require, read through the decision reader by name."""
    HEAD='2'*40

    def run_page(self,*runs):return [{'total_count':len(runs),'check_runs':list(runs)}]

    def build(self,**change):
        return {'id':5,'name':'build','head_sha':self.HEAD,'status':'completed','conclusion':'success',
                'app':{'id':15368,'slug':'github-actions'},'html_url':'h','started_at':'a','output':{'title':'x'},**change}

    def test_the_rules_each_required_name_and_the_statuses_are_read(self):
        _,effective,_,_=live_rules()
        effective[0][3]['parameters']['required_status_checks'].append({'context':'CI / lint'})
        status={'id':9,'context':'CI / lint','state':'pending','creator':{'id':42,'type':'Bot'}}
        answers={f'repos/{REPO}/rules/branches/main?per_page=100':effective,
                 f'repos/{REPO}/commits/{self.HEAD}/check-runs?check_name=build&filter=all&per_page=100':self.run_page(self.build()),
                 f'repos/{REPO}/commits/{self.HEAD}/check-runs?check_name=CI%20%2F%20lint&filter=all&per_page=100':self.run_page(),
                 f'repos/{REPO}/commits/{self.HEAD}/statuses?per_page=100':[[status]]}
        client=Reader(REPO,decision=True)
        with patch.object(GitHub,'call',side_effect=lambda endpoint,**kw:deepcopy(answers[endpoint])) as api:
            found=client.required_checks(self.HEAD)
        self.assertEqual([c.args[0] for c in api.call_args_list],list(answers))
        self.assertTrue(all(c.kwargs['paginate'] for c in api.call_args_list))
        self.assertEqual(found['required'],[{'context':'build','integration_id':15368},{'context':'CI / lint','integration_id':None}])
        self.assertEqual((found['check_runs']['build'][0]['id'],found['check_runs']['CI / lint'],found['statuses']),
                         (5,[],[status]))
        self.assertEqual(client.required,('build','CI / lint'))
        facts=client.facts()
        self.assertEqual(facts['required check runs build'],[{'id':5,'name':'build','head_sha':self.HEAD,'status':'completed',
                                                              'conclusion':'success','app':15368}])
        self.assertEqual((facts['required check runs CI / lint'],facts['required status CI / lint']['state'],
                          facts['required status build']),([],'pending',None))
        # Rules that require nothing: no check-run or status read at all.
        _,effective,_,_=live_rules();effective[0].pop(3)
        with patch.object(GitHub,'call',return_value=effective) as api:
            self.assertEqual(Reader(REPO,decision=True).required_checks(self.HEAD),{'required':[],'check_runs':{},'statuses':[]})
        self.assertEqual(api.call_count,1)

    def test_malformed_rules_and_truncated_check_runs_raise(self):
        rule=lambda entries:[{'type':'required_status_checks','parameters':{'required_status_checks':entries}}]
        for entries in (None,[{'integration_id':15368}],[{'context':''}],[{'context':'build','integration_id':'15368'}],['build']):
            with self.subTest(entries=entries),self.assertRaises(RecordError):required_contexts(rule(entries))
        self.assertEqual(required_contexts(rule([{'context':'build'},{'context':'build','integration_id':None}])),
                         [{'context':'build','integration_id':None}])
        _,effective,_,_=live_rules()
        for page in ([{'total_count':2,'check_runs':[self.build()]}],[{'check_runs':[self.build()]}],
                     self.run_page(self.build(),self.build()),[]):
            with self.subTest(page=str(page)[:50]),self.assertRaises(RecordError):
                with patch.object(GitHub,'call',side_effect=[effective,page]):Reader(REPO).required_checks(self.HEAD)

    def test_check_run_and_required_status_facts(self):
        listing=f'commits/{self.HEAD}/check-runs?check_name=build&filter=all&per_page=100'
        facts=FactTests.revalidated
        # A field the gate never reads is no fact; a re-run, a new conclusion or another App is.
        facts(self,listing,self.run_page(self.build()),self.run_page(self.build(html_url='x',started_at='b',output={})),
              paginate=True)
        for moved in (self.run_page(self.build(),self.build(id=6,status='queued',conclusion=None)),
                      self.run_page(self.build(conclusion='failure')),self.run_page(self.build(app={'id':1}))):
            with self.subTest(moved=str(moved)[:60]),self.assertRaises(Changed) as raised:
                facts(self,listing,self.run_page(self.build()),moved,paginate=True)
            self.assertTrue(raised.exception.reason.startswith('changed: required check runs build: '),raised.exception.reason)
        with self.assertRaises(Changed) as raised:facts(self,listing,self.run_page(self.build()),[{'message':'x'}],paginate=True)
        self.assertIn('readable → unreadable',raised.exception.reason)
        # The statuses read carries a required context's newest status only once the rules name it.
        statuses=f'repos/{REPO}/commits/{self.HEAD}/statuses?per_page=100'
        status={'id':9,'context':'build','state':'pending','creator':{'id':42,'type':'Bot'},'created_at':'a'}
        other={**status,'id':10,'context':'ci/other','state':'failure'}
        self.assertNotIn('required status build',decision_facts(REPO,statuses,None,[[status]]))
        found=decision_facts(REPO,statuses,None,[[status,other]],required=('build','trusted-build'))
        self.assertEqual(found['required status build'],{'id':9,'state':'pending','created_at':'a',
                                                         'creator':{'id':42,'type':'Bot'}})
        self.assertNotIn('required status trusted-build',found)  # A trusted context is a fact already.
        self.assertFalse(any('ci/other' in name for name in found))
        newer=decision_facts(REPO,statuses,None,[[status,{**status,'id':11,'state':'success'}]],required=('build',))
        self.assertEqual(newer['required status build']['state'],'success')


def live_rules():
    sys.path.insert(0,str(Path(__file__).resolve().parent))
    from ruleset_fixture import live
    return live()


if __name__=='__main__':unittest.main()
