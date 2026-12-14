"""Controller, activation, credential boundary and restart tests; no external writes."""
from copy import deepcopy
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from unittest.mock import patch
import unittest

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'tools/project'))
from types import SimpleNamespace
from sphereceti.merge_activation import (EXECUTOR_CHECKS, HUMAN_ROUTE, WORKFLOW, Activation, admits, automatic, classic,
                                         executor, executor_bypass, pages, parse_controller, server)
from sphereceti.merge_controller import (MERGEABILITY_POLL, MERGEABILITY_REREADS, Backend, Rejected, Writer,
                                         formal_approval, local_lock, reconcile)
from sphereceti.review_post import GitHub
from sphereceti.review_records import RecordError
from review_fixture import DISABLED_CONTROLLER, ROOT, git
from sphereceti.config import ConfigError, parse_policy
from ruleset_fixture import GITHUB_ACTIONS_APP, LIVE_EFFECTIVE, live

REPO='thefundamentaltheor3m/SphereCeti'
T='1'*40;H='2'*40;M='3'*40


def setup_data():
    settings={'schema_version':1,'workflow_id':10,'checks_app_id':9,'merge_method':'squash'}
    protection={'url':f'https://api.github.com/repos/{REPO}/branches/main/protection',
                'required_status_checks':{'strict':True,'checks':[{'context':c,'app_id':9} for c in ('trusted-build','trusted-scope')]},
                'enforce_admins':{'enabled':True},'allow_force_pushes':{'enabled':False},'allow_deletions':{'enabled':False},
                'required_pull_request_reviews':{'required_approving_review_count':1,'dismiss_stale_reviews':True,
                                                 'bypass_pull_request_allowances':{'users':[],'teams':[],'apps':[]}}}
    env={'GITHUB_ACTIONS':'true','GITHUB_REPOSITORY':REPO,'GITHUB_REF':'refs/heads/main','GITHUB_SHA':T,
         'GITHUB_WORKFLOW_SHA':T,'GITHUB_WORKFLOW_REF':f'{REPO}/{WORKFLOW}@refs/heads/main',
         'GITHUB_EVENT_NAME':'workflow_dispatch','GITHUB_RUN_ID':'100','GITHUB_RUN_ATTEMPT':'1'}
    run={'id':100,'run_attempt':1,'workflow_id':10,'head_sha':T,'head_branch':'main','path':WORKFLOW,
         'status':'in_progress','event':'workflow_dispatch','repository':{'full_name':REPO}}
    return settings,protection,env,run


class FakeBackend:
    hold=Backend.hold  # The live bounded probe hold, over main(), clock() and sleep() below.
    PROBE_WAIT,PROBE_POLL=Backend.PROBE_WAIT,Backend.PROBE_POLL
    def __init__(self):
        self.activation={'ready':True,'executor_verified':True,'tooling':T,'policy_digest':'a','merging_requested':True,
                         'protection':{'tested_tree_enforced':True}}
        self.pr={'number':1,'state':'open','merged':False,'draft':False,'head':{'sha':H},'merge_commit_sha':None,
                 'mergeable_state':'clean'}
        self.decision={'eligibility':'eligible','action':'merge','head':H,'base':T,'tooling':T,'reasons':[],
                       'tested_tree':'5'*40,'head_tree':'5'*40}
        self.setups=0;self.observations=0;self.puts=[];self.refreshed=0
        self.change_setup=None;self.change_observation=None;self.on_refresh=None;self.ambiguous=False;self.reject=False
        # GitHub's main, a definite refusal of the PUT, and the mergeable_state each reread after the PUT
        # reports in turn (the last one repeats; None omits the field).
        self.github_main=T;self.refusal=None;self.mergeable_after=[];self.now=0.0;self.sleeps=[];self.halts=[]
        # After a refusal: whether main descends from the tested main, and the ruleset's other gates on
        # the PR as GitHub reports them (head_gates). An exception stands for an unreadable answer.
        self.ancestry=True
        self.gate={'state':'OPEN','merged':False,'head':H,'commit':H,'review_decision':'APPROVED',
                   'required_checks':{'build':'SUCCESS'},'unresolved_threads':0}
    def setup(self,applying):
        self.setups+=1
        return deepcopy(self.change_setup if self.setups==2 and self.change_setup is not None else self.activation)
    def state(self,number):
        pr=deepcopy(self.pr)
        if self.puts and self.mergeable_after:
            state=self.mergeable_after.pop(0) if len(self.mergeable_after)>1 else self.mergeable_after[0]
            if state is None:del pr['mergeable_state']
            else:pr['mergeable_state']=state
        return pr
    def observation(self,number):
        self.observations+=1
        return deepcopy(self.change_observation if self.observations==2 and self.change_observation is not None else self.decision)
    def refresh(self):
        self.refreshed+=1
        if self.on_refresh:self.on_refresh()
    def merge(self,number,head):
        self.puts.append((number,head))
        if self.reject:raise RecordError('server refused the changed base/head or required checks')
        if self.refusal:raise Rejected(*self.refusal)
        self.pr.update(merged=True,state='closed',merge_commit_sha=M)
        if self.ambiguous:raise RecordError('network timeout after PUT')
        return {'merged':True,'sha':M}
    def main(self):return self.github_main
    def clock(self):return self.now
    def sleep(self,seconds):
        self.sleeps.append(seconds);self.now+=seconds
    def record_halt(self,number,head,refusal):
        self.halts.append((number,head,refusal));return 7
    def descends(self,old,new):
        if isinstance(self.ancestry,Exception):raise self.ancestry
        return self.ancestry
    def gates(self,number):
        if isinstance(self.gate,Exception):raise self.gate
        return deepcopy(self.gate)


class ControllerTests(unittest.TestCase):
    def test_preview_never_merges_and_apply_attempts_at_most_one(self):
        b=FakeBackend();r=reconcile(b,lambda:[1,2]);self.assertFalse(b.puts)
        self.assertEqual([x['state'] for x in r['results']],['would_merge','would_merge'])
        b=FakeBackend();r=reconcile(b,lambda:[1,2],applying=True)
        self.assertEqual(b.puts,[(1,H)]);self.assertEqual(r['results'][0]['state'],'merged');self.assertEqual(b.refreshed,1)

    def test_switch_and_executor_gate_single_and_sweep_before_queue_reads(self):
        for denied in ({'ready':False},{'executor_verified':False},{'merging_requested':False}):
            b=FakeBackend();b.activation.update(denied)
            def forbidden():raise AssertionError('disabled controller enumerated work')
            r=reconcile(b,forbidden,applying=True)
            self.assertEqual(r['state'],'disabled');self.assertFalse(b.puts)

    def test_revoked_review_and_changed_head_base_or_policy_require_new_run(self):
        for change in ({'eligibility':'blocked','action':'needs_review','reasons':['revoked review']},{'head':'4'*40},
                       {'base':'4'*40},{'tooling':'4'*40}):
            with self.subTest(change=change):
                b=FakeBackend();b.change_observation={**b.decision,**change}
                self.assertEqual(reconcile(b,lambda:[1],applying=True)['state'],'revalidation_required');self.assertFalse(b.puts)
        for change in ({'ready':False,'merging_requested':False},{'executor_verified':False},
                       {'policy_digest':'b'},{'evidence_digest':'new protection'}):
            b=FakeBackend();b.change_setup={**b.activation,**change}
            self.assertEqual(reconcile(b,lambda:[1],applying=True)['state'],'revalidation_required');self.assertFalse(b.puts)

    def test_final_live_refresh_failure_prevents_put(self):
        b=FakeBackend()
        def changed():raise RecordError('stop switch changed on final refresh')
        b.on_refresh=changed
        with self.assertRaises(RecordError):reconcile(b,lambda:[1],applying=True)
        self.assertFalse(b.puts)

    def test_restart_and_duplicate_events_reconcile_actual_merged_state(self):
        b=FakeBackend();reconcile(b,lambda:[1],applying=True)
        r=reconcile(b,lambda:[1],applying=True)
        self.assertEqual(len(b.puts),1);self.assertEqual(r['results'][0]['state'],'already_merged')

    def test_closed_draft_and_human_auto_merge_are_left_alone(self):
        for change,state in (({'state':'closed'},'closed'),({'draft':True},'human_managed'),
                             ({'auto_merge':{'enabled_by':7}},'human_managed')):
            b=FakeBackend();b.pr.update(change)
            self.assertEqual(reconcile(b,lambda:[1],applying=True)['results'][0]['state'],state)
            self.assertFalse(b.puts);self.assertEqual(b.observations,0)

    def test_ambiguous_put_is_read_back_without_repeating_or_advancing_sweep(self):
        b=FakeBackend();b.ambiguous=True
        r=reconcile(b,lambda:[1,2],applying=True)
        self.assertEqual(r['results'][0]['state'],'merged_observed');self.assertEqual(len(b.puts),1)
        self.assertEqual(reconcile(b,lambda:[1],applying=True)['results'][0]['state'],'already_merged')
        self.assertEqual(len(b.puts),1)

    def test_server_rejection_is_unconfirmed_and_never_retried_in_run(self):
        b=FakeBackend();b.reject=True
        r=reconcile(b,lambda:[1,2],applying=True)
        self.assertEqual(r['state'],'unconfirmed');self.assertEqual(len(b.puts),1)

    def test_base_advances_after_final_read_and_server_strict_checks_reject(self):
        b=FakeBackend()
        def advance():
            b.decision['base']='4'*40
            b.reject=True
        b.on_refresh=advance
        r=reconcile(b,lambda:[1,2],applying=True)
        self.assertEqual(r['state'],'unconfirmed');self.assertEqual(b.puts,[(1,H)])

    def test_ineligible_observation_does_not_gain_authority_from_activation(self):
        for state in ('human_review','blocked'):
            b=FakeBackend();b.decision.update(eligibility=state,action=state)
            r=reconcile(b,lambda:[1],applying=True)
            self.assertFalse(b.puts);self.assertEqual(r['results'][0]['state'],state)

    def test_nested_controller_lock_is_rejected_and_release_allows_restart(self):
        with tempfile.TemporaryDirectory() as t:
            root=Path(t)
            with local_lock(root):
                with self.assertRaises(RecordError):
                    with local_lock(root):pass
            with local_lock(root):pass
            (root/'controller.lock').unlink();(root/'controller.lock').symlink_to(root/'elsewhere')
            with self.assertRaises(OSError):
                with local_lock(root):pass


RULESET='Repository rule violations found';MOVED='4'*40


def passing(**change):
    """Every condition of ruleset_stale as observed in run 48608068360, with `change` applied."""
    found={'head':{'tried':H,'observed':H,'state':'open','merged':False,'ok':True},
           'main':{'tested':T,'after':MOVED,'descends':True,'ok':True},
           'mergeable_state':{'observed':'behind','reads':1,'ok':True},
           'approval':{'review_decision':'APPROVED','at':H,'ok':True},
           'checks':{'required':{'build':'SUCCESS'},'at':H,'ok':True},
           'threads':{'unresolved':0,'ok':True}}
    for name,values in change.items():found[name].update(values)
    return found


class RulesetRefusalTests(unittest.TestCase):
    """A ruleset words every refusal alike. In the live race probe, run 48608068360, the PUT for #136
    got HTTP 405 `Repository rule violations found` after #286 advanced main; GitHub then reported #136
    open at its head, `behind` and APPROVED, with no failing check. Only all of that together makes the
    generic refusal the stale one; anything else, or anything unreadable, halts."""
    def merge(self,*states,moved=True,probe=None,refusal=('405',RULESET),change=None):
        b=FakeBackend();b.refusal=refusal;b.mergeable_after=list(states)
        b.activation['executor']={'run':{'event':'workflow_dispatch'}}
        def land_another_pr():b.github_main=MOVED  # After the final check, before the PUT.
        if moved:b.on_refresh=land_another_pr
        if change:change(b)
        result=reconcile(b,lambda:[1] if probe else [1,2],applying=True,probe=probe)
        self.assertEqual((b.puts,len(result['results'])),([(1,H)],1))  # One PUT, never retried; the sweep stops.
        return b,result,result['results'][0]

    def assert_halted(self,b,result,entry,failed=None):
        self.assertEqual((result['state'],entry['state'],entry['halt_issue']),('stopped','rejected_unexpected',7))
        self.assertEqual(b.halts,[(1,H,entry['refusal'])])
        if failed is not None:  # Exactly these conditions did not hold.
            self.assertEqual({n for n,c in entry['refusal']['ruleset'].items() if not c['ok']},failed)

    def test_behind_after_main_advanced_with_every_gate_satisfied_is_stale_and_the_probe_proof(self):
        b,result,entry=self.merge('behind',probe='race')
        self.assertEqual((result['state'],entry['state'],entry['main_after']),('rejected','rejected_stale',MOVED))
        evidence={'status':'405','message':RULESET,'ruleset':passing()}
        self.assertEqual(entry['refusal'],evidence)
        probe=result['probe']
        self.assertEqual((probe['proof'],probe['outcome'],probe['refusal']),(True,'rejected_stale',evidence))
        self.assertEqual((probe['final_check']['main'],probe['main_moved_to']),(T,MOVED))
        self.assertEqual((b.halts,b.sleeps),([],[]))  # A known state is not reread; nothing halts.

    def test_blocked_or_any_other_state_is_unexpected_and_halts(self):
        b,result,entry=self.merge('blocked',probe='race')
        self.assert_halted(b,result,entry,{'mergeable_state'})
        self.assertFalse(result['probe']['proof'])
        self.assertEqual(result['probe']['refusal']['ruleset'],
                         passing(mergeable_state={'observed':'blocked','ok':False}))
        for state in ('clean','unstable','dirty','draft','has_hooks','some_new_state'):
            with self.subTest(state=state):
                b,result,entry=self.merge(state)
                self.assert_halted(b,result,entry,{'mergeable_state'});self.assertEqual(b.sleeps,[])
        b,result,entry=self.merge('behind',refusal=('403',RULESET))  # Only a 405 is the merge refusal.
        self.assert_halted(b,result,entry);self.assertEqual(entry['refusal'],{'status':'403','message':RULESET})

    def test_unknown_or_absent_state_is_reread_until_it_says_behind(self):
        b,result,entry=self.merge('unknown',None,'behind')
        self.assertEqual((result['state'],entry['state']),('rejected','rejected_stale'))
        self.assertEqual(entry['refusal']['ruleset'],passing(mergeable_state={'reads':3}))
        self.assertEqual((b.sleeps,b.halts),([MERGEABILITY_POLL]*2,[]))

    def test_unknown_throughout_is_unexpected_after_a_bounded_reread(self):
        for state in ('unknown',None):
            with self.subTest(state=state):
                b,result,entry=self.merge(state)
                self.assert_halted(b,result,entry,{'mergeable_state'})
                self.assertEqual(entry['refusal']['ruleset']['mergeable_state'],
                                 {'observed':state,'reads':MERGEABILITY_REREADS+1,'ok':False})
                self.assertEqual(b.sleeps,[MERGEABILITY_POLL]*MERGEABILITY_REREADS)
        b,result,entry=self.merge('unknown','blocked')  # It resolves, but not to behind.
        self.assert_halted(b,result,entry,{'mergeable_state'})
        self.assertEqual(entry['refusal']['ruleset']['mergeable_state']['reads'],2)

    def test_main_not_advanced_is_unexpected(self):
        b,result,entry=self.merge('behind',moved=False)
        self.assert_halted(b,result,entry,{'main'});self.assertEqual(entry['main_after'],T)
        self.assertEqual(entry['refusal']['ruleset']['main'],{'tested':T,'after':T,'descends':None,'ok':False})
        b,result,entry=self.merge('unknown',moved=False)
        self.assert_halted(b,result,entry,{'main','mergeable_state'});self.assertEqual(b.sleeps,[])  # Not reread.
        def unreadable(b):
            def main():raise RecordError('commits/main unavailable')
            b.main=main
        b,result,entry=self.merge('behind',change=unreadable)
        self.assert_halted(b,result,entry,{'main'});self.assertIsNone(entry['main_after'])
        # Main moved, but not by a fast-forward from the tested main, or the compare is unreadable.
        for ancestry in (False,RecordError('compare unavailable')):
            with self.subTest(ancestry=ancestry):
                b,result,entry=self.merge('unknown',change=lambda b:setattr(b,'ancestry',ancestry))
                self.assert_halted(b,result,entry,{'main','mergeable_state'});self.assertEqual(b.sleeps,[])
                self.assertEqual(entry['refusal']['ruleset']['main']['descends'],False if ancestry is False else None)

    def test_an_up_to_date_pr_halts(self):
        b,result,entry=self.merge('clean',moved=False)
        self.assert_halted(b,result,entry,{'main','mergeable_state'})

    def test_head_changed_is_unexpected(self):
        def pushed(b):
            put=b.merge
            def merge(number,head):
                b.pr['head']={'sha':'6'*40};b.gate.update(head='6'*40,commit='6'*40)  # A push right after.
                return put(number,head)
            b.merge=merge
        b,result,entry=self.merge('behind',change=pushed)
        self.assert_halted(b,result,entry,{'head','approval','checks','threads'})
        self.assertEqual(entry['refusal']['ruleset']['head']['observed'],'6'*40)
        def closes(b):
            read=b.state
            def state(number):
                found=read(number)
                if b.puts:b.pr.update(state='closed')  # Closed by hand while GitHub computes mergeability.
                return found
            b.state=state
        b,result,entry=self.merge('unknown','behind',change=closes)
        self.assert_halted(b,result,entry,{'head'})
        self.assertEqual(entry['refusal']['ruleset']['head']['state'],'closed')

    def test_approval_missing_is_unexpected(self):
        for decision in ('REVIEW_REQUIRED','CHANGES_REQUESTED',None):
            with self.subTest(decision=decision):
                b,result,entry=self.merge('behind',change=lambda b:b.gate.update(review_decision=decision))
                self.assert_halted(b,result,entry,{'approval'})
                self.assertEqual(entry['refusal']['ruleset']['approval'],{'review_decision':decision,'at':H,'ok':False})

    def test_a_required_check_failing_or_missing_is_unexpected(self):
        for checks in ({'build':'FAILURE'},{'build':'IN_PROGRESS'},{'build':'SUCCESS','other':'ERROR'},{}):
            with self.subTest(checks=checks):
                b,result,entry=self.merge('behind',change=lambda b:b.gate.update(required_checks=checks))
                self.assert_halted(b,result,entry,{'checks'})
                self.assertEqual(entry['refusal']['ruleset']['checks'],{'required':checks,'at':H,'ok':False})

    def test_unresolved_threads_or_unreadable_gates_are_unexpected(self):
        b,result,entry=self.merge('behind',change=lambda b:b.gate.update(unresolved_threads=1))
        self.assert_halted(b,result,entry,{'threads'})
        b,result,entry=self.merge('behind',change=lambda b:setattr(b,'gate',RecordError('GraphQL unavailable')))
        self.assert_halted(b,result,entry,{'approval','checks','threads'})
        self.assertEqual(entry['refusal']['ruleset']['approval'],{'review_decision':None,'at':None,'ok':False})

    def test_classic_wordings_stay_stale_as_before(self):
        for message in ('Head branch is not up to date with the base branch',
                        'Base branch was modified. Review and try the merge again.',
                        'Required status check "build" is expected.'):
            with self.subTest(message=message):
                # No reread, main or gate condition applies to classic protection's wording.
                b,result,entry=self.merge('blocked',moved=False,refusal=('405',message))
                self.assertEqual((result['state'],entry['state']),('rejected','rejected_stale'))
                self.assertEqual(entry['refusal'],{'status':'405','message':message})
                self.assertEqual((b.sleeps,b.halts),([],[]))


# GitHub's GATES answer for #136 as read on 2026-12-10 (after its update: CLEAN, APPROVED, `build` passing).
LIVE_GATES={'data':{'repository':{'pullRequest':{
    'number':136,'state':'OPEN','merged':False,'headRefOid':H,'reviewDecision':'APPROVED',
    'reviewThreads':{'pageInfo':{'hasNextPage':False},'nodes':[]},
    'commits':{'nodes':[{'commit':{'oid':H,'statusCheckRollup':{'contexts':{'pageInfo':{'hasNextPage':False},'nodes':[
        {'__typename':'CheckRun','name':'build','status':'COMPLETED','conclusion':'SUCCESS','isRequired':True},
        {'__typename':'CheckRun','name':'python-package','status':'COMPLETED','conclusion':'SUCCESS','isRequired':False},
        {'__typename':'CheckRun','name':'deploy-pages','status':'COMPLETED','conclusion':'SKIPPED','isRequired':False},
        {'__typename':'StatusContext','context':'trusted-scope','state':'FAILURE','isRequired':False}]}}}}]}}}}}


class RulesetGateReadTests(unittest.TestCase):
    def test_the_gate_query_reads_only_required_checks_and_fails_closed(self):
        from sphereceti.merge_controller import head_gates
        self.assertEqual(head_gates(LIVE_GATES,136),{'state':'OPEN','merged':False,'head':H,'commit':H,
            'review_decision':'APPROVED','required_checks':{'build':'SUCCESS'},'unresolved_threads':0})
        pr=lambda:deepcopy(LIVE_GATES)['data']['repository']['pullRequest']
        def answer(found):return {'data':{'repository':{'pullRequest':found}}}
        found=pr();contexts=found['commits']['nodes'][0]['commit']['statusCheckRollup']['contexts']['nodes']
        contexts+=[{'__typename':'StatusContext','context':'trusted-build','state':'PENDING','isRequired':True},
                   {'__typename':'CheckRun','name':'build','status':'COMPLETED','conclusion':'FAILURE','isRequired':True},
                   {'__typename':'CheckRun','name':'lint','status':'IN_PROGRESS','conclusion':None,'isRequired':True}]
        found['reviewThreads']['nodes']=[{'isResolved':True},{'isResolved':False}]
        self.assertEqual(head_gates(answer(found),136)['required_checks'],
                         {'build':'FAILURE','trusted-build':'PENDING','lint':'IN_PROGRESS'})  # A failing report wins.
        self.assertEqual(head_gates(answer(found),136)['unresolved_threads'],1)
        def truncated(found):found['reviewThreads']['pageInfo']['hasNextPage']=True
        def no_rollup(found):found['commits']['nodes'][0]['commit']['statusCheckRollup']=None
        def no_commit(found):found['commits']['nodes']=[]
        for broken in (truncated,no_rollup,no_commit):
            with self.subTest(broken=broken.__name__),self.assertRaises(RecordError):
                found=pr();broken(found);head_gates(answer(found),136)
        for value in ({'errors':[{'message':'x'}],'data':None},{'data':{'repository':None}},None,answer(pr())):
            with self.subTest(value=value),self.assertRaises(RecordError):head_gates(value,137 if value else 136)

    def test_the_backend_reads_gates_with_one_fixed_query_and_main_ancestry_through_compare(self):
        from sphereceti.merge_controller import GATES
        calls=[]
        def github(endpoint,**kwargs):
            calls.append((endpoint,kwargs))
            if endpoint=='graphql':return deepcopy(LIVE_GATES)
            return {'status':'ahead','merge_base_commit':{'sha':T}}
        backend=Backend(SimpleNamespace(),SimpleNamespace(repository=REPO),None)
        with patch.object(GitHub,'call',side_effect=github):
            self.assertEqual(backend.gates(136)['required_checks'],{'build':'SUCCESS'})
            self.assertTrue(backend.descends(T,MOVED))
        self.assertEqual(calls[0],('graphql',{'payload':{'query':GATES,'variables':{
            'owner':'thefundamentaltheor3m','name':'SphereCeti','number':136}}}))
        self.assertTrue(GATES.startswith('query(') and 'mutation' not in GATES)
        self.assertEqual(calls[1],(f'repos/{REPO}/compare/{T}...{MOVED}',{'paginate':False}))
        for relation in ({'status':'identical','merge_base_commit':{'sha':T}},{'status':'diverged','merge_base_commit':{'sha':'9'*40}},
                         {'status':'behind','merge_base_commit':{'sha':MOVED}},{}):
            with self.subTest(relation=relation),patch.object(GitHub,'call',return_value=relation):
                self.assertFalse(backend.descends(T,MOVED))


class ActivationTests(unittest.TestCase):
    def test_conservative_classic_protection(self):
        s,b,env,run=setup_data()
        self.assertEqual(classic(b,REPO,s),[])

    def test_protection_and_producer_weakening_never_pass(self):
        s,b,env,run=setup_data()
        changes=[('url','wrong'),('enforce_admins',{'enabled':False}),('allow_force_pushes',{'enabled':True}),
                 ('allow_deletions',{}),('required_pull_request_reviews',None),
                 ('required_status_checks',{'strict':False,'checks':b['required_status_checks']['checks']}),
                 ('required_status_checks',{'strict':True,'checks':[{'context':c,'app_id':-1} for c in ('trusted-build','trusted-scope')]}),
                 ('required_status_checks',{'strict':True,'contexts':['trusted-build','trusted-scope']})]
        for key,value in changes:
            with self.subTest(key=key,value=value):self.assertTrue(classic({**b,key:value},REPO,s))
        for change in ({'dismiss_stale_reviews':False},{'required_approving_review_count':0},
                       {'required_approving_review_count':True},{'bypass_pull_request_allowances':{'users':[7]}},
                       {'bypass_pull_request_allowances':{'teams':[1]}},{'bypass_pull_request_allowances':{'apps':[9]}}):
            changed=deepcopy(b);changed['required_pull_request_reviews'].update(change)
            self.assertTrue(classic(changed,REPO,s))

    def test_run_environment_is_consistent_with_exact_live_workflow(self):
        s,b,env,run=setup_data()
        self.assertEqual(executor(run,s,T,REPO,env),[])
        for key in env:
            with self.subTest(key=key):self.assertTrue(executor(run,s,T,REPO,{**env,key:'wrong'}))
        for key,value in [('event','pull_request'),('head_sha','4'*40),('workflow_id',11),('status','completed'),
                          ('path','.github/workflows/other.yml'),('run_attempt',2),('repository',{'full_name':'other/repo'})]:
            with self.subTest(key=key):self.assertTrue(executor({**run,key:value},s,T,REPO,env))
        # A first run, before workflow_id is recorded, reports the ID GitHub assigned.
        self.assertEqual(executor({**run,'workflow_id':215000000},{**s,'workflow_id':0},T,REPO,env),
                         ['workflow_id is not configured; this run reports workflow_id 215000000'])

    def test_unconfigured_policy_fixture_and_unknown_escape_hatches(self):
        data=parse_controller(DISABLED_CONTROLLER)
        self.assertEqual((data['workflow_id'],data['checks_app_id']),(0,0))
        # Shipped activated: the workflow ID observed in probe runs, and the integration `build` is bound to.
        self.assertEqual(parse_controller((ROOT/'policy/merge-controller.toml').read_text()),
                         {**data,'workflow_id':428151597,'checks_app_id':15368})
        legacy=parse_controller('schema_version = 1\nworkflow_id = 0\nbot_user_id = 0\nchecks_app_id = 0\nmerge_method = "squash"\n')
        self.assertTrue(legacy['legacy'])
        policy=SimpleNamespace(merging=False,mathematical_paths=(),authorized_reviewers=('user:2009342',),approving_reviewers=())
        self.assertIn('approved policy/merge-controller.toml predates option A (it has bot_user_id)',
                      automatic(policy,{'workflow_id':1,'status_creator_ids':[1]},legacy,True)['missing'])
        # The formal-approval list exists once, in the automation policy, never in the controller file.
        for extra in ('\nbypass = true','\nprovider = "codex"','\napprovers = []','\nbot_user_id = 7\napprovers = []'):
            with self.assertRaises(ValueError):parse_controller(DISABLED_CONTROLLER+extra)
        with self.assertRaises(ValueError):parse_controller(DISABLED_CONTROLLER.replace('workflow_id = 0','workflow_id = true'))
        with self.assertRaises(ValueError):parse_controller(DISABLED_CONTROLLER.replace('"squash"','"merge"'))

    def test_approving_reviewers_is_optional_user_ids_within_authorized_reviewers(self):
        shipped=parse_policy((ROOT/'policy/automation.toml').read_text())
        # Activated: merging on, and every authorized reviewer opted in to approving (2026-11-25).
        self.assertEqual((shipped.merging,shipped.approving_reviewers),(True,shipped.authorized_reviewers))
        self.assertRegex((ROOT/'policy/automation.toml').read_text(),r'(?m)^approving_reviewers = \["user:2009342", .*\]$')
        base=''.join(f'{k} = {v}\n' for k,v in (('schema_version',1),('review_generation','true'),('posting','true'),
            ('authoring','false'),('reporting','false'),('merging','false'),('mathematical_paths','[]'),
            ('authorized_reviewers','["user:7", "app:9"]')))
        self.assertEqual(parse_policy(base).approving_reviewers,())  # Absent means empty.
        self.assertEqual(parse_policy(base+'approving_reviewers = ["user:7"]\n').approving_reviewers,('user:7',))
        for extra in ('approving_reviewers = ["user:8"]\n','approving_reviewers = ["app:9"]\n',
                      'approving_reviewers = ["user:7", "user:7"]\n','approving_reviewers = "user:7"\n',
                      'approving_reviewers = ["cameronfreer"]\n','approvers = ["user:7"]\n'):
            with self.subTest(extra=extra),self.assertRaises(ConfigError):parse_policy(base+extra)
        with self.assertRaises(ConfigError):parse_policy(base.replace('posting = true\n',''))  # Others stay required.


UNCONFIGURED={'schema_version':1,'workflow_id':0,'checks_app_id':0,'merge_method':'squash'}
CONFIGURED={**UNCONFIGURED,'workflow_id':10,'checks_app_id':GITHUB_ACTIONS_APP}
ADMIN_BYPASS=[{'actor_id':5,'actor_type':'RepositoryRole','bypass_mode':'always'}]


class FakeClient:
    """Dictionary-backed GETs; an unexpected endpoint is a test failure, not an empty answer."""
    def __init__(self,responses):self.responses,self.calls=responses,[]
    def call(self,endpoint,*,paginate=False):
        self.calls.append(endpoint)
        if endpoint not in self.responses:raise AssertionError(f'unexpected read {endpoint}')
        return deepcopy(self.responses[endpoint])


def client(branch,effective,listing,detail,classic=None):
    p=f'repos/{REPO}/'
    responses={p+'branches/main':branch,p+'rules/branches/main?per_page=100':effective,
               p+'rulesets?includes_parents=true&per_page=100':listing}
    if detail is not None:responses[p+f'rulesets/{detail["id"]}']=detail
    if classic is not None:responses[p+'branches/main/protection']=classic
    return FakeClient(responses)


def ruleset(mutate=None,bypass=None):
    """Live shapes with one consistent edit to the ruleset detail and the effective rules."""
    branch,_,listing,detail=live()
    if mutate:mutate(detail['rules'])
    effective=[[{**r,'ruleset_source_type':'Repository','ruleset_source':REPO,'ruleset_id':detail['id']}
                for r in detail['rules']]]
    if bypass is not None:detail['bypass_actors']=bypass
    return branch,effective,listing,detail


def rule(rules,kind):return next(r for r in rules if r['type']==kind)
def strict(rules):rule(rules,'required_status_checks')['parameters']['strict_required_status_checks_policy']=True
def drop(kind):return lambda rules:rules.remove(rule(rules,kind))
def review(**change):return lambda rules:rule(rules,'pull_request')['parameters'].update(change)
def require(*contexts):
    return lambda rules:rule(rules,'required_status_checks')['parameters']['required_status_checks'].extend(
        {'context':c,'integration_id':GITHUB_ACTIONS_APP} for c in contexts)


class RulesetTests(unittest.TestCase):
    def test_live_ruleset_reports_verified_protections_and_exact_gaps(self):
        self.assertEqual(ruleset()[1],[LIVE_EFFECTIVE])  # The two live reads describe the same rules.
        found=server(client(*live()),REPO,UNCONFIGURED)
        self.assertEqual((found['source'],found['ruleset_id']),('ruleset',21449770))
        self.assertEqual(found['verified'],[
            'deletion of main is blocked','force pushes to main are blocked',
            'pull_request requires 1 approving review(s)','allowed merge methods ["squash"] include squash',
            'review threads must be resolved',
            'human-reviewed policy and dependency PRs can land with an approval and a passing build'])
        self.assertEqual(found['findings'],[
            "ruleset 21449770 bypass actors are not visible to this reader (administration access is needed); "
            "the job token's own current_user_can_bypass view decides for the executor",
            'dismiss_stale_reviews_on_push is false: approvals survive later pushes (recommended, not yet required)',
            'require_last_push_approval is false: the last pusher may supply the approval (recommended, not yet required)'])
        self.assertEqual(found['reader_view'],'never')
        self.assertEqual(found['missing'],[
            'build is required from integration 15368, but checks_app_id is unconfigured',
            'strict_required_status_checks_policy is false: GitHub would accept a merge after main advances '
            'past the base the executor verified (humans can still update a branch and merge)'])
        # Nothing recommends requiring the trusted contexts for every PR.
        self.assertFalse([x for x in found['missing']+found['findings'] if 'trusted-' in x])

    def test_automatic_path_lists_executor_evidence_and_unconfigured_items(self):
        policy=SimpleNamespace(merging=False,mathematical_paths=(),authorized_reviewers=('user:2009342',),approving_reviewers=())
        path=automatic(policy,{'workflow_id':358051984,'status_creator_ids':[41898282]},UNCONFIGURED,True)
        self.assertEqual(path['missing'],[
            'global merging switch is off','no approved mathematical change class',
            'serialized controller workflow is not configured (policy/merge-controller.toml workflow_id = 0)',
            'required-check integration is not configured (policy/merge-controller.toml checks_app_id = 0)',
            'no opted-in approving maintainer (policy/automation.toml approving_reviewers is empty)'])
        self.assertTrue(any('qualifying formal approval' in x for x in path['executor_verifies']))
        self.assertIn('358051984',path['executor_verifies'][0]);self.assertIn('41898282',path['executor_verifies'][0])
        self.assertTrue(any('"mathematical"' in x for x in path['executor_verifies']))
        self.assertIn('never a bot or machine-user account',path['end_state'][0])

    def test_proposed_ruleset_admits_human_policy_and_dependency_prs(self):
        data=ruleset(strict,ADMIN_BYPASS)
        found=server(client(*data),REPO,CONFIGURED)
        self.assertEqual(found['missing'],[])
        self.assertIn('admin role may bypass (always); the write-role merge identity does not hold it',found['verified'])
        rules=data[1][0]
        for route,pr in HUMAN_ROUTE.items():
            with self.subTest(route=route):
                self.assertEqual(pr['checks']['trusted-scope'],'failure')  # human_review, not mathematical
                self.assertEqual(admits(rules,pr),[])
        policy_pr=HUMAN_ROUTE['policy']
        self.assertEqual(admits(rules,{**policy_pr,'approvals':0}),['approvals'])
        self.assertEqual(admits(rules,{**policy_pr,'checks':{**policy_pr['checks'],'build':'failure'}}),['build'])
        recommended=ruleset(lambda r:(strict(r),review(dismiss_stale_reviews_on_push=True,require_last_push_approval=True)(r)),[])
        found=server(client(*recommended),REPO,CONFIGURED)
        self.assertEqual((found['missing'],found['findings']),([],[]))

    def test_universally_required_trusted_contexts_are_reported_as_blocking_the_human_route(self):
        policy,dependency='ruleset would block human-reviewed policy PRs: ','ruleset would block human-reviewed dependency PRs: '
        for contexts,blocked in ((('trusted-scope',),[policy+'trusted-scope',dependency+'trusted-scope']),
                                 (('trusted-build',),[dependency+'trusted-build']),
                                 (('trusted-build','trusted-scope'),[policy+'trusted-scope',dependency+'trusted-build, trusted-scope'])):
            with self.subTest(contexts=contexts):
                found=server(client(*ruleset(lambda r:(strict(r),require(*contexts)(r)),ADMIN_BYPASS)),REPO,CONFIGURED)
                self.assertEqual([x for x in found['missing'] if 'would block' in x],blocked)
                self.assertNotIn('human-reviewed policy and dependency PRs can land with an approval and a passing build',
                                 found['verified'])

    def test_bypass_actors_that_could_cover_the_merge_identity_are_rejected(self):
        for actor in ({'actor_id':5,'actor_type':'RepositoryRole'},{'actor_id':2,'actor_type':'RepositoryRole'},
                      {'actor_id':1,'actor_type':'OrganizationAdmin'}):
            found=server(client(*ruleset(strict,[{**actor,'bypass_mode':'pull_request'}])),REPO,CONFIGURED)
            self.assertEqual(found['missing'],[])
        for actor in ({'actor_id':4,'actor_type':'RepositoryRole'},{'actor_id':1,'actor_type':'RepositoryRole'},
                      {'actor_id':12345,'actor_type':'RepositoryRole'},{'actor_id':77,'actor_type':'Team'},
                      {'actor_id':GITHUB_ACTIONS_APP,'actor_type':'Integration'},{'actor_id':None,'actor_type':'DeployKey'}):
            with self.subTest(actor=actor):
                found=server(client(*ruleset(strict,ADMIN_BYPASS+[{**actor,'bypass_mode':'always'}])),REPO,CONFIGURED)
                self.assertEqual(found['missing'],[f"bypass actor {actor['actor_type']} {actor['actor_id']} (always) could cover the merge identity"])
        with self.assertRaises(RecordError):server(client(*ruleset(strict,{'users':[]})),REPO,CONFIGURED)
        self.assertEqual(executor_bypass({'id':21449770,'current_user_can_bypass':'never'},21449770),[])
        for view in ({'id':21449770,'current_user_can_bypass':'always'},{'id':21449770,'current_user_can_bypass':'pull_requests_only'},
                     {'id':21449770,'current_user_can_bypass':'exempt'},{'id':21449770},{'id':1,'current_user_can_bypass':'never'},None):
            with self.subTest(view=view):self.assertTrue(executor_bypass(view,21449770))

    def test_multiple_inactive_or_foreign_rulesets_fail_closed(self):
        branch,effective,listing,detail=ruleset(strict,ADMIN_BYPASS)
        extra={**listing[0][0],'id':2,'name':'other','enforcement':'evaluate'}
        found=server(client(branch,effective,[listing[0]+[extra]],detail),REPO,CONFIGURED)
        self.assertIn("exactly one ruleset must exist and govern main; effective rules come from [21449770] "
                      "and the repository lists [2, 21449770]",found['missing'])
        self.assertIn("ruleset 2 enforcement is 'evaluate', not active",found['missing'])
        for enforcement in ('evaluate','disabled'):
            changed=deepcopy(listing);changed[0][0]['enforcement']=enforcement
            found=server(client(branch,effective,changed,detail),REPO,CONFIGURED)
            self.assertIn(f"ruleset 21449770 enforcement is '{enforcement}', not active",found['missing'])
            found=server(client(branch,effective,listing,{**detail,'enforcement':enforcement}),REPO,CONFIGURED)
            self.assertIn('ruleset 21449770 is not an active branch ruleset',found['missing'])
        split=deepcopy(effective);split[0][0]['ruleset_id']=2
        c=client(branch,split,listing,None)
        found=server(c,REPO,CONFIGURED)
        self.assertTrue(any(x.startswith('exactly one ruleset') for x in found['missing']))
        self.assertFalse([e for e in c.calls if '/rulesets/' in e])  # No detail is chosen for an ambiguous source.
        foreign=deepcopy(listing);foreign[0][0]['source_type']='Organization'
        found=server(client(branch,effective,foreign,detail),REPO,CONFIGURED)
        self.assertIn('ruleset 21449770 is not a branch ruleset owned by this repository',found['missing'])
        with self.assertRaises(RecordError):
            server(client(branch,effective,listing,{**detail,'rules':detail['rules'][:-1]}),REPO,CONFIGURED)
        with self.assertRaises(RecordError):
            server(client(branch,effective,[listing[0]*2],detail),REPO,CONFIGURED)

    def test_missing_or_weakened_approval_rule_is_reported(self):
        for mutate,reason in ((drop('pull_request'),'exactly one pull_request rule with parameters is required'),
                              (review(required_approving_review_count=0),'pull_request rule must require at least one approving review'),
                              (review(required_approving_review_count=True),'pull_request rule must require at least one approving review'),
                              (review(allowed_merge_methods=['merge']),'pull_request rule must allow squash merges'),
                              (review(bypass=True),"unknown pull_request parameters ['bypass']")):
            with self.subTest(reason=reason):
                found=server(client(*ruleset(lambda r:(strict(r),mutate(r)),ADMIN_BYPASS)),REPO,CONFIGURED)
                self.assertIn(reason,found['missing'])

    def test_missing_non_fast_forward_or_deletion_is_reported(self):
        for kind in ('non_fast_forward','deletion'):
            found=server(client(*ruleset(lambda r:(strict(r),drop(kind)(r)),ADMIN_BYPASS)),REPO,CONFIGURED)
            self.assertEqual(found['missing'],[f'{kind} rule is missing'])

    def test_unknown_rule_types_parameters_and_unbound_checks_fail_closed(self):
        for extra in ({'type':'update'},{'type':'merge_queue','parameters':{}},{'type':'required_linear_history'}):
            found=server(client(*ruleset(lambda r:(strict(r),r.append(extra)),ADMIN_BYPASS)),REPO,CONFIGURED)
            self.assertEqual(found['missing'],[f"unsupported rule type '{extra['type']}' needs a separately reviewed profile"])
        def unknown(rules):rule(rules,'required_status_checks')['parameters']['new_option']=True
        found=server(client(*ruleset(unknown,ADMIN_BYPASS)),REPO,CONFIGURED)
        self.assertIn('required_status_checks rule has missing or unknown parameters',found['missing'])
        def unbound(rules):rule(rules,'required_status_checks')['parameters']['required_status_checks']=[{'context':'build'}]
        found=server(client(*ruleset(lambda r:(strict(r),unbound(r)),ADMIN_BYPASS)),REPO,CONFIGURED)
        self.assertEqual(found['missing'],['build is required from any producer; bind it to an integration'])
        found=server(client(*ruleset(strict,ADMIN_BYPASS)),REPO,{**CONFIGURED,'checks_app_id':9})
        self.assertEqual(found['missing'],['build is required from integration 15368, not checks_app_id 9'])
        def none(rules):rule(rules,'required_status_checks')['parameters']['required_status_checks']=[]
        found=server(client(*ruleset(lambda r:(strict(r),none(r)),ADMIN_BYPASS)),REPO,CONFIGURED)
        self.assertEqual(found['missing'],['no status check is required for every PR',
                                           'up-to-date branches are not enforced: GitHub ignores '
                                           'strict_required_status_checks_policy without a required status check'])
        self.assertFalse(found['tested_tree_enforced'])

    def test_truncated_or_malformed_inventories_fail_closed(self):
        for value in ([],[{}],[[1]],[[{}]*99,[{}]],[[{}]*101],None):
            with self.subTest(value=value),self.assertRaises(RecordError):pages(value,'test')
        self.assertEqual(len(pages([[{}]*100,[{}]],'test')),101)
        branch,effective,listing,detail=live()
        for summary in ({},{'name':'main','protected':True},{'name':'main','protected':'yes','protection':{'enabled':False}}):
            with self.assertRaises(RecordError):server(client(summary,effective,listing,detail),REPO,CONFIGURED)

    def test_classic_protection_path_still_works(self):
        s,b,env,run=setup_data()
        enabled={'name':'main','protected':True,'protection':{'enabled':True}}
        found=server(client(enabled,[[]],[[]],None,b),REPO,s)
        self.assertEqual((found['source'],found['missing']),('classic',[]))
        weakened=server(client(enabled,[[]],[[]],None,{**b,'allow_force_pushes':{'enabled':True}}),REPO,s)
        self.assertEqual(weakened['missing'],['allow_force_pushes is not explicitly disabled'])
        c=client(enabled,[[]],[[]],None)
        self.assertEqual(server(c,REPO,UNCONFIGURED)['missing'],['classic protection is read only after controller IDs are configured'])
        self.assertNotIn(f'repos/{REPO}/branches/main/protection',c.calls)
        branch,effective,listing,detail=live()
        found=server(client(enabled,effective,listing,detail,b),REPO,s)
        self.assertEqual(found['missing'],['classic protection and rulesets both apply; a combined profile is unsupported'])
        bare={'name':'main','protected':False,'protection':{'enabled':False}}
        self.assertEqual(server(client(bare,[[]],[[]],None),REPO,s)['missing'],['main has neither classic protection nor a ruleset'])


class TransportTests(unittest.TestCase):
    def test_merge_uses_put_expected_head_and_only_the_dedicated_credential(self):
        w=Writer(REPO,'writer-fixture-secret')
        response=subprocess.CompletedProcess([],0,json.dumps({'merged':True,'sha':M}),'')
        with patch.dict(os.environ,{'GH_TOKEN':'read-secret','PERSONAL_SECRET':'private','SPHERECETI_MERGE_TOKEN':'different'}),patch('sphereceti.merge_controller.subprocess.run',return_value=response) as call:
            w.merge(1,H)
            args=call.call_args
            self.assertIn('--method',args.args[0]);self.assertIn('PUT',args.args[0])
            self.assertEqual(json.loads(args.kwargs['input']),{'sha':H,'merge_method':'squash'})
            self.assertEqual(args.kwargs['env']['GH_TOKEN'],'writer-fixture-secret')
            self.assertNotIn('PERSONAL_SECRET',args.kwargs['env']);self.assertNotIn('SPHERECETI_MERGE_TOKEN',args.kwargs['env'])
            with self.assertRaises(RecordError):w.call(f'repos/{REPO}/issues/1/comments',{})
            self.assertEqual(call.call_count,1)

    def test_job_token_reads_only_its_own_ruleset_view_and_never_user(self):
        w=Writer(REPO,'ghs_fixturejobtoken')
        view={'id':21449770,'current_user_can_bypass':'never'}
        response=subprocess.CompletedProcess([],0,json.dumps(view),'')
        with patch('sphereceti.merge_controller.subprocess.run',return_value=response) as call:
            self.assertEqual(w.ruleset(21449770),view)
            self.assertEqual(call.call_args.args[0][-1],f'repos/{REPO}/rulesets/21449770')
            self.assertNotIn('--method',call.call_args.args[0])
            for endpoint,payload in ((f'repos/{REPO}/rulesets/21449770',{'sha':H,'merge_method':'squash'}),
                                     ('installation/repositories?per_page=100',{'sha':H,'merge_method':'squash'}),
                                     ('installation/repositories',None),('user/installations',None),
                                     (f'repos/{REPO}/rulesets',None),(f'repos/{REPO}/rulesets/0',None),('user',None),
                                     (f'repos/{REPO}/pulls/1/merge',None),(f'repos/{REPO}/branches/main/protection',None)):
                with self.assertRaises(RecordError):w.call(endpoint,payload)
            with self.assertRaises(RecordError):w.ruleset('21449770')
            self.assertEqual(call.call_count,1)
            w.refresh()
        changed=subprocess.CompletedProcess([],0,json.dumps({**view,'current_user_can_bypass':'always'}),'')
        with patch('sphereceti.merge_controller.subprocess.run',return_value=changed):
            with self.assertRaises(RecordError):w.refresh()

    def test_timeout_does_not_leak_tokens_or_retry(self):
        w=Writer(REPO,'secret-never-in-error')
        with patch('sphereceti.merge_controller.subprocess.run',side_effect=subprocess.TimeoutExpired('gh',45)) as call:
            with self.assertRaises(RecordError) as error:w.merge(1,H)
            self.assertNotIn('secret-never',str(error.exception));self.assertEqual(call.call_count,1)



PROBE='installation/repositories?per_page=100'
JOB_INSTALLATION={'total_count':1,'repository_selection':'selected','repositories':[{'id':1346330495,'full_name':REPO}]}


class FakeWriter(Writer):
    """The real Writer's validation with a recorded transport: the probe, GET views and the one PUT."""
    def __init__(self,token='ghs_fixturejobtoken',view=None,on_put=None,installation=JOB_INSTALLATION):
        super().__init__(REPO,token)
        self.requests,self.view_response,self.on_put,self.installation_response=[],view,on_put,installation
    def run(self,command,payload,env):
        self.requests.append((command[4],payload))
        assert command[:4]==['gh','api','--hostname','github.com'] and env['GH_HOST']=='github.com'
        assert env['GH_TOKEN']==self._token and 'SPHERECETI_MERGE_TOKEN' not in env
        if command[4]==PROBE:
            if self.installation_response is None:return subprocess.CompletedProcess(command,1,'','403 installation token required')
            return subprocess.CompletedProcess(command,0,json.dumps(self.installation_response),'')
        if payload is None:
            if isinstance(self.view_response,Exception):return subprocess.CompletedProcess(command,1,'','denied')
            return subprocess.CompletedProcess(command,0,json.dumps(self.view_response),'')
        receipt=self.on_put(payload) if self.on_put else {'merged':True,'sha':M}
        return subprocess.CompletedProcess(command,0,json.dumps(receipt),'')


def executor_result(view=None,token='ghs_fixturejobtoken',env_change=None,run_change=None,source='ruleset'):
    """Activation.executor in a fake Actions run: the job token's view and the run read by the reader."""
    s,b,env,run=setup_data()
    writer=FakeWriter(token,{'id':21449770,'current_user_can_bypass':'never'} if view is None else view)
    activation=Activation(SimpleNamespace(),SimpleNamespace(repository=REPO),writer)
    activation.reader=FakeClient({f'repos/{REPO}/actions/runs/100':{**run,**(run_change or {})}})
    result={}
    with patch.dict(os.environ,{**env,**(env_change or {})}):
        denied=activation.executor({'source':source,'ruleset_id':21449770 if source=='ruleset' else None},s,T,result)
    return denied,result,writer


class ExecutorTests(unittest.TestCase):
    def test_job_token_is_accepted_only_when_it_cannot_bypass(self):
        denied,result,writer=executor_result()
        self.assertEqual(denied,[]);self.assertTrue(result['executor_verified'])
        self.assertEqual((result['executor']['context'],result['executor']['token_view']),('github_actions','never'))
        self.assertEqual(result['executor']['run']['workflow_id'],10)
        self.assertEqual(writer.requests,[(PROBE,None),(f'repos/{REPO}/rulesets/21449770',None)])
        self.assertEqual(result['executor']['token'],{'installation':True,'reason':None,'repositories':1,
            'shape':{'prefix':'ghs_','length':19,'classes':['lowercase','underscore']}})
        for value in ('always','pull_requests_only','exempt',None):
            with self.subTest(value=value):
                denied,result,_=executor_result({'id':21449770,'current_user_can_bypass':value})
                self.assertEqual(denied,[f"the job token may bypass ruleset 21449770 (current_user_can_bypass: {value!r})"])
                self.assertFalse(result['executor_verified'])

    def test_missing_or_unreadable_bypass_view_is_the_blocker(self):
        denied,result,_=executor_result({'id':21449770,'name':'main','enforcement':'active'})
        self.assertEqual(denied,['GitHub omitted current_user_can_bypass for the job token on ruleset 21449770, '
                                 'so whether the executor can bypass it is unknown'])
        self.assertEqual(result['executor']['token_view'],'omitted');self.assertFalse(result['executor_verified'])
        denied,result,_=executor_result(RecordError('403'))
        self.assertEqual(denied,['the job token cannot read ruleset 21449770']);self.assertEqual(result['executor']['token_view'],'unreadable')
        denied,_,_=executor_result({'id':1,'current_user_can_bypass':'never'})
        self.assertEqual(denied,['the job token cannot read ruleset 21449770'])
        denied,_,_=executor_result(source='classic')
        self.assertEqual(denied,['the job-token bypass check needs the single-ruleset profile'])

    def test_other_credentials_are_refused_and_never_sent(self):
        for token in ('ghp_personaltoken','github_pat_fine',None):
            with self.subTest(token=token):
                denied,result,writer=executor_result(token=token)
                self.assertTrue(any(d.startswith("the merge credential is not this repository's installation token") for d in denied))
                self.assertEqual(writer.requests,[]);self.assertEqual(result['executor']['token_view'],'not read')

    def test_wrong_workflow_ref_sha_or_run_is_refused(self):
        other=f'{REPO}/.github/workflows/ci.yml@refs/heads/main'
        for change,reason in (({'GITHUB_WORKFLOW_REF':other},f"GITHUB_WORKFLOW_REF is {other!r}, expected '{REPO}/{WORKFLOW}@refs/heads/main'"),
                              ({'GITHUB_WORKFLOW_REF':f'{REPO}/{WORKFLOW}@refs/heads/feature'},'GITHUB_WORKFLOW_REF'),
                              ({'GITHUB_WORKFLOW_SHA':'4'*40},f"GITHUB_WORKFLOW_SHA is {'4'*40!r}, expected {T!r}"),
                              ({'GITHUB_SHA':'4'*40},'GITHUB_SHA'),({'GITHUB_REF':'refs/pull/1/merge'},'GITHUB_REF'),
                              ({'GITHUB_REPOSITORY':'fork/SphereCeti'},'GITHUB_REPOSITORY'),
                              ({'GITHUB_EVENT_NAME':'pull_request_target'},'GITHUB_EVENT_NAME')):
            with self.subTest(change=change):
                denied,result,_=executor_result(env_change=change)
                self.assertTrue(any(d.startswith(reason) for d in denied),denied);self.assertFalse(result['executor_verified'])
        for change in ({'head_sha':'4'*40},{'path':'.github/workflows/ci.yml'},{'status':'completed'},{'workflow_id':11}):
            with self.subTest(change=change):
                denied,_,_=executor_result(run_change=change)
                self.assertTrue(any(d.startswith('controller run has') for d in denied),denied)


class TokenIdentificationTests(unittest.TestCase):
    """The job token is identified by behaviour; its format is never trusted or reported beyond its shape."""
    # A long modern-format installation token: GitHub does not fix the length or character set.
    MODERN='ghs_'+'Zx9-q.R_'*64+'tail'

    def test_long_modern_installation_token_is_accepted_when_github_confirms_it(self):
        for token in (self.MODERN,'ghs_fixturejobtoken','v2.installation-token_without_known_prefix'):
            with self.subTest(length=len(token)):
                writer=FakeWriter(token)
                identity=writer.installation()
                self.assertTrue(identity['installation'],identity);self.assertIsNone(identity['reason'])
                self.assertEqual(writer.requests,[(PROBE,None)])
                writer.installation();self.assertEqual(len(writer.requests),1)  # One probe per run.
        denied,result,writer=executor_result(token=self.MODERN)
        self.assertEqual(denied,[]);self.assertEqual(result['executor']['token_view'],'never')
        self.assertEqual(result['executor']['token']['shape'],
                         {'prefix':'ghs_','length':len(self.MODERN),
                          'classes':['digit','hyphen','lowercase','period','underscore','uppercase']})

    def test_user_token_prefixes_and_malformed_values_are_refused_without_any_request(self):
        for token in ('ghp_'+'a'*36,'github_pat_11ABCDEFG_'+'b'*59,'gho_'+'c'*36,'ghu_'+'d'*36,'ghr_'+'e'*76,
                      'ghs_bad token','ghs_été','ghs_'+'x'*5000,'',None):
            with self.subTest(token=(token or '')[:12]):
                denied,result,writer=executor_result(token=token)
                self.assertEqual(writer.requests,[])
                self.assertFalse(result['executor']['token']['installation'])
                self.assertEqual(result['executor']['token_view'],'not read');self.assertFalse(result['executor_verified'])
        self.assertIn('personal, OAuth or user-token prefix',executor_result(token='ghp_'+'a'*36)[0][-1])
        self.assertIn('SPHERECETI_MERGE_TOKEN is unset or empty',executor_result(token=None)[0][-1])

    def test_only_an_installation_listing_exactly_this_repository_passes(self):
        other={'total_count':2,'repositories':[{'full_name':REPO},{'full_name':'other/repo'}]}
        for response,reason in ((None,'GitHub refused GET /installation/repositories'),
                                ({'message':'Bad credentials'},'GitHub refused GET /installation/repositories'),
                                (other,f'its installation lists 2 repositories, not exactly {REPO}'),
                                ({'total_count':1,'repositories':[{'full_name':'fork/SphereCeti'}]},'not exactly')):
            with self.subTest(response=response):
                writer=FakeWriter(self.MODERN,installation=response)
                identity=writer.installation()
                self.assertFalse(identity['installation']);self.assertIn(reason,identity['reason'])
                self.assertEqual(writer.requests,[(PROBE,None)])  # The ruleset view is never read.

    def test_refusal_diagnostics_contain_no_secret(self):
        for token,kwargs in ((self.MODERN,{'installation':None}),('ghp_SECRETPERSONALTOKENVALUE0123456789',{}),
                             ('ghs_SECRET VALUE',{})):
            with self.subTest(prefix=token[:4]):
                s,b,env,run=setup_data()
                writer=FakeWriter(token,**kwargs)
                activation=Activation(SimpleNamespace(),SimpleNamespace(repository=REPO),writer)
                activation.reader=FakeClient({f'repos/{REPO}/actions/runs/100':run})
                result={}
                with patch.dict(os.environ,env):
                    denied=activation.executor({'source':'ruleset','ruleset_id':21449770},s,T,result)
                text=json.dumps([denied,result])
                self.assertIn(f"prefix '{token[:4]}', length {len(token)}",text)
                for start in range(4,len(token)-5):self.assertNotIn(token[start:start+6],text)
                self.assertNotIn(token,text)

    def test_cli_hands_the_token_to_the_writer_before_any_reader_runs(self):
        import sphereceti.merge_controller as controller
        seen={}
        class Probe:
            def __init__(self,args,project,writer):
                seen['writer_token']=writer._token;seen['env']='SPHERECETI_MERGE_TOKEN' in os.environ
                seen['reader_token']=os.environ.get('GH_TOKEN')
            def setup(self,applying,*,verify_executor=False):return {'verify_executor':verify_executor}
        with tempfile.TemporaryDirectory() as t,patch.dict(os.environ,{'SPHERECETI_MERGE_TOKEN':self.MODERN,'GH_TOKEN':'reader'}), \
                patch.object(controller,'Backend',Probe):
            args=SimpleNamespace(command='merge-doctor',executor=True,pr=None,cache_dir=Path(t))
            self.assertEqual(controller.run(args,SimpleNamespace(repository=REPO)),{'verify_executor':True})
            self.assertNotIn('SPHERECETI_MERGE_TOKEN',os.environ)
        self.assertEqual(seen,{'writer_token':self.MODERN,'env':False,'reader_token':'reader'})


def reviews_for(head,*entries):
    return [{'id':i+1,'user':{'id':user,'type':kind},'state':state,'commit_id':commit or head,
             'author_association':association} for i,(user,state,commit,kind,association) in enumerate(entries)]


class ApprovalTests(unittest.TestCase):
    def test_qualifying_formal_approval_rules(self):
        ok=('user:7',);author='user:99'
        approve=lambda user=7,commit=None,kind='User',association='COLLABORATOR':(user,'APPROVED',commit,kind,association)
        self.assertEqual(formal_approval(reviews_for(H,approve()),author,H,ok)['reasons'],[])
        self.assertEqual(formal_approval(reviews_for(H,approve()),author,H,ok)['qualifying'],
                         [{'identity':'user:7','review_id':1,'commit_id':H}])
        cases=[([],''),([(7,'COMMENTED',None,'User','COLLABORATOR')],''),([approve(commit='4'*40)],'user:7 approved 444444444444, not the head'),
               ([approve(user=8)],'user:8 is not in approving_reviewers'),([approve(association='CONTRIBUTOR')],'user:7 is not a maintainer account'),
               ([approve(kind='Bot')],'user:7 is not a maintainer account'),
               ([approve(),(7,'DISMISSED',None,'User','COLLABORATOR')],''),([approve(),(7,'CHANGES_REQUESTED',None,'User','COLLABORATOR')],'')]
        for entries,detail in cases:
            with self.subTest(entries=entries):
                reasons=formal_approval(reviews_for(H,*entries),author,H,ok)['reasons']
                self.assertTrue(reasons[-1].startswith('no qualifying approval'),reasons);self.assertIn(detail,reasons[-1])
        self.assertIn('user:99 is the PR author',formal_approval(reviews_for(H,approve(user=99)),author,H,('user:99',))['reasons'][0])
        # A later comment does not withdraw an approval; another reviewer's change request blocks.
        self.assertEqual(formal_approval(reviews_for(H,approve(),(7,'COMMENTED',None,'User','COLLABORATOR')),author,H,ok)['reasons'],[])
        self.assertEqual(formal_approval(reviews_for(H,approve(),(8,'CHANGES_REQUESTED',None,'User','COLLABORATOR')),author,H,ok)['reasons'],
                         ['changes requested by user:8'])
        for bad in ([{'id':1}],[{'id':1,'user':{'id':7},'state':'APPROVED'}]*2,None):
            with self.assertRaises(RecordError):formal_approval(bad,author,H,ok)


class ControllerDecisionTests(unittest.TestCase):
    """The real auto-approval decision over disposable Git, plus the formal approval, then reconcile."""
    def setUp(self):
        from test_auto_approval import AUTHOR, REVIEWER, Harness
        self.tmp=tempfile.TemporaryDirectory();self.addCleanup(self.tmp.cleanup)
        # merging = true exists only in this fixture's approved policy; the repository keeps false.
        self.h=Harness(Path(self.tmp.name),policy_paths=('SphereCeti/E8',),merging=True,
                       approving_reviewers=(f'user:{REVIEWER}',))
        self.reviewer,self.author=REVIEWER,AUTHOR
        self.reviews=[]
        respond=self.h.respond
        def github(endpoint,**kwargs):
            if endpoint==f'repos/{REPO}/pulls/1/reviews?per_page=100':return [deepcopy(self.reviews)]
            return respond(endpoint,**kwargs)
        self.github=github

    def reconcile(self,applying=True):
        h=self.h
        def merged(payload):
            h.pr.update(merged=True,state='closed',merge_commit_sha=M)
            return {'merged':True,'sha':M}
        writer=FakeWriter(on_put=merged)
        args=SimpleNamespace(cache_dir=Path(self.tmp.name)/'cache',source_repo=h.repo,dependencies_dir=None)
        backend=Backend(args,h.project,writer)
        ready={'ready':True,'merging_requested':True,'executor_verified':True,'tooling':h.tooling,
               'protection':{'tested_tree_enforced':True}}
        # The approved automation policy on the fixture's main, as Activation.inspect parses it.
        policy=parse_policy(git(h.repo,'show',f'{h.tooling}:policy/automation.toml')+'\n')
        self.assertEqual(policy.approving_reviewers,(f'user:{self.reviewer}',))
        backend.activation=SimpleNamespace(policy=policy,inspect=lambda **kw:dict(ready),refresh=lambda:None)
        with patch.object(GitHub,'call',side_effect=self.github), \
                patch('sphereceti.merge_observation.prepare',side_effect=h.prepared):
            return reconcile(backend,lambda:[1],applying=applying),writer

    def test_all_green_record_without_formal_approval_leaves_the_pr_open(self):
        # The opted-in maintainer's complete record is posted (with --no-approve): a comment, no review.
        self.reviews=reviews_for(self.h.head,(self.reviewer,'COMMENTED',None,'User','COLLABORATOR'))
        result,writer=self.reconcile()
        item=result['results'][0]
        self.assertEqual(item['state'],'blocked');self.assertFalse(result['merge_attempted'])
        self.assertEqual(len(item['reasons']),1);self.assertTrue(item['reasons'][0].startswith('no qualifying approval'))
        self.assertEqual(writer.requests,[]);self.assertEqual(self.h.pr['state'],'open')

    def test_formal_approval_and_passing_decision_merge_once_pinned_to_the_head(self):
        self.reviews=reviews_for(self.h.head,(self.reviewer,'APPROVED',None,'User','COLLABORATOR'))
        preview,writer=self.reconcile(applying=False)
        self.assertEqual(preview['results'],[{'pr':1,'state':'would_merge','action':'merge','head':self.h.head}])
        self.assertEqual(writer.requests,[])
        result,writer=self.reconcile()
        self.assertEqual(writer.requests,[(f'repos/{REPO}/pulls/1/merge',{'sha':self.h.head,'merge_method':'squash'})])
        self.assertEqual(result['results'][0],{'pr':1,'head':self.h.head,'state':'merged','merge_commit':M})

    def test_formal_approval_does_not_replace_the_decision(self):
        self.reviews=reviews_for(self.h.head,(self.reviewer,'APPROVED',None,'User','COLLABORATOR'))
        self.h.comments=[]  # No official review record: the formal approval alone cannot merge.
        result,writer=self.reconcile()
        # No accepted review for the head: route back for review, never merge on the approval alone.
        self.assertEqual(result['results'][0]['state'],'needs_review');self.assertEqual(writer.requests,[])
        self.assertIn('no accepted official review for the current head',result['results'][0]['reasons'])

    def test_merging_false_is_read_only(self):
        h=self.h
        writer=FakeWriter()
        backend=Backend(SimpleNamespace(cache_dir=Path(self.tmp.name)/'c',source_repo=h.repo,dependencies_dir=None),h.project,writer)
        backend.activation=SimpleNamespace(policy=None,refresh=lambda:None,
            inspect=lambda **kw:{'ready':False,'merging_requested':False,'executor_verified':True})
        with patch.object(GitHub,'call',side_effect=AssertionError('no GitHub read after a disabled setup')):
            # Applying with switches off lists no work at all; previews are covered by RefreshTests.
            result=reconcile(backend,lambda:(_ for _ in ()).throw(AssertionError('enumerated')),applying=True)
            self.assertEqual(result['state'],'disabled')
        self.assertEqual(writer.requests,[])


class WorkflowTests(unittest.TestCase):
    def test_installed_workflow_is_the_read_only_packaged_template(self):
        installed=(ROOT/WORKFLOW).read_bytes()
        self.assertEqual(installed,(ROOT/'tools/ci/merge-controller.yml').read_bytes())
        text=installed.decode()
        # Activated for manual runs: write permissions and the controller selected; the schedule stays
        # commented out until the live race probe has proven GitHub's refusal (activation.md).
        self.assertIn('permissions:\n  contents: write\n  pull-requests: write\n  actions: write\n  issues: write\nconcurrency:',text)
        self.assertNotRegex(text,r'(?m)^\s+schedule:')  # Scheduled runs stay commented out.
        self.assertIn('  workflow_dispatch:\n',text)
        self.assertIn("if: github.ref == 'refs/heads/main'",text)
        self.assertIn('ref: ${{ github.sha }}\n          persist-credentials: false',text)
        self.assertEqual(re.findall(r'(?m)^ *CONTROLLER: (\S+)$',text),['apply'])
        self.assertIn('merge-doctor --executor',text)
        self.assertNotIn('secrets.',text);self.assertNotIn('pull_request',text)
        self.assertIn('SPHERECETI_MERGE_TOKEN: ${{ github.token }}',text)
        for use in re.findall(r'uses: (\S+)',text):self.assertRegex(use,r'@[0-9a-f]{40}$')


class InstalledFlowTests(unittest.TestCase):
    def test_real_cli_uses_main_policy_and_removes_writer_token_before_reads(self):
        from controller_fixture import installed_controller_smoke
        with tempfile.TemporaryDirectory() as t:installed_controller_smoke(None,Path(t))

    def test_new_auto_merge_request_blocks_shared_observation(self):
        from test_merge_observation import DecisionTests
        case=DecisionTests();case.setUp();case.pr['auto_merge']={'enabled_by':7}
        self.assertEqual(case.decision()['eligibility'],'blocked')

if __name__=='__main__':unittest.main()


class ControllerErrorDetailTests(unittest.TestCase):
    def test_an_unexpected_failure_is_named_but_still_refuses(self):
        """A refused workflow run once said only 'incomplete or unavailable controller evidence'
        (SphereCeti #117, 2026-12-01), which left the cause undiagnosable from its log."""
        import contextlib, io
        import sphereceti.cli as cli
        import sphereceti.merge_controller as controller
        for error, expected in ((KeyError('pull_requests'), "KeyError: 'pull_requests'"),
                                (subprocess.CalledProcessError(1, ['gh', 'api']), 'CalledProcessError'),
                                (ValueError('  two\n  lines  '), 'ValueError: two lines'),
                                (OSError(), 'OSError: no detail')):
            with self.subTest(error=type(error).__name__):
                err = io.StringIO()
                with patch.object(controller, 'run', side_effect=error), contextlib.redirect_stderr(err), \
                        self.assertRaises(SystemExit) as stop:
                    cli.main(['merge-control', '--pr', '1'])
                self.assertEqual(stop.exception.code, 2)
                text = err.getvalue()
                self.assertIn('incomplete or unavailable controller evidence (', text)
                self.assertIn(expected, text)
                self.assertEqual(text.count('\n'), 1)
