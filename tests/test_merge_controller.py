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
from sphereceti.merge_controller import Backend, Writer, formal_approval, local_lock, reconcile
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
    def __init__(self):
        self.activation={'ready':True,'executor_verified':True,'tooling':T,'policy_digest':'a','merging_requested':True,
                         'protection':{'tested_tree_enforced':True}}
        self.pr={'number':1,'state':'open','merged':False,'draft':False,'head':{'sha':H},'merge_commit_sha':None}
        self.decision={'eligibility':'eligible','action':'merge','head':H,'base':T,'tooling':T,'reasons':[],
                       'tested_tree':'5'*40,'head_tree':'5'*40}
        self.setups=0;self.observations=0;self.puts=[];self.refreshed=0
        self.change_setup=None;self.change_observation=None;self.on_refresh=None;self.ambiguous=False;self.reject=False
    def setup(self,applying):
        self.setups+=1
        return deepcopy(self.change_setup if self.setups==2 and self.change_setup is not None else self.activation)
    def state(self,number):return deepcopy(self.pr)
    def observation(self,number):
        self.observations+=1
        return deepcopy(self.change_observation if self.observations==2 and self.change_observation is not None else self.decision)
    def refresh(self):
        self.refreshed+=1
        if self.on_refresh:self.on_refresh()
    def merge(self,number,head):
        self.puts.append((number,head))
        if self.reject:raise RecordError('server refused the changed base/head or required checks')
        self.pr.update(merged=True,state='closed',merge_commit_sha=M)
        if self.ambiguous:raise RecordError('network timeout after PUT')
        return {'merged':True,'sha':M}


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


from sphereceti import controller_halt as halt_records
from sphereceti.merge_observation import LONGEST_WAIT
from sphereceti.review_post import ReadFailure

HALTS='issues?creator=github-actions%5Bbot%5D&state=all&per_page=100'
WALL=1796936400  # the backend's wall clock in these tests; GitHub's Date header below says the same
DATE='Thu, 10 Dec 2026 21:00:00 GMT'


class ObservationFactTests(unittest.TestCase):
    """Runs 48644672514 and 48646342637 refused #199, an eligible PR: one re-read failed, or differed
    byte for byte. The real decision through Backend: retried reads, pending PRs, decision facts."""
    def setUp(self):
        from test_auto_approval import RUN, REVIEWER, Harness
        self.tmp=tempfile.TemporaryDirectory();self.addCleanup(self.tmp.cleanup)
        self.h=Harness(Path(self.tmp.name),policy_paths=('SphereCeti/E8',),merging=True,
                       approving_reviewers=(f'user:{REVIEWER}',))
        self.run_id,self.reviewer=RUN,REVIEWER
        self.reviews=reviews_for(self.h.head,(REVIEWER,'APPROVED',None,'User','COLLABORATOR'))
        # Bot-authored issues: one acknowledged earlier halt (its comments are read) and a bot PR.
        old=halt_records.issue(99,3,'b'*40,{'status':'403','message':'nope'})
        self.halts=[{'number':5,'user':{'id':halt_records.BOT_ID,'login':halt_records.BOT_LOGIN,'type':'Bot'},
                     'body':old['body'],'created_at':'2026-11-24T10:00:00Z','updated_at':'2026-11-24T10:00:00Z'},
                    {'number':6,'user':{'id':halt_records.BOT_ID,'type':'Bot'},'pull_request':{},'body':'docs cache',
                     'updated_at':'2026-11-24T10:00:00Z'}]
        self.acks=[{'id':900,'user':{'id':REVIEWER,'type':'User'},'author_association':'COLLABORATOR',
                    'body':halt_records.ACKNOWLEDGE,'created_at':'2026-11-25T10:00:00Z','updated_at':'2026-11-25T10:00:00Z',
                    'issue_url':f'https://api.github.com/repos/{REPO}/issues/5'}]
        self.faults,self.sleeps,self.after_refresh={},[],None
        respond=self.h.respond
        def github(endpoint,**kwargs):
            key=endpoint.removeprefix(f'repos/{REPO}/')
            if self.faults.get(key):raise self.faults[key].pop(0)
            if key=='pulls/1/reviews?per_page=100':return [deepcopy(self.reviews)]
            if key==HALTS:return [deepcopy(self.halts)]
            if key=='issues/5/comments?per_page=100':return [deepcopy(self.acks)]
            return respond(endpoint,**kwargs)
        self.github=github

    def merged(self,payload):
        self.h.pr.update(merged=True,state='closed',merge_commit_sha=M)
        return {'merged':True,'sha':M}

    def reconcile(self,*,between=None,before_refresh=None,writer=None,setup=None,probe=None):
        h=self.h
        writer=writer or FakeWriter(on_put=self.merged)
        args=SimpleNamespace(cache_dir=Path(self.tmp.name)/'cache',source_repo=h.repo,dependencies_dir=None)
        backend=Backend(args,h.project,writer)
        backend.sleep,backend.wall=self.sleeps.append,lambda:WALL
        ready={'ready':True,'merging_requested':True,'executor_verified':True,'tooling':h.tooling,
               'protection':{'tested_tree_enforced':True},**(setup or {})}
        policy=parse_policy(git(h.repo,'show',f'{h.tooling}:policy/automation.toml')+'\n')
        # The real Activation's final refresh, over its decision-fact reader of the halt inventory.
        activation=Activation(args,h.project,writer,reader=backend.reader)
        inspections=[]
        def inspect(**kw):
            inspections.append(kw)
            if len(inspections)==2 and between:between()  # Between the first and the second observation.
            return dict(ready)
        activation.inspect,activation.policy,activation.reader=inspect,policy,backend.reader()
        backend.activation=activation
        refresh=backend.refresh
        def final():
            if before_refresh:before_refresh()  # After the second observation, before the last re-read.
            refresh()
            if self.after_refresh:self.after_refresh()
        backend.refresh=final
        with patch.object(GitHub,'call',side_effect=self.github), \
                patch('sphereceti.merge_observation.prepare',side_effect=h.prepared):
            found=halt_records.read(activation.reader,REPO,policy.authorized_reviewers)
            self.assertEqual(found['halted'],[])  # The earlier halt is acknowledged.
            result=reconcile(backend,lambda:[1],applying=True,probe=probe)
        return result,writer,backend

    def puts(self,writer):return [r for r in writer.requests if r[0].endswith('/merge')]

    def test_the_fixture_merges_and_keeps_the_fact_digest_in_the_evidence(self):
        result,writer,backend=self.reconcile()
        self.assertEqual(result['results'],[{'pr':1,'head':self.h.head,'state':'merged','merge_commit':M}])
        self.assertEqual(len(self.puts(writer)),1);self.assertEqual(backend.read_failures,[])
        check=result['final_check']
        self.assertEqual((check['pr'],check['head']),(1,self.h.head));self.assertRegex(check['fact_digest'],r'^[0-9a-f]{64}$')

    def test_a_transient_error_on_the_first_read_then_success_merges(self):
        for key,failure,kind in (('pulls/1',ReadFailure('Bad Gateway',status=502),'server error 502'),
                                 ('statuses',ReadFailure('read tcp: connection reset by peer',kind='connection'),'connection'),
                                 ('graphql',ReadFailure('no response within 60 seconds',kind='timeout'),'timeout')):
            with self.subTest(read=key):
                self.setUp()  # A new fixture has a new head, so its statuses endpoint is named here.
                key=f'commits/{self.h.head}/statuses?per_page=100' if key=='statuses' else key
                self.faults={key:[failure]}
                result,writer,backend=self.reconcile()
                self.assertEqual(result['results'][0]['state'],'merged');self.assertEqual(len(self.puts(writer)),1)
                self.assertEqual(self.sleeps,[5])
                [entry]=backend.read_failures
                self.assertEqual((entry['attempt'],entry['status'],entry['kind'],entry['retry_in']),(1,failure.status,kind,5))
                self.assertTrue(entry['read'].endswith(key) or 'review gates' in entry['read'],entry)

    def test_three_failures_leave_the_pr_pending_with_the_endpoint_and_error(self):
        key='pulls/1/reviews?per_page=100'
        self.faults={key:[ReadFailure('Service Unavailable',status=503)]*3}
        result,writer,backend=self.reconcile()
        [item]=result['results']
        self.assertEqual((result['state'],item['state']),('completed','pending'))  # Not a run failure, not a halt.
        self.assertEqual(item['read'],{'read':f'GET repos/{REPO}/{key}','error':'Service Unavailable','status':503,
                                       'kind':'server error 503','attempts':3})
        self.assertIn(f'GET repos/{REPO}/{key}: Service Unavailable (HTTP 503)',item['reason'])
        self.assertEqual((writer.requests,self.sleeps,len(backend.read_failures)),([],[5,15],3))
        self.assertNotIn('halt_issue',item)
        # The same at the final re-read: still pending, still no PUT.
        self.setUp()
        self.after_refresh=None
        self.faults={}
        def fail_final():self.faults[f'commits/{self.h.head}/statuses?per_page=100']=[ReadFailure('Bad Gateway',status=502)]*3
        result,writer,_=self.reconcile(before_refresh=fail_final)
        self.assertEqual((result['results'][0]['state'],result['state'],writer.requests),('pending','completed',[]))

    def test_retry_after_is_honoured(self):
        key=f'commits/{self.h.head}/statuses?per_page=100'
        self.faults={key:[ReadFailure('You have exceeded a secondary rate limit',status=403,headers={'retry-after':'42'})]}
        result,writer,backend=self.reconcile()
        self.assertEqual((result['results'][0]['state'],self.sleeps),('merged',[42]))
        self.assertEqual(backend.read_failures[0]['kind'],'secondary rate limit')
        # An exhausted primary limit whose reset is an hour away is reported at once: the PR waits.
        self.setUp();key=f'commits/{self.h.head}/statuses?per_page=100'  # A new fixture has a new head.
        self.faults={key:[ReadFailure('API rate limit exceeded',status=403,headers={
            'x-ratelimit-remaining':'0','x-ratelimit-reset':str(WALL+3600),'date':DATE})]}
        result,writer,_=self.reconcile()
        item=result['results'][0]
        self.assertEqual((item['state'],self.sleeps,writer.requests),('pending',[],[]))
        self.assertIn(f'beyond the {LONGEST_WAIT} s bound',item['reason'])

    def irrelevant(self):
        """Edits the decision never reads: labels, timestamps, counters, an unrelated comment, another
        status context, a COMMENTED review, the test-merge SHA, another bot PR."""
        h=self.h
        h.pr.update(labels=[{'name':'area:proof'}],updated_at='2026-12-10T21:00:00Z',comments=7,
                    merge_commit_sha='8'*40,requested_reviewers=[{'id':3}])
        h.comments.append({'id':10**9,'body':'Thanks, looks good!','user':{'id':5,'type':'User'},
                           'issue_url':f'https://api.github.com/repos/{REPO}/issues/1',
                           'created_at':'2026-12-10T21:00:00Z','updated_at':'2026-12-10T21:00:00Z'})
        h.statuses.append({**h.statuses[0],'id':h.statuses[0]['id']+10**6,'context':'ci/other','state':'failure'})
        self.reviews.append({'id':99,'user':{'id':5,'type':'User'},'state':'COMMENTED','commit_id':h.head,
                             'author_association':'CONTRIBUTOR'})
        h.run['updated_at']='2026-12-10T21:00:00Z'
        # Another CI job's progress: only the required `build` is read, by name.
        h.check_runs['check_runs'].append({'id':4,'name':'python-package','status':'in_progress','conclusion':None,
                                           'head_sha':h.head,'app':{'id':GITHUB_ACTIONS_APP}})
        self.halts.append({**self.halts[1],'number':7,'body':'another bot PR'})
        self.halts[0]['updated_at']='2026-12-10T21:00:00Z'

    def test_a_label_only_change_between_read_and_revalidation_still_merges(self):
        for when in ('before_refresh','between'):
            with self.subTest(when=when):
                self.setUp()
                result,writer,_=self.reconcile(**{when:self.irrelevant})
                self.assertEqual(result['results'][0]['state'],'merged',result['results'])
                self.assertEqual(len(self.puts(writer)),1)

    def decision_facts(self):
        """(fact, edit) for every decision fact of the controller's observation and final check."""
        from test_auto_approval import AUTHOR
        h=self.h;run=self.run_id
        status=lambda context:next(s for s in h.statuses if s['context']==context)
        contest={'id':10**9,'body':'Please justify.\n/sphereceti contest correctness: this lemma is false',
                 'user':{'id':AUTHOR,'type':'User'},'author_association':'CONTRIBUTOR',
                 'issue_url':f'https://api.github.com/repos/{REPO}/issues/1',
                 'created_at':'2026-12-10T21:00:00Z','updated_at':'2026-12-10T21:00:00Z'}
        new_halt=halt_records.issue(100,1,h.head,{'status':'403','message':'refused'})
        return (
            ('head',lambda:h.pr['head'].update(sha='4'*40)),
            ('head repository',lambda:h.pr['head']['repo'].update(full_name='fork/SphereCeti')),
            ('base',lambda:h.pr['base'].update(sha='4'*40)),
            ('base ref',lambda:h.pr['base'].update(ref='stack')),
            ('state',lambda:h.pr.update(state='closed')),
            ('merged',lambda:h.pr.update(merged=True)),
            ('draft',lambda:h.pr.update(draft=True)),
            ('mergeable',lambda:h.pr.update(mergeable_state='dirty')),
            ('auto-merge',lambda:h.pr.update(auto_merge={'enabled_by':{'id':7},'merge_method':'squash'})),
            ('description',lambda:h.pr.update(body='An edited description')),
            ('author',lambda:h.pr['user'].update(login='renamed')),
            ('changed files count',lambda:h.pr.update(changed_files=h.pr['changed_files']+1)),
            ('main',lambda:setattr(h,'current','4'*40)),
            ('file list',lambda:h.files[0].update(status='renamed',previous_filename='SphereCeti/E8/Old.lean')),
            ('trusted status trusted-build',lambda:status('trusted-build').update(state='failure')),
            ('trusted status trusted-scope',lambda:status('trusted-scope').update(target_url=status('trusted-scope')['target_url'][:-1]+'2')),
            ('trusted status trusted-merge',lambda:status('trusted-merge').update(description='Tested merge tree '+'9'*40+' with main '+h.tooling)),
            (f'run {run}',lambda:h.run.update(conclusion='failure')),
            (f'run {run} attempt 1 jobs',lambda:h.jobs[0].update(conclusion='cancelled')),
            ('main activity',lambda:h.activity[0].update(timestamp='2026-12-10T21:00:00Z')),
            ('sphereceti comments on #1',lambda:h.comments.append(contest)),
            ('formal reviews',lambda:self.reviews[0].update(state='DISMISSED')),
            ('review gates head',lambda:setattr(h,'gate_head','4'*40)),
            ('review decision',lambda:setattr(h,'review_decision','CHANGES_REQUESTED')),
            ('unresolved review threads',lambda:h.threads.append({'isResolved':False})),
            ('halt issues',lambda:self.halts.append({'number':8,'user':{'id':halt_records.BOT_ID,'type':'Bot'},
                                                     'body':new_halt['body'],'created_at':'2026-12-10T21:00:00Z'})),
            ('sphereceti comments on #5',lambda:self.acks[0].update(updated_at='2026-12-10T21:00:00Z')),
            # Main's required checks (halt #301): the rules, the `build` check runs and a `build` status.
            ('rules on main',lambda:h.rules[3]['parameters'].update(do_not_enforce_on_create=True)),
            ('required check runs build',lambda:next(r for r in h.check_runs['check_runs']
                                                     if r['name']=='build').update(conclusion='failure')),
            ('required status build',lambda:h.statuses.append({**h.statuses[0],'id':h.statuses[0]['id']+10**6,
                                                                'context':'build','state':'success'})))

    def test_each_decision_fact_change_blocks_with_its_name(self):
        for fact,edit in self.decision_facts():
            with self.subTest(fact=fact):
                self.setUp()
                fact,edit=next(item for item in self.decision_facts() if item[0]==fact)  # bound to this setUp
                result,writer,_=self.reconcile(before_refresh=edit)
                [item]=result['results']
                self.assertEqual((result['state'],item['state']),('revalidation_required','changed'),item)
                self.assertTrue(item['reason'].startswith(f'changed: {fact}: '),item['reason'])
                self.assertEqual(item['changes'][0]['fact'],fact);self.assertEqual(writer.requests,[])

    def test_the_fact_set_is_exactly_the_tested_one(self):
        """A fact added without a test, or removed from the fact set, fails here or above."""
        result,_,backend=self.reconcile()
        facts=set(backend.observer.facts())|set(backend.activation.reader.facts())
        self.assertEqual(facts,{fact for fact,_ in self.decision_facts()})

    def test_a_decision_fact_change_between_the_two_observations_blocks(self):
        for fact,edit in (('formal reviews',lambda:self.reviews[0].update(state='DISMISSED')),
                          ('trusted status trusted-build',lambda:next(s for s in self.h.statuses
                                                                       if s['context']=='trusted-build').update(state='failure')),
                          ('unresolved review threads',lambda:self.h.threads.append({'isResolved':False})),
                          ('description',lambda:self.h.pr.update(body='edited'))):
            with self.subTest(fact=fact):
                self.setUp()  # The edits read self.h and self.reviews when they run.
                result,writer,_=self.reconcile(between=edit)
                [item]=result['results']
                self.assertEqual((result['state'],item['state']),('revalidation_required','changed'))
                self.assertTrue(item['reason'].startswith(f'changed: {fact}: '),item['reason'])
                self.assertEqual(writer.requests,[])

    def test_unresolved_threads_or_a_missing_github_approval_block_before_any_put(self):
        for edit,reason in ((lambda:self.h.threads.append({'isResolved':False}),
                             '1 unresolved review thread: the ruleset requires every thread resolved before merging'),
                            (lambda:setattr(self.h,'review_decision','REVIEW_REQUIRED'),
                             "GitHub's review decision is 'REVIEW_REQUIRED', not 'APPROVED'")):
            with self.subTest(reason=reason):
                self.setUp();edit()
                result,writer,_=self.reconcile()
                item=result['results'][0]
                self.assertEqual((item['state'],item['reasons'],writer.requests),('blocked',[reason],[]))

    def test_an_unclear_put_is_read_back_with_retries_and_never_repeated(self):
        test=self
        class Unclear(FakeWriter):
            """The merge lands, but the PUT's answer is lost (HTTP 502); the first read-back fails too."""
            def run(writer,command,payload,env):
                if payload is None:return super().run(command,payload,env)
                writer.requests.append((command[4],payload))
                test.merged(payload)
                test.faults['pulls/1']=list(writer.readback)
                return subprocess.CompletedProcess(command,1,'','gh: HTTP 502 (https://api.github.com/)')
        for readback,state in (([ReadFailure('read tcp: connection reset by peer',kind='connection')],'merged_observed'),
                               ([ReadFailure('Bad Gateway',status=502)]*3,'unconfirmed')):
            with self.subTest(state=state):
                self.setUp()
                writer=Unclear();writer.readback=readback
                result,writer,backend=self.reconcile(writer=writer)
                [item]=result['results']
                self.assertEqual(item['state'],state);self.assertEqual(len(self.puts(writer)),1)  # Never a second PUT.
                self.assertEqual(self.sleeps,[5] if state=='merged_observed' else [5,15])
                self.assertEqual([f['read'] for f in backend.read_failures],[f'GET repos/{REPO}/pulls/1']*len(readback))
                self.assertEqual(result['state'],'completed' if state=='merged_observed' else 'unconfirmed')
                self.assertNotIn('halt_issue',item)

    def test_an_unexpected_refusal_still_halts_exactly_as_before(self):
        class Refusing(FakeWriter):
            def run(writer,command,payload,env):
                if payload is None:return super().run(command,payload,env)
                writer.requests.append((command[4],payload))
                if command[4].endswith('/issues'):return subprocess.CompletedProcess(command,0,'{"number": 31}','')
                return subprocess.CompletedProcess(command,1,'','gh: Resource not accessible by integration (HTTP 403)')
        with patch.dict(os.environ,{'GITHUB_RUN_ID':'100'}):
            result,writer,_=self.reconcile(writer=Refusing())
        item=result['results'][0]
        self.assertEqual((result['state'],item['state'],item['halt_issue']),('stopped','rejected_unexpected',31))
        self.assertEqual(item['refusal'],{'status':'403','message':'Resource not accessible by integration'})
        self.assertEqual([(r[0].rsplit('/',1)[-1],r[1] and r[1].get('title')) for r in writer.requests],
                         [('merge',None),('issues',halt_records.TITLE)])

    def test_the_race_probe_holds_after_the_new_final_check_and_proves_the_refusal(self):
        h,moved,clock=self.h,'4'*40,[0.0]
        polls=[]
        respond=self.github
        def github(endpoint,**kwargs):
            if endpoint==f'repos/{REPO}/commits/main' and self.holding:
                polls.append(endpoint)
                if len(polls)>2:h.current=moved  # Another PR lands while the probe holds.
            return respond(endpoint,**kwargs)
        self.github,self.holding=github,False
        self.after_refresh=lambda:setattr(self,'holding',True)
        class Strict(FakeWriter):
            def run(writer,command,payload,env):
                if payload is None:return super().run(command,payload,env)
                writer.requests.append((command[4],payload))
                return subprocess.CompletedProcess(command,1,'','gh: Head branch is not up to date with the base branch (HTTP 405)')
        def sleep(seconds):self.sleeps.append(seconds);clock[0]+=seconds
        with patch.object(Backend,'clock',staticmethod(lambda:clock[0])),patch.object(Backend,'sleep',staticmethod(sleep)):
            result,writer,_=self.reconcile(writer=Strict(),setup={'executor':{'run':{'event':'workflow_dispatch'}}},
                                           probe='race')
        self.assertEqual(result['probe'],{
            'mode':'race','proof':True,'outcome':'rejected_stale',
            'final_check':{'action':'merge','main':h.tooling,'tested_tree':git(h.repo,'rev-parse',h.head+'^{tree}'),'head':h.head},
            'main_moved_to':moved,'refusal':{'status':'405','message':'Head branch is not up to date with the base branch'}})
        self.assertEqual((result['state'],len(self.puts(writer)),self.sleeps),('rejected',1,[15,15]))


MISSING='required check "build" has no run on {sha}; push a commit or close and reopen the PR to start it'


class RequiredCheckTests(unittest.TestCase):
    """Halt #301 (run 49067183737): GitHub refused #126 at 00f0f3b with HTTP 405 `Repository rule
    violations found`. Ruleset 21449770 requires `build`, and no ci.yml run had ever been created for
    that head; the trusted checks were green and the PR approved, so the decision noticed nothing.
    The real decision through Backend, as in ObservationFactTests."""
    setUp,merged,reconcile,puts=(ObservationFactTests.setUp,ObservationFactTests.merged,
                                 ObservationFactTests.reconcile,ObservationFactTests.puts)

    def build(self):return next(r for r in self.h.check_runs['check_runs'] if r['name']=='build')

    def drop_build(self):
        self.h.check_runs['check_runs']=[r for r in self.h.check_runs['check_runs'] if r['name']!='build']

    def status(self,context,state,offset=1):
        s=self.h.statuses[0]
        return {**s,'id':s['id']+10**6+offset,'context':context,'state':state,'description':'CI'}

    def assert_not_attempted(self,result,writer,state,reasons):
        [item]=result['results']
        self.assertEqual((result['state'],item['state'],item['reasons']),('completed',state,reasons),item)
        self.assertEqual(writer.requests,[]);self.assertFalse(result['merge_attempted'])  # No PUT, no halt issue.
        self.assertNotIn('graphql',self.h.calls)  # GitHub's review gates are read only for a PR that would merge.
        return item

    def test_a_missing_required_check_waits_and_never_halts(self):
        cases=(('no build run at all (#126)',self.drop_build),
               ('a build run from another App',lambda:self.build()['app'].update(id=99)),
               ('a build run on another head',lambda:self.build().update(head_sha='4'*40)))
        for name,edit in cases:
            with self.subTest(name):
                self.setUp();edit()
                result,writer,_=self.reconcile()
                item=self.assert_not_attempted(result,writer,'waiting',[MISSING.format(sha=self.h.head[:7])])
                self.assertEqual(item['required_checks'],[{'context':'build','integration_id':GITHUB_ACTIONS_APP,
                                                           'state':'missing','observed':None,'check_run':None,'status':None}])

    def test_a_pending_required_check_waits(self):
        for name,edit,observed in (('queued',lambda:self.build().update(status='queued',conclusion=None),'queued'),
                                   ('in progress',lambda:self.build().update(status='in_progress',conclusion=None),'in_progress'),
                                   ('a pending commit status',lambda:self.h.statuses.append(self.status('build','pending')),
                                    'pending')):
            with self.subTest(name):
                self.setUp();edit()
                result,writer,_=self.reconcile()
                self.assert_not_attempted(result,writer,'waiting',[f'required check "build" is {observed} on {self.h.head[:7]}'])

    def test_a_failed_required_check_blocks_without_a_halt(self):
        concluded=lambda conclusion:[f'required check "build" concluded {conclusion} on {self.h.head[:7]}']
        for conclusion in ('failure','cancelled','timed_out','skipped'):
            with self.subTest(conclusion=conclusion):
                self.setUp();self.build().update(conclusion=conclusion)
                result,writer,_=self.reconcile()
                self.assert_not_attempted(result,writer,'blocked',concluded(conclusion))
        # A newer re-run decides, whichever way it went; a commit status of the same name counts too.
        self.setUp();self.build().update(conclusion='failure')
        self.h.check_runs['check_runs'].append({**self.build(),'id':9,'conclusion':'success'})
        result,writer,_=self.reconcile()
        self.assertEqual(result['results'][0]['state'],'merged');self.assertEqual(len(self.puts(writer)),1)
        self.setUp();self.h.check_runs['check_runs'].append({**self.build(),'id':9,'conclusion':'failure'})
        result,writer,_=self.reconcile()
        self.assert_not_attempted(result,writer,'blocked',concluded('failure'))
        self.setUp();self.h.statuses.append(self.status('build','error'))
        result,writer,_=self.reconcile()
        self.assert_not_attempted(result,writer,'blocked',concluded('error'))

    def test_all_required_checks_green_proceed_and_the_ruleset_decides_which(self):
        result,writer,backend=self.reconcile()
        self.assertEqual(result['results'],[{'pr':1,'head':self.h.head,'state':'merged','merge_commit':M}])
        self.assertEqual(len(self.puts(writer)),1)
        first=f'commits/{self.h.head}/check-runs?check_name=build&filter=all&per_page=100'
        for read in ('rules/branches/main?per_page=100',first):
            # Read for the decision and again by each later observation and the final check.
            self.assertGreaterEqual(self.h.calls.count(f'repos/{REPO}/{read}'),3,read)
        # The ruleset, not the controller, names the checks: a trusted context it lists is gated too, and
        # a context it requires from any producer can be a commit status.
        for listed,extra,state,reason in (
                ([{'context':'trusted-build','integration_id':GITHUB_ACTIONS_APP}],None,'merged',None),
                ([{'context':'ci/lint'}],'success','merged',None),
                ([{'context':'ci/lint'}],None,'waiting',MISSING.replace('build','ci/lint')),
                ([{'context':'ci/lint'}],'failure','blocked','required check "ci/lint" concluded failure on {sha}')):
            with self.subTest(listed=listed,extra=extra):
                self.setUp()
                if extra:self.h.statuses.append(self.status('ci/lint',extra))
                self.h.rules[3]['parameters']['required_status_checks']+=listed
                result,writer,_=self.reconcile()
                if state=='merged':
                    self.assertEqual(result['results'][0]['state'],'merged');self.assertEqual(len(self.puts(writer)),1)
                else:self.assert_not_attempted(result,writer,state,[reason.format(sha=self.h.head[:7])])

    def test_a_check_that_starts_after_the_first_observation_is_a_changed_fact(self):
        for when in ('between','before_refresh'):
            with self.subTest(when=when):
                self.setUp()
                result,writer,_=self.reconcile(**{when:lambda:self.h.check_runs['check_runs'].append(
                    {**self.build(),'id':9,'status':'queued','conclusion':None})})
                [item]=result['results']
                self.assertEqual((result['state'],item['state']),('revalidation_required','changed'))
                self.assertTrue(item['reason'].startswith('changed: required check runs build: '),item['reason'])
                self.assertEqual(writer.requests,[])

    def refusing(self,on_put):
        """GitHub's ruleset refuses the PUT with its generic 405, as for #126; `on_put` is the moment."""
        class RuleViolation(FakeWriter):
            def run(writer,command,payload,env):
                if payload is None:return super().run(command,payload,env)
                writer.requests.append((command[4],payload))
                if command[4].endswith('/issues'):return subprocess.CompletedProcess(command,0,'{"number": 31}','')
                on_put()
                return subprocess.CompletedProcess(command,1,'','gh: Repository rule violations found (HTTP 405)')
        return RuleViolation()

    def test_a_ruleset_refusal_rereads_the_required_checks_before_classifying(self):
        rerun=lambda **change:lambda:self.h.check_runs['check_runs'].append({**self.build(),'id':9,**change})
        for name,on_put,state,reason in (
                ('a re-run queued after the final check',rerun(status='queued',conclusion=None),'rejected_waiting',
                 'required check "build" is queued on {sha}'),
                ('a re-run that failed',rerun(conclusion='failure'),'rejected_blocked',
                 'required check "build" concluded failure on {sha}'),
                ('no build run any more',self.drop_build,'rejected_waiting',MISSING)):
            with self.subTest(name):
                self.setUp()
                with patch.dict(os.environ,{'GITHUB_RUN_ID':'100'}):
                    result,writer,_=self.reconcile(writer=self.refusing(on_put))
                [item]=result['results']
                reason=reason.format(sha=self.h.head[:7])
                self.assertEqual((result['state'],item['state'],item['reasons']),('rejected',state,[reason]),item)
                self.assertEqual(item['refusal'],{'status':'405','message':'Repository rule violations found'})
                self.assertIn(reason,item['reason']);self.assertNotIn('halt_issue',item)
                self.assertEqual([r[0].rsplit('/',1)[-1] for r in writer.requests],['merge'])  # One PUT, no halt issue.
        # Every required check green at that moment, or the re-read itself unreadable: unexpected, a halt.
        for name,on_put,detail in (('green',lambda:None,None),
                                   ('unreadable',lambda:self.faults.update({'rules/branches/main?per_page=100':
                                                                            [ReadFailure('Bad Gateway',status=502)]*3}),
                                    'required_checks_error')):
            with self.subTest(name):
                self.setUp()
                with patch.dict(os.environ,{'GITHUB_RUN_ID':'100'}):
                    result,writer,_=self.reconcile(writer=self.refusing(on_put))
                item=result['results'][0]
                self.assertEqual((result['state'],item['state'],item['halt_issue']),('stopped','rejected_unexpected',31))
                self.assertEqual([r[0].rsplit('/',1)[-1] for r in writer.requests],['merge','issues'])
                if detail:self.assertIn('rules/branches/main?per_page=100: Bad Gateway',item[detail])
                else:self.assertEqual([c['state'] for c in item['required_checks']],['success'])

    def test_transient_failures_of_the_required_check_reads_are_retried(self):
        runs=f'commits/{self.h.head}/check-runs?check_name=build&filter=all&per_page=100'
        for key,failure in (('rules/branches/main?per_page=100',ReadFailure('Bad Gateway',status=502)),
                            (runs,ReadFailure('read tcp: connection reset by peer',kind='connection'))):
            with self.subTest(read=key):
                self.setUp()
                runs=f'commits/{self.h.head}/check-runs?check_name=build&filter=all&per_page=100'
                key=runs if key.startswith('commits/') else key
                self.faults={key:[failure]}
                result,writer,backend=self.reconcile()
                self.assertEqual(result['results'][0]['state'],'merged');self.assertEqual(len(self.puts(writer)),1)
                self.assertEqual(self.sleeps,[5])
                [entry]=backend.read_failures
                self.assertEqual((entry['read'],entry['attempt'],entry['retry_in']),(f'GET repos/{REPO}/{key}',1,5))
        # Still failing after three attempts: the PR is pending, with the read named; no PUT, no halt.
        self.setUp()
        runs=f'commits/{self.h.head}/check-runs?check_name=build&filter=all&per_page=100'
        self.faults={runs:[ReadFailure('Service Unavailable',status=503)]*3}
        result,writer,backend=self.reconcile()
        [item]=result['results']
        self.assertEqual((result['state'],item['state'],writer.requests,self.sleeps),('completed','pending',[],[5,15]))
        self.assertEqual(item['read'],{'read':f'GET repos/{REPO}/{runs}','error':'Service Unavailable','status':503,
                                       'kind':'server error 503','attempts':3})
