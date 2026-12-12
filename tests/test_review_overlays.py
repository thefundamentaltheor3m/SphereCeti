# SPDX-License-Identifier: Apache-2.0
"""SphereCeti's prompt overlays reach the effective rubrics that the review engine reads.

A file in `tools/review/project/` replaces the imported rubric of the same name in the effective
prompt copy written by `review_resources.stage_engine`; the imported rubrics stay byte-identical.
The prompts checked here are built by the staged engine's own `reviewers.build_prompt`, in a
fresh offline interpreter.
"""
import ast
import difflib
import importlib.util
import json
from pathlib import Path
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
REVIEW = ROOT / 'tools' / 'review'
sys.path.insert(0, str(ROOT / 'tools' / 'project'))
from sphereceti import review_resources

spec = importlib.util.spec_from_file_location('review_test_harness', ROOT / 'scripts/run_review_tests.py')
harness = importlib.util.module_from_spec(spec)
spec.loader.exec_module(harness)

OVERLAYS = {'_common.md', 'api-design.md', 'attribution.md', 'reuse.md', 'scope.md'}
SHARED = '## Lemmas about a SphereCeti definition: the call-site test'
CRITERION = ('Keep a lemma when it lets callers use a SphereCeti definition without unfolding it '
             'or repeating a conversion. If the pinned upstream theorem already applies directly '
             'at the call site, use it. A one-line proof is fine either way.')
# What counts as direct use, and how reviewers weigh call-site evidence.
EVIDENCE = (
    'Test it without the lemma under judgment; for a `@[simp]` lemma, exclude it with '
    '`simp [-<lemma>]`.',
    'The upstream theorem applies directly when one of these closes the consumer goal: `exact`, '
    'term application, or `simp`/`simpa using <upstream lemma>` with only the default simp set, '
    'naming no definition-specific lemma.',
    'Any caller step that names a definition-specific rewrite or unfolding is a conversion. That '
    "includes a bridge equation, the definition's `_apply` or `_def` lemma, `unfold`, `delta`, "
    '`change` and `show`, and a `simp only` list that adds such lemmas.',
    "If the definition's own `_apply` or bridge lemma is already `@[simp]`, plain `simp`/`simpa` "
    'uses it without naming it, so that use counts as direct.',
    'A finding or approval that rests on call-site evidence says which kind it has.',
    'Compiled evidence settles the question.',
    'It cannot override a compiled example in the PR discussion, and the finding must say that it '
    'was inspected only.',
    'already contains a compiled call-site example, take it into account and cite it.',
)
# A compiled call site counts only from a downstream module, which cannot unfold a plain `def`.
DOWNSTREAM = (
    'a compiled call site counts only when it is compiled as a downstream module: a file that '
    "begins with `module` and `public import`s the PR's module, as a consumer would.",
    'A plain-import file and code inside the defining module do not count.',
    'so a plain `def` in a `module` that is not marked `@[expose]` cannot be unfolded by importing '
    'modules,',
    'Evidence from inside the defining module, such as "the lemma body already uses X", is not '
    'call-site evidence.',
)
# A roadmap target gets no exemption from the duplication of dependency API.
ROADMAP_TARGET = ('That a lemma states a roadmap target exempts it from counting as a duplicate of '
                  'the roadmap module, not from counting as a duplicate of dependency API.')
RECORD = 'https://github.com/thefundamentaltheor3m/SphereCeti/pull/'
# The disputes the call-site test settles: the review records on either side and the compiled
# call-site snippets checked against the PR heads. #58 is the one example on the duplicate side.
DISPUTES = {
    '#72': ([RECORD + '72#issuecomment-7244762745', RECORD + '72#issuecomment-7595047957',
             RECORD + '72#issuecomment-7596405019'],
            ('The bridge is not `@[simp]`, and rewriting by it is a conversion, so both lemmas are '
             'API',)),
    '#58': ([RECORD + '58#issuecomment-7246822814', RECORD + '58#issuecomment-7595608329',
             RECORD + '58#issuecomment-7596404378', RECORD + '58#issuecomment-7653244569',
             RECORD + '58#issuecomment-7653393239'],
            ('That reasoning was wrong: it compared against the wrong upstream lemma.',
             'noting that roadmap-target status does not exempt duplication of dependency API',
             'on `0 < (mobiusInv z).im`, `simpa using TauCeti.im_neg_inv_pos.mpr hz` succeeds, '
             'while `simpa [-mobiusInv_apply] using TauCeti.im_neg_inv_pos.mpr hz` fails',
             'So `mobiusInv_im_pos` is a duplicate: reuse asks to delete it, and api-design '
             'must not ask for it.',
             'The roadmap target `Suggested.Contour.mobiusInv_im_pos` stays, connectable by '
             '`simpa using TauCeti.im_neg_inv_pos.mpr hz`.',
             'search the pins for the upstream statement closest in form to the consumer goal '
             'before concluding that a conversion is needed.')),
    '#119': ([RECORD + '119#issuecomment-7148914480', RECORD + '119#issuecomment-7176615674',
              RECORD + '119#issuecomment-7646878132', RECORD + '119#issuecomment-7647205007'],
             ('Those bodies are in the defining module, which can see the definition. So can a '
              'plain-import scratch file, and the direct attempts succeed there.',
              'Compiled evidence, a downstream `module` that `public import`s '
              '`SphereCeti.Analysis.InnerProductSpace.PiL2`, checked against the PR head 1afa988',
              'fail with "definition is not exposed: `Set.periodicRepetition`"',
              "So the three lemmas are the definition's API, and reuse must not flag them.")),
}
# Earlier drafts of the test treated some of these steps as direct use; they are conversions.
SUPERSEDED = ('holds by `rfl`', 'after only `simp only [<def>_apply]`')
# An earlier draft kept #58's lemma as API; it was a duplicate of `TauCeti.im_neg_inv_pos`.
SUPERSEDED_58 = "So `mobiusInv_im_pos` is the definition's API"


def flat(text):
    return ' '.join(text.split())


def section(text, heading):
    start = text.index(heading)
    end = text.find('\n## ', start + len(heading))
    return text[start:] if end < 0 else text[start:end + 1]


def default_rubrics():
    tree = ast.parse((REVIEW / 'runner/review.py').read_text())
    return next(ast.literal_eval(n.value) for n in tree.body if isinstance(n, ast.Assign)
                and any(isinstance(t, ast.Name) and t.id == 'DEFAULT_RUBRICS' for t in n.targets))


class ReviewOverlayTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.temp = tempfile.TemporaryDirectory(prefix='sphereceti-overlays-')
        root = Path(cls.temp.name)
        cls.staged = root / 'engine'
        cls.staged.mkdir()
        cls.info = review_resources.stage_engine(cls.staged)
        cls.rubrics = default_rubrics()
        script = root / 'prompts.py'
        script.write_text(
            'import json, pathlib, sys\n'
            f'staged = pathlib.Path({str(cls.staged)!r})\n'
            'sys.path.insert(0, str(staged / "runner"))\n'
            'import reviewers\n'
            f'print(json.dumps({{r: reviewers.build_prompt(staged / "effective-rubrics", r, "CONTEXT", '
            f'"MARKER") for r in {cls.rubrics!r}}}))\n')
        result = harness.run_script(script)
        if result.returncode:
            raise AssertionError(result.stderr)
        cls.prompts = json.loads(result.stdout)

    @classmethod
    def tearDownClass(cls):
        cls.temp.cleanup()

    def test_each_overlay_replaces_the_imported_rubric_of_the_same_name(self):
        overlays = {p.name for p in (REVIEW / 'project').iterdir() if p.is_file()}
        self.assertEqual(overlays, OVERLAYS)
        effective = self.staged / 'effective-rubrics'
        for path in sorted((REVIEW / 'rubrics').rglob('*')):
            if not path.is_file():
                continue
            name = path.relative_to(REVIEW / 'rubrics').as_posix()
            with self.subTest(rubric=name):
                # The imported original is staged unchanged; only the effective copy is replaced.
                self.assertEqual((self.staged / 'rubrics' / name).read_bytes(), path.read_bytes())
                source = REVIEW / 'project' / name if name in overlays else path
                self.assertEqual((effective / name).read_bytes(), source.read_bytes())
        for name in overlays:
            with self.subTest(overlay=name):
                # An overlay that names no imported rubric would never reach a prompt.
                self.assertTrue((REVIEW / 'rubrics' / name).is_file())
        staged = {p.relative_to(effective).as_posix(): p.read_bytes()
                  for p in effective.rglob('*') if p.is_file()}
        self.assertEqual(self.info['effective_rubrics_digest'], review_resources.digest(staged))

    def test_reuse_and_api_design_prompts_carry_the_same_call_site_test(self):
        shared = section((REVIEW / 'project/reuse.md').read_text(), SHARED)
        self.assertEqual(section((REVIEW / 'project/api-design.md').read_text(), SHARED), shared)
        self.assertIn(CRITERION, flat(shared))
        for rubric, title in (('reuse', '# Reuse and duplication'), ('api-design', '# Public API')):
            with self.subTest(rubric=rubric):
                prompt = self.prompts[rubric]
                self.assertIn(CRITERION, flat(prompt))
                for rule in EVIDENCE + DOWNSTREAM + (ROADMAP_TARGET,):
                    self.assertIn(rule, flat(prompt))
                self.assertLess(prompt.index(title), prompt.index(shared))
                self.assertLess(prompt.index(shared), prompt.index('# This pull request'))
        for rubric in set(self.rubrics) - {'reuse', 'api-design'}:
            with self.subTest(rubric=rubric):
                self.assertNotIn(SHARED, self.prompts[rubric])

    def test_each_dispute_is_recorded_as_a_regression_example(self):
        for rubric in ('reuse', 'api-design'):
            examples = flat(section(self.prompts[rubric], SHARED))
            for pr, (records, outcomes) in DISPUTES.items():
                with self.subTest(rubric=rubric, pr=pr):
                    start = examples.index(f'**{pr}, ')
                    end = examples.find(' - **', start)
                    example = examples[start:] if end < 0 else examples[start:end]
                    for record in records:
                        self.assertIn(record, example)
                    for outcome in outcomes:
                        self.assertIn(outcome, example)

    def test_superseded_characteristic_lemma_rule_is_replaced(self):
        self.assertNotIn('claim duplication only by showing how consumers can use an existing public '
                         'theorem without unfolding', flat(self.prompts['reuse']))
        for rubric in ('reuse', 'api-design'):
            for text in SUPERSEDED + (SUPERSEDED_58,):
                with self.subTest(rubric=rubric, text=text):
                    self.assertNotIn(text, flat(self.prompts[rubric]))
        self.assertIn('A lemma that a pinned upstream theorem already provides at the call site is '
                      'not missing: apply the call-site test below before asking for one.',
                      flat(self.prompts['api-design']))

    def test_api_design_overlay_only_adds_to_the_imported_rubric(self):
        imported = (REVIEW / 'rubrics/api-design.md').read_text().splitlines()
        overlay = (REVIEW / 'project/api-design.md').read_text().splitlines()
        changes = difflib.SequenceMatcher(None, imported, overlay, autojunk=False).get_opcodes()
        self.assertEqual({tag for tag, *_ in changes}, {'equal', 'insert'})


if __name__ == '__main__':
    unittest.main()
