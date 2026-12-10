# SPDX-License-Identifier: Apache-2.0
"""The transitive import closure read from Lean `import` lines (tools/project/sphereceti/import_closure.py).

Moved with the reader from the carry-over experiment's tests (#293, branch review/carry-over-experiment
at 927a7dc, tests/test_carry_over_predict.py: HeaderTests and the closure cases). Lean is never run.
"""
import hashlib
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools/project'))
from sphereceti.gate import GateError
from sphereceti.import_closure import HeaderError, header_imports, import_closure, module_path

A = ('/-\nCopyright. /- nested -/ still a comment\n-/\nmodule\n\n'
     'public import SphereCeti.Z  -- the base\nimport TauCeti.Foo\n\n/-! # A -/\n-- a\n')
FILES = {
    'SphereCeti.lean': 'module\n\npublic import SphereCeti.Basic\n',
    'SphereCeti/Basic.lean': 'module\n\npublic import Mathlib.Data.Real.Basic\n',
    'SphereCeti/Z.lean': 'module\n\npublic import Mathlib.Data.Real.Basic\n-- z\n',
    'SphereCeti/A.lean': A,
    'SphereCeti/C.lean': 'module\n\npublic import Mathlib.Data.Real.Basic\n-- c\n',
    'SphereCeti/B.lean': 'module\n\npublic import SphereCeti.A\n\ntheorem b : 1 = 1 := rfl\n',
}


def tree(files):
    """(entries, read) for an in-memory tree: path -> (mode, oid), and oid -> bytes."""
    blobs = {}
    entries = {}
    for path, text in files.items():
        body = text if isinstance(text, bytes) else text.encode()
        oid = hashlib.sha1(b'blob %d\0' % len(body) + body).hexdigest()
        blobs[oid], entries[path] = body, ('100644', oid)

    def read(oid):
        if oid not in blobs:
            raise GateError('git cat-file failed: missing object')
        return blobs[oid]
    return entries, read


class ClosureTests(unittest.TestCase):
    def test_closure_follows_local_imports_and_lists_external_ones(self):
        entries, read = tree(FILES)
        found = import_closure(entries, ['SphereCeti/B.lean'], read)
        self.assertEqual(sorted(found['files']), ['SphereCeti/A.lean', 'SphereCeti/B.lean', 'SphereCeti/Z.lean'])
        self.assertEqual(found['external'], ['Mathlib.Data.Real.Basic', 'TauCeti.Foo'])
        self.assertEqual(found['problems'], [])

    def test_a_deleted_seed_has_no_imports(self):
        entries, read = tree(FILES)
        self.assertEqual(import_closure(entries, ['SphereCeti/Gone.lean'], read)['files'], {})

    def test_unreadable_or_unparseable_imports_are_problems(self):
        cases = {'missing module': ('module\n\nimport SphereCeti.Missing\n',
                                    'imports SphereCeti.Missing, but SphereCeti/Missing.lean is not in the tree'),
                 'unterminated comment': ('/- never closed\nmodule\n', 'unterminated block comment'),
                 'partial name': ('module\n\nimport SphereCeti.\n', 'a partial module name'),
                 'import without a name': ('module\n\nimport\n', 'an import without a module name'),
                 'not UTF-8': (b'module\n\nimport SphereCeti.A\n-- \xff\n', 'decode')}
        for name, (text, phrase) in cases.items():
            with self.subTest(name):
                entries, read = tree({**FILES, 'SphereCeti/B.lean': text})
                found = import_closure(entries, ['SphereCeti/B.lean'], read)
                self.assertTrue(any(phrase in p for p in found['problems']), found['problems'])
        with self.subTest('unreadable blob'):
            entries, _ = tree(FILES)
            found = import_closure(entries, ['SphereCeti/B.lean'], lambda oid: (_ for _ in ()).throw(GateError('gone')))
            self.assertEqual(found['problems'], ['SphereCeti/B.lean: gone'])


class HeaderTests(unittest.TestCase):
    def test_header_forms(self):
        text = ('/-\nCopyright\n-/\nmodule\n\nprelude\npublic import Mathlib.A -- why\n'
                'public meta import Lean.Elab\nmeta import all SphereCeti.«Odd Name».X\n'
                '/- between -/ import SphereCeti.B\n\npublic section\n-- import Not.A.Header\n')
        self.assertEqual(header_imports(text), ['Mathlib.A', 'Lean.Elab', 'SphereCeti.«Odd Name».X', 'SphereCeti.B'])
        self.assertEqual(module_path('SphereCeti.«Odd Name».X'), 'SphereCeti/Odd Name/X.lean')

    def test_header_ends_at_doc_comment_or_command(self):
        self.assertEqual(header_imports('module\nimport A\n/-! An import of B. -/\n'), ['A'])
        self.assertEqual(header_imports('import A\n/-- doc -/\ntheorem t : True := trivial\n'), ['A'])
        self.assertEqual(header_imports('-- import A\nimport B\n'), ['B'])
        self.assertEqual(header_imports(''), [])

    def test_an_import_after_the_header_or_a_byte_order_mark_is_not_trusted(self):
        # Lean rejects the first; for both, a reader that stopped early must not report a short closure.
        for text in ('module\nimport A\n/-! doc -/\nimport C\n', 'public section\npublic import A\n',
                     '﻿module\nimport A\n'):
            with self.subTest(text=text):
                with self.assertRaises(HeaderError):
                    header_imports(text)


if __name__ == '__main__':
    unittest.main()
