"""Regression for the primed theorem accidentally omitted by the old audit."""
import unittest
from pathlib import Path
from audit import theorem_names


class TheoremNamesTest(unittest.TestCase):
    def test_actual_primed_theorem_is_distinct(self):
        source = (Path(__file__).parent / 'ResidualProcesses/CDFEquicontinuous.lean').read_text()
        names = theorem_names(source)
        stem = 'ResidualProcesses.CDFEquicontinuous.equicontinuous_convergence_of_cdf'
        self.assertIn(stem, names)
        self.assertIn(stem + "'", names)
        self.assertEqual(len(names), len(set(names)))

    def test_namespaces_and_comments_preserve_primed_identifiers(self):
        source = '''namespace Outer
/- theorem commented' : True := by trivial -/
namespace Inner
@[simp] theorem fact' : True := by trivial
/-- A multiline comment
 theorem commented'' : True := by trivial
-/
theorem fact'' : True := by trivial
end Inner
theorem fact : True := by trivial
end Outer
'''
        self.assertEqual(theorem_names(source), ["Outer.Inner.fact'", "Outer.Inner.fact''", 'Outer.fact'])


if __name__ == '__main__':
    unittest.main()
