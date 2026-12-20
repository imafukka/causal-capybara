"""Small regression tests for the trusted translation and fixture collection code."""

import ast
import unittest
from unittest.mock import patch

import extract
from runs import project, ratio


class TranslationTests(unittest.TestCase):
    def test_sign_change_reaches_lean_input(self):
        tree = extract.read("observational.py")
        branch = extract.branch(extract.function(tree, "aipw"))
        score = extract.assignment(branch.body[0], "psi_i")
        self.assertIsInstance(score.left.op, ast.Add)
        original = extract.read
        score.left.op = ast.Sub()
        with patch.object(extract, "read", lambda f: tree if f == "observational.py" else original(f)):
            changed = extract.generate()
        self.assertNotEqual(changed, extract.OUTPUT.read_text(encoding="utf-8"))

    def test_unknown_operations_fail_closed(self):
        for expr in ("abs(x)", "x ** 3", "x // 2", "x + new_input", "x + True"):
            with self.subTest(expr=expr), self.assertRaises(ValueError):
                extract.render(ast.parse(expr, mode="eval").body, {"x": "x"})

    def test_iv_denominator_change_is_rejected(self):
        tree = extract.read("iv.py")
        stage = extract.function(tree, "_just_identified")
        stage[5] = ast.parse("denom = float(zt @ yt)").body[0]
        original = extract.read
        with patch.object(extract, "read", lambda f: tree if f == "iv.py" else original(f)):
            with self.assertRaisesRegex(ValueError, "expected denom"):
                extract.generate()

    def test_targeting_reduction_is_guarded(self):
        tree = extract.read("causalml.py")
        loop = extract.unique(n for n in extract.function(tree, "fluctuate")
                              if isinstance(n, ast.For))
        extract.binding(loop.body, "info").args[0].func.attr = "mean"
        original = extract.read
        with patch.object(extract, "read", lambda f: tree if f == "causalml.py" else original(f)):
            with self.assertRaisesRegex(ValueError, "targeting reduction"):
                extract.generate()

    def test_float_is_exact(self):
        self.assertEqual(ratio(0.1), "some (3602879701896397, 36028797018963968)")
        with self.assertRaises(ValueError):
            ratio(float("nan"))

    def test_missing_references_remain_distinct(self):
        example = dict(status="ok", method="x", sample_flow=[{"n": 2}], assumptions=[],
                       artifacts=[{"id": "a"}], diagnostics=[{"artifact_ids": ["b", "a"]}],
                       p_value=None, se=None, ci_low=None, ci_high=None)
        self.assertIn("[0], [1, 0]", project("x", example))


if __name__ == "__main__":
    unittest.main()
