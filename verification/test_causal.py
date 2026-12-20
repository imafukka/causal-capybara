"""Finite causal examples with independent targets for the Python engines."""

from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
import sys
from types import SimpleNamespace
import unittest

import numpy as np
import pandas as pd

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "engines/python"))
from capy_py import did, iv, observational, rct, rd, stats, synth
from capy_py.contracts import run_method


def contrast(y, z):
    return Q(sum(v for v, a in zip(y, z) if a), sum(z)) - Q(
        sum(v for v, a in zip(y, z) if not a), len(z) - sum(z))


def spec(design, estimand, **extra):
    return dict(id="spec_causal", schema="capy.spec", version=1, design=design, seed=7,
                estimand=estimand, roles=dict(treatment="d", outcome="y", **extra))


class CausalTests(unittest.TestCase):
    def test_all_assignments(self):
        y0 = [0, 7, 2, 1, 4, 8]
        effect = [1, 2, 4, 6, 9, -1]
        d0, d1 = [1, 0, 0, 0, 0, 0], [1, 1, 1, 1, 0, 0]
        trial, first, reduced = [], [], []
        for assignment in combinations(range(6), 3):
            z = [int(i in assignment) for i in range(6)]
            d = [d1[i] if z[i] else d0[i] for i in range(6)]
            trial_y = [v + a*b for v, a, b in zip(y0, effect, z)]
            actual_y = [v + a*b for v, a, b in zip(y0, effect, d)]
            trial.append(contrast(trial_y, z))
            first.append(contrast(d, z))
            reduced.append(contrast(actual_y, z))
            fit = stats.ols(np.array(trial_y, float), np.column_stack([np.ones(6), z]),
                            ["intercept", "offer"], vcov="HC2")
            welch = rct._welch(np.array(trial_y), np.array(z))
            self.assertAlmostEqual(fit.coef("offer"), float(trial[-1]))
            self.assertAlmostEqual(welch["estimate"], float(trial[-1]))
            self.assertAlmostEqual(fit.stderr("offer"), welch["se"])
            setup = SimpleNamespace(binary_instrument=True, binary_treatment=True,
                                    raw_Z=np.array(z)[:, None], raw_D=np.array(d)[:, None])
            self.assertAlmostEqual(iv._complier_shares(setup)["complier_share"], float(first[-1]))
        self.assertEqual(len(trial), 20)
        self.assertEqual(sum(trial) / len(trial), Q(sum(effect), 6))
        self.assertEqual(sum(first) / len(first), Q(1, 2))
        self.assertEqual(sum(reduced) / sum(first), Q(sum(effect[1:4]), 3))

    def test_iv_ratio_and_two_stage(self):
        z = np.tile([0, 1], 60)
        d = np.array([int(i % 5 < (4 if a else 1)) for i, a in enumerate(z)])
        y = 3 * d + np.arange(len(z)) % 3
        target = contrast(y.tolist(), z.tolist()) / contrast(d.tolist(), z.tolist())
        self.assertEqual(target, 3)
        frame = pd.DataFrame(dict(d=d, y=y, z=z))
        query = spec("iv", "LATE", instruments=["z"], confounders=[])
        result = run_method("iv.2sls", query, frame)
        self.assertEqual(result["status"], "ok", result.get("error"))
        self.assertAlmostEqual(result["estimate"], float(target))
        ctx = iv.RunContext(spec=query, data=frame, seed=7, method_id="iv.2sls")
        setup = iv._prepare(ctx)
        self.assertAlmostEqual(iv._just_identified(setup, 0)["estimate"], float(target))
        setup.D = np.zeros_like(setup.D)
        self.assertIsNone(iv._just_identified(setup, 0))

    def test_did_bias(self):
        query = spec("did", "ATT", unit="u", time="t", cluster="u")
        for gap, early in [(0, 0), (3, 0), (0, 1), (3, 1)]:
            rows = []
            for u in range(40):
                group = int(u < 20)
                for t in (0, 1):
                    y = u + t * (u % 2 + 2) + group * (t * (4 + gap) + (1-t) * early)
                    rows.append((u, t, group*t, y))
            frame = pd.DataFrame(rows, columns=["u", "t", "d", "y"])
            result = run_method("did.twoway_2x2", query, frame)
            self.assertEqual(result["status"], "ok", result.get("error"))
            self.assertAlmostEqual(result["estimate"], 4 + gap - early)

    def test_matching_weights(self):
        x = np.repeat([0, 1], 40)
        t = (np.arange(80) % 40 < 10 + 20*x).astype(float)
        for tag, target in [("matching", 5), ("ATT", 7.5), ("ATC", 2.5), ("ATE", 5)]:
            w = observational._weights_for(tag, .25 + .5*x, t)
            self.assertAlmostEqual(observational._hajek(w, t, 10*x*t)[0], target)

    def test_local_linear(self):
        x = np.linspace(-1, 1, 81)
        y = np.where(x < 0, 3 + x, 8 - 2*x)
        kernel = rd._kernel("triangular")[1]
        for h in (.5, .9):
            for deriv, target in [(0, 5), (1, -3)]:
                fit = rd._rd_fit(x, y, h=h, b=None, order=1, deriv=deriv, kernel_fn=kernel)
                self.assertAlmostEqual(fit.tau, target)

    def test_absorption(self):
        a = np.repeat(np.arange(4), 3)
        b = np.tile(np.arange(3), 4)
        x = np.arange(12, dtype=float)**2
        factors = [(a, 4), (b, 3)]
        actual, _, ok = did._absorb(x + 5*a - b, factors)
        self.assertTrue(ok)
        expected = x.reshape(4, 3)
        expected = expected - expected.mean(0) - expected.mean(1)[:, None] + x.mean()
        np.testing.assert_allclose(actual.ravel(), expected.ravel(), atol=1e-10)

    def test_synthetic_gap(self):
        view = SimpleNamespace(y1=np.array([1., 3., 9., 7.]), pre=np.array([0, 1]),
                               post=np.array([2, 3]))
        donors = np.array([[0, 2], [2, 4], [4, 6], [4, 6]])
        fit = SimpleNamespace(synthetic=donors @ np.array([.5, .5]))
        self.assertAlmostEqual(synth._summarise(view, fit)["att"], 3.)


if __name__ == "__main__":
    unittest.main()
