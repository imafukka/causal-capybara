"""Finite benchmarks with hand-computable targets and residual invariance tests."""
from fractions import Fraction
from pathlib import Path
import sys
import unittest

import numpy as np
import pandas as pd

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "engines/python"))
from capy_py import causalml as ml, longitudinal as med, sensitivity as sens


class ReviewTests(unittest.TestCase):
    def test_sensitivity_thresholds(self):
        for t in (0., .2, 1., 10., 100.):
            r = sens.robustness_value(t, 100)
            self.assertAlmostEqual(r*r, t*t/100*(1-r))
            self.assertAlmostEqual(sens.ch_bias(r, r, 2, 100), 2*t, places=7)
            self.assertAlmostEqual(sens.ch_partial_r2(t, 100), t*t/(100+t*t))
        for rr in (.1, .5, 1, 2, 10):
            e = sens.e_value(rr)
            self.assertAlmostEqual(e*e/(2*e-1), max(rr, 1/rr))
        for g in (1, 1.5, 2, 4):
            high, low = sens.rosenbaum_bound(8, np.arange(1., 6.), g)
            self.assertTrue(0 <= low <= high <= 1)

    def test_mediator_interaction(self):
        # E[M|A] = 1+2A. Outcome = 4+2A+3M+5AM.
        a = np.repeat([0., 1.], 12)
        m = 1 + 2*a + np.tile([-1., 0., 1.], 8)
        y = 4 + 2*a + 3*m + 5*a*m
        frame = pd.DataFrame(dict(a=a, y=y, m=m))
        empty = np.empty((len(a), 0))
        data = med.MedSetup(df=frame, treatment="a", outcome="y", mediator_cols=["m"],
                            t=a, y=y, M=m[:, None], L=empty, C=empty, m_names=["m"],
                            l_names=[], c_names=[], m_kinds=["gaussian"], l_kinds=[],
                            y_kind="gaussian", m_groups={"m": [0]})
        model = med._fit_med(data)
        actual = med._decompose(data, model, rng=None, draws=1)
        for key, target in dict(total=23, direct_pure=7, indirect_total=16,
                                direct_total=17, indirect_pure=6).items():
            self.assertAlmostEqual(actual[key], target)
        x1, _ = med._cde_mean(data, model, 1, np.array([2.]))
        x0, _ = med._cde_mean(data, model, 0, np.array([2.]))
        np.testing.assert_allclose(model.y_model.mean(x1) - model.y_model.mean(x0), 12)

    def test_targeting(self):
        d = np.tile([0., 1.], 6)
        g = np.repeat([.25, .5, .75], 4)
        y = np.array([1., 0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1])
        q = .3 + .2*d
        p = d.mean()
        for h in (d/g-(1-d)/(1-g), (d-(1-d)*g/(1-g))/p):
            eps, ok, _ = ml.fluctuate(y, h, q)
            self.assertTrue(ok)
            # Odds update, independently of the engine's logit/expit helpers.
            odds = q/(1-q) * np.exp(eps*h)
            fitted = odds/(1+odds)
            self.assertLess(abs(h @ (y-fitted)), 1e-7)
            self.assertTrue(np.all((0 < fitted) & (fitted < 1)))

    def test_tree_leaf(self):
        # All feature values coincide, so there is exactly one leaf.
        x = np.zeros((24, 1))
        d = np.arange(24) % 3 - 1
        y = np.arange(24)
        est = np.random.default_rng(5).permutation(24)[8:16].tolist()
        target = Fraction(sum(int(y[i]*d[i]) for i in est), sum(int(d[i]**2) for i in est))
        result = ml.honest_causal_forest(x, y, d, n_trees=1, min_leaf=4, subsample_frac=2/3,
                                         honest_frac=.5, max_depth=1, max_features=None, seed=5)
        np.testing.assert_allclose(result["tau"], float(target))
        self.assertEqual(result["leaf_fallback_share"], 0)


if __name__ == "__main__":
    unittest.main()
