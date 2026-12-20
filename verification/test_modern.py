"""Small independent benchmarks for staggered DiD, PLR, KM and Fisher tests."""

from fractions import Fraction as Q
from itertools import combinations, product
from pathlib import Path
import sys
from types import SimpleNamespace
import unittest

import numpy as np
import pandas as pd

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "engines/python"))
from capy_py import causalml, did_modern, survival
from capy_py.contracts import DataError, run_method


class ModernTests(unittest.TestCase):
    def test_sign_reversal(self):
        rows = []
        for u in range(70):
            g = 1 if u < 30 else (2 if u < 60 else 3)
            for t in range(3):
                d = int(t >= g)
                # The last term in the untreated path averages to zero in each cell.
                untreated = 5 + u + t + (u % 2 - .5) * t
                y = untreated + d * (11 if g == 1 and t == 2 else 1)
                rows.append((u, t, d, y))
        frame = pd.DataFrame(rows, columns=["u", "t", "d", "y"])
        spec = dict(design="did", estimand="ATT",
                    roles=dict(treatment="d", outcome="y", unit="u", time="t", cluster="u"))
        for method, options, target in [
            ("did.twfe", {"absorb": "demean"}, -1),
            ("did.twfe", {"absorb": "dummies"}, -1),
            ("did.callaway_santanna", {"cband": False, "aggregation": "simple"}, Q(13, 3)),
        ]:
            result = run_method(method, spec, frame, options=options, seed=7)
            self.assertEqual(result["status"], "ok", result.get("error"))
            self.assertAlmostEqual(result["estimate"], float(target))

    def test_repeated_cohort_share_correction(self):
        g = np.array([1]*3 + [2]*3 + [0])
        w, derivative = did_modern._share_parts([1, 1, 2], {1: 3/7, 2: 3/7}, g, np.ones(7))
        np.testing.assert_allclose(w, np.full(3, 1/3))
        np.testing.assert_allclose(derivative.sum(1), 0, atol=1e-14)
        np.testing.assert_allclose(derivative.mean(0), 0, atol=1e-14)

    def test_binary_plr(self):
        # Both strata have four observations, effects are 0 and 10.
        for k, expected in [(3, Q(5)), (2, Q(40, 7))]:
            d = np.array([1, 0, 0, 0] + [1]*k + [0]*(4-k), float)
            q = np.repeat([.25, k/4], 4)
            effects = np.repeat([0., 10.], 4)
            nu = SimpleNamespace(g_raw=q, m_hat=q*effects)
            b, yr, dr, den = causalml._plr_theta(d*effects, d, nu)
            self.assertAlmostEqual(b, float(expected))
            self.assertAlmostEqual(np.mean(dr * (yr - b*dr) / den), 0.)
            with self.assertRaises(DataError):
                causalml._plr_theta(d*effects, d, SimpleNamespace(g_raw=d, m_hat=q*effects))

    def test_independent_censoring_and_ties(self):
        # Full Cartesian product gives exact independence, with ties at 1 and 2.
        times = [1, 2, 2, 4]
        pairs = list(product(times, [1, 2, 5]))
        t = np.array([min(a, b) for a, b in pairs])
        event = np.array([int(a <= b) for a, b in pairs])
        for tau in [0., .5, 1., 1.5, 2., 3., 4.]:
            p, rmst = survival.km_targets(t, event, tau)
            self.assertAlmostEqual(p, sum(u > tau for u in times) / len(times))
            self.assertAlmostEqual(rmst, sum(min(u, tau) for u in times) / len(times))

    def test_fisher_ranks_and_draws(self):
        y = np.arange(8, 0, -1)
        # Exact full enumeration. Count ties inclusively.
        stats = [Q(2*sum(y[list(a)].tolist()) - int(y.sum()), 4)
                 for a in combinations(range(8), 4)]
        self.assertEqual(len(stats), 70)
        z = np.array([1]*4 + [0]*4)
        spec = dict(design="rct", estimand="ATE", roles=dict(treatment="d", outcome="y"))
        perm = np.argsort(np.random.default_rng(0).random((99, 8)), axis=1)
        draws = [Q(2*sum(y[a[:4]].tolist()) - int(y.sum()), 4) for a in perm]
        for side, orient in [("greater", lambda x: x), ("less", lambda x: -x), ("two_sided", abs)]:
            ranks = [sum(orient(t) >= orient(x) for t in stats) for x in stats]
            for k in range(71):
                self.assertLessEqual(sum(r <= k for r in ranks), k)
            value = Q(1 + sum(orient(t) >= orient(stats[0]) for t in draws), 100)
            result = run_method("rct.randomization_inference", spec, pd.DataFrame(dict(d=z, y=y)),
                                seed=0, options=dict(reps=99, invert_ci=False, alternative=side))
            self.assertEqual(result["status"], "ok", result.get("error"))
            self.assertAlmostEqual(result["p_value"], float(value))


if __name__ == "__main__":
    unittest.main()
