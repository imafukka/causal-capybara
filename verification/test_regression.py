"""Small independent rational benchmarks for stats.ols. No matrix library in the oracle."""

from fractions import Fraction as Q
from pathlib import Path
import sys
import unittest

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "engines/python"))
from capy_py import stats

X = [-3, -2, -1, 0, 1, 2, 4, 5]
Y = [4, -2, 3, 5, 6, 8, 10, 9]
GROUP = [0, 0, 1, 1, 1, 2, 3, 3]


def exact_line(x, y, w, kind):
    """Intercept and slope by centered sums. Covariance by coefficient influences."""
    n = len(x)
    df = n - 2
    total = sum(w)
    mx = Q(sum(a * b for a, b in zip(x, w)), total)
    my = Q(sum(a * b for a, b in zip(y, w)), total)
    dx = [a - mx for a in x]
    ss = sum(t * a * a for t, a in zip(w, dx))
    slope = sum(t * a * b for t, a, b in zip(w, dx, y)) / ss
    beta = [my - mx * slope, slope]
    errors = [b - beta[0] - a * slope for a, b in zip(x, y)]
    influence = [(Q(1, total) - mx * a / ss, a / ss) for a in dx]
    leverage = [t * (Q(1, total) + a * a / ss) for t, a in zip(w, dx)]
    scores = [[a * t * e for a in row] for row, t, e in zip(influence, w, errors)]
    if kind == "cluster":
        groups = sorted(set(GROUP))
        scores = [[sum(s[j] for s, g in zip(scores, GROUP) if g == group) for j in range(2)]
                  for group in groups]
        factors = [Q(len(groups) * (n - 1), (len(groups) - 1) * df)] * len(groups)
    elif kind == "classical":
        sigma2 = sum(t * e * e for t, e in zip(w, errors)) / df
        scores = influence
        factors = [sigma2 * t for t in w]
    elif kind in ("HC0", "HC1"):
        factors = [Q(n, df) if kind == "HC1" else Q(1)] * n
    else:
        factors = [1 / (1 - h) ** (1 if kind == "HC2" else 2) for h in leverage]
    cov = [[sum(f * s[i] * s[j] for f, s in zip(factors, scores))
            for j in range(2)] for i in range(2)]
    return np.array(beta, float), np.array(cov, float)


class RegressionTests(unittest.TestCase):
    def test_rational_covariances(self):
        for weights in (None, [1, 0, 2, 4, 2, 3, 1, 2]):
            for mode in ("classical", "HC0", "HC1", "HC2", "HC3", "cluster"):
                with self.subTest(weights=weights, mode=mode):
                    beta, cov = exact_line(X, Y, weights or [1] * len(X), mode)
                    fit = stats.ols(Y, np.column_stack([np.ones(len(X)), X]), ["const", "x"],
                                    weights=weights, vcov=mode,
                                    cluster=GROUP if mode == "cluster" else None)
                    np.testing.assert_allclose(fit.params, beta, atol=1e-12, rtol=1e-12)
                    np.testing.assert_allclose(fit.vcov, cov, atol=1e-12, rtol=1e-12)
                    np.testing.assert_allclose(fit.se ** 2, np.diag(cov), atol=1e-12, rtol=1e-12)

    def test_partial_regression(self):
        controls = np.column_stack([np.ones(len(X)), GROUP])
        full = stats.ols(Y, np.column_stack([controls, X]), ["const", "z", "x"])
        x = stats.ols(X, controls, ["const", "z"]).resid
        y = stats.ols(Y, controls, ["const", "z"]).resid
        partial = stats.ols(y, x[:, None], ["x"])
        self.assertAlmostEqual(full.coef("x"), partial.coef("x"), places=11)
        np.testing.assert_allclose(full.resid, partial.resid, atol=1e-11)

    def test_dependent_columns(self):
        design = np.column_stack([np.ones(len(X)), X, np.multiply(2, X)])
        fit = stats.ols(Y, design, ["const", "x", "2x"])
        beta, _ = exact_line(X, Y, [1] * len(X), "HC0")
        self.assertTrue(fit.rank_deficient)
        np.testing.assert_allclose(fit.fitted, design[:, :2] @ beta, atol=1e-11)
        np.testing.assert_allclose(design.T @ fit.resid, 0., atol=1e-11)


if __name__ == "__main__":
    unittest.main()
