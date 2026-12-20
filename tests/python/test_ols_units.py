"""Regression tests for the effect of changing a predictor's units."""
from pathlib import Path
import sys

import numpy as np
import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "engines/python"))
from capy_py import stats


@pytest.mark.parametrize("factor", [1e-9, 1e9])
@pytest.mark.parametrize("vcov", ["classical", "HC0", "HC1", "HC2", "HC3", "cluster"])
@pytest.mark.parametrize("weighted", [False, True])
def test_changing_units_preserves_fit(factor, vcov, weighted):
    x = np.arange(-2., 3.)
    y = np.array([1., 2., 5., 6., 11.])
    w = np.array([1., 2., 0., 4., 1.]) if weighted else None
    clusters = [0, 0, 1, 1, 2] if vcov == "cluster" else None

    def fit(scale):
        design = np.column_stack([np.ones(len(x)), x * scale])
        return stats.ols(y, design, ["constant", "x"], weights=w, vcov=vcov, cluster=clusters)

    original, changed = fit(1.), fit(factor)
    if not weighted:
        np.testing.assert_allclose(original.params, [5., 2.4])
    assert changed.rank == original.rank == 2
    assert stats.fit_failure_reason(changed) is None
    units = np.array([1., factor])
    np.testing.assert_allclose(changed.params * units, original.params, atol=1e-11)
    np.testing.assert_allclose(changed.fitted, original.fitted, atol=1e-11)
    np.testing.assert_allclose(changed.vcov * np.outer(units, units), original.vcov, atol=1e-11)


def test_duplicate_columns_keep_minimum_norm_solution():
    x = np.arange(-2., 3.)
    design = np.column_stack([np.ones(len(x)), x, 2 * x])
    fit = stats.ols(5 + 2.5 * x, design, ["constant", "x", "2x"])
    assert fit.rank_deficient
    np.testing.assert_allclose(fit.params, [5., 0.5, 1.])
