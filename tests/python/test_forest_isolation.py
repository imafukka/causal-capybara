"""Honesty conditional on the supplied residuals, fit one tree at a time."""
from pathlib import Path
import sys
from unittest.mock import patch

import numpy as np
from sklearn.tree import DecisionTreeRegressor

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "engines/python"))
from capy_py.causalml import honest_causal_forest


def tree(y, d):
    return honest_causal_forest(np.arange(24).reshape(-1, 1), y, d, n_trees=1,
                                min_leaf=4, subsample_frac=2/3, honest_frac=.5,
                                max_depth=1, max_features=None, seed=2)


def test_oob_does_not_change_fallback():
    perm = np.random.default_rng(2).permutation(24)
    est, oob = perm[8:16], perm[16:]
    y = np.arange(24, dtype=float)
    d = np.full(24, .5)
    before = tree(y, d)
    y[oob[0]] += 240
    after = tree(y, d)
    np.testing.assert_array_equal(before["tau"][oob], after["tau"][oob])
    assert after["tau"][oob[0]] == (d[est] @ y[est]) / (d[est] @ d[est])


def test_split_targets_use_only_split_rows():
    perm = np.random.default_rng(2).permutation(24)
    y = np.arange(24, dtype=float)
    d = np.linspace(.1, .9, 24)
    seen = []
    fit = DecisionTreeRegressor.fit

    def record(self, X, targets):
        seen.append(targets.copy())
        return fit(self, X, targets)

    with patch.object(DecisionTreeRegressor, "fit", record):
        tree(y, d)
        y[perm[8:]] += 100
        tree(y, d)
    np.testing.assert_array_equal(seen[0], seen[1])
