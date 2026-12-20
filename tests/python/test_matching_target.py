"""Matching weights and ATT weights can imply different target populations."""

from pathlib import Path
import sys

import pandas as pd
import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "engines/python"))
from capy_py.contracts import run_method


def test_matching_weights_are_not_reported_as_att():
    # Equally large strata. Within each arm and stratum the noise averages 1/2.
    rows = [(x, int(i < k), 10 * x * int(i < k) + i % 2)
            for x, k in [(0, 10), (1, 30)] for i in range(40)]
    frame = pd.DataFrame(rows, columns=["x", "d", "y"])
    spec = dict(id="spec_x", schema="capy.spec", version=1, design="observational",
                estimand="ATT", roles=dict(treatment="d", outcome="y", confounders=["x"]), seed=7)
    for mode, target, expected in [("matching", "ATM", 5), ("att", "ATT", 7.5)]:
        result = run_method("obs.weighting.ipw", spec, frame, options={"weight_type": mode})
        assert result["status"] == "ok", result.get("error")
        assert result["estimate"] == pytest.approx(expected, abs=1e-5)
        assert result["estimand"] == target
        if mode == "matching":
            assert "matching weights" in result["estimand_label"]
