"""The reported test, its resolution and the adapter export must agree."""
from contextlib import redirect_stdout
import io
from pathlib import Path
import sys
from unittest.mock import patch

import pandas as pd
import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "engines/python"))
from capy_py.contracts import run_method

METHOD = "rct.randomization_inference"


def trial(frame, **options):
    roles = dict(treatment="d", outcome="y")
    if "site" in frame:
        roles.update(strata=["site"], cluster="unit")
    spec = dict(design="rct", estimand="ATE", roles=roles,
                methods=[dict(method_id=METHOD, options=dict(reps=99, invert_ci=False))])
    return run_method(METHOD, spec, frame, seed=0, options=options)


def test_one_sided_monte_carlo_resolution():
    frame = pd.DataFrame(dict(d=[1]*4 + [0]*4, y=range(8, 0, -1)))
    result = trial(frame, alternative="greater")
    assert result["status"] == "ok"
    diag = next(x["values"] for x in result["diagnostics"] if x["id"] == "permutation_distribution")
    assert result["p_value"] == .01
    assert diag["smallest_possible_p"] == .01
    assert diag["enumeration_lower_bound"] == pytest.approx(1/70)
    assert "T* >= T" in result["inference"]


def test_undefined_observed_statistic():
    result = trial(pd.DataFrame(dict(d=[1]*4 + [0]*4, y=[1]*4 + [0]*4)), statistic="welch_t")
    assert result["status"] == "failed"
    assert result.get("p_value") is None
    assert "observed" in result["error"]["message"].lower()


@pytest.mark.parametrize("side,stat", [("greater", "diff_means"), ("less", "rank_sum"),
                                       ("two_sided", "welch_t")])
def test_export_replays_permutation_design(side, stat):
    frame = pd.DataFrame(dict(d=[1, 1, 0, 0]*6, y=[9, 8, 3, 5, 6, 4, 1, 2]*3,
                              site=[i//8 for i in range(24)], unit=[i//2 for i in range(24)]))
    result = trial(frame, alternative=side, statistic=stat)
    assert result["status"] == "ok", result.get("error")
    output = io.StringIO()
    with patch.object(pd, "read_parquet", return_value=frame), redirect_stdout(output):
        exec(result["scripts"]["python"], {})
    assert float(output.getvalue().split("=")[-1]) == result["p_value"]
