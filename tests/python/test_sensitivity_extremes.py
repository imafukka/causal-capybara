"""The finite robustness threshold is defined even for large t statistics."""
from pathlib import Path
import sys

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "engines/python"))
from capy_py.sensitivity import robustness_value


def test_robustness_value_extremes():
    for alpha in (1., .05):
        assert robustness_value(1e100, 100, alpha=alpha) == pytest.approx(1.)
    assert robustness_value(1e7, 100) == pytest.approx(1 - 1e-12, abs=1e-15)
    assert robustness_value(1e-170, 100) == pytest.approx(1e-171, abs=1e-184)
