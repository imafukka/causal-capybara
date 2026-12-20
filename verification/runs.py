"""Run upstream synthetic fixtures and produce Lean obligations for their output."""

import json
from pathlib import Path
import sys
from unittest.mock import patch

import pytest

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path[:0] = [str(ROOT / "engines/python"), str(ROOT / "sidecar")]
from capy_py import contracts

TESTS = {
    "all_adapters": "recovery_and_contract",
    "did_modern": "agreement_with_2x2",
    "observational": "recovery",
    "causalml": "recovery",
    "iv": "recovery",
    "rd": "every_result_has_the_plot_and_the_path",
    "probes": "every_probe_meets_the_contract",
    "sensitivity": "contract_for_every_probe",
    "survival": "real_adapter_contract_and_correct_framing",
    "heterogeneity": "all_families_synthetic_adjustment_continuous_modifier_and_determinism",
}


def ratio(value):
    if value is None:
        return "none"
    a, b = value.as_integer_ratio()
    return f"some ({a}, {b})"


def project(requested, result):
    # Local, injective renaming keeps random artifact UUIDs out of the proof.
    ids = {}

    def index(key):
        return ids.setdefault(key, len(ids))

    fields = [json.dumps(requested), json.dumps(result["method"]), json.dumps(result["status"]),
              json.dumps([row["n"] for row in result["sample_flow"]]),
              json.dumps([a["status"] for a in result["assumptions"]]),
              json.dumps([index(a["id"]) for a in result["artifacts"]]),
              json.dumps([index(ref) for d in result["diagnostics"]
                          for ref in d.get("artifact_ids") or []])]
    fields += [ratio(result[key]) for key in ("p_value", "se", "ci_low", "ci_high")]
    return "⟨" + ", ".join(fields) + "⟩"


def capture():
    calls = []
    original = contracts.run_method

    def observe(method_id, *args, **kwargs):
        result = original(method_id, *args, **kwargs)
        calls.append((method_id, project(method_id, result)))
        return result

    targets = [f"{ROOT}/tests/python/test_{module}.py::test_{name}"
               for module, name in TESTS.items()]
    with patch.object(contracts, "run_method", observe):
        status = pytest.main(["-q", "--tb=short", *targets])
    if status:
        raise SystemExit(status)
    return sorted(calls)


def generate(calls):
    lines = ["import Capybara.Results", "open Capybara", ""]
    for i, (_, value) in enumerate(calls):
        lines += [f"def run{i} : Result := {value}",
                  f"example : run{i}.valid = true := by decide +kernel", ""]
    names = ", ".join(f"run{i}.requested" for i in range(len(calls)))
    lines += [f"def tested : List String := [{names}]",
              "example : ∀ id ∈ Registry.adapters, id ∈ tested := by decide +kernel"]
    return "\n".join(lines) + "\n"


if __name__ == "__main__":
    calls = capture()
    output = HERE / ".lake/RunChecks.lean"
    output.parent.mkdir(exist_ok=True)
    output.write_text(generate(calls), encoding="utf-8")
    print(f"Generated {len(calls)} checks for {len(set(k for k, _ in calls))} methods.")
