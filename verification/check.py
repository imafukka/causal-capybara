"""One local check for the source snapshots, proofs and live adapter fixtures."""

import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent


def run(*args):
    print("+", *args, flush=True)
    subprocess.run(args, cwd=HERE, check=True)


if __name__ == "__main__":
    os.environ["OMP_NUM_THREADS"] = os.environ["OPENBLAS_NUM_THREADS"] = "1"
    os.environ.setdefault("LEAN_NUM_THREADS", "2")
    run(sys.executable, "extract.py")
    run(sys.executable, "test_verification.py")
    run(sys.executable, "test_regression.py")
    run(sys.executable, "-m", "pytest", "-q", "../tests/python/test_ols_units.py",
        "../tests/python/test_matching_target.py", "../tests/python/test_fisher_reporting.py",
        "../tests/python/test_forest_isolation.py", "../tests/python/test_sensitivity_extremes.py")
    run(sys.executable, "test_causal.py")
    run(sys.executable, "test_modern.py")
    run(sys.executable, "test_review.py")
    run(sys.executable, "method_audit.py")
    run(sys.executable, "registry.py")
    run("lake", "--wfail", "build")
    run("lake", "env", "lean", "-DwarningAsError=true", "Audit.lean")
    run("lake", "env", "lean", "-DwarningAsError=true", ".lake/MethodClaims.lean")
    for lib in ("LeanEconometrics", "Capybara"):
        for src in [HERE / f"{lib}.lean", *sorted((HERE / lib).rglob("*.lean"))]:
            name = ".".join(src.relative_to(HERE).with_suffix("").parts)
            run("lake", "env", "lean", "--run", "Replay.lean", name)
    run(sys.executable, "runs.py")
    run("lake", "env", "lean", "-DwarningAsError=true", ".lake/RunChecks.lean")
    print("Source checks, proof replay and finite run checks passed.")
