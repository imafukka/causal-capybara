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
    run(sys.executable, "registry.py")
    run("lake", "--wfail", "build")
    run("lake", "env", "lean", "-DwarningAsError=true", "Audit.lean")
    run("lake", "env", "leanchecker", "-v", "LeanEconometrics", "Capybara")
    run(sys.executable, "runs.py")
    run("lake", "env", "lean", "-DwarningAsError=true", ".lake/RunChecks.lean")
    print("Source checks, proof replay and finite run checks passed.")
