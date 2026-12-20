# Reviewing the LeanEconometrics contribution

This tree includes the complete [Causal Capybara source at e6ea8f3](https://github.com/HYHBalci/causal-capybara/tree/e6ea8f39c900bd28ffb86a9d2efdb53d51661874)
with changes to six Python engine files, five new regression test files,
a README update and the optional `verification/` package. Running the
application requires no Lean installation.

## Start with a counterexample

In a single tree from the original causal forest, changing only a held-out
row's outcome residual moves its own prediction from 23 to 43. The revised
tree gives 20.25 in both runs. The [example](REVIEW.md#causal-forests)
specifies the rows, seed and split. The [Lean proof](LeanEconometrics/Forest.lean)
states which inputs must stay fixed for isolation.

## Reproduce from the repository root

Use an activated Python virtual environment. For the proofs, install elan
and allow Lake to retrieve the pinned Lean and mathlib v4.36.0 dependencies
on the first run.

```sh
python -m pip install -r requirements.txt
(cd verification && lake exe cache get)
python verification/check.py
```

The check compares 52 extracted definitions, runs regression examples,
builds the libraries, audits theorem dependencies, replays 29 modules and
checks concrete Python adapter outputs. A successful run ends with
`Source checks, proof replay and finite run checks passed.`

Run the full Python suite separately. The command below uses a POSIX shell.
See [Testing](../README.md#testing) for PowerShell and optional data downloads.

```sh
PYTHONPATH=engines/python:sidecar python -m pytest -q -rs tests/python
```

## Review the engine changes

| Area | Observable change | Evidence |
| --- | --- | --- |
| Weighted OLS | Column scaling preserves the fitted values in the unit-change example. Rank-deficient designs retain the minimum-norm convention. | [Analysis](REGRESSION.md) · [tests](../tests/python/test_ols_units.py) |
| Matching weights | Results identify the matching population as ATM. The estimate and input spec are unchanged. | [5 versus 7.5](CAUSAL.md#matching-weights-and-att) · [test](../tests/python/test_matching_target.py) |
| Fisher inference | Reject undefined observed scores, report the simulated grid and replay the selected test in the per-result Python snippet. | [Analysis](MODERN.md#changes-in-this-version) · [tests](../tests/python/test_fisher_reporting.py) |
| Binary PLR | Clarify when the variance-weighted effect equals the ATE. The fit is unchanged. | [Analysis](MODERN.md) · [examples](test_modern.py) |
| Robustness value | Avoid cancellation and fourth-power overflow in the sensitivity threshold. | [Analysis](REVIEW.md#sensitivity-analysis) · [tests](../tests/python/test_sensitivity_extremes.py) |
| Causal forest | Separate the rows used to split from those used for fallback estimates. Per-unit predictions and leaf diagnostics can change. | [Analysis](REVIEW.md#changes-in-this-version) · [tests](../tests/python/test_forest_isolation.py) |

## Interpret the coverage

The [index](COVERAGE.md) maps all 70 Python adapters to their evidence.
There are 26 with method-specific mathematical claims, 4 with a shared
formula and 40 with registry and fixture checks alone. The 113 observed
calls include repeated and nested calls. The proofs concern mathematical
models with explicit hypotheses. Translating code into formulas, numerical
libraries, training and the causal assumptions on a dataset remain outside
the proofs. See the [verification guide](README.md) for the trust boundary.

The [LeanEconometrics](LeanEconometrics.lean) library depends only on
mathlib. [Capybara](Capybara.lean) connects it to the source snapshots.
To review the mathematics in isolation, run `lake build LeanEconometrics`
inside `verification/`.
