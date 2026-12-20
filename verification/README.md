# LeanEconometrics and Causal Capybara

This package adds optional verification to the full Causal Capybara source tree.
It was developed against [e6ea8f3](https://github.com/HYHBalci/causal-capybara/tree/e6ea8f39c900bd28ffb86a9d2efdb53d51661874).
This branch also includes a [numerical fix for stats.ols](REGRESSION.md#change-in-this-branch)
and a [correction to the matching-weight target](CAUSAL.md#matching-weights-and-att).
It also updates [Fisher inference and PLR interpretation](MODERN.md#changes-in-this-version).
The [sensitivity and forest fixes](REVIEW.md#changes-in-this-version) address
numerical stability and the use of held-out outcomes. See the
[maintainer guide](HANDOFF.md) for a review checklist.
Lean remains optional for running the application.

**Scope**. Lean proves identities for selected real-valued formulas, checks the
registry and validates specific outputs from every Python adapter. The rest of
the application, the implementations of numerical libraries and the translation
into Lean remain outside the proofs. No estimator has an end-to-end software
correctness proof here.

## Reproduce

Install the repository's [Python dependencies](../requirements.txt) in a virtual
environment and activate it. With elan available, run the following from the
repository root. The first command retrieves compiled dependencies for a fresh
checkout. It can be omitted when the pinned mathlib build is already available.

```sh
(cd verification && lake exe cache get)
python verification/check.py
```

Lean and mathlib are both pinned to v4.36.0. The Python checks require no R
runtime. For a separate cross-engine test with R and jsonlite, run
`python -m pytest -q tests/python/test_cross_engine.py`.

To use the mathematical library by itself, run `lake build LeanEconometrics`
inside this directory and import `LeanEconometrics` in a Lean file in this
package. Downstream Lake projects can require the package at this directory.
The library imports mathlib only. The companion target `Capybara` contains
the project-specific proofs and snapshots.

## Coverage by claim

The [complete index of Python adapters](COVERAGE.md) distinguishes
method-specific results, shared calculations and concrete fixtures.
The [sensitivity, mediation, TMLE and forest guide](REVIEW.md) describes the
newest statements and two reproducible counterexamples.

See the [causal identification guide](CAUSAL.md) for precise assumptions,
the matching-weights counterexample and reproducible numerical examples.
The [additional proofs and benchmarks](MODERN.md) cover staggered adoption,
partial linear DML, discrete survival and Fisher tests.

| Code or method | What Lean checks | Required interpretation |
| --- | --- | --- |
| Sensitivity | [Bias, robustness, E-value and odds](LeanEconometrics/Sensitivity.lean). | Effective partial R² values, positive degrees of freedom, oriented risk ratios. |
| Mediation | [Controlled effects, interaction and covariance](LeanEconometrics/Mediation.lean). | Binary mediator for the covariance result. Affine response for exact substitution. |
| TMLE | [Logistic derivative, root uniqueness and centering](LeanEconometrics/Targeting.lean). | Fixed predictions, nonzero covariates for strict decrease, binary treatment for AIPW agreement. |
| Forests | [Leaf optimum and isolation](LeanEconometrics/Forest.lean). | Positive residual energy, disjoint supports and fixed nuisance inputs. |
| Staggered DiD | [Signed weights and group-time aggregation](LeanEconometrics/Staggered.lean). | Orthogonal untreated outcome for TWFE. Parallel trends and no anticipation per group-time comparison. |
| Partial linear DML | [Moment root, orthogonality and variance weighting](LeanEconometrics/PartialLinear.lean). | Positive residual variance, centered oracle residuals within strata. |
| Product limits and RMST | [Discrete survival identification](LeanEconometrics/ProductLimit.lean). | Positive risk sets and a common retention factor for risk and event masses. |
| Randomization inference | [Finite rank validity and plus-one correction](LeanEconometrics/Fisher.lean). | Uniform distinguished index under the null, inclusive ties, finite scores. |
| RCT, binary encouragement, IV and 2SLS | [Randomization](LeanEconometrics/Randomization.lean) and [instruments](LeanEconometrics/Instruments.lean). Finite-population unbiasedness, LATE and linear IV moments. | Fixed sizes and equal marginal assignment probabilities for RCT. Monotonicity, exclusion and positive complier mass for LATE. Rank conditions for matrix 2SLS. |
| DiD, fixed effects and synthetic controls | [DiD error and adjustment](LeanEconometrics/Panel.lean), [absorption and donor predictions](LeanEconometrics/Controls.lean). | Fixed group composition for DiD. Full-rank dummy basis for absorption. Convex weights for the donor range. |
| Matching and IPW | [Reuse, imputation error, weighted slope and population targets](LeanEconometrics/Matching.lean). | Matched focal population for nearest neighbors. Overlap, correct propensities and conditional mean exchangeability for causal weighting. |
| Sharp RD | [Boundary limits and local contrasts](LeanEconometrics/Discontinuity.lean). | Continuity at the threshold for identification. Exact local model and full weighted rank for coefficient reproduction. |
| [observational.py](../engines/python/capy_py/observational.py) · `aipw`, [causalml.py](../engines/python/capy_py/causalml.py) · `aipw_scores`, `att_scores`, `dml_irm`, [adapters_obs.R](../engines/r/capy.r/R/adapters_obs.R) · `capy_run_obs_aipw` | [ATE and ATT scores](LeanEconometrics/AIPW.lean), influence centering, exact bias factorizations and double robustness across finite strata. [Causal interpretation](LeanEconometrics/Identification.lean) adds missing potential-outcome means. | Binary treatment, fixed predictions per stratum, overlap and valid denominators. Causal interpretation also needs consistency and conditional mean exchangeability. |
| [observational.py](../engines/python/capy_py/observational.py) · `_weights_for` | [Arm weights](LeanEconometrics/Weighting.lean) for ATE, stabilized ATE, ATT, ATC, overlap and matching. Balance, common rescaling and standardized contrast. | Correct effective propensity strictly between zero and one for the balance claim. Positive target mass for a statistical mean. Survey weights and fitting are outside the extraction. |
| [rct.py](../engines/python/capy_py/rct.py) · `cace` and [rd.py](../engines/python/capy_py/rd.py) · `_local_wald` | [Wald ratio and variance](LeanEconometrics/Contrasts.lean), complier-mixture identity, direct-jump bias and variance nonnegativity. | Nonzero first stage for ratios. The complier identity assumes unchanged always- and never-taker contributions and no defiers. The variance lemma uses positive first-stage variance and a positive semidefinite covariance matrix. |
| [did.py](../engines/python/capy_py/did.py) · `twoway_2x2` | Extracted four-cell caption contrast. [Normal equations](LeanEconometrics/Contrasts.lean) imply equality with the interaction coefficient for exact cell means. Parallel trends identify the effect with no anticipation. | Four nonempty cells and no additional covariates for regression equality. The displayed cell means are rounded to six places. The caption and regression can differ. |
| [longitudinal.py](../engines/python/capy_py/longitudinal.py) · `_decompose` | [Both decompositions](LeanEconometrics/Contrasts.lean) of the total effect into a direct and indirect effect. | The four arm means are inputs. Identification of mediator interventions is separate. |
| [survival.py](../engines/python/capy_py/survival.py) · `km_curve`, `km_targets` | Extracted Kaplan–Meier factor. [Product limits](LeanEconometrics/Survival.lean) stay in the unit interval and decrease weakly as observation times are added. Restricted mean survival time lies between zero and the horizon. | Positive risk sets with event counts between zero and the number at risk. Interval widths must be nonnegative and sum to the horizon. Only the factor is extracted. |
| [stats.py](../engines/python/capy_py/stats.py) · `ols` | [Regression proofs and numerical counterexample](REGRESSION.md). Weighted normal equations, Gauss–Markov, partial regression, HC0–HC3 and cluster covariance properties. | Fixed-design finite law. The exact inner-inverse identity is an explicit hypothesis. It fails for some floating-point fits. |

### Reading the AIPW result

Within one stratum let `q` be the true treatment probability, `g` the probability
actually used by the score, `y₁,y₀` the arm means and `m₁,m₀` the predictions.
The ATE score's conditional mean minus the arm contrast is exactly

```text
(g - q) × ((m₁ - y₁) / g + (m₀ - y₀) / (1 - g)).
```

For ATT the corresponding difference from the stratum contribution
`q × (y₁ - y₀) / p` equals `(g - q) × (m₀ - y₀) / ((1 - g) × p)`,
where `p` is the overall treated share. Correctness can come from different
nuisance models in different strata. Clipping can change a correct raw
propensity. The statements concern the value **after** clipping.

The population results use the population share. The sample centering lemmas
use the empirical share. Neither result guarantees finite-sample unbiasedness
after fitting nuisance models, valid confidence intervals or verified causal
assumptions on a particular dataset. Method references are in the corresponding
engine method cards, including Robins, Rotnitzky and Zhao (1994) and Chernozhukov
et al. (2018) for AIPW.

## What the checks do

1. [extract.py](extract.py) reads selected Python syntax trees and a restricted
   arithmetic block in the R source. It compares 52 [scalar or structured
   definitions](Capybara/Extracted.lean) with the checked-in snapshot.
   [Capybara.lean](Capybara.lean) proves agreement with the independent
   definitions. Floating casts are treated as identities, vector operations
   are interpreted elementwise and division is real division. In Lean division
   by zero is total. Use the stated domain assumptions when applying a theorem.
2. [registry.py](registry.py) captures IDs from adapter decorators, registered
   Python functions, cards, the sidecar, R declarations and references.
   [Registry.lean](Capybara/Registry.lean) checks one-to-one correspondence,
   absence of duplicate or conflicting IDs, coverage of the seven R IDs by
   Python, and resolution of all declared diagnostic IDs and method explanation
   keys. These claims concern 70 Python adapters and 23 teaching cards.
   Availability of R packages is checked separately by the application.
3. Lake builds both targets with warnings treated as failures.
   [Audit.lean](Audit.lean) checks theorem dependencies against `propext`,
   `Classical.choice` and `Quot.sound`. [Replay.lean](Replay.lean) calls the same kernel replay API as
   Lean's `leanchecker`, loading each project module in a separate process.
4. [runs.py](runs.py) observes calls during 17 upstream synthetic fixture tests.
   It writes fresh obligations to `.lake/RunChecks.lean`. The kernel checks
   [each projection](Capybara/Results.lean) and that every Python adapter was
   requested. At the reference revision there are 113 calls including repeated
   and nested calls. Checks cover method identity, success status, nonempty
   nonincreasing sample flow, assumption statuses, artifact references,
   p-values in range, nonnegative standard errors and ordered interval bounds.
   Optional statistics may be absent. Numeric comparisons use the exact integer
   ratios of the returned finite floating-point values.

5. [method_audit.py](method_audit.py) checks the committed method index against
   adapter declarations and Lean source locations. Lean resolves every listed
   theorem name in the built library. Update the index with
   `python verification/method_audit.py --write` after reviewing the mapping.

The extraction scripts, source selection, Python execution and projection of
results are trusted inputs. In particular these checks do not prove that the
program always takes a selected branch or that a third-party library implements
its specification. Rows marked as fixtures in the [index](COVERAGE.md) have registry
and concrete result checks only. R execution, UI behavior, the sidecar protocol, packaging
and report generation have no general Lean correctness proof.

## Updating

Run `python verification/extract.py --write` or
`python verification/registry.py --write` after reviewing the upstream change.
Inspect the generated diff, review its mathematical meaning, then rerun the full
check. Regeneration leaves the independent statements untouched. For example,
reversing the treated residual sign in the ATE expression changes the snapshot
and breaks `Capybara.ate_matches` even after regeneration.

All additions follow the repository's [Apache-2.0 license](../LICENSE).
