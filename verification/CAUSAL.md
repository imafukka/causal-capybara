# Causal identification and the estimators in Causal Capybara

The theorems use exact real arithmetic. Each claim below specifies how the
inputs acquire a causal interpretation. Random assignment, exclusion,
parallel trends and the other identifying restrictions are assumptions about
the design or population. A successful build cannot establish them for a data set.

## Randomized experiments

[Randomization.lean](LeanEconometrics/Randomization.lean) fixes two outcomes
per unit. Only the assignment varies across states of a finite probability
law. In each arm the sample size must be a positive constant n, and every
unit must have inclusion probability n/N. This permits dependence between
assignments. The observation rule selects the potential outcome corresponding
to the unit's own assignment.

* `RCT.arm_unbiased` averages over assignments and recovers the finite
  population mean for one potential outcome.
* `RCT.unbiased` recovers the average of individual treatment effects.
* `RCT.slope_unbiased` transfers this to the treatment coefficient in any
  solution of the intercept and treatment normal equations.

In [rct.py](../engines/python/capy_py/rct.py), `diff_means` reports a regression
coefficient. The source checks cover the two-column design, its fit call and
the difference of sample means in `_welch`. The latter helper supplies standard
errors in the unweighted HC2 case. The proof covers the unweighted unadjusted
point estimate. Random arm sizes, attrition, covariate adjustment and inference
are separate questions.

## Encouragement, LATE and two-stage least squares

[Instruments.lean](LeanEconometrics/Instruments.lean) models two uptake decisions
for each person. Uptake cannot decrease when an offer is made. The outcome
depends only on uptake. With the assignment law above and at least one complier,
`IV.identifies_late` proves that the expected first stage equals a positive
complier fraction and that the ratio of the two expected contrasts is the
mean effect for compliers. A realized first stage may vanish. Taking the
expectation of sample ratios would require a separate argument.

For linear IV, `IV.identifies_slope` uses a nonzero population first moment
E[ZX] and E[Zε] = 0 for Y = bX + ε. The scalar IV moment has a unique
solution when the sample inner product is nonzero. `IV.single_instrument`
connects it to the two scalar normal equations on residualized data.
In [iv.py](../engines/python/capy_py/iv.py) the extractor checks the
per-instrument diagnostic `_just_identified` and the difference in uptake
rates in `_complier_shares`.

For general matrices the library first projects X onto the instrument
columns Z, obtaining H. Exogenous regressors can be included in both matrices.
When both Z and H have invertible Gram matrices, `IV.error` proves

    2SLS(Xβ + ε) − β = (HᵀH)⁻¹ Hᵀε.

Exact sample orthogonality Zᵀε = 0 implies exact recovery. A zero population
moment alone gives no such finite-sample guarantee. The main adapter delegates
to linearmodels. Its implementation, weak-instrument tests and intervals are
outside the proof.

## Two periods and fixed effects

[Panel.lean](LeanEconometrics/Panel.lean) gives each group a fixed law over
units across both periods. The baseline and untreated post outcomes describe
the no-adoption path. Early responses to future adoption are explicit.
`Panel.discrepancy` gives the exact identity

    observed DiD − ATT = difference in untreated trends − anticipation.

The absolute error is bounded by the sum of bounds on these departures.
With both departures zero, the four-cell contrast identifies ATT.
For covariate adjustment, `adjusted_interaction` subtracts the four-cell
change in the fitted contribution of the extra regressors. The normal equations
and nonempty cells are required. `Panel.adjusted_att` requires parallel trends
on that adjusted scale and no anticipation.

[Controls.lean](LeanEconometrics/Controls.lean) proves centering, invariance
to group shifts, idempotence of demeaning and absorption using a full-rank
dummy basis. In [did.py](../engines/python/capy_py/did.py) the source checks
cover the interaction design and coefficient selection, the caption formula
and one subtraction in `_absorb`. The stopping rule for alternating projections,
changing panel composition and staggered adoption remain outside these claims.

## Matching and weighting

[Matching.lean](LeanEconometrics/Matching.lean) gives two separate results.

* For nearest-neighbor matching, each successfully matched focal unit
  distributes one unit of weight among donors. The aggregate donor-weight
  mean equals the mean of the individual predictions even with reuse.
  The error of the unadjusted contrast equals the mean imputation error
  on the matched focal units. Match selection, discarded units and the
  optional adjustment regression are outside this result.
* For propensity weights, `Weighting.weighted_slope` derives the normalized
  difference in means from the binary weighted normal equations with positive
  weight in each arm. `Weighting.causal_target` identifies the population
  contrast given overlap, correct effective propensities, balanced stratum
  masses and conditional exchangeability of both potential-outcome means.
  The target needs positive total mass. Estimated or clipped propensities
  need not meet these hypotheses. The related AIPW double robustness results
  are described in the [coverage guide](README.md#reading-the-aipw-result).

### Matching weights and ATT

Upstream revision e6ea8f3 reports ATT for `weight_type="matching"` in
[observational.py](../engines/python/capy_py/observational.py). The arm weights
produce different target masses. Here e is the true propensity.

| Stratum | Population share | e | Effect | Matching tilt min(e,1−e) | ATT tilt e |
| --- | ---: | ---: | ---: | ---: | ---: |
| A | 1/2 | 1/4 | 0 | 1/4 | 1/4 |
| B | 1/2 | 3/4 | 10 | 1/4 | 3/4 |

Matching weights give 5. ATT gives 7.5. `Weighting.targets` establishes
the tilts and `Weighting.matching_not_att` checks the two exact contrasts.
The numerical regression example uses 40 rows per stratum, with respectively
10 and 30 treated units. Within each stratum the noise has mean 1/2 in both
arms. The fitted propensity can introduce small deviations from the exact targets.

In this version the Python result reports ATM for the population targeted
by matching weights. This is a result label accepted by the result schema.
The input specification and numerical estimates are unchanged. The
[adapter regression test](../tests/python/test_matching_target.py) checks both
the estimate and its interpretation. Nearest-neighbor matching has its own
estimand and is unaffected.

## Regression discontinuity and synthetic controls

[Discontinuity.lean](LeanEconometrics/Discontinuity.lean) proves that the
right-minus-left limit identifies the effect at the cutoff under sharp
assignment and continuity of both potential conditional means. Separately,
`RD.local_fit` proves reproduction of the coefficient contrast for an exact
window model with invertible weighted Gram matrix. In
[rd.py](../engines/python/capy_py/rd.py) the selected contrast uses the right
and left coefficient indices and divides by the positive bandwidth raised to
the derivative order. Order zero gives the intercept jump. Data-driven
bandwidths, approximation errors and robust bias correction are outside scope.

[Controls.lean](LeanEconometrics/Controls.lean) proves the range property for
convex donor weights. Under a common affine model, matching predictors
exactly recovers the untreated outcome. For any synthetic series the error
of the mean post-treatment gap is the mean counterfactual prediction error.
The checks in [synth.py](../engines/python/capy_py/synth.py) cover subtraction
and post-period averaging. The optimization algorithm is outside scope.
Signed augmented weights need not satisfy the range guarantee.

## Reproduction

Run `python verification/check.py` from the repository root with the documented
dependencies. [test_causal.py](test_causal.py) enumerates all 20 ways of
assigning three out of six units, checks a binary-instrument fit including a
zero-denominator guard, varies both DiD departures, compares weighting targets
and exercises local linear RD, fixed effects and synthetic gaps. These are
finite checks of the Python implementations. The universal mathematical claims
are the Lean statements linked above.
