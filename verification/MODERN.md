# Staggered adoption, partial linear scores, survival and randomization

[Run the checks](README.md#reproduce) to replay the Lean proofs and run the
[Python benchmarks](test_modern.py). The proofs use real arithmetic. The
benchmarks exercise the estimators at specific inputs. The extractor guards
selected operations and translates scalar expressions, as detailed below.

## Staggered adoption

[Staggered.lean](LeanEconometrics/Staggered.lean) treats a regression of the
outcome on a treatment column D and a full-rank control matrix Z. With unit
and period dummies, choose an independent basis for their column space.
Write r for the residual of regressing D on Z. If rᵀD is positive, the
weights on the row-level treatment effects are

    wᵢ = rᵢ Dᵢ / (rᵀD).

`TWFE.residual_normal` derives the scalar residual equation from the two
blocks of normal equations. `TWFE.decomposition` gives the coefficient as
the weighted sum of effects when r is orthogonal to the untreated outcome.
An untreated outcome in the span of Z satisfies this restriction. The weights
sum to one. A treated row has negative weight exactly when its fitted
treatment exceeds one. These are weights on effects, distinct from weights
on two-by-two contrasts in a Goodman–Bacon decomposition.

### A sign reversal with positive effects

There are three periods. The early cohort is treated in periods 1 and 2,
the late cohort only in period 2, and the remaining units never adopt.
Relative cohort sizes are 3, 3 and 1. Untreated outcomes can be zero.
The example double-demeans D. Its residuals are orthogonal to every additive
cohort and period effect, as checked by `TWFE.Example.fixed_effects_cancel`.

| Treated cell | Effect | TWFE weight | Simple group-time weight |
| --- | ---: | ---: | ---: |
| Early, period 1 | 1 | 7/10 | 1/3 |
| Early, period 2 | 11 | −1/5 | 1/3 |
| Late, period 2 | 1 | 1/2 | 1/3 |

`TWFE.Example.sign_reversal` checks the denominator, the negative weight
and the exact results **−1** and **13/3**. The benchmark uses 70 units with
the same cohort proportions, additive effects and a disturbance with zero
mean in each cell. It exercises both absorption modes in
[did.twfe](../engines/python/capy_py/did.py) and the simple aggregation in
[did.callaway_santanna](../engines/python/capy_py/did_modern.py).

`GroupTime.identifies` aggregates the two-period identification theorem when
each included comparison has parallel untreated trends and no anticipation.
The probability law indexes selected cells. A cohort contributing multiple
periods enters once per cell. The extractor checks the normalization and
the extra influence term for estimated shares. `GroupTime.correction_zero`
proves the changes to the weights sum to zero. This argument assumes valid
comparison cells. It does not certify their selection, all aggregation modes,
or simultaneous confidence bands.

## Partially linear double machine learning

[PartialLinear.lean](LeanEconometrics/PartialLinear.lean) uses residuals
d = D − E[D|X] and y = Y − E[Y|X]. Its score is d(y − θd). A positive
mean squared treatment residual gives a unique root and the empirical
influence values average to zero at that root. In each finite covariate
stratum, let a and b denote errors in the treatment and outcome predictions.
`PLR.remainder` gives the exact change in the expected score

    a (b − θa).

Perturbing both predictions in any fixed direction therefore has zero
derivative at the truth. `PLR.orthogonal` proves this using HasDerivAt.
The argument conditions on fixed predictions. It gives no convergence rate
for fitting, splitting or inference.

For binary treatment with propensity q, the population conditional contrast
has weight q(1−q). Causal interpretation also requires identification of
the conditional contrasts. With two equally frequent strata, effects 0 and
10, and propensities 1/4 and 3/4, the PLR target is 5, equal to the ATE
despite heterogeneous effects. Changing only the second propensity to 1/2
gives 40/7, while the ATE remains 5. The first example refutes the necessity
claim in the upstream `constant_effect` diagnostic. The extractor checks
the use of unclipped treatment predictions, the residual fit, the score and
influence formula in [causalml.py](../engines/python/capy_py/causalml.py).

## Survival

[ProductLimit.lean](LeanEconometrics/ProductLimit.lean) uses unit time steps.
Let A(t) be the probability of duration greater than t. At step t suppose
risk mass is A(t)K(t) and observed event mass is (A(t)−A(t+1))K(t). This
common retention factor is the restriction on censoring used in the proof.
With initial survival one and both factors positive before each step,
the product telescopes to A(n). This is a population identity. Finite-sample
Kaplan–Meier estimates need not equal the population curve.

`Survival.rmst` sums those probabilities and recovers E[min(duration,n)] for
integer durations and horizons. The [existing interval bounds](LeanEconometrics/Survival.lean)
also apply to arbitrary nonnegative widths. Removing tied censorings before
events can only decrease the event-time factor when the remaining risk set
is positive. The source checks cover the risk set before each tied time,
the product factor and the layout of the step integral in
[survival.py](../engines/python/capy_py/survival.py). The benchmark crosses
every event time with every censoring time and checks integer and fractional
horizons. AFT fitting and bootstrap coverage are outside these results.

## Randomization inference

[Fisher.lean](LeanEconometrics/Fisher.lean) orients scores so larger is more
extreme. For a finite list, divide the number of scores at least as extreme
as a selected score by the list length. `Fisher.superuniform` proves that
the fraction of indices with p ≤ α is at most α for every α ≥ 0. Ties are
included. A uniform distinguished index, as obtained by symmetry under an
exchangeable sharp-null design, is the statistical premise. The proof does
not verify the random number generator, cluster assignment rules or the
exchangeability of any particular data set after filtering.

`Fisher.rank_identity` includes the observed score once alongside B draws,
giving (1+k)/(B+1). Repeated scores retain separate indices. A nonnegative
tolerance can only increase the counted tail. The extractor checks all
three tail directions, finite-draw selection and the plus-one expression in
[rct.py](../engines/python/capy_py/rct.py).

### Reproduction of the reporting issues in e6ea8f3

Assign the four largest outcomes among 8, 7, …, 1 to treatment. Use the
greater alternative, 99 draws, seed 0 and no interval inversion. Among all
70 assignments the observed statistic is uniquely maximal. The exact
enumeration p-value is 1/70. The simulated draws miss that assignment and
return 1/100. Both numbers are legitimate. The upstream diagnostic reports
1/70 as the smallest possible simulated value. The displayed formula also
uses absolute values for the one-sided test. The upstream Python snippet
replays a different two-sided procedure and prints 0.05 in this example.

With four treated outcomes all equal to one and four control outcomes all
equal to zero, the observed Welch statistic has a zero denominator. In the
same seeded simulation the upstream adapter reports success with p = 0.01.
The observed score must be finite for the rank argument above.

## Changes in this version

The binary PLR diagnostic and question now explain variance weighting.
The adapter keeps the requested ATE code under its constant-effect model.
The numerical fit is unchanged.

The Fisher adapter rejects an undefined observed statistic, describes the
selected tail, labels the interval inversion as two-sided and reports the
Monte Carlo resolution separately from the enumeration lower bound. The
existing field `smallest_possible_p` stores the grid resolution, which may
be unattainable when scores tie. Its companion `enumeration_lower_bound`
is the reciprocal assignment count when the count is finite.

The Python snippet accompanying the result now replays the same adapter
with the saved sample settings, roles, methods, options and seed. It requires
the same capy_py installation and original data.parquet file.
[Regression tests](../tests/python/test_fisher_reporting.py) execute the
snippet for clustered assignments within blocks and check the reported
probability. The separate project-wide exports are unchanged.
