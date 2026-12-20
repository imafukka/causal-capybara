# Sensitivity, mediation, targeting and forests

This chapter covers the mathematical objects behind four parts of the
Python engine. [test_review.py](test_review.py) supplies numerical checks.
The [method index](COVERAGE.md) maps the statements to individual adapters.
The underlying statistical references are listed on the corresponding
method cards in the engine sources linked below.

## Sensitivity analysis

[Sensitivity.lean](LeanEconometrics/Sensitivity.lean) treats the effective
inputs to [sensitivity.py](../engines/python/capy_py/sensitivity.py).
Partial R² is in [0,1) for positive residual degrees of freedom. The
Cinelli–Hazlett bias formula satisfies the squared identity

    bias² = R²_y R²_d / (1 − R²_d) × SE² × df.

For equal strengths x in [0,1), the standardized bias factor is
√(x²/(1−x)). For f ≥ 0, `equal_strength` proves that this factor reaches
or exceeds f precisely when x is at least the following threshold.

    RV(f) = f / (sqrt(f² + 4)/2 + f/2)

The proof of `rationalize` equates this expression to the original
difference of square roots and powers in exact arithmetic. `rv_equation`
and `rv_bounds` give its defining equation and range. `critical_branch`
proves a rescaling identity for the alternative critical-value branch.
The t quantile routine and the choice of branch are outside these claims.

For a risk ratio r oriented to be at least one, `eValue_threshold` proves
that x²/(2x−1) ≥ r exactly when x ≥ r + √(r(r−1)), for x ≥ 1. This is
the equal-strength threshold. The Rosenbaum result is narrower. It proves
ordering, complementarity and equal Bernoulli variance at the two extreme
assignment probabilities for Γ ≥ 1. It gives no accuracy guarantee for
the normal approximation to the signed-rank tail.

### Numerical example in e6ea8f3

With df = 100 and q = 1, the unadjusted robustness value for t = 10⁷
rounds to 1 in the original implementation, although the gap of about
10⁻¹² is representable. At t = 10¹⁰⁰ the fourth power overflows. At
t = 10⁻¹⁷⁰ the square underflows. The rationalized form permits evaluation
with hypot and keeps the small positive result in the last case.

## Mediation

[Mediation.lean](LeanEconometrics/Mediation.lean) works in a single finite
covariate stratum. Fix the treatment on the direct path. Let M be the binary
potential mediator under a chosen treatment level, and let Y₁ and Y₀ denote
potential outcomes for the two mediator levels under the fixed direct
treatment. Compare the unit's own M with a fresh independent draw at the
same marginal probability. The discrepancy is exactly

    E[Y_M] − {P(M=1) E[Y₁] + P(M=0) E[Y₀]} = Cov(M, Y₁ − Y₀).

`identifies` requires the relevant marginal quantities to be identified
and the covariance to vanish. Observational data alone cannot verify this
cross-world restriction. In particular, the four model predictions passed
to a decomposition are not evidence of cross-world independence.

For an affine response α + βa + γm + δam, `affine_mean` proves that
substituting the mediator mean is exact. `controlled` recovers the direct
contrast β + δm, and `linear_paths` gives all five effect components including
the interaction. [longitudinal.py](../engines/python/capy_py/longitudinal.py)
is checked for the four (a, a*) calls and the arithmetic of the decomposition.
The benchmark fits a linear chain with mediator means 1 and 3. Its direct and
indirect paths sum to 23 in either order. The results leave nonlinear model
fitting, general multiple-mediator identification and simulation error open.

## Targeted maximum likelihood

[Targeting.lean](LeanEconometrics/Targeting.lean) differentiates the exact
logistic fluctuation in [causalml.py](../engines/python/capy_py/causalml.py).
For a fixed covariate H and offset L, let p(ε) = logistic(L + εH).
The score H(y−p) has derivative −H²p(1−p). The derivative of the sum
equals minus the total information. In a nonempty sample with all H nonzero,
the equation is strictly decreasing and has at most one finite root.
Existence and convergence of the numerical optimizer require separate analysis.

For binary treatment, the updated contrast plus the residual correction
agrees with the AIPW score for both ATE and ATT. Use effective propensities
strictly between zero and one and a positive treated share for ATT.
`centering` proves that the sum of influence values equals the remaining
fluctuation score times the outcome scale. This also quantifies the failure
of exact centering before convergence. The absolute plug-in estimate is at
most the scale when the updated means lie in [0,1] and the weights have
positive total mass. With padding, the scale is the padded range.

The extractor reads the two covariate formulas, score and information,
and checks the contrast weighting and centering instructions. The numerical
example computes fitted probabilities independently through an odds update.
The derivative proof concerns the exact sigmoid. It omits clipping, stopping
tolerances, training and the coverage of reported intervals.

## Causal forests

[Forest.lean](LeanEconometrics/Forest.lean) treats supplied treatment and
outcome residuals as fixed inputs. The local leaf estimate is

    b = Σ yᵢ dᵢ / Σ dᵢ².

With positive denominator the loss at slope c exceeds the optimum by
(c−b)² Σ dᵢ². This gives the unique minimizer. `split_only` proves that
the splitting labels depend on the response residuals of the splitting
rows alone. `isolated_tree` permits a deterministic tree builder to select
the estimation support using those labels. A change to a response residual
outside both sets leaves the prediction unchanged. `oob` proves invariance
of the average over fixed eligible supports. Here OOB means out of bag.

These claims condition on fixed covariates, treatment residuals, tree
randomness and nuisance inputs. Refitting nuisances after changing a raw
outcome can change other residuals. The proof does not certify training,
the split criterion in scikit-learn, forest consistency or CATE intervals.
The headline population estimate in the adapter uses the doubly robust
score separately from the forest predictions.

### A held-out row changes its prediction in e6ea8f3

Take one tree, 24 rows indexed from zero, feature and outcome residual
equal to the index, and treatment residual 0.5. Use seed 2, depth 1, leaf
minimum 4, subsample fraction 2/3 and split fraction 1/2. Row 21 is held
out. Adding 240 to its outcome residual moves its own prediction from
23 to 43. The small leaf falls back to the full-sample slope. The exact
change 240 × 0.5 / (24 × 0.5²) = 20 follows from `pooled_change`.
Full-sample centering of the splitting labels creates another dependence
even when every leaf has enough estimating rows.

## Changes in this version

The forest computes the initial slope and splitting labels exclusively
from the splitting rows. When a leaf cannot support a local fit, the tree
uses the pooled slope of its estimation rows. In the example above those
eight rows have outcome residuals summing to 81. Row 21 receives 20.25
both before and after the perturbation. The [isolation tests](../tests/python/test_forest_isolation.py)
also inspect the labels supplied to the tree builder.

A tree is skipped if either subsample has insufficient residual treatment
variation. The diagnostic counts all terminal leaves, including those
with no estimation rows. A unit with no eligible out-of-bag tree still
receives an in-sample estimate and is counted in the diagnostic. Nuisance
cross-fitting is unchanged.

The robustness calculation now uses the rationalized root with
`math.hypot` and rescales the critical branch by the squared unadjusted
strength before evaluation. The [extreme-value tests](../tests/python/test_sensitivity_extremes.py)
exercise both branches. The algebraic identities hold over the reals.
The tests check selected floating-point inputs.
