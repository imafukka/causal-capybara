# Regression verification

## The model and theorems

[LinearModel.lean](LeanEconometrics/LinearModel.lean) fixes the design matrix
`X` and uses a finite conditional probability law with arbitrary real masses.
Outcomes are `Xβ + ε`. The library defines vector expectations, variances and
covariances, then proves their linear transformation laws and positivity.
No independence or normality is assumed.

* `OLS.unbiased` assumes an invertible Gram matrix and zero conditional mean
  of the errors. No constant-variance hypothesis is needed here.
* `OLS.classical_covariance` gives the population covariance
  `v (XᵀX)⁻¹` under `Cov(ε | X) = vI`. This is a statement about the true
  variance parameter. It does not certify the residual estimate of that parameter.
* `OLS.gauss_markov` compares OLS with every matrix `A` for which `Ay` is
  unbiased for every coefficient vector. For `v ≥ 0` and the preceding
  assumptions, the covariance difference is positive semidefinite.
  `OLS.covariance_gap` gives the exact difference `v (A-L)(A-L)ᵀ`, where
  `L = (XᵀX)⁻¹Xᵀ`. Thus the inequality holds for every linear contrast.

[MatrixFit.lean](LeanEconometrics/MatrixFit.lean) also treats singular designs.
Let `S = diag(√w)`, `G = (SX)ᵀ(SX)`. Given nonnegative weights and any
matrix `B` satisfying `GBG = G`, `OLS.wls_minimizes` proves that
`B(SX)ᵀSy` minimizes the original weighted sum of squared residuals. The
existing [least squares proof](LeanEconometrics/LeastSquares.lean) gives
agreement of fitted values on rows with positive weight. Coefficients can
differ when a regressor is redundant.

`OLS.frisch_waugh_lovell` takes the two blocks of joint normal equations,
an invertible controls Gram matrix and an invertible residualized design Gram
matrix. Regressing residualized outcomes on residualized predictors recovers
the same coefficients. `OLS.partial_residual` identifies the residual vector.
The theorem does not equate reported standard errors across the two fits.

[Robust.lean](LeanEconometrics/Robust.lean) proves positive semidefiniteness
of the HC0–HC3 and cluster covariance matrices under symmetric bread,
nonnegative correction factors and, for HC, positive residual degrees of
freedom and effective leverages below one. It proves an exact diagonal formula
and that a single cluster gives a zero matrix under the normal equations.
This explains the one-cluster rejection in [stats.ols](../engines/python/capy_py/stats.py).
A positive semidefinite covariance estimate alone gives no coverage guarantee.

## How the code is checked

The extractor checks selected syntax trees in `stats.ols`, including square-root
row scaling, the coefficient calculation, leverage clipping and sandwich
assembly. The matrix layout is a reviewed template guarded by AST equality.
The four HC expressions are translated from arithmetic syntax. The
`weighted_fit_minimizes` and `hc_weights_match` theorems in
[Capybara.lean](Capybara.lean) link the result to the library. Neither the
translator nor NumPy, rank detection, group construction or BLAS is verified.

[test_regression.py](test_regression.py) independently evaluates a two-column
fit using rational centered sums, coefficient influences and cluster totals.
It checks coefficients, covariance entries and squared standard errors in
twelve configurations, including a zero weight. It also checks partial
regression and fitted values with duplicate columns. The normal verification
command runs these examples.

## A numerical counterexample in upstream e6ea8f3

With an intercept, `x = [-2,-1,0,1,2]`, `y = [1,2,5,6,11]`, scale only
the predictor by a nonzero constant. The exact OLS intercept is 5, the
slope in original units is 2.4 and the minimum residual sum of squares is
4.4. The upstream solver gave these results with NumPy 2.5.2 on Linux x86-64.

| Multiplier | Intercept | Slope in original units | Residual sum of squares | Reported rank |
| --- | ---: | ---: | ---: | ---: |
| 1 | 5 | 2.4 | 4.4 | 2 |
| 1e9 | 0 | 2.4 | 129.4 | 2 |
| 1e-9 | 5 | approximately 0 | 62 | 2 |

Run this in the repository root with the Python environment activated.

```sh
PYTHONPATH=engines/python python - <<'PY'
import numpy as np
from capy_py import stats
x = np.arange(-2., 3.)
for k in (1., 1e9, 1e-9):
    fit = stats.ols([1, 2, 5, 6, 11], np.column_stack([np.ones(5), k*x]), ["const", "x"])
    print(k, fit.params * [1, k], fit.resid @ fit.resid, fit.rank)
PY
```

The upstream rank diagnostic scales columns before checking their singular values.
The original solver instead computes the pseudoinverse of the unscaled Gram
matrix. Squaring the singular values can place a valid direction below the
numerical cutoff, invalidating the exact inner-inverse assumption. For example,
the Gram matrix at scale 1e9 is diagonal with entries 5 and 1e19.

`OLS.rescale` proves the exact-arithmetic basis for solving in scaled
coordinates and transforming back. The proof assumes full rank and an
invertible change of coordinates. It provides no universal error bound for
the floating-point computation.


## Change in this branch

This version computes the coefficient map from the weighted design directly.
For full-rank designs the solver scales each column to unit norm and converts
the coefficients back to the original units. For rank-deficient designs it
uses the unscaled design for the minimum-norm convention. Both branches
construct the covariance bread as the coefficient map times its transpose.

`Capybara.normalized_fit` establishes the exact full-rank formula given an
invertible column scaling and the inner-inverse identity for the scaled
problem. `weighted_fit_minimizes` states the relationship required between
the returned coefficient map and an inner inverse of the weighted Gram
matrix. NumPy's SVD, tolerances and floating-point operations remain outside
the proof. The change is limited to `stats.ols`. Other solvers and the separate
HAC calculation have their own numerical behavior.

[Unit-change tests](../tests/python/test_ols_units.py) check scales 1e-9 and
1e9 with and without observation weights, across all six covariance choices,
plus a rank-deficient example. In the five-row example all three scales now
give an intercept of 5 and residual sum of squares 4.4 up to rounding.
