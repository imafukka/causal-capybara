module

public import LeanEconometrics.Controls
public import LeanEconometrics.AIPW
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace LeanEconometrics.PLR

def score (d y θ : ℝ) := d * (y - θ * d)
def influence (d y θ den : ℝ) := score d y θ / den

variable {ι : Type*} (P : Law ι) (d y : ι → ℝ)

def moment (θ : ℝ) := P.expect (fun i => score (d i) (y i) θ)
def den := P.expect (fun i => d i ^ 2)
def slope := P.expect (fun i => d i * y i) / den P d

/-- Within one covariate stratum d and y are the oracle residuals.
The perturbations a and b are the errors in the two conditional means. -/
theorem remainder (hd : P.expect d = 0) (hy : P.expect y = 0) (θ a b : ℝ) :
    moment P (fun i => d i - a) (fun i => y i - b) θ =
      moment P d y θ + a * (b - θ * a) := calc
    _ = ∑ i ∈ P.states, (P.mass i * score (d i) (y i) θ +
        (P.mass i * d i) * (2 * θ * a - b) - (P.mass i * y i) * a +
        P.mass i * (a * (b - θ * a))) :=
      Finset.sum_congr rfl fun i _ => by
        unfold score
        ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, P.total,
        show (∑ i ∈ P.states, P.mass i * d i) = 0 from hd,
        show (∑ i ∈ P.states, P.mass i * y i) = 0 from hy,
        zero_mul, one_mul, sub_zero, add_zero, moment, Law.expect]

theorem orthogonal (hd : P.expect d = 0) (hy : P.expect y = 0) (θ a b : ℝ) :
    HasDerivAt (fun t => moment P (fun i => d i - t*a) (fun i => y i - t*b) θ) 0 0 := by
  simp only [remainder P d y hd hy]
  simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const a).mul
    (((hasDerivAt_id' (0 : ℝ)).mul_const b).sub
      (((hasDerivAt_id' (0 : ℝ)).mul_const a).const_mul θ))).const_add (moment P d y θ)

theorem moment_formula (θ : ℝ) :
    moment P d y θ = P.expect (fun i => d i * y i) - θ * den P d := by
  simp only [moment, Law.expect, score, den, sq, mul_sub, Finset.sum_sub_distrib,
    Finset.mul_sum, mul_left_comm θ]

theorem root_iff (h : 0 < den P d) (θ : ℝ) :
    moment P d y θ = 0 ↔ slope P d y = θ := by
  rw [moment_formula, slope, sub_eq_zero, div_eq_iff h.ne']

theorem influence_centered (h : 0 < den P d) :
    P.expect (fun i => influence (d i) (y i) (slope P d y) (den P d)) = 0 := by
  simp only [influence, Law.expect, ← mul_div_assoc, ← Finset.sum_div]
  exact div_eq_zero_iff.mpr (.inl ((root_iff P d y h _).mpr rfl))

/-- With binary D and true conditional means, the score loads each
conditional contrast by the conditional variance of D. -/
def variance (q : ℝ) := q * (1 - q)

def binaryMoment (q y₁ y₀ θ : ℝ) :=
  let m := q * y₁ + (1 - q) * y₀
  q * score (1 - q) (y₁ - m) θ + (1 - q) * score (-q) (y₀ - m) θ

theorem binary_formula (q y₁ y₀ θ : ℝ) :
    binaryMoment q y₁ y₀ θ = variance q * (y₁ - y₀ - θ) := by
  simp only [binaryMoment, score, variance]
  ring

theorem binary_target (q y₁ y₀ : ι → ℝ) (θ : ℝ)
    (h : 0 < P.expect (fun i => variance (q i))) :
    P.expect (fun i => binaryMoment (q i) (y₁ i) (y₀ i) θ) = 0 ↔
      P.expect (fun i => variance (q i) * (y₁ i - y₀ i)) /
        P.expect (fun i => variance (q i)) = θ := by
  rw [div_eq_iff h.ne']
  simp only [binary_formula, Law.expect, mul_sub, Finset.sum_sub_distrib,
    sub_eq_zero, Finset.sum_mul, mul_assoc, mul_comm θ]

/-- Heterogeneous effects can still average to the ordinary ATE when
treatment variance is constant across strata. -/
theorem equal_variance_example :
    binaryMoment (1/4) 0 0 5 + binaryMoment (3/4) 10 0 5 = 0 ∧
    binaryMoment (1/4) 0 0 5 + binaryMoment (1/2) 10 0 5 ≠ 0 := by
  norm_num [binary_formula, variance]

end LeanEconometrics.PLR
