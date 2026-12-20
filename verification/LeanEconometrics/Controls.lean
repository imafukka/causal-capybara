module

public import LeanEconometrics.Randomization
public import LeanEconometrics.MatrixFit

@[expose] public section
noncomputable section
namespace LeanEconometrics
variable {ι κ τ : Type*}

namespace Law
variable (P : Law ι)

theorem constant (c : ℝ) : P.expect (fun _ => c) = c := by
  rw [expect, ← Finset.sum_mul, P.total, one_mul]

end Law

namespace Synthetic
variable (w : Law ι)

/-- Convex combinations of donor outcomes stay in the donor range. -/
theorem range (y : ι → ℝ) (l u : ℝ) (hl : ∀ i ∈ w.states, l ≤ y i)
    (hu : ∀ i ∈ w.states, y i ≤ u) : l ≤ w.expect y ∧ w.expect y ≤ u :=
  ⟨(w.constant l).symm.trans_le (Finset.sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_left (hl i hi) (w.nonneg i hi)),
    (Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (hu i hi) (w.nonneg i hi)).trans_eq (w.constant u)⟩

/-- Under a common linear outcome model, matching the predictor vector
matches the untreated outcome in any period with those loadings. -/
theorem linear_match [Fintype κ] (x : ι → κ → ℝ) (target b : κ → ℝ) (a : ℝ)
    (h : w.mean x = target) :
    w.expect (fun i => a + b ⬝ᵥ x i) = a + b ⬝ᵥ target := by
  simp only [← h, Law.expect, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    w.total, one_mul, Law.mean, dotProduct_sum, dotProduct_smul, smul_eq_mul]

def gap (treated synthetic : ℝ) := treated - synthetic

theorem post_error (periods : Law τ) (treated untreated synthetic : τ → ℝ) :
    periods.expect (fun t => gap (treated t) (synthetic t)) -
      periods.expect (fun t => treated t - untreated t) =
    periods.expect (fun t => untreated t - synthetic t) := by
  simp only [gap, Law.expect_sub, sub_sub_sub_cancel_left]

end Synthetic

namespace FixedEffects
open Matrix
variable (P : Law ι) (y : ι → ℝ)

def within (i : ι) : ℝ := y i - P.expect y

theorem centered : P.expect (within P y) = 0 := by
  exact (P.expect_sub y (fun _ => P.expect y)).trans (by rw [P.constant, sub_self])

theorem invariant (a : ℝ) :
    within P (fun i => y i - a) = within P y :=
  funext fun i => by simp only [within, Law.expect_sub, P.constant, sub_sub_sub_cancel_right]

theorem idempotent : within P (within P y) = within P y := invariant P y (P.expect y)

variable [Fintype ι] [Fintype κ] [Fintype τ] [DecidableEq τ] [DecidableEq ι]
  (D : Matrix ι τ ℝ)

theorem projection (h : IsUnit (Dᵀ * D).det) :
    OLS.residualizer D * OLS.residualizer D = OLS.residualizer D := by
  rw [show OLS.residualizer D * OLS.residualizer D =
    OLS.residualizer D * (1 - D * OLS.coefficients D) from rfl, Matrix.mul_sub,
    Matrix.mul_one, ← Matrix.mul_assoc, OLS.annihilates D h, Matrix.zero_mul, sub_zero]

/-- Joint absorption with a full-rank dummy basis. -/
theorem absorb [DecidableEq κ] (X : Matrix ι κ ℝ)
    (hd : IsUnit (Dᵀ * D).det)
    (hx : IsUnit ((OLS.residualizer D * X)ᵀ * (OLS.residualizer D * X)).det)
    (b : κ → ℝ) (c v : τ → ℝ) (h₁ : Xᵀ *ᵥ (y - X *ᵥ b - D *ᵥ c) = 0)
    (h₂ : Dᵀ *ᵥ (y - X *ᵥ b - D *ᵥ c) = 0) :
    OLS.coefficients (OLS.residualizer D * X) *ᵥ
      (OLS.residualizer D *ᵥ (y + D *ᵥ v)) = b := by
  rw [mulVec_add, mulVec_mulVec v, OLS.annihilates D hd, zero_mulVec, add_zero,
    OLS.frisch_waugh_lovell X y D hd hx b c h₁ h₂]

end FixedEffects
end LeanEconometrics
