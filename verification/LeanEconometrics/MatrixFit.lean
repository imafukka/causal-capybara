module

public import LeanEconometrics.LinearModel
public import LeanEconometrics.LeastSquares
public import Mathlib.Analysis.Real.Sqrt

/-! Exact normal equations, including singular designs. Only the inner inverse
identity G B G = G is required of the generalized inverse in a fit. -/

@[expose] public section
noncomputable section
namespace LeanEconometrics.OLS
open Matrix

variable {ι κ τ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (X : Matrix ι κ ℝ) (B : Matrix κ κ ℝ)

def InnerInverse : Prop := (Xᵀ * X) * B * (Xᵀ * X) = Xᵀ * X

theorem solve_cross (hb : InnerInverse X B) :
    (Xᵀ * X) * B * Xᵀ = Xᵀ := by
  have h := mul_conjTranspose_mul_self_eq_zero X ((Xᵀ * X) * B - 1)
  simp only [conjTranspose_eq_transpose_of_trivial, Matrix.sub_mul, Matrix.one_mul,
    sub_eq_zero] at h
  exact h.mp hb

def solve (y : ι → ℝ) : κ → ℝ := B *ᵥ (Xᵀ *ᵥ y)

theorem normal (hb : InnerInverse X B) (y : ι → ℝ) :
    Xᵀ *ᵥ (y - X *ᵥ solve X B y) = 0 := by
  rw [mulVec_sub, solve, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec,
    solve_cross X B hb, sub_self]

theorem unique_normal (hx : IsUnit (Xᵀ * X).det) (y : ι → ℝ) (b : κ → ℝ)
    (h : Xᵀ *ᵥ (y - X *ᵥ b) = 0) : coefficients X *ᵥ y = b := by
  rw [mulVec_sub, sub_eq_zero] at h
  rw [coefficients, ← mulVec_mulVec, h, mulVec_mulVec, mulVec_mulVec,
    Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hx, one_mulVec]

variable [DecidableEq ι] (w y : ι → ℝ)

def scale (w : ι → ℝ) : Matrix ι ι ℝ := diagonal fun i => Real.sqrt (w i)

omit [Fintype ι] in
theorem scale_symm : (scale w)ᵀ = scale w := by
  simp [scale]

theorem scale_square (hw : ∀ i, 0 ≤ w i) : (scale w)ᵀ * scale w = diagonal w := by
  rw [scale_symm, scale, diagonal_mul_diagonal]
  exact congrArg diagonal (funext fun i => Real.mul_self_sqrt (hw i))

def wls : κ → ℝ := solve (scale w * X) B (scale w *ᵥ y)

theorem weighted_normal (hw : ∀ i, 0 ≤ w i) (hb : InnerInverse (scale w * X) B) :
    Xᵀ *ᵥ (diagonal w *ᵥ (y - X *ᵥ wls X B w y)) = 0 := by
  have h := normal (scale w * X) B hb (scale w *ᵥ y)
  rwa [transpose_mul, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_sub,
    mulVec_mulVec _ (scale w)ᵀ, scale_square w hw] at h

def sample (hw : ∀ i, 0 ≤ w i) : Regression ι κ :=
  ⟨Finset.univ, Finset.univ, X, y, w, fun i _ => hw i⟩

theorem sample_normal (hw : ∀ i, 0 ≤ w i) (hb : InnerInverse (scale w * X) B) :
    (sample X w y hw).Normal (wls X B w y) := by
  intro j _
  simpa only [mulVec_transpose, vecMul, dotProduct, mulVec_diagonal, Pi.sub_apply,
    Pi.zero_apply, sample, Regression.residual, Regression.predict]
    using! congrFun (weighted_normal X B w y hw hb) j

/-- The weighted solution minimizes the original loss, even with zero weights
or dependent columns, provided the Gram inner inverse is exact. -/
theorem wls_minimizes (hw : ∀ i, 0 ≤ w i) (hb : InnerInverse (scale w * X) B) (b : κ → ℝ) :
    (sample X w y hw).loss (wls X B w y) ≤ (sample X w y hw).loss b :=
  (sample X w y hw).minimizes _ b (sample_normal X B w y hw hb)

def residualizer : Matrix ι ι ℝ := 1 - X * coefficients X

theorem annihilates (hx : IsUnit (Xᵀ * X).det) : residualizer X * X = 0 := by
  rw [residualizer, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, left_inverse X hx,
    Matrix.mul_one, sub_self]

theorem residualizer_symm : (residualizer X)ᵀ = residualizer X := by
  rw [residualizer, transpose_sub, transpose_one, transpose_mul, coefficients,
    transpose_mul, transpose_transpose, gram_inverse_symm, Matrix.mul_assoc]

theorem fixes (r : ι → ℝ) (hr : Xᵀ *ᵥ r = 0) : residualizer X *ᵥ r = r := by
  rw [residualizer, sub_mulVec, one_mulVec, ← mulVec_mulVec, coefficients,
    ← mulVec_mulVec, hr, mulVec_zero, mulVec_zero, sub_zero]

variable [Fintype τ] [DecidableEq τ] (Z : Matrix ι τ ℝ)

omit [DecidableEq κ] in
theorem partial_residual (hz : IsUnit (Zᵀ * Z).det) (b : κ → ℝ) (c : τ → ℝ)
    (h : Zᵀ *ᵥ (y - X *ᵥ b - Z *ᵥ c) = 0) :
    residualizer Z *ᵥ y - (residualizer Z * X) *ᵥ b = y - X *ᵥ b - Z *ᵥ c := by
  have he := fixes Z _ h
  rwa [mulVec_sub, mulVec_sub, mulVec_mulVec, mulVec_mulVec, annihilates Z hz,
    zero_mulVec, sub_zero] at he

/-- Frisch–Waugh–Lovell. Regressing residualized outcomes on residualized X
recovers the X coefficients of the joint normal equations with controls Z. -/
theorem frisch_waugh_lovell (hz : IsUnit (Zᵀ * Z).det)
    (hx : IsUnit ((residualizer Z * X)ᵀ * (residualizer Z * X)).det)
    (b : κ → ℝ) (c : τ → ℝ) (h₁ : Xᵀ *ᵥ (y - X *ᵥ b - Z *ᵥ c) = 0)
    (h₂ : Zᵀ *ᵥ (y - X *ᵥ b - Z *ᵥ c) = 0) :
    coefficients (residualizer Z * X) *ᵥ (residualizer Z *ᵥ y) = b := by
  apply unique_normal _ hx
  rw [partial_residual X y Z hz b c h₂, transpose_mul, residualizer_symm, ← mulVec_mulVec,
    fixes Z _ h₂, h₁]

omit [DecidableEq ι] in
/-- An exact solve in any invertibly rescaled coordinates can be mapped back
to the original full-rank OLS coefficients. D is the column scaling map. -/
theorem rescale (D E : Matrix κ κ ℝ) (hd : D * E = 1)
    (hx : IsUnit (Xᵀ * X).det) (hb : InnerInverse (X * D) B) :
    D * (B * (X * D)ᵀ) = coefficients X := by
  have he := congrArg (Eᵀ * ·) (solve_cross (X * D) B hb)
  simp only [transpose_mul, ← Matrix.mul_assoc, ← transpose_mul D E, hd, transpose_one,
    Matrix.one_mul] at he
  simpa only [coefficients, transpose_mul, ← Matrix.mul_assoc,
    show (Xᵀ * X)⁻¹ * Xᵀ * X = 1 from left_inverse X hx, Matrix.one_mul]
    using congrArg ((Xᵀ * X)⁻¹ * ·) he

end LeanEconometrics.OLS
