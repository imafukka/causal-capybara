module

public import LeanEconometrics.Randomization
public import LeanEconometrics.Contrasts
public import LeanEconometrics.MatrixFit

/-! Binary encouragement and linear instrumental variables. -/

@[expose] public section
noncomputable section
namespace LeanEconometrics.IV
open RCT Matrix
variable {Ω ι κ τ : Type*} [Fintype ι]

/- Uptake under offer and no offer. Exclusion is encoded by indexing
the outcome only by actual uptake, with no direct argument for the offer. -/
variable (d : Bool → ι → Bool) (y : Bool → ι → ℝ)

def complier (i : ι) : ℝ := flag (d true i && !d false i)
def uptake (b : Bool) (i : ι) : ℝ := flag (d b i)
def response (b : Bool) (i : ι) : ℝ := y (d b i) i
def MonotoneUptake : Prop := ∀ i, d false i = true → d true i = true

def late : ℝ :=
  (∑ i, complier d i * (y true i - y false i)) / ∑ i, complier d i

omit [Fintype ι] in
theorem switch (hm : MonotoneUptake d) (i : ι) (v : Bool → ℝ) :
    v (d true i) - v (d false i) = complier d i * (v true - v false) := by
  cases h : d false i
  · cases e : d true i
    all_goals simp [complier, flag, h, e]
  · simp [complier, flag, h, hm i h]

theorem first_stage (hm : MonotoneUptake d) : ate (uptake d) = average (complier d) :=
  congrArg average (funext fun i => by simpa [flag, uptake] using switch d hm i flag)

theorem reduced_form (hm : MonotoneUptake d) :
    ate (response d y) = average (fun i => complier d i * (y true i - y false i)) :=
  congrArg average (funext fun i => switch d hm i (fun b => y b i))

variable (P : Law Ω) (z : Ω → ι → Bool)

def intent (v : Bool → ι → ℝ) : ℝ :=
  P.expect (fun s => difference (z s) (observed (z s) v))

/-- The ratio of expected assignment effects. No claim about the expectation
of a ratio whose sample denominator is itself random. -/
theorem identifies_late [Nonempty ι] (h₁ : Balanced P z true) (h₀ : Balanced P z false)
    (hm : MonotoneUptake d) (hc : 0 < ∑ i, complier d i) :
    0 < intent P z (uptake d) ∧
    Wald.ratio (intent P z (response d y)) (intent P z (uptake d)) = late d y := by
  rw [intent, intent, unbiased P z h₁ h₀, unbiased P z h₁ h₀, first_stage d hm,
    reduced_form d y hm, Wald.ratio, average, average, late]
  exact ⟨div_pos hc (Nat.cast_pos.mpr Fintype.card_pos),
    div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) _ _⟩

section Linear
variable [Fintype κ] [Fintype τ] [DecidableEq κ] [DecidableEq τ]
  (X : Matrix ι κ ℝ) (Z : Matrix ι τ ℝ)

def fitted : Matrix ι κ ℝ := Z * (OLS.coefficients Z * X)
def twoStage (v : ι → ℝ) : κ → ℝ := OLS.coefficients (fitted X Z) *ᵥ v

omit [Fintype κ] [DecidableEq κ] in
theorem cross (hz : IsUnit (Zᵀ * Z).det) :
    (fitted X Z)ᵀ * X = (fitted X Z)ᵀ * fitted X Z := by
  rw [fitted, transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Zᵀ,
    ← Matrix.mul_assoc (Zᵀ * Z), OLS.coefficients, ← Matrix.mul_assoc (Zᵀ * Z),
    Matrix.mul_nonsing_inv _ hz, Matrix.one_mul]

/-- Exact error in the sample. In particular, orthogonality here is
an equality for this sample, stronger than a population moment condition. -/
theorem error (hz : IsUnit (Zᵀ * Z).det)
    (hx : IsUnit ((fitted X Z)ᵀ * fitted X Z).det)
    (β : κ → ℝ) (e : ι → ℝ) :
    twoStage X Z (X *ᵥ β + e) - β = twoStage X Z e := by
  rw [twoStage, mulVec_add, mulVec_mulVec, OLS.coefficients, Matrix.mul_assoc,
    cross X Z hz, Matrix.nonsing_inv_mul _ hx, one_mulVec, add_sub_cancel_left]
  rfl

theorem exact_recovery (hz : IsUnit (Zᵀ * Z).det)
    (hx : IsUnit ((fitted X Z)ᵀ * fitted X Z).det)
    (β : κ → ℝ) (e : ι → ℝ) (he : Zᵀ *ᵥ e = 0) :
    twoStage X Z (X *ᵥ β + e) = β := by
  rw [← sub_eq_zero, error X Z hz hx, twoStage, OLS.coefficients, ← mulVec_mulVec,
    fitted, transpose_mul, ← mulVec_mulVec, he, mulVec_zero, mulVec_zero]

end Linear

/-- Scalar IV on residualized data. -/
def ratio (w x v : ι → ℝ) : ℝ := (w ⬝ᵥ v) / (w ⬝ᵥ x)

theorem moment_iff (w x v : ι → ℝ) (b : ℝ) (h : w ⬝ᵥ x ≠ 0) :
    ratio w x v = b ↔ w ⬝ᵥ (v - b • x) = 0 := by
  rw [ratio, div_eq_iff h, dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_eq_zero]

/-- Population moment restriction on a finite law. -/
theorem identifies_slope (w x e : Ω → ℝ) (b : ℝ)
    (h : P.expect (fun s => w s * x s) ≠ 0)
    (he : P.expect (fun s => w s * e s) = 0) :
    Wald.ratio (P.expect (fun s => w s * (b * x s + e s)))
      (P.expect (fun s => w s * x s)) = b := by
  rw [Wald.ratio, div_eq_iff h, Law.expect, Law.expect, Finset.mul_sum]
  simp only [mul_add, Finset.sum_add_distrib, show
    (∑ s ∈ P.states, P.mass s * (w s * e s)) = 0 from he, add_zero, mul_left_comm b]

/-- With one residualized instrument, the second-stage normal equation
reduces to the scalar IV moment when the first-stage slope is nonzero. -/
theorem single_instrument (w x v : ι → ℝ) (a b : ℝ)
    (h : w ⬝ᵥ x ≠ 0)
    (first : w ⬝ᵥ (x - a • w) = 0)
    (second : (a • w) ⬝ᵥ (v - b • (a • w)) = 0) :
    ratio w x v = b := by
  simp only [dotProduct_sub, dotProduct_smul, smul_dotProduct, smul_eq_mul, sub_eq_zero]
    at first second
  rw [← first, mul_left_comm b] at second
  exact (div_eq_iff h).mpr (mul_left_cancel₀ (left_ne_zero_of_mul
    (first ▸ h : a * (w ⬝ᵥ w) ≠ 0)) second)

end LeanEconometrics.IV
