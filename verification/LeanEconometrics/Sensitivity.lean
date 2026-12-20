module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace LeanEconometrics.Sensitivity

def rv (f : ℝ) := f / (Real.sqrt (f^2 + 4) / 2 + f / 2)
def raw (f : ℝ) := (Real.sqrt (f^4 + 4*f^2) - f^2) / 2

theorem hyp (f : ℝ) : 0 < Real.sqrt (f^2 + 4) :=
  Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg f) (by norm_num))

theorem rationalize (f : ℝ) (hf : 0 ≤ f) : raw f = rv f := by
  have he : Real.sqrt (f^4 + 4*f^2) = f * Real.sqrt (f^2 + 4) := by
    rw [show f^4 + 4*f^2 = f^2 * (f^2 + 4) by ring, Real.sqrt_mul (sq_nonneg f),
      Real.sqrt_sq hf]
  rw [raw, he, rv, eq_div_iff (add_pos_of_pos_of_nonneg
    (half_pos (hyp f)) (div_nonneg hf zero_le_two)).ne']
  nlinarith [congrArg (fun x : ℝ => f * x) (Real.sq_sqrt (le_of_lt
    (Real.sqrt_pos.mp (hyp f))))]

theorem rv_equation (f : ℝ) (hf : 0 ≤ f) : rv f ^ 2 = f^2 * (1 - rv f) := by
  rw [← rationalize f hf, raw]
  nlinarith [Real.sq_sqrt (show 0 ≤ f^4 + 4*f^2 by positivity)]

theorem rv_bounds (f : ℝ) (hf : 0 ≤ f) : 0 ≤ rv f ∧ rv f < 1 :=
  let hp := add_pos_of_pos_of_nonneg (half_pos (hyp f)) (div_nonneg hf zero_le_two)
  ⟨div_nonneg hf hp.le, (div_lt_one hp).mpr (by
    linarith [show f < Real.sqrt (f^2 + 4) from
      Real.lt_sqrt_of_sq_lt (by linarith)])⟩

theorem critical_branch (f c : ℝ) (hf : 0 < f) :
    (f^2 - c^2) / (1 + f^2) = (1 - c / f) * (1 + c / f) / (1 + (1 / f)^2) := by
  field_simp
  ring

def partialR2 (t df : ℝ) := t^2 / (t^2 + df)
def bias (x y se df : ℝ) := Real.sqrt (y*x / (1-x)) * se * Real.sqrt df

theorem partial_bounds (t df : ℝ) (hd : 0 < df) :
    0 ≤ partialR2 t df ∧ partialR2 t df < 1 :=
  let hp := add_pos_of_nonneg_of_pos (sq_nonneg t) hd
  ⟨div_nonneg (sq_nonneg t) hp.le, (div_lt_one hp).mpr (lt_add_of_pos_right _ hd)⟩

theorem bias_sq (x y se df : ℝ) (hx : 0 ≤ x) (hu : x < 1) (hy : 0 ≤ y) (hd : 0 ≤ df) :
    bias x y se df ^ 2 = y*x / (1-x) * se^2 * df := by
  rw [bias, mul_pow, mul_pow, Real.sq_sqrt (div_nonneg (mul_nonneg hy hx)
    (sub_nonneg.mpr hu.le)), Real.sq_sqrt hd]

def eValue (r : ℝ) := r + Real.sqrt (r * (r - 1))
def joint (x : ℝ) := x^2 / (2*x - 1)

theorem eValue_threshold (r x : ℝ) (hr : 1 ≤ r) (hx : 1 ≤ x) :
    r ≤ joint x ↔ eValue r ≤ x := by
  rw [joint, le_div_iff₀ (by linarith : 0 < 2*x-1), eValue, ← le_sub_iff_add_le']
  rw [Real.sqrt_le_iff]
  exact ⟨fun h => ⟨sub_nonneg.mpr (le_of_mul_le_mul_right
    (h.trans (by nlinarith)) (by linarith)), by nlinarith⟩, fun h => by nlinarith [h.2]⟩

def upper (γ : ℝ) := γ / (1 + γ)
def lower (γ : ℝ) := 1 / (1 + γ)

theorem odds_bounds (γ : ℝ) (h : 1 ≤ γ) :
    lower γ ≤ upper γ ∧ lower γ + upper γ = 1 ∧
    lower γ * (1 - lower γ) = upper γ * (1 - upper γ) := by
  have he : lower γ + upper γ = 1 := by
    rw [lower, upper, ← add_div, div_self (by linarith : 1 + γ ≠ 0)]
  exact ⟨div_le_div_of_nonneg_right h (by linarith), he, by rw [← he, add_sub_cancel_left, add_sub_cancel_right, mul_comm]⟩

/-- A common partial R² of x in both equations can remove an effect of
standardized magnitude f exactly when x reaches the robustness value. -/
theorem equal_strength (f x : ℝ) (hf : 0 ≤ f) (hx : 0 ≤ x) (hu : x < 1) :
    f ≤ Real.sqrt (x*x / (1-x)) ↔ rv f ≤ x := by
  rw [Real.le_sqrt hf (div_nonneg (mul_self_nonneg x) (sub_nonneg.mpr hu.le)),
    le_div_iff₀ (sub_pos.mpr hu)]
  constructor
  · exact fun h => le_of_not_gt fun hlt => by
      nlinarith [rv_equation f hf, mul_pos (sub_pos.mpr hlt)
        (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (hx.trans_lt hlt) hx) (sq_nonneg f))]
  · exact fun h => by
      nlinarith [rv_equation f hf, mul_nonneg (sub_nonneg.mpr h)
        (add_nonneg (add_nonneg (rv_bounds f hf).1 hx) (sq_nonneg f))]

end LeanEconometrics.Sensitivity
