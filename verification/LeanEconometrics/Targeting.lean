module

public import LeanEconometrics.AIPW
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section
noncomputable section
namespace LeanEconometrics.TMLE

def fluctuation (offset h ε : ℝ) := (1 + Real.exp (-(offset + ε*h)))⁻¹
def score (h y p : ℝ) := h * (y - p)
def info (h p : ℝ) := h * h * p * (1 - p)

theorem score_deriv (offset h ε y : ℝ) :
    HasDerivAt (fun t => score h y (fluctuation offset h t))
      (-info h (fluctuation offset h ε)) ε := by
  have hp := (((hasDerivAt_id' ε).mul_const h).const_add offset).neg.exp.const_add 1
  have hi := hp.inv (add_pos zero_lt_one (Real.exp_pos _)).ne'
  convert (hi.const_sub y).const_mul h using 1
  · rfl
  simp only [info, fluctuation, Pi.neg_apply]
  field_simp
  ring

theorem interior (offset h ε : ℝ) :
    0 < fluctuation offset h ε ∧ fluctuation offset h ε < 1 :=
  ⟨inv_pos.mpr (add_pos zero_lt_one (Real.exp_pos _)),
    inv_lt_one_of_one_lt₀ (lt_add_of_pos_right _ (Real.exp_pos _))⟩

theorem positive_info (offset h ε : ℝ) (hh : h ≠ 0) :
    0 < info h (fluctuation offset h ε) :=
  mul_pos (mul_pos (mul_self_pos.mpr hh) (interior offset h ε).1)
    (sub_pos.mpr (interior offset h ε).2)

def ateH (d g : ℝ) := d / g - (1 - d) / (1 - g)
def attH (d g p : ℝ) := (d - (1 - d) * g / (1 - g)) / p

theorem ate_score (d g y q₁ q₀ : ℝ) (hd : d = 0 ∨ d = 1) :
    (q₁ - q₀) + score (ateH d g) y (d*q₁ + (1-d)*q₀) = AIPW.ate y d g q₁ q₀ := by
  rcases hd with rfl | rfl
  all_goals simp [score, ateH, AIPW.ate, div_eq_mul_inv, sub_eq_add_neg, mul_comm]

theorem att_score (d g p y q₁ q₀ : ℝ) (hd : d = 0 ∨ d = 1) :
    score (attH d g p) y (d*q₁ + (1-d)*q₀) + d / p * (q₁-q₀) = AIPW.att y d g q₀ p := by
  rcases hd with rfl | rfl
  all_goals simp only [attH, score, AIPW.att, zero_mul, one_mul, sub_zero, sub_self,
    zero_add, add_zero, div_eq_mul_inv]
  all_goals ring

variable {ι : Type*} (s : Finset ι) (w contrast residual : ι → ℝ)

def estimate (scale : ℝ) :=
  ((∑ i ∈ s, w i * contrast i) / ∑ i ∈ s, w i) * scale

/-- w is one for ATE or D/p for ATT. The error of the centering
condition is exactly the scaled fluctuation score, even before convergence. -/
theorem centering (scale : ℝ) (hw : 0 < ∑ i ∈ s, w i) :
    (∑ i ∈ s, ((residual i + w i * contrast i) * scale -
      w i * estimate s w contrast scale)) = (∑ i ∈ s, residual i) * scale := by
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_add_distrib,
    estimate, ← mul_assoc (∑ i ∈ s, w i), mul_div_cancel₀ _ hw.ne', add_mul, add_sub_cancel_right]

theorem bounded (scale : ℝ) (hs : 0 ≤ scale) (hw : 0 < ∑ i ∈ s, w i)
    (hn : ∀ i ∈ s, 0 ≤ w i) (hc : ∀ i ∈ s, |contrast i| ≤ 1) :
    |estimate s w contrast scale| ≤ scale := by
  rw [estimate, abs_mul, abs_of_nonneg hs, abs_div, abs_of_pos hw]
  exact mul_le_of_le_one_left hs ((div_le_one hw).mpr
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi =>
      (abs_mul _ _).trans_le ((mul_le_of_le_one_right (abs_nonneg _) (hc i hi)).trans_eq
        (abs_of_nonneg (hn i hi))))))

variable (offset h y : ι → ℝ)

def equation (ε : ℝ) :=
  ∑ i ∈ s, score (h i) (y i) (fluctuation (offset i) (h i) ε)

theorem equation_deriv (ε : ℝ) :
    HasDerivAt (equation s offset h y)
      (-(∑ i ∈ s, info (h i) (fluctuation (offset i) (h i) ε))) ε := by
  rw [← Finset.sum_neg_distrib]
  exact HasDerivAt.fun_sum (A := fun i ε => score (h i) (y i)
    (fluctuation (offset i) (h i) ε)) fun i _ => score_deriv _ _ _ _

theorem decreasing (hs : s.Nonempty) (hh : ∀ i ∈ s, h i ≠ 0) :
    StrictAnti (equation s offset h y) :=
  strictAnti_of_deriv_neg fun ε => (equation_deriv s offset h y ε).deriv.trans_lt
    (neg_neg_of_pos (Finset.sum_pos (fun i hi => positive_info _ _ _ (hh i hi)) hs))

theorem unique_root (hs : s.Nonempty) (hh : ∀ i ∈ s, h i ≠ 0) (a b : ℝ)
    (ha : equation s offset h y a = 0) (hb : equation s offset h y b = 0) : a = b :=
  (decreasing s offset h y hs hh).injective (ha.trans hb.symm)

end LeanEconometrics.TMLE
