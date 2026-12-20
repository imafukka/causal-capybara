module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-! Finite weighted least squares. The parameterization allows dependent columns
and zero weights. No matrix inverse or uniqueness assumption is needed. -/

@[expose] public section
noncomputable section
namespace LeanEconometrics

structure Regression (ι κ : Type*) where
  rows : Finset ι
  cols : Finset κ
  x : ι → κ → ℝ
  y : ι → ℝ
  w : ι → ℝ
  nonneg : ∀ i ∈ rows, 0 ≤ w i

namespace Regression

variable {ι κ : Type*} (r : Regression ι κ) (b c : κ → ℝ)

def predict (i : ι) : ℝ := ∑ j ∈ r.cols, r.x i j * b j

def residual (i : ι) : ℝ := r.y i - r.predict b i

def loss : ℝ := ∑ i ∈ r.rows, r.w i * (r.residual b i) ^ 2

def Normal : Prop :=
  ∀ j ∈ r.cols, ∑ i ∈ r.rows, r.w i * r.residual b i * r.x i j = 0

theorem orthogonal (h : r.Normal b) :
    ∑ i ∈ r.rows, r.w i * r.residual b i * r.predict c i = 0 := by
  simp only [predict, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun j hj =>
    (Finset.sum_mul _ _ _).symm.trans ((congrArg (· * c j) (h j hj)).trans (zero_mul _))

theorem loss_gap (h : r.Normal b) :
    r.loss c - r.loss b =
      ∑ i ∈ r.rows, r.w i * (r.predict c i - r.predict b i) ^ 2 := by
  calc
    _ = (∑ i ∈ r.rows, r.w i * (r.predict c i - r.predict b i) ^ 2) -
        2 * ((∑ i ∈ r.rows, r.w i * r.residual b i * r.predict c i) -
             ∑ i ∈ r.rows, r.w i * r.residual b i * r.predict b i) := by
      simp only [loss, residual, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    _ = _ := by simp only [r.orthogonal b c h, r.orthogonal b b h, sub_self, mul_zero, sub_zero]

theorem minimizes (h : r.Normal b) : r.loss b ≤ r.loss c :=
  sub_nonneg.mp ((r.loss_gap b c h).symm ▸
    Finset.sum_nonneg (fun i hi => mul_nonneg (r.nonneg i hi) (sq_nonneg _)))

/-- Singular designs can have multiple coefficient vectors, but all normal
solutions agree on fitted values wherever the sample weight is positive. -/
theorem fitted_unique (hb : r.Normal b) (hc : r.Normal c)
    {i : ι} (hi : i ∈ r.rows) (hw : 0 < r.w i) :
    r.predict c i = r.predict b i := by
  have gap := (r.loss_gap b c hb).symm.trans
    (sub_eq_zero.mpr (le_antisymm (r.minimizes c b hc) (r.minimizes b c hb)))
  have e := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j hj => mul_nonneg (r.nonneg j hj) (sq_nonneg (r.predict c j - r.predict b j)))).mp gap i hi
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp e).resolve_left hw.ne'))

end Regression
end LeanEconometrics
