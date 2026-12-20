module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Kaplan–Meier products at finite observation times. -/

@[expose] public section
noncomputable section
namespace LeanEconometrics.Survival

def factor (deaths risk : ℝ) : ℝ := 1 - deaths / risk

structure Counts where
  deaths : ℝ
  risk : ℝ
  positive : 0 < risk
  nonneg : 0 ≤ deaths
  bounded : deaths ≤ risk

theorem factor_bounds (c : Counts) : 0 ≤ factor c.deaths c.risk ∧ factor c.deaths c.risk ≤ 1 :=
  ⟨sub_nonneg.mpr ((div_le_one c.positive).mpr c.bounded),
   sub_le_self _ (div_nonneg c.nonneg c.positive.le)⟩

variable {ι : Type*} (counts : ι → Counts)

def probability (times : Finset ι) : ℝ :=
  ∏ i ∈ times, factor (counts i).deaths (counts i).risk

theorem bounds (times : Finset ι) :
    0 ≤ probability counts times ∧ probability counts times ≤ 1 :=
  ⟨Finset.prod_nonneg (fun i _ => (factor_bounds (counts i)).1),
   Finset.prod_le_one₀ (fun i _ => (factor_bounds (counts i)).1)
     (fun i _ => (factor_bounds (counts i)).2)⟩

theorem antitone {early late : Finset ι} (h : early ⊆ late) :
    probability counts late ≤ probability counts early :=
  Finset.prod_le_prod_of_subset_of_le_one₀ h (fun i _ => (factor_bounds (counts i)).1)
    (fun i _ _ => (factor_bounds (counts i)).2)

/-- Integrating the step curve over a partition of the horizon. Each interval
uses the survival level after the events at its left boundary. -/
theorem rmst_bounds {κ : Type*} (intervals : Finset κ)
    (width : κ → ℝ) (past : κ → Finset ι) (horizon : ℝ)
    (hw : ∀ i ∈ intervals, 0 ≤ width i) (hs : ∑ i ∈ intervals, width i = horizon) :
    let area := ∑ i ∈ intervals, width i * probability counts (past i)
    0 ≤ area ∧ area ≤ horizon :=
  ⟨Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (bounds counts (past i)).1,
   (Finset.sum_le_sum fun i hi =>
     mul_le_of_le_one_right (hw i hi) (bounds counts (past i)).2).trans_eq hs⟩

end LeanEconometrics.Survival
