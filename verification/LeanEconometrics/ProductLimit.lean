module

public import LeanEconometrics.Survival
public import LeanEconometrics.Controls
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring

/-! Discrete product limits. At step t an event is recorded before censoring
at that step. The survival mass is defined just before each step. -/

@[expose] public section
noncomputable section
namespace LeanEconometrics.Survival

def curve (deaths risk : ℕ → ℝ) (n : ℕ) :=
  ∏ t ∈ Finset.range n, factor (deaths t) (risk t)

/-- Independence at the risk-set level gives the same positive retention
factor for events and for all units at risk. -/
theorem cancels (before after keep : ℝ) (hb : 0 < before) (hk : 0 < keep) :
    factor ((before - after) * keep) (before * keep) = after / before := by
  rw [factor, mul_div_mul_right _ _ hk.ne', sub_div, div_self hb.ne', sub_sub_cancel]

theorem product_limit (alive keep : ℕ → ℝ) (n : ℕ)
    (h₀ : alive 0 = 1) (ha : ∀ t < n, 0 < alive t) (hk : ∀ t < n, 0 < keep t) :
    curve (fun t => (alive t - alive (t+1)) * keep t)
      (fun t => alive t * keep t) n = alive n := by
  induction n with
  | zero => simp [curve, h₀]
  | succ n ih =>
    rw [curve, Finset.prod_range_succ, ← curve, ih (fun t h => ha t (Nat.lt_succ_of_lt h))
      (fun t h => hk t (Nat.lt_succ_of_lt h)), cancels _ _ _ (ha n n.lt_succ_self)
      (hk n n.lt_succ_self), mul_div_cancel₀ _ (ha n n.lt_succ_self).ne']

variable {ι : Type*} (P : Law ι) (duration : ι → ℕ)

def alive (t : ℕ) := P.expect (fun i => if t < duration i then 1 else 0)

def restricted (n : ℕ) := P.expect (fun i => (min n (duration i) : ℕ))

theorem restricted_step (n : ℕ) :
    restricted P duration (n+1) = restricted P duration n + alive P duration n := by
  simp only [restricted, alive, Law.expect, ← Finset.sum_add_distrib, ← mul_add]
  refine Finset.sum_congr rfl fun i _ => congrArg (P.mass i * ·) ?_
  by_cases h : n < duration i
  · simp [min_eq_left h.le, h]
  · simp [min_eq_right (le_of_not_gt h), h]
    exact (Nat.cast_le.mpr (le_of_not_gt h)).trans (le_add_of_nonneg_right zero_le_one)

theorem restricted_sum (n : ℕ) :
    ∑ t ∈ Finset.range n, alive P duration t = restricted P duration n := by
  induction n with
  | zero => simp [restricted, Law.expect]
  | succ n ih => rw [Finset.sum_range_succ, ih, restricted_step]

theorem rmst (keep : ℕ → ℝ) (n : ℕ) (h₀ : alive P duration 0 = 1)
    (ha : ∀ t < n, 0 < alive P duration t) (hk : ∀ t < n, 0 < keep t) :
    ∑ t ∈ Finset.range n, curve
      (fun j => (alive P duration j - alive P duration (j+1)) * keep j)
      (fun j => alive P duration j * keep j) t = restricted P duration n :=
  (Finset.sum_congr rfl fun t ht => product_limit _ _ t h₀
    (fun j hj => ha j (hj.trans (Finset.mem_range.mp ht)))
    (fun j hj => hk j (hj.trans (Finset.mem_range.mp ht)))).trans (restricted_sum P duration n)

/-- Removing same-time censorings before events would lower the factor. -/
theorem tied_order (d r c : ℝ) (hd : 0 ≤ d) (hc : 0 ≤ c) (h : 0 < r - c) :
    factor d (r - c) ≤ factor d r :=
  sub_le_sub_left (div_le_div_of_nonneg_left hd h (sub_le_self r hc)) 1

end LeanEconometrics.Survival
