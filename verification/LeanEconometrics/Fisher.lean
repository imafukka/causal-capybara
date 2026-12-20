module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! A finite rank argument for exact and Monte Carlo randomization tests.
Orient the statistic so larger means more extreme. -/

@[expose] public section
noncomputable section
namespace LeanEconometrics.Fisher

variable {ι : Type*} (s : Finset ι) (T : ι → ℝ)

def extreme (i : ι) := s.filter (fun j => T i ≤ T j)
def p (i : ι) : ℝ := (extreme s T i).card / (s.card : ℝ)

/-- Conditional on a fixed list of scores, uniform selection of the
distinguished index gives a super-uniform p-value, including ties. -/
theorem superuniform (hs : s.Nonempty) (α : ℝ) (ha : 0 ≤ α) :
    ((s.filter (fun i => p s T i ≤ α)).card : ℝ) / s.card ≤ α := by
  by_cases h : (s.filter (fun i => p s T i ≤ α)).Nonempty
  · obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image _ T h
    exact le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr
      (Finset.card_le_card (fun j hj => Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hj).1, hmin j hj⟩))) (Nat.cast_pos.mpr (Finset.card_pos.mpr hs)).le)
      (Finset.mem_filter.mp hi).2
  · simpa [Finset.not_nonempty_iff_eq_empty.mp h] using ha

def plusOne (k B : ℝ) : ℝ := (1 + k) / (B + 1)

/-- Include the observed score once. Repeated simulated scores retain
their multiplicity through distinct indices. -/
theorem rank_identity [DecidableEq ι] (i : ι) (hi : i ∉ s) :
    p (insert i s) T i = plusOne (extreme s T i).card s.card := by
  simp [p, extreme, plusOne, Finset.filter_insert, hi, add_comm]

theorem bounds (k B : ℝ) (hk : 0 ≤ k) (h : k ≤ B) :
    1 / (B + 1) ≤ plusOne k B ∧ plusOne k B ≤ 1 :=
  let hp := add_pos_of_nonneg_of_pos (hk.trans h) zero_lt_one
  ⟨div_le_div_of_nonneg_right (le_add_of_nonneg_right hk) hp.le,
   (div_le_one hp).mpr ((add_comm _ _).trans_le (add_le_add_left h 1))⟩

theorem tolerance (i : ι) (δ : ℝ) (h : 0 ≤ δ) :
    p s T i ≤ ((s.filter (fun j => T i - δ ≤ T j)).card : ℝ) / s.card :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun _ hj =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1,
      (sub_le_self _ h).trans (Finset.mem_filter.mp hj).2⟩)) (Nat.cast_nonneg _)

theorem enumeration_bound (i : ι) (hi : i ∈ s) :
    1 / (s.card : ℝ) ≤ p s T i :=
  div_le_div_of_nonneg_right
    (Nat.one_le_cast.mpr (Finset.card_pos.mpr
      (show (extreme s T i).Nonempty from ⟨i, Finset.mem_filter.mpr ⟨hi, le_rfl⟩⟩)))
    (Nat.cast_nonneg _)

theorem mc_below_enumeration : plusOne 0 99 < 1 / 70 := by norm_num [plusOne]

end LeanEconometrics.Fisher
