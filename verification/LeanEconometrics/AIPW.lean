module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! Exact AIPW score identities for binary treatment and finitely many strata. -/

@[expose] public section
noncomputable section
namespace LeanEconometrics.AIPW

/-- The propensity g is the value used after any clipping. -/
def ate (y d g m₁ m₀ : ℝ) : ℝ :=
  m₁ - m₀ + d * (y - m₁) / g - (1 - d) * (y - m₀) / (1 - g)

/-- The denominator p is the overall treated share. -/
def att (y d g m₀ p : ℝ) : ℝ :=
  (d * (y - m₀) - (1 - d) * (g / (1 - g)) * (y - m₀)) / p

/-- Arm means and nuisance predictions at fixed covariates.
The true treated share is q and its working estimate is g. -/
structure Cell where
  q : ℝ
  y₁ : ℝ
  y₀ : ℝ
  g : ℝ
  m₁ : ℝ
  m₀ : ℝ

namespace Cell

variable (c : Cell)

def mix (score : ℝ → ℝ → ℝ) : ℝ :=
  c.q * score c.y₁ 1 + (1 - c.q) * score c.y₀ 0

def ateMean : ℝ := c.mix fun y d => ate y d c.g c.m₁ c.m₀

def attMean (p : ℝ) : ℝ := c.mix fun y d => att y d c.g c.m₀ p

def contrast : ℝ := c.y₁ - c.y₀

theorem ate_bias (hg : 0 < c.g) (hu : c.g < 1) :
    c.ateMean - c.contrast =
      (c.g - c.q) * ((c.m₁ - c.y₁) / c.g + (c.m₀ - c.y₀) / (1 - c.g)) := by
  unfold ateMean mix ate contrast
  field_simp
  ring

theorem att_bias {p : ℝ} (hp : 0 < p) (hu : c.g < 1) :
    c.attMean p - c.q * c.contrast / p =
      (c.g - c.q) * (c.m₀ - c.y₀) / ((1 - c.g) * p) := by
  unfold attMean mix att contrast
  field_simp
  ring

theorem ate_robust (hg : 0 < c.g) (hu : c.g < 1)
    (correct : c.g = c.q ∨ (c.m₁ = c.y₁ ∧ c.m₀ = c.y₀)) :
    c.ateMean = c.contrast := by
  rw [← sub_eq_zero, c.ate_bias hg hu]
  rcases correct with h | ⟨h, k⟩
  all_goals simp_all

theorem att_robust {p : ℝ} (hp : 0 < p) (hu : c.g < 1)
    (correct : c.g = c.q ∨ c.m₀ = c.y₀) :
    c.attMean p = c.q * c.contrast / p := by
  rw [← sub_eq_zero, c.att_bias hp hu]
  rw [mul_eq_zero.mpr (correct.imp sub_eq_zero.mpr sub_eq_zero.mpr), zero_div]

end Cell

/-- A finite distribution of outcomes within one treatment arm. -/
structure Arm (ι : Type*) where
  rows : Finset ι
  mass : ι → ℝ
  outcome : ι → ℝ
  nonneg : ∀ i ∈ rows, 0 ≤ mass i
  total : ∑ i ∈ rows, mass i = 1

namespace Arm

variable {ι : Type*} (a : Arm ι)

def avg (f : ℝ → ℝ) : ℝ := ∑ i ∈ a.rows, a.mass i * f (a.outcome i)

theorem avg_ate (d g m₁ m₀ : ℝ) :
    a.avg (fun y => ate y d g m₁ m₀) = ate (a.avg id) d g m₁ m₀ := by
  simp only [avg, ate, id, mul_add, mul_sub, ← mul_div_assoc,
    Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_div, ← Finset.sum_mul, a.total, one_mul]
  simp only [Finset.mul_sum, mul_left_comm]

theorem avg_att (d g m₀ p : ℝ) :
    a.avg (fun y => att y d g m₀ p) = att (a.avg id) d g m₀ p := by
  simp only [avg, att, id, mul_sub, ← mul_div_assoc, Finset.sum_sub_distrib,
    ← Finset.sum_div, ← Finset.sum_mul, a.total, one_mul]
  simp only [Finset.mul_sum, mul_left_comm]

end Arm

/-- Two conditional outcome laws and fixed nuisance predictions within one stratum. -/
structure Stratum (ι : Type*) where
  treated : Arm ι
  control : Arm ι
  q : ℝ
  overlap : 0 < q ∧ q < 1
  g : ℝ
  m₁ : ℝ
  m₀ : ℝ

namespace Stratum

variable {ι : Type*} (s : Stratum ι)

def cell : Cell :=
  ⟨s.q, s.treated.avg id, s.control.avg id, s.g, s.m₁, s.m₀⟩

def expected (score : ℝ → ℝ → ℝ) : ℝ :=
  s.q * s.treated.avg (fun y => score y 1) +
    (1 - s.q) * s.control.avg (fun y => score y 0)

def ateScore (y d : ℝ) := ate y d s.g s.m₁ s.m₀
def attScore (p y d : ℝ) := att y d s.g s.m₀ p

theorem expected_ate : s.expected s.ateScore = s.cell.ateMean := by
  simp only [expected, ateScore, Arm.avg_ate, cell, Cell.ateMean, Cell.mix]

theorem expected_att (p : ℝ) : s.expected (s.attScore p) = s.cell.attMean p := by
  simp only [expected, attScore, Arm.avg_att, cell, Cell.attMean, Cell.mix]

end Stratum

/-- Finite population with positive mass on each listed stratum. -/
structure Population (κ ι : Type*) where
  strata : Finset κ
  weight : κ → ℝ
  data : κ → Stratum ι
  positive : ∀ i ∈ strata, 0 < weight i
  total : ∑ i ∈ strata, weight i = 1

namespace Population

variable {κ ι : Type*} (P : Population κ ι)

def mean (f : Stratum ι → ℝ) : ℝ := ∑ i ∈ P.strata, P.weight i * f (P.data i)

def share : ℝ := P.mean Stratum.q

theorem share_pos : 0 < P.share := by
  apply Finset.sum_pos (fun i hi => mul_pos (P.positive i hi) (P.data i).overlap.1)
  exact Finset.nonempty_of_sum_ne_zero (P.total.trans_ne one_ne_zero)

/-- Correctness may come from different nuisance models in different strata. -/
theorem ate_recovery
    (valid : ∀ i ∈ P.strata, 0 < (P.data i).g ∧ (P.data i).g < 1)
    (correct : ∀ i ∈ P.strata, let s := P.data i
      s.g = s.q ∨ (s.m₁ = s.treated.avg id ∧ s.m₀ = s.control.avg id)) :
    P.mean (fun s => s.expected s.ateScore) = P.mean (fun s => s.cell.contrast) :=
  Finset.sum_congr rfl fun i hi => congrArg (P.weight i * ·)
    ((P.data i).expected_ate.trans ((P.data i).cell.ate_robust
      (valid i hi).1 (valid i hi).2 (correct i hi)))

/-- The target uses treated-stratum weights normalized by the population treated share. -/
theorem att_recovery
    (valid : ∀ i ∈ P.strata, (P.data i).g < 1)
    (correct : ∀ i ∈ P.strata, let s := P.data i
      s.g = s.q ∨ s.m₀ = s.control.avg id) :
    P.mean (fun s => s.expected (s.attScore P.share)) =
      P.mean (fun s => s.q * s.cell.contrast) / P.share := by
  rw [mean, mean, Finset.sum_div]
  exact Finset.sum_congr rfl fun i hi =>
    (congrArg (P.weight i * ·) (((P.data i).expected_att P.share).trans
      ((P.data i).cell.att_robust P.share_pos (valid i hi) (correct i hi)))).trans
        (mul_div_assoc _ _ _).symm

end Population

namespace Sample

variable {ι : Type*} (rows : Finset ι)

def mean (f : ι → ℝ) : ℝ := (∑ i ∈ rows, f i) / rows.card

/-- The ATT influence correction sums to zero for the empirical treated share. -/
theorem att_centered (score d : ι → ℝ) (hd : 0 < ∑ i ∈ rows, d i) :
    ∑ i ∈ rows, (score i - d i / mean rows d * mean rows score) = 0 := by
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div, mean, mean]
  have hn := Finset.card_pos.mpr (Finset.nonempty_of_sum_ne_zero hd.ne')
  field_simp
  simp

theorem ate_centered (score : ι → ℝ) (hn : rows.Nonempty) :
    ∑ i ∈ rows, (score i - mean rows score) = 0 := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mean,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hn).ne'), sub_self]

end Sample
end LeanEconometrics.AIPW
