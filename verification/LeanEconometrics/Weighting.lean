module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field

/-! Propensity weighting identities for the two arms within a covariate stratum. -/

@[expose] public section
noncomputable section
namespace LeanEconometrics.Weighting

structure Weights where
  treated : ℝ
  control : ℝ

def ate (e : ℝ) : Weights := ⟨1 / e, 1 / (1 - e)⟩
def att (e : ℝ) : Weights := ⟨1, e / (1 - e)⟩
def atc (e : ℝ) : Weights := ⟨(1 - e) / e, 1⟩
def overlap (e : ℝ) : Weights := ⟨1 - e, e⟩
def matching (e : ℝ) : Weights := ⟨min e (1 - e) / e, min e (1 - e) / (1 - e)⟩
def stabilized (e p : ℝ) : Weights := ⟨p / e, (1 - p) / (1 - e)⟩

/-- If e is the true propensity, both arms contribute the same target mass. -/
def Balances (w : Weights) (e target : ℝ) : Prop :=
  e * w.treated = target ∧ (1 - e) * w.control = target

variable {e : ℝ}

theorem targets (hl : 0 < e) (hu : e < 1) :
    Balances (ate e) e 1 ∧ Balances (att e) e e ∧ Balances (atc e) e (1 - e) ∧
    Balances (overlap e) e (e * (1 - e)) ∧ Balances (matching e) e (min e (1 - e)) := by
  simp only [Balances, ate, att, atc, overlap, matching, mul_div_cancel₀ _ hl.ne',
    mul_div_cancel₀ _ (sub_pos.mpr hu).ne', mul_one, mul_comm (1 - e) e, and_self]

theorem stabilized_masses (hl : 0 < e) (hu : e < 1) (p : ℝ) :
    e * (stabilized e p).treated = p ∧ (1 - e) * (stabilized e p).control = 1 - p :=
  ⟨mul_div_cancel₀ _ hl.ne', mul_div_cancel₀ _ (sub_pos.mpr hu).ne'⟩

variable {ι : Type*} (s : Finset ι)

def mean (mass y : ι → ℝ) : ℝ := (∑ i ∈ s, mass i * y i) / ∑ i ∈ s, mass i

theorem scale (mass y : ι → ℝ) {k : ℝ} (hk : k ≠ 0) :
    mean s (fun i => k * mass i) y = mean s mass y := by
  simp only [mean, mul_assoc, ← Finset.mul_sum, mul_div_mul_left _ _ hk]

/-- Standardization over finitely many strata. For a statistical interpretation the
target must have positive total mass. The algebraic identity also holds at zero. -/
theorem contrast (mass q target y₁ y₀ : ι → ℝ) (w : ι → Weights)
    (h : ∀ i, Balances (w i) (q i) (target i)) :
    mean s (fun i => mass i * (q i * (w i).treated)) y₁ -
      mean s (fun i => mass i * ((1 - q i) * (w i).control)) y₀ =
    mean s (fun i => mass i * target i) (fun i => y₁ i - y₀ i) := by
  simp only [mean, (h _).1, (h _).2, mul_sub, Finset.sum_sub_distrib, sub_div]

end LeanEconometrics.Weighting
