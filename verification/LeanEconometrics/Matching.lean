module

public import LeanEconometrics.Weighting
public import LeanEconometrics.Identification
public import LeanEconometrics.Randomization
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace LeanEconometrics
namespace Weighting
variable {κ ι : Type*}

open AIPW

/-- Population Hájek contrast with the true propensity in each stratum. -/
def hajek (P : Population κ ι) (w : ℝ → Weights) : ℝ :=
  mean P.strata (fun i => P.weight i * ((P.data i).q * (w (P.data i).q).treated))
      (fun i => (P.data i).treated.avg id) -
  mean P.strata (fun i => P.weight i * ((1 - (P.data i).q) * (w (P.data i).q).control))
      (fun i => (P.data i).control.avg id)

theorem causal_target (P : Population κ ι) (w : ℝ → Weights) (t : ℝ → ℝ)
    (u : κ → MissingMeans) (hb : ∀ q, 0 < q → q < 1 → Balances (w q) q (t q))
    (h₀ : ∀ i ∈ P.strata, (u i).controlOnTreated = (P.data i).control.avg id)
    (h₁ : ∀ i ∈ P.strata, (u i).treatedOnControl = (P.data i).treated.avg id) :
    hajek P w = mean P.strata (fun i => P.weight i * t (P.data i).q)
      (fun i => (P.data i).populationEffect (u i)) :=
  (contrast P.strata P.weight (fun i => (P.data i).q) (fun i => t (P.data i).q)
    (fun i => (P.data i).treated.avg id) (fun i => (P.data i).control.avg id)
    (fun i => w (P.data i).q)
    (fun i => hb _ (P.data i).overlap.1 (P.data i).overlap.2)).trans
      (congrArg (· / ∑ i ∈ P.strata, P.weight i * t (P.data i).q)
        (Finset.sum_congr rfl fun i hi => congrArg (P.weight i * t (P.data i).q * ·)
          ((P.data i).identify_ate (u i) (h₀ i hi) (h₁ i hi))))

/-- Two equally frequent strata, with effects 0 and 10. -/
def exampleTarget (t : ℝ → ℝ) : ℝ :=
  mean Finset.univ (fun i : Bool => t (if i then 3 / 4 else 1 / 4))
    (fun i => if i then 10 else 0)

theorem matching_not_att :
    exampleTarget (fun q => min q (1 - q)) = 5 ∧ exampleTarget id = 15 / 2 := by
  norm_num [exampleTarget, mean, min_def]

section Binary
variable [Fintype ι] (mass y : ι → ℝ)

theorem mean_of_residual (v : ℝ) (hn : 0 < ∑ i, mass i)
    (he : ∑ i, mass i * (y i - v) = 0) : mean Finset.univ mass y = v := by
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sub_eq_zero] at he
  exact (div_eq_iff hn.ne').mpr (he.trans (mul_comm _ _))

open RCT Matrix

def armMass (w : ι → ℝ) (a : ι → Bool) (b : Bool) (i : ι) := flag (a i == b) * w i

theorem weighted_arm (w : ι → ℝ) (a : ι → Bool) (b : Bool) (β : Bool → ℝ)
    (hn : 0 < ∑ i, armMass w a b i)
    (he : ∑ i, flag (a i == b) * (w i * (y - design a *ᵥ β) i) = 0) :
    mean Finset.univ (armMass w a b) y = β false + flag b * β true := by
  refine mean_of_residual _ _ _ hn (Eq.trans (Finset.sum_congr rfl fun i _ => ?_) he)
  simp +contextual [armMass, flag, ite_mul, design, mulVec, dotProduct, add_comm]

/-- Intercept plus binary treatment, without additional covariates. -/
theorem weighted_slope [DecidableEq ι] (w : ι → ℝ) (a : ι → Bool) (β : Bool → ℝ)
    (ht : 0 < ∑ i, armMass w a true i) (hc : 0 < ∑ i, armMass w a false i)
    (he : (design a)ᵀ *ᵥ (diagonal w *ᵥ (y - design a *ᵥ β)) = 0) :
    β true = mean Finset.univ (armMass w a true) y - mean Finset.univ (armMass w a false) y := by
  have ⟨t, c⟩ := arm_totals a _ he
  simp only [mulVec_diagonal] at t c
  rw [weighted_arm y w a true β ht t, weighted_arm y w a false β hc c]
  simp [flag]

end Binary
end Weighting

namespace Matching
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Row weights for the successfully matched focal units. Donors may be reused. -/
structure Plan (ι κ : Type*) [Fintype κ] where
  w : ι → κ → ℝ
  nonneg : ∀ i j, 0 ≤ w i j
  total : ∀ i, ∑ j, w i j = 1

namespace Plan
variable (m : Plan ι κ)

def reuse (j : κ) : ℝ := ∑ i, m.w i j

def prediction (y : κ → ℝ) (i : ι) : ℝ := ∑ j, m.w i j * y j

theorem total_reuse : ∑ j, m.reuse j = (Fintype.card ι : ℝ) := by
  simp only [reuse, Finset.sum_comm (s := Finset.univ) (t := Finset.univ (α := ι)),
    m.total, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

theorem aggregate (y : κ → ℝ) :
    Weighting.mean Finset.univ m.reuse y = RCT.average (m.prediction y) := by
  rw [Weighting.mean, m.total_reuse, RCT.average]
  simp only [reuse, prediction, Finset.sum_mul, Finset.sum_comm (t := Finset.univ (α := ι))]

/-- Unadjusted contrast. Exact matching on a covariate alone need not make
the imputation error zero. -/
theorem error (y₁ y₀ : ι → ℝ) (donor : κ → ℝ) :
    (RCT.average y₁ - Weighting.mean Finset.univ m.reuse donor) -
      RCT.average (fun i => y₁ i - y₀ i) =
    RCT.average (fun i => y₀ i - m.prediction donor i) := by
  simp only [m.aggregate, RCT.average, Finset.sum_sub_distrib, sub_div]
  exact sub_sub_sub_cancel_left _ _ _

end Plan
end Matching
end LeanEconometrics
