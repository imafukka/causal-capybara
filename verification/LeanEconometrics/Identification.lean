module

public import LeanEconometrics.AIPW

/-! Interpretation under consistency, overlap and conditional mean exchangeability.
Each observed arm supplies the factual potential-outcome mean by consistency.
The two missing means are explicit parameters, unconstrained until identification. -/

@[expose] public section
noncomputable section
namespace LeanEconometrics.AIPW

structure MissingMeans where
  controlOnTreated : ℝ
  treatedOnControl : ℝ

namespace Stratum
variable {ι : Type*} (s : Stratum ι) (u : MissingMeans)

def treatedEffect : ℝ := s.treated.avg id - u.controlOnTreated

def populationEffect : ℝ :=
  s.q * s.treatedEffect u + (1 - s.q) * (u.treatedOnControl - s.control.avg id)

theorem identify_ate (h₀ : u.controlOnTreated = s.control.avg id)
    (h₁ : u.treatedOnControl = s.treated.avg id) :
    s.cell.contrast = s.populationEffect u := by
  simp only [cell, Cell.contrast, populationEffect, treatedEffect, h₀, h₁]
  ring

theorem identify_att (h₀ : u.controlOnTreated = s.control.avg id) :
    s.cell.contrast = s.treatedEffect u :=
  congrArg (s.treated.avg id - ·) h₀.symm

end Stratum

namespace Population

variable {κ ι : Type*} (P : Population κ ι) (u : κ → MissingMeans)

/-- Population effect under conditional mean exchangeability of both outcomes. -/
theorem causal_ate
    (valid : ∀ i ∈ P.strata, 0 < (P.data i).g ∧ (P.data i).g < 1)
    (correct : ∀ i ∈ P.strata, let s := P.data i
      s.g = s.q ∨ (s.m₁ = s.treated.avg id ∧ s.m₀ = s.control.avg id))
    (h₀ : ∀ i ∈ P.strata, (u i).controlOnTreated = (P.data i).control.avg id)
    (h₁ : ∀ i ∈ P.strata, (u i).treatedOnControl = (P.data i).treated.avg id) :
    P.mean (fun s => s.expected s.ateScore) =
      ∑ i ∈ P.strata, P.weight i * (P.data i).populationEffect (u i) :=
  (P.ate_recovery valid correct).trans (Finset.sum_congr rfl fun i hi =>
    congrArg (P.weight i * ·) ((P.data i).identify_ate (u i) (h₀ i hi) (h₁ i hi)))

/-- For the treated population only the untreated potential outcome needs exchangeability. -/
theorem causal_att
    (valid : ∀ i ∈ P.strata, (P.data i).g < 1)
    (correct : ∀ i ∈ P.strata, let s := P.data i
      s.g = s.q ∨ s.m₀ = s.control.avg id)
    (h₀ : ∀ i ∈ P.strata, (u i).controlOnTreated = (P.data i).control.avg id) :
    P.mean (fun s => s.expected (s.attScore P.share)) =
      (∑ i ∈ P.strata, P.weight i * ((P.data i).q * (P.data i).treatedEffect (u i))) /
        P.share :=
  (P.att_recovery valid correct).trans (congrArg (· / P.share)
    (Finset.sum_congr rfl fun i hi => congrArg (fun x => P.weight i * ((P.data i).q * x))
      ((P.data i).identify_att (u i) (h₀ i hi))))

end Population
end LeanEconometrics.AIPW
