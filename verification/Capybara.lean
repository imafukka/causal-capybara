module

public import LeanEconometrics
public import Capybara.Extracted
public import Capybara.Registry
public import Capybara.Results

public section
namespace Capybara
open LeanEconometrics.AIPW

/-- All three implementations use the same score at the same effective inputs. -/
theorem ate_matches : obsATE = ate ∧ mlATE = ate ∧ rATE = ate :=
  ⟨rfl, rfl, rfl⟩

theorem att_matches : obsATT = att ∧ mlATT = att ∧ rATT = att :=
  ⟨rfl, rfl, rfl⟩

theorem ate_influence_matches :
    obsATEInfluence = (fun z θ => z - θ) ∧ mlATEInfluence = obsATEInfluence ∧
      rATEInfluence = obsATEInfluence :=
  ⟨rfl, rfl, rfl⟩

theorem att_influence_matches :
    obsATTInfluence = (fun z d p θ => z - d / p * θ) ∧ mlATTInfluence = obsATTInfluence ∧
      rATTInfluence = obsATTInfluence :=
  ⟨rfl, rfl, rfl⟩

open LeanEconometrics

theorem wald_matches : cace = Wald.ratio ∧ fuzzy = Wald.ratio ∧ caceVar = Wald.variance :=
  ⟨rfl, rfl, rfl⟩

theorem fuzzy_variance_matches (vy vd cov effect d : ℝ) :
    fuzzyVar vy vd cov effect d = Wald.variance vy vd cov effect d := by
  simp only [fuzzyVar, Wald.variance, sq]

theorem mediation_matches : mediation = Mediation.decompose := rfl
theorem did_matches : didCaption = DiD.contrast := rfl
theorem km_matches : kmFactor = Survival.factor := rfl

theorem weights_match :
    weightATE = Weighting.ate ∧ weightATT = Weighting.att ∧ weightATC = Weighting.atc ∧
    weightATO = Weighting.overlap ∧ weightMatching = Weighting.matching ∧
    weightStable = Weighting.stabilized :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem hc_weights_match : hcWeight = Robust.omega := rfl

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem weighted_fit_minimizes (X : Matrix ι κ ℝ) (B : Matrix κ κ ℝ) (w y : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hb : OLS.InnerInverse (OLS.scale w * X) B) (b : κ → ℝ) :
    (OLS.sample X w y hw).loss (weightedFit X B w y) ≤ (OLS.sample X w y hw).loss b :=
  OLS.wls_minimizes X B w y hw hb b

end Capybara
