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

open Matrix

theorem weighted_fit_minimizes (X : Matrix ι κ ℝ) (B : Matrix κ κ ℝ) (P : Matrix κ ι ℝ)
    (w y : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hb : OLS.InnerInverse (OLS.scale w * X) B)
    (hp : P = B * (OLS.scale w * X)ᵀ) (b : κ → ℝ) :
    (OLS.sample X w y hw).loss (weightedFit P w y) ≤ (OLS.sample X w y hw).loss b := by
  rw [weightedFit, hp, ← mulVec_mulVec]
  exact OLS.wls_minimizes X B w y hw hb b

omit [DecidableEq ι] in
/-- The coefficient map and covariance bread in the normalized full-rank branch.
X denotes the already weighted design, D the inverse column scale. -/
theorem normalized_fit (X : Matrix ι κ ℝ) (D E B : Matrix κ κ ℝ) (P : Matrix κ ι ℝ)
    (hd : D * E = 1) (hx : IsUnit (Xᵀ * X).det) (hb : OLS.InnerInverse (X * D) B)
    (hp : P = D * (B * (X * D)ᵀ)) :
    P = OLS.coefficients X ∧ P * Pᵀ = (Xᵀ * X)⁻¹ := by
  rw [hp, OLS.rescale X B D E hd hx hb, OLS.cross X _ (OLS.left_inverse X hx)]
  exact ⟨rfl, rfl⟩

end Capybara
