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

theorem trial_matches {ι : Type*} [Fintype ι] (a : ι → Bool) (y : ι → ℝ) :
    trialDiff (RCT.arm a true y) (RCT.arm a false y) = RCT.difference a y := rfl

theorem complier_matches {ι : Type*} [Fintype ι] (a : ι → Bool) (d : ι → ℝ) :
    complierShare (RCT.arm a true d) (RCT.arm a false d) = RCT.difference a d := rfl

theorem iv_matches {ι : Type*} [Fintype ι] (z d y : ι → ℝ) (b : ℝ) (h : z ⬝ᵥ d ≠ 0) :
    ivRatio z d y = b ↔ z ⬝ᵥ (y - b • d) = 0 := IV.moment_iff z d y b h

theorem within_matches {ι : Type*} (P : Law ι) (y : ι → ℝ) (i : ι) :
    withinStep (y i) (P.expect y) = FixedEffects.within P y i := rfl

theorem rd_matches : rdContrast = RD.contrast := rfl

theorem synth_matches : synthGap = Synthetic.gap := rfl

theorem hajek_matches {ι : Type*} (s : Finset ι) (mass q target y₁ y₀ : ι → ℝ)
    (w : ι → Weighting.Weights) (h : ∀ i, Weighting.Balances (w i) (q i) (target i)) :
    hajekDiff (Weighting.mean s (fun i => mass i * (q i * (w i).treated)) y₁)
      (Weighting.mean s (fun i => mass i * ((1 - q i) * (w i).control)) y₀) =
    Weighting.mean s (fun i => mass i * target i) (fun i => y₁ i - y₀ i) :=
  Weighting.contrast s mass q target y₁ y₀ w h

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
