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

theorem plr_matches : plrScore = PLR.score ∧ plrInfluence = PLR.influence :=
  ⟨rfl, rfl⟩

theorem plr_centered {ι : Type*} (P : Law ι) (d y : ι → ℝ) (h : 0 < PLR.den P d) :
    P.expect (fun i => plrInfluence (d i) (y i) (PLR.slope P d y) (PLR.den P d)) = 0 :=
  PLR.influence_centered P d y h

theorem shares_match : cohortShare = GroupTime.share ∧ shareCorrection = GroupTime.correction :=
  ⟨rfl, rfl⟩

theorem influence_mass {ι : Type*} (s : Finset ι) (dev mass : ι → ℝ)
    (h : 0 < ∑ i ∈ s, mass i) :
    ∑ i ∈ s, shareCorrection (dev i) (∑ j ∈ s, dev j) (mass i) (∑ j ∈ s, mass j) = 0 :=
  GroupTime.correction_zero s dev mass h

theorem rmst_bounds {ι κ : Type*} (counts : ι → Survival.Counts)
    (intervals : Finset κ) (width : κ → ℝ) (past : κ → Finset ι) (horizon : ℝ)
    (hw : ∀ i ∈ intervals, 0 ≤ width i) (hs : ∑ i ∈ intervals, width i = horizon) :
    let area := ∑ i ∈ intervals, rmstTerm (width i) (Survival.probability counts (past i))
    0 ≤ area ∧ area ≤ horizon :=
  Survival.rmst_bounds counts intervals width past horizon hw hs

theorem fisher_matches : fisherP = Fisher.plusOne := rfl

theorem fisher_rank {ι : Type*} [DecidableEq ι] (s : Finset ι) (T : ι → ℝ)
    (i : ι) (hi : i ∉ s) :
    fisherP (Fisher.extreme s T i).card s.card = Fisher.p (insert i s) T i :=
  (Fisher.rank_identity s T i hi).symm

theorem stable_matches (f : ℝ) (hf : 0 ≤ f) : stableRV f = Sensitivity.raw f :=
  (Sensitivity.rationalize f hf).symm

theorem split_matches : splitLabel = PLR.influence := rfl

theorem ch_matches : chBias = Sensitivity.bias ∧ chPartial = Sensitivity.partialR2 := ⟨rfl, rfl⟩

theorem risk_matches (r x : ℝ) (hr : 1 ≤ r) (hx : 1 ≤ x) :
    r ≤ Sensitivity.joint x ↔ riskThreshold r ≤ x :=
  Sensitivity.eValue_threshold r x hr hx

theorem ranks_match : rankUpper = Sensitivity.upper ∧ rankLower = Sensitivity.lower :=
  ⟨rfl, rfl⟩

theorem targeting_matches :
    tmleATEH = TMLE.ateH ∧ tmleATTH = TMLE.attH ∧ tmleScore = TMLE.score ∧
    tmleInfo = TMLE.info := ⟨rfl, rfl, rfl, rfl⟩

theorem targeted_ate (d g y q₁ q₀ : ℝ) (hd : d = 0 ∨ d = 1) :
    (q₁ - q₀) + tmleScore (tmleATEH d g) y (d*q₁ + (1-d)*q₀) = ate y d g q₁ q₀ :=
  TMLE.ate_score d g y q₁ q₀ hd

theorem targeted_att (d g p y q₁ q₀ : ℝ) (hd : d = 0 ∨ d = 1) :
    tmleScore (tmleATTH d g p) y (d*q₁ + (1-d)*q₀) + d / p * (q₁-q₀) = att y d g q₀ p :=
  TMLE.att_score d g p y q₁ q₀ hd

theorem leaf_optimum {ι : Type*} (s : Finset ι) (d y : ι → ℝ)
    (hd : 0 < Forest.energy s d) (b : ℝ)
    (hb : b ≠ forestLeaf (Forest.numerator s d y) (Forest.energy s d)) :
    Forest.loss s d y (forestLeaf (Forest.numerator s d y) (Forest.energy s d)) <
      Forest.loss s d y b :=
  Forest.unique s d y hd b hb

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
