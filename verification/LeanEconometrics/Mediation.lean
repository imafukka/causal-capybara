module

public import LeanEconometrics.Contrasts
public import LeanEconometrics.Controls
import Mathlib.Tactic.Ring

/-! Binary mediator within a covariate stratum. Only the mediator is
binary. Outcome responses may vary arbitrarily across units. -/
@[expose] public section
noncomputable section
namespace LeanEconometrics.Mediation

variable {ι : Type*} (P : Law ι) (m : ι → Bool) (y₁ y₀ : ι → ℝ)

def mix (p v₁ v₀ : ℝ) := p * v₁ + (1 - p) * v₀
def natural := P.expect (fun i => if m i then y₁ i else y₀ i)
def randomized := mix (P.expect (fun i => RCT.flag (m i))) (P.expect y₁) (P.expect y₀)

def covariance (x z : ι → ℝ) := P.expect (fun i => x i * z i) - P.expect x * P.expect z

theorem discrepancy :
    natural P m y₁ y₀ - randomized P m y₁ y₀ =
      covariance P (fun i => RCT.flag (m i)) (fun i => y₁ i - y₀ i) := by
  have he : natural P m y₁ y₀ =
      P.expect (fun i => RCT.flag (m i) * (y₁ i - y₀ i)) + P.expect y₀ := by
    simp only [natural, Law.expect, ← Finset.sum_add_distrib, ← mul_add]
    exact Finset.sum_congr rfl fun i _ => by simp [RCT.flag, ite_mul, ite_add]
  rw [he, randomized, mix, covariance, P.expect_sub]
  ring

theorem identifies (p v₁ v₀ : ℝ)
    (hp : p = P.expect (fun i => RCT.flag (m i)))
    (h₁ : v₁ = P.expect y₁) (h₀ : v₀ = P.expect y₀)
    (hc : covariance P (fun i => RCT.flag (m i)) (fun i => y₁ i - y₀ i) = 0) :
    mix p v₁ v₀ = natural P m y₁ y₀ := by
  rw [hp, h₁, h₀, sub_eq_zero.mp ((discrepancy P m y₁ y₀).trans hc), randomized]

/-- Linear response with treatment-mediator interaction. -/
def response (a m α β γ δ : ℝ) := α + β*a + γ*m + δ*a*m

theorem affine_mean (a α β γ δ : ℝ) (M : ι → ℝ) :
    P.expect (fun i => response a (M i) α β γ δ) = response a (P.expect M) α β γ δ := by
  simp only [response, Law.expect, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    P.total, one_mul, Finset.mul_sum, mul_left_comm γ, mul_left_comm (δ * a)]

theorem controlled (m α β γ δ : ℝ) :
    response 1 m α β γ δ - response 0 m α β γ δ = β + δ*m := by
  simp only [response]
  ring

theorem linear_paths (m₁ m₀ α β γ δ : ℝ) :
    let r := fun a m => response a m α β γ δ
    decompose (r 1 m₁) (r 1 m₀) (r 0 m₁) (r 0 m₀) =
      ⟨β + γ*(m₁ - m₀) + δ*m₁, β + δ*m₀, (γ+δ)*(m₁-m₀), β + δ*m₁, γ*(m₁-m₀)⟩ := by
  simp only [decompose, response, Effects.mk.injEq]
  exact ⟨by ring, by ring, by ring, by ring, by ring⟩

end LeanEconometrics.Mediation
