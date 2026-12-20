module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace LeanEconometrics

namespace Wald

def ratio (reduced first : ℝ) : ℝ := reduced / first

/-- Delta-method expression for a ratio with correlated numerator and denominator. -/
def variance (vy vd cov effect first : ℝ) : ℝ :=
  (vy - 2 * effect * cov + effect ^ 2 * vd) / first ^ 2

/-- A positive first-stage variance and a positive semidefinite covariance matrix
ensure a nonnegative variance estimate. -/
theorem variance_nonneg {vy vd cov : ℝ} (hd : 0 < vd) (hcov : cov ^ 2 ≤ vy * vd)
    (effect first : ℝ) : 0 ≤ variance vy vd cov effect first := by
  apply div_nonneg _ (sq_nonneg first)
  apply (mul_nonneg_iff_of_pos_right hd).mp
  nlinarith [sq_nonneg (cov - effect * vd)]

/-- Under monotonicity and exclusion the always-taker and never-taker contributions
are unchanged across offer arms. The first stage is the complier share. -/
theorem complier_effect (always never comp yAlways yNever y₁ y₀ : ℝ) (hc : 0 < comp) :
    ratio ((always * yAlways + comp * y₁ + never * yNever) -
           (always * yAlways + comp * y₀ + never * yNever))
          ((always + comp) - always) = y₁ - y₀ := by
  rw [ratio, add_sub_cancel_left, div_eq_iff hc.ne']
  ring

/-- Exact error from a nonzero direct jump in a local Wald design. -/
theorem jump_bias (first effect direct : ℝ) (hf : first ≠ 0) :
    ratio (first * effect + direct) first - effect = direct / first := by
  rw [ratio, add_div, mul_div_cancel_left₀ _ hf, add_sub_cancel_left]

end Wald

namespace Mediation

/-- Subscripts give the outcome intervention, then the mediator intervention. -/
structure Effects where
  total : ℝ
  pureDirect : ℝ
  totalIndirect : ℝ
  totalDirect : ℝ
  pureIndirect : ℝ

def decompose (y₁₁ y₁₀ y₀₁ y₀₀ : ℝ) : Effects :=
  ⟨y₁₁ - y₀₀, y₁₀ - y₀₀, y₁₁ - y₁₀, y₁₁ - y₀₁, y₀₁ - y₀₀⟩

theorem paths (y₁₁ y₁₀ y₀₁ y₀₀ : ℝ) :
    let e := decompose y₁₁ y₁₀ y₀₁ y₀₀
    e.pureDirect + e.totalIndirect = e.total ∧ e.totalDirect + e.pureIndirect = e.total :=
  ⟨sub_add_sub_cancel' _ _ _, sub_add_sub_cancel _ _ _⟩

end Mediation

namespace DiD

def contrast (t₁ t₀ c₁ c₀ : ℝ) : ℝ := (t₁ - t₀) - (c₁ - c₀)

/-- Without anticipation, an untreated counterfactual trend equal to the control
trend identifies the post-treatment effect on the treated. -/
theorem parallel_trends (t₁ t₀ c₁ c₀ untreated : ℝ) (h : untreated - t₀ = c₁ - c₀) :
    contrast t₁ t₀ c₁ c₀ = t₁ - untreated := by
  rw [contrast, ← h, sub_sub_sub_cancel_right]

/-- The four normal equations for intercept, group, period and interaction
force the residual total in each cell to vanish. -/
theorem residual_totals {a b c d : ℝ} (hi : a + b + c + d = 0)
    (hg : a + b = 0) (ht : a + c = 0) (hx : a = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  simp_all

/-- Saturated two-by-two regression without additional regressors.
Each n is a positive cell size and each outcome argument is a cell mean. -/
theorem interaction (a b c τ t₁ t₀ c₁ c₀ : ℝ)
    {n₁₁ n₁₀ n₀₁ n₀₀ : ℝ} (h₁₁ : 0 < n₁₁) (h₁₀ : 0 < n₁₀)
    (h₀₁ : 0 < n₀₁) (h₀₀ : 0 < n₀₀) :
    let r₁₁ := n₁₁ * (t₁ - (a + b + c + τ))
    let r₁₀ := n₁₀ * (t₀ - (a + b))
    let r₀₁ := n₀₁ * (c₁ - (a + c))
    let r₀₀ := n₀₀ * (c₀ - a)
    r₁₁ + r₁₀ + r₀₁ + r₀₀ = 0 → r₁₁ + r₁₀ = 0 → r₁₁ + r₀₁ = 0 → r₁₁ = 0 →
      τ = contrast t₁ t₀ c₁ c₀ := by
  intro r₁₁ r₁₀ r₀₁ r₀₀ hi hg ht hx
  obtain ⟨e, f, g, h⟩ := residual_totals hi hg ht hx
  simp only [r₁₁, r₁₀, r₀₁, r₀₀, mul_eq_zero, h₁₁.ne', h₁₀.ne', h₀₁.ne', h₀₀.ne',
    false_or, sub_eq_zero] at e f g h
  rw [contrast, e, f, g, h]
  ring

end DiD
end LeanEconometrics
