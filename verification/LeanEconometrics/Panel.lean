module

public import LeanEconometrics.Randomization
public import LeanEconometrics.Contrasts
import Mathlib.Tactic.Ring

/-! Two periods with fixed group composition. Group laws may use different weights. -/

@[expose] public section
noncomputable section
namespace LeanEconometrics.DiD
variable {ι : Type*}

structure Panel (ι : Type*) where
  treated : Law ι
  control : Law ι
  baseline : ι → ℝ
  untreated : ι → ℝ
  exposed : ι → ℝ
  early : ι → ℝ

namespace Panel
variable (p : Panel ι)

/-- Effect after adoption, averaged over the units that adopt. -/
def att := p.treated.expect (fun i => p.exposed i - p.untreated i)

/-- Difference in the two groups' trends under no adoption. -/
def gap := p.treated.expect (fun i => p.untreated i - p.baseline i) -
  p.control.expect (fun i => p.untreated i - p.baseline i)

def anticipation := p.treated.expect (fun i => p.early i - p.baseline i)

def observed := contrast (p.treated.expect p.exposed) (p.treated.expect p.early)
  (p.control.expect p.untreated) (p.control.expect p.baseline)

theorem discrepancy : p.observed - p.att = p.gap - p.anticipation := by
  simp only [observed, contrast, att, gap, anticipation, Law.expect_sub]
  ring

theorem identifies_att (parallel : p.gap = 0) (noEarly : p.anticipation = 0) :
    p.observed = p.att :=
  sub_eq_zero.mp (p.discrepancy.trans (congrArg₂ (· - ·) parallel noEarly |>.trans (sub_zero 0)))

/-- Sensitivity to departures from both identifying restrictions. -/
theorem sensitivity {g a : ℝ} (trend : |p.gap| ≤ g) (early : |p.anticipation| ≤ a) :
    |p.observed - p.att| ≤ g + a :=
  p.discrepancy.symm ▸ (abs_sub _ _).trans (add_le_add trend early)

end Panel

/-- Cell means of the outcome or the fitted contribution of additional covariates.
The regression equations below use means before any display rounding. -/
structure Cells where
  t₁ : ℝ
  t₀ : ℝ
  c₁ : ℝ
  c₀ : ℝ

def Cells.change (x : Cells) : ℝ := contrast x.t₁ x.t₀ x.c₁ x.c₀

def Panel.cells (p : Panel ι) : Cells :=
  ⟨p.treated.expect p.exposed, p.treated.expect p.early,
    p.control.expect p.untreated, p.control.expect p.baseline⟩

theorem adjusted_interaction (y x n : Cells) (a b c τ : ℝ)
    (ht₁ : 0 < n.t₁) (ht₀ : 0 < n.t₀) (hc₁ : 0 < n.c₁) (hc₀ : 0 < n.c₀) :
    let r₁₁ := n.t₁ * ((y.t₁ - x.t₁) - (a + b + c + τ))
    let r₁₀ := n.t₀ * ((y.t₀ - x.t₀) - (a + b))
    let r₀₁ := n.c₁ * ((y.c₁ - x.c₁) - (a + c))
    let r₀₀ := n.c₀ * ((y.c₀ - x.c₀) - a)
    r₁₁ + r₁₀ + r₀₁ + r₀₀ = 0 → r₁₁ + r₁₀ = 0 → r₁₁ + r₀₁ = 0 → r₁₁ = 0 →
      τ = y.change - x.change :=
  fun hi hg ht hx =>
    (interaction a b c τ _ _ _ _ ht₁ ht₀ hc₁ hc₀ hi hg ht hx).trans (by
      simp only [Cells.change, contrast]
      ring)

/-- Parallel trends on the adjusted scale. -/
theorem Panel.adjusted_att (p : Panel ι) (x : Cells) (τ : ℝ)
    (fit : τ = p.cells.change - x.change)
    (parallel : p.gap = x.change) (noEarly : p.anticipation = 0) : τ = p.att := by
  rw [fit, ← parallel, show p.cells.change = p.observed from rfl, sub_eq_iff_eq_add,
    add_comm, ← sub_eq_iff_eq_add, p.discrepancy, noEarly, sub_zero]

end LeanEconometrics.DiD
