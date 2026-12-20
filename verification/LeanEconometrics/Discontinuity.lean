module

public import LeanEconometrics.Contrasts
public import LeanEconometrics.MatrixFit
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section
noncomputable section
namespace LeanEconometrics.RD
open Filter Topology Matrix

/-- Sharp RD with assignment at and above c. Continuity of the potential
conditional means identifies the boundary jump. -/
def observed (c : ℝ) (m₁ m₀ : ℝ → ℝ) (x : ℝ) : ℝ := if c ≤ x then m₁ x else m₀ x

theorem sharp (c : ℝ) (m₁ m₀ : ℝ → ℝ) (r l : ℝ)
    (h₁ : ContinuousAt m₁ c) (h₀ : ContinuousAt m₀ c)
    (hr : Tendsto (observed c m₁ m₀) (𝓝[>] c) (𝓝 r))
    (hl : Tendsto (observed c m₁ m₀) (𝓝[<] c) (𝓝 l)) :
    r - l = m₁ c - m₀ c :=
  congrArg₂ (· - ·)
    (tendsto_nhds_unique hr (h₁.continuousWithinAt.tendsto.congr'
      (eventually_mem_nhdsWithin.mono fun _ hx => (ite_eq_left (le_of_lt hx)).symm)))
    (tendsto_nhds_unique hl (h₀.continuousWithinAt.tendsto.congr'
      (eventually_mem_nhdsWithin.mono fun _ hx => (ite_eq_right (not_le_of_gt hx)).symm)))

def contrast (right left scale : ℝ) : ℝ := (right - left) / scale

/-- The window design may include covariates. Column indices select
the right and left polynomial coefficients at the same order. -/
theorem local_fit {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (X : Matrix ι κ ℝ) (w : ι → ℝ) (β : κ → ℝ) (r l : κ) (scale : ℝ)
    (hx : IsUnit (((OLS.scale w * X)ᵀ * (OLS.scale w * X))).det) :
    let b := OLS.wls X (((OLS.scale w * X)ᵀ * (OLS.scale w * X))⁻¹) w (X *ᵥ β)
    contrast (b r) (b l) scale = contrast (β r) (β l) scale := by
  simp only [OLS.wls, OLS.solve, mulVec_mulVec, Matrix.nonsing_inv_mul _ hx, one_mulVec]

end LeanEconometrics.RD
