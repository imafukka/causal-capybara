module

public import LeanEconometrics.Panel
public import LeanEconometrics.Controls
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Residual weights in a treatment regression with fixed effects.
Rows may be in any order. D is the treatment column and Z spans the controls. -/

@[expose] public section
noncomputable section
namespace LeanEconometrics.TWFE
open Matrix
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  (Z : Matrix ι κ ℝ) (D : ι → ℝ)

def residual := OLS.residualizer Z *ᵥ D

def weight (i : ι) : ℝ := residual Z D i * D i / (residual Z D ⬝ᵥ D)

theorem orthogonal (hz : IsUnit (Zᵀ * Z).det) (a : κ → ℝ) :
    residual Z D ⬝ᵥ (Z *ᵥ a) = 0 := by
  rw [residual, dotProduct_mulVec, vecMul_mulVec, ← mulVec_transpose,
    OLS.residualizer_symm, OLS.annihilates Z hz, transpose_zero, zero_mulVec, zero_dotProduct]

/-- Only the inner product of the untreated potential outcome with the
residualized treatment has to vanish. -/
theorem decomposition (hz : IsUnit (Zᵀ * Z).det) (hd : 0 < residual Z D ⬝ᵥ D)
    (u τ : ι → ℝ) (b : ℝ) (c : κ → ℝ)
    (hu : residual Z D ⬝ᵥ u = 0)
    (normal : residual Z D ⬝ᵥ
      (u + (fun i => D i * τ i) - b • D - Z *ᵥ c) = 0) :
    b = ∑ i, weight Z D i * τ i := by
  rw [dotProduct_sub, orthogonal Z D hz, sub_zero, dotProduct_sub, dotProduct_add,
    hu, zero_add, dotProduct_smul, smul_eq_mul, sub_eq_zero] at normal
  simp only [weight, div_mul_eq_mul_div, ← Finset.sum_div, mul_assoc]
  exact (eq_div_iff hd.ne').mpr normal.symm

theorem residual_normal (e : ι → ℝ) (hd : D ⬝ᵥ e = 0) (hz : Zᵀ *ᵥ e = 0) :
    residual Z D ⬝ᵥ e = 0 := by
  rw [residual, OLS.residualizer, sub_mulVec, one_mulVec, sub_dotProduct, hd,
    ← mulVec_mulVec, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose,
    hz, zero_dotProduct, sub_zero]

theorem sum_weights (hd : 0 < residual Z D ⬝ᵥ D) : ∑ i, weight Z D i = 1 := by
  simpa only [weight, ← Finset.sum_div, dotProduct] using div_self hd.ne'

theorem negative_iff (hd : 0 < residual Z D ⬝ᵥ D) (i : ι) (hi : D i = 1) :
    weight Z D i < 0 ↔ 1 < (Z *ᵥ (OLS.coefficients Z *ᵥ D)) i := by
  rw [weight, div_lt_iff₀ hd, zero_mul, hi, mul_one, residual,
    OLS.residualizer, sub_mulVec, one_mulVec, ← mulVec_mulVec, Pi.sub_apply, hi, sub_neg]

/- Three cohorts of relative sizes 3, 3 and 1. The first switches in
period 1, the second in period 2, the last never switches. -/
namespace Example

def n (g : Fin 3) : ℝ := if g = 2 then 1 else 3
def d (g t : Fin 3) : ℝ := if g < t then 1 else 0
def y (g t : Fin 3) : ℝ := if g = 0 ∧ t = 2 then 11 else d g t
def r (g t : Fin 3) : ℝ := d g t - (∑ j, d g j) / 3 -
  (∑ i, n i * d i t) / 7 + 3 / 7

def moment (v : Fin 3 → Fin 3 → ℝ) : ℝ := ∑ g, ∑ t, n g * r g t * v g t

theorem sign_reversal :
    moment d = 10 / 7 ∧ n 0 * r 0 2 / moment d = -(1 / 5) ∧
    moment y / moment d = -1 ∧
    (3 * y 0 1 + 3 * y 0 2 + 3 * y 1 2) / 9 = 13 / 3 := by
  simp only [moment, r, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
  norm_num [n, d, y]

theorem fixed_effects_cancel (a c : Fin 3 → ℝ) :
    moment (fun g t => a g + c t) = 0 := by
  simp only [moment, r, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
  norm_num [n, d]
  ring

end Example
end LeanEconometrics.TWFE

namespace LeanEconometrics.GroupTime
variable {ι : Type*} (P : Law ι)

def share (mass total : ℝ) := mass / total

theorem normalized (mass : ι → ℝ) (s : Finset ι) (h : 0 < ∑ i ∈ s, mass i) :
    ∑ i ∈ s, share (mass i) (∑ j ∈ s, mass j) = 1 := by
  simp only [share, ← Finset.sum_div, div_self h.ne']

theorem identifies {κ : Type*} (p : ι → DiD.Panel κ)
    (parallel : ∀ i ∈ P.states, (p i).gap = 0)
    (early : ∀ i ∈ P.states, (p i).anticipation = 0) :
    P.expect (fun i => (p i).observed) = P.expect (fun i => (p i).att) :=
  Finset.sum_congr rfl fun i hi => congrArg (P.mass i * ·)
    ((p i).identifies_att (parallel i hi) (early i hi))

/-- The extra contribution from estimating cohort shares. -/
def correction (dev totalDev mass total : ℝ) :=
  dev / total - totalDev * (mass / (total * total))

theorem correction_zero (s : Finset ι) (dev mass : ι → ℝ)
    (h : 0 < ∑ i ∈ s, mass i) :
    ∑ i ∈ s, correction (dev i) (∑ j ∈ s, dev j) (mass i) (∑ j ∈ s, mass j) = 0 := by
  simp only [correction, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div]
  rw [← mul_div_assoc, mul_div_mul_right _ _ h.ne', sub_self]

end LeanEconometrics.GroupTime
