module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Algebra.Order.Star.Real

/-! Conditional moments at a fixed design. Finite support permits arbitrary dependence
between the coordinates of the outcome vector. -/

@[expose] public section
noncomputable section
namespace LeanEconometrics
open Matrix

structure Law (Ω : Type*) where
  states : Finset Ω
  mass : Ω → ℝ
  nonneg : ∀ s ∈ states, 0 ≤ mass s
  total : ∑ s ∈ states, mass s = 1

variable {Ω ι κ : Type*}

namespace Law

variable (P : Law Ω) (Y : Ω → ι → ℝ)

def mean : ι → ℝ := ∑ s ∈ P.states, P.mass s • Y s

def cov : Matrix ι ι ℝ :=
  ∑ s ∈ P.states, P.mass s • vecMulVec (Y s - P.mean Y) (Y s - P.mean Y)

theorem mean_linear [Fintype ι] (A : Matrix κ ι ℝ) :
    P.mean (fun s => A *ᵥ Y s) = A *ᵥ P.mean Y := by
  simp only [mean, mulVec_sum, mulVec_smul]

theorem cov_linear [Fintype ι] (A : Matrix κ ι ℝ) :
    P.cov (fun s => A *ᵥ Y s) = A * P.cov Y * Aᵀ := by
  simp only [cov, mean_linear, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    mul_vecMulVec, vecMulVec_mul, vecMul_transpose, mulVec_sub]

theorem mean_shift (v : ι → ℝ) :
    P.mean (fun s => v + Y s) = v + P.mean Y := by
  simp only [mean, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, P.total, one_smul]

theorem cov_shift (v : ι → ℝ) :
    P.cov (fun s => v + Y s) = P.cov Y := by
  simp only [cov, mean_shift, add_sub_add_left_eq_sub]

theorem cov_psd : (P.cov Y).PosSemidef := by
  refine posSemidef_sum P.states (fun s hs => PosSemidef.smul ?_ (P.nonneg s hs))
  simpa only [star_trivial] using posSemidef_vecMulVec_self_star (Y s - P.mean Y)

def variance (i : ι) : ℝ := ∑ s ∈ P.states, P.mass s * (Y s i - P.mean Y i) ^ 2

theorem cov_diag (i : ι) : P.cov Y i i = P.variance Y i := by
  simp only [cov, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply,
    Pi.sub_apply, variance, sq]

theorem variance_nonneg (i : ι) : 0 ≤ P.variance Y i :=
  (P.cov_diag Y i) ▸ (P.cov_psd Y).diag_nonneg (i := i)

end Law

namespace OLS

variable [Fintype ι] [Fintype κ] [DecidableEq κ] (X : Matrix ι κ ℝ)

/-- The coefficient map for a design with invertible Gram matrix. -/
def coefficients : Matrix κ ι ℝ := (Xᵀ * X)⁻¹ * Xᵀ

theorem left_inverse (hx : IsUnit (Xᵀ * X).det) : coefficients X * X = 1 :=
  (Matrix.mul_assoc _ _ _).trans ((Xᵀ * X).nonsing_inv_mul hx)

theorem gram_inverse_symm : ((Xᵀ * X)⁻¹)ᵀ = (Xᵀ * X)⁻¹ := by
  rw [transpose_nonsing_inv, transpose_mul, transpose_transpose]

theorem cross (A : Matrix κ ι ℝ) (ha : A * X = 1) :
    A * (coefficients X)ᵀ = (Xᵀ * X)⁻¹ := by
  rw [coefficients, transpose_mul, transpose_transpose, gram_inverse_symm,
    ← Matrix.mul_assoc, ha, Matrix.one_mul]

theorem cross_transpose (A : Matrix κ ι ℝ) (ha : A * X = 1) :
    coefficients X * Aᵀ = (Xᵀ * X)⁻¹ := by
  rw [← gram_inverse_symm, ← cross X A ha, transpose_mul, transpose_transpose]

variable (P : Law Ω) (ε : Ω → ι → ℝ)

/-- The design is fixed within this law, so the zero-mean hypothesis is conditional on X. -/
def estimate (A : Matrix κ ι ℝ) (β : κ → ℝ) (s : Ω) : κ → ℝ :=
  A *ᵥ (X *ᵥ β + ε s)

omit [DecidableEq κ] in
theorem expected_estimate (hε : P.mean ε = 0) (A : Matrix κ ι ℝ) (β : κ → ℝ) :
    P.mean (estimate X ε A β) = (A * X) *ᵥ β := by
  unfold estimate
  rw [P.mean_linear, P.mean_shift, hε, add_zero, mulVec_mulVec]

theorem unbiased (hx : IsUnit (Xᵀ * X).det) (hε : P.mean ε = 0) (β : κ → ℝ) :
    P.mean (estimate X ε (coefficients X) β) = β := by
  rw [expected_estimate X P ε hε, left_inverse X hx, one_mulVec]

theorem left_of_unbiased (hε : P.mean ε = 0) (A : Matrix κ ι ℝ)
    (ha : ∀ β, P.mean (estimate X ε A β) = β) : A * X = 1 :=
  Matrix.mulVec_injective (funext fun β =>
    ((expected_estimate X P ε hε A β).symm.trans (ha β)).trans (one_mulVec β).symm)

omit [DecidableEq κ] in
theorem covariance [DecidableEq ι] (v : ℝ) (hv : P.cov ε = v • (1 : Matrix ι ι ℝ))
    (A : Matrix κ ι ℝ) (β : κ → ℝ) :
    P.cov (estimate X ε A β) = v • (A * Aᵀ) := by
  unfold estimate
  rw [P.cov_linear, P.cov_shift, hv, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]

variable [DecidableEq ι] {v : ℝ}

theorem classical_covariance (hx : IsUnit (Xᵀ * X).det)
    (hv : P.cov ε = v • (1 : Matrix ι ι ℝ)) (β : κ → ℝ) :
    P.cov (estimate X ε (coefficients X) β) = v • (Xᵀ * X)⁻¹ := by
  rw [covariance X P ε v hv, cross X _ (left_inverse X hx)]

theorem covariance_gap (hx : IsUnit (Xᵀ * X).det) (hε : P.mean ε = 0)
    (hv : P.cov ε = v • (1 : Matrix ι ι ℝ))
    (A : Matrix κ ι ℝ) (ha : ∀ b, P.mean (estimate X ε A b) = b) (β : κ → ℝ) :
    P.cov (estimate X ε A β) - P.cov (estimate X ε (coefficients X) β) =
      v • ((A - coefficients X) * (A - coefficients X)ᵀ) := by
  have h := left_of_unbiased X P ε hε A ha
  rw [classical_covariance X P ε hx hv, covariance X P ε v hv, ← smul_sub,
    transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, cross X _ h,
    cross_transpose X _ h, cross X _ (left_inverse X hx), sub_self, sub_zero]

/-- Gauss–Markov for every fixed design with invertible Gram matrix and a finite
conditional law. The comparator must be unbiased for every coefficient vector. -/
theorem gauss_markov (hx : IsUnit (Xᵀ * X).det) (hε : P.mean ε = 0)
    (hv : P.cov ε = v • (1 : Matrix ι ι ℝ)) (hpos : 0 ≤ v)
    (A : Matrix κ ι ℝ) (ha : ∀ b, P.mean (estimate X ε A b) = b) (β : κ → ℝ) :
    (P.cov (estimate X ε A β) - P.cov (estimate X ε (coefficients X) β)).PosSemidef := by
  rw [covariance_gap X P ε hx hε hv A ha β, ← conjTranspose_eq_transpose_of_trivial]
  exact (posSemidef_self_mul_conjTranspose _).smul hpos

end OLS
end LeanEconometrics
