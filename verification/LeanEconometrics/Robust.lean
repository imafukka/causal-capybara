module

public import LeanEconometrics.MatrixFit

/-! Algebra of heteroskedasticity-consistent and cluster covariance estimates.
These statements concern matrix shape and sign, without asymptotic coverage claims. -/

@[expose] public section
noncomputable section
namespace LeanEconometrics.Robust
open Matrix

inductive HC where
  | hc0 | hc1 | hc2 | hc3

/-- h is the leverage actually used in the score after clipping. -/
def omega (mode : HC) (r w h n df : ℝ) : ℝ :=
  match mode with
  | .hc0 => (r * w) ^ 2
  | .hc1 => (r * w) ^ 2 * (n / df)
  | .hc2 => (r * w) ^ 2 / (1 - h)
  | .hc3 => (r * w) ^ 2 / (1 - h) ^ 2

theorem omega_nonneg (mode : HC) (r w : ℝ) {h n df : ℝ}
    (hh : h < 1) (hn : 0 ≤ n) (hd : 0 < df) : 0 ≤ omega mode r w h n df :=
  match mode with
  | .hc0 => sq_nonneg _
  | .hc1 => mul_nonneg (sq_nonneg _) (div_nonneg hn hd.le)
  | .hc2 => div_nonneg (sq_nonneg _) (sub_pos.mpr hh).le
  | .hc3 => div_nonneg (sq_nonneg _) (sq_nonneg _)

variable {ι κ γ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (X : Matrix ι κ ℝ) (B : Matrix κ κ ℝ)

/-- Layout of the NumPy sandwich, using the same symmetric bread on both sides. -/
def sandwich (meat : Matrix κ κ ℝ) := B * meat * B

theorem sandwich_psd (hs : Bᵀ = B) {meat : Matrix κ κ ℝ} (hm : meat.PosSemidef) :
    (sandwich B meat).PosSemidef := by
  simpa only [sandwich, conjTranspose_eq_transpose_of_trivial, hs]
    using hm.mul_mul_conjTranspose_same B

def hcCov (weights : ι → ℝ) : Matrix κ κ ℝ :=
  sandwich B ((diagonal weights * X)ᵀ * X)

theorem hc_psd (hs : Bᵀ = B) (weights : ι → ℝ) (hw : ∀ i, 0 ≤ weights i) :
    (hcCov X B weights).PosSemidef := by
  apply sandwich_psd B hs
  simpa only [transpose_mul, diagonal_transpose, conjTranspose_eq_transpose_of_trivial,
    transpose_transpose] using
    (PosSemidef.diagonal (d := weights) hw).mul_mul_conjTranspose_same Xᵀ

theorem hc_all (hs : Bᵀ = B) (mode : HC) (r w h : ι → ℝ) {n df : ℝ}
    (hh : ∀ i, h i < 1) (hn : 0 ≤ n) (hd : 0 < df) :
    (hcCov X B (fun i => omega mode (r i) (w i) (h i) n df)).PosSemidef :=
  hc_psd X B hs _ (fun i => omega_nonneg _ _ _ (hh i) hn hd)

theorem hc_diagonal (hs : Bᵀ = B) (weights : ι → ℝ) (j : κ) :
    hcCov X B weights j j = ∑ i, weights i * (X * B) i j ^ 2 := by
  have he : B * Xᵀ = (X * B)ᵀ := (transpose_mul X B).trans (congrArg (· * Xᵀ) hs) |>.symm
  rw [hcCov, sandwich, transpose_mul, diagonal_transpose, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, he, Matrix.mul_assoc _ X, Matrix.mul_apply]
  simp only [mul_diagonal, transpose_apply, sq, mul_assoc, mul_left_comm]

def clusterCov (groups : Finset γ) (score : γ → κ → ℝ) (correction : ℝ) : Matrix κ κ ℝ :=
  correction • sandwich B (∑ g ∈ groups, vecMulVec (score g) (score g))

theorem cluster_psd (hs : Bᵀ = B) (groups : Finset γ) (score : γ → κ → ℝ)
    {correction : ℝ} (hc : 0 ≤ correction) :
    (clusterCov B groups score correction).PosSemidef := by
  refine PosSemidef.smul (sandwich_psd B hs (posSemidef_sum groups fun g _ => ?_)) hc
  simpa only [star_trivial] using posSemidef_vecMulVec_self_star (score g)

/-- The normal equations force the single cluster's score to vanish. -/
theorem one_cluster (w r : ι → ℝ) (normal : Xᵀ *ᵥ (diagonal w *ᵥ r) = 0)
    (correction : ℝ) :
    clusterCov B {()} (fun _ => Xᵀ *ᵥ (diagonal w *ᵥ r)) correction = 0 := by
  simp [clusterCov, normal, sandwich]

omit [Fintype κ] in
theorem se_square {V : Matrix κ κ ℝ} (hv : V.PosSemidef) (j : κ) :
    (Real.sqrt (max (V j j) 0)) ^ 2 = V j j := by
  rw [max_eq_left hv.diag_nonneg, Real.sq_sqrt hv.diag_nonneg]

end LeanEconometrics.Robust
