module

public import LeanEconometrics.PartialLinear
import Mathlib.Tactic.Ring

/-! Forest leaf estimates and row isolation for fixed residual inputs. -/
@[expose] public section
noncomputable section
namespace LeanEconometrics.Forest
variable {ι : Type*} (s : Finset ι) (d y : ι → ℝ)

def numerator := ∑ i ∈ s, y i * d i
def energy := ∑ i ∈ s, d i ^ 2
def ratio (num den : ℝ) := num / den
def leaf := ratio (numerator s d y) (energy s d)
def loss (b : ℝ) := ∑ i ∈ s, (y i - b * d i) ^ 2

theorem normal (hd : 0 < energy s d) :
    ∑ i ∈ s, PLR.score (d i) (y i) (leaf s d y) = 0 := by
  simp only [PLR.score, mul_sub, Finset.sum_sub_distrib, mul_left_comm _ (leaf s d y),
    ← sq, ← Finset.mul_sum, sub_eq_zero]
  exact (Finset.sum_congr rfl fun i _ => mul_comm (d i) (y i)).trans
    (div_mul_cancel₀ (numerator s d y) hd.ne').symm

theorem gap (hd : 0 < energy s d) (b : ℝ) :
    loss s d y b - loss s d y (leaf s d y) = (b - leaf s d y)^2 * energy s d := by
  let a := leaf s d y
  calc
    _ = (b-a)^2 * energy s d - 2*(b-a) * ∑ i ∈ s, PLR.score (d i) (y i) a := by
      simp only [loss, energy, Finset.mul_sum, ← Finset.sum_sub_distrib, PLR.score, a]
      exact Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by rw [show (∑ i ∈ s, PLR.score (d i) (y i) a) = 0 from normal s d y hd, mul_zero, sub_zero]

theorem unique (hd : 0 < energy s d) (b : ℝ) (hb : b ≠ leaf s d y) :
    loss s d y (leaf s d y) < loss s d y b :=
  sub_pos.mp ((gap s d y hd b).symm ▸ mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hb)) hd)

theorem local_only (v : ι → ℝ) (h : ∀ i ∈ s, y i = v i) :
    leaf s d y = leaf s d v :=
  congrArg (fun z => ratio z (energy s d))
    (Finset.sum_congr rfl fun i hi => congrArg (· * d i) (h i hi))

/-- The selected support can be a leaf or an entire estimation subsample.
Both must exclude the held-out unit. -/
theorem oob {κ : Type*} (P : Law κ) (support : κ → Finset ι) (i : ι) (v : ι → ℝ)
    (exclude : ∀ t ∈ P.states, i ∉ support t) (h : ∀ j, j ≠ i → y j = v j) :
    P.expect (fun t => leaf (support t) d y) = P.expect (fun t => leaf (support t) d v) :=
  Finset.sum_congr rfl fun t ht => congrArg (P.mass t * ·)
    (local_only (support t) d y v fun j hj => h j (fun he => exclude t ht (he ▸ hj)))

/-- A pooled fallback incorporating a held-out response has nonzero
sensitivity to that response whenever its treatment residual is nonzero. -/
theorem pooled_change (num den dᵢ δ : ℝ) :
    ratio (num + δ * dᵢ) den - ratio num den = δ * dᵢ / den := by
  rw [ratio, ratio, add_div, add_sub_cancel_left]

theorem pooled_leak (num den dᵢ δ : ℝ) (hd : den ≠ 0) (hi : dᵢ ≠ 0) (hδ : δ ≠ 0) :
    ratio (num + δ * dᵢ) den ≠ ratio num den :=
  sub_ne_zero.mp ((pooled_change num den dᵢ δ).symm ▸ div_ne_zero (mul_ne_zero hδ hi) hd)

/-- The tree builder receives only the splitting labels indexed by s.
The selected estimation support can depend on the trained tree. -/
def labels (i : ↥s) :=
  PLR.influence (d i) (y i) (leaf s d y) (energy s d / s.card)

theorem split_only (v : ι → ℝ) (h : ∀ i ∈ s, y i = v i) :
    labels s d y = labels s d v :=
  funext fun i => by rw [labels, labels, h i i.property, local_only s d y v h]

theorem isolated_tree (choose : (↥s → ℝ) → Finset ι) (i : ι) (v : ι → ℝ)
    (out : i ∉ s) (held : i ∉ choose (labels s d y))
    (h : ∀ j, j ≠ i → y j = v j) :
    leaf (choose (labels s d y)) d y = leaf (choose (labels s d v)) d v := by
  rw [← split_only s d y v (fun j hj => h j (fun he => out (he ▸ hj)))]
  exact local_only _ d y v fun j hj => h j (fun he => held (he ▸ hj))

end LeanEconometrics.Forest
