module

public import LeanEconometrics.LinearModel

/-! Finite-population experiments. All randomness is in the assignment.
The outcomes for a unit are fixed before the draw. -/

@[expose] public section
noncomputable section
namespace LeanEconometrics
variable {Ω ι : Type*}

namespace Law
variable (P : Law Ω)

def expect (y : Ω → ℝ) : ℝ := ∑ s ∈ P.states, P.mass s * y s

theorem expect_sub (x y : Ω → ℝ) :
    P.expect (fun s => x s - y s) = P.expect x - P.expect y := by
  simp only [expect, mul_sub, Finset.sum_sub_distrib]

end Law

namespace RCT
variable [Fintype ι] (P : Law Ω) (z : Ω → ι → Bool)

def flag (b : Bool) : ℝ := if b then 1 else 0

def size (a : ι → Bool) (b : Bool) : ℝ := ∑ i, flag (a i == b)

def arm (a : ι → Bool) (b : Bool) (y : ι → ℝ) : ℝ :=
  (∑ i, flag (a i == b) * y i) / size a b

def difference (a : ι → Bool) (y : ι → ℝ) : ℝ :=
  arm a true y - arm a false y

def observed (a : ι → Bool) (y : Bool → ι → ℝ) (i : ι) : ℝ := y (a i) i

def average (y : ι → ℝ) : ℝ := (∑ i, y i) / Fintype.card ι

def ate (y : Bool → ι → ℝ) : ℝ := average (fun i => y true i - y false i)

/-- Marginal balance suffices. Assignments of different units may depend on each other. -/
structure Balanced (b : Bool) where
  n : ℝ
  positive : 0 < n
  fixed : ∀ s ∈ P.states, size (z s) b = n
  marginal : ∀ i, P.expect (fun s => flag (z s i == b)) = n / Fintype.card ι

theorem factual (a : ι → Bool) (y : Bool → ι → ℝ) (b : Bool) :
    arm a b (observed a y) = arm a b (y b) :=
  congrArg (· / size a b) (Finset.sum_congr rfl fun i _ => by
    simp +contextual [observed, flag, ite_mul])

theorem arm_unbiased (b : Bool) (h : Balanced P z b) (y : ι → ℝ) :
    P.expect (fun s => arm (z s) b y) = average y := calc
    _ = ∑ s ∈ P.states, P.mass s * ((∑ i, flag (z s i == b) * y i) / h.n) :=
      Finset.sum_congr rfl fun s hs => congrArg (fun n =>
        P.mass s * ((∑ i, flag (z s i == b) * y i) / n)) (h.fixed s hs)
    _ = (∑ i, P.expect (fun s => flag (z s i == b)) * y i) / h.n := by
      simp only [Law.expect, div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    _ = average y := by
      simp only [h.marginal, ← Finset.mul_sum, average]
      rw [div_mul_eq_mul_div, div_right_comm, mul_div_cancel_left₀ _ h.positive.ne']

theorem unbiased (h₁ : Balanced P z true) (h₀ : Balanced P z false)
    (y : Bool → ι → ℝ) :
    P.expect (fun s => difference (z s) (observed (z s) y)) = ate y := by
  simp only [difference, factual, Law.expect_sub, arm_unbiased P z true h₁,
    arm_unbiased P z false h₀, ate, average, Finset.sum_sub_distrib, sub_div]

/-- The two columns used in the unadjusted regression are 1 and treatment. -/
def design (a : ι → Bool) : Matrix ι Bool ℝ :=
  Matrix.of fun i b => if b then flag (a i) else 1

open Matrix

theorem arm_fit (a : ι → Bool) (b : Bool) (y : ι → ℝ) (β : Bool → ℝ)
    (hn : 0 < size a b)
    (hr : ∑ i, flag (a i == b) * (y - design a *ᵥ β) i = 0) :
    arm a b y = β false + flag b * β true := by
  refine (div_eq_iff hn.ne').mpr (sub_eq_zero.mp ?_)
  rw [size, Finset.mul_sum, ← Finset.sum_sub_distrib, ← hr]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : a i = b
  · simp [flag, h, design, mulVec, dotProduct, add_comm]
  · simp [flag, h]

theorem arm_totals (a : ι → Bool) (r : ι → ℝ) (he : (design a)ᵀ *ᵥ r = 0) :
    (∑ i, flag (a i == true) * r i) = 0 ∧ (∑ i, flag (a i == false) * r i) = 0 := by
  have t := congrFun he true
  have c := congrArg₂ (· - ·) (congrFun he false) t
  simp only [mulVec, dotProduct, transpose_apply, design, of_apply, Bool.false_eq_true,
    ↓reduceIte, ← Finset.sum_sub_distrib, ← sub_mul, Pi.zero_apply, sub_zero] at t c
  have h : ∀ x : Bool, 1 - flag x = flag (x == false) :=
    fun x => Bool.rec (by simp [flag]) (by simp [flag]) x
  simp only [h] at c
  exact ⟨by simpa using t, c⟩

theorem slope (a : ι → Bool) (y : ι → ℝ) (β : Bool → ℝ)
    (ht : 0 < size a true) (hc : 0 < size a false)
    (he : (design a)ᵀ *ᵥ (y - design a *ᵥ β) = 0) :
    β true = difference a y := by
  have ⟨t, c⟩ := arm_totals a _ he
  rw [difference, arm_fit a true y β ht t,
    arm_fit a false y β hc c]
  simp [flag]

theorem slope_unbiased (h₁ : Balanced P z true) (h₀ : Balanced P z false)
    (y : Bool → ι → ℝ) (β : Ω → Bool → ℝ)
    (he : ∀ s ∈ P.states, (design (z s))ᵀ *ᵥ
      (observed (z s) y - design (z s) *ᵥ β s) = 0) :
    P.expect (fun s => β s true) = ate y :=
  Eq.trans (Finset.sum_congr rfl fun s hs => congrArg (P.mass s * ·)
    (slope (z s) (observed (z s) y) (β s)
      ((h₁.fixed s hs).symm ▸ h₁.positive) ((h₀.fixed s hs).symm ▸ h₀.positive) (he s hs)))
    (unbiased P z h₁ h₀ y)

end RCT
end LeanEconometrics
