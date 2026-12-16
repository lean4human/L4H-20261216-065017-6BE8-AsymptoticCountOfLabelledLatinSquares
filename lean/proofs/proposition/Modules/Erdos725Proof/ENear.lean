/-
Adapted for Lean4Human 6BE8 from https://github.com/MrMineev/erdos725/blob/0f1d00c1d0d34ea2a5dfd5a6c66296522272620c/Erdos725Proof/ENear.lean
Upstream proof by Daniel Alex Mineev and Devin (Cognition AI), under Apache-2.0.
This copy adjusts the source for the fixed submission rules.
-/

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Multiplicative closeness

`ENear ξ x y` means $y e^{-\xi}\le x\le y e^{\xi}$. Products, quotients and sums of positive
quantities preserve it with the errors added; `ENear.one_sub` treats `1 - x` for small `x`.
Used for the Liebenau–Wormald iteration in the low-density window.
-/

open Finset Real

namespace Erdos725Proof

/-- $y e^{-\xi}\le x\le y e^{\xi}$. -/
def ENear (ξ x y : ℝ) : Prop := y * exp (-ξ) ≤ x ∧ x ≤ y * exp ξ

namespace ENear

variable {ξ ζ x y x' y' z : ℝ}

theorem rfl' (hξ : 0 ≤ ξ) (hy : 0 ≤ y) : ENear ξ y y :=
  ⟨mul_le_of_le_one_right hy (exp_le_one_iff.mpr (by linarith)),
    le_mul_of_one_le_right hy (one_le_exp hξ)⟩

theorem mono (h : ENear ξ x y) (hy : 0 ≤ y) (hξ : ξ ≤ ζ) : ENear ζ x y :=
  ⟨(mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) hy).trans h.1,
    h.2.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hξ) hy)⟩

theorem pos (h : ENear ξ x y) (hy : 0 < y) : 0 < x :=
  lt_of_lt_of_le (mul_pos hy (exp_pos _)) h.1

theorem nonneg (h : ENear ξ x y) (hy : 0 ≤ y) : 0 ≤ x :=
  le_trans (mul_nonneg hy (exp_pos _).le) h.1

theorem mul (h : ENear ξ x y) (h' : ENear ζ x' y') (hy : 0 ≤ y) (hy' : 0 ≤ y') :
    ENear (ξ + ζ) (x * x') (y * y') := by
  constructor
  · rw [neg_add, exp_add]
    calc y * y' * (exp (-ξ) * exp (-ζ)) = (y * exp (-ξ)) * (y' * exp (-ζ)) := by ring
      _ ≤ x * x' := mul_le_mul h.1 h'.1 (mul_nonneg hy' (exp_pos _).le) (h.nonneg hy)
  · rw [exp_add]
    calc x * x' ≤ (y * exp ξ) * (y' * exp ζ) :=
          mul_le_mul h.2 h'.2 (h'.nonneg hy') (mul_nonneg hy (exp_pos _).le)
      _ = y * y' * (exp ξ * exp ζ) := by ring

theorem inv (h : ENear ξ x y) (hy : 0 < y) : ENear ξ x⁻¹ y⁻¹ := by
  have hx := h.pos hy
  constructor
  · rw [exp_neg, ← mul_inv, inv_le_inv₀ (mul_pos hy (exp_pos _)) hx]
    exact h.2
  · have : y⁻¹ * exp ξ = (y * exp (-ξ))⁻¹ := by rw [mul_inv, exp_neg, inv_inv]
    rw [this, inv_le_inv₀ hx (mul_pos hy (exp_pos _))]
    exact h.1

theorem div (h : ENear ξ x y) (h' : ENear ζ x' y') (hy : 0 ≤ y) (hy' : 0 < y') :
    ENear (ξ + ζ) (x / x') (y / y') := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact h.mul (h'.inv hy') hy (inv_pos.mpr hy').le

theorem const_mul (h : ENear ξ x y) {c : ℝ} (hc : 0 ≤ c) : ENear ξ (c * x) (c * y) := by
  constructor
  · rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h.1 hc
  · rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h.2 hc

theorem trans (h : ENear ξ x y) (h' : ENear ζ y z) : ENear (ξ + ζ) x z := by
  constructor
  · rw [neg_add, exp_add]
    calc z * (exp (-ξ) * exp (-ζ)) = (z * exp (-ζ)) * exp (-ξ) := by ring
      _ ≤ y * exp (-ξ) := mul_le_mul_of_nonneg_right h'.1 (exp_pos _).le
      _ ≤ x := h.1
  · rw [exp_add]
    calc x ≤ y * exp ξ := h.2
      _ ≤ (z * exp ζ) * exp ξ := mul_le_mul_of_nonneg_right h'.2 (exp_pos _).le
      _ = z * (exp ξ * exp ζ) := by ring

theorem symm (h : ENear ξ x y) : ENear ξ y x := by
  constructor
  · have := mul_le_mul_of_nonneg_right h.2 (exp_pos (-ξ)).le
    rwa [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one] at this
  · have := mul_le_mul_of_nonneg_right h.1 (exp_pos ξ).le
    rwa [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one] at this

theorem sum {ι : Type*} {s : Finset ι} {f g : ι → ℝ} (h : ∀ i ∈ s, ENear ξ (f i) (g i)) :
    ENear ξ (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  constructor
  · rw [sum_mul]; exact sum_le_sum fun i hi ↦ (h i hi).1
  · rw [sum_mul]; exact sum_le_sum fun i hi ↦ (h i hi).2

/-- From an additive relative bound. -/
theorem of_abs_le {δ : ℝ} (hy : 0 ≤ y) (hδ : δ ≤ 1 / 2) (h : |x - y| ≤ δ * y) :
    ENear (2 * δ) x y := by
  have hδ0 : 0 ≤ δ ∨ y = 0 := by
    by_contra hc
    push Not at hc
    have : δ * y < 0 := mul_neg_of_neg_of_pos hc.1 (lt_of_le_of_ne hy (Ne.symm hc.2))
    linarith [abs_nonneg (x - y)]
  rcases hδ0 with hδ0 | rfl
  · have h1 := abs_le.mp h
    constructor
    · have : exp (-(2 * δ)) ≤ 1 - δ := by
        have h3 : 1 - δ ≥ 1 / (1 + 2 * δ) := by
          rw [ge_iff_le, div_le_iff₀ (by linarith)]; nlinarith
        have h4 : exp (-(2 * δ)) ≤ 1 / (1 + 2 * δ) := by
          rw [exp_neg, one_div]
          exact inv_anti₀ (by linarith) (by linarith [add_one_le_exp (2 * δ)])
        linarith
      nlinarith [mul_le_mul_of_nonneg_left this hy]
    · have : 1 + δ ≤ exp (2 * δ) := by linarith [add_one_le_exp (2 * δ)]
      nlinarith [mul_le_mul_of_nonneg_left this hy]
  · simp only [mul_zero, sub_zero, abs_nonpos_iff] at h
    subst h
    exact ⟨by simp, by simp⟩

/-- `1 - x` for small `x`. -/
theorem one_sub (h : ENear ξ x y) (hξ : 0 ≤ ξ) (hy : 0 ≤ y) (hx2 : x ≤ 1 / 2) (hy2 : y ≤ 1 / 2) :
    ENear (4 * y * (exp ξ - 1)) (1 - x) (1 - y) := by
  have hE : 1 ≤ exp ξ := one_le_exp hξ
  have hd : |(1 - x) - (1 - y)| ≤ (2 * y * (exp ξ - 1)) * (1 - y) := by
    have h1 : x - y ≤ y * (exp ξ - 1) := by linarith [h.2]
    have h2 : y - x ≤ y * (exp ξ - 1) := by
      have : y * (2 - exp ξ) ≤ y * exp (-ξ) := by
        refine mul_le_mul_of_nonneg_left ?_ hy
        have := add_one_le_exp (-ξ)
        have h3 : exp (-ξ) * exp ξ = 1 := by rw [← exp_add]; simp
        nlinarith [exp_pos (-ξ)]
      linarith [h.1]
    have h3 : y * (exp ξ - 1) ≤ (2 * y * (exp ξ - 1)) * (1 - y) := by
      have : 0 ≤ y * (exp ξ - 1) := mul_nonneg hy (by linarith)
      nlinarith
    rw [abs_le]; constructor <;> linarith
  by_cases hsmall : 2 * y * (exp ξ - 1) ≤ 1 / 2
  · have := of_abs_le (by linarith : (0 : ℝ) ≤ 1 - y) hsmall hd
    convert this using 1; ring
  · push Not at hsmall
    have hbig : 1 ≤ 4 * y * (exp ξ - 1) := by linarith
    constructor
    · have : exp (-(4 * y * (exp ξ - 1))) ≤ 1 / 2 := by
        have h1 : exp (-(4 * y * (exp ξ - 1))) ≤ exp (-1) := exp_le_exp.mpr (by linarith)
        have h2 : exp (-1) ≤ 1 / 2 := by
          rw [exp_neg, one_div]
          exact inv_anti₀ (by norm_num) (by linarith [add_one_le_exp (1 : ℝ)])
        linarith
      nlinarith
    · have : 2 ≤ exp (4 * y * (exp ξ - 1)) := by
        linarith [add_one_le_exp (4 * y * (exp ξ - 1))]
      nlinarith [h.nonneg hy]

end ENear

end Erdos725Proof
