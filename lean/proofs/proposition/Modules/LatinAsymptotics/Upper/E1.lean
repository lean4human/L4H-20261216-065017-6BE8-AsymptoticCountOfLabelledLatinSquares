/-
Adapted for Lean4Human 6BE8 from https://github.com/MrMineev/erdos725/blob/0f1d00c1d0d34ea2a5dfd5a6c66296522272620c/LatinAsymptotics/Upper/E1.lean
Upstream proof by Daniel Alex Mineev and Devin (Cognition AI), under Apache-2.0.
This copy adjusts the source for the fixed submission rules.
-/

import LatinAsymptotics.Upper.Consts
import LatinAsymptotics.Upper.Trunc

/-!
# Closed form of `e₁ = E 1/(1 + B_{d-1})`
-/

open Finset

namespace LatinAsymptotics

open RowConst

/-- `d s e₁ = 1 - (1 - s)^d`. -/
theorem RowConst.e1_eq (s : ℝ) {d : ℕ} (hd : 1 ≤ d) :
    (d : ℝ) * s * e1 s d = 1 - (1 - s) ^ d := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  have h := binE_mul_self s k (fun j ↦ 1 / (j : ℝ))
  have h1 : (fun j : ℕ ↦ (j : ℝ) * (1 / (j : ℝ)))
      = fun j ↦ (1 : ℝ) - if j = 0 then (1 : ℝ) else 0 := by
    funext j
    by_cases hj : j = 0
    · simp [hj]
    · have : (j : ℝ) ≠ 0 := by exact_mod_cast hj
      simp [hj, this]
  rw [h1, binE_sub, binE_one, binE_zero_indicator] at h
  unfold e1
  simp only [Nat.add_sub_cancel]
  have h2 : (fun j : ℕ ↦ 1 / (((j + 1 : ℕ) : ℝ))) = fun j : ℕ ↦ 1 / (1 + (j : ℝ)) := by
    funext j; push_cast; ring
  rw [h2] at h
  push_cast
  linarith

end LatinAsymptotics
