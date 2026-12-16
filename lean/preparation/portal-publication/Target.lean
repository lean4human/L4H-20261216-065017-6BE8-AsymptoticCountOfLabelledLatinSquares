import Mathlib

/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-!
The count specializes `Erdos725.IsLatinRectangle` and `Erdos725.L` of the
Formal Conjectures authors (ea8e3e198ded6fc73efb7f5653b74b28ac4ae1a8) to
square arrays. The asymptotic formula is that of `Erdos725Target.latinSquares`
in Mineev and Devin's solution (0f1d00c1d0d34ea2a5dfd5a6c66296522272620c).
-/

open Filter Asymptotics

/-- Each row and each column of the array is a permutation of the symbols. -/
abbrev ErdosLatinSquares.IsLatinSquare {n : ℕ} (M : Fin n → Fin n → Fin n) : Prop :=
  (∀ i, Function.Injective (M i)) ∧ ∀ j, Function.Injective fun i ↦ M i j

/-- Count the arrays with fixed row, column and symbol labels. -/
noncomputable def ErdosLatinSquares.count (n : ℕ) : ℕ :=
  Nat.card {M : Fin n → Fin n → Fin n // ErdosLatinSquares.IsLatinSquare M}

/-- The explicit positive comparison function in Mineev and Devin's Corollary 1.2. -/
noncomputable def ErdosLatinSquares.asymptotic (n : ℕ) : ℝ :=
  Real.exp (5 / 6 - (n : ℝ) / 2) * (n.factorial : ℝ) ^ (3 * n)
    / (((n * n).factorial : ℕ) : ℝ)

/-- The relative error in the explicit asymptotic count tends to zero. -/
def wishpool_target_prop : Prop :=
  (fun n : ℕ ↦ (ErdosLatinSquares.count n : ℝ)) ~[atTop] ErdosLatinSquares.asymptotic
