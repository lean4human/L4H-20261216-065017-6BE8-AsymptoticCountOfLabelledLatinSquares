/-
Adapted for Lean4Human 6BE8 from https://github.com/MrMineev/erdos725/blob/0f1d00c1d0d34ea2a5dfd5a6c66296522272620c/Erdos725Def.lean
Upstream proof by Daniel Alex Mineev and Devin (Cognition AI), under Apache-2.0.
This copy adjusts the source for the fixed submission rules.
-/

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
import Mathlib

/-!
# Erdős Problem 725: the count of Latin rectangles

The definitions `Erdos725.IsLatinRectangle` and `Erdos725.L` below are copied verbatim from
`FormalConjectures/ErdosProblems/725.lean` of `google-deepmind/formal-conjectures`
(commit `ea8e3e198ded6fc73efb7f5653b74b28ac4ae1a8`), under the licence above. Only these two
definitions are copied; that library is not a dependency of this project, because it is
pinned to an older Lean toolchain.
-/

namespace Erdos725

/-- `M` is a $k\times n$ Latin rectangle: `M i j` is the entry in row `i` and column `j`, the
entries are in `Fin n` (standing for $\{1,\dots,n\}$), every row is a permutation of the
entries, and no entry is repeated in a column. -/
abbrev IsLatinRectangle {k n : ℕ} (M : Fin k → Fin n → Fin n) : Prop :=
  (∀ i, Function.Injective (M i)) ∧ ∀ j, Function.Injective fun i ↦ M i j

/-- $L(k,n)$ is the number of $k\times n$ Latin rectangles. Rows, columns and entries are
labelled and the rows are ordered. It is $0$ for $k>n\geq 1$ and $1$ for $k=0$. -/
noncomputable def L (k n : ℕ) : ℕ :=
  Nat.card {M : Fin k → Fin n → Fin n // IsLatinRectangle M}

end Erdos725
