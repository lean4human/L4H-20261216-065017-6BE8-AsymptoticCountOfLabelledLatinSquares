/-
Adapted for Lean4Human 6BE8 from https://github.com/MrMineev/erdos725/blob/0f1d00c1d0d34ea2a5dfd5a6c66296522272620c/LatinAsymptotics/Statement.lean
Upstream proof by Daniel Alex Mineev and Devin (Cognition AI), under Apache-2.0.
This copy adjusts the source for the fixed submission rules.
-/

import Erdos725Def

/-!
# Second-order asymptotics of the number of Latin squares

The number of Latin squares of order `n` is `Erdos725.L n n`, the counting function of
Erdős Problem 725 in `google-deepmind/formal-conjectures`. No new definition is introduced.
-/

open Filter Asymptotics

namespace LatinAsymptotics

/-- The statement
$\ln L_n = n^2(\ln n - 2) + (\tfrac32 + o(1))\, n \ln n$. -/
def MainStatement : Prop :=
  (fun n : ℕ ↦ Real.log (Erdos725.L n n : ℝ)
      - ((n : ℝ) ^ 2 * (Real.log n - 2) + 3 / 2 * (n : ℝ) * Real.log n))
    =o[atTop] fun n : ℕ ↦ (n : ℝ) * Real.log n

end LatinAsymptotics
