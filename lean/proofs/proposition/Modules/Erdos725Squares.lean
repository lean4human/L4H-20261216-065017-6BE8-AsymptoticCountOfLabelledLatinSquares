/-
Adapted for Lean4Human 6BE8 from https://github.com/MrMineev/erdos725/blob/0f1d00c1d0d34ea2a5dfd5a6c66296522272620c/Solution.lean
Upstream proof by Daniel Alex Mineev and Devin (Cognition AI), under Apache-2.0.
This copy retains the square case and names its direct dependencies.
-/

import Erdos725Proof.AssemblyMain
import Erdos725Proof.AssemblyUniform
import Erdos725Proof.SharpMain
import Erdos725Proof.MidAsymp
import Erdos725Proof.RegSparseInput
import Erdos725Proof.ThmCMain
import Erdos725Proof.SpectralInv
import Erdos725Proof.SpectralFour

open Filter Asymptotics

namespace Erdos725Target

/-- **Latin squares.** $L(n,n)\sim e^{5/6-n/2}\,(n!)^{3n}/(n^2)!$. -/
theorem latinSquares :
    (fun n : ℕ ↦ (Erdos725.L n n : ℝ)) ~[atTop] fun n : ℕ ↦
      Real.exp (5 / 6 - (n : ℝ) / 2) * (n.factorial : ℝ) ^ (3 * n)
        / (((n * n).factorial : ℕ) : ℝ) :=
  Erdos725Proof.squares_of_uniform Erdos725Proof.sharp_flatnessUniform
    (Erdos725Proof.regCountUniform_of_inputs Erdos725Proof.regCountMid
      Erdos725Proof.regCountSparse)
    (Erdos725Proof.ThmC.theoremCUniform_of Erdos725Proof.Spectral.thmCApriori
      Erdos725Proof.Spectral.thmCFour)

end Erdos725Target
