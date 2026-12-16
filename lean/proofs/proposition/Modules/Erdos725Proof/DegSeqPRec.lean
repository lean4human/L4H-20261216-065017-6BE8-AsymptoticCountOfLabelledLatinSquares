/-
Adapted for Lean4Human 6BE8 from https://github.com/MrMineev/erdos725/blob/0f1d00c1d0d34ea2a5dfd5a6c66296522272620c/Erdos725Proof/DegSeqPRec.lean
Upstream proof by Daniel Alex Mineev and Devin (Cognition AI), under Apache-2.0.
This copy adjusts the source for the fixed submission rules.
-/

import Erdos725Proof.DegSeqRealisable

/-!
# The edge recursion in quotient form

LW Proposition 2.8(a) and (b) in the form used by the iteration: for a pair `(s, t + e_v)`,
$$(t_v+1)\bigl(1-P_{av}(\mathbf s-\mathbf e_a,\mathbf t)\bigr)
=P_{av}(\mathbf s,\mathbf t+\mathbf e_v)\sum_b
\frac{\mathcal N(\mathbf s-\mathbf e_b,\mathbf t)}{\mathcal N(\mathbf s-\mathbf e_a,\mathbf t)}
\bigl(1-P_{bv}(\mathbf s-\mathbf e_b,\mathbf t)\bigr),$$
and the quotient of counts is given by `degCount_ratio_sub`.
-/

open Finset

namespace Erdos725Proof

variable {n : ℕ}

theorem edge_recursion_real (s t : Fin n → ℕ) (a v : Fin n) (hs : ∀ b, 1 ≤ s b)
    (hN : ∀ b, degCount (s - Pi.single b 1) t ≠ 0) (hN' : degCount s (t + Pi.single v 1) ≠ 0) :
    ((t v : ℝ) + 1) * (1 - edgeProb (s - Pi.single a 1) t a v)
      = edgeProb s (t + Pi.single v 1) a v *
        ∑ b, (degCount (s - Pi.single b 1) t : ℝ) / degCount (s - Pi.single a 1) t
          * (1 - edgeProb (s - Pi.single b 1) t b v) := by
  classical
  have h1 := edgeCount_add (s - Pi.single a 1) t a v
  rw [sub_single_add_single (hs a)] at h1
  have h2 := edge_recursion_counting s t v
  have hf : (univ.filter fun b ↦ 1 ≤ s b) = univ := filter_true_of_mem fun b _ ↦ hs b
  rw [hf] at h2
  have h1' := congrArg (Nat.cast : ℕ → ℝ) h1
  have h2' := congrArg (Nat.cast : ℕ → ℝ) h2
  push_cast at h1' h2'
  have hNa : (degCount (s - Pi.single a 1) t : ℝ) ≠ 0 := by exact_mod_cast hN a
  have hN0 : (degCount s (t + Pi.single v 1) : ℝ) ≠ 0 := by exact_mod_cast hN'
  have e1 : 1 - edgeProb (s - Pi.single a 1) t a v
      = (edgeCount s (t + Pi.single v 1) a v : ℝ) / degCount (s - Pi.single a 1) t := by
    unfold edgeProb; field_simp; linarith
  have e2 : ∀ b, (degCount (s - Pi.single b 1) t : ℝ) / degCount (s - Pi.single a 1) t
      * (1 - edgeProb (s - Pi.single b 1) t b v)
      = ((degCount (s - Pi.single b 1) t : ℝ) - edgeCount (s - Pi.single b 1) t b v)
        / degCount (s - Pi.single a 1) t := by
    intro b
    have : (degCount (s - Pi.single b 1) t : ℝ) ≠ 0 := by exact_mod_cast hN b
    unfold edgeProb; field_simp
  simp only [e2]
  rw [← sum_div, sum_sub_distrib, e1, edgeProb]
  have h3 : ∑ b, (degCount (s - Pi.single b 1) t : ℝ) - ∑ b, (edgeCount (s - Pi.single b 1) t b v : ℝ)
      = ((t v : ℝ) + 1) * degCount s (t + Pi.single v 1) := by linarith
  rw [h3]
  field_simp

/-- LW Proposition 2.8(b) for `s - e_a` and `s - e_b`. -/
theorem degCount_ratio_sub (s t : Fin n → ℕ) {a b : Fin n} (hab : a ≠ b) (ha : 1 ≤ s a)
    (hb : 1 ≤ s b) (hNa : degCount (s - Pi.single a 1) t ≠ 0)
    (hNb : degCount (s - Pi.single b 1) t ≠ 0) :
    (degCount (s - Pi.single b 1) t : ℝ) / degCount (s - Pi.single a 1) t
        * ((s a : ℝ) * (1 - bad (s - Pi.single b 1) t a b))
      = (s b : ℝ) * (1 - bad (s - Pi.single a 1) t b a) := by
  set s' := s - Pi.single a 1 - Pi.single b 1 with hs'
  have ea : s' + Pi.single a 1 = s - Pi.single b 1 := by
    funext c
    by_cases hca : c = a
    · subst hca; simp [hs', hab]; omega
    · by_cases hcb : c = b
      · subst hcb; simp [hs', hca]
      · simp [hs', hca, hcb]
  have eb : s' + Pi.single b 1 = s - Pi.single a 1 := by
    funext c
    by_cases hcb : c = b
    · subst hcb; simp [hs', hab.symm]; omega
    · by_cases hca : c = a
      · subst hca; simp [hs', hcb]
      · simp [hs', hca, hcb]
  have h := ratio_mul s' t hab.symm (by rw [eb]; exact hNa) (by rw [ea]; exact hNb)
  rw [ratio, ea, eb] at h
  have h1 : (s' a : ℝ) + 1 = s a := by
    have : s' a + 1 = s a := by simp [hs', hab]; omega
    exact_mod_cast this
  have h2 : (s' b : ℝ) + 1 = s b := by
    have : s' b + 1 = s b := by simp [hs', hab.symm]; omega
    exact_mod_cast this
  rw [h1, h2] at h
  exact h

end Erdos725Proof
