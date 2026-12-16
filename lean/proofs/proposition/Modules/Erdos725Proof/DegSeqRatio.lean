/-
Adapted for Lean4Human 6BE8 from https://github.com/MrMineev/erdos725/blob/0f1d00c1d0d34ea2a5dfd5a6c66296522272620c/Erdos725Proof/DegSeqRatio.lean
Upstream proof by Daniel Alex Mineev and Devin (Cognition AI), under Apache-2.0.
This copy adjusts the source for the fixed submission rules.
-/

import Erdos725Proof.DegSeqIter

/-!
# The ratio of counts for neighbouring degree sequences

`ratio_near`: if two-path probabilities are within `e^{±η}` of `Y0` on the box, then
$$\frac{\mathcal N(\mathbf s+\mathbf e_b,\mathbf t)}{\mathcal N(\mathbf s+\mathbf e_a,\mathbf t)}
\in\frac{(s_a+1)(1-s_b\kappa)}{(s_b+1)(1-s_a\kappa)}\,e^{\pm8\theta(e^\eta-1)},\qquad
\kappa=\kappa(\mathbf t).$$
-/

open Finset Real

namespace Erdos725Proof

variable {n : ℕ}

theorem kap_bounds {lo hi : ℕ} {t : Fin n → ℕ} (ht : InBox lo hi t) (hlo : 1 ≤ lo)
    (hm : 0 < ∑ w, (t w : ℝ)) : 0 ≤ kap t ∧ kap t ≤ hi / ∑ w, (t w : ℝ) := by
  have htle : ∀ w, (t w : ℝ) ≤ hi := fun w ↦ by exact_mod_cast (ht w).2
  have htge : ∀ w, (1 : ℝ) ≤ t w := fun w ↦ by exact_mod_cast hlo.trans (ht w).1
  constructor
  · rw [kap]
    exact div_nonneg (sum_nonneg fun w _ ↦ mul_nonneg (Nat.cast_nonneg _) (by linarith [htge w]))
      (sq_nonneg _)
  · rw [kap, div_le_div_iff₀ (pow_pos hm 2) hm]
    have : ∑ w, (t w : ℝ) * ((t w : ℝ) - 1) ≤ hi * ∑ w, (t w : ℝ) := by
      rw [mul_sum]
      refine sum_le_sum fun w _ ↦ ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (by linarith [htle w]) (Nat.cast_nonneg _)
    calc (∑ w, (t w : ℝ) * ((t w : ℝ) - 1)) * ∑ w, (t w : ℝ)
        ≤ hi * (∑ w, (t w : ℝ)) * ∑ w, (t w : ℝ) := mul_le_mul_of_nonneg_right this hm.le
      _ = hi * (∑ w, (t w : ℝ)) ^ 2 := by ring

/-- `bad` is close to `s_b κ`. -/
theorem bad_near {lo hi : ℕ} {η : ℝ} (hY : CloseY n lo hi η) {s t : Fin n → ℕ}
    (hs : InBox lo hi s) (ht : InBox lo hi t) (hbal : ∑ c, s c = ∑ c, t c) {a b : Fin n}
    (hab : a ≠ b) (hsa : 1 ≤ s a) : ENear η (bad s t a b) ((s b : ℝ) * kap t) := by
  have h1 : ENear η (∑ w, pathProb s t a w b) (∑ w, Y0 s t a w b) :=
    ENear.sum fun w _ ↦ hY s t hs ht hbal a w b hab
  rw [sum_Y0] at h1
  have hpos : (0 : ℝ) < s a := by exact_mod_cast hsa
  have h2 := h1.const_mul (inv_pos.mpr hpos).le
  rw [bad, div_eq_inv_mul]
  have h3 : (s b : ℝ) * kap t = (s a : ℝ)⁻¹ * ((s a : ℝ) * s b * kap t) := by
    field_simp
  rw [h3]; exact h2

theorem ratio_near {lo hi : ℕ} {θ ζ η : ℝ} (S : StepHyp n lo hi θ ζ) (hη : 0 ≤ η)
    (hθη : θ * exp η ≤ 1 / 2) (hY : CloseY n lo hi η) {s t : Fin n → ℕ} {a b : Fin n}
    (hab : a ≠ b) (hsa : InBox lo hi (s + Pi.single a 1)) (hsb : InBox lo hi (s + Pi.single b 1))
    (ht : InBox lo hi t) (hbal : ∑ c, s c + 1 = ∑ c, t c) :
    ENear (8 * θ * (exp η - 1)) (ratio s t a b)
      (((s a : ℝ) + 1) * (1 - (s b : ℝ) * kap t) / (((s b : ℝ) + 1) * (1 - (s a : ℝ) * kap t))) := by
  have hbala : ∑ c, (s + Pi.single a 1 : Fin n → ℕ) c = ∑ c, t c := by rw [sum_add_single]; exact hbal
  have hbalb : ∑ c, (s + Pi.single b 1 : Fin n → ℕ) c = ∑ c, t c := by rw [sum_add_single]; exact hbal
  have hNa := degCount_ne_zero_of_inBox S.hlh S.hn S.hbig hsa ht hbala
  have hNb := degCount_ne_zero_of_inBox S.hlh S.hn S.hbig hsb ht hbalb
  have hrm := ratio_mul s t hab hNa hNb
  have eaa : (s + Pi.single a 1 : Fin n → ℕ) a = s a + 1 := by simp
  have ebb : (s + Pi.single b 1 : Fin n → ℕ) b = s b + 1 := by simp
  have eab : (s + Pi.single a 1 : Fin n → ℕ) b = s b := by simp [Ne.symm hab]
  have eba : (s + Pi.single b 1 : Fin n → ℕ) a = s a := by simp [hab]
  have nA := bad_near hY hsa ht hbala hab (by rw [eaa]; omega)
  have nB := bad_near hY hsb ht hbalb (Ne.symm hab) (by rw [ebb]; omega)
  rw [eab] at nA
  rw [eba] at nB
  -- sizes
  have hm_ge : (n : ℝ) * lo ≤ ∑ w, (t w : ℝ) := by
    have := ht.sum_ge
    have h' : ((n * lo : ℕ) : ℝ) ≤ ((∑ c, t c : ℕ) : ℝ) := by exact_mod_cast this
    simpa using h'
  have hm0 : 0 < ∑ w, (t w : ℝ) := lt_of_lt_of_le S.nlo_pos hm_ge
  obtain ⟨hK0, hKle⟩ := kap_bounds ht S.hlo hm0
  have hhi0 : (0 : ℝ) ≤ hi := Nat.cast_nonneg _
  have hsmall : ∀ x : ℝ, 0 ≤ x → x ≤ hi → x * kap t ≤ θ := by
    intro x hx0 hx
    have h1 : x * kap t ≤ hi * (hi / ∑ w, (t w : ℝ)) := mul_le_mul hx hKle hK0 hhi0
    have h2 : (hi : ℝ) * (hi / ∑ w, (t w : ℝ)) ≤ θ := by
      rw [← mul_div_assoc, div_le_iff₀ hm0]
      have := S.hθ
      have hθ0 : 0 ≤ θ := by
        by_contra hc
        have : θ * (n * lo) < 0 := mul_neg_of_neg_of_pos (not_le.mp hc) S.nlo_pos
        nlinarith [sq_nonneg (hi : ℝ)]
      nlinarith
    linarith
  have hsa_le : (s a : ℝ) ≤ hi := by
    have := (hsb a).2; rw [eba] at this; exact_mod_cast this
  have hsb_le : (s b : ℝ) ≤ hi := by
    have := (hsa b).2; rw [eab] at this; exact_mod_cast this
  have hA := hsmall _ (Nat.cast_nonneg (s b)) hsb_le
  have hB := hsmall _ (Nat.cast_nonneg (s a)) hsa_le
  obtain ⟨mA, lA⟩ := nA.one_sub' hη (mul_nonneg (Nat.cast_nonneg _) hK0) hA hθη
  obtain ⟨mB, lB⟩ := nB.one_sub' hη (mul_nonneg (Nat.cast_nonneg _) hK0) hB hθη
  have hsa1 : (0 : ℝ) < (s a : ℝ) + 1 := by positivity
  have hsb1 : (0 : ℝ) < (s b : ℝ) + 1 := by positivity
  have hBpos : 0 < 1 - bad (s + Pi.single b 1) t b a := mB.pos (by linarith)
  have hR : ratio s t a b = ((s a : ℝ) + 1) * (1 - bad (s + Pi.single a 1) t a b)
      / (((s b : ℝ) + 1) * (1 - bad (s + Pi.single b 1) t b a)) := by
    rw [eq_div_iff (mul_pos hsb1 hBpos).ne']; exact hrm
  have h := (mA.const_mul hsa1.le).div (mB.const_mul hsb1.le)
    (mul_nonneg hsa1.le (by linarith)) (mul_pos hsb1 (by linarith))
  rw [hR]
  convert h using 1
  ring

end Erdos725Proof
