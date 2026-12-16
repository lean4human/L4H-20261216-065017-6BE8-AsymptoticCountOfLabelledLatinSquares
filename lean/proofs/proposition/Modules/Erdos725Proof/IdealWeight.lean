/-
Adapted for Lean4Human 6BE8 from https://github.com/MrMineev/erdos725/blob/0f1d00c1d0d34ea2a5dfd5a6c66296522272620c/Erdos725Proof/IdealWeight.lean
Upstream proof by Daniel Alex Mineev and Devin (Cognition AI), under Apache-2.0.
This copy adjusts the source for the fixed submission rules.
-/

import Erdos725Proof.DegSeqRatio
import Erdos725Proof.BinomialModel

/-!
# The ideal weight

`sig d f` is $\sigma^2=\sum_c(f_c-d)^2$ and
`Hw n d s t` is $\exp\bigl(-\tfrac12(1-\sigma_s^2/(nd))(1-\sigma_t^2/(nd))\bigr)$.
The ratio formula of `ratio_near` agrees with the ratio of the weights `binW · Hw`
(`ratio0_near`): the real-variable part is `one_sub_kap_near`.
-/

open Finset Real

namespace Erdos725Proof

variable {n : ℕ}

/-- $\sigma^2=\sum_c(f_c-d)^2$. -/
noncomputable def sig (d : ℕ) (f : Fin n → ℕ) : ℝ := ∑ c, ((f c : ℝ) - d) ^ 2

/-- The correction factor of the ideal weight. -/
noncomputable def Hw (n d : ℕ) (s t : Fin n → ℕ) : ℝ :=
  exp (-(1 / 2) * (1 - sig d s / (n * d)) * (1 - sig d t / (n * d)))

theorem Hw_swap (d : ℕ) (s t : Fin n → ℕ) : Hw n d s t = Hw n d t s := by
  unfold Hw; ring_nf

theorem sig_nonneg (d : ℕ) (f : Fin n → ℕ) : 0 ≤ sig d f := sum_nonneg fun _ _ ↦ sq_nonneg _

theorem sig_add_single (d : ℕ) (s : Fin n → ℕ) (a : Fin n) :
    sig d (s + Pi.single a 1) = sig d s + 2 * ((s a : ℝ) - d) + 1 := by
  classical
  unfold sig
  rw [← add_sum_erase _ _ (mem_univ a), ← add_sum_erase (f := fun c ↦ ((s c : ℝ) - d) ^ 2) _
    (mem_univ a)]
  have h : ∀ c ∈ univ.erase a, (((s + Pi.single a 1 : Fin n → ℕ) c : ℝ) - d) ^ 2
      = ((s c : ℝ) - d) ^ 2 := fun c hc ↦ by
    simp [ne_of_mem_erase hc]
  rw [sum_congr rfl h]
  simp only [Pi.add_apply, Pi.single_eq_same]
  push_cast
  ring

theorem kap_eq {d : ℕ} {t : Fin n → ℕ} (hn : 0 < n) (hd : 0 < d) (ht : ∑ c, t c = n * d) :
    kap t = 1 / n + (sig d t - n * d) / ((n : ℝ) * d) ^ 2 := by
  have hsum : ∑ w, (t w : ℝ) = n * d := by exact_mod_cast ht
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hd' : (d : ℝ) ≠ 0 := by positivity
  have e : ∑ v, (t v : ℝ) * ((t v : ℝ) - 1) = sig d t + n * (d : ℝ) ^ 2 - n * d := by
    have : ∀ v, (t v : ℝ) * ((t v : ℝ) - 1)
        = ((t v : ℝ) - d) ^ 2 + (2 * d - 1) * (t v : ℝ) - (d : ℝ) ^ 2 := fun v ↦ by ring
    simp only [this, sig]
    rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, hsum]
    simp
    ring
  rw [kap, e, hsum]
  field_simp
  ring

/-- `1 - u` between `exp (-u - 2u²)` and `exp (-u)`. -/
theorem one_sub_exp_bounds {u : ℝ} (hu : |u| ≤ 1 / 2) :
    exp (-u - 2 * u ^ 2) ≤ 1 - u ∧ 1 - u ≤ exp (-u) := by
  obtain ⟨h1, h2⟩ := abs_le.mp hu
  constructor
  · have h := add_one_le_exp (u + 2 * u ^ 2)
    have hpos : 0 < 1 + u + 2 * u ^ 2 := by nlinarith
    have e : exp (-u - 2 * u ^ 2) = (exp (u + 2 * u ^ 2))⁻¹ := by rw [← exp_neg]; ring_nf
    rw [e, inv_le_comm₀ (exp_pos _) (by linarith)]
    refine le_trans ?_ (by linarith : 1 + u + 2 * u ^ 2 ≤ exp (u + 2 * u ^ 2))
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    nlinarith [mul_nonneg (sq_nonneg u) (by linarith : (0 : ℝ) ≤ 1 - 2 * u)]
  · linarith [add_one_le_exp (-u)]

/-- $1-y\kappa$ is close to $(1-y/n)e^{-yc}$ when $\kappa=1/n+c$. -/
theorem one_sub_kap_near {N y c hi : ℝ} (hN : 0 < N) (hy0 : 0 ≤ y) (hy : y ≤ hi)
    (hyN : y / N ≤ 1 / 2) (hc : hi * |c| ≤ 1 / 4) :
    ENear (8 * hi ^ 2 * c ^ 2 + 2 * hi ^ 2 * |c| / N) (1 - y * (1 / N + c))
      ((1 - y / N) * exp (-(y * c))) := by
  have hpos : 0 < 1 - y / N := by linarith
  set u : ℝ := y * c / (1 - y / N) with hu
  have hu' : u * (1 - y / N) = y * c := div_mul_cancel₀ _ hpos.ne'
  have e1 : 1 - y * (1 / N + c) = (1 - y / N) * (1 - u) := by
    linear_combination hu'
  have hyc : |y * c| ≤ hi * |c| := by
    rw [abs_mul, abs_of_nonneg hy0]; exact mul_le_mul_of_nonneg_right hy (abs_nonneg _)
  have hu_abs : |u| ≤ 2 * |y * c| := by
    rw [hu, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    nlinarith [abs_nonneg (y * c)]
  have hu2 : |u| ≤ 1 / 2 := by linarith
  have hdiff : |u - y * c| ≤ 2 * |y * c| * (y / N) := by
    have : u - y * c = y * c * (y / N) / (1 - y / N) := by
      rw [eq_div_iff hpos.ne']; linear_combination hu'
    rw [this, abs_div, abs_of_pos hpos, div_le_iff₀ hpos, abs_mul,
      abs_of_nonneg (div_nonneg hy0 hN.le)]
    nlinarith [mul_nonneg (abs_nonneg (y * c)) (div_nonneg hy0 hN.le)]
  obtain ⟨b1, b2⟩ := one_sub_exp_bounds hu2
  have hhi0 : 0 ≤ hi := hy0.trans hy
  have hyN' : y / N ≤ hi / N := div_le_div_of_nonneg_right hy hN.le
  have hγ1 : 2 * u ^ 2 ≤ 8 * hi ^ 2 * c ^ 2 := by
    have h1 : u ^ 2 ≤ (2 * (hi * |c|)) ^ 2 := by
      rw [← sq_abs u]
      exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
    have h2 : (2 * (hi * |c|)) ^ 2 = 4 * hi ^ 2 * c ^ 2 := by
      rw [mul_pow, mul_pow, sq_abs]; ring
    linarith
  have hγ2 : |u - y * c| ≤ 2 * hi ^ 2 * |c| / N := by
    refine hdiff.trans ?_
    have h1 : 2 * |y * c| * (y / N) ≤ 2 * (hi * |c|) * (hi / N) :=
      mul_le_mul (by linarith) hyN' (div_nonneg hy0 hN.le)
        (by have := abs_nonneg c; positivity)
    refine h1.trans (le_of_eq ?_)
    field_simp
  obtain ⟨d1, d2⟩ := abs_le.mp hγ2
  rw [e1]
  have hnear : ENear (8 * hi ^ 2 * c ^ 2 + 2 * hi ^ 2 * |c| / N) (1 - u) (exp (-(y * c))) := by
    constructor
    · rw [← exp_add]
      exact le_trans (exp_le_exp.mpr (by linarith)) b1
    · rw [← exp_add]
      exact le_trans b2 (exp_le_exp.mpr (by nlinarith [sq_nonneg (hi * c)]))
  exact hnear.const_mul hpos.le

theorem Hw_add_single_ratio {d : ℕ} (s t : Fin n → ℕ) (a b : Fin n) (hn : 0 < n) (hd : 0 < d) :
    Hw n d (s + Pi.single b 1) t = Hw n d (s + Pi.single a 1) t
      * (exp (-((s b : ℝ) * ((sig d t - n * d) / ((n : ℝ) * d) ^ 2)))
        / exp (-((s a : ℝ) * ((sig d t - n * d) / ((n : ℝ) * d) ^ 2)))) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hd' : (d : ℝ) ≠ 0 := by positivity
  unfold Hw
  rw [← exp_sub, ← exp_add, sig_add_single, sig_add_single]
  congr 1
  field_simp
  ring

/-- The adjacency inequality of the ratio comparison, for a move in the first sequence. -/
theorem adj_ineq {lo hi d : ℕ} {θ ζ η : ℝ} (S : StepHyp n lo hi θ ζ) (hη : 0 ≤ η)
    (hθη : θ * exp η ≤ 1 / 2) (hY : CloseY n lo hi η) {s t : Fin n → ℕ} {a b : Fin n}
    (hab : a ≠ b) (hsa : InBox lo hi (s + Pi.single a 1)) (hsb : InBox lo hi (s + Pi.single b 1))
    (ht : InBox lo hi t) (hbal : ∑ c, s c + 1 = ∑ c, t c) (hd : 0 < d)
    (htd : ∑ c, t c = n * d) (hhin : 2 * hi ≤ n)
    (hc : (hi : ℝ) * |(sig d t - n * d) / ((n : ℝ) * d) ^ 2| ≤ 1 / 4) :
    (degCount (s + Pi.single a 1) t : ℝ) * (binW (s + Pi.single b 1) t * Hw n d (s + Pi.single b 1) t)
      ≤ exp (8 * θ * (exp η - 1) + 2 * (8 * (hi : ℝ) ^ 2 * ((sig d t - n * d) / ((n : ℝ) * d) ^ 2) ^ 2
          + 2 * (hi : ℝ) ^ 2 * |(sig d t - n * d) / ((n : ℝ) * d) ^ 2| / n))
        * ((binW (s + Pi.single a 1) t * Hw n d (s + Pi.single a 1) t)
          * degCount (s + Pi.single b 1) t) := by
  have hn0 : 0 < n := Fin.pos a
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn0
  set c : ℝ := (sig d t - n * d) / ((n : ℝ) * d) ^ 2 with hcdef
  set γ : ℝ := 8 * (hi : ℝ) ^ 2 * c ^ 2 + 2 * (hi : ℝ) ^ 2 * |c| / n with hγ
  have hκ : kap t = 1 / n + c := kap_eq hn0 hd htd
  have hrn := ratio_near S hη hθη hY hab hsa hsb ht hbal
  rw [hκ] at hrn
  have hbala : ∑ c, (s + Pi.single a 1 : Fin n → ℕ) c = ∑ c, t c := by rw [sum_add_single]; exact hbal
  have hNa := degCount_ne_zero_of_inBox S.hlh S.hn S.hbig hsa ht hbala
  have hNa' : (0 : ℝ) < degCount (s + Pi.single a 1) t := by
    exact_mod_cast Nat.pos_of_ne_zero hNa
  -- sizes
  have hxle : s a ≤ hi := by have := (hsb a).2; simpa [hab] using this
  have hyle : s b ≤ hi := by have := (hsa b).2; simpa [Ne.symm hab] using this
  have hx : (s a : ℝ) ≤ hi := by exact_mod_cast hxle
  have hy : (s b : ℝ) ≤ hi := by exact_mod_cast hyle
  have hhin' : 2 * (hi : ℝ) ≤ n := by exact_mod_cast hhin
  have hxn : (s a : ℝ) / n ≤ 1 / 2 := by rw [div_le_iff₀ hnr]; linarith
  have hyn : (s b : ℝ) / n ≤ 1 / 2 := by rw [div_le_iff₀ hnr]; linarith
  have nx := one_sub_kap_near hnr (Nat.cast_nonneg (s a)) hx hxn hc
  have ny := one_sub_kap_near hnr (Nat.cast_nonneg (s b)) hy hyn hc
  have hAx : 0 < (1 - (s a : ℝ) / n) * exp (-((s a : ℝ) * c)) :=
    mul_pos (by linarith) (exp_pos _)
  have hAy : 0 < (1 - (s b : ℝ) / n) * exp (-((s b : ℝ) * c)) :=
    mul_pos (by linarith) (exp_pos _)
  have hsa1 : (0 : ℝ) < (s a : ℝ) + 1 := by positivity
  have hsb1 : (0 : ℝ) < (s b : ℝ) + 1 := by positivity
  have h2 := (ny.const_mul hsa1.le).div (nx.const_mul hsb1.le) (mul_pos hsa1 hAy).le
    (mul_pos hsb1 hAx)
  have h3 := hrn.trans h2
  have hlow := h3.1
  -- the ratio of the weights
  have hB : (binW (s + Pi.single b 1) t : ℝ) = binW (s + Pi.single a 1) t
      * (((s a : ℝ) + 1) * (n - s b) / (((s b : ℝ) + 1) * (n - s a))) := by
    have h := congrArg (Nat.cast : ℕ → ℝ) (binW_ratio s t hab)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_sub (by omega : s a ≤ n), Nat.cast_sub (by omega : s b ≤ n)] at h
    push_cast at h
    have h1 : ((s b : ℝ) + 1) * (n - s a) ≠ 0 := (mul_pos hsb1 (by linarith)).ne'
    rw [mul_div_assoc', eq_div_iff h1]; exact h
  have hH := Hw_add_single_ratio (d := d) s t a b hn0 hd
  rw [← hcdef] at hH
  have hL : ((s a : ℝ) + 1) * ((1 - (s b : ℝ) / n) * exp (-((s b : ℝ) * c)))
        / (((s b : ℝ) + 1) * ((1 - (s a : ℝ) / n) * exp (-((s a : ℝ) * c))))
      = (((s a : ℝ) + 1) * (n - s b) / (((s b : ℝ) + 1) * (n - s a)))
        * (exp (-((s b : ℝ) * c)) / exp (-((s a : ℝ) * c))) := by
    have h1 : (n : ℝ) - s a ≠ 0 := by linarith
    have h2 := (exp_pos (-((s a : ℝ) * c))).ne'
    have h3 : (1 : ℝ) - (s a : ℝ) / n ≠ 0 := by linarith
    field_simp
  rw [hL] at hlow
  set Q : ℝ := (((s a : ℝ) + 1) * (n - s b) / (((s b : ℝ) + 1) * (n - s a)))
        * (exp (-((s b : ℝ) * c)) / exp (-((s a : ℝ) * c))) with hQ
  have hΛ : (binW (s + Pi.single b 1) t : ℝ) * Hw n d (s + Pi.single b 1) t
      = (binW (s + Pi.single a 1) t * Hw n d (s + Pi.single a 1) t) * Q := by
    rw [hB, hH, hQ]; ring
  have hΛa : 0 ≤ (binW (s + Pi.single a 1) t : ℝ) * Hw n d (s + Pi.single a 1) t :=
    mul_nonneg (Nat.cast_nonneg _) (exp_pos _).le
  rw [hΛ]
  have hQle : Q ≤ exp (8 * θ * (exp η - 1) + 2 * γ) * ratio s t a b := by
    have e0 : (8 * θ * (exp η - 1) + 2 * γ) = 8 * θ * (exp η - 1) + (γ + γ) := by ring
    rw [e0]
    have h5 := mul_le_mul_of_nonneg_left hlow (exp_pos (8 * θ * (exp η - 1) + (γ + γ))).le
    have e1 : exp (8 * θ * (exp η - 1) + (γ + γ)) * (Q * exp (-(8 * θ * (exp η - 1) + (γ + γ))))
        = Q := by
      rw [mul_comm Q, ← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
    rw [e1] at h5
    exact h5
  have hr : ratio s t a b * degCount (s + Pi.single a 1) t = degCount (s + Pi.single b 1) t := by
    rw [ratio, div_mul_cancel₀ _ hNa'.ne']
  calc (degCount (s + Pi.single a 1) t : ℝ)
        * ((binW (s + Pi.single a 1) t * Hw n d (s + Pi.single a 1) t) * Q)
      ≤ (degCount (s + Pi.single a 1) t : ℝ)
        * ((binW (s + Pi.single a 1) t * Hw n d (s + Pi.single a 1) t)
          * (exp (8 * θ * (exp η - 1) + 2 * γ) * ratio s t a b)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hQle hΛa) hNa'.le
    _ = exp (8 * θ * (exp η - 1) + 2 * γ)
        * ((binW (s + Pi.single a 1) t * Hw n d (s + Pi.single a 1) t)
          * (ratio s t a b * degCount (s + Pi.single a 1) t)) := by ring
    _ = _ := by rw [hr]

end Erdos725Proof
