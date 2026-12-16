/-
Adapted for Lean4Human 6BE8 from https://github.com/MrMineev/erdos725/blob/0f1d00c1d0d34ea2a5dfd5a6c66296522272620c/Erdos725Proof/DegSeqStepY.lean
Upstream proof by Daniel Alex Mineev and Devin (Cognition AI), under Apache-2.0.
This copy adjusts the source for the fixed submission rules.
-/

import Erdos725Proof.DegSeqStep

/-!
# The iteration step for two-path probabilities

`closeY_step`: closeness `ξ₁` of edge probabilities and `ξ₂` of two-path probabilities on the box
`[lo, hi]` give closeness
$2\xi_1+4\theta(e^{\xi_1+\xi_2}-1)+4\theta(e^{\xi_1}-1)+(2hi+1)/(n\,lo)$ of two-path
probabilities on `[lo + 1, hi]`, from the exact identity `pathProb_mul`.
-/

open Finset Real

namespace Erdos725Proof

theorem ENear.of_le_mul {δ y G : ℝ} (hδ : 0 ≤ δ) (hy : 0 ≤ y) (h1 : 1 ≤ G) (h2 : G ≤ exp δ) :
    ENear δ (y * G) y :=
  ⟨(mul_le_of_le_one_right hy (exp_le_one_iff.mpr (by linarith))).trans
      (le_mul_of_one_le_right hy h1), mul_le_mul_of_nonneg_left h2 hy⟩

theorem Y_near {ξ₁ ξ₂ θ Y' Pa Pa' Pb Y pa pa' pb y : ℝ}
    (hrec : Y' * (1 - Pa) = Pa' * (Pb - Y))
    (hPa : ENear ξ₁ Pa pa) (hPa' : ENear ξ₁ Pa' pa') (hPb : ENear ξ₁ Pb pb) (hY : ENear ξ₂ Y y)
    (hξ₁ : 0 ≤ ξ₁) (hξ₂ : 0 ≤ ξ₂) (hpb : 0 < pb) (hy : 0 ≤ y) (hyθ : y / pb ≤ θ)
    (hpa : 0 ≤ pa) (hpaθ : pa ≤ θ) (hpa' : 0 ≤ pa') (hθ : θ * exp (ξ₁ + ξ₂) ≤ 1 / 2) :
    ENear (2 * ξ₁ + 4 * θ * (exp (ξ₁ + ξ₂) - 1) + 4 * θ * (exp ξ₁ - 1)) Y'
      (pa' * pb * (1 - y / pb) / (1 - pa)) := by
  have hθ0 : 0 ≤ θ := hpa.trans hpaθ
  have hθ₁ : θ * exp ξ₁ ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) hθ0).trans hθ
  have hPb0 : 0 < Pb := hPb.pos hpb
  have hq : ENear (ξ₂ + ξ₁) (Y / Pb) (y / pb) := hY.div hPb hy hpb
  rw [add_comm] at hq
  obtain ⟨nq, lq⟩ := hq.one_sub' (by linarith) (div_nonneg hy hpb.le) hyθ hθ
  obtain ⟨na, la⟩ := hPa.one_sub' hξ₁ hpa hpaθ hθ₁
  have hPa0 : 0 < 1 - Pa := na.pos (by linarith)
  have e : Y' = Pa' * Pb * (1 - Y / Pb) / (1 - Pa) := by
    rw [eq_div_iff hPa0.ne', hrec]
    field_simp
  have h1 := ((hPa'.mul hPb hpa' hpb.le).mul nq (mul_nonneg hpa' hpb.le) (by linarith)).div na
    (mul_nonneg (mul_nonneg hpa' hpb.le) (by linarith)) (by linarith)
  rw [e]
  convert h1 using 1
  ring

theorem G_bounds {x T m : ℝ} (hx : 0 ≤ x) (hm : 0 < m) (hu : x * T / m ≤ 1 / 2) :
    1 ≤ (m + 1) / m * ((1 - x * (T - 1) / m) / (1 - x * T / m)) ∧
      (m + 1) / m * ((1 - x * (T - 1) / m) / (1 - x * T / m)) ≤ exp ((2 * x + 1) / m) := by
  have hw : 0 ≤ x / m := div_nonneg hx hm.le
  have e1 : x * (T - 1) / m = x * T / m - x / m := by ring
  have e2 : (m + 1) / m = 1 + 1 / m := by field_simp
  have hd : 0 < 1 - x * T / m := by linarith
  have hA1 : 1 ≤ (1 - x * (T - 1) / m) / (1 - x * T / m) := by
    rw [le_div_iff₀ hd, e1]; linarith
  have hA2 : (1 - x * (T - 1) / m) / (1 - x * T / m) ≤ 1 + 2 * (x / m) := by
    rw [div_le_iff₀ hd, e1]; nlinarith
  have hm1 : 0 ≤ 1 / m := by positivity
  rw [e2]
  constructor
  · nlinarith
  · have h3 : 1 + 1 / m ≤ exp (1 / m) := by linarith [add_one_le_exp (1 / m)]
    have h4 : 1 + 2 * (x / m) ≤ exp (2 * (x / m)) := by linarith [add_one_le_exp (2 * (x / m))]
    have e3 : (2 * x + 1) / m = 1 / m + 2 * (x / m) := by ring
    rw [e3, exp_add]
    exact mul_le_mul h3 (hA2.trans h4) (by linarith) (exp_pos _).le

theorem Y_formula {A B T m : ℝ} (hB : 0 < B) (hT : 0 < T) (hm : 0 < m)
    (_hd : 1 - (A - 1) * T / m ≠ 0) :
    A * (T + 1) / (m + 1) * (B * T / m)
        * (1 - (A - 1) * B * (T * (T - 1)) / m ^ 2 / (B * T / m)) / (1 - (A - 1) * T / m)
      = A * B * ((T + 1) * (T + 1 - 1)) / (m + 1) ^ 2
        * ((m + 1) / m * ((1 - (A - 1) * (T - 1) / m) / (1 - (A - 1) * T / m))) := by
  have e : (A - 1) * B * (T * (T - 1)) / m ^ 2 / (B * T / m) = (A - 1) * (T - 1) / m := by
    field_simp
  have hm1 : m + 1 ≠ 0 := by linarith
  rw [e, add_sub_cancel_right]
  field_simp

variable {n : ℕ}

theorem closeY_step {lo hi : ℕ} {ξ₁ ξ₂ θ : ℝ} (hlo : 1 ≤ lo) (hlh : lo ≤ hi) (hn : hi ≤ n)
    (hbig : 6 * (hi * hi) + 2 < n * lo) (hξ₁ : 0 ≤ ξ₁) (hξ₂ : 0 ≤ ξ₂)
    (hθ : (hi : ℝ) ^ 2 ≤ θ * (n * lo)) (hθ' : θ * exp (ξ₁ + ξ₂) ≤ 1 / 2)
    (hP : CloseP n lo hi ξ₁) (hY : CloseY n lo hi ξ₂) :
    CloseY n (lo + 1) hi (2 * ξ₁ + 4 * θ * (exp (ξ₁ + ξ₂) - 1) + 4 * θ * (exp ξ₁ - 1)
      + (2 * (hi : ℝ) + 1) / (n * lo)) := by
  intro s' t' hs' ht' hbal a v b hab
  have hn0 : 0 < n := Fin.pos a
  have hnlo : (0 : ℝ) < n * lo := by
    have : 0 < n * lo := Nat.mul_pos hn0 hlo
    exact_mod_cast this
  have hθ0 : 0 ≤ θ := by
    by_contra hc
    have : θ * (n * lo) < 0 := mul_neg_of_neg_of_pos (not_le.mp hc) hnlo
    nlinarith [sq_nonneg (hi : ℝ)]
  have hθ2 : θ ≤ 1 / 2 := by nlinarith [one_le_exp (add_nonneg hξ₁ hξ₂)]
  have hs'a : 1 ≤ s' a := le_trans (by omega) (hs' a).1
  have ht'v : 1 ≤ t' v := le_trans (by omega) (ht' v).1
  obtain ⟨s, hs_def⟩ : ∃ s, s = s' - Pi.single a 1 := ⟨_, rfl⟩
  obtain ⟨t, ht_def⟩ : ∃ t, t = t' - Pi.single v 1 := ⟨_, rfl⟩
  have es : s + Pi.single a 1 = s' := hs_def ▸ sub_single_add_single hs'a
  have et : t + Pi.single v 1 = t' := ht_def ▸ sub_single_add_single ht'v
  have hsbox : InBox lo hi s := hs_def ▸ hs'.sub_single a
  have htbox : InBox lo hi t := ht_def ▸ ht'.sub_single v
  have hs'box : InBox lo hi s' := hs'.mono (Nat.le_succ _) le_rfl
  have ht'box : InBox lo hi t' := ht'.mono (Nat.le_succ _) le_rfl
  have hbal0 : ∑ c, s c = ∑ c, t c := by
    have h1 : ∑ c, s c + 1 = ∑ c, s' c := hs_def ▸ sum_sub_single hs'a
    have h2 : ∑ c, t c + 1 = ∑ c, t' c := ht_def ▸ sum_sub_single ht'v
    omega
  have hN : degCount s t ≠ 0 := degCount_ne_zero_of_inBox hlh hn hbig hsbox htbox hbal0
  have hrec := pathProb_mul s t hab v hN
  rw [es, et] at hrec
  -- real parameters
  set m : ℝ := ∑ w, (t w : ℝ) with hm
  have hm_ge : (n : ℝ) * lo ≤ m := by
    have := htbox.sum_ge
    have h' : ((n * lo : ℕ) : ℝ) ≤ ((∑ c, t c : ℕ) : ℝ) := by exact_mod_cast this
    simpa [hm] using h'
  have hm0 : 0 < m := lt_of_lt_of_le hnlo hm_ge
  have hm' : ∑ w, (t' w : ℝ) = m + 1 := by
    have h2 : ∑ c, t c + 1 = ∑ c, t' c := ht_def ▸ sum_sub_single ht'v
    have h' : ((∑ c, t c + 1 : ℕ) : ℝ) = ((∑ c, t' c : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast at h'; rw [hm]; linarith
  have htv' : (t' v : ℝ) = t v + 1 := by
    have : t' v = t v + 1 := by rw [← et]; simp
    exact_mod_cast this
  have hsa' : (s a : ℝ) = (s' a : ℝ) - 1 := by
    have : s' a = s a + 1 := by rw [← es]; simp
    have h' : (s' a : ℝ) = s a + 1 := by exact_mod_cast this
    linarith
  have hsb : s b = s' b := by rw [← es]; simp [Ne.symm hab]
  have hT1 : (1 : ℝ) ≤ t v := by exact_mod_cast hlo.trans (htbox v).1
  have hThi : (t v : ℝ) ≤ hi := by exact_mod_cast (htbox v).2
  have hB0 : (0 : ℝ) < s' b := by
    have : 0 < s' b := lt_of_lt_of_le (by omega) (hs' b).1
    exact_mod_cast this
  have hx0 : (0 : ℝ) ≤ (s' a : ℝ) - 1 := by rw [← hsa']; exact Nat.cast_nonneg _
  have hxhi : (s' a : ℝ) - 1 ≤ hi := by rw [← hsa']; exact_mod_cast (hsbox a).2
  have hhi0 : (0 : ℝ) ≤ hi := Nat.cast_nonneg _
  have hsmall : ∀ x : ℝ, 0 ≤ x → x ≤ hi → ∀ c : ℝ, 0 ≤ c → c ≤ hi → x * c / m ≤ θ := by
    intro x hx0 hx c hc0 hc
    rw [div_le_iff₀ hm0]
    have h1 : x * c ≤ hi * hi := mul_le_mul hx hc hc0 hhi0
    nlinarith
  -- the four closeness statements
  have cPa := hP s t hsbox htbox hbal0 a v
  have cPa' := hP s' t' hs'box ht'box hbal a v
  have cPb := hP s t hsbox htbox hbal0 b v
  have cY := hY s t hsbox htbox hbal0 a v b hab
  have ePa : P0 s t a v = ((s' a : ℝ) - 1) * t v / m := by rw [P0, hsa']
  have ePb : P0 s t b v = (s' b : ℝ) * t v / m := by rw [P0, hsb]
  have eY : Y0 s t a v b = ((s' a : ℝ) - 1) * s' b * ((t v : ℝ) * (t v - 1)) / m ^ 2 := by
    rw [Y0, hsa', hsb]
  have ePa' : P0 s' t' a v = (s' a : ℝ) * (t v + 1) / (m + 1) := by rw [P0, hm', htv']
  rw [ePa] at cPa
  rw [ePb] at cPb
  rw [eY] at cY
  rw [ePa'] at cPa'
  have hpa_le := hsmall _ hx0 hxhi _ (by linarith) hThi
  have hquot : ((s' a : ℝ) - 1) * s' b * ((t v : ℝ) * (t v - 1)) / m ^ 2 / ((s' b : ℝ) * t v / m)
      = ((s' a : ℝ) - 1) * ((t v : ℝ) - 1) / m := by
    have := hB0.ne'
    have : (t v : ℝ) ≠ 0 := by linarith
    field_simp
  have h := Y_near hrec cPa cPa' cPb cY hξ₁ hξ₂ (by positivity)
    (by apply div_nonneg _ (sq_nonneg _)
        exact mul_nonneg (mul_nonneg hx0 hB0.le) (mul_nonneg (by linarith) (by linarith)))
    (by rw [hquot]; exact hsmall _ hx0 hxhi _ (by linarith) (by linarith))
    (div_nonneg (mul_nonneg hx0 (by linarith)) hm0.le) hpa_le
    (by positivity) hθ'
  have hd : 1 - ((s' a : ℝ) - 1) * t v / m ≠ 0 := by linarith
  rw [Y_formula hB0 (by linarith) hm0 hd] at h
  obtain ⟨g1, g2⟩ := G_bounds (T := (t v : ℝ)) hx0 hm0 (by linarith)
  have eY' : Y0 s' t' a v b
      = (s' a : ℝ) * s' b * (((t v : ℝ) + 1) * ((t v : ℝ) + 1 - 1)) / (m + 1) ^ 2 := by
    rw [Y0, hm', htv']
  have hY0nn : 0 ≤ Y0 s' t' a v b := by
    rw [eY']
    exact div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hB0.le)
      (mul_nonneg (by linarith) (by linarith))) (sq_nonneg _)
  rw [← eY'] at h
  have hδ0 : 0 ≤ (2 * ((s' a : ℝ) - 1) + 1) / m := by positivity
  have hG := ENear.of_le_mul hδ0 hY0nn g1 g2
  have hfin := h.trans hG
  refine hfin.mono hY0nn ?_
  have : (2 * ((s' a : ℝ) - 1) + 1) / m ≤ (2 * (hi : ℝ) + 1) / (n * lo) :=
    div_le_div₀ (by positivity) (by linarith) hnlo hm_ge
  linarith

end Erdos725Proof
