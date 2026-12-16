/-
Adapted for Lean4Human 6BE8 from https://github.com/MrMineev/erdos725/blob/0f1d00c1d0d34ea2a5dfd5a6c66296522272620c/Erdos725Proof/DegSeqBase.lean
Upstream proof by Daniel Alex Mineev and Devin (Cognition AI), under Apache-2.0.
This copy adjusts the source for the fixed submission rules.
-/

import Erdos725Proof.DegSeqStepY

/-!
# The starting bounds for the iteration

On a box `[lo, hi]` with `hi ≤ 2 lo` and `6 hi² + 2 < n lo`, edge probabilities are within a
factor `8` of `P0` (`closeP_base`) and two-path probabilities within a factor `256` of `Y0`
(`closeY_base`).
-/

open Finset Real

namespace Erdos725Proof

theorem ENear.of_bounds {c x y : ℝ} (hc : 0 < c) (h1 : y / c ≤ x) (h2 : x ≤ y * c) :
    ENear (log c) x y := by
  refine ⟨?_, ?_⟩
  · rw [exp_neg, exp_log hc, ← div_eq_mul_inv]; exact h1
  · rw [exp_log hc]; exact h2

variable {n : ℕ}

theorem pathProb_nonneg (s t : Fin n → ℕ) (a v b : Fin n) : 0 ≤ pathProb s t a v b := by
  unfold pathProb; positivity

theorem bad_nonneg (s t : Fin n → ℕ) (a b : Fin n) : 0 ≤ bad s t a b := by
  unfold bad
  exact div_nonneg (sum_nonneg fun v _ ↦ pathProb_nonneg _ _ _ _ _) (Nat.cast_nonneg _)

theorem two_mul_pathProb_le {s t : Fin n → ℕ} {Δ : ℕ} (hs : ∀ c, s c ≤ Δ) (ht : ∀ w, t w ≤ Δ)
    (hM : 6 * (Δ * Δ) < ∑ c, s c) {a b : Fin n} (hab : a ≠ b) (v : Fin n) :
    2 * pathProb s t a v b ≤ edgeProb s t a v := by
  unfold pathProb edgeProb
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast two_mul_pathCount_le hs ht hM hab v

theorem sum_edgeProb_col (s t : Fin n → ℕ) (a : Fin n) (h : degCount s t ≠ 0) :
    ∑ v, edgeProb s t a v = s a := by
  have h' : (degCount s t : ℝ) ≠ 0 := by exact_mod_cast h
  simp only [edgeProb]
  rw [← sum_div, div_eq_iff h']
  exact_mod_cast sum_edgeCount_col s t a

theorem bad_le_half {s t : Fin n → ℕ} {Δ : ℕ} (hs : ∀ c, s c ≤ Δ) (ht : ∀ w, t w ≤ Δ)
    (hM : 6 * (Δ * Δ) < ∑ c, s c) {a b : Fin n} (hab : a ≠ b) (h : degCount s t ≠ 0) :
    bad s t a b ≤ 1 / 2 := by
  unfold bad
  rcases Nat.eq_zero_or_pos (s a) with h0 | hpos
  · simp [h0]
  have hpos' : (0 : ℝ) < s a := by exact_mod_cast hpos
  rw [div_le_iff₀ hpos']
  have h1 : 2 * ∑ v, pathProb s t a v b ≤ ∑ v, edgeProb s t a v := by
    rw [mul_sum]; exact sum_le_sum fun v _ ↦ two_mul_pathProb_le hs ht hM hab v
  rw [sum_edgeProb_col s t a h] at h1
  linarith

/-- Upper bound for edge probabilities. -/
theorem edgeProb_upper {lo hi : ℕ} (hlo : 1 ≤ lo) (hhi : hi ≤ 2 * lo)
    (hbig : 6 * (hi * hi) + 2 < n * lo) {s t : Fin n → ℕ} (hs : InBox lo hi s)
    (ht : InBox lo hi t) (hbal : ∑ c, s c = ∑ c, t c) (a v : Fin n) :
    edgeProb s t a v ≤ P0 s t a v * 8 ∧ edgeProb s t a v ≤ 1 / 2 := by
  have hM : 6 * (hi * hi) + 2 < ∑ c, s c := lt_of_lt_of_le hbig hs.sum_ge
  have h := edgeProb_le (fun c ↦ (hs c).2) (fun w ↦ (ht w).2) (by omega) a v
  set M : ℝ := ((∑ c, s c : ℕ) : ℝ) with hMdef
  have hM' : 6 * ((hi : ℝ) * hi) + 2 < M := by rw [hMdef]; exact_mod_cast hM
  have hsum : ∑ w, (t w : ℝ) = M := by rw [hMdef, hbal]; push_cast; rfl
  have hhi0 : (0 : ℝ) ≤ (hi : ℝ) * hi := by positivity
  have hd : (0 : ℝ) < M - hi * hi := by linarith
  have hM0 : 0 < M := by linarith
  have hsa : (lo : ℝ) ≤ s a := by exact_mod_cast (hs a).1
  have htv : (lo : ℝ) ≤ t v := by exact_mod_cast (ht v).1
  have hlo' : (1 : ℝ) ≤ lo := by exact_mod_cast hlo
  have hhi' : (hi : ℝ) ≤ 2 * lo := by exact_mod_cast hhi
  have hhi1 : (0 : ℝ) ≤ hi := Nat.cast_nonneg _
  have hprod : (lo : ℝ) * lo ≤ s a * t v := mul_le_mul hsa htv (by linarith) (by linarith)
  have hq : (hi : ℝ) * hi ≤ 4 * (lo * lo) := by nlinarith
  constructor
  · refine h.trans ?_
    rw [P0, hsum, div_mul_eq_mul_div, div_le_div_iff₀ hd hM0]
    nlinarith
  · refine h.trans ?_
    rw [div_le_iff₀ hd]; linarith

theorem closeP_base {lo hi : ℕ} (hlo : 1 ≤ lo) (hlh : lo ≤ hi) (hhi : hi ≤ 2 * lo) (hn : hi ≤ n)
    (hbig : 6 * (hi * hi) + 2 < n * lo) : CloseP n (lo + 1) hi (log 8) := by
  intro s t' hs ht' hbal a v
  have hs0 : InBox lo hi s := hs.mono (Nat.le_succ _) le_rfl
  have ht0 : InBox lo hi t' := ht'.mono (Nat.le_succ _) le_rfl
  refine ENear.of_bounds (by norm_num) ?_ (edgeProb_upper hlo hhi hbig hs0 ht0 hbal a v).1
  have ht'v : 1 ≤ t' v := le_trans (by omega) (ht' v).1
  obtain ⟨t, ht_def⟩ : ∃ t, t = t' - Pi.single v 1 := ⟨_, rfl⟩
  have et : t + Pi.single v 1 = t' := ht_def ▸ sub_single_add_single ht'v
  have hs1 : ∀ b, 1 ≤ s b := fun b ↦ le_trans (by omega) (hs b).1
  have hsbox : ∀ b, InBox lo hi (s - Pi.single b 1) := fun b ↦ hs.sub_single b
  have htbox : InBox lo hi t := ht_def ▸ ht'.sub_single v
  have hsum_t : ∑ c, t c + 1 = ∑ c, t' c := ht_def ▸ sum_sub_single ht'v
  have hbalb : ∀ b, ∑ c, (s - Pi.single b 1 : Fin n → ℕ) c = ∑ c, t c := fun b ↦ by
    have := sum_sub_single (hs1 b); omega
  have hN : ∀ b, degCount (s - Pi.single b 1) t ≠ 0 := fun b ↦
    degCount_ne_zero_of_inBox hlh hn hbig (hsbox b) htbox (hbalb b)
  have hN' : degCount s (t + Pi.single v 1) ≠ 0 := by
    rw [et]; exact degCount_ne_zero_of_inBox hlh hn hbig hs0 ht0 hbal
  have hrec := edge_recursion_real s t a v hs1 hN hN'
  rw [et] at hrec
  have hM6 : ∀ b, 6 * (hi * hi) < ∑ c, (s - Pi.single b 1 : Fin n → ℕ) c := fun b ↦ by
    have := (hsbox b).sum_ge; omega
  have hspos : ∀ b, (0 : ℝ) < s b := fun b ↦ by exact_mod_cast hs1 b
  have hcast_ne : ∀ b c, c ≠ b → (s - Pi.single b 1 : Fin n → ℕ) c = s c := fun b c hc ↦ by
    simp [hc]
  -- each term of the sum is at most `2 s_b / s_a`
  have hterm : ∀ b, (degCount (s - Pi.single b 1) t : ℝ) / degCount (s - Pi.single a 1) t
        * (1 - edgeProb (s - Pi.single b 1) t b v) ≤ 2 * (s b : ℝ) / s a := by
    intro b
    have hρ0 : (0 : ℝ) ≤ (degCount (s - Pi.single b 1) t : ℝ) / degCount (s - Pi.single a 1) t := by
      positivity
    have hρ : (degCount (s - Pi.single b 1) t : ℝ) / degCount (s - Pi.single a 1) t
        ≤ 2 * (s b : ℝ) / s a := by
      by_cases hba : b = a
      · subst hba
        have hNb : (degCount (s - Pi.single b 1) t : ℝ) ≠ 0 := by exact_mod_cast hN b
        rw [div_self hNb, le_div_iff₀ (hspos b)]; linarith
      · have hq := degCount_ratio_sub s t (Ne.symm hba) (hs1 a) (hs1 b) (hN a) (hN b)
        have hb1 := bad_le_half (fun c ↦ ((hsbox b) c).2) (fun w ↦ (htbox w).2) (hM6 b)
          (Ne.symm hba) (hN b)
        have hb2 := bad_nonneg (s - Pi.single a 1) t b a
        rw [le_div_iff₀ (hspos a)]
        nlinarith [hspos a, hspos b]
    calc _ ≤ (degCount (s - Pi.single b 1) t : ℝ) / degCount (s - Pi.single a 1) t * 1 :=
          mul_le_mul_of_nonneg_left (by linarith [edgeProb_nonneg (s - Pi.single b 1) t b v]) hρ0
      _ ≤ 2 * (s b : ℝ) / s a := by rw [mul_one]; exact hρ
  have hS := sum_le_sum fun b (_ : b ∈ univ) ↦ hterm b
  -- real parameters
  have hsm : ∑ b, (s b : ℝ) = ∑ w, (t' w : ℝ) := by exact_mod_cast hbal
  have hm0 : 0 < ∑ w, (t' w : ℝ) := by
    rw [← hsm]; exact sum_pos (fun b _ ↦ hspos b) ⟨a, mem_univ a⟩
  rw [← sum_div, ← mul_sum, hsm] at hS
  have hPa := (edgeProb_upper hlo hhi hbig (hsbox a) htbox (hbalb a) a v).2
  have htv' : (t' v : ℝ) = t v + 1 := by
    have : t' v = t v + 1 := by rw [← et]; simp
    exact_mod_cast this
  have hP'0 := edgeProb_nonneg s t' a v
  have h1 : ((t v : ℝ) + 1) * (1 / 2) ≤ edgeProb s t' a v * (2 * (∑ w, (t' w : ℝ)) / s a) := by
    calc ((t v : ℝ) + 1) * (1 / 2)
        ≤ ((t v : ℝ) + 1) * (1 - edgeProb (s - Pi.single a 1) t a v) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := hrec
      _ ≤ _ := mul_le_mul_of_nonneg_left hS hP'0
  have h1' : ((t v : ℝ) + 1) * (1 / 2) * s a ≤ edgeProb s t' a v * (2 * (∑ w, (t' w : ℝ))) := by
    have := mul_le_mul_of_nonneg_right h1 (hspos a).le
    rwa [mul_assoc (edgeProb s t' a v), div_mul_cancel₀ _ (hspos a).ne'] at this
  rw [P0, htv', div_le_iff₀ (by norm_num), div_le_iff₀ hm0]
  nlinarith

/-- The real-variable part of the base bound for two-paths. -/
theorem Y_base_aux {Y' Pa Pa' Pb Y pa' pb y0 g : ℝ} (hrec : Y' * (1 - Pa) = Pa' * (Pb - Y))
    (hY : 0 ≤ Y) (hY2 : 2 * Y ≤ Pb) (hPa0 : 0 ≤ Pa) (hPa : Pa ≤ 1 / 2)
    (hPa'l : pa' / 8 ≤ Pa') (hPa'u : Pa' ≤ pa' * 8) (hPbl : pb / 8 ≤ Pb) (hPbu : Pb ≤ pb * 8)
    (hpa' : 0 ≤ pa') (hpb : 0 ≤ pb) (he : pa' * pb = y0 * g) (hy0 : 0 ≤ y0) (hg1 : 1 ≤ g)
    (hg2 : g ≤ 2) : y0 / 256 ≤ Y' ∧ Y' ≤ y0 * 256 := by
  have hPa'0 : 0 ≤ Pa' := le_trans (by positivity) hPa'l
  have hPb0 : 0 ≤ Pb := le_trans (by positivity) hPbl
  have hY'0 : 0 ≤ Y' := by
    have : 0 ≤ Y' * (1 - Pa) := by rw [hrec]; exact mul_nonneg hPa'0 (by linarith)
    by_contra hc
    nlinarith
  have hpp : pa' * pb / 64 ≤ Pa' * Pb := by
    have := mul_le_mul hPa'l hPbl (by positivity) hPa'0
    linarith
  have hpp' : Pa' * Pb ≤ pa' * pb * 64 := by
    have := mul_le_mul hPa'u hPbu hPb0 (by positivity)
    linarith
  have hl : Pa' * Pb / 2 ≤ Y' := by
    have : Pa' * (Pb / 2) ≤ Pa' * (Pb - Y) := mul_le_mul_of_nonneg_left (by linarith) hPa'0
    nlinarith
  have hu : Y' ≤ 2 * (Pa' * Pb) := by
    have : Pa' * (Pb - Y) ≤ Pa' * Pb := mul_le_mul_of_nonneg_left (by linarith) hPa'0
    nlinarith
  have hy0g : y0 ≤ y0 * g := le_mul_of_one_le_right hy0 hg1
  have hy0g' : y0 * g ≤ y0 * 2 := mul_le_mul_of_nonneg_left hg2 hy0
  constructor <;> linarith

theorem closeY_base {lo hi : ℕ} (hlo : 1 ≤ lo) (hlh : lo ≤ hi) (hhi : hi ≤ 2 * lo) (hn : hi ≤ n)
    (hbig : 6 * (hi * hi) + 2 < n * lo) : CloseY n (lo + 2) hi (log 256) := by
  intro s' t' hs' ht' hbal a v b hab
  have hPbase := closeP_base hlo hlh hhi hn hbig
  have hs'a : 1 ≤ s' a := le_trans (by omega) (hs' a).1
  have ht'v : 1 ≤ t' v := le_trans (by omega) (ht' v).1
  obtain ⟨s, hs_def⟩ : ∃ s, s = s' - Pi.single a 1 := ⟨_, rfl⟩
  obtain ⟨t, ht_def⟩ : ∃ t, t = t' - Pi.single v 1 := ⟨_, rfl⟩
  have es : s + Pi.single a 1 = s' := hs_def ▸ sub_single_add_single hs'a
  have et : t + Pi.single v 1 = t' := ht_def ▸ sub_single_add_single ht'v
  have hsbox : InBox (lo + 1) hi s := hs_def ▸ hs'.sub_single a
  have htbox : InBox (lo + 1) hi t := ht_def ▸ ht'.sub_single v
  have hs'box : InBox (lo + 1) hi s' := hs'.mono (Nat.le_succ _) le_rfl
  have ht'box : InBox (lo + 1) hi t' := ht'.mono (Nat.le_succ _) le_rfl
  have hsbox0 : InBox lo hi s := hsbox.mono (Nat.le_succ _) le_rfl
  have htbox0 : InBox lo hi t := htbox.mono (Nat.le_succ _) le_rfl
  have hbal0 : ∑ c, s c = ∑ c, t c := by
    have h1 : ∑ c, s c + 1 = ∑ c, s' c := hs_def ▸ sum_sub_single hs'a
    have h2 : ∑ c, t c + 1 = ∑ c, t' c := ht_def ▸ sum_sub_single ht'v
    omega
  have hN : degCount s t ≠ 0 := degCount_ne_zero_of_inBox hlh hn hbig hsbox0 htbox0 hbal0
  have hrec := pathProb_mul s t hab v hN
  rw [es, et] at hrec
  have hM6 : 6 * (hi * hi) < ∑ c, s c := by have := hsbox0.sum_ge; omega
  have hY2 : 2 * pathProb s t a v b ≤ edgeProb s t b v := by
    have := two_mul_pathProb_le (fun c ↦ (hsbox0 c).2) (fun w ↦ (htbox0 w).2) hM6 (Ne.symm hab) v
    unfold pathProb at this ⊢
    rwa [pathCount_comm] at this
  have hPa := (edgeProb_upper hlo hhi hbig hsbox0 htbox0 hbal0 a v).2
  have cPa' := hPbase s' t' hs'box ht'box hbal a v
  have cPb := hPbase s t hsbox htbox hbal0 b v
  have e8 : exp (log 8) = 8 := exp_log (by norm_num)
  have e8' : exp (-log 8) = 1 / 8 := by rw [exp_neg, e8]; norm_num
  -- real parameters
  set m : ℝ := ∑ w, (t w : ℝ) with hm
  have hT1 : (1 : ℝ) ≤ t v := by exact_mod_cast hlo.trans (htbox0 v).1
  have hm0 : 0 < m := by
    rw [hm]; refine sum_pos (fun w _ ↦ ?_) ⟨v, mem_univ v⟩
    have : 0 < t w := lt_of_lt_of_le (by omega) (htbox0 w).1
    exact_mod_cast this
  have hm1 : 1 ≤ m := by
    rw [hm]
    exact hT1.trans (single_le_sum (f := fun w ↦ (t w : ℝ)) (fun w _ ↦ Nat.cast_nonneg _)
      (mem_univ v))
  have hm' : ∑ w, (t' w : ℝ) = m + 1 := by
    have h2 : ∑ c, t c + 1 = ∑ c, t' c := ht_def ▸ sum_sub_single ht'v
    have h' : ((∑ c, t c + 1 : ℕ) : ℝ) = ((∑ c, t' c : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast at h'; rw [hm]; linarith
  have htv' : (t' v : ℝ) = t v + 1 := by
    have : t' v = t v + 1 := by rw [← et]; simp
    exact_mod_cast this
  have hsb : s b = s' b := by rw [← es]; simp [Ne.symm hab]
  have he : P0 s' t' a v * P0 s t b v = Y0 s' t' a v b * ((m + 1) / m) := by
    rw [P0, P0, Y0, hm', htv', hsb, ← hm]
    have : m + 1 ≠ 0 := by linarith
    field_simp
    ring
  have hY0nn : 0 ≤ Y0 s' t' a v b := by
    rw [Y0, htv']
    exact div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (mul_nonneg (by linarith) (by linarith))) (sq_nonneg _)
  have hg1 : 1 ≤ (m + 1) / m := by rw [le_div_iff₀ hm0]; linarith
  have hg2 : (m + 1) / m ≤ 2 := by rw [div_le_iff₀ hm0]; linarith
  have hp1 : 0 ≤ P0 s' t' a v := by rw [P0]; positivity
  have hp2 : 0 ≤ P0 s t b v := by rw [P0]; positivity
  obtain ⟨l, u⟩ := Y_base_aux hrec (pathProb_nonneg _ _ _ _ _) hY2 (edgeProb_nonneg _ _ _ _) hPa
    (by have := cPa'.1; rw [e8'] at this; linarith) (by have := cPa'.2; rwa [e8] at this)
    (by have := cPb.1; rw [e8'] at this; linarith) (by have := cPb.2; rwa [e8] at this)
    hp1 hp2 he hY0nn hg1 hg2
  exact ENear.of_bounds (by norm_num) l u

end Erdos725Proof
