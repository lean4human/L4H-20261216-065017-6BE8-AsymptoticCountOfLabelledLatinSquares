/-
Adapted for Lean4Human 6BE8 from https://github.com/MrMineev/erdos725/blob/0f1d00c1d0d34ea2a5dfd5a6c66296522272620c/Erdos725Proof/DegSeqStep.lean
Upstream proof by Daniel Alex Mineev and Devin (Cognition AI), under Apache-2.0.
This copy adjusts the source for the fixed submission rules.
-/

import Erdos725Proof.DegSeqStepAux

/-!
# The iteration step for edge probabilities

`closeP_step`: closeness `ξ₁` of edge probabilities and `ξ₂` of two-path probabilities on the box
`[lo, hi]` give closeness $8\theta(e^{\xi_2}-1)+8\theta(e^{\xi_1}-1)+16(hi-lo)(hi-lo+1)/(n\,lo)$
of edge probabilities on `[lo + 1, hi - 1]`. This is the map $\mathcal P(\cdot,\mathcal R(\cdot))$
of Liebenau–Wormald with the approximants `P0`, `Y0` in place of their $\pi$, $Y^*$.
-/

open Finset Real

namespace Erdos725Proof

variable {n : ℕ}

theorem ENear.one_sub' {ξ θ x y : ℝ} (h : ENear ξ x y) (hξ : 0 ≤ ξ) (hy : 0 ≤ y) (hyθ : y ≤ θ)
    (hθ : θ * exp ξ ≤ 1 / 2) : ENear (4 * θ * (exp ξ - 1)) (1 - x) (1 - y) ∧ 1 / 2 ≤ 1 - y := by
  have hE : 1 ≤ exp ξ := one_le_exp hξ
  have hθ0 : 0 ≤ θ := hy.trans hyθ
  have hy2 : y ≤ 1 / 2 := by nlinarith
  have hx2 : x ≤ 1 / 2 := h.2.trans ((mul_le_mul_of_nonneg_right hyθ (exp_pos _).le).trans hθ)
  refine ⟨(h.one_sub hξ hy hx2 hy2).mono (by linarith) ?_, by linarith⟩
  exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)

/-- One term of the edge recursion. -/
theorem U_near {ξ₁ ξ₂ θ q A B P sa sb yA yB yP : ℝ} (hq : q * (sa * (1 - B)) = sb * (1 - A))
    (hA : ENear ξ₂ A yA) (hB : ENear ξ₂ B yB) (hP : ENear ξ₁ P yP) (hξ₁ : 0 ≤ ξ₁) (hξ₂ : 0 ≤ ξ₂)
    (hyA : 0 ≤ yA) (hyA' : yA ≤ θ) (hyB : 0 ≤ yB) (hyB' : yB ≤ θ) (hyP : 0 ≤ yP) (hyP' : yP ≤ θ)
    (hθ₁ : θ * exp ξ₁ ≤ 1 / 2) (hθ₂ : θ * exp ξ₂ ≤ 1 / 2) (hsa : 0 < sa) (hsb : 0 ≤ sb) :
    ENear (8 * θ * (exp ξ₂ - 1) + 4 * θ * (exp ξ₁ - 1)) (q * (1 - P))
      (sb * (1 - yA) * (1 - yP) / (sa * (1 - yB))) := by
  obtain ⟨nA, lA⟩ := hA.one_sub' hξ₂ hyA hyA' hθ₂
  obtain ⟨nB, lB⟩ := hB.one_sub' hξ₂ hyB hyB' hθ₂
  obtain ⟨nP, lP⟩ := hP.one_sub' hξ₁ hyP hyP' hθ₁
  have hB0 : 0 < 1 - B := nB.pos (by linarith)
  have hqe : q = sb * (1 - A) / (sa * (1 - B)) := by
    rw [eq_div_iff (mul_pos hsa hB0).ne']; exact hq
  have h1 : ENear (4 * θ * (exp ξ₂ - 1)) (sb * (1 - A)) (sb * (1 - yA)) := nA.const_mul hsb
  have h2 : ENear (4 * θ * (exp ξ₂ - 1)) (sa * (1 - B)) (sa * (1 - yB)) := nB.const_mul hsa.le
  have h3 := h1.div h2 (mul_nonneg hsb (by linarith)) (mul_pos hsa (by linarith))
  have h4 := h3.mul nP (div_nonneg (mul_nonneg hsb (by linarith))
    (mul_pos hsa (by linarith : (0 : ℝ) < 1 - yB)).le) (by linarith)
  rw [hqe]
  convert h4 using 1
  · ring
  · ring

/-- Estimate one term of the edge recursion, treating the diagonal term separately. -/
private theorem edge_recursion_term {s t : Fin n → ℕ} {a b v : Fin n}
    {ξ₁ ξ₂ θ K τ : ℝ} (hθ0 : 0 ≤ θ) (hξ₁ : 0 ≤ ξ₁) (hξ₂ : 0 ≤ ξ₂)
    (hθ₁ : θ * exp ξ₁ ≤ 1 / 2) (hθ₂ : θ * exp ξ₂ ≤ 1 / 2)
    (hs1 : ∀ c, 1 ≤ s c) (hN : ∀ c, degCount (s - Pi.single c 1) t ≠ 0)
    (hspos : ∀ c, (0 : ℝ) < s c) (hsx0 : ∀ c, (0 : ℝ) ≤ (s c : ℝ) - 1)
    (hK0 : 0 ≤ K) (hτ0 : 0 ≤ τ)
    (hKb : ∀ c, ((s c : ℝ) - 1) * K ≤ θ) (hτb : ∀ c, ((s c : ℝ) - 1) * τ ≤ θ)
    (hPb : ∀ c, ENear ξ₁ (edgeProb (s - Pi.single c 1) t c v) (((s c : ℝ) - 1) * τ))
    (hbad : ∀ c e, c ≠ e →
      ENear ξ₂ (bad (s - Pi.single c 1) t e c) (((s c : ℝ) - 1) * K)) :
    ENear (8 * θ * (exp ξ₂ - 1) + 4 * θ * (exp ξ₁ - 1))
      ((degCount (s - Pi.single b 1) t : ℝ) / degCount (s - Pi.single a 1) t
        * (1 - edgeProb (s - Pi.single b 1) t b v))
      ((1 - ((s a : ℝ) - 1) * K) / s a
        * ((s b : ℝ) * ((1 - ((s b : ℝ) - 1) * τ) / (1 - ((s b : ℝ) - 1) * K)))) := by
  set E : ℝ := 8 * θ * (exp ξ₂ - 1) + 4 * θ * (exp ξ₁ - 1) with hE
  have hxK := hKb b
  have hxτ := hτb b
  have haK := hKb a
  have hθ2 : θ ≤ 1 / 2 := by nlinarith [one_le_exp hξ₁]
  by_cases hba : b = a
  · subst hba
    have hNb : (degCount (s - Pi.single b 1) t : ℝ) ≠ 0 := by exact_mod_cast hN b
    rw [div_self hNb, one_mul]
    obtain ⟨nP, lP⟩ := (hPb b).one_sub' hξ₁ (mul_nonneg (hsx0 b) hτ0) hxτ hθ₁
    have h0 : (1 - ((s b : ℝ) - 1) * K) / s b
        * ((s b : ℝ) * ((1 - ((s b : ℝ) - 1) * τ) / (1 - ((s b : ℝ) - 1) * K)))
        = 1 - ((s b : ℝ) - 1) * τ := by
      have h1 : (1 - ((s b : ℝ) - 1) * K) ≠ 0 := by linarith
      have h2 := (hspos b).ne'
      field_simp
    rw [h0]
    refine nP.mono (by linarith) ?_
    rw [hE]
    have := one_le_exp hξ₂
    nlinarith [mul_nonneg hθ0 (by linarith : (0 : ℝ) ≤ exp ξ₂ - 1)]
  · have hq := degCount_ratio_sub s t (Ne.symm hba) (hs1 a) (hs1 b) (hN a) (hN b)
    have h := U_near hq (hbad a b (Ne.symm hba)) (hbad b a hba) (hPb b) hξ₁ hξ₂
      (mul_nonneg (hsx0 a) hK0) haK (mul_nonneg (hsx0 b) hK0) hxK (mul_nonneg (hsx0 b) hτ0) hxτ
      hθ₁ hθ₂ (hspos a) (hspos b).le
    convert h using 1
    have h1 : (1 - ((s b : ℝ) - 1) * K) ≠ 0 := by linarith
    have h2 := (hspos a).ne'
    field_simp

theorem closeP_step {lo hi : ℕ} {ξ₁ ξ₂ θ : ℝ} (hlo : 1 ≤ lo) (hlh : lo ≤ hi) (hn : hi ≤ n)
    (hbig : 6 * (hi * hi) + 2 < n * lo) (hξ₁ : 0 ≤ ξ₁) (hξ₂ : 0 ≤ ξ₂)
    (hθ : (hi : ℝ) ^ 2 ≤ θ * (n * lo)) (hθ₁ : θ * exp ξ₁ ≤ 1 / 2) (hθ₂ : θ * exp ξ₂ ≤ 1 / 2)
    (hz : 16 * ((hi : ℝ) - lo) * ((hi : ℝ) - lo + 1) ≤ n * lo)
    (hP : CloseP n lo hi ξ₁) (hY : CloseY n lo hi ξ₂) :
    CloseP n (lo + 1) (hi - 1) (8 * θ * (exp ξ₂ - 1) + 8 * θ * (exp ξ₁ - 1)
      + 16 * ((hi : ℝ) - lo) * ((hi : ℝ) - lo + 1) / (n * lo)) := by
  intro s t' hs ht' hbal a v
  have hn0 : 0 < n := Fin.pos a
  have hnlo : (0 : ℝ) < n * lo := by
    have : 0 < n * lo := Nat.mul_pos hn0 hlo
    exact_mod_cast this
  have hθ0 : 0 ≤ θ := by
    by_contra hc
    have : θ * (n * lo) < 0 := mul_neg_of_neg_of_pos (not_le.mp hc) hnlo
    nlinarith [sq_nonneg (hi : ℝ)]
  -- the pair below
  have ht'v : 1 ≤ t' v := le_trans (by omega) (ht' v).1
  obtain ⟨t, ht_def⟩ : ∃ t, t = t' - Pi.single v 1 := ⟨_, rfl⟩
  have et : t + Pi.single v 1 = t' := ht_def ▸ sub_single_add_single ht'v
  have hs1 : ∀ b, 1 ≤ s b := fun b ↦ le_trans (by omega) (hs b).1
  have hsbox : ∀ b, InBox lo hi (s - Pi.single b 1) := fun b ↦
    (hs.mono le_rfl (Nat.sub_le _ _)).sub_single b
  have htbox : InBox lo hi t := ht_def ▸ (ht'.mono le_rfl (Nat.sub_le _ _)).sub_single v
  have hsum_t : ∑ c, t c + 1 = ∑ c, t' c := ht_def ▸ sum_sub_single ht'v
  have hbalb : ∀ b, ∑ c, (s - Pi.single b 1 : Fin n → ℕ) c = ∑ c, t c := fun b ↦ by
    have := sum_sub_single (hs1 b); omega
  have hN : ∀ b, degCount (s - Pi.single b 1) t ≠ 0 := fun b ↦
    degCount_ne_zero_of_inBox hlh hn hbig (hsbox b) htbox (hbalb b)
  have hN' : degCount s (t + Pi.single v 1) ≠ 0 := by
    rw [et]
    exact degCount_ne_zero_of_inBox hlh hn hbig (hs.mono (Nat.le_succ _) (Nat.sub_le _ _))
      (ht'.mono (Nat.le_succ _) (Nat.sub_le _ _)) hbal
  have hrec := edge_recursion_real s t a v hs1 hN hN'
  rw [et] at hrec
  -- real parameters
  set m : ℝ := ∑ w, (t w : ℝ) with hm
  have hm_ge : (n : ℝ) * lo ≤ m := by
    have := htbox.sum_ge
    have h' : ((n * lo : ℕ) : ℝ) ≤ ((∑ c, t c : ℕ) : ℝ) := by exact_mod_cast this
    simpa [hm] using h'
  have hm0 : 0 < m := lt_of_lt_of_le hnlo hm_ge
  have hm' : ∑ w, (t' w : ℝ) = m + 1 := by
    have h' : ((∑ c, t c + 1 : ℕ) : ℝ) = ((∑ c, t' c : ℕ) : ℝ) := by exact_mod_cast hsum_t
    push_cast at h'; rw [hm]; linarith
  have hsm : ∑ b, (s b : ℝ) = m + 1 := by
    rw [← hm']; exact_mod_cast hbal
  have htv' : (t' v : ℝ) = t v + 1 := by
    have : t' v = t v + 1 := by rw [← et]; simp
    exact_mod_cast this
  set τ : ℝ := (t v : ℝ) / m with hτ
  set K : ℝ := kap t with hK
  have hhi0 : (0 : ℝ) ≤ hi := Nat.cast_nonneg _
  have htle : ∀ w, (t w : ℝ) ≤ hi := fun w ↦ by exact_mod_cast (htbox w).2
  have htge : ∀ w, (1 : ℝ) ≤ t w := fun w ↦ by exact_mod_cast hlo.trans (htbox w).1
  have hτ0 : 0 ≤ τ := div_nonneg (Nat.cast_nonneg _) hm0.le
  have hτle : τ ≤ hi / m := div_le_div_of_nonneg_right (htle v) hm0.le
  have hK0 : 0 ≤ K := by
    rw [hK, kap]
    exact div_nonneg (sum_nonneg fun w _ ↦ mul_nonneg (Nat.cast_nonneg _) (by linarith [htge w]))
      (sq_nonneg _)
  have hKle : K ≤ hi / m := by
    rw [hK, kap, div_le_div_iff₀ (pow_pos hm0 2) hm0]
    have : ∑ w, (t w : ℝ) * ((t w : ℝ) - 1) ≤ hi * m := by
      rw [hm, mul_sum]
      refine sum_le_sum fun w _ ↦ ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (by linarith [htle w]) (Nat.cast_nonneg _)
    calc (∑ w, (t w : ℝ) * ((t w : ℝ) - 1)) * m ≤ hi * m * m :=
          mul_le_mul_of_nonneg_right this hm0.le
      _ = hi * m ^ 2 := by ring
  have hsmall : ∀ x : ℝ, 0 ≤ x → x ≤ hi → ∀ c : ℝ, 0 ≤ c → c ≤ hi / m → x * c ≤ θ := by
    intro x hx0 hx c hc0 hc
    have h1 : x * c ≤ hi * (hi / m) := mul_le_mul hx hc hc0 hhi0
    have h2 : (hi : ℝ) * (hi / m) ≤ θ := by
      rw [← mul_div_assoc, div_le_iff₀ hm0]
      nlinarith
    linarith
  -- the entries of `s`
  have hsx0 : ∀ b, (0 : ℝ) ≤ (s b : ℝ) - 1 := fun b ↦ by
    have : (1 : ℝ) ≤ s b := by exact_mod_cast hs1 b
    linarith
  have hsxle : ∀ b, (s b : ℝ) - 1 ≤ hi := fun b ↦ by
    have : (s b : ℝ) ≤ hi := by exact_mod_cast (hs b).2.trans (Nat.sub_le _ _)
    linarith
  have hspos : ∀ b, (0 : ℝ) < s b := fun b ↦ by exact_mod_cast hs1 b
  have hcast_sub : ∀ b, (((s - Pi.single b 1 : Fin n → ℕ) b : ℕ) : ℝ) = (s b : ℝ) - 1 := fun b ↦ by
    have : (s - Pi.single b 1 : Fin n → ℕ) b + 1 = s b := by simp; exact Nat.sub_add_cancel (hs1 b)
    have h' : (((s - Pi.single b 1 : Fin n → ℕ) b + 1 : ℕ) : ℝ) = s b := by exact_mod_cast this
    push_cast at h'; linarith
  have hcast_ne : ∀ b c, c ≠ b → (s - Pi.single b 1 : Fin n → ℕ) c = s c := fun b c hc ↦ by
    simp [hc]
  -- closeness of the edge probabilities below
  have hPb : ∀ b, ENear ξ₁ (edgeProb (s - Pi.single b 1) t b v) (((s b : ℝ) - 1) * τ) := fun b ↦ by
    have := hP _ t (hsbox b) htbox (hbalb b) b v
    rw [P0, hcast_sub, mul_div_assoc] at this
    exact this
  -- closeness of `bad`
  have hbad : ∀ b c, b ≠ c →
      ENear ξ₂ (bad (s - Pi.single b 1) t c b) (((s b : ℝ) - 1) * K) := fun b c hbc ↦ by
    have h1 : ENear ξ₂ (∑ w, pathProb (s - Pi.single b 1) t c w b)
        (∑ w, Y0 (s - Pi.single b 1) t c w b) :=
      ENear.sum fun w _ ↦ hY _ t (hsbox b) htbox (hbalb b) c w b (Ne.symm hbc)
    rw [sum_Y0, hcast_sub, hcast_ne b c (Ne.symm hbc)] at h1
    have h2 := h1.const_mul (inv_pos.mpr (hspos c)).le
    rw [bad, hcast_ne b c (Ne.symm hbc), div_eq_inv_mul]
    have h3 : ((s b : ℝ) - 1) * K = (s c : ℝ)⁻¹ * ((s c : ℝ) * ((s b : ℝ) - 1) * K) := by
      have := (hspos c).ne'
      field_simp
    rw [h3]; exact h2
  -- the terms
  set E : ℝ := 8 * θ * (exp ξ₂ - 1) + 4 * θ * (exp ξ₁ - 1) with hE
  have hE0 : 0 ≤ E := by
    have := one_le_exp hξ₁; have := one_le_exp hξ₂
    rw [hE]; positivity
  have hterm : ∀ b, ENear E
      ((degCount (s - Pi.single b 1) t : ℝ) / degCount (s - Pi.single a 1) t
        * (1 - edgeProb (s - Pi.single b 1) t b v))
      ((1 - ((s a : ℝ) - 1) * K) / s a
        * ((s b : ℝ) * ((1 - ((s b : ℝ) - 1) * τ) / (1 - ((s b : ℝ) - 1) * K)))) := fun b ↦
    edge_recursion_term (a := a) (b := b) hθ0 hξ₁ hξ₂ hθ₁ hθ₂ hs1 hN hspos hsx0 hK0 hτ0
      (fun c ↦ hsmall _ (hsx0 c) (hsxle c) K hK0 hKle)
      (fun c ↦ hsmall _ (hsx0 c) (hsxle c) τ hτ0 hτle) hPb hbad
  have hsumU := ENear.sum (s := univ) fun b _ ↦ hterm b
  rw [← mul_sum] at hsumU
  -- the fixed point defect
  set D : ℝ := (hi : ℝ) - lo with hD
  have hD0 : 0 ≤ D := by rw [hD]; have : (lo : ℝ) ≤ hi := by exact_mod_cast hlh
                         linarith
  have hKτ : |K - τ| ≤ (D + 1) / m := abs_kap_sub_le htbox v hm0
  have hw := sum_weighted_near (fun b ↦ (s b : ℝ)) (fun b ↦ (s b : ℝ) - 1) (K := K) (τ := τ)
    (D := D) a (fun b ↦ (hspos b).le) (fun b ↦ mul_nonneg (hsx0 b) hK0)
    (fun b ↦ (hsmall _ (hsx0 b) (hsxle b) K hK0 hKle).trans (by nlinarith [one_le_exp hξ₁]))
    (fun b ↦ mul_nonneg (hsx0 b) hτ0)
    (fun b ↦ (hsmall _ (hsx0 b) (hsxle b) τ hτ0 hτle).trans (by nlinarith [one_le_exp hξ₁]))
    (fun b ↦ by
      have h1 : (lo : ℝ) ≤ s b := by exact_mod_cast (Nat.le_succ lo).trans (hs b).1
      have h2 : (s b : ℝ) ≤ hi := by exact_mod_cast (hs b).2.trans (Nat.sub_le _ _)
      have h3 : (lo : ℝ) ≤ s a := by exact_mod_cast (Nat.le_succ lo).trans (hs a).1
      have h4 : (s a : ℝ) ≤ hi := by exact_mod_cast (hs a).2.trans (Nat.sub_le _ _)
      rw [abs_le, hD]; constructor <;> linarith)
  rw [hsm] at hw
  set ga : ℝ := (1 - ((s a : ℝ) - 1) * τ) / (1 - ((s a : ℝ) - 1) * K) with hga
  have haτ := hsmall _ (hsx0 a) (hsxle a) τ hτ0 hτle
  have haK := hsmall _ (hsx0 a) (hsxle a) K hK0 hKle
  have hθ2 : θ ≤ 1 / 2 := by nlinarith [one_le_exp hξ₁]
  have hga0 : 0 < ga := div_pos (by linarith) (by linarith)
  set z : ℝ := 8 * D * ((D + 1) / m) with hz_def
  have hz2 : z ≤ 1 / 2 := by
    rw [hz_def, ← mul_div_assoc, div_le_iff₀ hm0]
    have : 16 * D * (D + 1) ≤ m := by rw [hD]; linarith
    linarith
  have hzle : 2 * z ≤ 16 * D * (D + 1) / (n * lo) := by
    rw [hz_def, ← mul_div_assoc, ← mul_div_assoc]
    have : 2 * (8 * D * (D + 1)) / m ≤ 2 * (8 * D * (D + 1)) / (n * lo) :=
      div_le_div_of_nonneg_left (by positivity) hnlo hm_ge
    calc 2 * (8 * D * (D + 1)) / m ≤ 2 * (8 * D * (D + 1)) / (n * lo) := this
      _ = 16 * D * (D + 1) / (n * lo) := by ring
  have hfix : ENear (2 * z) (∑ b, (s b : ℝ) * ((1 - ((s b : ℝ) - 1) * τ) / (1 - ((s b : ℝ) - 1) * K)))
      ((m + 1) * ga) := by
    refine ENear.of_abs_le (by positivity) hz2 (hw.trans ?_)
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [hz_def]
    exact mul_le_mul_of_nonneg_left hKτ (by positivity)
  have hc0 : 0 ≤ (1 - ((s a : ℝ) - 1) * K) / s a := div_nonneg (by linarith) (hspos a).le
  have hsum2 := hsumU.trans (hfix.const_mul hc0)
  -- the left side
  obtain ⟨nPa, lPa⟩ := (hPb a).one_sub' hξ₁ (mul_nonneg (hsx0 a) hτ0) haτ hθ₁
  have hL := nPa.const_mul (by positivity : (0 : ℝ) ≤ (t v : ℝ) + 1)
  set S : ℝ := ∑ b, (degCount (s - Pi.single b 1) t : ℝ) / degCount (s - Pi.single a 1) t
          * (1 - edgeProb (s - Pi.single b 1) t b v) with hS
  have hS0 : 0 < (1 - ((s a : ℝ) - 1) * K) / s a * ((m + 1) * ga) :=
    mul_pos (div_pos (by linarith) (hspos a)) (mul_pos (by linarith) hga0)
  have hSpos : 0 < S := hsum2.pos hS0
  have hPe : edgeProb s t' a v = ((t v : ℝ) + 1) * (1 - edgeProb (s - Pi.single a 1) t a v) / S := by
    rw [eq_div_iff hSpos.ne']; exact hrec.symm
  have hfin := hL.div hsum2 (mul_nonneg (by positivity) (by linarith)) hS0
  rw [← hPe] at hfin
  have hP0 : ((t v : ℝ) + 1) * (1 - ((s a : ℝ) - 1) * τ)
      / ((1 - ((s a : ℝ) - 1) * K) / s a * ((m + 1) * ga)) = P0 s t' a v := by
    rw [P0, hm', htv', hga]
    have h1 : (1 - ((s a : ℝ) - 1) * K) ≠ 0 := by linarith
    have h2 : (1 - ((s a : ℝ) - 1) * τ) ≠ 0 := by linarith
    have h3 := (hspos a).ne'
    have h4 : m + 1 ≠ 0 := by linarith
    field_simp
  rw [hP0] at hfin
  have hP0nn : 0 ≤ P0 s t' a v := by rw [P0]; positivity
  refine hfin.mono hP0nn ?_
  rw [hE]
  have : (16 : ℝ) * (↑hi - ↑lo) * (↑hi - ↑lo + 1) / (n * lo) = 16 * D * (D + 1) / (n * lo) := by
    rw [hD]
  rw [this]
  linarith
