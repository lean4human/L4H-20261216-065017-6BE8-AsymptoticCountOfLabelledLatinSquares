/-
Adapted for Lean4Human 6BE8 from https://github.com/MrMineev/erdos725/blob/0f1d00c1d0d34ea2a5dfd5a6c66296522272620c/Erdos725Proof/DegSeqIter.lean
Upstream proof by Daniel Alex Mineev and Devin (Cognition AI), under Apache-2.0.
This copy adjusts the source for the fixed submission rules.
-/

import Erdos725Proof.DegSeqBase

/-!
# Iterating the two steps

`StepHyp` collects the size conditions on a box; they are stable under shrinking the box.
`round_first` starts from the base bounds; `round_next` is one further round, turning an error
`η ≤ 1/4` into `104 θ η + 4 ζ`; `iterate` is `k` further rounds.
-/

open Finset Real

namespace Erdos725Proof

variable {n : ℕ}

theorem exp_sub_one_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : exp x - 1 ≤ 2 * x := by
  have h := add_one_le_exp (-x)
  have hpos : 0 < 1 - x := by linarith
  have : exp x ≤ 1 / (1 - x) := by
    rw [le_div_iff₀ hpos]
    have h2 : exp x * exp (-x) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    nlinarith [exp_pos x]
  have h3 : 1 / (1 - x) ≤ 1 + 2 * x := by
    rw [div_le_iff₀ hpos]; nlinarith
  linarith

theorem closeP_of_lt {lo hi : ℕ} (h : hi < lo) (ξ : ℝ) : CloseP n lo hi ξ :=
  fun _ _ hs _ _ a _ ↦ absurd ((hs a).1.trans (hs a).2) (not_le.mpr h)

theorem closeY_of_lt {lo hi : ℕ} (h : hi < lo) (ξ : ℝ) : CloseY n lo hi ξ :=
  fun _ _ hs _ _ a _ _ _ ↦ absurd ((hs a).1.trans (hs a).2) (not_le.mpr h)

theorem P0_nonneg (s t : Fin n → ℕ) (a v : Fin n) : 0 ≤ P0 s t a v := by
  unfold P0; positivity

theorem Y0_nonneg {s t : Fin n → ℕ} (a v b : Fin n) (h : 1 ≤ t v) : 0 ≤ Y0 s t a v b := by
  unfold Y0
  have : (1 : ℝ) ≤ t v := by exact_mod_cast h
  exact div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (mul_nonneg (by linarith) (by linarith))) (sq_nonneg _)

theorem CloseP.mono {lo hi lo' hi' : ℕ} {ξ ξ' : ℝ} (h : CloseP n lo hi ξ) (h1 : lo ≤ lo')
    (h2 : hi' ≤ hi) (hξ : ξ ≤ ξ') : CloseP n lo' hi' ξ' :=
  fun s t hs ht hbal a v ↦
    (h s t (hs.mono h1 h2) (ht.mono h1 h2) hbal a v).mono (P0_nonneg _ _ _ _) hξ

theorem CloseY.mono {lo hi lo' hi' : ℕ} {ξ ξ' : ℝ} (h : CloseY n lo hi ξ) (h1 : lo ≤ lo')
    (h2 : hi' ≤ hi) (hlo : 1 ≤ lo') (hξ : ξ ≤ ξ') : CloseY n lo' hi' ξ' :=
  fun s t hs ht hbal a v b hab ↦
    (h s t (hs.mono h1 h2) (ht.mono h1 h2) hbal a v b hab).mono
      (Y0_nonneg _ _ _ (hlo.trans (ht v).1)) hξ

/-- The size conditions on a box `[lo, hi]`. -/
structure StepHyp (n lo hi : ℕ) (θ ζ : ℝ) : Prop where
  hlo : 1 ≤ lo
  hlh : lo ≤ hi
  hn : hi ≤ n
  hbig : 6 * (hi * hi) + 2 < n * lo
  hθ : (hi : ℝ) ^ 2 ≤ θ * (n * lo)
  hz : 16 * ((hi : ℝ) - lo) * ((hi : ℝ) - lo + 1) ≤ n * lo
  hζ : (16 * ((hi : ℝ) - lo) * ((hi : ℝ) - lo + 1) + (2 * (hi : ℝ) + 1)) / (n * lo) ≤ ζ

namespace StepHyp

variable {lo hi : ℕ} {θ ζ : ℝ}

theorem nlo_pos (S : StepHyp n lo hi θ ζ) : (0 : ℝ) < n * lo := by
  have : 0 < n * lo := lt_of_le_of_lt (Nat.zero_le _) S.hbig
  exact_mod_cast this

theorem width_nonneg (S : StepHyp n lo hi θ ζ) : (0 : ℝ) ≤ (hi : ℝ) - lo := by
  have : (lo : ℝ) ≤ hi := by exact_mod_cast S.hlh
  linarith

theorem zterm (S : StepHyp n lo hi θ ζ) :
    16 * ((hi : ℝ) - lo) * ((hi : ℝ) - lo + 1) / (n * lo) ≤ ζ := by
  refine le_trans (div_le_div_of_nonneg_right ?_ S.nlo_pos.le) S.hζ
  have : (0 : ℝ) ≤ hi := Nat.cast_nonneg _
  linarith

theorem dterm (S : StepHyp n lo hi θ ζ) : (2 * (hi : ℝ) + 1) / (n * lo) ≤ ζ := by
  refine le_trans (div_le_div_of_nonneg_right ?_ S.nlo_pos.le) S.hζ
  have := S.width_nonneg
  have : (0 : ℝ) ≤ 16 * ((hi : ℝ) - lo) * ((hi : ℝ) - lo + 1) := by positivity
  linarith

theorem mono (S : StepHyp n lo hi θ ζ) (hθ0 : 0 ≤ θ) {lo' hi' : ℕ} (h1 : lo ≤ lo')
    (h2 : lo' ≤ hi') (h3 : hi' ≤ hi) : StepHyp n lo' hi' θ ζ := by
  have hlo'r : (lo : ℝ) ≤ lo' := by exact_mod_cast h1
  have hhi'r : (hi' : ℝ) ≤ hi := by exact_mod_cast h3
  have hlh'r : (lo' : ℝ) ≤ hi' := by exact_mod_cast h2
  have hhi0 : (0 : ℝ) ≤ hi' := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hnl : (n : ℝ) * lo ≤ n * lo' := mul_le_mul_of_nonneg_left hlo'r hn0
  have hw : 16 * ((hi' : ℝ) - lo') * ((hi' : ℝ) - lo' + 1)
      ≤ 16 * ((hi : ℝ) - lo) * ((hi : ℝ) - lo + 1) := by
    have ha : (0 : ℝ) ≤ (hi' : ℝ) - lo' := by linarith
    have hb : (hi' : ℝ) - lo' ≤ (hi : ℝ) - lo := by linarith
    nlinarith
  have hpos := S.nlo_pos
  refine ⟨S.hlo.trans h1, h2, h3.trans S.hn, ?_, ?_, hw.trans (S.hz.trans hnl), ?_⟩
  · have a1 : hi' * hi' ≤ hi * hi := Nat.mul_le_mul h3 h3
    have a2 : n * lo ≤ n * lo' := Nat.mul_le_mul_left _ h1
    have := S.hbig
    omega
  · calc (hi' : ℝ) ^ 2 ≤ (hi : ℝ) ^ 2 := by nlinarith
      _ ≤ θ * (n * lo) := S.hθ
      _ ≤ θ * (n * lo') := mul_le_mul_of_nonneg_left hnl hθ0
  · refine le_trans ?_ S.hζ
    have := S.width_nonneg
    exact div_le_div₀ (by positivity) (by linarith) hpos hnl

end StepHyp

/-- One round. -/
theorem round_next {lo hi : ℕ} {θ ζ η : ℝ} (S : StepHyp n lo hi θ ζ) (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1 / 65536) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1 / 32) (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 4)
    (hP : CloseP n lo hi η) (hY : CloseY n lo hi η) :
    CloseP n (lo + 2) (hi - 1) (104 * θ * η + 4 * ζ) ∧
      CloseY n (lo + 2) (hi - 1) (104 * θ * η + 4 * ζ) := by
  by_cases hbox : lo + 2 ≤ hi - 1
  swap
  · exact ⟨closeP_of_lt (not_le.mp hbox) _, closeY_of_lt (not_le.mp hbox) _⟩
  have he : exp η - 1 ≤ 2 * η := exp_sub_one_le hη0 (by linarith)
  have he2 : exp (1 / 2 : ℝ) ≤ 2 := by
    have := exp_sub_one_le (x := 1 / 2) (by norm_num) le_rfl
    linarith
  have hθη : θ * exp η ≤ 1 / 2 := by
    have : exp η ≤ 2 := (exp_le_exp.mpr (by linarith)).trans he2
    nlinarith
  have P1 := closeP_step S.hlo S.hlh S.hn S.hbig hη0 hη0 S.hθ hθη hθη S.hz hP hY
  set ξ₁ : ℝ := 8 * θ * (exp η - 1) + 8 * θ * (exp η - 1)
      + 16 * ((hi : ℝ) - lo) * ((hi : ℝ) - lo + 1) / (n * lo) with hξ₁
  have hθη0 : 0 ≤ θ * η := mul_nonneg hθ0 hη0
  have hξ₁0 : 0 ≤ ξ₁ := by
    have := S.width_nonneg
    have := S.nlo_pos
    have : 0 ≤ exp η - 1 := by linarith [one_le_exp hη0]
    rw [hξ₁]; positivity
  have hξ₁u : ξ₁ ≤ 32 * (θ * η) + ζ := by
    have := S.zterm
    have : θ * (exp η - 1) ≤ θ * (2 * η) := mul_le_mul_of_nonneg_left he hθ0
    rw [hξ₁]; linarith
  have hθη1 : θ * η ≤ 1 / 262144 := by nlinarith
  have hξ₁4 : ξ₁ ≤ 1 / 4 := by linarith
  -- second step on `[lo + 1, hi - 1]`
  have S' : StepHyp n (lo + 1) (hi - 1) θ ζ := S.mono hθ0 (Nat.le_succ _) (by omega) (Nat.sub_le _ _)
  have hY' : CloseY n (lo + 1) (hi - 1) η :=
    hY.mono (Nat.le_succ _) (Nat.sub_le _ _) (by omega) le_rfl
  have hsum : exp (ξ₁ + η) - 1 ≤ 2 * (ξ₁ + η) := exp_sub_one_le (by linarith) (by linarith)
  have hθ' : θ * exp (ξ₁ + η) ≤ 1 / 2 := by
    have : exp (ξ₁ + η) ≤ 2 := (exp_le_exp.mpr (by linarith)).trans he2
    nlinarith
  have Y1 := closeY_step S'.hlo S'.hlh S'.hn S'.hbig hξ₁0 hη0 S'.hθ hθ' P1 hY'
  have he1 : exp ξ₁ - 1 ≤ 2 * ξ₁ := exp_sub_one_le hξ₁0 (by linarith)
  have hd := S'.dterm
  have b1 : θ * (exp (ξ₁ + η) - 1) ≤ θ * (2 * (ξ₁ + η)) := mul_le_mul_of_nonneg_left hsum hθ0
  have b2 : θ * (exp ξ₁ - 1) ≤ θ * (2 * ξ₁) := mul_le_mul_of_nonneg_left he1 hθ0
  have b3 : θ * ξ₁ ≤ θ * (32 * (θ * η) + ζ) := mul_le_mul_of_nonneg_left hξ₁u hθ0
  have b4 : θ * (θ * η) ≤ (1 / 65536) * (θ * η) := mul_le_mul_of_nonneg_right hθ1 hθη0
  have b5 : θ * ζ ≤ (1 / 65536) * ζ := mul_le_mul_of_nonneg_right hθ1 hζ0
  refine ⟨P1.mono (by omega) le_rfl (by linarith), Y1.mono le_rfl le_rfl (by omega) ?_⟩
  nlinarith

/-- The first round, from the base bounds. -/
theorem round_first {lo hi : ℕ} {θ ζ : ℝ} (S : StepHyp n lo hi θ ζ) (hhi : hi ≤ 2 * lo)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1 / 65536) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1 / 32) :
    CloseP n (lo + 4) (hi - 1) (7300 * θ + 3 * ζ) ∧
      CloseY n (lo + 4) (hi - 1) (7300 * θ + 3 * ζ) := by
  by_cases hbox : lo + 4 ≤ hi - 1
  swap
  · exact ⟨closeP_of_lt (not_le.mp hbox) _, closeY_of_lt (not_le.mp hbox) _⟩
  have P0' : CloseP n (lo + 2) hi (log 8) :=
    (closeP_base S.hlo S.hlh hhi S.hn S.hbig).mono (by omega) le_rfl le_rfl
  have Y0' := closeY_base S.hlo S.hlh hhi S.hn S.hbig
  have e8 : exp (log 8) = 8 := exp_log (by norm_num)
  have e256 : exp (log 256) = 256 := exp_log (by norm_num)
  have l8 : 0 ≤ log 8 := log_nonneg (by norm_num)
  have l256 : 0 ≤ log 256 := log_nonneg (by norm_num)
  have S2 : StepHyp n (lo + 2) hi θ ζ := S.mono hθ0 (by omega) (by omega) le_rfl
  have P1 := closeP_step S2.hlo S2.hlh S2.hn S2.hbig l8 l256 S2.hθ (by rw [e8]; linarith)
    (by rw [e256]; linarith) S2.hz P0' Y0'
  rw [e8, e256] at P1
  set ξ₁ : ℝ := 8 * θ * (256 - 1) + 8 * θ * (8 - 1)
      + 16 * ((hi : ℝ) - (lo + 2 : ℕ)) * ((hi : ℝ) - (lo + 2 : ℕ) + 1) / (n * (lo + 2 : ℕ))
    with hξ₁
  have hz := S2.zterm
  have hξ₁0 : 0 ≤ ξ₁ := by
    have := S2.width_nonneg
    have := S2.nlo_pos
    rw [hξ₁]; positivity
  have hξ₁u : ξ₁ ≤ 2096 * θ + ζ := by rw [hξ₁]; linarith
  have hξ₁2 : ξ₁ ≤ 1 / 2 := by linarith
  have he2 : exp (1 / 2 : ℝ) ≤ 2 := by
    have := exp_sub_one_le (x := 1 / 2) (by norm_num) le_rfl
    linarith
  have hexp : exp ξ₁ ≤ 2 := (exp_le_exp.mpr hξ₁2).trans he2
  have S3 : StepHyp n (lo + 3) (hi - 1) θ ζ := S.mono hθ0 (by omega) (by omega) (Nat.sub_le _ _)
  have hY3 : CloseY n (lo + 3) (hi - 1) (log 256) :=
    Y0'.mono (by omega) (Nat.sub_le _ _) (by omega) le_rfl
  have hθ' : θ * exp (ξ₁ + log 256) ≤ 1 / 2 := by
    rw [exp_add, e256]; nlinarith
  have Y1 := closeY_step S3.hlo S3.hlh S3.hn S3.hbig hξ₁0 l256 S3.hθ hθ' P1 hY3
  rw [exp_add, e256] at Y1
  have hd := S3.dterm
  have b1 : θ * exp ξ₁ ≤ θ * 2 := mul_le_mul_of_nonneg_left hexp hθ0
  refine ⟨P1.mono (by omega) le_rfl (by linarith), Y1.mono le_rfl le_rfl (by omega) ?_⟩
  nlinarith

/-- The error after `k` further rounds. -/
noncomputable def eta (θ ζ : ℝ) : ℕ → ℝ
  | 0 => 7300 * θ + 3 * ζ
  | k + 1 => 104 * θ * eta θ ζ k + 4 * ζ

theorem eta_bounds {θ ζ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1 / 65536) (hζ0 : 0 ≤ ζ)
    (hζ1 : ζ ≤ 1 / 32) : ∀ k, 0 ≤ eta θ ζ k ∧ eta θ ζ k ≤ 1 / 4
  | 0 => by simp only [eta]; constructor <;> linarith
  | k + 1 => by
    obtain ⟨h0, h1⟩ := eta_bounds hθ0 hθ1 hζ0 hζ1 k
    simp only [eta]
    have : 0 ≤ θ * eta θ ζ k := mul_nonneg hθ0 h0
    have : θ * eta θ ζ k ≤ 1 / 65536 * (1 / 4) := mul_le_mul hθ1 h1 h0 (by norm_num)
    constructor <;> linarith

theorem iterate {lo hi : ℕ} {θ ζ : ℝ} (S : StepHyp n lo hi θ ζ) (hhi : hi ≤ 2 * lo)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1 / 65536) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1 / 32) :
    ∀ k, CloseP n (lo + 4 + 2 * k) (hi - 1 - k) (eta θ ζ k) ∧
      CloseY n (lo + 4 + 2 * k) (hi - 1 - k) (eta θ ζ k)
  | 0 => round_first S hhi hθ0 hθ1 hζ0 hζ1
  | k + 1 => by
    obtain ⟨hP, hY⟩ := iterate S hhi hθ0 hθ1 hζ0 hζ1 k
    obtain ⟨h0, h1⟩ := eta_bounds hθ0 hθ1 hζ0 hζ1 k
    by_cases hbox : lo + 4 + 2 * k ≤ hi - 1 - k
    · have S' : StepHyp n (lo + 4 + 2 * k) (hi - 1 - k) θ ζ :=
        S.mono hθ0 (by omega) hbox (by omega)
      have := round_next S' hθ0 hθ1 hζ0 hζ1 h0 h1 hP hY
      have e1 : lo + 4 + 2 * (k + 1) = lo + 4 + 2 * k + 2 := by ring
      have e2 : hi - 1 - (k + 1) = hi - 1 - k - 1 := by omega
      rw [e1, e2]
      exact this
    · exact ⟨closeP_of_lt (by omega) _, closeY_of_lt (by omega) _⟩

end Erdos725Proof
