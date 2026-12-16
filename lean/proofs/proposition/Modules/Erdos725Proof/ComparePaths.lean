/-
Adapted for Lean4Human 6BE8 from https://github.com/MrMineev/erdos725/blob/0f1d00c1d0d34ea2a5dfd5a6c66296522272620c/Erdos725Proof/ComparePaths.lean
Upstream proof by Daniel Alex Mineev and Devin (Cognition AI), under Apache-2.0.
This copy adjusts the source for the fixed submission rules.
-/

import Erdos725Proof.IdealWeight

/-!
# Comparing the counts with the ideal weight along paths

On the set of pairs of good sequences (`Good1`: in the box, with sum `nd` and
$\sigma^2\le 2nd$) the quotient `degCount / LamW` changes by at most `exp (cmpδ)` when one unit is
moved from a coordinate above `d` to a coordinate below `d` (`step_s`, `step_t`).  Such moves lead
to the regular pair, which gives `compare`.
-/

open Finset Real

namespace Erdos725Proof

variable {n : ℕ}

/-- Good sequences. -/
def Good1 (n lo hi d : ℕ) (s : Fin n → ℕ) : Prop :=
  InBox lo hi s ∧ ∑ c, s c = n * d ∧ sig d s ≤ 2 * n * d

/-- The ideal weight. -/
noncomputable def LamW (n d : ℕ) (s t : Fin n → ℕ) : ℝ := (binW s t : ℝ) * Hw n d s t

theorem LamW_swap (d : ℕ) (s t : Fin n → ℕ) : LamW n d s t = LamW n d t s := by
  rw [LamW, LamW, binW_swap, Hw_swap]

/-- The hypotheses of the comparison. -/
structure CmpHyp (n lo hi d : ℕ) (θ ζ η : ℝ) : Prop where
  S : StepHyp n lo hi θ ζ
  hη : 0 ≤ η
  hθη : θ * exp η ≤ 1 / 2
  hY : CloseY n lo hi η
  hd : 0 < d
  hlo : lo ≤ d
  hhi : d ≤ hi
  hhin : 2 * hi ≤ n
  h4 : 4 * hi ≤ n * d

/-- The error of one step. -/
noncomputable def cmpδ (n hi d : ℕ) (θ η : ℝ) : ℝ :=
  8 * θ * (exp η - 1) + 2 * (8 * (hi : ℝ) ^ 2 / ((n : ℝ) * d) ^ 2
    + 2 * (hi : ℝ) ^ 2 / ((n : ℝ) ^ 2 * d))

theorem binW_pos {hi : ℕ} (hn : hi ≤ n) {s t : Fin n → ℕ} (hs : ∀ c, s c ≤ hi)
    (ht : ∀ c, t c ≤ hi) : 0 < binW s t := by
  unfold binW
  exact Nat.mul_pos (prod_pos fun a _ ↦ Nat.choose_pos ((hs a).trans hn))
    (prod_pos fun a _ ↦ Nat.choose_pos ((ht a).trans hn))

theorem LamW_pos {lo hi d : ℕ} (hn : hi ≤ n) {s t : Fin n → ℕ} (hs : InBox lo hi s)
    (ht : InBox lo hi t) : 0 < LamW n d s t :=
  mul_pos (by exact_mod_cast binW_pos hn (fun c ↦ (hs c).2) (fun c ↦ (ht c).2)) (exp_pos _)

theorem exists_gt_lt {d : ℕ} {s : Fin n → ℕ} (hsum : ∑ c, s c = n * d) (hne : s ≠ fun _ ↦ d) :
    ∃ a b, d < s a ∧ s b < d := by
  have hconst : ∑ _c : Fin n, d = n * d := by simp
  by_contra h
  push Not at h
  obtain ⟨c, hc⟩ : ∃ c, s c ≠ d := by
    by_contra h'
    push Not at h'
    exact hne (funext h')
  rcases lt_or_gt_of_ne hc with h1 | h1
  · have hall : ∀ a, s a ≤ d := fun a ↦ by
      by_contra h2
      push Not at h2
      have := h a c h2
      omega
    have := sum_lt_sum (fun i _ ↦ hall i) ⟨c, mem_univ c, h1⟩
    omega
  · have hall : ∀ b, d ≤ s b := fun b ↦ h c b h1
    have := sum_lt_sum (fun i _ ↦ hall i) ⟨c, mem_univ c, h1⟩
    omega

theorem c_bound {lo hi d : ℕ} (hn : 0 < n) (hd : 0 < d) {t : Fin n → ℕ} (ht : Good1 n lo hi d t) :
    |(sig d t - n * d) / ((n : ℝ) * d) ^ 2| ≤ 1 / ((n : ℝ) * d) := by
  have hnd : (0 : ℝ) < (n : ℝ) * d := by positivity
  have h1 : |sig d t - n * d| ≤ (n : ℝ) * d := by
    rw [abs_le]
    constructor
    · linarith [sig_nonneg d t]
    · linarith [ht.2.2]
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < ((n : ℝ) * d) ^ 2), div_le_div_iff₀ (by positivity) hnd]
  nlinarith

variable {lo hi d : ℕ} {θ ζ η : ℝ}

theorem cmpδ_nonneg (H : CmpHyp n lo hi d θ ζ η) : 0 ≤ cmpδ n hi d θ η := by
  unfold cmpδ
  have hθ : 0 ≤ θ := by
    have h1 := H.S.hθ
    have h2 := H.S.nlo_pos
    by_contra h
    push Not at h
    nlinarith [sq_nonneg (hi : ℝ)]
  have : 0 ≤ exp η - 1 := by linarith [add_one_le_exp η, H.hη]
  positivity

/-- The adjacency inequality with the uniform error `cmpδ`. -/
theorem adj_good (H : CmpHyp n lo hi d θ ζ η) {s t : Fin n → ℕ} {a b : Fin n} (hab : a ≠ b)
    (hsa : InBox lo hi (s + Pi.single a 1)) (hsb : InBox lo hi (s + Pi.single b 1))
    (ht : Good1 n lo hi d t) (hbal : ∑ c, s c + 1 = n * d) :
    (degCount (s + Pi.single a 1) t : ℝ) * LamW n d (s + Pi.single b 1) t
      ≤ exp (cmpδ n hi d θ η) * (LamW n d (s + Pi.single a 1) t * degCount (s + Pi.single b 1) t) := by
  have hn0 : 0 < n := Fin.pos a
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn0
  have hdr : (0 : ℝ) < d := by exact_mod_cast H.hd
  have hnd : (0 : ℝ) < (n : ℝ) * d := by positivity
  have hcb := c_bound hn0 H.hd ht
  set c : ℝ := (sig d t - n * d) / ((n : ℝ) * d) ^ 2 with hcdef
  have hhi0 : (0 : ℝ) ≤ hi := Nat.cast_nonneg _
  have h4 : 4 * (hi : ℝ) ≤ (n : ℝ) * d := by exact_mod_cast H.h4
  have hc : (hi : ℝ) * |c| ≤ 1 / 4 := by
    calc (hi : ℝ) * |c| ≤ hi * (1 / ((n : ℝ) * d)) := mul_le_mul_of_nonneg_left hcb hhi0
      _ ≤ 1 / 4 := by rw [mul_one_div, div_le_iff₀ hnd]; linarith
  have key := adj_ineq H.S H.hη H.hθη H.hY hab hsa hsb ht.1 (hbal.trans ht.2.1.symm) H.hd ht.2.1
    H.hhin hc
  refine key.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) ?_)
  · unfold cmpδ
    have h1 : c ^ 2 ≤ 1 / ((n : ℝ) * d) ^ 2 := by
      rw [← sq_abs c, ← one_div_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hcb 2
    have h2 : |c| / n ≤ 1 / ((n : ℝ) ^ 2 * d) := by
      rw [div_le_iff₀ hnr]
      refine hcb.trans (le_of_eq ?_)
      field_simp
    have hh : (0 : ℝ) ≤ (hi : ℝ) ^ 2 := sq_nonneg _
    have e1 : 8 * (hi : ℝ) ^ 2 * c ^ 2 ≤ 8 * (hi : ℝ) ^ 2 / ((n : ℝ) * d) ^ 2 := by
      rw [← mul_one_div]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have e2 : 2 * (hi : ℝ) ^ 2 * |c| / n ≤ 2 * (hi : ℝ) ^ 2 / ((n : ℝ) ^ 2 * d) := by
      rw [mul_div_assoc, ← mul_one_div (2 * (hi : ℝ) ^ 2)]
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith
  · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (exp_pos _).le) (Nat.cast_nonneg _)

/-- One move in the first sequence. -/
theorem step_s (H : CmpHyp n lo hi d θ ζ η) {s t : Fin n → ℕ} (hs : Good1 n lo hi d s)
    (ht : Good1 n lo hi d t) (hne : s ≠ fun _ ↦ d) :
    ∃ s', Good1 n lo hi d s' ∧ devSum d s' + 2 = devSum d s ∧
      (degCount s t : ℝ) * LamW n d s' t ≤ exp (cmpδ n hi d θ η) * (LamW n d s t * degCount s' t) ∧
      (degCount s' t : ℝ) * LamW n d s t ≤ exp (cmpδ n hi d θ η) * (LamW n d s' t * degCount s t) := by
  obtain ⟨a, b, ha, hb⟩ := exists_gt_lt hs.2.1 hne
  have hab : a ≠ b := by rintro rfl; omega
  set s0 : Fin n → ℕ := s - Pi.single a 1 with hs0
  have hsa : s0 + Pi.single a 1 = s := sub_single_add_single (by omega)
  have hs0b : s0 b = s b := by simp [hs0, hab.symm]
  have hs0a : s0 a + 1 = s a := by simp [hs0]; omega
  have hs0b' : s0 b < d := by rw [hs0b]; exact hb
  have hbox' : InBox lo hi (s0 + Pi.single b 1) := fun c ↦
    ⟨(sub_single_ge (fun c ↦ (hs.1 c).1) H.hlo ha c).trans (le_add_single _ _ _),
      add_single_le (fun c ↦ (sub_single_le s a c).trans (hs.1 c).2) H.hhi hs0b' c⟩
  have hsum0 : ∑ c, s0 c + 1 = n * d := by rw [sum_sub_single (by omega)]; exact hs.2.1
  have hsum' : ∑ c, (s0 + Pi.single b 1 : Fin n → ℕ) c = n * d := by
    rw [sum_add_single]; exact hsum0
  have hsig : sig d (s0 + Pi.single b 1) ≤ sig d s := by
    have e1 := sig_add_single d s0 b
    have e2 := sig_add_single d s0 a
    rw [hsa] at e2
    have h1 : (s0 b : ℝ) + 1 ≤ d := by rw [hs0b]; exact_mod_cast hb
    have h2 : (d : ℝ) ≤ s0 a := by
      have : d ≤ s0 a := by omega
      exact_mod_cast this
    linarith
  have hgood' : Good1 n lo hi d (s0 + Pi.single b 1) := ⟨hbox', hsum', hsig.trans hs.2.2⟩
  have hdev : devSum d (s0 + Pi.single b 1) + 2 = devSum d s := by
    have e1 : devSum d s0 + 1 = devSum d s := devSum_sub_single (d := d) (f := s) (a := a) ha
    have e2 := devSum_add_single (d := d) (f := s0) (a := b) hs0b'
    omega
  have hboxa : InBox lo hi (s0 + Pi.single a 1) := by rw [hsa]; exact hs.1
  have k1 := adj_good H hab hboxa hbox' ht hsum0
  have k2 := adj_good H hab.symm hbox' hboxa ht hsum0
  rw [hsa] at k1 k2
  exact ⟨_, hgood', hdev, k1, k2⟩

/-- One move in the second sequence. -/
theorem step_t (H : CmpHyp n lo hi d θ ζ η) {s t : Fin n → ℕ} (hs : Good1 n lo hi d s)
    (ht : Good1 n lo hi d t) (hne : t ≠ fun _ ↦ d) :
    ∃ t', Good1 n lo hi d t' ∧ devSum d t' + 2 = devSum d t ∧
      (degCount s t : ℝ) * LamW n d s t' ≤ exp (cmpδ n hi d θ η) * (LamW n d s t * degCount s t') ∧
      (degCount s t' : ℝ) * LamW n d s t ≤ exp (cmpδ n hi d θ η) * (LamW n d s t' * degCount s t) := by
  obtain ⟨t', h1, h2, h3, h4⟩ := step_s H ht hs hne
  refine ⟨t', h1, h2, ?_, ?_⟩
  · rw [degCount_swap s t, degCount_swap s t', LamW_swap d s t, LamW_swap d s t']; exact h3
  · rw [degCount_swap s t, degCount_swap s t', LamW_swap d s t, LamW_swap d s t']; exact h4

theorem chain_real {x l x' l' xr lr E F : ℝ} (hx' : 0 < x') (hl' : 0 < l') 
    (hlr : 0 ≤ lr) (hx : 0 ≤ x) (h1 : x * l' ≤ E * (l * x'))
    (h2 : x' * lr ≤ F * (l' * xr)) : x * lr ≤ E * F * (l * xr) := by
  have h3 : x' * lr * (x * l') ≤ F * (l' * xr) * (E * (l * x')) :=
    mul_le_mul h2 h1 (mul_nonneg hx hl'.le) (le_trans (mul_nonneg hx'.le hlr) h2)
  have hpos : 0 < x' * l' := mul_pos hx' hl'
  refine le_of_mul_le_mul_right ?_ hpos
  calc x * lr * (x' * l') = x' * lr * (x * l') := by ring
    _ ≤ F * (l' * xr) * (E * (l * x')) := h3
    _ = E * F * (l * xr) * (x' * l') := by ring

/-- **Comparison with the regular pair.** -/
theorem compare (H : CmpHyp n lo hi d θ ζ η) : ∀ (k : ℕ) (s t : Fin n → ℕ),
    Good1 n lo hi d s → Good1 n lo hi d t → devSum d s + devSum d t ≤ k →
    (degCount s t : ℝ) * LamW n d (fun _ ↦ d) (fun _ ↦ d)
        ≤ exp (k * cmpδ n hi d θ η) * (LamW n d s t * degCount (fun _ : Fin n ↦ d) (fun _ ↦ d)) ∧
      (degCount (fun _ : Fin n ↦ d) (fun _ ↦ d) : ℝ) * LamW n d s t
        ≤ exp (k * cmpδ n hi d θ η) * (LamW n d (fun _ ↦ d) (fun _ ↦ d) * degCount s t) := by
  have hδ := cmpδ_nonneg H
  have triv : ∀ (k : ℕ) (y : ℝ), 0 ≤ y → y ≤ exp (k * cmpδ n hi d θ η) * y := fun k y hy ↦
    le_mul_of_one_le_left hy (one_le_exp (mul_nonneg (Nat.cast_nonneg k) hδ))
  have hexp : ∀ k : ℕ, exp ((k + 1 : ℕ) * cmpδ n hi d θ η)
      = exp (cmpδ n hi d θ η) * exp (k * cmpδ n hi d θ η) := fun k ↦ by
    rw [← exp_add]; push_cast; ring_nf
  have hRnn : (0 : ℝ) ≤ degCount (fun _ : Fin n ↦ d) (fun _ ↦ d) := Nat.cast_nonneg _
  have hLR : 0 ≤ LamW n d (fun _ : Fin n ↦ d) (fun _ ↦ d) :=
    mul_nonneg (Nat.cast_nonneg _) (exp_pos _).le
  have base : ∀ k : ℕ, (degCount (fun _ : Fin n ↦ d) (fun _ ↦ d) : ℝ)
        * LamW n d (fun _ ↦ d) (fun _ ↦ d)
      ≤ exp (k * cmpδ n hi d θ η)
        * (LamW n d (fun _ ↦ d) (fun _ ↦ d) * degCount (fun _ : Fin n ↦ d) (fun _ ↦ d)) := by
    intro k
    rw [mul_comm (LamW n d _ _)]
    exact triv k _ (mul_nonneg hRnn hLR)
  intro k
  induction k with
  | zero =>
    intro s t hs ht hk
    have h1 : s = fun _ ↦ d := devSum_eq_zero (by omega)
    have h2 : t = fun _ ↦ d := devSum_eq_zero (by omega)
    subst h1 h2
    exact ⟨base 0, base 0⟩
  | succ k ih =>
    intro s t hs ht hk
    have hpos : ∀ {s t : Fin n → ℕ}, Good1 n lo hi d s → Good1 n lo hi d t →
        (0 : ℝ) < degCount s t := fun {s t} hs ht ↦ by
      exact_mod_cast Nat.pos_of_ne_zero (degCount_ne_zero_of_inBox H.S.hlh H.S.hn H.S.hbig hs.1
        ht.1 (hs.2.1.trans ht.2.1.symm))
    have hLpos : ∀ {s t : Fin n → ℕ}, Good1 n lo hi d s → Good1 n lo hi d t →
        0 < LamW n d s t := fun {s t} hs ht ↦ LamW_pos H.S.hn hs.1 ht.1
    by_cases hsc : s = fun _ ↦ d
    · by_cases htc : t = fun _ ↦ d
      · subst hsc htc
        exact ⟨base _, base _⟩
      · obtain ⟨t', g', hdev, k1, k2⟩ := step_t H hs ht htc
        obtain ⟨i1, i2⟩ := ih s t' hs g' (by omega)
        rw [hexp]
        exact ⟨chain_real (hpos hs g') (hLpos hs g') hLR (Nat.cast_nonneg _) k1 i1,
          by
            have := chain_real (hpos hs g') (hLpos hs g') (hLpos hs ht).le hRnn i2 k2
            rwa [mul_comm (exp (k * cmpδ n hi d θ η))] at this⟩
    · obtain ⟨s', g', hdev, k1, k2⟩ := step_s H hs ht hsc
      obtain ⟨i1, i2⟩ := ih s' t g' ht (by omega)
      rw [hexp]
      exact ⟨chain_real (hpos g' ht) (hLpos g' ht) hLR (Nat.cast_nonneg _) k1 i1,
        by
          have := chain_real (hpos g' ht) (hLpos g' ht) (hLpos hs ht).le hRnn i2 k2
          rwa [mul_comm (exp (k * cmpδ n hi d θ η))] at this⟩

end Erdos725Proof
