/-
Adapted for Lean4Human 6BE8 from https://github.com/MrMineev/erdos725/blob/0f1d00c1d0d34ea2a5dfd5a6c66296522272620c/Erdos725Proof/FiniteCount.lean
Upstream proof by Daniel Alex Mineev and Devin (Cognition AI), under Apache-2.0.
This copy adjusts the source for the fixed submission rules.
-/

import Erdos725Proof.Mass
import Erdos725Proof.AssemblyInputs

/-!
# The number of regular graphs, for fixed `n`

`regCount_finite` bounds the number of `d`-regular graphs on both sides by `regForm n d`, with
explicit error factors, from the comparison `compare` and the masses of the good set.
-/

open Finset Real

namespace Erdos725Proof

variable {n : ℕ}

theorem devSum_le_of_inBox {lo hi d : ℕ} (hlo : lo ≤ d) (hhi : d ≤ hi) {s : Fin n → ℕ}
    (hs : InBox lo hi s) : devSum d s ≤ n * (hi - lo) := by
  unfold devSum
  calc ∑ c, ((s c - d) + (d - s c)) ≤ ∑ _c : Fin n, (hi - lo) :=
        sum_le_sum fun c _ ↦ by have := hs c; omega
    _ = n * (hi - lo) := by simp

theorem sig_const (d : ℕ) : sig d (fun _ : Fin n ↦ d) = 0 := by simp [sig]

theorem LamW_const (n d : ℕ) :
    LamW n d (fun _ ↦ d) (fun _ ↦ d) = (n.choose d : ℝ) ^ (2 * n) * exp (-1 / 2) := by
  rw [LamW, binW_const, Hw, sig_const]
  push_cast
  congr 2
  simp
  ring

/-- **The count of regular graphs for fixed `n`.** -/
theorem regCount_finite {lo hi d : ℕ} {θ ζ η τ : ℝ} (H : CmpHyp n lo hi d θ ζ η) (hn : 2 ≤ n)
    (hd : 2 ≤ d) (hdn : d ≤ n)
    (hτ : ∀ a : Fin n, (((powersetCard (n * d) (univ : Graph n)).filter
        fun G ↦ colDeg G a < lo ∨ hi < colDeg G a).card : ℝ)
      ≤ ((n * n).choose (n * d) : ℝ) * τ)
    (hβ : n * τ + V0 n d ≤ 1) :
    regForm n d * (1 - 2 * (n * τ + V0 n d))
        ≤ exp ((2 * n * (hi - lo) : ℕ) * cmpδ n hi d θ η) * (1 + V0 n d)
          * (regGraphs n d).card ∧
      ((regGraphs n d).card : ℝ) * ((1 - (n * τ + V0 n d)) ^ 2 - V0 n d)
        ≤ exp ((2 * n * (hi - lo) : ℕ) * cmpδ n hi d θ η) * regForm n d := by
  classical
  set β : ℝ := n * τ + V0 n d with hβdef
  set K : ℕ := 2 * n * (hi - lo) with hK
  set E : ℝ := exp (K * cmpδ n hi d θ η) with hE
  set C : ℝ := ((n * n).choose (n * d) : ℝ) with hC
  set W := W1 n lo hi d ×ˢ W1 n lo hi d with hW
  set NR : ℝ := (degCount (fun _ : Fin n ↦ d) (fun _ ↦ d) : ℝ) with hNR
  set LR : ℝ := LamW n d (fun _ : Fin n ↦ d) (fun _ ↦ d) with hLR
  have hn0 : 0 < n := by omega
  have hCpos : 0 < C := by
    rw [hC]
    exact_mod_cast Nat.choose_pos (Nat.mul_le_mul_left n hdn)
  have hE0 : 0 < E := exp_pos _
  have hV := V0_nonneg n d
  have hNR0 : 0 ≤ NR := Nat.cast_nonneg _
  have hcmp : ∀ p ∈ W, (degCount p.1 p.2 : ℝ) * LR ≤ E * (LamW n d p.1 p.2 * NR) ∧
      NR * LamW n d p.1 p.2 ≤ E * (LR * degCount p.1 p.2) := by
    intro p hp
    obtain ⟨h1, h2⟩ := mem_product.mp hp
    rw [mem_W1] at h1 h2
    refine compare H K p.1 p.2 h1 h2 ?_
    have e1 := devSum_le_of_inBox H.hlo H.hhi h1.1
    have e2 := devSum_le_of_inBox H.hlo H.hhi h2.1
    rw [hK]
    nlinarith
  have hA : (∑ p ∈ W, (degCount p.1 p.2 : ℝ)) * LR ≤ E * ((∑ p ∈ W, LamW n d p.1 p.2) * NR) := by
    rw [sum_mul, sum_mul, mul_sum]
    exact sum_le_sum fun p hp ↦ (hcmp p hp).1
  have hB : NR * (∑ p ∈ W, LamW n d p.1 p.2) ≤ E * (LR * ∑ p ∈ W, (degCount p.1 p.2 : ℝ)) := by
    rw [mul_sum, mul_sum, mul_sum]
    exact sum_le_sum fun p hp ↦ (hcmp p hp).2
  have hbad := card_badCol_le (lo := lo) (hi := hi) hn hd hdn hτ
  rw [← hC, ← hβdef] at hbad
  have hbad0 : (0 : ℝ) ≤ (badCol n lo hi d).card := Nat.cast_nonneg _
  have hNle := massN_le (n := n) (lo := lo) (hi := hi) (d := d)
  have hNge := massN_ge (n := n) (lo := lo) (hi := hi) (d := d)
  obtain ⟨SA, SG, hSG0, hSG, hSA, hLge, hLle⟩ := massL_aux (lo := lo) (hi := hi) hn hd hdn
  rw [← hC] at hNle hNge hSG hSA
  rw [← hW] at hNle hNge hLge hLle
  have hLRpos : 0 < LR := by
    rw [hLR, LamW_const n d]
    have : (0 : ℝ) < n.choose d := by exact_mod_cast Nat.choose_pos hdn
    positivity
  have hLRe : LR = regForm n d * C := by
    rw [hLR, LamW_const n d, regForm, regMain, ← hC]
    field_simp
  have hNRe : ((regGraphs n d).card : ℝ) = NR := by rw [hNR, card_regGraphs_eq_degCount]
  rw [hNRe]
  have hSAle : SA ≤ C := by linarith
  have hSAge : C * (1 - β) ≤ SA := by linarith
  have hβ0 : 0 ≤ 1 - β := by linarith
  have hSA0 : 0 ≤ SA := le_trans (mul_nonneg hCpos.le hβ0) hSAge
  have hsumL_le : ∑ p ∈ W, LamW n d p.1 p.2 ≤ C ^ 2 * (1 + V0 n d) := by
    nlinarith [pow_le_pow_left₀ hSA0 hSAle 2]
  have hsumL_ge : C ^ 2 * ((1 - β) ^ 2 - V0 n d) ≤ ∑ p ∈ W, LamW n d p.1 p.2 := by
    have := pow_le_pow_left₀ (mul_nonneg hCpos.le hβ0) hSAge 2
    nlinarith
  constructor
  · -- lower bound for NR
    have h1 : C * (1 - 2 * β) * LR ≤ E * (C ^ 2 * (1 + V0 n d) * NR) :=
      calc C * (1 - 2 * β) * LR ≤ (∑ p ∈ W, (degCount p.1 p.2 : ℝ)) * LR :=
            mul_le_mul_of_nonneg_right (by linarith) hLRpos.le
        _ ≤ E * ((∑ p ∈ W, LamW n d p.1 p.2) * NR) := hA
        _ ≤ E * (C ^ 2 * (1 + V0 n d) * NR) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsumL_le hNR0) hE0.le
    rw [hLRe] at h1
    refine le_of_mul_le_mul_right ?_ (pow_pos hCpos 2)
    calc regForm n d * (1 - 2 * β) * C ^ 2 = C * (1 - 2 * β) * (regForm n d * C) := by ring
      _ ≤ E * (C ^ 2 * (1 + V0 n d) * NR) := h1
      _ = E * (1 + V0 n d) * NR * C ^ 2 := by ring
  · have h1 : NR * (C ^ 2 * ((1 - β) ^ 2 - V0 n d)) ≤ E * (LR * C) :=
      calc NR * (C ^ 2 * ((1 - β) ^ 2 - V0 n d)) ≤ NR * ∑ p ∈ W, LamW n d p.1 p.2 :=
            mul_le_mul_of_nonneg_left hsumL_ge hNR0
        _ ≤ E * (LR * ∑ p ∈ W, (degCount p.1 p.2 : ℝ)) := hB
        _ ≤ E * (LR * C) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hNle hLRpos.le) hE0.le
    rw [hLRe] at h1
    refine le_of_mul_le_mul_right ?_ (pow_pos hCpos 2)
    calc NR * ((1 - β) ^ 2 - V0 n d) * C ^ 2 = NR * (C ^ 2 * ((1 - β) ^ 2 - V0 n d)) := by ring
      _ ≤ E * (regForm n d * C * C) := h1
      _ = E * regForm n d * C ^ 2 := by ring

end Erdos725Proof
