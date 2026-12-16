/-
Adapted for Lean4Human 6BE8 from https://github.com/MrMineev/erdos725/blob/0f1d00c1d0d34ea2a5dfd5a6c66296522272620c/Erdos725Proof/HyperTail.lean
Upstream proof by Daniel Alex Mineev and Devin (Cognition AI), under Apache-2.0.
This copy adjusts the source for the fixed submission rules.
-/

import Erdos725Proof.BinomialModel

/-!
# Tails of one column degree of a uniform graph with `m` cells

The number `colFib n m a k` of graphs with `m` cells whose column `a` has `k` cells is
$\binom nk\binom{n^2-n}{m-k}$.  Consecutive terms have an explicit ratio, which gives
geometric bounds for both tails (`upper_tail`, `lower_tail`).
-/

open Finset

namespace Erdos725Proof

variable {n : ℕ}

/-- A sequence decreasing geometrically has a geometric tail. -/
theorem geom_tail {h : ℕ → ℝ} {ρ B : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hB : 0 ≤ B)
    (hstep : ∀ j, h (j + 1) ≤ ρ * h j) (h0 : h 0 ≤ B) (j₁ J : ℕ) :
    ∑ j ∈ Ico j₁ J, h j ≤ B * ρ ^ j₁ / (1 - ρ) := by
  have hj : ∀ j, h j ≤ B * ρ ^ j := by
    intro j
    induction j with
    | zero => simpa using h0
    | succ j ih =>
      calc h (j + 1) ≤ ρ * h j := hstep j
        _ ≤ ρ * (B * ρ ^ j) := mul_le_mul_of_nonneg_left ih hρ0
        _ = B * ρ ^ (j + 1) := by ring
  have h1 : ∑ j ∈ Ico j₁ J, h j ≤ ∑ i ∈ range (J - j₁), B * ρ ^ j₁ * ρ ^ i := by
    rw [sum_Ico_eq_sum_range]
    refine sum_le_sum fun i _ ↦ ?_
    rw [mul_assoc, ← pow_add]
    exact hj _
  refine h1.trans ?_
  rw [← mul_sum, le_div_iff₀ (by linarith), mul_assoc, mul_comm (∑ i ∈ range (J - j₁), ρ ^ i),
    mul_neg_geom_sum]
  have : 0 ≤ ρ ^ (J - j₁) := pow_nonneg hρ0 _
  have h2 : 0 ≤ B * ρ ^ j₁ := mul_nonneg hB (pow_nonneg hρ0 _)
  nlinarith

/-- The number of graphs with `m` cells and `k` cells in the column `a`. -/
noncomputable def colFib (n m : ℕ) (a : Fin n) (k : ℕ) : ℕ :=
  ((powersetCard m (univ : Graph n)).filter fun G ↦ colDeg G a = k).card

theorem colFib_le (m : ℕ) (a : Fin n) (k : ℕ) : colFib n m a k ≤ (n * n).choose m := by
  refine (card_filter_le _ _).trans (le_of_eq ?_)
  rw [card_powersetCard, card_univ, Fintype.card_prod, Fintype.card_fin]

theorem colDeg_le (G : Graph n) (a : Fin n) : colDeg G a ≤ n := by
  rw [colDeg_eq_card_filter]
  exact (card_filter_le _ _).trans (by simp)

theorem colFib_eq_zero {m : ℕ} (a : Fin n) {k : ℕ} (hk : n < k) : colFib n m a k = 0 := by
  rw [colFib, card_eq_zero, filter_eq_empty_iff]
  intro G _ h
  have := colDeg_le G a
  omega

/-- The term ratio of the hypergeometric weights. -/
theorem colFib_succ {m : ℕ} (a : Fin n) {k : ℕ} (hk : k + 1 ≤ m) (hm : m ≤ n * n - n) :
    colFib n m a (k + 1) * ((k + 1) * (n * n - n - m + k + 1))
      = colFib n m a k * ((n - k) * (m - k)) := by
  rw [colFib, colFib, card_colDeg_apply_eq a hk, card_colDeg_apply_eq a (by omega : k ≤ m)]
  have h1 := Nat.choose_succ_right_eq n k
  have h2 := Nat.choose_succ_right_eq (n * n - n) (m - (k + 1))
  have e1 : m - (k + 1) + 1 = m - k := by omega
  have e2 : n * n - n - (m - (k + 1)) = n * n - n - m + k + 1 := by omega
  rw [e1, e2] at h2
  calc n.choose (k + 1) * (n * n - n).choose (m - (k + 1)) * ((k + 1) * (n * n - n - m + k + 1))
      = (n.choose (k + 1) * (k + 1))
        * ((n * n - n).choose (m - (k + 1)) * (n * n - n - m + k + 1)) := by ring
    _ = (n.choose k * (n - k)) * ((n * n - n).choose (m - k) * (m - k)) := by rw [h1, ← h2]
    _ = _ := by ring

/-- Upper tail: if the term ratio at `k₀` is at most `ρ < 1`, the number of graphs with at least
`k₁ ≥ k₀` cells in the column `a` is at most $\binom{n^2}m\rho^{k_1-k_0}/(1-\rho)$. -/
theorem upper_tail {m k₀ k₁ : ℕ} {ρ : ℝ} (a : Fin n) (hnm : n ≤ m) (hm : m ≤ n * n - n)
    (hk₀ : k₀ ≤ n) (hk : k₀ ≤ k₁) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hρ : ((n : ℝ) - k₀) * ((m : ℝ) - k₀)
      ≤ ρ * (((k₀ : ℝ) + 1) * ((n : ℝ) * n - n - m + k₀ + 1))) :
    (((powersetCard m (univ : Graph n)).filter fun G ↦ k₁ ≤ colDeg G a).card : ℝ)
      ≤ ((n * n).choose m : ℝ) * ρ ^ (k₁ - k₀) / (1 - ρ) := by
  classical
  have hMr : ((n * n - n - m : ℕ) : ℝ) = (n : ℝ) * n - n - m := by
    rw [Nat.cast_sub hm, Nat.cast_sub (Nat.le_mul_self n)]; push_cast; ring
  have hM0 : (0 : ℝ) ≤ (n : ℝ) * n - n - m := by rw [← hMr]; positivity
  have hstep : ∀ j, (colFib n m a (k₀ + (j + 1)) : ℝ) ≤ ρ * colFib n m a (k₀ + j) := by
    intro j
    by_cases hj : k₀ + j < n
    · have h := congrArg (Nat.cast : ℕ → ℝ)
        (colFib_succ (m := m) a (k := k₀ + j) (by omega) hm)
      have e : n * n - n - m + (k₀ + j) + 1 = (n * n - n - m) + (k₀ + j + 1) := by omega
      rw [e] at h
      push_cast [Nat.cast_sub (by omega : k₀ + j ≤ n), Nat.cast_sub (by omega : k₀ + j ≤ m)] at h
      rw [hMr] at h
      have hk0r : (k₀ : ℝ) + j ≤ n := by exact_mod_cast hj.le
      have hnmr : (n : ℝ) ≤ m := by exact_mod_cast hnm
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      have hk00 : (0 : ℝ) ≤ k₀ := Nat.cast_nonneg k₀
      have hf0 : (0 : ℝ) ≤ colFib n m a (k₀ + j) := Nat.cast_nonneg _
      have hD : (0 : ℝ) < ((k₀ : ℝ) + j + 1) * ((n : ℝ) * n - n - m + ((k₀ : ℝ) + j + 1)) := by
        positivity
      have hnum : ((n : ℝ) - (k₀ + j)) * ((m : ℝ) - (k₀ + j))
          ≤ ((n : ℝ) - k₀) * ((m : ℝ) - k₀) :=
        mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
      have hden : ((k₀ : ℝ) + 1) * ((n : ℝ) * n - n - m + k₀ + 1)
          ≤ ((k₀ : ℝ) + j + 1) * ((n : ℝ) * n - n - m + ((k₀ : ℝ) + j + 1)) :=
        mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
      refine le_of_mul_le_mul_right ?_ hD
      rw [show k₀ + (j + 1) = k₀ + j + 1 from rfl, h]
      calc (colFib n m a (k₀ + j) : ℝ) * (((n : ℝ) - (k₀ + j)) * ((m : ℝ) - (k₀ + j)))
          ≤ (colFib n m a (k₀ + j) : ℝ)
            * (ρ * (((k₀ : ℝ) + 1) * ((n : ℝ) * n - n - m + k₀ + 1))) :=
            mul_le_mul_of_nonneg_left (hnum.trans hρ) hf0
        _ ≤ (colFib n m a (k₀ + j) : ℝ)
            * (ρ * (((k₀ : ℝ) + j + 1) * ((n : ℝ) * n - n - m + ((k₀ : ℝ) + j + 1)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hden hρ0) hf0
        _ = _ := by ring
    · rw [colFib_eq_zero a (by omega : n < k₀ + (j + 1))]
      simpa using mul_nonneg hρ0 (Nat.cast_nonneg (colFib n m a (k₀ + j)))
  have hC0 : (0 : ℝ) ≤ ((n * n).choose m : ℝ) := Nat.cast_nonneg _
  have h0 : (colFib n m a (k₀ + 0) : ℝ) ≤ ((n * n).choose m : ℝ) := by
    exact_mod_cast colFib_le m a _
  have key := geom_tail (h := fun j ↦ (colFib n m a (k₀ + j) : ℝ)) hρ0 hρ1 hC0 hstep h0
    (k₁ - k₀) (n + 1 - k₀)
  refine le_trans ?_ key
  have hcard : ((powersetCard m (univ : Graph n)).filter fun G ↦ k₁ ≤ colDeg G a).card
      = ∑ j ∈ Ico (k₁ - k₀) (n + 1 - k₀), colFib n m a (k₀ + j) := by
    rw [card_eq_sum_card_fiberwise (f := fun G ↦ colDeg G a - k₀)
      (t := Ico (k₁ - k₀) (n + 1 - k₀))]
    · refine sum_congr rfl fun j hj ↦ ?_
      rw [colFib, filter_filter]
      congr 1
      refine filter_congr fun G _ ↦ ?_
      rw [mem_Ico] at hj
      constructor
      · rintro ⟨h1, h2⟩; omega
      · intro h; constructor <;> omega
    · intro G hG
      have h1 := (mem_filter.mp hG).2
      have h2 := colDeg_le G a
      simp only [coe_Ico, Set.mem_Ico]
      omega
  rw [hcard]
  push_cast
  exact le_rfl

/-- Lower tail: if the reversed term ratio at `k₀` is at most `ρ < 1`, the number of graphs with
at most `k₁ ≤ k₀` cells in the column `a` is at most $\binom{n^2}m\rho^{k_0-k_1}/(1-\rho)$. -/
theorem lower_tail {m k₀ k₁ : ℕ} {ρ : ℝ} (a : Fin n) (hnm : n ≤ m) (hm : m ≤ n * n - n)
    (hk₀ : k₀ ≤ n) (hk : k₁ ≤ k₀) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hρ : (k₀ : ℝ) * ((n : ℝ) * n - n - m + k₀)
      ≤ ρ * (((n : ℝ) - k₀ + 1) * ((m : ℝ) - k₀ + 1))) :
    (((powersetCard m (univ : Graph n)).filter fun G ↦ colDeg G a ≤ k₁).card : ℝ)
      ≤ ((n * n).choose m : ℝ) * ρ ^ (k₀ - k₁) / (1 - ρ) := by
  classical
  have hMr : ((n * n - n - m : ℕ) : ℝ) = (n : ℝ) * n - n - m := by
    rw [Nat.cast_sub hm, Nat.cast_sub (Nat.le_mul_self n)]; push_cast; ring
  have hM0 : (0 : ℝ) ≤ (n : ℝ) * n - n - m := by rw [← hMr]; positivity
  set h : ℕ → ℝ := fun j ↦ if j ≤ k₀ then (colFib n m a (k₀ - j) : ℝ) else 0 with hh
  have hstep : ∀ j, h (j + 1) ≤ ρ * h j := by
    intro j
    simp only [hh]
    by_cases hj : j + 1 ≤ k₀
    · rw [ite_eq_left hj, ite_eq_left (by omega : j ≤ k₀)]
      obtain ⟨k, rfl⟩ : ∃ k, k₀ = k + 1 + j := ⟨k₀ - (j + 1), by omega⟩
      have e1 : k + 1 + j - (j + 1) = k := by omega
      have e2 : k + 1 + j - j = k + 1 := by omega
      rw [e1, e2]
      have hc := congrArg (Nat.cast : ℕ → ℝ) (colFib_succ (m := m) a (k := k) (by omega) hm)
      have e : n * n - n - m + k + 1 = (n * n - n - m) + (k + 1) := by omega
      rw [e] at hc
      push_cast [Nat.cast_sub (by omega : k ≤ n), Nat.cast_sub (by omega : k ≤ m)] at hc
      rw [hMr] at hc
      push_cast at hρ
      have hk0r : (k : ℝ) + 1 + j ≤ n := by exact_mod_cast hk₀
      have hnmr : (n : ℝ) ≤ m := by exact_mod_cast hnm
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      have hk00 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hf0 : (0 : ℝ) ≤ colFib n m a (k + 1) := Nat.cast_nonneg _
      have hD : (0 : ℝ) < ((n : ℝ) - k) * ((m : ℝ) - k) := by
        apply mul_pos <;> linarith
      have hnum : ((k : ℝ) + 1) * ((n : ℝ) * n - n - m + (k + 1))
          ≤ ((k : ℝ) + 1 + j) * ((n : ℝ) * n - n - m + ((k : ℝ) + 1 + j)) :=
        mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
      have hden : ((n : ℝ) - (k + 1 + j) + 1) * ((m : ℝ) - (k + 1 + j) + 1)
          ≤ ((n : ℝ) - k) * ((m : ℝ) - k) :=
        mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
      refine le_of_mul_le_mul_right ?_ hD
      rw [← hc]
      calc (colFib n m a (k + 1) : ℝ) * (((k : ℝ) + 1) * ((n : ℝ) * n - n - m + (k + 1)))
          ≤ (colFib n m a (k + 1) : ℝ)
            * (ρ * (((n : ℝ) - (k + 1 + j) + 1) * ((m : ℝ) - (k + 1 + j) + 1))) :=
            mul_le_mul_of_nonneg_left (hnum.trans hρ) hf0
        _ ≤ (colFib n m a (k + 1) : ℝ) * (ρ * (((n : ℝ) - k) * ((m : ℝ) - k))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hden hρ0) hf0
        _ = _ := by ring
    · rw [ite_eq_right hj]
      split_ifs
      · exact mul_nonneg hρ0 (Nat.cast_nonneg _)
      · simp
  have hC0 : (0 : ℝ) ≤ ((n * n).choose m : ℝ) := Nat.cast_nonneg _
  have h0 : h 0 ≤ ((n * n).choose m : ℝ) := by
    simp only [hh, Nat.zero_le, ite_true]
    exact_mod_cast colFib_le m a _
  have key := geom_tail hρ0 hρ1 hC0 hstep h0 (k₀ - k₁) (k₀ + 1)
  refine le_trans ?_ key
  have hcard : (((powersetCard m (univ : Graph n)).filter fun G ↦ colDeg G a ≤ k₁).card : ℝ)
      = ∑ j ∈ Ico (k₀ - k₁) (k₀ + 1), h j := by
    rw [card_eq_sum_card_fiberwise (f := fun G ↦ k₀ - colDeg G a)
      (t := Ico (k₀ - k₁) (k₀ + 1))]
    · push_cast
      refine sum_congr rfl fun j hj ↦ ?_
      rw [mem_Ico] at hj
      simp only [hh]
      rw [ite_eq_left (by omega : j ≤ k₀), colFib, filter_filter]
      congr 2
      refine filter_congr fun G _ ↦ ?_
      constructor
      · rintro ⟨h1, h2⟩; omega
      · intro h; constructor <;> omega
    · intro G hG
      have h1 := (mem_filter.mp hG).2
      simp only [coe_Ico, Set.mem_Ico]
      omega
  rw [hcard]

end Erdos725Proof
