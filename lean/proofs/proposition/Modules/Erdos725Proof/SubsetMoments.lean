/-
Adapted for Lean4Human 6BE8 from https://github.com/MrMineev/erdos725/blob/0f1d00c1d0d34ea2a5dfd5a6c66296522272620c/Erdos725Proof/SubsetMoments.lean
Upstream proof by Daniel Alex Mineev and Devin (Cognition AI), under Apache-2.0.
This copy adjusts the source for the fixed submission rules.
-/

import Erdos725Proof.IdealWeight
import Erdos725Proof.HyperTail

/-!
# Second moment of $\sigma^2$ of the column degrees of a uniform graph with `m` cells

`Qc G` counts the ordered pairs of distinct cells of `G` in the same column, so that
$\sigma^2(G)-nd=Q(G)-nd^2$ for graphs with `nd` cells.  Its first two moments over the graphs
with `m` cells are computed from the numbers `cInc n m k` $=\binom{n^2-k}{m-k}$ of graphs
containing `k` given cells.
-/

open Finset

namespace Erdos725Proof

variable {n : ℕ}

theorem card_superset {α : Type*} [Fintype α] [DecidableEq α] (T : Finset α) {m : ℕ}
    (hT : T.card ≤ m) :
    ((powersetCard m (univ : Finset α)).filter fun G ↦ T ⊆ G).card
      = (Fintype.card α - T.card).choose (m - T.card) := by
  have key := card_filter_inter_card T hT
  rw [Nat.choose_self, one_mul, card_compl] at key
  rw [← key]
  congr 1
  refine filter_congr fun G _ ↦ ?_
  constructor
  · intro h; rw [inter_eq_right.mpr h]
  · intro h; exact inter_eq_right.mp (eq_of_subset_of_card_le inter_subset_right h.ge)

/-- The number of graphs with `m` cells containing `k` given cells. -/
def cInc (n m k : ℕ) : ℕ := (n * n - k).choose (m - k)

theorem card_superset_graph (T : Graph n) {m : ℕ} (hT : T.card ≤ m) :
    ((powersetCard m (univ : Graph n)).filter fun G ↦ T ⊆ G).card = cInc n m T.card := by
  rw [card_superset T hT, Fintype.card_prod, Fintype.card_fin, cInc]

theorem cInc_zero (n m : ℕ) : cInc n m 0 = (n * n).choose m := rfl

theorem cInc_succ_le {m k : ℕ} (hk : k < m) (hm : m ≤ n * n) : cInc n m (k + 1) ≤ cInc n m k := by
  unfold cInc
  have e1 : n * n - k = (n * n - (k + 1)) + 1 := by omega
  have e2 : m - k = (m - (k + 1)) + 1 := by omega
  rw [e1, e2, Nat.choose_succ_succ]
  exact Nat.le_add_right _ _

theorem cInc_anti {m k l : ℕ} (hkl : k ≤ l) (hl : l ≤ m) (hm : m ≤ n * n) :
    cInc n m l ≤ cInc n m k := by
  induction l, hkl using Nat.le_induction with
  | base => exact le_rfl
  | succ l _ ih => exact (cInc_succ_le (by omega) hm).trans (ih (by omega))

theorem cInc_succ {m k : ℕ} (hk : k < m) (hm : m ≤ n * n) :
    (cInc n m (k + 1) : ℝ) * ((n : ℝ) * n - k) = cInc n m k * ((m : ℝ) - k) := by
  have h := Nat.add_one_mul_choose_eq (n * n - (k + 1)) (m - (k + 1))
  have e1 : n * n - (k + 1) + 1 = n * n - k := by omega
  have e2 : m - (k + 1) + 1 = m - k := by omega
  rw [e1, e2] at h
  have h' := congrArg (Nat.cast : ℕ → ℝ) h
  push_cast [Nat.cast_sub (by omega : k ≤ n * n), Nat.cast_sub hk.le] at h'
  unfold cInc
  linarith

/-- Ordered pairs of distinct cells in the same column. -/
def sameCol (n : ℕ) : Finset ((Fin n × Fin n) × (Fin n × Fin n)) :=
  univ.filter fun π ↦ π.1.1 = π.2.1 ∧ π.1 ≠ π.2

/-- The number of ordered pairs of distinct cells of `G` in the same column. -/
def Qc (G : Graph n) : ℕ := ((sameCol n).filter fun π ↦ π.1 ∈ G ∧ π.2 ∈ G).card

theorem Qc_eq (G : Graph n) : Qc G = ∑ a, (colDeg G a * colDeg G a - colDeg G a) := by
  classical
  rw [Qc, card_eq_sum_card_fiberwise (f := fun π ↦ π.1.1) (t := univ) (fun _ _ ↦ mem_coe.mpr (mem_univ _))]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [colDeg, ← offDiag_card]
  congr 1
  ext π
  simp only [sameCol, colCells, mem_filter, mem_univ, true_and, mem_offDiag]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩
    exact ⟨⟨h3, h5⟩, ⟨h4, h1 ▸ h5⟩, h2⟩
  · rintro ⟨⟨h3, h5⟩, ⟨h4, h6⟩, h2⟩
    exact ⟨⟨⟨h5.trans h6.symm, h2⟩, h3, h4⟩, h5⟩

theorem colDeg_univ (a : Fin n) : colDeg (univ : Graph n) a = n := by
  rw [colDeg_eq_card_filter]; simp

theorem card_sameCol (n : ℕ) : (sameCol n).card = n * (n * n - n) := by
  have h := Qc_eq (univ : Graph n)
  simp only [Qc, mem_univ, and_self, filter_true_of_mem, implies_true, colDeg_univ, sum_const,
    card_univ, Fintype.card_fin, smul_eq_mul] at h
  exact h

/-- $\sigma^2-nd=Q-nd^2$ for graphs with `nd` cells. -/
theorem sig_colDeg {d : ℕ} {G : Graph n} (hG : G.card = n * d) :
    sig d (colDeg G) - (n : ℝ) * d = (Qc G : ℝ) - n * (d : ℝ) ^ 2 := by
  have hsum : ∑ a, (colDeg G a : ℝ) = n * d := by
    have := sum_colDeg G; rw [hG] at this; exact_mod_cast this
  have hQ : (Qc G : ℝ) = ∑ a, ((colDeg G a : ℝ) ^ 2 - colDeg G a) := by
    rw [Qc_eq]; push_cast
    refine sum_congr rfl fun a _ ↦ ?_
    rw [Nat.cast_sub (Nat.le_mul_self _)]; push_cast; ring
  have hs : sig d (colDeg G) = ∑ a, (((colDeg G a : ℝ) ^ 2 - colDeg G a)
      + (1 - 2 * d) * (colDeg G a : ℝ) + (d : ℝ) ^ 2) := by
    unfold sig
    exact sum_congr rfl fun a _ ↦ by ring
  rw [hs, sum_add_distrib, sum_add_distrib, ← mul_sum, hsum, ← hQ]
  simp
  ring

/-- First moment of `Qc`. -/
theorem sum_Qc {m : ℕ} (hm : 2 ≤ m) :
    ∑ G ∈ powersetCard m (univ : Graph n), Qc G = (sameCol n).card * cInc n m 2 := by
  classical
  simp only [Qc, card_filter]
  rw [sum_comm, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun π hπ ↦ ?_
  have hne : π.1 ≠ π.2 := (mem_filter.mp hπ).2.2
  rw [← card_filter, ← card_pair hne, ← card_superset_graph _ (by rw [card_pair hne]; exact hm)]
  congr 1
  refine filter_congr fun G _ ↦ ?_
  simp [insert_subset_iff]

theorem card_sameCol_fst_le (e : Fin n × Fin n) :
    ((sameCol n).filter fun π ↦ π.1 = e).card ≤ n := by
  classical
  have h := card_le_card_of_injOn (s := (sameCol n).filter fun π ↦ π.1 = e)
    (t := (univ : Finset (Fin n))) (fun π ↦ π.2.2) (fun _ _ ↦ mem_univ _) ?_
  · simpa using h
  · intro π hπ π' hπ' hh
    simp only [sameCol, coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hπ hπ'
    obtain ⟨⟨h1, _⟩, h2⟩ := hπ
    obtain ⟨⟨h1', _⟩, h2'⟩ := hπ'
    refine Prod.ext (h2.trans h2'.symm) (Prod.ext ?_ hh)
    rw [← h1, ← h1', h2, h2']

theorem card_sameCol_snd_le (e : Fin n × Fin n) :
    ((sameCol n).filter fun π ↦ π.2 = e).card ≤ n := by
  classical
  have h := card_le_card_of_injOn (s := (sameCol n).filter fun π ↦ π.2 = e)
    (t := (univ : Finset (Fin n))) (fun π ↦ π.1.2) (fun _ _ ↦ mem_univ _) ?_
  · simpa using h
  · intro π hπ π' hπ' hh
    simp only [sameCol, coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hπ hπ'
    obtain ⟨⟨h1, _⟩, h2⟩ := hπ
    obtain ⟨⟨h1', _⟩, h2'⟩ := hπ'
    refine Prod.ext (Prod.ext ?_ hh) (h2.trans h2'.symm)
    rw [h1, h1', h2, h2']

/-- Second moment of `Qc`. -/
theorem sum_Qc_sq {m : ℕ} (hm : 4 ≤ m) (hmN : m ≤ n * n) :
    ∑ G ∈ powersetCard m (univ : Graph n), Qc G ^ 2
      ≤ (sameCol n).card * ((sameCol n).card * cInc n m 4 + 4 * n * cInc n m 3
          + 2 * cInc n m 2) := by
  classical
  set Ω := powersetCard m (univ : Graph n)
  set P := sameCol n
  have key : ∀ π π' : (Fin n × Fin n) × (Fin n × Fin n),
      ∑ G ∈ Ω, (if π.1 ∈ G ∧ π.2 ∈ G then 1 else 0) * (if π'.1 ∈ G ∧ π'.2 ∈ G then 1 else 0)
        = (Ω.filter fun G ↦ ({π.1, π.2, π'.1, π'.2} : Graph n) ⊆ G).card := by
    intro π π'
    rw [card_filter]
    refine sum_congr rfl fun G _ ↦ ?_
    simp only [insert_subset_iff, singleton_subset_iff]
    split_ifs <;> simp_all
  have hsq : ∀ G, Qc G ^ 2 = ∑ π ∈ P, ∑ π' ∈ P,
      (if π.1 ∈ G ∧ π.2 ∈ G then 1 else 0) * (if π'.1 ∈ G ∧ π'.2 ∈ G then 1 else 0) := by
    intro G
    rw [Qc, card_filter, sq, sum_mul_sum]
  simp only [hsq]
  rw [sum_comm]
  have h1 : ∀ π ∈ P, ∑ G ∈ Ω, ∑ π' ∈ P,
      (if π.1 ∈ G ∧ π.2 ∈ G then 1 else 0) * (if π'.1 ∈ G ∧ π'.2 ∈ G then 1 else 0)
        ≤ P.card * cInc n m 4 + 4 * n * cInc n m 3 + 2 * cInc n m 2 := by
    intro π hπ
    rw [sum_comm]
    simp only [key]
    have hne : π.1 ≠ π.2 := (mem_filter.mp hπ).2.2
    have hpt : ∀ π' ∈ P, (Ω.filter fun G ↦ ({π.1, π.2, π'.1, π'.2} : Graph n) ⊆ G).card
        ≤ cInc n m 4
          + (if π'.1 = π.1 ∨ π'.1 = π.2 ∨ π'.2 = π.1 ∨ π'.2 = π.2 then cInc n m 3 else 0)
          + (if π' = π ∨ π' = π.swap then cInc n m 2 else 0) := by
      intro π' hπ'
      have hne' : π'.1 ≠ π'.2 := (mem_filter.mp hπ').2.2
      have hT4 : ({π.1, π.2, π'.1, π'.2} : Graph n).card ≤ 4 := card_le_four
      rw [card_superset_graph _ (hT4.trans hm)]
      have h2 : 2 ≤ ({π.1, π.2, π'.1, π'.2} : Graph n).card := by
        rw [← card_pair hne]
        refine card_le_card ?_
        intro x hx
        simp only [mem_insert, mem_singleton] at hx ⊢
        tauto
      by_cases hmeet : π'.1 = π.1 ∨ π'.1 = π.2 ∨ π'.2 = π.1 ∨ π'.2 = π.2
      · rw [ite_eq_left hmeet]
        by_cases hsw : π' = π ∨ π' = π.swap
        · rw [ite_eq_left hsw]
          exact (cInc_anti h2 (hT4.trans hm) hmN).trans (by omega)
        · rw [ite_eq_right hsw]
          have h3 : 3 ≤ ({π.1, π.2, π'.1, π'.2} : Graph n).card := by
            have hx : ∃ x, (x = π'.1 ∨ x = π'.2) ∧ x ≠ π.1 ∧ x ≠ π.2 := by
              by_contra hcon
              push Not at hcon
              apply hsw
              have a1 := hcon π'.1 (Or.inl rfl)
              have a2 := hcon π'.2 (Or.inr rfl)
              by_cases c1 : π'.1 = π.1
              · left
                refine Prod.ext c1 ?_
                by_cases c2 : π'.2 = π.1
                · exact absurd (c1.trans c2.symm) hne'
                · exact a2 c2
              · right
                have c1' := a1 c1
                refine Prod.ext c1' ?_
                by_cases c2 : π'.2 = π.1
                · exact c2
                · exact absurd (c1'.trans (a2 c2).symm) hne'
            obtain ⟨x, hx, hx1, hx2⟩ := hx
            have hc : ({π.1, π.2, x} : Graph n).card = 3 := by
              rw [card_insert_of_notMem, card_pair (Ne.symm hx2)]
              simp only [mem_insert, mem_singleton, not_or]
              exact ⟨hne, Ne.symm hx1⟩
            rw [← hc]
            refine card_le_card ?_
            intro y hy
            simp only [mem_insert, mem_singleton] at hy ⊢
            rcases hy with rfl | rfl | rfl
            · tauto
            · tauto
            · rcases hx with h | h <;> simp [h]
          exact (cInc_anti h3 (hT4.trans hm) hmN).trans (by omega)
      · rw [ite_eq_right hmeet]
        push Not at hmeet
        obtain ⟨m1, m2, m3, m4⟩ := hmeet
        have hc : ({π.1, π.2, π'.1, π'.2} : Graph n).card = 4 := by
          rw [card_insert_of_notMem, card_insert_of_notMem, card_pair hne']
          · simp only [mem_insert, mem_singleton, not_or]
            exact ⟨Ne.symm m2, Ne.symm m4⟩
          · simp only [mem_insert, mem_singleton, not_or]
            exact ⟨hne, Ne.symm m1, Ne.symm m3⟩
        rw [hc]
        omega
    refine (sum_le_sum hpt).trans ?_
    rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, ← sum_filter, ← sum_filter,
      sum_const, sum_const, smul_eq_mul, smul_eq_mul]
    have hA : (P.filter fun π' ↦ π'.1 = π.1 ∨ π'.1 = π.2 ∨ π'.2 = π.1 ∨ π'.2 = π.2).card
        ≤ 4 * n := by
      rw [filter_or, filter_or, filter_or]
      have a1 := card_sameCol_fst_le (n := n) π.1
      have a2 := card_sameCol_fst_le (n := n) π.2
      have a3 := card_sameCol_snd_le (n := n) π.1
      have a4 := card_sameCol_snd_le (n := n) π.2
      exact (card_union_le _ _).trans ((add_le_add a1 ((card_union_le _ _).trans
        (add_le_add a2 ((card_union_le _ _).trans (add_le_add a3 a4))))).trans (by omega))
    have hB : (P.filter fun π' ↦ π' = π ∨ π' = π.swap).card ≤ 2 := by
      refine (card_le_card (t := {π, π.swap}) ?_).trans card_le_two
      intro x hx
      simpa using (mem_filter.mp hx).2
    have := Nat.mul_le_mul_right (cInc n m 3) hA
    have := Nat.mul_le_mul_right (cInc n m 2) hB
    omega
  refine (sum_le_sum h1).trans ?_
  rw [sum_const, smul_eq_mul]

/-- **Second moment of $\sigma^2-nd$** over the graphs with `nd` cells. -/
theorem sum_sig_sq {d : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d) (hdn : d ≤ n) :
    ∑ G ∈ powersetCard (n * d) (univ : Graph n), (sig d (colDeg G) - (n : ℝ) * d) ^ 2
      ≤ ((n * n).choose (n * d) : ℝ) * ((n : ℝ) * d) ^ 2
        * ((((d : ℝ) + 1) / (n + 1)) ^ 2 + (4 * d + 2) / n) := by
  classical
  set m := n * d with hm
  have hm4 : 4 ≤ m := by nlinarith
  have hmN : m ≤ n * n := Nat.mul_le_mul_left n hdn
  set C : ℝ := ((n * n).choose m : ℝ) with hC
  have hCpos : 0 < C := by rw [hC]; exact_mod_cast Nat.choose_pos hmN
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hdr : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdnr : (d : ℝ) ≤ n := by exact_mod_cast hdn
  have hmr : (m : ℝ) = n * d := by rw [hm]; push_cast; ring
  have r0 := cInc_succ (n := n) (m := m) (k := 0) (by omega) hmN
  have r1 := cInc_succ (n := n) (m := m) (k := 1) (by omega) hmN
  have r2 := cInc_succ (n := n) (m := m) (k := 2) (by omega) hmN
  have r3 := cInc_succ (n := n) (m := m) (k := 3) (by omega) hmN
  rw [cInc_zero, ← hC] at r0
  norm_num at r0 r1 r2 r3
  rw [hmr] at r0 r1 r2 r3
  set c1 : ℝ := (cInc n m 1 : ℝ)
  set c2 : ℝ := (cInc n m 2 : ℝ)
  set c3 : ℝ := (cInc n m 3 : ℝ)
  set c4 : ℝ := (cInc n m 4 : ℝ)
  have hc2 : 0 ≤ c2 := Nat.cast_nonneg _
  have hc3 : 0 ≤ c3 := Nat.cast_nonneg _
  have hc4 : 0 ≤ c4 := Nat.cast_nonneg _
  set p : ℝ := ((sameCol n).card : ℝ) with hp
  have hpv : p = (n : ℝ) * ((n : ℝ) * n - n) := by
    rw [hp, card_sameCol, Nat.cast_mul, Nat.cast_sub (Nat.le_mul_self n)]; push_cast; ring
  have hp0 : 0 ≤ p := Nat.cast_nonneg _
  have hnn : (4 : ℝ) ≤ (n : ℝ) * n := by nlinarith
  have hnd : (4 : ℝ) ≤ (n : ℝ) * d := by nlinarith
  have hndn : (n : ℝ) * d ≤ (n : ℝ) * n := by nlinarith
  -- `c2 N (N-1) = C m (m-1)`
  have E2 : c2 * ((n : ℝ) * n * ((n : ℝ) * n - 1)) = C * ((n : ℝ) * d * ((n : ℝ) * d - 1)) := by
    have : c2 * ((n : ℝ) * n - 1) * ((n : ℝ) * n) = c1 * ((n : ℝ) * n) * ((n : ℝ) * d - 1) := by
      rw [r1]; ring
    rw [r0] at this
    linear_combination this
  set q : ℝ := (n : ℝ) * d * ((n : ℝ) * d - 1) / (n + 1) with hq
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hq0 : 0 ≤ q := div_nonneg (mul_nonneg (by linarith) (by linarith)) hn1.le
  have hI : p * c2 = C * q := by
    have h1 : p * c2 * ((n : ℝ) + 1) * n = C * ((n : ℝ) * d * ((n : ℝ) * d - 1)) * n := by
      rw [← E2, hpv]; ring
    have h2 : p * c2 * ((n : ℝ) + 1) = C * ((n : ℝ) * d * ((n : ℝ) * d - 1)) :=
      mul_right_cancel₀ (by linarith : (n : ℝ) ≠ 0) h1
    rw [hq, mul_div_assoc', eq_div_iff hn1.ne']
    exact h2
  have hII : c3 * n ≤ c2 * d := by
    have hpos : (0 : ℝ) < (n : ℝ) * n - 2 := by linarith
    refine le_of_mul_le_mul_right ?_ hpos
    have : c3 * n * ((n : ℝ) * n - 2) = c2 * ((n : ℝ) * d - 2) * n := by rw [← r2]; ring
    rw [this]
    have : ((n : ℝ) * d - 2) * n ≤ d * ((n : ℝ) * n - 2) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this hc2]
  have hIII : C * c4 ≤ c2 ^ 2 := by
    have hD : (0 : ℝ) < ((n : ℝ) * n - 2) * ((n : ℝ) * n - 3) * ((n : ℝ) * n * ((n : ℝ) * n - 1)) := by
      have h1 : (0 : ℝ) < (n : ℝ) * n - 2 := by linarith
      have h2 : (0 : ℝ) < (n : ℝ) * n - 3 := by linarith
      have h3 : (0 : ℝ) < (n : ℝ) * n - 1 := by linarith
      have h4 : (0 : ℝ) < (n : ℝ) * n := by linarith
      positivity
    refine le_of_mul_le_mul_right ?_ hD
    have e4 : c4 * (((n : ℝ) * n - 2) * ((n : ℝ) * n - 3))
        = c2 * (((n : ℝ) * d - 2) * ((n : ℝ) * d - 3)) := by
      have : c4 * ((n : ℝ) * n - 3) * ((n : ℝ) * n - 2) = c3 * ((n : ℝ) * n - 2) * ((n : ℝ) * d - 3) := by
        rw [r3]; ring
      rw [r2] at this
      linear_combination this
    have L : C * c4 * (((n : ℝ) * n - 2) * ((n : ℝ) * n - 3) * ((n : ℝ) * n * ((n : ℝ) * n - 1)))
        = C * c2 * ((((n : ℝ) * d - 2) * ((n : ℝ) * d - 3)) * ((n : ℝ) * n * ((n : ℝ) * n - 1))) := by
      linear_combination C * ((n : ℝ) * n * ((n : ℝ) * n - 1)) * e4
    have R : c2 ^ 2 * (((n : ℝ) * n - 2) * ((n : ℝ) * n - 3) * ((n : ℝ) * n * ((n : ℝ) * n - 1)))
        = C * c2 * (((n : ℝ) * d * ((n : ℝ) * d - 1)) * (((n : ℝ) * n - 2) * ((n : ℝ) * n - 3))) := by
      linear_combination c2 * (((n : ℝ) * n - 2) * ((n : ℝ) * n - 3)) * E2
    rw [L, R]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hCpos.le hc2)
    have a1 : ((n : ℝ) * d - 2) * ((n : ℝ) * n) ≤ (n : ℝ) * d * ((n : ℝ) * n - 2) := by
      linear_combination 2 * hndn
    have a2 : ((n : ℝ) * d - 3) * ((n : ℝ) * n - 1) ≤ ((n : ℝ) * d - 1) * ((n : ℝ) * n - 3) := by
      linear_combination 2 * hndn
    have := mul_le_mul a1 a2 (mul_nonneg (by linarith) (by linarith))
      (mul_nonneg (by linarith) (by linarith))
    linear_combination this
  -- the moments
  have hS1 : ∑ G ∈ powersetCard m (univ : Graph n), (Qc G : ℝ) = p * c2 := by
    have := congrArg (Nat.cast : ℕ → ℝ) (sum_Qc (n := n) (m := m) (by omega))
    push_cast at this
    exact this
  have hS2 : ∑ G ∈ powersetCard m (univ : Graph n), (Qc G : ℝ) ^ 2
      ≤ p * (p * c4 + 4 * n * c3 + 2 * c2) := by
    have := sum_Qc_sq (n := n) hm4 hmN
    have := (Nat.cast_le (α := ℝ)).mpr this
    push_cast at this
    exact this
  have hcard : ((powersetCard m (univ : Graph n)).card : ℝ) = C := by
    rw [card_powersetCard, card_univ, Fintype.card_prod, Fintype.card_fin]
  have hexp : ∑ G ∈ powersetCard m (univ : Graph n), (sig d (colDeg G) - (n : ℝ) * d) ^ 2
      = ∑ G ∈ powersetCard m (univ : Graph n), (Qc G : ℝ) ^ 2
        - 2 * (n * (d : ℝ) ^ 2) * (p * c2) + C * (n * (d : ℝ) ^ 2) ^ 2 := by
    have hconst : C * (n * (d : ℝ) ^ 2) ^ 2
        = ∑ _G ∈ powersetCard m (univ : Graph n), (n * (d : ℝ) ^ 2) ^ 2 := by
      rw [sum_const, nsmul_eq_mul, hcard]
    rw [← hS1, hconst, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun G hG ↦ ?_
    rw [sig_colDeg (mem_powersetCard.mp hG).2]
    ring
  rw [hexp]
  have h4 : p * (p * c4) ≤ C * q ^ 2 := by
    have : C * (p * (p * c4)) ≤ C * (C * q ^ 2) := by
      calc C * (p * (p * c4)) = p ^ 2 * (C * c4) := by ring
        _ ≤ p ^ 2 * c2 ^ 2 := mul_le_mul_of_nonneg_left hIII (sq_nonneg _)
        _ = (p * c2) ^ 2 := by ring
        _ = C * (C * q ^ 2) := by rw [hI]; ring
    exact le_of_mul_le_mul_left this hCpos
  have h3 : p * (4 * n * c3) ≤ 4 * d * (C * q) := by
    rw [← hI]
    nlinarith [mul_le_mul_of_nonneg_left hII hp0]
  have hqle : q ≤ n * (d : ℝ) ^ 2 := by
    rw [hq, div_le_iff₀ hn1]
    nlinarith
  have hqd : q - n * (d : ℝ) ^ 2 = -((n : ℝ) * d * (d + 1) / (n + 1)) := by
    rw [hq]; field_simp; ring
  have hfin : C * q ^ 2 + (4 * d + 2) * (C * q) - 2 * (n * (d : ℝ) ^ 2) * (C * q)
        + C * (n * (d : ℝ) ^ 2) ^ 2
      ≤ C * ((n : ℝ) * d) ^ 2 * ((((d : ℝ) + 1) / (n + 1)) ^ 2 + (4 * d + 2) / n) := by
    have e1 : C * q ^ 2 - 2 * (n * (d : ℝ) ^ 2) * (C * q) + C * (n * (d : ℝ) ^ 2) ^ 2
        = C * ((n : ℝ) * d) ^ 2 * (((d : ℝ) + 1) / (n + 1)) ^ 2 := by
      have : C * q ^ 2 - 2 * (n * (d : ℝ) ^ 2) * (C * q) + C * (n * (d : ℝ) ^ 2) ^ 2
          = C * (q - n * (d : ℝ) ^ 2) ^ 2 := by ring
      rw [this, hqd]; field_simp
    have e2 : (4 * (d : ℝ) + 2) * (C * q) ≤ C * ((n : ℝ) * d) ^ 2 * ((4 * d + 2) / n) := by
      have : C * ((n : ℝ) * d) ^ 2 * ((4 * d + 2) / n) = (4 * (d : ℝ) + 2) * (C * (n * (d : ℝ) ^ 2)) := by
        field_simp
      rw [this]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hqle hCpos.le) (by linarith)
    linarith
  rw [hI]
  have h2 : p * (2 * c2) = 2 * (C * q) := by rw [← hI]; ring
  linarith [hS2, mul_add p (p * c4 + 4 * n * c3) (2 * c2), mul_add p (p * c4) (4 * n * c3)]

end Erdos725Proof
