/-
Adapted for Lean4Human 6BE8 from https://github.com/MrMineev/erdos725/blob/0f1d00c1d0d34ea2a5dfd5a6c66296522272620c/Erdos725Proof/Mass.lean
Upstream proof by Daniel Alex Mineev and Devin (Cognition AI), under Apache-2.0.
This copy adjusts the source for the fixed submission rules.
-/

import Erdos725Proof.ComparePaths
import Erdos725Proof.SubsetMoments

/-!
# The masses of the good set

`W1` is the finite set of good sequences.  Almost all graphs with `nd` cells have both degree
sequences in `W1` (`massN_ge`), and the ideal weights of `W1 ×ˢ W1` add up to
$\binom{n^2}{nd}^2(1+o(1))$ (`massL_le`, `massL_ge`).
-/

open Finset Real

namespace Erdos725Proof

variable {n : ℕ}

open Classical in
/-- The good sequences, as a finite set. -/
noncomputable def W1 (n lo hi d : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ ↦ Icc lo hi).filter fun s ↦ ∑ c, s c = n * d ∧ sig d s ≤ 2 * n * d

theorem mem_W1 {lo hi d : ℕ} {s : Fin n → ℕ} : s ∈ W1 n lo hi d ↔ Good1 n lo hi d s := by
  classical
  simp only [W1, mem_filter, Fintype.mem_piFinset, mem_Icc, Good1, InBox]

/-- The variance bound of `sum_sig_sq`. -/
noncomputable def V0 (n d : ℕ) : ℝ := (((d : ℝ) + 1) / (n + 1)) ^ 2 + (4 * d + 2) / n

theorem V0_nonneg (n d : ℕ) : 0 ≤ V0 n d := by unfold V0; positivity

/-- Sums over sequences weighted by $\prod_a\binom n{s_a}$ are sums over graphs. -/
theorem sum_prod_choose_mul (D : Finset (Fin n → ℕ)) (f : (Fin n → ℕ) → ℝ) :
    ∑ s ∈ D, ((∏ a, n.choose (s a) : ℕ) : ℝ) * f s
      = ∑ G ∈ (univ : Finset (Graph n)).filter (fun G ↦ colDeg G ∈ D), f (colDeg G) := by
  classical
  rw [← sum_fiberwise_of_maps_to (g := fun G : Graph n ↦ colDeg G) (t := D)
    (fun G hG ↦ (mem_filter.mp hG).2)]
  refine sum_congr rfl fun s hs ↦ ?_
  have h1 : ((univ : Finset (Graph n)).filter (fun G ↦ colDeg G ∈ D)).filter (fun G ↦ colDeg G = s)
      = univ.filter fun G : Graph n ↦ colDeg G = s := by
    ext G
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hs, h⟩⟩
  rw [h1, ← card_colDeg_eq s, sum_congr rfl (fun G hG ↦ by rw [(mem_filter.mp hG).2] :
    ∀ G ∈ univ.filter (fun G : Graph n ↦ colDeg G = s), f (colDeg G) = f s), sum_const,
    nsmul_eq_mul]

variable {lo hi d : ℕ}

/-- Graphs with column degrees in `W1` have `nd` cells. -/
theorem filter_W1_subset :
    (univ : Finset (Graph n)).filter (fun G ↦ colDeg G ∈ W1 n lo hi d)
      ⊆ powersetCard (n * d) (univ : Graph n) := by
  intro G hG
  rw [mem_powersetCard]
  refine ⟨subset_univ _, ?_⟩
  rw [← sum_colDeg]
  exact (mem_W1.mp (mem_filter.mp hG).2).2.1

/-- The graphs with `nd` cells whose column degrees are not good. -/
noncomputable def badCol (n lo hi d : ℕ) : Finset (Graph n) :=
  (powersetCard (n * d) (univ : Graph n)).filter fun G ↦ colDeg G ∉ W1 n lo hi d

theorem filter_W1_eq :
    (univ : Finset (Graph n)).filter (fun G ↦ colDeg G ∈ W1 n lo hi d)
      = powersetCard (n * d) (univ : Graph n) \ badCol n lo hi d := by
  ext G
  simp only [badCol, mem_sdiff, mem_filter, mem_univ, true_and, not_and, not_not]
  exact ⟨fun h ↦ ⟨filter_W1_subset (mem_filter.mpr ⟨mem_univ _, h⟩), fun _ ↦ h⟩,
    fun h ↦ h.2 h.1⟩

theorem card_powersetCard_graph (m : ℕ) :
    (powersetCard m (univ : Graph n)).card = (n * n).choose m := by
  rw [card_powersetCard, card_univ, Fintype.card_prod, Fintype.card_fin]

/-- Chebyshev: few graphs have $\sigma^2>2nd$. -/
theorem card_sig_gt (hn : 2 ≤ n) (hd : 2 ≤ d) (hdn : d ≤ n) :
    (((powersetCard (n * d) (univ : Graph n)).filter
        fun G ↦ 2 * (n : ℝ) * d < sig d (colDeg G)).card : ℝ)
      ≤ ((n * n).choose (n * d) : ℝ) * V0 n d := by
  classical
  have hnd : (0 : ℝ) < ((n : ℝ) * d) ^ 2 := by
    have h1 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have h2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    positivity
  have h1 := sum_sig_sq hn hd hdn
  have h2 : ∑ G ∈ (powersetCard (n * d) (univ : Graph n)).filter
        (fun G ↦ 2 * (n : ℝ) * d < sig d (colDeg G)), ((n : ℝ) * d) ^ 2
      ≤ ∑ G ∈ powersetCard (n * d) (univ : Graph n), (sig d (colDeg G) - (n : ℝ) * d) ^ 2 := by
    refine (sum_le_sum fun G hG ↦ ?_).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ sq_nonneg _)
    have := (mem_filter.mp hG).2
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  rw [sum_const, nsmul_eq_mul] at h2
  have h3 := h2.trans h1
  refine le_of_mul_le_mul_right ?_ hnd
  unfold V0
  linarith

/-- The bound for the bad graphs, given the tail bound `τ` for one column. -/
theorem card_badCol_le (hn : 2 ≤ n) (hd : 2 ≤ d) (hdn : d ≤ n) {τ : ℝ}
    (hτ : ∀ a : Fin n, (((powersetCard (n * d) (univ : Graph n)).filter
        fun G ↦ colDeg G a < lo ∨ hi < colDeg G a).card : ℝ)
      ≤ ((n * n).choose (n * d) : ℝ) * τ) :
    ((badCol n lo hi d).card : ℝ) ≤ ((n * n).choose (n * d) : ℝ) * (n * τ + V0 n d) := by
  classical
  set Ω := powersetCard (n * d) (univ : Graph n)
  have hsub : badCol n lo hi d ⊆ (univ.biUnion fun a : Fin n ↦
        Ω.filter fun G ↦ colDeg G a < lo ∨ hi < colDeg G a)
      ∪ Ω.filter (fun G ↦ 2 * (n : ℝ) * d < sig d (colDeg G)) := by
    intro G hG
    obtain ⟨hGΩ, hbad⟩ := mem_filter.mp hG
    rw [mem_W1] at hbad
    have hsum : ∑ c, colDeg G c = n * d := by rw [sum_colDeg]; exact (mem_powersetCard.mp hGΩ).2
    rw [mem_union, mem_biUnion]
    by_cases hbox : InBox lo hi (colDeg G)
    · right
      rw [mem_filter]
      refine ⟨hGΩ, ?_⟩
      by_contra h
      exact hbad ⟨hbox, hsum, not_lt.mp h⟩
    · left
      unfold InBox at hbox
      push Not at hbox
      obtain ⟨a, ha⟩ := hbox
      refine ⟨a, mem_univ a, mem_filter.mpr ⟨hGΩ, ?_⟩⟩
      by_cases h : lo ≤ colDeg G a
      · exact Or.inr (ha h)
      · exact Or.inl (not_le.mp h)
  have h1 := (card_le_card hsub).trans (card_union_le _ _)
  have h2 := card_biUnion_le (s := (univ : Finset (Fin n)))
    (t := fun a : Fin n ↦ Ω.filter fun G ↦ colDeg G a < lo ∨ hi < colDeg G a)
  have h3 : ((∑ a : Fin n, (Ω.filter fun G ↦ colDeg G a < lo ∨ hi < colDeg G a).card : ℕ) : ℝ)
      ≤ n * (((n * n).choose (n * d) : ℝ) * τ) := by
    push_cast
    refine (sum_le_sum fun a _ ↦ hτ a).trans ?_
    simp
  have h4 := card_sig_gt (n := n) hn hd hdn
  have h5 : ((badCol n lo hi d).card : ℝ) ≤ ((∑ a : Fin n,
      (Ω.filter fun G ↦ colDeg G a < lo ∨ hi < colDeg G a).card : ℕ) : ℝ)
      + ((Ω.filter (fun G ↦ 2 * (n : ℝ) * d < sig d (colDeg G))).card : ℝ) := by
    exact_mod_cast h1.trans (Nat.add_le_add_right h2 _)
  linarith

/-- The graphs with `nd` cells whose symbol degrees are not good. -/
noncomputable def badSym (n lo hi d : ℕ) : Finset (Graph n) :=
  (powersetCard (n * d) (univ : Graph n)).filter fun G ↦ symDeg G ∉ W1 n lo hi d

theorem card_transpose (G : Graph n) : (transpose G).card = G.card := by
  rw [transpose, card_map]

theorem card_badSym : (badSym n lo hi d).card = (badCol n lo hi d).card := by
  refine card_nbij' transpose transpose ?_ ?_ ?_ ?_
  · intro G hG
    simp only [badSym, coe_filter, mem_powersetCard, Set.mem_ofPred_eq] at hG
    simp only [badCol, coe_filter, mem_powersetCard, Set.mem_ofPred_eq]
    exact ⟨⟨subset_univ _, by rw [card_transpose]; exact hG.1.2⟩, by
      rw [colDeg_transpose]; exact hG.2⟩
  · intro G hG
    simp only [badCol, coe_filter, mem_powersetCard, Set.mem_ofPred_eq] at hG
    simp only [badSym, coe_filter, mem_powersetCard, Set.mem_ofPred_eq]
    exact ⟨⟨subset_univ _, by rw [card_transpose]; exact hG.1.2⟩, by
      rw [symDeg_transpose]; exact hG.2⟩
  · intro G _; exact transpose_transpose G
  · intro G _; exact transpose_transpose G

/-- The counts of the good pairs add up to the number of graphs with both sequences good. -/
theorem sum_degCount_W :
    ∑ p ∈ W1 n lo hi d ×ˢ W1 n lo hi d, (degCount p.1 p.2 : ℝ)
      = (((univ : Finset (Graph n)).filter
          fun G ↦ colDeg G ∈ W1 n lo hi d ∧ symDeg G ∈ W1 n lo hi d).card : ℝ) := by
  classical
  rw [card_eq_sum_card_fiberwise (f := fun G : Graph n ↦ (colDeg G, symDeg G))
    (t := W1 n lo hi d ×ˢ W1 n lo hi d)
    (fun G hG ↦ by
      have := (mem_filter.mp hG).2
      exact mem_coe.mpr (mem_product.mpr this))]
  push_cast
  refine sum_congr rfl fun p hp ↦ ?_
  rw [degCount, degGraphs]
  congr 2
  ext G
  have hp' := mem_product.mp hp
  simp only [mem_filter, mem_univ, true_and, HasDegrees, Prod.ext_iff]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1 ▸ hp'.1, h2 ▸ hp'.2⟩, h1, h2⟩
  · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩

theorem massN_le :
    ∑ p ∈ W1 n lo hi d ×ˢ W1 n lo hi d, (degCount p.1 p.2 : ℝ)
      ≤ ((n * n).choose (n * d) : ℝ) := by
  classical
  rw [sum_degCount_W, ← card_powersetCard_graph]
  refine Nat.cast_le.mpr (card_le_card ?_)
  intro G hG
  exact filter_W1_subset (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hG).2.1⟩)

theorem massN_ge :
    ((n * n).choose (n * d) : ℝ) - 2 * (badCol n lo hi d).card
      ≤ ∑ p ∈ W1 n lo hi d ×ˢ W1 n lo hi d, (degCount p.1 p.2 : ℝ) := by
  classical
  rw [sum_degCount_W, ← card_powersetCard_graph]
  have hsub : powersetCard (n * d) (univ : Graph n)
      ⊆ ((univ : Finset (Graph n)).filter
          fun G ↦ colDeg G ∈ W1 n lo hi d ∧ symDeg G ∈ W1 n lo hi d)
        ∪ (badCol n lo hi d ∪ badSym n lo hi d) := by
    intro G hG
    simp only [mem_union, mem_filter, mem_univ, true_and, badCol, badSym]
    by_cases h1 : colDeg G ∈ W1 n lo hi d
    · by_cases h2 : symDeg G ∈ W1 n lo hi d
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr (Or.inr ⟨hG, h2⟩)
    · exact Or.inr (Or.inl ⟨hG, h1⟩)
  have h1 := (card_le_card hsub).trans (card_union_le _ _)
  have h2 := card_union_le (badCol n lo hi d) (badSym n lo hi d)
  rw [card_badSym] at h2
  have h3 : ((powersetCard (n * d) (univ : Graph n)).card : ℝ)
      ≤ (((univ : Finset (Graph n)).filter
          fun G ↦ colDeg G ∈ W1 n lo hi d ∧ symDeg G ∈ W1 n lo hi d).card : ℝ)
        + ((badCol n lo hi d).card + (badCol n lo hi d).card : ℕ) := by
    exact_mod_cast h1.trans (Nat.add_le_add_left h2 _)
  push_cast at h3
  linarith

theorem exp_half_bounds {u : ℝ} (hu : |u| ≤ 1) :
    1 - |u| ≤ exp (-(1 / 2) * u) ∧ exp (-(1 / 2) * u) ≤ 1 + |u| := by
  have h1 := le_abs_self u
  have h2 := neg_abs_le u
  have h0 := abs_nonneg u
  constructor
  · linarith [add_one_le_exp (-(1 / 2) * u)]
  · set y : ℝ := -(1 / 2) * u with hy
    by_cases hy0 : y ≤ 0
    · linarith [exp_le_one_iff.mpr hy0]
    · push Not at hy0
      have hy1 : y ≤ 1 / 2 := by rw [hy]; linarith
      have h := add_one_le_exp (-y)
      have he : exp y * exp (-y) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
      have h3 : exp y * (1 - y) ≤ 1 := by
        rw [← he]; exact mul_le_mul_of_nonneg_left (by linarith) (exp_pos y).le
      have h4 : exp y ≤ 1 + 2 * y := by
        refine le_of_mul_le_mul_right (h3.trans ?_) (by linarith : (0 : ℝ) < 1 - y)
        nlinarith
      rw [hy] at h4
      linarith

/-- The two sums controlling the mass of the ideal weight. -/
theorem massL_aux (hn : 2 ≤ n) (hd : 2 ≤ d) (hdn : d ≤ n) :
    ∃ SA SG : ℝ, 0 ≤ SG ∧ SG ^ 2 ≤ ((n * n).choose (n * d) : ℝ) ^ 2 * V0 n d ∧
      SA = ((n * n).choose (n * d) : ℝ) - (badCol n lo hi d).card ∧
      SA ^ 2 - SG ^ 2 ≤ ∑ p ∈ W1 n lo hi d ×ˢ W1 n lo hi d, LamW n d p.1 p.2 ∧
      ∑ p ∈ W1 n lo hi d ×ˢ W1 n lo hi d, LamW n d p.1 p.2 ≤ SA ^ 2 + SG ^ 2 := by
  classical
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hdr : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hnd : (0 : ℝ) < (n : ℝ) * d := by positivity
  set C : ℝ := ((n * n).choose (n * d) : ℝ) with hC
  set Ω := powersetCard (n * d) (univ : Graph n) with hΩ
  set A : (Fin n → ℕ) → ℝ := fun s ↦ ((∏ a, n.choose (s a) : ℕ) : ℝ) with hA
  set x : (Fin n → ℕ) → ℝ := fun s ↦ 1 - sig d s / ((n : ℝ) * d) with hx
  set g : (Fin n → ℕ) → ℝ := fun s ↦ |x s| with hg
  have hA0 : ∀ s, 0 ≤ A s := fun s ↦ Nat.cast_nonneg _
  have hg0 : ∀ s, 0 ≤ g s := fun s ↦ abs_nonneg _
  have hg1 : ∀ s ∈ W1 n lo hi d, g s ≤ 1 := by
    intro s hs
    have h := (mem_W1.mp hs).2.2
    have h0 := sig_nonneg d s
    simp only [hg, hx]
    rw [abs_le]
    constructor
    · rw [neg_le_sub_iff_le_add, div_le_iff₀ hnd]; linarith
    · have : 0 ≤ sig d s / ((n : ℝ) * d) := div_nonneg h0 hnd.le
      linarith
  have hLam : ∀ s t, LamW n d s t = A s * A t * exp (-(1 / 2) * (x s * x t)) := by
    intro s t
    simp only [LamW, binW, Hw, hA, hx]
    push_cast
    congr 2
    ring
  refine ⟨∑ s ∈ W1 n lo hi d, A s, ∑ s ∈ W1 n lo hi d, A s * g s,
    sum_nonneg fun s _ ↦ mul_nonneg (hA0 s) (hg0 s), ?_, ?_, ?_, ?_⟩
  · -- the second moment
    have h1 := sum_prod_choose_mul (W1 n lo hi d) g
    have hsub := filter_W1_subset (n := n) (lo := lo) (hi := hi) (d := d)
    have h2 : ∑ s ∈ W1 n lo hi d, A s * g s ≤ ∑ G ∈ Ω, g (colDeg G) := by
      rw [h1]
      exact sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hg0 _
    have h3 : (∑ G ∈ Ω, g (colDeg G)) ^ 2 ≤ (Ω.card : ℝ) * ∑ G ∈ Ω, g (colDeg G) ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    have h4 : ∑ G ∈ Ω, g (colDeg G) ^ 2
        = (∑ G ∈ Ω, (sig d (colDeg G) - (n : ℝ) * d) ^ 2) / ((n : ℝ) * d) ^ 2 := by
      rw [sum_div]
      refine sum_congr rfl fun G _ ↦ ?_
      simp only [hg, hx]
      rw [sq_abs]
      field_simp
      ring
    have h5 := sum_sig_sq (n := n) hn hd hdn
    have h6 : ∑ G ∈ Ω, g (colDeg G) ^ 2 ≤ C * V0 n d := by
      rw [h4, div_le_iff₀ (by positivity)]
      unfold V0
      linarith
    have hcard : (Ω.card : ℝ) = C := by rw [hΩ, card_powersetCard_graph]
    rw [hcard] at h3
    have hC0 : 0 ≤ C := Nat.cast_nonneg _
    have h7 : (∑ s ∈ W1 n lo hi d, A s * g s) ^ 2 ≤ (∑ G ∈ Ω, g (colDeg G)) ^ 2 :=
      pow_le_pow_left₀ (sum_nonneg fun s _ ↦ mul_nonneg (hA0 s) (hg0 s)) h2 2
    nlinarith [mul_le_mul_of_nonneg_left h6 hC0]
  · have h1 := sum_prod_choose_mul (W1 n lo hi d) (fun _ ↦ (1 : ℝ))
    simp only [mul_one, sum_const, nsmul_eq_mul] at h1
    rw [h1, filter_W1_eq]
    have hsub : badCol n lo hi d ⊆ Ω := filter_subset _ _
    have h2 := card_sdiff_add_card_eq_card hsub
    have h3 : ((Ω \ badCol n lo hi d).card : ℝ) + (badCol n lo hi d).card = Ω.card := by
      exact_mod_cast h2
    rw [hΩ, card_powersetCard_graph] at h3
    linarith
  · rw [sum_product]
    have e : (∑ s ∈ W1 n lo hi d, A s) ^ 2 - (∑ s ∈ W1 n lo hi d, A s * g s) ^ 2
        = ∑ s ∈ W1 n lo hi d, ∑ t ∈ W1 n lo hi d, A s * A t * (1 - g s * g t) := by
      rw [sq, sq, sum_mul_sum, sum_mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun s _ ↦ ?_
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun t _ ↦ by ring
    rw [e]
    refine sum_le_sum fun s hs ↦ sum_le_sum fun t ht ↦ ?_
    rw [hLam]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hA0 s) (hA0 t))
    have hu : |x s * x t| ≤ 1 := by
      rw [abs_mul]; exact (mul_le_mul (hg1 s hs) (hg1 t ht) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have := (exp_half_bounds hu).1
    rwa [abs_mul] at this
  · rw [sum_product]
    have e : (∑ s ∈ W1 n lo hi d, A s) ^ 2 + (∑ s ∈ W1 n lo hi d, A s * g s) ^ 2
        = ∑ s ∈ W1 n lo hi d, ∑ t ∈ W1 n lo hi d, A s * A t * (1 + g s * g t) := by
      rw [sq, sq, sum_mul_sum, sum_mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun s _ ↦ ?_
      rw [← sum_add_distrib]
      exact sum_congr rfl fun t _ ↦ by ring
    rw [e]
    refine sum_le_sum fun s hs ↦ sum_le_sum fun t ht ↦ ?_
    rw [hLam]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hA0 s) (hA0 t))
    have hu : |x s * x t| ≤ 1 := by
      rw [abs_mul]; exact (mul_le_mul (hg1 s hs) (hg1 t ht) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have := (exp_half_bounds hu).2
    rwa [abs_mul] at this

end Erdos725Proof
