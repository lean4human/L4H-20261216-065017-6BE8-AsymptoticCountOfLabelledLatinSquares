/-
Adapted for Lean4Human 6BE8 from https://github.com/MrMineev/erdos725/blob/0f1d00c1d0d34ea2a5dfd5a6c66296522272620c/Erdos725Proof/SpectralFourP.lean
Upstream proof by Daniel Alex Mineev and Devin (Cognition AI), under Apache-2.0.
This copy adjusts the source for the fixed submission rules.
-/

import Erdos725Proof.SpectralMu

/-!
# Section 8: the three exchangeability bounds behind Corollary `cor:four`

From Lemma `lem:Xp` (`Spectral.xp_of_mu`) and the bounds under `μ_K` of `SpectralMu.lean`: at
level `J`, for the matched vertex `x` (`x.val = J`) and the three top labels `tA`, `tB`, `tC`,

* `Spectral.p_link`: `P_J(Link ∩ Link tC x x tB) ≤ 1.6 P_J(Link) / (n - 3) + e^{-n}`;
* `Spectral.p_touch`: `P_J(Link ∩ {x touches tA, tB}) ≤ 12.8 P_J(Link) / (n - 3) + e^{-n}`;
* `Spectral.p_inv_touch`: `P_J(Z ∩ B₉) ≤ 12.8 P_J(Z) / (n - 3) + e^{-n}` for the bad event
  `Z = SwBad` of the symbol switch in the column `x`.
-/

open Finset LatinAsymptotics.Switching

namespace Erdos725Proof.Spectral

variable {m n : ℕ}

/-- The conclusion of Lemma `lem:Xp` (`Spectral.xp_of_mu`) at a level `J`. -/
def XpAt (m n J : ℕ) : Prop :=
  ∀ CP SP CZ SZ : Finset (Fin n), CP.card ≤ 4 → SP.card ≤ 4 → CP.card ≤ n - J →
    SP.card ≤ n - J → (∀ c ∈ CP, J ≤ c.val) → (∀ s ∈ SP, J ≤ s.val) →
    CZ.card ≤ 4 → SZ.card ≤ 4 → CZ.card ≤ n - J →
    SZ.card ≤ n - J → (∀ c ∈ CZ, J ≤ c.val) → (∀ s ∈ SZ, J ≤ s.val) →
    ∀ P Z : PRect m n → Prop, InLabels CP SP P → InLabels CZ SZ Z →
    ∀ c : ℝ, 0 ≤ c → c ≤ 4 → ((n : ℝ) - 3) * Wt J P ≤ c * Wt J Z →
      Setting.prob J P ≤ 3.2 * c * Setting.prob J Z / ((n : ℝ) - 3) + Real.exp (-(n : ℝ))

theorem xpAt : ∃ n₃ : ℕ, ∀ n : ℕ, n₃ ≤ n → ∀ m : ℕ, 1 ≤ m → m < n →
    (n : ℝ) ^ (11 / 20 : ℝ) ≤ ((n - m : ℕ) : ℝ) → ∀ J : ℕ, J ≤ n - 1 → XpAt m n J :=
  xp_of_mu

theorem prob_mono (J : ℕ) {P Q : PRect m n → Prop} (h : ∀ R ∈ Om m n J, P R → Q R) :
    Setting.prob J P ≤ Setting.prob J Q :=
  div_le_div_of_nonneg_right (by exact_mod_cast cnt_le h) (Nat.cast_nonneg _)

section
variable (hn : 3 ≤ n) {J : ℕ} (hJ : J + 4 ≤ n)


include hJ

theorem free4 (a b c d : Fin n) (ha : J ≤ a.val) (hb : J ≤ b.val) (hc : J ≤ c.val)
    (hd : J ≤ d.val) : ({a, b, c, d} : Finset (Fin n)).card ≤ 4 ∧
      ({a, b, c, d} : Finset (Fin n)).card ≤ n - J ∧
      ∀ v ∈ ({a, b, c, d} : Finset (Fin n)), J ≤ v.val := by
  have h4 := card_le_four (a := a) (b := b) (c := c) (d := d)
  refine ⟨h4, by omega, fun v hv ↦ ?_⟩
  simp only [mem_insert, mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl <;> assumption

/-- The bound for `cor:four`(ii). -/
theorem p_link (hX : XpAt m n J) {x : Fin n} (hx : x.val = J) :
    Setting.prob (m := m) J (fun R ↦ Link R (top (two_le hn)) (top' (two_le hn)) (top (two_le hn)) (top' (two_le hn)) ∧ Link R (top'' hn) x x (top' (two_le hn)))
      ≤ 3.2 * (1 / 2) * Setting.prob (m := m) J (fun R ↦ Link R (top (two_le hn)) (top' (two_le hn)) (top (two_le hn)) (top' (two_le hn))) / ((n : ℝ) - 3)
        + Real.exp (-(n : ℝ)) := by
  have vA : J ≤ ((top (two_le hn))).val := by simp; omega
  have vB : J ≤ ((top' (two_le hn))).val := by simp; omega
  have vC : J ≤ ((top'' hn)).val := by simp; omega
  have vx : J ≤ x.val := hx.ge
  have nA : x ≠ (top (two_le hn)) := by intro e; have := congrArg Fin.val e; simp at this; omega
  have nB : x ≠ (top' (two_le hn)) := by intro e; have := congrArg Fin.val e; simp at this; omega
  obtain ⟨c1, c2, c3⟩ := free4 hJ (top (two_le hn)) (top' (two_le hn)) (top'' hn) x vA vB vC vx
  obtain ⟨s1, s2, s3⟩ := free4 hJ (top (two_le hn)) (top' (two_le hn)) x x vA vB vx vx
  obtain ⟨z1, z2, z3⟩ := free4 hJ (top (two_le hn)) (top' (two_le hn)) (top' (two_le hn)) (top' (two_le hn)) vA vB vB vB
  refine hX _ _ _ _ c1 s1 c2 s2 c3 s3 z1 z1 z2 z2 z3 z3 _ _ ?_ ?_ (1 / 2) (by norm_num)
    (by norm_num) ?_
  · intro π π' hπ hπ' R hR
    have l1 := link_act (π := π) (π' := π') hR (c := (top (two_le hn))) (c' := (top' (two_le hn))) (s := (top (two_le hn))) (g := (top' (two_le hn)))
    have l2 := link_act (π := π) (π' := π') hR (c := (top'' hn)) (c' := x) (s := x) (g := (top' (two_le hn)))
    rw [hπ (top (two_le hn)) (by simp), hπ (top' (two_le hn)) (by simp), hπ' (top (two_le hn)) (by simp), hπ' (top' (two_le hn)) (by simp)] at l1
    rw [hπ (top'' hn) (by simp), hπ x (by simp), hπ' x (by simp), hπ' (top' (two_le hn)) (by simp)] at l2
    exact and_congr l1 l2
  · intro π π' hπ hπ' R hR
    have l1 := link_act (π := π) (π' := π') hR (c := (top (two_le hn))) (c' := (top' (two_le hn))) (s := (top (two_le hn))) (g := (top' (two_le hn)))
    rwa [hπ (top (two_le hn)) (by simp), hπ (top' (two_le hn)) (by simp), hπ' (top (two_le hn)) (by simp), hπ' (top' (two_le hn)) (by simp)] at l1
  · have h := mu_link (m := m) J (c := (top (two_le hn))) (c' := (top' (two_le hn))) (f := (top'' hn)) (x := x) (s := (top (two_le hn))) (h := (top' (two_le hn)))
      (y := x) (top''_ne_top hn) (top''_ne_top' hn) nA nB nA nB
    have h0 := Wt_nonneg (m := m) J (fun R ↦ Link R (top (two_le hn)) (top' (two_le hn)) (top (two_le hn)) (top' (two_le hn)) ∧ Link R (top'' hn) x x (top' (two_le hn)))
    nlinarith

/-- The bound for `cor:four`(iii) and for the second step of `cor:four`(iv). -/
theorem p_touch (hX : XpAt m n J) {x : Fin n} (hx : x.val = J) (a b : Fin n) (ha : J ≤ a.val) (hb : J ≤ b.val) :
    Setting.prob (m := m) J (fun R ↦ Link R (top (two_le hn)) (top' (two_le hn)) (top (two_le hn)) (top' (two_le hn)) ∧
        (TouchPair a b (top (two_le hn)) (top' (two_le hn)) x R ∨ TouchPair b a (top (two_le hn)) (top' (two_le hn)) x R))
      ≤ 3.2 * 4 * Setting.prob (m := m) J (fun R ↦ Link R (top (two_le hn)) (top' (two_le hn)) (top (two_le hn)) (top' (two_le hn))) / ((n : ℝ) - 3)
        + Real.exp (-(n : ℝ)) := by
  have vA : J ≤ ((top (two_le hn))).val := by simp; omega
  have vB : J ≤ ((top' (two_le hn))).val := by simp; omega
  have vx : J ≤ x.val := hx.ge
  have nA : x ≠ (top (two_le hn)) := by intro e; have := congrArg Fin.val e; simp at this; omega
  have nB : x ≠ (top' (two_le hn)) := by intro e; have := congrArg Fin.val e; simp at this; omega
  obtain ⟨c1, c2, c3⟩ := free4 hJ (top (two_le hn)) (top' (two_le hn)) x x vA vB vx vx
  obtain ⟨s1, s2, s3⟩ := free4 hJ (top (two_le hn)) (top' (two_le hn)) a b vA vB ha hb
  obtain ⟨z1, z2, z3⟩ := free4 hJ (top (two_le hn)) (top' (two_le hn)) (top' (two_le hn)) (top' (two_le hn)) vA vB vB vB
  refine hX _ _ _ _ c1 s1 c2 s2 c3 s3 z1 z1 z2 z2 z3 z3 _ _ ?_ ?_ 4 (by norm_num)
    (by norm_num) ?_
  · intro π π' hπ hπ' R hR
    have l1 := link_act (π := π) (π' := π') hR (c := (top (two_le hn))) (c' := (top' (two_le hn))) (s := (top (two_le hn))) (g := (top' (two_le hn)))
    rw [hπ (top (two_le hn)) (by simp), hπ (top' (two_le hn)) (by simp), hπ' (top (two_le hn)) (by simp), hπ' (top' (two_le hn)) (by simp)] at l1
    have t : ∀ p q d : Fin n, π' p = p → π' q = q → π d = d →
        (Touch (act π π' R) p q x d ↔ Touch R p q x d) := fun p q d hp hq hd ↦ by
      have := touch_act (π := π) (π' := π') hR p q x d
      rwa [hp, hq, hd, hπ x (by simp)] at this
    have ea := hπ' a (by simp)
    have eb := hπ' b (by simp)
    have eA := hπ (top (two_le hn)) (by simp)
    have eB := hπ (top' (two_le hn)) (by simp)
    simp only [TouchPair, t _ _ _ ea eb eA, t _ _ _ ea eb eB, t _ _ _ eb ea eA,
      t _ _ _ eb ea eB, l1]
  · intro π π' hπ hπ' R hR
    have l1 := link_act (π := π) (π' := π') hR (c := (top (two_le hn))) (c' := (top' (two_le hn))) (s := (top (two_le hn))) (g := (top' (two_le hn)))
    rwa [hπ (top (two_le hn)) (by simp), hπ (top' (two_le hn)) (by simp), hπ' (top (two_le hn)) (by simp), hπ' (top' (two_le hn)) (by simp)] at l1
  · have h := mu_touch (m := m) J (c := (top (two_le hn))) (c' := (top' (two_le hn))) (v := x) (g := a) (k := b) nA nB
      (fun R ↦ Link R (top (two_le hn)) (top' (two_le hn)) (top (two_le hn)) (top' (two_le hn))) (fun w hw hw' R hR ↦ by
        have l1 := link_act (π := Equiv.swap x w) (π' := 1) hR (c := (top (two_le hn))) (c' := (top' (two_le hn))) (s := (top (two_le hn)))
          (g := (top' (two_le hn)))
        rwa [Equiv.swap_apply_of_ne_of_ne nA.symm hw.symm,
          Equiv.swap_apply_of_ne_of_ne nB.symm hw'.symm] at l1)
    have h0 := Wt_nonneg (m := m) J (fun R ↦ Link R (top (two_le hn)) (top' (two_le hn)) (top (two_le hn)) (top' (two_le hn)) ∧
        (TouchPair a b (top (two_le hn)) (top' (two_le hn)) x R ∨ TouchPair b a (top (two_le hn)) (top' (two_le hn)) x R))
    nlinarith

/-- The bound for the first step of `cor:four`(iv). -/
theorem p_inv_touch (hX : XpAt m n J) {x : Fin n} (hx : x.val = J) (a b : Fin n)
    (ha : a ∈ ({(top (two_le hn)), (top' (two_le hn)), (top'' hn)} : Finset (Fin n))) (hb : b ∈ ({(top (two_le hn)), (top' (two_le hn)), (top'' hn)} : Finset (Fin n))) :
    Setting.prob (m := m) J (fun R ↦ SwBad (top (two_le hn)) (top' (two_le hn)) (top (two_le hn)) (top' (two_le hn)) a b x R ∧
        Setting.B9 x (top'' hn) (top' (two_le hn)) (top'' hn) R)
      ≤ 3.2 * 4 * Setting.prob (m := m) J (SwBad (top (two_le hn)) (top' (two_le hn)) (top (two_le hn)) (top' (two_le hn)) a b x) / ((n : ℝ) - 3)
        + Real.exp (-(n : ℝ)) := by
  have vA : J ≤ ((top (two_le hn))).val := by simp; omega
  have vB : J ≤ ((top' (two_le hn))).val := by simp; omega
  have vC : J ≤ ((top'' hn)).val := by simp; omega
  have vx : J ≤ x.val := hx.ge
  have nS : x ∉ ({(top (two_le hn)), (top' (two_le hn)), (top'' hn)} : Finset (Fin n)) := by
    simp only [mem_insert, mem_singleton, not_or]
    refine ⟨?_, ?_, ?_⟩ <;> · intro e; have := congrArg Fin.val e; simp at this; omega
  obtain ⟨c1, c2, c3⟩ := free4 hJ (top (two_le hn)) (top' (two_le hn)) x (top'' hn) vA vB vx vC
  obtain ⟨s1, s2, s3⟩ := free4 hJ (top (two_le hn)) (top' (two_le hn)) (top'' hn) x vA vB vC vx
  obtain ⟨z1, z2, z3⟩ := free4 hJ (top (two_le hn)) (top' (two_le hn)) x x vA vB vx vx
  obtain ⟨y1, y2, y3⟩ := free4 hJ (top (two_le hn)) (top' (two_le hn)) (top'' hn) (top'' hn) vA vB vC vC
  have hSsub : ∀ {π' : Equiv.Perm (Fin n)} {S : Finset (Fin n)},
      ({(top (two_le hn)), (top' (two_le hn)), (top'' hn)} : Finset (Fin n)) ⊆ S → (∀ s ∈ S, π' s = s) → π' a = a ∧ π' b = b :=
    fun hS h ↦ ⟨h a (hS ha), h b (hS hb)⟩
  refine hX _ _ _ _ c1 s1 c2 s2 c3 s3 z1 y1 z2 y2 z3 y3 _ _ ?_ ?_ 4 (by norm_num)
    (by norm_num) ?_
  · intro π π' hπ hπ' R hR
    obtain ⟨ea, eb⟩ := hSsub (S := {(top (two_le hn)), (top' (two_le hn)), (top'' hn), x}) (by intro v; simp; tauto) hπ'
    have l1 := swBad_act π π' hR (top (two_le hn)) (top' (two_le hn)) (top (two_le hn)) (top' (two_le hn)) a b x
    rw [hπ (top (two_le hn)) (by simp), hπ (top' (two_le hn)) (by simp), hπ' (top (two_le hn)) (by simp), hπ' (top' (two_le hn)) (by simp), ea, eb,
      hπ x (by simp)] at l1
    have t : ∀ p q v d : Fin n, π p = p → π q = q → π' v = v → π' d = d →
        (Touch (inv (act π π' R)) p q v d ↔ Touch (inv R) p q v d) :=
      fun p q v d hp hq hv hd ↦ by
        have := touch_act (π := π') (π' := π) (isLatin_inv hR) p q v d
        rwa [hp, hq, hv, hd, ← inv_act] at this
    have ex := hπ x (by simp)
    have eC := hπ (top'' hn) (by simp)
    have ex' := hπ' x (by simp)
    have eB' := hπ' (top' (two_le hn)) (by simp)
    have eC' := hπ' (top'' hn) (by simp)
    simp only [Setting.B9, TouchPair, t _ _ _ _ ex eC ex' eB', t _ _ _ _ ex eC ex' eC',
      t _ _ _ _ eC ex ex' eB', t _ _ _ _ eC ex ex' eC', l1]
  · intro π π' hπ hπ' R hR
    obtain ⟨ea, eb⟩ := hSsub (S := {(top (two_le hn)), (top' (two_le hn)), (top'' hn), (top'' hn)}) (by intro v; simp) hπ'
    have l1 := swBad_act π π' hR (top (two_le hn)) (top' (two_le hn)) (top (two_le hn)) (top' (two_le hn)) a b x
    rwa [hπ (top (two_le hn)) (by simp), hπ (top' (two_le hn)) (by simp), hπ' (top (two_le hn)) (by simp), hπ' (top' (two_le hn)) (by simp), ea, eb,
      hπ x (by simp)] at l1
  · have h := mu_inv_touch (m := m) J (x := x) (f := (top'' hn)) (a := (top' (two_le hn))) (b := (top'' hn)) (y := x)
      {(top (two_le hn)), (top' (two_le hn)), (top'' hn)} (by simp) (by simp) nS (SwBad (top (two_le hn)) (top' (two_le hn)) (top (two_le hn)) (top' (two_le hn)) a b x) (fun w hw R hR ↦ by
        have e : ∀ s ∈ ({(top (two_le hn)), (top' (two_le hn)), (top'' hn)} : Finset (Fin n)), Equiv.swap x w s = s := fun s hs ↦
          Equiv.swap_apply_of_ne_of_ne (fun e ↦ nS (e ▸ hs)) (fun e ↦ hw (e ▸ hs))
        have l1 := swBad_act 1 (Equiv.swap x w) hR (top (two_le hn)) (top' (two_le hn)) (top (two_le hn)) (top' (two_le hn)) a b x
        rwa [e (top (two_le hn)) (by simp), e (top' (two_le hn)) (by simp), e a ha, e b hb] at l1)
    have h0 := Wt_nonneg (m := m) J (fun R ↦ SwBad (top (two_le hn)) (top' (two_le hn)) (top (two_le hn)) (top' (two_le hn)) a b x R ∧
        (TouchPair x (top'' hn) (top' (two_le hn)) (top'' hn) x (inv R) ∨ TouchPair (top'' hn) x (top' (two_le hn)) (top'' hn) x (inv R)))
    have hc : ((({(top (two_le hn)), (top' (two_le hn)), (top'' hn)} : Finset (Fin n)).card : ℕ) : ℝ) ≤ 3 := by
      exact_mod_cast card_le_three
    have h' : ((n : ℝ) - 3) * Wt (m := m) J (fun R ↦ SwBad (top (two_le hn)) (top' (two_le hn)) (top (two_le hn)) (top' (two_le hn)) a b x R ∧
        (TouchPair x (top'' hn) (top' (two_le hn)) (top'' hn) x (inv R) ∨ TouchPair (top'' hn) x (top' (two_le hn)) (top'' hn) x (inv R)))
        ≤ 4 * Wt (m := m) J (SwBad (top (two_le hn)) (top' (two_le hn)) (top (two_le hn)) (top' (two_le hn)) a b x) := by nlinarith
    exact h'

end

end Erdos725Proof.Spectral
