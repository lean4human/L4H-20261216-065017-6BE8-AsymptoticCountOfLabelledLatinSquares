/-
Adapted for Lean4Human 6BE8 from https://github.com/MrMineev/erdos725/blob/0f1d00c1d0d34ea2a5dfd5a6c66296522272620c/Erdos725Proof/DegSeqRealisable.lean
Upstream proof by Daniel Alex Mineev and Devin (Cognition AI), under Apache-2.0.
This copy adjusts the source for the fixed submission rules.
-/

import Erdos725Proof.DegSeqSwitching

/-!
# Realisability of nearly regular degree sequences

`degCount s t ≠ 0` for every balanced pair `(s, t)` whose entries lie in `[d - ρ, d + ρ]`, when
`n (d - ρ)` exceeds a multiple of `(d + ρ)²` (`degCount_pos_of_box`). This replaces the appeal
to Mirsky's theorem in Liebenau–Wormald, Lemma 2.7. The proof uses only the exact identities of
`DegSeqRecursion.lean` and the switching bound of `DegSeqSwitching.lean`: one unit of degree can
be moved between two columns (`degCount_pos_transfer`), and a cell can be added or removed.
-/

open Finset

namespace Erdos725Proof

variable {n : ℕ}

theorem sub_single_add_single {s : Fin n → ℕ} {a : Fin n} (h : 1 ≤ s a) :
    s - Pi.single a 1 + Pi.single a 1 = s := by
  funext c
  by_cases hc : c = a
  · subst hc; simp [Nat.sub_add_cancel h]
  · simp [hc]

theorem edgeCount_eq_zero_of_col {s t : Fin n → ℕ} {a : Fin n} (h : s a = 0) (v : Fin n) :
    edgeCount s t a v = 0 := by
  have := sum_edgeCount_col s t a
  rw [h, zero_mul] at this
  exact (sum_eq_zero_iff.mp this) v (mem_univ v)

theorem edgeCount_eq_zero_of_sym {s t : Fin n → ℕ} {v : Fin n} (h : t v = 0) (a : Fin n) :
    edgeCount s t a v = 0 := by
  have := sum_edgeCount_sym s t v
  rw [h, zero_mul] at this
  exact (sum_eq_zero_iff.mp this) a (mem_univ a)

theorem pathCount_le_edgeCount (s t : Fin n → ℕ) (a v b : Fin n) :
    pathCount s t a v b ≤ edgeCount s t a v := by
  classical
  unfold pathCount edgeCount
  exact card_le_card fun G hG ↦ by
    rw [mem_filter] at hG ⊢; exact ⟨hG.1, hG.2.1⟩

/-- If all degrees are at most `Δ` and `6 Δ² < ∑ s`, a graph with the cell `(a, v)` contains
`(b, v)` in at most half of the cases. -/
theorem two_mul_pathCount_le {s t : Fin n → ℕ} {Δ : ℕ} (hs : ∀ c, s c ≤ Δ) (ht : ∀ w, t w ≤ Δ)
    (hM : 6 * (Δ * Δ) < ∑ c, s c) {a b : Fin n} (hab : a ≠ b) (v : Fin n) :
    2 * pathCount s t a v b ≤ edgeCount s t a v := by
  rcases Nat.eq_zero_or_pos (s a) with h0 | hsa
  · have := pathCount_le_edgeCount s t a v b
    rw [edgeCount_eq_zero_of_col h0] at this ⊢
    omega
  rcases Nat.eq_zero_or_pos (t v) with h0 | htv
  · have := pathCount_le_edgeCount s t a v b
    rw [edgeCount_eq_zero_of_sym h0] at this ⊢
    omega
  set s' := s - Pi.single a 1 with hs'
  set t' := t - Pi.single v 1 with ht'
  have es : s' + Pi.single a 1 = s := sub_single_add_single hsa
  have et : t' + Pi.single v 1 = t := sub_single_add_single htv
  have hs'le : ∀ c, s' c ≤ Δ := fun c ↦ le_trans (by simp [hs']) (hs c)
  have ht'le : ∀ w, t' w ≤ Δ := fun w ↦ le_trans (by simp [ht']) (ht w)
  have hsum : ∑ c, s' c + 1 = ∑ c, s c := by
    rw [← es]; simp [sum_add_distrib]
  have h1 := pathCount_add s' t' hab v
  have h2 := edgeCount_add s' t' a v
  rw [es, et] at h1 h2
  have h3 := edgeCount_mul_le hs'le ht'le b v
  have h4 := edgeCount_mul_le hs'le ht'le a v
  have hb := edgeCount_le s' t' b v
  have ha := edgeCount_le s' t' a v
  set K := ∑ c, s' c - 2 * (Δ * Δ) with hK
  have hK4 : 4 * (Δ * Δ) ≤ K := by omega
  set D := Δ * Δ
  set N := degCount s' t'
  set Eb := edgeCount s' t' b v
  set Ea := edgeCount s' t' a v
  set E := edgeCount s t a v
  set P := pathCount s t a v b
  have hPE : P ≤ Eb := by omega
  have hN : N = E + Ea := by omega
  -- work in ℤ
  have h3' : (Eb : ℤ) * K ≤ D * N := by
    have : Eb * K ≤ D * N := le_trans h3 (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    exact_mod_cast this
  have h4' : (Ea : ℤ) * K ≤ D * E := by
    have : Ea * K ≤ D * E := by rw [hN] at h4; simpa using h4
    exact_mod_cast this
  have hK4' : (4 : ℤ) * D ≤ K := by exact_mod_cast hK4
  have hPE' : (P : ℤ) ≤ Eb := by exact_mod_cast hPE
  have hN' : (N : ℤ) = E + Ea := by exact_mod_cast hN
  have hD0 : (0 : ℤ) ≤ D := by positivity
  have hE0 : (0 : ℤ) ≤ E := by positivity
  have hP0 : (0 : ℤ) ≤ P := by positivity
  have hEa0 : (0 : ℤ) ≤ Ea := by positivity
  have hEb0 : (0 : ℤ) ≤ Eb := by positivity
  rcases Nat.eq_zero_or_pos K with hK0 | hKpos
  · have : D = 0 := by omega
    have hΔ : Δ = 0 := by
      have : Δ * Δ = 0 := this
      simpa using this
    have := hs a; omega
  have hKpos' : (0 : ℤ) < K := by exact_mod_cast hKpos
  -- P K² ≤ D (K + D) E and D (K + D) ≤ 5 K² / 16
  have s1 : (P : ℤ) * K * K ≤ D * (K + D) * E := by
    have a1 : (P : ℤ) * K ≤ D * N := le_trans (mul_le_mul_of_nonneg_right hPE' hKpos'.le) h3'
    have a2 : (N : ℤ) * K ≤ (K + D) * E := by rw [hN']; nlinarith
    calc (P : ℤ) * K * K ≤ D * N * K := mul_le_mul_of_nonneg_right a1 hKpos'.le
      _ = D * (N * K) := by ring
      _ ≤ D * ((K + D) * E) := mul_le_mul_of_nonneg_left a2 hD0
      _ = D * (K + D) * E := by ring
  have s2 : (16 : ℤ) * (D * (K + D)) ≤ 5 * (K * K) := by nlinarith
  have s3 : (2 : ℤ) * P * (K * K) ≤ E * (K * K) := by nlinarith [mul_nonneg hE0 (mul_nonneg hKpos'.le hKpos'.le)]
  have : (2 : ℤ) * P ≤ E := le_of_mul_le_mul_right s3 (by positivity)
  exact_mod_cast this

/-- One unit of degree can be moved from column `a` to column `b`. -/
theorem degCount_pos_transfer {s t : Fin n → ℕ} {Δ : ℕ} {a b : Fin n}
    (hs : ∀ c, (s + Pi.single a 1 : Fin n → ℕ) c ≤ Δ) (ht : ∀ w, t w ≤ Δ)
    (hM : 6 * (Δ * Δ) < ∑ c, s c) (h : 0 < degCount (s + Pi.single a 1) t) :
    0 < degCount (s + Pi.single b 1) t := by
  by_cases hab : a = b
  · subst hab; exact h
  by_contra h0
  have h0 : degCount (s + Pi.single b 1) t = 0 := by omega
  have hc := ratio_counting s t hab
  have hz : ∑ v, pathCount (s + Pi.single b 1) t a v b = 0 :=
    sum_eq_zero fun v _ ↦ Nat.eq_zero_of_le_zero
      (h0 ▸ (pathCount_le_edgeCount _ _ _ _ _).trans (edgeCount_le _ _ _ _))
  rw [h0, hz] at hc
  have hM' : 6 * (Δ * Δ) < ∑ c, (s + Pi.single a 1 : Fin n → ℕ) c := by
    simp only [Pi.add_apply, sum_add_distrib, sum_pi_single', mem_univ, ite_true]; omega
  have hle : 2 * ∑ v, pathCount (s + Pi.single a 1) t a v b
      ≤ (s a + 1) * degCount (s + Pi.single a 1) t := by
    rw [mul_sum]
    have := sum_edgeCount_col (s + Pi.single a 1) t a
    simp only [Pi.add_apply, Pi.single_eq_same] at this
    rw [← this]
    exact sum_le_sum fun v _ ↦ two_mul_pathCount_le hs ht hM' hab v
  have : 0 < (s a + 1) * degCount (s + Pi.single a 1) t := Nat.mul_pos (by omega) h
  omega

/-- A cell can be added. -/
theorem degCount_pos_add {s t : Fin n → ℕ} {Δ : ℕ} (hs : ∀ c, s c ≤ Δ) (ht : ∀ w, t w ≤ Δ)
    (hM : 2 * (Δ * Δ) < ∑ c, s c) (h : 0 < degCount s t) (a v : Fin n) :
    0 < degCount (s + Pi.single a 1) (t + Pi.single v 1) := by
  have h2 := edgeCount_add s t a v
  have h4 := edgeCount_mul_le hs ht a v
  have hle := edgeCount_le (s + Pi.single a 1) (t + Pi.single v 1) a v
  by_contra h0
  have h0' : edgeCount (s + Pi.single a 1) (t + Pi.single v 1) a v = 0 := by omega
  rw [h0', zero_add] at h2
  rw [h2, Nat.sub_self, mul_zero] at h4
  have hK : 0 < ∑ c, s c - 2 * (Δ * Δ) := by omega
  have := Nat.eq_zero_of_le_zero h4
  rcases Nat.mul_eq_zero.mp this with h' | h' <;> omega

/-- A cell can be removed. -/
theorem degCount_pos_remove {s t : Fin n → ℕ} {Δ : ℕ} {a v : Fin n} (hs : ∀ c, s c ≤ Δ)
    (ht : ∀ w, (t + Pi.single v 1 : Fin n → ℕ) w ≤ Δ) (hM : 6 * (Δ * Δ) + 1 < ∑ w, t w)
    (h : 0 < degCount (s + Pi.single a 1) (t + Pi.single v 1)) : 0 < degCount s t := by
  have hsum := sum_edgeCount_col (s + Pi.single a 1) (t + Pi.single v 1) a
  have hpos : 0 < ∑ w, edgeCount (s + Pi.single a 1) (t + Pi.single v 1) a w := by
    rw [hsum]; exact Nat.mul_pos (by simp) h
  obtain ⟨w, -, hw⟩ := exists_ne_zero_of_sum_ne_zero hpos.ne'
  have htw : 1 ≤ (t + Pi.single v 1 : Fin n → ℕ) w := by
    by_contra h0
    exact hw (edgeCount_eq_zero_of_sym (by omega) a)
  set t'' := (t + Pi.single v 1 : Fin n → ℕ) - Pi.single w 1 with ht''
  have e1 : t'' + Pi.single w 1 = t + Pi.single v 1 := sub_single_add_single htw
  have h2 := edgeCount_add s t'' a w
  rw [e1] at h2
  have hN : 0 < degCount s t'' := by
    have := Nat.pos_of_ne_zero hw; omega
  by_cases hwv : w = v
  · have : t'' = t := by
      funext c; subst hwv
      by_cases hc : c = w
      · subst hc; simp [ht'']
      · simp [ht'']
    rwa [this] at hN
  · have htw1 : 1 ≤ t w := by simpa [hwv] using htw
    set t₀ := t - Pi.single w 1 with ht₀
    have e2 : t₀ + Pi.single w 1 = t := sub_single_add_single htw1
    have e3 : t'' = t₀ + Pi.single v 1 := by
      funext c
      by_cases hc : c = w
      · subst hc; simp [ht'', ht₀, hwv]
      · simp [ht'', ht₀, hc]
    rw [e3, degCount_swap] at hN
    have hb : ∀ c, (t₀ + Pi.single v 1 : Fin n → ℕ) c ≤ Δ := by
      intro c
      refine le_trans ?_ (ht c)
      simp only [Pi.add_apply, ht₀, Pi.sub_apply]
      omega
    have hsumt : ∑ c, t₀ c + 1 = ∑ c, t c := by
      rw [← e2]; simp [sum_add_distrib]
    have := degCount_pos_transfer (b := w) hb hs (by omega) hN
    rwa [e2, degCount_swap] at this

/-- The circulant graph `{(a, a + j) : j < d}` is `d`-regular. -/
theorem degCount_const_pos {d : ℕ} (hd : d ≤ n) :
    0 < degCount (fun _ : Fin n ↦ d) (fun _ ↦ d) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine card_pos.mpr ⟨∅, mem_degGraphs.mpr ⟨?_, ?_⟩⟩ <;> exact funext fun a ↦ a.elim0
  have : NeZero n := ⟨hn.ne'⟩
  have hcard : (univ.filter fun j : Fin n ↦ j.val < d).card = d := by
    have : (univ.filter fun j : Fin n ↦ j.val < d).card = (range d).card := by
      refine card_nbij' (fun j ↦ j.val) (fun i ↦ Fin.ofNat n i) ?_ ?_ ?_ ?_
      · intro j hj; simpa using hj
      · intro i hi
        have hi' : i < d := by simpa using hi
        simp [Fin.ofNat, Nat.mod_eq_of_lt (lt_of_lt_of_le hi' hd), hi']
      · intro j _; exact Fin.ext (by simp [Fin.ofNat, Nat.mod_eq_of_lt j.isLt])
      · intro i hi
        have hi' : i < d := by simpa using hi
        simp [Fin.ofNat, Nat.mod_eq_of_lt (lt_of_lt_of_le hi' hd)]
    rw [this, card_range]
  set G : Graph n := univ.filter fun p ↦ (p.2 - p.1).val < d with hG
  refine card_pos.mpr ⟨G, mem_degGraphs.mpr ⟨funext fun a ↦ ?_, funext fun v ↦ ?_⟩⟩
  · rw [colDeg_eq_card_filter, ← hcard]
    refine card_nbij' (fun v ↦ v - a) (fun j ↦ j + a) ?_ ?_ ?_ ?_
    · intro v hv; simpa [hG] using hv
    · intro j hj; simpa [hG] using hj
    · intro v _; simp
    · intro j _; simp
  · rw [symDeg_eq_card_filter, ← hcard]
    refine card_nbij' (fun a ↦ v - a) (fun j ↦ v - j) ?_ ?_ ?_ ?_
    · intro a ha; simpa [hG] using ha
    · intro j hj; simpa [hG] using hj
    · intro a _; simp
    · intro j _; simp

/-- Total distance of a sequence from the uniform value `d`. -/
def devSum (d : ℕ) (f : Fin n → ℕ) : ℕ := ∑ c, ((f c - d) + (d - f c))

theorem devSum_eq_zero {d : ℕ} {f : Fin n → ℕ} (h : devSum d f = 0) : f = fun _ ↦ d := by
  funext c
  have := (sum_eq_zero_iff.mp h) c (mem_univ c)
  omega

theorem sum_add_single (f : Fin n → ℕ) (a : Fin n) :
    ∑ c, (f + Pi.single a 1 : Fin n → ℕ) c = ∑ c, f c + 1 := by
  simp only [Pi.add_apply, sum_add_distrib, sum_pi_single', mem_univ, ite_true]

theorem sum_sub_single {f : Fin n → ℕ} {a : Fin n} (h : 1 ≤ f a) :
    ∑ c, (f - Pi.single a 1 : Fin n → ℕ) c + 1 = ∑ c, f c := by
  rw [← sum_add_single, sub_single_add_single h]

theorem devSum_sub_single {d : ℕ} {f : Fin n → ℕ} {a : Fin n} (h : d < f a) :
    devSum d (f - Pi.single a 1) + 1 = devSum d f := by
  unfold devSum
  rw [← add_sum_erase univ _ (mem_univ a), ← add_sum_erase univ (fun c ↦ (f c - d) + (d - f c))
    (mem_univ a)]
  have : ∑ c ∈ univ.erase a, (((f - Pi.single a 1 : Fin n → ℕ) c - d)
      + (d - (f - Pi.single a 1 : Fin n → ℕ) c)) = ∑ c ∈ univ.erase a, ((f c - d) + (d - f c)) :=
    sum_congr rfl fun c hc ↦ by simp [(mem_erase.mp hc).1]
  rw [this]
  simp only [Pi.sub_apply, Pi.single_eq_same]
  omega

theorem devSum_add_single {d : ℕ} {f : Fin n → ℕ} {a : Fin n} (h : f a < d) :
    devSum d (f + Pi.single a 1) + 1 = devSum d f := by
  unfold devSum
  rw [← add_sum_erase univ _ (mem_univ a), ← add_sum_erase univ (fun c ↦ (f c - d) + (d - f c))
    (mem_univ a)]
  have : ∑ c ∈ univ.erase a, (((f + Pi.single a 1 : Fin n → ℕ) c - d)
      + (d - (f + Pi.single a 1 : Fin n → ℕ) c)) = ∑ c ∈ univ.erase a, ((f c - d) + (d - f c)) :=
    sum_congr rfl fun c hc ↦ by simp [(mem_erase.mp hc).1]
  rw [this]
  simp only [Pi.add_apply, Pi.single_eq_same]
  omega

theorem sub_single_le (f : Fin n → ℕ) (a c : Fin n) : (f - Pi.single a 1 : Fin n → ℕ) c ≤ f c := by
  simp

theorem le_add_single (f : Fin n → ℕ) (a c : Fin n) : f c ≤ (f + Pi.single a 1 : Fin n → ℕ) c := by
  simp

theorem sub_single_ge {lo d : ℕ} {f : Fin n → ℕ} {a : Fin n} (hlo : ∀ c, lo ≤ f c) (hd : lo ≤ d)
    (h : d < f a) (c : Fin n) : lo ≤ (f - Pi.single a 1 : Fin n → ℕ) c := by
  by_cases hc : c = a
  · subst hc; simp; omega
  · simpa [hc] using hlo c

theorem add_single_le {hi d : ℕ} {f : Fin n → ℕ} {a : Fin n} (hhi : ∀ c, f c ≤ hi) (hd : d ≤ hi)
    (h : f a < d) (c : Fin n) : (f + Pi.single a 1 : Fin n → ℕ) c ≤ hi := by
  by_cases hc : c = a
  · subst hc; simp; omega
  · simpa [hc] using hhi c

theorem le_sum_of_le {lo : ℕ} {f : Fin n → ℕ} (hlo : ∀ c, lo ≤ f c) : n * lo ≤ ∑ c, f c := by
  have := card_nsmul_le_sum univ f lo fun c _ ↦ hlo c
  simpa using this

/-- **Realisability** (in place of LW Lemma 2.7). Every balanced pair of sequences with entries
in `[lo, hi]` is the degree sequence of a bipartite graph, if `6 hi² + 2 < n lo` and `hi ≤ n`. -/
theorem degCount_pos_of_box {lo hi : ℕ} (hlh : lo ≤ hi) (hn : hi ≤ n)
    (hbig : 6 * (hi * hi) + 2 < n * lo) :
    ∀ (k : ℕ) (s t : Fin n → ℕ), (∀ c, lo ≤ s c) → (∀ c, s c ≤ hi) → (∀ c, lo ≤ t c) →
      (∀ c, t c ≤ hi) → ∑ c, s c = ∑ c, t c → devSum lo s + devSum lo t = k →
      0 < degCount s t := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k IH =>
  intro s t hs1 hs2 ht1 ht2 hbal hk
  -- with `d = lo` every entry is `≥ d`
  by_cases hs : ∃ a, lo < s a
  · obtain ⟨a, ha⟩ := hs
    have ht : ∃ v, lo < t v := by
      by_contra hno
      have : t = fun _ ↦ lo := funext fun c ↦ le_antisymm (not_lt.mp fun h ↦ hno ⟨c, h⟩) (ht1 c)
      have hlt : ∑ c, t c < ∑ c, s c := by
        rw [this]
        exact sum_lt_sum (fun c _ ↦ hs1 c) ⟨a, mem_univ a, ha⟩
      omega
    obtain ⟨v, hv⟩ := ht
    obtain ⟨s₀, hs₀⟩ : ∃ s₀, s₀ = s - Pi.single a 1 := ⟨_, rfl⟩
    obtain ⟨t₀, ht₀⟩ : ∃ t₀, t₀ = t - Pi.single v 1 := ⟨_, rfl⟩
    have ha1 : 1 ≤ s a := by omega
    have hv1 : 1 ≤ t v := by omega
    have es : s₀ + Pi.single a 1 = s := hs₀ ▸ sub_single_add_single ha1
    have et : t₀ + Pi.single v 1 = t := ht₀ ▸ sub_single_add_single hv1
    have hs₀hi : ∀ c, s₀ c ≤ hi := fun c ↦ hs₀ ▸ (sub_single_le s a c).trans (hs2 c)
    have ht₀hi : ∀ c, t₀ c ≤ hi := fun c ↦ ht₀ ▸ (sub_single_le t v c).trans (ht2 c)
    have hs₀lo : ∀ c, lo ≤ s₀ c := hs₀ ▸ sub_single_ge hs1 le_rfl ha
    have ht₀lo : ∀ c, lo ≤ t₀ c := ht₀ ▸ sub_single_ge ht1 le_rfl hv
    have h1 : ∑ c, s₀ c + 1 = ∑ c, s c := hs₀ ▸ sum_sub_single ha1
    have h2 : ∑ c, t₀ c + 1 = ∑ c, t c := ht₀ ▸ sum_sub_single hv1
    have h3 : devSum lo s₀ + 1 = devSum lo s := hs₀ ▸ devSum_sub_single ha
    have h4 : devSum lo t₀ + 1 = devSum lo t := ht₀ ▸ devSum_sub_single hv
    have := IH (devSum lo s₀ + devSum lo t₀) (by omega) s₀ t₀ hs₀lo hs₀hi ht₀lo ht₀hi
      (by omega) rfl
    have hlow := le_sum_of_le hs₀lo
    have := degCount_pos_add hs₀hi ht₀hi (by omega) this a v
    rwa [es, et] at this
  · have hsc : s = fun _ ↦ lo :=
      funext fun c ↦ le_antisymm (not_lt.mp fun h ↦ hs ⟨c, h⟩) (hs1 c)
    have htc : t = fun _ ↦ lo := by
      by_contra hne
      have : ∃ v, lo < t v := by
        by_contra hno
        exact hne (funext fun c ↦ le_antisymm (not_lt.mp fun h ↦ hno ⟨c, h⟩) (ht1 c))
      obtain ⟨v, hv⟩ := this
      have hlt : ∑ c, s c < ∑ c, t c := by
        rw [hsc]
        exact sum_lt_sum (fun c _ ↦ ht1 c) ⟨v, mem_univ v, hv⟩
      omega
    rw [hsc, htc]
    exact degCount_const_pos (hlh.trans hn)

end Erdos725Proof
