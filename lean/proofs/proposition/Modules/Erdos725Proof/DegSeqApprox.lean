/-
Adapted for Lean4Human 6BE8 from https://github.com/MrMineev/erdos725/blob/0f1d00c1d0d34ea2a5dfd5a6c66296522272620c/Erdos725Proof/DegSeqApprox.lean
Upstream proof by Daniel Alex Mineev and Devin (Cognition AI), under Apache-2.0.
This copy adjusts the source for the fixed submission rules.
-/

import Erdos725Proof.DegSeqPRec
import Erdos725Proof.ENear

/-!
# The approximants for the low-density window

`P0`, `Y0`, `kap`: the approximations $s_at_v/M$, $s_as_bt_v(t_v-1)/M^2$ and
$\kappa=\sum_vt_v(t_v-1)/M^2$ for the edge probability, the two-path probability and LW's `bad`
divided by $s_b$; `CloseP`, `CloseY`: closeness of the true values to them on a box of degree
sequences.
-/

open Finset

namespace Erdos725Proof

variable {n : ℕ}

/-- All entries lie in `[lo, hi]`. -/
def InBox (lo hi : ℕ) (f : Fin n → ℕ) : Prop := ∀ c, lo ≤ f c ∧ f c ≤ hi

/-- $s_at_v/M$. -/
noncomputable def P0 (s t : Fin n → ℕ) (a v : Fin n) : ℝ := (s a : ℝ) * t v / ∑ w, (t w : ℝ)

/-- $s_as_bt_v(t_v-1)/M^2$. -/
noncomputable def Y0 (s t : Fin n → ℕ) (a v b : Fin n) : ℝ :=
  (s a : ℝ) * s b * ((t v : ℝ) * (t v - 1)) / (∑ w, (t w : ℝ)) ^ 2

/-- $\kappa(\mathbf t)=\sum_vt_v(t_v-1)/M^2$. -/
noncomputable def kap (t : Fin n → ℕ) : ℝ :=
  (∑ v, (t v : ℝ) * (t v - 1)) / (∑ w, (t w : ℝ)) ^ 2

theorem sum_Y0 (s t : Fin n → ℕ) (a b : Fin n) :
    ∑ v, Y0 s t a v b = (s a : ℝ) * s b * kap t := by
  simp only [Y0, kap, sum_div, mul_sum, mul_div_assoc]

/-- Edge probabilities are within `e^{±ξ}` of `P0` on balanced pairs in the box. -/
def CloseP (n lo hi : ℕ) (ξ : ℝ) : Prop :=
  ∀ s t : Fin n → ℕ, InBox lo hi s → InBox lo hi t → ∑ c, s c = ∑ c, t c →
    ∀ a v, ENear ξ (edgeProb s t a v) (P0 s t a v)

/-- Two-path probabilities are within `e^{±ξ}` of `Y0` on balanced pairs in the box. -/
def CloseY (n lo hi : ℕ) (ξ : ℝ) : Prop :=
  ∀ s t : Fin n → ℕ, InBox lo hi s → InBox lo hi t → ∑ c, s c = ∑ c, t c →
    ∀ a v b, a ≠ b → ENear ξ (pathProb s t a v b) (Y0 s t a v b)

theorem InBox.sum_ge {lo hi : ℕ} {f : Fin n → ℕ} (h : InBox lo hi f) : n * lo ≤ ∑ c, f c :=
  le_sum_of_le fun c ↦ (h c).1

theorem InBox.sum_le {lo hi : ℕ} {f : Fin n → ℕ} (h : InBox lo hi f) : ∑ c, f c ≤ n * hi := by
  have := sum_le_card_nsmul univ f hi fun c _ ↦ (h c).2
  simpa using this

theorem InBox.mono {lo hi lo' hi' : ℕ} {f : Fin n → ℕ} (h : InBox lo hi f) (h1 : lo' ≤ lo)
    (h2 : hi ≤ hi') : InBox lo' hi' f := fun c ↦ ⟨h1.trans (h c).1, (h c).2.trans h2⟩

theorem InBox.sub_single {lo hi : ℕ} {f : Fin n → ℕ} (h : InBox (lo + 1) hi f) (a : Fin n) :
    InBox lo hi (f - Pi.single a 1) := fun c ↦ by
  constructor
  · by_cases hc : c = a
    · subst hc; have := (h c).1; simp; omega
    · have := (h c).1; simp [hc]; omega
  · exact (sub_single_le f a c).trans (h c).2

theorem InBox.add_single {lo hi : ℕ} {f : Fin n → ℕ} (h : InBox lo hi f) (a : Fin n)
    (ha : f a < hi) : InBox lo hi (f + Pi.single a 1) := fun c ↦ by
  constructor
  · exact (h c).1.trans (le_add_single f a c)
  · by_cases hc : c = a
    · subst hc; simp; omega
    · have := (h c).2; simpa [hc] using this

/-- Realisability on a box, real-valued form. -/
theorem degCount_ne_zero_of_inBox {lo hi : ℕ} (hlh : lo ≤ hi) (hn : hi ≤ n)
    (hbig : 6 * (hi * hi) + 2 < n * lo) {s t : Fin n → ℕ} (hs : InBox lo hi s)
    (ht : InBox lo hi t) (hbal : ∑ c, s c = ∑ c, t c) : degCount s t ≠ 0 :=
  (degCount_pos_of_box hlh hn hbig _ s t (fun c ↦ (hs c).1) (fun c ↦ (hs c).2)
    (fun c ↦ (ht c).1) (fun c ↦ (ht c).2) hbal rfl).ne'

end Erdos725Proof
