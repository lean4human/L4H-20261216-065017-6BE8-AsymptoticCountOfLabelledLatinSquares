/-
Adapted for Lean4Human 6BE8 from https://github.com/MrMineev/erdos725/blob/0f1d00c1d0d34ea2a5dfd5a6c66296522272620c/Erdos725Proof/MidParams.lean
Upstream proof by Daniel Alex Mineev and Devin (Cognition AI), under Apache-2.0.
This copy adjusts the source for the fixed submission rules.
-/

import Erdos725Proof.FiniteCount

/-!
# The count of regular graphs with explicit parameters

`mid_finite`: for `11 ≤ u`, `16 u ≤ d`, `20 d ≤ n` the number of `d`-regular graphs is
`regForm n d` up to the relative error `4 midX + 6 midβ`, where the good box is
`[d - 2u, d + 2u]` and two rounds of the iteration are used.
-/

open Finset Real

namespace Erdos725Proof

variable {n : ℕ}

/-- The parameter `θ`. -/
noncomputable def midθ (n d : ℕ) : ℝ := 4 * (d : ℝ) / n

/-- The parameter `ζ`. -/
noncomputable def midζ (n d u : ℕ) : ℝ := (640 * (u : ℝ) ^ 2 + 4 * d) / ((n : ℝ) * d)

/-- The total comparison error. -/
noncomputable def midX (n d u : ℕ) : ℝ :=
  ((2 * n * ((d + 2 * u) - (d - 2 * u)) : ℕ) : ℝ)
    * cmpδ n (d + 2 * u) d (midθ n d) (eta (midθ n d) (midζ n d u) 2)

/-- The tail bound for one column. -/
noncomputable def midτ (d u : ℕ) : ℝ := 3 * (d : ℝ) * exp (-((u : ℝ) ^ 2 / (2 * d)))

/-- The total mass error. -/
noncomputable def midβ (n d u : ℕ) : ℝ := n * midτ d u + V0 n d

theorem pow_le_exp_of_le {ρ x : ℝ} (hρ0 : 0 ≤ ρ) (hx : 0 ≤ x) (hρ : ρ ≤ 1 - x) (u : ℕ) :
    ρ ^ (u + 1) ≤ exp (-(u * x)) := by
  have h1 : ρ ≤ exp (-x) := hρ.trans (by linarith [add_one_le_exp (-x)])
  have hρ1 : ρ ≤ 1 := by linarith
  calc ρ ^ (u + 1) ≤ ρ ^ u := pow_le_pow_of_le_one hρ0 hρ1 (Nat.le_succ u)
    _ ≤ exp (-x) ^ u := pow_le_pow_left₀ hρ0 h1 u
    _ = exp (-(u * x)) := by rw [← exp_nat_mul]; ring_nf

theorem exp_le_one_add_two_mul {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1 / 2) : exp y ≤ 1 + 2 * y := by
  have h := add_one_le_exp (-y)
  have he : exp y * exp (-y) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have h3 : exp y * (1 - y) ≤ 1 := by
    rw [← he]; exact mul_le_mul_of_nonneg_left (by linarith) (exp_pos y).le
  refine le_of_mul_le_mul_right (h3.trans ?_) (by linarith : (0 : ℝ) < 1 - y)
  nlinarith

/-- The tail bound for one column. -/
theorem mid_tail {d u : ℕ} (hu : 11 ≤ u) (hud : 16 * u ≤ d) (hdn : 20 * d ≤ n) (a : Fin n) :
    (((powersetCard (n * d) (univ : Graph n)).filter
        fun G ↦ colDeg G a < d - 2 * u ∨ d + 2 * u < colDeg G a).card : ℝ)
      ≤ ((n * n).choose (n * d) : ℝ) * midτ d u := by
  classical
  set Ω := powersetCard (n * d) (univ : Graph n)
  set C : ℝ := ((n * n).choose (n * d) : ℝ)
  have hC0 : 0 ≤ C := Nat.cast_nonneg _
  have hur : (11 : ℝ) ≤ u := by exact_mod_cast hu
  have hudr : 16 * (u : ℝ) ≤ d := by exact_mod_cast hud
  have hdnr : 20 * (d : ℝ) ≤ n := by exact_mod_cast hdn
  have hd0 : (0 : ℝ) < d := by linarith
  have hu0 : (0 : ℝ) < u := by linarith
  have hnm : n ≤ n * d := Nat.le_mul_of_pos_right n (by omega)
  have hm : n * d ≤ n * n - n := by
    have : n * (d + 1) ≤ n * n := Nat.mul_le_mul_left n (by omega)
    rw [Nat.mul_add, Nat.mul_one] at this
    omega
  set T : ℝ := exp (-((u : ℝ) ^ 2 / (2 * d))) with hT
  have hT0 : 0 < T := exp_pos _
  -- upper tail
  have hup : (((Ω.filter fun G ↦ d + 2 * u + 1 ≤ colDeg G a).card : ℝ)) ≤ C * (2 * d * T) := by
    have hρ0 : (0 : ℝ) ≤ (d : ℝ) / (d + u) := by positivity
    have hρ1 : (d : ℝ) / (d + u) < 1 := by rw [div_lt_one (by positivity)]; linarith
    have key := upper_tail (m := n * d) (k₀ := d + u) (k₁ := d + 2 * u + 1)
      (ρ := (d : ℝ) / (d + u)) a hnm hm (by omega) (by omega) hρ0 hρ1 (by
        push_cast
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        have hA : (0 : ℝ) ≤ (n : ℝ) - (d + u) := by linarith
        have hB : (0 : ℝ) ≤ (n : ℝ) * n - n - n * d := by nlinarith
        calc ((n : ℝ) - (d + u)) * ((n : ℝ) * d - (d + u)) * (d + u)
            ≤ ((n : ℝ) - (d + u)) * ((n : ℝ) * d) * (d + u) := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hA) (by positivity)
              linarith
          _ ≤ (d : ℝ) * ((d + u) * ((n : ℝ) * n - n - n * d)) := by
              have : ((n : ℝ) - (d + u)) * n ≤ (n : ℝ) * n - n - n * d := by nlinarith
              have h2 := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ d * (d + u))
              linarith
          _ ≤ (d : ℝ) * (((d : ℝ) + u + 1) * ((n : ℝ) * n - n - n * d + (d + u) + 1)) := by
              refine mul_le_mul_of_nonneg_left ?_ hd0.le
              exact mul_le_mul (by linarith) (by linarith) hB (by positivity))
    have e : d + 2 * u + 1 - (d + u) = u + 1 := by omega
    rw [e] at key
    refine key.trans ?_
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC0
    have h1 : ((d : ℝ) / (d + u)) ^ (u + 1) ≤ exp (-(u * ((u : ℝ) / (d + u)))) :=
      pow_le_exp_of_le hρ0 (by positivity) (by rw [le_sub_iff_add_le, ← add_div, div_le_one (by positivity)]) u
    have h2 : exp (-(u * ((u : ℝ) / (d + u)))) ≤ T := by
      rw [hT]
      refine exp_le_exp.mpr (neg_le_neg ?_)
      rw [← mul_div_assoc, ← sq]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have h3 : 1 - (d : ℝ) / (d + u) = u / (d + u) := by field_simp; ring
    rw [h3, div_le_iff₀ (by positivity)]
    have h4 : (1 : ℝ) ≤ 2 * d * (u / (d + u)) := by
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
      nlinarith
    calc ((d : ℝ) / (d + u)) ^ (u + 1) ≤ T * 1 := by rw [mul_one]; exact h1.trans h2
      _ ≤ T * (2 * d * (u / (d + u))) := mul_le_mul_of_nonneg_left h4 hT0.le
      _ = 2 * d * T * (u / (d + u)) := by ring
  -- lower tail
  have hlow : (((Ω.filter fun G ↦ colDeg G a ≤ d - 2 * u - 1).card : ℝ)) ≤ C * (d * T) := by
    have hcast : ((d - u : ℕ) : ℝ) = (d : ℝ) - u := Nat.cast_sub (by omega)
    have hρ0 : (0 : ℝ) ≤ ((d : ℝ) - u) / d := div_nonneg (by linarith) hd0.le
    have hρ1 : ((d : ℝ) - u) / d < 1 := by rw [div_lt_one hd0]; linarith
    have key := lower_tail (m := n * d) (k₀ := d - u) (k₁ := d - 2 * u - 1)
      (ρ := ((d : ℝ) - u) / d) a hnm hm (by omega) (by omega) hρ0 hρ1 (by
        rw [hcast]
        push_cast
        rw [div_mul_eq_mul_div, le_div_iff₀ hd0]
        have hA : (0 : ℝ) ≤ (d : ℝ) - u := by linarith
        have h1 : (d : ℝ) * ((n : ℝ) * n - n - n * d + (d - u))
            ≤ ((n : ℝ) - (d - u) + 1) * ((n : ℝ) * d - (d - u) + 1) := by
          have hn1 : (1 : ℝ) ≤ n := by linarith
          have e1 : (0 : ℝ) ≤ ((n : ℝ) - (d - u) + 1) := by linarith
          have e2 : (d : ℝ) * (n - 1) ≤ (n : ℝ) * d - (d - u) + 1 := by linarith
          have e3 := mul_le_mul_of_nonneg_left e2 e1
          have e4 : (0 : ℝ) ≤ d * ((n : ℝ) * u + n - 1) :=
            mul_nonneg hd0.le (by nlinarith)
          linarith [e3, e4, (by ring : ((n : ℝ) - (d - u) + 1) * ((d : ℝ) * (n - 1))
            = d * ((n : ℝ) * n - n - n * d + (d - u)) + d * ((n : ℝ) * u + n - 1))]
        calc ((d : ℝ) - u) * ((n : ℝ) * n - n - n * d + (d - u)) * d
            = ((d : ℝ) - u) * (d * ((n : ℝ) * n - n - n * d + (d - u))) := by ring
          _ ≤ ((d : ℝ) - u) * (((n : ℝ) - (d - u) + 1) * ((n : ℝ) * d - (d - u) + 1)) :=
              mul_le_mul_of_nonneg_left h1 hA)
    have e : d - u - (d - 2 * u - 1) = u + 1 := by omega
    rw [e] at key
    refine key.trans ?_
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC0
    have h1 : (((d : ℝ) - u) / d) ^ (u + 1) ≤ exp (-(u * ((u : ℝ) / d))) :=
      pow_le_exp_of_le hρ0 (by positivity) (by rw [sub_div, div_self hd0.ne']) u
    have h2 : exp (-(u * ((u : ℝ) / d))) ≤ T := by
      rw [hT]
      refine exp_le_exp.mpr (neg_le_neg ?_)
      rw [← mul_div_assoc, ← sq]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have h3 : 1 - ((d : ℝ) - u) / d = u / d := by field_simp; ring
    rw [h3, div_le_iff₀ (by positivity)]
    have h4 : (1 : ℝ) ≤ d * (u / d) := by
      rw [mul_div_cancel₀ _ hd0.ne']; linarith
    calc (((d : ℝ) - u) / d) ^ (u + 1) ≤ T * 1 := by rw [mul_one]; exact h1.trans h2
      _ ≤ T * (d * (u / d)) := mul_le_mul_of_nonneg_left h4 hT0.le
      _ = d * T * (u / d) := by ring
  have hsub : (Ω.filter fun G ↦ colDeg G a < d - 2 * u ∨ d + 2 * u < colDeg G a)
      ⊆ (Ω.filter fun G ↦ colDeg G a ≤ d - 2 * u - 1)
        ∪ (Ω.filter fun G ↦ d + 2 * u + 1 ≤ colDeg G a) := by
    intro G hG
    rw [mem_filter] at hG
    rw [mem_union, mem_filter, mem_filter]
    rcases hG.2 with h | h
    · exact Or.inl ⟨hG.1, by omega⟩
    · exact Or.inr ⟨hG.1, by omega⟩
  have h1 : (((Ω.filter fun G ↦ colDeg G a < d - 2 * u ∨ d + 2 * u < colDeg G a).card : ℝ))
      ≤ ((Ω.filter fun G ↦ colDeg G a ≤ d - 2 * u - 1).card : ℝ)
        + ((Ω.filter fun G ↦ d + 2 * u + 1 ≤ colDeg G a).card : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  unfold midτ
  rw [← hT]
  linarith

/-- The hypotheses of the comparison hold. -/
theorem mid_cmpHyp {d u : ℕ} (hu : 11 ≤ u) (hud : 16 * u ≤ d) (hdn : 20 * d ≤ n)
    (hθ : midθ n d ≤ 1 / 65536) (hζ : midζ n d u ≤ 1 / 32) :
    CmpHyp n (d - 2 * u) (d + 2 * u) d (midθ n d) (midζ n d u)
      (eta (midθ n d) (midζ n d u) 2) := by
  have hur : (11 : ℝ) ≤ u := by exact_mod_cast hu
  have hudr : 16 * (u : ℝ) ≤ d := by exact_mod_cast hud
  have hdnr : 20 * (d : ℝ) ≤ n := by exact_mod_cast hdn
  have hd0 : (0 : ℝ) < d := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hθ0 : 0 ≤ midθ n d := by unfold midθ; positivity
  have hζ0 : 0 ≤ midζ n d u := by unfold midζ; positivity
  set lo0 := d - 2 * u - 8 with hlo0
  set hi0 := d + 2 * u + 3 with hhi0
  have hloc : (lo0 : ℝ) = (d : ℝ) - 2 * u - 8 := by
    rw [hlo0, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  have hhic : (hi0 : ℝ) = (d : ℝ) + 2 * u + 3 := by rw [hhi0]; push_cast; ring
  have a1 : (hi0 : ℝ) ≤ 5 / 4 * d := by rw [hhic]; linarith
  have a2 : 3 / 4 * (d : ℝ) ≤ lo0 := by rw [hloc]; linarith
  have a3 : (0 : ℝ) ≤ hi0 := Nat.cast_nonneg _
  have hnlo : 15 * (d : ℝ) ^ 2 ≤ n * lo0 := by nlinarith
  have hnlo' : 3 / 4 * ((n : ℝ) * d) ≤ n * lo0 := by nlinarith
  have hhisq : (hi0 : ℝ) ^ 2 ≤ 25 / 16 * (d : ℝ) ^ 2 := by nlinarith
  have hw : (hi0 : ℝ) - lo0 = 4 * u + 11 := by rw [hhic, hloc]; ring
  have hww : 16 * ((hi0 : ℝ) - lo0) * ((hi0 : ℝ) - lo0 + 1) ≤ 480 * (u : ℝ) ^ 2 := by
    rw [hw]; nlinarith
  have hnlopos : (0 : ℝ) < n * lo0 := by nlinarith
  have S0 : StepHyp n lo0 hi0 (midθ n d) (midζ n d u) := by
    refine ⟨by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩
    · have : (6 * ((hi0 : ℝ) * hi0) + 2 : ℝ) < n * lo0 := by nlinarith
      exact_mod_cast this
    · unfold midθ
      have : 4 * (d : ℝ) / n * (n * lo0) = 4 * d * lo0 := by field_simp
      rw [this]
      nlinarith
    · nlinarith
    · unfold midζ
      rw [div_le_div_iff₀ hnlopos (by positivity)]
      have h1 : 16 * ((hi0 : ℝ) - lo0) * ((hi0 : ℝ) - lo0 + 1) + (2 * (hi0 : ℝ) + 1)
          ≤ 480 * (u : ℝ) ^ 2 + 3 * d := by linarith
      have h2 : (0 : ℝ) ≤ 480 * (u : ℝ) ^ 2 + 3 * d := by positivity
      calc (16 * ((hi0 : ℝ) - lo0) * ((hi0 : ℝ) - lo0 + 1) + (2 * (hi0 : ℝ) + 1)) * ((n : ℝ) * d)
          ≤ (480 * (u : ℝ) ^ 2 + 3 * d) * ((n : ℝ) * d) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (640 * (u : ℝ) ^ 2 + 4 * d) * (3 / 4 * ((n : ℝ) * d)) := by ring
        _ ≤ (640 * (u : ℝ) ^ 2 + 4 * d) * (n * lo0) :=
            mul_le_mul_of_nonneg_left hnlo' (by positivity)
  have hit := (iterate S0 (by omega) hθ0 hθ hζ0 hζ 2).2
  have e1 : lo0 + 4 + 2 * 2 = d - 2 * u := by omega
  have e2 : hi0 - 1 - 2 = d + 2 * u := by omega
  rw [e1, e2] at hit
  obtain ⟨hη0, hη1⟩ := eta_bounds hθ0 hθ hζ0 hζ 2
  refine ⟨S0.mono hθ0 (by omega) (by omega) (by omega), hη0, ?_, hit, by omega, by omega,
    by omega, by omega, ?_⟩
  · have h1 : exp (eta (midθ n d) (midζ n d u) 2) ≤ 1 + 2 * (1 / 4) :=
      (exp_le_exp.mpr hη1).trans (exp_le_one_add_two_mul (by norm_num) (by norm_num))
    nlinarith [exp_pos (eta (midθ n d) (midζ n d u) 2)]
  · have : 4 * (d + 2 * u) ≤ 20 * d := by omega
    exact this.trans (Nat.mul_le_mul_right d (by omega : 20 ≤ n))

/-- The final real estimate. -/
theorem count_of_bounds {N F E V β X : ℝ} (hN : 0 ≤ N) (hF : 0 ≤ F) (hV0 : 0 ≤ V)
    (hVβ : V ≤ β) (hβ : β ≤ 1 / 6) (hX0 : 0 ≤ X) (hX : X ≤ 1 / 2) (hE : E = exp X)
    (h1 : F * (1 - 2 * β) ≤ E * (1 + V) * N) (h2 : N * ((1 - β) ^ 2 - V) ≤ E * F) :
    |N - F| ≤ (4 * X + 6 * β) * F := by
  have hE1 : 1 ≤ E := hE ▸ one_le_exp hX0
  have hE2 : E ≤ 1 + 2 * X := hE ▸ exp_le_one_add_two_mul hX0 hX
  have hβ0 : 0 ≤ β := hV0.trans hVβ
  rw [abs_le]
  constructor
  · -- lower bound
    by_cases hneg : 1 - 4 * X - 6 * β ≤ 0
    · nlinarith
    · push Not at hneg
      have hD : 0 < E * (1 + V) := by positivity
      have h3 : E * (1 + V) ≤ 1 + 3 * X + β := by
        have : E * (1 + V) ≤ (1 + 2 * X) * (1 + β) :=
          mul_le_mul hE2 (by linarith) (by linarith) (by linarith)
        nlinarith
      have h4 : (1 - 4 * X - 6 * β) * (E * (1 + V)) ≤ 1 - 2 * β := by
        have := mul_le_mul_of_nonneg_left h3 hneg.le
        nlinarith [mul_nonneg hX0 hβ0, mul_nonneg hX0 hX0, mul_nonneg hβ0 hβ0]
      have h5 : (1 - 4 * X - 6 * β) * F * (E * (1 + V)) ≤ N * (E * (1 + V)) := by
        calc (1 - 4 * X - 6 * β) * F * (E * (1 + V))
            = F * ((1 - 4 * X - 6 * β) * (E * (1 + V))) := by ring
          _ ≤ F * (1 - 2 * β) := mul_le_mul_of_nonneg_left h4 hF
          _ ≤ E * (1 + V) * N := h1
          _ = N * (E * (1 + V)) := by ring
      have := le_of_mul_le_mul_right h5 hD
      linarith
  · have h3 : 1 - 3 * β ≤ (1 - β) ^ 2 - V := by nlinarith
    have h4 : N * (1 - 3 * β) ≤ (1 + 2 * X) * F :=
      (mul_le_mul_of_nonneg_left h3 hN).trans (h2.trans (mul_le_mul_of_nonneg_right hE2 hF))
    have h5 : (1 + 2 * X) ≤ (1 + 4 * X + 6 * β) * (1 - 3 * β) := by
      nlinarith [mul_nonneg hX0 hβ0, mul_nonneg hβ0 hβ0]
    have h6 : N * (1 - 3 * β) ≤ (1 + 4 * X + 6 * β) * F * (1 - 3 * β) := by
      calc N * (1 - 3 * β) ≤ (1 + 2 * X) * F := h4
        _ ≤ (1 + 4 * X + 6 * β) * (1 - 3 * β) * F := mul_le_mul_of_nonneg_right h5 hF
        _ = (1 + 4 * X + 6 * β) * F * (1 - 3 * β) := by ring
    have := le_of_mul_le_mul_right h6 (by linarith : (0 : ℝ) < 1 - 3 * β)
    linarith

/-- **The count of regular graphs with explicit parameters.** -/
theorem mid_finite {d u : ℕ} (hu : 11 ≤ u) (hud : 16 * u ≤ d) (hdn : 20 * d ≤ n)
    (hθ : midθ n d ≤ 1 / 65536) (hζ : midζ n d u ≤ 1 / 32) (hβ : midβ n d u ≤ 1 / 6)
    (hX : midX n d u ≤ 1 / 2) :
    |((regGraphs n d).card : ℝ) - regForm n d|
      ≤ (4 * midX n d u + 6 * midβ n d u) * regForm n d := by
  have H := mid_cmpHyp hu hud hdn hθ hζ
  have hτ := fun a : Fin n ↦ mid_tail hu hud hdn a
  have hτ0 : 0 ≤ midτ d u := by unfold midτ; positivity
  have hV := V0_nonneg n d
  have key := regCount_finite H (by omega) (by omega) (by omega) hτ
    (by unfold midβ at hβ; linarith)
  have hF : 0 ≤ regForm n d := by unfold regForm regMain; positivity
  have hX0 : 0 ≤ midX n d u := mul_nonneg (Nat.cast_nonneg _) (cmpδ_nonneg H)
  exact count_of_bounds (Nat.cast_nonneg _) hF hV
    (by unfold midβ; nlinarith [Nat.cast_nonneg (α := ℝ) n]) hβ hX0 hX rfl key.1 key.2

end Erdos725Proof
