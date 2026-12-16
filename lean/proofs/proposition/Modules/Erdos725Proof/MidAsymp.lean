/-
Adapted for Lean4Human 6BE8 from https://github.com/MrMineev/erdos725/blob/0f1d00c1d0d34ea2a5dfd5a6c66296522272620c/Erdos725Proof/MidAsymp.lean
Upstream proof by Daniel Alex Mineev and Devin (Cognition AI), under Apache-2.0.
This copy adjusts the source for the fixed submission rules.
-/

import Erdos725Proof.MidParams

/-!
# The count of regular graphs in the middle range

`regCountMid`: uniformly for $n^{1/5}\le d\le\lceil n^{11/20}\rceil$ the number of `d`-regular
graphs is `regForm n d (1 + O(n^{-1/100}))`.  The proof applies `mid_finite` with
$u=(\lfloor\sqrt d\rfloor+1)\lceil n^{1/100}\rceil$.
-/

open Finset Real Filter Topology

namespace Erdos725Proof

theorem apow {a c : ℝ} {p q : ℕ} (j : ℕ) (ha0 : 0 ≤ a) (ha : a ≤ 1 / 10 ^ 6) (hc0 : 0 ≤ c)
    (hc : c ≤ 10 ^ (6 * j)) (hpq : p + j ≤ q) : c * a ^ q ≤ a ^ p := by
  have ha1 : a ≤ 1 := ha.trans (by norm_num)
  have h1 : a ^ q ≤ a ^ (p + j) := pow_le_pow_of_le_one ha0 ha1 hpq
  have h2 : c * a ^ j ≤ 1 := by
    have : (10 ^ 6 * a) ^ j ≤ 1 := pow_le_one₀ (by positivity) (by
      rw [le_div_iff₀ (by norm_num)] at ha; linarith)
    calc c * a ^ j ≤ 10 ^ (6 * j) * a ^ j := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = (10 ^ 6 * a) ^ j := by rw [mul_pow, pow_mul]
      _ ≤ 1 := this
  calc c * a ^ q ≤ c * a ^ (p + j) := mul_le_mul_of_nonneg_left h1 hc0
    _ = c * a ^ j * a ^ p := by ring
    _ ≤ 1 * a ^ p := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = a ^ p := one_mul _

theorem pow_div_le_exp {y : ℝ} (k : ℕ) (hk : 0 < k) (hy : 0 ≤ y) : (y / k) ^ k ≤ exp y := by
  have h1 : y / k ≤ exp (y / k) := by linarith [add_one_le_exp (y / k)]
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  calc (y / k) ^ k ≤ exp (y / k) ^ k := pow_le_pow_left₀ (by positivity) h1 k
    _ = exp y := by rw [← exp_nat_mul, mul_div_cancel₀ _ hk0]

theorem tendsto_natCast_rpow_neg' {y : ℝ} (hy : 0 < y) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-y)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop hy).comp tendsto_natCast_atTop_atTop

/-- Squaring the chosen witness bounds it above and below by multiples of the degree. -/
private theorem mid_witness_square {d : ℕ} {A : ℝ} (hA1 : 1 ≤ A) (hdpos : 0 < d) :
    (d : ℝ) * A ^ 2 ≤ (((Nat.sqrt d + 1) * ⌈A⌉₊ : ℕ) : ℝ) ^ 2 ∧
      (((Nat.sqrt d + 1) * ⌈A⌉₊ : ℕ) : ℝ) ^ 2 ≤ 16 * (d : ℝ) * A ^ 2 := by
  have hA0 : 0 < A := zero_lt_one.trans_le hA1
  set D : ℝ := (d : ℝ) with hD
  have hD0 : 0 ≤ D := Nat.cast_nonneg _
  set s := Nat.sqrt d with hs
  set ℓ := ⌈A⌉₊ with hℓ
  set U : ℝ := (((s + 1) * ℓ : ℕ) : ℝ) with hU
  have hr1 : D ≤ ((s : ℝ) + 1) ^ 2 := by
    have := (Nat.lt_succ_sqrt' d).le
    rw [hD]; exact_mod_cast this
  have hr2 : ((s : ℝ) + 1) ^ 2 ≤ 4 * D := by
    have h1 : s ^ 2 ≤ d := Nat.sqrt_le' d
    have h2 : 1 ≤ s := Nat.sqrt_pos.mpr hdpos
    have h3 : (s + 1) ^ 2 ≤ 4 * d := by nlinarith
    rw [hD]; exact_mod_cast h3
  have hl1 : A ≤ ℓ := Nat.le_ceil A
  have hl2 : (ℓ : ℝ) ≤ 2 * A := by
    have := Nat.ceil_lt_add_one hA0.le
    linarith
  have hl0 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
  have hUeq : U ^ 2 = ((s : ℝ) + 1) ^ 2 * (ℓ : ℝ) ^ 2 := by rw [hU]; push_cast; ring
  have hUlo : D * A ^ 2 ≤ U ^ 2 := by
    rw [hUeq]
    exact mul_le_mul hr1 (pow_le_pow_left₀ hA0.le hl1 2) (by positivity) (by positivity)
  have hUhi : U ^ 2 ≤ 16 * D * A ^ 2 := by
    rw [hUeq]
    calc ((s : ℝ) + 1) ^ 2 * (ℓ : ℝ) ^ 2 ≤ 4 * D * (2 * A) ^ 2 :=
          mul_le_mul hr2 (pow_le_pow_left₀ hl0 hl2 2) (by positivity) (by positivity)
      _ = 16 * D * A ^ 2 := by ring
  exact ⟨hUlo, hUhi⟩

/-- The witness fits between the integer cutoffs used by the finite estimate. -/
private theorem mid_integer_bounds {n d u : ℕ} {A : ℝ} (hA : 10 ^ 6 ≤ A)
    (hn : (n : ℝ) = A ^ 100) (hd1 : A ^ 20 ≤ (d : ℝ)) (hd2 : (d : ℝ) ≤ 2 * A ^ 55)
    (hUlo : (d : ℝ) * A ^ 2 ≤ (u : ℝ) ^ 2)
    (hUhi : (u : ℝ) ^ 2 ≤ 16 * (d : ℝ) * A ^ 2) :
    11 ≤ u ∧ 16 * u ≤ d ∧ 20 * d ≤ n := by
  have hA1 : (1 : ℝ) ≤ A := le_trans (by norm_num) hA
  set D : ℝ := (d : ℝ)
  set U : ℝ := (u : ℝ)
  have hD1 : 1 ≤ D := (one_le_pow₀ hA1 (n := 20)).trans hd1
  have hD0 : 0 < D := zero_lt_one.trans_le hD1
  have hU0 : 0 ≤ U := Nat.cast_nonneg _
  have hU11 : (11 : ℝ) ≤ U := by
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) hU0 ?_
    calc (11 : ℝ) ^ 2 ≤ 1 * A ^ 2 := by
          have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 11) (by linarith : (11 : ℝ) ≤ A) 2
          linarith
      _ ≤ D * A ^ 2 := mul_le_mul_of_nonneg_right hD1 (by positivity)
      _ ≤ U ^ 2 := hUlo
  have hUD : 16 * U ≤ D := by
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) hD0.le ?_
    have h1 : 4096 * A ^ 2 ≤ A ^ 20 := by
      calc 4096 * A ^ 2 ≤ A * A ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = A ^ 3 := by ring
        _ ≤ A ^ 20 := pow_le_pow_right₀ hA1 (by norm_num)
    calc (16 * U) ^ 2 = 256 * U ^ 2 := by ring
      _ ≤ 256 * (16 * D * A ^ 2) := by linarith
      _ = D * (4096 * A ^ 2) := by ring
      _ ≤ D * D := mul_le_mul_of_nonneg_left (h1.trans hd1) hD0.le
      _ = D ^ 2 := by ring
  have hDn : 20 * D ≤ n := by
    rw [hn]
    calc 20 * D ≤ 40 * A ^ 55 := by linarith
      _ ≤ A * A ^ 55 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = A ^ 56 := by ring
      _ ≤ A ^ 100 := pow_le_pow_right₀ hA1 (by norm_num)
  have hu11 : 11 ≤ u := by
    have : (11 : ℝ) ≤ (u : ℝ) := hU11
    exact_mod_cast this
  have hud : 16 * u ≤ d := by
    have : 16 * (u : ℝ) ≤ (d : ℝ) := hUD
    exact_mod_cast this
  have hdn : 20 * d ≤ n := by
    have : 20 * (d : ℝ) ≤ n := hDn
    exact_mod_cast this
  exact ⟨hu11, hud, hdn⟩

/-- Replace the two finite parameters by explicit powers of the reciprocal scale. -/
private theorem mid_theta_zeta {n d u : ℕ} {A a : ℝ} (hA1 : 1 ≤ A)
    (hn : (n : ℝ) = A ^ 100) (hn0 : 0 < (n : ℝ)) (hD0 : 0 < (d : ℝ))
    (hUhi : (u : ℝ) ^ 2 ≤ 16 * (d : ℝ) * A ^ 2)
    (hDa : (d : ℝ) * a ^ 55 ≤ 2) (ha0 : 0 < a)
    (hninv : (n : ℝ)⁻¹ = a ^ 100) (hpw : ∀ k : ℕ, a ^ k * A ^ k = 1) :
    midθ n d ≤ 8 * a ^ 45 ∧ midζ n d u ≤ 10244 * a ^ 98 := by
  set D : ℝ := (d : ℝ)
  set U : ℝ := (u : ℝ) with hU
  have hA1k : ∀ k : ℕ, 1 ≤ A ^ k := fun k ↦ one_le_pow₀ hA1
  have hθ : midθ n d ≤ 8 * a ^ 45 := by
    unfold midθ
    rw [div_eq_mul_inv, hninv]
    calc 4 * D * a ^ 100 = 4 * (D * a ^ 55) * a ^ 45 := by ring
      _ ≤ 4 * 2 * a ^ 45 := by
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 8 * a ^ 45 := by ring
  have hζ : midζ n d u ≤ 10244 * a ^ 98 := by
    unfold midζ
    rw [← hU, div_le_iff₀ (by positivity)]
    have h1 : 640 * U ^ 2 + 4 * D ≤ 10244 * D * A ^ 2 := by
      have : 4 * D ≤ 4 * D * A ^ 2 := le_mul_of_one_le_right (by positivity) (hA1k 2)
      linarith
    calc 640 * U ^ 2 + 4 * D ≤ 10244 * D * A ^ 2 := h1
      _ = 10244 * a ^ 98 * (A ^ 100 * D) := by
          have e : a ^ 98 * A ^ 100 = A ^ 2 := by
            calc a ^ 98 * A ^ 100 = (a ^ 98 * A ^ 98) * A ^ 2 := by ring
              _ = A ^ 2 := by rw [hpw, one_mul]
          calc 10244 * D * A ^ 2 = 10244 * D * (a ^ 98 * A ^ 100) := by rw [e]
            _ = _ := by ring
      _ = 10244 * a ^ 98 * ((n : ℝ) * D) := by rw [hn]
  exact ⟨hθ, hζ⟩

/-- The third iterate in the finite estimate is bounded by the reciprocal scale. -/
private theorem mid_eta_bound {a θ ζ : ℝ} (ha0 : 0 < a) (ha6 : a ≤ 1 / 10 ^ 6)
    (hθ0 : 0 ≤ θ) (hζ0 : 0 ≤ ζ) (hθ : θ ≤ 8 * a ^ 45)
    (hζ : ζ ≤ 10244 * a ^ 98) (ht3 : 8 * a ^ 45 ≤ 1 / 65536) :
    eta θ ζ 2 ≤ a ^ 97 := by
  set η := eta θ ζ 2 with hη
  have hηeq : η = 104 * θ * (104 * θ * (7300 * θ + 3 * ζ) + 4 * ζ) + 4 * ζ := by
    simp only [hη, eta]
  set t := 8 * a ^ 45 with ht
  set z := 10244 * a ^ 98 with hz
  have ht0 : 0 ≤ t := by positivity
  have hz0 : 0 ≤ z := by positivity
  have h1 : η ≤ 104 * t * (104 * t * (7300 * t + 3 * z) + 4 * z) + 4 * z := by
    rw [hηeq]; gcongr
  have ht1 : t ≤ 1 / 1000 := ht3.trans (by norm_num)
  have e1 : t * z ≤ 1 / 1000 * z := mul_le_mul_of_nonneg_right ht1 hz0
  have e2 : t * (t * z) ≤ 1 / 1000 * (1 / 1000 * z) :=
    mul_le_mul ht1 e1 (by positivity) (by norm_num)
  have e3 : 104 * 104 * 7300 * (t * t * t) ≤ 1 / 2 * a ^ 97 := by
    have := apow (a := a) (c := 2 * (104 * 104 * 7300 * 512)) (p := 97) (q := 135) 2
      ha0.le ha6 (by norm_num) (by norm_num) (by norm_num)
    rw [ht]
    calc 104 * 104 * 7300 * (8 * a ^ 45 * (8 * a ^ 45) * (8 * a ^ 45))
        = 1 / 2 * (2 * (104 * 104 * 7300 * 512) * a ^ 135) := by ring
      _ ≤ 1 / 2 * a ^ 97 := by linarith
  have e4 : z ≤ 1 / 10 * a ^ 97 := by
    have := apow (a := a) (c := 102440) (p := 97) (q := 98) 1
      ha0.le ha6 (by norm_num) (by norm_num) (by norm_num)
    rw [hz]; linarith
  have e5 : 104 * t * (104 * t * (7300 * t + 3 * z) + 4 * z) + 4 * z
      = 104 * 104 * 7300 * (t * t * t) + 104 * 104 * 3 * (t * (t * z)) + 416 * (t * z)
        + 4 * z := by ring
  linarith

/-- Bound the comparison error before multiplying by the number of comparisons. -/
private theorem mid_delta_bound {n d u : ℕ} {a θ η : ℝ}
    (hn0 : 0 < (n : ℝ)) (hD1 : 1 ≤ (d : ℝ)) (hUD : 16 * (u : ℝ) ≤ (d : ℝ))
    (hθ0 : 0 ≤ θ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 2) (ha0 : 0 < a)
    (hninv : (n : ℝ)⁻¹ = a ^ 100) :
    cmpδ n (d + 2 * u) d θ η ≤ 16 * θ * η + 40 * (d : ℝ) * a ^ 200 := by
  set D : ℝ := (d : ℝ) with hD
  set U : ℝ := (u : ℝ) with hU
  have hD0 : 0 < D := zero_lt_one.trans_le hD1
  have hU0 : 0 ≤ U := Nat.cast_nonneg _
  have hexp : exp η - 1 ≤ 2 * η := by
    linarith [exp_le_one_add_two_mul hη0 hη1]
  have hH : ((d + 2 * u : ℕ) : ℝ) = D + 2 * U := by rw [hU, hD]; push_cast; ring
  have hH2 : (D + 2 * U) ^ 2 ≤ 2 * D ^ 2 := by
    have h1 : D + 2 * U ≤ 9 / 8 * D := by linarith
    have h2 := pow_le_pow_left₀ (by positivity : 0 ≤ D + 2 * U) h1 2
    have h3 : (9 / 8 * D) ^ 2 = 81 / 64 * D ^ 2 := by ring
    have h4 : 0 ≤ D ^ 2 := sq_nonneg D
    linarith
  have hninv2 : ((n : ℝ) ^ 2)⁻¹ = a ^ 200 := by rw [← inv_pow, hninv, ← pow_mul]
  have hc1 : 8 * (D + 2 * U) ^ 2 / ((n : ℝ) * D) ^ 2 ≤ 16 * a ^ 200 := by
    rw [div_le_iff₀ (by positivity)]
    have : a ^ 200 * ((n : ℝ) * D) ^ 2 = D ^ 2 := by
      rw [← hninv2, mul_pow, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    rw [mul_assoc, this]; linarith
  have hc2 : 2 * (D + 2 * U) ^ 2 / ((n : ℝ) ^ 2 * D) ≤ 4 * D * a ^ 200 := by
    rw [div_le_iff₀ (by positivity)]
    have : a ^ 200 * ((n : ℝ) ^ 2 * D) = D := by
      rw [← hninv2, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    rw [mul_assoc, mul_assoc, this]; linarith [sq D]
  unfold cmpδ
  rw [hH]
  have h1 : 8 * θ * (exp η - 1) ≤ 8 * θ * (2 * η) :=
    mul_le_mul_of_nonneg_left hexp (by positivity)
  have h2 : 16 * a ^ 200 ≤ 16 * D * a ^ 200 := by
    have : a ^ 200 ≤ D * a ^ 200 := le_mul_of_one_le_left (by positivity) hD1
    linarith
  linarith

/-- Control the product of the degree and witness in the comparison bound. -/
private theorem mid_witness_product {d u : ℕ} {A a : ℝ} (hA1 : 1 ≤ A) (ha0 : 0 < a)
    (hd2 : (d : ℝ) ≤ 2 * A ^ 55) (hUhi : (u : ℝ) ^ 2 ≤ 16 * (d : ℝ) * A ^ 2)
    (hpw : ∀ k : ℕ, a ^ k * A ^ k = 1) :
    (u : ℝ) * (d : ℝ) * a ^ 84 ≤ 12 := by
  set D : ℝ := (d : ℝ)
  set U : ℝ := (u : ℝ)
  have hD0 : 0 ≤ D := Nat.cast_nonneg _
  have hApos : ∀ k : ℕ, 0 < A ^ k := fun k ↦ pow_pos (zero_lt_one.trans_le hA1) k
  have hU6 : U ≤ 6 * A ^ 29 := by
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_
    calc U ^ 2 ≤ 16 * D * A ^ 2 := hUhi
      _ ≤ 16 * (2 * A ^ 55) * A ^ 2 := by
          have := mul_le_mul_of_nonneg_right hd2 (hApos 2).le
          linarith
      _ = 32 * A ^ 57 := by ring
      _ ≤ 36 * A ^ 58 := by
          have : A ^ 57 ≤ A ^ 58 := pow_le_pow_right₀ hA1 (by norm_num)
          linarith [hApos 57]
      _ = (6 * A ^ 29) ^ 2 := by ring
  calc U * D * a ^ 84 ≤ 6 * A ^ 29 * (2 * A ^ 55) * a ^ 84 :=
        mul_le_mul_of_nonneg_right (mul_le_mul hU6 hd2 hD0 (by positivity)) (by positivity)
    _ = 12 * (a ^ 84 * A ^ 84) := by ring
    _ = 12 := by rw [hpw]; ring

/-- Multiply the comparison error by the number of comparisons. -/
private theorem mid_comparison_bound {n d u : ℕ} {a : ℝ} (hn0 : 0 < (n : ℝ))
    (hud : 16 * u ≤ d) (ha0 : 0 < a) (ha6 : a ≤ 1 / 10 ^ 6)
    (hna : (n : ℝ) * a ^ 100 = 1) (hUDa : (u : ℝ) * (d : ℝ) * a ^ 84 ≤ 12)
    (hηle : eta (midθ n d) (midζ n d u) 2 ≤ a ^ 97)
    (hδ : cmpδ n (d + 2 * u) d (midθ n d) (eta (midθ n d) (midζ n d u) 2)
      ≤ 16 * midθ n d * eta (midθ n d) (midζ n d u) 2 + 40 * (d : ℝ) * a ^ 200) :
    midX n d u ≤ a / 2 := by
  set D : ℝ := (d : ℝ) with hD
  set U : ℝ := (u : ℝ) with hU
  have hD0 : 0 ≤ D := Nat.cast_nonneg _
  have hU0 : 0 ≤ U := Nat.cast_nonneg _
  set θ := midθ n d with hθdef
  set ζ := midζ n d u with hζdef
  set η := eta θ ζ 2 with hη
  have hK : (((2 * n * ((d + 2 * u) - (d - 2 * u)) : ℕ)) : ℝ)
      = 8 * n * U := by
    have : (d + 2 * u) - (d - 2 * u) = 4 * u := by omega
    rw [this, hU]; push_cast; ring
  have hnθ : (n : ℝ) * θ = 4 * D := by
    rw [hθdef]; unfold midθ; rw [hD]; field_simp
  unfold midX
  rw [← hθdef, ← hζdef, ← hη, hK]
  calc 8 * n * U * cmpδ n (d + 2 * u) d θ η
      ≤ 8 * n * U * (16 * θ * η + 40 * D * a ^ 200) :=
        mul_le_mul_of_nonneg_left hδ (by positivity)
    _ = 128 * ((n : ℝ) * θ) * U * η + 320 * ((n : ℝ) * a ^ 100) * (U * D) * a ^ 100 := by ring
    _ = 512 * (U * D) * η + 320 * (U * D) * a ^ 100 := by rw [hnθ, hna]; ring
    _ ≤ 512 * (U * D) * a ^ 97 + 320 * (U * D) * a ^ 100 := by
        have := mul_le_mul_of_nonneg_left hηle (by positivity : 0 ≤ 512 * (U * D))
        linarith
    _ = (U * D * a ^ 84) * (512 * a ^ 13 + 320 * a ^ 16) := by ring
    _ ≤ 12 * (512 * a ^ 13 + 320 * a ^ 16) :=
        mul_le_mul_of_nonneg_right hUDa (by positivity)
    _ ≤ a / 2 := by
        have h1 := apow (a := a) (c := 4 * (12 * 512)) (p := 1) (q := 13) 1
          ha0.le ha6 (by norm_num) (by norm_num) (by norm_num)
        have h2 := apow (a := a) (c := 4 * (12 * 320)) (p := 1) (q := 16) 1
          ha0.le ha6 (by norm_num) (by norm_num) (by norm_num)
        rw [pow_one] at h1 h2
        linarith

/-- The tail contribution to the mass error uses the lower square bound. -/
private theorem mid_tail_bound {n d u : ℕ} {A a : ℝ} (hn0 : 0 < (n : ℝ))
    (hD0 : 0 < (d : ℝ)) (hUlo : (d : ℝ) * A ^ 2 ≤ (u : ℝ) ^ 2)
    (ha0 : 0 < a) (ha6 : a ≤ 1 / 10 ^ 6) (hpw : ∀ k : ℕ, a ^ k * A ^ k = 1)
    (hna : (n : ℝ) * a ^ 100 = 1) (hDa : (d : ℝ) * a ^ 55 ≤ 2) :
    (n : ℝ) * midτ d u ≤ a / 2 := by
  set D : ℝ := (d : ℝ)
  set U : ℝ := (u : ℝ) with hU
  unfold midτ
  rw [← hU]
  have h1 : A ^ 2 / 2 ≤ U ^ 2 / (2 * D) := by
    rw [le_div_iff₀ (by positivity)]
    have : A ^ 2 / 2 * (2 * D) = D * A ^ 2 := by ring
    rw [this]; exact hUlo
  have h2 : exp (-(U ^ 2 / (2 * D))) ≤ exp (-(A ^ 2 / 2)) := exp_le_exp.mpr (by linarith)
  have h3 : (A ^ 2 / 2 / (100 : ℕ)) ^ 100 ≤ exp (A ^ 2 / 2) :=
    pow_div_le_exp 100 (by norm_num) (by positivity)
  have h4 : exp (-(A ^ 2 / 2)) ≤ (200 : ℝ) ^ 100 * a ^ 200 := by
    rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
    have e : (A ^ 2 / 2 / (100 : ℕ)) ^ 100 * ((200 : ℝ) ^ 100 * a ^ 200) = 1 := by
      have : (A ^ 2 / 2 / (100 : ℕ)) ^ 100 = A ^ 200 / (200 : ℝ) ^ 100 := by
        push_cast
        rw [div_div, div_pow, ← pow_mul]
        norm_num
      rw [this]
      have h200 := hpw 200
      field_simp
      linarith
    calc (1 : ℝ) = (A ^ 2 / 2 / (100 : ℕ)) ^ 100 * ((200 : ℝ) ^ 100 * a ^ 200) := e.symm
      _ ≤ exp (A ^ 2 / 2) * ((200 : ℝ) ^ 100 * a ^ 200) :=
          mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = (200 : ℝ) ^ 100 * a ^ 200 * exp (A ^ 2 / 2) := by ring
  have h5 : (12 * (200 : ℝ) ^ 100) * a ^ 200 ≤ a ^ 156 :=
    apow (a := a) (c := 12 * (200 : ℝ) ^ 100) (p := 156) (q := 200) 44 ha0.le ha6
      (by positivity) (by
        have h1 : (12 : ℝ) ≤ 10 ^ 2 := by norm_num
        have h2 : (200 : ℝ) ^ 100 ≤ (10 ^ 5) ^ 50 := by
          rw [show (100 : ℕ) = 2 * 50 from rfl, pow_mul]
          exact pow_le_pow_left₀ (by norm_num) (by norm_num) 50
        calc 12 * (200 : ℝ) ^ 100 ≤ 10 ^ 2 * (10 ^ 5) ^ 50 :=
              mul_le_mul h1 h2 (by positivity) (by positivity)
          _ = 10 ^ 252 := by rw [← pow_mul, ← pow_add]
          _ ≤ 10 ^ (6 * 44) := pow_le_pow_right₀ (by norm_num) (by norm_num)) (by norm_num)
  have h6 : exp (-(U ^ 2 / (2 * D))) ≤ a ^ 156 / 12 := by
    have := h2.trans h4
    linarith
  calc (n : ℝ) * (3 * D * exp (-(U ^ 2 / (2 * D))))
      ≤ (n : ℝ) * (3 * D * (a ^ 156 / 12)) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h6 (by positivity))
          hn0.le
    _ = ((n : ℝ) * a ^ 100) * (D * a ^ 55) * a / 4 := by ring
    _ ≤ 1 * 2 * a / 4 := by
        rw [hna]
        have := mul_le_mul_of_nonneg_right hDa ha0.le
        linarith
    _ = a / 2 := by ring

/-- The variation contribution to the mass error uses the degree cap. -/
private theorem mid_variation_bound {n d : ℕ} {a : ℝ} (hn0 : 0 < (n : ℝ))
    (hD1 : 1 ≤ (d : ℝ)) (hDn : 20 * (d : ℝ) ≤ n) (ha0 : 0 < a) (ha6 : a ≤ 1 / 10 ^ 6)
    (hninv : (n : ℝ)⁻¹ = a ^ 100) (hDa : (d : ℝ) * a ^ 55 ≤ 2) :
    V0 n d ≤ a / 2 := by
  set D : ℝ := (d : ℝ) with hD
  have hD0 : 0 < D := zero_lt_one.trans_le hD1
  unfold V0
  rw [← hD]
  have hx : D / n ≤ 2 * a ^ 45 := by
    rw [div_eq_mul_inv, hninv]
    calc D * a ^ 100 = (D * a ^ 55) * a ^ 45 := by ring
      _ ≤ 2 * a ^ 45 := mul_le_mul_of_nonneg_right hDa (by positivity)
  have hx0 : 0 ≤ D / n := by positivity
  have hx1 : D / n ≤ 1 / 20 := by rw [div_le_iff₀ hn0]; linarith
  have h1 : (D + 1) / (n + 1) ≤ 2 * (D / n) := by
    rw [div_le_iff₀ (by positivity)]
    have : 2 * (D / n) * ((n : ℝ) + 1) = 2 * D + 2 * (D / n) := by field_simp
    rw [this]; linarith
  have h2 : ((D + 1) / (n + 1)) ^ 2 ≤ (2 * (D / n)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  have h3 : (4 * D + 2) / n ≤ 6 * (D / n) := by
    rw [div_le_iff₀ hn0]
    have : 6 * (D / n) * n = 6 * D := by field_simp
    rw [this]; linarith
  have h4 : (2 * (D / n)) ^ 2 ≤ D / n := by
    have := mul_le_mul_of_nonneg_left hx1 hx0
    calc (2 * (D / n)) ^ 2 = 4 * (D / n * (D / n)) := by ring
      _ ≤ 4 * (D / n * (1 / 20)) := by linarith
      _ ≤ D / n := by linarith
  have h5 := apow (a := a) (c := 28) (p := 1) (q := 45) 1
    ha0.le ha6 (by norm_num) (by norm_num) (by norm_num)
  rw [pow_one] at h5
  linarith

/-- The bounds on all the parameters. -/
theorem mid_bounds {n d : ℕ} {A : ℝ} (hA : 10 ^ 6 ≤ A) (hn : (n : ℝ) = A ^ 100)
    (hd1 : A ^ 20 ≤ d) (hd2 : (d : ℝ) ≤ 2 * A ^ 55) :
    ∃ u : ℕ, 11 ≤ u ∧ 16 * u ≤ d ∧ 20 * d ≤ n ∧ midθ n d ≤ 1 / 65536 ∧ midζ n d u ≤ 1 / 32 ∧
      midX n d u ≤ A⁻¹ / 2 ∧ midβ n d u ≤ A⁻¹ := by
  have hA1 : (1 : ℝ) ≤ A := le_trans (by norm_num) hA
  have hA0 : (0 : ℝ) < A := by linarith
  set a : ℝ := A⁻¹ with ha
  have ha0 : 0 < a := inv_pos.mpr hA0
  have haA : a * A = 1 := inv_mul_cancel₀ hA0.ne'
  have ha6 : a ≤ 1 / 10 ^ 6 := by
    rw [ha, inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hA
  have hpw : ∀ k : ℕ, a ^ k * A ^ k = 1 := fun k ↦ by rw [← mul_pow, haA, one_pow]
  have hApos : ∀ k : ℕ, 0 < A ^ k := fun k ↦ pow_pos hA0 k
  have hA1k : ∀ k : ℕ, 1 ≤ A ^ k := fun k ↦ one_le_pow₀ hA1
  set D : ℝ := (d : ℝ) with hD
  have hD1 : 1 ≤ D := (hA1k 20).trans hd1
  have hD0 : 0 < D := by linarith
  have hdpos : 0 < d := by
    have : (0 : ℝ) < (d : ℝ) := hD0
    exact_mod_cast this
  have hn0 : (0 : ℝ) < n := by rw [hn]; exact hApos 100
  let u : ℕ := (Nat.sqrt d + 1) * ⌈A⌉₊
  obtain ⟨hUlo, hUhi⟩ := mid_witness_square hA1 hdpos
  obtain ⟨hu11, hud, hdn⟩ := mid_integer_bounds (u := u) hA hn hd1 hd2 hUlo hUhi
  have hUD : 16 * (u : ℝ) ≤ D := by exact_mod_cast hud
  have hDn : 20 * D ≤ n := by exact_mod_cast hdn
  have hna : (n : ℝ) * a ^ 100 = 1 := by rw [hn, mul_comm]; exact hpw 100
  have hDa : D * a ^ 55 ≤ 2 := by
    calc D * a ^ 55 ≤ 2 * A ^ 55 * a ^ 55 := mul_le_mul_of_nonneg_right hd2 (by positivity)
      _ = 2 * (a ^ 55 * A ^ 55) := by ring
      _ = 2 := by rw [hpw]; ring
  have hninv : (n : ℝ)⁻¹ = a ^ 100 := by
    rw [hn, ha, inv_pow]
  obtain ⟨hθ, hζ⟩ := mid_theta_zeta hA1 hn hn0 hD0 hUhi hDa ha0 hninv hpw
  have hθ0 : 0 ≤ midθ n d := by unfold midθ; positivity
  have ht3 : 8 * a ^ 45 ≤ 1 / 65536 := by
    have := apow (a := a) (c := 8 * 65536) (p := 0) (q := 45) 1 ha0.le ha6 (by norm_num)
      (by norm_num) (by norm_num)
    rw [pow_zero] at this
    linarith
  have hζ0 : 0 ≤ midζ n d u := by unfold midζ; positivity
  have hz3 : 10244 * a ^ 98 ≤ 1 / 32 := by
    have := apow (a := a) (c := 10244 * 32) (p := 0) (q := 98) 1 ha0.le ha6 (by norm_num)
      (by norm_num) (by norm_num)
    rw [pow_zero] at this
    linarith
  have hθ' : midθ n d ≤ 1 / 65536 := hθ.trans ht3
  have hζ' : midζ n d u ≤ 1 / 32 := hζ.trans hz3
  have hηle := mid_eta_bound ha0 ha6 hθ0 hζ0 hθ hζ ht3
  obtain ⟨hη0, hη1⟩ := eta_bounds hθ0 hθ' hζ0 hζ' 2
  have hδ := mid_delta_bound hn0 hD1 hUD hθ0 hη0 (hη1.trans (by norm_num)) ha0 hninv
  have hUDa := mid_witness_product hA1 ha0 hd2 hUhi hpw
  refine ⟨u, hu11, hud, hdn, hθ', hζ', mid_comparison_bound hn0 hud ha0 ha6 hna hUDa hηle hδ, ?_⟩
  unfold midβ
  exact (add_le_add (mid_tail_bound (u := u) hn0 hD0 hUlo ha0 ha6 hpw hna hDa)
    (mid_variation_bound hn0 hD1 hDn ha0 ha6 hninv hDa)).trans_eq (by ring)

/-- **The count of regular graphs in the middle range.** -/
theorem regCountMid : RegCountMid := by
  refine ⟨fun n ↦ 10 * (n : ℝ) ^ (-(1 / 100 : ℝ)), ?_, ?_⟩
  · simpa using (tendsto_natCast_rpow_neg' (y := 1 / 100) (by norm_num)).const_mul 10
  · filter_upwards [eventually_ge_atTop (10 ^ 600)] with n hn d hd1 hd2
    have hnr : (10 : ℝ) ^ 600 ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hnr
    set A : ℝ := (n : ℝ) ^ (1 / 100 : ℝ) with hA
    have hA0 : 0 < A := rpow_pos_of_pos hn0 _
    have hpowA : ∀ k : ℕ, A ^ k = (n : ℝ) ^ ((k : ℝ) / 100) := fun k ↦ by
      rw [hA, ← rpow_natCast, ← rpow_mul hn0.le]; congr 1; ring
    have hA6 : (10 : ℝ) ^ 6 ≤ A := by
      have h1 : ((10 : ℝ) ^ 6) ^ 100 ≤ A ^ 100 := by
        have e : (((100 : ℕ) : ℝ) / 100) = 1 := by norm_num
        rw [hpowA 100, e, rpow_one, ← pow_mul]; exact hnr
      exact le_of_pow_le_pow_left₀ (by norm_num) hA0.le h1
    have hnA : (n : ℝ) = A ^ 100 := by
      have e : (((100 : ℕ) : ℝ) / 100) = 1 := by norm_num
      rw [hpowA 100, e, rpow_one]
    have hd1' : A ^ 20 ≤ d := by
      rw [hpowA 20]; norm_num; exact hd1
    have hd2' : (d : ℝ) ≤ 2 * A ^ 55 := by
      have h1 : (d : ℝ) ≤ (⌈(n : ℝ) ^ (11 / 20 : ℝ)⌉₊ : ℝ) := by exact_mod_cast hd2
      have h2 := Nat.ceil_lt_add_one (rpow_nonneg hn0.le (11 / 20 : ℝ))
      have h3 : A ^ 55 = (n : ℝ) ^ (11 / 20 : ℝ) := by rw [hpowA 55]; norm_num
      have h4 : (1 : ℝ) ≤ A ^ 55 := one_le_pow₀ (le_trans (by norm_num) hA6)
      rw [h3] at h4 ⊢
      linarith
    obtain ⟨u, hu, hud, hdn, hθ, hζ, hX, hβ⟩ := mid_bounds hA6 hnA hd1' hd2'
    have hainv : A⁻¹ = (n : ℝ) ^ (-(1 / 100 : ℝ)) := by rw [hA, rpow_neg hn0.le]
    have ha6 : A⁻¹ ≤ 1 / 10 ^ 6 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hA6
    have key := mid_finite hu hud hdn hθ hζ (hβ.trans (by linarith)) (by linarith)
    have hF : 0 ≤ regForm n d := by unfold regForm regMain; positivity
    refine key.trans (mul_le_mul_of_nonneg_right ?_ hF)
    rw [← hainv]
    have := inv_pos.mpr hA0
    linarith

end Erdos725Proof
