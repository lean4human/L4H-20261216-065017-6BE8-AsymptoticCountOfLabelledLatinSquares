/-
Adapted for Lean4Human 6BE8 from https://github.com/MrMineev/erdos725/blob/0f1d00c1d0d34ea2a5dfd5a6c66296522272620c/LatinAsymptotics/Switching/TauSecond.lean
Upstream proof by Daniel Alex Mineev and Devin (Cognition AI), under Apache-2.0.
This copy adjusts the source for the fixed submission rules.
-/

import Mathlib

/-!
# The link probability to third order (pure real analysis)
-/

namespace LatinAsymptotics.Switching

private theorem tau2_coefficient_bound {n m d p s Ct : ℝ}
    (hn : n = p + 2) (hs : s = p + 1) (hd : d = n - m)
    (hp1 : 1 ≤ p) (hm0 : 0 ≤ m) (hmn : m ≤ n)
    (hCt : Ct = -d * p ^ 2 + n * p * (m - 1) - n * s * p + 2 * n * s * (m - 1)) :
    |Ct - (4 * m - 2 * n) * p ^ 2| ≤ 42 * p ^ 2 := by
  have hid : Ct - (4 * m - 2 * n) * p ^ 2 =
      (8 * p + 4) * m - (4 * p ^ 2 + 10 * p + 4) := by
    rw [hCt, hd, hs, hn]
    ring
  have hp0 : 0 ≤ p := by linarith only [hp1]
  have hp2 : p ≤ p ^ 2 := by
    simpa only [mul_one, pow_two] using mul_le_mul_of_nonneg_left hp1 hp0
  have hp2' : 1 ≤ p ^ 2 := hp1.trans hp2
  have hfactor : 0 ≤ 8 * p + 4 := by positivity
  have hlo : 0 ≤ (8 * p + 4) * m := mul_nonneg hfactor hm0
  have hm' : m ≤ p + 2 := by rwa [hn] at hmn
  have hhi : (8 * p + 4) * m ≤ (8 * p + 4) * (p + 2) :=
    mul_le_mul_of_nonneg_left hm' hfactor
  rw [hid, abs_le]
  exact ⟨by linarith only [hlo, hp2, hp2'], by linarith only [hhi, hp2, hp2']⟩

private theorem tau2_expand {n m p s J t u v v' D ξ ξ₁ ξ₂ ζ Q Ct R d : ℝ}
    (hu : p * u = (m - 1) * t - J * ξ)
    (hv : p * v = (m - 1) * t - J * ξ₁)
    (hv' : p * v' = (m - 1) * t - J * ξ₂)
    (hD : p * D = t - v - v' - J * ζ)
    (hQ : Q = -(d * t) + n * u - n * s * D)
    (hCt : Ct = -d * p ^ 2 + n * p * (m - 1) - n * s * p + 2 * n * s * (m - 1))
    (hR : R = -(n * p * J * ξ) - n * s * J * (ξ₁ + ξ₂) + n * s * p * J * ζ) :
    p ^ 2 * Q = t * Ct + R := by
  rw [hQ, hCt, hR]
  linear_combination (n * p) * hu - (n * s * p) * hD + (n * s) * hv + (n * s) * hv'

private theorem tau2_residual_bound {n p s J q e ξ ξ₁ ξ₂ ζ R : ℝ}
    (hn0 : 0 ≤ n) (hp0 : 0 ≤ p) (hs0 : 0 ≤ s) (hJ0 : 0 ≤ J) (hq0 : 0 ≤ q)
    (hn3 : n ≤ 3 * p) (hJn : J ≤ 3 * p) (hps : p ≤ s)
    (hξ : |ξ| * s * q ≤ e) (hξ₁ : |ξ₁| * s * q ≤ 2 * e) (hξ₂ : |ξ₂| * s * q ≤ 2 * e)
    (hζ : |ζ| * (s * p) * q ≤ 8 * e)
    (hR : R = -(n * p * J * ξ) - n * s * J * (ξ₁ + ξ₂) + n * s * p * J * ζ) :
    |R| * q ≤ 117 * p ^ 2 * e := by
  have a1 : |ξ| * q * p ≤ e := by
    calc |ξ| * q * p ≤ |ξ| * q * s := mul_le_mul_of_nonneg_left hps (by positivity)
      _ = |ξ| * s * q := by ring
      _ ≤ e := hξ
  have a2 : (|ξ₁| + |ξ₂|) * s * q ≤ 4 * e := by
    calc (|ξ₁| + |ξ₂|) * s * q = |ξ₁| * s * q + |ξ₂| * s * q := by ring
      _ ≤ 4 * e := by linarith only [hξ₁, hξ₂]
  have hNJ : n * J ≤ (3 * p) * (3 * p) :=
    mul_le_mul hn3 hJn hJ0 (by positivity)
  have hNJ0 : 0 ≤ (3 * p) * (3 * p) := by positivity
  have r1 : |n * p * J * ξ| * q ≤ 9 * p ^ 2 * e := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc n * p * J * |ξ| * q = n * J * (|ξ| * q * p) := by ring
      _ ≤ (3 * p) * (3 * p) * e :=
          mul_le_mul hNJ a1 (by positivity) hNJ0
      _ = 9 * p ^ 2 * e := by ring
  have r2 : |n * s * J * (ξ₁ + ξ₂)| * q ≤ 36 * p ^ 2 * e := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc n * s * J * |ξ₁ + ξ₂| * q ≤ n * s * J * (|ξ₁| + |ξ₂|) * q := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)) hq0
      _ = n * J * ((|ξ₁| + |ξ₂|) * s * q) := by ring
      _ ≤ (3 * p) * (3 * p) * (4 * e) :=
          mul_le_mul hNJ a2 (by positivity) hNJ0
      _ = 36 * p ^ 2 * e := by ring
  have r3 : |n * s * p * J * ζ| * q ≤ 72 * p ^ 2 * e := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc n * s * p * J * |ζ| * q = n * J * (|ζ| * (s * p) * q) := by ring
      _ ≤ (3 * p) * (3 * p) * (8 * e) :=
          mul_le_mul hNJ hζ (by positivity) hNJ0
      _ = 72 * p ^ 2 * e := by ring
  have htriangle : |R| ≤
      |n * p * J * ξ| + |n * s * J * (ξ₁ + ξ₂)| + |n * s * p * J * ζ| := by
    rw [hR]
    calc _ ≤ |-(n * p * J * ξ) - n * s * J * (ξ₁ + ξ₂)| + |n * s * p * J * ζ| :=
          abs_add_le _ _
      _ ≤ _ := by
        have h := abs_sub (-(n * p * J * ξ)) (n * s * J * (ξ₁ + ξ₂))
        rw [abs_neg] at h
        exact add_le_add_right h _
  calc |R| * q ≤
      (|n * p * J * ξ| + |n * s * J * (ξ₁ + ξ₂)| + |n * s * p * J * ζ|) * q :=
        mul_le_mul_of_nonneg_right htriangle hq0
    _ = |n * p * J * ξ| * q + |n * s * J * (ξ₁ + ξ₂)| * q + |n * s * p * J * ζ| * q := by
        rw [add_mul, add_mul]
    _ ≤ 117 * p ^ 2 * e := by linarith only [r1, r2, r3]

private theorem tau2_linear_error {n m p s q t e Q Ct R : ℝ}
    (hp0 : 0 < p) (hq0 : 0 ≤ q) (hqs : q ≤ s) (ht0 : 0 ≤ t) (ht : t * s ≤ e)
    (hid : p ^ 2 * Q = t * Ct + R)
    (hCt : |Ct - (4 * m - 2 * n) * p ^ 2| ≤ 42 * p ^ 2)
    (hR : |R| * q ≤ 117 * p ^ 2 * e) :
    |Q - t * (4 * m - 2 * n)| * q ≤ 159 * e := by
  have hterr : |t * (Ct - (4 * m - 2 * n) * p ^ 2)| * q ≤ 42 * p ^ 2 * e := by
    rw [abs_mul, abs_of_nonneg ht0]
    have htq : t * q ≤ e := (mul_le_mul_of_nonneg_left hqs ht0).trans ht
    calc t * |Ct - (4 * m - 2 * n) * p ^ 2| * q
        = (t * q) * |Ct - (4 * m - 2 * n) * p ^ 2| := by ring
      _ ≤ e * (42 * p ^ 2) :=
          mul_le_mul htq hCt (abs_nonneg _) ((mul_nonneg ht0 hq0).trans htq)
      _ = 42 * p ^ 2 * e := by ring
  have heq : p ^ 2 * (Q - t * (4 * m - 2 * n)) = R + t * (Ct - (4 * m - 2 * n) * p ^ 2) := by
    rw [mul_sub, hid]
    ring
  have hsum : |p ^ 2 * (Q - t * (4 * m - 2 * n))| * q ≤ 159 * p ^ 2 * e := by
    rw [heq]
    have h := mul_le_mul_of_nonneg_right (abs_add_le R (t * (Ct - (4 * m - 2 * n) * p ^ 2))) hq0
    rw [add_mul] at h
    linarith only [h, hR, hterr]
  rw [abs_mul, abs_of_nonneg (sq_nonneg p), mul_assoc] at hsum
  refine le_of_mul_le_mul_left ?_ (pow_pos hp0 2)
  calc p ^ 2 * (|Q - t * (4 * m - 2 * n)| * q) ≤ 159 * p ^ 2 * e := hsum
    _ = p ^ 2 * (159 * e) := by ring

private theorem tau2_first_order {n m d s q t e Q' : ℝ}
    (hn0 : 0 < n) (hm0 : 0 ≤ m) (hd0 : 0 < d) (hs0 : 0 < s)
    (hq0 : 0 ≤ q) (he0 : 0 ≤ e) (hqs : q ≤ s) (hn3 : n ≤ 3 * s)
    (hmn : m ≤ n) (hdn : d ≤ n) (ht1 : |n * s ^ 2 * t - m * d| ≤ 3 * n * e)
    (hQ' : Q' = m * d * (4 * m - 2 * n) / (n * s ^ 2)) :
    |t * (4 * m - 2 * n) - Q'| * q ≤ 18 * e ∧ |Q'| ≤ 18 := by
  have hns : 0 < n * s ^ 2 := by positivity
  have hfour : |4 * m - 2 * n| ≤ 2 * n := by
    rw [abs_le]
    exact ⟨by linarith only [hm0], by linarith only [hmn]⟩
  constructor
  · have heq : t * (4 * m - 2 * n) - Q' =
        (n * s ^ 2 * t - m * d) * (4 * m - 2 * n) / (n * s ^ 2) := by
      rw [hQ']
      field_simp [hn0.ne', hs0.ne'] <;> ring
    rw [heq, abs_div, abs_of_pos hns, abs_mul, div_mul_eq_mul_div, div_le_iff₀ hns]
    calc |n * s ^ 2 * t - m * d| * |4 * m - 2 * n| * q
        ≤ (3 * n * e) * (2 * n) * s :=
          mul_le_mul (mul_le_mul ht1 hfour (abs_nonneg _) (by positivity)) hqs hq0 (by positivity)
      _ = 6 * e * n * (n * s) := by ring
      _ ≤ 6 * e * (3 * s) * (n * s) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn3 (by positivity)) (by positivity)
      _ = 18 * e * (n * s ^ 2) := by ring
  · have hmd : m * d ≤ n * n := mul_le_mul hmn hdn hd0.le hn0.le
    have hmd0 : 0 ≤ m * d := mul_nonneg hm0 hd0.le
    rw [hQ', abs_div, abs_of_pos hns, abs_mul, abs_of_nonneg hmd0, div_le_iff₀ hns]
    calc m * d * |4 * m - 2 * n| ≤ (n * n) * (2 * n) :=
          mul_le_mul hmd hfour (abs_nonneg _) (by positivity)
      _ = 2 * n * (n * n) := by ring
      _ ≤ 2 * n * ((3 * s) * (3 * s)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hn3 hn3 hn0.le (by positivity)) (by positivity)
      _ = 18 * (n * s ^ 2) := by ring

private theorem tau2_finish {n m d s q J lam E r Y Q Q' : ℝ}
    (hn0 : 0 < n) (hd0 : 0 < d) (hs0 : 0 < s) (hq0 : 0 ≤ q) (hqn : q ≤ n)
    (hJ0 : 0 ≤ J) (hJ1 : J + 1 ≤ n) (hlam : lam * d = n)
    (hlam1 : 1 ≤ lam) (hE : 1 ≤ E) (hr0 : 0 < r)
    (hr1 : 1 ≤ lam * r) (hr2 : (lam * r - 1) * n ≤ lam ^ 2 * E)
    (hY : Y * r = (J + 1) * Q) (hQ' : Q' = m * d * (4 * m - 2 * n) / (n * s ^ 2))
    (hQerr : |Q - Q'| * q ≤ 177 * (lam * E)) (hQ'bound : |Q'| ≤ 18) :
    |Y + 2 * (J + 1) * m * (n - 2 * m) / s ^ 2| * q ≤ 200 * lam ^ 3 * E * n := by
  have hlam0 : 0 < lam := by linarith only [hlam1]
  have hE0 : 0 ≤ E := by linarith only [hE]
  have hYs : 2 * (J + 1) * m * (n - 2 * m) / s ^ 2 = -((J + 1) * (lam * Q')) := by
    rw [hQ', ← hlam]
    field_simp [hlam0.ne', hd0.ne', hs0.ne'] <;> ring
  have hid : (Y + 2 * (J + 1) * m * (n - 2 * m) / s ^ 2) * r
      = (J + 1) * ((Q - Q') - (lam * r - 1) * Q') := by
    rw [hYs, add_mul, hY]
    ring
  have hx0 : 0 ≤ lam * r - 1 := sub_nonneg.mpr hr1
  have hxq : (lam * r - 1) * q ≤ lam ^ 2 * E :=
    (mul_le_mul_of_nonneg_left hqn hx0).trans hr2
  have hscaled : |(lam * r - 1) * Q'| * q ≤ 18 * (lam ^ 2 * E) := by
    rw [abs_mul, abs_of_nonneg hx0]
    calc (lam * r - 1) * |Q'| * q = ((lam * r - 1) * q) * |Q'| := by ring
      _ ≤ (lam ^ 2 * E) * 18 := mul_le_mul hxq hQ'bound (abs_nonneg _) (by positivity)
      _ = 18 * (lam ^ 2 * E) := by ring
  have hdiff : |(Q - Q') - (lam * r - 1) * Q'| * q ≤ 195 * lam ^ 2 * E := by
    have h := mul_le_mul_of_nonneg_right (abs_sub (Q - Q') ((lam * r - 1) * Q')) hq0
    rw [add_mul] at h
    have hpow : lam ≤ lam ^ 2 := by
      simpa only [mul_one, pow_two] using mul_le_mul_of_nonneg_left hlam1 hlam0.le
    have he : lam * E ≤ lam ^ 2 * E := mul_le_mul_of_nonneg_right hpow hE0
    linarith only [h, hQerr, hscaled, he]
  set Z : ℝ := |Y + 2 * (J + 1) * m * (n - 2 * m) / s ^ 2| with hZ
  have hZ0 : 0 ≤ Z := abs_nonneg _
  have hzrq : Z * r * q ≤ n * (195 * lam ^ 2 * E) := by
    rw [hZ, ← abs_of_pos hr0, ← abs_mul, hid, abs_mul,
      abs_of_nonneg (by linarith only [hJ0] : 0 ≤ J + 1), mul_assoc]
    exact mul_le_mul hJ1 hdiff (mul_nonneg (abs_nonneg _) hq0) hn0.le
  have hzq : Z * q ≤ Z * q * (lam * r) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hr1 (mul_nonneg hZ0 hq0)
  calc Z * q ≤ Z * q * (lam * r) := hzq
    _ = lam * (Z * r * q) := by ring
    _ ≤ lam * (n * (195 * lam ^ 2 * E)) := mul_le_mul_of_nonneg_left hzrq hlam0.le
    _ = 195 * lam ^ 3 * E * n := by ring
    _ ≤ 200 * lam ^ 3 * E * n := by
        have h : 0 ≤ lam ^ 3 * E * n := by positivity
        linarith only [h]

/-- Pure algebra behind the refined expansion of the link probability. All quantities are
normalised by the number of rectangles at level `J`. -/
theorem tau2_real {n m d J p s q lam E t u v v' D ξ ξ₁ ξ₂ ζ r Y : ℝ}
    (hp : p = n - 2) (hs : s = n - 1) (hd : d = n - m) (hq : q = n - J - 2)
    (hp1 : 1 ≤ p) (hm0 : 0 ≤ m) (hd0 : 0 < d) (hlam : lam * d = n) (hE : 1 ≤ E)
    (hJ0 : 0 ≤ J) (hq1 : 1 ≤ q)
    (ht0 : 0 ≤ t) (ht : t * s ≤ E) (ht1 : |n * s ^ 2 * t - m * d| ≤ 3 * n * (lam * E))
    (hu : p * u = (m - 1) * t - J * ξ) (hξ : |ξ| * s * q ≤ lam * E)
    (hv : p * v = (m - 1) * t - J * ξ₁) (hξ₁ : |ξ₁| * s * q ≤ 2 * (lam * E))
    (hv' : p * v' = (m - 1) * t - J * ξ₂) (hξ₂ : |ξ₂| * s * q ≤ 2 * (lam * E))
    (hD : p * D = t - v - v' - J * ζ) (hζ : |ζ| * (s * p) * q ≤ 8 * (lam * E))
    (hr1 : 1 ≤ lam * r) (hr2 : (lam * r - 1) * n ≤ lam ^ 2 * E)
    (hY : Y * r = (J + 1) * (-(d * t) + n * u - n * s * D)) :
    |Y + 2 * (J + 1) * m * (n - 2 * m) / s ^ 2| * q ≤ 200 * lam ^ 3 * E * n := by
  have hn : n = p + 2 := by linarith only [hp]
  have hs' : s = p + 1 := by linarith only [hs, hn]
  have hn0 : 0 < n := by linarith only [hn, hp1]
  have hs0 : 0 < s := by linarith only [hs', hp1]
  have hp0 : 0 < p := by linarith only [hp1]
  have hq0 : 0 < q := by linarith only [hq1]
  have hn3 : n ≤ 3 * p := by linarith only [hn, hp1]
  have hJ1 : J + 1 ≤ n := by linarith only [hq, hq1]
  have hJn : J ≤ 3 * p := by linarith only [hJ1, hn3]
  have hqs : q ≤ s := by linarith only [hq, hs, hJ0]
  have hmn : m ≤ n := by linarith only [hd, hd0]
  have hlam1 : 1 ≤ lam := by
    by_contra hc
    push Not at hc
    have h := mul_lt_mul_of_pos_right hc hd0
    linarith only [h, hlam, hd, hm0]
  have hlam0 : 0 ≤ lam := by linarith only [hlam1]
  have hE0 : 0 ≤ E := by linarith only [hE]
  have hr0 : 0 < r := by
    by_contra hc
    push Not at hc
    have h := mul_nonpos_of_nonneg_of_nonpos hlam0 hc
    linarith only [h, hr1]
  let e : ℝ := lam * E
  let Q : ℝ := -(d * t) + n * u - n * s * D
  let Ct : ℝ := -d * p ^ 2 + n * p * (m - 1) - n * s * p + 2 * n * s * (m - 1)
  let R : ℝ := -(n * p * J * ξ) - n * s * J * (ξ₁ + ξ₂) + n * s * p * J * ζ
  have hid : p ^ 2 * Q = t * Ct + R := tau2_expand hu hv hv' hD rfl rfl rfl
  have hCt : |Ct - (4 * m - 2 * n) * p ^ 2| ≤ 42 * p ^ 2 :=
    tau2_coefficient_bound hn hs' hd hp1 hm0 hmn rfl
  have hR : |R| * q ≤ 117 * p ^ 2 * e :=
    tau2_residual_bound hn0.le hp0.le hs0.le hJ0 hq0.le hn3 hJn (by linarith only [hs'])
      hξ hξ₁ hξ₂ hζ rfl
  have hEe : E ≤ e := le_mul_of_one_le_left hE0 hlam1
  have hlinear : |Q - t * (4 * m - 2 * n)| * q ≤ 159 * e :=
    tau2_linear_error hp0 hq0.le hqs ht0 (ht.trans hEe) hid hCt hR
  let Q' : ℝ := m * d * (4 * m - 2 * n) / (n * s ^ 2)
  have hns : n ≤ 3 * s := by linarith only [hs, hn, hp1]
  obtain ⟨happrox, hQ'bound⟩ :=
    tau2_first_order hn0 hm0 hd0 hs0 hq0.le (mul_nonneg hlam0 hE0) hqs hns hmn
      (by linarith only [hd, hm0]) ht1 (show Q' = _ from rfl)
  have hQerr : |Q - Q'| * q ≤ 177 * e := by
    have h := mul_le_mul_of_nonneg_right
      (abs_add_le (Q - t * (4 * m - 2 * n)) (t * (4 * m - 2 * n) - Q')) hq0.le
    rw [sub_add_sub_cancel, add_mul] at h
    linarith only [h, hlinear, happrox]
  exact tau2_finish hn0 hd0 hs0 hq0.le (by linarith only [hq, hJ0])
    hJ0 hJ1 hlam hlam1 hE hr0 hr1 hr2 hY rfl hQerr hQ'bound

end LatinAsymptotics.Switching
