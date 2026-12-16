/-
Adapted for Lean4Human 6BE8 from https://github.com/MrMineev/erdos725/blob/0f1d00c1d0d34ea2a5dfd5a6c66296522272620c/LatinAsymptotics/Switching/LogSum.lean
Upstream proof by Daniel Alex Mineev and Devin (Cognition AI), under Apache-2.0.
This copy adjusts the source for the fixed submission rules.
-/

import Mathlib

/-!
# Summation of the logarithms of the level ratios (pure real analysis)
-/

open Finset

namespace LatinAsymptotics.Switching

theorem log_term {x y : ℝ} (hx : 0 ≤ x) : |Real.log (1 + x) - y| ≤ |x - y| + x ^ 2 := by
  have h1 : Real.log (1 + x) ≤ x := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + x); linarith
  have h2 : x - x ^ 2 ≤ Real.log (1 + x) := by
    have h := Real.one_sub_inv_le_log_of_pos (by linarith : (0 : ℝ) < 1 + x)
    have : x - x ^ 2 ≤ 1 - (1 + x)⁻¹ := by
      rw [le_sub_iff_add_le, ← le_sub_iff_add_le', inv_le_comm₀ (by linarith) (by nlinarith)]
      rw [inv_le_iff_one_le_mul₀ (by nlinarith)]
      nlinarith [pow_nonneg hx 3]
    linarith
  have h3 : |Real.log (1 + x) - x| ≤ x ^ 2 := by rw [abs_le]; constructor <;> linarith
  calc |Real.log (1 + x) - y| = |(x - y) + (Real.log (1 + x) - x)| := by ring_nf
    _ ≤ |x - y| + |Real.log (1 + x) - x| := abs_add_le _ _
    _ ≤ _ := by linarith

theorem sum_range_cast (k : ℕ) : ∑ J ∈ range k, (J : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ih]; push_cast; ring

private theorem logRatio_lower {n : ℕ} (hn : 3 ≤ n) {d : ℝ} {r t : ℕ → ℝ}
    (hn0 : (0 : ℝ) < n) (hdn0 : 0 < d / n) (h0 : r 0 = d / n)
    (hrec : ∀ J, 1 ≤ J → J ≤ n - 1 → r J = d / n + J * t (J - 1) / (n * r (J - 1)))
    (ht0 : ∀ K, K ≤ n - 2 → 0 ≤ t K) :
    ∀ J, J ≤ n - 1 → d / n ≤ r J := by
  intro J
  induction J with
  | zero => intro _; rw [h0]
  | succ J ih =>
    intro hJ
    have hr := ih (by omega)
    rw [hrec (J + 1) (by omega) hJ, Nat.add_sub_cancel]
    have hnonneg : 0 ≤ ((J + 1 : ℕ) : ℝ) * t J / (n * r J) :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) (ht0 J (by omega)))
        (mul_nonneg hn0.le (hdn0.le.trans hr))
    linarith only [hnonneg]

private theorem scaledLogRatio_bounds {n : ℕ} (hn : 3 ≤ n) {d s lam E : ℝ}
    (hd : 0 < d) (hn0 : (0 : ℝ) < n) (hs : s = (n : ℝ) - 1) (hs0 : 0 < s)
    (hlam : lam = n / d) (hlam0 : 0 < lam) (hlamdn : lam * (d / n) = 1)
    (hE0 : 0 < E) {r t : ℕ → ℝ}
    (h0 : r 0 = d / n)
    (hrec : ∀ J, 1 ≤ J → J ≤ n - 1 → r J = d / n + J * t (J - 1) / (n * r (J - 1)))
    (ht0 : ∀ K, K ≤ n - 2 → 0 ≤ t K) (ht1 : ∀ K, K ≤ n - 2 → t K ≤ E / s)
    (hLower : ∀ J, J ≤ n - 1 → d / n ≤ r J) :
    ∀ J, J ≤ n - 1 → 0 ≤ lam * r J - 1 ∧ lam * r J - 1 ≤ lam ^ 2 * E / n := by
  intro J hJ
  refine ⟨?_, ?_⟩
  · have h := mul_le_mul_of_nonneg_left (hLower J hJ) hlam0.le
    rw [hlamdn] at h
    exact sub_nonneg.mpr h
  · rcases Nat.eq_zero_or_pos J with rfl | hJ1
    · rw [h0, hlamdn, sub_self]
      positivity
    · have hr := hLower (J - 1) (by omega)
      have hr0 : 0 < r (J - 1) := (div_pos hd hn0).trans_le hr
      rw [hrec J hJ1 hJ, mul_add, hlamdn, add_sub_cancel_left]
      have hJs : (J : ℝ) ≤ s := by
        have hcast : ((J + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : J + 1 ≤ n)
        push_cast at hcast
        linarith only [hcast, hs]
      have hprod : (J : ℝ) * t (J - 1) ≤ E := calc
        _ ≤ s * (E / s) := mul_le_mul hJs (ht1 _ (by omega)) (ht0 _ (by omega)) hs0.le
        _ = E := by field_simp [hs0.ne']
      have hdiv : (J : ℝ) * t (J - 1) / (n * r (J - 1)) ≤ E / d := by
        rw [div_le_div_iff₀ (mul_pos hn0 hr0) hd]
        have hden : d ≤ n * r (J - 1) := by
          have h := mul_le_mul_of_nonneg_left hr hn0.le
          rwa [mul_div_cancel₀ _ hn0.ne'] at h
        exact (mul_le_mul_of_nonneg_right hprod hd.le).trans
          (mul_le_mul_of_nonneg_left hden hE0.le)
      calc lam * ((J : ℝ) * t (J - 1) / (n * r (J - 1))) ≤ lam * (E / d) :=
            mul_le_mul_of_nonneg_left hdiv hlam0.le
        _ = lam ^ 2 * E / n := by rw [hlam]; field_simp

private theorem logRatio_initial_error {n d m s lam E tt : ℝ}
    (hn3 : 3 ≤ n) (hd : 0 < d) (hm : 0 ≤ m) (hdm : d + m = n)
    (hs : s = n - 1) (hs0 : 0 < s) (hlam : lam = n / d) (hlam1 : 1 ≤ lam)
    (hE : 1 ≤ E) (htt0 : 0 ≤ tt) (htt : tt ≤ E / s) :
    1 / d * lam * |tt - m * d / (n * s ^ 2)| ≤ 4 * lam ^ 4 * E ^ 2 / s ^ 2 := by
  have hn0 : 0 < n := by linarith only [hn3]
  have hE0 : 0 ≤ E := by linarith only [hE]
  have hlam0 : 0 ≤ lam := by linarith only [hlam1]
  have hrho0 : 0 ≤ m * d / (n * s ^ 2) := by positivity
  have hrho : m * d / (n * s ^ 2) ≤ E / s := by
    rw [div_le_div_iff₀ (by positivity) hs0]
    have hmd : m * d ≤ n * s := by
      have hm' : m = n - d := by linarith only [hdm]
      rw [hs, hm']
      nlinarith only [sq_nonneg (2 * d - n), sq_nonneg n, mul_nonneg hn0.le (sub_nonneg.mpr hn3)]
    calc m * d * s ≤ n * s * s := mul_le_mul_of_nonneg_right hmd hs0.le
      _ = 1 * (n * s ^ 2) := by ring
      _ ≤ E * (n * s ^ 2) := mul_le_mul_of_nonneg_right hE (by positivity)
  have habs : |tt - m * d / (n * s ^ 2)| ≤ E / s := by
    rw [abs_le]
    exact ⟨by linarith only [htt0, hrho], by linarith only [htt, hrho0]⟩
  have hpow : lam ^ 2 ≤ lam ^ 4 := pow_le_pow_right₀ hlam1 (by norm_num)
  have hsq : E ≤ E ^ 2 := by
    simpa only [mul_one, pow_two] using mul_le_mul_of_nonneg_left hE hE0
  have hnum : lam ^ 2 * E ≤ lam ^ 4 * E ^ 2 :=
    mul_le_mul hpow hsq hE0 (pow_nonneg hlam0 _)
  calc 1 / d * lam * |tt - m * d / (n * s ^ 2)| ≤ 1 / d * lam * (E / s) :=
        mul_le_mul_of_nonneg_left habs (by positivity)
    _ = lam ^ 2 * E / (n * s) := by rw [hlam]; field_simp <;> ring
    _ ≤ lam ^ 2 * E / (s * s) :=
        div_le_div_of_nonneg_left (by positivity) (mul_pos hs0 hs0)
          (mul_le_mul_of_nonneg_right (by linarith only [hs]) hs0.le)
    _ = lam ^ 2 * E / s ^ 2 := by rw [← pow_two s]
    _ ≤ lam ^ 4 * E ^ 2 / s ^ 2 := div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ 4 * (lam ^ 4 * E ^ 2 / s ^ 2) := le_mul_of_one_le_left (by positivity) (by norm_num)
    _ = 4 * lam ^ 4 * E ^ 2 / s ^ 2 := by ring

private theorem logRatio_later_error {n d s lam E j tt rho x : ℝ}
    (hd : 0 < d) (hs0 : 0 < s) (hsn : s ≤ n) (hlam : lam = n / d)
    (hlam1 : 1 ≤ lam) (hE : 1 ≤ E) (hj : j ≤ s) (htt0 : 0 ≤ tt) (hx0 : 0 ≤ x)
    (hx : x ≤ lam ^ 2 * E / n) (ht : tt ≤ E / s)
    (hρ : |tt - rho| ≤ 3 * lam * E ^ 2 / s ^ 2) :
    j / d * lam * (|tt - rho| + tt * x) ≤ 4 * lam ^ 4 * E ^ 2 / s ^ 2 := by
  have hlam0 : 0 ≤ lam := by linarith only [hlam1]
  have hE0 : 0 ≤ E := by linarith only [hE]
  have hx' : x ≤ lam ^ 2 * E / s :=
    hx.trans (div_le_div_of_nonneg_left (by positivity) hs0 hsn)
  have htx : tt * x ≤ lam ^ 2 * E ^ 2 / s ^ 2 := calc
    _ ≤ E / s * (lam ^ 2 * E / s) := mul_le_mul ht hx' hx0 (by positivity)
    _ = _ := by field_simp <;> ring
  have hpow : lam ≤ lam ^ 2 := by
    simpa only [mul_one, pow_two] using mul_le_mul_of_nonneg_left hlam1 hlam0
  have hρ' : |tt - rho| ≤ 3 * lam ^ 2 * E ^ 2 / s ^ 2 := by
    refine hρ.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by norm_num))
      (sq_nonneg E)
  have hsum : |tt - rho| + tt * x ≤ 4 * lam ^ 2 * E ^ 2 / s ^ 2 := calc
    _ ≤ 3 * lam ^ 2 * E ^ 2 / s ^ 2 + lam ^ 2 * E ^ 2 / s ^ 2 := add_le_add hρ' htx
    _ = _ := by ring
  have hjd : j / d ≤ lam := by
    rw [hlam]
    exact div_le_div_of_nonneg_right (hj.trans hsn) hd.le
  have hscale : j / d * lam ≤ lam ^ 2 := by
    simpa only [pow_two] using mul_le_mul_of_nonneg_right hjd hlam0
  calc j / d * lam * (|tt - rho| + tt * x)
      ≤ lam ^ 2 * (4 * lam ^ 2 * E ^ 2 / s ^ 2) :=
        mul_le_mul hscale hsum (add_nonneg (abs_nonneg _) (mul_nonneg htt0 hx0)) (sq_nonneg _)
    _ = 4 * lam ^ 4 * E ^ 2 / s ^ 2 := by ring

private theorem logRatio_linear_identity {n d m s lam j u v tt x : ℝ}
    (hn0 : 0 < n) (hd : 0 < d) (hs0 : 0 < s) (hx : 0 < 1 + x)
    (hlam : lam = n / d) (hlamdn : lam * (d / n) = 1)
    (hu : u = d / n + j * tt / (n * v)) (hv : v = (1 + x) / lam) :
    lam * u - 1 - j * (m / (d * s ^ 2)) =
      j / d * lam * ((tt - m * d / (n * s ^ 2)) - tt * x / (1 + x)) := by
  rw [hu, mul_add, hlamdn, add_sub_cancel_left, hv, hlam]
  field_simp [hn0.ne', hd.ne', hs0.ne', hx.ne'] <;> ring

private theorem logRatio_term {n : ℕ} (hn : 3 ≤ n) {d m s lam E : ℝ}
    (hd : 0 < d) (hm : 0 ≤ m) (hdm : d + m = n) (hs : s = (n : ℝ) - 1)
    (hs0 : 0 < s) (hlam : lam = n / d) (hlam1 : 1 ≤ lam) (hlamdn : lam * (d / n) = 1)
    (hE : 1 ≤ E) {r t : ℕ → ℝ}
    (h0 : r 0 = d / n)
    (hrec : ∀ J, 1 ≤ J → J ≤ n - 1 → r J = d / n + J * t (J - 1) / (n * r (J - 1)))
    (ht0 : ∀ K, K ≤ n - 2 → 0 ≤ t K) (ht1 : ∀ K, K ≤ n - 2 → t K ≤ E / s)
    (ht2 : ∀ K, 1 ≤ K → K ≤ n - 2 →
      |t K - m * d / (n * s ^ 2)| ≤ 3 * lam * E ^ 2 / s ^ 2)
    (hScaled : ∀ J, J ≤ n - 1 → 0 ≤ lam * r J - 1 ∧ lam * r J - 1 ≤ lam ^ 2 * E / n)
    (J : ℕ) (hJ : J < n) :
    |Real.log (r J) - Real.log (d / n) - J * (m / (d * s ^ 2))|
      ≤ 5 * lam ^ 4 * E ^ 2 / s ^ 2 := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith only [hn3]
  have hsn : s ≤ n := by linarith only [hs]
  have hlam0 : 0 < lam := by linarith only [hlam1]
  have hE0 : 0 ≤ E := by linarith only [hE]
  have hdn0 : 0 < d / n := div_pos hd hn0
  rcases Nat.eq_zero_or_pos J with rfl | hJ1
  · have hpos : 0 ≤ 5 * lam ^ 4 * E ^ 2 / s ^ 2 := by positivity
    simpa [h0] using hpos
  have hJn : J ≤ n - 1 := by omega
  obtain ⟨bx0, bx1⟩ := hScaled J hJn
  set x' : ℝ := lam * r (J - 1) - 1 with hx'
  have hprev := hScaled (J - 1) (by omega)
  have hx0 : 0 ≤ x' := hprev.1
  have hxle : x' ≤ lam ^ 2 * E / n := hprev.2
  have hx1 : 0 < 1 + x' := by linarith only [hx0]
  have hrJ : r J = d / n * (1 + (lam * r J - 1)) := by
    rw [add_sub_cancel, ← mul_assoc, mul_comm (d / n), hlamdn, one_mul]
  have hlog : Real.log (r J) = Real.log (d / n) + Real.log (1 + (lam * r J - 1)) := by
    conv_lhs => rw [hrJ]
    rw [Real.log_mul hdn0.ne' (by linarith only [bx0])]
  rw [hlog, add_sub_cancel_left]
  refine (log_term bx0).trans ?_
  have hx2 : (lam * r J - 1) ^ 2 ≤ lam ^ 4 * E ^ 2 / s ^ 2 := by
    have h1 : lam ^ 2 * E / n ≤ lam ^ 2 * E / s :=
      div_le_div_of_nonneg_left (by positivity) hs0 hsn
    calc (lam * r J - 1) ^ 2 ≤ (lam ^ 2 * E / s) ^ 2 :=
          pow_le_pow_left₀ bx0 (bx1.trans h1) 2
      _ = lam ^ 4 * E ^ 2 / s ^ 2 := by rw [div_pow]; ring
  let tt : ℝ := t (J - 1)
  set rho : ℝ := m * d / (n * s ^ 2) with hrho
  have htt0 : 0 ≤ tt := ht0 _ (by omega)
  have ht : tt ≤ E / s := ht1 _ (by omega)
  have hrr : r (J - 1) = (1 + x') / lam := by
    rw [hx']
    field_simp [hlam0.ne'] <;> ring
  have ident : lam * r J - 1 - J * (m / (d * s ^ 2))
        = J / d * lam * ((tt - rho) - tt * x' / (1 + x')) :=
    logRatio_linear_identity hn0 hd hs0 hx1 hlam hlamdn (hrec J hJ1 hJn) hrr
  have hfrac : tt * x' / (1 + x') ≤ tt * x' := by
    rw [div_le_iff₀ hx1]
    calc tt * x' = (tt * x') * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hx0) (mul_nonneg htt0 hx0)
  have hfrac0 : 0 ≤ tt * x' / (1 + x') := div_nonneg (mul_nonneg htt0 hx0) hx1.le
  have habs : |(tt - rho) - tt * x' / (1 + x')| ≤ |tt - rho| + tt * x' := by
    calc _ ≤ |tt - rho| + |tt * x' / (1 + x')| := abs_sub _ _
      _ ≤ _ := by
        rw [abs_of_nonneg hfrac0]
        exact add_le_add_right hfrac _
  have hJd : 0 ≤ (J : ℝ) / d * lam := by positivity
  have hxy : |lam * r J - 1 - J * (m / (d * s ^ 2))| ≤ 4 * lam ^ 4 * E ^ 2 / s ^ 2 := by
    rw [ident, abs_mul, abs_of_nonneg hJd]
    refine (mul_le_mul_of_nonneg_left habs hJd).trans ?_
    rcases Nat.eq_or_lt_of_le hJ1 with hJe | hJ2
    · have hJ0 : J - 1 = 0 := by omega
      have hJc : (J : ℝ) = 1 := by rw [← hJe]; simp
      have hxzero : x' = 0 := by rw [hx', hJ0, h0, hlamdn, sub_self]
      rw [hxzero, mul_zero, add_zero, hJc, hrho]
      exact logRatio_initial_error hn3 hd hm hdm hs hs0 hlam hlam1 hE htt0 ht
    · have hρ : |tt - rho| ≤ 3 * lam * E ^ 2 / s ^ 2 :=
        ht2 (J - 1) (by omega) (by omega)
      have hJs : (J : ℝ) ≤ s := by
        have hcast : ((J + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : J + 1 ≤ n)
        push_cast at hcast
        linarith only [hcast, hs]
      exact logRatio_later_error hd hs0 hsn hlam hlam1 hE hJs htt0 hx0 hxle ht hρ
  calc
    _ ≤ 4 * lam ^ 4 * E ^ 2 / s ^ 2 + lam ^ 4 * E ^ 2 / s ^ 2 := add_le_add hxy hx2
    _ = _ := by ring

/-- The summation of the logarithms: an abstract recursion for the level ratios `r J` in terms
of link probabilities `t J` gives the sum of `log (r J)` up to an error of order `1 / n`. -/
theorem sum_log_le {n : ℕ} (hn : 3 ≤ n) {d m lam E : ℝ} (hd : 0 < d) (hm : 0 ≤ m)
    (hdm : d + m = n) (hlam : lam = n / d) (hE : 1 ≤ E) {r t : ℕ → ℝ}
    (h0 : r 0 = d / n)
    (hrec : ∀ J, 1 ≤ J → J ≤ n - 1 → r J = d / n + J * t (J - 1) / (n * r (J - 1)))
    (ht0 : ∀ K, K ≤ n - 2 → 0 ≤ t K)
    (ht1 : ∀ K, K ≤ n - 2 → t K ≤ E / ((n : ℝ) - 1))
    (ht2 : ∀ K, 1 ≤ K → K ≤ n - 2 →
      |t K - m * d / (n * ((n : ℝ) - 1) ^ 2)| ≤ 3 * lam * E ^ 2 / ((n : ℝ) - 1) ^ 2) :
    |∑ J ∈ range n, Real.log (r J) - n * Real.log (d / n) - m / (2 * d)|
      ≤ 8 * lam ^ 4 * E ^ 2 / ((n : ℝ) - 1) := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith only [hn3]
  set s : ℝ := (n : ℝ) - 1 with hs
  have hs2 : 2 ≤ s := by linarith only [hs, hn3]
  have hs0 : 0 < s := by linarith only [hs2]
  have hlam1 : 1 ≤ lam := by
    rw [hlam, le_div_iff₀ hd, one_mul]
    linarith only [hdm, hm]
  have hlam0 : 0 < lam := by linarith only [hlam1]
  have hE0 : 0 < E := by linarith only [hE]
  have hlamdn : lam * (d / n) = 1 := by rw [hlam]; field_simp
  have hLower := logRatio_lower hn hn0 (div_pos hd hn0) h0 hrec ht0
  have hScaled := scaledLogRatio_bounds hn hd hn0 hs hs0 hlam hlam0 hlamdn hE0 h0 hrec ht0 ht1 hLower
  have hTerm := logRatio_term hn hd hm hdm hs hs0 hlam hlam1 hlamdn hE h0 hrec ht0 ht1 ht2 hScaled
  have hsum : ∑ J ∈ range n, (J : ℝ) * (m / (d * s ^ 2)) = m / (2 * d) + m / (2 * d * s) := by
    rw [← sum_mul, sum_range_cast, ← hs]
    have : (n : ℝ) = s + 1 := by rw [hs]; ring
    rw [this]
    field_simp <;> ring
  have hD : |∑ J ∈ range n, (Real.log (r J) - Real.log (d / n) - J * (m / (d * s ^ 2)))|
      ≤ n * (5 * lam ^ 4 * E ^ 2 / s ^ 2) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum fun J hJ ↦ hTerm J (mem_range.mp hJ)).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul]
  rw [sum_sub_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, hsum] at hD
  have hlast : m / (2 * d * s) ≤ lam ^ 4 * E ^ 2 / (2 * s) := by
    have h1 : m / d ≤ lam := by
      rw [hlam]; exact div_le_div_of_nonneg_right (by linarith only [hdm, hd]) hd.le
    have h2 : lam ≤ lam ^ 4 * E ^ 2 := by
      have hlam4 : lam ≤ lam ^ 4 := by
        calc lam = lam ^ 1 := (pow_one _).symm
          _ ≤ lam ^ 4 := pow_le_pow_right₀ hlam1 (by norm_num)
      have hE2 : (1 : ℝ) ≤ E ^ 2 := by
        calc 1 ≤ E := hE
          _ ≤ E ^ 2 := by
            simpa only [mul_one, pow_two] using mul_le_mul_of_nonneg_left hE hE0.le
      exact hlam4.trans (le_mul_of_one_le_right (pow_nonneg hlam0.le _) hE2)
    calc m / (2 * d * s) = m / d / (2 * s) := by field_simp
      _ ≤ lam ^ 4 * E ^ 2 / (2 * s) :=
          div_le_div_of_nonneg_right (h1.trans h2) (by positivity)
  have hlast0 : 0 ≤ m / (2 * d * s) := by positivity
  have hmain : (n : ℝ) * (5 * lam ^ 4 * E ^ 2 / s ^ 2) ≤ 15 / 2 * lam ^ 4 * E ^ 2 / s := by
    have : (n : ℝ) ≤ 3 / 2 * s := by linarith only [hs, hs2]
    calc (n : ℝ) * (5 * lam ^ 4 * E ^ 2 / s ^ 2)
        ≤ 3 / 2 * s * (5 * lam ^ 4 * E ^ 2 / s ^ 2) :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ = 15 / 2 * lam ^ 4 * E ^ 2 / s := by field_simp; ring
  have e : 8 * lam ^ 4 * E ^ 2 / s
      = 15 / 2 * lam ^ 4 * E ^ 2 / s + lam ^ 4 * E ^ 2 / (2 * s) := by field_simp; ring
  rw [abs_le] at hD ⊢
  constructor <;> linarith only [hD.1, hD.2, hmain, hlast, hlast0, e]

end LatinAsymptotics.Switching
