/-
Adapted for Lean4Human 6BE8 from https://github.com/MrMineev/erdos725/blob/0f1d00c1d0d34ea2a5dfd5a6c66296522272620c/LatinAsymptotics/Switching/LogSum2.lean
Upstream proof by Daniel Alex Mineev and Devin (Cognition AI), under Apache-2.0.
This copy adjusts the source for the fixed submission rules.
-/

import LatinAsymptotics.Switching.LogSum

/-!
# Second-order summation of the logarithms of the level ratios (pure real analysis)
-/

open Finset

namespace LatinAsymptotics.Switching

private theorem ratio_index_le {n J : ℕ} {s : ℝ} (hn : 3 ≤ n)
    (hs : s = (n : ℝ) - 1) (hJ : J ≤ n - 1) : (J : ℝ) ≤ s := by
  have hcast : ((J + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : J + 1 ≤ n)
  push_cast at hcast
  linarith only [hcast, hs]

private theorem ratio_lower_bound {n : ℕ} (hn : 3 ≤ n) {d : ℝ} {r t : ℕ → ℝ}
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

private theorem scaled_ratio_bounds {n : ℕ} (hn : 3 ≤ n) {d s lam E : ℝ}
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
      have hJs := ratio_index_le hn hs hJ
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

private theorem ratio_initial_error {n d m s lam E tt : ℝ}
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

private theorem ratio_later_error {n d s lam E j tt rho x : ℝ}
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

private theorem ratio_linear_identity {n d m s lam j u v tt x : ℝ}
    (hn0 : 0 < n) (hd : 0 < d) (hs0 : 0 < s) (hx : 0 < 1 + x)
    (hlam : lam = n / d) (hlamdn : lam * (d / n) = 1)
    (hu : u = d / n + j * tt / (n * v)) (hv : v = (1 + x) / lam) :
    lam * u - 1 - j * (m / (d * s ^ 2)) =
      j / d * lam * ((tt - m * d / (n * s ^ 2)) - tt * x / (1 + x)) := by
  rw [hu, mul_add, hlamdn, add_sub_cancel_left, hv, hlam]
  field_simp [hn0.ne', hd.ne', hs0.ne', hx.ne'] <;> ring

private theorem ratio_correction_bound {tt rho x : ℝ} (hx : 0 ≤ x) (htt : 0 ≤ tt) :
    |(tt - rho) - tt * x / (1 + x)| ≤ |tt - rho| + tt * x := by
  have hx1 : 0 < 1 + x := by linarith only [hx]
  have htx := mul_nonneg htt hx
  have hfrac : tt * x / (1 + x) ≤ tt * x := by
    rw [div_le_iff₀ hx1]
    calc tt * x = (tt * x) * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hx) htx
  calc
    _ ≤ |tt - rho| + |tt * x / (1 + x)| := abs_sub _ _
    _ ≤ _ := by
      rw [abs_of_nonneg (div_nonneg htx hx1.le)]
      exact add_le_add_right hfrac _

private theorem ratio_linear_error {n : ℕ} (hn : 3 ≤ n) (hn3 : (3 : ℝ) ≤ n)
    (hn0 : (0 : ℝ) < n) {d m s lam E : ℝ}
    (hd : 0 < d) (hm : 0 ≤ m) (hdm : d + m = n) (hs : s = (n : ℝ) - 1) (hs0 : 0 < s)
    (hlam : lam = n / d) (hlam1 : 1 ≤ lam) (hlam0 : 0 < lam) (hlamdn : lam * (d / n) = 1)
    (hE : 1 ≤ E) {r t : ℕ → ℝ} (h0 : r 0 = d / n)
    (hrec : ∀ J, 1 ≤ J → J ≤ n - 1 → r J = d / n + J * t (J - 1) / (n * r (J - 1)))
    (ht0 : ∀ K, K ≤ n - 2 → 0 ≤ t K) (ht1 : ∀ K, K ≤ n - 2 → t K ≤ E / s)
    (ht2 : ∀ K, 1 ≤ K → K ≤ n - 2 → |t K - m * d / (n * s ^ 2)| ≤ 3 * lam * E ^ 2 / s ^ 2)
    (hscaled : ∀ J, J ≤ n - 1 → 0 ≤ lam * r J - 1 ∧ lam * r J - 1 ≤ lam ^ 2 * E / n)
    (J : ℕ) (hJn : J ≤ n - 1) :
    |lam * r J - 1 - J * (m / (d * s ^ 2))| ≤ 4 * lam ^ 4 * E ^ 2 / s ^ 2 := by
  rcases Nat.eq_zero_or_pos J with rfl | hJ1
  · rw [h0, hlamdn]
    simp only [Nat.cast_zero, zero_mul, sub_self, abs_zero]
    positivity
  have hJprev : J - 1 ≤ n - 2 := by omega
  let x : ℝ := lam * r (J - 1) - 1
  let tt : ℝ := t (J - 1)
  let rho : ℝ := m * d / (n * s ^ 2)
  have hx : 0 ≤ x := (hscaled (J - 1) (by omega)).1
  have hxle : x ≤ lam ^ 2 * E / n := (hscaled (J - 1) (by omega)).2
  have htt0 : 0 ≤ tt := ht0 _ hJprev
  have htt : tt ≤ E / s := ht1 _ hJprev
  have hrr : r (J - 1) = (1 + x) / lam := by
    dsimp only [x]
    field_simp [hlam0.ne'] <;> ring
  have hident : lam * r J - 1 - J * (m / (d * s ^ 2)) =
      J / d * lam * ((tt - rho) - tt * x / (1 + x)) :=
    ratio_linear_identity hn0 hd hs0 (by linarith only [hx]) hlam hlamdn (hrec J hJ1 hJn) hrr
  have hscale : 0 ≤ (J : ℝ) / d * lam := by positivity
  have habs : |(tt - rho) - tt * x / (1 + x)| ≤ |tt - rho| + tt * x :=
    ratio_correction_bound hx htt0
  rw [hident, abs_mul, abs_of_nonneg hscale]
  refine (mul_le_mul_of_nonneg_left habs hscale).trans ?_
  rcases Nat.eq_or_lt_of_le hJ1 with hJe | hJ2
  · have hJ0 : J - 1 = 0 := by omega
    have hJc : (J : ℝ) = 1 := by exact_mod_cast hJe.symm
    have hxzero : x = 0 := by
      dsimp only [x]
      rw [hJ0, h0, hlamdn, sub_self]
    rw [hxzero, mul_zero, add_zero, hJc]
    exact ratio_initial_error hn3 hd hm hdm hs hs0 hlam hlam1 hE htt0 htt
  · have hsn : s ≤ (n : ℝ) := by linarith only [hs]
    have hρ : |tt - rho| ≤ 3 * lam * E ^ 2 / s ^ 2 := ht2 _ (by omega) hJprev
    exact ratio_later_error hd hs0 hsn hlam hlam1 hE (ratio_index_le hn hs hJn) htt0 hx hxle htt hρ

/-- First-order facts on the level ratios, with `x J = lam * r J - 1`. -/
theorem ratio_first_order {n : ℕ} (hn : 3 ≤ n) {d m lam E : ℝ} (hd : 0 < d) (hm : 0 ≤ m)
    (hdm : d + m = n) (hlam : lam = n / d) (hE : 1 ≤ E) {r t : ℕ → ℝ}
    (h0 : r 0 = d / n)
    (hrec : ∀ J, 1 ≤ J → J ≤ n - 1 → r J = d / n + J * t (J - 1) / (n * r (J - 1)))
    (ht0 : ∀ K, K ≤ n - 2 → 0 ≤ t K)
    (ht1 : ∀ K, K ≤ n - 2 → t K ≤ E / ((n : ℝ) - 1))
    (ht2 : ∀ K, 1 ≤ K → K ≤ n - 2 →
      |t K - m * d / (n * ((n : ℝ) - 1) ^ 2)| ≤ 3 * lam * E ^ 2 / ((n : ℝ) - 1) ^ 2)
    (J : ℕ) (hJn : J ≤ n - 1) :
    0 ≤ lam * r J - 1 ∧ lam * r J - 1 ≤ lam ^ 2 * E / n ∧
      |lam * r J - 1 - J * (m / (d * ((n : ℝ) - 1) ^ 2))|
        ≤ 4 * lam ^ 4 * E ^ 2 / ((n : ℝ) - 1) ^ 2 := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith only [hn3]
  let s : ℝ := (n : ℝ) - 1
  have hs : s = (n : ℝ) - 1 := rfl
  have hs0 : 0 < s := by linarith only [hn3, hs]
  have hlam1 : 1 ≤ lam := by
    rw [hlam, le_div_iff₀ hd, one_mul]
    linarith only [hm, hdm]
  have hlam0 : 0 < lam := by linarith only [hlam1]
  have hlamdn : lam * (d / n) = 1 := by rw [hlam]; field_simp
  have hE0 : 0 < E := by linarith only [hE]
  have hlower := ratio_lower_bound hn hn0 (div_pos hd hn0) h0 hrec ht0
  have hscaled := scaled_ratio_bounds hn hd hn0 hs hs0 hlam hlam0 hlamdn hE0 h0 hrec ht0 ht1 hlower
  exact ⟨(hscaled J hJn).1, (hscaled J hJn).2,
    ratio_linear_error hn hn3 hn0 hd hm hdm hs hs0 hlam hlam1 hlam0 hlamdn hE h0 hrec ht0 ht1
      ht2 hscaled J hJn⟩

end LatinAsymptotics.Switching
