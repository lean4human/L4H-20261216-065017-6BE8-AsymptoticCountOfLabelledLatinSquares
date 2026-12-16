/-
Adapted for Lean4Human 6BE8 from https://github.com/MrMineev/erdos725/blob/0f1d00c1d0d34ea2a5dfd5a6c66296522272620c/Erdos725Proof/DegSeqStepAux.lean
Upstream proof by Daniel Alex Mineev and Devin (Cognition AI), under Apache-2.0.
This copy adjusts the source for the fixed submission rules.
-/

import Erdos725Proof.DegSeqApprox

/-!
# Real-variable lemmas for the iteration step

`sum_weighted_near`: for $g(x)=(1-x\tau)/(1-xK)$ and weights $w_b\ge0$,
$\sum_bw_bg(x_b)$ is within a factor $1\pm8D|K-\tau|$ of $g(x_a)\sum_bw_b$ when
$|x_b-x_a|\le D$. `abs_kap_sub_le`: $|\kappa(\mathbf t)-t_v/M|\le(\mathrm{hi}-\mathrm{lo}+1)/M$.
-/

open Finset

namespace Erdos725Proof

theorem g_sub_le {K τ x y D : ℝ} (_hxK0 : 0 ≤ x * K) (hxK : x * K ≤ 1 / 2)
    (hyK0 : 0 ≤ y * K) (hyK : y * K ≤ 1 / 2) (_hyτ0 : 0 ≤ y * τ) (hyτ : y * τ ≤ 1 / 2)
    (hD : |x - y| ≤ D) :
    |(1 - x * τ) / (1 - x * K) - (1 - y * τ) / (1 - y * K)|
      ≤ 8 * D * |K - τ| * ((1 - y * τ) / (1 - y * K)) := by
  have h1 : 0 < 1 - x * K := by linarith
  have h2 : 0 < 1 - y * K := by linarith
  have e : (1 - x * τ) / (1 - x * K) - (1 - y * τ) / (1 - y * K)
      = (x - y) * (K - τ) / ((1 - x * K) * (1 - y * K)) := by
    rw [div_sub_div _ _ h1.ne' h2.ne']; congr 1; ring
  have hg : 1 / 2 ≤ (1 - y * τ) / (1 - y * K) := by
    rw [le_div_iff₀ h2]; linarith
  have hD0 : 0 ≤ D := (abs_nonneg _).trans hD
  rw [e, abs_div, abs_mul, abs_of_pos (mul_pos h1 h2), div_le_iff₀ (mul_pos h1 h2)]
  have h3 : 1 / 4 ≤ (1 - x * K) * (1 - y * K) := by nlinarith
  have h4 : |x - y| * |K - τ| ≤ D * |K - τ| := mul_le_mul_of_nonneg_right hD (abs_nonneg _)
  have h5 : 0 ≤ D * |K - τ| := mul_nonneg hD0 (abs_nonneg _)
  calc |x - y| * |K - τ| ≤ D * |K - τ| := h4
    _ = 8 * (D * |K - τ|) * (1 / 2) * (1 / 4) := by ring
    _ ≤ 8 * (D * |K - τ|) * ((1 - y * τ) / (1 - y * K)) * ((1 - x * K) * (1 - y * K)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hg (by positivity)) h3 (by norm_num) ?_
        exact mul_nonneg (by positivity) (le_trans (by norm_num) hg)
    _ = 8 * D * |K - τ| * ((1 - y * τ) / (1 - y * K)) * ((1 - x * K) * (1 - y * K)) := by ring

theorem sum_weighted_near {ι : Type*} [Fintype ι] (w x : ι → ℝ) {K τ D : ℝ} (a : ι)
    (hw : ∀ b, 0 ≤ w b) (hK0 : ∀ b, 0 ≤ x b * K) (hK : ∀ b, x b * K ≤ 1 / 2)
    (hτ0 : ∀ b, 0 ≤ x b * τ) (hτ : ∀ b, x b * τ ≤ 1 / 2) (hD : ∀ b, |x b - x a| ≤ D) :
    |∑ b, w b * ((1 - x b * τ) / (1 - x b * K)) - (∑ b, w b) * ((1 - x a * τ) / (1 - x a * K))|
      ≤ 8 * D * |K - τ| * ((∑ b, w b) * ((1 - x a * τ) / (1 - x a * K))) := by
  rw [sum_mul, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun b _ ↦ ?_
  rw [← mul_sub, abs_mul, abs_of_nonneg (hw b)]
  have := g_sub_le (hK0 b) (hK b) (hK0 a) (hK a) (hτ0 a) (hτ a) (hD b)
  calc w b * |(1 - x b * τ) / (1 - x b * K) - (1 - x a * τ) / (1 - x a * K)|
      ≤ w b * (8 * D * |K - τ| * ((1 - x a * τ) / (1 - x a * K))) :=
        mul_le_mul_of_nonneg_left this (hw b)
    _ = 8 * D * |K - τ| * (w b * ((1 - x a * τ) / (1 - x a * K))) := by ring

variable {n : ℕ}

theorem abs_kap_sub_le {lo hi : ℕ} {t : Fin n → ℕ} (ht : InBox lo hi t) (v : Fin n)
    (hm : 0 < ∑ w, (t w : ℝ)) :
    |kap t - (t v : ℝ) / ∑ w, (t w : ℝ)| ≤ ((hi : ℝ) - lo + 1) / ∑ w, (t w : ℝ) := by
  have e : kap t - (t v : ℝ) / ∑ w, (t w : ℝ)
      = (∑ w, (t w : ℝ) * ((t w : ℝ) - 1 - t v)) / (∑ w, (t w : ℝ)) ^ 2 := by
    unfold kap
    have : ∑ w, (t w : ℝ) * ((t w : ℝ) - 1 - t v)
        = ∑ w, (t w : ℝ) * ((t w : ℝ) - 1) - (t v : ℝ) * ∑ w, (t w : ℝ) := by
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun w _ ↦ by ring
    rw [this]; field_simp
  rw [e, abs_div, abs_of_pos (pow_pos hm 2), div_le_div_iff₀ (pow_pos hm 2) hm]
  have hb : |∑ w, (t w : ℝ) * ((t w : ℝ) - 1 - t v)| ≤ ((hi : ℝ) - lo + 1) * ∑ w, (t w : ℝ) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun w _ ↦ ?_
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have h1 : (lo : ℝ) ≤ t w := by exact_mod_cast (ht w).1
    have h2 : (t w : ℝ) ≤ hi := by exact_mod_cast (ht w).2
    have h3 : (lo : ℝ) ≤ t v := by exact_mod_cast (ht v).1
    have h4 : (t v : ℝ) ≤ hi := by exact_mod_cast (ht v).2
    rw [abs_le]; constructor <;> linarith
  calc |∑ w, (t w : ℝ) * ((t w : ℝ) - 1 - t v)| * ∑ w, (t w : ℝ)
      ≤ ((hi : ℝ) - lo + 1) * (∑ w, (t w : ℝ)) * ∑ w, (t w : ℝ) :=
        mul_le_mul_of_nonneg_right hb hm.le
    _ = ((hi : ℝ) - lo + 1) * (∑ w, (t w : ℝ)) ^ 2 := by ring

end Erdos725Proof
