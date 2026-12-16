/-
Adapted for Lean4Human 6BE8 from https://github.com/MrMineev/erdos725/blob/0f1d00c1d0d34ea2a5dfd5a6c66296522272620c/Erdos725Proof/AssemblyUniform.lean
Upstream proof by Daniel Alex Mineev and Devin (Cognition AI), under Apache-2.0.
This copy adjusts the source for the fixed submission rules.
-/

import Erdos725Proof.AssemblyAlgebra

/-!
# From the paper forms of the inputs to the uniform forms

* `flatnessUniform_of_flatness`: Corollary `cor:flat`, last sentence
  (`δ_d → 0` uniformly for `1 ≤ d ≤ ⌈n^{0.55}⌉`; here `δ_d ≤ exp((40 C + 2) n^{-1/4}) - 1`).
* `theoremCUniform_of_theoremC`: the error of Theorem `thm:C` is at most
  `|C| (n^{-0.1} + ln n / n)` for `k ≤ n - n^{0.55}`.
* `regCountUniform_of_inputs`: Lemma `lem:Nj`, for `1 ≤ d ≤ ⌈n^{0.55}⌉`, from the two
  Liebenau–Wormald inputs. The passage from statements about sequences to a uniform statement
  (`exists_uniform_of_forall_seq`) applies the inputs to a sequence of maximisers.
-/

open Finset Filter Topology Asymptotics

namespace Erdos725Proof

open Erdos725Target

/- ### Elementary limits and powers of `n` -/

theorem tendsto_natCast_rpow_neg {y : ℝ} (hy : 0 < y) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-y)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop hy).comp tendsto_natCast_atTop_atTop

theorem tendsto_log_div_natCast : Tendsto (fun n : ℕ ↦ Real.log n / (n : ℝ)) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
    tendsto_natCast_atTop_atTop
  refine h.congr fun n ↦ ?_
  simp

theorem rpow_twentieth_pow (n m : ℕ) :
    ((n : ℝ) ^ (1 / 20 : ℝ)) ^ m = (n : ℝ) ^ ((m : ℝ) / 20) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
  congr 1
  ring

theorem tendsto_rpow_twentieth : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 20 : ℝ)) atTop atTop :=
  (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop

theorem ceil_rpow_le {n : ℕ} (hn : 1 ≤ n) : ⌈(n : ℝ) ^ (11 / 20 : ℝ)⌉₊ ≤ n := by
  refine Nat.ceil_le.mpr ?_
  have h := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ n by exact_mod_cast hn)
    (show (11 / 20 : ℝ) ≤ 1 by norm_num)
  rwa [Real.rpow_one] at h

theorem one_le_ceil_rpow {n : ℕ} (hn : 1 ≤ n) : 1 ≤ ⌈(n : ℝ) ^ (11 / 20 : ℝ)⌉₊ :=
  Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by exact_mod_cast hn) _)

/-- Eventually `2 ⌈n^{0.55}⌉ ≤ n`. -/
theorem eventually_two_mul_ceil_le :
    ∀ᶠ n : ℕ in atTop, 2 * ⌈(n : ℝ) ^ (11 / 20 : ℝ)⌉₊ ≤ n := by
  filter_upwards [(tendsto_natCast_rpow_neg (y := 9 / 20) (by norm_num)).eventually_le_const
    (show (0 : ℝ) < 1 / 4 by norm_num), eventually_ge_atTop 4] with n h hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have e : (n : ℝ) ^ (11 / 20 : ℝ) = (n : ℝ) ^ (-(9 / 20 : ℝ)) * n := by
    calc (n : ℝ) ^ (11 / 20 : ℝ) = (n : ℝ) ^ (-(9 / 20 : ℝ)) * (n : ℝ) ^ (1 : ℝ) := by
          rw [← Real.rpow_add hn0]; norm_num
      _ = _ := by rw [Real.rpow_one]
  have h1 : (n : ℝ) ^ (11 / 20 : ℝ) ≤ n / 4 := by
    rw [e]
    have := mul_le_mul_of_nonneg_right h hn0.le
    linarith
  have h2 := Nat.ceil_lt_add_one (Real.rpow_nonneg hn0.le (11 / 20 : ℝ))
  have h3 : ((2 * ⌈(n : ℝ) ^ (11 / 20 : ℝ)⌉₊ : ℕ) : ℝ) ≤ n := by
    push_cast
    linarith
  exact_mod_cast h3

/- ### Theorem C -/

/-- The uniform form of Theorem `thm:C` from the paper form. -/
theorem theoremCUniform_of_theoremC (h : TheoremC) : TheoremCUniform := by
  obtain ⟨C, n₀, h⟩ := h
  refine ⟨fun n ↦ |C| * (n : ℝ) ^ (-(1 / 10 : ℝ)) + |C| * (Real.log n / n), ?_, ?_⟩
  · have h1 := (tendsto_natCast_rpow_neg (y := 1 / 10) (by norm_num)).const_mul |C|
    have h2 := tendsto_log_div_natCast.const_mul |C|
    simpa using h1.add h2
  · filter_upwards [eventually_ge_atTop n₀, eventually_ge_atTop 1] with n hn hn1 k hk hk2
    refine (h n hn k hk hk2).trans ?_
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hp : 0 < (n : ℝ) ^ (11 / 20 : ℝ) := Real.rpow_pos_of_pos hn0 _
    have hnk : 0 < (n : ℝ) - k := by linarith
    have hlog : 0 ≤ Real.log n / n := div_nonneg (Real.log_natCast_nonneg n) hn0.le
    have hmain : (n : ℝ) / ((n : ℝ) - k) ^ 2 ≤ (n : ℝ) ^ (-(1 / 10 : ℝ)) := by
      have hsq : ((n : ℝ) ^ (11 / 20 : ℝ)) ^ 2 ≤ ((n : ℝ) - k) ^ 2 :=
        pow_le_pow_left₀ hp.le (by linarith) 2
      have e : (n : ℝ) ^ (-(1 / 10 : ℝ)) * ((n : ℝ) ^ (11 / 20 : ℝ)) ^ 2 = n := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le, ← Real.rpow_add hn0]
        norm_num
      rw [div_le_iff₀ (pow_pos hnk 2)]
      calc (n : ℝ) = _ := e.symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg hn0.le _)
    have a1 : C * (n / ((n : ℝ) - k) ^ 2) ≤ |C| * (n : ℝ) ^ (-(1 / 10 : ℝ)) :=
      (mul_le_mul_of_nonneg_right (le_abs_self C) (div_nonneg hn0.le (pow_pos hnk 2).le)).trans
        (mul_le_mul_of_nonneg_left hmain (abs_nonneg C))
    have a2 : C * (Real.log n / n) ≤ |C| * (Real.log n / n) :=
      mul_le_mul_of_nonneg_right (le_abs_self C) hlog
    linarith

/- ### Flatness -/

/-- The uniform form of flatness from Corollary `cor:flat`: for `1 ≤ d ≤ ⌈n^{0.55}⌉` and large `n`
the hypothesis `d + 25 ln n ≤ n^{3/5}/4` holds and
`(1 + ϱ_d)^{nd} ≤ exp((40 C + 2) n^{-1/4})`. -/
theorem flatnessUniform_of_flatness (h : Flatness) : FlatnessUniform := by
  obtain ⟨C, n₀, hC, h⟩ := h
  refine ⟨fun n ↦ Real.exp ((40 * C + 2) * (n : ℝ) ^ (-(1 / 4 : ℝ))) - 1, ?_, ?_⟩
  · have h1 := (tendsto_natCast_rpow_neg (y := 1 / 4) (by norm_num)).const_mul (40 * C + 2)
    rw [mul_zero] at h1
    have h2 := (Real.continuous_exp.tendsto 0).comp h1
    rw [Real.exp_zero] at h2
    simpa using h2.sub_const 1
  · filter_upwards [eventually_ge_atTop n₀, eventually_ge_atTop 1,
      tendsto_rpow_twentieth.eventually_ge_atTop 8] with n hn hn1 hx d hd1 hd B hB B' hB'
    obtain ⟨x, hxdef⟩ : ∃ x : ℝ, x = (n : ℝ) ^ (1 / 20 : ℝ) := ⟨_, rfl⟩
    rw [← hxdef] at hx
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hx0 : 0 < x := by linarith
    have hx0' : x ≠ 0 := hx0.ne'
    have e20 : (n : ℝ) = x ^ 20 := by
      rw [hxdef, rpow_twentieth_pow]; norm_num
    have e11 : (n : ℝ) ^ (11 / 20 : ℝ) = x ^ 11 := by
      rw [hxdef, rpow_twentieth_pow]; norm_num
    have e12 : (n : ℝ) ^ (3 / 5 : ℝ) = x ^ 12 := by
      rw [hxdef, rpow_twentieth_pow]; norm_num
    have e5 : (n : ℝ) ^ (-(1 / 4 : ℝ)) = 1 / x ^ 5 := by
      rw [hxdef, rpow_twentieth_pow, Real.rpow_neg hn0.le, one_div]; norm_num
    have hlog : Real.log n ≤ 20 * x := by
      have h1 := Real.log_le_rpow_div hn0.le (show (0 : ℝ) < 1 / 20 by norm_num)
      rw [← hxdef] at h1
      linarith
    have hlog0 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    have hdle : (d : ℝ) ≤ x ^ 11 + 1 := by
      have h1 : (d : ℝ) ≤ ⌈(n : ℝ) ^ (11 / 20 : ℝ)⌉₊ := by exact_mod_cast hd
      have h2 := Nat.ceil_lt_add_one (Real.rpow_nonneg hn0.le (11 / 20 : ℝ))
      rw [e11] at h1 h2
      linarith
    have hx11 : 501 * x ≤ x ^ 11 := by
      have h1 : (8 : ℝ) ^ 10 ≤ x ^ 10 := pow_le_pow_left₀ (by norm_num) hx 10
      have h2 := mul_le_mul_of_nonneg_right h1 hx0.le
      have h3 : x ^ 10 * x = x ^ 11 := by ring
      norm_num at h2
      linarith
    obtain ⟨d₁, hd₁⟩ : ∃ d₁ : ℝ, d₁ = (d : ℝ) + 25 * Real.log n := ⟨_, rfl⟩
    have hd₁0 : 0 ≤ d₁ := by
      rw [hd₁]; positivity
    have hd₁le : d₁ ≤ 2 * x ^ 11 := by
      rw [hd₁]; linarith
    have hcond : (d : ℝ) + 25 * Real.log n ≤ (n : ℝ) ^ (3 / 5 : ℝ) / 4 := by
      rw [e12, ← hd₁]
      have h1 : 8 * x ^ 11 ≤ x * x ^ 11 := mul_le_mul_of_nonneg_right hx (by positivity)
      have h2 : x ^ 12 = x * x ^ 11 := by ring
      linarith
    refine (h n hn d hd1 hcond B hB B' hB').trans
      (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    rw [add_sub_cancel]
    have hρ0 : 0 ≤ switchErr C n d := by
      unfold switchErr
      exact add_nonneg (mul_nonneg hC (by positivity)) (by positivity)
    have hρ : switchErr C n d ≤ (20 * C + 1) / x ^ 36 := by
      have a4 : d₁ ^ 4 ≤ 16 * x ^ 44 := by
        calc d₁ ^ 4 ≤ (2 * x ^ 11) ^ 4 := pow_le_pow_left₀ hd₁0 hd₁le 4
          _ = 16 * x ^ 44 := by ring
      have a2 : d₁ ^ 2 ≤ 4 * x ^ 22 := by
        calc d₁ ^ 2 ≤ (2 * x ^ 11) ^ 2 := pow_le_pow_left₀ hd₁0 hd₁le 2
          _ = 4 * x ^ 22 := by ring
      have hx1 : (1 : ℝ) ≤ x := by linarith
      have b4 : d₁ ^ 4 / (n : ℝ) ^ 4 ≤ 16 / x ^ 36 := by
        rw [e20, div_le_div_iff₀ (by positivity) (by positivity)]
        calc d₁ ^ 4 * x ^ 36 ≤ 16 * x ^ 44 * x ^ 36 :=
              mul_le_mul_of_nonneg_right a4 (by positivity)
          _ = 16 * (x ^ 20) ^ 4 := by ring
      have b2 : d₁ ^ 2 / (n : ℝ) ^ 3 ≤ 4 / x ^ 36 := by
        rw [e20, div_le_div_iff₀ (by positivity) (by positivity)]
        have h58 : x ^ 58 ≤ x ^ 60 := pow_le_pow_right₀ hx1 (by norm_num)
        calc d₁ ^ 2 * x ^ 36 ≤ 4 * x ^ 22 * x ^ 36 :=
              mul_le_mul_of_nonneg_right a2 (by positivity)
          _ = 4 * x ^ 58 := by ring
          _ ≤ 4 * x ^ 60 := by linarith
          _ = 4 * (x ^ 20) ^ 3 := by ring
      have b3 : 1 / (n : ℝ) ^ 3 ≤ 1 / x ^ 36 := by
        rw [e20]
        refine one_div_le_one_div_of_le (by positivity) ?_
        calc x ^ 36 ≤ x ^ 60 := pow_le_pow_right₀ hx1 (by norm_num)
          _ = (x ^ 20) ^ 3 := by ring
      unfold switchErr
      rw [← hd₁]
      calc C * (d₁ ^ 4 / (n : ℝ) ^ 4 + d₁ ^ 2 / (n : ℝ) ^ 3) + 1 / (n : ℝ) ^ 3
          ≤ C * (16 / x ^ 36 + 4 / x ^ 36) + 1 / x ^ 36 := by gcongr
        _ = (20 * C + 1) / x ^ 36 := by ring
    have hnd : ((n * d : ℕ) : ℝ) ≤ 2 * x ^ 31 := by
      push_cast
      rw [e20]
      calc x ^ 20 * (d : ℝ) ≤ x ^ 20 * (2 * x ^ 11) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 2 * x ^ 31 := by ring
    calc (1 + switchErr C n d) ^ (n * d)
        ≤ Real.exp (switchErr C n d) ^ (n * d) :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (switchErr C n d)]) _
      _ = Real.exp (((n * d : ℕ) : ℝ) * switchErr C n d) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp ((40 * C + 2) * (n : ℝ) ^ (-(1 / 4 : ℝ))) := Real.exp_le_exp.mpr ?_
    rw [e5]
    calc ((n * d : ℕ) : ℝ) * switchErr C n d
        ≤ 2 * x ^ 31 * ((20 * C + 1) / x ^ 36) := mul_le_mul hnd hρ hρ0 (by positivity)
      _ = (40 * C + 2) * (1 / x ^ 5) := by field_simp; ring

/- ### The number of regular graphs -/

/-- **From sequences to uniformity.** If for every sequence `d(n)` in the finite ranges `S n` the
quantity `g n (d n)` is eventually at most some `ε n → 0` (depending on the sequence), then there
is one `ε n → 0` with `g n d ≤ ε n` for all `d ∈ S n` and all large `n`. -/
theorem exists_uniform_of_forall_seq (S : ℕ → Finset ℕ) (g : ℕ → ℕ → ℝ)
    (hS : ∀ᶠ n in atTop, (S n).Nonempty)
    (h : ∀ d : ℕ → ℕ, (∀ᶠ n in atTop, d n ∈ S n) →
      ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ n in atTop, g n (d n) ≤ ε n) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ d ∈ S n, g n d ≤ ε n := by
  have hmax : ∀ n, ∃ d, (S n).Nonempty → d ∈ S n ∧ ∀ d' ∈ S n, g n d' ≤ g n d := by
    intro n
    by_cases hn : (S n).Nonempty
    · obtain ⟨d, hd, hd'⟩ := (S n).exists_max_image (g n) hn
      exact ⟨d, fun _ ↦ ⟨hd, hd'⟩⟩
    · exact ⟨0, fun h ↦ absurd h hn⟩
  choose d hd using hmax
  obtain ⟨ε, hε, hb⟩ := h d (hS.mono fun n hn ↦ (hd n hn).1)
  refine ⟨ε, hε, ?_⟩
  filter_upwards [hS, hb] with n hn hb d' hd'
  exact ((hd n hn).2 d' hd').trans hb

/-- Lemma `lem:Nj` along one sequence `d(n)` with `1 ≤ d(n) ≤ ⌈n^{0.55}⌉`: Input `in:lwsparse`
with `ε = 0.1` where `d(n) ≤ n^{0.2}` and Input `in:lw` with `φ = 0.55` elsewhere. -/
theorem regCount_seq (hM : RegCountMid) (hS : RegCountSparse) (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, d n ∈ Finset.Icc 1 ⌈(n : ℝ) ^ (11 / 20 : ℝ)⌉₊) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ n : ℕ in atTop,
      |((regGraphs n (d n)).card : ℝ) - regForm n (d n)| ≤ ε n * regForm n (d n) := by
  classical
  let j₁ : ℕ → ℕ := fun n ↦ if 1 ≤ d n ∧ (d n : ℝ) ≤ (n : ℝ) ^ (1 / 5 : ℝ) then d n else 1
  have hj₁ : ∀ n, 1 ≤ j₁ n := by
    intro n
    simp only [j₁]
    split_ifs with h
    · exact h.1
    · exact le_rfl
  have hj₁' : ∀ n : ℕ, 1 ≤ n → (j₁ n : ℝ) ≤ (n : ℝ) ^ (1 / 5 : ℝ) := by
    intro n hn
    simp only [j₁]
    split_ifs with h
    · exact h.2
    · simpa using Real.one_le_rpow (show (1 : ℝ) ≤ n by exact_mod_cast hn)
        (show (0 : ℝ) ≤ 1 / 5 by norm_num)
  -- the sparse input along `j₁`
  have ht1 : Tendsto (fun n : ℕ ↦ (j₁ n : ℝ) ^ 4 / (n : ℝ) ^ (1 - 1 / 10 : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n ↦ by positivity) ?_
      (tendsto_natCast_rpow_neg (y := 1 / 10) (by norm_num))
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_le_iff₀ (Real.rpow_pos_of_pos hn0 _)]
    calc (j₁ n : ℝ) ^ 4 ≤ ((n : ℝ) ^ (1 / 5 : ℝ)) ^ 4 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (hj₁' n hn) 4
      _ = (n : ℝ) ^ (-(1 / 10 : ℝ)) * (n : ℝ) ^ (1 - 1 / 10 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le, ← Real.rpow_add hn0]; norm_num
  obtain ⟨C₁, h₁⟩ := hS (1 / 10) (by norm_num) (by norm_num) j₁ hj₁ ht1
  -- the middle range
  obtain ⟨η₀, hη₀, h₂⟩ := hM
  let η : ℕ → ℝ := fun n ↦ |η₀ n|
  have hη : Tendsto η atTop (𝓝 0) := by simpa [η] using hη₀.abs
  refine ⟨fun n ↦ |C₁| * ((n : ℝ) ^ (-(1 / 10 : ℝ)) + (n : ℝ) ^ (-(2 / 5 : ℝ))) + 2 * η n, ?_, ?_⟩
  · simpa using (((tendsto_natCast_rpow_neg (y := 1 / 10) (by norm_num)).add
      (tendsto_natCast_rpow_neg (y := 2 / 5) (by norm_num))).const_mul |C₁|).add (hη.const_mul 2)
  · filter_upwards [hd, h₁, h₂, eventually_ge_atTop 1] with n hdn h₁ h₂ hn
    rw [Finset.mem_Icc] at hdn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hFpos := regForm_pos (hdn.2.trans (ceil_rpow_le hn))
    have hη0 : 0 ≤ η n := abs_nonneg _
    have hC₁ : 0 ≤ |C₁| * ((n : ℝ) ^ (-(1 / 10 : ℝ)) + (n : ℝ) ^ (-(2 / 5 : ℝ))) := by positivity
    by_cases hc : (d n : ℝ) ≤ (n : ℝ) ^ (1 / 5 : ℝ)
    · have e : j₁ n = d n := by
        simp only [j₁]; rw [ite_eq_left ⟨hdn.1, hc⟩]
      rw [e] at h₁
      refine h₁.trans (mul_le_mul_of_nonneg_right ?_ hFpos.le)
      have t1 : (d n : ℝ) ^ 4 * (n : ℝ) ^ (1 / 10 - 1 : ℝ) ≤ (n : ℝ) ^ (-(1 / 10 : ℝ)) := by
        calc (d n : ℝ) ^ 4 * (n : ℝ) ^ (1 / 10 - 1 : ℝ)
            ≤ ((n : ℝ) ^ (1 / 5 : ℝ)) ^ 4 * (n : ℝ) ^ (1 / 10 - 1 : ℝ) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hc 4)
                (Real.rpow_nonneg hn0.le _)
          _ = _ := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le, ← Real.rpow_add hn0]; norm_num
      have t2 : (n : ℝ) ^ (1 / 10 - 1 / 2 : ℝ) = (n : ℝ) ^ (-(2 / 5 : ℝ)) := by norm_num
      calc C₁ * ((d n : ℝ) ^ 4 * (n : ℝ) ^ (1 / 10 - 1 : ℝ) + (n : ℝ) ^ (1 / 10 - 1 / 2 : ℝ))
          ≤ |C₁| * ((d n : ℝ) ^ 4 * (n : ℝ) ^ (1 / 10 - 1 : ℝ) + (n : ℝ) ^ (1 / 10 - 1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
        _ ≤ |C₁| * ((n : ℝ) ^ (-(1 / 10 : ℝ)) + (n : ℝ) ^ (-(2 / 5 : ℝ))) := by
            rw [t2]; gcongr
        _ ≤ _ := by linarith
    · push Not at hc
      refine (h₂ (d n) hc.le hdn.2).trans (mul_le_mul_of_nonneg_right ?_ hFpos.le)
      have h3 : η₀ n ≤ η n := le_abs_self _
      linarith

/-- **Lemma `lem:Nj`**, for `1 ≤ d ≤ ⌈n^{0.55}⌉`: the uniform asymptotics of the number of regular
graphs from the two Liebenau–Wormald inputs. -/
theorem regCountUniform_of_inputs (hM : RegCountMid) (hS : RegCountSparse) :
    RegCountUniform := by
  obtain ⟨ε, hε, h⟩ := exists_uniform_of_forall_seq
    (fun n ↦ Finset.Icc 1 ⌈(n : ℝ) ^ (11 / 20 : ℝ)⌉₊)
    (fun n d ↦ |((regGraphs n d).card : ℝ) - regForm n d| / regForm n d)
    (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, one_le_ceil_rpow hn⟩⟩)
    (by
      intro d hd
      obtain ⟨ε, hε, h⟩ := regCount_seq hM hS d hd
      refine ⟨ε, hε, ?_⟩
      filter_upwards [h, hd, eventually_ge_atTop 1] with n h hdn hn
      exact (div_le_iff₀ (regForm_pos ((Finset.mem_Icc.mp hdn).2.trans (ceil_rpow_le hn)))).mpr h)
  refine ⟨ε, hε, ?_⟩
  filter_upwards [h, eventually_ge_atTop 1] with n h hn d hd1 hd2
  exact (div_le_iff₀ (regForm_pos (hd2.trans (ceil_rpow_le hn)))).mp
    (h d (Finset.mem_Icc.mpr ⟨hd1, hd2⟩))

end Erdos725Proof
