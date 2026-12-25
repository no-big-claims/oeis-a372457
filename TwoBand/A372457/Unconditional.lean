import TwoBand.A372457.DirectEndgame
import TwoBand.Quadratic.SpectralBound

/-!
# OEIS A372457 · Unconditional Proof of `oeis-a372457.R2.H2`

Combines:
1. `TwoBand.A372457.H2_of_large_exclusion` (kernel-verified Newton-doubling finite exclusion
   for `128 < n < 2200` and reduction to `n ≥ 2200`),
2. `TwoBand.Quadratic.quadratic_spectral_height_bound_three` (unconditional effective two-band
   spectral height bound for `M = x² + 3` from `TwoBand.Core.two_band_spectral_height_ineq_lim`), and
3. `TwoBand.A372457.contradiction_of_real_bound_3` (elementary arithmetic contradiction for
   `n ≥ 2200`, `p ∈ [31, 37, 43]`, `r < 7 ^ n`, `p ^ n ∣ r² + r + 1`)

to give a complete, unconditional, zero-`sorry` proof of `oeis-a372457.R2.H2`.
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.A372457

open scoped Classical Real

/-- Large-exponent exclusion (`n ≥ 2200`, `p ∈ [31, 37, 43]`): no `r < 7 ^ n` satisfies
`p ^ n ∣ r² + r + 1`. -/
theorem large_exclusion :
    ∀ n p r : ℕ, 2200 ≤ n → p ∈ [31, 37, 43] → r < 7 ^ n → ¬ p ^ n ∣ r ^ 2 + r + 1 := by
  intro n p r hn hp hr hdvd
  have hp_prime : p.Prime := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> decide
  have hp_ne2 : p ≠ 2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> decide
  have hp_ne3 : p ≠ 3 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> decide
  have : Fact p.Prime := ⟨hp_prime⟩
  have hr1 : 1 ≤ r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    subst hr0
    have hle : p ^ n ≤ 1 := Nat.le_of_dvd (by decide) (by simpa using hdvd)
    have hgt : 1 < p ^ n := one_lt_pow₀ hp_prime.one_lt (by omega)
    omega
  have hx : 2 ≤ 2 * r + 1 := by omega
  have hM_eq : (2 * r + 1) ^ 2 + 3 = 4 * (r ^ 2 + r + 1) := by ring
  have hM_dvd : p ^ n ∣ (2 * r + 1) ^ 2 + 3 := by
    rw [hM_eq]; exact dvd_mul_of_dvd_right hdvd 4
  have hp_dvd : p ∣ (2 * r + 1) ^ 2 + 3 := (dvd_pow_self p (by omega)).trans hM_dvd
  have hval_ge : (n : ℝ) ≤ (padicValNat p ((2 * r + 1) ^ 2 + 3) : ℝ) := by
    exact_mod_cast (padicValNat_dvd_iff_le (by positivity)).mp hM_dvd
  have hlogp_pos : 0 < Real.log (p : ℝ) :=
    Real.log_pos (by exact_mod_cast hp_prime.one_lt)
  have hT_ge : (n : ℝ) * Real.log (p : ℝ) ≤
      (padicValNat p ((2 * r + 1) ^ 2 + 3) : ℝ) * Real.log (p : ℝ) :=
    mul_le_mul_of_nonneg_right hval_ge hlogp_pos.le
  have hM_lt : (((2 * r + 1) ^ 2 + 3 : ℕ) : ℝ) < 4 * ((7 : ℝ) ^ n) ^ 2 := by
    have hstrict : (2 * r + 1) ^ 2 + 3 < 4 * (7 ^ n) ^ 2 := by
      rw [hM_eq]
      have hr_le : r + 1 ≤ 7 ^ n := hr
      have h7n : 2 ≤ 7 ^ n := by
        calc 2 ≤ 7 ^ 1 := by norm_num
          _ ≤ 7 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
      nlinarith
    exact_mod_cast hstrict
  have hH_lt : Real.log ((((2 * r + 1) ^ 2 + 3 : ℕ) : ℝ)) <
      2 * (n : ℝ) * Real.log 7 + Real.log 4 := by
    have h1 := Real.log_lt_log (by positivity) hM_lt
    have hlog_eq : Real.log (4 * ((7 : ℝ) ^ n) ^ 2) = 2 * (n : ℝ) * Real.log 7 + Real.log 4 := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow]
      push_cast; ring
    linarith
  have hstab :
      4 * Real.log ((((2 * r + 1) ^ 2 + 3 : ℕ) : ℝ)) + 4 * Real.log (3 : ℝ) + 240 ≤
      7 * ((padicValNat p ((2 * r + 1) ^ 2 + 3) : ℝ) * Real.log (p : ℝ)) := by
    have hlog7 := log_seven_gt
    have hratio := thirty_log_seven_lt_seventeen_log_p hp
    have hlog4 := log_four_lt_two
    have hlog3 := TwoBand.Quadratic.log_three_lt
    have hnR : (2200 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hmargin : (8 : ℝ) < 7 * Real.log (p : ℝ) - 8 * Real.log 7 := by linarith
    have hmul : (8 : ℝ) * (n : ℝ) < (7 * Real.log (p : ℝ) - 8 * Real.log 7) * (n : ℝ) :=
      mul_lt_mul_of_pos_right hmargin (by linarith)
    nlinarith
  have hspec := TwoBand.Quadratic.quadratic_spectral_height_bound_three
    hx hp_prime hp_ne2 hp_ne3 hp_dvd hstab
  exact contradiction_of_real_bound_3 hn hp hr hdvd hspec

/-- **Unconditional Theorem (`oeis-a372457.R2.H2`, verbatim):**
for every `exponent > 128` and every `prime ∈ [31, 37, 43]`, the least natural root of
`x² + x + 1 ≡ 0 (mod 7^exponent)` is at most the least natural root of
`x² + x + 1 ≡ 0 (mod prime^exponent)`. -/
theorem oeis_a372457_R2_H2 :
    ∀ exponent prime : ℕ, 128 < exponent → prime ∈ [31, 37, 43] →
      sInf {root : ℕ | 7 ^ exponent ∣ root ^ 2 + root + 1} ≤
        sInf {root : ℕ | prime ^ exponent ∣ root ^ 2 + root + 1} :=
  H2_of_large_exclusion large_exclusion

end TwoBand.A372457
