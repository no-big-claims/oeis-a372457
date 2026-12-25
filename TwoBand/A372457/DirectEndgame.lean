import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# OEIS A372457 (`R2.H2`) — Direct Endgame and Kernel-Checked Finite Exclusion

Self-contained reduction of `OMA.R_oeis_a372457_R2.H2`:
```lean
∀ exponent prime : ℕ, 128 < exponent → prime ∈ [31, 37, 43] →
  sInf {root : ℕ | 7 ^ exponent ∣ root ^ 2 + root + 1} ≤
    sInf {root : ℕ | prime ^ exponent ∣ root ^ 2 + root + 1}
```
1. Proves root existence (`roots_exist`) for `p ∈ {7, 31, 37, 43}` via Hensel lifting.
2. Proves the finite-range exclusion `129 ≤ n ≤ 2199`, `r < 7 ^ n`, `¬ p ^ n ∣ r ^ 2 + r + 1`
   for `p ∈ {31, 37, 43}` using 11 Newton doublings (precision `2048`) and 5 geometric bands
   per prime, completely kernel-checked via `decide +kernel`.
3. Reduces `H2` to the asymptotic real spectral height inequality at `x = 2 * r + 1`,
   `x ^ 2 + 3 = 4 * (r ^ 2 + r + 1)` for `n ≥ 2200`, `p ∈ {31, 37, 43}`.
-/

set_option autoImplicit false

namespace TwoBand.A372457

/-! ## 1. Exact Target Statement (`OMA.R_oeis_a372457_R2.H2`) -/

/-- Exact statement of `oeis-a372457.R2.H2`. -/
def H2 : Prop := ∀ exponent prime : ℕ, 128 < exponent → prime ∈ [31, 37, 43] →
  sInf {root : ℕ | 7 ^ exponent ∣ root ^ 2 + root + 1} ≤
    sInf {root : ℕ | prime ^ exponent ∣ root ^ 2 + root + 1}

/-! ## 2. Hensel Root Existence and Uniqueness Modulo `p ^ n` -/

private theorem lifting_step {prime seed correction modulus root : ℕ}
    (pos : 0 < prime) (short : root < modulus)
    (residue : root ≡ seed [MOD prime]) (divides : modulus ∣ root ^ 2 + root + 1)
    (factor : prime ∣ modulus) (inverse : prime ∣ 1 + correction * (2 * seed + 1)) :
    let digit := correction * ((root ^ 2 + root + 1) / modulus) % prime
    let next := root + modulus * digit
    next < modulus * prime ∧ next ≡ seed [MOD prime] ∧
      modulus * prime ∣ next ^ 2 + next + 1 := by
  let quotient := (root ^ 2 + root + 1) / modulus
  let digit := correction * quotient % prime
  have exactQuot : root ^ 2 + root + 1 = modulus * quotient := (Nat.mul_div_cancel' divides).symm
  have dz : prime ∣ modulus * digit := dvd_mul_of_dvd_left factor _
  have dz' : prime ∣ modulus * digit ^ 2 := dvd_mul_of_dvd_left factor _
  have dm : digit ≡ correction * quotient [MOD prime] := Nat.mod_modEq _ _
  have rm : 2 * root + 1 ≡ 2 * seed + 1 [MOD prime] :=
    (Nat.ModEq.rfl.mul residue).add Nat.ModEq.rfl
  have multiple : prime ∣ quotient + correction * quotient * (2 * seed + 1) := by
    rw [show quotient + correction * quotient * (2 * seed + 1) =
      (1 + correction * (2 * seed + 1)) * quotient by ring]
    exact dvd_mul_of_dvd_left inverse quotient
  have core : prime ∣ quotient + digit * (2 * root + 1) := Nat.modEq_zero_iff_dvd.mp
    ((Nat.ModEq.rfl.add (dm.mul rm)).trans (Nat.modEq_zero_iff_dvd.mpr multiple))
  have larger := dvd_add core dz'
  have shortDigit : digit + 1 ≤ prime := Nat.mod_lt _ pos
  change root + modulus * digit < modulus * prime ∧ root + modulus * digit ≡ seed [MOD prime] ∧
    modulus * prime ∣ (root + modulus * digit) ^ 2 + (root + modulus * digit) + 1
  refine ⟨?_, ?_, ?_⟩
  · calc
      root + modulus * digit < modulus + modulus * digit := Nat.add_lt_add_right short _
      _ = modulus * (digit + 1) := by ring
      _ ≤ modulus * prime := Nat.mul_le_mul_left _ shortDigit
  · simpa using residue.add (Nat.modEq_zero_iff_dvd.mpr dz)
  · rw [show (root + modulus * digit) ^ 2 + (root + modulus * digit) + 1 =
        modulus * (quotient + digit * (2 * root + 1) + modulus * digit ^ 2) by
      calc
        _ = (root ^ 2 + root + 1) + modulus * (digit * (2 * root + 1) + modulus * digit ^ 2) := by
          ring
        _ = _ := by rw [exactQuot]; ring]
    exact Nat.mul_dvd_mul_left _ larger

private theorem roots_exist {prime seed correction : ℕ}
    (pos : 0 < prime) (small : seed < prime)
    (initial : prime ∣ seed ^ 2 + seed + 1)
    (inverse : prime ∣ 1 + correction * (2 * seed + 1)) (index : ℕ) :
    ∃ root < prime ^ (index + 1), root ≡ seed [MOD prime] ∧
      prime ^ (index + 1) ∣ root ^ 2 + root + 1 := by
  induction index with
  | zero => exact ⟨seed, by simpa using small, Nat.ModEq.rfl, by simpa using initial⟩
  | succ index ih =>
    obtain ⟨root, short, residue, divides⟩ := ih
    have next := lifting_step pos short residue divides (dvd_pow_self prime (by omega)) inverse
    rw [pow_succ prime (index + 1)]
    exact ⟨_, next⟩

private lemma polynomial_mod (root modulus : ℕ) :
    (root % modulus) ^ 2 + root % modulus + 1 ≡ root ^ 2 + root + 1 [MOD modulus] :=
  (((Nat.mod_modEq root modulus).pow 2).add (Nat.mod_modEq root modulus)).add Nat.ModEq.rfl

private lemma roots_compare_quad {p n r x : ℕ} (hp : p.Prime)
    (hr_lt : r < p ^ n) (hx_lt : x < p ^ n)
    (hr : p ^ n ∣ r ^ 2 + r + 1) (hx : p ^ n ∣ x ^ 2 + x + 1)
    (hsimple : ¬ p ∣ 2 * r + 1) :
    x = r ∨ x = p ^ n - 1 - r := by
  let M := p ^ n
  change x = r ∨ x = M - 1 - r
  rcases le_total x r with hxr | hrx
  · obtain ⟨g, hg⟩ := Nat.exists_eq_add_of_le hxr
    have hprod : M ∣ g * (r + x + 1) := by
      have hsh : x ^ 2 + x + 1 + g * (r + x + 1) = r ^ 2 + r + 1 := by rw [hg]; ring
      exact (Nat.dvd_add_iff_right hx).mpr (hsh ▸ hr)
    by_cases hpg : p ∣ g
    · have hp2 : ¬ p ∣ r + x + 1 := fun h =>
        hsimple ((show g + (r + x + 1) = 2 * r + 1 by omega) ▸ dvd_add hpg h)
      have hcop := (hp.coprime_iff_not_dvd.mpr hp2).pow_left n
      have hMd : M ∣ g := hcop.dvd_of_dvd_mul_right hprod
      rcases Nat.eq_zero_or_pos g with rfl | hgpos
      · left; omega
      · have := Nat.le_of_dvd hgpos hMd; omega
    · have hcop := (hp.coprime_iff_not_dvd.mpr hpg).pow_left n
      have hMd : M ∣ r + x + 1 := hcop.dvd_of_dvd_mul_left hprod
      obtain ⟨c, hc⟩ := hMd
      have hpos : 0 < r + x + 1 := by omega
      have hMpos : 0 < M := pow_pos hp.pos n
      have hc1 : c = 1 := by
        have hc_ge1 : 1 ≤ c := by
          rcases Nat.eq_zero_or_pos c with rfl | hcp
          · simp at hc
          · exact hcp
        have hc_lt2 : c < 2 := by
          by_contra! hc2
          have := Nat.mul_le_mul_left M hc2
          omega
        omega
      subst hc1; simp only [mul_one] at hc
      right; omega
  · obtain ⟨g, hg⟩ := Nat.exists_eq_add_of_le hrx
    have hprod : M ∣ g * (r + x + 1) := by
      have hsh : r ^ 2 + r + 1 + g * (r + x + 1) = x ^ 2 + x + 1 := by rw [hg]; ring
      exact (Nat.dvd_add_iff_right hr).mpr (hsh ▸ hx)
    by_cases hpg : p ∣ g
    · have hp2 : ¬ p ∣ r + x + 1 := fun h =>
        hsimple ((show r + x + 1 - g = 2 * r + 1 by omega) ▸ Nat.dvd_sub h hpg)
      have hcop := (hp.coprime_iff_not_dvd.mpr hp2).pow_left n
      have hMd : M ∣ g := hcop.dvd_of_dvd_mul_right hprod
      rcases Nat.eq_zero_or_pos g with rfl | hgpos
      · left; omega
      · have := Nat.le_of_dvd hgpos hMd; omega
    · have hcop := (hp.coprime_iff_not_dvd.mpr hpg).pow_left n
      have hMd : M ∣ r + x + 1 := hcop.dvd_of_dvd_mul_left hprod
      obtain ⟨c, hc⟩ := hMd
      have hpos : 0 < r + x + 1 := by omega
      have hMpos : 0 < M := pow_pos hp.pos n
      have hc1 : c = 1 := by
        have hc_ge1 : 1 ≤ c := by
          rcases Nat.eq_zero_or_pos c with rfl | hcp
          · simp at hc
          · exact hcp
        have hc_lt2 : c < 2 := by
          by_contra! hc2
          have := Nat.mul_le_mul_left M hc2
          omega
        omega
      subst hc1; simp only [mul_one] at hc
      right; omega

private lemma band_certificate {lo cap precision : ℕ} (p : ℕ) (hp : p.Prime)
    (R : ℕ) (bands : List (ℕ × ℕ))
    (hR : p ^ precision ∣ R ^ 2 + R + 1)
    (hsimple : ¬ p ∣ 2 * R + 1)
    (htable : bands.all (fun b => decide (0 < b.1 ∧ b.1 ≤ precision ∧
      7 ^ b.2 ≤ R % p ^ b.1 ∧ 7 ^ b.2 ≤ p ^ b.1 - 1 - R % p ^ b.1)) = true)
    (hcover : ∀ n : ℕ, lo ≤ n → n ≤ cap → ∃ b ∈ bands, b.1 ≤ n ∧ n ≤ b.2) :
    ∀ n r : ℕ, lo ≤ n → n ≤ cap → r < 7 ^ n → ¬ p ^ n ∣ r ^ 2 + r + 1 := by
  intro n r hn hcap hr hd
  obtain ⟨b, hb, hlo, hhi⟩ := hcover n hn hcap
  have ⟨hb0, hbcap, h1, h2⟩ := of_decide_eq_true (List.all_eq_true.mp htable b hb)
  let x := R % p ^ b.1
  have hpow : 7 ^ n ≤ 7 ^ b.2 := Nat.pow_le_pow_right (by decide : 0 < 7) hhi
  have hrx : r < x := lt_of_lt_of_le (hr.trans_le hpow) h1
  have hxlt : x < p ^ b.1 := Nat.mod_lt _ (pow_pos hp.pos _)
  have hrlt : r < p ^ b.1 := hrx.trans hxlt
  have hx : p ^ b.1 ∣ x ^ 2 + x + 1 :=
    Nat.modEq_zero_iff_dvd.mp ((polynomial_mod R (p ^ b.1)).trans
      (Nat.modEq_zero_iff_dvd.mpr ((pow_dvd_pow p hbcap).trans hR)))
  have hres : x ≡ R [MOD p] := (Nat.mod_modEq R (p ^ b.1)).of_dvd (dvd_pow_self p hb0.ne')
  have hsimp_x : ¬ p ∣ 2 * x + 1 := fun h =>
    hsimple (Nat.modEq_zero_iff_dvd.mp
      (((Nat.ModEq.rfl.mul hres).add Nat.ModEq.rfl).symm.trans (Nat.modEq_zero_iff_dvd.mpr h)))
  have hrroot : p ^ b.1 ∣ r ^ 2 + r + 1 := (pow_dvd_pow p hlo).trans hd
  rcases roots_compare_quad hp hxlt hrlt hx hrroot hsimp_x with hh | hh
  · omega
  · change 7 ^ b.2 ≤ p ^ b.1 - 1 - x at h2
    omega

/-! ## 3. Kernel-Checked Finite Exclusion for `129 ≤ n ≤ 2199` (11 Newton Doublings) -/

private def newtonLift (z : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let m2 := z.1 ^ 2
  let f := z.2.1 ^ 2 + z.2.1 + 1
  let r' := (z.2.1 + m2 - (f * z.2.2) % m2) % m2
  let d := (2 * r' + 1) % m2
  let inv' := (z.2.2 * (2 + m2 - (d * z.2.2) % m2)) % m2
  (m2, r', inv')

set_option exponentiation.threshold 4000 in
private lemma certified_31 : ∀ n r : ℕ, 129 ≤ n → n ≤ 2199 →
    r < 7 ^ n → ¬ 31 ^ n ∣ r ^ 2 + r + 1 := by
  let R := (newtonLift^[11] (31, 5, 17)).2.1
  let bands : List (ℕ × ℕ) :=
    [(129, 227), (228, 401), (402, 708), (709, 1250), (1251, 2199)]
  apply band_certificate (precision := 2048) 31 (by decide) R bands
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro n hn hcap
    simp [bands]
    omega

set_option exponentiation.threshold 4000 in
private lemma certified_37 : ∀ n r : ℕ, 129 ≤ n → n ≤ 2199 →
    r < 7 ^ n → ¬ 37 ^ n ∣ r ^ 2 + r + 1 := by
  let R := (newtonLift^[11] (37, 10, 30)).2.1
  let bands : List (ℕ × ℕ) :=
    [(129, 238), (239, 442), (443, 821), (822, 1523), (1524, 2199)]
  apply band_certificate (precision := 2048) 37 (by decide) R bands
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro n hn hcap
    simp [bands]
    omega

set_option exponentiation.threshold 4000 in
private lemma certified_43 : ∀ n r : ℕ, 129 ≤ n → n ≤ 2199 →
    r < 7 ^ n → ¬ 43 ^ n ∣ r ^ 2 + r + 1 := by
  let R := (newtonLift^[11] (43, 6, 10)).2.1
  let bands : List (ℕ × ℕ) :=
    [(129, 247), (248, 478), (479, 925), (926, 1788), (1789, 2199)]
  apply band_certificate (precision := 2048) 43 (by decide) R bands
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro n hn hcap
    simp [bands]
    omega

/-- Unconditional kernel-checked finite exclusion for all `128 < n < 2200`, `p ∈ [31, 37, 43]`,
and `r < 7 ^ n`: `¬ p ^ n ∣ r ^ 2 + r + 1`. -/
theorem finite_exclusion {n p r : ℕ} (hlo : 128 < n) (hhi : n < 2200)
    (hp : p ∈ [31, 37, 43]) (hr : r < 7 ^ n) :
    ¬ p ^ n ∣ r ^ 2 + r + 1 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact certified_31 n r (by omega) (by omega) hr
  · exact certified_37 n r (by omega) (by omega) hr
  · exact certified_43 n r (by omega) (by omega) hr

/-! ## 4. Reduction of `H2` to Large-`n` Exclusion (`n ≥ 2200`) -/

private lemma root_nonempty_of_mem {n p : ℕ} (hn : 0 < n) (hp : p ∈ [7, 31, 37, 43]) :
    ∃ r < p ^ n, p ^ n ∣ r ^ 2 + r + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · obtain ⟨r, hlt, _, hd⟩ := roots_exist (prime := 7) (seed := 2) (correction := 4)
      (by decide) (by decide) (by decide) (by decide) m
    exact ⟨r, hlt, hd⟩
  · obtain ⟨r, hlt, _, hd⟩ := roots_exist (prime := 31) (seed := 5) (correction := 14)
      (by decide) (by decide) (by decide) (by decide) m
    exact ⟨r, hlt, hd⟩
  · obtain ⟨r, hlt, _, hd⟩ := roots_exist (prime := 37) (seed := 10) (correction := 7)
      (by decide) (by decide) (by decide) (by decide) m
    exact ⟨r, hlt, hd⟩
  · obtain ⟨r, hlt, _, hd⟩ := roots_exist (prime := 43) (seed := 6) (correction := 33)
      (by decide) (by decide) (by decide) (by decide) m
    exact ⟨r, hlt, hd⟩

/-- Reduces `H2` to excluding `p ^ n ∣ r ^ 2 + r + 1` for `2200 ≤ n`, `p ∈ [31, 37, 43]`, `r < 7 ^ n`. -/
theorem H2_of_large_exclusion
    (hlarge : ∀ n p r : ℕ, 2200 ≤ n → p ∈ [31, 37, 43] → r < 7 ^ n →
      ¬ p ^ n ∣ r ^ 2 + r + 1) : H2 := by
  intro n p hn hp
  have h7_ex : ∃ r < 7 ^ n, 7 ^ n ∣ r ^ 2 + r + 1 :=
    root_nonempty_of_mem (by omega) (by decide)
  obtain ⟨r7, hr7_lt, hr7_dvd⟩ := h7_ex
  have h7_le : sInf {root : ℕ | 7 ^ n ∣ root ^ 2 + root + 1} < 7 ^ n :=
    (Nat.sInf_le (s := {root : ℕ | 7 ^ n ∣ root ^ 2 + root + 1}) hr7_dvd).trans_lt hr7_lt
  have hp_mem4 : p ∈ [7, 31, 37, 43] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
    exact Or.inr hp
  obtain ⟨rp, _, hrp_dvd⟩ := root_nonempty_of_mem (n := n) (by omega) hp_mem4
  have hinf_dvd : p ^ n ∣ (sInf {root : ℕ | p ^ n ∣ root ^ 2 + root + 1}) ^ 2 +
      sInf {root : ℕ | p ^ n ∣ root ^ 2 + root + 1} + 1 :=
    Nat.sInf_mem (s := {root : ℕ | p ^ n ∣ root ^ 2 + root + 1}) ⟨rp, hrp_dvd⟩
  by_contra! hlt
  have hlt7 : sInf {root : ℕ | p ^ n ∣ root ^ 2 + root + 1} < 7 ^ n := hlt.trans h7_le
  by_cases hsmall : n < 2200
  · exact finite_exclusion hn hsmall hp hlt7 hinf_dvd
  · exact hlarge n p _ (by omega) hp hlt7 hinf_dvd

/-! ## 5. Elementary Real Logarithm Bounds for the `n ≥ 2200` Contradiction -/

lemma log_seven_gt : (19 / 10 : ℝ) < Real.log 7 := by
  have hexp : Real.exp (19 / 10 : ℝ) < 7 := by
    have he := Real.exp_one_lt_d9
    have hpow : (Real.exp (19 / 10 : ℝ)) ^ 10 < (7 : ℝ) ^ 10 := by
      have h1 : (Real.exp (19 / 10 : ℝ)) ^ 10 = (Real.exp 1) ^ 19 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
      rw [h1]
      calc (Real.exp 1) ^ 19 < (2.7182818286 : ℝ) ^ 19 :=
            pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
        _ < 7 ^ 10 := by norm_num
    by_contra! hle
    have := pow_le_pow_left₀ (by norm_num) hle 10
    linarith
  have := Real.log_lt_log (Real.exp_pos _) hexp
  rwa [Real.log_exp] at this

lemma thirty_log_seven_lt_seventeen_log_31 :
    (30 : ℝ) * Real.log 7 < 17 * Real.log 31 := by
  have hpow : (7 : ℝ) ^ 30 < (31 : ℝ) ^ 17 := by norm_num
  have h := Real.log_lt_log (by positivity) hpow
  simpa [Real.log_pow] using h

lemma thirty_log_seven_lt_seventeen_log_p {p : ℕ} (hp : p ∈ [31, 37, 43]) :
    (30 : ℝ) * Real.log 7 < 17 * Real.log (p : ℝ) := by
  have hge : (31 : ℝ) ≤ (p : ℝ) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num
  have hmono : Real.log (31 : ℝ) ≤ Real.log (p : ℝ) := Real.log_le_log (by norm_num) hge
  linarith [thirty_log_seven_lt_seventeen_log_31]

lemma log_p_lt_four {p : ℕ} (hp : p ∈ [31, 37, 43]) : Real.log (p : ℝ) < 4 := by
  have hle : (p : ℝ) ≤ 43 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num
  have h43 : (43 : ℝ) < Real.exp 4 := by
    have he := Real.exp_one_gt_d9
    calc (43 : ℝ) < (2.7182818283 : ℝ) ^ 4 := by norm_num
      _ < (Real.exp 1) ^ 4 := pow_lt_pow_left₀ he (by norm_num) (by norm_num)
      _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
  have hp_pos : (0 : ℝ) < (p : ℝ) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num
  have := Real.log_lt_log hp_pos (hle.trans_lt h43)
  rwa [Real.log_exp] at this

lemma log_four_lt_two : Real.log (4 : ℝ) < 2 := by
  have h4 : (4 : ℝ) < Real.exp 2 := by
    have he := Real.exp_one_gt_d9
    calc (4 : ℝ) < (2.7182818283 : ℝ) ^ 2 := by norm_num
      _ < (Real.exp 1) ^ 2 := pow_lt_pow_left₀ he (by norm_num) (by norm_num)
      _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
  have := Real.log_lt_log (by norm_num) h4
  rwa [Real.log_exp] at this

/-- Elementary arithmetic contradiction for `n ≥ 2200`, `p ∈ [31, 37, 43]`, `r < 7 ^ n`,
`p ^ n ∣ r ^ 2 + r + 1` from the real spectral height bound
`1880 * (padicValNat p (x^2 + 3) * log p) ≤ 1647 * log (x^2 + 3) + 1000 * ((7/3) * log p + 73)`
at `x = 2 * r + 1`. -/
theorem contradiction_of_real_bound_3 {n p r : ℕ}
    (hn : 2200 ≤ n) (hp : p ∈ [31, 37, 43]) (hr : r < 7 ^ n)
    (hdvd : p ^ n ∣ r ^ 2 + r + 1)
    (hspec : 1880 * ((padicValNat p ((2 * r + 1) ^ 2 + 3) : ℝ) * Real.log (p : ℝ)) ≤
      1647 * Real.log ((((2 * r + 1) ^ 2 + 3 : ℕ) : ℝ)) +
      1000 * ((7 / 3 : ℝ) * Real.log (p : ℝ) + 73)) : False := by
  have hp_prime : p.Prime := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> decide
  have : Fact p.Prime := ⟨hp_prime⟩
  have hM_eq : (2 * r + 1) ^ 2 + 3 = 4 * (r ^ 2 + r + 1) := by ring
  have hM_dvd : p ^ n ∣ (2 * r + 1) ^ 2 + 3 := by
    rw [hM_eq]; exact dvd_mul_of_dvd_right hdvd 4
  have hval_ge : (n : ℝ) ≤ (padicValNat p ((2 * r + 1) ^ 2 + 3) : ℝ) := by
    exact_mod_cast (padicValNat_dvd_iff_le (by positivity)).mp hM_dvd
  have hlogp_pos : 0 < Real.log (p : ℝ) :=
    Real.log_pos (by exact_mod_cast hp_prime.one_lt)
  have hT_ge : (n : ℝ) * Real.log (p : ℝ) ≤
      (padicValNat p ((2 * r + 1) ^ 2 + 3) : ℝ) * Real.log (p : ℝ) :=
    mul_le_mul_of_nonneg_right hval_ge hlogp_pos.le
  -- `M = 4 * (r^2 + r + 1) < 4 * 7^(2n)`
  have hM_lt : (((2 * r + 1) ^ 2 + 3 : ℕ) : ℝ) < 4 * ((7 : ℝ) ^ n) ^ 2 := by
    have hnat : (2 * r + 1) ^ 2 + 3 ≤ 4 * (7 ^ n) ^ 2 := by
      rw [hM_eq]
      have hr1 : r + 1 ≤ 7 ^ n := hr
      have h7n : 1 ≤ 7 ^ n := Nat.one_le_pow _ _ (by decide)
      nlinarith
    have hstrict : (2 * r + 1) ^ 2 + 3 < 4 * (7 ^ n) ^ 2 := by
      rw [hM_eq]
      have hr1 : r + 1 ≤ 7 ^ n := hr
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
  have hlog7 := log_seven_gt
  have hratio := thirty_log_seven_lt_seventeen_log_p hp
  have hlogp4 := log_p_lt_four hp
  have hlog4 := log_four_lt_two
  have hnR : (2200 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  -- Combine: `1880 * n * log p ≤ 1647 * (2 * n * log 7 + log 4) + 1000 * ((7/3) * log p + 73)`
  -- Since `17 * log p > 30 * log 7`, `1880 * log p - 3294 * log 7 > (402 / 17) * log 7 > (402/17)*(19/10) > 44.9`.
  have hmargin : (402 / 17 : ℝ) * Real.log 7 < 1880 * Real.log (p : ℝ) - 3294 * Real.log 7 := by
    linarith
  have hmargin_num : (44 : ℝ) < 1880 * Real.log (p : ℝ) - 3294 * Real.log 7 := by
    linarith
  have hmul : (44 : ℝ) * (n : ℝ) < (1880 * Real.log (p : ℝ) - 3294 * Real.log 7) * (n : ℝ) :=
    mul_lt_mul_of_pos_right hmargin_num (by linarith)
  nlinarith

end TwoBand.A372457
