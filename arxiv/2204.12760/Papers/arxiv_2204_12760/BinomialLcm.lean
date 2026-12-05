module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bakir Farhi, "The integrality of the
   Genocchi numbers obtained through a new identity and other results", arXiv:2204.12760,
   https://arxiv.org/abs/2204.12760. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import TauCeti.NumberTheory.LcmUpto
public import TauCeti.NumberTheory.Padics.PadicValRat

import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Binomial-LCM Identity, Dyadic Valuation Bounds, and Odd-Prime Counterexample

This module formalizes Bakir Farhi's binomial-LCM identity, the integrality of the LCM-scaled
sum of reciprocal binomial coefficients, the `2`-adic valuation of `2 ^ n / Nat.lcmUpto n`,
the comparison between the two lower bounds in Theorem 2.5 (`s_2(n) ≤ n - ⌊log_2 n⌋`, strict for
`n ≥ 4`), and Section 3's odd-prime counterexample at `n = 2` (under standard Lean axioms).

## Main declarations

* `binomialRowLcm`, `binomialRowLcm_def`, `binomialRowLcm_zero`, `binomialRowLcm_one`,
  `binomialRowLcm_pos`, `choose_dvd_binomialRowLcm`: the least common multiple of the `m`-th row
  of Pascal's triangle and its basic properties.
* `mul_binomialRowLcm_eq_lcmUpto`, `binomialRowLcm_eq_lcmUpto_div`, `binomialRowLcm_rat_eq`:
  Farhi's identity `(m + 1) * \mathrm{lcm}\{\binom{m}{0}, \dots, \binom{m}{m}\} =
  \mathrm{lcm}(1, \dots, m + 1)` in natural-number and rational forms.
* `scaledInvChooseSumNat`, `scaledInvChooseSumNat_def`, `scaledInvChooseSumNat_pos`,
  `cast_scaledInvChooseSumNat`: the positive integer `L_m ∑_{k=0}^m 1 / \binom{m}{k}`.
* `floor_log_div_log_two_eq_natLog`, `padicValNat_two_lcmUpto`,
  `padicValRat_two_pow_div_lcmUpto`: the `2`-adic valuation
  `v_2(2 ^ n / \mathrm{lcm}(1, \dots, n)) = n - ⌊\log n / \log 2⌋`.
* `digits_two_sum_le_sub_floor_log`, `digits_two_sum_lt_sub_floor_log_of_four_le`: comparison
  of the base-`2` digit-sum lower bound with `n - ⌊\log n / \log 2⌋`.
* `padicValRat_sum_pow_div_two_of_two_lt_prime`, `digits_sum_two_of_two_lt`,
  `not_digits_sum_le_padicValRat_sum_pow_div_two`,
  `exists_not_digits_sum_le_padicValRat_sum_pow_div`: Section 3 counterexample at `n = 2` for
  odd primes `p > 2`.

## Source correspondence

- `main.tex` (Section 2, lines 285--322):
  - , , : `binomialRowLcm`, `binomialRowLcm_def`,
    `binomialRowLcm_zero`, `binomialRowLcm_one`, `binomialRowLcm_pos`,
    `choose_dvd_binomialRowLcm`, `mul_binomialRowLcm_eq_lcmUpto`,
    `binomialRowLcm_eq_lcmUpto_div`, `binomialRowLcm_rat_eq`, `scaledInvChooseSumNat`,
    `scaledInvChooseSumNat_def`, `scaledInvChooseSumNat_pos`, `cast_scaledInvChooseSumNat`,
    `floor_log_div_log_two_eq_natLog`, `padicValNat_two_lcmUpto`,
    `padicValRat_two_pow_div_lcmUpto`, `digits_two_sum_le_sub_floor_log`,
    `digits_two_sum_lt_sub_floor_log_of_four_le`.
- `main.tex` (Section 3, Problem 1, lines 327--331):
  - `padicValRat_sum_pow_div_two_of_two_lt_prime`, `digits_sum_two_of_two_lt`,
    `not_digits_sum_le_padicValRat_sum_pow_div_two`,
    `exists_not_digits_sum_le_padicValRat_sum_pow_div`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_12760

/-! ### Farhi's Binomial-LCM Identity -/

/-- The least common multiple $\mathrm{lcm}\{\binom{m}{0}, \binom{m}{1}, \dots, \binom{m}{m}\}$
of the binomial coefficients in row $m$ of Pascal's triangle. -/
@[expose]
def binomialRowLcm (m : ℕ) : ℕ :=
  (Finset.range (m + 1)).lcm m.choose

/-- Definitional unfolding lemma for `binomialRowLcm`. -/
theorem binomialRowLcm_def (m : ℕ) :
    binomialRowLcm m = (Finset.range (m + 1)).lcm m.choose :=
  rfl

/-- At `m = 0`, the row LCM of Pascal's triangle is `1`. -/
@[simp, grind =]
theorem binomialRowLcm_zero : binomialRowLcm 0 = 1 := by
  simp [binomialRowLcm_def]

/-- At `m = 1`, the row LCM of Pascal's triangle is `1`. -/
@[simp, grind =]
theorem binomialRowLcm_one : binomialRowLcm 1 = 1 := by
  simp [binomialRowLcm_def, Finset.range_add_one]

/-- Every row LCM of binomial coefficients is strictly positive. -/
theorem binomialRowLcm_pos (m : ℕ) : 0 < binomialRowLcm m := by
  rw [binomialRowLcm_def]
  refine Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun k hk ↦ ?_)
  exact Nat.choose_ne_zero (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))

/-- Every binomial coefficient $\binom{m}{k}$ with $k \le m$ divides the row LCM. -/
theorem choose_dvd_binomialRowLcm {m k : ℕ} (hkm : k ≤ m) :
    m.choose k ∣ binomialRowLcm m := by
  rw [binomialRowLcm_def]
  exact Finset.dvd_lcm (Finset.mem_range.mpr (Nat.lt_succ_of_le hkm))

/-- Multiplying the row LCM of Pascal's row $m$ by $m + 1$ yields
$\mathrm{lcm}(1, 2, \dots, m + 1)$. -/
theorem mul_binomialRowLcm_eq_lcmUpto (m : ℕ) :
    (m + 1) * binomialRowLcm m = Nat.lcmUpto (m + 1) := by
  refine Nat.dvd_antisymm ?_ ?_
  · obtain ⟨q, hq⟩ : m + 1 ∣ Nat.lcmUpto (m + 1) :=
      Nat.dvd_lcmUpto (Nat.succ_pos m) le_rfl
    have hlcm : binomialRowLcm m ∣ q := by
      rw [binomialRowLcm_def]
      refine Finset.lcm_dvd fun k hk ↦ ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hmul : (m + 1) * m.choose k ∣ (m + 1) * q := by
        rw [← hq, Nat.add_one_mul_choose_eq m k, mul_comm]
        exact Chebyshev.mul_choose_dvd_lcmUpto (Nat.succ_ne_zero k) (Nat.succ_le_succ hkm)
      exact (Nat.mul_dvd_mul_iff_left (Nat.succ_pos m)).mp hmul
    rw [hq]
    exact Nat.mul_dvd_mul_left (m + 1) hlcm
  · rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p r hp hpr
    rcases eq_or_ne r 0 with rfl | hr
    · simp
    · have hle : p ^ r ≤ m + 1 := (hp.pow_dvd_lcmUpto_iff hr).mp hpr
      have hpow_pos : 1 ≤ p ^ r := Nat.one_le_pow r p hp.pos
      let k : ℕ := p ^ r - 1
      have hk1 : k + 1 = p ^ r := Nat.sub_add_cancel hpow_pos
      have hkm : k ≤ m := by omega
      have hmul : (m + 1) * m.choose k = p ^ r * (m + 1).choose (p ^ r) := by
        rw [Nat.add_one_mul_choose_eq m k, hk1, mul_comm]
      have hdvd1 : p ^ r ∣ (m + 1) * m.choose k := by
        rw [hmul]
        exact dvd_mul_right _ _
      exact hdvd1.trans (Nat.mul_dvd_mul_left (m + 1) (choose_dvd_binomialRowLcm hkm))

/-- Integer division form of the binomial-LCM identity:
$\mathrm{lcm}\{\binom{m}{0}, \dots, \binom{m}{m}\} = \mathrm{lcm}(1, \dots, m + 1) / (m + 1)$. -/
theorem binomialRowLcm_eq_lcmUpto_div (m : ℕ) :
    binomialRowLcm m = Nat.lcmUpto (m + 1) / (m + 1) := by
  rw [← mul_binomialRowLcm_eq_lcmUpto m, Nat.mul_div_right _ (Nat.succ_pos m)]

/-- Rational form of the binomial-LCM identity:
$\mathrm{lcm}\{\binom{m}{0}, \dots, \binom{m}{m}\} =
\frac{\mathrm{lcm}(1, \dots, m + 1)}{m + 1}$ in $\mathbb{Q}$. -/
theorem binomialRowLcm_rat_eq (m : ℕ) :
    (((Finset.range (m + 1)).lcm m.choose : ℕ) : ℚ) =
      (Nat.lcmUpto (m + 1) : ℚ) / ((m : ℚ) + 1) := by
  rw [← binomialRowLcm_def]
  have hmul : ((m : ℚ) + 1) * (binomialRowLcm m : ℚ) = (Nat.lcmUpto (m + 1) : ℚ) := by
    exact_mod_cast mul_binomialRowLcm_eq_lcmUpto m
  exact eq_div_of_mul_eq (by positivity) (by rw [mul_comm, hmul])

/-! ### LCM-Scaled Reciprocal Binomial Sum and Dyadic Valuations -/

/-- The natural-number sum $\sum_{k=0}^m L_m / \binom{m}{k}$, where $L_m$ is the row LCM of
Pascal's row $m$. -/
@[expose]
def scaledInvChooseSumNat (m : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (m + 1), binomialRowLcm m / m.choose k

/-- Definitional unfolding lemma for `scaledInvChooseSumNat`. -/
theorem scaledInvChooseSumNat_def (m : ℕ) :
    scaledInvChooseSumNat m = ∑ k ∈ Finset.range (m + 1), binomialRowLcm m / m.choose k :=
  rfl

/-- The LCM-scaled sum of reciprocal binomial coefficients is strictly positive. -/
theorem scaledInvChooseSumNat_pos (m : ℕ) : 0 < scaledInvChooseSumNat m := by
  rw [scaledInvChooseSumNat_def]
  refine Nat.lt_of_lt_of_le (binomialRowLcm_pos m) ?_
  have h0 : 0 ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.succ_pos m)
  have hle := Finset.single_le_sum (f := fun k ↦ binomialRowLcm m / m.choose k)
    (fun _ _ ↦ Nat.zero_le _) h0
  simpa using hle

/-- Casting `scaledInvChooseSumNat m` to $\mathbb{Q}$ equals the row LCM times the sum of
reciprocal binomial coefficients $\sum_{k=0}^m \frac{1}{\binom{m}{k}}$. -/
theorem cast_scaledInvChooseSumNat (m : ℕ) :
    (scaledInvChooseSumNat m : ℚ) =
      (binomialRowLcm m : ℚ) * ∑ k ∈ Finset.range (m + 1), (1 : ℚ) / (m.choose k : ℚ) := by
  rw [scaledInvChooseSumNat_def, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hne : (m.choose k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_ne_zero hkm)
  rw [Nat.cast_div (choose_dvd_binomialRowLcm hkm) hne]
  ring

/-- For a positive integer $n$, $\lfloor \log n / \log 2 \rfloor = \lfloor \log_2 n \rfloor$
equals `Nat.log 2 n`. -/
theorem floor_log_div_log_two_eq_natLog {n : ℕ} (hn : 1 ≤ n) :
    ⌊Real.log (n : ℝ) / Real.log 2⌋ = (Nat.log 2 n : ℤ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hcast : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
  rw [hcast, Real.log_div_log, Real.floor_logb_natCast hn_pos.le, Int.log_natCast]

/-- The `2`-adic valuation of $\mathrm{lcm}(1, \dots, n)$ is `Nat.log 2 n`. -/
theorem padicValNat_two_lcmUpto (n : ℕ) :
    padicValNat 2 (Nat.lcmUpto n) = Nat.log 2 n := by
  rw [Nat.padicValNat_def, Nat.multiplicity_eq_factorization Nat.prime_two,
    Nat.factorization_lcmUpto n Nat.prime_two]

/-- For a positive integer $n$, the `2`-adic valuation of $2^n / \mathrm{lcm}(1, \dots, n)$
equals $n - \lfloor \log n / \log 2 \rfloor$. -/
theorem padicValRat_two_pow_div_lcmUpto {n : ℕ} (hn : 1 ≤ n) :
    padicValRat 2 ((2 : ℚ) ^ n / (Nat.lcmUpto n : ℚ)) =
      (n : ℤ) - ⌊Real.log (n : ℝ) / Real.log 2⌋ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hnum : (2 : ℚ) ^ n ≠ 0 := by positivity
  have hden : (Nat.lcmUpto n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.lcmUpto_ne_zero n)
  have h2 : (2 : ℚ) = ((2 : ℕ) : ℚ) := by norm_num
  rw [padicValRat.div hnum hden, padicValRat.pow, h2, padicValRat.of_nat,
    Nat.Prime.multiplicity_self, padicValRat.of_nat, ← Nat.padicValNat_def,
    padicValNat_two_lcmUpto n, floor_log_div_log_two_eq_natLog hn]
  norm_num

/-- Comparison of the two lower bounds: for every positive integer $n$, the sum of binary
digits satisfies $s_2(n) \le n - \lfloor \log n / \log 2 \rfloor$. -/
theorem digits_two_sum_le_sub_floor_log {n : ℕ} (hn : 1 ≤ n) :
    ((Nat.digits 2 n).sum : ℤ) ≤ (n : ℤ) - ⌊Real.log (n : ℝ) / Real.log 2⌋ := by
  have hle_fac : (Nat.lcmUpto n).factorization 2 ≤ n.factorial.factorization 2 :=
    (Nat.factorization_le_iff_dvd (Nat.lcmUpto_ne_zero n) (Nat.factorial_ne_zero n)).mpr
      (Nat.lcmUpto_dvd_factorial n) 2
  rw [Nat.factorization_lcmUpto n Nat.prime_two,
    Nat.factorization_def n.factorial Nat.prime_two] at hle_fac
  have hleg := Nat.Prime.sub_one_mul_multiplicity_factorial (n := n) Nat.prime_two
  have hdig : (Nat.digits 2 n).sum ≤ n := Nat.digit_sum_le 2 n
  rw [floor_log_div_log_two_eq_natLog hn]
  omega

/-- Strict comparison for $n \ge 4$: $s_2(n) < n - \lfloor \log n / \log 2 \rfloor$. -/
theorem digits_two_sum_lt_sub_floor_log_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    ((Nat.digits 2 n).sum : ℤ) < (n : ℤ) - ⌊Real.log (n : ℝ) / Real.log 2⌋ := by
  let k : ℕ := Nat.log 2 n
  have hk2 : 2 ≤ k := Nat.le_log_of_pow_le (by decide) (by norm_num; exact hn)
  have hpow_le : 2 ^ k ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hpow_ge : 4 ≤ 2 ^ k := by
    calc
      4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk2
  have hne : 2 ^ k ≠ 2 := by omega
  have h2_mem : 2 ∈ Finset.Ico 1 (n + 1) := Finset.mem_Ico.mpr ⟨by decide, by omega⟩
  have hpow_mem : 2 ^ k ∈ (Finset.Ico 1 (n + 1)).erase 2 :=
    Finset.mem_erase.mpr ⟨hne, Finset.mem_Ico.mpr ⟨Nat.one_le_pow k 2 (by decide), by omega⟩⟩
  have h_mul_dvd : 2 ^ (k + 1) ∣ n.factorial := by
    rw [pow_succ', ← Finset.prod_Ico_id_eq_factorial n,
      ← Finset.mul_prod_erase (Finset.Ico 1 (n + 1)) (fun x ↦ x) h2_mem]
    exact Nat.mul_dvd_mul_left 2 (Finset.dvd_prod_of_mem (fun x ↦ x) hpow_mem)
  have hlt_fac : k + 1 ≤ multiplicity 2 n.factorial := by
    rw [← Nat.factorization_def n.factorial Nat.prime_two]
    exact (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero n)).mp h_mul_dvd
  have hleg := Nat.Prime.sub_one_mul_multiplicity_factorial (n := n) Nat.prime_two
  have hdig : (Nat.digits 2 n).sum ≤ n := Nat.digit_sum_le 2 n
  rw [floor_log_div_log_two_eq_natLog (by omega)]
  omega

/-! ### Odd-Prime Counterexample (Section 3) -/

/-- For any odd prime $p > 2$, the $p$-adic valuation of $\sum_{k=1}^2 \frac{p^k}{k} =
\frac{p(p + 2)}{2}$ is $1$. -/
theorem padicValRat_sum_pow_div_two_of_two_lt_prime {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    padicValRat p (∑ k ∈ Finset.Icc (1 : ℕ) 2, (p : ℚ) ^ k / (k : ℚ)) = 1 := by
  have hIcc : Finset.Icc (1 : ℕ) 2 = ({1, 2} : Finset ℕ) := by decide
  have hsum : ∑ k ∈ Finset.Icc (1 : ℕ) 2, (p : ℚ) ^ k / (k : ℚ) =
      ((p * (p + 2) : ℕ) : ℚ) / ((2 : ℕ) : ℚ) := by
    rw [hIcc, Finset.sum_pair (by decide)]
    push_cast
    ring
  rw [hsum]
  have : Fact p.Prime := ⟨hp⟩
  have hnum : ((p * (p + 2) : ℕ) : ℚ) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr (Nat.mul_ne_zero hp.ne_zero (Nat.add_pos_right p (by decide)).ne')
  have hden : ((2 : ℕ) : ℚ) ≠ 0 := by norm_num
  have hnd1 : ¬ p ∣ p + 2 := by
    intro h
    have h2 : p ∣ 2 := (Nat.dvd_add_right dvd_rfl).mp h
    exact Nat.not_dvd_of_pos_of_lt (by decide) hp2 h2
  have hnd2 : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) hp2
  rw [padicValRat.div hnum hden, padicValRat.of_nat, padicValRat.of_nat,
    Nat.multiplicity_mul hp.ne_zero (Nat.add_pos_right p (by decide)).ne',
    Nat.Prime.multiplicity_self, multiplicity_eq_zero_of_not_dvd hnd1,
    multiplicity_eq_zero_of_not_dvd hnd2]
  norm_num

/-- For any base $p > 2$, the sum of base-$p$ digits of $2$ is $2$. -/
theorem digits_sum_two_of_two_lt {p : ℕ} (hp2 : 2 < p) : (Nat.digits p 2).sum = 2 := by
  rw [Nat.digits_of_lt p 2 (by decide) hp2, List.sum_singleton]

/-- For every odd prime $p > 2$, the naive bound $s_p(n) \le \vartheta_p(\sum_{k=1}^n p^k / k)$
fails at $n = 2$. -/
theorem not_digits_sum_le_padicValRat_sum_pow_div_two {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    ¬ (((Nat.digits p 2).sum : ℤ) ≤
      padicValRat p (∑ k ∈ Finset.Icc (1 : ℕ) 2, (p : ℚ) ^ k / (k : ℚ))) := by
  rw [digits_sum_two_of_two_lt hp2, padicValRat_sum_pow_div_two_of_two_lt_prime hp hp2]
  norm_num

/-- Existence of a counterexample $n \ge 1$ to the naive prime-$p$ analogue of the digit-sum
valuation bound for every odd prime $p > 2$. -/
theorem exists_not_digits_sum_le_padicValRat_sum_pow_div {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    ∃ n : ℕ, 1 ≤ n ∧ ¬ (((Nat.digits p n).sum : ℤ) ≤
      padicValRat p (∑ k ∈ Finset.Icc 1 n, (p : ℚ) ^ k / (k : ℚ))) :=
  ⟨2, by decide, not_digits_sum_le_padicValRat_sum_pow_div_two hp hp2⟩

end Papers.arxiv_2204_12760
