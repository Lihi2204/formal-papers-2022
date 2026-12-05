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

public import Papers.arxiv_2204_12760.BinomialLcm
public import Papers.arxiv_2204_12760.Sequence

import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Dyadic Valuation Lower Bounds for $\sum_{k=1}^n \frac{2^k}{k}$

This module formalizes Theorem 2.5 (equations `(2.8)` and `(2.9)`) of Bakir Farhi's paper
`arXiv:2204.12760`, establishing two nontrivial lower bounds for the $2$-adic valuation of the
rational sum $\sum_{k=1}^n 2^k / k$ for every $n \ge 1$, together with positivity guards and the
concrete sharpness witness at $n = 7$, under standard Lean axioms.

## Main declarations

- `sum_two_pow_div_pos`, `sum_two_pow_div_ne_zero`: positivity and nonvanishing of
  $\sum_{k=1}^n 2^k / k$ for $n \ge 1$.
- `digits_two_sum_le_padicValRat_sum_two_pow_div`: first lower bound
  $s_2(n) \le \vartheta_2(\sum_{k=1}^n 2^k / k)$, proved via the integrality of $a_n$ and
  Legendre's formula.
- `sum_two_pow_div_eq_two_pow_div_lcmUpto_mul`: factorization of $\sum_{k=1}^n 2^k / k$ into
  $(2^n / \mathrm{lcm}(1, \dots, n)) \cdot L_{n-1} \sum_{k=0}^{n-1} \binom{n-1}{k}^{-1}$ via
  Rockett's identity and Farhi's binomial-LCM identity.
- `sub_floor_log_le_padicValRat_sum_two_pow_div`,
  `natLog_bound_le_padicValRat_sum_two_pow_div`: stronger lower bound
  $n - \lfloor \log n / \log 2 \rfloor \le \vartheta_2(\sum_{k=1}^n 2^k / k)$.
- `padicValRat_sum_two_pow_div_bounds`: combined statement of both lower bounds.
- `padicValRat_sum_two_pow_div_seven`, `sharpness_witness_seven`: exact evaluation and sharpness
  witness at $n = 7$, where $s_2(7) = 3 < 5 = 7 - \lfloor \log 7 / \log 2 \rfloor =
  \vartheta_2(\sum_{k=1}^7 2^k / k)$.

## Source correspondence

- `main.tex` (Section 2, lines 283--323):
  - ,  (lines 285--289, 297--304): `sum_two_pow_div_pos`,
    `sum_two_pow_div_ne_zero`, `digits_two_sum_le_padicValRat_sum_two_pow_div`.
  - , ,  (lines 290--294, 305--322):
    `sum_two_pow_div_eq_two_pow_div_lcmUpto_mul`,
    `sub_floor_log_le_padicValRat_sum_two_pow_div`,
    `natLog_bound_le_padicValRat_sum_two_pow_div`,
    `padicValRat_sum_two_pow_div_bounds`.
  - Benchmark tightness witness at $n = 7$ illustrating :
    `padicValRat_sum_two_pow_div_seven`, `sharpness_witness_seven`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_12760

/-- For every $n \ge 1$, the rational sum $\sum_{k=1}^n \frac{2^k}{k}$ is strictly positive. -/
theorem sum_two_pow_div_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < ∑ k ∈ Finset.Icc 1 n, (2 : ℚ) ^ k / (k : ℚ) := by
  refine Finset.sum_pos (fun k hk ↦ ?_) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
  have hk0 : (0 : ℚ) < (k : ℚ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
  positivity

/-- For every $n \ge 1$, the rational sum $\sum_{k=1}^n \frac{2^k}{k}$ is nonzero. -/
theorem sum_two_pow_div_ne_zero {n : ℕ} (hn : 1 ≤ n) :
    (∑ k ∈ Finset.Icc 1 n, (2 : ℚ) ^ k / (k : ℚ)) ≠ 0 :=
  (sum_two_pow_div_pos hn).ne'

/-- For every $n \ge 1$, the binary digit sum $s_2(n)$ bounds the $2$-adic valuation of
$\sum_{k=1}^n \frac{2^k}{k}$ from below:
$s_2(n) \le \vartheta_2\!\left(\sum_{k=1}^n \frac{2^k}{k}\right)$. -/
theorem digits_two_sum_le_padicValRat_sum_two_pow_div {n : ℕ} (hn : 1 ≤ n) :
    ((Nat.digits 2 n).sum : ℤ) ≤
      padicValRat 2 (∑ k ∈ Finset.Icc 1 n, (2 : ℚ) ^ k / (k : ℚ)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h0 : 0 ≤ padicValRat 2 (seqA n : ℚ) := by
    rw [padicValRat.of_nat]
    exact Nat.cast_nonneg _
  have hfac : ((n.factorial : ℚ) / (2 : ℚ) ^ n) ≠ 0 := by positivity
  have hsum : (∑ k ∈ Finset.Icc 1 n, (2 : ℚ) ^ k / (k : ℚ)) ≠ 0 := sum_two_pow_div_ne_zero hn
  have hfac0 : (n.factorial : ℚ) ≠ 0 := by positivity
  have h2n0 : (2 : ℚ) ^ n ≠ 0 := by positivity
  rw [seqA_eq_factorial_div_two_pow_mul_sum n, padicValRat.mul hfac hsum,
    padicValRat.div hfac0 h2n0, padicValRat.pow] at h0
  have h2 : padicValRat 2 (2 : ℚ) = 1 := by
    have h2cast : (2 : ℚ) = ((2 : ℕ) : ℚ) := by norm_num
    rw [h2cast, padicValRat.self (by decide)]
  have hfac_val : padicValRat 2 (n.factorial : ℚ) = (n : ℤ) - ((Nat.digits 2 n).sum : ℤ) := by
    rw [padicValRat.of_nat, ← Nat.padicValNat_def, padicValNat_two_factorial n,
      Nat.cast_sub (Nat.digit_sum_le 2 n)]
  rw [h2, mul_one, hfac_val] at h0
  omega

/-- Factorization of $\sum_{k=1}^n \frac{2^k}{k}$ via Rockett's identity and the binomial-LCM
identity: for $n \ge 1$,
$\sum_{k=1}^n \frac{2^k}{k} = \frac{2^n}{\mathrm{lcm}(1, \dots, n)} \cdot
\left(\sum_{k=0}^{n-1} \frac{L_{n-1}}{\binom{n-1}{k}}\right)$. -/
theorem sum_two_pow_div_eq_two_pow_div_lcmUpto_mul {n : ℕ} (hn : 1 ≤ n) :
    (∑ k ∈ Finset.Icc 1 n, (2 : ℚ) ^ k / (k : ℚ)) =
      ((2 : ℚ) ^ n / (Nat.lcmUpto n : ℚ)) * (scaledInvChooseSumNat (n - 1) : ℚ) := by
  have hm : n - 1 + 1 = n := Nat.sub_add_cancel hn
  have hrock := sum_inv_choose_eq (n - 1)
  have hm_cast : ((n - 1 : ℕ) : ℚ) + 1 = (n : ℚ) := by exact_mod_cast hm
  rw [hm, hm_cast] at hrock
  have hlcm : (n : ℚ) * (binomialRowLcm (n - 1) : ℚ) = (Nat.lcmUpto n : ℚ) := by
    have h := mul_binomialRowLcm_eq_lcmUpto (n - 1)
    rw [hm] at h
    exact_mod_cast h
  rw [cast_scaledInvChooseSumNat (n - 1), hm, hrock, ← hlcm]
  have hn0 : (n : ℚ) ≠ 0 := by positivity
  have hrow0 : (binomialRowLcm (n - 1) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (binomialRowLcm_pos (n - 1)).ne'
  have h2n0 : (2 : ℚ) ^ n ≠ 0 := by positivity
  field_simp

/-- Stronger dyadic valuation lower bound: for every $n \ge 1$,
$n - \lfloor \log n / \log 2 \rfloor \le \vartheta_2\!\left(\sum_{k=1}^n \frac{2^k}{k}\right)$. -/
theorem sub_floor_log_le_padicValRat_sum_two_pow_div {n : ℕ} (hn : 1 ≤ n) :
    (n : ℤ) - ⌊Real.log (n : ℝ) / Real.log 2⌋ ≤
      padicValRat 2 (∑ k ∈ Finset.Icc 1 n, (2 : ℚ) ^ k / (k : ℚ)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hq : ((2 : ℚ) ^ n / (Nat.lcmUpto n : ℚ)) ≠ 0 := by
    have hlcm0 : (Nat.lcmUpto n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.lcmUpto_ne_zero n)
    positivity
  have hr : (scaledInvChooseSumNat (n - 1) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (scaledInvChooseSumNat_pos (n - 1)).ne'
  rw [sum_two_pow_div_eq_two_pow_div_lcmUpto_mul hn, padicValRat.mul hq hr,
    padicValRat_two_pow_div_lcmUpto hn]
  have hnonneg : 0 ≤ padicValRat 2 (scaledInvChooseSumNat (n - 1) : ℚ) := by
    rw [padicValRat.of_nat]
    exact Nat.cast_nonneg _
  linarith

/-- Integer-logarithm form of the stronger dyadic valuation lower bound: for every $n \ge 1$,
$n - \lfloor \log_2 n \rfloor \le \vartheta_2\!\left(\sum_{k=1}^n \frac{2^k}{k}\right)$. -/
theorem natLog_bound_le_padicValRat_sum_two_pow_div {n : ℕ} (hn : 1 ≤ n) :
    (n : ℤ) - (Nat.log 2 n : ℤ) ≤
      padicValRat 2 (∑ k ∈ Finset.Icc 1 n, (2 : ℚ) ^ k / (k : ℚ)) := by
  rw [← floor_log_div_log_two_eq_natLog hn]
  exact sub_floor_log_le_padicValRat_sum_two_pow_div hn

/-- Combined dyadic valuation lower bounds for every $n \ge 1$:
$s_2(n) \le \vartheta_2\!\left(\sum_{k=1}^n \frac{2^k}{k}\right)$ and
$n - \lfloor \log n / \log 2 \rfloor \le \vartheta_2\!\left(\sum_{k=1}^n \frac{2^k}{k}\right)$. -/
theorem padicValRat_sum_two_pow_div_bounds {n : ℕ} (hn : 1 ≤ n) :
    ((Nat.digits 2 n).sum : ℤ) ≤
        padicValRat 2 (∑ k ∈ Finset.Icc 1 n, (2 : ℚ) ^ k / (k : ℚ)) ∧
      (n : ℤ) - ⌊Real.log (n : ℝ) / Real.log 2⌋ ≤
        padicValRat 2 (∑ k ∈ Finset.Icc 1 n, (2 : ℚ) ^ k / (k : ℚ)) :=
  ⟨digits_two_sum_le_padicValRat_sum_two_pow_div hn,
    sub_floor_log_le_padicValRat_sum_two_pow_div hn⟩

/-- Exact $2$-adic valuation at $n = 7$: $\sum_{k=1}^7 \frac{2^k}{k} = \frac{4832}{105} =
\frac{2^5 \cdot 151}{105}$ has $2$-adic valuation $5$. -/
theorem padicValRat_sum_two_pow_div_seven :
    padicValRat 2 (∑ k ∈ Finset.Icc (1 : ℕ) 7, (2 : ℚ) ^ k / (k : ℚ)) = 5 := by
  have hsum : (∑ k ∈ Finset.Icc (1 : ℕ) 7, (2 : ℚ) ^ k / (k : ℚ)) =
      ((2 ^ 5 * 151 : ℕ) : ℚ) / ((105 : ℕ) : ℚ) := by
    have hIcc : Finset.Icc (1 : ℕ) 7 = ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ) := by decide
    rw [hIcc]
    norm_num
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [hsum, padicValRat.div (by norm_num) (by norm_num), padicValRat.of_nat,
    padicValRat.of_nat, Nat.multiplicity_mul (by norm_num) (by norm_num),
    Nat.multiplicity_prime_pow, multiplicity_eq_zero_of_not_dvd (by decide),
    multiplicity_eq_zero_of_not_dvd (by decide)]
  norm_num

/-- Sharpness witness at $n = 7$: the binary digit sum is $s_2(7) = 3$, whereas the stronger
bound gives $7 - \lfloor \log 7 / \log 2 \rfloor = 5$ and is attained with equality by
$\vartheta_2\!\left(\sum_{k=1}^7 \frac{2^k}{k}\right) = 5$. -/
theorem sharpness_witness_seven :
    ((Nat.digits 2 7).sum : ℤ) = 3 ∧
      (7 : ℤ) - ⌊Real.log (7 : ℝ) / Real.log 2⌋ = 5 ∧
      padicValRat 2 (∑ k ∈ Finset.Icc (1 : ℕ) 7, (2 : ℚ) ^ k / (k : ℚ)) = 5 := by
  refine ⟨?_, ?_, padicValRat_sum_two_pow_div_seven⟩
  · have hd : Nat.digits 2 7 = [1, 1, 1] := by decide
    rw [hd]
    norm_num
  · have hfl := floor_log_div_log_two_eq_natLog (n := 7) (by decide)
    have hlog : Nat.log 2 7 = 2 := by decide
    rw [hlog] at hfl
    push_cast at hfl
    rw [hfl]
    norm_num

end Papers.arxiv_2204_12760
