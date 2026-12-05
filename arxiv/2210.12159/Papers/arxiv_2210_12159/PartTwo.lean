module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunle Adegoke, Robert Frontczak, Taras Goy,
   "New binomial Fibonacci sums", arXiv:2210.12159 (arXiv:2210.12159v1),
   https://arxiv.org/abs/2210.12159. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2210_12159.Preliminaries

/-!
# Binomial Summation Identities, Part 2: Odd-Index Binomial Sums

This module formalizes the first half of Section 4 (Binomial summation identities, Part 2),
together with the first two introductory preview identities from Section 1, of Kunle Adegoke,
Robert Frontczak, and Taras Goy, *New binomial Fibonacci sums* (`arXiv:2210.12159v1`).

Starting from the odd-index binomial bisection identity
`two_mul_sum_choose_two_mul_sub_one_eq_add_pow_sub_sub_pow` from `Preliminaries` and Binet's
formulas for `Int.fib` and `Int.lucas`, we establish:
- the algebraic generating identity for `2 * ∑ k ∈ Icc 1 ⌈n / 2⌉, C(n, 2k - 1) x^(n - 2k + 1)
  z^(2rk + s)` at nonzero field elements `z`;
- the two-variable general odd-index binomial Fibonacci and Lucas summation formulas over `ℝ` for
  arbitrary integers `j, r, s`, nonnegative `n : ℕ`, and real `x, z : ℝ`;
- the `x = z = j = r = 1` integer-valued specializations `∑ C(n, 2k - 1) F_{2k + s}` and
  `∑ C(n, 2k - 1) L_{2k + s}`, their `2 * n` Vajda parity-split corollaries, and their `2 * n - 1`
  (`n > 0`) specializations corresponding to the first two Section 1 previews;
- the `x = z = j = 1, r = 3` odd-index binomial `F_{6k + s}` and `L_{6k + s}` identities over `ℝ`
  and their `2 * n - 1` (`n > 0`) integer specializations with factor `4 ^ (n - 1)`.

## Main declarations

* `Papers.arxiv_2210_12159.two_mul_sum_choose_two_mul_sub_one_zpow`: odd-index binomial Laurent
  generating identity over arbitrary fields (`z ≠ 0`).
* `Papers.arxiv_2210_12159.sqrt_five_mul_sum_choose_two_mul_sub_one_intFib`,
  `Papers.arxiv_2210_12159.two_mul_sum_choose_two_mul_sub_one_intLucas`: two-variable odd-index
  binomial Fibonacci and Lucas summation identities.
* `Papers.arxiv_2210_12159.two_mul_sum_choose_two_mul_sub_one_intFib_two_mul_add`,
  `Papers.arxiv_2210_12159.two_mul_sum_choose_two_mul_sub_one_intLucas_two_mul_add`: integer
  odd-index binomial sums for `F_{2k + s}` and `L_{2k + s}`.
* `Papers.arxiv_2210_12159.two_mul_sum_choose_two_mul_sub_one_even_intFib_two_mul_add`,
  `Papers.arxiv_2210_12159.two_mul_sum_choose_two_mul_sub_one_even_intLucas_two_mul_add`:
  even-parameter (`2 * n`) parity-split corollaries via Vajda's identities.
* `Papers.arxiv_2210_12159.two_mul_sum_choose_two_mul_sub_one_odd_intFib_two_mul_sub_one`,
  `Papers.arxiv_2210_12159.two_mul_sum_choose_two_mul_sub_one_odd_intLucas_two_mul_sub_one`,
  `Papers.arxiv_2210_12159.sum_choose_two_mul_sub_one_odd_intFib_two_mul_sub_one_preview`,
  `Papers.arxiv_2210_12159.sum_choose_two_mul_sub_one_odd_intLucas_two_mul_sub_one_preview`:
  odd-parameter (`2 * n - 1`, `0 < n`) corollaries and their half-scaled real preview forms.
* `Papers.arxiv_2210_12159.sum_choose_two_mul_sub_one_intFib_six_mul_add`,
  `Papers.arxiv_2210_12159.sum_choose_two_mul_sub_one_intLucas_six_mul_add`: odd-index binomial
  sums of `F_{6k + s}` and `L_{6k + s}` over `ℝ`.
* `Papers.arxiv_2210_12159.sum_choose_two_mul_sub_one_odd_intFib_six_mul_add`,
  `Papers.arxiv_2210_12159.sum_choose_two_mul_sub_one_odd_intLucas_six_mul_add`: odd-parameter
  (`2 * n - 1`, `0 < n`) integer specializations with factor `4 ^ (n - 1)`.

## Source correspondence

From `main.tex` (`arXiv:2210.12159v1`):
* **Section 1, first and second preview identities** (lines 107–112):
  `sum_choose_two_mul_sub_one_odd_intFib_two_mul_sub_one_preview`,
  `sum_choose_two_mul_sub_one_odd_intLucas_two_mul_sub_one_preview` (with cleared-denominator `ℤ`
  forms `two_mul_sum_choose_two_mul_sub_one_odd_intFib_two_mul_sub_one` and
  `two_mul_sum_choose_two_mul_sub_one_odd_intLucas_two_mul_sub_one`).
* **Section 4, Lemma 8** (`\label{eq.uglu0yf}`, lines 468–492):
  `two_mul_sum_choose_two_mul_sub_one_zpow` (the generating identity `h(z)` at line 489, where the
  proof wrote `x^{n - 2k}` by typo instead of `x^{n - 2k + 1}`),
  `sqrt_five_mul_sum_choose_two_mul_sub_one_intFib`,
  `two_mul_sum_choose_two_mul_sub_one_intLucas`.
* **Section 4, Theorem** (lines 493–505):
  `two_mul_sum_choose_two_mul_sub_one_intFib_two_mul_add`,
  `two_mul_sum_choose_two_mul_sub_one_intLucas_two_mul_add`.
* **Section 4, Corollary** (lines 506–527):
  `two_mul_sum_choose_two_mul_sub_one_even_intFib_two_mul_add`,
  `two_mul_sum_choose_two_mul_sub_one_even_intLucas_two_mul_add`.
* **Section 4, second Corollary** (lines 528–535):
  `two_mul_sum_choose_two_mul_sub_one_odd_intFib_two_mul_sub_one`,
  `two_mul_sum_choose_two_mul_sub_one_odd_intLucas_two_mul_sub_one`.
* **Section 4, second Theorem** (lines 536–543):
  `sum_choose_two_mul_sub_one_intFib_six_mul_add`,
  `sum_choose_two_mul_sub_one_intLucas_six_mul_add`.
* **Section 4, third Corollary** (lines 544–549):
  `sum_choose_two_mul_sub_one_odd_intFib_six_mul_add`,
  `sum_choose_two_mul_sub_one_odd_intLucas_six_mul_add`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_12159

open Real
open scoped goldenRatio

/-! ### Section 4: Fundamental odd-index binomial Fibonacci and Lucas summation identities -/

private lemma zpow_two_mul_add_eq {R : Type*} [DivisionRing R] {u : R} (hu : u ≠ 0) (a b : ℤ)
    {k : ℕ} (hk : 1 ≤ k) :
    u ^ (a * (2 * (k : ℤ)) + b) = u ^ (a + b) * (u ^ a) ^ (2 * k - 1) := by
  have hcast : ((2 * k - 1 : ℕ) : ℤ) = 2 * (k : ℤ) - 1 := by omega
  have hexp : a * (2 * (k : ℤ)) + b = (a + b) + a * ((2 * k - 1 : ℕ) : ℤ) := by
    rw [hcast]
    ring
  rw [hexp, zpow_add₀ hu, zpow_mul, zpow_natCast]

/-- Odd-index binomial Laurent-polynomial bisection identity in any field: for `z ≠ 0`,
`2 * ∑ k ∈ Finset.Icc 1 ((n + 1) / 2), n.choose (2 * k - 1) * x ^ (n + 1 - 2 * k) *
  z ^ (2 * r * k + s) = z ^ (r + s) * ((x + z ^ r) ^ n - (x - z ^ r) ^ n)`. -/
theorem two_mul_sum_choose_two_mul_sub_one_zpow {R : Type*} [Field R] (r s : ℤ) (n : ℕ) (x : R)
    {z : R} (hz : z ≠ 0) :
    2 * ∑ k ∈ Finset.Icc 1 ((n + 1) / 2),
        (n.choose (2 * k - 1) : R) * x ^ (n + 1 - 2 * k) * z ^ (2 * r * (k : ℤ) + s) =
      z ^ (r + s) * ((x + z ^ r) ^ n - (x - z ^ r) ^ n) := by
  have hsum :
      ∑ k ∈ Finset.Icc 1 ((n + 1) / 2),
          (n.choose (2 * k - 1) : R) * x ^ (n + 1 - 2 * k) * z ^ (2 * r * (k : ℤ) + s) =
        z ^ (r + s) * ∑ k ∈ Finset.Icc 1 ((n + 1) / 2),
          (n.choose (2 * k - 1) : R) * x ^ (n + 1 - 2 * k) * (z ^ r) ^ (2 * k - 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [show 2 * r * (k : ℤ) + s = r * (2 * (k : ℤ)) + s by ring,
      zpow_two_mul_add_eq hz r s hk.1]
    ring
  rw [hsum, ← mul_assoc, mul_comm 2 (z ^ (r + s)), mul_assoc,
    two_mul_sum_choose_two_mul_sub_one_eq_add_pow_sub_sub_pow]

private lemma two_mul_sum_choose_two_mul_sub_one_mul_zpow (a b : ℤ) (n : ℕ) (x z : ℝ)
    {u : ℝ} (hu : u ≠ 0) :
    2 * ∑ k ∈ Finset.Icc 1 ((n + 1) / 2),
        (n.choose (2 * k - 1) : ℝ) * x ^ (n + 1 - 2 * k) * z ^ (2 * k - 1) *
          u ^ (a * (2 * (k : ℤ)) + b) =
      u ^ (a + b) * ((x + u ^ a * z) ^ n - (x - u ^ a * z) ^ n) := by
  have hsum :
      ∑ k ∈ Finset.Icc 1 ((n + 1) / 2),
          (n.choose (2 * k - 1) : ℝ) * x ^ (n + 1 - 2 * k) * z ^ (2 * k - 1) *
            u ^ (a * (2 * (k : ℤ)) + b) =
        u ^ (a + b) * ∑ k ∈ Finset.Icc 1 ((n + 1) / 2),
          (n.choose (2 * k - 1) : ℝ) * x ^ (n + 1 - 2 * k) * (u ^ a * z) ^ (2 * k - 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [zpow_two_mul_add_eq hu a b hk.1, mul_pow]
    ring
  rw [hsum, ← mul_assoc, mul_comm 2 (u ^ (a + b)), mul_assoc,
    two_mul_sum_choose_two_mul_sub_one_eq_add_pow_sub_sub_pow]

/-- Two-variable odd-index binomial Fibonacci summation identity over `ℝ`: for all integers
`j, r, s`, nonnegative `n : ℕ`, and reals `x, z`,
`2 * √5 * ∑ k ∈ Icc 1 ((n + 1) / 2), n.choose (2 * k - 1) * x ^ (n + 1 - 2 * k) *
  z ^ (2 * k - 1) * F_{j(2rk + s)}` equals the difference of shifted binomial powers at `φ` and
`ψ`. -/
theorem sqrt_five_mul_sum_choose_two_mul_sub_one_intFib (j r s : ℤ) (n : ℕ) (x z : ℝ) :
    2 * √5 * ∑ k ∈ Finset.Icc 1 ((n + 1) / 2),
        (n.choose (2 * k - 1) : ℝ) * x ^ (n + 1 - 2 * k) * z ^ (2 * k - 1) *
          (Int.fib (j * (2 * r * (k : ℤ) + s)) : ℝ) =
      φ ^ (j * (r + s)) * ((x + φ ^ (j * r) * z) ^ n - (x - φ ^ (j * r) * z) ^ n) -
        ψ ^ (j * (r + s)) * ((x + ψ ^ (j * r) * z) ^ n - (x - ψ ^ (j * r) * z) ^ n) := by
  have h5 : (√5 : ℝ) ≠ 0 := by positivity
  have hterm : ∀ k ∈ Finset.Icc 1 ((n + 1) / 2),
      √5 * ((n.choose (2 * k - 1) : ℝ) * x ^ (n + 1 - 2 * k) * z ^ (2 * k - 1) *
        (Int.fib (j * (2 * r * (k : ℤ) + s)) : ℝ)) =
      (n.choose (2 * k - 1) : ℝ) * x ^ (n + 1 - 2 * k) * z ^ (2 * k - 1) *
        φ ^ (j * r * (2 * (k : ℤ)) + j * s) -
      (n.choose (2 * k - 1) : ℝ) * x ^ (n + 1 - 2 * k) * z ^ (2 * k - 1) *
        ψ ^ (j * r * (2 * (k : ℤ)) + j * s) := by
    intro k _
    rw [coe_intFib_eq, show j * (2 * r * (k : ℤ) + s) = j * r * (2 * (k : ℤ)) + j * s by ring]
    have hmul : √5 * ((φ ^ (j * r * (2 * (k : ℤ)) + j * s) -
          ψ ^ (j * r * (2 * (k : ℤ)) + j * s)) / √5) =
        φ ^ (j * r * (2 * (k : ℤ)) + j * s) - ψ ^ (j * r * (2 * (k : ℤ)) + j * s) :=
      mul_div_cancel₀ _ h5
    linear_combination
      (n.choose (2 * k - 1) : ℝ) * x ^ (n + 1 - 2 * k) * z ^ (2 * k - 1) * hmul
  rw [mul_assoc, Finset.mul_sum, Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, mul_sub,
    two_mul_sum_choose_two_mul_sub_one_mul_zpow (j * r) (j * s) n x z goldenRatio_ne_zero,
    two_mul_sum_choose_two_mul_sub_one_mul_zpow (j * r) (j * s) n x z goldenConj_ne_zero,
    show j * r + j * s = j * (r + s) by ring]

/-- Two-variable odd-index binomial Lucas summation identity over `ℝ`: for all integers `j, r, s`,
nonnegative `n : ℕ`, and reals `x, z`,
`2 * ∑ k ∈ Icc 1 ((n + 1) / 2), n.choose (2 * k - 1) * x ^ (n + 1 - 2 * k) * z ^ (2 * k - 1) *
  L_{j(2rk + s)}` equals the sum of shifted binomial powers at `φ` and `ψ`. -/
theorem two_mul_sum_choose_two_mul_sub_one_intLucas (j r s : ℤ) (n : ℕ) (x z : ℝ) :
    2 * ∑ k ∈ Finset.Icc 1 ((n + 1) / 2),
        (n.choose (2 * k - 1) : ℝ) * x ^ (n + 1 - 2 * k) * z ^ (2 * k - 1) *
          (Int.lucas (j * (2 * r * (k : ℤ) + s)) : ℝ) =
      φ ^ (j * (r + s)) * ((x + φ ^ (j * r) * z) ^ n - (x - φ ^ (j * r) * z) ^ n) +
        ψ ^ (j * (r + s)) * ((x + ψ ^ (j * r) * z) ^ n - (x - ψ ^ (j * r) * z) ^ n) := by
  have hterm : ∀ k ∈ Finset.Icc 1 ((n + 1) / 2),
      (n.choose (2 * k - 1) : ℝ) * x ^ (n + 1 - 2 * k) * z ^ (2 * k - 1) *
        (Int.lucas (j * (2 * r * (k : ℤ) + s)) : ℝ) =
      (n.choose (2 * k - 1) : ℝ) * x ^ (n + 1 - 2 * k) * z ^ (2 * k - 1) *
        φ ^ (j * r * (2 * (k : ℤ)) + j * s) +
      (n.choose (2 * k - 1) : ℝ) * x ^ (n + 1 - 2 * k) * z ^ (2 * k - 1) *
        ψ ^ (j * r * (2 * (k : ℤ)) + j * s) := by
    intro k _
    rw [coe_intLucas_eq', show j * (2 * r * (k : ℤ) + s) = j * r * (2 * (k : ℤ)) + j * s by ring]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, mul_add,
    two_mul_sum_choose_two_mul_sub_one_mul_zpow (j * r) (j * s) n x z goldenRatio_ne_zero,
    two_mul_sum_choose_two_mul_sub_one_mul_zpow (j * r) (j * s) n x z goldenConj_ne_zero,
    show j * r + j * s = j * (r + s) by ring]

/-! ### Section 4: Integer-valued odd-index sums of `F_{2k + s}` and `L_{2k + s}` -/

private lemma goldenRatio_one_add_mul_pow_sub_pow (n : ℕ) (s : ℤ) :
    φ ^ (1 + s) * ((1 + φ) ^ n - (1 - φ) ^ n) =
      φ ^ (2 * (n : ℤ) + s + 1) - (-1 : ℝ) ^ (s + 1) * ψ ^ ((n : ℤ) - s - 1) := by
  have h1 : 1 - φ = ψ := by linarith [goldenRatio_add_goldenConj]
  have hφn : φ ^ (1 + s) * (φ ^ 2) ^ n = φ ^ (2 * (n : ℤ) + s + 1) := by
    rw [← pow_mul, ← zpow_natCast, ← zpow_add₀ goldenRatio_ne_zero]
    congr 1
    push_cast
    ring
  have hψn : φ ^ (1 + s) * ψ ^ n = (-1 : ℝ) ^ (s + 1) * ψ ^ ((n : ℤ) - s - 1) := by
    calc
      φ ^ (1 + s) * ψ ^ n
        = φ ^ (s + 1) * (ψ ^ (s + 1) * ψ ^ ((n : ℤ) - s - 1)) := by
          rw [← zpow_natCast, ← zpow_add₀ goldenConj_ne_zero, show 1 + s = s + 1 by ring,
            show s + 1 + ((n : ℤ) - s - 1) = (n : ℤ) by ring]
      _ = (φ * ψ) ^ (s + 1) * ψ ^ ((n : ℤ) - s - 1) := by rw [mul_zpow]; ring
      _ = (-1 : ℝ) ^ (s + 1) * ψ ^ ((n : ℤ) - s - 1) := by rw [goldenRatio_mul_goldenConj]
  rw [one_add_goldenRatio, h1, mul_sub, hφn, hψn]

private lemma goldenConj_one_add_mul_pow_sub_pow (n : ℕ) (s : ℤ) :
    ψ ^ (1 + s) * ((1 + ψ) ^ n - (1 - ψ) ^ n) =
      ψ ^ (2 * (n : ℤ) + s + 1) - (-1 : ℝ) ^ (s + 1) * φ ^ ((n : ℤ) - s - 1) := by
  have h1 : 1 - ψ = φ := by linarith [goldenRatio_add_goldenConj]
  have hψn : ψ ^ (1 + s) * (ψ ^ 2) ^ n = ψ ^ (2 * (n : ℤ) + s + 1) := by
    rw [← pow_mul, ← zpow_natCast, ← zpow_add₀ goldenConj_ne_zero]
    congr 1
    push_cast
    ring
  have hφn : ψ ^ (1 + s) * φ ^ n = (-1 : ℝ) ^ (s + 1) * φ ^ ((n : ℤ) - s - 1) := by
    calc
      ψ ^ (1 + s) * φ ^ n
        = ψ ^ (s + 1) * (φ ^ (s + 1) * φ ^ ((n : ℤ) - s - 1)) := by
          rw [← zpow_natCast, ← zpow_add₀ goldenRatio_ne_zero, show 1 + s = s + 1 by ring,
            show s + 1 + ((n : ℤ) - s - 1) = (n : ℤ) by ring]
      _ = (φ * ψ) ^ (s + 1) * φ ^ ((n : ℤ) - s - 1) := by rw [mul_zpow]; ring
      _ = (-1 : ℝ) ^ (s + 1) * φ ^ ((n : ℤ) - s - 1) := by rw [goldenRatio_mul_goldenConj]
  rw [one_add_goldenConj, h1, mul_sub, hψn, hφn]

/-- Odd-index binomial Fibonacci sum over `ℤ`:
`2 * ∑ k ∈ Icc 1 ((n + 1) / 2), n.choose (2 * k - 1) * F_{2k + s} =
  F_{2n + s + 1} - (-1)^s F_{n - s - 1}`. -/
theorem two_mul_sum_choose_two_mul_sub_one_intFib_two_mul_add (n : ℕ) (s : ℤ) :
    2 * ∑ k ∈ Finset.Icc 1 ((n + 1) / 2),
        (n.choose (2 * k - 1) : ℤ) * Int.fib (2 * (k : ℤ) + s) =
      Int.fib (2 * (n : ℤ) + s + 1) - (s.negOnePow : ℤ) * Int.fib ((n : ℤ) - s - 1) := by
  have h5 : (√5 : ℝ) ≠ 0 := by positivity
  have hne : (-1 : ℝ) ≠ 0 := by norm_num
  have hbase := sqrt_five_mul_sum_choose_two_mul_sub_one_intFib 1 1 s n 1 1
  simp only [one_mul, mul_one, one_pow, zpow_one] at hbase
  rw [goldenRatio_one_add_mul_pow_sub_pow, goldenConj_one_add_mul_pow_sub_pow] at hbase
  have hreal :
      2 * ∑ k ∈ Finset.Icc 1 ((n + 1) / 2),
          (n.choose (2 * k - 1) : ℝ) * (Int.fib (2 * (k : ℤ) + s) : ℝ) =
        (Int.fib (2 * (n : ℤ) + s + 1) : ℝ) -
          (-1 : ℝ) ^ s * (Int.fib ((n : ℤ) - s - 1) : ℝ) := by
    apply mul_left_cancel₀ h5
    rw [show √5 * (2 * ∑ k ∈ Finset.Icc 1 ((n + 1) / 2),
          (n.choose (2 * k - 1) : ℝ) * (Int.fib (2 * (k : ℤ) + s) : ℝ)) =
        2 * √5 * ∑ k ∈ Finset.Icc 1 ((n + 1) / 2),
          (n.choose (2 * k - 1) : ℝ) * (Int.fib (2 * (k : ℤ) + s) : ℝ) by ring,
      hbase, coe_intFib_eq (2 * (n : ℤ) + s + 1), coe_intFib_eq ((n : ℤ) - s - 1),
      zpow_add_one₀ hne]
    have ha := mul_div_cancel₀ (φ ^ (2 * (n : ℤ) + s + 1) - ψ ^ (2 * (n : ℤ) + s + 1)) h5
    have hb := mul_div_cancel₀ (φ ^ ((n : ℤ) - s - 1) - ψ ^ ((n : ℤ) - s - 1)) h5
    linear_combination -ha + (-1 : ℝ) ^ s * hb
  apply Int.cast_injective (α := ℝ)
  push_cast
  rw [Int.coe_negOnePow_zpow]
  exact hreal

/-- Odd-index binomial Lucas sum over `ℤ`:
`2 * ∑ k ∈ Icc 1 ((n + 1) / 2), n.choose (2 * k - 1) * L_{2k + s} =
  L_{2n + s + 1} + (-1)^s L_{n - s - 1}`. -/
theorem two_mul_sum_choose_two_mul_sub_one_intLucas_two_mul_add (n : ℕ) (s : ℤ) :
    2 * ∑ k ∈ Finset.Icc 1 ((n + 1) / 2),
        (n.choose (2 * k - 1) : ℤ) * Int.lucas (2 * (k : ℤ) + s) =
      Int.lucas (2 * (n : ℤ) + s + 1) + (s.negOnePow : ℤ) * Int.lucas ((n : ℤ) - s - 1) := by
  have hne : (-1 : ℝ) ≠ 0 := by norm_num
  have hbase := two_mul_sum_choose_two_mul_sub_one_intLucas 1 1 s n 1 1
  simp only [one_mul, mul_one, one_pow, zpow_one] at hbase
  rw [goldenRatio_one_add_mul_pow_sub_pow, goldenConj_one_add_mul_pow_sub_pow] at hbase
  have hreal :
      2 * ∑ k ∈ Finset.Icc 1 ((n + 1) / 2),
          (n.choose (2 * k - 1) : ℝ) * (Int.lucas (2 * (k : ℤ) + s) : ℝ) =
        (Int.lucas (2 * (n : ℤ) + s + 1) : ℝ) +
          (-1 : ℝ) ^ s * (Int.lucas ((n : ℤ) - s - 1) : ℝ) := by
    rw [hbase, coe_intLucas_eq' (2 * (n : ℤ) + s + 1), coe_intLucas_eq' ((n : ℤ) - s - 1),
      zpow_add_one₀ hne]
    ring
  apply Int.cast_injective (α := ℝ)
  push_cast
  rw [Int.coe_negOnePow_zpow]
  exact hreal

private lemma negOnePow_eq_neg_add_add_one_of_even {n : ℕ} (hn : Even n) (s : ℤ) :
    (s.negOnePow : ℤ) = -(((n : ℤ) + s + 1).negOnePow : ℤ) := by
  have hne : Even (n : ℤ) := (Int.even_natCast (n := n)).mpr hn
  have h : ((n : ℤ) + s + 1).negOnePow = ((n : ℤ) + (1 + s)).negOnePow := by ring_nf
  rw [h, Int.negOnePow_add, Int.negOnePow_add, Int.negOnePow_even _ hne, Int.negOnePow_one]
  simp

private lemma negOnePow_eq_add_add_one_of_odd {n : ℕ} (hn : Odd n) (s : ℤ) :
    (s.negOnePow : ℤ) = (((n : ℤ) + s + 1).negOnePow : ℤ) := by
  have hno : Odd (n : ℤ) := (Int.odd_natCast (n := n)).mpr hn
  have h : ((n : ℤ) + s + 1).negOnePow = ((n : ℤ) + (1 + s)).negOnePow := by ring_nf
  rw [h, Int.negOnePow_add, Int.negOnePow_add, Int.negOnePow_odd _ hno, Int.negOnePow_one]
  simp

/-- Even-parameter (`2 * n`) parity-split corollary for `2 * ∑ C(2n, 2k - 1) F_{2k + s}`:
equals `L_{n + s + 1} F_{3n}` when `n` is even and `F_{n + s + 1} L_{3n}` when `n` is odd. -/
theorem two_mul_sum_choose_two_mul_sub_one_even_intFib_two_mul_add (n : ℕ) (s : ℤ) :
    2 * ∑ k ∈ Finset.Icc 1 n,
        ((2 * n).choose (2 * k - 1) : ℤ) * Int.fib (2 * (k : ℤ) + s) =
      if Even n then Int.lucas ((n : ℤ) + s + 1) * Int.fib (3 * (n : ℤ))
      else Int.fib ((n : ℤ) + s + 1) * Int.lucas (3 * (n : ℤ)) := by
  have hbase := two_mul_sum_choose_two_mul_sub_one_intFib_two_mul_add (2 * n) s
  have hdiv : (2 * n + 1) / 2 = n := by omega
  rw [hdiv, show 2 * ((2 * n : ℕ) : ℤ) + s + 1 = 3 * (n : ℤ) + ((n : ℤ) + s + 1) by
        push_cast; ring,
    show ((2 * n : ℕ) : ℤ) - s - 1 = 3 * (n : ℤ) - ((n : ℤ) + s + 1) by push_cast; ring] at hbase
  rw [hbase]
  split_ifs with hn
  · rw [negOnePow_eq_neg_add_add_one_of_even hn s, neg_mul, sub_neg_eq_add]
    exact Int.fib_add_add_negOnePow_mul_fib_sub (3 * (n : ℤ)) ((n : ℤ) + s + 1)
  · rw [negOnePow_eq_add_add_one_of_odd (Nat.not_even_iff_odd.mp hn) s]
    exact Int.fib_add_sub_negOnePow_mul_fib_sub (3 * (n : ℤ)) ((n : ℤ) + s + 1)

/-- Even-parameter (`2 * n`) parity-split corollary for `2 * ∑ C(2n, 2k - 1) L_{2k + s}`:
equals `5 F_{n + s + 1} F_{3n}` when `n` is even and `L_{n + s + 1} L_{3n}` when `n` is odd. -/
theorem two_mul_sum_choose_two_mul_sub_one_even_intLucas_two_mul_add (n : ℕ) (s : ℤ) :
    2 * ∑ k ∈ Finset.Icc 1 n,
        ((2 * n).choose (2 * k - 1) : ℤ) * Int.lucas (2 * (k : ℤ) + s) =
      if Even n then 5 * Int.fib ((n : ℤ) + s + 1) * Int.fib (3 * (n : ℤ))
      else Int.lucas ((n : ℤ) + s + 1) * Int.lucas (3 * (n : ℤ)) := by
  have hbase := two_mul_sum_choose_two_mul_sub_one_intLucas_two_mul_add (2 * n) s
  have hdiv : (2 * n + 1) / 2 = n := by omega
  rw [hdiv, show 2 * ((2 * n : ℕ) : ℤ) + s + 1 = 3 * (n : ℤ) + ((n : ℤ) + s + 1) by
        push_cast; ring,
    show ((2 * n : ℕ) : ℤ) - s - 1 = 3 * (n : ℤ) - ((n : ℤ) + s + 1) by push_cast; ring] at hbase
  rw [hbase]
  split_ifs with hn
  · rw [negOnePow_eq_neg_add_add_one_of_even hn s, neg_mul, ← sub_eq_add_neg]
    exact Int.lucas_add_sub_negOnePow_mul_lucas_sub (3 * (n : ℤ)) ((n : ℤ) + s + 1)
  · rw [negOnePow_eq_add_add_one_of_odd (Nat.not_even_iff_odd.mp hn) s]
    exact Int.lucas_add_add_negOnePow_mul_lucas_sub (3 * (n : ℤ)) ((n : ℤ) + s + 1)

/-- Odd-parameter (`2 * n - 1`, `0 < n`) corollary for `2 * ∑ C(2n - 1, 2k - 1) F_{2k - 1}` over
`ℤ`: equals `F_{2n - 1} L_{n - 1} L_n` when `n` is odd and `5 F_{2n - 1} F_{n - 1} F_n` when `n`
is even. -/
theorem two_mul_sum_choose_two_mul_sub_one_odd_intFib_two_mul_sub_one
    {n : ℕ} (hn : 0 < n) :
    2 * ∑ k ∈ Finset.Icc 1 n,
        ((2 * n - 1).choose (2 * k - 1) : ℤ) * Int.fib (2 * (k : ℤ) - 1) =
      if Odd n then Int.fib (2 * (n : ℤ) - 1) * Int.lucas ((n : ℤ) - 1) * Int.lucas (n : ℤ)
      else 5 * Int.fib (2 * (n : ℤ) - 1) * Int.fib ((n : ℤ) - 1) * Int.fib (n : ℤ) := by
  have hbase := two_mul_sum_choose_two_mul_sub_one_intFib_two_mul_add (2 * n - 1) (-1)
  have hdiv : (2 * n - 1 + 1) / 2 = n := by omega
  have hcast : ((2 * n - 1 : ℕ) : ℤ) = 2 * (n : ℤ) - 1 := by omega
  have hneg1 : ((-1 : ℤ).negOnePow : ℤ) = -1 := by simp
  simp_rw [← sub_eq_add_neg] at hbase
  rw [hdiv, hcast, hneg1, show 2 * (2 * (n : ℤ) - 1) - 1 + 1 = 2 * (2 * (n : ℤ) - 1) by ring,
    show 2 * (n : ℤ) - 1 - (-1) - 1 = 2 * (n : ℤ) - 1 by ring, neg_one_mul, sub_neg_eq_add,
    Int.fib_two_mul_eq_fib_mul_lucas,
    show Int.fib (2 * (n : ℤ) - 1) * Int.lucas (2 * (n : ℤ) - 1) + Int.fib (2 * (n : ℤ) - 1) =
      Int.fib (2 * (n : ℤ) - 1) * (Int.lucas (2 * (n : ℤ) - 1) + 1) by ring] at hbase
  rw [hbase]
  split_ifs with ho
  · have he : Even ((n : ℤ) - 1) := ((Int.odd_natCast (n := n)).mpr ho).sub_odd odd_one
    have hv := Int.lucas_add_add_negOnePow_mul_lucas_sub (n : ℤ) ((n : ℤ) - 1)
    rw [show (n : ℤ) + ((n : ℤ) - 1) = 2 * (n : ℤ) - 1 by ring,
      show (n : ℤ) - ((n : ℤ) - 1) = 1 by ring, Int.lucas_one,
      Int.negOnePow_even _ he, Units.val_one, one_mul] at hv
    rw [hv]
    ring
  · have hno : Odd ((n : ℤ) - 1) :=
      ((Int.even_natCast (n := n)).mpr (Nat.not_odd_iff_even.mp ho)).sub_odd odd_one
    have hv := Int.lucas_add_sub_negOnePow_mul_lucas_sub (n : ℤ) ((n : ℤ) - 1)
    rw [show (n : ℤ) + ((n : ℤ) - 1) = 2 * (n : ℤ) - 1 by ring,
      show (n : ℤ) - ((n : ℤ) - 1) = 1 by ring, Int.lucas_one,
      Int.negOnePow_odd _ hno, Units.val_neg, Units.val_one, neg_one_mul,
      sub_neg_eq_add] at hv
    rw [hv]
    ring

/-- Odd-parameter (`2 * n - 1`, `0 < n`) corollary for `2 * ∑ C(2n - 1, 2k - 1) L_{2k - 1}` over
`ℤ`: equals `L_{4n - 2} - L_{2n - 1}`. -/
theorem two_mul_sum_choose_two_mul_sub_one_odd_intLucas_two_mul_sub_one
    {n : ℕ} (hn : 0 < n) :
    2 * ∑ k ∈ Finset.Icc 1 n,
        ((2 * n - 1).choose (2 * k - 1) : ℤ) * Int.lucas (2 * (k : ℤ) - 1) =
      Int.lucas (4 * (n : ℤ) - 2) - Int.lucas (2 * (n : ℤ) - 1) := by
  have hbase := two_mul_sum_choose_two_mul_sub_one_intLucas_two_mul_add (2 * n - 1) (-1)
  have hdiv : (2 * n - 1 + 1) / 2 = n := by omega
  have hcast : ((2 * n - 1 : ℕ) : ℤ) = 2 * (n : ℤ) - 1 := by omega
  have hneg1 : ((-1 : ℤ).negOnePow : ℤ) = -1 := by simp
  simp_rw [← sub_eq_add_neg] at hbase
  rw [hdiv, hcast, hneg1, show 2 * (2 * (n : ℤ) - 1) - 1 + 1 = 4 * (n : ℤ) - 2 by ring,
    show 2 * (n : ℤ) - 1 - (-1) - 1 = 2 * (n : ℤ) - 1 by ring, neg_one_mul,
    ← sub_eq_add_neg] at hbase
  exact hbase

/-- Half-scaled real form for odd parameters (`0 < n`):
`∑ k ∈ Icc 1 n, (2n - 1).choose (2k - 1) * F_{2k - 1}` equals `(1 / 2) F_{2n - 1} L_{n - 1} L_n`
when `n` is odd and `(5 / 2) F_{2n - 1} F_{n - 1} F_n` when `n` is even. -/
theorem sum_choose_two_mul_sub_one_odd_intFib_two_mul_sub_one_preview
    {n : ℕ} (hn : 0 < n) :
    ∑ k ∈ Finset.Icc 1 n,
        ((2 * n - 1).choose (2 * k - 1) : ℝ) * (Int.fib (2 * (k : ℤ) - 1) : ℝ) =
      if Odd n then
        (1 / 2 : ℝ) * (Int.fib (2 * (n : ℤ) - 1) : ℝ) *
          (Int.lucas ((n : ℤ) - 1) : ℝ) * (Int.lucas (n : ℤ) : ℝ)
      else
        (5 / 2 : ℝ) * (Int.fib (2 * (n : ℤ) - 1) : ℝ) *
          (Int.fib ((n : ℤ) - 1) : ℝ) * (Int.fib (n : ℤ) : ℝ) := by
  have hz := congrArg (Int.cast (R := ℝ))
    (two_mul_sum_choose_two_mul_sub_one_odd_intFib_two_mul_sub_one hn)
  push_cast at hz
  split_ifs with ho
  · simp only [ho, ↓reduceIte] at hz
    linarith
  · simp only [ho, ↓reduceIte] at hz
    linarith

/-- Half-scaled real form for odd parameters (`0 < n`):
`∑ k ∈ Icc 1 n, (2n - 1).choose (2k - 1) * L_{2k - 1} = (1 / 2) * (L_{4n - 2} - L_{2n - 1})`. -/
theorem sum_choose_two_mul_sub_one_odd_intLucas_two_mul_sub_one_preview
    {n : ℕ} (hn : 0 < n) :
    ∑ k ∈ Finset.Icc 1 n,
        ((2 * n - 1).choose (2 * k - 1) : ℝ) * (Int.lucas (2 * (k : ℤ) - 1) : ℝ) =
      (1 / 2 : ℝ) * ((Int.lucas (4 * (n : ℤ) - 2) : ℝ) - (Int.lucas (2 * (n : ℤ) - 1) : ℝ)) := by
  have hz := congrArg (Int.cast (R := ℝ))
    (two_mul_sum_choose_two_mul_sub_one_odd_intLucas_two_mul_sub_one hn)
  push_cast at hz
  linarith

/-! ### Section 4: Odd-index binomial sums of `F_{6k + s}` and `L_{6k + s}` -/

private lemma goldenRatio_three_add_mul_pow_sub_pow (n : ℕ) (s : ℤ) :
    φ ^ (3 + s) * ((1 + φ ^ 3) ^ n - (1 - φ ^ 3) ^ n) =
      (2 : ℝ) ^ n * (φ ^ (2 * (n : ℤ) + 3 + s) - (-1 : ℝ) ^ n * φ ^ ((n : ℤ) + 3 + s)) := by
  have h1 : (2 * φ ^ 2) ^ n = (2 : ℝ) ^ n * φ ^ (2 * (n : ℤ)) := by
    rw [mul_pow, ← pow_mul, ← zpow_natCast φ (2 * n), Nat.cast_mul, Nat.cast_ofNat]
  have h2 : (-2 * φ) ^ n = (2 : ℝ) ^ n * (-1 : ℝ) ^ n * φ ^ (n : ℤ) := by
    rw [show -2 * φ = 2 * (-1 : ℝ) * φ by ring, mul_pow, mul_pow, zpow_natCast]
  rw [one_add_goldenRatio_cubed, one_sub_goldenRatio_cubed, h1, h2, mul_sub]
  have ha : φ ^ (3 + s) * ((2 : ℝ) ^ n * φ ^ (2 * (n : ℤ))) =
      (2 : ℝ) ^ n * φ ^ (2 * (n : ℤ) + 3 + s) := by
    rw [show φ ^ (3 + s) * ((2 : ℝ) ^ n * φ ^ (2 * (n : ℤ))) =
        (2 : ℝ) ^ n * (φ ^ (3 + s) * φ ^ (2 * (n : ℤ))) by ring,
      ← zpow_add₀ goldenRatio_ne_zero, show 3 + s + 2 * (n : ℤ) = 2 * (n : ℤ) + 3 + s by ring]
  have hb : φ ^ (3 + s) * ((2 : ℝ) ^ n * (-1 : ℝ) ^ n * φ ^ (n : ℤ)) =
      (2 : ℝ) ^ n * ((-1 : ℝ) ^ n * φ ^ ((n : ℤ) + 3 + s)) := by
    rw [show φ ^ (3 + s) * ((2 : ℝ) ^ n * (-1 : ℝ) ^ n * φ ^ (n : ℤ)) =
        (2 : ℝ) ^ n * ((-1 : ℝ) ^ n * (φ ^ (3 + s) * φ ^ (n : ℤ))) by ring,
      ← zpow_add₀ goldenRatio_ne_zero, show 3 + s + (n : ℤ) = (n : ℤ) + 3 + s by ring]
  rw [ha, hb, mul_sub]

private lemma goldenConj_three_add_mul_pow_sub_pow (n : ℕ) (s : ℤ) :
    ψ ^ (3 + s) * ((1 + ψ ^ 3) ^ n - (1 - ψ ^ 3) ^ n) =
      (2 : ℝ) ^ n * (ψ ^ (2 * (n : ℤ) + 3 + s) - (-1 : ℝ) ^ n * ψ ^ ((n : ℤ) + 3 + s)) := by
  have h1 : (2 * ψ ^ 2) ^ n = (2 : ℝ) ^ n * ψ ^ (2 * (n : ℤ)) := by
    rw [mul_pow, ← pow_mul, ← zpow_natCast ψ (2 * n), Nat.cast_mul, Nat.cast_ofNat]
  have h2 : (-2 * ψ) ^ n = (2 : ℝ) ^ n * (-1 : ℝ) ^ n * ψ ^ (n : ℤ) := by
    rw [show -2 * ψ = 2 * (-1 : ℝ) * ψ by ring, mul_pow, mul_pow, zpow_natCast]
  rw [one_add_goldenConj_cubed, one_sub_goldenConj_cubed, h1, h2, mul_sub]
  have ha : ψ ^ (3 + s) * ((2 : ℝ) ^ n * ψ ^ (2 * (n : ℤ))) =
      (2 : ℝ) ^ n * ψ ^ (2 * (n : ℤ) + 3 + s) := by
    rw [show ψ ^ (3 + s) * ((2 : ℝ) ^ n * ψ ^ (2 * (n : ℤ))) =
        (2 : ℝ) ^ n * (ψ ^ (3 + s) * ψ ^ (2 * (n : ℤ))) by ring,
      ← zpow_add₀ goldenConj_ne_zero, show 3 + s + 2 * (n : ℤ) = 2 * (n : ℤ) + 3 + s by ring]
  have hb : ψ ^ (3 + s) * ((2 : ℝ) ^ n * (-1 : ℝ) ^ n * ψ ^ (n : ℤ)) =
      (2 : ℝ) ^ n * ((-1 : ℝ) ^ n * ψ ^ ((n : ℤ) + 3 + s)) := by
    rw [show ψ ^ (3 + s) * ((2 : ℝ) ^ n * (-1 : ℝ) ^ n * ψ ^ (n : ℤ)) =
        (2 : ℝ) ^ n * ((-1 : ℝ) ^ n * (ψ ^ (3 + s) * ψ ^ (n : ℤ))) by ring,
      ← zpow_add₀ goldenConj_ne_zero, show 3 + s + (n : ℤ) = (n : ℤ) + 3 + s by ring]
  rw [ha, hb, mul_sub]

private lemma two_mul_two_zpow_sub_one (n : ℕ) :
    (2 : ℝ) * (2 : ℝ) ^ ((n : ℤ) - 1) = (2 : ℝ) ^ n := by
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  rw [sub_eq_add_neg, zpow_add₀ h2, zpow_neg_one, zpow_natCast]
  ring

/-- Odd-index binomial Fibonacci sum with step `6`: for `n : ℕ` and `s : ℤ`,
`∑ k ∈ Icc 1 ((n + 1) / 2), n.choose (2 * k - 1) * F_{6k + s} =
  2 ^ (n - 1) * (F_{2n + 3 + s} - (-1) ^ n * F_{n + 3 + s})`. -/
theorem sum_choose_two_mul_sub_one_intFib_six_mul_add (n : ℕ) (s : ℤ) :
    ∑ k ∈ Finset.Icc 1 ((n + 1) / 2),
        (n.choose (2 * k - 1) : ℝ) * (Int.fib (6 * (k : ℤ) + s) : ℝ) =
      (2 : ℝ) ^ ((n : ℤ) - 1) *
        ((Int.fib (2 * (n : ℤ) + 3 + s) : ℝ) -
          (-1 : ℝ) ^ n * (Int.fib ((n : ℤ) + 3 + s) : ℝ)) := by
  have h5 : (√5 : ℝ) ≠ 0 := by positivity
  have h25 : (2 * √5 : ℝ) ≠ 0 := by positivity
  have hbase := sqrt_five_mul_sum_choose_two_mul_sub_one_intFib 1 3 s n 1 1
  simp only [one_mul, mul_one, one_pow] at hbase
  rw [show (φ ^ (3 : ℤ) : ℝ) = φ ^ 3 by norm_cast, show (ψ ^ (3 : ℤ) : ℝ) = ψ ^ 3 by norm_cast,
    goldenRatio_three_add_mul_pow_sub_pow, goldenConj_three_add_mul_pow_sub_pow] at hbase
  apply mul_left_cancel₀ h25
  rw [show 2 * √5 * ∑ k ∈ Finset.Icc 1 ((n + 1) / 2),
        (n.choose (2 * k - 1) : ℝ) * (Int.fib (6 * (k : ℤ) + s) : ℝ) =
      2 * √5 * ∑ k ∈ Finset.Icc 1 ((n + 1) / 2),
        (n.choose (2 * k - 1) : ℝ) * (Int.fib (2 * 3 * (k : ℤ) + s) : ℝ) by
      refine congrArg (2 * √5 * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
      rw [show 6 * (k : ℤ) + s = 2 * 3 * (k : ℤ) + s by ring],
    hbase, coe_intFib_eq (2 * (n : ℤ) + 3 + s), coe_intFib_eq ((n : ℤ) + 3 + s),
    ← two_mul_two_zpow_sub_one n]
  field_simp
  ring

/-- Odd-index binomial Lucas sum with step `6`: for `n : ℕ` and `s : ℤ`,
`∑ k ∈ Icc 1 ((n + 1) / 2), n.choose (2 * k - 1) * L_{6k + s} =
  2 ^ (n - 1) * (L_{2n + 3 + s} - (-1) ^ n * L_{n + 3 + s})`. -/
theorem sum_choose_two_mul_sub_one_intLucas_six_mul_add (n : ℕ) (s : ℤ) :
    ∑ k ∈ Finset.Icc 1 ((n + 1) / 2),
        (n.choose (2 * k - 1) : ℝ) * (Int.lucas (6 * (k : ℤ) + s) : ℝ) =
      (2 : ℝ) ^ ((n : ℤ) - 1) *
        ((Int.lucas (2 * (n : ℤ) + 3 + s) : ℝ) -
          (-1 : ℝ) ^ n * (Int.lucas ((n : ℤ) + 3 + s) : ℝ)) := by
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  have hbase := two_mul_sum_choose_two_mul_sub_one_intLucas 1 3 s n 1 1
  simp only [one_mul, mul_one, one_pow] at hbase
  rw [show (φ ^ (3 : ℤ) : ℝ) = φ ^ 3 by norm_cast, show (ψ ^ (3 : ℤ) : ℝ) = ψ ^ 3 by norm_cast,
    goldenRatio_three_add_mul_pow_sub_pow, goldenConj_three_add_mul_pow_sub_pow] at hbase
  apply mul_left_cancel₀ h2
  rw [show 2 * ∑ k ∈ Finset.Icc 1 ((n + 1) / 2),
        (n.choose (2 * k - 1) : ℝ) * (Int.lucas (6 * (k : ℤ) + s) : ℝ) =
      2 * ∑ k ∈ Finset.Icc 1 ((n + 1) / 2),
        (n.choose (2 * k - 1) : ℝ) * (Int.lucas (2 * 3 * (k : ℤ) + s) : ℝ) by
      refine congrArg (2 * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
      rw [show 6 * (k : ℤ) + s = 2 * 3 * (k : ℤ) + s by ring],
    hbase, coe_intLucas_eq' (2 * (n : ℤ) + 3 + s), coe_intLucas_eq' ((n : ℤ) + 3 + s),
    ← two_mul_two_zpow_sub_one n]
  ring

private lemma two_zpow_two_mul_sub_one_sub_one {n : ℕ} (hn : 0 < n) :
    (2 : ℝ) ^ (((2 * n - 1 : ℕ) : ℤ) - 1) = ((4 : ℤ) ^ (n - 1) : ℝ) := by
  have hexp : ((2 * n - 1 : ℕ) : ℤ) - 1 = ((2 * (n - 1) : ℕ) : ℤ) := by omega
  rw [hexp, zpow_natCast, pow_mul]
  norm_num

/-- Odd-parameter (`2 * n - 1`, `0 < n`) integer corollary for `∑ C(2n - 1, 2k - 1) F_{6k + s}`:
equals `4 ^ (n - 1) * (F_{4n + 1 + s} + F_{2n + 2 + s})`. -/
theorem sum_choose_two_mul_sub_one_odd_intFib_six_mul_add
    {n : ℕ} (hn : 0 < n) (s : ℤ) :
    ∑ k ∈ Finset.Icc 1 n,
        ((2 * n - 1).choose (2 * k - 1) : ℤ) * Int.fib (6 * (k : ℤ) + s) =
      4 ^ (n - 1) * (Int.fib (4 * (n : ℤ) + 1 + s) + Int.fib (2 * (n : ℤ) + 2 + s)) := by
  have hbase := sum_choose_two_mul_sub_one_intFib_six_mul_add (2 * n - 1) s
  have hdiv : (2 * n - 1 + 1) / 2 = n := by omega
  have hodd : Odd (2 * n - 1) := ⟨n - 1, by omega⟩
  have hcast : ((2 * n - 1 : ℕ) : ℤ) = 2 * (n : ℤ) - 1 := by omega
  rw [hdiv, two_zpow_two_mul_sub_one_sub_one hn, hodd.neg_one_pow, hcast,
    show 2 * (2 * (n : ℤ) - 1) + 3 + s = 4 * (n : ℤ) + 1 + s by ring,
    show 2 * (n : ℤ) - 1 + 3 + s = 2 * (n : ℤ) + 2 + s by ring,
    neg_one_mul, sub_neg_eq_add] at hbase
  apply Int.cast_injective (α := ℝ)
  push_cast
  exact hbase

/-- Odd-parameter (`2 * n - 1`, `0 < n`) integer corollary for `∑ C(2n - 1, 2k - 1) L_{6k + s}`:
equals `4 ^ (n - 1) * (L_{4n + 1 + s} + L_{2n + 2 + s})`. -/
theorem sum_choose_two_mul_sub_one_odd_intLucas_six_mul_add
    {n : ℕ} (hn : 0 < n) (s : ℤ) :
    ∑ k ∈ Finset.Icc 1 n,
        ((2 * n - 1).choose (2 * k - 1) : ℤ) * Int.lucas (6 * (k : ℤ) + s) =
      4 ^ (n - 1) * (Int.lucas (4 * (n : ℤ) + 1 + s) + Int.lucas (2 * (n : ℤ) + 2 + s)) := by
  have hbase := sum_choose_two_mul_sub_one_intLucas_six_mul_add (2 * n - 1) s
  have hdiv : (2 * n - 1 + 1) / 2 = n := by omega
  have hodd : Odd (2 * n - 1) := ⟨n - 1, by omega⟩
  have hcast : ((2 * n - 1 : ℕ) : ℤ) = 2 * (n : ℤ) - 1 := by omega
  rw [hdiv, two_zpow_two_mul_sub_one_sub_one hn, hodd.neg_one_pow, hcast,
    show 2 * (2 * (n : ℤ) - 1) + 3 + s = 4 * (n : ℤ) + 1 + s by ring,
    show 2 * (n : ℤ) - 1 + 3 + s = 2 * (n : ℤ) + 2 + s by ring,
    neg_one_mul, sub_neg_eq_add] at hbase
  apply Int.cast_injective (α := ℝ)
  push_cast
  exact hbase

end Papers.arxiv_2210_12159
