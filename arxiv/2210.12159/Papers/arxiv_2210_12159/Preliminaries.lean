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
public import Mathlib.Analysis.Complex.Basic
public import PaperLib.Data.Int.LucasBinetExt

/-!
# Preliminaries and Required Identities for Binomial Fibonacci and Lucas Sums

This module formalizes Section 1 (Introduction) and Section 2 (Required identities) of
Kunle Adegoke, Robert Frontczak, and Taras Goy, *New binomial Fibonacci sums*
(`arXiv:2210.12159v1`).

Building on Mathlib's integer-indexed Fibonacci sequence `Int.fib`, golden ratio `φ`
(`Real.goldenRatio`), and golden conjugate `ψ` (`Real.goldenConj`), together with the
integer-indexed companion Lucas sequence `Int.lucas` and the Binet, Vajda, and Hoggatt
identities from `PaperLib.Data.Int.Lucas` and `PaperLib.Data.Int.LucasBinet`, we formalize:
- the quotient form `(Int.fib j : ℝ) = (φ ^ j - ψ ^ j) / (φ - ψ)` of Binet's formula;
- Adegoke's weighted power-sum and convergent Laurent/power-series identities linking Fibonacci and
  Lucas sums `∑ g(k) z^{f(k)} F_{j f(k)}` and `∑ g(k) z^{f(k)} L_{j f(k)}` over real and complex
  arguments `z` to shifted evaluations at `φ ^ j * z` and `ψ ^ j * z`;
- all eight same-parity specializations of Vajda's addition–subtraction formulas for `F_u ± F_v` and
  `L_u ± L_v` when `Even (u - v)`;
- Adegoke's parity-split identities for `1 ± (-1)^p φ^{2q}` and their unsplit Binet consequences
  `(-1)^q ± φ^{2q}` and `(-1)^q ± ψ^{2q}` (together with the repaired factor `Int.fib q` in the
  conjugate difference identity and a counterexample refuting its omission);
- the thirty new evaluation identities (complementing Mathlib's `Real.one_sub_goldenConj`
  and `Real.one_sub_goldenRatio`) relating low powers of `φ`, `ψ`, and `√5`, plus general
  commutative-ring binomial parity-bisection identities `(x + y)^n ± (x - y)^n`.

## Main declarations

* `Papers.arxiv_2210_12159.coe_intFib_eq_div_sub`: Binet's formula in quotient form.
* `Papers.arxiv_2210_12159.real_sqrt_five_mul_sum_Icc_zpow_mul_intFib`,
  `Papers.arxiv_2210_12159.real_sum_Icc_zpow_mul_intLucas`,
  `Papers.arxiv_2210_12159.complex_sqrt_five_mul_sum_Icc_zpow_mul_intFib`,
  `Papers.arxiv_2210_12159.complex_sum_Icc_zpow_mul_intLucas`,
  `Papers.arxiv_2210_12159.real_sqrt_five_mul_tsum_zpow_mul_intFib`,
  `Papers.arxiv_2210_12159.real_tsum_zpow_mul_intLucas`,
  `Papers.arxiv_2210_12159.complex_sqrt_five_mul_tsum_zpow_mul_intFib`,
  `Papers.arxiv_2210_12159.complex_tsum_zpow_mul_intLucas`: Adegoke's Lemma 1 over `ℝ` and `ℂ`.
* `Papers.arxiv_2210_12159.fib_add_negOnePow_sub_div_two_mul_fib`,
  `Papers.arxiv_2210_12159.fib_sub_negOnePow_sub_div_two_mul_fib`,
  `Papers.arxiv_2210_12159.lucas_add_negOnePow_sub_div_two_mul_lucas`,
  `Papers.arxiv_2210_12159.lucas_sub_negOnePow_sub_div_two_mul_lucas`,
  `Papers.arxiv_2210_12159.fib_add_fib_of_even_sub`,
  `Papers.arxiv_2210_12159.fib_sub_fib_of_even_sub`,
  `Papers.arxiv_2210_12159.lucas_add_lucas_of_even_sub`,
  `Papers.arxiv_2210_12159.lucas_sub_lucas_of_even_sub`: same-parity Vajda identities.
* `Papers.arxiv_2210_12159.one_add_neg_one_zpow_mul_goldenRatio_two_mul`,
  `Papers.arxiv_2210_12159.one_sub_neg_one_zpow_mul_goldenRatio_two_mul`,
  `Papers.arxiv_2210_12159.neg_one_zpow_add_goldenRatio_two_mul`,
  `Papers.arxiv_2210_12159.neg_one_zpow_sub_goldenRatio_two_mul`,
  `Papers.arxiv_2210_12159.neg_one_zpow_add_goldenConj_two_mul`,
  `Papers.arxiv_2210_12159.neg_one_zpow_sub_goldenConj_two_mul`,
  `Papers.arxiv_2210_12159.neg_one_zpow_sub_goldenConj_two_mul_printed_counterexample`:
  Lemmas 3 and 4 plus printed counterexample.
* `Papers.arxiv_2210_12159.one_add_goldenRatio`, `one_add_goldenConj`,
  `one_sub_goldenRatio_cubed`, `one_sub_goldenConj_cubed`, `one_add_goldenRatio_cubed`,
  `one_add_goldenConj_cubed`, `one_sub_two_mul_goldenRatio`, `one_sub_two_mul_goldenConj`,
  `one_add_two_mul_goldenRatio`, `one_add_two_mul_goldenConj`, `two_sub_goldenRatio`,
  `two_sub_goldenConj`, `two_add_goldenRatio`, `two_add_goldenConj`,
  `one_sub_goldenRatio_cubed_mul_sqrt_five`, `one_sub_goldenConj_cubed_mul_sqrt_five`,
  `one_add_goldenRatio_cubed_mul_sqrt_five`, `one_add_goldenConj_cubed_mul_sqrt_five`,
  `sqrt_five_sub_goldenRatio_cubed`, `sqrt_five_sub_goldenConj_cubed`,
  `sqrt_five_add_goldenRatio_cubed`, `sqrt_five_add_goldenConj_cubed`,
  `three_sub_goldenRatio_cubed`, `three_sub_goldenConj_cubed`, `three_add_goldenRatio_cubed`,
  `three_add_goldenConj_cubed`, `one_sub_three_mul_goldenRatio_cubed`,
  `one_sub_three_mul_goldenConj_cubed`, `one_add_three_mul_goldenRatio_cubed`,
  `one_add_three_mul_goldenConj_cubed`: low-degree `φ`, `ψ`, `√5` evaluation laws.
* `Papers.arxiv_2210_12159.two_mul_sum_choose_two_mul_eq_add_pow_add_sub_pow`,
  `Papers.arxiv_2210_12159.two_mul_sum_choose_two_mul_sub_one_eq_add_pow_sub_sub_pow`:
  binomial even/odd bisection identities over arbitrary commutative rings.

## Source correspondence

From `main.tex` (`arXiv:2210.12159v1`):
* **Section 1, recurrences and reflection laws** (lines 88–98): `Int.fib_add_two`, `Int.fib_zero`,
  `Int.fib_one`, `Int.fib_neg`, `Int.coe_fib_neg_zpow`, `Int.lucas_add_two`, `Int.lucas_zero`,
  `Int.lucas_one`, `Int.lucas_neg_eq_negOnePow_mul`, `Int.coe_lucas_neg`, `Real.inv_goldenRatio`,
  `Real.goldenRatio_mul_goldenConj`, `Real.goldenRatio_add_goldenConj`.
* **Section 1, Equation (1)** (`\label{binet}`, lines 99–101): `coe_intFib_eq_div_sub`,
  `Real.coe_intFib_eq`, `Real.coe_intLucas_eq`.
* **Section 2, Lemma 1** (`\label{eq.y4g4no6}`, lines 130–139):
  `real_sqrt_five_mul_sum_Icc_zpow_mul_intFib`, `real_sum_Icc_zpow_mul_intLucas`,
  `complex_sqrt_five_mul_sum_Icc_zpow_mul_intFib`, `complex_sum_Icc_zpow_mul_intLucas`,
  `real_sqrt_five_mul_tsum_zpow_mul_intFib`, `real_tsum_zpow_mul_intLucas`,
  `complex_sqrt_five_mul_tsum_zpow_mul_intFib`, `complex_tsum_zpow_mul_intLucas`.
* **Section 2, Lemma 2** (`\label{lem.crcmndb}`,
  lines 140–146): imported from `PaperLib.Data.Int.LucasBinet` as
  `Int.fib_add_add_negOnePow_mul_fib_sub`, `Int.fib_add_sub_negOnePow_mul_fib_sub`,
  `Int.lucas_add_add_negOnePow_mul_lucas_sub`, `Int.lucas_add_sub_negOnePow_mul_lucas_sub`.
* **Section 2, same-parity Vajda identities** (lines 148–171):
  `fib_add_negOnePow_sub_div_two_mul_fib`, `fib_sub_negOnePow_sub_div_two_mul_fib`,
  `lucas_add_negOnePow_sub_div_two_mul_lucas`, `lucas_sub_negOnePow_sub_div_two_mul_lucas`,
  `fib_add_fib_of_even_sub`, `fib_sub_fib_of_even_sub`,
  `lucas_add_lucas_of_even_sub`, `lucas_sub_lucas_of_even_sub`.
* **Section 2, Lemma 3** (`\label{lem.dgcin1i}`,
  lines 172–188): `one_add_neg_one_zpow_mul_goldenRatio_two_mul`,
  `one_sub_neg_one_zpow_mul_goldenRatio_two_mul`.
* **Section 2, Lemma 4** (`\label{eq.u9uuagc}`, lines 191–196):
  `neg_one_zpow_add_goldenRatio_two_mul`, `neg_one_zpow_sub_goldenRatio_two_mul`,
  `neg_one_zpow_add_goldenConj_two_mul`, `neg_one_zpow_sub_goldenConj_two_mul` (repaired;
  printed omission refuted by `neg_one_zpow_sub_goldenConj_two_mul_printed_counterexample`).
* **Section 2, Lemma 5** (`\label{lem.ydalnfx}`, lines 197–204): imported from
  `PaperLib.Data.Int.LucasBinet` as `Real.intLucas_add_sub_mul_goldenRatio_zpow`,
  `Real.intLucas_add_sub_mul_goldenConj_zpow`, `Real.intFib_add_sub_mul_goldenRatio_zpow`,
  `Real.intFib_add_sub_mul_goldenConj_zpow`.
* **Section 2, Lemma 6** (`\label{lem.h02mtu1}`, `\label{eq.uorwakj}`–`\label{eq.lapedpo}`,
  lines 205–225): `Real.one_sub_goldenConj`, `Real.one_sub_goldenRatio` (from Mathlib), together
  with `one_add_goldenRatio`, `one_add_goldenConj`, `one_sub_goldenRatio_cubed`,
  `one_sub_goldenConj_cubed`, `one_add_goldenRatio_cubed`, `one_add_goldenConj_cubed`,
  `one_sub_two_mul_goldenRatio`, `one_sub_two_mul_goldenConj`, `one_add_two_mul_goldenRatio`,
  `one_add_two_mul_goldenConj`, `two_sub_goldenRatio`, `two_sub_goldenConj`,
  `two_add_goldenRatio`, `two_add_goldenConj`, `one_sub_goldenRatio_cubed_mul_sqrt_five`,
  `one_sub_goldenConj_cubed_mul_sqrt_five`, `one_add_goldenRatio_cubed_mul_sqrt_five`,
  `one_add_goldenConj_cubed_mul_sqrt_five`, `sqrt_five_sub_goldenRatio_cubed`,
  `sqrt_five_sub_goldenConj_cubed`, `sqrt_five_add_goldenRatio_cubed`,
  `sqrt_five_add_goldenConj_cubed`, `three_sub_goldenRatio_cubed`,
  `three_sub_goldenConj_cubed`, `three_add_goldenRatio_cubed`, `three_add_goldenConj_cubed`,
  `one_sub_three_mul_goldenRatio_cubed`, `one_sub_three_mul_goldenConj_cubed`,
  `one_add_three_mul_goldenRatio_cubed`, and `one_add_three_mul_goldenConj_cubed`.

## Formalization Notes

* **Section 2, Lemma 4, second identity of `\label{eq.syrjcay}`** (`main.tex`, line 194,
  `arXiv:2210.12159v1`): The printed equation `(-1)^q - β^{2q} = √5 β^q` omits the factor `F_q`
  on the right-hand side. The exact identity for all `q : ℤ` is
  `(-1)^q - ψ^{2q} = √5 * ψ^q * Int.fib q` (`neg_one_zpow_sub_goldenConj_two_mul`), and the
  unedited formula fails at `q = 3` (`neg_one_zpow_sub_goldenConj_two_mul_printed_counterexample`).
-/

public section

namespace Papers.arxiv_2210_12159

open Real Complex
open scoped goldenRatio

noncomputable section

/-! ### Section 1 and Section 2, Lemma 1: Quotient Binet and weighted power-sum identities -/

/-- **Binet's formula in quotient form**: for every integer `j`,
`(Int.fib j : ℝ) = (φ ^ j - ψ ^ j) / (φ - ψ)`. -/
theorem coe_intFib_eq_div_sub (j : ℤ) : (Int.fib j : ℝ) = (φ ^ j - ψ ^ j) / (φ - ψ) := by
  rw [goldenRatio_sub_goldenConj, coe_intFib_eq]

private lemma real_sqrt_five_mul_zpow_mul_intFib_term (j m : ℤ) (c z : ℝ) :
    √5 * (c * z ^ m * (Int.fib (j * m) : ℝ)) =
      c * (φ ^ j * z) ^ m - c * (ψ ^ j * z) ^ m := by
  have h5 : (√5 : ℝ) ≠ 0 := by positivity
  rw [coe_intFib_eq, mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul]
  calc
    √5 * (c * z ^ m * ((φ ^ (j * m) - ψ ^ (j * m)) / √5))
      = c * z ^ m * (√5 * ((φ ^ (j * m) - ψ ^ (j * m)) / √5)) := by ring
    _ = c * z ^ m * (φ ^ (j * m) - ψ ^ (j * m)) := by rw [mul_div_cancel₀ _ h5]
    _ = c * (φ ^ (j * m) * z ^ m) - c * (ψ ^ (j * m) * z ^ m) := by ring

private lemma real_zpow_mul_intLucas_term (j m : ℤ) (c z : ℝ) :
    c * z ^ m * (Int.lucas (j * m) : ℝ) =
      c * (φ ^ j * z) ^ m + c * (ψ ^ j * z) ^ m := by
  rw [coe_intLucas_eq', mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul]
  ring

/-- Over `ℝ`, multiplying a finite integer-interval sum `∑ k ∈ Finset.Icc c₁ c₂, g k * z ^ f k`
termwise by `Int.fib (j * f k)` and scaling by `√5` produces the difference between the
evaluations at `φ ^ j * z` and `ψ ^ j * z`. -/
theorem real_sqrt_five_mul_sum_Icc_zpow_mul_intFib (c₁ c₂ j : ℤ) (f : ℤ → ℤ) (g : ℤ → ℝ)
    (z : ℝ) :
    √5 * ∑ k ∈ Finset.Icc c₁ c₂, g k * z ^ f k * (Int.fib (j * f k) : ℝ) =
      (∑ k ∈ Finset.Icc c₁ c₂, g k * (φ ^ j * z) ^ f k) -
        ∑ k ∈ Finset.Icc c₁ c₂, g k * (ψ ^ j * z) ^ f k := by
  rw [Finset.mul_sum]
  simp_rw [real_sqrt_five_mul_zpow_mul_intFib_term, Finset.sum_sub_distrib]

/-- Over `ℝ`, multiplying a finite integer-interval sum `∑ k ∈ Finset.Icc c₁ c₂, g k * z ^ f k`
termwise by `Int.lucas (j * f k)` produces the sum of the evaluations at `φ ^ j * z` and
`ψ ^ j * z`. -/
theorem real_sum_Icc_zpow_mul_intLucas (c₁ c₂ j : ℤ) (f : ℤ → ℤ) (g : ℤ → ℝ) (z : ℝ) :
    ∑ k ∈ Finset.Icc c₁ c₂, g k * z ^ f k * (Int.lucas (j * f k) : ℝ) =
      (∑ k ∈ Finset.Icc c₁ c₂, g k * (φ ^ j * z) ^ f k) +
        ∑ k ∈ Finset.Icc c₁ c₂, g k * (ψ ^ j * z) ^ f k := by
  simp_rw [real_zpow_mul_intLucas_term, Finset.sum_add_distrib]

/-- Over `ℝ`, for any two-sided `ℤ`-indexed series whose evaluations at `φ ^ j * z` and `ψ ^ j * z`
are summable, scaling the `Int.fib (j * f k)`-weighted series by `√5` equals the difference of
those two `tsum` evaluations. -/
theorem real_sqrt_five_mul_tsum_zpow_mul_intFib (j : ℤ) (f : ℤ → ℤ) (g : ℤ → ℝ) (z : ℝ)
    (hφ : Summable fun k : ℤ ↦ g k * (φ ^ j * z) ^ f k)
    (hψ : Summable fun k : ℤ ↦ g k * (ψ ^ j * z) ^ f k) :
    √5 * (∑' k : ℤ, g k * z ^ f k * (Int.fib (j * f k) : ℝ)) =
      (∑' k : ℤ, g k * (φ ^ j * z) ^ f k) - ∑' k : ℤ, g k * (ψ ^ j * z) ^ f k := by
  have h5 : (√5 : ℝ) ≠ 0 := by positivity
  have hdiff : HasSum (fun k : ℤ ↦ √5 * (g k * z ^ f k * (Int.fib (j * f k) : ℝ)))
      ((∑' k : ℤ, g k * (φ ^ j * z) ^ f k) - ∑' k : ℤ, g k * (ψ ^ j * z) ^ f k) := by
    simpa only [real_sqrt_five_mul_zpow_mul_intFib_term] using hφ.hasSum.sub hψ.hasSum
  have hlhs : HasSum (fun k : ℤ ↦ g k * z ^ f k * (Int.fib (j * f k) : ℝ))
      ((√5)⁻¹ * ((∑' k : ℤ, g k * (φ ^ j * z) ^ f k) - ∑' k : ℤ, g k * (ψ ^ j * z) ^ f k)) := by
    simpa [inv_mul_cancel_left₀ h5] using hdiff.mul_left (√5)⁻¹
  rw [hlhs.tsum_eq, mul_inv_cancel_left₀ h5]

/-- Over `ℝ`, for any two-sided `ℤ`-indexed series whose evaluations at `φ ^ j * z` and `ψ ^ j * z`
are summable, the `Int.lucas (j * f k)`-weighted series equals the sum of those two `tsum`
evaluations. -/
theorem real_tsum_zpow_mul_intLucas (j : ℤ) (f : ℤ → ℤ) (g : ℤ → ℝ) (z : ℝ)
    (hφ : Summable fun k : ℤ ↦ g k * (φ ^ j * z) ^ f k)
    (hψ : Summable fun k : ℤ ↦ g k * (ψ ^ j * z) ^ f k) :
    (∑' k : ℤ, g k * z ^ f k * (Int.lucas (j * f k) : ℝ)) =
      (∑' k : ℤ, g k * (φ ^ j * z) ^ f k) + ∑' k : ℤ, g k * (ψ ^ j * z) ^ f k := by
  have hlhs : HasSum (fun k : ℤ ↦ g k * z ^ f k * (Int.lucas (j * f k) : ℝ))
      ((∑' k : ℤ, g k * (φ ^ j * z) ^ f k) + ∑' k : ℤ, g k * (ψ ^ j * z) ^ f k) := by
    simpa only [real_zpow_mul_intLucas_term] using hφ.hasSum.add hψ.hasSum
  exact hlhs.tsum_eq

private lemma coe_intFib_eq_complex (n : ℤ) :
    (Int.fib n : ℂ) = ((φ : ℂ) ^ n - (ψ : ℂ) ^ n) / ((√5 : ℝ) : ℂ) := by
  exact_mod_cast coe_intFib_eq n

private lemma coe_intLucas_eq_complex (n : ℤ) :
    (Int.lucas n : ℂ) = (φ : ℂ) ^ n + (ψ : ℂ) ^ n := by
  exact_mod_cast coe_intLucas_eq' n

private lemma complex_sqrt_five_mul_zpow_mul_intFib_term (j m : ℤ) (c z : ℂ) :
    ((√5 : ℝ) : ℂ) * (c * z ^ m * (Int.fib (j * m) : ℂ)) =
      c * ((φ : ℂ) ^ j * z) ^ m - c * ((ψ : ℂ) ^ j * z) ^ m := by
  have h5r : (√5 : ℝ) ≠ 0 := by positivity
  have h5 : ((√5 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr h5r
  rw [coe_intFib_eq_complex, mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul]
  calc
    ((√5 : ℝ) : ℂ) * (c * z ^ m * (((φ : ℂ) ^ (j * m) - (ψ : ℂ) ^ (j * m)) / ((√5 : ℝ) : ℂ)))
      = c * z ^ m * (((√5 : ℝ) : ℂ) *
          (((φ : ℂ) ^ (j * m) - (ψ : ℂ) ^ (j * m)) / ((√5 : ℝ) : ℂ))) := by ring
    _ = c * z ^ m * ((φ : ℂ) ^ (j * m) - (ψ : ℂ) ^ (j * m)) := by rw [mul_div_cancel₀ _ h5]
    _ = c * ((φ : ℂ) ^ (j * m) * z ^ m) - c * ((ψ : ℂ) ^ (j * m) * z ^ m) := by ring

private lemma complex_zpow_mul_intLucas_term (j m : ℤ) (c z : ℂ) :
    c * z ^ m * (Int.lucas (j * m) : ℂ) =
      c * ((φ : ℂ) ^ j * z) ^ m + c * ((ψ : ℂ) ^ j * z) ^ m := by
  rw [coe_intLucas_eq_complex, mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul]
  ring

/-- Over `ℂ`, multiplying a finite integer-interval sum `∑ k ∈ Finset.Icc c₁ c₂, g k * z ^ f k`
termwise by `Int.fib (j * f k)` and scaling by `√5` produces the difference between the
evaluations at `φ ^ j * z` and `ψ ^ j * z`. -/
theorem complex_sqrt_five_mul_sum_Icc_zpow_mul_intFib (c₁ c₂ j : ℤ) (f : ℤ → ℤ) (g : ℤ → ℂ)
    (z : ℂ) :
    ((√5 : ℝ) : ℂ) * ∑ k ∈ Finset.Icc c₁ c₂, g k * z ^ f k * (Int.fib (j * f k) : ℂ) =
      (∑ k ∈ Finset.Icc c₁ c₂, g k * ((φ : ℂ) ^ j * z) ^ f k) -
        ∑ k ∈ Finset.Icc c₁ c₂, g k * ((ψ : ℂ) ^ j * z) ^ f k := by
  rw [Finset.mul_sum]
  simp_rw [complex_sqrt_five_mul_zpow_mul_intFib_term, Finset.sum_sub_distrib]

/-- Over `ℂ`, multiplying a finite integer-interval sum `∑ k ∈ Finset.Icc c₁ c₂, g k * z ^ f k`
termwise by `Int.lucas (j * f k)` produces the sum of the evaluations at `φ ^ j * z` and
`ψ ^ j * z`. -/
theorem complex_sum_Icc_zpow_mul_intLucas (c₁ c₂ j : ℤ) (f : ℤ → ℤ) (g : ℤ → ℂ) (z : ℂ) :
    ∑ k ∈ Finset.Icc c₁ c₂, g k * z ^ f k * (Int.lucas (j * f k) : ℂ) =
      (∑ k ∈ Finset.Icc c₁ c₂, g k * ((φ : ℂ) ^ j * z) ^ f k) +
        ∑ k ∈ Finset.Icc c₁ c₂, g k * ((ψ : ℂ) ^ j * z) ^ f k := by
  simp_rw [complex_zpow_mul_intLucas_term, Finset.sum_add_distrib]

/-- Over `ℂ`, for any two-sided `ℤ`-indexed series whose evaluations at `φ ^ j * z` and `ψ ^ j * z`
are summable, scaling the `Int.fib (j * f k)`-weighted series by `√5` equals the difference of
those two `tsum` evaluations. -/
theorem complex_sqrt_five_mul_tsum_zpow_mul_intFib (j : ℤ) (f : ℤ → ℤ) (g : ℤ → ℂ) (z : ℂ)
    (hφ : Summable fun k : ℤ ↦ g k * ((φ : ℂ) ^ j * z) ^ f k)
    (hψ : Summable fun k : ℤ ↦ g k * ((ψ : ℂ) ^ j * z) ^ f k) :
    ((√5 : ℝ) : ℂ) * (∑' k : ℤ, g k * z ^ f k * (Int.fib (j * f k) : ℂ)) =
      (∑' k : ℤ, g k * ((φ : ℂ) ^ j * z) ^ f k) - ∑' k : ℤ, g k * ((ψ : ℂ) ^ j * z) ^ f k := by
  have h5r : (√5 : ℝ) ≠ 0 := by positivity
  have h5 : ((√5 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr h5r
  have hdiff : HasSum (fun k : ℤ ↦ ((√5 : ℝ) : ℂ) * (g k * z ^ f k * (Int.fib (j * f k) : ℂ)))
      ((∑' k : ℤ, g k * ((φ : ℂ) ^ j * z) ^ f k) - ∑' k : ℤ, g k * ((ψ : ℂ) ^ j * z) ^ f k) := by
    simpa only [complex_sqrt_five_mul_zpow_mul_intFib_term] using hφ.hasSum.sub hψ.hasSum
  have hlhs : HasSum (fun k : ℤ ↦ g k * z ^ f k * (Int.fib (j * f k) : ℂ))
      (((√5 : ℝ) : ℂ)⁻¹ *
        ((∑' k : ℤ, g k * ((φ : ℂ) ^ j * z) ^ f k) -
          ∑' k : ℤ, g k * ((ψ : ℂ) ^ j * z) ^ f k)) := by
    simpa [inv_mul_cancel_left₀ h5] using hdiff.mul_left ((√5 : ℝ) : ℂ)⁻¹
  rw [hlhs.tsum_eq, mul_inv_cancel_left₀ h5]

/-- Over `ℂ`, for any two-sided `ℤ`-indexed series whose evaluations at `φ ^ j * z` and `ψ ^ j * z`
are summable, the `Int.lucas (j * f k)`-weighted series equals the sum of those two `tsum`
evaluations. -/
theorem complex_tsum_zpow_mul_intLucas (j : ℤ) (f : ℤ → ℤ) (g : ℤ → ℂ) (z : ℂ)
    (hφ : Summable fun k : ℤ ↦ g k * ((φ : ℂ) ^ j * z) ^ f k)
    (hψ : Summable fun k : ℤ ↦ g k * ((ψ : ℂ) ^ j * z) ^ f k) :
    (∑' k : ℤ, g k * z ^ f k * (Int.lucas (j * f k) : ℂ)) =
      (∑' k : ℤ, g k * ((φ : ℂ) ^ j * z) ^ f k) + ∑' k : ℤ, g k * ((ψ : ℂ) ^ j * z) ^ f k := by
  have hlhs : HasSum (fun k : ℤ ↦ g k * z ^ f k * (Int.lucas (j * f k) : ℂ))
      ((∑' k : ℤ, g k * ((φ : ℂ) ^ j * z) ^ f k) + ∑' k : ℤ, g k * ((ψ : ℂ) ^ j * z) ^ f k) := by
    simpa only [complex_zpow_mul_intLucas_term] using hφ.hasSum.add hψ.hasSum
  exact hlhs.tsum_eq

/-! ### Section 2: Same-parity Vajda factorization identities -/

private lemma add_div_two_add_sub_div_two {u v : ℤ} (huv : Even (u - v)) :
    (u + v) / 2 + (u - v) / 2 = u := by
  obtain ⟨k, hk⟩ := huv
  omega

private lemma add_div_two_sub_sub_div_two {u v : ℤ} (huv : Even (u - v)) :
    (u + v) / 2 - (u - v) / 2 = v := by
  obtain ⟨k, hk⟩ := huv
  omega

/-- For integers `u` and `v` of the same parity,
`F_u + (-1)^{(u - v)/2} F_v = L_{(u - v)/2} F_{(u + v)/2}`. -/
theorem fib_add_negOnePow_sub_div_two_mul_fib {u v : ℤ} (huv : Even (u - v)) :
    Int.fib u + (((u - v) / 2).negOnePow : ℤ) * Int.fib v =
      Int.lucas ((u - v) / 2) * Int.fib ((u + v) / 2) := by
  simpa only [add_div_two_add_sub_div_two huv, add_div_two_sub_sub_div_two huv] using
    Int.fib_add_add_negOnePow_mul_fib_sub ((u + v) / 2) ((u - v) / 2)

/-- For integers `u` and `v` of the same parity,
`F_u - (-1)^{(u - v)/2} F_v = F_{(u - v)/2} L_{(u + v)/2}`. -/
theorem fib_sub_negOnePow_sub_div_two_mul_fib {u v : ℤ} (huv : Even (u - v)) :
    Int.fib u - (((u - v) / 2).negOnePow : ℤ) * Int.fib v =
      Int.fib ((u - v) / 2) * Int.lucas ((u + v) / 2) := by
  simpa only [add_div_two_add_sub_div_two huv, add_div_two_sub_sub_div_two huv] using
    Int.fib_add_sub_negOnePow_mul_fib_sub ((u + v) / 2) ((u - v) / 2)

/-- For integers `u` and `v` of the same parity,
`L_u + (-1)^{(u - v)/2} L_v = L_{(u - v)/2} L_{(u + v)/2}`. -/
theorem lucas_add_negOnePow_sub_div_two_mul_lucas {u v : ℤ} (huv : Even (u - v)) :
    Int.lucas u + (((u - v) / 2).negOnePow : ℤ) * Int.lucas v =
      Int.lucas ((u - v) / 2) * Int.lucas ((u + v) / 2) := by
  simpa only [add_div_two_add_sub_div_two huv, add_div_two_sub_sub_div_two huv] using
    Int.lucas_add_add_negOnePow_mul_lucas_sub ((u + v) / 2) ((u - v) / 2)

/-- For integers `u` and `v` of the same parity,
`L_u - (-1)^{(u - v)/2} L_v = 5 F_{(u - v)/2} F_{(u + v)/2}`. -/
theorem lucas_sub_negOnePow_sub_div_two_mul_lucas {u v : ℤ} (huv : Even (u - v)) :
    Int.lucas u - (((u - v) / 2).negOnePow : ℤ) * Int.lucas v =
      5 * Int.fib ((u - v) / 2) * Int.fib ((u + v) / 2) := by
  simpa only [add_div_two_add_sub_div_two huv, add_div_two_sub_sub_div_two huv] using
    Int.lucas_add_sub_negOnePow_mul_lucas_sub ((u + v) / 2) ((u - v) / 2)

/-- For integers `u` and `v` of the same parity, `Int.fib u + Int.fib v` factors as
`L_{(u - v)/2} F_{(u + v)/2}` when `(u - v) / 2` is even and `F_{(u - v)/2} L_{(u + v)/2}` when
`(u - v) / 2` is odd. -/
theorem fib_add_fib_of_even_sub {u v : ℤ} (huv : Even (u - v)) :
    Int.fib u + Int.fib v =
      if Even ((u - v) / 2) then Int.lucas ((u - v) / 2) * Int.fib ((u + v) / 2)
      else Int.fib ((u - v) / 2) * Int.lucas ((u + v) / 2) := by
  by_cases hs : Even ((u - v) / 2)
  · rw [ite_eq_left hs, ← fib_add_negOnePow_sub_div_two_mul_fib huv, Int.negOnePow_even _ hs,
      Units.val_one, one_mul]
  · have ho : Odd ((u - v) / 2) := Int.not_even_iff_odd.mp hs
    rw [ite_eq_right hs, ← fib_sub_negOnePow_sub_div_two_mul_fib huv, Int.negOnePow_odd _ ho,
      Units.val_neg, Units.val_one, neg_one_mul, sub_neg_eq_add]

/-- For integers `u` and `v` of the same parity, `Int.fib u - Int.fib v` factors as
`L_{(u - v)/2} F_{(u + v)/2}` when `(u - v) / 2` is odd and `F_{(u - v)/2} L_{(u + v)/2}` when
`(u - v) / 2` is even. -/
theorem fib_sub_fib_of_even_sub {u v : ℤ} (huv : Even (u - v)) :
    Int.fib u - Int.fib v =
      if Odd ((u - v) / 2) then Int.lucas ((u - v) / 2) * Int.fib ((u + v) / 2)
      else Int.fib ((u - v) / 2) * Int.lucas ((u + v) / 2) := by
  by_cases ho : Odd ((u - v) / 2)
  · rw [ite_eq_left ho, ← fib_add_negOnePow_sub_div_two_mul_fib huv, Int.negOnePow_odd _ ho,
      Units.val_neg, Units.val_one, neg_one_mul, ← sub_eq_add_neg]
  · have hs : Even ((u - v) / 2) := Int.not_odd_iff_even.mp ho
    rw [ite_eq_right ho, ← fib_sub_negOnePow_sub_div_two_mul_fib huv, Int.negOnePow_even _ hs,
      Units.val_one, one_mul]

/-- For integers `u` and `v` of the same parity, `Int.lucas u + Int.lucas v` factors as
`L_{(u - v)/2} L_{(u + v)/2}` when `(u - v) / 2` is even and `5 F_{(u - v)/2} F_{(u + v)/2}` when
`(u - v) / 2` is odd. -/
theorem lucas_add_lucas_of_even_sub {u v : ℤ} (huv : Even (u - v)) :
    Int.lucas u + Int.lucas v =
      if Even ((u - v) / 2) then Int.lucas ((u - v) / 2) * Int.lucas ((u + v) / 2)
      else 5 * Int.fib ((u - v) / 2) * Int.fib ((u + v) / 2) := by
  by_cases hs : Even ((u - v) / 2)
  · rw [ite_eq_left hs, ← lucas_add_negOnePow_sub_div_two_mul_lucas huv, Int.negOnePow_even _ hs,
      Units.val_one, one_mul]
  · have ho : Odd ((u - v) / 2) := Int.not_even_iff_odd.mp hs
    rw [ite_eq_right hs, ← lucas_sub_negOnePow_sub_div_two_mul_lucas huv, Int.negOnePow_odd _ ho,
      Units.val_neg, Units.val_one, neg_one_mul, sub_neg_eq_add]

/-- For integers `u` and `v` of the same parity, `Int.lucas u - Int.lucas v` factors as
`L_{(u - v)/2} L_{(u + v)/2}` when `(u - v) / 2` is odd and `5 F_{(u - v)/2} F_{(u + v)/2}` when
`(u - v) / 2` is even. -/
theorem lucas_sub_lucas_of_even_sub {u v : ℤ} (huv : Even (u - v)) :
    Int.lucas u - Int.lucas v =
      if Odd ((u - v) / 2) then Int.lucas ((u - v) / 2) * Int.lucas ((u + v) / 2)
      else 5 * Int.fib ((u - v) / 2) * Int.fib ((u + v) / 2) := by
  by_cases ho : Odd ((u - v) / 2)
  · rw [ite_eq_left ho, ← lucas_add_negOnePow_sub_div_two_mul_lucas huv, Int.negOnePow_odd _ ho,
      Units.val_neg, Units.val_one, neg_one_mul, ← sub_eq_add_neg]
  · have hs : Even ((u - v) / 2) := Int.not_odd_iff_even.mp ho
    rw [ite_eq_right ho, ← lucas_sub_negOnePow_sub_div_two_mul_lucas huv, Int.negOnePow_even _ hs,
      Units.val_one, one_mul]

/-! ### Section 2: Golden-ratio power-shift, parity, and low-degree algebraic identities -/

/-- For every integer `q`, `(-1 : ℝ) ^ q + φ ^ (2 * q) = φ ^ q * Int.lucas q`. -/
theorem neg_one_zpow_add_goldenRatio_two_mul (q : ℤ) :
    (-1 : ℝ) ^ q + φ ^ (2 * q) = φ ^ q * Int.lucas q := by
  rw [coe_intLucas_eq', ← goldenRatio_mul_goldenConj, mul_zpow, show 2 * q = q + q by ring,
    zpow_add₀ goldenRatio_ne_zero]
  ring

/-- For every integer `q`, `(-1 : ℝ) ^ q - φ ^ (2 * q) = -√5 * φ ^ q * Int.fib q`. -/
theorem neg_one_zpow_sub_goldenRatio_two_mul (q : ℤ) :
    (-1 : ℝ) ^ q - φ ^ (2 * q) = -√5 * φ ^ q * Int.fib q := by
  have h5 : (√5 : ℝ) ≠ 0 := by positivity
  rw [coe_intFib_eq, ← goldenRatio_mul_goldenConj, mul_zpow, show 2 * q = q + q by ring,
    zpow_add₀ goldenRatio_ne_zero]
  calc
    φ ^ q * ψ ^ q - φ ^ q * φ ^ q
      = -φ ^ q * (√5 * ((φ ^ q - ψ ^ q) / √5)) := by
          rw [mul_div_cancel₀ _ h5]
          ring
    _ = -√5 * φ ^ q * ((φ ^ q - ψ ^ q) / √5) := by ring

/-- For every integer `q`, `(-1 : ℝ) ^ q + ψ ^ (2 * q) = ψ ^ q * Int.lucas q`. -/
theorem neg_one_zpow_add_goldenConj_two_mul (q : ℤ) :
    (-1 : ℝ) ^ q + ψ ^ (2 * q) = ψ ^ q * Int.lucas q := by
  rw [coe_intLucas_eq', ← goldenRatio_mul_goldenConj, mul_zpow, show 2 * q = q + q by ring,
    zpow_add₀ goldenConj_ne_zero]
  ring

/-- For every integer `q`, `(-1 : ℝ) ^ q - ψ ^ (2 * q) = √5 * ψ ^ q * Int.fib q`. -/
theorem neg_one_zpow_sub_goldenConj_two_mul (q : ℤ) :
    (-1 : ℝ) ^ q - ψ ^ (2 * q) = √5 * ψ ^ q * Int.fib q := by
  have h5 : (√5 : ℝ) ≠ 0 := by positivity
  rw [coe_intFib_eq, ← goldenRatio_mul_goldenConj, mul_zpow, show 2 * q = q + q by ring,
    zpow_add₀ goldenConj_ne_zero]
  calc
    φ ^ q * ψ ^ q - ψ ^ q * ψ ^ q
      = ψ ^ q * (√5 * ((φ ^ q - ψ ^ q) / √5)) := by
          rw [mul_div_cancel₀ _ h5]
          ring
    _ = √5 * ψ ^ q * ((φ ^ q - ψ ^ q) / √5) := by ring

/-- Counterexample refuting the unedited identity `(-1 : ℝ) ^ q - ψ ^ (2 * q) = √5 * ψ ^ q`
(which omits the factor `Int.fib q`), witnessed at `q = 3` where `Int.fib 3 = 2 ≠ 1`. -/
theorem neg_one_zpow_sub_goldenConj_two_mul_printed_counterexample :
    ∃ q : ℤ, (-1 : ℝ) ^ q - ψ ^ (2 * q) ≠ √5 * ψ ^ q := by
  refine ⟨3, ?_⟩
  rw [neg_one_zpow_sub_goldenConj_two_mul]
  have hfib : (Int.fib 3 : ℝ) = 2 := by
    rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, Int.fib_natCast]
    norm_num
  have h5 : (√5 : ℝ) ≠ 0 := by positivity
  have hψ3 : ψ ^ (3 : ℤ) ≠ 0 := zpow_ne_zero 3 goldenConj_ne_zero
  rw [hfib]
  intro h
  have h1 : √5 * ψ ^ (3 : ℤ) * (2 - 1) = 0 := by linarith
  rcases mul_eq_zero.mp h1 with h0 | h21
  · exact mul_ne_zero h5 hψ3 h0
  · norm_num at h21

private lemma neg_one_zpow_mul_neg_one_zpow_self (p : ℤ) :
    (-1 : ℝ) ^ p * (-1 : ℝ) ^ p = 1 := by
  have hne : (-1 : ℝ) ≠ 0 := by norm_num
  rw [← zpow_add₀ hne, show p + p = 2 * p by ring, zpow_mul]
  norm_num

private lemma neg_one_zpow_eq_of_even_sub {p q : ℤ} (h : Even (p - q)) :
    (-1 : ℝ) ^ p = (-1 : ℝ) ^ q := by
  have hne : (-1 : ℝ) ≠ 0 := by norm_num
  obtain ⟨k, hk⟩ := h
  have hp : p = 2 * k + q := by omega
  rw [hp, zpow_add₀ hne, zpow_mul]
  norm_num

private lemma neg_one_zpow_eq_neg_of_odd_sub {p q : ℤ} (h : Odd (p - q)) :
    (-1 : ℝ) ^ p = -(-1 : ℝ) ^ q := by
  have hne : (-1 : ℝ) ≠ 0 := by norm_num
  obtain ⟨k, hk⟩ := h
  have hp : p = 2 * k + 1 + q := by omega
  rw [hp, zpow_add₀ hne, zpow_add₀ hne, zpow_mul]
  norm_num

/-- Parity-split evaluation of `1 + (-1 : ℝ) ^ p * φ ^ (2 * q)` in terms of `Int.fib q` when
`p - q` is odd and `Int.lucas q` when `p - q` is even. -/
theorem one_add_neg_one_zpow_mul_goldenRatio_two_mul (p q : ℤ) :
    1 + (-1 : ℝ) ^ p * φ ^ (2 * q) =
      if Odd (p - q) then (-1 : ℝ) ^ p * φ ^ q * √5 * Int.fib q
      else (-1 : ℝ) ^ p * φ ^ q * Int.lucas q := by
  have hsq := neg_one_zpow_mul_neg_one_zpow_self p
  by_cases ho : Odd (p - q)
  · rw [ite_eq_left ho]
    have hpq := neg_one_zpow_eq_neg_of_odd_sub ho
    have hsub := neg_one_zpow_sub_goldenRatio_two_mul q
    calc
      1 + (-1 : ℝ) ^ p * φ ^ (2 * q)
        = (-1 : ℝ) ^ p * ((-1 : ℝ) ^ p + φ ^ (2 * q)) := by linear_combination -hsq
      _ = (-1 : ℝ) ^ p * (-((-1 : ℝ) ^ q - φ ^ (2 * q))) := by rw [hpq]; ring
      _ = (-1 : ℝ) ^ p * φ ^ q * √5 * Int.fib q := by rw [hsub]; ring
  · rw [ite_eq_right ho]
    have he : Even (p - q) := Int.not_odd_iff_even.mp ho
    have hpq := neg_one_zpow_eq_of_even_sub he
    have hadd := neg_one_zpow_add_goldenRatio_two_mul q
    calc
      1 + (-1 : ℝ) ^ p * φ ^ (2 * q)
        = (-1 : ℝ) ^ p * ((-1 : ℝ) ^ p + φ ^ (2 * q)) := by linear_combination -hsq
      _ = (-1 : ℝ) ^ p * ((-1 : ℝ) ^ q + φ ^ (2 * q)) := by rw [hpq]
      _ = (-1 : ℝ) ^ p * φ ^ q * Int.lucas q := by rw [hadd]; ring

/-- Parity-split evaluation of `1 - (-1 : ℝ) ^ p * φ ^ (2 * q)` in terms of `Int.lucas q` when
`p - q` is odd and `Int.fib q` when `p - q` is even. -/
theorem one_sub_neg_one_zpow_mul_goldenRatio_two_mul (p q : ℤ) :
    1 - (-1 : ℝ) ^ p * φ ^ (2 * q) =
      if Odd (p - q) then (-1 : ℝ) ^ (p - 1) * φ ^ q * Int.lucas q
      else (-1 : ℝ) ^ (p - 1) * φ ^ q * √5 * Int.fib q := by
  have hne : (-1 : ℝ) ≠ 0 := by norm_num
  have hpm1 : (-1 : ℝ) ^ (p - 1) = -(-1 : ℝ) ^ p := by
    rw [sub_eq_add_neg, zpow_add₀ hne]
    norm_num
  have h1 : 1 - (-1 : ℝ) ^ p * φ ^ (2 * q) = 1 + (-1 : ℝ) ^ (p - 1) * φ ^ (2 * q) := by
    rw [hpm1]
    ring
  rw [h1, one_add_neg_one_zpow_mul_goldenRatio_two_mul (p - 1) q]
  by_cases ho : Odd (p - q)
  · have hno : ¬ Odd (p - 1 - q) := by
      obtain ⟨k, hk⟩ := ho
      rw [Int.not_odd_iff_even]
      exact ⟨k, by omega⟩
    rw [ite_eq_left ho, ite_eq_right hno]
  · have he : Even (p - q) := Int.not_odd_iff_even.mp ho
    have ho' : Odd (p - 1 - q) := by
      obtain ⟨k, hk⟩ := he
      exact ⟨k - 1, by omega⟩
    rw [ite_eq_right ho, ite_eq_left ho']

/-! #### Algebraic golden-ratio and conjugate evaluation identities -/

private lemma goldenRatio_cubed : φ ^ 3 = 2 * φ + 1 := by
  calc
    φ ^ 3 = φ * φ ^ 2 := by ring
    _ = φ * (φ + 1) := by rw [goldenRatio_sq]
    _ = φ ^ 2 + φ := by ring
    _ = 2 * φ + 1 := by rw [goldenRatio_sq]; ring

private lemma goldenConj_cubed : ψ ^ 3 = 2 * ψ + 1 := by
  calc
    ψ ^ 3 = ψ * ψ ^ 2 := by ring
    _ = ψ * (ψ + 1) := by rw [goldenConj_sq]
    _ = ψ ^ 2 + ψ := by ring
    _ = 2 * ψ + 1 := by rw [goldenConj_sq]; ring

private lemma goldenRatio_fourth : φ ^ 4 = 3 * φ + 2 := by
  calc
    φ ^ 4 = φ * φ ^ 3 := by ring
    _ = φ * (2 * φ + 1) := by rw [goldenRatio_cubed]
    _ = 2 * φ ^ 2 + φ := by ring
    _ = 3 * φ + 2 := by rw [goldenRatio_sq]; ring

private lemma goldenConj_fourth : ψ ^ 4 = 3 * ψ + 2 := by
  calc
    ψ ^ 4 = ψ * ψ ^ 3 := by ring
    _ = ψ * (2 * ψ + 1) := by rw [goldenConj_cubed]
    _ = 2 * ψ ^ 2 + ψ := by ring
    _ = 3 * ψ + 2 := by rw [goldenConj_sq]; ring

private lemma sqrt_five_eq_two_mul_goldenRatio_sub_one : √5 = 2 * φ - 1 := by
  linarith [goldenRatio_add_goldenConj, goldenRatio_sub_goldenConj]

private lemma sqrt_five_eq_one_sub_two_mul_goldenConj : √5 = 1 - 2 * ψ := by
  linarith [goldenRatio_add_goldenConj, goldenRatio_sub_goldenConj]

/-- The golden ratio satisfies `1 + φ = φ ^ 2`. -/
theorem one_add_goldenRatio : 1 + φ = φ ^ 2 := by linarith [goldenRatio_sq]

/-- The golden conjugate satisfies `1 + ψ = ψ ^ 2`. -/
theorem one_add_goldenConj : 1 + ψ = ψ ^ 2 := by linarith [goldenConj_sq]

/-- Cube identity `1 - φ ^ 3 = -2 * φ` for the golden ratio. -/
theorem one_sub_goldenRatio_cubed : 1 - φ ^ 3 = -2 * φ := by linarith [goldenRatio_cubed]

/-- Cube identity `1 - ψ ^ 3 = -2 * ψ` for the golden conjugate. -/
theorem one_sub_goldenConj_cubed : 1 - ψ ^ 3 = -2 * ψ := by linarith [goldenConj_cubed]

/-- Cube identity `1 + φ ^ 3 = 2 * φ ^ 2` for the golden ratio. -/
theorem one_add_goldenRatio_cubed : 1 + φ ^ 3 = 2 * φ ^ 2 := by
  linarith [goldenRatio_cubed, goldenRatio_sq]

/-- Cube identity `1 + ψ ^ 3 = 2 * ψ ^ 2` for the golden conjugate. -/
theorem one_add_goldenConj_cubed : 1 + ψ ^ 3 = 2 * ψ ^ 2 := by
  linarith [goldenConj_cubed, goldenConj_sq]

/-- Linear identity `1 - 2 * φ = -√5` for the golden ratio. -/
theorem one_sub_two_mul_goldenRatio : 1 - 2 * φ = -√5 := by
  linarith [sqrt_five_eq_two_mul_goldenRatio_sub_one]

/-- Linear identity `1 - 2 * ψ = √5` for the golden conjugate. -/
theorem one_sub_two_mul_goldenConj : 1 - 2 * ψ = √5 :=
  sqrt_five_eq_one_sub_two_mul_goldenConj.symm

/-- Linear-to-cube identity `1 + 2 * φ = φ ^ 3` for the golden ratio. -/
theorem one_add_two_mul_goldenRatio : 1 + 2 * φ = φ ^ 3 := by linarith [goldenRatio_cubed]

/-- Linear-to-cube identity `1 + 2 * ψ = ψ ^ 3` for the golden conjugate. -/
theorem one_add_two_mul_goldenConj : 1 + 2 * ψ = ψ ^ 3 := by linarith [goldenConj_cubed]

/-- Shifted linear identity `2 - φ = ψ ^ 2` relating `φ` and `ψ ^ 2`. -/
theorem two_sub_goldenRatio : 2 - φ = ψ ^ 2 := by
  linarith [goldenRatio_add_goldenConj, goldenConj_sq]

/-- Shifted linear identity `2 - ψ = φ ^ 2` relating `ψ` and `φ ^ 2`. -/
theorem two_sub_goldenConj : 2 - ψ = φ ^ 2 := by
  linarith [goldenRatio_add_goldenConj, goldenRatio_sq]

/-- Shifted linear identity `2 + φ = φ * √5` for the golden ratio. -/
theorem two_add_goldenRatio : 2 + φ = φ * √5 := by
  rw [sqrt_five_eq_two_mul_goldenRatio_sub_one]
  linear_combination -2 * goldenRatio_sq

/-- Shifted linear identity `2 + ψ = -ψ * √5` for the golden conjugate. -/
theorem two_add_goldenConj : 2 + ψ = -ψ * √5 := by
  rw [sqrt_five_eq_one_sub_two_mul_goldenConj]
  linear_combination -2 * goldenConj_sq

/-- Radical-cube identity `1 - φ ^ 3 * √5 = -2 * φ ^ 3` for the golden ratio. -/
theorem one_sub_goldenRatio_cubed_mul_sqrt_five : 1 - φ ^ 3 * √5 = -2 * φ ^ 3 := by
  have h5 : (√5 : ℝ) ^ 2 = 5 := sq_sqrt (by norm_num)
  rw [goldenRatio_cubed, sqrt_five_eq_two_mul_goldenRatio_sub_one]
  linear_combination -h5

/-- Radical-cube identity `1 - ψ ^ 3 * √5 = 4 * ψ ^ 2` for the golden conjugate. -/
theorem one_sub_goldenConj_cubed_mul_sqrt_five : 1 - ψ ^ 3 * √5 = 4 * ψ ^ 2 := by
  rw [goldenConj_cubed, sqrt_five_eq_one_sub_two_mul_goldenConj]
  ring

/-- Radical-cube identity `1 + φ ^ 3 * √5 = 4 * φ ^ 2` for the golden ratio. -/
theorem one_add_goldenRatio_cubed_mul_sqrt_five : 1 + φ ^ 3 * √5 = 4 * φ ^ 2 := by
  rw [goldenRatio_cubed, sqrt_five_eq_two_mul_goldenRatio_sub_one]
  ring

/-- Radical-cube identity `1 + ψ ^ 3 * √5 = -2 * ψ ^ 3` for the golden conjugate. -/
theorem one_add_goldenConj_cubed_mul_sqrt_five : 1 + ψ ^ 3 * √5 = -2 * ψ ^ 3 := by
  have h5 : (√5 : ℝ) ^ 2 = 5 := sq_sqrt (by norm_num)
  rw [goldenConj_cubed, sqrt_five_eq_one_sub_two_mul_goldenConj]
  linear_combination -h5

/-- Difference identity `√5 - φ ^ 3 = -2` for the golden ratio. -/
theorem sqrt_five_sub_goldenRatio_cubed : √5 - φ ^ 3 = -2 := by
  linarith [sqrt_five_eq_two_mul_goldenRatio_sub_one, goldenRatio_cubed]

/-- Difference identity `√5 - ψ ^ 3 = -4 * ψ` for the golden conjugate. -/
theorem sqrt_five_sub_goldenConj_cubed : √5 - ψ ^ 3 = -4 * ψ := by
  linarith [sqrt_five_eq_one_sub_two_mul_goldenConj, goldenConj_cubed]

/-- Sum identity `√5 + φ ^ 3 = 4 * φ` for the golden ratio. -/
theorem sqrt_five_add_goldenRatio_cubed : √5 + φ ^ 3 = 4 * φ := by
  linarith [sqrt_five_eq_two_mul_goldenRatio_sub_one, goldenRatio_cubed]

/-- Sum identity `√5 + ψ ^ 3 = 2` for the golden conjugate. -/
theorem sqrt_five_add_goldenConj_cubed : √5 + ψ ^ 3 = 2 := by
  linarith [sqrt_five_eq_one_sub_two_mul_goldenConj, goldenConj_cubed]

/-- Cube-complement identity `3 - φ ^ 3 = 2 * ψ` relating `φ ^ 3` and `ψ`. -/
theorem three_sub_goldenRatio_cubed : 3 - φ ^ 3 = 2 * ψ := by
  linarith [goldenRatio_cubed, goldenRatio_add_goldenConj]

/-- Cube-complement identity `3 - ψ ^ 3 = 2 * φ` relating `ψ ^ 3` and `φ`. -/
theorem three_sub_goldenConj_cubed : 3 - ψ ^ 3 = 2 * φ := by
  linarith [goldenConj_cubed, goldenRatio_add_goldenConj]

/-- Cube-shift identity `3 + φ ^ 3 = 2 * φ * √5` for the golden ratio. -/
theorem three_add_goldenRatio_cubed : 3 + φ ^ 3 = 2 * φ * √5 := by
  rw [goldenRatio_cubed, sqrt_five_eq_two_mul_goldenRatio_sub_one]
  linear_combination -4 * goldenRatio_sq

/-- Cube-shift identity `3 + ψ ^ 3 = -2 * ψ * √5` for the golden conjugate. -/
theorem three_add_goldenConj_cubed : 3 + ψ ^ 3 = -2 * ψ * √5 := by
  rw [goldenConj_cubed, sqrt_five_eq_one_sub_two_mul_goldenConj]
  linear_combination -4 * goldenConj_sq

/-- Weighted-cube identity `1 - 3 * φ ^ 3 = -2 * φ ^ 2 * √5` for the golden ratio. -/
theorem one_sub_three_mul_goldenRatio_cubed : 1 - 3 * φ ^ 3 = -2 * φ ^ 2 * √5 := by
  rw [goldenRatio_cubed, goldenRatio_sq, sqrt_five_eq_two_mul_goldenRatio_sub_one]
  linear_combination 4 * goldenRatio_sq

/-- Weighted-cube identity `1 - 3 * ψ ^ 3 = 2 * ψ ^ 2 * √5` for the golden conjugate. -/
theorem one_sub_three_mul_goldenConj_cubed : 1 - 3 * ψ ^ 3 = 2 * ψ ^ 2 * √5 := by
  rw [goldenConj_cubed, goldenConj_sq, sqrt_five_eq_one_sub_two_mul_goldenConj]
  linear_combination 4 * goldenConj_sq

/-- Weighted-cube identity `1 + 3 * φ ^ 3 = 2 * φ ^ 4` for the golden ratio. -/
theorem one_add_three_mul_goldenRatio_cubed : 1 + 3 * φ ^ 3 = 2 * φ ^ 4 := by
  linarith [goldenRatio_cubed, goldenRatio_fourth]

/-- Weighted-cube identity `1 + 3 * ψ ^ 3 = 2 * ψ ^ 4` for the golden conjugate. -/
theorem one_add_three_mul_goldenConj_cubed : 1 + 3 * ψ ^ 3 = 2 * ψ ^ 4 := by
  linarith [goldenConj_cubed, goldenConj_fourth]

/-! ### Binomial parity-bisection helpers over commutative rings -/

/-- Even-index binomial sum bisection in any commutative ring:
`2 * ∑ k ∈ Finset.Icc 0 (n / 2), n.choose (2 * k) * x ^ (n - 2 * k) * y ^ (2 * k) =
  (x + y) ^ n + (x - y) ^ n`. -/
theorem two_mul_sum_choose_two_mul_eq_add_pow_add_sub_pow {R : Type*} [CommRing R] (n : ℕ)
    (x y : R) :
    2 * ∑ k ∈ Finset.Icc 0 (n / 2), (n.choose (2 * k) : R) * x ^ (n - 2 * k) * y ^ (2 * k) =
      (x + y) ^ n + (x - y) ^ n := by
  rw [show x + y = y + x by ring, add_pow, show x - y = -y + x by ring, add_pow,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  have hinj : Set.InjOn (fun k : ℕ ↦ 2 * k) (Finset.Icc 0 (n / 2)) := by
    intro _ _ _ _ h
    dsimp only at h
    omega
  have hsub : (Finset.Icc 0 (n / 2)).image (fun k : ℕ ↦ 2 * k) ⊆ Finset.range (n + 1) := by
    rw [Finset.image_subset_iff]
    intro k hk
    rw [Finset.mem_Icc] at hk
    rw [Finset.mem_range]
    omega
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hpow : (-y) ^ (2 * k) = y ^ (2 * k) := by
      rw [neg_pow, (even_two.mul_right k).neg_one_pow, one_mul]
    rw [hpow]
    ring
  · intro m hm hnot
    rcases m.even_or_odd with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exfalso
      apply hnot
      rw [Finset.mem_image]
      rw [Finset.mem_range] at hm
      exact ⟨k, Finset.mem_Icc.mpr ⟨Nat.zero_le k, by omega⟩, by omega⟩
    · have hpow : (-y) ^ (2 * k + 1) = -(y ^ (2 * k + 1)) := by
        rw [neg_pow, (by exact ⟨k, rfl⟩ : Odd (2 * k + 1)).neg_one_pow, neg_one_mul]
      rw [hpow]
      ring

/-- Odd-index binomial sum bisection in any commutative ring:
`2 * ∑ k ∈ Finset.Icc 1 ((n + 1) / 2), n.choose (2 * k - 1) * x ^ (n + 1 - 2 * k) *
  y ^ (2 * k - 1) = (x + y) ^ n - (x - y) ^ n`. -/
theorem two_mul_sum_choose_two_mul_sub_one_eq_add_pow_sub_sub_pow {R : Type*} [CommRing R]
    (n : ℕ) (x y : R) :
    2 * ∑ k ∈ Finset.Icc 1 ((n + 1) / 2),
        (n.choose (2 * k - 1) : R) * x ^ (n + 1 - 2 * k) * y ^ (2 * k - 1) =
      (x + y) ^ n - (x - y) ^ n := by
  rw [show x + y = y + x by ring, add_pow, show x - y = -y + x by ring, add_pow,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  have hinj : Set.InjOn (fun k : ℕ ↦ 2 * k - 1) (Finset.Icc 1 ((n + 1) / 2)) := by
    intro a ha b hb h
    simp only [Finset.coe_Icc, Set.mem_Icc] at ha hb
    dsimp only at h
    omega
  have hsub :
      (Finset.Icc 1 ((n + 1) / 2)).image (fun k : ℕ ↦ 2 * k - 1) ⊆ Finset.range (n + 1) := by
    rw [Finset.image_subset_iff]
    intro k hk
    rw [Finset.mem_Icc] at hk
    rw [Finset.mem_range]
    omega
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hk1 : 2 * k - 1 = 2 * (k - 1) + 1 := by omega
    have hnk : n - (2 * k - 1) = n + 1 - 2 * k := by omega
    have hpow : (-y) ^ (2 * k - 1) = -(y ^ (2 * k - 1)) := by
      rw [neg_pow, hk1, (by exact ⟨k - 1, rfl⟩ : Odd (2 * (k - 1) + 1)).neg_one_pow, neg_one_mul]
    rw [hnk, hpow]
    ring
  · intro m hm hnot
    rcases m.even_or_odd with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hpow : (-y) ^ (k + k) = y ^ (k + k) := by
        rw [neg_pow, show k + k = 2 * k by omega, (even_two.mul_right k).neg_one_pow, one_mul]
      rw [hpow]
      ring
    · exfalso
      apply hnot
      rw [Finset.mem_image]
      rw [Finset.mem_range] at hm
      exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩

end

end Papers.arxiv_2210_12159
