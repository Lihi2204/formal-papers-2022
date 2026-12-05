module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hossein Teimoori Faal, "On Gosper-Karaji
   algebraic Identities", arXiv:2212.10979, https://arxiv.org/abs/2212.10979. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.LinearRecurrence.GosperSummation.Algorithm
public import PaperLib.Algebra.LinearRecurrence.GosperSummation.Decomposition
public import PaperLib.Algebra.LinearRecurrence.GosperSummation.Defs
public import PaperLib.NumberTheory.Harmonic.Defs
public import Papers.arxiv_2212_10979.GosperKaraji

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 4: Maple Implementation and Gosper-Karaji Examples (Examples 4.1–4.2)

This module formalizes Section 4 (*Maple Package Implementation*, lines 514–682) of Hossein
Teimoori Faal, *On Gosper-Karaji algebraic Identities* (`arXiv:2212.10979`,
`GosperKarajiDec2022.tex`), covering Examples 4.1 and 4.2
(Examples 4.3–4.4 live in `Papers.arxiv_2212_10979.ExamplesExtra`):

1. **Example 4.1 (`t_k = k`, `s_k = \binom{k+1}{2}`)**: rational-ratio and Gosper antidifference
   certificates (`ex41_hasRationalRatio`, `ex41_gosper_antidiff`) together with the $m = 2, 3, 4$
   Gosper-Karaji power-sum identities (`ex41_item1`, `ex41_item1_nat`, `ex41_item2`, `ex41_item3`),
   derived from `sum_Icc_mul_gosperKarajiRemainder`.
2. **Example 4.2 (`t_k = 1/k`, `s_k = H_k`)**: hypergeometricity of `1/k` (`ex42_isHypergeometric`)
   and non-existence of a hypergeometric antidifference (`ex42_gosper_fail`), alongside the
   $m = 1, 2, 3$ harmonic Gosper-Karaji identities in `ℚ` and `ℝ` (`ex42_item1`, `ex42_item1_real`,
   `ex42_item2`, `ex42_item2_real`, `ex42_item3`, `ex42_item3_real`).

## Main declarations

- **Example 4.1**: `Papers.arxiv_2212_10979.ex41_hasRationalRatio`,
  `Papers.arxiv_2212_10979.ex41_gosper_antidiff`, `Papers.arxiv_2212_10979.ex41_item1`,
  `Papers.arxiv_2212_10979.ex41_item1_nat`, `Papers.arxiv_2212_10979.ex41_item2`,
  `Papers.arxiv_2212_10979.ex41_item3`
- **Example 4.2**: `Papers.arxiv_2212_10979.ex42_isHypergeometric`,
  `Papers.arxiv_2212_10979.ex42_gosper_fail`, `Papers.arxiv_2212_10979.ex42_item1`,
  `Papers.arxiv_2212_10979.ex42_item1_real`, `Papers.arxiv_2212_10979.ex42_item2`,
  `Papers.arxiv_2212_10979.ex42_item2_real`, `Papers.arxiv_2212_10979.ex42_item3`,
  `Papers.arxiv_2212_10979.ex42_item3_real`

## Source correspondence

- `GosperKarajiDec2022.tex`, Section 4 (lines 514–682; Examples
  4.3–4.4 in lines 688–838 live in `Papers.arxiv_2212_10979.ExamplesExtra`):
  - Example 4.1 (lines 523–590): `Papers.arxiv_2212_10979.ex41_hasRationalRatio`,
    `Papers.arxiv_2212_10979.ex41_gosper_antidiff`, `Papers.arxiv_2212_10979.ex41_item1`,
    `Papers.arxiv_2212_10979.ex41_item1_nat`, `Papers.arxiv_2212_10979.ex41_item2`,
    `Papers.arxiv_2212_10979.ex41_item3`
  - Example 4.2 (lines 613–682): `Papers.arxiv_2212_10979.ex42_isHypergeometric`,
    `Papers.arxiv_2212_10979.ex42_gosper_fail`, `Papers.arxiv_2212_10979.ex42_item1`,
    `Papers.arxiv_2212_10979.ex42_item1_real`, `Papers.arxiv_2212_10979.ex42_item2`,
    `Papers.arxiv_2212_10979.ex42_item2_real`, `Papers.arxiv_2212_10979.ex42_item3`,
    `Papers.arxiv_2212_10979.ex42_item3_real`
-/

public section

namespace Papers.arxiv_2212_10979

open Finset PaperLib
open scoped Polynomial RatFunc

/-! ### Example 4.1: `t_k = k`, `s_k = k(k+1)/2 = C(k+1, 2)` -/

private lemma choose_add_one_two_rat (k : ℕ) :
    (Nat.choose (k + 1) 2 : ℚ) = (k : ℚ) * ((k : ℚ) + 1) / 2 := by
  induction k with
  | zero => simp [Nat.choose]
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    push_cast
    rw [ih]
    ring

private lemma partialSumSeq_natCast_eq_choose_two (k : ℕ) :
    partialSumSeq (fun i : ℕ ↦ (i : ℚ)) k = (Nat.choose (k + 1) 2 : ℚ) := by
  induction k with
  | zero => simp [partialSumSeq_zero, Nat.choose]
  | succ k ih =>
    rw [partialSumSeq_succ, ih, Nat.choose_succ_succ (k + 1) 1, Nat.choose_one_right]
    push_cast
    ring

/-- Rational-ratio certificate for `t n = (n : ℚ)` from index `1`, with ratio `(X + 1) / X`. -/
theorem ex41_hasRationalRatio :
    Seq.HasRationalRatioFrom (fun n : ℕ ↦ (n : ℚ)) 1 ((RatFunc.X + 1) / RatFunc.X) := by
  have hrat : ((RatFunc.X + 1 : ℚ⟮X⟯) / RatFunc.X) =
      algebraMap ℚ[X] ℚ⟮X⟯ (Polynomial.X + 1) / algebraMap ℚ[X] ℚ⟮X⟯ Polynomial.X := by
    simp
  rw [hrat]
  refine Seq.hasRationalRatioFrom_of_rec (fun n hn ↦ ?_) (fun n hn ↦ ?_) (fun n _ ↦ ?_)
  · exact Nat.cast_ne_zero.mpr (by omega)
  · simpa using (Nat.cast_ne_zero (R := ℚ)).mpr (by omega : n ≠ 0)
  · simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, Nat.cast_add,
      Nat.cast_one]
    ring

/-- `t n = (n : ℚ)` is hypergeometric and admits the hypergeometric antidifference
`s n = (Nat.choose (n + 1) 2 : ℚ)`, certified by the Gosper decomposition `(X, 1, 1)` of
`X / (X - 1)` and polynomial solution `X * (X + 1) / 2`. -/
theorem ex41_gosper_antidiff :
    let t : ℕ → ℚ := fun n ↦ (n : ℚ)
    let s : ℕ → ℚ := fun n ↦ (Nat.choose (n + 1) 2 : ℚ)
    let p : ℚ[X] := Polynomial.X
    let q : ℚ[X] := 1
    let r : ℚ[X] := 1
    let fPoly : ℚ[X] := Polynomial.C (1 / 2 : ℚ) * Polynomial.X * (Polynomial.X + 1)
    Seq.IsHypergeometric t ∧ Seq.IsHypergeometric s ∧
      (∀ k : ℕ, s k - s (k - 1) = t k) ∧
      RatFunc.IsGosperDecomposition
        (RatFunc.translationAut (-1 : ℚ) ((RatFunc.X + 1) / RatFunc.X)) p q r ∧
      Polynomial.IsGosperPolySolution p q r fPoly := by
  intro t s p q r fPoly
  have hdecomp : RatFunc.IsGosperDecomposition
      (RatFunc.translationAut (-1 : ℚ) ((RatFunc.X + 1) / RatFunc.X)) p q r := by
    rw [RatFunc.isGosperDecomposition_iff]
    refine ⟨Polynomial.X_ne_zero, one_ne_zero, ?_, Polynomial.isShiftCoprime_one_left 1⟩
    have htr : RatFunc.translationAut (-1 : ℚ) ((RatFunc.X + 1) / RatFunc.X) =
        RatFunc.X / (RatFunc.X - 1) := by
      rw [map_div₀, map_add, map_one, RatFunc.translationAut_X, map_neg, map_one,
        ← sub_eq_add_neg, sub_add_cancel]
    have hpcomp : p.comp (Polynomial.X - 1) = Polynomial.X - 1 := by
      simp [p]
    rw [htr, hpcomp, mul_one, mul_one]
    simp [p]
  have hsol : Polynomial.IsGosperPolySolution p q r fPoly := by
    rw [Polynomial.isGosperPolySolution_iff]
    dsimp only [p, q, r, fPoly]
    simp only [Polynomial.one_comp, one_mul, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.X_comp, Polynomial.add_comp]
    have h2 : Polynomial.C (1 / 2 : ℚ) * 2 = 1 := by
      rw [← Polynomial.C_ofNat, ← Polynomial.C_mul]
      norm_num
    calc Polynomial.C (1 / 2 : ℚ) * Polynomial.X * (Polynomial.X + 1) -
          Polynomial.C (1 / 2 : ℚ) * (Polynomial.X - 1) * (Polynomial.X - 1 + 1)
        = Polynomial.X * (Polynomial.C (1 / 2 : ℚ) * 2) := by ring
      _ = Polynomial.X := by rw [h2, mul_one]
  obtain ⟨hs', _⟩ := Seq.antidifference_eq_of_gosperPoly ex41_hasRationalRatio hdecomp hsol
  have hs : Seq.IsHypergeometric s := by
    refine hs'.congr_eventually ⟨1, fun n hn ↦ ?_⟩
    have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [t, s, p, q, fPoly]
    rw [choose_add_one_two_rat]
    simp only [Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_add, one_mul]
    field_simp [hn0]
  have hdiff : ∀ k : ℕ, s k - s (k - 1) = t k := by
    intro k
    cases k with
    | zero => simp [s, t, Nat.choose]
    | succ k =>
      dsimp only [s, t]
      rw [Nat.succ_sub_one, Nat.choose_succ_succ (k + 1) 1, Nat.choose_one_right]
      push_cast
      ring
  exact ⟨ex41_hasRationalRatio.isHypergeometric, hs, hdiff, hdecomp, hsol⟩

/-- Example 4.1, item 1 (`m = 2`) in `ℚ`: `∑_{k=1}^n C(k, 1)^3 = C(n+1, 2)^2`. -/
theorem ex41_item1 (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (Nat.choose k 1 : ℚ) ^ 3 = (Nat.choose (n + 1) 2 : ℚ) ^ 2 := by
  have hm2 := sum_Icc_mul_gosperKarajiRemainder (m := 2) (by decide) (fun k : ℕ ↦ (k : ℚ)) n
  rw [partialSumSeq_natCast_eq_choose_two] at hm2
  rw [← hm2]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [gosperKarajiRemainder_two, partialSumSeq_natCast_eq_choose_two, choose_add_one_two_rat,
    Nat.choose_one_right]
  ring

/-- Example 4.1, item 1 (`m = 2`) in `ℕ`: `∑_{k=1}^n C(k, 1)^3 = C(n+1, 2)^2`. -/
theorem ex41_item1_nat (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, Nat.choose k 1 ^ 3 = Nat.choose (n + 1) 2 ^ 2 := by
  exact_mod_cast ex41_item1 n

/-- Example 4.1, item 2 (`m = 3`) in `ℚ`:
`(3/4) ∑_{k=1}^n C(k, 1)^5 + (1/4) ∑_{k=1}^n C(k, 1)^3 = C(n+1, 2)^3`. -/
theorem ex41_item2 (n : ℕ) :
    (3 / 4 : ℚ) * ∑ k ∈ Finset.Icc 1 n, (Nat.choose k 1 : ℚ) ^ 5 +
        (1 / 4 : ℚ) * ∑ k ∈ Finset.Icc 1 n, (Nat.choose k 1 : ℚ) ^ 3 =
      (Nat.choose (n + 1) 2 : ℚ) ^ 3 := by
  have hm3 := sum_Icc_mul_gosperKarajiRemainder (m := 3) (by decide) (fun k : ℕ ↦ (k : ℚ)) n
  rw [partialSumSeq_natCast_eq_choose_two] at hm3
  rw [← hm3, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [gosperKarajiRemainder_three, partialSumSeq_natCast_eq_choose_two, choose_add_one_two_rat,
    Nat.choose_one_right]
  ring

/-- Example 4.1, item 3 (`m = 4`) in `ℚ`:
`(1/2) ∑_{k=1}^n C(k, 1)^7 + (1/2) ∑_{k=1}^n C(k, 1)^5 = C(n+1, 2)^4`. -/
theorem ex41_item3 (n : ℕ) :
    (1 / 2 : ℚ) * ∑ k ∈ Finset.Icc 1 n, (Nat.choose k 1 : ℚ) ^ 7 +
        (1 / 2 : ℚ) * ∑ k ∈ Finset.Icc 1 n, (Nat.choose k 1 : ℚ) ^ 5 =
      (Nat.choose (n + 1) 2 : ℚ) ^ 4 := by
  have hm4 := sum_Icc_mul_gosperKarajiRemainder (m := 4) (by decide) (fun k : ℕ ↦ (k : ℚ)) n
  rw [partialSumSeq_natCast_eq_choose_two] at hm4
  rw [← hm4, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [gosperKarajiRemainder_four, partialSumSeq_natCast_eq_choose_two, choose_add_one_two_rat,
    Nat.choose_one_right]
  ring

/-! ### Example 4.2: `t_k = 1/k`, `s_k = H_k` -/

private lemma partialSumSeq_inv_eq_harmonic (k : ℕ) :
    partialSumSeq (fun i : ℕ ↦ (1 : ℚ) / (i : ℚ)) k = harmonic k := by
  induction k with
  | zero => simp [partialSumSeq_zero]
  | succ k ih => rw [partialSumSeq_succ, ih, harmonic_succ, one_div]

/-- The harmonic term `t n = (n : ℚ)⁻¹` is hypergeometric from index `1`. -/
theorem ex42_isHypergeometric : Seq.IsHypergeometric (fun n : ℕ ↦ (n : ℚ)⁻¹) := by
  refine ⟨1, algebraMap ℚ[X] ℚ⟮X⟯ Polynomial.X / algebraMap ℚ[X] ℚ⟮X⟯ (Polynomial.X + 1), ?_⟩
  refine Seq.hasRationalRatioFrom_of_rec (fun n hn ↦ ?_) (fun n _ ↦ ?_) (fun n hn ↦ ?_)
  · exact inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  · have hn1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    simpa [Nat.cast_add, Nat.cast_one] using hn1
  · have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    rw [Nat.cast_add, Nat.cast_one] at hn1
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, Nat.cast_add,
      Nat.cast_one]
    rw [mul_inv_cancel₀ hn1, mul_inv_cancel₀ hn0]

/-- Negative witness explaining `gosper(1/k) = FAIL`: `t n = (n : ℚ)⁻¹` admits no
hypergeometric antidifference. -/
theorem ex42_gosper_fail :
    ¬ ∃ s : ℕ → ℚ, Seq.IsHypergeometric s ∧
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → s n - s (n - 1) = (n : ℚ)⁻¹ :=
  Seq.not_exists_hypergeometric_antidifference_inv_nat

/-- Example 4.2, item 1 (`m = 1`) in `ℚ`: `∑_{k=1}^n 1 / k = H_n`. -/
theorem ex42_item1 (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (1 : ℚ) / (k : ℚ) = harmonic n := by
  rw [← partialSumSeq_def, partialSumSeq_inv_eq_harmonic]

/-- Example 4.2, item 1 (`m = 1`) in `ℝ`: `∑_{k=1}^n 1 / k = H_{n,1}`. -/
theorem ex42_item1_real (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) = Harmonic.genHarmonic n 1 := by
  have hcast := congrArg (Rat.cast (K := ℝ)) (ex42_item1 n)
  rw [Harmonic.genHarmonic_one, ← hcast, Rat.cast_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  push_cast
  rfl

/-- Example 4.2, item 2 (`m = 2`) in `ℚ`:
`∑_{k=1}^n (1 / k) * H_k = (1 / 2) * H_n^2 + (1 / 2) * ∑_{k=1}^n 1 / k^2`. -/
theorem ex42_item2 (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (1 : ℚ) / (k : ℚ) * harmonic k =
      (1 / 2 : ℚ) * (harmonic n) ^ 2 +
        (1 / 2 : ℚ) * ∑ k ∈ Finset.Icc 1 n, (1 : ℚ) / (k : ℚ) ^ 2 := by
  have hm2 := sum_Icc_mul_gosperKarajiRemainder (m := 2) (by decide)
    (fun k : ℕ ↦ (1 : ℚ) / (k : ℚ)) n
  simp_rw [gosperKarajiRemainder_two, partialSumSeq_inv_eq_harmonic] at hm2
  have hsplit : (∑ k ∈ Finset.Icc 1 n,
        (1 : ℚ) / (k : ℚ) * (2 * harmonic k - (1 : ℚ) / (k : ℚ))) =
      2 * (∑ k ∈ Finset.Icc 1 n, (1 : ℚ) / (k : ℚ) * harmonic k) -
        ∑ k ∈ Finset.Icc 1 n, (1 : ℚ) / (k : ℚ) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hsplit] at hm2
  linarith

/-- Example 4.2, item 2 (`m = 2`) in `ℝ` using `Harmonic.genHarmonic`. -/
theorem ex42_item2_real (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) * Harmonic.genHarmonic k 1 =
      (1 / 2 : ℝ) * (Harmonic.genHarmonic n 1) ^ 2 +
        (1 / 2 : ℝ) * Harmonic.genHarmonic n 2 := by
  have hcast := congrArg (Rat.cast (K := ℝ)) (ex42_item2 n)
  push_cast at hcast
  rw [Harmonic.genHarmonic_one, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
    Harmonic.genHarmonic_natCast]
  have hrhs : (∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) ^ (2 : ℕ)) =
      ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) ^ 2 := rfl
  have hlhs : (∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) * Harmonic.genHarmonic k 1) =
      ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) * (harmonic k : ℝ) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Harmonic.genHarmonic_one]
  rw [hlhs, hrhs]
  simpa using hcast

/-- Example 4.2, item 3 (`m = 3`) in `ℚ`:
`∑_{k=1}^n (1/k) H_k^2 - ∑_{k=1}^n (1/k^2) H_k = (1/3) H_n^3 - (1/3) ∑_{k=1}^n 1/k^3`. -/
theorem ex42_item3 (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, (1 : ℚ) / (k : ℚ) * (harmonic k) ^ 2) -
        (∑ k ∈ Finset.Icc 1 n, (1 : ℚ) / (k : ℚ) ^ 2 * harmonic k) =
      (1 / 3 : ℚ) * (harmonic n) ^ 3 -
        (1 / 3 : ℚ) * ∑ k ∈ Finset.Icc 1 n, (1 : ℚ) / (k : ℚ) ^ 3 := by
  have hm3 := sum_Icc_mul_gosperKarajiRemainder (m := 3) (by decide)
    (fun k : ℕ ↦ (1 : ℚ) / (k : ℚ)) n
  simp_rw [gosperKarajiRemainder_three, partialSumSeq_inv_eq_harmonic] at hm3
  have hsplit : (∑ k ∈ Finset.Icc 1 n,
        (1 : ℚ) / (k : ℚ) *
          (3 * (harmonic k) ^ 2 - 3 * harmonic k * ((1 : ℚ) / (k : ℚ)) +
            ((1 : ℚ) / (k : ℚ)) ^ 2)) =
      3 * (∑ k ∈ Finset.Icc 1 n, (1 : ℚ) / (k : ℚ) * (harmonic k) ^ 2) -
        3 * (∑ k ∈ Finset.Icc 1 n, (1 : ℚ) / (k : ℚ) ^ 2 * harmonic k) +
        ∑ k ∈ Finset.Icc 1 n, (1 : ℚ) / (k : ℚ) ^ 3 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hsplit] at hm3
  linarith

/-- Example 4.2, item 3 (`m = 3`) in `ℝ` using `Harmonic.genHarmonic`. -/
theorem ex42_item3_real (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) * (Harmonic.genHarmonic k 1) ^ 2) -
        (∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) ^ 2 * Harmonic.genHarmonic k 1) =
      (1 / 3 : ℝ) * (Harmonic.genHarmonic n 1) ^ 3 -
        (1 / 3 : ℝ) * Harmonic.genHarmonic n 3 := by
  have hcast := congrArg (Rat.cast (K := ℝ)) (ex42_item3 n)
  push_cast at hcast
  rw [Harmonic.genHarmonic_one, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
    Harmonic.genHarmonic_natCast]
  have hrhs : (∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) ^ (3 : ℕ)) =
      ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) ^ 3 := rfl
  have hlhs1 : (∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) * (Harmonic.genHarmonic k 1) ^ 2) =
      ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) * (harmonic k : ℝ) ^ 2 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Harmonic.genHarmonic_one]
  have hlhs2 : (∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) ^ 2 * Harmonic.genHarmonic k 1) =
      ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) ^ 2 * (harmonic k : ℝ) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Harmonic.genHarmonic_one]
  rw [hlhs1, hlhs2, hrhs]
  simpa using hcast

end Papers.arxiv_2212_10979

end
