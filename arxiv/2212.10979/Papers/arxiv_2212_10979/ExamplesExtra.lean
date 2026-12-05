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
public import Papers.arxiv_2212_10979.GosperKaraji

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4: Gosper-Karaji Examples (Examples 4.3–4.4 and Erratum 7)

This module formalizes Section 4 (*Maple Package Implementation*, lines 688–838) of Hossein
Teimoori Faal, *On Gosper-Karaji algebraic Identities* (`arXiv:2212.10979`,
`GosperKarajiDec2022.tex`), covering Examples 4.3 and 4.4
(Examples 4.1–4.2 live in `Papers.arxiv_2212_10979.Examples`):

1. **Example 4.3 (`t_k = 1/(k(k+1))`, `s_k = 1 - 1/(k+1)`) and Erratum 7**: explicit Gosper
   decomposition and polynomial solution certifying that `1/(k(k+1))` admits a hypergeometric
   antidifference (`Papers.arxiv_2212_10979.ex43_gosper_antidiff`), refutation of the
   mis-transcribed antidifference
   (`Papers.arxiv_2212_10979.erratum_ex43_maple_antidiff_counterexample`), the $m = 1$ and
   $m = 3$ identities (`Papers.arxiv_2212_10979.ex43_item1`,
   `Papers.arxiv_2212_10979.ex43_item3`), and for $m = 2$ a counterexample at `n = 1`
   (`Papers.arxiv_2212_10979.erratum7_ex43_item2_counterexample`), the repaired identity
   (`Papers.arxiv_2212_10979.ex43_item2_repaired`,
   `Papers.arxiv_2212_10979.ex43_item2_repaired_choose`), and the telescoping sum for
   $1 - (n+1)^{-2}$ (`Papers.arxiv_2212_10979.ex43_item2_rhs_telescoping`).
2. **Example 4.4 (`t_k = (4k + 1) k! / (2k + 1)!`)**: rational-ratio certificate
   (`Papers.arxiv_2212_10979.ex44_hasRationalRatio`), Gosper antidifference witness
   (`Papers.arxiv_2212_10979.ex44_gosper_antidiff`), non-hypergeometricity of the `+2`-shifted
   partial-sum sequence (`Papers.arxiv_2212_10979.ex44_not_isHypergeometric_shifted`), and the
   $m = 1, 2$ identities (`Papers.arxiv_2212_10979.ex44_item1`,
   `Papers.arxiv_2212_10979.ex44_item2`) derived via
   `Papers.arxiv_2212_10979.karaji_L_sum_2d_zero`.

## Main declarations

- **Example 4.3 & Erratum 7**: `Papers.arxiv_2212_10979.ex43_gosper_antidiff`,
  `Papers.arxiv_2212_10979.erratum_ex43_maple_antidiff_counterexample`,
  `Papers.arxiv_2212_10979.ex43_item1`,
  `Papers.arxiv_2212_10979.erratum7_ex43_item2_counterexample`,
  `Papers.arxiv_2212_10979.ex43_item2_repaired`,
  `Papers.arxiv_2212_10979.ex43_item2_repaired_choose`,
  `Papers.arxiv_2212_10979.ex43_item2_rhs_telescoping`,
  `Papers.arxiv_2212_10979.ex43_item3`
- **Example 4.4**: `Papers.arxiv_2212_10979.ex44_hasRationalRatio`,
  `Papers.arxiv_2212_10979.ex44_gosper_antidiff`,
  `Papers.arxiv_2212_10979.ex44_not_isHypergeometric_shifted`,
  `Papers.arxiv_2212_10979.ex44_item1`,
  `Papers.arxiv_2212_10979.ex44_item2`

## Source correspondence

- `GosperKarajiDec2022.tex`, Section 4 (lines 688–838; Examples
  4.1–4.2 in lines 523–682 live in `Papers.arxiv_2212_10979.Examples`):
  - Example 4.3 (lines 688–765): `Papers.arxiv_2212_10979.ex43_gosper_antidiff`,
    `Papers.arxiv_2212_10979.erratum_ex43_maple_antidiff_counterexample`,
    `Papers.arxiv_2212_10979.ex43_item1`,
    `Papers.arxiv_2212_10979.erratum7_ex43_item2_counterexample`,
    `Papers.arxiv_2212_10979.ex43_item2_repaired`,
    `Papers.arxiv_2212_10979.ex43_item2_repaired_choose`,
    `Papers.arxiv_2212_10979.ex43_item2_rhs_telescoping`,
    `Papers.arxiv_2212_10979.ex43_item3`
  - Example 4.4 (lines 781–838; ignoring commented `% \item` on line 830):
    `Papers.arxiv_2212_10979.ex44_hasRationalRatio`,
    `Papers.arxiv_2212_10979.ex44_gosper_antidiff`,
    `Papers.arxiv_2212_10979.ex44_not_isHypergeometric_shifted`,
    `Papers.arxiv_2212_10979.ex44_item1`,
    `Papers.arxiv_2212_10979.ex44_item2`

## Formalization Notes

1. **Example 4.3 / Example 4.4 Maple box and antidifference swap (lines 697–705 and 795–796)**:
   Example 4.3 reports `gosper(1/(k(k+1))) = FAIL` and writes $s_k = 2 - \frac{k!}{(2k+1)!}$,
   while Example 4.4's Maple listing shows `gosper(1/(k(k+1)))` returning $1 - \frac{1}{k+1}$.
   In fact, $t_k = \frac{1}{k(k+1)}$ is Gosper-summable with hypergeometric antidifference
   $1 - \frac{1}{k+1}$ (`Papers.arxiv_2212_10979.ex43_gosper_antidiff`), whereas
   $2 - \frac{k!}{(2k+1)!}$ fails the difference equation at $k = 1$ (`5/6 ≠ 1/2`,
   `Papers.arxiv_2212_10979.erratum_ex43_maple_antidiff_counterexample`) and instead is the
   shifted partial sum for Example 4.4 (`Papers.arxiv_2212_10979.ex44_gosper_antidiff`).
2. **Erratum 7 (Example 4.3, item 2, lines 722–727)**: The printed identity
   $\sum_{k=1}^n \binom{k+1}{1}^{-2} + \frac{1}{4} \sum_{k=1}^n \binom{k+1}{2}^{-2} =
   1 - (n+1)^{-2}$
   fails at $n = 1$ (`1/2 ≠ 3/4`,
   `Papers.arxiv_2212_10979.erratum7_ex43_item2_counterexample`). The Gosper-Karaji identity at
   $m = 2$ has factor $2$ on the first sum, subtraction on the second sum, and RHS
   $(1 - (n+1)^{-1})^2 = \binom{n}{1}^2 / \binom{n+1}{1}^2$
   (`Papers.arxiv_2212_10979.ex43_item2_repaired`,
   `Papers.arxiv_2212_10979.ex43_item2_repaired_choose`), while $1 - (n+1)^{-2}$ equals the
   telescoping sum of $(2k + 1) / (k^2 (k + 1)^2)$
   (`Papers.arxiv_2212_10979.ex43_item2_rhs_telescoping`).
3. **Example 4.4 formalization notes (lines 781–838)**: The lead-in mentions $m = 1, 2, 3$ while
   the compiled list contains items $1$ and $2$ (`% \item` on line 830 is commented out). Moreover,
   the unshifted Gosper antidifference $f_k = -\frac{k!}{(2k+1)!}$ is hypergeometric
   (`Papers.arxiv_2212_10979.ex44_gosper_antidiff`), whereas the `+2`-shifted partial-sum sequence
   $s_k = 2 - \frac{k!}{(2k+1)!}$ is not hypergeometric
   (`Papers.arxiv_2212_10979.ex44_not_isHypergeometric_shifted`).
-/

public section

namespace Papers.arxiv_2212_10979

open Finset PaperLib
open scoped Polynomial RatFunc

private lemma choose_add_one_two_rat (k : ℕ) :
    (Nat.choose (k + 1) 2 : ℚ) = (k : ℚ) * ((k : ℚ) + 1) / 2 := by
  induction k with
  | zero => simp [Nat.choose]
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    push_cast
    rw [ih]
    ring

private lemma choose_two_rat (k : ℕ) :
    (Nat.choose k 2 : ℚ) = (k : ℚ) * ((k : ℚ) - 1) / 2 := by
  cases k with
  | zero => simp [Nat.choose]
  | succ k =>
    rw [choose_add_one_two_rat]
    push_cast
    ring

/-! ### Example 4.3: `t_k = 1/(k(k+1))`, `s_k = 1 - 1/(k+1)`, and Erratum 7 -/

private lemma partialSumSeq_ex43_eq (k : ℕ) :
    partialSumSeq (fun i : ℕ ↦ ((i : ℚ) * ((i : ℚ) + 1))⁻¹) k = 1 - ((k : ℚ) + 1)⁻¹ := by
  induction k with
  | zero => simp [partialSumSeq_zero]
  | succ k ih =>
    rw [partialSumSeq_succ, ih]
    have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
    have hk2 : (k : ℚ) + 2 ≠ 0 := by positivity
    push_cast
    field_simp [hk1, hk2]
    ring

/-- Example 4.3: `t k = (k * (k + 1))⁻¹` is hypergeometric from `1` with ratio `X / (X + 2)` and
admits the hypergeometric antidifference `s k = 1 - (k + 1)⁻¹`, witnessed via the Gosper
decomposition `(1, X - 1, X + 1)` of `(X - 1) / (X + 1)` and polynomial solution `-1`. -/
theorem ex43_gosper_antidiff :
    let t : ℕ → ℚ := fun k ↦ ((k : ℚ) * ((k : ℚ) + 1))⁻¹
    let s : ℕ → ℚ := fun k ↦ 1 - ((k : ℚ) + 1)⁻¹
    let p : ℚ[X] := 1
    let q : ℚ[X] := Polynomial.X - 1
    let r : ℚ[X] := Polynomial.X + 1
    let fPoly : ℚ[X] := -1
    Seq.HasRationalRatioFrom t 1 (RatFunc.X / (RatFunc.X + 2)) ∧
      Seq.IsHypergeometric t ∧ Seq.IsHypergeometric s ∧
      s 0 = 0 ∧ (∀ k : ℕ, 1 ≤ k → s k - s (k - 1) = t k) ∧
      RatFunc.IsGosperDecomposition
        (RatFunc.translationAut (-1 : ℚ) (RatFunc.X / (RatFunc.X + 2))) p q r ∧
      Polynomial.IsGosperPolySolution p q r fPoly := by
  intro t s p q r fPoly
  have htRatio : Seq.HasRationalRatioFrom t 1 (RatFunc.X / (RatFunc.X + 2)) := by
    have hrat : (RatFunc.X / (RatFunc.X + 2) : ℚ⟮X⟯) =
        algebraMap ℚ[X] ℚ⟮X⟯ Polynomial.X / algebraMap ℚ[X] ℚ⟮X⟯ (Polynomial.X + 2) := by
      simp [map_ofNat]
    rw [hrat]
    refine Seq.hasRationalRatioFrom_of_rec (fun n hn ↦ ?_) (fun n _ ↦ ?_) (fun n hn ↦ ?_)
    · have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hn1 : (n : ℚ) + 1 ≠ 0 := by positivity
      exact inv_ne_zero (mul_ne_zero hn0 hn1)
    · simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat]
      positivity
    · have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hn1 : (n : ℚ) + 1 ≠ 0 := by positivity
      have hn2 : (n : ℚ) + 2 ≠ 0 := by positivity
      dsimp only [t]
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat,
        Nat.cast_add, Nat.cast_one]
      field_simp [hn0, hn1, hn2]
      ring
  have hsc : Polynomial.IsShiftCoprime q r := by
    rw [Polynomial.isShiftCoprime_iff]
    intro j
    have hj : (j : ℚ) + 2 ≠ 0 := by positivity
    refine ⟨-Polynomial.C (((j : ℚ) + 2)⁻¹), Polynomial.C (((j : ℚ) + 2)⁻¹), ?_⟩
    have hlin : -Polynomial.C (((j : ℚ) + 2)⁻¹) * q +
        Polynomial.C (((j : ℚ) + 2)⁻¹) * (r.comp (Polynomial.X + Polynomial.C (j : ℚ))) =
        Polynomial.C (((j : ℚ) + 2)⁻¹ * ((j : ℚ) + 2)) := by
      dsimp only [q, r]
      simp only [Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp, map_mul, map_add,
        Polynomial.C_ofNat]
      ring
    rw [hlin, inv_mul_cancel₀ hj, Polynomial.C_1]
  have hdecomp : RatFunc.IsGosperDecomposition
      (RatFunc.translationAut (-1 : ℚ) (RatFunc.X / (RatFunc.X + 2))) p q r := by
    rw [RatFunc.isGosperDecomposition_iff]
    refine ⟨one_ne_zero, Polynomial.X_add_C_ne_zero 1, ?_, hsc⟩
    have htr : RatFunc.translationAut (-1 : ℚ) (RatFunc.X / (RatFunc.X + 2)) =
        (RatFunc.X - 1) / (RatFunc.X + 1) := by
      rw [map_div₀, map_add, map_ofNat, RatFunc.translationAut_X, map_neg, map_one,
        ← sub_eq_add_neg]
      ring
    rw [htr]
    simp [p, q, r]
  have hsol : Polynomial.IsGosperPolySolution p q r fPoly := by
    rw [Polynomial.isGosperPolySolution_iff]
    dsimp only [p, q, r, fPoly]
    simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.one_comp, Polynomial.neg_comp]
    ring
  have hs : Seq.IsHypergeometric s := by
    refine ⟨1, algebraMap ℚ[X] ℚ⟮X⟯ ((Polynomial.X + 1) ^ 2) /
        algebraMap ℚ[X] ℚ⟮X⟯ (Polynomial.X * (Polynomial.X + 2)), ?_⟩
    refine Seq.hasRationalRatioFrom_of_rec (fun n hn ↦ ?_) (fun n hn ↦ ?_) (fun n hn ↦ ?_)
    · have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hn1 : (n : ℚ) + 1 ≠ 0 := by positivity
      dsimp only [s]
      have hsub : (1 : ℚ) - ((n : ℚ) + 1)⁻¹ = (n : ℚ) / ((n : ℚ) + 1) := by
        field_simp [hn1]
        ring
      rw [hsub]
      exact div_ne_zero hn0 hn1
    · have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hn2 : (n : ℚ) + 2 ≠ 0 := by positivity
      simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_ofNat]
      exact mul_ne_zero hn0 hn2
    · have hn1 : (n : ℚ) + 1 ≠ 0 := by positivity
      have hn2 : (n : ℚ) + 2 ≠ 0 := by positivity
      dsimp only [s]
      simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_ofNat,
        Polynomial.eval_pow, Polynomial.eval_one, Nat.cast_add, Nat.cast_one]
      field_simp [hn1, hn2]
      ring
  have hs0 : s 0 = 0 := by simp [s]
  have hdiff : ∀ k : ℕ, 1 ≤ k → s k - s (k - 1) = t k := by
    intro k hk
    have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
    dsimp only [s, t]
    rw [Nat.cast_sub hk, Nat.cast_one, sub_add_cancel]
    field_simp [hk0, hk1]
    ring
  exact ⟨htRatio, htRatio.isHypergeometric, hs, hs0, hdiff, hdecomp, hsol⟩

/-- Counterexample refuting the mis-transcribed antidifference `s_k = 2 - k! / (2k + 1)!` in
Example 4.3 (line 704) for `t_k = 1 / (k * (k + 1))` at `k = 1`: `5 / 6 ≠ 1 / 2`. -/
theorem erratum_ex43_maple_antidiff_counterexample :
    let sBad : ℕ → ℚ := fun k ↦ 2 - (k.factorial : ℚ) / ((2 * k + 1).factorial : ℚ)
    sBad 1 - sBad 0 ≠ ((1 : ℚ) * ((1 : ℚ) + 1))⁻¹ := by
  intro sBad
  dsimp only [sBad]
  norm_num [Nat.factorial]

/-- Example 4.3, item 1 (`m = 1`):
`(1/2) ∑_{k=1}^n 1 / C(k+1, 2) = 1 - 1 / (n + 1)`. -/
theorem ex43_item1 (n : ℕ) :
    (1 / 2 : ℚ) * ∑ k ∈ Finset.Icc 1 n, (1 : ℚ) / (Nat.choose (k + 1) 2 : ℚ) =
      1 - (1 : ℚ) / ((n : ℚ) + 1) := by
  have hm1 := sum_Icc_mul_gosperKarajiRemainder (m := 1) (by decide)
    (fun k : ℕ ↦ ((k : ℚ) * ((k : ℚ) + 1))⁻¹) n
  rw [partialSumSeq_ex43_eq] at hm1
  simp only [pow_one, one_div] at hm1 ⊢
  rw [← hm1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1_nat : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
  rw [gosperKarajiRemainder_one, choose_add_one_two_rat]
  field_simp [hk0, hk1]

/-- Counterexample refuting the printed identity in Example 4.3, item 2 (lines 722–727) at
`n = 1`: `(1 / 4) + (1 / 4) = 1 / 2 ≠ 3 / 4 = 1 - 1 / 4`. -/
theorem erratum7_ex43_item2_counterexample :
    (∑ k ∈ Finset.Icc 1 1, (1 : ℚ) / (Nat.choose (k + 1) 1 : ℚ) ^ 2) +
        (1 / 4 : ℚ) * (∑ k ∈ Finset.Icc 1 1, (1 : ℚ) / (Nat.choose (k + 1) 2 : ℚ) ^ 2) ≠
      1 - (1 : ℚ) / ((1 : ℚ) + 1) ^ 2 := by
  rw [Finset.Icc_self, Finset.sum_singleton]
  norm_num [Nat.choose]

/-- Repaired Example 4.3, item 2 (`m = 2`) in `(1 - 1/(n+1))^2` form:
`2 ∑_{k=1}^n 1 / C(k+1, 1)^2 - (1/4) ∑_{k=1}^n 1 / C(k+1, 2)^2 = (1 - 1/(n+1))^2`. -/
theorem ex43_item2_repaired (n : ℕ) :
    2 * ∑ k ∈ Finset.Icc 1 n, (1 : ℚ) / (Nat.choose (k + 1) 1 : ℚ) ^ 2 -
        (1 / 4 : ℚ) * ∑ k ∈ Finset.Icc 1 n, (1 : ℚ) / (Nat.choose (k + 1) 2 : ℚ) ^ 2 =
      (1 - (1 : ℚ) / ((n : ℚ) + 1)) ^ 2 := by
  have hm2 := sum_Icc_mul_gosperKarajiRemainder (m := 2) (by decide)
    (fun k : ℕ ↦ ((k : ℚ) * ((k : ℚ) + 1))⁻¹) n
  simp_rw [gosperKarajiRemainder_two, partialSumSeq_ex43_eq] at hm2
  simp only [one_div] at hm2 ⊢
  rw [← hm2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1_nat : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
  rw [Nat.choose_one_right, choose_add_one_two_rat]
  push_cast
  field_simp [hk0, hk1]
  ring

/-- Repaired Example 4.3, item 2 (`m = 2`) in binomial-quotient form:
`2 ∑_{k=1}^n 1 / C(k+1, 1)^2 - (1/4) ∑_{k=1}^n 1 / C(k+1, 2)^2 = C(n, 1)^2 / C(n+1, 1)^2`. -/
theorem ex43_item2_repaired_choose (n : ℕ) :
    2 * ∑ k ∈ Finset.Icc 1 n, (1 : ℚ) / (Nat.choose (k + 1) 1 : ℚ) ^ 2 -
        (1 / 4 : ℚ) * ∑ k ∈ Finset.Icc 1 n, (1 : ℚ) / (Nat.choose (k + 1) 2 : ℚ) ^ 2 =
      (Nat.choose n 1 : ℚ) ^ 2 / (Nat.choose (n + 1) 1 : ℚ) ^ 2 := by
  rw [ex43_item2_repaired n, Nat.choose_one_right, Nat.choose_one_right]
  have hn1 : (n : ℚ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp [hn1]
  ring

/-- Telescoping identity whose RHS matches the printed RHS of Example 4.3, item 2:
`∑_{k=1}^n (2k + 1) / (k^2 (k + 1)^2) = 1 - 1 / (n + 1)^2`. -/
theorem ex43_item2_rhs_telescoping (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (2 * (k : ℚ) + 1) / ((k : ℚ) ^ 2 * ((k : ℚ) + 1) ^ 2) =
      1 - (1 : ℚ) / ((n : ℚ) + 1) ^ 2 := by
  have htel := sum_Icc_sub_prev_of_zero
    (F := fun k : ℕ ↦ 1 - (1 : ℚ) / ((k : ℚ) + 1) ^ 2) (by norm_num) n
  rw [← htel]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1_nat : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
  rw [Nat.cast_sub hk1_nat, Nat.cast_one, sub_add_cancel]
  field_simp [hk0, hk1]
  ring

/-- Example 4.3, item 3 (`m = 3`):
`(12/8) ∑_{k=1}^n C(k+1, 2) C(k, 2) / C(k+1, 2)^3 + (1/8) ∑_{k=1}^n 1 / C(k+1, 2)^3 =
C(n, 1)^3 / C(n+1, 1)^3`. -/
theorem ex43_item3 (n : ℕ) :
    (12 / 8 : ℚ) *
        ∑ k ∈ Finset.Icc 1 n,
          ((Nat.choose (k + 1) 2 : ℚ) * (Nat.choose k 2 : ℚ)) /
            (Nat.choose (k + 1) 2 : ℚ) ^ 3 +
      (1 / 8 : ℚ) * ∑ k ∈ Finset.Icc 1 n, (1 : ℚ) / (Nat.choose (k + 1) 2 : ℚ) ^ 3 =
      (Nat.choose n 1 : ℚ) ^ 3 / (Nat.choose (n + 1) 1 : ℚ) ^ 3 := by
  have hm3 := sum_Icc_mul_gosperKarajiRemainder (m := 3) (by decide)
    (fun k : ℕ ↦ ((k : ℚ) * ((k : ℚ) + 1))⁻¹) n
  simp_rw [gosperKarajiRemainder_three, partialSumSeq_ex43_eq] at hm3
  have hrhs : (1 - ((n : ℚ) + 1)⁻¹) ^ 3 =
      (Nat.choose n 1 : ℚ) ^ 3 / (Nat.choose (n + 1) 1 : ℚ) ^ 3 := by
    have hn1 : (n : ℚ) + 1 ≠ 0 := by positivity
    rw [Nat.choose_one_right, Nat.choose_one_right]
    push_cast
    field_simp [hn1]
    ring
  rw [← hrhs, ← hm3, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1_nat : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
  rw [choose_add_one_two_rat, choose_two_rat]
  field_simp [hk0, hk1]
  ring

/-! ### Example 4.4: `t_k = (4k + 1) k! / (2k + 1)!` -/

private lemma ex44_u_succ (k : ℕ) :
    ((k + 1).factorial : ℚ) / ((2 * (k + 1) + 1).factorial : ℚ) =
      ((k.factorial : ℚ) / ((2 * k + 1).factorial : ℚ)) / (2 * (2 * (k : ℚ) + 3)) := by
  have h2k3 : 2 * (k + 1) + 1 = (2 * k + 2) + 1 := by omega
  have h2k2 : 2 * k + 2 = (2 * k + 1) + 1 := by omega
  rw [h2k3, Nat.factorial_succ, h2k2, Nat.factorial_succ, Nat.factorial_succ]
  have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
  have h2k1 : 2 * (k : ℚ) + 3 ≠ 0 := by positivity
  have hfac : ((2 * k + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  push_cast
  field_simp [hk1, h2k1, hfac]
  ring

private lemma ex44_u_diff {k : ℕ} (hk : 1 ≤ k) :
    ((k - 1).factorial : ℚ) / ((2 * (k - 1) + 1).factorial : ℚ) -
        (k.factorial : ℚ) / ((2 * k + 1).factorial : ℚ) =
      (4 * (k : ℚ) + 1) * (k.factorial : ℚ) / ((2 * k + 1).factorial : ℚ) := by
  rcases k with _ | k
  · omega
  · rw [Nat.succ_sub_one, mul_div_assoc, ex44_u_succ]
    have h2k3 : 2 * (k : ℚ) + 3 ≠ 0 := by positivity
    push_cast
    field_simp [h2k3]
    ring

private lemma ex44_u_le_inv_pow {n d : ℕ} (hn : d ≤ n) :
    (n.factorial : ℚ) / ((2 * n + 1).factorial : ℚ) ≤ 1 / ((n : ℚ) + 1) ^ (d + 1) := by
  have hpow : ∀ j : ℕ, (n + 1) ^ j * n.factorial ≤ (n + j).factorial := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', mul_assoc, Nat.add_succ n j, Nat.factorial_succ]
      exact Nat.mul_le_mul (by omega) ih
  have hle : (n + 1) ^ (d + 1) * n.factorial ≤ (2 * n + 1).factorial := by
    have h1 := hpow (n + 1)
    have h2 : n + (n + 1) = 2 * n + 1 := by omega
    have h3 : (n + 1) ^ (d + 1) ≤ (n + 1) ^ (n + 1) :=
      Nat.pow_le_pow_right (Nat.succ_pos n) (by omega)
    rw [h2] at h1
    exact (Nat.mul_le_mul_right _ h3).trans h1
  have hq : ((n : ℚ) + 1) ^ (d + 1) * (n.factorial : ℚ) ≤ ((2 * n + 1).factorial : ℚ) := by
    exact_mod_cast hle
  have hden : (0 : ℚ) < ((2 * n + 1).factorial : ℚ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hpow_pos : (0 : ℚ) < ((n : ℚ) + 1) ^ (d + 1) := by positivity
  rw [div_le_div_iff₀ hden hpow_pos, one_mul]
  linarith

/-- Rational-ratio certificate for `t k = (4k + 1) k! / (2k + 1)!` from index `0`. -/
theorem ex44_hasRationalRatio :
    Seq.HasRationalRatioFrom
      (fun k : ℕ ↦ (4 * (k : ℚ) + 1) * (k.factorial : ℚ) / ((2 * k + 1).factorial : ℚ)) 0
      (((4 * RatFunc.X + 5) * (RatFunc.X + 1)) /
        ((4 * RatFunc.X + 1) * (2 * RatFunc.X + 3) * (2 * RatFunc.X + 2))) := by
  let P : ℚ[X] := (4 * Polynomial.X + 5) * (Polynomial.X + 1)
  let Q : ℚ[X] := (4 * Polynomial.X + 1) * (2 * Polynomial.X + 3) * (2 * Polynomial.X + 2)
  have hrat : (((4 * RatFunc.X + 5) * (RatFunc.X + 1)) /
        ((4 * RatFunc.X + 1) * (2 * RatFunc.X + 3) * (2 * RatFunc.X + 2)) : ℚ⟮X⟯) =
      algebraMap ℚ[X] ℚ⟮X⟯ P / algebraMap ℚ[X] ℚ⟮X⟯ Q := by
    simp [P, Q, map_ofNat]
  rw [hrat]
  refine Seq.hasRationalRatioFrom_of_rec (fun n _ ↦ ?_) (fun n _ ↦ ?_) (fun n _ ↦ ?_)
  · have h4n : (0 : ℚ) < 4 * (n : ℚ) + 1 := by positivity
    have hnf : (0 : ℚ) < (n.factorial : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have h2nf : (0 : ℚ) < ((2 * n + 1).factorial : ℚ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    positivity
  · simp only [Q, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_ofNat,
      Polynomial.eval_X, Polynomial.eval_one]
    positivity
  · have ht_succ : (4 * ((n + 1 : ℕ) : ℚ) + 1) * ((n + 1).factorial : ℚ) /
        ((2 * (n + 1) + 1).factorial : ℚ) =
        (4 * (n : ℚ) + 5) * ((n.factorial : ℚ) / ((2 * n + 1).factorial : ℚ)) /
          (2 * (2 * (n : ℚ) + 3)) := by
      rw [mul_div_assoc, ex44_u_succ]
      push_cast
      ring
    have h4n : 4 * (n : ℚ) + 1 ≠ 0 := by positivity
    have h2n3 : 2 * (n : ℚ) + 3 ≠ 0 := by positivity
    have h2n2 : 2 * (n : ℚ) + 2 ≠ 0 := by positivity
    have hfac : ((2 * n + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [ht_succ]
    simp only [P, Q, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_ofNat,
      Polynomial.eval_X, Polynomial.eval_one]
    field_simp [h4n, h2n3, h2n2, hfac]

/-- Example 4.4: `t k = (4k + 1) k! / (2k + 1)!` is hypergeometric from `0`, admits the
hypergeometric Gosper antidifference `f k = -k! / (2k + 1)!` (via Gosper decomposition
`(4X + 1, 1, 4X + 2)` and polynomial solution `-1`), and the `+2`-shifted sequence
`s k = 2 - k! / (2k + 1)! = f k + 2` satisfies `s 0 = t 0 = 1` and `s k - s (k - 1) = t k`
for all `1 ≤ k`. -/
theorem ex44_gosper_antidiff :
    let t : ℕ → ℚ := fun k ↦
      (4 * (k : ℚ) + 1) * (k.factorial : ℚ) / ((2 * k + 1).factorial : ℚ)
    let f : ℕ → ℚ := fun k ↦ -(k.factorial : ℚ) / ((2 * k + 1).factorial : ℚ)
    let s : ℕ → ℚ := fun k ↦ 2 - (k.factorial : ℚ) / ((2 * k + 1).factorial : ℚ)
    let z : ℚ⟮X⟯ := ((4 * RatFunc.X + 5) * (RatFunc.X + 1)) /
      ((4 * RatFunc.X + 1) * (2 * RatFunc.X + 3) * (2 * RatFunc.X + 2))
    let p : ℚ[X] := 4 * Polynomial.X + 1
    let q : ℚ[X] := 1
    let r : ℚ[X] := 4 * Polynomial.X + 2
    let fPoly : ℚ[X] := -1
    Seq.IsHypergeometric t ∧ Seq.IsHypergeometric f ∧
      (∀ k : ℕ, 1 ≤ k → f k - f (k - 1) = t k) ∧
      s 0 = 1 ∧ t 0 = 1 ∧ (∀ k : ℕ, s k = f k + 2) ∧
      (∀ k : ℕ, 1 ≤ k → s k - s (k - 1) = t k) ∧
      RatFunc.IsGosperDecomposition (RatFunc.translationAut (-1 : ℚ) z) p q r ∧
      Polynomial.IsGosperPolySolution p q r fPoly := by
  intro t f s z p q r fPoly
  have hp_ne : p ≠ 0 := fun h0 ↦ by
    have hv := congrArg (Polynomial.eval 0) h0
    norm_num [p] at hv
  have hr_ne : r ≠ 0 := fun h0 ↦ by
    have hv := congrArg (Polynomial.eval 0) h0
    norm_num [r] at hv
  have hdecomp : RatFunc.IsGosperDecomposition (RatFunc.translationAut (-1 : ℚ) z) p q r := by
    rw [RatFunc.isGosperDecomposition_iff]
    refine ⟨hp_ne, hr_ne, ?_, Polynomial.isShiftCoprime_one_left r⟩
    let n₁ : ℚ[X] := (4 * Polynomial.X + 1) * Polynomial.X
    let d₁ : ℚ[X] := (4 * Polynomial.X - 3) * (2 * Polynomial.X + 1) * (2 * Polynomial.X)
    have hd₁_ne : d₁ ≠ 0 := fun h0 ↦ by
      have hv := congrArg (Polynomial.eval 1) h0
      norm_num [d₁] at hv
    have hpcomp : p.comp (Polynomial.X - 1) = 4 * Polynomial.X - 3 := by
      dsimp only [p]
      simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.ofNat_comp, Polynomial.X_comp,
        Polynomial.one_comp]
      ring
    have hd₂_ne : p.comp (Polynomial.X - 1) * r ≠ 0 := by
      rw [hpcomp]
      intro h0
      have hv := congrArg (Polynomial.eval 1) h0
      norm_num [r] at hv
    have htr : RatFunc.translationAut (-1 : ℚ) z =
        algebraMap ℚ[X] ℚ⟮X⟯ n₁ / algebraMap ℚ[X] ℚ⟮X⟯ d₁ := by
      dsimp only [z]
      simp only [map_div₀, map_mul, map_add, map_ofNat, map_one,
        RatFunc.translationAut_X, map_neg, n₁, d₁, map_sub, RatFunc.algebraMap_X]
      ring
    rw [htr]
    refine (div_eq_div_iff (RatFunc.algebraMap_ne_zero hd₁_ne)
      (RatFunc.algebraMap_ne_zero hd₂_ne)).mpr ?_
    rw [← map_mul, ← map_mul, hpcomp]
    congr 1
    dsimp only [n₁, d₁, p, q, r]
    ring
  have hsol : Polynomial.IsGosperPolySolution p q r fPoly := by
    rw [Polynomial.isGosperPolySolution_iff]
    dsimp only [p, q, r, fPoly]
    simp only [Polynomial.one_comp, one_mul, Polynomial.neg_comp]
    ring
  obtain ⟨hf', _⟩ := Seq.antidifference_eq_of_gosperPoly ex44_hasRationalRatio hdecomp hsol
  have hf : Seq.IsHypergeometric f := by
    refine hf'.congr_eventually ⟨0, fun n _ ↦ ?_⟩
    have h4n : 4 * (n : ℚ) + 1 ≠ 0 := by positivity
    dsimp only [t, f, p, q, fPoly]
    simp only [Polynomial.eval_one, Polynomial.eval_neg, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X, mul_neg, mul_one]
    field_simp [h4n]
  have hf_diff : ∀ k : ℕ, 1 ≤ k → f k - f (k - 1) = t k := fun k hk ↦ by
    dsimp only [f, t]
    simp only [neg_div]
    have hdiff := ex44_u_diff hk
    linarith
  have hs0 : s 0 = 1 := by norm_num [s]
  have ht0 : t 0 = 1 := by simp [t]
  have hsf : ∀ k : ℕ, s k = f k + 2 := fun k ↦ by
    dsimp only [s, f]
    ring
  have hs_diff : ∀ k : ℕ, 1 ≤ k → s k - s (k - 1) = t k := fun k hk ↦ by
    rw [hsf k, hsf (k - 1)]
    have hdiff := hf_diff k hk
    linarith
  exact ⟨ex44_hasRationalRatio.isHypergeometric, hf, hf_diff, hs0, ht0, hsf, hs_diff,
    hdecomp, hsol⟩

/-- The `+2`-shifted partial sum `s k = 2 - k! / (2k + 1)!` in Example 4.4 is not itself a
hypergeometric sequence (its ratio approaches `1` faster than any non-constant rational function),
explaining why Gosper's algorithm produces the unshifted antidifference `-k! / (2k + 1)!`. -/
theorem ex44_not_isHypergeometric_shifted :
    ¬ Seq.IsHypergeometric
        (fun k : ℕ ↦ 2 - (k.factorial : ℚ) / ((2 * k + 1).factorial : ℚ)) := by
  let u : ℕ → ℚ := fun k ↦ (k.factorial : ℚ) / ((2 * k + 1).factorial : ℚ)
  let s : ℕ → ℚ := fun k ↦ 2 - u k
  rw [Seq.isHypergeometric_iff]
  rintro ⟨k₀, hr⟩
  rw [Seq.isHypergeometricFrom_iff] at hr
  obtain ⟨r, hr'⟩ := hr
  rw [Seq.hasRationalRatioFrom_iff] at hr'
  obtain ⟨p, q, hq0, -, hrec⟩ := hr'
  let A : ℚ[X] := 4 * (2 * Polynomial.X + 3) * (p - q)
  let B : ℚ[X] := 2 * (2 * Polynomial.X + 3) * p - q
  have hAB : ∀ n : ℕ, k₀ ≤ n → A.eval (n : ℚ) = B.eval (n : ℚ) * u n := by
    intro n hn
    obtain ⟨hsn, hqn, heq⟩ := hrec n hn
    have hmul : q.eval (n : ℚ) * s (n + 1) = p.eval (n : ℚ) * s n := by
      have h := (div_eq_div_iff hsn hqn).mp heq
      linarith
    have hu_succ : u (n + 1) = u n / (2 * (2 * (n : ℚ) + 3)) := ex44_u_succ n
    have h2n3 : 2 * (n : ℚ) + 3 ≠ 0 := by positivity
    have hs_n : s n = 2 - u n := rfl
    have hs_succ : s (n + 1) = 2 - u (n + 1) := rfl
    rw [hs_n, hs_succ, hu_succ] at hmul
    simp only [A, B, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add,
      Polynomial.eval_ofNat, Polynomial.eval_X]
    field_simp [h2n3] at hmul ⊢
    linarith
  by_cases hpq : p = q
  · have hA0 : A = 0 := by simp [A, hpq]
    have hB_zero : ∀ n : ℕ, k₀ ≤ n → B.eval (n : ℚ) / (1 : ℚ[X]).eval (n : ℚ) = 0 := by
      intro n hn
      have hu_pos : (0 : ℚ) < u n := by
        dsimp only [u]
        positivity
      have hmul := hAB n hn
      rw [hA0, Polynomial.eval_zero] at hmul
      have hBn : B.eval (n : ℚ) = 0 := (mul_eq_zero.mp hmul.symm).resolve_right hu_pos.ne'
      simp [hBn]
    have hB0 : B = 0 := RatFunc.eq_zero_of_eventually_nat_eval_eq_zero one_ne_zero ⟨k₀, hB_zero⟩
    have hB_eq : B = (4 * Polynomial.X + 5) * q := by
      dsimp only [B]
      rw [hpq]
      ring
    rw [hB_eq, mul_eq_zero] at hB0
    rcases hB0 with h45 | hq_zero
    · have hc := congrArg (fun f : ℚ[X] ↦ f.coeff 1) h45
      simp at hc
    · exact hq0 hq_zero
  · have hA_ne : A ≠ 0 := by
      have h423 : (4 * (2 * Polynomial.X + 3) : ℚ[X]) ≠ 0 := by
        intro h0
        have hc := congrArg (fun f : ℚ[X] ↦ f.coeff 1) h0
        simp at hc
      exact mul_ne_zero h423 (sub_ne_zero.mpr hpq)
    let m : ℕ := A.natDegree
    let a : ℚ := A.leadingCoeff
    have ha_pos : 0 < |a| := abs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hA_ne)
    let CA : ℚ := ∑ i ∈ Finset.range m, |A.coeff i|
    let d : ℕ := B.natDegree
    let CB : ℚ := ∑ i ∈ Finset.range (d + 1), |B.coeff i|
    have hCA_nonneg : 0 ≤ CA := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hCB_nonneg : 0 ≤ CB := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    obtain ⟨K₁, hK₁⟩ := exists_nat_gt (2 * CA / |a|)
    obtain ⟨K₂, hK₂⟩ := exists_nat_gt (2 * CB / |a|)
    let n : ℕ := max (max k₀ (max d 1)) (max K₁ K₂)
    have hn_k0 : k₀ ≤ n := le_trans (le_max_left _ _) (le_max_left _ _)
    have hn_d : d ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
    have hn_1 : 1 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
    have hn_K1 : K₁ ≤ n := le_trans (le_max_left _ _) (le_max_right _ _)
    have hn_K2 : K₂ ≤ n := le_trans (le_max_right _ _) (le_max_right _ _)
    have hn1_pos : (0 : ℚ) < (n : ℚ) + 1 := by positivity
    have hn1_ge : (1 : ℚ) ≤ (n : ℚ) + 1 := by linarith
    have hn_abs : |(n : ℚ)| = (n : ℚ) := abs_of_nonneg (Nat.cast_nonneg n)
    have hA_ge_half : |a| / 2 ≤ |A.eval (n : ℚ)| := by
      have hdecomp : A.eval (n : ℚ) =
          a * (n : ℚ) ^ m + ∑ i ∈ Finset.range m, A.coeff i * (n : ℚ) ^ i := by
        rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, Polynomial.coeff_natDegree,
          add_comm]
      have htail : |∑ i ∈ Finset.range m, A.coeff i * (n : ℚ) ^ i| ≤ CA * (n : ℚ) ^ (m - 1) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ i ∈ Finset.range m, |A.coeff i * (n : ℚ) ^ i|
            = ∑ i ∈ Finset.range m, |A.coeff i| * (n : ℚ) ^ i := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [abs_mul, abs_pow, hn_abs]
          _ ≤ ∑ i ∈ Finset.range m, |A.coeff i| * (n : ℚ) ^ (m - 1) := by
                refine Finset.sum_le_sum fun i hi ↦ ?_
                have him : i ≤ m - 1 := Nat.le_pred_of_lt (Finset.mem_range.mp hi)
                have h1n : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn_1
                exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1n him) (abs_nonneg _)
          _ = CA * (n : ℚ) ^ (m - 1) := by rw [← Finset.sum_mul]
      have hCA_bound : CA * (n : ℚ) ^ (m - 1) ≤ (|a| / 2) * (n : ℚ) ^ m := by
        rcases Nat.eq_zero_or_pos m with hm0 | hmpos
        · have hCA0 : CA = 0 := by simp [CA, hm0]
          rw [hCA0, zero_mul]
          positivity
        · obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero hmpos.ne'
          have hK1_lt : 2 * CA / |a| < (n : ℚ) := lt_of_lt_of_le hK₁ (Nat.cast_le.mpr hn_K1)
          have h2CA : 2 * CA ≤ |a| * (n : ℚ) := by
            have hdiv := (div_lt_iff₀ ha_pos).mp hK1_lt
            linarith
          have hn_nn : (0 : ℚ) ≤ (n : ℚ) ^ m' := by positivity
          rw [hm']
          calc CA * (n : ℚ) ^ (m' + 1 - 1) = CA * (n : ℚ) ^ m' := by simp
            _ ≤ (|a| / 2 * (n : ℚ)) * (n : ℚ) ^ m' := by nlinarith
            _ = (|a| / 2) * (n : ℚ) ^ (m' + 1) := by rw [pow_succ']; ring
      have htri : |a| * (n : ℚ) ^ m - |∑ i ∈ Finset.range m, A.coeff i * (n : ℚ) ^ i| ≤
          |A.eval (n : ℚ)| := by
        rw [hdecomp]
        have habs := abs_sub_abs_le_abs_add (a * (n : ℚ) ^ m)
          (∑ i ∈ Finset.range m, A.coeff i * (n : ℚ) ^ i)
        rw [abs_mul, abs_pow, hn_abs] at habs
        linarith
      have h1pow : (1 : ℚ) ≤ (n : ℚ) ^ m := one_le_pow₀ (by exact_mod_cast hn_1)
      nlinarith
    have hB_up : |B.eval (n : ℚ)| ≤ CB * ((n : ℚ) + 1) ^ d := by
      rw [Polynomial.eval_eq_sum_range]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ i ∈ Finset.range (d + 1), |B.coeff i * (n : ℚ) ^ i|
          = ∑ i ∈ Finset.range (d + 1), |B.coeff i| * (n : ℚ) ^ i :=
              Finset.sum_congr rfl fun i _ ↦ by rw [abs_mul, abs_pow, hn_abs]
        _ ≤ ∑ i ∈ Finset.range (d + 1), |B.coeff i| * ((n : ℚ) + 1) ^ d := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
              have h1 : (n : ℚ) ^ i ≤ ((n : ℚ) + 1) ^ i :=
                pow_le_pow_left₀ (Nat.cast_nonneg n) (by linarith) i
              exact mul_le_mul_of_nonneg_left (h1.trans (pow_le_pow_right₀ hn1_ge hid))
                (abs_nonneg _)
        _ = CB * ((n : ℚ) + 1) ^ d := by rw [← Finset.sum_mul]
    have hu_nn : 0 ≤ u n := by dsimp only [u]; positivity
    have hAB_abs : |A.eval (n : ℚ)| = |B.eval (n : ℚ)| * u n := by
      rw [hAB n hn_k0, abs_mul, abs_of_nonneg hu_nn]
    have hup : |B.eval (n : ℚ)| * u n ≤ CB / ((n : ℚ) + 1) := by
      have h1 : |B.eval (n : ℚ)| * u n ≤ (CB * ((n : ℚ) + 1) ^ d) * (1 / ((n : ℚ) + 1) ^ (d + 1)) :=
        mul_le_mul hB_up (ex44_u_le_inv_pow hn_d) hu_nn (by positivity)
      have h2 : (CB * ((n : ℚ) + 1) ^ d) * (1 / ((n : ℚ) + 1) ^ (d + 1)) = CB / ((n : ℚ) + 1) := by
        rw [pow_succ]; field_simp [hn1_pos.ne']
      exact h1.trans_eq h2
    have hK2_lt : 2 * CB / |a| < (n : ℚ) + 1 :=
      lt_of_lt_of_le hK₂ (by have := Nat.cast_le (α := ℚ).mpr hn_K2; linarith)
    have hCB_lt : CB / ((n : ℚ) + 1) < |a| / 2 := by
      rw [div_lt_div_iff₀ hn1_pos two_pos]
      have hdiv := (div_lt_iff₀ ha_pos).mp hK2_lt
      linarith
    linarith

/-- Example 4.4, item 1 (`m = 1`):
`∑_{k=0}^n (4k + 1) k! / (2k + 1)! = 2 - n! / (2n + 1)!`. -/
theorem ex44_item1 (n : ℕ) :
    ∑ k ∈ Finset.Icc 0 n, (4 * (k : ℚ) + 1) * (k.factorial : ℚ) / ((2 * k + 1).factorial : ℚ) =
      2 - (n.factorial : ℚ) / ((2 * n + 1).factorial : ℚ) := by
  induction n with
  | zero => rw [Finset.Icc_self, Finset.sum_singleton]; norm_num [Nat.factorial]
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.zero_le (n + 1)), ih]
    have hdiff := ex44_u_diff (Nat.succ_pos n)
    rw [Nat.succ_sub_one] at hdiff
    linarith

private lemma karaji_mulTable_2d_zero_sum {R : Type*} [CommRing R] (t : ℕ → R) (n : ℕ) :
    ∑ k ∈ Finset.Icc 0 n, t k * (2 * (∑ i ∈ Finset.Icc 0 k, t i) - t k) =
      (∑ i ∈ Finset.Icc 0 n, t i) ^ 2 := by
  have h := (karaji_L_sum_2d_zero (fun i j ↦ t i * t j) n).symm
  have hlhs : (∑ k ∈ Finset.Icc 0 n,
      ((∑ i ∈ Finset.Icc 0 k, t i * t k) + (∑ j ∈ Finset.Icc 0 k, t k * t j) - t k * t k)) =
      ∑ k ∈ Finset.Icc 0 n, t k * (2 * (∑ i ∈ Finset.Icc 0 k, t i) - t k) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
  have hrhs : (∑ k ∈ Finset.Icc 0 n, ∑ i ∈ Finset.Icc 0 n, t k * t i) =
      (∑ i ∈ Finset.Icc 0 n, t i) ^ 2 := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
  rw [hlhs, hrhs] at h
  exact h

/-- Example 4.4, item 2 (`m = 2`), derived from the zero-indexed 2D Karaji L-summing identity:
`∑_{k=0}^n (4k + 3) (4k + 1) (k!^2 / (2k + 1)!^2) = 4 - n!^2 / (2n + 1)!^2`. -/
theorem ex44_item2 (n : ℕ) :
    ∑ k ∈ Finset.Icc 0 n,
        (4 * (k : ℚ) + 3) * (4 * (k : ℚ) + 1) *
          ((k.factorial : ℚ) ^ 2 / ((2 * k + 1).factorial : ℚ) ^ 2) =
      4 - (n.factorial : ℚ) ^ 2 / ((2 * n + 1).factorial : ℚ) ^ 2 := by
  let t : ℕ → ℚ := fun k ↦ (4 * (k : ℚ) + 1) * (k.factorial : ℚ) / ((2 * k + 1).factorial : ℚ)
  let u : ℕ → ℚ := fun k ↦ (k.factorial : ℚ) / ((2 * k + 1).factorial : ℚ)
  have h2d := karaji_mulTable_2d_zero_sum t n
  have hsum_eq : ∀ m : ℕ, ∑ i ∈ Finset.Icc 0 m, t i = 2 - u m := ex44_item1
  have hcongr : (∑ k ∈ Finset.Icc 0 n, t k * (2 * (∑ i ∈ Finset.Icc 0 k, t i) - t k)) =
      4 * (∑ k ∈ Finset.Icc 0 n, t k) -
        ∑ k ∈ Finset.Icc 0 n,
          (4 * (k : ℚ) + 3) * (4 * (k : ℚ) + 1) * (u k ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hsum_eq k]
    dsimp only [t, u]
    ring
  have hsq : (∑ k ∈ Finset.Icc 0 n, (4 * (k : ℚ) + 3) * (4 * (k : ℚ) + 1) * (u k ^ 2)) =
      ∑ k ∈ Finset.Icc 0 n,
        (4 * (k : ℚ) + 3) * (4 * (k : ℚ) + 1) *
          ((k.factorial : ℚ) ^ 2 / ((2 * k + 1).factorial : ℚ) ^ 2) :=
    Finset.sum_congr rfl fun k _ ↦ by dsimp only [u]; rw [div_pow]
  have hsq_n : u n ^ 2 = (n.factorial : ℚ) ^ 2 / ((2 * n + 1).factorial : ℚ) ^ 2 := by
    dsimp only [u]; rw [div_pow]
  rw [hcongr, hsum_eq n, hsq] at h2d
  linarith [show (2 - u n) ^ 2 = 4 - 4 * u n + u n ^ 2 by ring]

end Papers.arxiv_2212_10979

end
