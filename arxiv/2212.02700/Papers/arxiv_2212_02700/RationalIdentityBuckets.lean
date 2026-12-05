module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangdong Wen, "A symmetric chain
   decomposition of $L(5,n)$", arXiv:2212.02700, https://arxiv.org/abs/2212.02700. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2212_02700.RationalIdentityFactors

import Mathlib.Tactic.Ring

/-!
# Bucket Expansions for the Rational Generating Functions $C_1, \dots, C_9$

This module expands each closed-form rational generating function `fam1Rat`..`fam9Rat` into a
linear combination of canonical denominator buckets `ratD0`..`ratD102`.

## Main declarations

- `Papers.arxiv_2212_02700.fam1Rat_buckets` .. `Papers.arxiv_2212_02700.fam9Rat_buckets`.

## Source correspondence

Source file: `main.tex` (`arXiv:2212.02700`, Section 4).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_02700

/-- Canonical denominator-bucket expansion of `fam1Rat`. -/
theorem fam1Rat_buckets {K : Type*} [Field K] (x : Fin 6 → K) :
    fam1Rat x =
      (x 3 * x 5) / ratD32 x +
      (-x 3 * x 4 * x 5) / ratD33 x +
      (x 3 * x 4 * x 5) / ratD45 x +
      (-x 3 ^ 2 * x 5) / ratD46 x +
      (x 3 ^ 2 * x 5) / ratD50 x +
      (-x 2 * x 3 * x 5) / ratD51 x +
      (x 2 ^ 2 * x 5) / ratD55 x +
      (-x 1 * x 2 * x 5) / ratD56 x +
      (x 1 ^ 2 * x 5) / ratD91 x +
      (-x 0 * x 1 * x 5) / ratD92 x +
      (-x 0 * x 4 * x 5) / ratD95 x +
      (x 0 ^ 2 * x 5) / ratD96 x +
      (x 0 * x 4 ^ 2) / ratD97 x +
      (-x 0 * x 3 * x 4) / ratD98 x +
      (x 0 * x 3 ^ 2) / ratD99 x +
      (-x 0 * x 2 * x 3) / ratD100 x +
      (x 0 * x 2 ^ 2) / ratD101 x := by
  simp only [fam1Rat_def, openSegRat_eq_sub_div, coneRat_def, prod_one_sub_mon_five, mon_vec6,
    pow_zero, pow_one, one_mul, mul_one]
  have hd0 : (x 2 - x 3) *
      ((1 - x 0) * (1 - x 0 * x 2) * (1 - x 1 * x 3) * (1 - x 0 * x 2 * x 5) *
        (1 - x 0 * x 2 * x 4)) = ratD101 x := by
    simp only [ratD101_def, ratF12_def, ratF14_def, ratF19_def, ratF20_def, ratF21_def,
      ratF27_def]; ring
  have hd1 : (x 2 - x 3) *
      ((1 - x 0) * (1 - x 0 * x 3) * (1 - x 1 * x 3) * (1 - x 0 * x 3 * x 5) *
        (1 - x 0 * x 2 * x 4)) = ratD100 x := by
    simp only [ratD100_def, ratF12_def, ratF14_def, ratF17_def, ratF18_def, ratF21_def,
      ratF27_def]; ring
  have hd2 : (x 3 - x 4) *
      ((1 - x 0) * (1 - x 0 * x 3) * (1 - x 1 * x 3) * (1 - x 0 * x 3 * x 5) *
        (1 - x 0 * x 2 * x 4)) = ratD99 x := by
    simp only [ratD99_def, ratF12_def, ratF14_def, ratF17_def, ratF18_def, ratF21_def,
      ratF26_def]; ring
  have hd3 : (x 3 - x 4) *
      ((1 - x 0) * (1 - x 0 * x 4) * (1 - x 1 * x 4) * (1 - x 0 * x 3 * x 5) *
        (1 - x 0 * x 2 * x 4)) = ratD98 x := by
    simp only [ratD98_def, ratF11_def, ratF14_def, ratF16_def, ratF18_def, ratF21_def,
      ratF26_def]; ring
  have hd4 : (x 4 - x 5) *
      ((1 - x 0) * (1 - x 0 * x 4) * (1 - x 1 * x 4) * (1 - x 0 * x 3 * x 5) *
        (1 - x 0 * x 2 * x 4)) = ratD97 x := by
    simp only [ratD97_def, ratF11_def, ratF14_def, ratF16_def, ratF18_def, ratF21_def,
      ratF25_def]; ring
  have hd5 : (x 4 - x 5) *
      ((1 - x 0) * (1 - x 0 * x 5) * (1 - x 1 * x 4) * (1 - x 0 * x 3 * x 5) *
        (1 - x 0 * x 2 * x 5)) = ratD95 x := by
    simp only [ratD95_def, ratF11_def, ratF14_def, ratF15_def, ratF18_def, ratF20_def,
      ratF25_def]; ring
  have hd6 : (x 0 - x 1) *
      ((1 - x 0) * (1 - x 0 * x 5) * (1 - x 1 * x 4) * (1 - x 0 * x 3 * x 5) *
        (1 - x 0 * x 2 * x 5)) = ratD96 x := by
    simp only [ratD96_def, ratF11_def, ratF14_def, ratF15_def, ratF18_def, ratF20_def,
      ratF30_def]; ring
  have hd7 : (x 0 - x 1) *
      ((1 - x 1) * (1 - x 1 * x 5) * (1 - x 1 * x 4) * (1 - x 1 * x 3 * x 5) *
        (1 - x 0 * x 2 * x 5)) = ratD92 x := by
    simp only [ratD92_def, ratF9_def, ratF10_def, ratF11_def, ratF13_def, ratF20_def, ratF30_def
      ]; ring
  have hd8 : (x 1 - x 2) *
      ((1 - x 1) * (1 - x 1 * x 5) * (1 - x 1 * x 4) * (1 - x 1 * x 3 * x 5) *
        (1 - x 0 * x 2 * x 5)) = ratD91 x := by
    simp only [ratD91_def, ratF9_def, ratF10_def, ratF11_def, ratF13_def, ratF20_def, ratF29_def
      ]; ring
  have hd9 : (x 1 - x 2) *
      ((1 - x 2) * (1 - x 2 * x 5) * (1 - x 2 * x 4) * (1 - x 1 * x 3 * x 5) *
        (1 - x 0 * x 2 * x 5)) = ratD56 x := by
    simp only [ratD56_def, ratF6_def, ratF7_def, ratF8_def, ratF13_def, ratF20_def, ratF29_def
      ]; ring
  have hd10 : (x 2 - x 3) *
      ((1 - x 2) * (1 - x 2 * x 5) * (1 - x 2 * x 4) * (1 - x 1 * x 3 * x 5) *
        (1 - x 0 * x 2 * x 5)) = ratD55 x := by
    simp only [ratD55_def, ratF6_def, ratF7_def, ratF8_def, ratF13_def, ratF20_def, ratF27_def
      ]; ring
  have hd11 : (x 2 - x 3) *
      ((1 - x 3) * (1 - x 3 * x 5) * (1 - x 2 * x 4) * (1 - x 1 * x 3 * x 5) *
        (1 - x 0 * x 3 * x 5)) = ratD51 x := by
    simp only [ratD51_def, ratF4_def, ratF5_def, ratF8_def, ratF13_def, ratF18_def, ratF27_def
      ]; ring
  have hd12 : (x 3 - x 4) *
      ((1 - x 3) * (1 - x 3 * x 5) * (1 - x 2 * x 4) * (1 - x 1 * x 3 * x 5) *
        (1 - x 0 * x 3 * x 5)) = ratD50 x := by
    simp only [ratD50_def, ratF4_def, ratF5_def, ratF8_def, ratF13_def, ratF18_def, ratF26_def
      ]; ring
  have hd13 : (x 3 - x 4) *
      ((1 - x 4) * (1 - x 3 * x 5) * (1 - x 2 * x 4) * (1 - x 1 * x 3 * x 5) *
        (1 - x 0 * x 3 * x 5)) = ratD46 x := by
    simp only [ratD46_def, ratF3_def, ratF5_def, ratF8_def, ratF13_def, ratF18_def, ratF26_def
      ]; ring
  have hd14 : (x 4 - x 5) *
      ((1 - x 4) * (1 - x 3 * x 5) * (1 - x 2 * x 4) * (1 - x 1 * x 3 * x 5) *
        (1 - x 0 * x 3 * x 5)) = ratD45 x := by
    simp only [ratD45_def, ratF3_def, ratF5_def, ratF8_def, ratF13_def, ratF18_def, ratF25_def
      ]; ring
  have hd15 : (x 4 - x 5) *
      ((1 - x 5) * (1 - x 3 * x 5) * (1 - x 2 * x 4) * (1 - x 1 * x 3 * x 5) *
        (1 - x 0 * x 3 * x 5)) = ratD33 x := by
    simp only [ratD33_def, ratF2_def, ratF5_def, ratF8_def, ratF13_def, ratF18_def, ratF25_def
      ]; ring
  have hd16 : (1 - x 5) * (1 - x 3 * x 5) * (1 - x 2 * x 4) * (1 - x 1 * x 3 * x 5) *
    (1 - x 0 * x 3 * x 5) = ratD32 x := by
    simp only [ratD32_def, ratF2_def, ratF5_def, ratF8_def, ratF13_def, ratF18_def]
  simp only [hd0, hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8, hd9, hd10, hd11, hd12, hd13, hd14,
    hd15]
  simp only [hd16]
  ring

/-- Canonical denominator-bucket expansion of `fam2Rat`. -/
theorem fam2Rat_buckets {K : Type*} [Field K] (x : Fin 6 → K) :
    fam2Rat x =
      (x 2 * x 5 ^ 2) / ratD32 x +
      (-x 2 ^ 2 * x 5 ^ 2) / ratD34 x +
      (x 2 ^ 2 * x 5 ^ 2) / ratD37 x +
      (-x 1 * x 2 * x 5 ^ 2) / ratD38 x +
      (x 1 ^ 2 * x 5 ^ 2) / ratD40 x +
      (-x 0 * x 1 * x 5 ^ 2) / ratD41 x +
      (-x 0 * x 4 * x 5 ^ 2) / ratD43 x +
      (x 0 ^ 2 * x 5 ^ 2) / ratD44 x +
      (x 0 * x 4 ^ 3) / ratD48 x +
      (-x 0 * x 3 * x 4 ^ 2) / ratD49 x +
      (x 0 * x 3 ^ 3) / ratD53 x +
      (-x 0 * x 2 * x 3 ^ 2) / ratD54 x +
      (x 0 * x 2 ^ 3) / ratD60 x +
      (-x 0 * x 1 * x 2 ^ 2) / ratD61 x +
      (x 0 * x 1 ^ 2 * x 2) / ratD93 x +
      (-x 0 ^ 2 * x 1 * x 2) / ratD94 x +
      (x 0 ^ 2 * x 1 * x 2) / ratD102 x := by
  simp only [fam2Rat_def, openSegRat_eq_sub_div, coneRat_def, prod_one_sub_mon_five, mon_vec6,
    pow_zero, pow_one, one_mul, mul_one]
  have hd0 : (x 0 - x 1) *
      ((1 - x 0) * (1 - x 0 * x 2) * (1 - x 1 * x 3) * (1 - x 0 * x 2 * x 5) *
        (1 - x 0 * x 2 * x 4)) = ratD102 x := by
    simp only [ratD102_def, ratF12_def, ratF14_def, ratF19_def, ratF20_def, ratF21_def,
      ratF30_def]; ring
  have hd1 : (x 0 - x 1) *
      ((1 - x 1) * (1 - x 0 * x 2) * (1 - x 1 * x 3) * (1 - x 0 * x 2 * x 5) *
        (1 - x 0 * x 2 * x 4)) = ratD94 x := by
    simp only [ratD94_def, ratF9_def, ratF12_def, ratF19_def, ratF20_def, ratF21_def, ratF30_def
      ]; ring
  have hd2 : (x 1 - x 2) *
      ((1 - x 1) * (1 - x 0 * x 2) * (1 - x 1 * x 3) * (1 - x 0 * x 2 * x 5) *
        (1 - x 0 * x 2 * x 4)) = ratD93 x := by
    simp only [ratD93_def, ratF9_def, ratF12_def, ratF19_def, ratF20_def, ratF21_def, ratF29_def
      ]; ring
  have hd3 : (x 1 - x 2) *
      ((1 - x 2) * (1 - x 0 * x 2) * (1 - x 1 * x 3) * (1 - x 0 * x 2 * x 5) *
        (1 - x 0 * x 2 * x 4)) = ratD61 x := by
    simp only [ratD61_def, ratF6_def, ratF12_def, ratF19_def, ratF20_def, ratF21_def, ratF29_def
      ]; ring
  have hd4 : (x 2 - x 3) *
      ((1 - x 2) * (1 - x 0 * x 2) * (1 - x 1 * x 3) * (1 - x 0 * x 2 * x 5) *
        (1 - x 0 * x 2 * x 4)) = ratD60 x := by
    simp only [ratD60_def, ratF6_def, ratF12_def, ratF19_def, ratF20_def, ratF21_def, ratF27_def
      ]; ring
  have hd5 : (x 2 - x 3) *
      ((1 - x 3) * (1 - x 0 * x 3) * (1 - x 1 * x 3) * (1 - x 0 * x 3 * x 5) *
        (1 - x 0 * x 2 * x 4)) = ratD54 x := by
    simp only [ratD54_def, ratF4_def, ratF12_def, ratF17_def, ratF18_def, ratF21_def, ratF27_def
      ]; ring
  have hd6 : (x 3 - x 4) *
      ((1 - x 3) * (1 - x 0 * x 3) * (1 - x 1 * x 3) * (1 - x 0 * x 3 * x 5) *
        (1 - x 0 * x 2 * x 4)) = ratD53 x := by
    simp only [ratD53_def, ratF4_def, ratF12_def, ratF17_def, ratF18_def, ratF21_def, ratF26_def
      ]; ring
  have hd7 : (x 3 - x 4) *
      ((1 - x 4) * (1 - x 0 * x 4) * (1 - x 1 * x 4) * (1 - x 0 * x 3 * x 5) *
        (1 - x 0 * x 2 * x 4)) = ratD49 x := by
    simp only [ratD49_def, ratF3_def, ratF11_def, ratF16_def, ratF18_def, ratF21_def, ratF26_def
      ]; ring
  have hd8 : (x 4 - x 5) *
      ((1 - x 4) * (1 - x 0 * x 4) * (1 - x 1 * x 4) * (1 - x 0 * x 3 * x 5) *
        (1 - x 0 * x 2 * x 4)) = ratD48 x := by
    simp only [ratD48_def, ratF3_def, ratF11_def, ratF16_def, ratF18_def, ratF21_def, ratF25_def
      ]; ring
  have hd9 : (x 4 - x 5) *
      ((1 - x 5) * (1 - x 0 * x 5) * (1 - x 1 * x 4) * (1 - x 0 * x 3 * x 5) *
        (1 - x 0 * x 2 * x 5)) = ratD43 x := by
    simp only [ratD43_def, ratF2_def, ratF11_def, ratF15_def, ratF18_def, ratF20_def, ratF25_def
      ]; ring
  have hd10 : (x 0 - x 1) *
      ((1 - x 5) * (1 - x 0 * x 5) * (1 - x 1 * x 4) * (1 - x 0 * x 3 * x 5) *
        (1 - x 0 * x 2 * x 5)) = ratD44 x := by
    simp only [ratD44_def, ratF2_def, ratF11_def, ratF15_def, ratF18_def, ratF20_def, ratF30_def
      ]; ring
  have hd11 : (x 0 - x 1) *
      ((1 - x 5) * (1 - x 1 * x 5) * (1 - x 1 * x 4) * (1 - x 1 * x 3 * x 5) *
        (1 - x 0 * x 2 * x 5)) = ratD41 x := by
    simp only [ratD41_def, ratF2_def, ratF10_def, ratF11_def, ratF13_def, ratF20_def, ratF30_def
      ]; ring
  have hd12 : (x 1 - x 2) *
      ((1 - x 5) * (1 - x 1 * x 5) * (1 - x 1 * x 4) * (1 - x 1 * x 3 * x 5) *
        (1 - x 0 * x 2 * x 5)) = ratD40 x := by
    simp only [ratD40_def, ratF2_def, ratF10_def, ratF11_def, ratF13_def, ratF20_def, ratF29_def
      ]; ring
  have hd13 : (x 1 - x 2) *
      ((1 - x 5) * (1 - x 2 * x 5) * (1 - x 2 * x 4) * (1 - x 1 * x 3 * x 5) *
        (1 - x 0 * x 2 * x 5)) = ratD38 x := by
    simp only [ratD38_def, ratF2_def, ratF7_def, ratF8_def, ratF13_def, ratF20_def, ratF29_def
      ]; ring
  have hd14 : (x 2 - x 3) *
      ((1 - x 5) * (1 - x 2 * x 5) * (1 - x 2 * x 4) * (1 - x 1 * x 3 * x 5) *
        (1 - x 0 * x 2 * x 5)) = ratD37 x := by
    simp only [ratD37_def, ratF2_def, ratF7_def, ratF8_def, ratF13_def, ratF20_def, ratF27_def
      ]; ring
  have hd15 : (x 2 - x 3) *
      ((1 - x 5) * (1 - x 3 * x 5) * (1 - x 2 * x 4) * (1 - x 1 * x 3 * x 5) *
        (1 - x 0 * x 3 * x 5)) = ratD34 x := by
    simp only [ratD34_def, ratF2_def, ratF5_def, ratF8_def, ratF13_def, ratF18_def, ratF27_def
      ]; ring
  have hd16 : (1 - x 5) * (1 - x 3 * x 5) * (1 - x 2 * x 4) * (1 - x 1 * x 3 * x 5) *
    (1 - x 0 * x 3 * x 5) = ratD32 x := by
    simp only [ratD32_def, ratF2_def, ratF5_def, ratF8_def, ratF13_def, ratF18_def]
  simp only [hd0, hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8, hd9, hd10, hd11, hd12, hd13, hd14,
    hd15]
  simp only [hd16]
  ring

/-- Canonical denominator-bucket expansion of `fam3Rat`. -/
theorem fam3Rat_buckets {K : Type*} [Field K] (x : Fin 6 → K) :
    fam3Rat x =
      (x 5) / ratD0 x +
      (-x 4 * x 5) / ratD2 x +
      (x 4 ^ 2) / ratD6 x +
      (-x 3 * x 4) / ratD7 x +
      (x 3 ^ 2) / ratD10 x +
      (-x 2 * x 3) / ratD11 x +
      (x 2 ^ 2) / ratD14 x +
      (-x 1 * x 2) / ratD15 x +
      (x 1 ^ 2) / ratD18 x +
      (-x 0 * x 1) / ratD19 x +
      (-x 0 ^ 2 * x 2 * x 3 * x 4 * x 5 - x 0 ^ 2 * x 2 * x 3 * x 5 ^ 2) / ratD23 x +
      (x 0 ^ 2) / ratD24 x +
      (x 0 ^ 2 * x 2 ^ 2 * x 4 ^ 2 + x 0 ^ 2 * x 2 ^ 2 * x 4 * x 5) / ratD25 x := by
  simp only [fam3Rat_def, openSegRat_eq_sub_div, closedSegRat_eq_sub_div, coneRat_def,
    prod_one_sub_mon_five, mon_vec6, pow_zero, pow_one, one_mul, mul_one]
  have hd0 : (x 2 * x 4 - x 3 * x 5) *
      ((1 - x 0) * (1 - x 0 * x 2 * x 4) * (1 - x 0 ^ 2 * x 2 ^ 2 * x 5 ^ 2) * (1 - x 1 * x 4) *
        (1 - x 1 * x 3)) = ratD25 x := by
    simp only [ratD25_def, ratF1_def, ratF11_def, ratF12_def, ratF14_def, ratF20_def, ratF21_def,
      ratF28_def]; ring
  have hd1 : (x 2 * x 4 - x 3 * x 5) *
      ((1 - x 0) * (1 - x 0 * x 3 * x 5) * (1 - x 0 ^ 2 * x 2 ^ 2 * x 5 ^ 2) * (1 - x 1 * x 4) *
        (1 - x 1 * x 3)) = ratD23 x := by
    simp only [ratD23_def, ratF1_def, ratF11_def, ratF12_def, ratF14_def, ratF18_def, ratF20_def,
      ratF28_def]; ring
  have hd2 : (x 0 - x 1) *
      ((1 - x 0) * (1 - x 0 * x 3 * x 5) * (1 - x 0 ^ 2 * x 2 ^ 2 * x 5 ^ 2) * (1 - x 1 * x 4) *
        (1 - x 1 * x 3)) = ratD24 x := by
    simp only [ratD24_def, ratF1_def, ratF11_def, ratF12_def, ratF14_def, ratF18_def, ratF20_def,
      ratF30_def]; ring
  have hd3 : (x 0 - x 1) *
      ((1 - x 1) * (1 - x 1 * x 3 * x 5) * (1 - x 0 ^ 2 * x 2 ^ 2 * x 5 ^ 2) * (1 - x 1 * x 4) *
        (1 - x 1 * x 3)) = ratD19 x := by
    simp only [ratD19_def, ratF1_def, ratF9_def, ratF11_def, ratF12_def, ratF13_def, ratF20_def,
      ratF30_def]; ring
  have hd4 : (x 1 - x 2) *
      ((1 - x 1) * (1 - x 1 * x 3 * x 5) * (1 - x 0 ^ 2 * x 2 ^ 2 * x 5 ^ 2) * (1 - x 1 * x 4) *
        (1 - x 1 * x 3)) = ratD18 x := by
    simp only [ratD18_def, ratF1_def, ratF9_def, ratF11_def, ratF12_def, ratF13_def, ratF20_def,
      ratF29_def]; ring
  have hd5 : (x 1 - x 2) *
      ((1 - x 2) * (1 - x 1 * x 3 * x 5) * (1 - x 0 ^ 2 * x 2 ^ 2 * x 5 ^ 2) * (1 - x 2 * x 4) *
        (1 - x 1 * x 3)) = ratD15 x := by
    simp only [ratD15_def, ratF1_def, ratF6_def, ratF8_def, ratF12_def, ratF13_def, ratF20_def,
      ratF29_def]; ring
  have hd6 : (x 2 - x 3) *
      ((1 - x 2) * (1 - x 1 * x 3 * x 5) * (1 - x 0 ^ 2 * x 2 ^ 2 * x 5 ^ 2) * (1 - x 2 * x 4) *
        (1 - x 1 * x 3)) = ratD14 x := by
    simp only [ratD14_def, ratF1_def, ratF6_def, ratF8_def, ratF12_def, ratF13_def, ratF20_def,
      ratF27_def]; ring
  have hd7 : (x 2 - x 3) *
      ((1 - x 3) * (1 - x 1 * x 3 * x 5) * (1 - x 0 ^ 2 * x 3 ^ 2 * x 5 ^ 2) * (1 - x 2 * x 4) *
        (1 - x 1 * x 3)) = ratD11 x := by
    simp only [ratD11_def, ratF0_def, ratF4_def, ratF8_def, ratF12_def, ratF13_def, ratF18_def,
      ratF27_def]; ring
  have hd8 : (x 3 - x 4) *
      ((1 - x 3) * (1 - x 1 * x 3 * x 5) * (1 - x 0 ^ 2 * x 3 ^ 2 * x 5 ^ 2) * (1 - x 2 * x 4) *
        (1 - x 1 * x 3)) = ratD10 x := by
    simp only [ratD10_def, ratF0_def, ratF4_def, ratF8_def, ratF12_def, ratF13_def, ratF18_def,
      ratF26_def]; ring
  have hd9 : (x 3 - x 4) *
      ((1 - x 4) * (1 - x 1 * x 3 * x 5) * (1 - x 0 ^ 2 * x 3 ^ 2 * x 5 ^ 2) * (1 - x 2 * x 4) *
        (1 - x 1 * x 4)) = ratD7 x := by
    simp only [ratD7_def, ratF0_def, ratF3_def, ratF8_def, ratF11_def, ratF13_def, ratF18_def,
      ratF26_def]; ring
  have hd10 : (x 4 - x 5) *
      ((1 - x 4) * (1 - x 1 * x 3 * x 5) * (1 - x 0 ^ 2 * x 3 ^ 2 * x 5 ^ 2) * (1 - x 2 * x 4) *
        (1 - x 1 * x 4)) = ratD6 x := by
    simp only [ratD6_def, ratF0_def, ratF3_def, ratF8_def, ratF11_def, ratF13_def, ratF18_def,
      ratF25_def]; ring
  have hd11 : (x 4 - x 5) *
      ((1 - x 5) * (1 - x 1 * x 3 * x 5) * (1 - x 0 ^ 2 * x 3 ^ 2 * x 5 ^ 2) * (1 - x 2 * x 4) *
        (1 - x 1 * x 4)) = ratD2 x := by
    simp only [ratD2_def, ratF0_def, ratF2_def, ratF8_def, ratF11_def, ratF13_def, ratF18_def,
      ratF25_def]; ring
  have hd12 : (1 - x 5) * (1 - x 1 * x 3 * x 5) * (1 - x 0 ^ 2 * x 3 ^ 2 * x 5 ^ 2) *
    (1 - x 2 * x 4) * (1 - x 1 * x 4) = ratD0 x := by
    simp only [ratD0_def, ratF0_def, ratF2_def, ratF8_def, ratF11_def, ratF13_def, ratF18_def
      ]; ring
  simp only [hd0, hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8, hd9, hd10, hd11]
  simp only [hd12]
  ring

/-- Canonical denominator-bucket expansion of `fam4Rat`. -/
theorem fam4Rat_buckets {K : Type*} [Field K] (x : Fin 6 → K) :
    fam4Rat x =
      (x 0 * x 3 * x 4 * x 5) / ratD0 x +
      (-x 0 * x 3 * x 4 ^ 2 * x 5) / ratD2 x +
      (x 0 * x 3 * x 4 ^ 2 * x 5) / ratD6 x +
      (-x 0 * x 3 ^ 2 * x 4 * x 5) / ratD7 x +
      (x 0 * x 3 ^ 3 * x 5) / ratD10 x +
      (-x 0 * x 2 * x 3 ^ 2 * x 5) / ratD11 x +
      (x 0 * x 2 ^ 3 * x 5) / ratD14 x +
      (-x 0 * x 1 * x 2 ^ 2 * x 5) / ratD15 x +
      (x 0 * x 1 ^ 2 * x 2 * x 5) / ratD18 x +
      (-x 0 ^ 2 * x 1 * x 2 * x 5) / ratD19 x +
      (-x 0 ^ 2 * x 1 * x 2 ^ 2 * x 3 * x 4 * x 5 ^ 2
        - x 0 ^ 2 * x 1 * x 2 * x 3 ^ 2 * x 4 * x 5 ^ 2) / ratD23 x +
      (x 0 ^ 2 * x 1 * x 2 * x 5) / ratD24 x +
      (x 0 ^ 2 * x 1 * x 2 ^ 3 * x 4 ^ 2 * x 5 + x 0 ^ 2 * x 1 * x 2 ^ 2 * x 3 * x 4 ^ 2 * x 5
        ) / ratD25 x := by
  simp only [fam4Rat_def, openSegRat_eq_sub_div, closedSegRat_eq_sub_div, coneRat_def,
    prod_one_sub_mon_five, mon_vec6, pow_zero, pow_one, one_mul, mul_one]
  have hd0 : (x 2 * x 4 - x 3 * x 5) *
      ((1 - x 0) * (1 - x 0 * x 2 * x 4) * (1 - x 0 ^ 2 * x 2 ^ 2 * x 5 ^ 2) * (1 - x 1 * x 4) *
        (1 - x 1 * x 3)) = ratD25 x := by
    simp only [ratD25_def, ratF1_def, ratF11_def, ratF12_def, ratF14_def, ratF20_def, ratF21_def,
      ratF28_def]; ring
  have hd1 : (x 2 * x 4 - x 3 * x 5) *
      ((1 - x 0) * (1 - x 0 * x 3 * x 5) * (1 - x 0 ^ 2 * x 2 ^ 2 * x 5 ^ 2) * (1 - x 1 * x 4) *
        (1 - x 1 * x 3)) = ratD23 x := by
    simp only [ratD23_def, ratF1_def, ratF11_def, ratF12_def, ratF14_def, ratF18_def, ratF20_def,
      ratF28_def]; ring
  have hd2 : (x 0 - x 1) *
      ((1 - x 0) * (1 - x 0 * x 3 * x 5) * (1 - x 0 ^ 2 * x 2 ^ 2 * x 5 ^ 2) * (1 - x 1 * x 4) *
        (1 - x 1 * x 3)) = ratD24 x := by
    simp only [ratD24_def, ratF1_def, ratF11_def, ratF12_def, ratF14_def, ratF18_def, ratF20_def,
      ratF30_def]; ring
  have hd3 : (x 0 - x 1) *
      ((1 - x 1) * (1 - x 1 * x 3 * x 5) * (1 - x 0 ^ 2 * x 2 ^ 2 * x 5 ^ 2) * (1 - x 1 * x 4) *
        (1 - x 1 * x 3)) = ratD19 x := by
    simp only [ratD19_def, ratF1_def, ratF9_def, ratF11_def, ratF12_def, ratF13_def, ratF20_def,
      ratF30_def]; ring
  have hd4 : (x 1 - x 2) *
      ((1 - x 1) * (1 - x 1 * x 3 * x 5) * (1 - x 0 ^ 2 * x 2 ^ 2 * x 5 ^ 2) * (1 - x 1 * x 4) *
        (1 - x 1 * x 3)) = ratD18 x := by
    simp only [ratD18_def, ratF1_def, ratF9_def, ratF11_def, ratF12_def, ratF13_def, ratF20_def,
      ratF29_def]; ring
  have hd5 : (x 1 - x 2) *
      ((1 - x 2) * (1 - x 1 * x 3 * x 5) * (1 - x 0 ^ 2 * x 2 ^ 2 * x 5 ^ 2) * (1 - x 2 * x 4) *
        (1 - x 1 * x 3)) = ratD15 x := by
    simp only [ratD15_def, ratF1_def, ratF6_def, ratF8_def, ratF12_def, ratF13_def, ratF20_def,
      ratF29_def]; ring
  have hd6 : (x 2 - x 3) *
      ((1 - x 2) * (1 - x 1 * x 3 * x 5) * (1 - x 0 ^ 2 * x 2 ^ 2 * x 5 ^ 2) * (1 - x 2 * x 4) *
        (1 - x 1 * x 3)) = ratD14 x := by
    simp only [ratD14_def, ratF1_def, ratF6_def, ratF8_def, ratF12_def, ratF13_def, ratF20_def,
      ratF27_def]; ring
  have hd7 : (x 2 - x 3) *
      ((1 - x 3) * (1 - x 1 * x 3 * x 5) * (1 - x 0 ^ 2 * x 3 ^ 2 * x 5 ^ 2) * (1 - x 2 * x 4) *
        (1 - x 1 * x 3)) = ratD11 x := by
    simp only [ratD11_def, ratF0_def, ratF4_def, ratF8_def, ratF12_def, ratF13_def, ratF18_def,
      ratF27_def]; ring
  have hd8 : (x 3 - x 4) *
      ((1 - x 3) * (1 - x 1 * x 3 * x 5) * (1 - x 0 ^ 2 * x 3 ^ 2 * x 5 ^ 2) * (1 - x 2 * x 4) *
        (1 - x 1 * x 3)) = ratD10 x := by
    simp only [ratD10_def, ratF0_def, ratF4_def, ratF8_def, ratF12_def, ratF13_def, ratF18_def,
      ratF26_def]; ring
  have hd9 : (x 3 - x 4) *
      ((1 - x 4) * (1 - x 1 * x 3 * x 5) * (1 - x 0 ^ 2 * x 3 ^ 2 * x 5 ^ 2) * (1 - x 2 * x 4) *
        (1 - x 1 * x 4)) = ratD7 x := by
    simp only [ratD7_def, ratF0_def, ratF3_def, ratF8_def, ratF11_def, ratF13_def, ratF18_def,
      ratF26_def]; ring
  have hd10 : (x 4 - x 5) *
      ((1 - x 4) * (1 - x 1 * x 3 * x 5) * (1 - x 0 ^ 2 * x 3 ^ 2 * x 5 ^ 2) * (1 - x 2 * x 4) *
        (1 - x 1 * x 4)) = ratD6 x := by
    simp only [ratD6_def, ratF0_def, ratF3_def, ratF8_def, ratF11_def, ratF13_def, ratF18_def,
      ratF25_def]; ring
  have hd11 : (x 4 - x 5) *
      ((1 - x 5) * (1 - x 1 * x 3 * x 5) * (1 - x 0 ^ 2 * x 3 ^ 2 * x 5 ^ 2) * (1 - x 2 * x 4) *
        (1 - x 1 * x 4)) = ratD2 x := by
    simp only [ratD2_def, ratF0_def, ratF2_def, ratF8_def, ratF11_def, ratF13_def, ratF18_def,
      ratF25_def]; ring
  have hd12 : (1 - x 5) * (1 - x 1 * x 3 * x 5) * (1 - x 0 ^ 2 * x 3 ^ 2 * x 5 ^ 2) *
    (1 - x 2 * x 4) * (1 - x 1 * x 4) = ratD0 x := by
    simp only [ratD0_def, ratF0_def, ratF2_def, ratF8_def, ratF11_def, ratF13_def, ratF18_def
      ]; ring
  simp only [hd0, hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8, hd9, hd10, hd11]
  simp only [hd12]
  ring

/-- Canonical denominator-bucket expansion of `fam5Rat`. -/
theorem fam5Rat_buckets {K : Type*} [Field K] (x : Fin 6 → K) :
    fam5Rat x =
      (-x 0 * x 1 * x 2 * x 3 * x 5 ^ 2 - x 0 * x 1 * x 3 ^ 2 * x 5 ^ 2) / ratD3 x +
      (-x 0 * x 2 * x 4 * x 5 ^ 2) / ratD4 x +
      (x 0 ^ 2 * x 2 ^ 2 * x 5 ^ 2 + x 0 ^ 2 * x 2 * x 3 * x 5 ^ 2) / ratD5 x +
      (x 0 * x 2 * x 4 ^ 3) / ratD8 x +
      (-x 0 * x 2 * x 3 * x 4 ^ 2) / ratD9 x +
      (x 0 * x 2 * x 3 ^ 2 * x 4) / ratD12 x +
      (-x 0 * x 2 ^ 2 * x 3 * x 4) / ratD13 x +
      (x 0 * x 2 ^ 3 * x 4) / ratD16 x +
      (-x 0 * x 1 * x 2 ^ 2 * x 4) / ratD17 x +
      (x 0 * x 1 ^ 2 * x 2 * x 4) / ratD20 x +
      (-x 0 ^ 2 * x 1 * x 2 * x 4) / ratD21 x +
      (x 0 ^ 2 * x 1 * x 2 * x 4) / ratD26 x := by
  simp only [fam5Rat_def, openSegRat_eq_sub_div, closedSegRat_eq_sub_div, prod_one_sub_mon_five,
    mon_vec6, pow_zero, pow_one, one_mul, mul_one]
  have hd0 : (x 0 - x 1) *
      ((1 - x 0) * (1 - x 0 * x 2 * x 4) * (1 - x 0 ^ 2 * x 2 ^ 2 * x 5 ^ 2) * (1 - x 1 * x 4) *
        (1 - x 1 * x 3)) = ratD26 x := by
    simp only [ratD26_def, ratF1_def, ratF11_def, ratF12_def, ratF14_def, ratF20_def, ratF21_def,
      ratF30_def]; ring
  have hd1 : (x 0 - x 1) *
      ((1 - x 1) * (1 - x 0 * x 2 * x 4) * (1 - x 0 ^ 2 * x 2 ^ 2 * x 5 ^ 2) * (1 - x 1 * x 4) *
        (1 - x 1 * x 3)) = ratD21 x := by
    simp only [ratD21_def, ratF1_def, ratF9_def, ratF11_def, ratF12_def, ratF20_def, ratF21_def,
      ratF30_def]; ring
  have hd2 : (x 1 - x 2) *
      ((1 - x 1) * (1 - x 0 * x 2 * x 4) * (1 - x 0 ^ 2 * x 2 ^ 2 * x 5 ^ 2) * (1 - x 1 * x 4) *
        (1 - x 1 * x 3)) = ratD20 x := by
    simp only [ratD20_def, ratF1_def, ratF9_def, ratF11_def, ratF12_def, ratF20_def, ratF21_def,
      ratF29_def]; ring
  have hd3 : (x 1 - x 2) *
      ((1 - x 2) * (1 - x 0 * x 2 * x 4) * (1 - x 0 ^ 2 * x 2 ^ 2 * x 5 ^ 2) * (1 - x 2 * x 4) *
        (1 - x 1 * x 3)) = ratD17 x := by
    simp only [ratD17_def, ratF1_def, ratF6_def, ratF8_def, ratF12_def, ratF20_def, ratF21_def,
      ratF29_def]; ring
  have hd4 : (x 2 - x 3) *
      ((1 - x 2) * (1 - x 0 * x 2 * x 4) * (1 - x 0 ^ 2 * x 2 ^ 2 * x 5 ^ 2) * (1 - x 2 * x 4) *
        (1 - x 1 * x 3)) = ratD16 x := by
    simp only [ratD16_def, ratF1_def, ratF6_def, ratF8_def, ratF12_def, ratF20_def, ratF21_def,
      ratF27_def]; ring
  have hd5 : (x 2 - x 3) *
      ((1 - x 3) * (1 - x 0 * x 2 * x 4) * (1 - x 0 ^ 2 * x 3 ^ 2 * x 5 ^ 2) * (1 - x 2 * x 4) *
        (1 - x 1 * x 3)) = ratD13 x := by
    simp only [ratD13_def, ratF0_def, ratF4_def, ratF8_def, ratF12_def, ratF18_def, ratF21_def,
      ratF27_def]; ring
  have hd6 : (x 3 - x 4) *
      ((1 - x 3) * (1 - x 0 * x 2 * x 4) * (1 - x 0 ^ 2 * x 3 ^ 2 * x 5 ^ 2) * (1 - x 2 * x 4) *
        (1 - x 1 * x 3)) = ratD12 x := by
    simp only [ratD12_def, ratF0_def, ratF4_def, ratF8_def, ratF12_def, ratF18_def, ratF21_def,
      ratF26_def]; ring
  have hd7 : (x 3 - x 4) *
      ((1 - x 4) * (1 - x 0 * x 2 * x 4) * (1 - x 0 ^ 2 * x 3 ^ 2 * x 5 ^ 2) * (1 - x 2 * x 4) *
        (1 - x 1 * x 4)) = ratD9 x := by
    simp only [ratD9_def, ratF0_def, ratF3_def, ratF8_def, ratF11_def, ratF18_def, ratF21_def,
      ratF26_def]; ring
  have hd8 : (x 4 - x 5) *
      ((1 - x 4) * (1 - x 0 * x 2 * x 4) * (1 - x 0 ^ 2 * x 3 ^ 2 * x 5 ^ 2) * (1 - x 2 * x 4) *
        (1 - x 1 * x 4)) = ratD8 x := by
    simp only [ratD8_def, ratF0_def, ratF3_def, ratF8_def, ratF11_def, ratF18_def, ratF21_def,
      ratF25_def]; ring
  have hd9 : (x 4 - x 5) *
      ((1 - x 5) * (1 - x 0 * x 2 * x 5) * (1 - x 0 ^ 2 * x 3 ^ 2 * x 5 ^ 2) * (1 - x 2 * x 4) *
        (1 - x 1 * x 4)) = ratD4 x := by
    simp only [ratD4_def, ratF0_def, ratF2_def, ratF8_def, ratF11_def, ratF18_def, ratF20_def,
      ratF25_def]; ring
  have hd10 : (x 0 * x 2 - x 1 * x 3) *
      ((1 - x 5) * (1 - x 0 * x 2 * x 5) * (1 - x 0 ^ 2 * x 3 ^ 2 * x 5 ^ 2) * (1 - x 2 * x 4) *
        (1 - x 1 * x 4)) = ratD5 x := by
    simp only [ratD5_def, ratF0_def, ratF2_def, ratF8_def, ratF11_def, ratF18_def, ratF20_def,
      ratF31_def]; ring
  have hd11 : (x 0 * x 2 - x 1 * x 3) *
      ((1 - x 5) * (1 - x 1 * x 3 * x 5) * (1 - x 0 ^ 2 * x 3 ^ 2 * x 5 ^ 2) * (1 - x 2 * x 4) *
        (1 - x 1 * x 4)) = ratD3 x := by
    simp only [ratD3_def, ratF0_def, ratF2_def, ratF8_def, ratF11_def, ratF13_def, ratF18_def,
      ratF31_def]; ring
  simp only [hd0, hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8, hd9, hd10, hd11]
  ring

/-- Canonical denominator-bucket expansion of `fam6Rat`. -/
theorem fam6Rat_buckets {K : Type*} [Field K] (x : Fin 6 → K) :
    fam6Rat x =
      (-x 0 ^ 2 * x 1 * x 2 * x 3 ^ 2 * x 4 * x 5 ^ 2
        - x 0 * x 1 ^ 2 * x 2 * x 3 ^ 2 * x 4 * x 5 ^ 2) / ratD3 x +
      (-x 0 ^ 2 * x 2 * x 3 * x 4 ^ 2 * x 5 ^ 2) / ratD4 x +
      (x 0 ^ 3 * x 2 ^ 2 * x 3 * x 4 * x 5 ^ 2 + x 0 ^ 2 * x 1 * x 2 ^ 2 * x 3 * x 4 * x 5 ^ 2
        ) / ratD5 x +
      (x 0 ^ 2 * x 2 * x 3 * x 4 ^ 3 * x 5) / ratD8 x +
      (-x 0 ^ 2 * x 2 * x 3 ^ 2 * x 4 ^ 2 * x 5) / ratD9 x +
      (x 0 ^ 2 * x 2 * x 3 ^ 3 * x 4 * x 5) / ratD12 x +
      (-x 0 ^ 2 * x 2 ^ 2 * x 3 ^ 2 * x 4 * x 5) / ratD13 x +
      (x 0 ^ 2 * x 2 ^ 4 * x 4 * x 5) / ratD16 x +
      (-x 0 ^ 2 * x 1 * x 2 ^ 3 * x 4 * x 5) / ratD17 x +
      (x 0 ^ 2 * x 1 * x 2 ^ 3 * x 4 * x 5) / ratD20 x +
      (-x 0 ^ 2 * x 1 ^ 3 * x 2 ^ 2 * x 4 * x 5) / ratD21 x +
      (x 0 ^ 3 * x 1 ^ 2 * x 2 ^ 2 * x 4 * x 5) / ratD26 x := by
  simp only [fam6Rat_def, openSegRat_eq_sub_div, closedSegRat_eq_sub_div, prod_one_sub_mon_five,
    mon_vec6, pow_zero, pow_one, one_mul, mul_one]
  have hd0 : (x 0 - x 1) *
      ((1 - x 0) * (1 - x 0 * x 2 * x 4) * (1 - x 0 ^ 2 * x 2 ^ 2 * x 5 ^ 2) * (1 - x 1 * x 4) *
        (1 - x 1 * x 3)) = ratD26 x := by
    simp only [ratD26_def, ratF1_def, ratF11_def, ratF12_def, ratF14_def, ratF20_def, ratF21_def,
      ratF30_def]; ring
  have hd1 : (x 0 - x 1) *
      ((1 - x 1) * (1 - x 0 * x 2 * x 4) * (1 - x 0 ^ 2 * x 2 ^ 2 * x 5 ^ 2) * (1 - x 1 * x 4) *
        (1 - x 1 * x 3)) = ratD21 x := by
    simp only [ratD21_def, ratF1_def, ratF9_def, ratF11_def, ratF12_def, ratF20_def, ratF21_def,
      ratF30_def]; ring
  have hd2 : (x 1 - x 2) *
      ((1 - x 1) * (1 - x 0 * x 2 * x 4) * (1 - x 0 ^ 2 * x 2 ^ 2 * x 5 ^ 2) * (1 - x 1 * x 4) *
        (1 - x 1 * x 3)) = ratD20 x := by
    simp only [ratD20_def, ratF1_def, ratF9_def, ratF11_def, ratF12_def, ratF20_def, ratF21_def,
      ratF29_def]; ring
  have hd3 : (x 1 - x 2) *
      ((1 - x 2) * (1 - x 0 * x 2 * x 4) * (1 - x 0 ^ 2 * x 2 ^ 2 * x 5 ^ 2) * (1 - x 2 * x 4) *
        (1 - x 1 * x 3)) = ratD17 x := by
    simp only [ratD17_def, ratF1_def, ratF6_def, ratF8_def, ratF12_def, ratF20_def, ratF21_def,
      ratF29_def]; ring
  have hd4 : (x 2 - x 3) *
      ((1 - x 2) * (1 - x 0 * x 2 * x 4) * (1 - x 0 ^ 2 * x 2 ^ 2 * x 5 ^ 2) * (1 - x 2 * x 4) *
        (1 - x 1 * x 3)) = ratD16 x := by
    simp only [ratD16_def, ratF1_def, ratF6_def, ratF8_def, ratF12_def, ratF20_def, ratF21_def,
      ratF27_def]; ring
  have hd5 : (x 2 - x 3) *
      ((1 - x 3) * (1 - x 0 * x 2 * x 4) * (1 - x 0 ^ 2 * x 3 ^ 2 * x 5 ^ 2) * (1 - x 2 * x 4) *
        (1 - x 1 * x 3)) = ratD13 x := by
    simp only [ratD13_def, ratF0_def, ratF4_def, ratF8_def, ratF12_def, ratF18_def, ratF21_def,
      ratF27_def]; ring
  have hd6 : (x 3 - x 4) *
      ((1 - x 3) * (1 - x 0 * x 2 * x 4) * (1 - x 0 ^ 2 * x 3 ^ 2 * x 5 ^ 2) * (1 - x 2 * x 4) *
        (1 - x 1 * x 3)) = ratD12 x := by
    simp only [ratD12_def, ratF0_def, ratF4_def, ratF8_def, ratF12_def, ratF18_def, ratF21_def,
      ratF26_def]; ring
  have hd7 : (x 3 - x 4) *
      ((1 - x 4) * (1 - x 0 * x 2 * x 4) * (1 - x 0 ^ 2 * x 3 ^ 2 * x 5 ^ 2) * (1 - x 2 * x 4) *
        (1 - x 1 * x 4)) = ratD9 x := by
    simp only [ratD9_def, ratF0_def, ratF3_def, ratF8_def, ratF11_def, ratF18_def, ratF21_def,
      ratF26_def]; ring
  have hd8 : (x 4 - x 5) *
      ((1 - x 4) * (1 - x 0 * x 2 * x 4) * (1 - x 0 ^ 2 * x 3 ^ 2 * x 5 ^ 2) * (1 - x 2 * x 4) *
        (1 - x 1 * x 4)) = ratD8 x := by
    simp only [ratD8_def, ratF0_def, ratF3_def, ratF8_def, ratF11_def, ratF18_def, ratF21_def,
      ratF25_def]; ring
  have hd9 : (x 4 - x 5) *
      ((1 - x 5) * (1 - x 0 * x 2 * x 5) * (1 - x 0 ^ 2 * x 3 ^ 2 * x 5 ^ 2) * (1 - x 2 * x 4) *
        (1 - x 1 * x 4)) = ratD4 x := by
    simp only [ratD4_def, ratF0_def, ratF2_def, ratF8_def, ratF11_def, ratF18_def, ratF20_def,
      ratF25_def]; ring
  have hd10 : (x 0 * x 2 - x 1 * x 3) *
      ((1 - x 5) * (1 - x 0 * x 2 * x 5) * (1 - x 0 ^ 2 * x 3 ^ 2 * x 5 ^ 2) * (1 - x 2 * x 4) *
        (1 - x 1 * x 4)) = ratD5 x := by
    simp only [ratD5_def, ratF0_def, ratF2_def, ratF8_def, ratF11_def, ratF18_def, ratF20_def,
      ratF31_def]; ring
  have hd11 : (x 0 * x 2 - x 1 * x 3) *
      ((1 - x 5) * (1 - x 1 * x 3 * x 5) * (1 - x 0 ^ 2 * x 3 ^ 2 * x 5 ^ 2) * (1 - x 2 * x 4) *
        (1 - x 1 * x 4)) = ratD3 x := by
    simp only [ratD3_def, ratF0_def, ratF2_def, ratF8_def, ratF11_def, ratF13_def, ratF18_def,
      ratF31_def]; ring
  simp only [hd0, hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8, hd9, hd10, hd11]
  ring

/-- Canonical denominator-bucket expansion of `fam7Rat`. -/
theorem fam7Rat_buckets {K : Type*} [Field K] (x : Fin 6 → K) :
    fam7Rat x =
      (x 0 * x 1 * x 2 * x 3 * x 5 ^ 2) / ratD65 x +
      (x 0 * x 1 * x 2 * x 3 * x 4 ^ 2 * x 5 - x 0 * x 1 * x 2 * x 3 * x 4 * x 5 ^ 2) / ratD66 x +
      (-x 0 ^ 2 * x 1 * x 2 * x 3 * x 4 * x 5) / ratD67 x +
      (-x 0 * x 1 * x 2 * x 3 * x 4 ^ 2 * x 5) / ratD73 x +
      (x 0 ^ 2 * x 1 * x 2 * x 3 * x 4 * x 5) / ratD74 x +
      (x 0 * x 1 * x 2 * x 3 * x 4 ^ 2 * x 5) / ratD75 x +
      (-x 0 ^ 2 * x 2 ^ 2 * x 3 * x 4 * x 5) / ratD76 x +
      (x 0 ^ 3 * x 2 * x 3 * x 4 * x 5 - x 0 ^ 2 * x 1 * x 2 * x 3 * x 4 * x 5) / ratD77 x +
      (-x 0 ^ 2 * x 2 * x 3 * x 4 ^ 2 * x 5) / ratD85 x +
      (x 0 ^ 2 * x 2 ^ 2 * x 3 * x 4 * x 5) / ratD86 x +
      (x 0 ^ 2 * x 2 * x 3 * x 4 ^ 2 * x 5) / ratD89 x := by
  simp only [fam7Rat_def, openSegRat_eq_sub_div, coneRat_def, prod_one_sub_mon_five, mon_vec6,
    pow_zero, pow_one, one_mul, mul_one]
  have hd0 : (x 4 - x 5) *
      ((1 - x 0 * x 2 * x 4) * (1 - x 0 ^ 2 * x 2 * x 3 * x 4 * x 5) * (1 - x 2 * x 4) *
        (1 - x 1 * x 4) * (1 - x 1 * x 3)) = ratD89 x := by
    simp only [ratD89_def, ratF8_def, ratF11_def, ratF12_def, ratF21_def, ratF24_def, ratF25_def
      ]; ring
  have hd1 : (x 4 - x 5) *
      ((1 - x 0 * x 2 * x 5) * (1 - x 0 ^ 2 * x 2 * x 3 * x 4 * x 5) * (1 - x 2 * x 4) *
        (1 - x 1 * x 4) * (1 - x 1 * x 3)) = ratD85 x := by
    simp only [ratD85_def, ratF8_def, ratF11_def, ratF12_def, ratF20_def, ratF24_def, ratF25_def
      ]; ring
  have hd2 : (x 2 - x 3) *
      ((1 - x 0 * x 2 * x 5) * (1 - x 0 ^ 2 * x 2 * x 3 * x 4 * x 5) * (1 - x 2 * x 4) *
        (1 - x 1 * x 4) * (1 - x 1 * x 3)) = ratD86 x := by
    simp only [ratD86_def, ratF8_def, ratF11_def, ratF12_def, ratF20_def, ratF24_def, ratF27_def
      ]; ring
  have hd3 : (x 2 - x 3) *
      ((1 - x 0 * x 3 * x 5) * (1 - x 0 ^ 2 * x 2 * x 3 * x 4 * x 5) * (1 - x 2 * x 4) *
        (1 - x 1 * x 4) * (1 - x 1 * x 3)) = ratD76 x := by
    simp only [ratD76_def, ratF8_def, ratF11_def, ratF12_def, ratF18_def, ratF24_def, ratF27_def
      ]; ring
  have hd4 : (x 0 - x 1) *
      ((1 - x 0 * x 3 * x 5) * (1 - x 0 ^ 2 * x 2 * x 3 * x 4 * x 5) * (1 - x 2 * x 4) *
        (1 - x 1 * x 4) * (1 - x 1 * x 3)) = ratD77 x := by
    simp only [ratD77_def, ratF8_def, ratF11_def, ratF12_def, ratF18_def, ratF24_def, ratF30_def
      ]; ring
  have hd5 : (x 4 - x 5) *
      ((1 - x 0 * x 3 * x 5) * (1 - x 0 ^ 2 * x 2 * x 3 * x 4 * x 5) * (1 - x 2 * x 4) *
        (1 - x 1 * x 4) * (1 - x 1 * x 3)) = ratD75 x := by
    simp only [ratD75_def, ratF8_def, ratF11_def, ratF12_def, ratF18_def, ratF24_def, ratF25_def
      ]; ring
  have hd6 : (x 4 - x 5) *
      ((1 - x 0 * x 3 * x 5) * (1 - x 0 ^ 2 * x 2 * x 3 * x 5 ^ 2) * (1 - x 2 * x 4) *
        (1 - x 1 * x 4) * (1 - x 1 * x 3)) = ratD73 x := by
    simp only [ratD73_def, ratF8_def, ratF11_def, ratF12_def, ratF18_def, ratF23_def, ratF25_def
      ]; ring
  have hd7 : (x 0 - x 1) *
      ((1 - x 0 * x 3 * x 5) * (1 - x 0 ^ 2 * x 2 * x 3 * x 5 ^ 2) * (1 - x 2 * x 4) *
        (1 - x 1 * x 4) * (1 - x 1 * x 3)) = ratD74 x := by
    simp only [ratD74_def, ratF8_def, ratF11_def, ratF12_def, ratF18_def, ratF23_def, ratF30_def
      ]; ring
  have hd8 : (x 0 - x 1) *
      ((1 - x 1 * x 3 * x 5) * (1 - x 0 * x 1 * x 2 * x 3 * x 5 ^ 2) * (1 - x 2 * x 4) *
        (1 - x 1 * x 4) * (1 - x 1 * x 3)) = ratD67 x := by
    simp only [ratD67_def, ratF8_def, ratF11_def, ratF12_def, ratF13_def, ratF22_def, ratF30_def
      ]; ring
  have hd9 : (x 4 - x 5) *
      ((1 - x 1 * x 3 * x 5) * (1 - x 0 * x 1 * x 2 * x 3 * x 5 ^ 2) * (1 - x 2 * x 4) *
        (1 - x 1 * x 4) * (1 - x 1 * x 3)) = ratD66 x := by
    simp only [ratD66_def, ratF8_def, ratF11_def, ratF12_def, ratF13_def, ratF22_def, ratF25_def
      ]; ring
  have hd10 : (1 - x 1 * x 3 * x 5) * (1 - x 0 * x 1 * x 2 * x 3 * x 5 ^ 2) * (1 - x 2 * x 4) *
    (1 - x 1 * x 4) * (1 - x 1 * x 3) = ratD65 x := by
    simp only [ratD65_def, ratF8_def, ratF11_def, ratF12_def, ratF13_def, ratF22_def]; ring
  simp only [hd0, hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8, hd9]
  simp only [hd10]
  ring

/-- Canonical denominator-bucket expansion of `fam8Rat`. -/
theorem fam8Rat_buckets {K : Type*} [Field K] (x : Fin 6 → K) :
    fam8Rat x =
      (x 0 ^ 2 * x 1 * x 2 * x 3 ^ 2 * x 5 ^ 3) / ratD65 x +
      (-x 0 ^ 3 * x 1 * x 2 * x 3 ^ 2 * x 5 ^ 3) / ratD67 x +
      (-x 0 ^ 2 * x 1 * x 2 ^ 2 * x 3 ^ 2 * x 5 ^ 3) / ratD71 x +
      (x 0 ^ 3 * x 1 * x 2 * x 3 ^ 2 * x 5 ^ 3) / ratD72 x +
      (x 0 ^ 2 * x 1 * x 2 ^ 2 * x 3 * x 4 ^ 2 * x 5 ^ 2
        - x 0 ^ 2 * x 1 * x 2 ^ 2 * x 3 * x 4 * x 5 ^ 3) / ratD80 x +
      (x 0 ^ 2 * x 1 * x 2 ^ 3 * x 3 * x 5 ^ 3) / ratD81 x +
      (-x 0 ^ 3 * x 1 * x 2 ^ 2 * x 3 * x 4 * x 5 ^ 2) / ratD82 x +
      (-x 0 ^ 2 * x 1 * x 2 ^ 2 * x 3 * x 4 ^ 2 * x 5 ^ 2) / ratD83 x +
      (x 0 ^ 3 * x 1 * x 2 ^ 2 * x 3 * x 4 * x 5 ^ 2) / ratD84 x +
      (x 0 ^ 2 * x 1 * x 2 ^ 2 * x 3 * x 4 ^ 3 * x 5) / ratD89 x := by
  simp only [fam8Rat_def, openSegRat_eq_sub_div, coneRat_def, prod_one_sub_mon_five, mon_vec6,
    pow_zero, pow_one, one_mul, mul_one]
  have hd0 : (x 4 - x 5) *
      ((1 - x 0 * x 2 * x 4) * (1 - x 0 ^ 2 * x 2 * x 3 * x 4 * x 5) * (1 - x 2 * x 4) *
        (1 - x 1 * x 4) * (1 - x 1 * x 3)) = ratD89 x := by
    simp only [ratD89_def, ratF8_def, ratF11_def, ratF12_def, ratF21_def, ratF24_def, ratF25_def
      ]; ring
  have hd1 : (x 4 - x 5) *
      ((1 - x 0 * x 2 * x 5) * (1 - x 0 ^ 2 * x 2 * x 3 * x 5 ^ 2) * (1 - x 2 * x 4) *
        (1 - x 1 * x 4) * (1 - x 1 * x 3)) = ratD83 x := by
    simp only [ratD83_def, ratF8_def, ratF11_def, ratF12_def, ratF20_def, ratF23_def, ratF25_def
      ]; ring
  have hd2 : (x 0 - x 1) *
      ((1 - x 0 * x 2 * x 5) * (1 - x 0 ^ 2 * x 2 * x 3 * x 5 ^ 2) * (1 - x 2 * x 4) *
        (1 - x 1 * x 4) * (1 - x 1 * x 3)) = ratD84 x := by
    simp only [ratD84_def, ratF8_def, ratF11_def, ratF12_def, ratF20_def, ratF23_def, ratF30_def
      ]; ring
  have hd3 : (x 0 - x 1) *
      ((1 - x 0 * x 2 * x 5) * (1 - x 0 * x 1 * x 2 * x 3 * x 5 ^ 2) * (1 - x 2 * x 4) *
        (1 - x 1 * x 4) * (1 - x 1 * x 3)) = ratD82 x := by
    simp only [ratD82_def, ratF8_def, ratF11_def, ratF12_def, ratF20_def, ratF22_def, ratF30_def
      ]; ring
  have hd4 : (x 4 - x 5) *
      ((1 - x 0 * x 2 * x 5) * (1 - x 0 * x 1 * x 2 * x 3 * x 5 ^ 2) * (1 - x 2 * x 4) *
        (1 - x 1 * x 4) * (1 - x 1 * x 3)) = ratD80 x := by
    simp only [ratD80_def, ratF8_def, ratF11_def, ratF12_def, ratF20_def, ratF22_def, ratF25_def
      ]; ring
  have hd5 : (x 2 - x 3) *
      ((1 - x 0 * x 2 * x 5) * (1 - x 0 * x 1 * x 2 * x 3 * x 5 ^ 2) * (1 - x 2 * x 4) *
        (1 - x 1 * x 4) * (1 - x 1 * x 3)) = ratD81 x := by
    simp only [ratD81_def, ratF8_def, ratF11_def, ratF12_def, ratF20_def, ratF22_def, ratF27_def
      ]; ring
  have hd6 : (x 2 - x 3) *
      ((1 - x 0 * x 3 * x 5) * (1 - x 0 * x 1 * x 2 * x 3 * x 5 ^ 2) * (1 - x 2 * x 4) *
        (1 - x 1 * x 4) * (1 - x 1 * x 3)) = ratD71 x := by
    simp only [ratD71_def, ratF8_def, ratF11_def, ratF12_def, ratF18_def, ratF22_def, ratF27_def
      ]; ring
  have hd7 : (x 0 - x 1) *
      ((1 - x 0 * x 3 * x 5) * (1 - x 0 * x 1 * x 2 * x 3 * x 5 ^ 2) * (1 - x 2 * x 4) *
        (1 - x 1 * x 4) * (1 - x 1 * x 3)) = ratD72 x := by
    simp only [ratD72_def, ratF8_def, ratF11_def, ratF12_def, ratF18_def, ratF22_def, ratF30_def
      ]; ring
  have hd8 : (x 0 - x 1) *
      ((1 - x 1 * x 3 * x 5) * (1 - x 0 * x 1 * x 2 * x 3 * x 5 ^ 2) * (1 - x 2 * x 4) *
        (1 - x 1 * x 4) * (1 - x 1 * x 3)) = ratD67 x := by
    simp only [ratD67_def, ratF8_def, ratF11_def, ratF12_def, ratF13_def, ratF22_def, ratF30_def
      ]; ring
  have hd9 : (1 - x 1 * x 3 * x 5) * (1 - x 0 * x 1 * x 2 * x 3 * x 5 ^ 2) * (1 - x 2 * x 4) *
    (1 - x 1 * x 4) * (1 - x 1 * x 3) = ratD65 x := by
    simp only [ratD65_def, ratF8_def, ratF11_def, ratF12_def, ratF13_def, ratF22_def]; ring
  simp only [hd0, hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8]
  simp only [hd9]
  ring

/-- Canonical denominator-bucket expansion of `fam9Rat`. -/
theorem fam9Rat_buckets {K : Type*} [Field K] (x : Fin 6 → K) :
    fam9Rat x =
      (1) / ratD62 x +
      (-x 0) / ratD68 x +
      (-x 2) / ratD78 x +
      (x 0) / ratD79 x +
      (-x 4) / ratD87 x +
      (x 2) / ratD88 x +
      (x 4) / ratD90 x := by
  simp only [fam9Rat_def, openSegRat_eq_sub_div, coneRat_def, prod_one_sub_mon_four, mon_vec6,
    pow_zero, pow_one, one_mul, mul_one]
  have hd0 : (x 4 - x 5) *
      ((1 - x 0 * x 2 * x 4) * (1 - x 2 * x 4) * (1 - x 1 * x 4) * (1 - x 1 * x 3)
        ) = ratD90 x := by
    simp only [ratD90_def, ratF8_def, ratF11_def, ratF12_def, ratF21_def, ratF25_def]; ring
  have hd1 : (x 4 - x 5) *
      ((1 - x 0 * x 2 * x 5) * (1 - x 2 * x 4) * (1 - x 1 * x 4) * (1 - x 1 * x 3)
        ) = ratD87 x := by
    simp only [ratD87_def, ratF8_def, ratF11_def, ratF12_def, ratF20_def, ratF25_def]; ring
  have hd2 : (x 2 - x 3) *
      ((1 - x 0 * x 2 * x 5) * (1 - x 2 * x 4) * (1 - x 1 * x 4) * (1 - x 1 * x 3)
        ) = ratD88 x := by
    simp only [ratD88_def, ratF8_def, ratF11_def, ratF12_def, ratF20_def, ratF27_def]; ring
  have hd3 : (x 2 - x 3) *
      ((1 - x 0 * x 3 * x 5) * (1 - x 2 * x 4) * (1 - x 1 * x 4) * (1 - x 1 * x 3)
        ) = ratD78 x := by
    simp only [ratD78_def, ratF8_def, ratF11_def, ratF12_def, ratF18_def, ratF27_def]; ring
  have hd4 : (x 0 - x 1) *
      ((1 - x 0 * x 3 * x 5) * (1 - x 2 * x 4) * (1 - x 1 * x 4) * (1 - x 1 * x 3)
        ) = ratD79 x := by
    simp only [ratD79_def, ratF8_def, ratF11_def, ratF12_def, ratF18_def, ratF30_def]; ring
  have hd5 : (x 0 - x 1) *
      ((1 - x 1 * x 3 * x 5) * (1 - x 2 * x 4) * (1 - x 1 * x 4) * (1 - x 1 * x 3)
        ) = ratD68 x := by
    simp only [ratD68_def, ratF8_def, ratF11_def, ratF12_def, ratF13_def, ratF30_def]; ring
  have hd6 : (1 - x 1 * x 3 * x 5) * (1 - x 2 * x 4) * (1 - x 1 * x 4) * (1 - x 1 * x 3)
    = ratD62 x := by
    simp only [ratD62_def, ratF8_def, ratF11_def, ratF12_def, ratF13_def]; ring
  simp only [hd0, hd1, hd2, hd3, hd4, hd5]
  simp only [hd6]
  ring

end Papers.arxiv_2212_02700
