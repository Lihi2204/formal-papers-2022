module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangdong Wen, "A symmetric chain
   decomposition of $L(5,n)$", arXiv:2212.02700, https://arxiv.org/abs/2212.02700. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2212_02700.RationalIdentityBuckets
public import Papers.arxiv_2212_02700.RationalIdentitySteps1

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Proof of the Section 4 Multivariate Rational Generating Function Identity

This module completes the 20-step exact factor elimination (steps 15 to 20) and combines all
20 elimination identities with the bucket expansions of `fam1Rat`..`fam9Rat` to prove the
central algebraic identity of Section 4 of `arXiv:2212.02700`:
$$\sum_{r=1}^9 \mathrm{fam}_r(x_0, \dots, x_5) = \prod_{c=0}^5 (1 - x_c)^{-1}$$
in the fraction field `K6` of `ℤ[[x_0, ..., x_5]]`.

## Main declarations

- `Papers.arxiv_2212_02700.sum_famRat_eq_inv_prod`.
- `Papers.arxiv_2212_02700.sum_famRat_eq_generatingSeries_K6`.

## Source correspondence

Source file: `main.tex` (`arXiv:2212.02700`, Section 4).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_02700

private lemma elimPoly15 {R : Type*} [CommRing R] (x : Fin 6 → R) :
    (x 0 * x 2 ^ 3 * x 5 + x 2 ^ 2) *
      (ratF9 x * ratF11 x * ratF14 x * ratF18 x * ratF21 x * ratF29 x * ratF30 x) +
    (-x 0 * x 1 * x 2 ^ 2 * x 5 - x 1 * x 2) *
      (ratF9 x * ratF11 x * ratF14 x * ratF18 x * ratF21 x * ratF27 x * ratF30 x) +
    (x 0 ^ 2 * x 2 ^ 4 * x 4 * x 5 + x 0 * x 2 ^ 3 * x 4) *
      (ratF9 x * ratF11 x * ratF13 x * ratF14 x * ratF18 x * ratF29 x * ratF30 x) +
    (-x 0 ^ 2 * x 1 * x 2 ^ 3 * x 4 * x 5 - x 0 * x 1 * x 2 ^ 2 * x 4) *
      (ratF9 x * ratF11 x * ratF13 x * ratF14 x * ratF18 x * ratF27 x * ratF30 x) +
    (x 0 * x 1 ^ 2 * x 2 * x 5 + x 1 ^ 2) *
      (ratF6 x * ratF8 x * ratF14 x * ratF18 x * ratF21 x * ratF27 x * ratF30 x) +
    (-x 0 ^ 2 * x 1 * x 2 * x 5 - x 0 * x 1) *
      (ratF6 x * ratF8 x * ratF14 x * ratF18 x * ratF21 x * ratF27 x * ratF29 x) +
    (x 0 ^ 2 * x 1 * x 2 ^ 3 * x 4 * x 5 + x 0 * x 1 ^ 2 * x 2 * x 4) *
      (ratF6 x * ratF8 x * ratF13 x * ratF14 x * ratF18 x * ratF27 x * ratF30 x) +
    (-x 0 ^ 2 * x 1 ^ 3 * x 2 ^ 2 * x 4 * x 5 - x 0 ^ 2 * x 1 * x 2 * x 4) *
      (ratF6 x * ratF8 x * ratF13 x * ratF14 x * ratF18 x * ratF27 x * ratF29 x) +
    (ratQ9 x) *
      (ratF6 x * ratF8 x * ratF9 x * ratF13 x * ratF27 x * ratF29 x * ratF30 x) +
    (x 0 ^ 2 * x 1 * x 2 * x 5 + x 0 ^ 2) *
      (ratF6 x * ratF8 x * ratF9 x * ratF13 x * ratF21 x * ratF27 x * ratF29 x) +
    (x 0 ^ 3 * x 1 ^ 2 * x 2 ^ 2 * x 4 * x 5 + x 0 ^ 2 * x 1 * x 2 * x 4) *
      (ratF6 x * ratF8 x * ratF9 x * ratF13 x * ratF18 x * ratF27 x * ratF29 x) =
    (ratF1 x * ratF29 x * ratF30 x) * ratQ15 x := by
  simp only [ratF1_def, ratF6_def, ratF8_def, ratF9_def, ratF11_def, ratF13_def, ratF14_def,
    ratF18_def, ratF21_def, ratF27_def, ratF29_def, ratF30_def, ratQ9_def, ratQ15_def,
    ratQ15_c0_def, ratQ15_c1_def, ratQ15_c2_def, ratQ15_c3_def]
  ring

private lemma elimStep15 {K : Type*} [Field K] (x : Fin 6 → K)
    (hF : RatFactorsNZ x) :
    (x 0 * x 2 ^ 3 * x 5 + x 2 ^ 2) / ratD14 x +
    (-x 0 * x 1 * x 2 ^ 2 * x 5 - x 1 * x 2) / ratD15 x +
    (x 0 ^ 2 * x 2 ^ 4 * x 4 * x 5 + x 0 * x 2 ^ 3 * x 4) / ratD16 x +
    (-x 0 ^ 2 * x 1 * x 2 ^ 3 * x 4 * x 5 - x 0 * x 1 * x 2 ^ 2 * x 4) / ratD17 x +
    (x 0 * x 1 ^ 2 * x 2 * x 5 + x 1 ^ 2) / ratD18 x +
    (-x 0 ^ 2 * x 1 * x 2 * x 5 - x 0 * x 1) / ratD19 x +
    (x 0 ^ 2 * x 1 * x 2 ^ 3 * x 4 * x 5 + x 0 * x 1 ^ 2 * x 2 * x 4) / ratD20 x +
    (-x 0 ^ 2 * x 1 ^ 3 * x 2 ^ 2 * x 4 * x 5 - x 0 ^ 2 * x 1 * x 2 * x 4) / ratD21 x +
    (ratQ9 x) / ratD22 x +
    (x 0 ^ 2 * x 1 * x 2 * x 5 + x 0 ^ 2) / ratD24 x +
    (x 0 ^ 3 * x 1 ^ 2 * x 2 ^ 2 * x 4 * x 5 + x 0 ^ 2 * x 1 * x 2 * x 4) / ratD26 x =
    ratQ15 x / ratD57 x := by
  let Den := (ratF1 x * ratF29 x * ratF30 x) * ratD57 x
  let M0 :=
    ratF9 x * ratF11 x * ratF14 x * ratF18 x * ratF21 x * ratF29 x * ratF30 x
  have hD0 : ratD14 x * M0 = Den := by
    simp only [M0, Den, ratD14_def, ratD57_def]; ring
  have hM0 : M0 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hF.h9) hF.h11)
      hF.h14) hF.h18) hF.h21) hF.h29) hF.h30
  rw [term_lift (Den := Den) hM0 hD0]
  let M1 :=
    ratF9 x * ratF11 x * ratF14 x * ratF18 x * ratF21 x * ratF27 x * ratF30 x
  have hD1 : ratD15 x * M1 = Den := by
    simp only [M1, Den, ratD15_def, ratD57_def]; ring
  have hM1 : M1 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hF.h9) hF.h11)
      hF.h14) hF.h18) hF.h21) hF.h27) hF.h30
  rw [term_lift (Den := Den) hM1 hD1]
  let M2 :=
    ratF9 x * ratF11 x * ratF13 x * ratF14 x * ratF18 x * ratF29 x * ratF30 x
  have hD2 : ratD16 x * M2 = Den := by
    simp only [M2, Den, ratD16_def, ratD57_def]; ring
  have hM2 : M2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hF.h9) hF.h11)
      hF.h13) hF.h14) hF.h18) hF.h29) hF.h30
  rw [term_lift (Den := Den) hM2 hD2]
  let M3 :=
    ratF9 x * ratF11 x * ratF13 x * ratF14 x * ratF18 x * ratF27 x * ratF30 x
  have hD3 : ratD17 x * M3 = Den := by
    simp only [M3, Den, ratD17_def, ratD57_def]; ring
  have hM3 : M3 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hF.h9) hF.h11)
      hF.h13) hF.h14) hF.h18) hF.h27) hF.h30
  rw [term_lift (Den := Den) hM3 hD3]
  let M4 :=
    ratF6 x * ratF8 x * ratF14 x * ratF18 x * ratF21 x * ratF27 x * ratF30 x
  have hD4 : ratD18 x * M4 = Den := by
    simp only [M4, Den, ratD18_def, ratD57_def]; ring
  have hM4 : M4 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hF.h6) hF.h8)
      hF.h14) hF.h18) hF.h21) hF.h27) hF.h30
  rw [term_lift (Den := Den) hM4 hD4]
  let M5 :=
    ratF6 x * ratF8 x * ratF14 x * ratF18 x * ratF21 x * ratF27 x * ratF29 x
  have hD5 : ratD19 x * M5 = Den := by
    simp only [M5, Den, ratD19_def, ratD57_def]; ring
  have hM5 : M5 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hF.h6) hF.h8)
      hF.h14) hF.h18) hF.h21) hF.h27) hF.h29
  rw [term_lift (Den := Den) hM5 hD5]
  let M6 :=
    ratF6 x * ratF8 x * ratF13 x * ratF14 x * ratF18 x * ratF27 x * ratF30 x
  have hD6 : ratD20 x * M6 = Den := by
    simp only [M6, Den, ratD20_def, ratD57_def]; ring
  have hM6 : M6 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hF.h6) hF.h8)
      hF.h13) hF.h14) hF.h18) hF.h27) hF.h30
  rw [term_lift (Den := Den) hM6 hD6]
  let M7 :=
    ratF6 x * ratF8 x * ratF13 x * ratF14 x * ratF18 x * ratF27 x * ratF29 x
  have hD7 : ratD21 x * M7 = Den := by
    simp only [M7, Den, ratD21_def, ratD57_def]; ring
  have hM7 : M7 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hF.h6) hF.h8)
      hF.h13) hF.h14) hF.h18) hF.h27) hF.h29
  rw [term_lift (Den := Den) hM7 hD7]
  let M8 :=
    ratF6 x * ratF8 x * ratF9 x * ratF13 x * ratF27 x * ratF29 x * ratF30 x
  have hD8 : ratD22 x * M8 = Den := by
    simp only [M8, Den, ratD22_def, ratD57_def]; ring
  have hM8 : M8 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hF.h6) hF.h8)
      hF.h9) hF.h13) hF.h27) hF.h29) hF.h30
  rw [term_lift (Den := Den) hM8 hD8]
  let M9 :=
    ratF6 x * ratF8 x * ratF9 x * ratF13 x * ratF21 x * ratF27 x * ratF29 x
  have hD9 : ratD24 x * M9 = Den := by
    simp only [M9, Den, ratD24_def, ratD57_def]; ring
  have hM9 : M9 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hF.h6) hF.h8)
      hF.h9) hF.h13) hF.h21) hF.h27) hF.h29
  rw [term_lift (Den := Den) hM9 hD9]
  let M10 :=
    ratF6 x * ratF8 x * ratF9 x * ratF13 x * ratF18 x * ratF27 x * ratF29 x
  have hD10 : ratD26 x * M10 = Den := by
    simp only [M10, Den, ratD26_def, ratD57_def]; ring
  have hM10 : M10 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hF.h6) hF.h8)
      hF.h9) hF.h13) hF.h18) hF.h27) hF.h29
  rw [term_lift (Den := Den) hM10 hD10]
  simp only [← add_div]
  exact cancel_prod_div (mul_ne_zero (mul_ne_zero hF.h1 hF.h29) hF.h30) (elimPoly15 x)

private lemma elimPoly16 {R : Type*} [CommRing R] (x : Fin 6 → R) :
    (ratQ1 x) * (ratF9 x * ratF11 x * ratF30 x) +
    (ratQ2 x) * (ratF6 x * ratF8 x * ratF27 x) =
    (ratF29 x) * ratQ16 x := by
  simp only [ratF6_def, ratF8_def, ratF9_def, ratF11_def, ratF27_def, ratF29_def, ratF30_def,
    ratQ1_def, ratQ2_def, ratQ16_def]
  ring

private lemma elimStep16 {K : Type*} [Field K] (x : Fin 6 → K)
    (hF : RatFactorsNZ x) :
    (ratQ1 x) / ratD36 x +
    (ratQ2 x) / ratD39 x =
    ratQ16 x / ratD35 x := by
  let Den := (ratF29 x) * ratD35 x
  let M0 :=
    ratF9 x * ratF11 x * ratF30 x
  have hD0 : ratD36 x * M0 = Den := by
    simp only [M0, Den, ratD36_def, ratD35_def]; ring
  have hM0 : M0 ≠ 0 :=
    mul_ne_zero (mul_ne_zero hF.h9 hF.h11) hF.h30
  rw [term_lift (Den := Den) hM0 hD0]
  let M1 :=
    ratF6 x * ratF8 x * ratF27 x
  have hD1 : ratD39 x * M1 = Den := by
    simp only [M1, Den, ratD39_def, ratD35_def]; ring
  have hM1 : M1 ≠ 0 :=
    mul_ne_zero (mul_ne_zero hF.h6 hF.h8) hF.h27
  rw [term_lift (Den := Den) hM1 hD1]
  simp only [← add_div]
  exact cancel_prod_div (hF.h29) (elimPoly16 x)

private lemma elimPoly17 {R : Type*} [CommRing R] (x : Fin 6 → R) :
    (ratQ3 x) *
      (ratF3 x * ratF8 x * ratF12 x * ratF21 x * ratF26 x) +
    (ratQ4 x) *
      (ratF2 x * ratF8 x * ratF12 x * ratF20 x * ratF30 x) +
    (ratQ11 x) *
      (ratF2 x * ratF3 x * ratF14 x * ratF26 x * ratF30 x) +
    (ratQ6 x) *
      (ratF2 x * ratF3 x * ratF14 x * ratF21 x * ratF26 x) +
    (-x 4) *
      (ratF2 x * ratF3 x * ratF14 x * ratF18 x * ratF21 x * ratF26 x * ratF30 x) +
    (x 4) *
      (ratF2 x * ratF3 x * ratF14 x * ratF18 x * ratF20 x * ratF26 x * ratF30 x) =
    (ratF25 x) * ratQ17 x := by
  simp only [ratF2_def, ratF3_def, ratF8_def, ratF12_def, ratF14_def, ratF18_def, ratF20_def,
    ratF21_def, ratF25_def, ratF26_def, ratF30_def, ratQ3_def, ratQ4_def, ratQ11_def, ratQ6_def,
    ratQ17_def, ratQ17_c0_def, ratQ17_c1_def, ratQ17_c2_def, ratQ17_c3_def, ratQ17_c4_def,
    ratQ17_c5_def]
  ring

private lemma elimStep17 {K : Type*} [Field K] (x : Fin 6 → K)
    (hF : RatFactorsNZ x) :
    (ratQ3 x) / ratD42 x +
    (ratQ4 x) / ratD47 x +
    (ratQ11 x) / ratD69 x +
    (ratQ6 x) / ratD70 x +
    (-x 4) / ratD87 x +
    (x 4) / ratD90 x =
    ratQ17 x / ratD30 x := by
  let Den := (ratF25 x) * ratD30 x
  let M0 :=
    ratF3 x * ratF8 x * ratF12 x * ratF21 x * ratF26 x
  have hD0 : ratD42 x * M0 = Den := by
    simp only [M0, Den, ratD42_def, ratD30_def]; ring
  have hM0 : M0 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hF.h3 hF.h8) hF.h12) hF.h21) hF.h26
  rw [term_lift (Den := Den) hM0 hD0]
  let M1 :=
    ratF2 x * ratF8 x * ratF12 x * ratF20 x * ratF30 x
  have hD1 : ratD47 x * M1 = Den := by
    simp only [M1, Den, ratD47_def, ratD30_def]; ring
  have hM1 : M1 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hF.h2 hF.h8) hF.h12) hF.h20) hF.h30
  rw [term_lift (Den := Den) hM1 hD1]
  let M2 :=
    ratF2 x * ratF3 x * ratF14 x * ratF26 x * ratF30 x
  have hD2 : ratD69 x * M2 = Den := by
    simp only [M2, Den, ratD69_def, ratD30_def]; ring
  have hM2 : M2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hF.h2 hF.h3) hF.h14) hF.h26) hF.h30
  rw [term_lift (Den := Den) hM2 hD2]
  let M3 :=
    ratF2 x * ratF3 x * ratF14 x * ratF21 x * ratF26 x
  have hD3 : ratD70 x * M3 = Den := by
    simp only [M3, Den, ratD70_def, ratD30_def]; ring
  have hM3 : M3 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hF.h2 hF.h3) hF.h14) hF.h21) hF.h26
  rw [term_lift (Den := Den) hM3 hD3]
  let M4 :=
    ratF2 x * ratF3 x * ratF14 x * ratF18 x * ratF21 x * ratF26 x * ratF30 x
  have hD4 : ratD87 x * M4 = Den := by
    simp only [M4, Den, ratD87_def, ratD30_def]; ring
  have hM4 : M4 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hF.h2) hF.h3)
      hF.h14) hF.h18) hF.h21) hF.h26) hF.h30
  rw [term_lift (Den := Den) hM4 hD4]
  let M5 :=
    ratF2 x * ratF3 x * ratF14 x * ratF18 x * ratF20 x * ratF26 x * ratF30 x
  have hD5 : ratD90 x * M5 = Den := by
    simp only [M5, Den, ratD90_def, ratD30_def]; ring
  have hM5 : M5 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hF.h2) hF.h3)
      hF.h14) hF.h18) hF.h20) hF.h26) hF.h30
  rw [term_lift (Den := Den) hM5 hD5]
  simp only [← add_div]
  exact cancel_prod_div (hF.h25) (elimPoly17 x)

private lemma elimPoly18 {R : Type*} [CommRing R] (x : Fin 6 → R) :
    (ratQ13 x) *
      (ratF11 x * ratF20 x * ratF21 x * ratF30 x) +
    (ratQ17 x) *
      (ratF6 x * ratF9 x * ratF13 x * ratF27 x) +
    (ratQ14 x) *
      (ratF6 x * ratF9 x * ratF12 x * ratF14 x * ratF27 x * ratF30 x) +
    (ratQ16 x) *
      (ratF3 x * ratF12 x * ratF14 x * ratF18 x * ratF21 x * ratF26 x) =
    (ratF2 x * ratF3 x * ratF26 x) * ratQ18 x := by
  simp only [ratF2_def, ratF3_def, ratF6_def, ratF9_def, ratF11_def, ratF12_def, ratF13_def,
    ratF14_def, ratF18_def, ratF20_def, ratF21_def, ratF26_def, ratF27_def, ratF30_def,
    ratQ13_def, ratQ13_c0_def, ratQ13_c1_def, ratQ13_c2_def, ratQ13_c3_def, ratQ17_def,
    ratQ17_c0_def, ratQ17_c1_def, ratQ17_c2_def, ratQ17_c3_def, ratQ17_c4_def, ratQ17_c5_def,
    ratQ14_def, ratQ16_def, ratQ18_def, ratQ18_c0_def, ratQ18_c1_def, ratQ18_c2_def,
    ratQ18_c3_def, ratQ18_c4_def, ratQ18_c5_def, ratQ18_c6_def, ratQ18_c7_def]
  ring

private lemma elimStep18 {K : Type*} [Field K] (x : Fin 6 → K)
    (hF : RatFactorsNZ x) :
    (ratQ13 x) / ratD29 x +
    (ratQ17 x) / ratD30 x +
    (ratQ14 x) / ratD31 x +
    (ratQ16 x) / ratD35 x =
    ratQ18 x / ratD58 x := by
  let Den := (ratF2 x * ratF3 x * ratF26 x) * ratD58 x
  let M0 :=
    ratF11 x * ratF20 x * ratF21 x * ratF30 x
  have hD0 : ratD29 x * M0 = Den := by
    simp only [M0, Den, ratD29_def, ratD58_def]; ring
  have hM0 : M0 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hF.h11 hF.h20) hF.h21) hF.h30
  rw [term_lift (Den := Den) hM0 hD0]
  let M1 :=
    ratF6 x * ratF9 x * ratF13 x * ratF27 x
  have hD1 : ratD30 x * M1 = Den := by
    simp only [M1, Den, ratD30_def, ratD58_def]; ring
  have hM1 : M1 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hF.h6 hF.h9) hF.h13) hF.h27
  rw [term_lift (Den := Den) hM1 hD1]
  let M2 :=
    ratF6 x * ratF9 x * ratF12 x * ratF14 x * ratF27 x * ratF30 x
  have hD2 : ratD31 x * M2 = Den := by
    simp only [M2, Den, ratD31_def, ratD58_def]; ring
  have hM2 : M2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hF.h6) hF.h9) hF.h12) hF.h14)
      hF.h27) hF.h30
  rw [term_lift (Den := Den) hM2 hD2]
  let M3 :=
    ratF3 x * ratF12 x * ratF14 x * ratF18 x * ratF21 x * ratF26 x
  have hD3 : ratD35 x * M3 = Den := by
    simp only [M3, Den, ratD35_def, ratD58_def]; ring
  have hM3 : M3 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hF.h3) hF.h12) hF.h14) hF.h18)
      hF.h21) hF.h26
  rw [term_lift (Den := Den) hM3 hD3]
  simp only [← add_div]
  exact cancel_prod_div (mul_ne_zero (mul_ne_zero hF.h2 hF.h3) hF.h26) (elimPoly18 x)

private lemma elimPoly19 {R : Type*} [CommRing R] (x : Fin 6 → R) :
    (ratQ15 x) * (ratF30 x) +
    (ratQ18 x) +
    (ratQ7 x) *
      (ratF8 x * ratF11 x * ratF13 x * ratF18 x * ratF30 x) +
    (ratQ12 x) *
      (ratF6 x * ratF9 x * ratF14 x * ratF21 x * ratF27 x) +
    (x 2) *
      (ratF6 x * ratF9 x * ratF13 x * ratF14 x * ratF18 x * ratF21 x * ratF30 x) =
    (ratF20 x * ratF6 x * ratF9 x * ratF14 x * ratF21 x * ratF30 x) * ratQ19 x := by
  simp only [ratF6_def, ratF8_def, ratF9_def, ratF11_def, ratF13_def, ratF14_def, ratF18_def,
    ratF20_def, ratF21_def, ratF27_def, ratF30_def, ratQ15_def, ratQ15_c0_def, ratQ15_c1_def,
    ratQ15_c2_def, ratQ15_c3_def, ratQ18_def, ratQ18_c0_def, ratQ18_c1_def, ratQ18_c2_def,
    ratQ18_c3_def, ratQ18_c4_def, ratQ18_c5_def, ratQ18_c6_def, ratQ18_c7_def, ratQ7_def,
    ratQ12_def, ratQ19_def]
  ring

private lemma elimStep19 {K : Type*} [Field K] (x : Fin 6 → K)
    (hF : RatFactorsNZ x) :
    (ratQ15 x) / ratD57 x +
    (ratQ18 x) / ratD58 x +
    (ratQ7 x) / ratD59 x +
    (ratQ12 x) / ratD63 x +
    (x 2) / ratD88 x =
    ratQ19 x / ratD64 x := by
  let Den := (ratF20 x * ratF6 x * ratF9 x * ratF14 x * ratF21 x * ratF30 x) * ratD64 x
  let M0 :=
    ratF30 x
  have hD0 : ratD57 x * M0 = Den := by
    simp only [M0, Den, ratD57_def, ratD64_def]; ring
  have hM0 : M0 ≠ 0 :=
    hF.h30
  rw [term_lift (Den := Den) hM0 hD0]
  have hD1 : ratD58 x = Den := by
    simp only [Den, ratD58_def, ratD64_def]; ring
  rw [div_congr_denom hD1]
  let M2 :=
    ratF8 x * ratF11 x * ratF13 x * ratF18 x * ratF30 x
  have hD2 : ratD59 x * M2 = Den := by
    simp only [M2, Den, ratD59_def, ratD64_def]; ring
  have hM2 : M2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hF.h8 hF.h11) hF.h13) hF.h18) hF.h30
  rw [term_lift (Den := Den) hM2 hD2]
  let M3 :=
    ratF6 x * ratF9 x * ratF14 x * ratF21 x * ratF27 x
  have hD3 : ratD63 x * M3 = Den := by
    simp only [M3, Den, ratD63_def, ratD64_def]; ring
  have hM3 : M3 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hF.h6 hF.h9) hF.h14) hF.h21) hF.h27
  rw [term_lift (Den := Den) hM3 hD3]
  let M4 :=
    ratF6 x * ratF9 x * ratF13 x * ratF14 x * ratF18 x * ratF21 x * ratF30 x
  have hD4 : ratD88 x * M4 = Den := by
    simp only [M4, Den, ratD88_def, ratD64_def]; ring
  have hM4 : M4 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hF.h6) hF.h9)
      hF.h13) hF.h14) hF.h18) hF.h21) hF.h30
  rw [term_lift (Den := Den) hM4 hD4]
  simp only [← add_div]
  refine cancel_prod_div ?_ (elimPoly19 x)
  exact
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hF.h20 hF.h6) hF.h9) hF.h14)
      hF.h21) hF.h30

private lemma elimPoly20 {R : Type*} [CommRing R] (x : Fin 6 → R) :
    (1) * (ratF18 x * ratF27 x * ratF30 x) +
    (ratQ19 x) * (ratF30 x) +
    (-x 0) * (ratF18 x * ratF27 x) +
    (-x 2) * (ratF13 x * ratF30 x) +
    (x 0) * (ratF13 x * ratF27 x) =
    0 := by
  simp only [ratF13_def, ratF18_def, ratF27_def, ratF30_def, ratQ19_def]
  ring

private lemma elimStep20 {K : Type*} [Field K] (x : Fin 6 → K)
    (hF : RatFactorsNZ x) :
    (1) / ratD62 x +
    (ratQ19 x) / ratD64 x +
    (-x 0) / ratD68 x +
    (-x 2) / ratD78 x +
    (x 0) / ratD79 x =
    0 := by
  let Den := ratF8 x * ratF11 x * ratF12 x * ratF13 x * ratF18 x * ratF27 x * ratF30 x
  let M0 :=
    ratF18 x * ratF27 x * ratF30 x
  have hD0 : ratD62 x * M0 = Den := by
    simp only [M0, Den, ratD62_def]; ring
  have hM0 : M0 ≠ 0 :=
    mul_ne_zero (mul_ne_zero hF.h18 hF.h27) hF.h30
  rw [term_lift (Den := Den) hM0 hD0]
  let M1 :=
    ratF30 x
  have hD1 : ratD64 x * M1 = Den := by
    simp only [M1, Den, ratD64_def]
  have hM1 : M1 ≠ 0 :=
    hF.h30
  rw [term_lift (Den := Den) hM1 hD1]
  let M2 :=
    ratF18 x * ratF27 x
  have hD2 : ratD68 x * M2 = Den := by
    simp only [M2, Den, ratD68_def]; ring
  have hM2 : M2 ≠ 0 :=
    mul_ne_zero hF.h18 hF.h27
  rw [term_lift (Den := Den) hM2 hD2]
  let M3 :=
    ratF13 x * ratF30 x
  have hD3 : ratD78 x * M3 = Den := by
    simp only [M3, Den, ratD78_def]; ring
  have hM3 : M3 ≠ 0 :=
    mul_ne_zero hF.h13 hF.h30
  rw [term_lift (Den := Den) hM3 hD3]
  let M4 :=
    ratF13 x * ratF27 x
  have hD4 : ratD79 x * M4 = Den := by
    simp only [M4, Den, ratD79_def]; ring
  have hM4 : M4 ≠ 0 :=
    mul_ne_zero hF.h13 hF.h27
  rw [term_lift (Den := Den) hM4 hD4]
  simp only [← add_div]
  rw [elimPoly20 x, zero_div]

/-- Algebraic rational identity of Section 4: over any field `K` where the 32 denominator factors
do not vanish, `fam1Rat x + ⋯ + fam9Rat x = (∏ c, (1 - x c))⁻¹`. -/
theorem sum_famRat_eq_inv_prod {K : Type*} [Field K] (x : Fin 6 → K)
    (hF : RatFactorsNZ x) :
    fam1Rat x + fam2Rat x + fam3Rat x + fam4Rat x + fam5Rat x +
      fam6Rat x + fam7Rat x + fam8Rat x + fam9Rat x =
      (∏ c : Fin 6, (1 - x c))⁻¹ := by
  have hprod : (∏ c : Fin 6, (1 - x c))⁻¹ = 1 / ratD27 x := by
    rw [one_div]
    congr 1
    simp only [Fin.prod_univ_six, ratD27_def, ratF2_def, ratF3_def, ratF4_def,
      ratF6_def, ratF9_def, ratF14_def]
    ring
  rw [hprod, fam1Rat_buckets, fam2Rat_buckets, fam3Rat_buckets, fam4Rat_buckets,
    fam5Rat_buckets, fam6Rat_buckets, fam7Rat_buckets, fam8Rat_buckets, fam9Rat_buckets]
  apply sub_eq_zero.mp
  linear_combination
    elimStep1 x hF +
    elimStep2 x hF +
    elimStep3 x hF +
    elimStep4 x hF +
    elimStep5 x hF +
    elimStep6 x hF +
    elimStep7 x hF +
    elimStep8 x hF +
    elimStep9 x hF +
    elimStep10 x hF +
    elimStep11 x hF +
    elimStep12 x hF +
    elimStep13 x hF +
    elimStep14 x hF +
    elimStep15 x hF +
    elimStep16 x hF +
    elimStep17 x hF +
    elimStep18 x hF +
    elimStep19 x hF +
    elimStep20 x hF

/-- Specialization of the Section 4 rational generating function identity to `X6` in `K6`. -/
theorem sum_famRat_eq_generatingSeries_K6 :
    fam1Rat X6 + fam2Rat X6 + fam3Rat X6 + fam4Rat X6 + fam5Rat X6 +
      fam6Rat X6 + fam7Rat X6 + fam8Rat X6 + fam9Rat X6 =
      (∏ c : Fin 6, (1 - X6 c))⁻¹ :=
  sum_famRat_eq_inv_prod X6 ratFactorsNZ_X6

end Papers.arxiv_2212_02700
