module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangdong Wen, "A symmetric chain
   decomposition of $L(5,n)$", arXiv:2212.02700, https://arxiv.org/abs/2212.02700. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2212_02700.RationalIdentityPolys

import Mathlib.Tactic.Ring

/-!
# Section 4 Rational Identity: Elimination Steps 1 to 14

This module proves the first 14 factor-elimination steps used in the proof of the Section 4
multivariate rational generating function identity of `arXiv:2212.02700`.

## Main declarations

- `Papers.arxiv_2212_02700.elimStep1` .. `Papers.arxiv_2212_02700.elimStep14`.

## Source correspondence

Source file: `main.tex` (`arXiv:2212.02700`, Section 4).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_02700

private lemma elimPoly1 {R : Type*} [CommRing R] (x : Fin 6 → R) :
    (x 2 ^ 2 * x 5 ^ 2) * (ratF6 x * ratF29 x) +
    (-x 1 * x 2 * x 5 ^ 2) * (ratF6 x * ratF27 x) +
    (x 2 ^ 2 * x 5) * (ratF2 x * ratF29 x) +
    (-x 1 * x 2 * x 5) * (ratF2 x * ratF27 x) =
    (ratF7 x) * ratQ1 x := by
  simp only [ratF2_def, ratF6_def, ratF7_def, ratF27_def, ratF29_def, ratQ1_def]
  ring

/-- Factor-elimination step 1 in the Section 4 rational identity. -/
theorem elimStep1 {K : Type*} [Field K] (x : Fin 6 → K)
    (hF : RatFactorsNZ x) :
    (x 2 ^ 2 * x 5 ^ 2) / ratD37 x +
    (-x 1 * x 2 * x 5 ^ 2) / ratD38 x +
    (x 2 ^ 2 * x 5) / ratD55 x +
    (-x 1 * x 2 * x 5) / ratD56 x =
    ratQ1 x / ratD36 x := by
  let Den := (ratF7 x) * ratD36 x
  let M0 :=
    ratF6 x * ratF29 x
  have hD0 : ratD37 x * M0 = Den := by
    simp only [M0, Den, ratD37_def, ratD36_def]; ring
  have hM0 : M0 ≠ 0 :=
    mul_ne_zero hF.h6 hF.h29
  rw [term_lift (Den := Den) hM0 hD0]
  let M1 :=
    ratF6 x * ratF27 x
  have hD1 : ratD38 x * M1 = Den := by
    simp only [M1, Den, ratD38_def, ratD36_def]; ring
  have hM1 : M1 ≠ 0 :=
    mul_ne_zero hF.h6 hF.h27
  rw [term_lift (Den := Den) hM1 hD1]
  let M2 :=
    ratF2 x * ratF29 x
  have hD2 : ratD55 x * M2 = Den := by
    simp only [M2, Den, ratD55_def, ratD36_def]; ring
  have hM2 : M2 ≠ 0 :=
    mul_ne_zero hF.h2 hF.h29
  rw [term_lift (Den := Den) hM2 hD2]
  let M3 :=
    ratF2 x * ratF27 x
  have hD3 : ratD56 x * M3 = Den := by
    simp only [M3, Den, ratD56_def, ratD36_def]; ring
  have hM3 : M3 ≠ 0 :=
    mul_ne_zero hF.h2 hF.h27
  rw [term_lift (Den := Den) hM3 hD3]
  simp only [← add_div]
  exact cancel_prod_div (hF.h7) (elimPoly1 x)

private lemma elimPoly2 {R : Type*} [CommRing R] (x : Fin 6 → R) :
    (x 1 ^ 2 * x 5 ^ 2) * (ratF9 x * ratF30 x) +
    (-x 0 * x 1 * x 5 ^ 2) * (ratF9 x * ratF29 x) +
    (x 1 ^ 2 * x 5) * (ratF2 x * ratF30 x) +
    (-x 0 * x 1 * x 5) * (ratF2 x * ratF29 x) =
    (ratF10 x) * ratQ2 x := by
  simp only [ratF2_def, ratF9_def, ratF10_def, ratF29_def, ratF30_def, ratQ2_def]
  ring

/-- Factor-elimination step 2 in the Section 4 rational identity. -/
theorem elimStep2 {K : Type*} [Field K] (x : Fin 6 → K)
    (hF : RatFactorsNZ x) :
    (x 1 ^ 2 * x 5 ^ 2) / ratD40 x +
    (-x 0 * x 1 * x 5 ^ 2) / ratD41 x +
    (x 1 ^ 2 * x 5) / ratD91 x +
    (-x 0 * x 1 * x 5) / ratD92 x =
    ratQ2 x / ratD39 x := by
  let Den := (ratF10 x) * ratD39 x
  let M0 :=
    ratF9 x * ratF30 x
  have hD0 : ratD40 x * M0 = Den := by
    simp only [M0, Den, ratD40_def, ratD39_def]; ring
  have hM0 : M0 ≠ 0 :=
    mul_ne_zero hF.h9 hF.h30
  rw [term_lift (Den := Den) hM0 hD0]
  let M1 :=
    ratF9 x * ratF29 x
  have hD1 : ratD41 x * M1 = Den := by
    simp only [M1, Den, ratD41_def, ratD39_def]; ring
  have hM1 : M1 ≠ 0 :=
    mul_ne_zero hF.h9 hF.h29
  rw [term_lift (Den := Den) hM1 hD1]
  let M2 :=
    ratF2 x * ratF30 x
  have hD2 : ratD91 x * M2 = Den := by
    simp only [M2, Den, ratD91_def, ratD39_def]; ring
  have hM2 : M2 ≠ 0 :=
    mul_ne_zero hF.h2 hF.h30
  rw [term_lift (Den := Den) hM2 hD2]
  let M3 :=
    ratF2 x * ratF29 x
  have hD3 : ratD92 x * M3 = Den := by
    simp only [M3, Den, ratD92_def, ratD39_def]; ring
  have hM3 : M3 ≠ 0 :=
    mul_ne_zero hF.h2 hF.h29
  rw [term_lift (Den := Den) hM3 hD3]
  simp only [← add_div]
  exact cancel_prod_div (hF.h10) (elimPoly2 x)

private lemma elimPoly3 {R : Type*} [CommRing R] (x : Fin 6 → R) :
    (-x 0 * x 4 * x 5 ^ 2) * (ratF14 x * ratF30 x) +
    (x 0 ^ 2 * x 5 ^ 2) * (ratF14 x * ratF25 x) +
    (-x 0 * x 4 * x 5) * (ratF2 x * ratF30 x) +
    (x 0 ^ 2 * x 5) * (ratF2 x * ratF25 x) =
    (ratF15 x) * ratQ3 x := by
  simp only [ratF2_def, ratF14_def, ratF15_def, ratF25_def, ratF30_def, ratQ3_def]
  ring

/-- Factor-elimination step 3 in the Section 4 rational identity. -/
theorem elimStep3 {K : Type*} [Field K] (x : Fin 6 → K)
    (hF : RatFactorsNZ x) :
    (-x 0 * x 4 * x 5 ^ 2) / ratD43 x +
    (x 0 ^ 2 * x 5 ^ 2) / ratD44 x +
    (-x 0 * x 4 * x 5) / ratD95 x +
    (x 0 ^ 2 * x 5) / ratD96 x =
    ratQ3 x / ratD42 x := by
  let Den := (ratF15 x) * ratD42 x
  let M0 :=
    ratF14 x * ratF30 x
  have hD0 : ratD43 x * M0 = Den := by
    simp only [M0, Den, ratD43_def, ratD42_def]; ring
  have hM0 : M0 ≠ 0 :=
    mul_ne_zero hF.h14 hF.h30
  rw [term_lift (Den := Den) hM0 hD0]
  let M1 :=
    ratF14 x * ratF25 x
  have hD1 : ratD44 x * M1 = Den := by
    simp only [M1, Den, ratD44_def, ratD42_def]; ring
  have hM1 : M1 ≠ 0 :=
    mul_ne_zero hF.h14 hF.h25
  rw [term_lift (Den := Den) hM1 hD1]
  let M2 :=
    ratF2 x * ratF30 x
  have hD2 : ratD95 x * M2 = Den := by
    simp only [M2, Den, ratD95_def, ratD42_def]; ring
  have hM2 : M2 ≠ 0 :=
    mul_ne_zero hF.h2 hF.h30
  rw [term_lift (Den := Den) hM2 hD2]
  let M3 :=
    ratF2 x * ratF25 x
  have hD3 : ratD96 x * M3 = Den := by
    simp only [M3, Den, ratD96_def, ratD42_def]; ring
  have hM3 : M3 ≠ 0 :=
    mul_ne_zero hF.h2 hF.h25
  rw [term_lift (Den := Den) hM3 hD3]
  simp only [← add_div]
  exact cancel_prod_div (hF.h15) (elimPoly3 x)

private lemma elimPoly4 {R : Type*} [CommRing R] (x : Fin 6 → R) :
    (x 0 * x 4 ^ 3) * (ratF14 x * ratF26 x) +
    (-x 0 * x 3 * x 4 ^ 2) * (ratF14 x * ratF25 x) +
    (x 0 * x 4 ^ 2) * (ratF3 x * ratF26 x) +
    (-x 0 * x 3 * x 4) * (ratF3 x * ratF25 x) =
    (ratF16 x) * ratQ4 x := by
  simp only [ratF3_def, ratF14_def, ratF16_def, ratF25_def, ratF26_def, ratQ4_def]
  ring

/-- Factor-elimination step 4 in the Section 4 rational identity. -/
theorem elimStep4 {K : Type*} [Field K] (x : Fin 6 → K)
    (hF : RatFactorsNZ x) :
    (x 0 * x 4 ^ 3) / ratD48 x +
    (-x 0 * x 3 * x 4 ^ 2) / ratD49 x +
    (x 0 * x 4 ^ 2) / ratD97 x +
    (-x 0 * x 3 * x 4) / ratD98 x =
    ratQ4 x / ratD47 x := by
  let Den := (ratF16 x) * ratD47 x
  let M0 :=
    ratF14 x * ratF26 x
  have hD0 : ratD48 x * M0 = Den := by
    simp only [M0, Den, ratD48_def, ratD47_def]; ring
  have hM0 : M0 ≠ 0 :=
    mul_ne_zero hF.h14 hF.h26
  rw [term_lift (Den := Den) hM0 hD0]
  let M1 :=
    ratF14 x * ratF25 x
  have hD1 : ratD49 x * M1 = Den := by
    simp only [M1, Den, ratD49_def, ratD47_def]; ring
  have hM1 : M1 ≠ 0 :=
    mul_ne_zero hF.h14 hF.h25
  rw [term_lift (Den := Den) hM1 hD1]
  let M2 :=
    ratF3 x * ratF26 x
  have hD2 : ratD97 x * M2 = Den := by
    simp only [M2, Den, ratD97_def, ratD47_def]; ring
  have hM2 : M2 ≠ 0 :=
    mul_ne_zero hF.h3 hF.h26
  rw [term_lift (Den := Den) hM2 hD2]
  let M3 :=
    ratF3 x * ratF25 x
  have hD3 : ratD98 x * M3 = Den := by
    simp only [M3, Den, ratD98_def, ratD47_def]; ring
  have hM3 : M3 ≠ 0 :=
    mul_ne_zero hF.h3 hF.h25
  rw [term_lift (Den := Den) hM3 hD3]
  simp only [← add_div]
  exact cancel_prod_div (hF.h16) (elimPoly4 x)

private lemma elimPoly5 {R : Type*} [CommRing R] (x : Fin 6 → R) :
    (x 0 * x 3 ^ 3) * (ratF14 x * ratF27 x) +
    (-x 0 * x 2 * x 3 ^ 2) * (ratF14 x * ratF26 x) +
    (x 0 * x 3 ^ 2) * (ratF4 x * ratF27 x) +
    (-x 0 * x 2 * x 3) * (ratF4 x * ratF26 x) =
    (ratF17 x) * ratQ5 x := by
  simp only [ratF4_def, ratF14_def, ratF17_def, ratF26_def, ratF27_def, ratQ5_def]
  ring

/-- Factor-elimination step 5 in the Section 4 rational identity. -/
theorem elimStep5 {K : Type*} [Field K] (x : Fin 6 → K)
    (hF : RatFactorsNZ x) :
    (x 0 * x 3 ^ 3) / ratD53 x +
    (-x 0 * x 2 * x 3 ^ 2) / ratD54 x +
    (x 0 * x 3 ^ 2) / ratD99 x +
    (-x 0 * x 2 * x 3) / ratD100 x =
    ratQ5 x / ratD52 x := by
  let Den := (ratF17 x) * ratD52 x
  let M0 :=
    ratF14 x * ratF27 x
  have hD0 : ratD53 x * M0 = Den := by
    simp only [M0, Den, ratD53_def, ratD52_def]; ring
  have hM0 : M0 ≠ 0 :=
    mul_ne_zero hF.h14 hF.h27
  rw [term_lift (Den := Den) hM0 hD0]
  let M1 :=
    ratF14 x * ratF26 x
  have hD1 : ratD54 x * M1 = Den := by
    simp only [M1, Den, ratD54_def, ratD52_def]; ring
  have hM1 : M1 ≠ 0 :=
    mul_ne_zero hF.h14 hF.h26
  rw [term_lift (Den := Den) hM1 hD1]
  let M2 :=
    ratF4 x * ratF27 x
  have hD2 : ratD99 x * M2 = Den := by
    simp only [M2, Den, ratD99_def, ratD52_def]; ring
  have hM2 : M2 ≠ 0 :=
    mul_ne_zero hF.h4 hF.h27
  rw [term_lift (Den := Den) hM2 hD2]
  let M3 :=
    ratF4 x * ratF26 x
  have hD3 : ratD100 x * M3 = Den := by
    simp only [M3, Den, ratD100_def, ratD52_def]; ring
  have hM3 : M3 ≠ 0 :=
    mul_ne_zero hF.h4 hF.h26
  rw [term_lift (Den := Den) hM3 hD3]
  simp only [← add_div]
  exact cancel_prod_div (hF.h17) (elimPoly5 x)

private lemma elimPoly6 {R : Type*} [CommRing R] (x : Fin 6 → R) :
    (-x 0 * x 1 * x 2 * x 3 * x 4 ^ 2 * x 5) * (ratF20 x * ratF30 x) +
    (x 0 ^ 2 * x 1 * x 2 * x 3 * x 4 * x 5) * (ratF20 x * ratF25 x) +
    (-x 0 ^ 2 * x 1 * x 2 ^ 2 * x 3 * x 4 ^ 2 * x 5 ^ 2) * (ratF18 x * ratF30 x) +
    (x 0 ^ 3 * x 1 * x 2 ^ 2 * x 3 * x 4 * x 5 ^ 2) * (ratF18 x * ratF25 x) =
    (ratF23 x) * ratQ6 x := by
  simp only [ratF18_def, ratF20_def, ratF23_def, ratF25_def, ratF30_def, ratQ6_def]
  ring

/-- Factor-elimination step 6 in the Section 4 rational identity. -/
theorem elimStep6 {K : Type*} [Field K] (x : Fin 6 → K)
    (hF : RatFactorsNZ x) :
    (-x 0 * x 1 * x 2 * x 3 * x 4 ^ 2 * x 5) / ratD73 x +
    (x 0 ^ 2 * x 1 * x 2 * x 3 * x 4 * x 5) / ratD74 x +
    (-x 0 ^ 2 * x 1 * x 2 ^ 2 * x 3 * x 4 ^ 2 * x 5 ^ 2) / ratD83 x +
    (x 0 ^ 3 * x 1 * x 2 ^ 2 * x 3 * x 4 * x 5 ^ 2) / ratD84 x =
    ratQ6 x / ratD70 x := by
  let Den := (ratF23 x) * ratD70 x
  let M0 :=
    ratF20 x * ratF30 x
  have hD0 : ratD73 x * M0 = Den := by
    simp only [M0, Den, ratD73_def, ratD70_def]; ring
  have hM0 : M0 ≠ 0 :=
    mul_ne_zero hF.h20 hF.h30
  rw [term_lift (Den := Den) hM0 hD0]
  let M1 :=
    ratF20 x * ratF25 x
  have hD1 : ratD74 x * M1 = Den := by
    simp only [M1, Den, ratD74_def, ratD70_def]; ring
  have hM1 : M1 ≠ 0 :=
    mul_ne_zero hF.h20 hF.h25
  rw [term_lift (Den := Den) hM1 hD1]
  let M2 :=
    ratF18 x * ratF30 x
  have hD2 : ratD83 x * M2 = Den := by
    simp only [M2, Den, ratD83_def, ratD70_def]; ring
  have hM2 : M2 ≠ 0 :=
    mul_ne_zero hF.h18 hF.h30
  rw [term_lift (Den := Den) hM2 hD2]
  let M3 :=
    ratF18 x * ratF25 x
  have hD3 : ratD84 x * M3 = Den := by
    simp only [M3, Den, ratD84_def, ratD70_def]; ring
  have hM3 : M3 ≠ 0 :=
    mul_ne_zero hF.h18 hF.h25
  rw [term_lift (Den := Den) hM3 hD3]
  simp only [← add_div]
  exact cancel_prod_div (hF.h23) (elimPoly6 x)

private lemma elimPoly7 {R : Type*} [CommRing R] (x : Fin 6 → R) :
    (x 0 * x 2 ^ 3) *
      (ratF9 x * ratF14 x * ratF29 x * ratF30 x) +
    (-x 0 * x 1 * x 2 ^ 2) *
      (ratF9 x * ratF14 x * ratF27 x * ratF30 x) +
    (x 0 * x 1 ^ 2 * x 2) *
      (ratF6 x * ratF14 x * ratF27 x * ratF30 x) +
    (-x 0 ^ 2 * x 1 * x 2) *
      (ratF6 x * ratF14 x * ratF27 x * ratF29 x) +
    (x 0 * x 2 ^ 2) *
      (ratF6 x * ratF9 x * ratF29 x * ratF30 x) +
    (x 0 ^ 2 * x 1 * x 2) *
      (ratF6 x * ratF9 x * ratF27 x * ratF29 x) =
    (ratF19 x * ratF29 x * ratF30 x) * ratQ7 x := by
  simp only [ratF6_def, ratF9_def, ratF14_def, ratF19_def, ratF27_def, ratF29_def, ratF30_def,
    ratQ7_def]
  ring

/-- Factor-elimination step 7 in the Section 4 rational identity. -/
theorem elimStep7 {K : Type*} [Field K] (x : Fin 6 → K)
    (hF : RatFactorsNZ x) :
    (x 0 * x 2 ^ 3) / ratD60 x +
    (-x 0 * x 1 * x 2 ^ 2) / ratD61 x +
    (x 0 * x 1 ^ 2 * x 2) / ratD93 x +
    (-x 0 ^ 2 * x 1 * x 2) / ratD94 x +
    (x 0 * x 2 ^ 2) / ratD101 x +
    (x 0 ^ 2 * x 1 * x 2) / ratD102 x =
    ratQ7 x / ratD59 x := by
  let Den := (ratF19 x * ratF29 x * ratF30 x) * ratD59 x
  let M0 :=
    ratF9 x * ratF14 x * ratF29 x * ratF30 x
  have hD0 : ratD60 x * M0 = Den := by
    simp only [M0, Den, ratD60_def, ratD59_def]; ring
  have hM0 : M0 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hF.h9 hF.h14) hF.h29) hF.h30
  rw [term_lift (Den := Den) hM0 hD0]
  let M1 :=
    ratF9 x * ratF14 x * ratF27 x * ratF30 x
  have hD1 : ratD61 x * M1 = Den := by
    simp only [M1, Den, ratD61_def, ratD59_def]; ring
  have hM1 : M1 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hF.h9 hF.h14) hF.h27) hF.h30
  rw [term_lift (Den := Den) hM1 hD1]
  let M2 :=
    ratF6 x * ratF14 x * ratF27 x * ratF30 x
  have hD2 : ratD93 x * M2 = Den := by
    simp only [M2, Den, ratD93_def, ratD59_def]; ring
  have hM2 : M2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hF.h6 hF.h14) hF.h27) hF.h30
  rw [term_lift (Den := Den) hM2 hD2]
  let M3 :=
    ratF6 x * ratF14 x * ratF27 x * ratF29 x
  have hD3 : ratD94 x * M3 = Den := by
    simp only [M3, Den, ratD94_def, ratD59_def]; ring
  have hM3 : M3 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hF.h6 hF.h14) hF.h27) hF.h29
  rw [term_lift (Den := Den) hM3 hD3]
  let M4 :=
    ratF6 x * ratF9 x * ratF29 x * ratF30 x
  have hD4 : ratD101 x * M4 = Den := by
    simp only [M4, Den, ratD101_def, ratD59_def]; ring
  have hM4 : M4 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hF.h6 hF.h9) hF.h29) hF.h30
  rw [term_lift (Den := Den) hM4 hD4]
  let M5 :=
    ratF6 x * ratF9 x * ratF27 x * ratF29 x
  have hD5 : ratD102 x * M5 = Den := by
    simp only [M5, Den, ratD102_def, ratD59_def]; ring
  have hM5 : M5 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hF.h6 hF.h9) hF.h27) hF.h29
  rw [term_lift (Den := Den) hM5 hD5]
  simp only [← add_div]
  exact cancel_prod_div (mul_ne_zero (mul_ne_zero hF.h19 hF.h29) hF.h30) (elimPoly7 x)

private lemma elimPoly8 {R : Type*} [CommRing R] (x : Fin 6 → R) :
    (x 2 * x 5 ^ 2 + x 3 * x 5) *
      (ratF3 x * ratF4 x * ratF25 x * ratF26 x * ratF27 x) +
    (-x 3 * x 4 * x 5) *
      (ratF3 x * ratF4 x * ratF26 x * ratF27 x) +
    (-x 2 ^ 2 * x 5 ^ 2) *
      (ratF3 x * ratF4 x * ratF25 x * ratF26 x) +
    (x 3 * x 4 * x 5) *
      (ratF2 x * ratF4 x * ratF26 x * ratF27 x) +
    (-x 3 ^ 2 * x 5) *
      (ratF2 x * ratF4 x * ratF25 x * ratF27 x) +
    (x 3 ^ 2 * x 5) *
      (ratF2 x * ratF3 x * ratF25 x * ratF27 x) +
    (-x 2 * x 3 * x 5) *
      (ratF2 x * ratF3 x * ratF25 x * ratF26 x) =
    (ratF5 x * ratF25 x * ratF26 x) * ratQ8 x := by
  simp only [ratF2_def, ratF3_def, ratF4_def, ratF5_def, ratF25_def, ratF26_def, ratF27_def,
    ratQ8_def]
  ring

/-- Factor-elimination step 8 in the Section 4 rational identity. -/
theorem elimStep8 {K : Type*} [Field K] (x : Fin 6 → K)
    (hF : RatFactorsNZ x) :
    (x 2 * x 5 ^ 2 + x 3 * x 5) / ratD32 x +
    (-x 3 * x 4 * x 5) / ratD33 x +
    (-x 2 ^ 2 * x 5 ^ 2) / ratD34 x +
    (x 3 * x 4 * x 5) / ratD45 x +
    (-x 3 ^ 2 * x 5) / ratD46 x +
    (x 3 ^ 2 * x 5) / ratD50 x +
    (-x 2 * x 3 * x 5) / ratD51 x =
    ratQ8 x / ratD28 x := by
  let Den := (ratF5 x * ratF25 x * ratF26 x) * ratD28 x
  let M0 :=
    ratF3 x * ratF4 x * ratF25 x * ratF26 x * ratF27 x
  have hD0 : ratD32 x * M0 = Den := by
    simp only [M0, Den, ratD32_def, ratD28_def]; ring
  have hM0 : M0 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hF.h3 hF.h4) hF.h25) hF.h26) hF.h27
  rw [term_lift (Den := Den) hM0 hD0]
  let M1 :=
    ratF3 x * ratF4 x * ratF26 x * ratF27 x
  have hD1 : ratD33 x * M1 = Den := by
    simp only [M1, Den, ratD33_def, ratD28_def]; ring
  have hM1 : M1 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hF.h3 hF.h4) hF.h26) hF.h27
  rw [term_lift (Den := Den) hM1 hD1]
  let M2 :=
    ratF3 x * ratF4 x * ratF25 x * ratF26 x
  have hD2 : ratD34 x * M2 = Den := by
    simp only [M2, Den, ratD34_def, ratD28_def]; ring
  have hM2 : M2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hF.h3 hF.h4) hF.h25) hF.h26
  rw [term_lift (Den := Den) hM2 hD2]
  let M3 :=
    ratF2 x * ratF4 x * ratF26 x * ratF27 x
  have hD3 : ratD45 x * M3 = Den := by
    simp only [M3, Den, ratD45_def, ratD28_def]; ring
  have hM3 : M3 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hF.h2 hF.h4) hF.h26) hF.h27
  rw [term_lift (Den := Den) hM3 hD3]
  let M4 :=
    ratF2 x * ratF4 x * ratF25 x * ratF27 x
  have hD4 : ratD46 x * M4 = Den := by
    simp only [M4, Den, ratD46_def, ratD28_def]; ring
  have hM4 : M4 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hF.h2 hF.h4) hF.h25) hF.h27
  rw [term_lift (Den := Den) hM4 hD4]
  let M5 :=
    ratF2 x * ratF3 x * ratF25 x * ratF27 x
  have hD5 : ratD50 x * M5 = Den := by
    simp only [M5, Den, ratD50_def, ratD28_def]; ring
  have hM5 : M5 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hF.h2 hF.h3) hF.h25) hF.h27
  rw [term_lift (Den := Den) hM5 hD5]
  let M6 :=
    ratF2 x * ratF3 x * ratF25 x * ratF26 x
  have hD6 : ratD51 x * M6 = Den := by
    simp only [M6, Den, ratD51_def, ratD28_def]; ring
  have hM6 : M6 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hF.h2 hF.h3) hF.h25) hF.h26
  rw [term_lift (Den := Den) hM6 hD6]
  simp only [← add_div]
  exact cancel_prod_div (mul_ne_zero (mul_ne_zero hF.h5 hF.h25) hF.h26) (elimPoly8 x)

private lemma elimPoly9 {R : Type*} [CommRing R] (x : Fin 6 → R) :
    (-x 0 ^ 2 * x 1 * x 2 ^ 2 * x 3 * x 4 * x 5 ^ 2
      - x 0 ^ 2 * x 1 * x 2 * x 3 ^ 2 * x 4 * x 5 ^ 2 - x 0 ^ 2 * x 2 * x 3 * x 4 * x 5
      - x 0 ^ 2 * x 2 * x 3 * x 5 ^ 2) * (ratF21 x) +
    (x 0 ^ 2 * x 1 * x 2 ^ 3 * x 4 ^ 2 * x 5 + x 0 ^ 2 * x 1 * x 2 ^ 2 * x 3 * x 4 ^ 2 * x 5
      + x 0 ^ 2 * x 2 ^ 2 * x 4 ^ 2 + x 0 ^ 2 * x 2 ^ 2 * x 4 * x 5) * (ratF18 x) =
    (ratF28 x) * ratQ9 x := by
  simp only [ratF18_def, ratF21_def, ratF28_def, ratQ9_def]
  ring

/-- Factor-elimination step 9 in the Section 4 rational identity. -/
theorem elimStep9 {K : Type*} [Field K] (x : Fin 6 → K)
    (hF : RatFactorsNZ x) :
    (-x 0 ^ 2 * x 1 * x 2 ^ 2 * x 3 * x 4 * x 5 ^ 2
      - x 0 ^ 2 * x 1 * x 2 * x 3 ^ 2 * x 4 * x 5 ^ 2 - x 0 ^ 2 * x 2 * x 3 * x 4 * x 5
      - x 0 ^ 2 * x 2 * x 3 * x 5 ^ 2) / ratD23 x +
    (x 0 ^ 2 * x 1 * x 2 ^ 3 * x 4 ^ 2 * x 5 + x 0 ^ 2 * x 1 * x 2 ^ 2 * x 3 * x 4 ^ 2 * x 5
      + x 0 ^ 2 * x 2 ^ 2 * x 4 ^ 2 + x 0 ^ 2 * x 2 ^ 2 * x 4 * x 5) / ratD25 x =
    ratQ9 x / ratD22 x := by
  let Den := (ratF28 x) * ratD22 x
  let M0 :=
    ratF21 x
  have hD0 : ratD23 x * M0 = Den := by
    simp only [M0, Den, ratD23_def, ratD22_def]; ring
  have hM0 : M0 ≠ 0 :=
    hF.h21
  rw [term_lift (Den := Den) hM0 hD0]
  let M1 :=
    ratF18 x
  have hD1 : ratD25 x * M1 = Den := by
    simp only [M1, Den, ratD25_def, ratD22_def]; ring
  have hM1 : M1 ≠ 0 :=
    hF.h18
  rw [term_lift (Den := Den) hM1 hD1]
  simp only [← add_div]
  exact cancel_prod_div (hF.h28) (elimPoly9 x)

private lemma elimPoly10 {R : Type*} [CommRing R] (x : Fin 6 → R) :
    (-x 0 ^ 2 * x 1 * x 2 * x 3 ^ 2 * x 4 * x 5 ^ 2
      - x 0 * x 1 ^ 2 * x 2 * x 3 ^ 2 * x 4 * x 5 ^ 2 - x 0 * x 1 * x 2 * x 3 * x 5 ^ 2
      - x 0 * x 1 * x 3 ^ 2 * x 5 ^ 2) * (ratF20 x) +
    (x 0 ^ 3 * x 2 ^ 2 * x 3 * x 4 * x 5 ^ 2 + x 0 ^ 2 * x 1 * x 2 ^ 2 * x 3 * x 4 * x 5 ^ 2
      + x 0 ^ 2 * x 2 ^ 2 * x 5 ^ 2 + x 0 ^ 2 * x 2 * x 3 * x 5 ^ 2) * (ratF13 x) =
    (ratF31 x) * ratQ10 x := by
  simp only [ratF13_def, ratF20_def, ratF31_def, ratQ10_def]
  ring

/-- Factor-elimination step 10 in the Section 4 rational identity. -/
theorem elimStep10 {K : Type*} [Field K] (x : Fin 6 → K)
    (hF : RatFactorsNZ x) :
    (-x 0 ^ 2 * x 1 * x 2 * x 3 ^ 2 * x 4 * x 5 ^ 2
      - x 0 * x 1 ^ 2 * x 2 * x 3 ^ 2 * x 4 * x 5 ^ 2 - x 0 * x 1 * x 2 * x 3 * x 5 ^ 2
      - x 0 * x 1 * x 3 ^ 2 * x 5 ^ 2) / ratD3 x +
    (x 0 ^ 3 * x 2 ^ 2 * x 3 * x 4 * x 5 ^ 2 + x 0 ^ 2 * x 1 * x 2 ^ 2 * x 3 * x 4 * x 5 ^ 2
      + x 0 ^ 2 * x 2 ^ 2 * x 5 ^ 2 + x 0 ^ 2 * x 2 * x 3 * x 5 ^ 2) / ratD5 x =
    ratQ10 x / ratD1 x := by
  let Den := (ratF31 x) * ratD1 x
  let M0 :=
    ratF20 x
  have hD0 : ratD3 x * M0 = Den := by
    simp only [M0, Den, ratD3_def, ratD1_def]; ring
  have hM0 : M0 ≠ 0 :=
    hF.h20
  rw [term_lift (Den := Den) hM0 hD0]
  let M1 :=
    ratF13 x
  have hD1 : ratD5 x * M1 = Den := by
    simp only [M1, Den, ratD5_def, ratD1_def]; ring
  have hM1 : M1 ≠ 0 :=
    hF.h13
  rw [term_lift (Den := Den) hM1 hD1]
  simp only [← add_div]
  exact cancel_prod_div (hF.h31) (elimPoly10 x)

private lemma elimPoly11 {R : Type*} [CommRing R] (x : Fin 6 → R) :
    (x 0 * x 1 * x 2 * x 3 * x 4 ^ 2 * x 5) *
      (ratF20 x * ratF21 x * ratF27 x * ratF30 x) +
    (-x 0 ^ 2 * x 2 ^ 2 * x 3 * x 4 * x 5) *
      (ratF20 x * ratF21 x * ratF25 x * ratF30 x) +
    (x 0 ^ 3 * x 2 * x 3 * x 4 * x 5 - x 0 ^ 2 * x 1 * x 2 * x 3 * x 4 * x 5) *
      (ratF20 x * ratF21 x * ratF25 x * ratF27 x) +
    (-x 0 ^ 2 * x 2 * x 3 * x 4 ^ 2 * x 5) *
      (ratF18 x * ratF21 x * ratF27 x * ratF30 x) +
    (x 0 ^ 2 * x 2 ^ 2 * x 3 * x 4 * x 5) *
      (ratF18 x * ratF21 x * ratF25 x * ratF30 x) +
    (x 0 ^ 2 * x 1 * x 2 ^ 2 * x 3 * x 4 ^ 3 * x 5 + x 0 ^ 2 * x 2 * x 3 * x 4 ^ 2 * x 5) *
      (ratF18 x * ratF20 x * ratF27 x * ratF30 x) =
    (ratF24 x * ratF27 x * ratF30 x) * ratQ11 x := by
  simp only [ratF18_def, ratF20_def, ratF21_def, ratF24_def, ratF25_def, ratF27_def, ratF30_def,
    ratQ11_def]
  ring

/-- Factor-elimination step 11 in the Section 4 rational identity. -/
theorem elimStep11 {K : Type*} [Field K] (x : Fin 6 → K)
    (hF : RatFactorsNZ x) :
    (x 0 * x 1 * x 2 * x 3 * x 4 ^ 2 * x 5) / ratD75 x +
    (-x 0 ^ 2 * x 2 ^ 2 * x 3 * x 4 * x 5) / ratD76 x +
    (x 0 ^ 3 * x 2 * x 3 * x 4 * x 5 - x 0 ^ 2 * x 1 * x 2 * x 3 * x 4 * x 5) / ratD77 x +
    (-x 0 ^ 2 * x 2 * x 3 * x 4 ^ 2 * x 5) / ratD85 x +
    (x 0 ^ 2 * x 2 ^ 2 * x 3 * x 4 * x 5) / ratD86 x +
    (x 0 ^ 2 * x 1 * x 2 ^ 2 * x 3 * x 4 ^ 3 * x 5 + x 0 ^ 2 * x 2 * x 3 * x 4 ^ 2 * x 5
      ) / ratD89 x =
    ratQ11 x / ratD69 x := by
  let Den := (ratF24 x * ratF27 x * ratF30 x) * ratD69 x
  let M0 :=
    ratF20 x * ratF21 x * ratF27 x * ratF30 x
  have hD0 : ratD75 x * M0 = Den := by
    simp only [M0, Den, ratD75_def, ratD69_def]; ring
  have hM0 : M0 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hF.h20 hF.h21) hF.h27) hF.h30
  rw [term_lift (Den := Den) hM0 hD0]
  let M1 :=
    ratF20 x * ratF21 x * ratF25 x * ratF30 x
  have hD1 : ratD76 x * M1 = Den := by
    simp only [M1, Den, ratD76_def, ratD69_def]; ring
  have hM1 : M1 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hF.h20 hF.h21) hF.h25) hF.h30
  rw [term_lift (Den := Den) hM1 hD1]
  let M2 :=
    ratF20 x * ratF21 x * ratF25 x * ratF27 x
  have hD2 : ratD77 x * M2 = Den := by
    simp only [M2, Den, ratD77_def, ratD69_def]; ring
  have hM2 : M2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hF.h20 hF.h21) hF.h25) hF.h27
  rw [term_lift (Den := Den) hM2 hD2]
  let M3 :=
    ratF18 x * ratF21 x * ratF27 x * ratF30 x
  have hD3 : ratD85 x * M3 = Den := by
    simp only [M3, Den, ratD85_def, ratD69_def]; ring
  have hM3 : M3 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hF.h18 hF.h21) hF.h27) hF.h30
  rw [term_lift (Den := Den) hM3 hD3]
  let M4 :=
    ratF18 x * ratF21 x * ratF25 x * ratF30 x
  have hD4 : ratD86 x * M4 = Den := by
    simp only [M4, Den, ratD86_def, ratD69_def]; ring
  have hM4 : M4 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hF.h18 hF.h21) hF.h25) hF.h30
  rw [term_lift (Den := Den) hM4 hD4]
  let M5 :=
    ratF18 x * ratF20 x * ratF27 x * ratF30 x
  have hD5 : ratD89 x * M5 = Den := by
    simp only [M5, Den, ratD89_def, ratD69_def]; ring
  have hM5 : M5 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hF.h18 hF.h20) hF.h27) hF.h30
  rw [term_lift (Den := Den) hM5 hD5]
  simp only [← add_div]
  exact cancel_prod_div (mul_ne_zero (mul_ne_zero hF.h24 hF.h27) hF.h30) (elimPoly11 x)

private lemma elimPoly12 {R : Type*} [CommRing R] (x : Fin 6 → R) :
    (x 0 ^ 2 * x 1 * x 2 * x 3 ^ 2 * x 5 ^ 3 + x 0 * x 1 * x 2 * x 3 * x 5 ^ 2) *
      (ratF18 x * ratF20 x * ratF25 x * ratF27 x * ratF30 x) +
    (x 0 * x 1 * x 2 * x 3 * x 4 ^ 2 * x 5 - x 0 * x 1 * x 2 * x 3 * x 4 * x 5 ^ 2) *
      (ratF18 x * ratF20 x * ratF27 x * ratF30 x) +
    (-x 0 ^ 3 * x 1 * x 2 * x 3 ^ 2 * x 5 ^ 3 - x 0 ^ 2 * x 1 * x 2 * x 3 * x 4 * x 5) *
      (ratF18 x * ratF20 x * ratF25 x * ratF27 x) +
    (-x 0 ^ 2 * x 1 * x 2 ^ 2 * x 3 ^ 2 * x 5 ^ 3) *
      (ratF13 x * ratF20 x * ratF25 x * ratF30 x) +
    (x 0 ^ 3 * x 1 * x 2 * x 3 ^ 2 * x 5 ^ 3) *
      (ratF13 x * ratF20 x * ratF25 x * ratF27 x) +
    (x 0 ^ 2 * x 1 * x 2 ^ 2 * x 3 * x 4 ^ 2 * x 5 ^ 2
      - x 0 ^ 2 * x 1 * x 2 ^ 2 * x 3 * x 4 * x 5 ^ 3) *
      (ratF13 x * ratF18 x * ratF27 x * ratF30 x) +
    (x 0 ^ 2 * x 1 * x 2 ^ 3 * x 3 * x 5 ^ 3) *
      (ratF13 x * ratF18 x * ratF25 x * ratF30 x) +
    (-x 0 ^ 3 * x 1 * x 2 ^ 2 * x 3 * x 4 * x 5 ^ 2) *
      (ratF13 x * ratF18 x * ratF25 x * ratF27 x) =
    (ratF22 x * ratF25 x * ratF27 x) * ratQ12 x := by
  simp only [ratF13_def, ratF18_def, ratF20_def, ratF22_def, ratF25_def, ratF27_def, ratF30_def,
    ratQ12_def]
  ring

/-- Factor-elimination step 12 in the Section 4 rational identity. -/
theorem elimStep12 {K : Type*} [Field K] (x : Fin 6 → K)
    (hF : RatFactorsNZ x) :
    (x 0 ^ 2 * x 1 * x 2 * x 3 ^ 2 * x 5 ^ 3 + x 0 * x 1 * x 2 * x 3 * x 5 ^ 2) / ratD65 x +
    (x 0 * x 1 * x 2 * x 3 * x 4 ^ 2 * x 5 - x 0 * x 1 * x 2 * x 3 * x 4 * x 5 ^ 2) / ratD66 x +
    (-x 0 ^ 3 * x 1 * x 2 * x 3 ^ 2 * x 5 ^ 3 - x 0 ^ 2 * x 1 * x 2 * x 3 * x 4 * x 5
      ) / ratD67 x +
    (-x 0 ^ 2 * x 1 * x 2 ^ 2 * x 3 ^ 2 * x 5 ^ 3) / ratD71 x +
    (x 0 ^ 3 * x 1 * x 2 * x 3 ^ 2 * x 5 ^ 3) / ratD72 x +
    (x 0 ^ 2 * x 1 * x 2 ^ 2 * x 3 * x 4 ^ 2 * x 5 ^ 2
      - x 0 ^ 2 * x 1 * x 2 ^ 2 * x 3 * x 4 * x 5 ^ 3) / ratD80 x +
    (x 0 ^ 2 * x 1 * x 2 ^ 3 * x 3 * x 5 ^ 3) / ratD81 x +
    (-x 0 ^ 3 * x 1 * x 2 ^ 2 * x 3 * x 4 * x 5 ^ 2) / ratD82 x =
    ratQ12 x / ratD63 x := by
  let Den := (ratF22 x * ratF25 x * ratF27 x) * ratD63 x
  let M0 :=
    ratF18 x * ratF20 x * ratF25 x * ratF27 x * ratF30 x
  have hD0 : ratD65 x * M0 = Den := by
    simp only [M0, Den, ratD65_def, ratD63_def]; ring
  have hM0 : M0 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hF.h18 hF.h20) hF.h25) hF.h27) hF.h30
  rw [term_lift (Den := Den) hM0 hD0]
  let M1 :=
    ratF18 x * ratF20 x * ratF27 x * ratF30 x
  have hD1 : ratD66 x * M1 = Den := by
    simp only [M1, Den, ratD66_def, ratD63_def]; ring
  have hM1 : M1 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hF.h18 hF.h20) hF.h27) hF.h30
  rw [term_lift (Den := Den) hM1 hD1]
  let M2 :=
    ratF18 x * ratF20 x * ratF25 x * ratF27 x
  have hD2 : ratD67 x * M2 = Den := by
    simp only [M2, Den, ratD67_def, ratD63_def]; ring
  have hM2 : M2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hF.h18 hF.h20) hF.h25) hF.h27
  rw [term_lift (Den := Den) hM2 hD2]
  let M3 :=
    ratF13 x * ratF20 x * ratF25 x * ratF30 x
  have hD3 : ratD71 x * M3 = Den := by
    simp only [M3, Den, ratD71_def, ratD63_def]; ring
  have hM3 : M3 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hF.h13 hF.h20) hF.h25) hF.h30
  rw [term_lift (Den := Den) hM3 hD3]
  let M4 :=
    ratF13 x * ratF20 x * ratF25 x * ratF27 x
  have hD4 : ratD72 x * M4 = Den := by
    simp only [M4, Den, ratD72_def, ratD63_def]; ring
  have hM4 : M4 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hF.h13 hF.h20) hF.h25) hF.h27
  rw [term_lift (Den := Den) hM4 hD4]
  let M5 :=
    ratF13 x * ratF18 x * ratF27 x * ratF30 x
  have hD5 : ratD80 x * M5 = Den := by
    simp only [M5, Den, ratD80_def, ratD63_def]; ring
  have hM5 : M5 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hF.h13 hF.h18) hF.h27) hF.h30
  rw [term_lift (Den := Den) hM5 hD5]
  let M6 :=
    ratF13 x * ratF18 x * ratF25 x * ratF30 x
  have hD6 : ratD81 x * M6 = Den := by
    simp only [M6, Den, ratD81_def, ratD63_def]; ring
  have hM6 : M6 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hF.h13 hF.h18) hF.h25) hF.h30
  rw [term_lift (Den := Den) hM6 hD6]
  let M7 :=
    ratF13 x * ratF18 x * ratF25 x * ratF27 x
  have hD7 : ratD82 x * M7 = Den := by
    simp only [M7, Den, ratD82_def, ratD63_def]; ring
  have hM7 : M7 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hF.h13 hF.h18) hF.h25) hF.h27
  rw [term_lift (Den := Den) hM7 hD7]
  simp only [← add_div]
  exact cancel_prod_div (mul_ne_zero (mul_ne_zero hF.h22 hF.h25) hF.h27) (elimPoly12 x)

private lemma elimPoly13 {R : Type*} [CommRing R] (x : Fin 6 → R) :
    (x 0 * x 3 ^ 3 * x 5 + x 3 ^ 2) *
      (ratF2 x * ratF3 x * ratF6 x * ratF9 x * ratF14 x * ratF21 x * ratF27 x) +
    (-x 0 * x 2 * x 3 ^ 2 * x 5 - x 2 * x 3) *
      (ratF2 x * ratF3 x * ratF6 x * ratF9 x * ratF14 x * ratF21 x * ratF26 x) +
    (x 0 ^ 2 * x 2 * x 3 ^ 3 * x 4 * x 5 + x 0 * x 2 * x 3 ^ 2 * x 4) *
      (ratF2 x * ratF3 x * ratF6 x * ratF9 x * ratF13 x * ratF14 x * ratF27 x) +
    (-x 0 ^ 2 * x 2 ^ 2 * x 3 ^ 2 * x 4 * x 5 - x 0 * x 2 ^ 2 * x 3 * x 4) *
      (ratF2 x * ratF3 x * ratF6 x * ratF9 x * ratF13 x * ratF14 x * ratF26 x) +
    (-1) *
      (ratF0 x * ratF8 x * ratF12 x * ratF13 x * ratF18 x * ratF21 x * ratF26 x * ratF27 x) +
    (ratQ8 x) *
      (ratF0 x * ratF6 x * ratF9 x * ratF12 x * ratF14 x * ratF21 x * ratF26 x) +
    (ratQ5 x) *
      (ratF0 x * ratF2 x * ratF3 x * ratF6 x * ratF8 x * ratF9 x * ratF13 x) =
    (ratF4 x * ratF0 x * ratF21 x) * ratQ13 x := by
  simp only [ratF0_def, ratF2_def, ratF3_def, ratF4_def, ratF6_def, ratF8_def, ratF9_def,
    ratF12_def, ratF13_def, ratF14_def, ratF18_def, ratF21_def, ratF26_def, ratF27_def,
    ratQ8_def, ratQ5_def, ratQ13_def, ratQ13_c0_def, ratQ13_c1_def, ratQ13_c2_def, ratQ13_c3_def]
  ring

/-- Factor-elimination step 13 in the Section 4 rational identity. -/
theorem elimStep13 {K : Type*} [Field K] (x : Fin 6 → K)
    (hF : RatFactorsNZ x) :
    (x 0 * x 3 ^ 3 * x 5 + x 3 ^ 2) / ratD10 x +
    (-x 0 * x 2 * x 3 ^ 2 * x 5 - x 2 * x 3) / ratD11 x +
    (x 0 ^ 2 * x 2 * x 3 ^ 3 * x 4 * x 5 + x 0 * x 2 * x 3 ^ 2 * x 4) / ratD12 x +
    (-x 0 ^ 2 * x 2 ^ 2 * x 3 ^ 2 * x 4 * x 5 - x 0 * x 2 ^ 2 * x 3 * x 4) / ratD13 x +
    (-1) / ratD27 x +
    (ratQ8 x) / ratD28 x +
    (ratQ5 x) / ratD52 x =
    ratQ13 x / ratD29 x := by
  let Den := (ratF4 x * ratF0 x * ratF21 x) * ratD29 x
  let M0 :=
    ratF2 x * ratF3 x * ratF6 x * ratF9 x * ratF14 x * ratF21 x * ratF27 x
  have hD0 : ratD10 x * M0 = Den := by
    simp only [M0, Den, ratD10_def, ratD29_def]; ring
  have hM0 : M0 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hF.h2) hF.h3)
      hF.h6) hF.h9) hF.h14) hF.h21) hF.h27
  rw [term_lift (Den := Den) hM0 hD0]
  let M1 :=
    ratF2 x * ratF3 x * ratF6 x * ratF9 x * ratF14 x * ratF21 x * ratF26 x
  have hD1 : ratD11 x * M1 = Den := by
    simp only [M1, Den, ratD11_def, ratD29_def]; ring
  have hM1 : M1 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hF.h2) hF.h3)
      hF.h6) hF.h9) hF.h14) hF.h21) hF.h26
  rw [term_lift (Den := Den) hM1 hD1]
  let M2 :=
    ratF2 x * ratF3 x * ratF6 x * ratF9 x * ratF13 x * ratF14 x * ratF27 x
  have hD2 : ratD12 x * M2 = Den := by
    simp only [M2, Den, ratD12_def, ratD29_def]; ring
  have hM2 : M2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hF.h2) hF.h3)
      hF.h6) hF.h9) hF.h13) hF.h14) hF.h27
  rw [term_lift (Den := Den) hM2 hD2]
  let M3 :=
    ratF2 x * ratF3 x * ratF6 x * ratF9 x * ratF13 x * ratF14 x * ratF26 x
  have hD3 : ratD13 x * M3 = Den := by
    simp only [M3, Den, ratD13_def, ratD29_def]; ring
  have hM3 : M3 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hF.h2) hF.h3)
      hF.h6) hF.h9) hF.h13) hF.h14) hF.h26
  rw [term_lift (Den := Den) hM3 hD3]
  let M4 :=
    ratF0 x * ratF8 x * ratF12 x * ratF13 x * ratF18 x * ratF21 x * ratF26 x * ratF27 x
  have hD4 : ratD27 x * M4 = Den := by
    simp only [M4, Den, ratD27_def, ratD29_def]; ring
  have hM4 : M4 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero hF.h0 hF.h8) hF.h12) hF.h13) hF.h18) hF.h21) hF.h26) hF.h27
  rw [term_lift (Den := Den) hM4 hD4]
  let M5 :=
    ratF0 x * ratF6 x * ratF9 x * ratF12 x * ratF14 x * ratF21 x * ratF26 x
  have hD5 : ratD28 x * M5 = Den := by
    simp only [M5, Den, ratD28_def, ratD29_def]; ring
  have hM5 : M5 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hF.h0) hF.h6)
      hF.h9) hF.h12) hF.h14) hF.h21) hF.h26
  rw [term_lift (Den := Den) hM5 hD5]
  let M6 :=
    ratF0 x * ratF2 x * ratF3 x * ratF6 x * ratF8 x * ratF9 x * ratF13 x
  have hD6 : ratD52 x * M6 = Den := by
    simp only [M6, Den, ratD52_def, ratD29_def]; ring
  have hM6 : M6 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hF.h0) hF.h2)
      hF.h3) hF.h6) hF.h8) hF.h9) hF.h13
  rw [term_lift (Den := Den) hM6 hD6]
  simp only [← add_div]
  exact cancel_prod_div (mul_ne_zero (mul_ne_zero hF.h4 hF.h0) hF.h21) (elimPoly13 x)

private lemma elimPoly14 {R : Type*} [CommRing R] (x : Fin 6 → R) :
    (x 0 * x 3 * x 4 * x 5 + x 5) *
      (ratF3 x * ratF20 x * ratF21 x * ratF25 x * ratF26 x) +
    (ratQ10 x) *
      (ratF3 x * ratF21 x * ratF25 x * ratF26 x) +
    (-x 0 * x 3 * x 4 ^ 2 * x 5 - x 4 * x 5) *
      (ratF3 x * ratF20 x * ratF21 x * ratF26 x) +
    (-x 0 ^ 2 * x 2 * x 3 * x 4 ^ 2 * x 5 ^ 2 - x 0 * x 2 * x 4 * x 5 ^ 2) *
      (ratF3 x * ratF13 x * ratF21 x * ratF26 x) +
    (x 0 * x 3 * x 4 ^ 2 * x 5 + x 4 ^ 2) *
      (ratF2 x * ratF20 x * ratF21 x * ratF26 x) +
    (-x 0 * x 3 ^ 2 * x 4 * x 5 - x 3 * x 4) *
      (ratF2 x * ratF20 x * ratF21 x * ratF25 x) +
    (x 0 ^ 2 * x 2 * x 3 * x 4 ^ 3 * x 5 + x 0 * x 2 * x 4 ^ 3) *
      (ratF2 x * ratF13 x * ratF20 x * ratF26 x) +
    (-x 0 ^ 2 * x 2 * x 3 ^ 2 * x 4 ^ 2 * x 5 - x 0 * x 2 * x 3 * x 4 ^ 2) *
      (ratF2 x * ratF13 x * ratF20 x * ratF25 x) =
    (ratF0 x * ratF25 x) * ratQ14 x := by
  simp only [ratF0_def, ratF2_def, ratF3_def, ratF13_def, ratF20_def, ratF21_def, ratF25_def,
    ratF26_def, ratQ10_def, ratQ14_def]
  ring

/-- Factor-elimination step 14 in the Section 4 rational identity. -/
theorem elimStep14 {K : Type*} [Field K] (x : Fin 6 → K)
    (hF : RatFactorsNZ x) :
    (x 0 * x 3 * x 4 * x 5 + x 5) / ratD0 x +
    (ratQ10 x) / ratD1 x +
    (-x 0 * x 3 * x 4 ^ 2 * x 5 - x 4 * x 5) / ratD2 x +
    (-x 0 ^ 2 * x 2 * x 3 * x 4 ^ 2 * x 5 ^ 2 - x 0 * x 2 * x 4 * x 5 ^ 2) / ratD4 x +
    (x 0 * x 3 * x 4 ^ 2 * x 5 + x 4 ^ 2) / ratD6 x +
    (-x 0 * x 3 ^ 2 * x 4 * x 5 - x 3 * x 4) / ratD7 x +
    (x 0 ^ 2 * x 2 * x 3 * x 4 ^ 3 * x 5 + x 0 * x 2 * x 4 ^ 3) / ratD8 x +
    (-x 0 ^ 2 * x 2 * x 3 ^ 2 * x 4 ^ 2 * x 5 - x 0 * x 2 * x 3 * x 4 ^ 2) / ratD9 x =
    ratQ14 x / ratD31 x := by
  let Den := (ratF0 x * ratF25 x) * ratD31 x
  let M0 :=
    ratF3 x * ratF20 x * ratF21 x * ratF25 x * ratF26 x
  have hD0 : ratD0 x * M0 = Den := by
    simp only [M0, Den, ratD0_def, ratD31_def]; ring
  have hM0 : M0 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hF.h3 hF.h20) hF.h21) hF.h25) hF.h26
  rw [term_lift (Den := Den) hM0 hD0]
  let M1 :=
    ratF3 x * ratF21 x * ratF25 x * ratF26 x
  have hD1 : ratD1 x * M1 = Den := by
    simp only [M1, Den, ratD1_def, ratD31_def]; ring
  have hM1 : M1 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hF.h3 hF.h21) hF.h25) hF.h26
  rw [term_lift (Den := Den) hM1 hD1]
  let M2 :=
    ratF3 x * ratF20 x * ratF21 x * ratF26 x
  have hD2 : ratD2 x * M2 = Den := by
    simp only [M2, Den, ratD2_def, ratD31_def]; ring
  have hM2 : M2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hF.h3 hF.h20) hF.h21) hF.h26
  rw [term_lift (Den := Den) hM2 hD2]
  let M3 :=
    ratF3 x * ratF13 x * ratF21 x * ratF26 x
  have hD3 : ratD4 x * M3 = Den := by
    simp only [M3, Den, ratD4_def, ratD31_def]; ring
  have hM3 : M3 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hF.h3 hF.h13) hF.h21) hF.h26
  rw [term_lift (Den := Den) hM3 hD3]
  let M4 :=
    ratF2 x * ratF20 x * ratF21 x * ratF26 x
  have hD4 : ratD6 x * M4 = Den := by
    simp only [M4, Den, ratD6_def, ratD31_def]; ring
  have hM4 : M4 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hF.h2 hF.h20) hF.h21) hF.h26
  rw [term_lift (Den := Den) hM4 hD4]
  let M5 :=
    ratF2 x * ratF20 x * ratF21 x * ratF25 x
  have hD5 : ratD7 x * M5 = Den := by
    simp only [M5, Den, ratD7_def, ratD31_def]; ring
  have hM5 : M5 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hF.h2 hF.h20) hF.h21) hF.h25
  rw [term_lift (Den := Den) hM5 hD5]
  let M6 :=
    ratF2 x * ratF13 x * ratF20 x * ratF26 x
  have hD6 : ratD8 x * M6 = Den := by
    simp only [M6, Den, ratD8_def, ratD31_def]; ring
  have hM6 : M6 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hF.h2 hF.h13) hF.h20) hF.h26
  rw [term_lift (Den := Den) hM6 hD6]
  let M7 :=
    ratF2 x * ratF13 x * ratF20 x * ratF25 x
  have hD7 : ratD9 x * M7 = Den := by
    simp only [M7, Den, ratD9_def, ratD31_def]; ring
  have hM7 : M7 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hF.h2 hF.h13) hF.h20) hF.h25
  rw [term_lift (Den := Den) hM7 hD7]
  simp only [← add_div]
  exact cancel_prod_div (mul_ne_zero hF.h0 hF.h25) (elimPoly14 x)

end Papers.arxiv_2212_02700
