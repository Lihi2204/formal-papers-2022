module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangdong Wen, "A symmetric chain
   decomposition of $L(5,n)$", arXiv:2212.02700, https://arxiv.org/abs/2212.02700. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2212_02700.RationalIdentityDefs2

/-!
# Irreducible Denominator Factors and Canonical Bucket Denominators

This module defines the 32 irreducible polynomial denominator factors `ratF0`..`ratF31`, proves
their non-vanishing at `X6` in `K6` (`ratFactorsNZ_X6`), and defines the canonical denominator
products `ratD0`..`ratD102` together with their `_def` unfolding lemmas.

## Main declarations

- `Papers.arxiv_2212_02700.ratF0` .. `Papers.arxiv_2212_02700.ratF31`.
- `Papers.arxiv_2212_02700.RatFactorsNZ` and `Papers.arxiv_2212_02700.ratFactorsNZ_X6`.
- `Papers.arxiv_2212_02700.ratD0` .. `Papers.arxiv_2212_02700.ratD102`.

## Source correspondence

Source file: `main.tex` (`arXiv:2212.02700`, Section 4).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_02700

/-- Irreducible denominator factor 0 of the Section 4 rational identity. -/
def ratF0 {R : Type*} [CommRing R] (x : Fin 6 → R) : R := 1 + x 0 * x 3 * x 5
/-- Unfolding lemma for `ratF0`. -/
theorem ratF0_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratF0 x = 1 + x 0 * x 3 * x 5 := by rfl

/-- Irreducible denominator factor 1 of the Section 4 rational identity. -/
def ratF1 {R : Type*} [CommRing R] (x : Fin 6 → R) : R := 1 + x 0 * x 2 * x 5
/-- Unfolding lemma for `ratF1`. -/
theorem ratF1_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratF1 x = 1 + x 0 * x 2 * x 5 := by rfl

/-- Irreducible denominator factor 2 of the Section 4 rational identity. -/
def ratF2 {R : Type*} [CommRing R] (x : Fin 6 → R) : R := 1 - x 5
/-- Unfolding lemma for `ratF2`. -/
theorem ratF2_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratF2 x = 1 - x 5 := by rfl

/-- Irreducible denominator factor 3 of the Section 4 rational identity. -/
def ratF3 {R : Type*} [CommRing R] (x : Fin 6 → R) : R := 1 - x 4
/-- Unfolding lemma for `ratF3`. -/
theorem ratF3_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratF3 x = 1 - x 4 := by rfl

/-- Irreducible denominator factor 4 of the Section 4 rational identity. -/
def ratF4 {R : Type*} [CommRing R] (x : Fin 6 → R) : R := 1 - x 3
/-- Unfolding lemma for `ratF4`. -/
theorem ratF4_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratF4 x = 1 - x 3 := by rfl

/-- Irreducible denominator factor 5 of the Section 4 rational identity. -/
def ratF5 {R : Type*} [CommRing R] (x : Fin 6 → R) : R := 1 - x 3 * x 5
/-- Unfolding lemma for `ratF5`. -/
theorem ratF5_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratF5 x = 1 - x 3 * x 5 := by rfl

/-- Irreducible denominator factor 6 of the Section 4 rational identity. -/
def ratF6 {R : Type*} [CommRing R] (x : Fin 6 → R) : R := 1 - x 2
/-- Unfolding lemma for `ratF6`. -/
theorem ratF6_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratF6 x = 1 - x 2 := by rfl

/-- Irreducible denominator factor 7 of the Section 4 rational identity. -/
def ratF7 {R : Type*} [CommRing R] (x : Fin 6 → R) : R := 1 - x 2 * x 5
/-- Unfolding lemma for `ratF7`. -/
theorem ratF7_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratF7 x = 1 - x 2 * x 5 := by rfl

/-- Irreducible denominator factor 8 of the Section 4 rational identity. -/
def ratF8 {R : Type*} [CommRing R] (x : Fin 6 → R) : R := 1 - x 2 * x 4
/-- Unfolding lemma for `ratF8`. -/
theorem ratF8_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratF8 x = 1 - x 2 * x 4 := by rfl

/-- Irreducible denominator factor 9 of the Section 4 rational identity. -/
def ratF9 {R : Type*} [CommRing R] (x : Fin 6 → R) : R := 1 - x 1
/-- Unfolding lemma for `ratF9`. -/
theorem ratF9_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratF9 x = 1 - x 1 := by rfl

/-- Irreducible denominator factor 10 of the Section 4 rational identity. -/
def ratF10 {R : Type*} [CommRing R] (x : Fin 6 → R) : R := 1 - x 1 * x 5
/-- Unfolding lemma for `ratF10`. -/
theorem ratF10_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratF10 x = 1 - x 1 * x 5 := by rfl

/-- Irreducible denominator factor 11 of the Section 4 rational identity. -/
def ratF11 {R : Type*} [CommRing R] (x : Fin 6 → R) : R := 1 - x 1 * x 4
/-- Unfolding lemma for `ratF11`. -/
theorem ratF11_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratF11 x = 1 - x 1 * x 4 := by rfl

/-- Irreducible denominator factor 12 of the Section 4 rational identity. -/
def ratF12 {R : Type*} [CommRing R] (x : Fin 6 → R) : R := 1 - x 1 * x 3
/-- Unfolding lemma for `ratF12`. -/
theorem ratF12_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratF12 x = 1 - x 1 * x 3 := by rfl

/-- Irreducible denominator factor 13 of the Section 4 rational identity. -/
def ratF13 {R : Type*} [CommRing R] (x : Fin 6 → R) : R := 1 - x 1 * x 3 * x 5
/-- Unfolding lemma for `ratF13`. -/
theorem ratF13_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratF13 x = 1 - x 1 * x 3 * x 5 := by rfl

/-- Irreducible denominator factor 14 of the Section 4 rational identity. -/
def ratF14 {R : Type*} [CommRing R] (x : Fin 6 → R) : R := 1 - x 0
/-- Unfolding lemma for `ratF14`. -/
theorem ratF14_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratF14 x = 1 - x 0 := by rfl

/-- Irreducible denominator factor 15 of the Section 4 rational identity. -/
def ratF15 {R : Type*} [CommRing R] (x : Fin 6 → R) : R := 1 - x 0 * x 5
/-- Unfolding lemma for `ratF15`. -/
theorem ratF15_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratF15 x = 1 - x 0 * x 5 := by rfl

/-- Irreducible denominator factor 16 of the Section 4 rational identity. -/
def ratF16 {R : Type*} [CommRing R] (x : Fin 6 → R) : R := 1 - x 0 * x 4
/-- Unfolding lemma for `ratF16`. -/
theorem ratF16_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratF16 x = 1 - x 0 * x 4 := by rfl

/-- Irreducible denominator factor 17 of the Section 4 rational identity. -/
def ratF17 {R : Type*} [CommRing R] (x : Fin 6 → R) : R := 1 - x 0 * x 3
/-- Unfolding lemma for `ratF17`. -/
theorem ratF17_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratF17 x = 1 - x 0 * x 3 := by rfl

/-- Irreducible denominator factor 18 of the Section 4 rational identity. -/
def ratF18 {R : Type*} [CommRing R] (x : Fin 6 → R) : R := 1 - x 0 * x 3 * x 5
/-- Unfolding lemma for `ratF18`. -/
theorem ratF18_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratF18 x = 1 - x 0 * x 3 * x 5 := by rfl

/-- Irreducible denominator factor 19 of the Section 4 rational identity. -/
def ratF19 {R : Type*} [CommRing R] (x : Fin 6 → R) : R := 1 - x 0 * x 2
/-- Unfolding lemma for `ratF19`. -/
theorem ratF19_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratF19 x = 1 - x 0 * x 2 := by rfl

/-- Irreducible denominator factor 20 of the Section 4 rational identity. -/
def ratF20 {R : Type*} [CommRing R] (x : Fin 6 → R) : R := 1 - x 0 * x 2 * x 5
/-- Unfolding lemma for `ratF20`. -/
theorem ratF20_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratF20 x = 1 - x 0 * x 2 * x 5 := by rfl

/-- Irreducible denominator factor 21 of the Section 4 rational identity. -/
def ratF21 {R : Type*} [CommRing R] (x : Fin 6 → R) : R := 1 - x 0 * x 2 * x 4
/-- Unfolding lemma for `ratF21`. -/
theorem ratF21_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratF21 x = 1 - x 0 * x 2 * x 4 := by rfl

/-- Irreducible denominator factor 22 of the Section 4 rational identity. -/
def ratF22 {R : Type*} [CommRing R] (x : Fin 6 → R) : R := 1 - x 0 * x 1 * x 2 * x 3 * x 5 ^ 2
/-- Unfolding lemma for `ratF22`. -/
theorem ratF22_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratF22 x = 1 - x 0 * x 1 * x 2 * x 3 * x 5 ^ 2 := by rfl

/-- Irreducible denominator factor 23 of the Section 4 rational identity. -/
def ratF23 {R : Type*} [CommRing R] (x : Fin 6 → R) : R := 1 - x 0 ^ 2 * x 2 * x 3 * x 5 ^ 2
/-- Unfolding lemma for `ratF23`. -/
theorem ratF23_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratF23 x = 1 - x 0 ^ 2 * x 2 * x 3 * x 5 ^ 2 := by rfl

/-- Irreducible denominator factor 24 of the Section 4 rational identity. -/
def ratF24 {R : Type*} [CommRing R] (x : Fin 6 → R) : R := 1 - x 0 ^ 2 * x 2 * x 3 * x 4 * x 5
/-- Unfolding lemma for `ratF24`. -/
theorem ratF24_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratF24 x = 1 - x 0 ^ 2 * x 2 * x 3 * x 4 * x 5 := by rfl

/-- Irreducible denominator factor 25 of the Section 4 rational identity. -/
def ratF25 {R : Type*} [CommRing R] (x : Fin 6 → R) : R := x 4 - x 5
/-- Unfolding lemma for `ratF25`. -/
theorem ratF25_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratF25 x = x 4 - x 5 := by rfl

/-- Irreducible denominator factor 26 of the Section 4 rational identity. -/
def ratF26 {R : Type*} [CommRing R] (x : Fin 6 → R) : R := x 3 - x 4
/-- Unfolding lemma for `ratF26`. -/
theorem ratF26_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratF26 x = x 3 - x 4 := by rfl

/-- Irreducible denominator factor 27 of the Section 4 rational identity. -/
def ratF27 {R : Type*} [CommRing R] (x : Fin 6 → R) : R := x 2 - x 3
/-- Unfolding lemma for `ratF27`. -/
theorem ratF27_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratF27 x = x 2 - x 3 := by rfl

/-- Irreducible denominator factor 28 of the Section 4 rational identity. -/
def ratF28 {R : Type*} [CommRing R] (x : Fin 6 → R) : R := x 2 * x 4 - x 3 * x 5
/-- Unfolding lemma for `ratF28`. -/
theorem ratF28_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratF28 x = x 2 * x 4 - x 3 * x 5 := by rfl

/-- Irreducible denominator factor 29 of the Section 4 rational identity. -/
def ratF29 {R : Type*} [CommRing R] (x : Fin 6 → R) : R := x 1 - x 2
/-- Unfolding lemma for `ratF29`. -/
theorem ratF29_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratF29 x = x 1 - x 2 := by rfl

/-- Irreducible denominator factor 30 of the Section 4 rational identity. -/
def ratF30 {R : Type*} [CommRing R] (x : Fin 6 → R) : R := x 0 - x 1
/-- Unfolding lemma for `ratF30`. -/
theorem ratF30_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratF30 x = x 0 - x 1 := by rfl

/-- Irreducible denominator factor 31 of the Section 4 rational identity. -/
def ratF31 {R : Type*} [CommRing R] (x : Fin 6 → R) : R := x 0 * x 2 - x 1 * x 3
/-- Unfolding lemma for `ratF31`. -/
theorem ratF31_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratF31 x = x 0 * x 2 - x 1 * x 3 := by rfl

/-- Non-vanishing of all 32 irreducible denominator factors at `x : Fin 6 → K`. -/
structure RatFactorsNZ {K : Type*} [Field K] (x : Fin 6 → K) : Prop where
  /-- Factor 0 is nonzero. -/
  h0 : ratF0 x ≠ 0
  /-- Factor 1 is nonzero. -/
  h1 : ratF1 x ≠ 0
  /-- Factor 2 is nonzero. -/
  h2 : ratF2 x ≠ 0
  /-- Factor 3 is nonzero. -/
  h3 : ratF3 x ≠ 0
  /-- Factor 4 is nonzero. -/
  h4 : ratF4 x ≠ 0
  /-- Factor 5 is nonzero. -/
  h5 : ratF5 x ≠ 0
  /-- Factor 6 is nonzero. -/
  h6 : ratF6 x ≠ 0
  /-- Factor 7 is nonzero. -/
  h7 : ratF7 x ≠ 0
  /-- Factor 8 is nonzero. -/
  h8 : ratF8 x ≠ 0
  /-- Factor 9 is nonzero. -/
  h9 : ratF9 x ≠ 0
  /-- Factor 10 is nonzero. -/
  h10 : ratF10 x ≠ 0
  /-- Factor 11 is nonzero. -/
  h11 : ratF11 x ≠ 0
  /-- Factor 12 is nonzero. -/
  h12 : ratF12 x ≠ 0
  /-- Factor 13 is nonzero. -/
  h13 : ratF13 x ≠ 0
  /-- Factor 14 is nonzero. -/
  h14 : ratF14 x ≠ 0
  /-- Factor 15 is nonzero. -/
  h15 : ratF15 x ≠ 0
  /-- Factor 16 is nonzero. -/
  h16 : ratF16 x ≠ 0
  /-- Factor 17 is nonzero. -/
  h17 : ratF17 x ≠ 0
  /-- Factor 18 is nonzero. -/
  h18 : ratF18 x ≠ 0
  /-- Factor 19 is nonzero. -/
  h19 : ratF19 x ≠ 0
  /-- Factor 20 is nonzero. -/
  h20 : ratF20 x ≠ 0
  /-- Factor 21 is nonzero. -/
  h21 : ratF21 x ≠ 0
  /-- Factor 22 is nonzero. -/
  h22 : ratF22 x ≠ 0
  /-- Factor 23 is nonzero. -/
  h23 : ratF23 x ≠ 0
  /-- Factor 24 is nonzero. -/
  h24 : ratF24 x ≠ 0
  /-- Factor 25 is nonzero. -/
  h25 : ratF25 x ≠ 0
  /-- Factor 26 is nonzero. -/
  h26 : ratF26 x ≠ 0
  /-- Factor 27 is nonzero. -/
  h27 : ratF27 x ≠ 0
  /-- Factor 28 is nonzero. -/
  h28 : ratF28 x ≠ 0
  /-- Factor 29 is nonzero. -/
  h29 : ratF29 x ≠ 0
  /-- Factor 30 is nonzero. -/
  h30 : ratF30 x ≠ 0
  /-- Factor 31 is nonzero. -/
  h31 : ratF31 x ≠ 0

/-- All 32 irreducible denominator factors are nonzero at `X6` in `K6`. -/
theorem ratFactorsNZ_X6 : RatFactorsNZ X6 where
  h0 := by
    simpa [ratF0, mon_vec6] using
      one_add_mon_X6_ne_zero (v := ![1, 0, 0, 1, 0, 1]) (by decide)
  h1 := by
    simpa [ratF1, mon_vec6] using
      one_add_mon_X6_ne_zero (v := ![1, 0, 1, 0, 0, 1]) (by decide)
  h2 := by
    simpa [ratF2, mon_vec6] using
      one_sub_mon_X6_ne_zero (v := ![0, 0, 0, 0, 0, 1]) (by decide)
  h3 := by
    simpa [ratF3, mon_vec6] using
      one_sub_mon_X6_ne_zero (v := ![0, 0, 0, 0, 1, 0]) (by decide)
  h4 := by
    simpa [ratF4, mon_vec6] using
      one_sub_mon_X6_ne_zero (v := ![0, 0, 0, 1, 0, 0]) (by decide)
  h5 := by
    simpa [ratF5, mon_vec6] using
      one_sub_mon_X6_ne_zero (v := ![0, 0, 0, 1, 0, 1]) (by decide)
  h6 := by
    simpa [ratF6, mon_vec6] using
      one_sub_mon_X6_ne_zero (v := ![0, 0, 1, 0, 0, 0]) (by decide)
  h7 := by
    simpa [ratF7, mon_vec6] using
      one_sub_mon_X6_ne_zero (v := ![0, 0, 1, 0, 0, 1]) (by decide)
  h8 := by
    simpa [ratF8, mon_vec6] using
      one_sub_mon_X6_ne_zero (v := ![0, 0, 1, 0, 1, 0]) (by decide)
  h9 := by
    simpa [ratF9, mon_vec6] using
      one_sub_mon_X6_ne_zero (v := ![0, 1, 0, 0, 0, 0]) (by decide)
  h10 := by
    simpa [ratF10, mon_vec6] using
      one_sub_mon_X6_ne_zero (v := ![0, 1, 0, 0, 0, 1]) (by decide)
  h11 := by
    simpa [ratF11, mon_vec6] using
      one_sub_mon_X6_ne_zero (v := ![0, 1, 0, 0, 1, 0]) (by decide)
  h12 := by
    simpa [ratF12, mon_vec6] using
      one_sub_mon_X6_ne_zero (v := ![0, 1, 0, 1, 0, 0]) (by decide)
  h13 := by
    simpa [ratF13, mon_vec6] using
      one_sub_mon_X6_ne_zero (v := ![0, 1, 0, 1, 0, 1]) (by decide)
  h14 := by
    simpa [ratF14, mon_vec6] using
      one_sub_mon_X6_ne_zero (v := ![1, 0, 0, 0, 0, 0]) (by decide)
  h15 := by
    simpa [ratF15, mon_vec6] using
      one_sub_mon_X6_ne_zero (v := ![1, 0, 0, 0, 0, 1]) (by decide)
  h16 := by
    simpa [ratF16, mon_vec6] using
      one_sub_mon_X6_ne_zero (v := ![1, 0, 0, 0, 1, 0]) (by decide)
  h17 := by
    simpa [ratF17, mon_vec6] using
      one_sub_mon_X6_ne_zero (v := ![1, 0, 0, 1, 0, 0]) (by decide)
  h18 := by
    simpa [ratF18, mon_vec6] using
      one_sub_mon_X6_ne_zero (v := ![1, 0, 0, 1, 0, 1]) (by decide)
  h19 := by
    simpa [ratF19, mon_vec6] using
      one_sub_mon_X6_ne_zero (v := ![1, 0, 1, 0, 0, 0]) (by decide)
  h20 := by
    simpa [ratF20, mon_vec6] using
      one_sub_mon_X6_ne_zero (v := ![1, 0, 1, 0, 0, 1]) (by decide)
  h21 := by
    simpa [ratF21, mon_vec6] using
      one_sub_mon_X6_ne_zero (v := ![1, 0, 1, 0, 1, 0]) (by decide)
  h22 := by
    simpa [ratF22, mon_vec6] using
      one_sub_mon_X6_ne_zero (v := ![1, 1, 1, 1, 0, 2]) (by decide)
  h23 := by
    simpa [ratF23, mon_vec6] using
      one_sub_mon_X6_ne_zero (v := ![2, 0, 1, 1, 0, 2]) (by decide)
  h24 := by
    simpa [ratF24, mon_vec6] using
      one_sub_mon_X6_ne_zero (v := ![2, 0, 1, 1, 1, 1]) (by decide)
  h25 := by
    simpa [ratF25, mon_vec6] using
      mon_X6_sub_ne_zero (u := ![0, 0, 0, 0, 1, 0]) (v := ![0, 0, 0, 0, 0, 1]) (by decide)
  h26 := by
    simpa [ratF26, mon_vec6] using
      mon_X6_sub_ne_zero (u := ![0, 0, 0, 1, 0, 0]) (v := ![0, 0, 0, 0, 1, 0]) (by decide)
  h27 := by
    simpa [ratF27, mon_vec6] using
      mon_X6_sub_ne_zero (u := ![0, 0, 1, 0, 0, 0]) (v := ![0, 0, 0, 1, 0, 0]) (by decide)
  h28 := by
    simpa [ratF28, mon_vec6] using
      mon_X6_sub_ne_zero (u := ![0, 0, 1, 0, 1, 0]) (v := ![0, 0, 0, 1, 0, 1]) (by decide)
  h29 := by
    simpa [ratF29, mon_vec6] using
      mon_X6_sub_ne_zero (u := ![0, 1, 0, 0, 0, 0]) (v := ![0, 0, 1, 0, 0, 0]) (by decide)
  h30 := by
    simpa [ratF30, mon_vec6] using
      mon_X6_sub_ne_zero (u := ![1, 0, 0, 0, 0, 0]) (v := ![0, 1, 0, 0, 0, 0]) (by decide)
  h31 := by
    simpa [ratF31, mon_vec6] using
      mon_X6_sub_ne_zero (u := ![1, 0, 1, 0, 0, 0]) (v := ![0, 1, 0, 1, 0, 0]) (by decide)

/-- Canonical bucket denominator product 0. -/
def ratD0 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF0 x * ratF2 x * ratF8 x * ratF11 x * ratF13 x * ratF18 x
/-- Unfolding lemma for `ratD0`. -/
theorem ratD0_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD0 x =
      ratF0 x * ratF2 x * ratF8 x * ratF11 x * ratF13 x * ratF18 x := by rfl
/-- Canonical bucket denominator product 1. -/
def ratD1 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF0 x * ratF2 x * ratF8 x * ratF11 x * ratF13 x * ratF18 x * ratF20 x
/-- Unfolding lemma for `ratD1`. -/
theorem ratD1_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD1 x =
      ratF0 x * ratF2 x * ratF8 x * ratF11 x * ratF13 x * ratF18 x * ratF20 x := by rfl
/-- Canonical bucket denominator product 2. -/
def ratD2 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF0 x * ratF2 x * ratF8 x * ratF11 x * ratF13 x * ratF18 x * ratF25 x
/-- Unfolding lemma for `ratD2`. -/
theorem ratD2_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD2 x =
      ratF0 x * ratF2 x * ratF8 x * ratF11 x * ratF13 x * ratF18 x * ratF25 x := by rfl
/-- Canonical bucket denominator product 3. -/
def ratD3 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF0 x * ratF2 x * ratF8 x * ratF11 x * ratF13 x * ratF18 x * ratF31 x
/-- Unfolding lemma for `ratD3`. -/
theorem ratD3_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD3 x =
      ratF0 x * ratF2 x * ratF8 x * ratF11 x * ratF13 x * ratF18 x * ratF31 x := by rfl
/-- Canonical bucket denominator product 4. -/
def ratD4 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF0 x * ratF2 x * ratF8 x * ratF11 x * ratF18 x * ratF20 x * ratF25 x
/-- Unfolding lemma for `ratD4`. -/
theorem ratD4_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD4 x =
      ratF0 x * ratF2 x * ratF8 x * ratF11 x * ratF18 x * ratF20 x * ratF25 x := by rfl
/-- Canonical bucket denominator product 5. -/
def ratD5 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF0 x * ratF2 x * ratF8 x * ratF11 x * ratF18 x * ratF20 x * ratF31 x
/-- Unfolding lemma for `ratD5`. -/
theorem ratD5_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD5 x =
      ratF0 x * ratF2 x * ratF8 x * ratF11 x * ratF18 x * ratF20 x * ratF31 x := by rfl
/-- Canonical bucket denominator product 6. -/
def ratD6 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF0 x * ratF3 x * ratF8 x * ratF11 x * ratF13 x * ratF18 x * ratF25 x
/-- Unfolding lemma for `ratD6`. -/
theorem ratD6_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD6 x =
      ratF0 x * ratF3 x * ratF8 x * ratF11 x * ratF13 x * ratF18 x * ratF25 x := by rfl
/-- Canonical bucket denominator product 7. -/
def ratD7 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF0 x * ratF3 x * ratF8 x * ratF11 x * ratF13 x * ratF18 x * ratF26 x
/-- Unfolding lemma for `ratD7`. -/
theorem ratD7_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD7 x =
      ratF0 x * ratF3 x * ratF8 x * ratF11 x * ratF13 x * ratF18 x * ratF26 x := by rfl
/-- Canonical bucket denominator product 8. -/
def ratD8 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF0 x * ratF3 x * ratF8 x * ratF11 x * ratF18 x * ratF21 x * ratF25 x
/-- Unfolding lemma for `ratD8`. -/
theorem ratD8_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD8 x =
      ratF0 x * ratF3 x * ratF8 x * ratF11 x * ratF18 x * ratF21 x * ratF25 x := by rfl
/-- Canonical bucket denominator product 9. -/
def ratD9 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF0 x * ratF3 x * ratF8 x * ratF11 x * ratF18 x * ratF21 x * ratF26 x
/-- Unfolding lemma for `ratD9`. -/
theorem ratD9_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD9 x =
      ratF0 x * ratF3 x * ratF8 x * ratF11 x * ratF18 x * ratF21 x * ratF26 x := by rfl
/-- Canonical bucket denominator product 10. -/
def ratD10 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF0 x * ratF4 x * ratF8 x * ratF12 x * ratF13 x * ratF18 x * ratF26 x
/-- Unfolding lemma for `ratD10`. -/
theorem ratD10_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD10 x =
      ratF0 x * ratF4 x * ratF8 x * ratF12 x * ratF13 x * ratF18 x * ratF26 x := by rfl
/-- Canonical bucket denominator product 11. -/
def ratD11 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF0 x * ratF4 x * ratF8 x * ratF12 x * ratF13 x * ratF18 x * ratF27 x
/-- Unfolding lemma for `ratD11`. -/
theorem ratD11_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD11 x =
      ratF0 x * ratF4 x * ratF8 x * ratF12 x * ratF13 x * ratF18 x * ratF27 x := by rfl
/-- Canonical bucket denominator product 12. -/
def ratD12 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF0 x * ratF4 x * ratF8 x * ratF12 x * ratF18 x * ratF21 x * ratF26 x
/-- Unfolding lemma for `ratD12`. -/
theorem ratD12_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD12 x =
      ratF0 x * ratF4 x * ratF8 x * ratF12 x * ratF18 x * ratF21 x * ratF26 x := by rfl
/-- Canonical bucket denominator product 13. -/
def ratD13 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF0 x * ratF4 x * ratF8 x * ratF12 x * ratF18 x * ratF21 x * ratF27 x
/-- Unfolding lemma for `ratD13`. -/
theorem ratD13_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD13 x =
      ratF0 x * ratF4 x * ratF8 x * ratF12 x * ratF18 x * ratF21 x * ratF27 x := by rfl
/-- Canonical bucket denominator product 14. -/
def ratD14 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF1 x * ratF6 x * ratF8 x * ratF12 x * ratF13 x * ratF20 x * ratF27 x
/-- Unfolding lemma for `ratD14`. -/
theorem ratD14_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD14 x =
      ratF1 x * ratF6 x * ratF8 x * ratF12 x * ratF13 x * ratF20 x * ratF27 x := by rfl
/-- Canonical bucket denominator product 15. -/
def ratD15 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF1 x * ratF6 x * ratF8 x * ratF12 x * ratF13 x * ratF20 x * ratF29 x
/-- Unfolding lemma for `ratD15`. -/
theorem ratD15_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD15 x =
      ratF1 x * ratF6 x * ratF8 x * ratF12 x * ratF13 x * ratF20 x * ratF29 x := by rfl
/-- Canonical bucket denominator product 16. -/
def ratD16 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF1 x * ratF6 x * ratF8 x * ratF12 x * ratF20 x * ratF21 x * ratF27 x
/-- Unfolding lemma for `ratD16`. -/
theorem ratD16_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD16 x =
      ratF1 x * ratF6 x * ratF8 x * ratF12 x * ratF20 x * ratF21 x * ratF27 x := by rfl
/-- Canonical bucket denominator product 17. -/
def ratD17 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF1 x * ratF6 x * ratF8 x * ratF12 x * ratF20 x * ratF21 x * ratF29 x
/-- Unfolding lemma for `ratD17`. -/
theorem ratD17_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD17 x =
      ratF1 x * ratF6 x * ratF8 x * ratF12 x * ratF20 x * ratF21 x * ratF29 x := by rfl
/-- Canonical bucket denominator product 18. -/
def ratD18 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF1 x * ratF9 x * ratF11 x * ratF12 x * ratF13 x * ratF20 x * ratF29 x
/-- Unfolding lemma for `ratD18`. -/
theorem ratD18_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD18 x =
      ratF1 x * ratF9 x * ratF11 x * ratF12 x * ratF13 x * ratF20 x * ratF29 x := by rfl
/-- Canonical bucket denominator product 19. -/
def ratD19 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF1 x * ratF9 x * ratF11 x * ratF12 x * ratF13 x * ratF20 x * ratF30 x
/-- Unfolding lemma for `ratD19`. -/
theorem ratD19_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD19 x =
      ratF1 x * ratF9 x * ratF11 x * ratF12 x * ratF13 x * ratF20 x * ratF30 x := by rfl
/-- Canonical bucket denominator product 20. -/
def ratD20 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF1 x * ratF9 x * ratF11 x * ratF12 x * ratF20 x * ratF21 x * ratF29 x
/-- Unfolding lemma for `ratD20`. -/
theorem ratD20_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD20 x =
      ratF1 x * ratF9 x * ratF11 x * ratF12 x * ratF20 x * ratF21 x * ratF29 x := by rfl
/-- Canonical bucket denominator product 21. -/
def ratD21 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF1 x * ratF9 x * ratF11 x * ratF12 x * ratF20 x * ratF21 x * ratF30 x
/-- Unfolding lemma for `ratD21`. -/
theorem ratD21_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD21 x =
      ratF1 x * ratF9 x * ratF11 x * ratF12 x * ratF20 x * ratF21 x * ratF30 x := by rfl
/-- Canonical bucket denominator product 22. -/
def ratD22 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF1 x * ratF11 x * ratF12 x * ratF14 x * ratF18 x * ratF20 x * ratF21 x
/-- Unfolding lemma for `ratD22`. -/
theorem ratD22_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD22 x =
      ratF1 x * ratF11 x * ratF12 x * ratF14 x * ratF18 x * ratF20 x * ratF21 x := by rfl
/-- Canonical bucket denominator product 23. -/
def ratD23 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF1 x * ratF11 x * ratF12 x * ratF14 x * ratF18 x * ratF20 x * ratF28 x
/-- Unfolding lemma for `ratD23`. -/
theorem ratD23_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD23 x =
      ratF1 x * ratF11 x * ratF12 x * ratF14 x * ratF18 x * ratF20 x * ratF28 x := by rfl
/-- Canonical bucket denominator product 24. -/
def ratD24 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF1 x * ratF11 x * ratF12 x * ratF14 x * ratF18 x * ratF20 x * ratF30 x
/-- Unfolding lemma for `ratD24`. -/
theorem ratD24_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD24 x =
      ratF1 x * ratF11 x * ratF12 x * ratF14 x * ratF18 x * ratF20 x * ratF30 x := by rfl
/-- Canonical bucket denominator product 25. -/
def ratD25 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF1 x * ratF11 x * ratF12 x * ratF14 x * ratF20 x * ratF21 x * ratF28 x
/-- Unfolding lemma for `ratD25`. -/
theorem ratD25_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD25 x =
      ratF1 x * ratF11 x * ratF12 x * ratF14 x * ratF20 x * ratF21 x * ratF28 x := by rfl
/-- Canonical bucket denominator product 26. -/
def ratD26 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF1 x * ratF11 x * ratF12 x * ratF14 x * ratF20 x * ratF21 x * ratF30 x
/-- Unfolding lemma for `ratD26`. -/
theorem ratD26_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD26 x =
      ratF1 x * ratF11 x * ratF12 x * ratF14 x * ratF20 x * ratF21 x * ratF30 x := by rfl
/-- Canonical bucket denominator product 27. -/
def ratD27 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF2 x * ratF3 x * ratF4 x * ratF6 x * ratF9 x * ratF14 x
/-- Unfolding lemma for `ratD27`. -/
theorem ratD27_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD27 x =
      ratF2 x * ratF3 x * ratF4 x * ratF6 x * ratF9 x * ratF14 x := by rfl
/-- Canonical bucket denominator product 28. -/
def ratD28 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF2 x * ratF3 x * ratF4 x * ratF8 x * ratF13 x * ratF18 x * ratF27 x
/-- Unfolding lemma for `ratD28`. -/
theorem ratD28_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD28 x =
      ratF2 x * ratF3 x * ratF4 x * ratF8 x * ratF13 x * ratF18 x * ratF27 x := by rfl
/-- Canonical bucket denominator product 29. -/
def ratD29 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF2 x * ratF3 x * ratF6 x * ratF8 x * ratF9 x * ratF12 x * ratF13 x * ratF14 x * ratF18 x *
    ratF26 x * ratF27 x
/-- Unfolding lemma for `ratD29`. -/
theorem ratD29_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD29 x =
      ratF2 x * ratF3 x * ratF6 x * ratF8 x * ratF9 x * ratF12 x * ratF13 x * ratF14 x *
        ratF18 x * ratF26 x * ratF27 x := by rfl
/-- Canonical bucket denominator product 30. -/
def ratD30 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF2 x * ratF3 x * ratF8 x * ratF11 x * ratF12 x * ratF14 x * ratF18 x * ratF20 x * ratF21 x *
    ratF26 x * ratF30 x
/-- Unfolding lemma for `ratD30`. -/
theorem ratD30_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD30 x =
      ratF2 x * ratF3 x * ratF8 x * ratF11 x * ratF12 x * ratF14 x * ratF18 x * ratF20 x *
        ratF21 x * ratF26 x * ratF30 x := by rfl
/-- Canonical bucket denominator product 31. -/
def ratD31 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF2 x * ratF3 x * ratF8 x * ratF11 x * ratF13 x * ratF18 x * ratF20 x * ratF21 x * ratF26 x
/-- Unfolding lemma for `ratD31`. -/
theorem ratD31_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD31 x =
      ratF2 x * ratF3 x * ratF8 x * ratF11 x * ratF13 x * ratF18 x * ratF20 x * ratF21 x *
        ratF26 x := by rfl
/-- Canonical bucket denominator product 32. -/
def ratD32 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF2 x * ratF5 x * ratF8 x * ratF13 x * ratF18 x
/-- Unfolding lemma for `ratD32`. -/
theorem ratD32_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD32 x =
      ratF2 x * ratF5 x * ratF8 x * ratF13 x * ratF18 x := by rfl
/-- Canonical bucket denominator product 33. -/
def ratD33 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF2 x * ratF5 x * ratF8 x * ratF13 x * ratF18 x * ratF25 x
/-- Unfolding lemma for `ratD33`. -/
theorem ratD33_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD33 x =
      ratF2 x * ratF5 x * ratF8 x * ratF13 x * ratF18 x * ratF25 x := by rfl
/-- Canonical bucket denominator product 34. -/
def ratD34 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF2 x * ratF5 x * ratF8 x * ratF13 x * ratF18 x * ratF27 x
/-- Unfolding lemma for `ratD34`. -/
theorem ratD34_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD34 x =
      ratF2 x * ratF5 x * ratF8 x * ratF13 x * ratF18 x * ratF27 x := by rfl
/-- Canonical bucket denominator product 35. -/
def ratD35 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF2 x * ratF6 x * ratF8 x * ratF9 x * ratF11 x * ratF13 x * ratF20 x * ratF27 x * ratF30 x
/-- Unfolding lemma for `ratD35`. -/
theorem ratD35_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD35 x =
      ratF2 x * ratF6 x * ratF8 x * ratF9 x * ratF11 x * ratF13 x * ratF20 x * ratF27 x *
        ratF30 x := by rfl
/-- Canonical bucket denominator product 36. -/
def ratD36 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF2 x * ratF6 x * ratF8 x * ratF13 x * ratF20 x * ratF27 x * ratF29 x
/-- Unfolding lemma for `ratD36`. -/
theorem ratD36_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD36 x =
      ratF2 x * ratF6 x * ratF8 x * ratF13 x * ratF20 x * ratF27 x * ratF29 x := by rfl
/-- Canonical bucket denominator product 37. -/
def ratD37 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF2 x * ratF7 x * ratF8 x * ratF13 x * ratF20 x * ratF27 x
/-- Unfolding lemma for `ratD37`. -/
theorem ratD37_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD37 x =
      ratF2 x * ratF7 x * ratF8 x * ratF13 x * ratF20 x * ratF27 x := by rfl
/-- Canonical bucket denominator product 38. -/
def ratD38 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF2 x * ratF7 x * ratF8 x * ratF13 x * ratF20 x * ratF29 x
/-- Unfolding lemma for `ratD38`. -/
theorem ratD38_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD38 x =
      ratF2 x * ratF7 x * ratF8 x * ratF13 x * ratF20 x * ratF29 x := by rfl
/-- Canonical bucket denominator product 39. -/
def ratD39 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF2 x * ratF9 x * ratF11 x * ratF13 x * ratF20 x * ratF29 x * ratF30 x
/-- Unfolding lemma for `ratD39`. -/
theorem ratD39_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD39 x =
      ratF2 x * ratF9 x * ratF11 x * ratF13 x * ratF20 x * ratF29 x * ratF30 x := by rfl
/-- Canonical bucket denominator product 40. -/
def ratD40 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF2 x * ratF10 x * ratF11 x * ratF13 x * ratF20 x * ratF29 x
/-- Unfolding lemma for `ratD40`. -/
theorem ratD40_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD40 x =
      ratF2 x * ratF10 x * ratF11 x * ratF13 x * ratF20 x * ratF29 x := by rfl
/-- Canonical bucket denominator product 41. -/
def ratD41 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF2 x * ratF10 x * ratF11 x * ratF13 x * ratF20 x * ratF30 x
/-- Unfolding lemma for `ratD41`. -/
theorem ratD41_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD41 x =
      ratF2 x * ratF10 x * ratF11 x * ratF13 x * ratF20 x * ratF30 x := by rfl
/-- Canonical bucket denominator product 42. -/
def ratD42 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF2 x * ratF11 x * ratF14 x * ratF18 x * ratF20 x * ratF25 x * ratF30 x
/-- Unfolding lemma for `ratD42`. -/
theorem ratD42_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD42 x =
      ratF2 x * ratF11 x * ratF14 x * ratF18 x * ratF20 x * ratF25 x * ratF30 x := by rfl
/-- Canonical bucket denominator product 43. -/
def ratD43 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF2 x * ratF11 x * ratF15 x * ratF18 x * ratF20 x * ratF25 x
/-- Unfolding lemma for `ratD43`. -/
theorem ratD43_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD43 x =
      ratF2 x * ratF11 x * ratF15 x * ratF18 x * ratF20 x * ratF25 x := by rfl
/-- Canonical bucket denominator product 44. -/
def ratD44 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF2 x * ratF11 x * ratF15 x * ratF18 x * ratF20 x * ratF30 x
/-- Unfolding lemma for `ratD44`. -/
theorem ratD44_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD44 x =
      ratF2 x * ratF11 x * ratF15 x * ratF18 x * ratF20 x * ratF30 x := by rfl
/-- Canonical bucket denominator product 45. -/
def ratD45 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF3 x * ratF5 x * ratF8 x * ratF13 x * ratF18 x * ratF25 x
/-- Unfolding lemma for `ratD45`. -/
theorem ratD45_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD45 x =
      ratF3 x * ratF5 x * ratF8 x * ratF13 x * ratF18 x * ratF25 x := by rfl
/-- Canonical bucket denominator product 46. -/
def ratD46 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF3 x * ratF5 x * ratF8 x * ratF13 x * ratF18 x * ratF26 x
/-- Unfolding lemma for `ratD46`. -/
theorem ratD46_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD46 x =
      ratF3 x * ratF5 x * ratF8 x * ratF13 x * ratF18 x * ratF26 x := by rfl
/-- Canonical bucket denominator product 47. -/
def ratD47 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF3 x * ratF11 x * ratF14 x * ratF18 x * ratF21 x * ratF25 x * ratF26 x
/-- Unfolding lemma for `ratD47`. -/
theorem ratD47_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD47 x =
      ratF3 x * ratF11 x * ratF14 x * ratF18 x * ratF21 x * ratF25 x * ratF26 x := by rfl
/-- Canonical bucket denominator product 48. -/
def ratD48 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF3 x * ratF11 x * ratF16 x * ratF18 x * ratF21 x * ratF25 x
/-- Unfolding lemma for `ratD48`. -/
theorem ratD48_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD48 x =
      ratF3 x * ratF11 x * ratF16 x * ratF18 x * ratF21 x * ratF25 x := by rfl
/-- Canonical bucket denominator product 49. -/
def ratD49 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF3 x * ratF11 x * ratF16 x * ratF18 x * ratF21 x * ratF26 x
/-- Unfolding lemma for `ratD49`. -/
theorem ratD49_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD49 x =
      ratF3 x * ratF11 x * ratF16 x * ratF18 x * ratF21 x * ratF26 x := by rfl
/-- Canonical bucket denominator product 50. -/
def ratD50 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF4 x * ratF5 x * ratF8 x * ratF13 x * ratF18 x * ratF26 x
/-- Unfolding lemma for `ratD50`. -/
theorem ratD50_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD50 x =
      ratF4 x * ratF5 x * ratF8 x * ratF13 x * ratF18 x * ratF26 x := by rfl
/-- Canonical bucket denominator product 51. -/
def ratD51 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF4 x * ratF5 x * ratF8 x * ratF13 x * ratF18 x * ratF27 x
/-- Unfolding lemma for `ratD51`. -/
theorem ratD51_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD51 x =
      ratF4 x * ratF5 x * ratF8 x * ratF13 x * ratF18 x * ratF27 x := by rfl
/-- Canonical bucket denominator product 52. -/
def ratD52 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF4 x * ratF12 x * ratF14 x * ratF18 x * ratF21 x * ratF26 x * ratF27 x
/-- Unfolding lemma for `ratD52`. -/
theorem ratD52_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD52 x =
      ratF4 x * ratF12 x * ratF14 x * ratF18 x * ratF21 x * ratF26 x * ratF27 x := by rfl
/-- Canonical bucket denominator product 53. -/
def ratD53 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF4 x * ratF12 x * ratF17 x * ratF18 x * ratF21 x * ratF26 x
/-- Unfolding lemma for `ratD53`. -/
theorem ratD53_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD53 x =
      ratF4 x * ratF12 x * ratF17 x * ratF18 x * ratF21 x * ratF26 x := by rfl
/-- Canonical bucket denominator product 54. -/
def ratD54 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF4 x * ratF12 x * ratF17 x * ratF18 x * ratF21 x * ratF27 x
/-- Unfolding lemma for `ratD54`. -/
theorem ratD54_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD54 x =
      ratF4 x * ratF12 x * ratF17 x * ratF18 x * ratF21 x * ratF27 x := by rfl
/-- Canonical bucket denominator product 55. -/
def ratD55 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF6 x * ratF7 x * ratF8 x * ratF13 x * ratF20 x * ratF27 x
/-- Unfolding lemma for `ratD55`. -/
theorem ratD55_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD55 x =
      ratF6 x * ratF7 x * ratF8 x * ratF13 x * ratF20 x * ratF27 x := by rfl
/-- Canonical bucket denominator product 56. -/
def ratD56 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF6 x * ratF7 x * ratF8 x * ratF13 x * ratF20 x * ratF29 x
/-- Unfolding lemma for `ratD56`. -/
theorem ratD56_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD56 x =
      ratF6 x * ratF7 x * ratF8 x * ratF13 x * ratF20 x * ratF29 x := by rfl
/-- Canonical bucket denominator product 57. -/
def ratD57 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF6 x * ratF8 x * ratF9 x * ratF11 x * ratF12 x * ratF13 x * ratF14 x * ratF18 x * ratF20 x *
    ratF21 x * ratF27 x
/-- Unfolding lemma for `ratD57`. -/
theorem ratD57_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD57 x =
      ratF6 x * ratF8 x * ratF9 x * ratF11 x * ratF12 x * ratF13 x * ratF14 x * ratF18 x *
        ratF20 x * ratF21 x * ratF27 x := by rfl
/-- Canonical bucket denominator product 58. -/
def ratD58 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF6 x * ratF8 x * ratF9 x * ratF11 x * ratF12 x * ratF13 x * ratF14 x * ratF18 x * ratF20 x *
    ratF21 x * ratF27 x * ratF30 x
/-- Unfolding lemma for `ratD58`. -/
theorem ratD58_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD58 x =
      ratF6 x * ratF8 x * ratF9 x * ratF11 x * ratF12 x * ratF13 x * ratF14 x * ratF18 x *
        ratF20 x * ratF21 x * ratF27 x * ratF30 x := by rfl
/-- Canonical bucket denominator product 59. -/
def ratD59 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF6 x * ratF9 x * ratF12 x * ratF14 x * ratF20 x * ratF21 x * ratF27 x
/-- Unfolding lemma for `ratD59`. -/
theorem ratD59_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD59 x =
      ratF6 x * ratF9 x * ratF12 x * ratF14 x * ratF20 x * ratF21 x * ratF27 x := by rfl
/-- Canonical bucket denominator product 60. -/
def ratD60 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF6 x * ratF12 x * ratF19 x * ratF20 x * ratF21 x * ratF27 x
/-- Unfolding lemma for `ratD60`. -/
theorem ratD60_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD60 x =
      ratF6 x * ratF12 x * ratF19 x * ratF20 x * ratF21 x * ratF27 x := by rfl
/-- Canonical bucket denominator product 61. -/
def ratD61 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF6 x * ratF12 x * ratF19 x * ratF20 x * ratF21 x * ratF29 x
/-- Unfolding lemma for `ratD61`. -/
theorem ratD61_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD61 x =
      ratF6 x * ratF12 x * ratF19 x * ratF20 x * ratF21 x * ratF29 x := by rfl
/-- Canonical bucket denominator product 62. -/
def ratD62 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF8 x * ratF11 x * ratF12 x * ratF13 x
/-- Unfolding lemma for `ratD62`. -/
theorem ratD62_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD62 x =
      ratF8 x * ratF11 x * ratF12 x * ratF13 x := by rfl
/-- Canonical bucket denominator product 63. -/
def ratD63 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF8 x * ratF11 x * ratF12 x * ratF13 x * ratF18 x * ratF20 x * ratF30 x
/-- Unfolding lemma for `ratD63`. -/
theorem ratD63_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD63 x =
      ratF8 x * ratF11 x * ratF12 x * ratF13 x * ratF18 x * ratF20 x * ratF30 x := by rfl
/-- Canonical bucket denominator product 64. -/
def ratD64 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF8 x * ratF11 x * ratF12 x * ratF13 x * ratF18 x * ratF27 x
/-- Unfolding lemma for `ratD64`. -/
theorem ratD64_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD64 x =
      ratF8 x * ratF11 x * ratF12 x * ratF13 x * ratF18 x * ratF27 x := by rfl
/-- Canonical bucket denominator product 65. -/
def ratD65 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF8 x * ratF11 x * ratF12 x * ratF13 x * ratF22 x
/-- Unfolding lemma for `ratD65`. -/
theorem ratD65_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD65 x =
      ratF8 x * ratF11 x * ratF12 x * ratF13 x * ratF22 x := by rfl
/-- Canonical bucket denominator product 66. -/
def ratD66 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF8 x * ratF11 x * ratF12 x * ratF13 x * ratF22 x * ratF25 x
/-- Unfolding lemma for `ratD66`. -/
theorem ratD66_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD66 x =
      ratF8 x * ratF11 x * ratF12 x * ratF13 x * ratF22 x * ratF25 x := by rfl
/-- Canonical bucket denominator product 67. -/
def ratD67 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF8 x * ratF11 x * ratF12 x * ratF13 x * ratF22 x * ratF30 x
/-- Unfolding lemma for `ratD67`. -/
theorem ratD67_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD67 x =
      ratF8 x * ratF11 x * ratF12 x * ratF13 x * ratF22 x * ratF30 x := by rfl
/-- Canonical bucket denominator product 68. -/
def ratD68 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF8 x * ratF11 x * ratF12 x * ratF13 x * ratF30 x
/-- Unfolding lemma for `ratD68`. -/
theorem ratD68_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD68 x =
      ratF8 x * ratF11 x * ratF12 x * ratF13 x * ratF30 x := by rfl
/-- Canonical bucket denominator product 69. -/
def ratD69 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF8 x * ratF11 x * ratF12 x * ratF18 x * ratF20 x * ratF21 x * ratF25 x
/-- Unfolding lemma for `ratD69`. -/
theorem ratD69_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD69 x =
      ratF8 x * ratF11 x * ratF12 x * ratF18 x * ratF20 x * ratF21 x * ratF25 x := by rfl
/-- Canonical bucket denominator product 70. -/
def ratD70 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF8 x * ratF11 x * ratF12 x * ratF18 x * ratF20 x * ratF25 x * ratF30 x
/-- Unfolding lemma for `ratD70`. -/
theorem ratD70_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD70 x =
      ratF8 x * ratF11 x * ratF12 x * ratF18 x * ratF20 x * ratF25 x * ratF30 x := by rfl
/-- Canonical bucket denominator product 71. -/
def ratD71 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF8 x * ratF11 x * ratF12 x * ratF18 x * ratF22 x * ratF27 x
/-- Unfolding lemma for `ratD71`. -/
theorem ratD71_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD71 x =
      ratF8 x * ratF11 x * ratF12 x * ratF18 x * ratF22 x * ratF27 x := by rfl
/-- Canonical bucket denominator product 72. -/
def ratD72 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF8 x * ratF11 x * ratF12 x * ratF18 x * ratF22 x * ratF30 x
/-- Unfolding lemma for `ratD72`. -/
theorem ratD72_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD72 x =
      ratF8 x * ratF11 x * ratF12 x * ratF18 x * ratF22 x * ratF30 x := by rfl
/-- Canonical bucket denominator product 73. -/
def ratD73 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF8 x * ratF11 x * ratF12 x * ratF18 x * ratF23 x * ratF25 x
/-- Unfolding lemma for `ratD73`. -/
theorem ratD73_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD73 x =
      ratF8 x * ratF11 x * ratF12 x * ratF18 x * ratF23 x * ratF25 x := by rfl
/-- Canonical bucket denominator product 74. -/
def ratD74 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF8 x * ratF11 x * ratF12 x * ratF18 x * ratF23 x * ratF30 x
/-- Unfolding lemma for `ratD74`. -/
theorem ratD74_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD74 x =
      ratF8 x * ratF11 x * ratF12 x * ratF18 x * ratF23 x * ratF30 x := by rfl
/-- Canonical bucket denominator product 75. -/
def ratD75 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF8 x * ratF11 x * ratF12 x * ratF18 x * ratF24 x * ratF25 x
/-- Unfolding lemma for `ratD75`. -/
theorem ratD75_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD75 x =
      ratF8 x * ratF11 x * ratF12 x * ratF18 x * ratF24 x * ratF25 x := by rfl
/-- Canonical bucket denominator product 76. -/
def ratD76 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF8 x * ratF11 x * ratF12 x * ratF18 x * ratF24 x * ratF27 x
/-- Unfolding lemma for `ratD76`. -/
theorem ratD76_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD76 x =
      ratF8 x * ratF11 x * ratF12 x * ratF18 x * ratF24 x * ratF27 x := by rfl
/-- Canonical bucket denominator product 77. -/
def ratD77 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF8 x * ratF11 x * ratF12 x * ratF18 x * ratF24 x * ratF30 x
/-- Unfolding lemma for `ratD77`. -/
theorem ratD77_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD77 x =
      ratF8 x * ratF11 x * ratF12 x * ratF18 x * ratF24 x * ratF30 x := by rfl
/-- Canonical bucket denominator product 78. -/
def ratD78 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF8 x * ratF11 x * ratF12 x * ratF18 x * ratF27 x
/-- Unfolding lemma for `ratD78`. -/
theorem ratD78_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD78 x =
      ratF8 x * ratF11 x * ratF12 x * ratF18 x * ratF27 x := by rfl
/-- Canonical bucket denominator product 79. -/
def ratD79 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF8 x * ratF11 x * ratF12 x * ratF18 x * ratF30 x
/-- Unfolding lemma for `ratD79`. -/
theorem ratD79_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD79 x =
      ratF8 x * ratF11 x * ratF12 x * ratF18 x * ratF30 x := by rfl
/-- Canonical bucket denominator product 80. -/
def ratD80 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF8 x * ratF11 x * ratF12 x * ratF20 x * ratF22 x * ratF25 x
/-- Unfolding lemma for `ratD80`. -/
theorem ratD80_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD80 x =
      ratF8 x * ratF11 x * ratF12 x * ratF20 x * ratF22 x * ratF25 x := by rfl
/-- Canonical bucket denominator product 81. -/
def ratD81 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF8 x * ratF11 x * ratF12 x * ratF20 x * ratF22 x * ratF27 x
/-- Unfolding lemma for `ratD81`. -/
theorem ratD81_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD81 x =
      ratF8 x * ratF11 x * ratF12 x * ratF20 x * ratF22 x * ratF27 x := by rfl
/-- Canonical bucket denominator product 82. -/
def ratD82 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF8 x * ratF11 x * ratF12 x * ratF20 x * ratF22 x * ratF30 x
/-- Unfolding lemma for `ratD82`. -/
theorem ratD82_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD82 x =
      ratF8 x * ratF11 x * ratF12 x * ratF20 x * ratF22 x * ratF30 x := by rfl
/-- Canonical bucket denominator product 83. -/
def ratD83 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF8 x * ratF11 x * ratF12 x * ratF20 x * ratF23 x * ratF25 x
/-- Unfolding lemma for `ratD83`. -/
theorem ratD83_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD83 x =
      ratF8 x * ratF11 x * ratF12 x * ratF20 x * ratF23 x * ratF25 x := by rfl
/-- Canonical bucket denominator product 84. -/
def ratD84 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF8 x * ratF11 x * ratF12 x * ratF20 x * ratF23 x * ratF30 x
/-- Unfolding lemma for `ratD84`. -/
theorem ratD84_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD84 x =
      ratF8 x * ratF11 x * ratF12 x * ratF20 x * ratF23 x * ratF30 x := by rfl
/-- Canonical bucket denominator product 85. -/
def ratD85 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF8 x * ratF11 x * ratF12 x * ratF20 x * ratF24 x * ratF25 x
/-- Unfolding lemma for `ratD85`. -/
theorem ratD85_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD85 x =
      ratF8 x * ratF11 x * ratF12 x * ratF20 x * ratF24 x * ratF25 x := by rfl
/-- Canonical bucket denominator product 86. -/
def ratD86 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF8 x * ratF11 x * ratF12 x * ratF20 x * ratF24 x * ratF27 x
/-- Unfolding lemma for `ratD86`. -/
theorem ratD86_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD86 x =
      ratF8 x * ratF11 x * ratF12 x * ratF20 x * ratF24 x * ratF27 x := by rfl
/-- Canonical bucket denominator product 87. -/
def ratD87 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF8 x * ratF11 x * ratF12 x * ratF20 x * ratF25 x
/-- Unfolding lemma for `ratD87`. -/
theorem ratD87_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD87 x =
      ratF8 x * ratF11 x * ratF12 x * ratF20 x * ratF25 x := by rfl
/-- Canonical bucket denominator product 88. -/
def ratD88 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF8 x * ratF11 x * ratF12 x * ratF20 x * ratF27 x
/-- Unfolding lemma for `ratD88`. -/
theorem ratD88_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD88 x =
      ratF8 x * ratF11 x * ratF12 x * ratF20 x * ratF27 x := by rfl
/-- Canonical bucket denominator product 89. -/
def ratD89 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF8 x * ratF11 x * ratF12 x * ratF21 x * ratF24 x * ratF25 x
/-- Unfolding lemma for `ratD89`. -/
theorem ratD89_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD89 x =
      ratF8 x * ratF11 x * ratF12 x * ratF21 x * ratF24 x * ratF25 x := by rfl
/-- Canonical bucket denominator product 90. -/
def ratD90 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF8 x * ratF11 x * ratF12 x * ratF21 x * ratF25 x
/-- Unfolding lemma for `ratD90`. -/
theorem ratD90_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD90 x =
      ratF8 x * ratF11 x * ratF12 x * ratF21 x * ratF25 x := by rfl
/-- Canonical bucket denominator product 91. -/
def ratD91 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF9 x * ratF10 x * ratF11 x * ratF13 x * ratF20 x * ratF29 x
/-- Unfolding lemma for `ratD91`. -/
theorem ratD91_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD91 x =
      ratF9 x * ratF10 x * ratF11 x * ratF13 x * ratF20 x * ratF29 x := by rfl
/-- Canonical bucket denominator product 92. -/
def ratD92 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF9 x * ratF10 x * ratF11 x * ratF13 x * ratF20 x * ratF30 x
/-- Unfolding lemma for `ratD92`. -/
theorem ratD92_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD92 x =
      ratF9 x * ratF10 x * ratF11 x * ratF13 x * ratF20 x * ratF30 x := by rfl
/-- Canonical bucket denominator product 93. -/
def ratD93 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF9 x * ratF12 x * ratF19 x * ratF20 x * ratF21 x * ratF29 x
/-- Unfolding lemma for `ratD93`. -/
theorem ratD93_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD93 x =
      ratF9 x * ratF12 x * ratF19 x * ratF20 x * ratF21 x * ratF29 x := by rfl
/-- Canonical bucket denominator product 94. -/
def ratD94 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF9 x * ratF12 x * ratF19 x * ratF20 x * ratF21 x * ratF30 x
/-- Unfolding lemma for `ratD94`. -/
theorem ratD94_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD94 x =
      ratF9 x * ratF12 x * ratF19 x * ratF20 x * ratF21 x * ratF30 x := by rfl
/-- Canonical bucket denominator product 95. -/
def ratD95 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF11 x * ratF14 x * ratF15 x * ratF18 x * ratF20 x * ratF25 x
/-- Unfolding lemma for `ratD95`. -/
theorem ratD95_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD95 x =
      ratF11 x * ratF14 x * ratF15 x * ratF18 x * ratF20 x * ratF25 x := by rfl
/-- Canonical bucket denominator product 96. -/
def ratD96 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF11 x * ratF14 x * ratF15 x * ratF18 x * ratF20 x * ratF30 x
/-- Unfolding lemma for `ratD96`. -/
theorem ratD96_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD96 x =
      ratF11 x * ratF14 x * ratF15 x * ratF18 x * ratF20 x * ratF30 x := by rfl
/-- Canonical bucket denominator product 97. -/
def ratD97 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF11 x * ratF14 x * ratF16 x * ratF18 x * ratF21 x * ratF25 x
/-- Unfolding lemma for `ratD97`. -/
theorem ratD97_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD97 x =
      ratF11 x * ratF14 x * ratF16 x * ratF18 x * ratF21 x * ratF25 x := by rfl
/-- Canonical bucket denominator product 98. -/
def ratD98 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF11 x * ratF14 x * ratF16 x * ratF18 x * ratF21 x * ratF26 x
/-- Unfolding lemma for `ratD98`. -/
theorem ratD98_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD98 x =
      ratF11 x * ratF14 x * ratF16 x * ratF18 x * ratF21 x * ratF26 x := by rfl
/-- Canonical bucket denominator product 99. -/
def ratD99 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF12 x * ratF14 x * ratF17 x * ratF18 x * ratF21 x * ratF26 x
/-- Unfolding lemma for `ratD99`. -/
theorem ratD99_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD99 x =
      ratF12 x * ratF14 x * ratF17 x * ratF18 x * ratF21 x * ratF26 x := by rfl
/-- Canonical bucket denominator product 100. -/
def ratD100 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF12 x * ratF14 x * ratF17 x * ratF18 x * ratF21 x * ratF27 x
/-- Unfolding lemma for `ratD100`. -/
theorem ratD100_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD100 x =
      ratF12 x * ratF14 x * ratF17 x * ratF18 x * ratF21 x * ratF27 x := by rfl
/-- Canonical bucket denominator product 101. -/
def ratD101 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF12 x * ratF14 x * ratF19 x * ratF20 x * ratF21 x * ratF27 x
/-- Unfolding lemma for `ratD101`. -/
theorem ratD101_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD101 x =
      ratF12 x * ratF14 x * ratF19 x * ratF20 x * ratF21 x * ratF27 x := by rfl
/-- Canonical bucket denominator product 102. -/
def ratD102 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratF12 x * ratF14 x * ratF19 x * ratF20 x * ratF21 x * ratF30 x
/-- Unfolding lemma for `ratD102`. -/
theorem ratD102_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratD102 x =
      ratF12 x * ratF14 x * ratF19 x * ratF20 x * ratF21 x * ratF30 x := by rfl

end Papers.arxiv_2212_02700
