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

/-!
# Intermediate Quotient Polynomials for the Section 4 Rational Identity

This module defines the named intermediate quotient polynomials `ratQ` produced by the 20-step
exact factor elimination for the Section 4 generating function identity of `arXiv:2212.02700`,
split into small additive chunks so each definition elaborates rapidly.

## Main declarations

- `Papers.arxiv_2212_02700.ratQ1` .. `Papers.arxiv_2212_02700.ratQ19` and their `_def` lemmas.

## Source correspondence

Source file: `main.tex` (`arXiv:2212.02700`, Section 4).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_02700

/-- Quotient polynomial produced by elimination step 1. -/
def ratQ1 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  x 1 * x 2 * x 3 * x 5 - x 2 ^ 3 * x 5
/-- Unfolding lemma for `ratQ1`. -/
theorem ratQ1_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratQ1 x =
      x 1 * x 2 * x 3 * x 5 - x 2 ^ 3 * x 5 := by rfl

/-- Quotient polynomial produced by elimination step 2. -/
def ratQ2 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  x 0 * x 1 * x 2 * x 5 - x 1 ^ 3 * x 5
/-- Unfolding lemma for `ratQ2`. -/
theorem ratQ2_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratQ2 x =
      x 0 * x 1 * x 2 * x 5 - x 1 ^ 3 * x 5 := by rfl

/-- Quotient polynomial produced by elimination step 3. -/
def ratQ3 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  -x 0 ^ 2 * x 5 ^ 2 + x 0 * x 1 * x 4 * x 5
/-- Unfolding lemma for `ratQ3`. -/
theorem ratQ3_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratQ3 x =
      -x 0 ^ 2 * x 5 ^ 2 + x 0 * x 1 * x 4 * x 5 := by rfl

/-- Quotient polynomial produced by elimination step 4. -/
def ratQ4 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  x 0 * x 3 * x 4 * x 5 - x 0 * x 4 ^ 3
/-- Unfolding lemma for `ratQ4`. -/
theorem ratQ4_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratQ4 x =
      x 0 * x 3 * x 4 * x 5 - x 0 * x 4 ^ 3 := by rfl

/-- Quotient polynomial produced by elimination step 5. -/
def ratQ5 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  x 0 * x 2 * x 3 * x 4 - x 0 * x 3 ^ 3
/-- Unfolding lemma for `ratQ5`. -/
theorem ratQ5_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratQ5 x =
      x 0 * x 2 * x 3 * x 4 - x 0 * x 3 ^ 3 := by rfl

/-- Quotient polynomial produced by elimination step 6. -/
def ratQ6 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  -x 0 ^ 2 * x 1 * x 2 * x 3 * x 4 * x 5 ^ 2 + x 0 * x 1 ^ 2 * x 2 * x 3 * x 4 ^ 2 * x 5
/-- Unfolding lemma for `ratQ6`. -/
theorem ratQ6_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratQ6 x =
      -x 0 ^ 2 * x 1 * x 2 * x 3 * x 4 * x 5 ^ 2 + x 0 * x 1 ^ 2 * x 2 * x 3 * x 4 ^ 2 * x 5
        := by rfl

/-- Quotient polynomial produced by elimination step 7. -/
def ratQ7 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  -x 0 * x 1 * x 2 * x 3 + x 0 * x 2 ^ 2
/-- Unfolding lemma for `ratQ7`. -/
theorem ratQ7_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratQ7 x =
      -x 0 * x 1 * x 2 * x 3 + x 0 * x 2 ^ 2 := by rfl

/-- Quotient polynomial produced by elimination step 8. -/
def ratQ8 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  x 2 * x 3 * x 4 * x 5 - x 3 ^ 2 * x 5
/-- Unfolding lemma for `ratQ8`. -/
theorem ratQ8_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratQ8 x =
      x 2 * x 3 * x 4 * x 5 - x 3 ^ 2 * x 5 := by rfl

/-- Quotient polynomial produced by elimination step 9. -/
def ratQ9 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  x 0 ^ 2 * x 1 * x 2 ^ 2 * x 4 * x 5 + x 0 ^ 2 * x 1 * x 2 * x 3 * x 4 * x 5
    + x 0 ^ 2 * x 2 * x 4 + x 0 ^ 2 * x 2 * x 5
/-- Unfolding lemma for `ratQ9`. -/
theorem ratQ9_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratQ9 x =
      x 0 ^ 2 * x 1 * x 2 ^ 2 * x 4 * x 5 + x 0 ^ 2 * x 1 * x 2 * x 3 * x 4 * x 5
        + x 0 ^ 2 * x 2 * x 4 + x 0 ^ 2 * x 2 * x 5 := by rfl

/-- Quotient polynomial produced by elimination step 10. -/
def ratQ10 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  x 0 ^ 2 * x 2 * x 3 * x 4 * x 5 ^ 2 + x 0 * x 1 * x 2 * x 3 * x 4 * x 5 ^ 2
    + x 0 * x 2 * x 5 ^ 2 + x 0 * x 3 * x 5 ^ 2
/-- Unfolding lemma for `ratQ10`. -/
theorem ratQ10_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratQ10 x =
      x 0 ^ 2 * x 2 * x 3 * x 4 * x 5 ^ 2 + x 0 * x 1 * x 2 * x 3 * x 4 * x 5 ^ 2
        + x 0 * x 2 * x 5 ^ 2 + x 0 * x 3 * x 5 ^ 2 := by rfl

/-- Quotient polynomial produced by elimination step 11. -/
def ratQ11 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  -x 0 ^ 2 * x 1 * x 2 ^ 2 * x 3 * x 4 ^ 2 * x 5 ^ 2 + x 0 ^ 2 * x 2 * x 3 * x 4 ^ 2 * x 5
    - x 0 ^ 2 * x 2 * x 3 * x 4 * x 5 ^ 2 + x 0 * x 1 * x 2 * x 3 * x 4 ^ 2 * x 5
/-- Unfolding lemma for `ratQ11`. -/
theorem ratQ11_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratQ11 x =
      -x 0 ^ 2 * x 1 * x 2 ^ 2 * x 3 * x 4 ^ 2 * x 5 ^ 2 + x 0 ^ 2 * x 2 * x 3 * x 4 ^ 2 * x 5
        - x 0 ^ 2 * x 2 * x 3 * x 4 * x 5 ^ 2 + x 0 * x 1 * x 2 * x 3 * x 4 ^ 2 * x 5 := by rfl

/-- Quotient polynomial produced by elimination step 12. -/
def ratQ12 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  x 0 ^ 2 * x 1 ^ 2 * x 2 * x 3 ^ 2 * x 4 * x 5 ^ 2 + x 0 ^ 2 * x 1 * x 2 * x 3 * x 5 ^ 2
    - x 0 * x 1 ^ 2 * x 2 * x 3 * x 4 * x 5 - x 0 * x 1 ^ 2 * x 2 * x 3 * x 5 ^ 2
/-- Unfolding lemma for `ratQ12`. -/
theorem ratQ12_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratQ12 x =
      x 0 ^ 2 * x 1 ^ 2 * x 2 * x 3 ^ 2 * x 4 * x 5 ^ 2 + x 0 ^ 2 * x 1 * x 2 * x 3 * x 5 ^ 2
        - x 0 * x 1 ^ 2 * x 2 * x 3 * x 4 * x 5 - x 0 * x 1 ^ 2 * x 2 * x 3 * x 5 ^ 2 := by rfl

/-- Additive chunk 0 of `ratQ13`. -/
def ratQ13_c0 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  x 0 * x 1 ^ 2 * x 2 ^ 2 * x 3 ^ 3 * x 4 * x 5 ^ 2
    - x 0 * x 1 ^ 2 * x 2 ^ 2 * x 3 ^ 2 * x 4 ^ 2 * x 5 ^ 2
    + x 0 * x 1 ^ 2 * x 2 ^ 2 * x 3 ^ 2 * x 4 * x 5 ^ 2
    - x 0 * x 1 ^ 2 * x 2 ^ 2 * x 3 ^ 2 * x 4 * x 5
    - x 0 * x 1 ^ 2 * x 2 * x 3 ^ 4 * x 4 * x 5 ^ 2
    + x 0 * x 1 ^ 2 * x 2 * x 3 ^ 3 * x 4 ^ 2 * x 5 ^ 2
    - 2 * x 0 * x 1 ^ 2 * x 2 * x 3 ^ 3 * x 4 * x 5 ^ 2
    + x 0 * x 1 ^ 2 * x 2 * x 3 ^ 3 * x 4 * x 5
    + x 0 * x 1 ^ 2 * x 2 * x 3 ^ 2 * x 4 ^ 2 * x 5 ^ 2
    - x 0 * x 1 ^ 2 * x 2 * x 3 ^ 2 * x 4 * x 5 ^ 2
    + x 0 * x 1 ^ 2 * x 2 * x 3 ^ 2 * x 4 * x 5 + x 0 * x 1 ^ 2 * x 3 ^ 4 * x 5 ^ 2
    - x 0 * x 1 ^ 2 * x 3 ^ 3 * x 4 * x 5 - x 0 * x 1 * x 2 ^ 2 * x 3 ^ 2 * x 4 * x 5 ^ 2
    + x 0 * x 1 * x 2 ^ 2 * x 3 * x 4 ^ 2 * x 5
    + 2 * x 0 * x 1 * x 2 * x 3 ^ 3 * x 4 * x 5 ^ 2
/-- Unfolding lemma for `ratQ13_c0`. -/
theorem ratQ13_c0_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratQ13_c0 x =
      x 0 * x 1 ^ 2 * x 2 ^ 2 * x 3 ^ 3 * x 4 * x 5 ^ 2
        - x 0 * x 1 ^ 2 * x 2 ^ 2 * x 3 ^ 2 * x 4 ^ 2 * x 5 ^ 2
        + x 0 * x 1 ^ 2 * x 2 ^ 2 * x 3 ^ 2 * x 4 * x 5 ^ 2
        - x 0 * x 1 ^ 2 * x 2 ^ 2 * x 3 ^ 2 * x 4 * x 5
        - x 0 * x 1 ^ 2 * x 2 * x 3 ^ 4 * x 4 * x 5 ^ 2
        + x 0 * x 1 ^ 2 * x 2 * x 3 ^ 3 * x 4 ^ 2 * x 5 ^ 2
        - 2 * x 0 * x 1 ^ 2 * x 2 * x 3 ^ 3 * x 4 * x 5 ^ 2
        + x 0 * x 1 ^ 2 * x 2 * x 3 ^ 3 * x 4 * x 5
        + x 0 * x 1 ^ 2 * x 2 * x 3 ^ 2 * x 4 ^ 2 * x 5 ^ 2
        - x 0 * x 1 ^ 2 * x 2 * x 3 ^ 2 * x 4 * x 5 ^ 2
        + x 0 * x 1 ^ 2 * x 2 * x 3 ^ 2 * x 4 * x 5 + x 0 * x 1 ^ 2 * x 3 ^ 4 * x 5 ^ 2
        - x 0 * x 1 ^ 2 * x 3 ^ 3 * x 4 * x 5 - x 0 * x 1 * x 2 ^ 2 * x 3 ^ 2 * x 4 * x 5 ^ 2
        + x 0 * x 1 * x 2 ^ 2 * x 3 * x 4 ^ 2 * x 5
        + 2 * x 0 * x 1 * x 2 * x 3 ^ 3 * x 4 * x 5 ^ 2 := by rfl
/-- Additive chunk 1 of `ratQ13`. -/
def ratQ13_c1 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  -x 0 * x 1 * x 2 * x 3 ^ 3 * x 5 ^ 2 - x 0 * x 1 * x 2 * x 3 ^ 2 * x 4 ^ 2 * x 5 ^ 2
    - x 0 * x 1 * x 2 * x 3 ^ 2 * x 4 ^ 2 * x 5
    + 2 * x 0 * x 1 * x 2 * x 3 ^ 2 * x 4 * x 5 ^ 2 - x 0 * x 1 * x 2 * x 3 * x 4 ^ 2 * x 5
    - x 0 * x 1 * x 3 ^ 3 * x 4 * x 5 ^ 2 + x 0 * x 1 * x 3 ^ 3 * x 4 * x 5
    - x 0 * x 1 * x 3 ^ 3 * x 5 + x 0 * x 1 * x 3 ^ 2 * x 4 * x 5
    - x 0 * x 2 * x 3 ^ 2 * x 4 * x 5 + x 0 * x 2 * x 3 ^ 2 * x 5
    + x 0 * x 2 * x 3 * x 4 ^ 2 * x 5 - x 0 * x 2 * x 3 * x 4 * x 5
    + x 1 ^ 2 * x 2 * x 3 ^ 3 * x 4 * x 5 - x 1 ^ 2 * x 2 * x 3 ^ 3 * x 5
    - x 1 ^ 2 * x 2 * x 3 ^ 2 * x 4 ^ 2 * x 5
/-- Unfolding lemma for `ratQ13_c1`. -/
theorem ratQ13_c1_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratQ13_c1 x =
      -x 0 * x 1 * x 2 * x 3 ^ 3 * x 5 ^ 2 - x 0 * x 1 * x 2 * x 3 ^ 2 * x 4 ^ 2 * x 5 ^ 2
        - x 0 * x 1 * x 2 * x 3 ^ 2 * x 4 ^ 2 * x 5
        + 2 * x 0 * x 1 * x 2 * x 3 ^ 2 * x 4 * x 5 ^ 2
        - x 0 * x 1 * x 2 * x 3 * x 4 ^ 2 * x 5 - x 0 * x 1 * x 3 ^ 3 * x 4 * x 5 ^ 2
        + x 0 * x 1 * x 3 ^ 3 * x 4 * x 5 - x 0 * x 1 * x 3 ^ 3 * x 5
        + x 0 * x 1 * x 3 ^ 2 * x 4 * x 5 - x 0 * x 2 * x 3 ^ 2 * x 4 * x 5
        + x 0 * x 2 * x 3 ^ 2 * x 5 + x 0 * x 2 * x 3 * x 4 ^ 2 * x 5
        - x 0 * x 2 * x 3 * x 4 * x 5 + x 1 ^ 2 * x 2 * x 3 ^ 3 * x 4 * x 5
        - x 1 ^ 2 * x 2 * x 3 ^ 3 * x 5 - x 1 ^ 2 * x 2 * x 3 ^ 2 * x 4 ^ 2 * x 5 := by rfl
/-- Additive chunk 2 of `ratQ13`. -/
def ratQ13_c2 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  x 1 ^ 2 * x 2 * x 3 ^ 2 * x 4 * x 5 - x 1 * x 2 ^ 2 * x 3 ^ 2 * x 4 * x 5
    + x 1 * x 2 ^ 2 * x 3 * x 4 ^ 2 * x 5 - x 1 * x 2 ^ 2 * x 3 * x 4 * x 5
    + x 1 * x 2 ^ 2 * x 3 * x 4 + x 1 * x 2 * x 3 ^ 3 * x 5 - 2 * x 1 * x 2 * x 3 ^ 2 * x 4
    + x 1 * x 2 * x 3 ^ 2 * x 5 + x 1 * x 2 * x 3 ^ 2 + x 1 * x 2 * x 3 * x 4 ^ 2
    - 2 * x 1 * x 2 * x 3 * x 4 - x 1 * x 3 ^ 3 * x 5 + x 1 * x 3 ^ 2 * x 4
    + x 2 ^ 2 * x 3 * x 4 * x 5 - x 2 ^ 2 * x 4 ^ 2 - x 2 * x 3 ^ 2 * x 4 * x 5
/-- Unfolding lemma for `ratQ13_c2`. -/
theorem ratQ13_c2_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratQ13_c2 x =
      x 1 ^ 2 * x 2 * x 3 ^ 2 * x 4 * x 5 - x 1 * x 2 ^ 2 * x 3 ^ 2 * x 4 * x 5
        + x 1 * x 2 ^ 2 * x 3 * x 4 ^ 2 * x 5 - x 1 * x 2 ^ 2 * x 3 * x 4 * x 5
        + x 1 * x 2 ^ 2 * x 3 * x 4 + x 1 * x 2 * x 3 ^ 3 * x 5
        - 2 * x 1 * x 2 * x 3 ^ 2 * x 4 + x 1 * x 2 * x 3 ^ 2 * x 5 + x 1 * x 2 * x 3 ^ 2
        + x 1 * x 2 * x 3 * x 4 ^ 2 - 2 * x 1 * x 2 * x 3 * x 4 - x 1 * x 3 ^ 3 * x 5
        + x 1 * x 3 ^ 2 * x 4 + x 2 ^ 2 * x 3 * x 4 * x 5 - x 2 ^ 2 * x 4 ^ 2
        - x 2 * x 3 ^ 2 * x 4 * x 5 := by rfl
/-- Additive chunk 3 of `ratQ13`. -/
def ratQ13_c3 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  x 2 * x 3 ^ 2 * x 4 - x 2 * x 3 ^ 2 - x 2 * x 3 * x 4 * x 5 + 2 * x 2 * x 3 * x 4
    - x 2 * x 3 + x 2 * x 4 + x 3 ^ 2 * x 4 * x 5 - x 3 ^ 2 * x 4 + x 3 ^ 2 - x 3 * x 4
/-- Unfolding lemma for `ratQ13_c3`. -/
theorem ratQ13_c3_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratQ13_c3 x =
      x 2 * x 3 ^ 2 * x 4 - x 2 * x 3 ^ 2 - x 2 * x 3 * x 4 * x 5 + 2 * x 2 * x 3 * x 4
        - x 2 * x 3 + x 2 * x 4 + x 3 ^ 2 * x 4 * x 5 - x 3 ^ 2 * x 4 + x 3 ^ 2 - x 3 * x 4
        := by rfl
/-- Quotient polynomial produced by elimination step 13. -/
def ratQ13 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratQ13_c0 x + ratQ13_c1 x + ratQ13_c2 x + ratQ13_c3 x
/-- Unfolding lemma for `ratQ13`. -/
theorem ratQ13_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratQ13 x =
      ratQ13_c0 x + ratQ13_c1 x + ratQ13_c2 x + ratQ13_c3 x := by rfl

/-- Quotient polynomial produced by elimination step 14. -/
def ratQ14 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  x 0 ^ 2 * x 1 * x 2 ^ 2 * x 3 ^ 2 * x 4 ^ 3 * x 5 ^ 2
    + x 0 ^ 2 * x 1 * x 2 ^ 2 * x 3 ^ 2 * x 4 ^ 2 * x 5 ^ 3
    - x 0 ^ 2 * x 1 * x 2 ^ 2 * x 3 ^ 2 * x 4 ^ 2 * x 5 ^ 2
    - x 0 ^ 2 * x 1 * x 2 ^ 2 * x 3 * x 4 ^ 4 * x 5 ^ 2
    - x 0 * x 1 * x 2 * x 3 ^ 2 * x 4 ^ 2 * x 5 ^ 2 + x 0 * x 1 * x 2 * x 3 * x 4 ^ 3 * x 5
    - x 0 * x 2 * x 3 * x 4 * x 5 ^ 2 + x 0 * x 2 * x 4 ^ 2 * x 5 + x 3 * x 5 + x 4 ^ 2 * x 5
    - x 4 ^ 2 - x 4 * x 5
/-- Unfolding lemma for `ratQ14`. -/
theorem ratQ14_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratQ14 x =
      x 0 ^ 2 * x 1 * x 2 ^ 2 * x 3 ^ 2 * x 4 ^ 3 * x 5 ^ 2
        + x 0 ^ 2 * x 1 * x 2 ^ 2 * x 3 ^ 2 * x 4 ^ 2 * x 5 ^ 3
        - x 0 ^ 2 * x 1 * x 2 ^ 2 * x 3 ^ 2 * x 4 ^ 2 * x 5 ^ 2
        - x 0 ^ 2 * x 1 * x 2 ^ 2 * x 3 * x 4 ^ 4 * x 5 ^ 2
        - x 0 * x 1 * x 2 * x 3 ^ 2 * x 4 ^ 2 * x 5 ^ 2
        + x 0 * x 1 * x 2 * x 3 * x 4 ^ 3 * x 5 - x 0 * x 2 * x 3 * x 4 * x 5 ^ 2
        + x 0 * x 2 * x 4 ^ 2 * x 5 + x 3 * x 5 + x 4 ^ 2 * x 5 - x 4 ^ 2 - x 4 * x 5 := by rfl

/-- Additive chunk 0 of `ratQ15`. -/
def ratQ15_c0 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  -x 0 ^ 3 * x 1 ^ 3 * x 2 ^ 2 * x 3 ^ 3 * x 4 ^ 2 * x 5 ^ 2
    + x 0 ^ 3 * x 1 ^ 2 * x 2 ^ 4 * x 3 ^ 2 * x 4 ^ 2 * x 5 ^ 2
    - x 0 ^ 3 * x 1 ^ 2 * x 2 ^ 3 * x 3 ^ 3 * x 4 ^ 2 * x 5 ^ 2
    + x 0 ^ 3 * x 1 ^ 2 * x 2 ^ 2 * x 3 ^ 3 * x 4 ^ 2 * x 5 ^ 2
    + x 0 ^ 3 * x 1 ^ 2 * x 2 ^ 2 * x 3 ^ 3 * x 4 * x 5 ^ 2
    - x 0 ^ 3 * x 1 * x 2 ^ 3 * x 3 ^ 2 * x 4 * x 5 ^ 2
    + x 0 ^ 2 * x 1 ^ 3 * x 2 ^ 4 * x 3 ^ 2 * x 4 ^ 2 * x 5 ^ 2
    - x 0 ^ 2 * x 1 ^ 3 * x 2 ^ 3 * x 3 ^ 3 * x 4 ^ 2 * x 5 ^ 2
    - x 0 ^ 2 * x 1 ^ 3 * x 2 ^ 3 * x 3 ^ 2 * x 4 ^ 2 * x 5 ^ 2
    - x 0 ^ 2 * x 1 ^ 3 * x 2 ^ 3 * x 3 ^ 2 * x 4 * x 5 ^ 2
    + 2 * x 0 ^ 2 * x 1 ^ 3 * x 2 ^ 2 * x 3 ^ 3 * x 4 ^ 2 * x 5 ^ 2
    + x 0 ^ 2 * x 1 ^ 3 * x 2 ^ 2 * x 3 ^ 3 * x 4 * x 5 ^ 2
    + x 0 ^ 2 * x 1 ^ 3 * x 2 ^ 2 * x 3 ^ 2 * x 4 ^ 2 * x 5
    + x 0 ^ 2 * x 1 ^ 3 * x 2 ^ 2 * x 3 ^ 2 * x 4 * x 5 ^ 2
    - x 0 ^ 2 * x 1 ^ 3 * x 2 * x 3 ^ 3 * x 4 * x 5 ^ 2
    - x 0 ^ 2 * x 1 ^ 2 * x 2 ^ 4 * x 3 ^ 2 * x 4 ^ 2 * x 5 ^ 2
/-- Unfolding lemma for `ratQ15_c0`. -/
theorem ratQ15_c0_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratQ15_c0 x =
      -x 0 ^ 3 * x 1 ^ 3 * x 2 ^ 2 * x 3 ^ 3 * x 4 ^ 2 * x 5 ^ 2
        + x 0 ^ 3 * x 1 ^ 2 * x 2 ^ 4 * x 3 ^ 2 * x 4 ^ 2 * x 5 ^ 2
        - x 0 ^ 3 * x 1 ^ 2 * x 2 ^ 3 * x 3 ^ 3 * x 4 ^ 2 * x 5 ^ 2
        + x 0 ^ 3 * x 1 ^ 2 * x 2 ^ 2 * x 3 ^ 3 * x 4 ^ 2 * x 5 ^ 2
        + x 0 ^ 3 * x 1 ^ 2 * x 2 ^ 2 * x 3 ^ 3 * x 4 * x 5 ^ 2
        - x 0 ^ 3 * x 1 * x 2 ^ 3 * x 3 ^ 2 * x 4 * x 5 ^ 2
        + x 0 ^ 2 * x 1 ^ 3 * x 2 ^ 4 * x 3 ^ 2 * x 4 ^ 2 * x 5 ^ 2
        - x 0 ^ 2 * x 1 ^ 3 * x 2 ^ 3 * x 3 ^ 3 * x 4 ^ 2 * x 5 ^ 2
        - x 0 ^ 2 * x 1 ^ 3 * x 2 ^ 3 * x 3 ^ 2 * x 4 ^ 2 * x 5 ^ 2
        - x 0 ^ 2 * x 1 ^ 3 * x 2 ^ 3 * x 3 ^ 2 * x 4 * x 5 ^ 2
        + 2 * x 0 ^ 2 * x 1 ^ 3 * x 2 ^ 2 * x 3 ^ 3 * x 4 ^ 2 * x 5 ^ 2
        + x 0 ^ 2 * x 1 ^ 3 * x 2 ^ 2 * x 3 ^ 3 * x 4 * x 5 ^ 2
        + x 0 ^ 2 * x 1 ^ 3 * x 2 ^ 2 * x 3 ^ 2 * x 4 ^ 2 * x 5
        + x 0 ^ 2 * x 1 ^ 3 * x 2 ^ 2 * x 3 ^ 2 * x 4 * x 5 ^ 2
        - x 0 ^ 2 * x 1 ^ 3 * x 2 * x 3 ^ 3 * x 4 * x 5 ^ 2
        - x 0 ^ 2 * x 1 ^ 2 * x 2 ^ 4 * x 3 ^ 2 * x 4 ^ 2 * x 5 ^ 2 := by rfl
/-- Additive chunk 1 of `ratQ15`. -/
def ratQ15_c1 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  -x 0 ^ 2 * x 1 ^ 2 * x 2 ^ 4 * x 3 * x 4 ^ 2 * x 5
    + x 0 ^ 2 * x 1 ^ 2 * x 2 ^ 3 * x 3 ^ 3 * x 4 ^ 2 * x 5 ^ 2
    + x 0 ^ 2 * x 1 ^ 2 * x 2 ^ 3 * x 3 ^ 2 * x 4 ^ 2 * x 5
    - x 0 ^ 2 * x 1 ^ 2 * x 2 ^ 2 * x 3 ^ 3 * x 4 ^ 2 * x 5 ^ 2
    - x 0 ^ 2 * x 1 ^ 2 * x 2 ^ 2 * x 3 ^ 3 * x 4 * x 5 ^ 2
    - x 0 ^ 2 * x 1 ^ 2 * x 2 ^ 2 * x 3 ^ 2 * x 4 ^ 2 * x 5
    - x 0 ^ 2 * x 1 ^ 2 * x 2 ^ 2 * x 3 ^ 2 * x 4 * x 5
    + x 0 ^ 2 * x 1 ^ 2 * x 2 * x 3 ^ 2 * x 4 * x 5
    + x 0 ^ 2 * x 1 * x 2 ^ 3 * x 3 ^ 2 * x 4 * x 5 ^ 2
    + x 0 ^ 2 * x 1 * x 2 ^ 2 * x 3 ^ 2 * x 4 * x 5
    - x 0 ^ 2 * x 1 * x 2 * x 3 ^ 2 * x 4 * x 5 - x 0 ^ 2 * x 1 * x 2 * x 3 ^ 2 * x 5
    + x 0 ^ 2 * x 2 ^ 2 * x 3 * x 5 - x 0 * x 1 ^ 3 * x 2 ^ 2 * x 3 ^ 2 * x 4 ^ 2 * x 5
    + x 0 * x 1 ^ 2 * x 2 ^ 3 * x 3 * x 4 ^ 2 * x 5
    + x 0 * x 1 ^ 2 * x 2 ^ 3 * x 3 * x 4 * x 5
/-- Unfolding lemma for `ratQ15_c1`. -/
theorem ratQ15_c1_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratQ15_c1 x =
      -x 0 ^ 2 * x 1 ^ 2 * x 2 ^ 4 * x 3 * x 4 ^ 2 * x 5
        + x 0 ^ 2 * x 1 ^ 2 * x 2 ^ 3 * x 3 ^ 3 * x 4 ^ 2 * x 5 ^ 2
        + x 0 ^ 2 * x 1 ^ 2 * x 2 ^ 3 * x 3 ^ 2 * x 4 ^ 2 * x 5
        - x 0 ^ 2 * x 1 ^ 2 * x 2 ^ 2 * x 3 ^ 3 * x 4 ^ 2 * x 5 ^ 2
        - x 0 ^ 2 * x 1 ^ 2 * x 2 ^ 2 * x 3 ^ 3 * x 4 * x 5 ^ 2
        - x 0 ^ 2 * x 1 ^ 2 * x 2 ^ 2 * x 3 ^ 2 * x 4 ^ 2 * x 5
        - x 0 ^ 2 * x 1 ^ 2 * x 2 ^ 2 * x 3 ^ 2 * x 4 * x 5
        + x 0 ^ 2 * x 1 ^ 2 * x 2 * x 3 ^ 2 * x 4 * x 5
        + x 0 ^ 2 * x 1 * x 2 ^ 3 * x 3 ^ 2 * x 4 * x 5 ^ 2
        + x 0 ^ 2 * x 1 * x 2 ^ 2 * x 3 ^ 2 * x 4 * x 5
        - x 0 ^ 2 * x 1 * x 2 * x 3 ^ 2 * x 4 * x 5 - x 0 ^ 2 * x 1 * x 2 * x 3 ^ 2 * x 5
        + x 0 ^ 2 * x 2 ^ 2 * x 3 * x 5 - x 0 * x 1 ^ 3 * x 2 ^ 2 * x 3 ^ 2 * x 4 ^ 2 * x 5
        + x 0 * x 1 ^ 2 * x 2 ^ 3 * x 3 * x 4 ^ 2 * x 5
        + x 0 * x 1 ^ 2 * x 2 ^ 3 * x 3 * x 4 * x 5 := by rfl
/-- Additive chunk 2 of `ratQ15`. -/
def ratQ15_c2 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  -x 0 * x 1 ^ 2 * x 2 ^ 2 * x 3 * x 4 * x 5 - x 0 * x 1 ^ 2 * x 2 * x 3 * x 4
    - x 0 * x 1 * x 2 ^ 3 * x 3 * x 4 * x 5 + x 0 * x 1 * x 2 ^ 2 * x 3 * x 4 * x 5
    + x 0 * x 1 * x 2 ^ 2 * x 3 * x 5 + x 0 * x 1 * x 2 ^ 2 * x 4 + x 0 * x 1 * x 2 ^ 2
    - x 0 * x 1 * x 2 * x 3 * x 5 - x 0 * x 1 * x 2 + x 0 * x 1 * x 3 ^ 2 * x 5
    + x 0 * x 1 * x 3 + x 0 * x 2 ^ 3 * x 4 - x 0 * x 2 ^ 2 * x 3 * x 4
    - x 0 * x 2 ^ 2 * x 3 * x 5 - x 0 * x 2 ^ 2 * x 4 - 2 * x 0 * x 2 ^ 2
/-- Unfolding lemma for `ratQ15_c2`. -/
theorem ratQ15_c2_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratQ15_c2 x =
      -x 0 * x 1 ^ 2 * x 2 ^ 2 * x 3 * x 4 * x 5 - x 0 * x 1 ^ 2 * x 2 * x 3 * x 4
        - x 0 * x 1 * x 2 ^ 3 * x 3 * x 4 * x 5 + x 0 * x 1 * x 2 ^ 2 * x 3 * x 4 * x 5
        + x 0 * x 1 * x 2 ^ 2 * x 3 * x 5 + x 0 * x 1 * x 2 ^ 2 * x 4 + x 0 * x 1 * x 2 ^ 2
        - x 0 * x 1 * x 2 * x 3 * x 5 - x 0 * x 1 * x 2 + x 0 * x 1 * x 3 ^ 2 * x 5
        + x 0 * x 1 * x 3 + x 0 * x 2 ^ 3 * x 4 - x 0 * x 2 ^ 2 * x 3 * x 4
        - x 0 * x 2 ^ 2 * x 3 * x 5 - x 0 * x 2 ^ 2 * x 4 - 2 * x 0 * x 2 ^ 2 := by rfl
/-- Additive chunk 3 of `ratQ15`. -/
def ratQ15_c3 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  x 0 * x 2 * x 3 * x 4 + x 0 * x 2 * x 3 + x 0 * x 2 - x 0 * x 3 + x 1 ^ 2 * x 2 * x 3 * x 4
    - x 1 * x 2 ^ 2 * x 4 - x 1 * x 2 ^ 2 + x 1 * x 2 - x 1 * x 3 + x 2 ^ 2
/-- Unfolding lemma for `ratQ15_c3`. -/
theorem ratQ15_c3_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratQ15_c3 x =
      x 0 * x 2 * x 3 * x 4 + x 0 * x 2 * x 3 + x 0 * x 2 - x 0 * x 3
        + x 1 ^ 2 * x 2 * x 3 * x 4 - x 1 * x 2 ^ 2 * x 4 - x 1 * x 2 ^ 2 + x 1 * x 2
        - x 1 * x 3 + x 2 ^ 2 := by rfl
/-- Quotient polynomial produced by elimination step 15. -/
def ratQ15 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratQ15_c0 x + ratQ15_c1 x + ratQ15_c2 x + ratQ15_c3 x
/-- Unfolding lemma for `ratQ15`. -/
theorem ratQ15_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratQ15 x =
      ratQ15_c0 x + ratQ15_c1 x + ratQ15_c2 x + ratQ15_c3 x := by rfl

/-- Quotient polynomial produced by elimination step 16. -/
def ratQ16 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  x 0 * x 1 ^ 2 * x 2 * x 3 * x 4 * x 5 - x 0 * x 1 * x 2 ^ 3 * x 4 * x 5
    + x 0 * x 1 * x 2 ^ 2 * x 3 * x 4 * x 5 - x 0 * x 1 * x 2 * x 3 * x 4 * x 5
    - x 0 * x 1 * x 2 * x 3 * x 5 + x 0 * x 2 ^ 2 * x 5 - x 1 ^ 3 * x 2 * x 3 * x 4 * x 5
    + x 1 ^ 2 * x 2 ^ 2 * x 4 * x 5 + x 1 ^ 2 * x 2 ^ 2 * x 5 - x 1 ^ 2 * x 2 * x 5
    + x 1 ^ 2 * x 3 * x 5 - x 1 * x 2 ^ 2 * x 5
/-- Unfolding lemma for `ratQ16`. -/
theorem ratQ16_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratQ16 x =
      x 0 * x 1 ^ 2 * x 2 * x 3 * x 4 * x 5 - x 0 * x 1 * x 2 ^ 3 * x 4 * x 5
        + x 0 * x 1 * x 2 ^ 2 * x 3 * x 4 * x 5 - x 0 * x 1 * x 2 * x 3 * x 4 * x 5
        - x 0 * x 1 * x 2 * x 3 * x 5 + x 0 * x 2 ^ 2 * x 5 - x 1 ^ 3 * x 2 * x 3 * x 4 * x 5
        + x 1 ^ 2 * x 2 ^ 2 * x 4 * x 5 + x 1 ^ 2 * x 2 ^ 2 * x 5 - x 1 ^ 2 * x 2 * x 5
        + x 1 ^ 2 * x 3 * x 5 - x 1 * x 2 ^ 2 * x 5 := by rfl

/-- Additive chunk 0 of `ratQ17`. -/
def ratQ17_c0 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  x 0 ^ 3 * x 1 ^ 2 * x 2 ^ 2 * x 3 ^ 2 * x 4 ^ 3 * x 5 ^ 2
    - x 0 ^ 3 * x 1 ^ 2 * x 2 ^ 2 * x 3 ^ 2 * x 4 ^ 3 * x 5
    - x 0 ^ 3 * x 1 ^ 2 * x 2 ^ 2 * x 3 ^ 2 * x 4 ^ 2 * x 5 ^ 2
    + x 0 ^ 3 * x 1 ^ 2 * x 2 ^ 2 * x 3 ^ 2 * x 4 ^ 2 * x 5
    - x 0 ^ 3 * x 1 ^ 2 * x 2 ^ 2 * x 3 * x 4 ^ 4 * x 5 ^ 2
    + x 0 ^ 3 * x 1 ^ 2 * x 2 ^ 2 * x 3 * x 4 ^ 4 * x 5
    + x 0 ^ 3 * x 1 ^ 2 * x 2 ^ 2 * x 3 * x 4 ^ 3 * x 5 ^ 2
    - x 0 ^ 3 * x 1 ^ 2 * x 2 ^ 2 * x 3 * x 4 ^ 3 * x 5
    - x 0 ^ 3 * x 1 * x 2 ^ 2 * x 3 ^ 2 * x 4 ^ 2 * x 5 ^ 2
    + x 0 ^ 3 * x 1 * x 2 ^ 2 * x 3 * x 4 ^ 3 * x 5
    - x 0 ^ 3 * x 1 * x 2 * x 3 ^ 2 * x 4 ^ 2 * x 5 ^ 2
    + x 0 ^ 3 * x 1 * x 2 * x 3 ^ 2 * x 4 ^ 2 * x 5
    + 2 * x 0 ^ 3 * x 1 * x 2 * x 3 ^ 2 * x 4 * x 5 ^ 2
    - x 0 ^ 3 * x 1 * x 2 * x 3 ^ 2 * x 4 * x 5
    + x 0 ^ 3 * x 1 * x 2 * x 3 * x 4 ^ 3 * x 5 ^ 2
    - x 0 ^ 3 * x 1 * x 2 * x 3 * x 4 ^ 3 * x 5
/-- Unfolding lemma for `ratQ17_c0`. -/
theorem ratQ17_c0_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratQ17_c0 x =
      x 0 ^ 3 * x 1 ^ 2 * x 2 ^ 2 * x 3 ^ 2 * x 4 ^ 3 * x 5 ^ 2
        - x 0 ^ 3 * x 1 ^ 2 * x 2 ^ 2 * x 3 ^ 2 * x 4 ^ 3 * x 5
        - x 0 ^ 3 * x 1 ^ 2 * x 2 ^ 2 * x 3 ^ 2 * x 4 ^ 2 * x 5 ^ 2
        + x 0 ^ 3 * x 1 ^ 2 * x 2 ^ 2 * x 3 ^ 2 * x 4 ^ 2 * x 5
        - x 0 ^ 3 * x 1 ^ 2 * x 2 ^ 2 * x 3 * x 4 ^ 4 * x 5 ^ 2
        + x 0 ^ 3 * x 1 ^ 2 * x 2 ^ 2 * x 3 * x 4 ^ 4 * x 5
        + x 0 ^ 3 * x 1 ^ 2 * x 2 ^ 2 * x 3 * x 4 ^ 3 * x 5 ^ 2
        - x 0 ^ 3 * x 1 ^ 2 * x 2 ^ 2 * x 3 * x 4 ^ 3 * x 5
        - x 0 ^ 3 * x 1 * x 2 ^ 2 * x 3 ^ 2 * x 4 ^ 2 * x 5 ^ 2
        + x 0 ^ 3 * x 1 * x 2 ^ 2 * x 3 * x 4 ^ 3 * x 5
        - x 0 ^ 3 * x 1 * x 2 * x 3 ^ 2 * x 4 ^ 2 * x 5 ^ 2
        + x 0 ^ 3 * x 1 * x 2 * x 3 ^ 2 * x 4 ^ 2 * x 5
        + 2 * x 0 ^ 3 * x 1 * x 2 * x 3 ^ 2 * x 4 * x 5 ^ 2
        - x 0 ^ 3 * x 1 * x 2 * x 3 ^ 2 * x 4 * x 5
        + x 0 ^ 3 * x 1 * x 2 * x 3 * x 4 ^ 3 * x 5 ^ 2
        - x 0 ^ 3 * x 1 * x 2 * x 3 * x 4 ^ 3 * x 5 := by rfl
/-- Additive chunk 1 of `ratQ17`. -/
def ratQ17_c1 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  -x 0 ^ 3 * x 1 * x 2 * x 3 * x 4 ^ 2 * x 5 ^ 2 + x 0 ^ 3 * x 2 ^ 2 * x 3 * x 4 ^ 2 * x 5 ^ 2
    - x 0 ^ 3 * x 2 ^ 2 * x 4 ^ 3 * x 5 - x 0 ^ 3 * x 2 * x 3 * x 4 ^ 2 * x 5
    + x 0 ^ 3 * x 2 * x 3 * x 4 ^ 2 - x 0 ^ 3 * x 2 * x 3 * x 4 * x 5 ^ 2
    + x 0 ^ 3 * x 2 * x 3 * x 4 * x 5 - x 0 ^ 3 * x 2 * x 3 * x 4
    + x 0 ^ 3 * x 2 * x 4 ^ 3 * x 5 - x 0 ^ 3 * x 2 * x 4 ^ 3 + x 0 ^ 3 * x 2 * x 4 ^ 2
    - x 0 ^ 2 * x 1 ^ 2 * x 2 ^ 2 * x 3 ^ 2 * x 4 ^ 3 * x 5 ^ 2
    + 2 * x 0 ^ 2 * x 1 ^ 2 * x 2 ^ 2 * x 3 ^ 2 * x 4 ^ 3 * x 5
    + 2 * x 0 ^ 2 * x 1 ^ 2 * x 2 ^ 2 * x 3 ^ 2 * x 4 ^ 2 * x 5 ^ 2
    - 2 * x 0 ^ 2 * x 1 ^ 2 * x 2 ^ 2 * x 3 ^ 2 * x 4 ^ 2 * x 5
    + x 0 ^ 2 * x 1 ^ 2 * x 2 ^ 2 * x 3 * x 4 ^ 4 * x 5 ^ 2
/-- Unfolding lemma for `ratQ17_c1`. -/
theorem ratQ17_c1_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratQ17_c1 x =
      -x 0 ^ 3 * x 1 * x 2 * x 3 * x 4 ^ 2 * x 5 ^ 2
        + x 0 ^ 3 * x 2 ^ 2 * x 3 * x 4 ^ 2 * x 5 ^ 2 - x 0 ^ 3 * x 2 ^ 2 * x 4 ^ 3 * x 5
        - x 0 ^ 3 * x 2 * x 3 * x 4 ^ 2 * x 5 + x 0 ^ 3 * x 2 * x 3 * x 4 ^ 2
        - x 0 ^ 3 * x 2 * x 3 * x 4 * x 5 ^ 2 + x 0 ^ 3 * x 2 * x 3 * x 4 * x 5
        - x 0 ^ 3 * x 2 * x 3 * x 4 + x 0 ^ 3 * x 2 * x 4 ^ 3 * x 5 - x 0 ^ 3 * x 2 * x 4 ^ 3
        + x 0 ^ 3 * x 2 * x 4 ^ 2 - x 0 ^ 2 * x 1 ^ 2 * x 2 ^ 2 * x 3 ^ 2 * x 4 ^ 3 * x 5 ^ 2
        + 2 * x 0 ^ 2 * x 1 ^ 2 * x 2 ^ 2 * x 3 ^ 2 * x 4 ^ 3 * x 5
        + 2 * x 0 ^ 2 * x 1 ^ 2 * x 2 ^ 2 * x 3 ^ 2 * x 4 ^ 2 * x 5 ^ 2
        - 2 * x 0 ^ 2 * x 1 ^ 2 * x 2 ^ 2 * x 3 ^ 2 * x 4 ^ 2 * x 5
        + x 0 ^ 2 * x 1 ^ 2 * x 2 ^ 2 * x 3 * x 4 ^ 4 * x 5 ^ 2 := by rfl
/-- Additive chunk 2 of `ratQ17`. -/
def ratQ17_c2 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  -2 * x 0 ^ 2 * x 1 ^ 2 * x 2 ^ 2 * x 3 * x 4 ^ 4 * x 5
    - x 0 ^ 2 * x 1 ^ 2 * x 2 ^ 2 * x 3 * x 4 ^ 3 * x 5 ^ 2
    + x 0 ^ 2 * x 1 ^ 2 * x 2 ^ 2 * x 3 * x 4 ^ 3 * x 5
    - x 0 ^ 2 * x 1 ^ 2 * x 2 * x 3 ^ 2 * x 4 ^ 2 * x 5
    - x 0 ^ 2 * x 1 ^ 2 * x 2 * x 3 ^ 2 * x 4 * x 5 ^ 2
    + x 0 ^ 2 * x 1 ^ 2 * x 2 * x 3 ^ 2 * x 4 * x 5
    + x 0 ^ 2 * x 1 ^ 2 * x 2 * x 3 * x 4 ^ 3 * x 5
    - x 0 ^ 2 * x 1 * x 2 ^ 2 * x 3 * x 4 ^ 3 * x 5
    - x 0 ^ 2 * x 1 * x 2 ^ 2 * x 3 * x 4 ^ 2 * x 5 ^ 2
    + x 0 ^ 2 * x 1 * x 2 ^ 2 * x 3 * x 4 ^ 2 * x 5 + x 0 ^ 2 * x 1 * x 2 ^ 2 * x 4 ^ 4 * x 5
    + x 0 ^ 2 * x 1 * x 2 * x 3 ^ 2 * x 4 ^ 2 * x 5 ^ 2
    - x 0 ^ 2 * x 1 * x 2 * x 3 ^ 2 * x 4 ^ 2 * x 5
    - x 0 ^ 2 * x 1 * x 2 * x 3 ^ 2 * x 4 * x 5 ^ 2
    + 2 * x 0 ^ 2 * x 1 * x 2 * x 3 ^ 2 * x 4 * x 5
    - x 0 ^ 2 * x 1 * x 2 * x 3 * x 4 ^ 3 * x 5 ^ 2
/-- Unfolding lemma for `ratQ17_c2`. -/
theorem ratQ17_c2_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratQ17_c2 x =
      -2 * x 0 ^ 2 * x 1 ^ 2 * x 2 ^ 2 * x 3 * x 4 ^ 4 * x 5
        - x 0 ^ 2 * x 1 ^ 2 * x 2 ^ 2 * x 3 * x 4 ^ 3 * x 5 ^ 2
        + x 0 ^ 2 * x 1 ^ 2 * x 2 ^ 2 * x 3 * x 4 ^ 3 * x 5
        - x 0 ^ 2 * x 1 ^ 2 * x 2 * x 3 ^ 2 * x 4 ^ 2 * x 5
        - x 0 ^ 2 * x 1 ^ 2 * x 2 * x 3 ^ 2 * x 4 * x 5 ^ 2
        + x 0 ^ 2 * x 1 ^ 2 * x 2 * x 3 ^ 2 * x 4 * x 5
        + x 0 ^ 2 * x 1 ^ 2 * x 2 * x 3 * x 4 ^ 3 * x 5
        - x 0 ^ 2 * x 1 * x 2 ^ 2 * x 3 * x 4 ^ 3 * x 5
        - x 0 ^ 2 * x 1 * x 2 ^ 2 * x 3 * x 4 ^ 2 * x 5 ^ 2
        + x 0 ^ 2 * x 1 * x 2 ^ 2 * x 3 * x 4 ^ 2 * x 5
        + x 0 ^ 2 * x 1 * x 2 ^ 2 * x 4 ^ 4 * x 5
        + x 0 ^ 2 * x 1 * x 2 * x 3 ^ 2 * x 4 ^ 2 * x 5 ^ 2
        - x 0 ^ 2 * x 1 * x 2 * x 3 ^ 2 * x 4 ^ 2 * x 5
        - x 0 ^ 2 * x 1 * x 2 * x 3 ^ 2 * x 4 * x 5 ^ 2
        + 2 * x 0 ^ 2 * x 1 * x 2 * x 3 ^ 2 * x 4 * x 5
        - x 0 ^ 2 * x 1 * x 2 * x 3 * x 4 ^ 3 * x 5 ^ 2 := by rfl
/-- Additive chunk 3 of `ratQ17`. -/
def ratQ17_c3 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  2 * x 0 ^ 2 * x 1 * x 2 * x 3 * x 4 ^ 3 * x 5 - x 0 ^ 2 * x 1 * x 2 * x 3 * x 4 ^ 3
    + x 0 ^ 2 * x 1 * x 2 * x 3 * x 4 ^ 2 * x 5 ^ 2 - x 0 ^ 2 * x 1 * x 2 * x 3 * x 4 ^ 2
    + x 0 ^ 2 * x 1 * x 2 * x 3 * x 4 * x 5 ^ 2 - 2 * x 0 ^ 2 * x 1 * x 2 * x 3 * x 4 * x 5
    + x 0 ^ 2 * x 1 * x 2 * x 3 * x 4 - 2 * x 0 ^ 2 * x 1 * x 2 * x 4 ^ 3 * x 5
    + x 0 ^ 2 * x 1 * x 2 * x 4 ^ 3 + x 0 ^ 2 * x 1 * x 2 * x 4 ^ 2 * x 5
    - x 0 ^ 2 * x 1 * x 2 * x 4 ^ 2 - x 0 ^ 2 * x 1 * x 3 ^ 2 * x 5
    - x 0 ^ 2 * x 1 * x 3 * x 4 ^ 2 * x 5 + x 0 ^ 2 * x 1 * x 3 * x 4 ^ 2
    + x 0 ^ 2 * x 1 * x 3 * x 4 * x 5 + x 0 ^ 2 * x 2 * x 3 * x 4 ^ 2 * x 5
/-- Unfolding lemma for `ratQ17_c3`. -/
theorem ratQ17_c3_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratQ17_c3 x =
      2 * x 0 ^ 2 * x 1 * x 2 * x 3 * x 4 ^ 3 * x 5 - x 0 ^ 2 * x 1 * x 2 * x 3 * x 4 ^ 3
        + x 0 ^ 2 * x 1 * x 2 * x 3 * x 4 ^ 2 * x 5 ^ 2 - x 0 ^ 2 * x 1 * x 2 * x 3 * x 4 ^ 2
        + x 0 ^ 2 * x 1 * x 2 * x 3 * x 4 * x 5 ^ 2
        - 2 * x 0 ^ 2 * x 1 * x 2 * x 3 * x 4 * x 5 + x 0 ^ 2 * x 1 * x 2 * x 3 * x 4
        - 2 * x 0 ^ 2 * x 1 * x 2 * x 4 ^ 3 * x 5 + x 0 ^ 2 * x 1 * x 2 * x 4 ^ 3
        + x 0 ^ 2 * x 1 * x 2 * x 4 ^ 2 * x 5 - x 0 ^ 2 * x 1 * x 2 * x 4 ^ 2
        - x 0 ^ 2 * x 1 * x 3 ^ 2 * x 5 - x 0 ^ 2 * x 1 * x 3 * x 4 ^ 2 * x 5
        + x 0 ^ 2 * x 1 * x 3 * x 4 ^ 2 + x 0 ^ 2 * x 1 * x 3 * x 4 * x 5
        + x 0 ^ 2 * x 2 * x 3 * x 4 ^ 2 * x 5 := by rfl
/-- Additive chunk 4 of `ratQ17`. -/
def ratQ17_c4 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  -x 0 ^ 2 * x 2 * x 3 * x 4 ^ 2 - 2 * x 0 ^ 2 * x 2 * x 3 * x 4 * x 5
    + x 0 ^ 2 * x 2 * x 3 * x 4 - 2 * x 0 ^ 2 * x 2 * x 4 ^ 3 * x 5
    + 2 * x 0 ^ 2 * x 2 * x 4 ^ 3 + 2 * x 0 ^ 2 * x 2 * x 4 ^ 2 * x 5
    - x 0 ^ 2 * x 2 * x 4 ^ 2 + x 0 ^ 2 * x 3 * x 5 + x 0 ^ 2 * x 4 ^ 2 * x 5
    - x 0 ^ 2 * x 4 ^ 2 - x 0 ^ 2 * x 4 * x 5 - x 0 * x 1 ^ 2 * x 2 * x 3 ^ 2 * x 4 ^ 2 * x 5
    + x 0 * x 1 ^ 2 * x 2 * x 3 * x 4 ^ 3 + x 0 * x 1 ^ 2 * x 3 ^ 2 * x 4 * x 5
    - x 0 * x 1 ^ 2 * x 3 * x 4 ^ 2 + x 0 * x 1 * x 2 * x 3 * x 4 ^ 2
/-- Unfolding lemma for `ratQ17_c4`. -/
theorem ratQ17_c4_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratQ17_c4 x =
      -x 0 ^ 2 * x 2 * x 3 * x 4 ^ 2 - 2 * x 0 ^ 2 * x 2 * x 3 * x 4 * x 5
        + x 0 ^ 2 * x 2 * x 3 * x 4 - 2 * x 0 ^ 2 * x 2 * x 4 ^ 3 * x 5
        + 2 * x 0 ^ 2 * x 2 * x 4 ^ 3 + 2 * x 0 ^ 2 * x 2 * x 4 ^ 2 * x 5
        - x 0 ^ 2 * x 2 * x 4 ^ 2 + x 0 ^ 2 * x 3 * x 5 + x 0 ^ 2 * x 4 ^ 2 * x 5
        - x 0 ^ 2 * x 4 ^ 2 - x 0 ^ 2 * x 4 * x 5
        - x 0 * x 1 ^ 2 * x 2 * x 3 ^ 2 * x 4 ^ 2 * x 5 + x 0 * x 1 ^ 2 * x 2 * x 3 * x 4 ^ 3
        + x 0 * x 1 ^ 2 * x 3 ^ 2 * x 4 * x 5 - x 0 * x 1 ^ 2 * x 3 * x 4 ^ 2
        + x 0 * x 1 * x 2 * x 3 * x 4 ^ 2 := by rfl
/-- Additive chunk 5 of `ratQ17`. -/
def ratQ17_c5 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  x 0 * x 1 * x 2 * x 3 * x 4 * x 5 - x 0 * x 1 * x 2 * x 3 * x 4
    + x 0 * x 1 * x 2 * x 4 ^ 3 * x 5 - 2 * x 0 * x 1 * x 2 * x 4 ^ 3
    - x 0 * x 1 * x 2 * x 4 ^ 2 * x 5 + x 0 * x 1 * x 2 * x 4 ^ 2
    - x 0 * x 1 * x 3 * x 4 * x 5 + x 0 * x 1 * x 4 ^ 2
/-- Unfolding lemma for `ratQ17_c5`. -/
theorem ratQ17_c5_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratQ17_c5 x =
      x 0 * x 1 * x 2 * x 3 * x 4 * x 5 - x 0 * x 1 * x 2 * x 3 * x 4
        + x 0 * x 1 * x 2 * x 4 ^ 3 * x 5 - 2 * x 0 * x 1 * x 2 * x 4 ^ 3
        - x 0 * x 1 * x 2 * x 4 ^ 2 * x 5 + x 0 * x 1 * x 2 * x 4 ^ 2
        - x 0 * x 1 * x 3 * x 4 * x 5 + x 0 * x 1 * x 4 ^ 2 := by rfl
/-- Quotient polynomial produced by elimination step 17. -/
def ratQ17 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratQ17_c0 x + ratQ17_c1 x + ratQ17_c2 x + ratQ17_c3 x + ratQ17_c4 x + ratQ17_c5 x
/-- Unfolding lemma for `ratQ17`. -/
theorem ratQ17_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratQ17 x =
      ratQ17_c0 x + ratQ17_c1 x + ratQ17_c2 x + ratQ17_c3 x + ratQ17_c4 x + ratQ17_c5 x := by rfl

/-- Additive chunk 0 of `ratQ18`. -/
def ratQ18_c0 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  -x 0 ^ 4 * x 1 ^ 3 * x 2 ^ 4 * x 3 ^ 2 * x 4 ^ 2 * x 5 ^ 2
    + x 0 ^ 4 * x 1 ^ 3 * x 2 ^ 3 * x 3 ^ 3 * x 4 ^ 2 * x 5 ^ 2
    + x 0 ^ 4 * x 1 ^ 3 * x 2 ^ 3 * x 3 ^ 2 * x 4 ^ 2 * x 5 ^ 2
    - x 0 ^ 4 * x 1 ^ 2 * x 2 ^ 3 * x 3 ^ 2 * x 4 ^ 2 * x 5 ^ 2
    - x 0 ^ 4 * x 1 ^ 2 * x 2 ^ 2 * x 3 ^ 3 * x 4 * x 5 ^ 2
    + x 0 ^ 4 * x 1 * x 2 ^ 3 * x 3 ^ 2 * x 4 * x 5 ^ 2
    - x 0 ^ 3 * x 1 ^ 4 * x 2 ^ 2 * x 3 ^ 3 * x 4 ^ 2 * x 5 ^ 2
    + x 0 ^ 3 * x 1 ^ 3 * x 2 ^ 4 * x 3 ^ 2 * x 4 ^ 2 * x 5 ^ 2
    + x 0 ^ 3 * x 1 ^ 3 * x 2 ^ 4 * x 3 * x 4 ^ 2 * x 5
    - x 0 ^ 3 * x 1 ^ 3 * x 2 ^ 3 * x 3 ^ 3 * x 4 ^ 2 * x 5 ^ 2
    - x 0 ^ 3 * x 1 ^ 3 * x 2 ^ 3 * x 3 ^ 2 * x 4 ^ 2 * x 5
    + 2 * x 0 ^ 3 * x 1 ^ 3 * x 2 ^ 3 * x 3 ^ 2 * x 4 * x 5 ^ 2
    - x 0 ^ 3 * x 1 ^ 3 * x 2 ^ 3 * x 3 * x 4 ^ 2 * x 5
    + x 0 ^ 3 * x 1 ^ 3 * x 2 ^ 2 * x 3 ^ 3 * x 4 ^ 2 * x 5 ^ 2
    - x 0 ^ 3 * x 1 ^ 3 * x 2 ^ 2 * x 3 ^ 3 * x 4 * x 5 ^ 2
    - 2 * x 0 ^ 3 * x 1 ^ 3 * x 2 ^ 2 * x 3 ^ 2 * x 4 * x 5 ^ 2
/-- Unfolding lemma for `ratQ18_c0`. -/
theorem ratQ18_c0_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratQ18_c0 x =
      -x 0 ^ 4 * x 1 ^ 3 * x 2 ^ 4 * x 3 ^ 2 * x 4 ^ 2 * x 5 ^ 2
        + x 0 ^ 4 * x 1 ^ 3 * x 2 ^ 3 * x 3 ^ 3 * x 4 ^ 2 * x 5 ^ 2
        + x 0 ^ 4 * x 1 ^ 3 * x 2 ^ 3 * x 3 ^ 2 * x 4 ^ 2 * x 5 ^ 2
        - x 0 ^ 4 * x 1 ^ 2 * x 2 ^ 3 * x 3 ^ 2 * x 4 ^ 2 * x 5 ^ 2
        - x 0 ^ 4 * x 1 ^ 2 * x 2 ^ 2 * x 3 ^ 3 * x 4 * x 5 ^ 2
        + x 0 ^ 4 * x 1 * x 2 ^ 3 * x 3 ^ 2 * x 4 * x 5 ^ 2
        - x 0 ^ 3 * x 1 ^ 4 * x 2 ^ 2 * x 3 ^ 3 * x 4 ^ 2 * x 5 ^ 2
        + x 0 ^ 3 * x 1 ^ 3 * x 2 ^ 4 * x 3 ^ 2 * x 4 ^ 2 * x 5 ^ 2
        + x 0 ^ 3 * x 1 ^ 3 * x 2 ^ 4 * x 3 * x 4 ^ 2 * x 5
        - x 0 ^ 3 * x 1 ^ 3 * x 2 ^ 3 * x 3 ^ 3 * x 4 ^ 2 * x 5 ^ 2
        - x 0 ^ 3 * x 1 ^ 3 * x 2 ^ 3 * x 3 ^ 2 * x 4 ^ 2 * x 5
        + 2 * x 0 ^ 3 * x 1 ^ 3 * x 2 ^ 3 * x 3 ^ 2 * x 4 * x 5 ^ 2
        - x 0 ^ 3 * x 1 ^ 3 * x 2 ^ 3 * x 3 * x 4 ^ 2 * x 5
        + x 0 ^ 3 * x 1 ^ 3 * x 2 ^ 2 * x 3 ^ 3 * x 4 ^ 2 * x 5 ^ 2
        - x 0 ^ 3 * x 1 ^ 3 * x 2 ^ 2 * x 3 ^ 3 * x 4 * x 5 ^ 2
        - 2 * x 0 ^ 3 * x 1 ^ 3 * x 2 ^ 2 * x 3 ^ 2 * x 4 * x 5 ^ 2 := by rfl
/-- Additive chunk 1 of `ratQ18`. -/
def ratQ18_c1 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  x 0 ^ 3 * x 1 ^ 3 * x 2 * x 3 ^ 3 * x 4 * x 5 ^ 2
    - 2 * x 0 ^ 3 * x 1 ^ 2 * x 2 ^ 3 * x 3 ^ 2 * x 4 * x 5 ^ 2
    + x 0 ^ 3 * x 1 ^ 2 * x 2 ^ 3 * x 3 * x 4 ^ 2 * x 5
    + x 0 ^ 3 * x 1 ^ 2 * x 2 ^ 2 * x 3 ^ 3 * x 4 * x 5 ^ 2
    - x 0 ^ 3 * x 1 ^ 2 * x 2 ^ 2 * x 3 ^ 2 * x 4 ^ 2 * x 5
    + 2 * x 0 ^ 3 * x 1 ^ 2 * x 2 ^ 2 * x 3 ^ 2 * x 4 * x 5 ^ 2
    + x 0 ^ 3 * x 1 ^ 2 * x 2 ^ 2 * x 3 ^ 2 * x 4 * x 5
    - x 0 ^ 3 * x 1 ^ 2 * x 2 * x 3 ^ 3 * x 4 * x 5 ^ 2
    + x 0 ^ 3 * x 1 ^ 2 * x 2 * x 3 ^ 3 * x 5 ^ 2
    + x 0 ^ 3 * x 1 * x 2 ^ 3 * x 3 * x 4 ^ 2 * x 5 - x 0 ^ 3 * x 1 * x 2 ^ 3 * x 4
    - x 0 ^ 3 * x 1 * x 2 ^ 2 * x 3 ^ 2 * x 5 ^ 2 - x 0 ^ 3 * x 1 * x 2 ^ 2 * x 3 * x 4 * x 5
    + x 0 ^ 3 * x 1 * x 2 ^ 2 * x 3 * x 4 + x 0 ^ 3 * x 1 * x 2 ^ 2 * x 4
    + x 0 ^ 3 * x 1 * x 2 * x 3 ^ 2 * x 4 * x 5
/-- Unfolding lemma for `ratQ18_c1`. -/
theorem ratQ18_c1_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratQ18_c1 x =
      x 0 ^ 3 * x 1 ^ 3 * x 2 * x 3 ^ 3 * x 4 * x 5 ^ 2
        - 2 * x 0 ^ 3 * x 1 ^ 2 * x 2 ^ 3 * x 3 ^ 2 * x 4 * x 5 ^ 2
        + x 0 ^ 3 * x 1 ^ 2 * x 2 ^ 3 * x 3 * x 4 ^ 2 * x 5
        + x 0 ^ 3 * x 1 ^ 2 * x 2 ^ 2 * x 3 ^ 3 * x 4 * x 5 ^ 2
        - x 0 ^ 3 * x 1 ^ 2 * x 2 ^ 2 * x 3 ^ 2 * x 4 ^ 2 * x 5
        + 2 * x 0 ^ 3 * x 1 ^ 2 * x 2 ^ 2 * x 3 ^ 2 * x 4 * x 5 ^ 2
        + x 0 ^ 3 * x 1 ^ 2 * x 2 ^ 2 * x 3 ^ 2 * x 4 * x 5
        - x 0 ^ 3 * x 1 ^ 2 * x 2 * x 3 ^ 3 * x 4 * x 5 ^ 2
        + x 0 ^ 3 * x 1 ^ 2 * x 2 * x 3 ^ 3 * x 5 ^ 2
        + x 0 ^ 3 * x 1 * x 2 ^ 3 * x 3 * x 4 ^ 2 * x 5 - x 0 ^ 3 * x 1 * x 2 ^ 3 * x 4
        - x 0 ^ 3 * x 1 * x 2 ^ 2 * x 3 ^ 2 * x 5 ^ 2
        - x 0 ^ 3 * x 1 * x 2 ^ 2 * x 3 * x 4 * x 5 + x 0 ^ 3 * x 1 * x 2 ^ 2 * x 3 * x 4
        + x 0 ^ 3 * x 1 * x 2 ^ 2 * x 4 + x 0 ^ 3 * x 1 * x 2 * x 3 ^ 2 * x 4 * x 5 := by rfl
/-- Additive chunk 2 of `ratQ18`. -/
def ratQ18_c2 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  -x 0 ^ 3 * x 1 * x 2 * x 3 * x 4 - x 0 ^ 3 * x 2 ^ 3 * x 3 * x 4 * x 5
    + x 0 ^ 3 * x 2 ^ 3 * x 4 - x 0 ^ 3 * x 2 ^ 2 * x 3 * x 4 - x 0 ^ 3 * x 2 ^ 2 * x 4
    + x 0 ^ 3 * x 2 * x 3 * x 4 + x 0 ^ 2 * x 1 ^ 4 * x 2 ^ 4 * x 3 ^ 2 * x 4 ^ 2 * x 5 ^ 2
    - x 0 ^ 2 * x 1 ^ 4 * x 2 ^ 3 * x 3 ^ 3 * x 4 ^ 2 * x 5 ^ 2
    - x 0 ^ 2 * x 1 ^ 4 * x 2 ^ 3 * x 3 ^ 2 * x 4 ^ 2 * x 5 ^ 2
    - x 0 ^ 2 * x 1 ^ 4 * x 2 ^ 3 * x 3 ^ 2 * x 4 * x 5 ^ 2
    + x 0 ^ 2 * x 1 ^ 4 * x 2 ^ 2 * x 3 ^ 3 * x 4 ^ 2 * x 5 ^ 2
    + x 0 ^ 2 * x 1 ^ 4 * x 2 ^ 2 * x 3 ^ 3 * x 4 * x 5 ^ 2
    + x 0 ^ 2 * x 1 ^ 4 * x 2 ^ 2 * x 3 ^ 2 * x 4 ^ 2 * x 5
    + x 0 ^ 2 * x 1 ^ 4 * x 2 ^ 2 * x 3 ^ 2 * x 4 * x 5 ^ 2
    - x 0 ^ 2 * x 1 ^ 3 * x 2 ^ 4 * x 3 ^ 2 * x 4 ^ 2 * x 5 ^ 2
    - 2 * x 0 ^ 2 * x 1 ^ 3 * x 2 ^ 4 * x 3 * x 4 ^ 2 * x 5
/-- Unfolding lemma for `ratQ18_c2`. -/
theorem ratQ18_c2_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratQ18_c2 x =
      -x 0 ^ 3 * x 1 * x 2 * x 3 * x 4 - x 0 ^ 3 * x 2 ^ 3 * x 3 * x 4 * x 5
        + x 0 ^ 3 * x 2 ^ 3 * x 4 - x 0 ^ 3 * x 2 ^ 2 * x 3 * x 4 - x 0 ^ 3 * x 2 ^ 2 * x 4
        + x 0 ^ 3 * x 2 * x 3 * x 4
        + x 0 ^ 2 * x 1 ^ 4 * x 2 ^ 4 * x 3 ^ 2 * x 4 ^ 2 * x 5 ^ 2
        - x 0 ^ 2 * x 1 ^ 4 * x 2 ^ 3 * x 3 ^ 3 * x 4 ^ 2 * x 5 ^ 2
        - x 0 ^ 2 * x 1 ^ 4 * x 2 ^ 3 * x 3 ^ 2 * x 4 ^ 2 * x 5 ^ 2
        - x 0 ^ 2 * x 1 ^ 4 * x 2 ^ 3 * x 3 ^ 2 * x 4 * x 5 ^ 2
        + x 0 ^ 2 * x 1 ^ 4 * x 2 ^ 2 * x 3 ^ 3 * x 4 ^ 2 * x 5 ^ 2
        + x 0 ^ 2 * x 1 ^ 4 * x 2 ^ 2 * x 3 ^ 3 * x 4 * x 5 ^ 2
        + x 0 ^ 2 * x 1 ^ 4 * x 2 ^ 2 * x 3 ^ 2 * x 4 ^ 2 * x 5
        + x 0 ^ 2 * x 1 ^ 4 * x 2 ^ 2 * x 3 ^ 2 * x 4 * x 5 ^ 2
        - x 0 ^ 2 * x 1 ^ 3 * x 2 ^ 4 * x 3 ^ 2 * x 4 ^ 2 * x 5 ^ 2
        - 2 * x 0 ^ 2 * x 1 ^ 3 * x 2 ^ 4 * x 3 * x 4 ^ 2 * x 5 := by rfl
/-- Additive chunk 3 of `ratQ18`. -/
def ratQ18_c3 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  x 0 ^ 2 * x 1 ^ 3 * x 2 ^ 3 * x 3 ^ 3 * x 4 ^ 2 * x 5 ^ 2
    + x 0 ^ 2 * x 1 ^ 3 * x 2 ^ 3 * x 3 ^ 2 * x 4 ^ 2 * x 5 ^ 2
    + 2 * x 0 ^ 2 * x 1 ^ 3 * x 2 ^ 3 * x 3 ^ 2 * x 4 ^ 2 * x 5
    - x 0 ^ 2 * x 1 ^ 3 * x 2 ^ 3 * x 3 ^ 2 * x 4 * x 5 ^ 2
    + x 0 ^ 2 * x 1 ^ 3 * x 2 ^ 3 * x 3 * x 4 ^ 2 * x 5
    - x 0 ^ 2 * x 1 ^ 3 * x 2 ^ 3 * x 3 * x 4 * x 5
    - x 0 ^ 2 * x 1 ^ 3 * x 2 ^ 2 * x 3 ^ 3 * x 4 ^ 2 * x 5 ^ 2
    + x 0 ^ 2 * x 1 ^ 3 * x 2 ^ 2 * x 3 ^ 3 * x 4 * x 5 ^ 2
    - x 0 ^ 2 * x 1 ^ 3 * x 2 ^ 2 * x 3 ^ 2 * x 4 ^ 2 * x 5
    + x 0 ^ 2 * x 1 ^ 3 * x 2 ^ 2 * x 3 * x 4 * x 5
    - x 0 ^ 2 * x 1 ^ 3 * x 2 * x 3 ^ 3 * x 4 * x 5 ^ 2
    - x 0 ^ 2 * x 1 ^ 3 * x 2 * x 3 ^ 3 * x 5 ^ 2
    + x 0 ^ 2 * x 1 ^ 2 * x 2 ^ 4 * x 3 * x 4 ^ 2 * x 5
    - x 0 ^ 2 * x 1 ^ 2 * x 2 ^ 3 * x 3 ^ 2 * x 4 ^ 2 * x 5
    + x 0 ^ 2 * x 1 ^ 2 * x 2 ^ 3 * x 3 ^ 2 * x 4 * x 5 ^ 2
    - 2 * x 0 ^ 2 * x 1 ^ 2 * x 2 ^ 3 * x 3 * x 4 ^ 2 * x 5
/-- Unfolding lemma for `ratQ18_c3`. -/
theorem ratQ18_c3_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratQ18_c3 x =
      x 0 ^ 2 * x 1 ^ 3 * x 2 ^ 3 * x 3 ^ 3 * x 4 ^ 2 * x 5 ^ 2
        + x 0 ^ 2 * x 1 ^ 3 * x 2 ^ 3 * x 3 ^ 2 * x 4 ^ 2 * x 5 ^ 2
        + 2 * x 0 ^ 2 * x 1 ^ 3 * x 2 ^ 3 * x 3 ^ 2 * x 4 ^ 2 * x 5
        - x 0 ^ 2 * x 1 ^ 3 * x 2 ^ 3 * x 3 ^ 2 * x 4 * x 5 ^ 2
        + x 0 ^ 2 * x 1 ^ 3 * x 2 ^ 3 * x 3 * x 4 ^ 2 * x 5
        - x 0 ^ 2 * x 1 ^ 3 * x 2 ^ 3 * x 3 * x 4 * x 5
        - x 0 ^ 2 * x 1 ^ 3 * x 2 ^ 2 * x 3 ^ 3 * x 4 ^ 2 * x 5 ^ 2
        + x 0 ^ 2 * x 1 ^ 3 * x 2 ^ 2 * x 3 ^ 3 * x 4 * x 5 ^ 2
        - x 0 ^ 2 * x 1 ^ 3 * x 2 ^ 2 * x 3 ^ 2 * x 4 ^ 2 * x 5
        + x 0 ^ 2 * x 1 ^ 3 * x 2 ^ 2 * x 3 * x 4 * x 5
        - x 0 ^ 2 * x 1 ^ 3 * x 2 * x 3 ^ 3 * x 4 * x 5 ^ 2
        - x 0 ^ 2 * x 1 ^ 3 * x 2 * x 3 ^ 3 * x 5 ^ 2
        + x 0 ^ 2 * x 1 ^ 2 * x 2 ^ 4 * x 3 * x 4 ^ 2 * x 5
        - x 0 ^ 2 * x 1 ^ 2 * x 2 ^ 3 * x 3 ^ 2 * x 4 ^ 2 * x 5
        + x 0 ^ 2 * x 1 ^ 2 * x 2 ^ 3 * x 3 ^ 2 * x 4 * x 5 ^ 2
        - 2 * x 0 ^ 2 * x 1 ^ 2 * x 2 ^ 3 * x 3 * x 4 ^ 2 * x 5 := by rfl
/-- Additive chunk 4 of `ratQ18`. -/
def ratQ18_c4 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  x 0 ^ 2 * x 1 ^ 2 * x 2 ^ 3 * x 4 - x 0 ^ 2 * x 1 ^ 2 * x 2 ^ 2 * x 3 ^ 3 * x 4 * x 5 ^ 2
    + x 0 ^ 2 * x 1 ^ 2 * x 2 ^ 2 * x 3 ^ 2 * x 4 ^ 2 * x 5
    - x 0 ^ 2 * x 1 ^ 2 * x 2 ^ 2 * x 3 ^ 2 * x 4 * x 5 ^ 2
    + x 0 ^ 2 * x 1 ^ 2 * x 2 ^ 2 * x 3 ^ 2 * x 5 ^ 2
    + x 0 ^ 2 * x 1 ^ 2 * x 2 ^ 2 * x 3 * x 4 ^ 2 - x 0 ^ 2 * x 1 ^ 2 * x 2 ^ 2 * x 3 * x 4
    - x 0 ^ 2 * x 1 ^ 2 * x 2 ^ 2 * x 4 + x 0 ^ 2 * x 1 ^ 2 * x 2 * x 3 ^ 3 * x 4 * x 5 ^ 2
    - x 0 ^ 2 * x 1 ^ 2 * x 2 * x 3 ^ 2 * x 5 + x 0 ^ 2 * x 1 ^ 2 * x 2 * x 3 * x 4
    + x 0 ^ 2 * x 1 * x 2 ^ 3 * x 3 * x 4 * x 5 - x 0 ^ 2 * x 1 * x 2 ^ 3 * x 4 ^ 2
    - x 0 ^ 2 * x 1 * x 2 ^ 2 * x 3 * x 4 * x 5 - x 0 ^ 2 * x 1 * x 2 ^ 2 * x 3 * x 4
    + x 0 ^ 2 * x 1 * x 2 * x 3 * x 5
/-- Unfolding lemma for `ratQ18_c4`. -/
theorem ratQ18_c4_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratQ18_c4 x =
      x 0 ^ 2 * x 1 ^ 2 * x 2 ^ 3 * x 4
        - x 0 ^ 2 * x 1 ^ 2 * x 2 ^ 2 * x 3 ^ 3 * x 4 * x 5 ^ 2
        + x 0 ^ 2 * x 1 ^ 2 * x 2 ^ 2 * x 3 ^ 2 * x 4 ^ 2 * x 5
        - x 0 ^ 2 * x 1 ^ 2 * x 2 ^ 2 * x 3 ^ 2 * x 4 * x 5 ^ 2
        + x 0 ^ 2 * x 1 ^ 2 * x 2 ^ 2 * x 3 ^ 2 * x 5 ^ 2
        + x 0 ^ 2 * x 1 ^ 2 * x 2 ^ 2 * x 3 * x 4 ^ 2
        - x 0 ^ 2 * x 1 ^ 2 * x 2 ^ 2 * x 3 * x 4 - x 0 ^ 2 * x 1 ^ 2 * x 2 ^ 2 * x 4
        + x 0 ^ 2 * x 1 ^ 2 * x 2 * x 3 ^ 3 * x 4 * x 5 ^ 2
        - x 0 ^ 2 * x 1 ^ 2 * x 2 * x 3 ^ 2 * x 5 + x 0 ^ 2 * x 1 ^ 2 * x 2 * x 3 * x 4
        + x 0 ^ 2 * x 1 * x 2 ^ 3 * x 3 * x 4 * x 5 - x 0 ^ 2 * x 1 * x 2 ^ 3 * x 4 ^ 2
        - x 0 ^ 2 * x 1 * x 2 ^ 2 * x 3 * x 4 * x 5 - x 0 ^ 2 * x 1 * x 2 ^ 2 * x 3 * x 4
        + x 0 ^ 2 * x 1 * x 2 * x 3 * x 5 := by rfl
/-- Additive chunk 5 of `ratQ18`. -/
def ratQ18_c5 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  -x 0 ^ 2 * x 1 * x 3 ^ 2 * x 5 - x 0 ^ 2 * x 2 ^ 3 * x 4 + 2 * x 0 ^ 2 * x 2 ^ 2 * x 3 * x 4
    + x 0 ^ 2 * x 2 ^ 2 * x 3 * x 5 + 2 * x 0 ^ 2 * x 2 ^ 2 * x 4
    - 2 * x 0 ^ 2 * x 2 * x 3 * x 4 - x 0 * x 1 ^ 4 * x 2 * x 3 ^ 2 * x 4 * x 5
    + 2 * x 0 * x 1 ^ 3 * x 2 ^ 3 * x 3 * x 4 * x 5
    - 2 * x 0 * x 1 ^ 3 * x 2 ^ 2 * x 3 ^ 2 * x 4 * x 5
    - x 0 * x 1 ^ 3 * x 2 ^ 2 * x 3 * x 4 ^ 2 - x 0 * x 1 ^ 3 * x 2 ^ 2 * x 3 * x 4 * x 5
    + x 0 * x 1 ^ 3 * x 2 * x 3 ^ 2 * x 4 * x 5 + x 0 * x 1 ^ 3 * x 2 * x 3 ^ 2 * x 5
    - x 0 * x 1 ^ 2 * x 2 ^ 3 * x 3 * x 4 * x 5 + x 0 * x 1 ^ 2 * x 2 ^ 3 * x 4 ^ 2
    - x 0 * x 1 ^ 2 * x 2 ^ 3 * x 4
/-- Unfolding lemma for `ratQ18_c5`. -/
theorem ratQ18_c5_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratQ18_c5 x =
      -x 0 ^ 2 * x 1 * x 3 ^ 2 * x 5 - x 0 ^ 2 * x 2 ^ 3 * x 4
        + 2 * x 0 ^ 2 * x 2 ^ 2 * x 3 * x 4 + x 0 ^ 2 * x 2 ^ 2 * x 3 * x 5
        + 2 * x 0 ^ 2 * x 2 ^ 2 * x 4 - 2 * x 0 ^ 2 * x 2 * x 3 * x 4
        - x 0 * x 1 ^ 4 * x 2 * x 3 ^ 2 * x 4 * x 5
        + 2 * x 0 * x 1 ^ 3 * x 2 ^ 3 * x 3 * x 4 * x 5
        - 2 * x 0 * x 1 ^ 3 * x 2 ^ 2 * x 3 ^ 2 * x 4 * x 5
        - x 0 * x 1 ^ 3 * x 2 ^ 2 * x 3 * x 4 ^ 2 - x 0 * x 1 ^ 3 * x 2 ^ 2 * x 3 * x 4 * x 5
        + x 0 * x 1 ^ 3 * x 2 * x 3 ^ 2 * x 4 * x 5 + x 0 * x 1 ^ 3 * x 2 * x 3 ^ 2 * x 5
        - x 0 * x 1 ^ 2 * x 2 ^ 3 * x 3 * x 4 * x 5 + x 0 * x 1 ^ 2 * x 2 ^ 3 * x 4 ^ 2
        - x 0 * x 1 ^ 2 * x 2 ^ 3 * x 4 := by rfl
/-- Additive chunk 6 of `ratQ18`. -/
def ratQ18_c6 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  x 0 * x 1 ^ 2 * x 2 ^ 2 * x 3 ^ 2 * x 4 * x 5
    + 2 * x 0 * x 1 ^ 2 * x 2 ^ 2 * x 3 * x 4 * x 5 + 2 * x 0 * x 1 ^ 2 * x 2 ^ 2 * x 3 * x 4
    + x 0 * x 1 ^ 2 * x 2 ^ 2 * x 4 - x 0 * x 1 ^ 2 * x 2 * x 3 ^ 2 * x 4 * x 5
    - 2 * x 0 * x 1 ^ 2 * x 2 * x 3 * x 4 - x 0 * x 1 ^ 2 * x 2 * x 3 * x 5
    + x 0 * x 1 ^ 2 * x 3 ^ 2 * x 5 + x 0 * x 1 * x 2 ^ 3 * x 4
    - 2 * x 0 * x 1 * x 2 ^ 2 * x 3 * x 4 - x 0 * x 1 * x 2 ^ 2 * x 3 * x 5
    - x 0 * x 1 * x 2 ^ 2 * x 4 + 2 * x 0 * x 1 * x 2 * x 3 * x 4 + x 0 * x 1 * x 2 * x 3
    - x 0 * x 2 * x 3 - x 0 * x 2
/-- Unfolding lemma for `ratQ18_c6`. -/
theorem ratQ18_c6_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratQ18_c6 x =
      x 0 * x 1 ^ 2 * x 2 ^ 2 * x 3 ^ 2 * x 4 * x 5
        + 2 * x 0 * x 1 ^ 2 * x 2 ^ 2 * x 3 * x 4 * x 5
        + 2 * x 0 * x 1 ^ 2 * x 2 ^ 2 * x 3 * x 4 + x 0 * x 1 ^ 2 * x 2 ^ 2 * x 4
        - x 0 * x 1 ^ 2 * x 2 * x 3 ^ 2 * x 4 * x 5 - 2 * x 0 * x 1 ^ 2 * x 2 * x 3 * x 4
        - x 0 * x 1 ^ 2 * x 2 * x 3 * x 5 + x 0 * x 1 ^ 2 * x 3 ^ 2 * x 5
        + x 0 * x 1 * x 2 ^ 3 * x 4 - 2 * x 0 * x 1 * x 2 ^ 2 * x 3 * x 4
        - x 0 * x 1 * x 2 ^ 2 * x 3 * x 5 - x 0 * x 1 * x 2 ^ 2 * x 4
        + 2 * x 0 * x 1 * x 2 * x 3 * x 4 + x 0 * x 1 * x 2 * x 3 - x 0 * x 2 * x 3
        - x 0 * x 2 := by rfl
/-- Additive chunk 7 of `ratQ18`. -/
def ratQ18_c7 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  x 0 * x 3 + x 1 ^ 3 * x 2 * x 3 * x 4 - x 1 ^ 2 * x 2 ^ 2 * x 4 - x 1 ^ 2 * x 2 * x 3
    + x 1 * x 2 * x 3 + x 1 * x 2 - x 1 * x 3
/-- Unfolding lemma for `ratQ18_c7`. -/
theorem ratQ18_c7_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratQ18_c7 x =
      x 0 * x 3 + x 1 ^ 3 * x 2 * x 3 * x 4 - x 1 ^ 2 * x 2 ^ 2 * x 4 - x 1 ^ 2 * x 2 * x 3
        + x 1 * x 2 * x 3 + x 1 * x 2 - x 1 * x 3 := by rfl
/-- Quotient polynomial produced by elimination step 18. -/
def ratQ18 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  ratQ18_c0 x + ratQ18_c1 x + ratQ18_c2 x + ratQ18_c3 x + ratQ18_c4 x + ratQ18_c5 x
    + ratQ18_c6 x + ratQ18_c7 x
/-- Unfolding lemma for `ratQ18`. -/
theorem ratQ18_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratQ18 x =
      ratQ18_c0 x + ratQ18_c1 x + ratQ18_c2 x + ratQ18_c3 x + ratQ18_c4 x + ratQ18_c5 x
        + ratQ18_c6 x + ratQ18_c7 x := by rfl

/-- Quotient polynomial produced by elimination step 19. -/
def ratQ19 {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  -x 1 * x 2 * x 3 * x 5 + x 3
/-- Unfolding lemma for `ratQ19`. -/
theorem ratQ19_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    ratQ19 x =
      -x 1 * x 2 * x 3 * x 5 + x 3 := by rfl

end Papers.arxiv_2212_02700
