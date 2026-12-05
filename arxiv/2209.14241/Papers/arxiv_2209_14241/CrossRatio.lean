module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Orgest Zaka, James F. Peters, "Cross Ratio
   Geometry Advances for Four Co-Linear Points in the Desargues Affine Plane-Skew Field",
   arXiv:2209.14241 (v1), https://arxiv.org/abs/2209.14241, DOI:
   https://doi.org/10.5269/bspm.75627. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Field.CrossRatio
public import PaperLib.LinearAlgebra.Projectivization.CrossRatio
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Papers.arxiv_2209_14241.PointRatios
public import TauCeti.Topology.Compactification.OnePoint.CrossRatio
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Cross-Ratios of Four Collinear Points in a Desargues Affine Plane Skew Field

This module formalizes the affine and projective cross-ratio calculus over an arbitrary division
ring `K` (and commutative field `K` comparisons), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). Algebraic identities, symmetries, and commutativity criteria
are developed in `Papers.«arxiv-2209.14241».CrossRatioIdentities`.

## Main declarations

- `Papers.«arxiv-2209.14241».crossRatio`, `Papers.«arxiv-2209.14241».altCrossRatio1`,
  `Papers.«arxiv-2209.14241».altCrossRatio2`,
  `Papers.«arxiv-2209.14241».crossRatio_eq_mul_threePointRatio`,
  `Papers.«arxiv-2209.14241».crossRatio_eq_field_crossRatio`,
  `Papers.«arxiv-2209.14241».projCrossRatio_coe_eq_onePoint_projCrossRatio`,
  `Papers.«arxiv-2209.14241».projCrossRatio_coe_eq_tauCeti_crossRatio`: affine cross-ratio,
  alternative factorizations, and comparisons with `Field.crossRatio`, `OnePoint.projCrossRatio`,
  and `OnePoint.crossRatio`.
- `Papers.«arxiv-2209.14241».projCrossRatio`,
  `Papers.«arxiv-2209.14241».projCrossRatio_infty_first_eq_inv_threePointRatio_iff`: projective
  cross-ratio on `OnePoint K` with evaluations at `∞` and degenerate points.
- `Papers.«arxiv-2209.14241».crossRatio_right_injective`,
  `Papers.«arxiv-2209.14241».existsUnique_crossRatio_eq`,
  `Papers.«arxiv-2209.14241».existsUnique_projCrossRatio_eq`: injectivity and unique realization
  for a prescribed cross-ratio value.

## Source correspondence

Compiled source `ZakaPeters-Advanced.Cross-Ratio-R3-10Sept.tex`
(`arXiv:2209.14241v1`), Section 2:
- Definition 4 (`lines 477–481`): `crossRatio`, `crossRatio_eq_mul_threePointRatio`.
- Remark 1 (`lines 483–497`): `altCrossRatio1`, `altCrossRatio2`.
- Definition 5 and `∞` formulas (`lines 501–525`): `projCrossRatio` and evaluations at `∞`.
- Degenerate coincidence identities (`lines 530–589`): `crossRatio_self_*`, `projCrossRatio_self_*`.
- Theorem 1 (`lines 592–594`): `crossRatio_right_injective`, `existsUnique_crossRatio_eq`,
  `existsUnique_projCrossRatio_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2209_14241

open scoped OnePoint

/-! ### Affine cross-ratio and alternative factorizations -/

section AffineCrossRatio

variable {K : Type*} [DivisionRing K]

/-- The affine cross-ratio `c_r(A, B; C, D) = ((A - D)⁻¹ * (B - D)) * ((B - C)⁻¹ * (A - C))` of
four elements `A, B, C, D` in a division ring `K`. -/
def crossRatio (A B C D : K) : K :=
  ((A - D)⁻¹ * (B - D)) * ((B - C)⁻¹ * (A - C))

/-- Definitional unfolding of `crossRatio`. -/
theorem crossRatio_def (A B C D : K) :
    crossRatio A B C D = ((A - D)⁻¹ * (B - D)) * ((B - C)⁻¹ * (A - C)) :=
  rfl

/-- Factorization of `crossRatio A B C D` as the product `r(B, A; D) * r(A, B; C)` of two
three-point ratios. -/
theorem crossRatio_eq_mul_threePointRatio (A B C D : K) :
    crossRatio A B C D = threePointRatio B A D * threePointRatio A B C :=
  rfl

/-- First alternative factor ordering `((B - D) * (A - D)⁻¹) * ((A - C) * (B - C)⁻¹)` for the
cross-ratio in a division ring. -/
def altCrossRatio1 (A B C D : K) : K :=
  ((B - D) * (A - D)⁻¹) * ((A - C) * (B - C)⁻¹)

/-- Definitional unfolding of `altCrossRatio1`. -/
theorem altCrossRatio1_def (A B C D : K) :
    altCrossRatio1 A B C D = ((B - D) * (A - D)⁻¹) * ((A - C) * (B - C)⁻¹) :=
  rfl

/-- Second alternative factor ordering `((B - D) * (A - C)) * ((A - D)⁻¹ * (B - C)⁻¹)` for the
cross-ratio in a division ring. -/
def altCrossRatio2 (A B C D : K) : K :=
  ((B - D) * (A - C)) * ((A - D)⁻¹ * (B - C)⁻¹)

/-- Definitional unfolding of `altCrossRatio2`. -/
theorem altCrossRatio2_def (A B C D : K) :
    altCrossRatio2 A B C D = ((B - D) * (A - C)) * ((A - D)⁻¹ * (B - C)⁻¹) :=
  rfl

/-- When `(A - D)⁻¹` commutes with `B - D` and `(B - C)⁻¹` commutes with `A - C`, `crossRatio`
agrees with `altCrossRatio1`. -/
theorem crossRatio_eq_altCrossRatio1_of_commute {A B C D : K}
    (h1 : Commute (A - D)⁻¹ (B - D)) (h2 : Commute (B - C)⁻¹ (A - C)) :
    crossRatio A B C D = altCrossRatio1 A B C D := by
  rw [crossRatio_def, altCrossRatio1_def, h1.eq, h2.eq]

end AffineCrossRatio

section FieldComparison

variable {K : Type*} [Field K]

/-- Over a commutative field `K`, `crossRatio` agrees with `altCrossRatio1`. -/
theorem crossRatio_eq_altCrossRatio1_of_field (A B C D : K) :
    crossRatio A B C D = altCrossRatio1 A B C D := by
  rw [crossRatio_def, altCrossRatio1_def]
  ring

/-- Over a commutative field `K`, `crossRatio` agrees with `altCrossRatio2`. -/
theorem crossRatio_eq_altCrossRatio2_of_field (A B C D : K) :
    crossRatio A B C D = altCrossRatio2 A B C D := by
  rw [crossRatio_def, altCrossRatio2_def]
  ring

/-- Over a commutative field `K`, `crossRatio A B C D` coincides with `Field.crossRatio B C A D`. -/
theorem crossRatio_eq_field_crossRatio (A B C D : K) :
    crossRatio A B C D = Field.crossRatio B C A D := by
  rw [crossRatio_def, Field.crossRatio_def, div_eq_mul_inv, mul_inv]
  have h1 : B - D = -(D - B) := by ring
  have h2 : A - C = -(C - A) := by ring
  have h3 : A - D = -(D - A) := by ring
  have h4 : B - C = -(C - B) := by ring
  rw [h1, h2, h3, h4, inv_neg, inv_neg]
  ring

end FieldComparison

/-! ### Projective cross-ratio on `OnePoint K` -/

section ProjectiveCrossRatio

variable {K : Type*} [DivisionRing K]

/-- Projective cross-ratio on the one-point extension `OnePoint K`, extending `crossRatio` to
arguments at `∞` and returning `∞` when `A = D` or `B = C` (or two arguments equal `∞`). -/
noncomputable def projCrossRatio :
    OnePoint K → OnePoint K → OnePoint K → OnePoint K → OnePoint K
  | (A : K), (B : K), (C : K), (D : K) => by
      classical
      exact if A = D ∨ B = C then ∞ else ((crossRatio A B C D : K) : OnePoint K)
  | ∞, (B : K), (C : K), (D : K) => by
      classical
      exact if B = C then ∞ else (((B - D) * (B - C)⁻¹ : K) : OnePoint K)
  | (A : K), ∞, (C : K), (D : K) => by
      classical
      exact if A = D then ∞ else (((A - D)⁻¹ * (A - C) : K) : OnePoint K)
  | (A : K), (B : K), ∞, (D : K) => by
      classical
      exact if A = D then ∞ else (((A - D)⁻¹ * (B - D) : K) : OnePoint K)
  | (A : K), (B : K), (C : K), ∞ => by
      classical
      exact if B = C then ∞ else (((B - C)⁻¹ * (A - C) : K) : OnePoint K)
  | _, _, _, _ => ∞

/-- Projective cross-ratio of four finite points `A, B, C, D : K`. -/
theorem projCrossRatio_coe (A B C D : K) :
    projCrossRatio (↑A) (↑B) (↑C) (↑D) =
      @ite _ (A = D ∨ B = C) (Classical.propDecidable _) ∞
        ((crossRatio A B C D : K) : OnePoint K) := by
  classical
  simp [projCrossRatio]

/-- When `A ≠ D` and `B ≠ C`, `projCrossRatio (↑A) (↑B) (↑C) (↑D)` is the coercion of
`crossRatio A B C D`. -/
theorem projCrossRatio_coe_of_ne {A B C D : K} (hAD : A ≠ D) (hBC : B ≠ C) :
    projCrossRatio (↑A) (↑B) (↑C) (↑D) = ((crossRatio A B C D : K) : OnePoint K) := by
  simp [projCrossRatio_coe, hAD, hBC]

/-- Projective cross-ratio when the first argument is `∞`. -/
theorem projCrossRatio_infty_first (B C D : K) :
    projCrossRatio ∞ (↑B) (↑C) (↑D) =
      @ite _ (B = C) (Classical.propDecidable _) ∞
        (((B - D) * (B - C)⁻¹ : K) : OnePoint K) :=
  rfl

/-- When `B ≠ C`, `projCrossRatio ∞ (↑B) (↑C) (↑D)` evaluates to `(B - D) * (B - C)⁻¹`. -/
theorem projCrossRatio_infty_first_of_ne {B C : K} (hBC : B ≠ C) (D : K) :
    projCrossRatio ∞ (↑B) (↑C) (↑D) = (((B - D) * (B - C)⁻¹ : K) : OnePoint K) := by
  simp [projCrossRatio_infty_first, hBC]

/-- When `B ≠ C` and `B - D` commutes with `B - C`, `projCrossRatio ∞ (↑B) (↑C) (↑D)` equals
`((threePointRatio C D B)⁻¹ : K)`. -/
theorem projCrossRatio_infty_first_eq_inv_threePointRatio {B C D : K}
    (hBC : B ≠ C) (hcomm : Commute (B - D) (B - C)) :
    projCrossRatio ∞ (↑B) (↑C) (↑D) = (((threePointRatio C D B)⁻¹ : K) : OnePoint K) := by
  rw [projCrossRatio_infty_first_of_ne hBC]
  congr 1
  have h1 : D - B = -(B - D) := by noncomm_ring
  have h2 : C - B = -(B - C) := by noncomm_ring
  rw [threePointRatio_def, h1, h2, inv_neg, neg_mul_neg, mul_inv_rev, inv_inv,
    hcomm.inv_right₀.eq]

/-- When `B ≠ C`, `projCrossRatio ∞ (↑B) (↑C) (↑D)` equals `((threePointRatio C D B)⁻¹ : K)`
if and only if `B - D` and `B - C` commute. -/
theorem projCrossRatio_infty_first_eq_inv_threePointRatio_iff {B C D : K} (hBC : B ≠ C) :
    projCrossRatio ∞ (↑B) (↑C) (↑D) = (((threePointRatio C D B)⁻¹ : K) : OnePoint K) ↔
      Commute (B - D) (B - C) := by
  refine ⟨fun h => ?_, projCrossRatio_infty_first_eq_inv_threePointRatio hBC⟩
  rw [projCrossRatio_infty_first_of_ne hBC, OnePoint.coe_eq_coe] at h
  have h1 : D - B = -(B - D) := by noncomm_ring
  have h2 : C - B = -(B - C) := by noncomm_ring
  rw [threePointRatio_def, h1, h2, inv_neg, neg_mul_neg, mul_inv_rev, inv_inv] at h
  have hBC0 : B - C ≠ 0 := sub_ne_zero.mpr hBC
  calc
    (B - D) * (B - C)
        = (B - C) * ((B - C)⁻¹ * (B - D)) * (B - C) := by
          rw [← mul_assoc (B - C) (B - C)⁻¹ (B - D), mul_inv_cancel₀ hBC0, one_mul]
    _ = (B - C) * ((B - D) * (B - C)⁻¹) * (B - C) :=
          congrArg (fun x => (B - C) * x * (B - C)) h.symm
    _ = (B - C) * (B - D) := by
          rw [mul_assoc (B - C) ((B - D) * (B - C)⁻¹) (B - C), mul_assoc (B - D),
            inv_mul_cancel₀ hBC0, mul_one]

/-- Projective cross-ratio when the second argument is `∞`. -/
theorem projCrossRatio_infty_second (A C D : K) :
    projCrossRatio (↑A) ∞ (↑C) (↑D) =
      @ite _ (A = D) (Classical.propDecidable _) ∞
        (((A - D)⁻¹ * (A - C) : K) : OnePoint K) :=
  rfl

/-- When `A ≠ D`, `projCrossRatio (↑A) ∞ (↑C) (↑D)` equals `(threePointRatio C D A : K)`. -/
theorem projCrossRatio_infty_second_of_ne {A D : K} (hAD : A ≠ D) (C : K) :
    projCrossRatio (↑A) ∞ (↑C) (↑D) = ((threePointRatio C D A : K) : OnePoint K) := by
  simp only [projCrossRatio_infty_second, hAD, ↓reduceIte, OnePoint.coe_eq_coe]
  have h1 : D - A = -(A - D) := by noncomm_ring
  have h2 : C - A = -(A - C) := by noncomm_ring
  rw [threePointRatio_def, h1, h2, inv_neg, neg_mul_neg]

/-- Projective cross-ratio when the third argument is `∞`. -/
theorem projCrossRatio_infty_third (A B D : K) :
    projCrossRatio (↑A) (↑B) ∞ (↑D) =
      @ite _ (A = D) (Classical.propDecidable _) ∞
        (((A - D)⁻¹ * (B - D) : K) : OnePoint K) :=
  rfl

/-- When `A ≠ D`, `projCrossRatio (↑A) (↑B) ∞ (↑D)` equals `(threePointRatio B A D : K)`. -/
theorem projCrossRatio_infty_third_of_ne {A D : K} (hAD : A ≠ D) (B : K) :
    projCrossRatio (↑A) (↑B) ∞ (↑D) = ((threePointRatio B A D : K) : OnePoint K) := by
  simp [projCrossRatio_infty_third, hAD, threePointRatio_def]

/-- Projective cross-ratio when the fourth argument is `∞`. -/
theorem projCrossRatio_infty_fourth (A B C : K) :
    projCrossRatio (↑A) (↑B) (↑C) ∞ =
      @ite _ (B = C) (Classical.propDecidable _) ∞
        (((B - C)⁻¹ * (A - C) : K) : OnePoint K) :=
  rfl

/-- When `B ≠ C`, `projCrossRatio (↑A) (↑B) (↑C) ∞` equals `(threePointRatio A B C : K)`. -/
theorem projCrossRatio_infty_fourth_of_ne {B C : K} (hBC : B ≠ C) (A : K) :
    projCrossRatio (↑A) (↑B) (↑C) ∞ = ((threePointRatio A B C : K) : OnePoint K) := by
  simp [projCrossRatio_infty_fourth, hBC, threePointRatio_def]

end ProjectiveCrossRatio

section ProjectiveFieldComparison

variable {K : Type*} [Field K]

/-- Over a commutative field `K`, for finite points `A, B, C, D` with `A ≠ D` and `B ≠ C`,
`projCrossRatio` agrees with `OnePoint.projCrossRatio`. -/
theorem projCrossRatio_coe_eq_onePoint_projCrossRatio {A B C D : K} (hAD : A ≠ D) (hBC : B ≠ C) :
    projCrossRatio (A : OnePoint K) B C D = OnePoint.projCrossRatio (A : OnePoint K) B C D := by
  have hAD' : A - D ≠ 0 := sub_ne_zero.mpr hAD
  have hBC' : B - C ≠ 0 := sub_ne_zero.mpr hBC
  rw [projCrossRatio_coe_of_ne hAD hBC, OnePoint.projCrossRatio_coe hAD hBC, crossRatio_def]
  congr 1
  field_simp

/-- Over a commutative field `K`, `projCrossRatio ∞ ↑B ↑C ↑D` agrees with
`OnePoint.projCrossRatio ∞ ↑B ↑C ↑D`. -/
theorem projCrossRatio_infty_first_eq_onePoint_projCrossRatio (B C D : K) :
    projCrossRatio ∞ (B : OnePoint K) C D = OnePoint.projCrossRatio ∞ (B : OnePoint K) C D := by
  classical
  rw [OnePoint.crossRatio_def, OnePoint.equivProjectivization_apply_infinity,
    OnePoint.equivProjectivization_apply_coe, OnePoint.equivProjectivization_apply_coe,
    OnePoint.equivProjectivization_apply_coe]
  by_cases hBC : B = C
  · subst hBC
    rw [projCrossRatio_infty_first]
    simp only [↓reduceIte]
    exact (Projectivization.crossRatio_mk_eq_infty_iff _ _ _ _).mpr (by
      simp [Projectivization.detFinTwo_def]) |>.symm
  · have hden : Projectivization.detFinTwo ![1, 0] ![D, 1] *
        Projectivization.detFinTwo ![B, 1] ![C, 1] ≠ 0 := by
      simp [Projectivization.detFinTwo_def, sub_ne_zero.mpr hBC]
    rw [projCrossRatio_infty_first_of_ne hBC,
      Projectivization.crossRatio_mk_eq_coe_of_ne_zero _ _ _ _ hden]
    simp [Projectivization.detFinTwo_def, div_eq_mul_inv]

/-- Over a commutative field `K`, `projCrossRatio ↑A ∞ ↑C ↑D` agrees with
`OnePoint.projCrossRatio ↑A ∞ ↑C ↑D`. -/
theorem projCrossRatio_infty_second_eq_onePoint_projCrossRatio (A C D : K) :
    projCrossRatio (A : OnePoint K) ∞ C D = OnePoint.projCrossRatio (A : OnePoint K) ∞ C D := by
  classical
  rw [OnePoint.crossRatio_def, OnePoint.equivProjectivization_apply_infinity,
    OnePoint.equivProjectivization_apply_coe, OnePoint.equivProjectivization_apply_coe,
    OnePoint.equivProjectivization_apply_coe]
  by_cases hAD : A = D
  · subst hAD
    rw [projCrossRatio_infty_second]
    simp only [↓reduceIte]
    exact (Projectivization.crossRatio_mk_eq_infty_iff _ _ _ _).mpr (by
      simp [Projectivization.detFinTwo_def]) |>.symm
  · have hden : Projectivization.detFinTwo ![A, 1] ![D, 1] *
        Projectivization.detFinTwo ![1, 0] ![C, 1] ≠ 0 := by
      simp [Projectivization.detFinTwo_def, sub_ne_zero.mpr hAD]
    rw [projCrossRatio_infty_second_of_ne hAD,
      Projectivization.crossRatio_mk_eq_coe_of_ne_zero _ _ _ _ hden, threePointRatio_def]
    have h1 : D - A = -(A - D) := by ring
    have h2 : C - A = -(A - C) := by ring
    simp only [Projectivization.detFinTwo_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_one, mul_zero, sub_zero, h1, h2, inv_neg, neg_mul_neg, div_eq_mul_inv, mul_comm]

/-- Over a commutative field `K`, `projCrossRatio ↑A ↑B ∞ ↑D` agrees with
`OnePoint.projCrossRatio ↑A ↑B ∞ ↑D`. -/
theorem projCrossRatio_infty_third_eq_onePoint_projCrossRatio (A B D : K) :
    projCrossRatio (A : OnePoint K) B ∞ D = OnePoint.projCrossRatio (A : OnePoint K) B ∞ D := by
  classical
  rw [OnePoint.crossRatio_def, OnePoint.equivProjectivization_apply_infinity,
    OnePoint.equivProjectivization_apply_coe, OnePoint.equivProjectivization_apply_coe,
    OnePoint.equivProjectivization_apply_coe]
  by_cases hAD : A = D
  · subst hAD
    rw [projCrossRatio_infty_third]
    simp only [↓reduceIte]
    exact (Projectivization.crossRatio_mk_eq_infty_iff _ _ _ _).mpr (by
      simp [Projectivization.detFinTwo_def]) |>.symm
  · have hden : Projectivization.detFinTwo ![A, 1] ![D, 1] *
        Projectivization.detFinTwo ![B, 1] ![1, 0] ≠ 0 := by
      simp [Projectivization.detFinTwo_def, sub_ne_zero.mpr (Ne.symm hAD)]
    rw [projCrossRatio_infty_third_of_ne hAD,
      Projectivization.crossRatio_mk_eq_coe_of_ne_zero _ _ _ _ hden, threePointRatio_def]
    congr 1
    simp only [Projectivization.detFinTwo_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_one, mul_zero, zero_sub, one_mul]
    have hAD' : A - D ≠ 0 := sub_ne_zero.mpr hAD
    field_simp

/-- Over a commutative field `K`, `projCrossRatio ↑A ↑B ↑C ∞` agrees with
`OnePoint.projCrossRatio ↑A ↑B ↑C ∞`. -/
theorem projCrossRatio_infty_fourth_eq_onePoint_projCrossRatio (A B C : K) :
    projCrossRatio (A : OnePoint K) B C ∞ = OnePoint.projCrossRatio (A : OnePoint K) B C ∞ := by
  classical
  rw [OnePoint.crossRatio_def, OnePoint.equivProjectivization_apply_infinity,
    OnePoint.equivProjectivization_apply_coe, OnePoint.equivProjectivization_apply_coe,
    OnePoint.equivProjectivization_apply_coe]
  by_cases hBC : B = C
  · subst hBC
    rw [projCrossRatio_infty_fourth]
    simp only [↓reduceIte]
    exact (Projectivization.crossRatio_mk_eq_infty_iff _ _ _ _).mpr (by
      simp [Projectivization.detFinTwo_def]) |>.symm
  · have hden : Projectivization.detFinTwo ![A, 1] ![1, 0] *
        Projectivization.detFinTwo ![B, 1] ![C, 1] ≠ 0 := by
      simp [Projectivization.detFinTwo_def, sub_ne_zero.mpr (Ne.symm hBC)]
    rw [projCrossRatio_infty_fourth_of_ne hBC,
      Projectivization.crossRatio_mk_eq_coe_of_ne_zero _ _ _ _ hden, threePointRatio_def]
    congr 1
    simp only [Projectivization.detFinTwo_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_one, mul_zero, zero_sub, one_mul]
    have hBC' : B - C ≠ 0 := sub_ne_zero.mpr hBC
    field_simp

/-- Over a commutative field `K`, for finite points `A, B, C, D` with `B ≠ C`, `B ≠ A`,
`C ≠ A`, and `D ≠ A`, `projCrossRatio ↑A ↑B ↑C ↑D` agrees with `TauCeti`'s
`OnePoint.crossRatio ↑B ↑C ↑A ↑D`. -/
theorem projCrossRatio_coe_eq_tauCeti_crossRatio [DecidableEq K] {A B C D : K}
    (hBC : B ≠ C) (hBA : B ≠ A) (hCA : C ≠ A) (hDA : D ≠ A) :
    projCrossRatio (A : OnePoint K) B C D = OnePoint.crossRatio (B : OnePoint K) C A D := by
  have hAD : A ≠ D := hDA.symm
  have hAD' : A - D ≠ 0 := sub_ne_zero.mpr hAD
  have hBC' : B - C ≠ 0 := sub_ne_zero.mpr hBC
  have hBA' : B - A ≠ 0 := sub_ne_zero.mpr hBA
  rw [projCrossRatio_coe_of_ne hAD hBC, OnePoint.crossRatio_coe hBC hBA hCA hDA, crossRatio_def]
  congr 1
  field_simp
  ring

/-- Over a commutative field `K`, for `B ≠ C`, `projCrossRatio ∞ ↑B ↑C ↑D` agrees with
`TauCeti`'s `OnePoint.crossRatio ↑B ↑C ∞ ↑D`. -/
theorem projCrossRatio_infty_first_eq_tauCeti_crossRatio [DecidableEq K] {B C : K}
    (hBC : B ≠ C) (D : K) :
    projCrossRatio ∞ (B : OnePoint K) C D = OnePoint.crossRatio (B : OnePoint K) C ∞ D := by
  have hBC' : B - C ≠ 0 := sub_ne_zero.mpr hBC
  rw [projCrossRatio_infty_first_of_ne hBC, OnePoint.crossRatio_coe_coe_infty_coe hBC D]
  congr 1
  field_simp
  ring

/-- Over a commutative field `K`, for `B ≠ C`, `B ≠ A`, `C ≠ A`, `projCrossRatio ↑A ↑B ↑C ∞` agrees
with `TauCeti`'s `OnePoint.crossRatio ↑B ↑C ↑A ∞`. -/
theorem projCrossRatio_infty_fourth_eq_tauCeti_crossRatio [DecidableEq K] {A B C : K}
    (hBC : B ≠ C) (hBA : B ≠ A) (hCA : C ≠ A) :
    projCrossRatio (A : OnePoint K) B C ∞ = OnePoint.crossRatio (B : OnePoint K) C A ∞ := by
  have hBC' : B - C ≠ 0 := sub_ne_zero.mpr hBC
  have hBA' : B - A ≠ 0 := sub_ne_zero.mpr hBA
  rw [projCrossRatio_infty_fourth_of_ne hBC,
    OnePoint.crossRatio_coe_coe_coe_infty hBC hBA hCA, threePointRatio_def]
  congr 1
  field_simp
  ring

end ProjectiveFieldComparison

/-! ### Degenerate properties, non-degeneracy, and unique realization -/

section DegeneracyAndExistence

variable {K : Type*} [DivisionRing K]

/-- When `A = B` with `A ≠ D` and `A ≠ C`, `crossRatio A A C D = 1`. -/
theorem crossRatio_self_first_second {A C D : K} (hAD : A ≠ D) (hAC : A ≠ C) :
    crossRatio A A C D = 1 := by
  rw [crossRatio_def, inv_mul_cancel₀ (sub_ne_zero.mpr hAD),
    inv_mul_cancel₀ (sub_ne_zero.mpr hAC), mul_one]

/-- When `A = C`, `crossRatio A B A D = 0`. -/
@[simp]
theorem crossRatio_self_first_third (A B D : K) : crossRatio A B A D = 0 := by
  simp [crossRatio_def]

/-- When `A = D`, the projective cross-ratio `projCrossRatio (↑A) (↑B) (↑C) (↑A)` is `∞`. -/
@[simp]
theorem projCrossRatio_self_first_fourth (A B C : K) :
    projCrossRatio (A : OnePoint K) (B : OnePoint K) (C : OnePoint K) (A : OnePoint K) = ∞ := by
  simp [projCrossRatio_coe]

/-- When `B = C`, the projective cross-ratio `projCrossRatio (↑A) (↑B) (↑B) (↑D)` is `∞`. -/
@[simp]
theorem projCrossRatio_self_second_third (A B D : K) :
    projCrossRatio (A : OnePoint K) (B : OnePoint K) (B : OnePoint K) (D : OnePoint K) = ∞ := by
  simp [projCrossRatio_coe]

/-- When `B = D`, `crossRatio A B C B = 0`. -/
@[simp]
theorem crossRatio_self_second_fourth (A B C : K) : crossRatio A B C B = 0 := by
  simp [crossRatio_def]

/-- When `C = D` with `A ≠ C` and `B ≠ C`, `crossRatio A B C C = 1`. -/
theorem crossRatio_self_third_fourth {A B C : K} (hAC : A ≠ C) (hBC : B ≠ C) :
    crossRatio A B C C = 1 := by
  rw [crossRatio_def, mul_assoc, ← mul_assoc (B - C),
    mul_inv_cancel₀ (sub_ne_zero.mpr hBC), one_mul, inv_mul_cancel₀ (sub_ne_zero.mpr hAC)]

/-- For four points with `A ≠ C`, `A ≠ D`, `B ≠ C`, and `B ≠ D`, `crossRatio A B C D ≠ 0`. -/
theorem crossRatio_ne_zero {A B C D : K}
    (hAC : A ≠ C) (hAD : A ≠ D) (hBC : B ≠ C) (hBD : B ≠ D) :
    crossRatio A B C D ≠ 0 := by
  rw [crossRatio_eq_mul_threePointRatio]
  exact mul_ne_zero (threePointRatio_ne_zero hBD hAD) (threePointRatio_ne_zero hAC hBC)

private lemma threePointRatio_swap_eq_inv_mul_add_one {A B D : K} (hAD : A ≠ D) :
    threePointRatio B A D = (A - D)⁻¹ * (B - A) + 1 := by
  have hsub : B - D = (B - A) + (A - D) := by noncomm_ring
  rw [threePointRatio_def, hsub, mul_add, inv_mul_cancel₀ (sub_ne_zero.mpr hAD)]

/-- When `A ≠ B`, `A ≠ C`, `A ≠ D`, and `C ≠ D`, `crossRatio A B C D ≠ 1`. -/
theorem crossRatio_ne_one {A B C D : K}
    (hAB : A ≠ B) (hAC : A ≠ C) (hAD : A ≠ D) (hCD : C ≠ D) :
    crossRatio A B C D ≠ 1 := by
  intro h1
  rw [crossRatio_eq_mul_threePointRatio] at h1
  have hinv : threePointRatio B A D = (threePointRatio A B C)⁻¹ := eq_inv_of_mul_eq_one_left h1
  rw [inv_threePointRatio, threePointRatio_swap_eq_inv_mul_add_one hAD,
    threePointRatio_swap_eq_inv_mul_add_one hAC] at hinv
  have hmul : (A - D)⁻¹ * (B - A) = (A - C)⁻¹ * (B - A) := add_right_cancel hinv
  have hsub : (A - D)⁻¹ = (A - C)⁻¹ := mul_right_cancel₀ (sub_ne_zero.mpr hAB.symm) hmul
  exact hCD (sub_right_inj.mp (inv_injective hsub)).symm

/-- When `A ≠ B`, `A ≠ C`, `A ≠ D`, and `B ≠ C`, `crossRatio A B C D ≠ threePointRatio A B C`. -/
theorem crossRatio_ne_threePointRatio {A B C D : K}
    (hAB : A ≠ B) (hAC : A ≠ C) (hAD : A ≠ D) (hBC : B ≠ C) :
    crossRatio A B C D ≠ threePointRatio A B C := by
  intro h
  have hABC : threePointRatio A B C ≠ 0 := threePointRatio_ne_zero hAC hBC
  have hmul : threePointRatio B A D * threePointRatio A B C = 1 * threePointRatio A B C := by
    rw [← crossRatio_eq_mul_threePointRatio, h, one_mul]
  have hBA : B = A := (threePointRatio_eq_one_iff hAD).mp (mul_right_cancel₀ hABC hmul)
  exact hAB hBA.symm

/-- Injectivity of `D ↦ crossRatio A B C D` for `D ≠ A` when `A, B, C` are pairwise distinct. -/
theorem crossRatio_right_injective {A B C D D' : K}
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C) (hAD : A ≠ D) (hAD' : A ≠ D')
    (h : crossRatio A B C D = crossRatio A B C D') :
    D = D' := by
  have hABC : threePointRatio A B C ≠ 0 := threePointRatio_ne_zero hAC hBC
  rw [crossRatio_eq_mul_threePointRatio, crossRatio_eq_mul_threePointRatio] at h
  have hratio : threePointRatio B A D = threePointRatio B A D' := mul_right_cancel₀ hABC h
  rw [threePointRatio_swap_eq_inv_mul_add_one hAD,
    threePointRatio_swap_eq_inv_mul_add_one hAD'] at hratio
  have hmul : (A - D)⁻¹ * (B - A) = (A - D')⁻¹ * (B - A) := add_right_cancel hratio
  have hinv : (A - D)⁻¹ = (A - D')⁻¹ := mul_right_cancel₀ (sub_ne_zero.mpr hAB.symm) hmul
  exact sub_right_inj.mp (inv_injective hinv)

/-- For distinct `A, B, C : K` and `R : K` with `R ≠ 0`, `R ≠ 1`, and
`R ≠ threePointRatio A B C`, there exists a unique `D : K` distinct from `A, B, C` such that
`crossRatio A B C D = R`. -/
theorem existsUnique_crossRatio_eq {A B C R : K}
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C)
    (hR0 : R ≠ 0) (hR1 : R ≠ 1) (hR : R ≠ threePointRatio A B C) :
    ∃! D : K, (D ≠ A ∧ D ≠ B ∧ D ≠ C) ∧ crossRatio A B C D = R := by
  have hABC : threePointRatio A B C ≠ 0 := threePointRatio_ne_zero hAC hBC
  let Q : K := R * (threePointRatio A B C)⁻¹
  have hQ0 : Q ≠ 0 := mul_ne_zero hR0 (inv_ne_zero hABC)
  have hQ1 : Q ≠ 1 := by
    intro hQ
    apply hR
    calc
      R = Q * threePointRatio A B C := by
        simp only [Q, mul_assoc, inv_mul_cancel₀ hABC, mul_one]
      _ = threePointRatio A B C := by rw [hQ, one_mul]
  have hQ1' : Q - 1 ≠ 0 := sub_ne_zero.mpr hQ1
  let D : K := A - (B - A) * (Q - 1)⁻¹
  have hAD_sub : A - D = (B - A) * (Q - 1)⁻¹ := by
    simp only [D]
    noncomm_ring
  have hDA : D ≠ A := by
    intro h
    have h0 : (B - A) * (Q - 1)⁻¹ = 0 := by
      rw [← hAD_sub, h, sub_self]
    rcases mul_eq_zero.mp h0 with h1 | h2
    · exact hAB (sub_eq_zero.mp h1).symm
    · exact inv_ne_zero hQ1' h2
  have hBD_sub : B - D = (B - A) * (Q * (Q - 1)⁻¹) := by
    have h1 : (Q - 1) + 1 = Q := sub_add_cancel Q 1
    calc
      B - D = (B - A) + (A - D) := by noncomm_ring
      _ = (B - A) * 1 + (B - A) * (Q - 1)⁻¹ := by rw [mul_one, hAD_sub]
      _ = (B - A) * (((Q - 1) * (Q - 1)⁻¹) + (Q - 1)⁻¹) := by
        rw [mul_inv_cancel₀ hQ1', mul_add]
      _ = (B - A) * (((Q - 1) + 1) * (Q - 1)⁻¹) := by rw [add_mul, one_mul]
      _ = (B - A) * (Q * (Q - 1)⁻¹) := by rw [h1]
  have hDB : D ≠ B := by
    intro h
    have h0 : (B - A) * (Q * (Q - 1)⁻¹) = 0 := by
      rw [← hBD_sub, h, sub_self]
    rcases mul_eq_zero.mp h0 with h1 | h2
    · exact hAB (sub_eq_zero.mp h1).symm
    · exact mul_ne_zero hQ0 (inv_ne_zero hQ1') h2
  have hcomm : (Q - 1) * Q = Q * (Q - 1) := by noncomm_ring
  have hratio : threePointRatio B A D = Q := by
    calc
      threePointRatio B A D = (A - D)⁻¹ * (B - D) := rfl
      _ = ((Q - 1) * (B - A)⁻¹) * ((B - A) * (Q * (Q - 1)⁻¹)) := by
        rw [hAD_sub, hBD_sub, mul_inv_rev, inv_inv]
      _ = (Q - 1) * ((B - A)⁻¹ * (B - A)) * (Q * (Q - 1)⁻¹) := by
        rw [mul_assoc (Q - 1) (B - A)⁻¹ ((B - A) * (Q * (Q - 1)⁻¹)),
          ← mul_assoc (B - A)⁻¹ (B - A) (Q * (Q - 1)⁻¹), ← mul_assoc]
      _ = ((Q - 1) * Q) * (Q - 1)⁻¹ := by
        rw [inv_mul_cancel₀ (sub_ne_zero.mpr hAB.symm), mul_one, ← mul_assoc]
      _ = Q * ((Q - 1) * (Q - 1)⁻¹) := by rw [hcomm, mul_assoc]
      _ = Q := by rw [mul_inv_cancel₀ hQ1', mul_one]
  have hcr : crossRatio A B C D = R := by
    rw [crossRatio_eq_mul_threePointRatio, hratio]
    simp only [Q, mul_assoc, inv_mul_cancel₀ hABC, mul_one]
  have hDC : D ≠ C := by
    intro h
    apply hR1
    rw [← hcr, h, crossRatio_self_third_fourth hAC hBC]
  refine ⟨D, ⟨⟨hDA, hDB, hDC⟩, hcr⟩, ?_⟩
  rintro D' ⟨⟨hD'A, _, _⟩, hcr'⟩
  exact crossRatio_right_injective hAB hAC hBC hD'A.symm hDA.symm (hcr'.trans hcr.symm)

/-- For distinct `A, B, C : K` and `R : K` with `R ≠ 0` and `R ≠ 1`, there exists a unique
`d : OnePoint K` distinct from `↑A, ↑B, ↑C` such that `projCrossRatio ↑A ↑B ↑C d = ↑R`
(namely `d = ∞` when `R = threePointRatio A B C`, and `d = ↑D` otherwise). -/
theorem existsUnique_projCrossRatio_eq {A B C R : K}
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C) (hR0 : R ≠ 0) (hR1 : R ≠ 1) :
    ∃! d : OnePoint K, (d ≠ ↑A ∧ d ≠ ↑B ∧ d ≠ ↑C) ∧ projCrossRatio ↑A ↑B ↑C d = ↑R := by
  by_cases hR : R = threePointRatio A B C
  · refine ⟨∞, ⟨⟨OnePoint.infty_ne_coe A, OnePoint.infty_ne_coe B,
      OnePoint.infty_ne_coe C⟩, ?_⟩, ?_⟩
    · rw [projCrossRatio_infty_fourth_of_ne hBC, hR]
    · rintro d ⟨⟨hdA, _, _⟩, hd⟩
      induction d using OnePoint.rec with
      | infty => rfl
      | coe D =>
        exfalso
        have hDA : D ≠ A := fun h ↦ hdA (by rw [h])
        rw [projCrossRatio_coe_of_ne hDA.symm hBC, OnePoint.coe_eq_coe, hR] at hd
        exact crossRatio_ne_threePointRatio hAB hAC hDA.symm hBC hd
  · obtain ⟨D, ⟨⟨hDA, hDB, hDC⟩, hcr⟩, huniq⟩ :=
      existsUnique_crossRatio_eq hAB hAC hBC hR0 hR1 hR
    refine ⟨↑D, ⟨⟨OnePoint.coe_eq_coe.not.mpr hDA, OnePoint.coe_eq_coe.not.mpr hDB,
      OnePoint.coe_eq_coe.not.mpr hDC⟩, ?_⟩, ?_⟩
    · rw [projCrossRatio_coe_of_ne hDA.symm hBC, hcr]
    · rintro d ⟨⟨hdA, hdB, hdC⟩, hd⟩
      induction d using OnePoint.rec with
      | infty =>
        exfalso
        rw [projCrossRatio_infty_fourth_of_ne hBC, OnePoint.coe_eq_coe] at hd
        exact hR hd.symm
      | coe D' =>
        have hD'A : D' ≠ A := fun h ↦ hdA (by rw [h])
        have hD'B : D' ≠ B := fun h ↦ hdB (by rw [h])
        have hD'C : D' ≠ C := fun h ↦ hdC (by rw [h])
        rw [projCrossRatio_coe_of_ne hD'A.symm hBC, OnePoint.coe_eq_coe] at hd
        exact congrArg _ (huniq D' ⟨⟨hD'A, hD'B, hD'C⟩, hd⟩)

end DegeneracyAndExistence

end Papers.arxiv_2209_14241
