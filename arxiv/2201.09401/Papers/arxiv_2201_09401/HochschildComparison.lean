module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Magnus Hellstrøm-Finnsen, "Hochschild
   Cohomology, Monoid Objects and Monoidal Categories", arXiv:2201.09401v1,
   https://arxiv.org/abs/2201.09401, DOI: https://doi.org/10.1007/s41980-020-00443-0. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Papers.arxiv_2201_09401.HochschildCochainComplex
public import Papers.arxiv_2201_09401.HochschildCosimplicial

/-!
# Comparison of the Hochschild Cosimplicial Object and Cochain Complex

Formalization of Theorem 3.8 (`lines 1709–1722`) of Magnus Hellstrøm-Finnsen,
*Hochschild Cohomology, Monoid Objects and Monoidal Categories* (`arXiv:2201.09401v1`,
`hochschild_bims_jul_rev_submission.tex`), built on top of
`HochschildCochainComplex.lean` and `HochschildCosimplicial.lean`.

All declarations reside in `namespace Papers.arxiv_2201_09401`.

## Main declarations

- **Coface and differential comparison (`lines 1709–1720`)**:
  - `Papers.arxiv_2201_09401.hochschildCosimplicialCoface_eq_hochschildCoface`: identification of
    the cosimplicial cofaces `hochschildCosimplicialCoface` with `hochschildCoface`.
  - `Papers.arxiv_2201_09401.alternatingCofaceMapComplex_hochschildCosimplicialObject_d_eq_sum`,
    `Papers.arxiv_2201_09401.alternatingCofaceMapComplex_hochschildCosimplicialObject_d_zero`,
    `Papers.arxiv_2201_09401.alternatingCofaceMapComplex_hochschildCosimplicialObject_d`:
    identification of the differentials of the alternating coface map complex of
    `hochschildCosimplicialObject` with `hochschildNatDiff` and the explicit degree-`0` and
    degree-`n` alternating-sum formulas.
  - `Papers.arxiv_2201_09401.hochschildAlternatingNatIso`: explicit isomorphism of `ℕ`-indexed
    cochain complexes between the alternating coface map complex of `hochschildCosimplicialObject`
    and `hochschildNatCochainComplex`.
- **Zero-extension to `ℤ` and comparison theorem (Theorem 3.8, `lines 1711–1722`)**:
  - `Papers.arxiv_2201_09401.hochschildCosimplicialComplex`: extension of the alternating coface
    map complex of `hochschildCosimplicialObject` by `0` in negative degrees via
    `ComplexShape.embeddingUpNat`.
  - `Papers.arxiv_2201_09401.isZero_hochschildCosimplicialComplex_X_of_neg`,
    `Papers.arxiv_2201_09401.hochschildCosimplicialComplex_d_of_neg`,
    `Papers.arxiv_2201_09401.hochschildCosimplicialComplex_d_zero`,
    `Papers.arxiv_2201_09401.hochschildCosimplicialComplex_d_ofNat`: explicit piecewise formulas
    for objects and differentials on `hochschildCosimplicialComplex`.
  - `Papers.arxiv_2201_09401.hochschildCosimplicialComplexIso`: canonical isomorphism
    `hochschildCosimplicialComplex M X ≅ hochschildCochainComplex M X`.
  - `Papers.arxiv_2201_09401.hochschildCosimplicialComplexNatIso`: naturality of the comparison
    isomorphism in `X : Bimod M M`.
  - `Papers.arxiv_2201_09401.hochschildCosimplicialCohomologyIso`,
    `Papers.arxiv_2201_09401.hochschildCosimplicialCohomologyNatIso`,
    `Papers.arxiv_2201_09401.hochschildAlternatingNatHomologyIso`,
    `Papers.arxiv_2201_09401.isZero_hochschildCosimplicialComplex_homology_of_neg`: induced
    isomorphisms on cohomology groups, naturality, and negative-degree vanishing.
- **Non-degenerate `ModuleCat ℤ` witness**:
  - `Papers.arxiv_2201_09401.matrixTwoInt_comparison_witness`: transport of nontriviality in
    degree `0` on `Matrix (Fin 2) (Fin 2) ℤ` across the comparison isomorphism.

## Source correspondence

- `hochschild_bims_jul_rev_submission.tex`, Section 3:
  - Comparison theorem (Theorem 3.8, `lines 1709–1722`):
    `Papers.arxiv_2201_09401.hochschildCosimplicialCoface_eq_hochschildCoface`,
    `Papers.arxiv_2201_09401.alternatingCofaceMapComplex_hochschildCosimplicialObject_d_zero`,
    `Papers.arxiv_2201_09401.alternatingCofaceMapComplex_hochschildCosimplicialObject_d`,
    `Papers.arxiv_2201_09401.hochschildAlternatingNatIso`,
    `Papers.arxiv_2201_09401.hochschildCosimplicialComplex`,
    `Papers.arxiv_2201_09401.isZero_hochschildCosimplicialComplex_X_of_neg`,
    `Papers.arxiv_2201_09401.hochschildCosimplicialComplex_d_of_neg`,
    `Papers.arxiv_2201_09401.hochschildCosimplicialComplex_d_zero`,
    `Papers.arxiv_2201_09401.hochschildCosimplicialComplex_d_ofNat`,
    `Papers.arxiv_2201_09401.hochschildCosimplicialComplexIso`,
    `Papers.arxiv_2201_09401.hochschildCosimplicialComplexNatIso`,
    `Papers.arxiv_2201_09401.hochschildCosimplicialCohomologyIso`, and
    `Papers.arxiv_2201_09401.hochschildAlternatingNatHomologyIso`.
-/

public section

universe v u

namespace Papers.arxiv_2201_09401

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory MonObj
open scoped ZeroObject

section CofaceComparison

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C]

/-- The coface morphisms `hochschildCosimplicialCoface` of the Hochschild cosimplicial object
agree with the coface operators `hochschildCoface` of the Hochschild cochain complex. -/
theorem hochschildCosimplicialCoface_eq_hochschildCoface (M : Mon C) (X : Bimod M M)
    (n : ℕ) (i : Fin (n + 2)) :
    hochschildCosimplicialCoface M X n i = hochschildCoface M X n i := by
  ext f
  cases n with
  | zero =>
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · rw [hochschildCosimplicialCoface_zero_zero]
      exact (hochschildCoface_zero_zero M X f).symm
    · obtain rfl : j = 0 := Fin.eq_zero j
      have h1 : (0 : Fin 1).succ = 1 := rfl
      rw [h1, hochschildCosimplicialCoface_zero_one]
      exact (hochschildCoface_zero_one M X f).symm
  | succ k =>
    refine Fin.cases ?_ (Fin.lastCases ?_ fun r ↦ ?_) i
    · rw [hochschildCosimplicialCoface_succ_zero]
      exact (hochschildCoface_succ_zero M X k f).symm
    · have hl : (Fin.last (k + 1)).succ = Fin.last (k + 2) := rfl
      rw [hl, hochschildCosimplicialCoface_succ_last]
      exact (hochschildCoface_succ_last M X k f).symm
    · rw [hochschildCosimplicialCoface_succ_inner]
      exact (hochschildCoface_succ_inner M X k r f).symm

/-- Degree-`n` cochain group of the alternating coface map complex of
`hochschildCosimplicialObject M X` equals `(hochschildNatCochainComplex M X).X n`. -/
theorem alternatingCofaceMapComplex_hochschildCosimplicialObject_X_eq_nat
    (M : Mon C) (X : Bimod M M) (n : ℕ) :
    ((AlgebraicTopology.alternatingCofaceMapComplex AddCommGrpCat.{v}).obj
        (hochschildCosimplicialObject M X)).X n =
      (hochschildNatCochainComplex M X).X n :=
  rfl

/-- Degree-`n` cochain group of the alternating coface map complex of
`hochschildCosimplicialObject M X` equals `(hochschildCochainComplex M X).X (n : ℤ)`. -/
theorem alternatingCofaceMapComplex_hochschildCosimplicialObject_X_eq_cochain
    (M : Mon C) (X : Bimod M M) (n : ℕ) :
    ((AlgebraicTopology.alternatingCofaceMapComplex AddCommGrpCat.{v}).obj
        (hochschildCosimplicialObject M X)).X n =
      (hochschildCochainComplex M X).X (n : ℤ) :=
  rfl

/-- Degree-`n` differential of the alternating coface map complex of `hochschildCosimplicialObject`
expressed explicitly as the alternating sum of the coface maps (`line 1718`). -/
theorem alternatingCofaceMapComplex_hochschildCosimplicialObject_d_eq_sum
    (M : Mon C) (X : Bimod M M) (n : ℕ) :
    ((AlgebraicTopology.alternatingCofaceMapComplex AddCommGrpCat.{v}).obj
        (hochschildCosimplicialObject M X)).d n (n + 1) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • (hochschildCosimplicialObject M X).δ i := by
  dsimp only [AlgebraicTopology.alternatingCofaceMapComplex,
    AlgebraicTopology.AlternatingCofaceMapComplex.obj,
    AlgebraicTopology.AlternatingCofaceMapComplex.objD]
  exact CochainComplex.of_d _ _ n

/-- Degree-`0` differential of the alternating coface map complex of `hochschildCosimplicialObject`,
matching `d^0 = δ^0 - δ^1` (`line 1717`). -/
theorem alternatingCofaceMapComplex_hochschildCosimplicialObject_d_zero
    (M : Mon C) (X : Bimod M M) :
    ((AlgebraicTopology.alternatingCofaceMapComplex AddCommGrpCat.{v}).obj
        (hochschildCosimplicialObject M X)).d 0 1 =
      (hochschildCosimplicialObject M X).δ (0 : Fin 2) -
        (hochschildCosimplicialObject M X).δ (1 : Fin 2) := by
  refine (alternatingCofaceMapComplex_hochschildCosimplicialObject_d_eq_sum M X 0).trans ?_
  rw [Fin.sum_univ_two, Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one,
    neg_smul, one_smul, sub_eq_add_neg]

/-- The degree-`n` differential of the alternating coface map complex of
`hochschildCosimplicialObject M X` equals `hochschildNatDiff M X n`. -/
theorem alternatingCofaceMapComplex_hochschildCosimplicialObject_d
    (M : Mon C) (X : Bimod M M) (n : ℕ) :
    ((AlgebraicTopology.alternatingCofaceMapComplex AddCommGrpCat.{v}).obj
        (hochschildCosimplicialObject M X)).d n (n + 1) =
      hochschildNatDiff M X n := by
  refine (alternatingCofaceMapComplex_hochschildCosimplicialObject_d_eq_sum M X n).trans ?_
  ext f
  let f₀ : hochschildObj M X n := f
  let evalHom :
      ((hochschildCosimplicialObject M X).obj ⟨n⟩ ⟶
          (hochschildCosimplicialObject M X).obj ⟨n + 1⟩) →+
        hochschildObj M X (n + 1) :=
    AddMonoidHom.mk' (fun φ ↦ φ f) fun _ _ ↦ rfl
  change evalHom
      (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • (hochschildCosimplicialObject M X).δ i) =
    hochschildNatDiff M X n f₀
  rw [map_sum evalHom, hochschildNatDiff_apply M X n f₀]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change ((-1 : ℤ) ^ (i : ℕ) • (hochschildCosimplicialObject M X).δ i).hom f =
    (-1 : ℤ) ^ (i : ℕ) • hochschildCoface M X n i f₀
  rw [AddCommGrpCat.hom_zsmul, AddMonoidHom.zsmul_apply]
  congr 1
  change ((hochschildCosimplicialObject M X).δ i) f = (hochschildCoface M X n i) f₀
  rw [hochschildCosimplicialObject_δ, hochschildCosimplicialCoface_eq_hochschildCoface]
  rfl

/-- Explicit isomorphism of `ℕ`-indexed cochain complexes between the alternating coface map
complex of `hochschildCosimplicialObject M X` and `hochschildNatCochainComplex M X`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def hochschildAlternatingNatIso (M : Mon C) (X : Bimod M M) :
    (AlgebraicTopology.alternatingCofaceMapComplex AddCommGrpCat.{v}).obj
        (hochschildCosimplicialObject M X) ≅
      hochschildNatCochainComplex M X :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ eqToIso (alternatingCofaceMapComplex_hochschildCosimplicialObject_X_eq_nat M X n))
    (fun i j hij ↦ by
      have hj : i + 1 = j := hij
      subst hj
      dsimp only [eqToIso]
      have hcomm : hochschildNatDiff M X i =
          ((AlgebraicTopology.alternatingCofaceMapComplex AddCommGrpCat.{v}).obj
            (hochschildCosimplicialObject M X)).d i (i + 1) :=
        (alternatingCofaceMapComplex_hochschildCosimplicialObject_d M X i).symm
      rw [hochschildNatCochainComplex_d]
      exact (Category.id_comp _).trans (hcomm.trans (Category.comp_id _).symm))

@[simp]
theorem hochschildAlternatingNatIso_hom_f (M : Mon C) (X : Bimod M M) (n : ℕ) :
    (hochschildAlternatingNatIso M X).hom.f n =
      eqToHom (alternatingCofaceMapComplex_hochschildCosimplicialObject_X_eq_nat M X n) :=
  rfl

@[simp]
theorem hochschildAlternatingNatIso_inv_f (M : Mon C) (X : Bimod M M) (n : ℕ) :
    (hochschildAlternatingNatIso M X).inv.f n =
      eqToHom (alternatingCofaceMapComplex_hochschildCosimplicialObject_X_eq_nat M X n).symm :=
  rfl

end CofaceComparison

section Comparison

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C]

/-- The `ℤ`-indexed cochain complex obtained by extending the alternating coface map complex of
`hochschildCosimplicialObject M X` by `0` in negative degrees (Theorem 3.8,
`lines 1712–1720`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def hochschildCosimplicialComplex (M : Mon C) (X : Bimod M M) :
    CochainComplex AddCommGrpCat.{v} ℤ :=
  ((AlgebraicTopology.alternatingCofaceMapComplex AddCommGrpCat.{v}).obj
    (hochschildCosimplicialObject M X)).extend ComplexShape.embeddingUpNat

/-- In strictly negative degrees `i < 0`, the cochain group of `hochschildCosimplicialComplex` is
zero (`line 1712`). -/
theorem isZero_hochschildCosimplicialComplex_X_of_neg (M : Mon C) (X : Bimod M M)
    {i : ℤ} (hi : i < 0) :
    IsZero ((hochschildCosimplicialComplex M X).X i) :=
  HomologicalComplex.isZero_extend_X _ ComplexShape.embeddingUpNat i
    (fun m hm ↦ by
      have hm' : (m : ℤ) = i := hm
      omega)

/-- In strictly negative degrees `i < 0`, the differential of `hochschildCosimplicialComplex` is
zero (`line 1716`). -/
@[simp]
theorem hochschildCosimplicialComplex_d_of_neg (M : Mon C) (X : Bimod M M)
    {i j : ℤ} (hi : i < 0) :
    (hochschildCosimplicialComplex M X).d i j = 0 :=
  (isZero_hochschildCosimplicialComplex_X_of_neg M X hi).eq_of_src _ _

/-- In degree `0`, the differential of `hochschildCosimplicialComplex` equals `δ^0 - δ^1`
conjugated by `extendXIso` (`line 1717`). -/
theorem hochschildCosimplicialComplex_d_zero (M : Mon C) (X : Bimod M M) :
    (hochschildCosimplicialComplex M X).d 0 1 =
      (((AlgebraicTopology.alternatingCofaceMapComplex AddCommGrpCat.{v}).obj
          (hochschildCosimplicialObject M X)).extendXIso
          ComplexShape.embeddingUpNat (by simp)).hom ≫
        ((hochschildCosimplicialObject M X).δ (0 : Fin 2) -
          (hochschildCosimplicialObject M X).δ (1 : Fin 2)) ≫
        (((AlgebraicTopology.alternatingCofaceMapComplex AddCommGrpCat.{v}).obj
          (hochschildCosimplicialObject M X)).extendXIso
          ComplexShape.embeddingUpNat (by simp)).inv := by
  refine (HomologicalComplex.extend_d_eq _ ComplexShape.embeddingUpNat
    (i := 0) (j := 1) (by simp) (by simp)).trans ?_
  refine congrArg (_ ≫ ·) (congrArg (· ≫ _) ?_)
  exact alternatingCofaceMapComplex_hochschildCosimplicialObject_d_zero M X

/-- In non-negative degree `n : ℕ`, the differential of `hochschildCosimplicialComplex` equals the
alternating sum `∑ i : Fin (n + 2), (-1)^i • δ^i` conjugated by `extendXIso` (`line 1718`). -/
theorem hochschildCosimplicialComplex_d_ofNat (M : Mon C) (X : Bimod M M) (n : ℕ) :
    (hochschildCosimplicialComplex M X).d (n : ℤ) ((n : ℤ) + 1) =
      (((AlgebraicTopology.alternatingCofaceMapComplex AddCommGrpCat.{v}).obj
          (hochschildCosimplicialObject M X)).extendXIso
          ComplexShape.embeddingUpNat (by simp)).hom ≫
        (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • (hochschildCosimplicialObject M X).δ i) ≫
        (((AlgebraicTopology.alternatingCofaceMapComplex AddCommGrpCat.{v}).obj
          (hochschildCosimplicialObject M X)).extendXIso
          ComplexShape.embeddingUpNat (by simp)).inv := by
  refine (HomologicalComplex.extend_d_eq _ ComplexShape.embeddingUpNat
    (i := n) (j := n + 1) (by simp) (by simp)).trans ?_
  refine congrArg (_ ≫ ·) (congrArg (· ≫ _) ?_)
  exact alternatingCofaceMapComplex_hochschildCosimplicialObject_d_eq_sum M X n

/-- Comparison isomorphism (Theorem 3.8, `lines 1709–1722`) identifying the extended
alternating coface map complex of `hochschildCosimplicialObject M X` with
`hochschildCochainComplex M X`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def hochschildCosimplicialComplexIso (M : Mon C) (X : Bimod M M) :
    hochschildCosimplicialComplex M X ≅ hochschildCochainComplex M X :=
  ((ComplexShape.embeddingUpNat.extendFunctor AddCommGrpCat.{v}).mapIso
    (hochschildAlternatingNatIso M X)).trans (hochschildCochainComplexIsoExtend M X).symm

private lemma hochschildCochainComplex_X_eq_nat (M : Mon C) (X : Bimod M M) (n : ℕ) :
    (hochschildCochainComplex M X).X (n : ℤ) = (hochschildNatCochainComplex M X).X n :=
  (hochschildCochainComplex_X_natCast M X n).trans (hochschildNatCochainComplex_X M X n).symm

private lemma hochschildCochainComplexIsoExtend_inv_f_natCast (M : Mon C) (X : Bimod M M)
    (n : ℕ) :
    (hochschildCochainComplexIsoExtend M X).inv.f (n : ℤ) =
      ((hochschildNatCochainComplex M X).extendXIso
        ComplexShape.embeddingUpNat (ComplexShape.embeddingUpNat_f n)).hom ≫
        eqToHom (hochschildCochainComplex_X_eq_nat M X n).symm := by
  have hX : (hochschildCochainComplex M X).X (Int.ofNat n) =
      (hochschildNatCochainComplex M X).X n :=
    (hochschildCochainComplex_X_ofNat M X n).trans (hochschildNatCochainComplex_X M X n).symm
  change ((hochschildNatCochainComplex M X).extendXIso
      ComplexShape.embeddingUpNat (Int.ofNat_eq_natCast n).symm).hom ≫
      eqToHom hX.symm = _
  rfl

private lemma hochschildCochainComplexIsoExtend_hom_f_natCast (M : Mon C) (X : Bimod M M)
    (n : ℕ) :
    (hochschildCochainComplexIsoExtend M X).hom.f (n : ℤ) =
      eqToHom (hochschildCochainComplex_X_eq_nat M X n) ≫
        ((hochschildNatCochainComplex M X).extendXIso
          ComplexShape.embeddingUpNat (ComplexShape.embeddingUpNat_f n)).inv := by
  have hX : (hochschildCochainComplex M X).X (Int.ofNat n) =
      (hochschildNatCochainComplex M X).X n :=
    (hochschildCochainComplex_X_ofNat M X n).trans (hochschildNatCochainComplex_X M X n).symm
  change eqToHom hX ≫ ((hochschildNatCochainComplex M X).extendXIso
      ComplexShape.embeddingUpNat (Int.ofNat_eq_natCast n).symm).inv = _
  rfl

@[simp]
theorem hochschildCosimplicialComplexIso_hom_f_natCast (M : Mon C) (X : Bimod M M) (n : ℕ) :
    (hochschildCosimplicialComplexIso M X).hom.f (n : ℤ) =
      (((AlgebraicTopology.alternatingCofaceMapComplex AddCommGrpCat.{v}).obj
          (hochschildCosimplicialObject M X)).extendXIso
        ComplexShape.embeddingUpNat (ComplexShape.embeddingUpNat_f n)).hom ≫
        eqToHom (alternatingCofaceMapComplex_hochschildCosimplicialObject_X_eq_cochain M X n) := by
  change (HomologicalComplex.extendMap (hochschildAlternatingNatIso M X).hom
      ComplexShape.embeddingUpNat).f (n : ℤ) ≫
    (hochschildCochainComplexIsoExtend M X).inv.f (n : ℤ) = _
  rw [HomologicalComplex.extendMap_f _ ComplexShape.embeddingUpNat
      (ComplexShape.embeddingUpNat_f n),
    hochschildAlternatingNatIso_hom_f, hochschildCochainComplexIsoExtend_inv_f_natCast]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, eqToHom_trans]

@[simp]
theorem hochschildCosimplicialComplexIso_inv_f_natCast (M : Mon C) (X : Bimod M M) (n : ℕ) :
    (hochschildCosimplicialComplexIso M X).inv.f (n : ℤ) =
      eqToHom (alternatingCofaceMapComplex_hochschildCosimplicialObject_X_eq_cochain M X n).symm ≫
        (((AlgebraicTopology.alternatingCofaceMapComplex AddCommGrpCat.{v}).obj
            (hochschildCosimplicialObject M X)).extendXIso
          ComplexShape.embeddingUpNat (ComplexShape.embeddingUpNat_f n)).inv := by
  change (hochschildCochainComplexIsoExtend M X).hom.f (n : ℤ) ≫
    (HomologicalComplex.extendMap (hochschildAlternatingNatIso M X).inv
      ComplexShape.embeddingUpNat).f (n : ℤ) = _
  rw [HomologicalComplex.extendMap_f _ ComplexShape.embeddingUpNat
      (ComplexShape.embeddingUpNat_f n),
    hochschildAlternatingNatIso_inv_f, hochschildCochainComplexIsoExtend_hom_f_natCast]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, eqToHom_trans_assoc]

@[simp]
theorem hochschildCosimplicialComplexIso_hom_f_of_neg (M : Mon C) (X : Bimod M M)
    {i : ℤ} (hi : i < 0) :
    (hochschildCosimplicialComplexIso M X).hom.f i = 0 :=
  (isZero_hochschildCosimplicialComplex_X_of_neg M X hi).eq_of_src _ _

@[simp]
theorem hochschildCosimplicialComplexIso_inv_f_of_neg (M : Mon C) (X : Bimod M M)
    {i : ℤ} (hi : i < 0) :
    (hochschildCosimplicialComplexIso M X).inv.f i = 0 :=
  (isZero_hochschildCosimplicialComplex_X_of_neg M X hi).eq_of_tgt _ _

/-- Naturality of the comparison isomorphism Theorem 3.8 in the bimodule `X : Bimod M M`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def hochschildCosimplicialComplexNatIso (M : Mon C) :
    hochschildCosimplicialFunctor M ⋙
        AlgebraicTopology.alternatingCofaceMapComplex AddCommGrpCat.{v} ⋙
        ComplexShape.embeddingUpNat.extendFunctor AddCommGrpCat.{v} ≅
      hochschildCochainComplexFunctor M :=
  NatIso.ofComponents (fun X ↦ hochschildCosimplicialComplexIso M X) fun {X Y} φ ↦ by
    refine HomologicalComplex.hom_ext _ _ fun i ↦ ?_
    cases i with
    | negSucc m =>
      exact (isZero_hochschildCosimplicialComplex_X_of_neg M X (Int.negSucc_lt_zero m)).eq_of_src
        _ _
    | ofNat n =>
      rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f]
      change (HomologicalComplex.extendMap
          ((AlgebraicTopology.alternatingCofaceMapComplex AddCommGrpCat.{v}).map
            (hochschildCosimplicialMap M φ))
          ComplexShape.embeddingUpNat).f (n : ℤ) ≫
          (hochschildCosimplicialComplexIso M Y).hom.f (n : ℤ) =
        (hochschildCosimplicialComplexIso M X).hom.f (n : ℤ) ≫
          (hochschildCochainComplexMap M φ).f (n : ℤ)
      rw [HomologicalComplex.extendMap_f _ ComplexShape.embeddingUpNat
          (ComplexShape.embeddingUpNat_f n),
        hochschildCosimplicialComplexIso_hom_f_natCast,
        hochschildCosimplicialComplexIso_hom_f_natCast,
        hochschildCochainComplexMap_f_natCast,
        Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
      refine congrArg (_ ≫ ·) ?_
      have hcomm : ((AlgebraicTopology.alternatingCofaceMapComplex AddCommGrpCat.{v}).map
          (hochschildCosimplicialMap M φ)).f n = hochschildObjMap M φ n := rfl
      exact (Category.comp_id _).trans (hcomm.trans (Category.id_comp _).symm)

@[simp]
theorem hochschildCosimplicialComplexNatIso_hom_app (M : Mon C) (X : Bimod M M) :
    (hochschildCosimplicialComplexNatIso M).hom.app X =
      (hochschildCosimplicialComplexIso M X).hom :=
  rfl

@[simp]
theorem hochschildCosimplicialComplexNatIso_inv_app (M : Mon C) (X : Bimod M M) :
    (hochschildCosimplicialComplexNatIso M).inv.app X =
      (hochschildCosimplicialComplexIso M X).inv :=
  rfl

/-- Homology of `hochschildCosimplicialComplex M X` vanishes in strictly negative degrees
(`i < 0`). -/
theorem isZero_hochschildCosimplicialComplex_homology_of_neg (M : Mon C) (X : Bimod M M)
    {i : ℤ} (hi : i < 0) :
    IsZero ((hochschildCosimplicialComplex M X).homology i) :=
  (HomologicalComplex.ExactAt.of_isZero
    (isZero_hochschildCosimplicialComplex_X_of_neg M X hi)).isZero_homology

/-- Isomorphism on degree-`k` cohomology (`k : ℤ`) induced by `hochschildCosimplicialComplexIso`
(Theorem 3.8). -/
@[expose, nolint defsWithUnderscore]
noncomputable def hochschildCosimplicialCohomologyIso (M : Mon C) (X : Bimod M M)
    (k : ℤ) :
    (hochschildCosimplicialComplex M X).homology k ≅ hochschildCohomology M X k :=
  HomologicalComplex.homologyMapIso (hochschildCosimplicialComplexIso M X) k

/-- Naturality of `hochschildCosimplicialCohomologyIso` in `X : Bimod M M`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def hochschildCosimplicialCohomologyNatIso (M : Mon C) (k : ℤ) :
    hochschildCosimplicialFunctor M ⋙
        AlgebraicTopology.alternatingCofaceMapComplex AddCommGrpCat.{v} ⋙
        ComplexShape.embeddingUpNat.extendFunctor AddCommGrpCat.{v} ⋙
        HomologicalComplex.homologyFunctor AddCommGrpCat.{v} (ComplexShape.up ℤ) k ≅
      hochschildCohomologyFunctor M k :=
  Functor.isoWhiskerRight (hochschildCosimplicialComplexNatIso M)
    (HomologicalComplex.homologyFunctor AddCommGrpCat.{v} (ComplexShape.up ℤ) k)

@[simp]
theorem hochschildCosimplicialCohomologyNatIso_hom_app (M : Mon C) (k : ℤ) (X : Bimod M M) :
    (hochschildCosimplicialCohomologyNatIso M k).hom.app X =
      (hochschildCosimplicialCohomologyIso M X k).hom :=
  rfl

@[simp]
theorem hochschildCosimplicialCohomologyNatIso_inv_app (M : Mon C) (k : ℤ) (X : Bimod M M) :
    (hochschildCosimplicialCohomologyNatIso M k).inv.app X =
      (hochschildCosimplicialCohomologyIso M X k).inv :=
  rfl

/-- Isomorphism between the degree-`n` cohomology of the `ℕ`-indexed alternating coface map
complex of `hochschildCosimplicialObject M X` and `hochschildCohomology M X n`, via
`HomologicalComplex.extendHomologyIso`. -/
@[nolint defsWithUnderscore]
noncomputable def hochschildAlternatingNatHomologyIso (M : Mon C) (X : Bimod M M) (n : ℕ) :
    ((AlgebraicTopology.alternatingCofaceMapComplex AddCommGrpCat.{v}).obj
        (hochschildCosimplicialObject M X)).homology n ≅
      hochschildCohomology M X n :=
  (((AlgebraicTopology.alternatingCofaceMapComplex AddCommGrpCat.{v}).obj
      (hochschildCosimplicialObject M X)).extendHomologyIso
    ComplexShape.embeddingUpNat (ComplexShape.embeddingUpNat_f n)).symm.trans
    (hochschildCosimplicialCohomologyIso M X n)

end Comparison

section Witness

private lemma exists_ne_zero_image_of_iso {A B : AddCommGrpCat.{0}} (e : A ≅ B)
    (hB : Nontrivial B) : ∃ z : A, z ≠ 0 ∧ e.hom z ≠ 0 := by
  obtain ⟨w, hw⟩ := exists_ne (0 : B)
  refine ⟨e.inv w, fun hz ↦ hw ?_, ?_⟩
  · have hz' := congrArg e.hom hz
    rw [map_zero] at hz'
    change (e.inv ≫ e.hom) w = 0 at hz'
    rwa [Iso.inv_hom_id, ConcreteCategory.id_apply] at hz'
  · change (e.inv ≫ e.hom) w ≠ 0
    rwa [Iso.inv_hom_id, ConcreteCategory.id_apply]

/-- Non-degenerate instantiation on `matrixTwoIntMon` in `ModuleCat ℤ`:
- Both the alternating coface map complex of `hochschildCosimplicialObject` and its `ℤ`-extension
  `hochschildCosimplicialComplex` have non-zero degree-`0` differential on `Mat2Z`.
- `(hochschildCosimplicialComplex matrixTwoIntMon (_root_.Bimod.regular matrixTwoIntMon)).homology`
  in degree `0` is nontrivial, and both `hochschildCosimplicialCohomologyIso` and
  `hochschildAlternatingNatHomologyIso` transport a non-zero degree-`0` cohomology class to a
  non-zero class in `hochschildCohomology` (`quasiCentre`). -/
theorem matrixTwoInt_comparison_witness :
    let B := _root_.Bimod.regular matrixTwoIntMon
    let e := hochschildCosimplicialCohomologyIso matrixTwoIntMon B 0
    let eNat := hochschildAlternatingNatHomologyIso matrixTwoIntMon B 0
    ((AlgebraicTopology.alternatingCofaceMapComplex AddCommGrpCat.{0}).obj
        (hochschildCosimplicialObject matrixTwoIntMon B)).d 0 1 ≠ 0 ∧
      (hochschildCosimplicialComplex matrixTwoIntMon B).d 0 1 ≠ 0 ∧
      Nontrivial ((hochschildCosimplicialComplex matrixTwoIntMon B).homology 0) ∧
      (∃ z : (hochschildCosimplicialComplex matrixTwoIntMon B).homology 0,
        z ≠ 0 ∧ e.hom z ≠ 0) ∧
      (∃ zNat : ((AlgebraicTopology.alternatingCofaceMapComplex AddCommGrpCat.{0}).obj
          (hochschildCosimplicialObject matrixTwoIntMon B)).homology 0,
        zNat ≠ 0 ∧ eNat.hom zNat ≠ 0) := by
  intro B e eNat
  obtain ⟨hd, _⟩ := matrixTwoInt_hochschild_witness
  have hdAlt : ((AlgebraicTopology.alternatingCofaceMapComplex AddCommGrpCat.{0}).obj
      (hochschildCosimplicialObject matrixTwoIntMon B)).d 0 1 ≠ 0 := by
    rw [alternatingCofaceMapComplex_hochschildCosimplicialObject_d]
    exact hd
  have hdExt : (hochschildCosimplicialComplex matrixTwoIntMon B).d 0 1 ≠ 0 := by
    intro h0
    apply hd
    have hcomm := (hochschildCosimplicialComplexIso matrixTwoIntMon B).hom.comm 0 1
    rw [h0, Limits.zero_comp] at hcomm
    have hd0 : (hochschildCochainComplex matrixTwoIntMon B).d 0 1 = 0 :=
      (cancel_epi ((hochschildCosimplicialComplexIso matrixTwoIntMon B).hom.f 0)).mp
        (hcomm.trans Limits.comp_zero.symm)
    have hd0' : (hochschildCochainComplex matrixTwoIntMon B).d ((0 : ℕ) : ℤ)
        (((0 : ℕ) : ℤ) + 1) = 0 := by
      simpa using hd0
    rw [← hochschildCochainComplex_d_natCast matrixTwoIntMon B 0]
    exact hd0'
  have hntHH : Nontrivial (hochschildCohomology matrixTwoIntMon B 0) := by
    rw [← quasiCentre_def]
    exact matrixTwoInt_hochschild_witness.2
  obtain ⟨z, hz, hez⟩ := exists_ne_zero_image_of_iso e hntHH
  obtain ⟨zNat, hzNat, hezNat⟩ := exists_ne_zero_image_of_iso eNat hntHH
  exact ⟨hdAlt, hdExt, ⟨⟨z, 0, hz⟩⟩, ⟨z, hz, hez⟩, ⟨zNat, hzNat, hezNat⟩⟩

end Witness

end Papers.arxiv_2201_09401
