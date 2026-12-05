module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing He, Chenbei Xie, Panyue Zhou,
   "Homotopy cartesian squares in extriangulated categories", arXiv:2206.11429 (v1),
   https://arxiv.org/abs/2206.11429. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_11429.HomotopyCartesian
public import PaperLib.CategoryTheory.Extriangulated.ExtensionClosed

import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Data.ZMod.Basic

/-!
# Pasting of Homotopy Cartesian Squares in Extriangulated Categories

Formalization of the main horizontal-pasting theorem for homotopy cartesian squares, its
specializations to exact, triangulated, and extension-closed categories, the recovery of Mac Lane's
abelian pasting and Christensen–Frankland's triangulated pasting theorems, and non-degenerate
abelian and triangulated witnesses for Jing He, Chenbei Xie, and Panyue Zhou,
*Homotopy cartesian squares in extriangulated categories* (`arXiv:2206.11429v1`).

## Main declarations

- `Papers.arxiv_2206_11429.homotopyCartesianWith_comp`,
  `Papers.arxiv_2206_11429.homotopyCartesian_comp`:
  horizontal pasting of two homotopy cartesian squares with differentials `θ_L` and `θ_R` yields a
  homotopy cartesian outer rectangle with differential `θ_P` satisfying
  `S.pushforward x θ_P = θ_R` and `S.pullback y' θ_P = θ_L`.
- `Papers.arxiv_2206_11429.homotopyCartesianWith_comp_ofExactStructure`,
  `Papers.arxiv_2206_11429.homotopyCartesian_comp_ofExactStructure`,
  `Papers.arxiv_2206_11429.homotopyCartesian_comp_ofTriangulated`,
  `Papers.arxiv_2206_11429.homotopyCartesianWith_comp_restrictToExtensionClosed`,
  `Papers.arxiv_2206_11429.homotopyCartesian_comp_restrictToExtensionClosed`,
  `Papers.arxiv_2206_11429.homotopyCartesian_comp_triangulated_extensionClosed`:
  specializations to Quillen exact categories, triangulated categories, and extension-closed full
  subcategories.
- `Papers.arxiv_2206_11429.bicartesianSq_comp_of_abelian`,
  `Papers.arxiv_2206_11429.homotopyCartesianWith_comp_ofAbelian`,
  `Papers.arxiv_2206_11429.distTriang_square_comp_of_triangulated`:
  specializations recovering Mac Lane's abelian pasting theorem and Christensen–Frankland's
  triangulated differential pasting theorem.
- `Papers.arxiv_2206_11429.homotopyCartesianWith_comp_witness_intMod`,
  `Papers.arxiv_2206_11429.distTriang_square_comp_witness_homotopyCategory`:
  non-degenerate joint witnesses with all three differentials nonzero (`θ_L ≠ 0`, `θ_R ≠ 0`,
  `θ_P ≠ 0`) in `ofAbelian (ModuleCat.{0} ℤ)` and
  `HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2206.11429v1`):
- Remark 2.1 (`main.tex:259-263`):
  `homotopyCartesianWith_comp_ofExactStructure`, `homotopyCartesian_comp_ofExactStructure`,
  `homotopyCartesian_comp_ofTriangulated`, `homotopyCartesianWith_comp_restrictToExtensionClosed`,
  `homotopyCartesian_comp_restrictToExtensionClosed`,
  `homotopyCartesian_comp_triangulated_extensionClosed`.
- Theorem 1.2 / 3.2 (`\label{main1}`, `main.tex:222-234, 360-619`): `homotopyCartesianWith_comp`,
  `homotopyCartesian_comp`.
- Remark 3.3 (`main.tex:622-626`): `bicartesianSq_comp_of_abelian`,
  `homotopyCartesianWith_comp_ofAbelian`, `distTriang_square_comp_of_triangulated`.

## Formalization notes

In `main.tex:386-425`, the transposition diagram
$(1_A, \left[\begin{smallmatrix} 0 & 1 \\ 1 & 0 \end{smallmatrix}\right], -\mathrm{id}_{B'})$ sends
$\theta_L$ to $-\theta_L$ rather than $\theta_L$; this cancels with the omitted minus sign in
Lemma 3.1, so Theorem 1.2 / 3.2 holds verbatim. See
`Papers/arxiv_2206_11429/README.md` (`## Formalization Notes`). All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2206_11429

open CategoryTheory CategoryTheory.Limits CategoryTheory.ExtriangulatedStructure
open CategoryTheory.Pretriangulated ZeroObject

universe w v u

section MainTheorem

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

/-- Horizontal pasting of two homotopy cartesian squares (differential form): given homotopy
cartesian squares `(a, x, x', b)` with differential `θ_L ∈ E(B', A)` and `(b, y, y', c)` with
differential `θ_R ∈ E(C', B)`, the outer rectangle `(a, x ≫ y, x' ≫ y', c)` is homotopy cartesian
with a differential `θ_P ∈ E(C', A)` satisfying `S.pushforward x θ_P = θ_R` and
`S.pullback y' θ_P = θ_L`. -/
theorem homotopyCartesianWith_comp (S : ExtriangulatedStructure.{w} C)
    {A B C₀ A' B' C' : C} {a : A ⟶ A'} {x : A ⟶ B} {y : B ⟶ C₀}
    {x' : A' ⟶ B'} {y' : B' ⟶ C'} {b : B ⟶ B'} {c : C₀ ⟶ C'}
    {θ_L : (S.E.obj (Opposite.op B')).obj A} {θ_R : (S.E.obj (Opposite.op C')).obj B}
    (hL : IsHomotopyCartesianWith S a x x' b θ_L)
    (hR : IsHomotopyCartesianWith S b y y' c θ_R) :
    ∃ θ_P : (S.E.obj (Opposite.op C')).obj A,
      IsHomotopyCartesianWith S a (x ≫ y) (x' ≫ y') c θ_P ∧
      S.pushforward x θ_P = θ_R ∧
      S.pullback y' θ_P = θ_L := by
  have hL_flip : S.Realizes (-θ_L) ⟨B ⊞ A', biprod.lift x a, biprod.desc b (-x')⟩ :=
    (isHomotopyCartesianWith_iff S x a b x' (-θ_L)).mp hL.flip
  have htriv : S.Realizes (0 : (S.E.obj (Opposite.op C₀)).obj 0) ⟨C₀, 0, -𝟙 C₀⟩ :=
    S.realizes_of_rel (S.zero_id_realizes C₀)
      ⟨⟨-𝟙 C₀, -𝟙 C₀, by simp, by simp⟩, by simp, by simp⟩
  have hsum : S.Realizes (S.biprodExt (-θ_L) (0 : (S.E.obj (Opposite.op C₀)).obj 0))
      ⟨(B ⊞ A') ⊞ C₀, biprod.map (biprod.lift x a) 0,
        biprod.map (biprod.desc b (-x')) (-𝟙 C₀)⟩ :=
    S.realizes_biprod hL_flip htriv
  let e₁ : A ⊞ 0 ≅ A := (isoBiprodZero (isZero_zero C)).symm
  let j : B ⟶ B ⊞ (A' ⊞ C₀) := y ≫ biprod.inr ≫ biprod.inr
  let φ : B ⊞ (A' ⊞ C₀) ≅ B ⊞ (A' ⊞ C₀) :=
    { hom := biprod.desc (biprod.inl + j) biprod.inr
      inv := biprod.desc (biprod.inl - j) biprod.inr
      hom_inv_id := by
        apply biprod.hom_ext'
        · simp [Preadditive.add_comp, Category.assoc, j]
        · simp
      inv_hom_id := by
        apply biprod.hom_ext'
        · simp [Preadditive.sub_comp, Category.assoc, j]
        · simp }
  let e₂ : (B ⊞ A') ⊞ C₀ ≅ B ⊞ (A' ⊞ C₀) := (biprod.associator B A' C₀).trans φ
  have hsq_mid : IsHomotopyCartesianWith S x (biprod.lift a (x ≫ y)) (biprod.lift b y)
      (biprod.map x' (𝟙 C₀)) (S.pullback biprod.fst (-θ_L)) := by
    rw [isHomotopyCartesianWith_iff]
    refine S.realizes_of_iso e₁ e₂ (Iso.refl (B' ⊞ C₀)) ?_ ?_ ?_ hsum
    · apply biprod.hom_ext'
      · apply biprod.hom_ext
        · simp only [Category.assoc, biprod.inl_map_assoc, biprod.lift_fst,
            e₂, Iso.trans_hom, biprod.associator_hom, φ, j]
          simp [e₁]
        · apply biprod.hom_ext
          · simp only [Category.assoc, biprod.inl_map_assoc,
              biprod.lift_snd, e₂, Iso.trans_hom, biprod.associator_hom, φ, j]
            simp [e₁]
          · simp only [Category.assoc, biprod.inl_map_assoc,
              biprod.lift_snd, e₂, Iso.trans_hom, biprod.associator_hom, φ, j]
            simp [e₁, Preadditive.comp_add]
      · exact (isZero_zero C).eq_of_src _ _
    · apply biprod.hom_ext'
      · apply biprod.hom_ext'
        · simp only [e₂, Iso.trans_hom, biprod.associator_hom, φ, j]
          apply biprod.hom_ext <;> simp [Preadditive.add_comp]
        · simp only [e₂, Iso.trans_hom, biprod.associator_hom, φ, j]
          apply biprod.hom_ext <;> simp
      · simp only [e₂, Iso.trans_hom, biprod.associator_hom, φ, j]
        apply biprod.hom_ext <;> simp
    · change S.pushforward e₁.hom (S.biprodExt (-θ_L) 0) =
        S.pullback (𝟙 (B' ⊞ C₀)) (S.pullback biprod.fst (-θ_L))
      rw [show S.biprodExt (-θ_L) (0 : (S.E.obj (Opposite.op C₀)).obj 0) =
          CategoryTheory.biprodExt S.E (-θ_L) (0 : (S.E.obj (Opposite.op C₀)).obj 0) from rfl,
        extPullback_id, CategoryTheory.biprodExt_def, extPullback_map_zero,
        extPushforward_map_zero, add_zero, ← extPushforward_comp,
        show (biprod.inl : A ⟶ A ⊞ 0) ≫ e₁.hom = 𝟙 A by simp [e₁], extPushforward_id]
  obtain ⟨θ_P, hθ_P_real, hθ_P_ext, hpull⟩ :=
    exists_etriangleMorphism_id_of_homotopyCartesianWith S hsq_mid
      ((isHomotopyCartesianWith_iff S b y y' c θ_R).mp hR)
  have hcomp_desc :
      biprod.map x' (𝟙 C₀) ≫ biprod.desc y' (-c) = biprod.desc (x' ≫ y') (-c) := by
    apply biprod.hom_ext' <;> simp
  have hθ_P_hc : IsHomotopyCartesianWith S a (x ≫ y) (x' ≫ y') c θ_P :=
    (isHomotopyCartesianWith_iff S a (x ≫ y) (x' ≫ y') c θ_P).mpr (hcomp_desc ▸ hθ_P_real)
  have hpush : S.pushforward x θ_P = θ_R := by
    simpa [isExtMorphism_iff] using hθ_P_ext
  have hpull_y' : S.pullback y' θ_P = θ_L := by
    have hinl := congrArg (S.pullback (biprod.inl : B' ⟶ B' ⊞ C₀)) hpull
    rw [← extPullback_comp, biprod.inl_fst, extPullback_id, extPullback_map_neg,
      ← extPullback_comp, biprod.inl_desc] at hinl
    exact (neg_inj.mp hinl).symm
  exact ⟨θ_P, hθ_P_hc, hpush, hpull_y'⟩

/-- Horizontal pasting of two homotopy cartesian squares (existential form). -/
theorem homotopyCartesian_comp (S : ExtriangulatedStructure.{w} C)
    {A B C₀ A' B' C' : C} {a : A ⟶ A'} {x : A ⟶ B} {y : B ⟶ C₀}
    {x' : A' ⟶ B'} {y' : B' ⟶ C'} {b : B ⟶ B'} {c : C₀ ⟶ C'}
    (hL : IsHomotopyCartesian S a x x' b) (hR : IsHomotopyCartesian S b y y' c) :
    IsHomotopyCartesian S a (x ≫ y) (x' ≫ y') c :=
  let ⟨_, hθ_L⟩ := (isHomotopyCartesian_iff_exists_differential S a x x' b).mp hL
  let ⟨_, hθ_R⟩ := (isHomotopyCartesian_iff_exists_differential S b y y' c).mp hR
  let ⟨_, hθ_P, _, _⟩ := homotopyCartesianWith_comp S hθ_L hθ_R
  hθ_P.isHomotopyCartesian

end MainTheorem

section Remark21Specializations

/-- Specialization to Quillen exact categories (`ofExactStructure E`), differential form:
horizontal pasting preserves homotopy cartesian squares and their Yoneda differentials. -/
theorem homotopyCartesianWith_comp_ofExactStructure
    {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
    (E : TauCeti.ExactStructure C) {A B C₀ A' B' C' : C}
    {a : A ⟶ A'} {x : A ⟶ B} {y : B ⟶ C₀} {x' : A' ⟶ B'} {y' : B' ⟶ C'}
    {b : B ⟶ B'} {c : C₀ ⟶ C'}
    {θ_L : E.Ext1 B' A} {θ_R : E.Ext1 C' B}
    (hL : IsHomotopyCartesianWith (ofExactStructure E) a x x' b θ_L)
    (hR : IsHomotopyCartesianWith (ofExactStructure E) b y y' c θ_R) :
    ∃ θ_P : E.Ext1 C' A,
      IsHomotopyCartesianWith (ofExactStructure E) a (x ≫ y) (x' ≫ y') c θ_P ∧
      θ_P.pushout x = θ_R ∧ θ_P.pullback y' = θ_L := by
  obtain ⟨θ_P, hP, hpush, hpull⟩ := homotopyCartesianWith_comp (ofExactStructure E) hL hR
  let θ_P' : E.Ext1 C' A := θ_P
  exact ⟨θ_P', hP,
    (ofExactStructure_pushforward_apply E x θ_P').symm.trans hpush,
    (ofExactStructure_pullback_apply E y' θ_P').symm.trans hpull⟩

/-- Specialization to Quillen exact categories (`ofExactStructure E`), existential form. -/
theorem homotopyCartesian_comp_ofExactStructure
    {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
    (E : TauCeti.ExactStructure C) {A B C₀ A' B' C' : C}
    {a : A ⟶ A'} {x : A ⟶ B} {y : B ⟶ C₀} {x' : A' ⟶ B'} {y' : B' ⟶ C'}
    {b : B ⟶ B'} {c : C₀ ⟶ C'}
    (hL : IsHomotopyCartesian (ofExactStructure E) a x x' b)
    (hR : IsHomotopyCartesian (ofExactStructure E) b y y' c) :
    IsHomotopyCartesian (ofExactStructure E) a (x ≫ y) (x' ≫ y') c :=
  homotopyCartesian_comp (ofExactStructure E) hL hR

/-- Specialization to triangulated categories (`ofTriangulated C`), existential form. -/
theorem homotopyCartesian_comp_ofTriangulated
    {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
    {A B C₀ A' B' C' : C} {a : A ⟶ A'} {x : A ⟶ B} {y : B ⟶ C₀}
    {x' : A' ⟶ B'} {y' : B' ⟶ C'} {b : B ⟶ B'} {c : C₀ ⟶ C'}
    (hL : IsHomotopyCartesian (ofTriangulated C) a x x' b)
    (hR : IsHomotopyCartesian (ofTriangulated C) b y y' c) :
    IsHomotopyCartesian (ofTriangulated C) a (x ≫ y) (x' ≫ y') c :=
  homotopyCartesian_comp (ofTriangulated C) hL hR

/-- Specialization to an extension-closed full subcategory `P.FullSubcategory`
(`S.restrictToExtensionClosed P`), differential form. -/
theorem homotopyCartesianWith_comp_restrictToExtensionClosed
    {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
    (S : ExtriangulatedStructure.{w} C) (P : ObjectProperty C)
    [P.ContainsZero] [S.IsExtensionClosed P]
    {A B C₀ A' B' C' : P.FullSubcategory}
    {a : A ⟶ A'} {x : A ⟶ B} {y : B ⟶ C₀} {x' : A' ⟶ B'} {y' : B' ⟶ C'}
    {b : B ⟶ B'} {c : C₀ ⟶ C'}
    {θ_L : (S.E.obj (Opposite.op B'.obj)).obj A.obj}
    {θ_R : (S.E.obj (Opposite.op C'.obj)).obj B.obj}
    (hL : @IsHomotopyCartesianWith P.FullSubcategory _ _ _
      (S.hasBinaryBiproducts_fullSubcategory P) (S.restrictToExtensionClosed P)
      A B A' B' a x x' b θ_L)
    (hR : @IsHomotopyCartesianWith P.FullSubcategory _ _ _
      (S.hasBinaryBiproducts_fullSubcategory P) (S.restrictToExtensionClosed P)
      B C₀ B' C' b y y' c θ_R) :
    ∃ θ_P : (S.E.obj (Opposite.op C'.obj)).obj A.obj,
      @IsHomotopyCartesianWith P.FullSubcategory _ _ _
        (S.hasBinaryBiproducts_fullSubcategory P) (S.restrictToExtensionClosed P)
        A C₀ A' C' a (x ≫ y) (x' ≫ y') c θ_P ∧
      S.pushforward x.hom θ_P = θ_R ∧
      S.pullback y'.hom θ_P = θ_L := by
  let _ := S.hasBinaryBiproducts_fullSubcategory P
  exact homotopyCartesianWith_comp (S.restrictToExtensionClosed P) hL hR

/-- Specialization to an extension-closed full subcategory `P.FullSubcategory`
(`S.restrictToExtensionClosed P`), existential form. -/
theorem homotopyCartesian_comp_restrictToExtensionClosed
    {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
    (S : ExtriangulatedStructure.{w} C) (P : ObjectProperty C)
    [P.ContainsZero] [S.IsExtensionClosed P]
    {A B C₀ A' B' C' : P.FullSubcategory}
    {a : A ⟶ A'} {x : A ⟶ B} {y : B ⟶ C₀} {x' : A' ⟶ B'} {y' : B' ⟶ C'}
    {b : B ⟶ B'} {c : C₀ ⟶ C'}
    (hL : @IsHomotopyCartesian P.FullSubcategory _ _ _
      (S.hasBinaryBiproducts_fullSubcategory P) (S.restrictToExtensionClosed P)
      A B A' B' a x x' b)
    (hR : @IsHomotopyCartesian P.FullSubcategory _ _ _
      (S.hasBinaryBiproducts_fullSubcategory P) (S.restrictToExtensionClosed P)
      B C₀ B' C' b y y' c) :
    @IsHomotopyCartesian P.FullSubcategory _ _ _
      (S.hasBinaryBiproducts_fullSubcategory P) (S.restrictToExtensionClosed P)
      A C₀ A' C' a (x ≫ y) (x' ≫ y') c := by
  let _ := S.hasBinaryBiproducts_fullSubcategory P
  exact homotopyCartesian_comp (S.restrictToExtensionClosed P) hL hR

/-- Specialization to an extension-closed full subcategory of a triangulated category. -/
theorem homotopyCartesian_comp_triangulated_extensionClosed
    {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
    (P : ObjectProperty C) [P.ContainsZero] [(ofTriangulated C).IsExtensionClosed P]
    {A B C₀ A' B' C' : P.FullSubcategory}
    {a : A ⟶ A'} {x : A ⟶ B} {y : B ⟶ C₀} {x' : A' ⟶ B'} {y' : B' ⟶ C'}
    {b : B ⟶ B'} {c : C₀ ⟶ C'}
    (hL : @IsHomotopyCartesian P.FullSubcategory _ _ _
      ((ofTriangulated C).hasBinaryBiproducts_fullSubcategory P)
      ((ofTriangulated C).restrictToExtensionClosed P) A B A' B' a x x' b)
    (hR : @IsHomotopyCartesian P.FullSubcategory _ _ _
      ((ofTriangulated C).hasBinaryBiproducts_fullSubcategory P)
      ((ofTriangulated C).restrictToExtensionClosed P) B C₀ B' C' b y y' c) :
    @IsHomotopyCartesian P.FullSubcategory _ _ _
      ((ofTriangulated C).hasBinaryBiproducts_fullSubcategory P)
      ((ofTriangulated C).restrictToExtensionClosed P)
      A C₀ A' C' a (x ≫ y) (x' ≫ y') c :=
  homotopyCartesian_comp_restrictToExtensionClosed (ofTriangulated C) P hL hR

end Remark21Specializations

section Remark33Specializations

/-- Mac Lane's abelian pasting theorem: in any abelian category `C`, horizontal pasting of two
bicartesian squares is bicartesian, derived directly from `homotopyCartesian_comp (ofAbelian C)`. -/
theorem bicartesianSq_comp_of_abelian
    {C : Type u} [Category.{v} C] [Abelian C]
    {A B C₀ A' B' C' : C} {a : A ⟶ A'} {x : A ⟶ B} {y : B ⟶ C₀}
    {x' : A' ⟶ B'} {y' : B' ⟶ C'} {b : B ⟶ B'} {c : C₀ ⟶ C'}
    (hL : BicartesianSq a x x' b) (hR : BicartesianSq b y y' c) :
    BicartesianSq a (x ≫ y) (x' ≫ y') c :=
  (isHomotopyCartesian_ofAbelian_iff_bicartesianSq a (x ≫ y) (x' ≫ y') c).mp
    (homotopyCartesian_comp (ofAbelian C)
      ((isHomotopyCartesian_ofAbelian_iff_bicartesianSq a x x' b).mpr hL)
      ((isHomotopyCartesian_ofAbelian_iff_bicartesianSq b y y' c).mpr hR))

/-- Differential-level horizontal pasting of homotopy cartesian squares in `ofAbelian C`. -/
theorem homotopyCartesianWith_comp_ofAbelian
    {C : Type u} [Category.{v} C] [Abelian C]
    {A B C₀ A' B' C' : C} {a : A ⟶ A'} {x : A ⟶ B} {y : B ⟶ C₀}
    {x' : A' ⟶ B'} {y' : B' ⟶ C'} {b : B ⟶ B'} {c : C₀ ⟶ C'}
    {θ_L : (TauCeti.ExactStructure.abelian C).Ext1 B' A}
    {θ_R : (TauCeti.ExactStructure.abelian C).Ext1 C' B}
    (hL : IsHomotopyCartesianWith (ofAbelian C) a x x' b θ_L)
    (hR : IsHomotopyCartesianWith (ofAbelian C) b y y' c θ_R) :
    ∃ θ_P : (TauCeti.ExactStructure.abelian C).Ext1 C' A,
      IsHomotopyCartesianWith (ofAbelian C) a (x ≫ y) (x' ≫ y') c θ_P ∧
      θ_P.pushout x = θ_R ∧ θ_P.pullback y' = θ_L :=
  homotopyCartesianWith_comp_ofExactStructure (TauCeti.ExactStructure.abelian C) hL hR

/-- Christensen–Frankland's triangulated pasting theorem: in any triangulated category `C`, pasting
two homotopy cartesian distinguished triangles yields a homotopy cartesian outer rectangle with
differential `θ_P : C' ⟶ A⟦1⟧` satisfying `θ_P ≫ x⟦1⟧' = θ_R` and `y' ≫ θ_P = θ_L`. -/
theorem distTriang_square_comp_of_triangulated
    {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
    {A B C₀ A' B' C' : C} {a : A ⟶ A'} {x : A ⟶ B} {y : B ⟶ C₀}
    {x' : A' ⟶ B'} {y' : B' ⟶ C'} {b : B ⟶ B'} {c : C₀ ⟶ C'}
    {θ_L : B' ⟶ A⟦(1 : ℤ)⟧} {θ_R : C' ⟶ B⟦(1 : ℤ)⟧}
    (hL : Triangle.mk (biprod.lift a x) (biprod.desc x' (-b)) θ_L ∈ distTriang C)
    (hR : Triangle.mk (biprod.lift b y) (biprod.desc y' (-c)) θ_R ∈ distTriang C) :
    ∃ θ_P : C' ⟶ A⟦(1 : ℤ)⟧,
      Triangle.mk (biprod.lift a (x ≫ y)) (biprod.desc (x' ≫ y') (-c)) θ_P ∈ distTriang C ∧
      θ_P ≫ x⟦(1 : ℤ)⟧' = θ_R ∧
      y' ≫ θ_P = θ_L := by
  obtain ⟨θ_P, hP, hpush, hpull⟩ := homotopyCartesianWith_comp (ofTriangulated C)
    ((isHomotopyCartesianWith_ofTriangulated_iff a x x' b θ_L).mpr hL)
    ((isHomotopyCartesianWith_ofTriangulated_iff b y y' c θ_R).mpr hR)
  let θ_P' : C' ⟶ A⟦(1 : ℤ)⟧ := θ_P
  refine ⟨θ_P', (isHomotopyCartesianWith_ofTriangulated_iff a (x ≫ y) (x' ≫ y') c θ_P').mp hP,
    (ofTriangulated_pushforward_apply x θ_P').symm.trans hpush,
    (ofTriangulated_pullback_apply y' θ_P').symm.trans hpull⟩

end Remark33Specializations

section Witnesses

private abbrev wZ : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
private abbrev wZ2 : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ZMod 2)
private abbrev wZ4 : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ZMod 4)
private abbrev wZ8 : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ZMod 8)

private noncomputable def wMul2 : wZ ⟶ wZ := (2 : ℤ) • 𝟙 wZ
private noncomputable def wMod2 : wZ ⟶ wZ2 :=
  ModuleCat.ofHom (Int.castAddHom (ZMod 2)).toIntLinearMap
private noncomputable def wMod4 : wZ ⟶ wZ4 :=
  ModuleCat.ofHom (Int.castAddHom (ZMod 4)).toIntLinearMap
private noncomputable def wMod8 : wZ ⟶ wZ8 :=
  ModuleCat.ofHom (Int.castAddHom (ZMod 8)).toIntLinearMap

private def wX'Hom : ZMod 2 →+ ZMod 4 := ZMod.lift 2
  ⟨(2 : ℤ) • Int.castAddHom (ZMod 4), by change (2 : ℤ) • ((2 : ℕ) : ZMod 4) = 0; decide⟩

private def wY'Hom : ZMod 4 →+ ZMod 8 := ZMod.lift 4
  ⟨(2 : ℤ) • Int.castAddHom (ZMod 8), by change (2 : ℤ) • ((4 : ℕ) : ZMod 8) = 0; decide⟩

private noncomputable def wX' : wZ2 ⟶ wZ4 := ModuleCat.ofHom wX'Hom.toIntLinearMap
private noncomputable def wY' : wZ4 ⟶ wZ8 := ModuleCat.ofHom wY'Hom.toIntLinearMap

private lemma wX'_coe (n : ℤ) : wX' (n : ZMod 2) = ((2 * n : ℤ) : ZMod 4) := by
  change wX'Hom (n : ZMod 2) = _; dsimp [wX'Hom]; rw [ZMod.lift_coe]
  change (2 : ℤ) • (n : ZMod 4) = _; push_cast; ring

private lemma wY'_coe (n : ℤ) : wY' (n : ZMod 4) = ((2 * n : ℤ) : ZMod 8) := by
  change wY'Hom (n : ZMod 4) = _; dsimp [wY'Hom]; rw [ZMod.lift_coe]
  change (2 : ℤ) • (n : ZMod 8) = _; push_cast; ring

private lemma wSqI_comm : wMod2 ≫ wX' = wMul2 ≫ wMod4 :=
  ModuleCat.hom_ext (LinearMap.ext fun n ↦ wX'_coe n)

private lemma wSqII_comm : wMod4 ≫ wY' = wMul2 ≫ wMod8 :=
  ModuleCat.hom_ext (LinearMap.ext fun n ↦ wY'_coe n)

private lemma wSqI_comp : biprod.lift wMod2 wMul2 ≫ biprod.desc wX' (-wMod4) = 0 :=
  (PaperLib.CategoryTheory.Preabelian.biprod_lift_desc_neg_eq_zero_iff
    wMod2 wMul2 wX' wMod4).mpr wSqI_comm

private lemma wSqII_comp : biprod.lift wMod4 wMul2 ≫ biprod.desc wY' (-wMod8) = 0 :=
  (PaperLib.CategoryTheory.Preabelian.biprod_lift_desc_neg_eq_zero_iff
    wMod4 wMul2 wY' wMod8).mpr wSqII_comm

private lemma mono_wMul2 : Mono wMul2 :=
  (ModuleCat.mono_iff_injective wMul2).mpr fun u v h ↦ Int.eq_of_mul_eq_mul_left (by decide) h

private lemma wSq_shortExact {m : ℕ}
    (a : wZ ⟶ ModuleCat.of ℤ (ZMod m))
    (b : wZ ⟶ ModuleCat.of ℤ (ZMod (2 * m)))
    (x' : ModuleCat.of ℤ (ZMod m) ⟶ ModuleCat.of ℤ (ZMod (2 * m)))
    (ha : ∀ n : ℤ, a n = (n : ZMod m))
    (hb : ∀ n : ℤ, b n = (n : ZMod (2 * m)))
    (hx' : ∀ n : ℤ, x' (n : ZMod m) = ((2 * n : ℤ) : ZMod (2 * m)))
    (hcomp : biprod.lift a wMul2 ≫ biprod.desc x' (-b) = 0) :
    (ShortComplex.mk (biprod.lift a wMul2) (biprod.desc x' (-b)) hcomp).ShortExact := by
  let M := ModuleCat.of ℤ (ZMod m)
  let N := ModuleCat.of ℤ (ZMod (2 * m))
  have hmx := mono_wMul2
  have heb : Epi b := (ModuleCat.epi_iff_surjective b).mpr fun z ↦
    let ⟨n, hn⟩ := @ZMod.intCast_surjective (2 * m) z; ⟨n, by rw [hb, hn]⟩
  have : Epi (-b) := ⟨fun u v h ↦
    heb.left_cancellation u v (neg_inj.mp (by simpa [Preadditive.neg_comp] using h))⟩
  refine ShortComplex.ShortExact.mk' ((ShortComplex.moduleCat_exact_iff _).mpr fun w hw ↦ ?_)
    (mono_of_mono_fac (biprod.lift_snd a wMul2)) (epi_of_epi_fac (biprod.inr_desc x' (-b)))
  let inl : M ⟶ M ⊞ wZ := biprod.inl
  let inr : wZ ⟶ M ⊞ wZ := biprod.inr
  let fst : M ⊞ wZ ⟶ M := biprod.fst
  let snd : M ⊞ wZ ⟶ wZ := biprod.snd
  have htot : w = inl (fst w) + inr (snd w) :=
    (congrArg (fun φ : M ⊞ wZ ⟶ M ⊞ wZ ↦ φ w) (biprod.total (X := M))).symm
  have hdiff : x' (fst w) = b (snd w) := by
    have hL : (biprod.desc x' (-b)) (inl (fst w)) = x' (fst w) :=
      congrArg (fun φ : M ⟶ N ↦ φ (fst w)) (biprod.inl_desc x' (-b))
    have hR : (biprod.desc x' (-b)) (inr (snd w)) = -b (snd w) :=
      congrArg (fun φ : wZ ⟶ N ↦ φ (snd w)) (biprod.inr_desc x' (-b))
    change (biprod.desc x' (-b)) w = 0 at hw
    rw [htot, map_add, hL, hR, ← sub_eq_add_neg] at hw; exact sub_eq_zero.mp hw
  obtain ⟨u, hu⟩ := @ZMod.intCast_surjective m (fst w); rw [← hu, hx', hb] at hdiff
  obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (2 * u - snd w) (2 * m)).mp
    (by rw [Int.cast_sub, sub_eq_zero]; exact hdiff)
  have ht' : 2 * u - snd w = 2 * ((m : ℤ) * t) := by
    simpa [Nat.cast_mul, mul_assoc] using ht
  let k : ℤ := u - (m : ℤ) * t
  have hk2 : (2 : ℤ) * k = snd w := by dsimp [k]; linarith
  refine ⟨k, ?_⟩
  have hlift : (biprod.lift a wMul2) k = inl (k : ZMod m) + inr (2 * k) := by
    have h0 := congrArg (fun φ : wZ ⟶ M ⊞ wZ ↦ φ k)
      (show biprod.lift a wMul2 = a ≫ biprod.inl + wMul2 ≫ biprod.inr by
        apply biprod.hom_ext <;> simp)
    dsimp [wMul2] at h0
    rw [ha k] at h0
    exact h0
  rw [hlift, show (k : ZMod m) = fst w by rw [← hu, ← sub_eq_zero]; simp [k, Int.cast_sub],
    hk2, ← htot]

private lemma wTorsionSplit_absurd {m : ℕ} [NeZero m]
    (a : wZ ⟶ ModuleCat.of ℤ (ZMod m)) (ha : a (1 : ℤ) = (1 : ZMod m))
    (hs : IsSplitMono (biprod.lift a wMul2)) : False := by
  obtain ⟨⟨r, hr⟩⟩ := hs
  have h1 : (r ((biprod.lift a wMul2) (1 : ℤ)) : ℤ) = 1 :=
    congrArg (fun φ : wZ ⟶ wZ ↦ φ (1 : ℤ)) hr
  let inl : ModuleCat.of ℤ (ZMod m) ⟶ ModuleCat.of ℤ (ZMod m) ⊞ wZ := biprod.inl
  let inr : wZ ⟶ ModuleCat.of ℤ (ZMod m) ⊞ wZ := biprod.inr
  have hm_ne : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (NeZero.ne m)
  have hinl0 : (r (inl (1 : ZMod m)) : ℤ) = 0 := (mul_eq_zero.mp (by
    change (m : ℤ) • r (inl (1 : ZMod m)) = 0
    rw [← map_zsmul r.hom, ← map_zsmul inl.hom]
    have hm0 : (m : ℤ) • (1 : ZMod m) = 0 := by
      rw [zsmul_eq_mul, mul_one, Int.cast_natCast, ZMod.natCast_self]
    rw [hm0, map_zero, map_zero])).resolve_left hm_ne
  have h2r : (r (inr (2 : ℤ)) : ℤ) = 2 * (r (inr (1 : ℤ)) : ℤ) := by
    change r (inr ((2 : ℤ) • (1 : ℤ))) = (2 : ℤ) • r (inr (1 : ℤ))
    rw [map_zsmul inr.hom, map_zsmul r.hom]
  have hlift : (biprod.lift a wMul2) (1 : ℤ) = inl (1 : ZMod m) + inr (2 : ℤ) := by
    have h0 := congrArg (fun φ : wZ ⟶ ModuleCat.of ℤ (ZMod m) ⊞ wZ ↦ φ (1 : ℤ))
      (show biprod.lift a wMul2 = a ≫ inl + wMul2 ≫ inr by
        apply biprod.hom_ext <;> simp [inl, inr])
    dsimp [wMul2] at h0
    rw [ha] at h0
    exact h0
  rw [hlift, map_add, hinl0, zero_add, h2r] at h1
  exact (by decide : ¬(2 : ℤ) ∣ 1) ⟨r (inr (1 : ℤ)), h1.symm⟩

/-- Joint non-degenerate witness for horizontal pasting of homotopy cartesian squares and Mac Lane's
bicartesian pasting in `ofAbelian (ModuleCat.{0} ℤ)`: over `ℤ --[2·]--> ℤ --[2·]--> ℤ` and
`ℤ/2ℤ --[2·]--> ℤ/4ℤ --[2·]--> ℤ/8ℤ`, both squares and the outer rectangle are bicartesian and
homotopy cartesian with all three differentials nonzero (`θ_L ≠ 0`, `θ_R ≠ 0`, `θ_P ≠ 0`),
satisfying `θ_P.pushout x = θ_R` and `θ_P.pullback y' = θ_L`. -/
theorem homotopyCartesianWith_comp_witness_intMod :
    ∃ (A B C₀ A' B' C' : ModuleCat.{0} ℤ)
      (a : A ⟶ A') (x : A ⟶ B) (y : B ⟶ C₀)
      (x' : A' ⟶ B') (y' : B' ⟶ C') (b : B ⟶ B') (c : C₀ ⟶ C')
      (θ_L : (TauCeti.ExactStructure.abelian (ModuleCat.{0} ℤ)).Ext1 B' A)
      (θ_R : (TauCeti.ExactStructure.abelian (ModuleCat.{0} ℤ)).Ext1 C' B)
      (θ_P : (TauCeti.ExactStructure.abelian (ModuleCat.{0} ℤ)).Ext1 C' A),
      Nontrivial A ∧ Nontrivial B ∧ Nontrivial C₀ ∧
      Nontrivial A' ∧ Nontrivial B' ∧ Nontrivial C' ∧
      x ≫ y ≠ 0 ∧ x' ≫ y' ≠ 0 ∧
      θ_L ≠ 0 ∧ θ_R ≠ 0 ∧ θ_P ≠ 0 ∧
      BicartesianSq a x x' b ∧ BicartesianSq b y y' c ∧
      BicartesianSq a (x ≫ y) (x' ≫ y') c ∧
      IsHomotopyCartesianWith (ofAbelian (ModuleCat.{0} ℤ)) a x x' b θ_L ∧
      IsHomotopyCartesianWith (ofAbelian (ModuleCat.{0} ℤ)) b y y' c θ_R ∧
      IsHomotopyCartesianWith (ofAbelian (ModuleCat.{0} ℤ)) a (x ≫ y) (x' ≫ y') c θ_P ∧
      θ_P.pushout x = θ_R ∧ θ_P.pullback y' = θ_L := by
  have hsI : (ShortComplex.mk (biprod.lift wMod2 wMul2)
      (biprod.desc wX' (-wMod4)) wSqI_comp).ShortExact :=
    wSq_shortExact (m := 2) wMod2 wMod4 wX' (fun _ ↦ rfl) (fun _ ↦ rfl) wX'_coe wSqI_comp
  have hsII : (ShortComplex.mk (biprod.lift wMod4 wMul2)
      (biprod.desc wY' (-wMod8)) wSqII_comp).ShortExact :=
    wSq_shortExact (m := 4) wMod4 wMod8 wY' (fun _ ↦ rfl) (fun _ ↦ rfl) wY'_coe wSqII_comp
  let eL : (TauCeti.ExactStructure.abelian (ModuleCat.{0} ℤ)).Extension wZ4 wZ :=
    ⟨wZ2 ⊞ wZ, biprod.lift wMod2 wMul2, biprod.desc wX' (-wMod4), wSqI_comp,
      (TauCeti.ExactStructure.abelian_conflation _).mpr hsI⟩
  let eR : (TauCeti.ExactStructure.abelian (ModuleCat.{0} ℤ)).Extension wZ8 wZ :=
    ⟨wZ4 ⊞ wZ, biprod.lift wMod4 wMul2, biprod.desc wY' (-wMod8), wSqII_comp,
      (TauCeti.ExactStructure.abelian_conflation _).mpr hsII⟩
  let θ_L : (TauCeti.ExactStructure.abelian (ModuleCat.{0} ℤ)).Ext1 wZ4 wZ :=
    TauCeti.ExactStructure.Ext1.mk eL
  let θ_R : (TauCeti.ExactStructure.abelian (ModuleCat.{0} ℤ)).Ext1 wZ8 wZ :=
    TauCeti.ExactStructure.Ext1.mk eR
  have hθ_L_ne : θ_L ≠ 0 := fun hz ↦
    wTorsionSplit_absurd wMod2 rfl
      ((TauCeti.ExactStructure.Ext1.mk_eq_zero_iff_isSplitMono eL).mp hz)
  have hθ_R_ne : θ_R ≠ 0 := fun hz ↦
    wTorsionSplit_absurd wMod4 rfl
      ((TauCeti.ExactStructure.Ext1.mk_eq_zero_iff_isSplitMono eR).mp hz)
  have hL : IsHomotopyCartesianWith (ofAbelian (ModuleCat.{0} ℤ))
      wMod2 wMul2 wX' wMod4 θ_L :=
    (isHomotopyCartesianWith_iff (ofAbelian (ModuleCat.{0} ℤ))
      wMod2 wMul2 wX' wMod4 θ_L).mpr
      ((ofAbelian_realizes_iff θ_L _ _).mpr ⟨wSqI_comp, hsI, rfl⟩)
  have hR : IsHomotopyCartesianWith (ofAbelian (ModuleCat.{0} ℤ))
      wMod4 wMul2 wY' wMod8 θ_R :=
    (isHomotopyCartesianWith_iff (ofAbelian (ModuleCat.{0} ℤ))
      wMod4 wMul2 wY' wMod8 θ_R).mpr
      ((ofAbelian_realizes_iff θ_R _ _).mpr ⟨wSqII_comp, hsII, rfl⟩)
  obtain ⟨θ_P, hP, hpush, hpull⟩ := homotopyCartesianWith_comp_ofAbelian hL hR
  have hθ_P_ne : θ_P ≠ 0 := fun hz ↦ by
    rw [hz, TauCeti.ExactStructure.Ext1.zero_pushout] at hpush; exact hθ_R_ne hpush.symm
  have hbcI : BicartesianSq wMod2 wMul2 wX' wMod4 :=
    (isHomotopyCartesian_ofAbelian_iff_bicartesianSq _ _ _ _).mp hL.isHomotopyCartesian
  have hbcII : BicartesianSq wMod4 wMul2 wY' wMod8 :=
    (isHomotopyCartesian_ofAbelian_iff_bicartesianSq _ _ _ _).mp hR.isHomotopyCartesian
  have hxy_ne : wMul2 ≫ wMul2 ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun φ : wZ ⟶ wZ ↦ φ (1 : ℤ)) h0
    change (4 : ℤ) = 0 at h1; omega
  have hx'y'_ne : wX' ≫ wY' ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun φ : wZ2 ⟶ wZ8 ↦ φ (1 : ZMod 2)) h0
    change wY' (wX' ((1 : ℤ) : ZMod 2)) = 0 at h1
    rw [wX'_coe, wY'_coe] at h1; revert h1; decide
  exact ⟨wZ, wZ, wZ, wZ2, wZ4, wZ8, wMod2, wMul2, wMul2, wX', wY', wMod4, wMod8,
    θ_L, θ_R, θ_P, ⟨⟨0, 1, zero_ne_one⟩⟩, ⟨⟨0, 1, zero_ne_one⟩⟩, ⟨⟨0, 1, zero_ne_one⟩⟩,
    ⟨⟨0, 1, by decide⟩⟩, ⟨⟨0, 1, by decide⟩⟩, ⟨⟨0, 1, by decide⟩⟩,
    hxy_ne, hx'y'_ne, hθ_L_ne, hθ_R_ne, hθ_P_ne,
    hbcI, hbcII, bicartesianSq_comp_of_abelian hbcI hbcII, hL, hR, hP, hpush, hpull⟩

/-- Joint non-degenerate witness for Christensen–Frankland's triangulated pasting theorem in
`HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)`: there exist two homotopy cartesian
distinguished triangles with nonzero differentials `θ_L ≠ 0`, `θ_R ≠ 0` whose pasted outer
rectangle has nonzero differential `θ_P ≠ 0` satisfying `θ_P ≫ x⟦1⟧' = θ_R` and
`y' ≫ θ_P = θ_L`. -/
theorem distTriang_square_comp_witness_homotopyCategory :
    ∃ (A B C₀ A' B' C' : HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ))
      (a : A ⟶ A') (x : A ⟶ B) (y : B ⟶ C₀)
      (x' : A' ⟶ B') (y' : B' ⟶ C') (b : B ⟶ B') (c : C₀ ⟶ C')
      (θ_L : B' ⟶ A⟦(1 : ℤ)⟧) (θ_R : C' ⟶ B⟦(1 : ℤ)⟧) (θ_P : C' ⟶ A⟦(1 : ℤ)⟧),
      ¬ IsZero A ∧ ¬ IsZero B ∧ ¬ IsZero C₀ ∧ ¬ IsZero B' ∧ ¬ IsZero C' ∧
      θ_L ≠ 0 ∧ θ_R ≠ 0 ∧ θ_P ≠ 0 ∧
      Triangle.mk (biprod.lift a x) (biprod.desc x' (-b)) θ_L ∈ distTriang _ ∧
      Triangle.mk (biprod.lift b y) (biprod.desc y' (-c)) θ_R ∈ distTriang _ ∧
      Triangle.mk (biprod.lift a (x ≫ y)) (biprod.desc (x' ≫ y') (-c)) θ_P ∈ distTriang _ ∧
      θ_P ≫ x⟦(1 : ℤ)⟧' = θ_R ∧
      y' ≫ θ_P = θ_L := by
  let K := (HomologicalComplex.single (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) 0).obj
    (ModuleCat.of ℤ ℤ)
  let X : HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) :=
    (HomotopyCategory.quotient (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)).obj K
  let x : X ⟶ X := (2 : ℤ) • 𝟙 X
  let y : X ⟶ X := (3 : ℤ) • 𝟙 X
  obtain ⟨B', g, θ_L, hT₁⟩ := distinguished_cocone_triangle x
  let b : X ⟶ B' := -g
  obtain ⟨C', m, θ_R, hT₂⟩ := distinguished_cocone_triangle (biprod.lift b y)
  let y' : B' ⟶ C' := biprod.inl ≫ m
  let c : X ⟶ C' := -(biprod.inr ≫ m)
  have hm : biprod.desc y' (-c) = m := by apply biprod.hom_ext' <;> simp [y', c]
  have hR_tri : Triangle.mk (biprod.lift b y) (biprod.desc y' (-c)) θ_R ∈
      distTriang (HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)) := by rwa [hm]
  have hL_tri : Triangle.mk (biprod.lift (0 : X ⟶ 0) x)
      (biprod.desc (0 : (0 : HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)) ⟶ B') (-b))
      θ_L ∈ distTriang (HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)) := by
    refine isomorphic_distinguished _ hT₁ _ (Triangle.isoMk _ _ (Iso.refl X)
      (isoZeroBiprod (isZero_zero (HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)))).symm
      (Iso.refl B') (by dsimp; simp) (by apply biprod.hom_ext' <;> simp [b]) (by dsimp; simp))
  let H0 := HomotopyCategory.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) 0
  let isoZ : H0.obj X ≅ ModuleCat.of ℤ ℤ :=
    ((HomotopyCategory.homologyFunctorFactors (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) 0).app K).trans
      (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 (ModuleCat.of ℤ ℤ))
  have hnot_factor : ∀ (n : ℤ), n ≠ 1 → n ≠ -1 →
      ∀ r : X ⟶ X, ((n : ℤ) • 𝟙 X) ≫ r ≠ 𝟙 X := by
    intro n hn1 hn1' r hr
    have hmap := congrArg (fun φ : X ⟶ X ↦ isoZ.inv ≫ H0.map φ ≫ isoZ.hom) hr
    simp only [Preadditive.zsmul_comp, Category.id_comp, Functor.map_zsmul,
      Preadditive.comp_zsmul] at hmap
    rw [H0.map_id X, Category.id_comp, isoZ.inv_hom_id] at hmap
    have h1 := congrArg (fun ψ : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ ↦ ψ (1 : ℤ)) hmap
    change n * ((isoZ.inv ≫ H0.map r ≫ isoZ.hom) (1 : ℤ)) = (1 : ℤ) at h1
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp h1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
      contradiction
  have hX_nz : ¬ IsZero X := fun h0 ↦
    hnot_factor 2 (by decide) (by decide) (𝟙 X) (by rw [h0.eq_of_src (𝟙 X) 0, smul_zero, zero_comp])
  have hθ_L_ne : θ_L ≠ 0 := fun h0 ↦ by
    have : Mono x := Triangle.mono₁ (Triangle.mk x g θ_L) hT₁ h0
    have : IsSplitMono x := isSplitMono_of_mono x
    exact hnot_factor 2 (by decide) (by decide) (retraction x) (IsSplitMono.id x)
  have hB'_nz : ¬ IsZero B' := fun h0 ↦
    have : IsIso x := (Triangle.isZero₃_iff_isIso₁ (Triangle.mk x g θ_L) hT₁).mp h0
    hnot_factor 2 (by decide) (by decide) (inv x) (IsIso.hom_inv_id x)
  have hθ_R_ne : θ_R ≠ 0 := fun h0 ↦ by
    have : Mono (biprod.lift b y) := Triangle.mono₁ (Triangle.mk (biprod.lift b y) m θ_R) hT₂ h0
    have : IsSplitMono (biprod.lift b y) := isSplitMono_of_mono (biprod.lift b y)
    let r := retraction (biprod.lift b y)
    have hsplit : b ≫ (biprod.inl ≫ r) + y ≫ (biprod.inr ≫ r) = 𝟙 X := by
      rw [← Category.assoc, ← Category.assoc, ← Preadditive.add_comp,
        show b ≫ biprod.inl + y ≫ biprod.inr = biprod.lift b y by apply biprod.hom_ext <;> simp]
      exact IsSplitMono.id (biprod.lift b y)
    have h2b : (2 : ℤ) • b = 0 := by
      change (2 : ℤ) • (-g) = 0
      have hxg : x ≫ g = 0 := comp_distTriang_mor_zero₁₂ _ hT₁
      rw [smul_neg, show (2 : ℤ) • g = x ≫ g by simp [x], hxg, neg_zero]
    have hmul2 := congrArg (fun φ : X ⟶ X ↦ (2 : ℤ) • φ) hsplit
    rw [smul_add, ← Preadditive.zsmul_comp, h2b, zero_comp, zero_add] at hmul2
    have h6 : ((6 : ℤ) • 𝟙 X) ≫ (biprod.inr ≫ r) = (2 : ℤ) • 𝟙 X := by
      calc ((6 : ℤ) • 𝟙 X) ≫ (biprod.inr ≫ r)
          = (2 : ℤ) • (y ≫ (biprod.inr ≫ r)) := by
              simp only [y, Preadditive.zsmul_comp, Category.id_comp, smul_smul]; norm_num
        _ = (2 : ℤ) • 𝟙 X := hmul2
    have hm := congrArg (fun φ : X ⟶ X ↦ isoZ.inv ≫ H0.map φ ≫ isoZ.hom) h6
    simp only [Preadditive.zsmul_comp, Category.id_comp, Functor.map_zsmul,
      Preadditive.comp_zsmul] at hm
    rw [H0.map_id X, Category.id_comp, isoZ.inv_hom_id] at hm
    have h1 := congrArg (fun ψ : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ ↦ ψ (1 : ℤ)) hm
    change 6 * ((isoZ.inv ≫ H0.map (biprod.inr ≫ r) ≫ isoZ.hom) (1 : ℤ)) = 2 at h1
    lia
  obtain ⟨θ_P, hP_tri, hpush, hpull⟩ := distTriang_square_comp_of_triangulated hL_tri hR_tri
  have hθ_P_ne : θ_P ≠ 0 := fun h0 ↦ by rw [h0, zero_comp] at hpush; exact hθ_R_ne hpush.symm
  exact ⟨X, X, X, 0, B', C', 0, x, y, 0, y', b, c, θ_L, θ_R, θ_P, hX_nz, hX_nz, hX_nz,
    hB'_nz, fun h0 ↦ hθ_P_ne (h0.eq_of_src _ _), hθ_L_ne, hθ_R_ne, hθ_P_ne,
    hL_tri, hR_tri, hP_tri, hpush, hpull⟩

end Witnesses

end Papers.arxiv_2206_11429
