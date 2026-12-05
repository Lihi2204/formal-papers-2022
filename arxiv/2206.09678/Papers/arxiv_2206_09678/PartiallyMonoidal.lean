module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Hefford, Aleks Kissinger, "On the
   Pre- and Promonoidal Structure of Spacetime", arXiv:2206.09678v1,
   https://arxiv.org/abs/2206.09678, DOI: https://doi.org/10.4204/EPTCS.380.17. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.FiberedCategory.DiscreteBifibration
public import PaperLib.CategoryTheory.Monoidal.PartiallyMonoidal
public import PaperLib.CategoryTheory.Monoidal.PartiallyPromonoidal
public import PaperLib.CategoryTheory.Monoidal.PromonoidalMonoidal
public import Papers.arxiv_2206_09678.PromonoidalSlice

/-!
# Categorical Correspondences: Monoidal, Promonoidal, Partially Monoidal, and Fibrations

Formalization of Section 2.1 (Day's Theorem 1, `prop:monoidal_promonoidal`) and Appendix A
(Proposition `prop:partpro`, Bénabou's cosieve correspondence, the Bénabou–Loregian equivalence
between profunctors and two-sided discrete fibrations, and the maximal partial tensor span 2-cell
into `Sec(⊗)` applied both abstractly and to the spacetime slice category `SliceObj τ`) of
Hefford and Kissinger, *On the Pre- and Promonoidal Structure of Spacetime* (`arXiv:2206.09678v1`).

All declarations live strictly in `namespace Papers.«arxiv-2206.09678»` and are proved under
standard Lean axioms.
-/

public section

universe u v u₁ v₁ u₂ v₂ w

namespace Papers.arxiv_2206_09678

open CategoryTheory Opposite Promonoidal TauCeti.Manifold
open scoped Manifold

/-! ### 1. Section 2.1: Day's Monoidal–Promonoidal Correspondence (`prop:monoidal_promonoidal`) -/

section MonoidalPromonoidal

/-- Every monoidal category `C` is canonically a promonoidal category (`prop:monoidal_promonoidal`,
Day). -/
@[instance_reducible]
noncomputable def monoidalToPromonoidal (C : Type u) [Category.{v} C] [MonoidalCategory C] :
    PromonoidalCategory.{v} C :=
  PromonoidalCategory.ofMonoidalCategory C

/-- Every binary tensor fiber of `monoidalToPromonoidal C` is representable by `X ⊗ Y`. -/
theorem monoidalToPromonoidal_tensor_isRepresentable (C : Type u) [Category.{v} C]
    [MonoidalCategory C] (X Y : C) :
    ((monoidalToPromonoidal C).tensor.obj (X, Y)).IsRepresentable :=
  PromonoidalCategory.ofMonoidalCategory_tensor_isRepresentable C X Y

/-- The unit presheaf of `monoidalToPromonoidal C` is representable by `𝟙_ C`. -/
theorem monoidalToPromonoidal_unit_isRepresentable (C : Type u) [Category.{v} C]
    [MonoidalCategory C] :
    (monoidalToPromonoidal C).unit.IsRepresentable :=
  PromonoidalCategory.ofMonoidalCategory_unit_isRepresentable C

/-- Every symmetric monoidal category `C` is canonically a symmetric promonoidal category. -/
@[instance_reducible]
noncomputable def symmetricMonoidalToPromonoidal (C : Type u) [Category.{v} C]
    [MonoidalCategory C] [SymmetricCategory C] :
    SymmetricPromonoidalCategory.{v, u, v} C :=
  SymmetricPromonoidalCategory.ofSymmetricCategory C

/-- Converse of Day's theorem: every promonoidal category whose binary tensor fibers and unit
presheaf are representable carries a canonical monoidal structure. -/
@[instance_reducible]
noncomputable def promonoidalToMonoidal (C : Type u) [Category.{v} C] [PromonoidalCategory.{w} C]
    [∀ X Y : C, (PromonoidalCategory.tensor.obj (X, Y)).IsRepresentable]
    [(PromonoidalCategory.unit (C := C)).IsRepresentable] :
    MonoidalCategory C :=
  PromonoidalCategory.toMonoidalCategory C

/-- Symmetric converse of Day's theorem: representable symmetric promonoidal categories are
symmetric monoidal. -/
@[instance_reducible]
noncomputable def symmetricPromonoidalToSymmetric (C : Type u) [Category.{v} C]
    [SymmetricPromonoidalCategory.{v, u, w} C]
    [∀ X Y : C, (PromonoidalCategory.tensor.obj (X, Y)).IsRepresentable]
    [(PromonoidalCategory.unit (C := C)).IsRepresentable] :
    let : MonoidalCategory C := PromonoidalCategory.toMonoidalCategory C
    SymmetricCategory C :=
  SymmetricPromonoidalCategory.toSymmetricCategory C

end MonoidalPromonoidal

/-! ### 2. Appendix A: Cosieve Partially Monoidal and Promonoidal Categories (`prop:partpro`) -/

section PartiallyMonoidalCorrespondence

/-- Proposition `prop:partpro` (forward): every partially monoidal category whose tensor partial
functor has a cosieve domain leg carries a canonical promonoidal structure. -/
@[instance_reducible]
noncomputable def cosievePartiallyMonoidalToPromonoidal (C : Type u) [Category.{v} C]
    [pm : PartiallyMonoidalCategory C] [pm.tensor.IsCosieve] :
    PromonoidalCategory.{v} C :=
  PartiallyMonoidalCategory.toPromonoidalCategory C

/-- Proposition `prop:partpro`: the unit presheaf of `cosievePartiallyMonoidalToPromonoidal C` is
representable (by `pm.tensorUnit`). -/
theorem cosievePartiallyMonoidalToPromonoidal_unit_isRepresentable (C : Type u) [Category.{v} C]
    [pm : PartiallyMonoidalCategory C] [pm.tensor.IsCosieve] :
    (cosievePartiallyMonoidalToPromonoidal C).unit.IsRepresentable :=
  PartiallyMonoidalCategory.toPromonoidalCategory_unit_isRepresentable C

/-- Proposition `prop:partpro`: every binary tensor fiber of
`cosievePartiallyMonoidalToPromonoidal C` is either representable or pointwise empty. -/
theorem cosievePartiallyMonoidalToPromonoidal_tensor_isRepresentable_or_isEmpty (C : Type u)
    [Category.{v} C] [pm : PartiallyMonoidalCategory C] [pm.tensor.IsCosieve] (p : C × C) :
    PartialFunctor.representableProperty.{u} (cosievePartiallyMonoidalToPromonoidal C).tensor p ∨
      ∀ d : Cᵒᵖ, IsEmpty (((cosievePartiallyMonoidalToPromonoidal C).tensor.obj p).obj d) :=
  PartiallyMonoidalCategory.toPromonoidalCategory_tensor_isRepresentable_or_isEmpty C p

/-- Non-vacuity witness for Proposition `prop:partpro`: there exists a non-discrete, strictly
partial cosieve partially monoidal category whose induced promonoidal structure has both a
representable fiber and a pointwise empty fiber. -/
theorem exists_strictly_partial_cosieve_promonoidal :
    ∃ (C : Type) (_ : SmallCategory C) (pm : PartiallyMonoidalCategory C)
      (_ : pm.tensor.IsCosieve),
      (∃ (x y : C) (_ : x ⟶ y), x ≠ y) ∧
      (∃ p : C × C,
        PartialFunctor.representableProperty.{0}
          (cosievePartiallyMonoidalToPromonoidal C).tensor p) ∧
      (∃ q : C × C,
        ∀ d : Cᵒᵖ,
          IsEmpty (((cosievePartiallyMonoidalToPromonoidal C).tensor.obj q).obj d)) :=
  PartiallyMonoidalCategory.exists_strictly_partial_promonoidal

/-- Proposition `prop:partpro` (converse cosieve extraction, `proof:partpro`): given a promonoidal
category whose binary tensor fibers are each representable or empty, the full subcategory of
`C × C` spanned by representable pairs defines a partial tensor `C × C ⇀ C` whose left leg is a
cosieve (discrete opfibration). -/
noncomputable def promonoidalRepresentableOrEmptyPartialTensor (C : Type u) [Category.{v} C]
    [PromonoidalCategory.{v} C]
    (hP : ∀ p : C × C,
      PartialFunctor.representableProperty.{u} (PromonoidalCategory.tensor (C := C)) p ∨
        ∀ d : Cᵒᵖ, IsEmpty (((PromonoidalCategory.tensor (C := C)).obj p).obj d)) :
    PartialFunctor.{u, v} (C × C) C :=
  PartialFunctor.ofRepresentableOrEmpty.{u} (PromonoidalCategory.tensor (C := C)) hP

/-- The left leg of `promonoidalRepresentableOrEmptyPartialTensor` is a cosieve (discrete
opfibration), proving the converse paragraph of `proof:partpro`. -/
theorem promonoidalRepresentableOrEmptyPartialTensor_isCosieve (C : Type u) [Category.{v} C]
    [PromonoidalCategory.{v} C]
    (hP : ∀ p : C × C,
      PartialFunctor.representableProperty.{u} (PromonoidalCategory.tensor (C := C)) p ∨
        ∀ d : Cᵒᵖ, IsEmpty (((PromonoidalCategory.tensor (C := C)).obj p).obj d)) :
    (promonoidalRepresentableOrEmptyPartialTensor C hP).IsCosieve :=
  PartialFunctor.ofRepresentableOrEmpty_isCosieve.{u} (PromonoidalCategory.tensor (C := C)) hP

/-- The profunctor induced by `promonoidalRepresentableOrEmptyPartialTensor` is naturally
isomorphic to the original promonoidal tensor profunctor. -/
noncomputable def promonoidalRepresentableOrEmptyTensorIso (C : Type u) [Category.{v} C]
    [PromonoidalCategory.{v} C]
    (hP : ∀ p : C × C,
      PartialFunctor.representableProperty.{u} (PromonoidalCategory.tensor (C := C)) p ∨
        ∀ d : Cᵒᵖ, IsEmpty (((PromonoidalCategory.tensor (C := C)).obj p).obj d)) :
    let : (promonoidalRepresentableOrEmptyPartialTensor C hP).IsCosieve :=
      promonoidalRepresentableOrEmptyPartialTensor_isCosieve C hP
    (promonoidalRepresentableOrEmptyPartialTensor C hP).toProfunctor ≅
      PromonoidalCategory.tensor (C := C) :=
  (PartialFunctor.ofRepresentableOrEmptyToProfunctorIso
    (PromonoidalCategory.tensor (C := C)) hP).symm

/-- Bénabou's 1–1 correspondence (forward): isomorphic cosieve partial functors induce isomorphic
profunctors. -/
noncomputable def cosievePartialFunctorIsoToProfunctorIso
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {F G : PartialFunctor.{u₁, v₁} C D} [F.IsCosieve] [G.IsCosieve]
    (e : PartialFunctor.Iso F G) :
    F.toProfunctor ≅ G.toProfunctor :=
  PartialFunctor.Iso.toProfunctorIso e

/-- Bénabou's 1–1 correspondence (converse): cosieve partial functors with isomorphic profunctors
are isomorphic as partial functors. -/
noncomputable def cosievePartialFunctorIsoOfProfunctorIso
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {F G : PartialFunctor.{u₁, v₁} C D} [F.IsCosieve] [G.IsCosieve]
    (α : F.toProfunctor ≅ G.toProfunctor) :
    PartialFunctor.Iso F G :=
  PartialFunctor.isoOfToProfunctorIso α

end PartiallyMonoidalCorrespondence

/-! ### 3. Appendix A: Bénabou–Loregian Equivalence and Span 2-Cell into `Sec(⊗)` -/

section TwoSidedFibrationAndSpan

/-- Bénabou–Loregian equivalence between profunctors `C ↛ D` and two-sided discrete fibrations
`DFib(C, D)` (Appendix A Theorem). -/
noncomputable def profunctorEquivTwoSidedDiscreteFibration
    (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D] :
    Profunctor.{max u₁ u₂ w} C D ≌ TwoSidedDiscreteFibration.{w} C D :=
  TwoSidedDiscreteFibration.equivProfunctor

/-- The maximal partial tensor `C × C ⇀ C` of a promonoidal category, defined on the full
subcategory of pairs `(b, c)` where `⊗(-, b, c)` is representable. -/
@[expose]
noncomputable def promonoidalMaximalPartialTensor (C : Type u) [Category.{v} C]
    [PromonoidalCategory.{v} C] :
    PartialFunctor.{u, v} (C × C) C :=
  PromonoidalCategory.representablePartialTensor C

/-- Canonical span functor from the maximal partial tensor into `Sec(⊗)` (Appendix A span 2-cell
in `Span(Cat)`). -/
@[expose]
noncomputable def promonoidalMaximalSpanFunctor (C : Type u) [Category.{v} C]
    [PromonoidalCategory.{v} C] :
    (promonoidalMaximalPartialTensor C).Apex ⥤
      Profunctor.Sections (PromonoidalCategory.tensor (C := C)) :=
  PromonoidalCategory.representableToSections C

/-- Strict left-leg commutation of the Appendix A span 2-cell in `Span(Cat)`. -/
theorem promonoidalMaximalSpanFunctor_comp_leftProj (C : Type u) [Category.{v} C]
    [PromonoidalCategory.{v} C] :
    promonoidalMaximalSpanFunctor C ⋙
        Profunctor.Sections.leftProj (PromonoidalCategory.tensor (C := C)) =
      (promonoidalMaximalPartialTensor C).dom :=
  PromonoidalCategory.representableToSections_comp_leftProj C

/-- Strict right-leg commutation of the Appendix A span 2-cell in `Span(Cat)`. -/
theorem promonoidalMaximalSpanFunctor_comp_rightProj (C : Type u) [Category.{v} C]
    [PromonoidalCategory.{v} C] :
    promonoidalMaximalSpanFunctor C ⋙
        Profunctor.Sections.rightProj (PromonoidalCategory.tensor (C := C)) =
      (promonoidalMaximalPartialTensor C).toFun :=
  PromonoidalCategory.representableToSections_comp_rightProj C

end TwoSidedFibrationAndSpan

/-! ### 4. Application to `SliceObj τ`: Representable Locus, Intersection Tensor, and Span -/

section SliceApplication

open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type u} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
  {τ : TimeOrientation g}

/-- On a complete boundaryless spacetime, a pair `(A, B)` of slices lies in the representable locus
`PartialFunctor.representableProperty` of the promonoidal tensor on `SliceObj τ` if and only if
`A` and `B` are jointly spacelike. -/
theorem sliceRepresentableProperty_iff_isJointlySpacelike
    [CompleteSpace E] [BoundarylessManifold I X] (A B : SliceObj τ) :
    PartialFunctor.representableProperty.{u}
        (PromonoidalCategory.tensor (C := SliceObj τ)) (A, B) ↔
      IsJointlySpacelike τ A.carrier B.carrier := by
  have hrep :
      PartialFunctor.representableProperty.{u}
          (PromonoidalCategory.tensor (C := SliceObj τ)) (A, B) ↔
        (conjPresheaf A B).IsRepresentable := by
    have hiff :=
      Promonoidal.isRepresentable_iff_exists_uliftYonedaIso.{u, u, u} (conjPresheaf A B)
    exact hiff.symm
  exact hrep.trans (conjPresheaf_isRepresentable_iff_isJointlySpacelike A B)

/-- On any jointly spacelike pair `(A, B)`, the maximal partial tensor
`promonoidalMaximalPartialTensor (SliceObj τ)` evaluates to a slice isomorphic to
`SliceObj.inter A B`. -/
noncomputable def sliceMaximalPartialTensorToFunIsoInter (A B : SliceObj τ)
    (hjoint : IsJointlySpacelike τ A.carrier B.carrier)
    (hrep : PartialFunctor.representableProperty.{u}
      (PromonoidalCategory.tensor (C := SliceObj τ)) (A, B)) :
    (promonoidalMaximalPartialTensor (SliceObj τ)).toFun.obj
        (ObjectProperty.FullSubcategory.mk (A, B) hrep) ≅
      SliceObj.inter A B := by
  let x : (promonoidalMaximalPartialTensor (SliceObj τ)).Apex :=
    ObjectProperty.FullSubcategory.mk (A, B) hrep
  let e1 : conjPresheaf A B ≅
      uliftYoneda.{u}.obj
        ((promonoidalMaximalPartialTensor (SliceObj τ)).toFun.obj x) :=
    PartialFunctor.representableIso.{u} (PromonoidalCategory.tensor (C := SliceObj τ)) x
  let e2 : conjPresheaf A B ≅ yoneda.obj (SliceObj.inter A B) :=
    conjPresheafIsoYonedaInter A B hjoint
  let eU : yoneda.obj ((promonoidalMaximalPartialTensor (SliceObj τ)).toFun.obj x) ≅
      uliftYoneda.{u}.obj
        ((promonoidalMaximalPartialTensor (SliceObj τ)).toFun.obj x) :=
    NatIso.ofComponents
      (fun Z ↦
        { hom := ↾fun f ↦ ULift.up f
          inv := ↾fun f ↦ f.down
          hom_inv_id := rfl
          inv_hom_id := rfl })
      (fun _ ↦ rfl)
  exact yoneda.preimageIso (eU ≪≫ e1.symm ≪≫ e2)

/-- Strict left- and right-leg commutation of the Appendix A span functor for `SliceObj τ`. -/
theorem sliceMaximalSpanFunctor_comp_legs (τ : TimeOrientation g) :
    (promonoidalMaximalSpanFunctor (SliceObj τ) ⋙
        Profunctor.Sections.leftProj (PromonoidalCategory.tensor (C := SliceObj τ)) =
      (promonoidalMaximalPartialTensor (SliceObj τ)).dom) ∧
    (promonoidalMaximalSpanFunctor (SliceObj τ) ⋙
        Profunctor.Sections.rightProj (PromonoidalCategory.tensor (C := SliceObj τ)) =
      (promonoidalMaximalPartialTensor (SliceObj τ)).toFun) :=
  ⟨promonoidalMaximalSpanFunctor_comp_leftProj (SliceObj τ),
   promonoidalMaximalSpanFunctor_comp_rightProj (SliceObj τ)⟩

/-- On any nonempty complete boundaryless `T1` spacetime, the unit presheaf of `(SliceObj τ, ⊗)` is
not representable, directly illustrating Appendix A's observation that a promonoidal category need
not have a representable unit and hence need not come from a partially monoidal category. -/
theorem slice_unit_not_representable
    [Nonempty X] [CompleteSpace E] [BoundarylessManifold I X] [T1Space X] :
    ¬ (PromonoidalCategory.unit (C := SliceObj τ)).IsRepresentable :=
  not_sliceUnitPresheaf_isRepresentable (τ := τ)

end SliceApplication

end Papers.arxiv_2206_09678
