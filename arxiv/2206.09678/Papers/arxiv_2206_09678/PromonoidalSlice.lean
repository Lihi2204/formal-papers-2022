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

public import PaperLib.CategoryTheory.Monoidal.Promonoidal
public import Mathlib.CategoryTheory.Yoneda
public import Papers.arxiv_2206_09678.SliceCategory

/-!
# Symmetric Promonoidal Structure and Representability on `Slice`

This module formalizes Section 4 (and Appendix Proofs `proof:oand_nat`, `proof:oand_functor`, and
`proof:sliceispro`) of Hefford and Kissinger, *On the Pre- and Promonoidal Structure of Spacetime*
(`arXiv:2206.09678v1`):

* The conjunction presheaf `conjPresheaf X Y` (`(X ⊗ Y)(Z) = 𝒫(C[Z, X] ∩ C[Z, Y])`), its left and
  right natural actions `conjMapLeft` and `conjMapRight`, their interchange law
  (`conjMapLeft_comp_conjMapRight`, Lemma `prop:oand_nat`), and the binary tensor profunctor
  `conjProfunctor` (Lemma `prop:oand_functor`).
* The unit presheaf `sliceUnitPresheaf` (`I(Z) = 𝒫(C[Z])`) and the symmetric promonoidal category
  structure on `SliceObj τ` (`instPromonoidalCategorySliceObj`,
  `instSymmetricPromonoidalCategorySliceObj`, Theorem `prop:sliceispro`), constructed via the
  triple-intersection coend identification `ConjTripleElem` (`Λ`).
* A general representability rigidity lemma (`curves_eq_curvesThroughThen_of_representableBy`) for
  curve-subset presheaves `curveSubsetPresheaf` on `SliceObj τ`.
* The representability characterization of the conjunction presheaf: `conjPresheaf X Y` is
  representable (by `SliceObj.inter X Y`) if and only if `X` and `Y` are jointly spacelike
  (`conjPresheaf_isRepresentable_iff_isJointlySpacelike`, Theorem `thm:timelike_intersection`).
* Non-representability of the unit presheaf `sliceUnitPresheaf τ` on every nonempty boundaryless
  `T1` spacetime, and in particular on 2-dimensional Minkowski space
  (`not_sliceUnitPresheaf_isRepresentable`, `not_sliceUnitPresheaf_isRepresentable_minkowski`).
-/

public section

noncomputable section

universe u

namespace Papers.arxiv_2206_09678

open CategoryTheory CategoryTheory.Limits CategoryTheory.Promonoidal Opposite Set
  TauCeti.Manifold TypeCat
open scoped ContDiff Manifold

section PromonoidalSlice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type u} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
  {τ : TimeOrientation g}

/-! ### 1. The Conjunction Presheaf and Tensor Profunctor -/

/-- An element of the conjunction presheaf `(X ⊗ Y)(Z)`: a subset of `C[Z, X] ∩ C[Z, Y]`. -/
@[ext]
structure ConjElem (X Y Z : SliceObj τ) where
  /-- The underlying set of future-directed causal curves. -/
  curves : Set (CausalCurve τ)
  /-- Every curve passes through `Z` and then both `X` and `Y`. -/
  subset : curves ⊆
    curvesThroughThen τ Z.carrier X.carrier ∩ curvesThroughThen τ Z.carrier Y.carrier

/-- Every curve in `ConjElem X Y Z` passes through `Z` and then `X`. -/
theorem ConjElem.subset_left {X Y Z : SliceObj τ} (C : ConjElem X Y Z) :
    C.curves ⊆ curvesThroughThen τ Z.carrier X.carrier :=
  C.subset.trans inter_subset_left

/-- Every curve in `ConjElem X Y Z` passes through `Z` and then `Y`. -/
theorem ConjElem.subset_right {X Y Z : SliceObj τ} (C : ConjElem X Y Z) :
    C.curves ⊆ curvesThroughThen τ Z.carrier Y.carrier :=
  C.subset.trans inter_subset_right

/-- Every curve in `ConjElem X Y Z` passes through `Z`. -/
theorem ConjElem.subset_src {X Y Z : SliceObj τ} (C : ConjElem X Y Z) :
    C.curves ⊆ curvesThrough τ Z.carrier :=
  C.subset_left.trans (curvesThroughThen_subset_left τ Z.carrier X.carrier)

/-- Every curve in `ConjElem X Y Z` passes through `Z` and then `Z`. -/
theorem ConjElem.subset_src_self {X Y Z : SliceObj τ} (C : ConjElem X Y Z) :
    C.curves ⊆ curvesThroughThen τ Z.carrier Z.carrier :=
  C.subset_src.trans (curvesThrough_subset_curvesThroughThen_self τ Z.carrier)

/-- Every curve in `ConjElem X Y Z` passes through `X`. -/
theorem ConjElem.subset_tgt_left {X Y Z : SliceObj τ} (C : ConjElem X Y Z) :
    C.curves ⊆ curvesThrough τ X.carrier :=
  C.subset_left.trans (curvesThroughThen_subset_right τ Z.carrier X.carrier)

/-- Every curve in `ConjElem X Y Z` passes through `Y`. -/
theorem ConjElem.subset_tgt_right {X Y Z : SliceObj τ} (C : ConjElem X Y Z) :
    C.curves ⊆ curvesThrough τ Y.carrier :=
  C.subset_right.trans (curvesThroughThen_subset_right τ Z.carrier Y.carrier)

/-- The conjunction presheaf `(X ⊗ Y)(-) : Sliceᵒᵖ ⥤ Type u` sending a slice `Z` to
`𝒫(C[Z, X] ∩ C[Z, Y])` and acting on morphisms by intersection. -/
@[expose] def conjPresheaf (X Y : SliceObj τ) : (SliceObj τ)ᵒᵖ ⥤ Type u where
  obj Z := ConjElem X Y Z.unop
  map {Z Z'} S := ↾fun C ↦
    ⟨C.curves ∩ S.unop.curves, fun _ ⟨hC, hS⟩ ↦
      ⟨curvesThroughThen_trans τ Z'.unop.carrier Z.unop.carrier X.carrier
          ⟨S.unop.subset hS, (C.subset hC).1⟩,
        curvesThroughThen_trans τ Z'.unop.carrier Z.unop.carrier Y.carrier
          ⟨S.unop.subset hS, (C.subset hC).2⟩⟩⟩
  map_id Z := ConcreteCategory.ext_apply fun C ↦ ConjElem.ext (inter_eq_left.mpr C.subset_src)
  map_comp f g := ConcreteCategory.ext_apply fun C ↦ ConjElem.ext <| by
    ext γ
    change γ ∈ C.curves ∩ (g.unop.curves ∩ f.unop.curves) ↔
      γ ∈ (C.curves ∩ f.unop.curves) ∩ g.unop.curves
    simp only [mem_inter_iff]; tauto

theorem conjPresheaf_obj (X Y : SliceObj τ) (Z : (SliceObj τ)ᵒᵖ) :
    (conjPresheaf X Y).obj Z = ConjElem X Y Z.unop := rfl

@[simp] theorem conjPresheaf_map_curves {X Y : SliceObj τ} {Z Z' : (SliceObj τ)ᵒᵖ}
    (S : Z ⟶ Z') (C : ConjElem X Y Z.unop) :
    ((conjPresheaf X Y).map S C).curves = C.curves ∩ S.unop.curves := rfl

/-- Left natural action `(S ⊗ Y) : (X ⊗ Y)(-) ⟶ (X' ⊗ Y)(-)` induced by `S : X ⟶ X'`. -/
@[expose] def conjMapLeft {X X' : SliceObj τ} (S : X ⟶ X') (Y : SliceObj τ) :
    conjPresheaf X Y ⟶ conjPresheaf X' Y where
  app Z := ↾fun C ↦
    ⟨C.curves ∩ S.curves, fun _ ⟨hC, hS⟩ ↦
      ⟨curvesThroughThen_trans τ Z.unop.carrier X.carrier X'.carrier
          ⟨(C.subset hC).1, S.subset hS⟩,
        (C.subset hC).2⟩⟩
  naturality {_ _} _ := ConcreteCategory.ext_apply fun _ ↦ ConjElem.ext (inter_right_comm _ _ _)

@[simp] theorem conjMapLeft_app_curves {X X' : SliceObj τ} (S : X ⟶ X') (Y : SliceObj τ)
    (Z : (SliceObj τ)ᵒᵖ) (C : ConjElem X Y Z.unop) :
    ((conjMapLeft S Y).app Z C).curves = C.curves ∩ S.curves := rfl

/-- Right natural action `(X ⊗ T) : (X ⊗ Y)(-) ⟶ (X ⊗ Y')(-)` induced by `T : Y ⟶ Y'`. -/
@[expose] def conjMapRight (X : SliceObj τ) {Y Y' : SliceObj τ} (T : Y ⟶ Y') :
    conjPresheaf X Y ⟶ conjPresheaf X Y' where
  app Z := ↾fun C ↦
    ⟨C.curves ∩ T.curves, fun _ ⟨hC, hT⟩ ↦
      ⟨(C.subset hC).1,
        curvesThroughThen_trans τ Z.unop.carrier Y.carrier Y'.carrier
          ⟨(C.subset hC).2, T.subset hT⟩⟩⟩
  naturality {_ _} _ := ConcreteCategory.ext_apply fun _ ↦ ConjElem.ext (inter_right_comm _ _ _)

@[simp] theorem conjMapRight_app_curves (X : SliceObj τ) {Y Y' : SliceObj τ} (T : Y ⟶ Y')
    (Z : (SliceObj τ)ᵒᵖ) (C : ConjElem X Y Z.unop) :
    ((conjMapRight X T).app Z C).curves = C.curves ∩ T.curves := rfl

/-- Interchange law for the left and right actions on the conjunction presheaf:
`(S ⊗ Y) ≫ (X' ⊗ T) = (X ⊗ T) ≫ (S ⊗ Y')`. -/
theorem conjMapLeft_comp_conjMapRight {X X' Y Y' : SliceObj τ} (S : X ⟶ X') (T : Y ⟶ Y') :
    conjMapLeft S Y ≫ conjMapRight X' T = conjMapRight X T ≫ conjMapLeft S Y' :=
  NatTrans.ext <| funext fun _ ↦ ConcreteCategory.ext_apply fun _ ↦
    ConjElem.ext (inter_right_comm _ _ _)

/-- The conjunction tensor profunctor `Slice × Slice ⥤ Sliceᵒᵖ ⥤ Type u` sending `(X, Y)` to
`conjPresheaf X Y` and `(S, T)` to `conjMapLeft S Y ≫ conjMapRight X' T`. -/
@[expose] def conjProfunctor (τ : TimeOrientation g) :
    Profunctor.{u} (SliceObj τ × SliceObj τ) (SliceObj τ) where
  obj XY := conjPresheaf XY.1 XY.2
  map {XY XY'} fg := conjMapLeft fg.1 XY.2 ≫ conjMapRight XY'.1 fg.2
  map_id XY := NatTrans.ext <| funext fun _ ↦ ConcreteCategory.ext_apply fun C ↦ ConjElem.ext <| by
    change (C.curves ∩ curvesThrough τ XY.1.carrier) ∩ curvesThrough τ XY.2.carrier = C.curves
    rw [inter_eq_left.mpr C.subset_tgt_left, inter_eq_left.mpr C.subset_tgt_right]
  map_comp fg fg' := NatTrans.ext <| funext fun _ ↦ ConcreteCategory.ext_apply fun C ↦
    ConjElem.ext <| by
      ext γ
      change γ ∈ (C.curves ∩ (fg.1.curves ∩ fg'.1.curves)) ∩ (fg.2.curves ∩ fg'.2.curves) ↔
        γ ∈ (((C.curves ∩ fg.1.curves) ∩ fg.2.curves) ∩ fg'.1.curves) ∩ fg'.2.curves
      simp only [mem_inter_iff]; tauto

theorem conjProfunctor_obj (τ : TimeOrientation g) (XY : SliceObj τ × SliceObj τ) :
    (conjProfunctor τ).obj XY = conjPresheaf XY.1 XY.2 := rfl

@[simp] theorem conjProfunctor_map_app_curves {X X' Y Y' : SliceObj τ}
    (S : X ⟶ X') (T : Y ⟶ Y') (Z : (SliceObj τ)ᵒᵖ) (C : ConjElem X Y Z.unop) :
    ((((conjProfunctor τ).map ((S, T) : (X, Y) ⟶ (X', Y'))).app Z) C).curves =
      C.curves ∩ S.curves ∩ T.curves := rfl

/-! ### 2. The Unit Presheaf and Symmetric Promonoidal Structure -/

/-- An element of the unit presheaf `I(Z)`: a subset of `C[Z]`. -/
@[ext]
structure UnitElem (Z : SliceObj τ) where
  /-- The underlying set of future-directed causal curves. -/
  curves : Set (CausalCurve τ)
  /-- Every curve passes through `Z`. -/
  subset : curves ⊆ curvesThrough τ Z.carrier

/-- The unit presheaf `I : Sliceᵒᵖ ⥤ Type u` sending `Z` to `𝒫(C[Z])` and acting on morphisms
by intersection. -/
@[expose] def sliceUnitPresheaf (τ : TimeOrientation g) : (SliceObj τ)ᵒᵖ ⥤ Type u where
  obj Z := UnitElem Z.unop
  map {Z Z'} S := ↾fun C ↦
    ⟨C.curves ∩ S.unop.curves,
      inter_subset_right.trans
        (S.unop.subset.trans (curvesThroughThen_subset_left τ Z'.unop.carrier Z.unop.carrier))⟩
  map_id Z := ConcreteCategory.ext_apply fun C ↦ UnitElem.ext (inter_eq_left.mpr C.subset)
  map_comp f g := ConcreteCategory.ext_apply fun C ↦ UnitElem.ext <| by
    ext γ
    change γ ∈ C.curves ∩ (g.unop.curves ∩ f.unop.curves) ↔
      γ ∈ (C.curves ∩ f.unop.curves) ∩ g.unop.curves
    simp only [mem_inter_iff]; tauto

theorem sliceUnitPresheaf_obj (τ : TimeOrientation g) (Z : (SliceObj τ)ᵒᵖ) :
    (sliceUnitPresheaf τ).obj Z = UnitElem Z.unop := rfl

@[simp] theorem sliceUnitPresheaf_map_curves {Z Z' : (SliceObj τ)ᵒᵖ}
    (S : Z ⟶ Z') (C : UnitElem Z.unop) :
    ((sliceUnitPresheaf τ).map S C).curves = C.curves ∩ S.unop.curves := rfl

/-- An element of the ternary conjunction set `Λ(W, X, Y, Z) = 𝒫(C[W, X] ∩ C[W, Y] ∩ C[W, Z])`. -/
@[ext]
structure ConjTripleElem (W X Y Z : SliceObj τ) where
  /-- The underlying set of future-directed causal curves. -/
  curves : Set (CausalCurve τ)
  /-- Every curve passes through `W` and then each of `X`, `Y`, and `Z`. -/
  subset : curves ⊆
    curvesThroughThen τ W.carrier X.carrier ∩
      curvesThroughThen τ W.carrier Y.carrier ∩
      curvesThroughThen τ W.carrier Z.carrier

private theorem conjAssocLeft_inter_subset {X Y Z W A : SliceObj τ}
    (pAZ : ConjElem A Z W) (pXY : ConjElem X Y A) :
    pAZ.curves ∩ pXY.curves ⊆
      curvesThroughThen τ W.carrier X.carrier ∩
        curvesThroughThen τ W.carrier Y.carrier ∩
        curvesThroughThen τ W.carrier Z.carrier :=
  fun _ ⟨h1, h2⟩ ↦
    ⟨⟨curvesThroughThen_trans τ W.carrier A.carrier X.carrier
        ⟨(pAZ.subset h1).1, (pXY.subset h2).1⟩,
      curvesThroughThen_trans τ W.carrier A.carrier Y.carrier
        ⟨(pAZ.subset h1).1, (pXY.subset h2).2⟩⟩,
      (pAZ.subset h1).2⟩

private theorem conjAssocRight_inter_subset {X Y Z W A : SliceObj τ}
    (pXA : ConjElem X A W) (pYZ : ConjElem Y Z A) :
    pXA.curves ∩ pYZ.curves ⊆
      curvesThroughThen τ W.carrier X.carrier ∩
        curvesThroughThen τ W.carrier Y.carrier ∩
        curvesThroughThen τ W.carrier Z.carrier :=
  fun _ ⟨h1, h2⟩ ↦
    ⟨⟨(pXA.subset h1).1,
      curvesThroughThen_trans τ W.carrier A.carrier Y.carrier
        ⟨(pXA.subset h1).2, (pYZ.subset h2).1⟩⟩,
      curvesThroughThen_trans τ W.carrier A.carrier Z.carrier
        ⟨(pXA.subset h1).2, (pYZ.subset h2).2⟩⟩

private def conjTripleToAssocLeftPair {W X Y Z : SliceObj τ} (S : ConjTripleElem W X Y Z) :
    ConjElem W Z W × ConjElem X Y W :=
  (⟨S.curves, fun _ h ↦
      ⟨curvesThrough_subset_curvesThroughThen_self τ W.carrier
          (curvesThroughThen_subset_left τ W.carrier Z.carrier (S.subset h).2),
        (S.subset h).2⟩⟩,
    ⟨S.curves, fun _ h ↦ (S.subset h).1⟩)

private def conjTripleToAssocRightPair {W X Y Z : SliceObj τ} (S : ConjTripleElem W X Y Z) :
    ConjElem X W W × ConjElem Y Z W :=
  (⟨S.curves, fun _ h ↦
      ⟨(S.subset h).1.1,
        curvesThrough_subset_curvesThroughThen_self τ W.carrier
          (curvesThroughThen_subset_left τ W.carrier X.carrier (S.subset h).1.1)⟩⟩,
    ⟨S.curves, fun _ h ↦ ⟨(S.subset h).1.2, (S.subset h).2⟩⟩)

/-- Canonical isomorphism between the left-associated coend
`∫^ A, (A ⊗ Z)(W) × (X ⊗ Y)(A)` and `ConjTripleElem W X Y Z`. -/
def conjAssocLeftIsoTriple (X Y Z W : SliceObj τ) :
    ExplicitAssocLeft (conjProfunctor τ) X Y Z W ≅ ConjTripleElem W X Y Z where
  hom := ↾Quot.lift
    (fun ⟨_, pAZ, pXY⟩ ↦ ⟨pAZ.curves ∩ pXY.curves, conjAssocLeft_inter_subset pAZ pXY⟩)
    (fun _ _ h ↦ by
      cases h with
      | mk f y =>
        rcases y with ⟨pAZ, pXY⟩
        apply ConjTripleElem.ext
        ext γ
        change γ ∈ pAZ.curves ∩ (pXY.curves ∩ f.curves) ↔
          γ ∈ (pAZ.curves ∩ f.curves ∩ (𝟙 Z : Z ⟶ Z).curves) ∩ pXY.curves
        simp only [SliceHom.id_curves, mem_inter_iff]
        exact ⟨fun ⟨hAZ, hXY, hf⟩ ↦ ⟨⟨⟨hAZ, hf⟩, pAZ.subset_tgt_right hAZ⟩, hXY⟩,
          fun ⟨⟨⟨hAZ, hf⟩, _⟩, hXY⟩ ↦ ⟨hAZ, hXY, hf⟩⟩)
  inv := ↾fun S ↦ Quot.mk _ ⟨W, conjTripleToAssocLeftPair S⟩
  hom_inv_id := ConcreteCategory.ext_apply fun z ↦ by
    refine Quot.inductionOn z fun ⟨A, pAZ, pXY⟩ ↦ ?_
    let fS : W ⟶ A := ⟨pAZ.curves, pAZ.subset_left⟩
    let q1 : ConjElem W Z W :=
      ⟨pAZ.curves, fun _ h ↦ ⟨pAZ.subset_src_self h, (pAZ.subset h).2⟩⟩
    have hstep1 :
        Quot.mk (Types.coendRel (explicitAssocLeftDiagram (conjProfunctor τ) X Y Z W))
          ⟨W, (q1, ((conjProfunctor τ).obj (X, Y)).map fS.op pXY)⟩ =
        Quot.mk _ ⟨A, (((tensorRight (conjProfunctor τ) Z).map fS).app (op W) q1, pXY)⟩ :=
      Quot.sound (Types.coendRel.mk
        (F := explicitAssocLeftDiagram (conjProfunctor τ) X Y Z W) fS (q1, pXY))
    have hq1_eq : ((tensorRight (conjProfunctor τ) Z).map fS).app (op W) q1 = pAZ := by
      apply ConjElem.ext; ext γ
      change γ ∈ (pAZ.curves ∩ pAZ.curves) ∩ curvesThrough τ Z.carrier ↔ γ ∈ pAZ.curves
      simp only [mem_inter_iff]
      exact ⟨fun h ↦ h.1.1, fun h ↦ ⟨⟨h, h⟩, pAZ.subset_tgt_right h⟩⟩
    rw [hq1_eq] at hstep1
    let S : ConjTripleElem W X Y Z := ⟨pAZ.curves ∩ pXY.curves, conjAssocLeft_inter_subset pAZ pXY⟩
    let fST : W ⟶ W :=
      ⟨S.curves, fun _ h ↦
        curvesThrough_subset_curvesThroughThen_self τ W.carrier
          (curvesThroughThen_subset_left τ W.carrier Z.carrier (S.subset h).2)⟩
    let q2 : ConjElem X Y W := (conjTripleToAssocLeftPair S).2
    have hstep2 :
        Quot.mk (Types.coendRel (explicitAssocLeftDiagram (conjProfunctor τ) X Y Z W))
          ⟨W, (q1, ((conjProfunctor τ).obj (X, Y)).map fST.op q2)⟩ =
        Quot.mk _ ⟨W, (((tensorRight (conjProfunctor τ) Z).map fST).app (op W) q1, q2)⟩ :=
      Quot.sound (Types.coendRel.mk
        (F := explicitAssocLeftDiagram (conjProfunctor τ) X Y Z W) fST (q1, q2))
    have hleft : ((conjProfunctor τ).obj (X, Y)).map fS.op pXY =
        ((conjProfunctor τ).obj (X, Y)).map fST.op q2 := by
      apply ConjElem.ext; ext γ
      change γ ∈ pXY.curves ∩ pAZ.curves ↔
        γ ∈ (pAZ.curves ∩ pXY.curves) ∩ (pAZ.curves ∩ pXY.curves)
      simp only [mem_inter_iff]; tauto
    have hright : ((tensorRight (conjProfunctor τ) Z).map fST).app (op W) q1 =
        (conjTripleToAssocLeftPair S).1 := by
      apply ConjElem.ext; ext γ
      change γ ∈ (pAZ.curves ∩ (pAZ.curves ∩ pXY.curves)) ∩ curvesThrough τ Z.carrier ↔
        γ ∈ pAZ.curves ∩ pXY.curves
      simp only [mem_inter_iff]
      exact ⟨fun h ↦ h.1.2, fun h ↦ ⟨⟨h.1, h⟩, pAZ.subset_tgt_right h.1⟩⟩
    have hgoal :
        Quot.mk (Types.coendRel (explicitAssocLeftDiagram (conjProfunctor τ) X Y Z W))
          ⟨W, conjTripleToAssocLeftPair S⟩ =
        Quot.mk (Types.coendRel (explicitAssocLeftDiagram (conjProfunctor τ) X Y Z W))
          ⟨A, (pAZ, pXY)⟩ := by
      rw [← hstep1, hleft, hstep2, hright]; rfl
    exact hgoal
  inv_hom_id := ConcreteCategory.ext_apply fun S ↦ ConjTripleElem.ext <| by
    ext γ
    change γ ∈ S.curves ∩ S.curves ↔ γ ∈ S.curves
    simp only [mem_inter_iff, and_self]

/-- Canonical isomorphism between the right-associated coend
`∫^ A, (X ⊗ A)(W) × (Y ⊗ Z)(A)` and `ConjTripleElem W X Y Z`. -/
def conjAssocRightIsoTriple (X Y Z W : SliceObj τ) :
    ExplicitAssocRight (conjProfunctor τ) X Y Z W ≅ ConjTripleElem W X Y Z where
  hom := ↾Quot.lift
    (fun ⟨_, pXA, pYZ⟩ ↦ ⟨pXA.curves ∩ pYZ.curves, conjAssocRight_inter_subset pXA pYZ⟩)
    (fun _ _ h ↦ by
      cases h with
      | mk f y =>
        rcases y with ⟨pXA, pYZ⟩
        apply ConjTripleElem.ext; ext γ
        change γ ∈ pXA.curves ∩ (pYZ.curves ∩ f.curves) ↔
          γ ∈ (pXA.curves ∩ (𝟙 X : X ⟶ X).curves ∩ f.curves) ∩ pYZ.curves
        simp only [SliceHom.id_curves, mem_inter_iff]
        exact ⟨fun ⟨hXA, hYZ, hf⟩ ↦ ⟨⟨⟨hXA, pXA.subset_tgt_left hXA⟩, hf⟩, hYZ⟩,
          fun ⟨⟨⟨hXA, _⟩, hf⟩, hYZ⟩ ↦ ⟨hXA, hYZ, hf⟩⟩)
  inv := ↾fun S ↦ Quot.mk _ ⟨W, conjTripleToAssocRightPair S⟩
  hom_inv_id := ConcreteCategory.ext_apply fun z ↦ by
    refine Quot.inductionOn z fun ⟨A, pXA, pYZ⟩ ↦ ?_
    let fS : W ⟶ A := ⟨pXA.curves, pXA.subset_right⟩
    let q1 : ConjElem X W W :=
      ⟨pXA.curves, fun _ h ↦ ⟨(pXA.subset h).1, pXA.subset_src_self h⟩⟩
    have hstep1 :
        Quot.mk (Types.coendRel (explicitAssocRightDiagram (conjProfunctor τ) X Y Z W))
          ⟨W, (q1, ((conjProfunctor τ).obj (Y, Z)).map fS.op pYZ)⟩ =
        Quot.mk _ ⟨A, (((tensorLeft (conjProfunctor τ) X).map fS).app (op W) q1, pYZ)⟩ :=
      Quot.sound (Types.coendRel.mk
        (F := explicitAssocRightDiagram (conjProfunctor τ) X Y Z W) fS (q1, pYZ))
    have hq1_eq : ((tensorLeft (conjProfunctor τ) X).map fS).app (op W) q1 = pXA := by
      apply ConjElem.ext; ext γ
      change γ ∈ (pXA.curves ∩ curvesThrough τ X.carrier) ∩ pXA.curves ↔ γ ∈ pXA.curves
      simp only [mem_inter_iff]
      exact ⟨fun h ↦ h.1.1, fun h ↦ ⟨⟨h, pXA.subset_tgt_left h⟩, h⟩⟩
    rw [hq1_eq] at hstep1
    let S : ConjTripleElem W X Y Z :=
      ⟨pXA.curves ∩ pYZ.curves, conjAssocRight_inter_subset pXA pYZ⟩
    let fST : W ⟶ W :=
      ⟨S.curves, fun _ h ↦
        curvesThrough_subset_curvesThroughThen_self τ W.carrier
          (curvesThroughThen_subset_left τ W.carrier X.carrier (S.subset h).1.1)⟩
    let q2 : ConjElem Y Z W := (conjTripleToAssocRightPair S).2
    have hstep2 :
        Quot.mk (Types.coendRel (explicitAssocRightDiagram (conjProfunctor τ) X Y Z W))
          ⟨W, (q1, ((conjProfunctor τ).obj (Y, Z)).map fST.op q2)⟩ =
        Quot.mk _ ⟨W, (((tensorLeft (conjProfunctor τ) X).map fST).app (op W) q1, q2)⟩ :=
      Quot.sound (Types.coendRel.mk
        (F := explicitAssocRightDiagram (conjProfunctor τ) X Y Z W) fST (q1, q2))
    have hleft : ((conjProfunctor τ).obj (Y, Z)).map fS.op pYZ =
        ((conjProfunctor τ).obj (Y, Z)).map fST.op q2 := by
      apply ConjElem.ext; ext γ
      change γ ∈ pYZ.curves ∩ pXA.curves ↔
        γ ∈ (pXA.curves ∩ pYZ.curves) ∩ (pXA.curves ∩ pYZ.curves)
      simp only [mem_inter_iff]; tauto
    have hright : ((tensorLeft (conjProfunctor τ) X).map fST).app (op W) q1 =
        (conjTripleToAssocRightPair S).1 := by
      apply ConjElem.ext; ext γ
      change γ ∈ (pXA.curves ∩ curvesThrough τ X.carrier) ∩ (pXA.curves ∩ pYZ.curves) ↔
        γ ∈ pXA.curves ∩ pYZ.curves
      simp only [mem_inter_iff]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨h.1, pXA.subset_tgt_left h.1⟩, h⟩⟩
    have hgoal :
        Quot.mk (Types.coendRel (explicitAssocRightDiagram (conjProfunctor τ) X Y Z W))
          ⟨W, conjTripleToAssocRightPair S⟩ =
        Quot.mk (Types.coendRel (explicitAssocRightDiagram (conjProfunctor τ) X Y Z W))
          ⟨A, (pXA, pYZ)⟩ := by
      rw [← hstep1, hleft, hstep2, hright]; rfl
    exact hgoal
  inv_hom_id := ConcreteCategory.ext_apply fun S ↦ ConjTripleElem.ext <| by
    ext γ
    change γ ∈ S.curves ∩ S.curves ↔ γ ∈ S.curves
    simp only [mem_inter_iff, and_self]

/-- Componentwise associator isomorphism for `conjProfunctor τ`, factoring through
`ConjTripleElem W X Y Z`. -/
def conjAssociatorIso (X Y Z W : SliceObj τ) :
    ExplicitAssocLeft (conjProfunctor τ) X Y Z W ≅
      ExplicitAssocRight (conjProfunctor τ) X Y Z W :=
  conjAssocLeftIsoTriple X Y Z W ≪≫ (conjAssocRightIsoTriple X Y Z W).symm

/-- Left unitor equivalence `∫^ A, I(A) × (A ⊗ Y)(W) ≃ (W ⟶ Y)`. -/
def conjLeftUnitorEquiv (Y W : SliceObj τ) :
    ((leftUnitorProf (conjProfunctor τ) (sliceUnitPresheaf τ)).obj Y).obj (op W) ≃ (W ⟶ Y) where
  toFun := leftUnitorProf.desc
    (fun _ j pAY ↦ ⟨j.curves ∩ pAY.curves, inter_subset_right.trans pAY.subset_right⟩)
    (fun f j pAY ↦ by
      apply SliceObj.hom_ext; ext γ
      change γ ∈ (j.curves ∩ f.curves) ∩ pAY.curves ↔
        γ ∈ j.curves ∩ ((pAY.curves ∩ f.curves) ∩ curvesThrough τ Y.carrier)
      simp only [mem_inter_iff]
      exact ⟨fun ⟨⟨hj, hf⟩, hp⟩ ↦ ⟨hj, ⟨hp, hf⟩, pAY.subset_tgt_right hp⟩,
        fun ⟨hj, ⟨hp, hf⟩, _⟩ ↦ ⟨⟨hj, hf⟩, hp⟩⟩)
  invFun S :=
    leftUnitorProf.mk (conjProfunctor τ) (sliceUnitPresheaf τ) Y W W
      ⟨S.curves, S.subset.trans (curvesThroughThen_subset_left τ W.carrier Y.carrier)⟩
      ⟨S.curves, fun _ h ↦
        ⟨curvesThrough_subset_curvesThroughThen_self τ W.carrier
            (curvesThroughThen_subset_left τ W.carrier Y.carrier (S.subset h)),
          S.subset h⟩⟩
  left_inv z := by
    refine leftUnitorProf.inductionOn z fun A j pAY ↦ ?_
    let fS : W ⟶ A := ⟨pAY.curves, pAY.subset_left⟩
    let q1 : ConjElem W Y W :=
      ⟨pAY.curves, fun _ h ↦ ⟨pAY.subset_src_self h, (pAY.subset h).2⟩⟩
    have hstep1 := leftUnitorProf.mk_eq_of_map (P := conjProfunctor τ) (J := sliceUnitPresheaf τ)
      (Y := Y) (W := W) fS j q1
    have hq1_eq : ((conjProfunctor τ).map ((fS, 𝟙 Y) : (W, Y) ⟶ (A, Y))).app (op W) q1 = pAY := by
      apply ConjElem.ext; ext γ
      change γ ∈ (pAY.curves ∩ pAY.curves) ∩ curvesThrough τ Y.carrier ↔ γ ∈ pAY.curves
      simp only [mem_inter_iff]
      exact ⟨fun h ↦ h.1.1, fun h ↦ ⟨⟨h, h⟩, pAY.subset_tgt_right h⟩⟩
    rw [hq1_eq] at hstep1
    let S : W ⟶ Y := ⟨j.curves ∩ pAY.curves, inter_subset_right.trans pAY.subset_right⟩
    let fST : W ⟶ W :=
      ⟨S.curves, (S.subset.trans (curvesThroughThen_subset_left τ W.carrier Y.carrier)).trans
        (curvesThrough_subset_curvesThroughThen_self τ W.carrier)⟩
    let j' : UnitElem W :=
      ⟨S.curves, S.subset.trans (curvesThroughThen_subset_left τ W.carrier Y.carrier)⟩
    have hstep2 := leftUnitorProf.mk_eq_of_map (P := conjProfunctor τ) (J := sliceUnitPresheaf τ)
      (Y := Y) (W := W) fST j' q1
    have hleft : (sliceUnitPresheaf τ).map fS.op j = (sliceUnitPresheaf τ).map fST.op j' := by
      apply UnitElem.ext; ext γ
      change γ ∈ j.curves ∩ pAY.curves ↔
        γ ∈ (j.curves ∩ pAY.curves) ∩ (j.curves ∩ pAY.curves)
      simp only [mem_inter_iff]; tauto
    have hright : ((conjProfunctor τ).map ((fST, 𝟙 Y) : (W, Y) ⟶ (W, Y))).app (op W) q1 =
        ⟨S.curves, fun _ h ↦
          ⟨curvesThrough_subset_curvesThroughThen_self τ W.carrier
              (curvesThroughThen_subset_left τ W.carrier Y.carrier (S.subset h)),
            S.subset h⟩⟩ := by
      apply ConjElem.ext; ext γ
      change γ ∈ (pAY.curves ∩ (j.curves ∩ pAY.curves)) ∩ curvesThrough τ Y.carrier ↔
        γ ∈ j.curves ∩ pAY.curves
      simp only [mem_inter_iff]
      exact ⟨fun h ↦ h.1.2, fun h ↦ ⟨⟨h.2, h⟩, pAY.subset_tgt_right h.2⟩⟩
    change leftUnitorProf.mk (conjProfunctor τ) (sliceUnitPresheaf τ) Y W W j'
        ⟨S.curves, fun _ h ↦
          ⟨curvesThrough_subset_curvesThroughThen_self τ W.carrier
              (curvesThroughThen_subset_left τ W.carrier Y.carrier (S.subset h)),
            S.subset h⟩⟩ =
      leftUnitorProf.mk (conjProfunctor τ) (sliceUnitPresheaf τ) Y W A j pAY
    rw [← hstep1, hleft, hstep2, hright]
  right_inv S := by
    apply SliceObj.hom_ext; ext γ
    change γ ∈ S.curves ∩ S.curves ↔ γ ∈ S.curves
    simp only [mem_inter_iff, and_self]

/-- Right unitor equivalence `∫^ A, I(A) × (X ⊗ A)(W) ≃ (W ⟶ X)`. -/
def conjRightUnitorEquiv (X W : SliceObj τ) :
    ((rightUnitorProf (conjProfunctor τ) (sliceUnitPresheaf τ)).obj X).obj (op W) ≃ (W ⟶ X) where
  toFun := rightUnitorProf.desc
    (fun _ j pXA ↦ ⟨j.curves ∩ pXA.curves, inter_subset_right.trans pXA.subset_left⟩)
    (fun f j pXA ↦ by
      apply SliceObj.hom_ext; ext γ
      change γ ∈ (j.curves ∩ f.curves) ∩ pXA.curves ↔
        γ ∈ j.curves ∩ ((pXA.curves ∩ curvesThrough τ X.carrier) ∩ f.curves)
      simp only [mem_inter_iff]
      exact ⟨fun ⟨⟨hj, hf⟩, hp⟩ ↦ ⟨hj, ⟨hp, pXA.subset_tgt_left hp⟩, hf⟩,
        fun ⟨hj, ⟨hp, _⟩, hf⟩ ↦ ⟨⟨hj, hf⟩, hp⟩⟩)
  invFun S :=
    rightUnitorProf.mk (conjProfunctor τ) (sliceUnitPresheaf τ) X W W
      ⟨S.curves, S.subset.trans (curvesThroughThen_subset_left τ W.carrier X.carrier)⟩
      ⟨S.curves, fun _ h ↦
        ⟨S.subset h,
          curvesThrough_subset_curvesThroughThen_self τ W.carrier
            (curvesThroughThen_subset_left τ W.carrier X.carrier (S.subset h))⟩⟩
  left_inv z := by
    refine rightUnitorProf.inductionOn z fun A j pXA ↦ ?_
    let fS : W ⟶ A := ⟨pXA.curves, pXA.subset_right⟩
    let q1 : ConjElem X W W :=
      ⟨pXA.curves, fun _ h ↦ ⟨(pXA.subset h).1, pXA.subset_src_self h⟩⟩
    have hstep1 := rightUnitorProf.mk_eq_of_map (P := conjProfunctor τ) (J := sliceUnitPresheaf τ)
      (X := X) (W := W) fS j q1
    have hq1_eq : ((conjProfunctor τ).map ((𝟙 X, fS) : (X, W) ⟶ (X, A))).app (op W) q1 = pXA := by
      apply ConjElem.ext; ext γ
      change γ ∈ (pXA.curves ∩ curvesThrough τ X.carrier) ∩ pXA.curves ↔ γ ∈ pXA.curves
      simp only [mem_inter_iff]
      exact ⟨fun h ↦ h.1.1, fun h ↦ ⟨⟨h, pXA.subset_tgt_left h⟩, h⟩⟩
    rw [hq1_eq] at hstep1
    let S : W ⟶ X := ⟨j.curves ∩ pXA.curves, inter_subset_right.trans pXA.subset_left⟩
    let fST : W ⟶ W :=
      ⟨S.curves, (S.subset.trans (curvesThroughThen_subset_left τ W.carrier X.carrier)).trans
        (curvesThrough_subset_curvesThroughThen_self τ W.carrier)⟩
    let j' : UnitElem W :=
      ⟨S.curves, S.subset.trans (curvesThroughThen_subset_left τ W.carrier X.carrier)⟩
    have hstep2 := rightUnitorProf.mk_eq_of_map (P := conjProfunctor τ) (J := sliceUnitPresheaf τ)
      (X := X) (W := W) fST j' q1
    have hleft : (sliceUnitPresheaf τ).map fS.op j = (sliceUnitPresheaf τ).map fST.op j' := by
      apply UnitElem.ext; ext γ
      change γ ∈ j.curves ∩ pXA.curves ↔
        γ ∈ (j.curves ∩ pXA.curves) ∩ (j.curves ∩ pXA.curves)
      simp only [mem_inter_iff]; tauto
    have hright : ((conjProfunctor τ).map ((𝟙 X, fST) : (X, W) ⟶ (X, W))).app (op W) q1 =
        ⟨S.curves, fun _ h ↦
          ⟨S.subset h,
            curvesThrough_subset_curvesThroughThen_self τ W.carrier
              (curvesThroughThen_subset_left τ W.carrier X.carrier (S.subset h))⟩⟩ := by
      apply ConjElem.ext; ext γ
      change γ ∈ (pXA.curves ∩ curvesThrough τ X.carrier) ∩ (j.curves ∩ pXA.curves) ↔
        γ ∈ j.curves ∩ pXA.curves
      simp only [mem_inter_iff]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨h.2, pXA.subset_tgt_left h.2⟩, h⟩⟩
    change rightUnitorProf.mk (conjProfunctor τ) (sliceUnitPresheaf τ) X W W j'
        ⟨S.curves, fun _ h ↦
          ⟨S.subset h,
            curvesThrough_subset_curvesThroughThen_self τ W.carrier
              (curvesThroughThen_subset_left τ W.carrier X.carrier (S.subset h))⟩⟩ =
      rightUnitorProf.mk (conjProfunctor τ) (sliceUnitPresheaf τ) X W A j pXA
    rw [← hstep1, hleft, hstep2, hright]
  right_inv S := by
    apply SliceObj.hom_ext; ext γ
    change γ ∈ S.curves ∩ S.curves ↔ γ ∈ S.curves
    simp only [mem_inter_iff, and_self]

/-- Naturality of the componentwise associator `conjAssociatorIso` in all four slice arguments. -/
theorem conjAssociator_naturality {X X' Y Y' Z Z' W W' : SliceObj τ}
    (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') (k : W' ⟶ W) (A : SliceObj τ)
    (pAZ : ((conjProfunctor τ).obj (A, Z)).obj (op W))
    (pXY : ((conjProfunctor τ).obj (X, Y)).obj (op A)) :
    (conjAssociatorIso X' Y' Z' W').hom
      (Quot.mk _ ⟨A, (((conjProfunctor τ).map ((𝟙 A, h) : (A, Z) ⟶ (A, Z'))).app (op W')
        (((conjProfunctor τ).obj (A, Z)).map k.op pAZ),
        ((conjProfunctor τ).map ((f, g) : (X, Y) ⟶ (X', Y'))).app (op A) pXY)⟩) =
    (explicitAssocRightIso (conjProfunctor τ) X' Y' Z' W').inv
      ((((assocRightProf (conjProfunctor τ)).map
        ((f, (g, h)) : (X, (Y, Z)) ⟶ (X', (Y', Z')))).app (op W')
        (((assocRightProf (conjProfunctor τ)).obj (X, (Y, Z))).map k.op
          ((explicitAssocRightIso (conjProfunctor τ) X Y Z W).hom
            ((conjAssociatorIso X Y Z W).hom (Quot.mk _ ⟨A, (pAZ, pXY)⟩)))))) := by
  have h1 : (conjAssocLeftIsoTriple X' Y' Z' W').hom
      (Quot.mk _ ⟨A, (((conjProfunctor τ).map ((𝟙 A, h) : (A, Z) ⟶ (A, Z'))).app (op W')
        (((conjProfunctor τ).obj (A, Z)).map k.op pAZ),
        ((conjProfunctor τ).map ((f, g) : (X, Y) ⟶ (X', Y'))).app (op A) pXY)⟩) =
    (conjAssocRightIsoTriple X' Y' Z' W').hom
      ((explicitAssocRightIso (conjProfunctor τ) X' Y' Z' W').inv
        ((((assocRightProf (conjProfunctor τ)).map
          ((f, (g, h)) : (X, (Y, Z)) ⟶ (X', (Y', Z')))).app (op W')
          (((assocRightProf (conjProfunctor τ)).obj (X, (Y, Z))).map k.op
            ((explicitAssocRightIso (conjProfunctor τ) X Y Z W).hom
              ((conjAssociatorIso X Y Z W).hom (Quot.mk _ ⟨A, (pAZ, pXY)⟩))))))) := by
    apply ConjTripleElem.ext; ext γ
    change γ ∈ (((pAZ.curves ∩ k.curves) ∩ curvesThrough τ A.carrier ∩ h.curves) ∩
        ((pXY.curves ∩ f.curves) ∩ g.curves)) ↔
      γ ∈ (((((pAZ.curves ∩ pXY.curves) ∩ k.curves) ∩ f.curves) ∩ curvesThrough τ W.carrier) ∩
        (((pAZ.curves ∩ pXY.curves) ∩ g.curves) ∩ h.curves))
    simp only [mem_inter_iff]
    constructor
    · rintro ⟨⟨⟨⟨hAZ, hk⟩, _⟩, hh⟩, ⟨hXY, hf⟩, hg⟩
      exact ⟨⟨⟨⟨⟨hAZ, hXY⟩, hk⟩, hf⟩,
        curvesThroughThen_subset_right τ W'.carrier W.carrier (k.subset hk)⟩,
        ⟨⟨hAZ, hXY⟩, hg⟩, hh⟩
    · rintro ⟨⟨⟨⟨⟨hAZ, hXY⟩, hk⟩, hf⟩, _⟩, ⟨_, hg⟩, hh⟩
      exact ⟨⟨⟨⟨hAZ, hk⟩, pXY.subset_src hXY⟩, hh⟩, ⟨hXY, hf⟩, hg⟩
  have h2 := congrArg (conjAssocRightIsoTriple X' Y' Z' W').inv h1
  simpa only [conjAssociatorIso, Iso.trans_hom, Iso.symm_hom, ConcreteCategory.comp_apply,
    Iso.hom_inv_id_apply] using h2

/-- Naturality of the left unitor equivalence `conjLeftUnitorEquiv`. -/
theorem conjLeftUnitor_naturality {Y Y' W W' : SliceObj τ}
    (g : Y ⟶ Y') (k : W' ⟶ W) (A : SliceObj τ)
    (j : (sliceUnitPresheaf τ).obj (op A))
    (pAY : ((conjProfunctor τ).obj (A, Y)).obj (op W)) :
    conjLeftUnitorEquiv Y' W' (leftUnitorProf.mk (conjProfunctor τ) (sliceUnitPresheaf τ) Y' W' A j
      (((conjProfunctor τ).map ((𝟙 A, g) : (A, Y) ⟶ (A, Y'))).app (op W')
        (((conjProfunctor τ).obj (A, Y)).map k.op pAY))) =
    k ≫ conjLeftUnitorEquiv Y W
      (leftUnitorProf.mk (conjProfunctor τ) (sliceUnitPresheaf τ) Y W A j pAY) ≫ g := by
  apply SliceObj.hom_ext; ext γ
  change γ ∈ j.curves ∩ (((pAY.curves ∩ k.curves) ∩ curvesThrough τ A.carrier) ∩ g.curves) ↔
    γ ∈ k.curves ∩ ((j.curves ∩ pAY.curves) ∩ g.curves)
  simp only [mem_inter_iff]
  exact ⟨fun ⟨hj, ⟨⟨hp, hk⟩, _⟩, hg⟩ ↦ ⟨hk, ⟨hj, hp⟩, hg⟩,
    fun ⟨hk, ⟨hj, hp⟩, hg⟩ ↦ ⟨hj, ⟨⟨hp, hk⟩, j.subset hj⟩, hg⟩⟩

/-- Naturality of the right unitor equivalence `conjRightUnitorEquiv`. -/
theorem conjRightUnitor_naturality {X X' W W' : SliceObj τ}
    (f : X ⟶ X') (k : W' ⟶ W) (A : SliceObj τ)
    (j : (sliceUnitPresheaf τ).obj (op A))
    (pXA : ((conjProfunctor τ).obj (X, A)).obj (op W)) :
    conjRightUnitorEquiv X' W'
      (rightUnitorProf.mk (conjProfunctor τ) (sliceUnitPresheaf τ) X' W' A j
        (((conjProfunctor τ).map ((f, 𝟙 A) : (X, A) ⟶ (X', A))).app (op W')
          (((conjProfunctor τ).obj (X, A)).map k.op pXA))) =
    k ≫ conjRightUnitorEquiv X W
      (rightUnitorProf.mk (conjProfunctor τ) (sliceUnitPresheaf τ) X W A j pXA) ≫ f := by
  apply SliceObj.hom_ext; ext γ
  change γ ∈ j.curves ∩ (((pXA.curves ∩ k.curves) ∩ f.curves) ∩ curvesThrough τ A.carrier) ↔
    γ ∈ k.curves ∩ ((j.curves ∩ pXA.curves) ∩ f.curves)
  simp only [mem_inter_iff]
  exact ⟨fun ⟨hj, ⟨⟨hp, hk⟩, hf⟩, _⟩ ↦ ⟨hk, ⟨hj, hp⟩, hf⟩,
    fun ⟨hk, ⟨hj, hp⟩, hf⟩ ↦ ⟨hj, ⟨⟨hp, hk⟩, hf⟩, j.subset hj⟩⟩

/-- Pentagon coherence law for the conjunction promonoidal structure on `SliceObj τ`. -/
theorem conjPromonoidal_pentagon
    (X₁ X₂ X₃ X₄ W A B : SliceObj τ)
    (p₁ : ((conjProfunctor τ).obj (X₁, X₂)).obj (op A))
    (p₂ : ((conjProfunctor τ).obj (A, X₃)).obj (op B))
    (p₃ : ((conjProfunctor τ).obj (B, X₄)).obj (op W)) :
    let assoc := explicitAssociatorNatIso (conjProfunctor τ) conjAssociatorIso
      conjAssociator_naturality
    pentagonLeftStep (conjProfunctor τ) assoc X₁ X₂ X₃ X₄ W B
      (((assoc.hom.app ((X₁, X₂), X₃)).app (op B))
        (assocLeftProf.mk (conjProfunctor τ) X₁ X₂ X₃ B A p₁ p₂)) p₃ =
    pentagonRightStep (conjProfunctor τ) assoc X₁ X₂ X₃ X₄ W A p₁
      (((assoc.hom.app ((A, X₃), X₄)).app (op W))
        (assocLeftProf.mk (conjProfunctor τ) A X₃ X₄ W B p₂ p₃)) := by
  intro assoc
  let t₁R : ConjElem X₃ X₄ W :=
    ⟨p₃.curves ∩ p₂.curves, fun _ h ↦
      ⟨curvesThroughThen_trans τ W.carrier B.carrier X₃.carrier
          ⟨(p₃.subset h.1).1, (p₂.subset h.2).2⟩,
        (p₃.subset h.1).2⟩⟩
  let C123 : Set (CausalCurve τ) := (p₃.curves ∩ p₂.curves) ∩ p₁.curves
  have hC123_sub : C123 ⊆ curvesThrough τ W.carrier := fun _ h ↦ p₃.subset_src h.1.1
  let f : W ⟶ W := ⟨C123, hC123_sub.trans (curvesThrough_subset_curvesThroughThen_self τ _)⟩
  let t₂ : ConjElem X₂ W W :=
    ⟨C123, fun _ h ↦
      ⟨curvesThroughThen_trans τ W.carrier A.carrier X₂.carrier
          ⟨curvesThroughThen_trans τ W.carrier B.carrier A.carrier
            ⟨(p₃.subset h.1.1).1, (p₂.subset h.1.2).1⟩, (p₁.subset h.2).2⟩,
        curvesThrough_subset_curvesThroughThen_self τ W.carrier (hC123_sub h)⟩⟩
  let r₂ : ConjElem X₁ W W :=
    ⟨C123, fun _ h ↦
      ⟨curvesThroughThen_trans τ W.carrier A.carrier X₁.carrier
          ⟨curvesThroughThen_trans τ W.carrier B.carrier A.carrier
            ⟨(p₃.subset h.1.1).1, (p₂.subset h.1.2).1⟩, (p₁.subset h.2).1⟩,
        curvesThrough_subset_curvesThroughThen_self τ W.carrier (hC123_sub h)⟩⟩
  have hrel := TripleAssocRight.mk_eq_of_map (P := conjProfunctor τ)
    (X₁ := X₁) (X₂ := X₂) (X₃ := X₃) (X₄ := X₄) (W := W) f (𝟙 W) t₁R t₂ r₂
  have hL :
      pentagonLeftStep (conjProfunctor τ) assoc X₁ X₂ X₃ X₄ W B
        (((assoc.hom.app ((X₁, X₂), X₃)).app (op B))
          (assocLeftProf.mk (conjProfunctor τ) X₁ X₂ X₃ B A p₁ p₂)) p₃ =
      TripleAssocRight.mk (conjProfunctor τ) X₁ X₂ X₃ X₄ W W W
        (((conjProfunctor τ).obj (X₃, X₄)).map f.op t₁R)
        (((conjProfunctor τ).obj (X₂, W)).map (𝟙 W).op t₂) r₂ := by
    change TripleAssocRight.mk (conjProfunctor τ) X₁ X₂ X₃ X₄ W W W _ _ _ = _
    congr 1
    · apply ConjElem.ext; ext γ
      change γ ∈ (p₃.curves ∩ (p₂.curves ∩ p₁.curves)) ∩ (p₂.curves ∩ p₁.curves) ↔
        γ ∈ (p₃.curves ∩ p₂.curves) ∩ ((p₃.curves ∩ p₂.curves) ∩ p₁.curves)
      simp only [mem_inter_iff]; tauto
    · apply ConjElem.ext; ext γ
      change γ ∈ (p₃.curves ∩ (p₂.curves ∩ p₁.curves)) ∩ (p₂.curves ∩ p₁.curves) ↔
        γ ∈ ((p₃.curves ∩ p₂.curves) ∩ p₁.curves) ∩ curvesThrough τ W.carrier
      simp only [mem_inter_iff]
      exact ⟨fun h ↦ ⟨⟨⟨h.1.1, h.2.1⟩, h.2.2⟩, p₃.subset_src h.1.1⟩,
        fun h ↦ ⟨⟨h.1.1.1, h.1.1.2, h.1.2⟩, h.1.1.2, h.1.2⟩⟩
    · apply ConjElem.ext; ext γ
      change γ ∈ p₃.curves ∩ (p₂.curves ∩ p₁.curves) ↔
        γ ∈ (p₃.curves ∩ p₂.curves) ∩ p₁.curves
      simp only [mem_inter_iff]; tauto
  have hR :
      TripleAssocRight.mk (conjProfunctor τ) X₁ X₂ X₃ X₄ W W W t₁R
        (((conjProfunctor τ).map ((𝟙 X₂, f) : (X₂, W) ⟶ (X₂, W))).app (op W) t₂)
        (((conjProfunctor τ).map ((𝟙 X₁, 𝟙 W) : (X₁, W) ⟶ (X₁, W))).app (op W) r₂) =
      pentagonRightStep (conjProfunctor τ) assoc X₁ X₂ X₃ X₄ W A p₁
        (((assoc.hom.app ((A, X₃), X₄)).app (op W))
          (assocLeftProf.mk (conjProfunctor τ) A X₃ X₄ W B p₂ p₃)) := by
    change _ = TripleAssocRight.mk (conjProfunctor τ) X₁ X₂ X₃ X₄ W W W _ _ _
    congr 1
    · apply ConjElem.ext; ext γ
      change γ ∈ (((p₃.curves ∩ p₂.curves) ∩ p₁.curves) ∩ curvesThrough τ X₂.carrier) ∩
          ((p₃.curves ∩ p₂.curves) ∩ p₁.curves) ↔
        γ ∈ (p₃.curves ∩ p₂.curves) ∩ p₁.curves
      simp only [mem_inter_iff]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨h, p₁.subset_tgt_right h.2⟩, h⟩⟩
    · apply ConjElem.ext; ext γ
      change γ ∈ (((p₃.curves ∩ p₂.curves) ∩ p₁.curves) ∩ curvesThrough τ X₁.carrier) ∩
          curvesThrough τ W.carrier ↔
        γ ∈ (p₃.curves ∩ p₂.curves) ∩ p₁.curves
      simp only [mem_inter_iff]
      exact ⟨fun h ↦ h.1.1, fun h ↦ ⟨⟨h, p₁.subset_tgt_left h.2⟩, hC123_sub h⟩⟩
  exact hL.trans (hrel.trans hR)

/-- Triangle coherence law for the conjunction promonoidal structure on `SliceObj τ`. -/
theorem conjPromonoidal_triangle
    (X Y W A B : SliceObj τ)
    (j : (sliceUnitPresheaf τ).obj (op A))
    (p₁ : ((conjProfunctor τ).obj (X, A)).obj (op B))
    (p₂ : ((conjProfunctor τ).obj (B, Y)).obj (op W)) :
    assocRightProf.desc
      (fun C' q₁ q₂ ↦ (((tensorLeft (conjProfunctor τ) X).map
        (conjLeftUnitorEquiv Y C' (leftUnitorProf.mk (conjProfunctor τ) (sliceUnitPresheaf τ)
          Y C' A j q₁))).app (op W)) q₂)
      (fun {C' C''} g q₁ q₂ ↦ by
        have h := conjLeftUnitor_naturality (𝟙 Y) g A j q₁
        have hid : ((conjProfunctor τ).map ((𝟙 A, 𝟙 Y) : (A, Y) ⟶ (A, Y))).app (op C')
            (((conjProfunctor τ).obj (A, Y)).map g.op q₁) =
            ((conjProfunctor τ).obj (A, Y)).map g.op q₁ :=
          ConcreteCategory.congr_hom
            (NatTrans.congr_app ((conjProfunctor τ).map_id (A, Y)) (op C')) _
        rw [hid, Category.comp_id] at h
        rw [h, (tensorLeft (conjProfunctor τ) X).map_comp]; rfl)
      ((explicitAssocRightIso (conjProfunctor τ) X A Y W).hom
        ((conjAssociatorIso X A Y W).hom (Quot.mk _ ⟨B, (p₂, p₁)⟩))) =
    (((tensorRight (conjProfunctor τ) Y).map
      (conjRightUnitorEquiv X B (rightUnitorProf.mk (conjProfunctor τ) (sliceUnitPresheaf τ)
        X B A j p₁))).app (op W)) p₂ := by
  apply ConjElem.ext; ext γ
  change γ ∈ ((p₂.curves ∩ p₁.curves) ∩ curvesThrough τ X.carrier) ∩
      (j.curves ∩ (p₂.curves ∩ p₁.curves)) ↔
    γ ∈ (p₂.curves ∩ (j.curves ∩ p₁.curves)) ∩ curvesThrough τ Y.carrier
  simp only [mem_inter_iff]
  exact ⟨fun ⟨⟨⟨h2, h1⟩, _⟩, hj, _, _⟩ ↦
      ⟨⟨h2, hj, h1⟩, p₂.subset_tgt_right h2⟩,
    fun ⟨⟨h2, hj, h1⟩, _⟩ ↦
      ⟨⟨⟨h2, h1⟩, p₁.subset_tgt_left h1⟩, hj, h2, h1⟩⟩

/-- `SliceObj τ` is a promonoidal category with tensor profunctor `conjProfunctor τ` and unit
presheaf `sliceUnitPresheaf τ`. -/
instance instPromonoidalCategorySliceObj : PromonoidalCategory.{u} (SliceObj τ) :=
  PromonoidalCategory.ofExplicit.{u, u, u} (conjProfunctor τ) (sliceUnitPresheaf τ)
    conjAssociatorIso conjAssociator_naturality
    conjLeftUnitorEquiv conjLeftUnitor_naturality
    conjRightUnitorEquiv conjRightUnitor_naturality
    conjPromonoidal_pentagon conjPromonoidal_triangle

@[simp] theorem promonoidal_tensor_eq (τ : TimeOrientation g) :
    PromonoidalCategory.tensor (C := SliceObj τ) = conjProfunctor τ := rfl

@[simp] theorem promonoidal_unit_eq (τ : TimeOrientation g) :
    PromonoidalCategory.unit (C := SliceObj τ) = sliceUnitPresheaf τ := rfl

/-- The symmetry natural isomorphism `(X ⊗ Y)(Z) ≅ (Y ⊗ X)(Z)` acting as the identity on sets
of curves. -/
@[expose] def conjBraidingIso (τ : TimeOrientation g) :
    conjProfunctor τ ≅ (Prod.braiding (SliceObj τ) (SliceObj τ)).functor ⋙ conjProfunctor τ :=
  NatIso.ofComponents
    (fun ⟨X, Y⟩ ↦ NatIso.ofComponents
      (fun ⟨Z⟩ ↦ {
        hom := ↾fun C ↦ ⟨C.curves, C.subset.trans (inter_comm _ _).subset⟩
        inv := ↾fun C ↦ ⟨C.curves, C.subset.trans (inter_comm _ _).subset⟩
        hom_inv_id := ConcreteCategory.ext_apply fun _ ↦ rfl
        inv_hom_id := ConcreteCategory.ext_apply fun _ ↦ rfl })
      fun _ ↦ ConcreteCategory.ext_apply fun _ ↦ rfl)
    fun {XY XY'} _ ↦ by
      rcases XY with ⟨X, Y⟩; rcases XY' with ⟨X', Y'⟩
      refine NatTrans.ext (funext fun ⟨Z⟩ ↦ ConcreteCategory.ext_apply fun _ ↦ ?_)
      exact ConjElem.ext (inter_right_comm _ _ _)

/-- `SliceObj τ` is a symmetric promonoidal category under conjunction of curve sets. -/
instance instSymmetricPromonoidalCategorySliceObj :
    SymmetricPromonoidalCategory.{u} (SliceObj τ) where
  braiding := conjBraidingIso τ
  braiding_braiding _ _ _ _ := rfl
  hexagon X Y Z W A p₁ p₂ := by
    change assocRightProf.mk (conjProfunctor τ) Y Z X W W _ _ =
      assocRightProf.mk (conjProfunctor τ) Y Z X W W _ _
    congr 1
    · apply ConjElem.ext; ext γ
      change γ ∈ (p₂.curves ∩ p₁.curves) ∩ (p₂.curves ∩ p₁.curves) ↔ γ ∈ p₂.curves ∩ p₁.curves
      simp only [mem_inter_iff, and_self]
    · apply ConjElem.ext; ext γ
      change γ ∈ (p₂.curves ∩ p₁.curves) ∩ (p₂.curves ∩ p₁.curves) ↔ γ ∈ p₂.curves ∩ p₁.curves
      simp only [mem_inter_iff, and_self]

/-! ### 3. General Representability Rigidity for Curve-Subset Presheaves -/

/-- A presheaf `W ↦ { C : Set (CausalCurve τ) // C ⊆ A W }` acting on morphisms by intersection.
Shared by the representability analyses of conjunction, unit, and disjunction presheaves. -/
@[expose] def curveSubsetPresheaf (A : SliceObj τ → Set (CausalCurve τ))
    (hsub : ∀ W : SliceObj τ, A W ⊆ curvesThrough τ W.carrier)
    (hmap : ∀ {W' W : SliceObj τ} (S : W' ⟶ W) {C : Set (CausalCurve τ)},
      C ⊆ A W → C ∩ S.curves ⊆ A W') :
    (SliceObj τ)ᵒᵖ ⥤ Type u where
  obj W := { C : Set (CausalCurve τ) // C ⊆ A W.unop }
  map {W W'} S := ↾fun C ↦ ⟨C.1 ∩ S.unop.curves, hmap S.unop C.2⟩
  map_id W := ConcreteCategory.ext_apply fun C ↦
    Subtype.ext (inter_eq_left.mpr (C.2.trans (hsub W.unop)))
  map_comp f g := ConcreteCategory.ext_apply fun C ↦ Subtype.ext <| by
    ext γ
    change γ ∈ C.1 ∩ (g.unop.curves ∩ f.unop.curves) ↔
      γ ∈ (C.1 ∩ f.unop.curves) ∩ g.unop.curves
    simp only [mem_inter_iff]; tauto

theorem curveSubsetPresheaf_obj
    (A : SliceObj τ → Set (CausalCurve τ))
    (hsub : ∀ W : SliceObj τ, A W ⊆ curvesThrough τ W.carrier)
    (hmap : ∀ {W' W : SliceObj τ} (S : W' ⟶ W) {C : Set (CausalCurve τ)},
      C ⊆ A W → C ∩ S.curves ⊆ A W')
    (W : (SliceObj τ)ᵒᵖ) :
    (curveSubsetPresheaf A hsub hmap).obj W = { C : Set (CausalCurve τ) // C ⊆ A W.unop } := rfl

@[simp] theorem curveSubsetPresheaf_map_val
    {A : SliceObj τ → Set (CausalCurve τ)}
    {hsub : ∀ W : SliceObj τ, A W ⊆ curvesThrough τ W.carrier}
    {hmap : ∀ {W' W : SliceObj τ} (S : W' ⟶ W) {C : Set (CausalCurve τ)},
      C ⊆ A W → C ∩ S.curves ⊆ A W'}
    {W W' : (SliceObj τ)ᵒᵖ} (S : W ⟶ W') (C : { C : Set (CausalCurve τ) // C ⊆ A W.unop }) :
    ((curveSubsetPresheaf A hsub hmap).map S C).1 = C.1 ∩ S.unop.curves := rfl

/-- If `curveSubsetPresheaf A hsub hmap` is represented by a slice `Z`, then `A W = C[W, Z]` for
every slice `W`. -/
theorem curves_eq_curvesThroughThen_of_representableBy
    {A : SliceObj τ → Set (CausalCurve τ)}
    (hsub : ∀ W : SliceObj τ, A W ⊆ curvesThrough τ W.carrier)
    (hmap : ∀ {W' W : SliceObj τ} (S : W' ⟶ W) {C : Set (CausalCurve τ)},
      C ⊆ A W → C ∩ S.curves ⊆ A W')
    {Z : SliceObj τ}
    (e : (curveSubsetPresheaf A hsub hmap).RepresentableBy Z) (W : SliceObj τ) :
    A W = curvesThroughThen τ W.carrier Z.carrier := by
  ext γ
  by_cases hγ : γ ∈ curvesThrough τ W.carrier
  · let S : W ⟶ W :=
      ⟨{γ}, singleton_subset_iff.mpr (curvesThrough_subset_curvesThroughThen_self τ W.carrier hγ)⟩
    have hA_iff : γ ∈ A W ↔ ∃ C₁ C₂ : (curveSubsetPresheaf A hsub hmap).obj (op W),
        (curveSubsetPresheaf A hsub hmap).map S.op C₁ ≠
          (curveSubsetPresheaf A hsub hmap).map S.op C₂ := by
      constructor
      · intro hγA
        refine ⟨⟨∅, empty_subset _⟩, ⟨{γ}, singleton_subset_iff.mpr hγA⟩, fun heq ↦ ?_⟩
        have hmem := congrArg (fun C ↦ γ ∈ C.1) heq
        simp only [curveSubsetPresheaf_map_val, Quiver.Hom.unop_op, empty_inter,
          mem_empty_iff_false, S, inter_self, mem_singleton_iff, eq_iff_iff, false_iff,
          not_true_eq_false] at hmem
      · rintro ⟨C₁, C₂, hne⟩
        by_contra hnot
        apply hne
        apply Subtype.ext
        ext δ
        change δ ∈ C₁.1 ∩ {γ} ↔ δ ∈ C₂.1 ∩ {γ}
        simp only [mem_inter_iff, mem_singleton_iff]
        exact ⟨fun ⟨h1, hδ⟩ ↦ (hnot (hδ ▸ C₁.2 h1)).elim,
          fun ⟨h2, hδ⟩ ↦ (hnot (hδ ▸ C₂.2 h2)).elim⟩
    have hZ_iff : γ ∈ curvesThroughThen τ W.carrier Z.carrier ↔
        ∃ T₁ T₂ : W ⟶ Z, S ≫ T₁ ≠ S ≫ T₂ := by
      constructor
      · intro hγZ
        refine ⟨SliceHom.empty W Z, ⟨{γ}, singleton_subset_iff.mpr hγZ⟩, fun heq ↦ ?_⟩
        have hmem := congrArg (fun T ↦ γ ∈ T.curves) heq
        simp only [SliceHom.comp_curves, SliceHom.empty_curves, inter_empty, mem_empty_iff_false,
          S, inter_self, mem_singleton_iff, eq_iff_iff, false_iff, not_true_eq_false] at hmem
      · rintro ⟨T₁, T₂, hne⟩
        by_contra hnot
        apply hne
        apply SliceObj.hom_ext
        ext δ
        simp only [SliceHom.comp_curves, S, mem_inter_iff, mem_singleton_iff]
        exact ⟨fun ⟨hδ, h1⟩ ↦ (hnot (hδ ▸ T₁.subset h1)).elim,
          fun ⟨hδ, h2⟩ ↦ (hnot (hδ ▸ T₂.subset h2)).elim⟩
    rw [hA_iff, hZ_iff]
    constructor
    · rintro ⟨C₁, C₂, hne⟩
      refine ⟨e.homEquiv.symm C₁, e.homEquiv.symm C₂, fun heq ↦ hne ?_⟩
      have hmap_eq := congrArg e.homEquiv heq
      rw [e.homEquiv_comp, e.homEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply] at hmap_eq
      exact hmap_eq
    · rintro ⟨T₁, T₂, hne⟩
      refine ⟨e.homEquiv T₁, e.homEquiv T₂, fun heq ↦ hne ?_⟩
      rw [← e.homEquiv_comp, ← e.homEquiv_comp] at heq
      exact e.homEquiv.injective heq
  · exact ⟨fun h ↦ (hγ (hsub W h)).elim,
      fun h ↦ (hγ (curvesThroughThen_subset_left τ W.carrier Z.carrier h)).elim⟩

/-- Isomorphism form of `curves_eq_curvesThroughThen_of_representableBy`. -/
theorem curves_eq_curvesThroughThen_of_iso_yoneda
    {A : SliceObj τ → Set (CausalCurve τ)}
    (hsub : ∀ W : SliceObj τ, A W ⊆ curvesThrough τ W.carrier)
    (hmap : ∀ {W' W : SliceObj τ} (S : W' ⟶ W) {C : Set (CausalCurve τ)},
      C ⊆ A W → C ∩ S.curves ⊆ A W')
    {Z : SliceObj τ}
    (e : curveSubsetPresheaf A hsub hmap ≅ yoneda.obj Z) (W : SliceObj τ) :
    A W = curvesThroughThen τ W.carrier Z.carrier :=
  curves_eq_curvesThroughThen_of_representableBy hsub hmap
    (Functor.representableByEquiv.symm e.symm) W

/-- If `curveSubsetPresheaf A hsub hmap` is representable, then there exists a slice `Z` such that
`A W = C[W, Z]` for every slice `W`. -/
theorem exists_curves_eq_curvesThroughThen_of_isRepresentable
    {A : SliceObj τ → Set (CausalCurve τ)}
    (hsub : ∀ W : SliceObj τ, A W ⊆ curvesThrough τ W.carrier)
    (hmap : ∀ {W' W : SliceObj τ} (S : W' ⟶ W) {C : Set (CausalCurve τ)},
      C ⊆ A W → C ∩ S.curves ⊆ A W')
    (hrep : (curveSubsetPresheaf A hsub hmap).IsRepresentable) :
    ∃ Z : SliceObj τ, ∀ W : SliceObj τ, A W = curvesThroughThen τ W.carrier Z.carrier := by
  obtain ⟨Z, ⟨e⟩⟩ := hrep.has_representation
  exact ⟨Z, curves_eq_curvesThroughThen_of_representableBy hsub hmap e⟩

/-- Natural isomorphism identifying `conjPresheaf X Y` with `curveSubsetPresheaf`. -/
def conjPresheafIsoCurveSubset (X Y : SliceObj τ) :
    conjPresheaf X Y ≅
      curveSubsetPresheaf
        (fun W ↦ curvesThroughThen τ W.carrier X.carrier ∩ curvesThroughThen τ W.carrier Y.carrier)
        (fun W ↦ inter_subset_left.trans (curvesThroughThen_subset_left τ W.carrier X.carrier))
        (fun {W' W} S _ hC _ ⟨h1, h2⟩ ↦
          ⟨curvesThroughThen_trans τ W'.carrier W.carrier X.carrier ⟨S.subset h2, (hC h1).1⟩,
            curvesThroughThen_trans τ W'.carrier W.carrier Y.carrier ⟨S.subset h2, (hC h1).2⟩⟩) :=
  NatIso.ofComponents
    (fun _ ↦ {
      hom := ↾fun C ↦ ⟨C.curves, C.subset⟩
      inv := ↾fun C ↦ ⟨C.1, C.2⟩
      hom_inv_id := rfl
      inv_hom_id := rfl })
    fun _ ↦ rfl

/-- Natural isomorphism identifying `sliceUnitPresheaf τ` with `curveSubsetPresheaf`. -/
def sliceUnitPresheafIsoCurveSubset (τ : TimeOrientation g) :
    sliceUnitPresheaf τ ≅
      curveSubsetPresheaf
        (fun W ↦ curvesThrough τ W.carrier)
        (fun _ ↦ Subset.rfl)
        (fun {W' W} S _ _ ↦
          inter_subset_right.trans
            (S.subset.trans (curvesThroughThen_subset_left τ W'.carrier W.carrier))) :=
  NatIso.ofComponents
    (fun _ ↦ {
      hom := ↾fun C ↦ ⟨C.curves, C.subset⟩
      inv := ↾fun C ↦ ⟨C.1, C.2⟩
      hom_inv_id := rfl
      inv_hom_id := rfl })
    fun _ ↦ rfl

/-! ### 4. Representability of the Conjunction Presheaf -/

/-- The intersection of two slices as an object of `SliceObj τ`. -/
@[expose] def SliceObj.inter (A B : SliceObj τ) : SliceObj τ :=
  ⟨A.carrier ∩ B.carrier, isSlice_inter A.isSlice B.isSlice⟩

@[simp] theorem SliceObj.inter_carrier (A B : SliceObj τ) :
    (SliceObj.inter A B).carrier = A.carrier ∩ B.carrier := rfl

/-- When `X` and `Y` are jointly spacelike slices, `conjPresheaf X Y` is naturally isomorphic to
`yoneda.obj (SliceObj.inter X Y)`. -/
def conjPresheafIsoYonedaInter (X Y : SliceObj τ)
    (hjoint : IsJointlySpacelike τ X.carrier Y.carrier) :
    conjPresheaf X Y ≅ yoneda.obj (SliceObj.inter X Y) :=
  NatIso.ofComponents
    (fun Z ↦ {
      hom := ↾fun C ↦
        ⟨C.curves,
          (curvesThroughThen_inter_right_eq_of_isJointlySpacelike hjoint Z.unop.carrier) ▸
            C.subset⟩
      inv := ↾fun S ↦
        ⟨S.curves,
          (curvesThroughThen_inter_right_eq_of_isJointlySpacelike hjoint Z.unop.carrier).symm ▸
            S.subset⟩
      hom_inv_id := ConcreteCategory.ext_apply fun _ ↦ rfl
      inv_hom_id := ConcreteCategory.ext_apply fun _ ↦ rfl })
    fun {_ _} _ ↦ ConcreteCategory.ext_apply fun _ ↦ SliceObj.hom_ext (inter_comm _ _)

/-- When `X` and `Y` are jointly spacelike slices, the presheaf `(X ⊗ Y)(-)` is representable. -/
theorem conjPresheaf_isRepresentable_of_isJointlySpacelike (X Y : SliceObj τ)
    (hjoint : IsJointlySpacelike τ X.carrier Y.carrier) :
    (conjPresheaf X Y).IsRepresentable :=
  Functor.IsRepresentable.mk' (conjPresheafIsoYonedaInter X Y hjoint).symm

/-- When `X` and `Y` are not jointly spacelike slices on a complete boundaryless spacetime, the
presheaf `(X ⊗ Y)(-)` is not representable (`thm:timelike_intersection`). -/
theorem not_conjPresheaf_isRepresentable_of_not_isJointlySpacelike
    [CompleteSpace E] [BoundarylessManifold I X]
    (A B : SliceObj τ) (hnot : ¬ IsJointlySpacelike τ A.carrier B.carrier) :
    ¬ (conjPresheaf A B).IsRepresentable := by
  intro hrep
  have hrep' := isRepresentable_of_natIso (conjPresheaf A B) (conjPresheafIsoCurveSubset A B)
  obtain ⟨Z, hZ⟩ := exists_curves_eq_curvesThroughThen_of_isRepresentable _ _ hrep'
  have hZ_sub_A : Z.carrier ⊆ A.carrier := by
    intro z hz
    by_contra hzA
    obtain ⟨γ, hγz, hγnA⟩ := exists_causalCurve_mem_not_mem τ A.isSlice.isClosed hzA
    have hγZ : γ ∈ curvesThroughThen τ Z.carrier Z.carrier :=
      curvesThrough_subset_curvesThroughThen_self τ Z.carrier
        (curvesThrough_mono (singleton_subset_iff.mpr hz) hγz)
    rw [← hZ Z] at hγZ
    exact hγnA (curvesThroughThen_subset_right τ Z.carrier A.carrier hγZ.1)
  have hZ_sub_B : Z.carrier ⊆ B.carrier := by
    intro z hz
    by_contra hzB
    obtain ⟨γ, hγz, hγnB⟩ := exists_causalCurve_mem_not_mem τ B.isSlice.isClosed hzB
    have hγZ : γ ∈ curvesThroughThen τ Z.carrier Z.carrier :=
      curvesThrough_subset_curvesThroughThen_self τ Z.carrier
        (curvesThrough_mono (singleton_subset_iff.mpr hz) hγz)
    rw [← hZ Z] at hγZ
    exact hγnB (curvesThroughThen_subset_right τ Z.carrier B.carrier hγZ.2)
  rw [isJointlySpacelike_def, isSpacelike_def] at hnot
  push Not at hnot
  obtain ⟨a, ha, b, hb, hab, hprec⟩ := hnot
  rw [causalPrecedes_def] at hprec
  rcases hprec with rfl | ⟨μ, p, q, hp, hq, hpq, hpa, hqb⟩
  · exact hab rfl
  have hpq_lt : p < q :=
    lt_of_le_of_ne hpq fun h ↦ hab (hpa.symm.trans ((congrArg μ.toFun h).trans hqb))
  let μ' := μ.restrictIcc hp hq hpq_lt
  have hp' : p ∈ μ'.domain := by
    rw [CausalPath.restrictIcc_domain]; exact left_mem_Icc.mpr hpq_lt.le
  have hq' : q ∈ μ'.domain := by
    rw [CausalPath.restrictIcc_domain]; exact right_mem_Icc.mpr hpq_lt.le
  have hpa' : μ'.toFun p = a := by rw [CausalPath.restrictIcc_toFun]; exact hpa
  have hqb' : μ'.toFun q = b := by rw [CausalPath.restrictIcc_toFun]; exact hqb
  rcases ha with haA | haB <;> rcases hb with hbA | hbB
  · exact (isSpacelike_def τ A.carrier).mp A.isSlice.isSpacelike a haA b hbA hab
      ((causalPrecedes_def τ a b).mpr (Or.inr ⟨μ, p, q, hp, hq, hpq, hpa, hqb⟩))
  · have hγA : CausalCurve.mk μ' ∈ curvesThroughThen τ A.carrier A.carrier :=
      curvesThrough_subset_curvesThroughThen_self τ A.carrier
        (mem_curvesThrough_mk.mpr ⟨p, hp', hpa'.symm ▸ haA⟩)
    have hγB : CausalCurve.mk μ' ∈ curvesThroughThen τ A.carrier B.carrier := by
      rw [mem_curvesThroughThen_mk, pathPassesThroughThen_def]
      exact ⟨⟨q, hq', hqb'.symm ▸ hbB⟩, fun r hr _ ↦
        ⟨p, hp', (CausalPath.restrictIcc_domain μ hp hq hpq_lt ▸ hr).1, hpa'.symm ▸ haA⟩⟩
    have hγZ : CausalCurve.mk μ' ∈ curvesThroughThen τ A.carrier Z.carrier :=
      (hZ A) ▸ ⟨hγA, hγB⟩
    obtain ⟨r, hr, hrZ⟩ :=
      mem_curvesThrough_mk.mp (curvesThroughThen_subset_right τ A.carrier Z.carrier hγZ)
    have hra : μ'.toFun r = a :=
      (A.isSlice.isSpacelike.eq_of_mem_domain hr hp' (hZ_sub_A hrZ) (hpa'.symm ▸ haA)).trans hpa'
    have hrb : μ'.toFun r = b :=
      (B.isSlice.isSpacelike.eq_of_mem_domain hr hq' (hZ_sub_B hrZ) (hqb'.symm ▸ hbB)).trans hqb'
    exact hab (hra.symm.trans hrb)
  · have hγA : CausalCurve.mk μ' ∈ curvesThroughThen τ B.carrier A.carrier := by
      rw [mem_curvesThroughThen_mk, pathPassesThroughThen_def]
      exact ⟨⟨q, hq', hqb'.symm ▸ hbA⟩, fun r hr _ ↦
        ⟨p, hp', (CausalPath.restrictIcc_domain μ hp hq hpq_lt ▸ hr).1, hpa'.symm ▸ haB⟩⟩
    have hγB : CausalCurve.mk μ' ∈ curvesThroughThen τ B.carrier B.carrier :=
      curvesThrough_subset_curvesThroughThen_self τ B.carrier
        (mem_curvesThrough_mk.mpr ⟨p, hp', hpa'.symm ▸ haB⟩)
    have hγZ : CausalCurve.mk μ' ∈ curvesThroughThen τ B.carrier Z.carrier :=
      (hZ B) ▸ ⟨hγA, hγB⟩
    obtain ⟨r, hr, hrZ⟩ :=
      mem_curvesThrough_mk.mp (curvesThroughThen_subset_right τ B.carrier Z.carrier hγZ)
    have hra : μ'.toFun r = a :=
      (B.isSlice.isSpacelike.eq_of_mem_domain hr hp' (hZ_sub_B hrZ) (hpa'.symm ▸ haB)).trans hpa'
    have hrb : μ'.toFun r = b :=
      (A.isSlice.isSpacelike.eq_of_mem_domain hr hq' (hZ_sub_A hrZ) (hqb'.symm ▸ hbA)).trans hqb'
    exact hab (hra.symm.trans hrb)
  · exact (isSpacelike_def τ B.carrier).mp B.isSlice.isSpacelike a haB b hbB hab
      ((causalPrecedes_def τ a b).mpr (Or.inr ⟨μ, p, q, hp, hq, hpq, hpa, hqb⟩))

/-- The conjunction presheaf `(A ⊗ B)(-)` is representable if and only if `A` and `B` are jointly
spacelike slices. -/
theorem conjPresheaf_isRepresentable_iff_isJointlySpacelike
    [CompleteSpace E] [BoundarylessManifold I X] (A B : SliceObj τ) :
    (conjPresheaf A B).IsRepresentable ↔ IsJointlySpacelike τ A.carrier B.carrier :=
  ⟨fun hrep ↦ by_contra fun hnot ↦
      not_conjPresheaf_isRepresentable_of_not_isJointlySpacelike A B hnot hrep,
    conjPresheaf_isRepresentable_of_isJointlySpacelike A B⟩

/-! ### 5. Non-Representability of the Unit Presheaf -/

/-- The whole spacetime manifold of a nonempty complete boundaryless time-oriented spacetime is
not spacelike. -/
theorem not_isSpacelike_univ [Nonempty X] [CompleteSpace E] [BoundarylessManifold I X]
    (τ : TimeOrientation g) : ¬ IsSpacelike τ (Set.univ : Set X) := by
  intro huniv
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨γ, hγx, -⟩ := exists_causalCurve_mem_not_mem τ isClosed_empty (notMem_empty x)
  induction γ using CausalCurve.ind with
  | h μ =>
    obtain ⟨p, hp, -⟩ := mem_curvesThrough_mk.mp hγx
    have hconst : ∀ q ∈ μ.domain, μ.toFun q = μ.toFun p := fun q hq ↦
      huniv.eq_of_mem_domain hq hp (mem_univ _) (mem_univ _)
    have hzero : curveVelocityWithin I μ.toFun μ.domain p = 0 := by
      have hc : HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun _ : ℝ ↦ μ.toFun p) μ.domain p 0 :=
        hasMFDerivWithinAt_const (μ.toFun p) μ.domain p
      have hcongr : HasMFDerivWithinAt 𝓘(ℝ, ℝ) I μ.toFun μ.domain p 0 :=
        hc.congr_of_eventuallyEq
          (Filter.eventuallyEq_iff_exists_mem.mpr
            ⟨μ.domain, self_mem_nhdsWithin, fun q hq ↦ hconst q hq⟩) rfl
      rw [curveVelocityWithin_apply,
        hcongr.mfderivWithin (μ.uniqueDiffOn_domain p hp).uniqueMDiffWithinAt]
      rfl
    exact μ.velocity_ne_zero hp hzero

/-- The whole spacetime manifold of a nonempty complete boundaryless time-oriented spacetime is
not a spacelike slice. -/
theorem not_isSlice_univ [Nonempty X] [CompleteSpace E] [BoundarylessManifold I X]
    (τ : TimeOrientation g) : ¬ IsSlice τ (Set.univ : Set X) :=
  fun h ↦ not_isSpacelike_univ τ h.isSpacelike

/-- On any nonempty complete boundaryless `T1` time-oriented spacetime, the unit presheaf
`sliceUnitPresheaf τ` is not representable. -/
theorem not_sliceUnitPresheaf_isRepresentable
    [Nonempty X] [CompleteSpace E] [BoundarylessManifold I X] [T1Space X]
    (τ : TimeOrientation g) : ¬ (sliceUnitPresheaf τ).IsRepresentable := by
  intro hrep
  have hrep' := isRepresentable_of_natIso (sliceUnitPresheaf τ) (sliceUnitPresheafIsoCurveSubset τ)
  obtain ⟨Z, hZ⟩ := exists_curves_eq_curvesThroughThen_of_isRepresentable _ _ hrep'
  have hne_univ : Z.carrier ≠ Set.univ := fun heq ↦
    not_isSpacelike_univ τ (heq ▸ Z.isSlice.isSpacelike)
  obtain ⟨p, hpZ⟩ : ∃ p : X, p ∉ Z.carrier := by
    by_contra h
    push Not at h
    exact hne_univ (eq_univ_of_forall h)
  let Wp : SliceObj τ :=
    ⟨{p}, (isSlice_def τ {p}).mpr ⟨isClosed_singleton, isSpacelike_singleton τ p⟩⟩
  obtain ⟨γ, hγp, hγnZ⟩ := exists_causalCurve_mem_not_mem τ Z.isSlice.isClosed hpZ
  have hγWZ : γ ∈ curvesThroughThen τ Wp.carrier Z.carrier := (hZ Wp) ▸ hγp
  exact hγnZ (curvesThroughThen_subset_right τ Wp.carrier Z.carrier hγWZ)

/-- In 2-dimensional Minkowski space, the unit presheaf `sliceUnitPresheaf` is not
representable. -/
theorem not_sliceUnitPresheaf_isRepresentable_minkowski :
    ¬ (sliceUnitPresheaf minkowskiTimeOrientation2).IsRepresentable :=
  not_sliceUnitPresheaf_isRepresentable minkowskiTimeOrientation2

end PromonoidalSlice

end Papers.arxiv_2206_09678
