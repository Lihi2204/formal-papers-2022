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

public import PaperLib.CategoryTheory.Monoidal.Premonoidal
public import PaperLib.CategoryTheory.Monoidal.Promonoidal
public import Papers.arxiv_2206_09678.UnionStructure

/-!
# Symmetric Promonoidal Structure, Disjunction Functor, and Multiplicative Kernel on `UndirSlice`

This module formalizes the repaired undirected spacetime setting for Section 5 (and Appendix Proof
`proof:kernel`) of Hefford and Kissinger, *On the Pre- and Promonoidal Structure of Spacetime*
(`arXiv:2206.09678v1`), proved under standard Lean axioms:

* The undirected conjunction presheaf `undirConjPresheaf X Y`
  (`(X ∧ Y)(Z) = 𝒫(C[Z] ∩ C[X] ∩ C[Y])`), tensor profunctor `undirConjProfunctor`, unit presheaf
  `undirSliceUnitPresheaf` (`I(Z) = 𝒫(C[Z])`), and the symmetric promonoidal category structure
  on `UndirSliceObj τ` (`instPromonoidalCategoryUndirSliceObj`,
  `instSymmetricPromonoidalCategoryUndirSliceObj`).
* The undirected disjunction presheaf `undirDisjPresheaf X Y`
  (`(X ∨ Y)(Z) = 𝒫(C[Z] ∩ (C[X] ∪ C[Y]))`, Lemma `prop:or1`), its left and right natural actions
  `undirDisjMapLeft` and `undirDisjMapRight` (Lemma `prop:or2`), separate functoriality
  `undirDisjLeftFunctor` and `undirDisjRightFunctor`, and the induced functor out of the funny
  tensor product `undirDisjFunnyFunctor : FunnyTensor (UndirSliceObj τ) (UndirSliceObj τ) ⥤ ...`
  (Proposition `prop:oor_functor`).
* A concrete 2D Minkowski counterexample (`exists_undirDisj_interchange_failure_minkowski`) showing
  that the left and right disjunction actions fail to satisfy the interchange law.
* Complete representability characterization of `undirDisjPresheaf X Y` on `UndirSliceObj τ`:
  `undirDisjPresheaf X Y` is representable (by `UndirSliceObj.union X Y`) if and only if `X` and
  `Y` are jointly spacelike (`undirDisjPresheaf_isRepresentable_iff_isJointlySpacelike`).
* The multiplicative kernel theorem (`thm:kernel`): for every slice `A : UndirSliceObj τ`, the
  endoprofunctor `undirDisjEndoProf A` (`X ↦ A ∨ X`) carries a `MultiplicativeKernel` structure
  (`undirDisjMultiplicativeKernel A`), with repaired tensor inverse `M ↦ ⟦W, M ∩ C[X] ∩ C[Y], M⟧`.
-/

public section

noncomputable section

universe u

namespace Papers.arxiv_2206_09678

open CategoryTheory CategoryTheory.Limits CategoryTheory.Promonoidal Opposite Set
  TauCeti.Manifold TypeCat
open scoped ContDiff Manifold

section UndirPromonoidal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type u} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
  {τ : TimeOrientation g}

/-! ### 1. Symmetric Promonoidal Structure on `UndirSliceObj τ` -/

/-- The undirected conjunction presheaf `(X ∧ Y)(-) : UndirSliceᵒᵖ ⥤ Type u` sending a slice `Z`
to `𝒫(C[Z] ∩ C[X] ∩ C[Y])` and acting on morphisms by intersection. -/
@[expose] def undirConjPresheaf (X Y : UndirSliceObj τ) : (UndirSliceObj τ)ᵒᵖ ⥤ Type u where
  obj Z :=
    { C : Set (CausalCurve τ) //
      C ⊆ curvesThrough τ Z.unop.carrier ∩
        curvesThrough τ X.carrier ∩ curvesThrough τ Y.carrier }
  map {Z Z'} S := ↾fun C ↦
    ⟨C.1 ∩ S.unop.curves, fun _ ⟨hC, hS⟩ ↦
      ⟨⟨S.unop.subset_left hS, (C.2 hC).1.2⟩, (C.2 hC).2⟩⟩
  map_id Z := ConcreteCategory.ext_apply fun C ↦ Subtype.ext <|
    inter_eq_left.mpr (C.2.trans (inter_subset_left.trans inter_subset_left))
  map_comp f g := ConcreteCategory.ext_apply fun C ↦ Subtype.ext <| by
    ext γ
    change γ ∈ C.1 ∩ (g.unop.curves ∩ f.unop.curves) ↔
      γ ∈ (C.1 ∩ f.unop.curves) ∩ g.unop.curves
    simp only [mem_inter_iff]; tauto

theorem undirConjPresheaf_obj (X Y : UndirSliceObj τ) (Z : (UndirSliceObj τ)ᵒᵖ) :
    (undirConjPresheaf X Y).obj Z =
      { C : Set (CausalCurve τ) //
        C ⊆ curvesThrough τ Z.unop.carrier ∩
          curvesThrough τ X.carrier ∩ curvesThrough τ Y.carrier } := rfl

@[simp] theorem undirConjPresheaf_map_val {X Y : UndirSliceObj τ} {Z Z' : (UndirSliceObj τ)ᵒᵖ}
    (S : Z ⟶ Z') (C : (undirConjPresheaf X Y).obj Z) :
    ((undirConjPresheaf X Y).map S C).1 = C.1 ∩ S.unop.curves := rfl

/-- The undirected conjunction tensor profunctor
`UndirSlice × UndirSlice ⥤ UndirSliceᵒᵖ ⥤ Type u`. -/
@[expose] def undirConjProfunctor (τ : TimeOrientation g) :
    Profunctor.{u} (UndirSliceObj τ × UndirSliceObj τ) (UndirSliceObj τ) where
  obj XY := undirConjPresheaf XY.1 XY.2
  map {XY XY'} fg := {
    app := fun Z ↦ ↾fun C ↦
      ⟨C.1 ∩ fg.1.curves ∩ fg.2.curves, fun _ ⟨⟨hC, h1⟩, h2⟩ ↦
        ⟨⟨(C.2 hC).1.1, fg.1.subset_right h1⟩, fg.2.subset_right h2⟩⟩
    naturality := fun {_ _} k ↦ ConcreteCategory.ext_apply fun C ↦ Subtype.ext <| by
      ext γ
      change γ ∈ (C.1 ∩ k.unop.curves) ∩ fg.1.curves ∩ fg.2.curves ↔
        γ ∈ (C.1 ∩ fg.1.curves ∩ fg.2.curves) ∩ k.unop.curves
      simp only [mem_inter_iff]; tauto }
  map_id XY := NatTrans.ext <| funext fun _ ↦ ConcreteCategory.ext_apply fun C ↦ Subtype.ext <| by
    change C.1 ∩ curvesThrough τ XY.1.carrier ∩ curvesThrough τ XY.2.carrier = C.1
    rw [inter_eq_left.mpr (C.2.trans (inter_subset_left.trans inter_subset_right)),
      inter_eq_left.mpr (C.2.trans inter_subset_right)]
  map_comp fg fg' := NatTrans.ext <| funext fun _ ↦ ConcreteCategory.ext_apply fun C ↦
    Subtype.ext <| by
      ext γ
      change γ ∈ C.1 ∩ (fg.1.curves ∩ fg'.1.curves) ∩ (fg.2.curves ∩ fg'.2.curves) ↔
        γ ∈ ((C.1 ∩ fg.1.curves ∩ fg.2.curves) ∩ fg'.1.curves) ∩ fg'.2.curves
      simp only [mem_inter_iff]; tauto

theorem undirConjProfunctor_obj (τ : TimeOrientation g)
    (XY : UndirSliceObj τ × UndirSliceObj τ) :
    (undirConjProfunctor τ).obj XY = undirConjPresheaf XY.1 XY.2 := rfl

@[simp] theorem undirConjProfunctor_map_app_val {X X' Y Y' : UndirSliceObj τ}
    (S : X ⟶ X') (T : Y ⟶ Y') (Z : (UndirSliceObj τ)ᵒᵖ)
    (C : (undirConjPresheaf X Y).obj Z) :
    ((((undirConjProfunctor τ).map ((S, T) : (X, Y) ⟶ (X', Y'))).app Z) C).1 =
      C.1 ∩ S.curves ∩ T.curves := rfl

/-- The undirected unit presheaf `I : UndirSliceᵒᵖ ⥤ Type u` sending `Z` to `𝒫(C[Z])` and acting
on morphisms by intersection. -/
@[expose] def undirSliceUnitPresheaf (τ : TimeOrientation g) : (UndirSliceObj τ)ᵒᵖ ⥤ Type u where
  obj Z := { C : Set (CausalCurve τ) // C ⊆ curvesThrough τ Z.unop.carrier }
  map {Z Z'} S := ↾fun C ↦ ⟨C.1 ∩ S.unop.curves, inter_subset_right.trans S.unop.subset_left⟩
  map_id Z := ConcreteCategory.ext_apply fun C ↦ Subtype.ext (inter_eq_left.mpr C.2)
  map_comp f g := ConcreteCategory.ext_apply fun C ↦ Subtype.ext <| by
    ext γ
    change γ ∈ C.1 ∩ (g.unop.curves ∩ f.unop.curves) ↔
      γ ∈ (C.1 ∩ f.unop.curves) ∩ g.unop.curves
    simp only [mem_inter_iff]; tauto

theorem undirSliceUnitPresheaf_obj (τ : TimeOrientation g) (Z : (UndirSliceObj τ)ᵒᵖ) :
    (undirSliceUnitPresheaf τ).obj Z =
      { C : Set (CausalCurve τ) // C ⊆ curvesThrough τ Z.unop.carrier } := rfl

@[simp] theorem undirSliceUnitPresheaf_map_val {Z Z' : (UndirSliceObj τ)ᵒᵖ}
    (S : Z ⟶ Z') (C : (undirSliceUnitPresheaf τ).obj Z) :
    ((undirSliceUnitPresheaf τ).map S C).1 = C.1 ∩ S.unop.curves := rfl

/-- Elements of the quaternary intersection `Λ(W, X, Y, Z) = 𝒫(C[W] ∩ C[X] ∩ C[Y] ∩ C[Z])`. -/
private abbrev UndirConjTriple (W X Y Z : UndirSliceObj τ) : Type u :=
  { C : Set (CausalCurve τ) //
    C ⊆ curvesThrough τ W.carrier ∩ curvesThrough τ X.carrier ∩
      curvesThrough τ Y.carrier ∩ curvesThrough τ Z.carrier }

private def undirTripleToAssocLeftPair {W X Y Z : UndirSliceObj τ}
    (S : UndirConjTriple W X Y Z) :
    ((undirConjProfunctor τ).obj (W, Z)).obj (op W) ×
      ((undirConjProfunctor τ).obj (X, Y)).obj (op W) :=
  (⟨S.1, fun _ h ↦ ⟨⟨(S.2 h).1.1.1, (S.2 h).1.1.1⟩, (S.2 h).2⟩⟩,
    ⟨S.1, fun _ h ↦ (S.2 h).1⟩)

private def undirTripleToAssocRightPair {W X Y Z : UndirSliceObj τ}
    (S : UndirConjTriple W X Y Z) :
    ((undirConjProfunctor τ).obj (X, W)).obj (op W) ×
      ((undirConjProfunctor τ).obj (Y, Z)).obj (op W) :=
  (⟨S.1, fun _ h ↦ ⟨⟨(S.2 h).1.1.1, (S.2 h).1.1.2⟩, (S.2 h).1.1.1⟩⟩,
    ⟨S.1, fun _ h ↦ ⟨⟨(S.2 h).1.1.1, (S.2 h).1.2⟩, (S.2 h).2⟩⟩)

private def undirConjAssocLeftIsoTriple (X Y Z W : UndirSliceObj τ) :
    ExplicitAssocLeft (undirConjProfunctor τ) X Y Z W ≅ UndirConjTriple W X Y Z where
  hom := ↾Quot.lift
    (fun ⟨_, pAZ, pXY⟩ ↦
      ⟨pAZ.1 ∩ pXY.1, fun _ ⟨h1, h2⟩ ↦
        ⟨⟨⟨(pAZ.2 h1).1.1, (pXY.2 h2).1.2⟩, (pXY.2 h2).2⟩, (pAZ.2 h1).2⟩⟩)
    (fun _ _ h ↦ by
      cases h with
      | mk f y =>
        rcases y with ⟨pAZ, pXY⟩
        apply Subtype.ext; ext γ
        change γ ∈ pAZ.1 ∩ (pXY.1 ∩ f.curves) ↔
          γ ∈ (pAZ.1 ∩ f.curves ∩ curvesThrough τ Z.carrier) ∩ pXY.1
        simp only [mem_inter_iff]
        exact ⟨fun ⟨h1, h2, hf⟩ ↦ ⟨⟨⟨h1, hf⟩, (pAZ.2 h1).2⟩, h2⟩,
          fun ⟨⟨⟨h1, hf⟩, _⟩, h2⟩ ↦ ⟨h1, h2, hf⟩⟩)
  inv := ↾fun S ↦ Quot.mk _ ⟨W, undirTripleToAssocLeftPair S⟩
  hom_inv_id := ConcreteCategory.ext_apply fun z ↦ by
    refine Quot.inductionOn z fun ⟨A, pAZ, pXY⟩ ↦ ?_
    let fS : W ⟶ A := ⟨pAZ.1, fun _ h ↦ ⟨(pAZ.2 h).1.1, (pAZ.2 h).1.2⟩⟩
    let q1 : ((undirConjProfunctor τ).obj (W, Z)).obj (op W) :=
      ⟨pAZ.1, fun _ h ↦ ⟨⟨(pAZ.2 h).1.1, (pAZ.2 h).1.1⟩, (pAZ.2 h).2⟩⟩
    have hstep1 :
        Quot.mk (Types.coendRel (explicitAssocLeftDiagram (undirConjProfunctor τ) X Y Z W))
          ⟨W, (q1, ((undirConjProfunctor τ).obj (X, Y)).map fS.op pXY)⟩ =
        Quot.mk _ ⟨A, (((tensorRight (undirConjProfunctor τ) Z).map fS).app (op W) q1, pXY)⟩ :=
      Quot.sound (Types.coendRel.mk
        (F := explicitAssocLeftDiagram (undirConjProfunctor τ) X Y Z W) fS (q1, pXY))
    have hq1_eq : ((tensorRight (undirConjProfunctor τ) Z).map fS).app (op W) q1 = pAZ := by
      apply Subtype.ext; ext γ
      change γ ∈ pAZ.1 ∩ pAZ.1 ∩ curvesThrough τ Z.carrier ↔ γ ∈ pAZ.1
      simp only [mem_inter_iff]
      exact ⟨fun h ↦ h.1.1, fun h ↦ ⟨⟨h, h⟩, (pAZ.2 h).2⟩⟩
    rw [hq1_eq] at hstep1
    let S : UndirConjTriple W X Y Z :=
      ⟨pAZ.1 ∩ pXY.1, fun _ ⟨h1, h2⟩ ↦
        ⟨⟨⟨(pAZ.2 h1).1.1, (pXY.2 h2).1.2⟩, (pXY.2 h2).2⟩, (pAZ.2 h1).2⟩⟩
    let fST : W ⟶ W := ⟨S.1, fun _ h ↦ ⟨(S.2 h).1.1.1, (S.2 h).1.1.1⟩⟩
    let q2 := (undirTripleToAssocLeftPair S).2
    have hstep2 :
        Quot.mk (Types.coendRel (explicitAssocLeftDiagram (undirConjProfunctor τ) X Y Z W))
          ⟨W, (q1, ((undirConjProfunctor τ).obj (X, Y)).map fST.op q2)⟩ =
        Quot.mk _ ⟨W, (((tensorRight (undirConjProfunctor τ) Z).map fST).app (op W) q1, q2)⟩ :=
      Quot.sound (Types.coendRel.mk
        (F := explicitAssocLeftDiagram (undirConjProfunctor τ) X Y Z W) fST (q1, q2))
    have hleft : ((undirConjProfunctor τ).obj (X, Y)).map fS.op pXY =
        ((undirConjProfunctor τ).obj (X, Y)).map fST.op q2 := by
      apply Subtype.ext; ext γ
      change γ ∈ pXY.1 ∩ pAZ.1 ↔ γ ∈ (pAZ.1 ∩ pXY.1) ∩ (pAZ.1 ∩ pXY.1)
      simp only [mem_inter_iff]; tauto
    have hright : ((tensorRight (undirConjProfunctor τ) Z).map fST).app (op W) q1 =
        (undirTripleToAssocLeftPair S).1 := by
      apply Subtype.ext; ext γ
      change γ ∈ pAZ.1 ∩ (pAZ.1 ∩ pXY.1) ∩ curvesThrough τ Z.carrier ↔ γ ∈ pAZ.1 ∩ pXY.1
      simp only [mem_inter_iff]
      exact ⟨fun h ↦ h.1.2, fun h ↦ ⟨⟨h.1, h⟩, (pAZ.2 h.1).2⟩⟩
    change Quot.mk (Types.coendRel (explicitAssocLeftDiagram (undirConjProfunctor τ) X Y Z W))
        ⟨W, undirTripleToAssocLeftPair S⟩ =
      Quot.mk (Types.coendRel (explicitAssocLeftDiagram (undirConjProfunctor τ) X Y Z W))
        ⟨A, (pAZ, pXY)⟩
    rw [← hstep1, hleft, hstep2, hright]; rfl
  inv_hom_id := ConcreteCategory.ext_apply fun S ↦ Subtype.ext (inter_self S.1)

private def undirConjAssocRightIsoTriple (X Y Z W : UndirSliceObj τ) :
    ExplicitAssocRight (undirConjProfunctor τ) X Y Z W ≅ UndirConjTriple W X Y Z where
  hom := ↾Quot.lift
    (fun ⟨_, pXA, pYZ⟩ ↦
      ⟨pXA.1 ∩ pYZ.1, fun _ ⟨h1, h2⟩ ↦
        ⟨⟨⟨(pXA.2 h1).1.1, (pXA.2 h1).1.2⟩, (pYZ.2 h2).1.2⟩, (pYZ.2 h2).2⟩⟩)
    (fun _ _ h ↦ by
      cases h with
      | mk f y =>
        rcases y with ⟨pXA, pYZ⟩
        apply Subtype.ext; ext γ
        change γ ∈ pXA.1 ∩ (pYZ.1 ∩ f.curves) ↔
          γ ∈ (pXA.1 ∩ curvesThrough τ X.carrier ∩ f.curves) ∩ pYZ.1
        simp only [mem_inter_iff]
        exact ⟨fun ⟨h1, h2, hf⟩ ↦ ⟨⟨⟨h1, (pXA.2 h1).1.2⟩, hf⟩, h2⟩,
          fun ⟨⟨⟨h1, _⟩, hf⟩, h2⟩ ↦ ⟨h1, h2, hf⟩⟩)
  inv := ↾fun S ↦ Quot.mk _ ⟨W, undirTripleToAssocRightPair S⟩
  hom_inv_id := ConcreteCategory.ext_apply fun z ↦ by
    refine Quot.inductionOn z fun ⟨A, pXA, pYZ⟩ ↦ ?_
    let fS : W ⟶ A := ⟨pXA.1, fun _ h ↦ ⟨(pXA.2 h).1.1, (pXA.2 h).2⟩⟩
    let q1 : ((undirConjProfunctor τ).obj (X, W)).obj (op W) :=
      ⟨pXA.1, fun _ h ↦ ⟨⟨(pXA.2 h).1.1, (pXA.2 h).1.2⟩, (pXA.2 h).1.1⟩⟩
    have hstep1 :
        Quot.mk (Types.coendRel (explicitAssocRightDiagram (undirConjProfunctor τ) X Y Z W))
          ⟨W, (q1, ((undirConjProfunctor τ).obj (Y, Z)).map fS.op pYZ)⟩ =
        Quot.mk _ ⟨A, (((tensorLeft (undirConjProfunctor τ) X).map fS).app (op W) q1, pYZ)⟩ :=
      Quot.sound (Types.coendRel.mk
        (F := explicitAssocRightDiagram (undirConjProfunctor τ) X Y Z W) fS (q1, pYZ))
    have hq1_eq : ((tensorLeft (undirConjProfunctor τ) X).map fS).app (op W) q1 = pXA := by
      apply Subtype.ext; ext γ
      change γ ∈ pXA.1 ∩ curvesThrough τ X.carrier ∩ pXA.1 ↔ γ ∈ pXA.1
      simp only [mem_inter_iff]
      exact ⟨fun h ↦ h.1.1, fun h ↦ ⟨⟨h, (pXA.2 h).1.2⟩, h⟩⟩
    rw [hq1_eq] at hstep1
    let S : UndirConjTriple W X Y Z :=
      ⟨pXA.1 ∩ pYZ.1, fun _ ⟨h1, h2⟩ ↦
        ⟨⟨⟨(pXA.2 h1).1.1, (pXA.2 h1).1.2⟩, (pYZ.2 h2).1.2⟩, (pYZ.2 h2).2⟩⟩
    let fST : W ⟶ W := ⟨S.1, fun _ h ↦ ⟨(S.2 h).1.1.1, (S.2 h).1.1.1⟩⟩
    let q2 := (undirTripleToAssocRightPair S).2
    have hstep2 :
        Quot.mk (Types.coendRel (explicitAssocRightDiagram (undirConjProfunctor τ) X Y Z W))
          ⟨W, (q1, ((undirConjProfunctor τ).obj (Y, Z)).map fST.op q2)⟩ =
        Quot.mk _ ⟨W, (((tensorLeft (undirConjProfunctor τ) X).map fST).app (op W) q1, q2)⟩ :=
      Quot.sound (Types.coendRel.mk
        (F := explicitAssocRightDiagram (undirConjProfunctor τ) X Y Z W) fST (q1, q2))
    have hleft : ((undirConjProfunctor τ).obj (Y, Z)).map fS.op pYZ =
        ((undirConjProfunctor τ).obj (Y, Z)).map fST.op q2 := by
      apply Subtype.ext; ext γ
      change γ ∈ pYZ.1 ∩ pXA.1 ↔ γ ∈ (pXA.1 ∩ pYZ.1) ∩ (pXA.1 ∩ pYZ.1)
      simp only [mem_inter_iff]; tauto
    have hright : ((tensorLeft (undirConjProfunctor τ) X).map fST).app (op W) q1 =
        (undirTripleToAssocRightPair S).1 := by
      apply Subtype.ext; ext γ
      change γ ∈ pXA.1 ∩ curvesThrough τ X.carrier ∩ (pXA.1 ∩ pYZ.1) ↔ γ ∈ pXA.1 ∩ pYZ.1
      simp only [mem_inter_iff]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨h.1, (pXA.2 h.1).1.2⟩, h⟩⟩
    change Quot.mk (Types.coendRel (explicitAssocRightDiagram (undirConjProfunctor τ) X Y Z W))
        ⟨W, undirTripleToAssocRightPair S⟩ =
      Quot.mk (Types.coendRel (explicitAssocRightDiagram (undirConjProfunctor τ) X Y Z W))
        ⟨A, (pXA, pYZ)⟩
    rw [← hstep1, hleft, hstep2, hright]; rfl
  inv_hom_id := ConcreteCategory.ext_apply fun S ↦ Subtype.ext (inter_self S.1)

/-- Componentwise associator isomorphism for `undirConjProfunctor τ`. -/
def undirConjAssociatorIso (X Y Z W : UndirSliceObj τ) :
    ExplicitAssocLeft (undirConjProfunctor τ) X Y Z W ≅
      ExplicitAssocRight (undirConjProfunctor τ) X Y Z W :=
  undirConjAssocLeftIsoTriple X Y Z W ≪≫ (undirConjAssocRightIsoTriple X Y Z W).symm

/-- Left unitor equivalence `∫^ A, I(A) × (A ∧ Y)(W) ≃ (W ⟶ Y)` in `UndirSliceObj τ`. -/
def undirConjLeftUnitorEquiv (Y W : UndirSliceObj τ) :
    ((leftUnitorProf (undirConjProfunctor τ) (undirSliceUnitPresheaf τ)).obj Y).obj (op W) ≃
      (W ⟶ Y) where
  toFun := leftUnitorProf.desc
    (fun _ j pAY ↦ ⟨j.1 ∩ pAY.1, fun _ ⟨_, h⟩ ↦ ⟨(pAY.2 h).1.1, (pAY.2 h).2⟩⟩)
    (fun f j pAY ↦ by
      apply UndirSliceObj.hom_ext; ext γ
      change γ ∈ (j.1 ∩ f.curves) ∩ pAY.1 ↔
        γ ∈ j.1 ∩ (pAY.1 ∩ f.curves ∩ curvesThrough τ Y.carrier)
      simp only [mem_inter_iff]
      exact ⟨fun ⟨⟨hj, hf⟩, hp⟩ ↦ ⟨hj, ⟨hp, hf⟩, (pAY.2 hp).2⟩,
        fun ⟨hj, ⟨hp, hf⟩, _⟩ ↦ ⟨⟨hj, hf⟩, hp⟩⟩)
  invFun S :=
    leftUnitorProf.mk (undirConjProfunctor τ) (undirSliceUnitPresheaf τ) Y W W
      ⟨S.curves, S.subset_left⟩
      ⟨S.curves, fun _ h ↦ ⟨⟨S.subset_left h, S.subset_left h⟩, S.subset_right h⟩⟩
  left_inv z := by
    refine leftUnitorProf.inductionOn z fun A j pAY ↦ ?_
    let fS : W ⟶ A := ⟨pAY.1, fun _ h ↦ ⟨(pAY.2 h).1.1, (pAY.2 h).1.2⟩⟩
    let q1 : ((undirConjProfunctor τ).obj (W, Y)).obj (op W) :=
      ⟨pAY.1, fun _ h ↦ ⟨⟨(pAY.2 h).1.1, (pAY.2 h).1.1⟩, (pAY.2 h).2⟩⟩
    have hstep1 := leftUnitorProf.mk_eq_of_map (P := undirConjProfunctor τ)
      (J := undirSliceUnitPresheaf τ) (Y := Y) (W := W) fS j q1
    have hq1_eq :
        ((undirConjProfunctor τ).map ((fS, 𝟙 Y) : (W, Y) ⟶ (A, Y))).app (op W) q1 = pAY := by
      apply Subtype.ext; ext γ
      change γ ∈ pAY.1 ∩ pAY.1 ∩ curvesThrough τ Y.carrier ↔ γ ∈ pAY.1
      simp only [mem_inter_iff]
      exact ⟨fun h ↦ h.1.1, fun h ↦ ⟨⟨h, h⟩, (pAY.2 h).2⟩⟩
    rw [hq1_eq] at hstep1
    let S : W ⟶ Y := ⟨j.1 ∩ pAY.1, fun _ ⟨_, h⟩ ↦ ⟨(pAY.2 h).1.1, (pAY.2 h).2⟩⟩
    let fST : W ⟶ W := ⟨S.curves, subset_inter S.subset_left S.subset_left⟩
    let j' : (undirSliceUnitPresheaf τ).obj (op W) := ⟨S.curves, S.subset_left⟩
    have hstep2 := leftUnitorProf.mk_eq_of_map (P := undirConjProfunctor τ)
      (J := undirSliceUnitPresheaf τ) (Y := Y) (W := W) fST j' q1
    have hleft : (undirSliceUnitPresheaf τ).map fS.op j =
        (undirSliceUnitPresheaf τ).map fST.op j' := by
      apply Subtype.ext; ext γ
      change γ ∈ j.1 ∩ pAY.1 ↔ γ ∈ (j.1 ∩ pAY.1) ∩ (j.1 ∩ pAY.1)
      simp only [mem_inter_iff]; tauto
    have hright : ((undirConjProfunctor τ).map ((fST, 𝟙 Y) : (W, Y) ⟶ (W, Y))).app (op W) q1 =
        ⟨S.curves, fun _ h ↦ ⟨⟨S.subset_left h, S.subset_left h⟩, S.subset_right h⟩⟩ := by
      apply Subtype.ext; ext γ
      change γ ∈ pAY.1 ∩ (j.1 ∩ pAY.1) ∩ curvesThrough τ Y.carrier ↔ γ ∈ j.1 ∩ pAY.1
      simp only [mem_inter_iff]
      exact ⟨fun h ↦ h.1.2, fun h ↦ ⟨⟨h.2, h⟩, (pAY.2 h.2).2⟩⟩
    change leftUnitorProf.mk (undirConjProfunctor τ) (undirSliceUnitPresheaf τ) Y W W j'
        ⟨S.curves, fun _ h ↦ ⟨⟨S.subset_left h, S.subset_left h⟩, S.subset_right h⟩⟩ =
      leftUnitorProf.mk (undirConjProfunctor τ) (undirSliceUnitPresheaf τ) Y W A j pAY
    rw [← hstep1, hleft, hstep2, hright]
  right_inv S := UndirSliceObj.hom_ext (inter_self S.curves)

/-- Right unitor equivalence `∫^ A, I(A) × (X ∧ A)(W) ≃ (W ⟶ X)` in `UndirSliceObj τ`. -/
def undirConjRightUnitorEquiv (X W : UndirSliceObj τ) :
    ((rightUnitorProf (undirConjProfunctor τ) (undirSliceUnitPresheaf τ)).obj X).obj (op W) ≃
      (W ⟶ X) where
  toFun := rightUnitorProf.desc
    (fun _ j pXA ↦ ⟨j.1 ∩ pXA.1, fun _ ⟨_, h⟩ ↦ ⟨(pXA.2 h).1.1, (pXA.2 h).1.2⟩⟩)
    (fun f j pXA ↦ by
      apply UndirSliceObj.hom_ext; ext γ
      change γ ∈ (j.1 ∩ f.curves) ∩ pXA.1 ↔
        γ ∈ j.1 ∩ (pXA.1 ∩ curvesThrough τ X.carrier ∩ f.curves)
      simp only [mem_inter_iff]
      exact ⟨fun ⟨⟨hj, hf⟩, hp⟩ ↦ ⟨hj, ⟨hp, (pXA.2 hp).1.2⟩, hf⟩,
        fun ⟨hj, ⟨hp, _⟩, hf⟩ ↦ ⟨⟨hj, hf⟩, hp⟩⟩)
  invFun S :=
    rightUnitorProf.mk (undirConjProfunctor τ) (undirSliceUnitPresheaf τ) X W W
      ⟨S.curves, S.subset_left⟩
      ⟨S.curves, fun _ h ↦ ⟨⟨S.subset_left h, S.subset_right h⟩, S.subset_left h⟩⟩
  left_inv z := by
    refine rightUnitorProf.inductionOn z fun A j pXA ↦ ?_
    let fS : W ⟶ A := ⟨pXA.1, fun _ h ↦ ⟨(pXA.2 h).1.1, (pXA.2 h).2⟩⟩
    let q1 : ((undirConjProfunctor τ).obj (X, W)).obj (op W) :=
      ⟨pXA.1, fun _ h ↦ ⟨⟨(pXA.2 h).1.1, (pXA.2 h).1.2⟩, (pXA.2 h).1.1⟩⟩
    have hstep1 := rightUnitorProf.mk_eq_of_map (P := undirConjProfunctor τ)
      (J := undirSliceUnitPresheaf τ) (X := X) (W := W) fS j q1
    have hq1_eq :
        ((undirConjProfunctor τ).map ((𝟙 X, fS) : (X, W) ⟶ (X, A))).app (op W) q1 = pXA := by
      apply Subtype.ext; ext γ
      change γ ∈ pXA.1 ∩ curvesThrough τ X.carrier ∩ pXA.1 ↔ γ ∈ pXA.1
      simp only [mem_inter_iff]
      exact ⟨fun h ↦ h.1.1, fun h ↦ ⟨⟨h, (pXA.2 h).1.2⟩, h⟩⟩
    rw [hq1_eq] at hstep1
    let S : W ⟶ X := ⟨j.1 ∩ pXA.1, fun _ ⟨_, h⟩ ↦ ⟨(pXA.2 h).1.1, (pXA.2 h).1.2⟩⟩
    let fST : W ⟶ W := ⟨S.curves, subset_inter S.subset_left S.subset_left⟩
    let j' : (undirSliceUnitPresheaf τ).obj (op W) := ⟨S.curves, S.subset_left⟩
    have hstep2 := rightUnitorProf.mk_eq_of_map (P := undirConjProfunctor τ)
      (J := undirSliceUnitPresheaf τ) (X := X) (W := W) fST j' q1
    have hleft : (undirSliceUnitPresheaf τ).map fS.op j =
        (undirSliceUnitPresheaf τ).map fST.op j' := by
      apply Subtype.ext; ext γ
      change γ ∈ j.1 ∩ pXA.1 ↔ γ ∈ (j.1 ∩ pXA.1) ∩ (j.1 ∩ pXA.1)
      simp only [mem_inter_iff]; tauto
    have hright : ((undirConjProfunctor τ).map ((𝟙 X, fST) : (X, W) ⟶ (X, W))).app (op W) q1 =
        ⟨S.curves, fun _ h ↦ ⟨⟨S.subset_left h, S.subset_right h⟩, S.subset_left h⟩⟩ := by
      apply Subtype.ext; ext γ
      change γ ∈ pXA.1 ∩ curvesThrough τ X.carrier ∩ (j.1 ∩ pXA.1) ↔ γ ∈ j.1 ∩ pXA.1
      simp only [mem_inter_iff]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨h.2, (pXA.2 h.2).1.2⟩, h⟩⟩
    change rightUnitorProf.mk (undirConjProfunctor τ) (undirSliceUnitPresheaf τ) X W W j'
        ⟨S.curves, fun _ h ↦ ⟨⟨S.subset_left h, S.subset_right h⟩, S.subset_left h⟩⟩ =
      rightUnitorProf.mk (undirConjProfunctor τ) (undirSliceUnitPresheaf τ) X W A j pXA
    rw [← hstep1, hleft, hstep2, hright]
  right_inv S := UndirSliceObj.hom_ext (inter_self S.curves)

/-- Naturality of the componentwise associator `undirConjAssociatorIso` in all four slices. -/
theorem undirConjAssociator_naturality {X X' Y Y' Z Z' W W' : UndirSliceObj τ}
    (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') (k : W' ⟶ W) (A : UndirSliceObj τ)
    (pAZ : ((undirConjProfunctor τ).obj (A, Z)).obj (op W))
    (pXY : ((undirConjProfunctor τ).obj (X, Y)).obj (op A)) :
    (undirConjAssociatorIso X' Y' Z' W').hom
      (Quot.mk _ ⟨A, (((undirConjProfunctor τ).map ((𝟙 A, h) : (A, Z) ⟶ (A, Z'))).app (op W')
        (((undirConjProfunctor τ).obj (A, Z)).map k.op pAZ),
        ((undirConjProfunctor τ).map ((f, g) : (X, Y) ⟶ (X', Y'))).app (op A) pXY)⟩) =
    (explicitAssocRightIso (undirConjProfunctor τ) X' Y' Z' W').inv
      ((((assocRightProf (undirConjProfunctor τ)).map
        ((f, (g, h)) : (X, (Y, Z)) ⟶ (X', (Y', Z')))).app (op W')
        (((assocRightProf (undirConjProfunctor τ)).obj (X, (Y, Z))).map k.op
          ((explicitAssocRightIso (undirConjProfunctor τ) X Y Z W).hom
            ((undirConjAssociatorIso X Y Z W).hom (Quot.mk _ ⟨A, (pAZ, pXY)⟩)))))) := by
  have h1 : (undirConjAssocLeftIsoTriple X' Y' Z' W').hom
      (Quot.mk _ ⟨A, (((undirConjProfunctor τ).map ((𝟙 A, h) : (A, Z) ⟶ (A, Z'))).app (op W')
        (((undirConjProfunctor τ).obj (A, Z)).map k.op pAZ),
        ((undirConjProfunctor τ).map ((f, g) : (X, Y) ⟶ (X', Y'))).app (op A) pXY)⟩) =
    (undirConjAssocRightIsoTriple X' Y' Z' W').hom
      ((explicitAssocRightIso (undirConjProfunctor τ) X' Y' Z' W').inv
        ((((assocRightProf (undirConjProfunctor τ)).map
          ((f, (g, h)) : (X, (Y, Z)) ⟶ (X', (Y', Z')))).app (op W')
          (((assocRightProf (undirConjProfunctor τ)).obj (X, (Y, Z))).map k.op
            ((explicitAssocRightIso (undirConjProfunctor τ) X Y Z W).hom
              ((undirConjAssociatorIso X Y Z W).hom (Quot.mk _ ⟨A, (pAZ, pXY)⟩))))))) := by
    apply Subtype.ext; ext γ
    change γ ∈ (((pAZ.1 ∩ k.curves) ∩ curvesThrough τ A.carrier ∩ h.curves) ∩
        ((pXY.1 ∩ f.curves) ∩ g.curves)) ↔
      γ ∈ (((((pAZ.1 ∩ pXY.1) ∩ k.curves) ∩ f.curves) ∩ curvesThrough τ W.carrier) ∩
        (((pAZ.1 ∩ pXY.1) ∩ g.curves) ∩ h.curves))
    simp only [mem_inter_iff]
    exact ⟨fun ⟨⟨⟨⟨hAZ, hk⟩, _⟩, hh⟩, ⟨hXY, hf⟩, hg⟩ ↦
        ⟨⟨⟨⟨⟨hAZ, hXY⟩, hk⟩, hf⟩, k.subset_right hk⟩, ⟨⟨hAZ, hXY⟩, hg⟩, hh⟩,
      fun ⟨⟨⟨⟨⟨hAZ, hXY⟩, hk⟩, hf⟩, _⟩, ⟨_, hg⟩, hh⟩ ↦
        ⟨⟨⟨⟨hAZ, hk⟩, (pXY.2 hXY).1.1⟩, hh⟩, ⟨hXY, hf⟩, hg⟩⟩
  have h2 := congrArg (undirConjAssocRightIsoTriple X' Y' Z' W').inv h1
  simpa only [undirConjAssociatorIso, Iso.trans_hom, Iso.symm_hom, ConcreteCategory.comp_apply,
    Iso.hom_inv_id_apply] using h2

/-- Naturality of the left unitor equivalence `undirConjLeftUnitorEquiv`. -/
theorem undirConjLeftUnitor_naturality {Y Y' W W' : UndirSliceObj τ}
    (g : Y ⟶ Y') (k : W' ⟶ W) (A : UndirSliceObj τ)
    (j : (undirSliceUnitPresheaf τ).obj (op A))
    (pAY : ((undirConjProfunctor τ).obj (A, Y)).obj (op W)) :
    undirConjLeftUnitorEquiv Y' W'
      (leftUnitorProf.mk (undirConjProfunctor τ) (undirSliceUnitPresheaf τ) Y' W' A j
        (((undirConjProfunctor τ).map ((𝟙 A, g) : (A, Y) ⟶ (A, Y'))).app (op W')
          (((undirConjProfunctor τ).obj (A, Y)).map k.op pAY))) =
    k ≫ undirConjLeftUnitorEquiv Y W
      (leftUnitorProf.mk (undirConjProfunctor τ) (undirSliceUnitPresheaf τ) Y W A j pAY) ≫ g := by
  apply UndirSliceObj.hom_ext; ext γ
  change γ ∈ j.1 ∩ (((pAY.1 ∩ k.curves) ∩ curvesThrough τ A.carrier) ∩ g.curves) ↔
    γ ∈ k.curves ∩ ((j.1 ∩ pAY.1) ∩ g.curves)
  simp only [mem_inter_iff]
  exact ⟨fun ⟨hj, ⟨⟨hp, hk⟩, _⟩, hg⟩ ↦ ⟨hk, ⟨hj, hp⟩, hg⟩,
    fun ⟨hk, ⟨hj, hp⟩, hg⟩ ↦ ⟨hj, ⟨⟨hp, hk⟩, j.2 hj⟩, hg⟩⟩

/-- Naturality of the right unitor equivalence `undirConjRightUnitorEquiv`. -/
theorem undirConjRightUnitor_naturality {X X' W W' : UndirSliceObj τ}
    (f : X ⟶ X') (k : W' ⟶ W) (A : UndirSliceObj τ)
    (j : (undirSliceUnitPresheaf τ).obj (op A))
    (pXA : ((undirConjProfunctor τ).obj (X, A)).obj (op W)) :
    undirConjRightUnitorEquiv X' W'
      (rightUnitorProf.mk (undirConjProfunctor τ) (undirSliceUnitPresheaf τ) X' W' A j
        (((undirConjProfunctor τ).map ((f, 𝟙 A) : (X, A) ⟶ (X', A))).app (op W')
          (((undirConjProfunctor τ).obj (X, A)).map k.op pXA))) =
    k ≫ undirConjRightUnitorEquiv X W
      (rightUnitorProf.mk (undirConjProfunctor τ) (undirSliceUnitPresheaf τ) X W A j pXA) ≫ f := by
  apply UndirSliceObj.hom_ext; ext γ
  change γ ∈ j.1 ∩ (((pXA.1 ∩ k.curves) ∩ f.curves) ∩ curvesThrough τ A.carrier) ↔
    γ ∈ k.curves ∩ ((j.1 ∩ pXA.1) ∩ f.curves)
  simp only [mem_inter_iff]
  exact ⟨fun ⟨hj, ⟨⟨hp, hk⟩, hf⟩, _⟩ ↦ ⟨hk, ⟨hj, hp⟩, hf⟩,
    fun ⟨hk, ⟨hj, hp⟩, hf⟩ ↦ ⟨hj, ⟨⟨hp, hk⟩, hf⟩, j.2 hj⟩⟩

/-- Pentagon coherence law for the undirected conjunction promonoidal structure. -/
theorem undirConjPromonoidal_pentagon
    (X₁ X₂ X₃ X₄ W A B : UndirSliceObj τ)
    (p₁ : ((undirConjProfunctor τ).obj (X₁, X₂)).obj (op A))
    (p₂ : ((undirConjProfunctor τ).obj (A, X₃)).obj (op B))
    (p₃ : ((undirConjProfunctor τ).obj (B, X₄)).obj (op W)) :
    let assoc := explicitAssociatorNatIso (undirConjProfunctor τ) undirConjAssociatorIso
      undirConjAssociator_naturality
    pentagonLeftStep (undirConjProfunctor τ) assoc X₁ X₂ X₃ X₄ W B
      (((assoc.hom.app ((X₁, X₂), X₃)).app (op B))
        (assocLeftProf.mk (undirConjProfunctor τ) X₁ X₂ X₃ B A p₁ p₂)) p₃ =
    pentagonRightStep (undirConjProfunctor τ) assoc X₁ X₂ X₃ X₄ W A p₁
      (((assoc.hom.app ((A, X₃), X₄)).app (op W))
        (assocLeftProf.mk (undirConjProfunctor τ) A X₃ X₄ W B p₂ p₃)) := by
  intro assoc
  let t₁R : ((undirConjProfunctor τ).obj (X₃, X₄)).obj (op W) :=
    ⟨p₃.1 ∩ p₂.1, fun _ ⟨h3, h2⟩ ↦ ⟨⟨(p₃.2 h3).1.1, (p₂.2 h2).2⟩, (p₃.2 h3).2⟩⟩
  let C123 : Set (CausalCurve τ) := (p₃.1 ∩ p₂.1) ∩ p₁.1
  have hC123_sub : C123 ⊆ curvesThrough τ W.carrier := fun _ h ↦ (p₃.2 h.1.1).1.1
  let f : W ⟶ W := ⟨C123, subset_inter hC123_sub hC123_sub⟩
  let t₂ : ((undirConjProfunctor τ).obj (X₂, W)).obj (op W) :=
    ⟨C123, fun _ h ↦ ⟨⟨hC123_sub h, (p₁.2 h.2).2⟩, hC123_sub h⟩⟩
  let r₂ : ((undirConjProfunctor τ).obj (X₁, W)).obj (op W) :=
    ⟨C123, fun _ h ↦ ⟨⟨hC123_sub h, (p₁.2 h.2).1.2⟩, hC123_sub h⟩⟩
  have hrel := TripleAssocRight.mk_eq_of_map (P := undirConjProfunctor τ)
    (X₁ := X₁) (X₂ := X₂) (X₃ := X₃) (X₄ := X₄) (W := W) f (𝟙 W) t₁R t₂ r₂
  have hL :
      pentagonLeftStep (undirConjProfunctor τ) assoc X₁ X₂ X₃ X₄ W B
        (((assoc.hom.app ((X₁, X₂), X₃)).app (op B))
          (assocLeftProf.mk (undirConjProfunctor τ) X₁ X₂ X₃ B A p₁ p₂)) p₃ =
      TripleAssocRight.mk (undirConjProfunctor τ) X₁ X₂ X₃ X₄ W W W
        (((undirConjProfunctor τ).obj (X₃, X₄)).map f.op t₁R)
        (((undirConjProfunctor τ).obj (X₂, W)).map (𝟙 W).op t₂) r₂ := by
    change TripleAssocRight.mk (undirConjProfunctor τ) X₁ X₂ X₃ X₄ W W W _ _ _ = _
    congr 1
    · apply Subtype.ext; ext γ
      change γ ∈ (p₃.1 ∩ (p₂.1 ∩ p₁.1)) ∩ (p₂.1 ∩ p₁.1) ↔
        γ ∈ (p₃.1 ∩ p₂.1) ∩ ((p₃.1 ∩ p₂.1) ∩ p₁.1)
      simp only [mem_inter_iff]; tauto
    · apply Subtype.ext; ext γ
      change γ ∈ (p₃.1 ∩ (p₂.1 ∩ p₁.1)) ∩ (p₂.1 ∩ p₁.1) ↔
        γ ∈ ((p₃.1 ∩ p₂.1) ∩ p₁.1) ∩ curvesThrough τ W.carrier
      simp only [mem_inter_iff]
      exact ⟨fun h ↦ ⟨⟨⟨h.1.1, h.2.1⟩, h.2.2⟩, (p₃.2 h.1.1).1.1⟩,
        fun h ↦ ⟨⟨h.1.1.1, h.1.1.2, h.1.2⟩, h.1.1.2, h.1.2⟩⟩
    · apply Subtype.ext; ext γ
      change γ ∈ p₃.1 ∩ (p₂.1 ∩ p₁.1) ↔ γ ∈ (p₃.1 ∩ p₂.1) ∩ p₁.1
      simp only [mem_inter_iff]; tauto
  have hR :
      TripleAssocRight.mk (undirConjProfunctor τ) X₁ X₂ X₃ X₄ W W W t₁R
        (((undirConjProfunctor τ).map ((𝟙 X₂, f) : (X₂, W) ⟶ (X₂, W))).app (op W) t₂)
        (((undirConjProfunctor τ).map ((𝟙 X₁, 𝟙 W) : (X₁, W) ⟶ (X₁, W))).app (op W) r₂) =
      pentagonRightStep (undirConjProfunctor τ) assoc X₁ X₂ X₃ X₄ W A p₁
        (((assoc.hom.app ((A, X₃), X₄)).app (op W))
          (assocLeftProf.mk (undirConjProfunctor τ) A X₃ X₄ W B p₂ p₃)) := by
    change _ = TripleAssocRight.mk (undirConjProfunctor τ) X₁ X₂ X₃ X₄ W W W _ _ _
    congr 1
    · apply Subtype.ext; ext γ
      change γ ∈ (((p₃.1 ∩ p₂.1) ∩ p₁.1) ∩ curvesThrough τ X₂.carrier) ∩
          ((p₃.1 ∩ p₂.1) ∩ p₁.1) ↔
        γ ∈ (p₃.1 ∩ p₂.1) ∩ p₁.1
      simp only [mem_inter_iff]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨h, (p₁.2 h.2).2⟩, h⟩⟩
    · apply Subtype.ext; ext γ
      change γ ∈ (((p₃.1 ∩ p₂.1) ∩ p₁.1) ∩ curvesThrough τ X₁.carrier) ∩
          curvesThrough τ W.carrier ↔
        γ ∈ (p₃.1 ∩ p₂.1) ∩ p₁.1
      simp only [mem_inter_iff]
      exact ⟨fun h ↦ h.1.1, fun h ↦ ⟨⟨h, (p₁.2 h.2).1.2⟩, hC123_sub h⟩⟩
  exact hL.trans (hrel.trans hR)

/-- Triangle coherence law for the undirected conjunction promonoidal structure. -/
theorem undirConjPromonoidal_triangle
    (X Y W A B : UndirSliceObj τ)
    (j : (undirSliceUnitPresheaf τ).obj (op A))
    (p₁ : ((undirConjProfunctor τ).obj (X, A)).obj (op B))
    (p₂ : ((undirConjProfunctor τ).obj (B, Y)).obj (op W)) :
    assocRightProf.desc
      (fun C' q₁ q₂ ↦ (((tensorLeft (undirConjProfunctor τ) X).map
        (undirConjLeftUnitorEquiv Y C' (leftUnitorProf.mk (undirConjProfunctor τ)
          (undirSliceUnitPresheaf τ) Y C' A j q₁))).app (op W)) q₂)
      (fun {C' C''} g q₁ q₂ ↦ by
        have h := undirConjLeftUnitor_naturality (𝟙 Y) g A j q₁
        have hid : ((undirConjProfunctor τ).map ((𝟙 A, 𝟙 Y) : (A, Y) ⟶ (A, Y))).app (op C')
            (((undirConjProfunctor τ).obj (A, Y)).map g.op q₁) =
            ((undirConjProfunctor τ).obj (A, Y)).map g.op q₁ :=
          ConcreteCategory.congr_hom
            (NatTrans.congr_app ((undirConjProfunctor τ).map_id (A, Y)) (op C')) _
        rw [hid, Category.comp_id] at h
        rw [h, (tensorLeft (undirConjProfunctor τ) X).map_comp]; rfl)
      ((explicitAssocRightIso (undirConjProfunctor τ) X A Y W).hom
        ((undirConjAssociatorIso X A Y W).hom (Quot.mk _ ⟨B, (p₂, p₁)⟩))) =
    (((tensorRight (undirConjProfunctor τ) Y).map
      (undirConjRightUnitorEquiv X B (rightUnitorProf.mk (undirConjProfunctor τ)
        (undirSliceUnitPresheaf τ) X B A j p₁))).app (op W)) p₂ := by
  apply Subtype.ext; ext γ
  change γ ∈ ((p₂.1 ∩ p₁.1) ∩ curvesThrough τ X.carrier) ∩ (j.1 ∩ (p₂.1 ∩ p₁.1)) ↔
    γ ∈ (p₂.1 ∩ (j.1 ∩ p₁.1)) ∩ curvesThrough τ Y.carrier
  simp only [mem_inter_iff]
  exact ⟨fun ⟨⟨⟨h2, h1⟩, _⟩, hj, _, _⟩ ↦ ⟨⟨h2, hj, h1⟩, (p₂.2 h2).2⟩,
    fun ⟨⟨h2, hj, h1⟩, _⟩ ↦ ⟨⟨⟨h2, h1⟩, (p₁.2 h1).1.2⟩, hj, h2, h1⟩⟩

/-- `UndirSliceObj τ` is a promonoidal category with tensor profunctor `undirConjProfunctor τ`
and unit presheaf `undirSliceUnitPresheaf τ`. -/
instance instPromonoidalCategoryUndirSliceObj : PromonoidalCategory.{u} (UndirSliceObj τ) :=
  PromonoidalCategory.ofExplicit.{u, u, u} (undirConjProfunctor τ) (undirSliceUnitPresheaf τ)
    undirConjAssociatorIso undirConjAssociator_naturality
    undirConjLeftUnitorEquiv undirConjLeftUnitor_naturality
    undirConjRightUnitorEquiv undirConjRightUnitor_naturality
    undirConjPromonoidal_pentagon undirConjPromonoidal_triangle

@[simp] theorem undirPromonoidal_tensor_eq (τ : TimeOrientation g) :
    PromonoidalCategory.tensor (C := UndirSliceObj τ) = undirConjProfunctor τ := rfl

@[simp] theorem undirPromonoidal_unit_eq (τ : TimeOrientation g) :
    PromonoidalCategory.unit (C := UndirSliceObj τ) = undirSliceUnitPresheaf τ := rfl

/-- The symmetry natural isomorphism `(X ∧ Y)(Z) ≅ (Y ∧ X)(Z)` acting as the identity on sets
of causal curves. -/
@[expose] def undirConjBraidingIso (τ : TimeOrientation g) :
    undirConjProfunctor τ ≅
      (Prod.braiding (UndirSliceObj τ) (UndirSliceObj τ)).functor ⋙ undirConjProfunctor τ :=
  NatIso.ofComponents
    (fun ⟨X, Y⟩ ↦ NatIso.ofComponents
      (fun ⟨Z⟩ ↦ {
        hom := ↾fun C ↦ ⟨C.1, fun _ h ↦ ⟨⟨(C.2 h).1.1, (C.2 h).2⟩, (C.2 h).1.2⟩⟩
        inv := ↾fun C ↦ ⟨C.1, fun _ h ↦ ⟨⟨(C.2 h).1.1, (C.2 h).2⟩, (C.2 h).1.2⟩⟩
        hom_inv_id := ConcreteCategory.ext_apply fun _ ↦ rfl
        inv_hom_id := ConcreteCategory.ext_apply fun _ ↦ rfl })
      fun _ ↦ ConcreteCategory.ext_apply fun _ ↦ rfl)
    fun {XY XY'} _ ↦ by
      rcases XY with ⟨X, Y⟩; rcases XY' with ⟨X', Y'⟩
      refine NatTrans.ext (funext fun ⟨Z⟩ ↦ ConcreteCategory.ext_apply fun _ ↦ ?_)
      exact Subtype.ext (inter_right_comm _ _ _)

/-- `UndirSliceObj τ` is a symmetric promonoidal category under undirected conjunction. -/
instance instSymmetricPromonoidalCategoryUndirSliceObj :
    SymmetricPromonoidalCategory.{u} (UndirSliceObj τ) where
  braiding := undirConjBraidingIso τ
  braiding_braiding _ _ _ _ := rfl
  hexagon X Y Z W A p₁ p₂ := by
    change assocRightProf.mk (undirConjProfunctor τ) Y Z X W W _ _ =
      assocRightProf.mk (undirConjProfunctor τ) Y Z X W W _ _
    congr 1
    · apply Subtype.ext; ext γ
      change γ ∈ (p₂.1 ∩ p₁.1) ∩ (p₂.1 ∩ p₁.1) ↔ γ ∈ p₂.1 ∩ p₁.1
      simp only [mem_inter_iff, and_self]
    · apply Subtype.ext; ext γ
      change γ ∈ (p₂.1 ∩ p₁.1) ∩ (p₂.1 ∩ p₁.1) ↔ γ ∈ p₂.1 ∩ p₁.1
      simp only [mem_inter_iff, and_self]

/-! ### 2. Disjunction Presheaf, Funny Tensor Functor, and Representability on `UndirSlice` -/

/-- The undirected disjunction presheaf `(X ∨ Y)(-) : UndirSliceᵒᵖ ⥤ Type u` sending a slice `Z`
to `𝒫(C[Z] ∩ (C[X] ∪ C[Y]))` and acting on morphisms by intersection. -/
@[expose] def undirDisjPresheaf (X Y : UndirSliceObj τ) : (UndirSliceObj τ)ᵒᵖ ⥤ Type u where
  obj Z :=
    { C : Set (CausalCurve τ) //
      C ⊆ curvesThrough τ Z.unop.carrier ∩
        (curvesThrough τ X.carrier ∪ curvesThrough τ Y.carrier) }
  map {Z Z'} S := ↾fun C ↦
    ⟨C.1 ∩ S.unop.curves, fun _ ⟨hC, hS⟩ ↦ ⟨S.unop.subset_left hS, (C.2 hC).2⟩⟩
  map_id Z := ConcreteCategory.ext_apply fun C ↦ Subtype.ext <|
    inter_eq_left.mpr (C.2.trans inter_subset_left)
  map_comp f g := ConcreteCategory.ext_apply fun C ↦ Subtype.ext <| by
    ext γ
    change γ ∈ C.1 ∩ (g.unop.curves ∩ f.unop.curves) ↔
      γ ∈ (C.1 ∩ f.unop.curves) ∩ g.unop.curves
    simp only [mem_inter_iff]; tauto

theorem undirDisjPresheaf_obj (X Y : UndirSliceObj τ) (Z : (UndirSliceObj τ)ᵒᵖ) :
    (undirDisjPresheaf X Y).obj Z =
      { C : Set (CausalCurve τ) //
        C ⊆ curvesThrough τ Z.unop.carrier ∩
          (curvesThrough τ X.carrier ∪ curvesThrough τ Y.carrier) } := rfl

@[simp] theorem undirDisjPresheaf_map_val {X Y : UndirSliceObj τ} {Z Z' : (UndirSliceObj τ)ᵒᵖ}
    (S : Z ⟶ Z') (C : (undirDisjPresheaf X Y).obj Z) :
    ((undirDisjPresheaf X Y).map S C).1 = C.1 ∩ S.unop.curves := rfl

/-- Left natural action `(S ∨ Y) : (X ∨ Y)(-) ⟶ (X' ∨ Y)(-)` sending `C` to `C ∩ (S ∪ C[Y])`. -/
@[expose] def undirDisjMapLeft {X X' : UndirSliceObj τ} (S : X ⟶ X') (Y : UndirSliceObj τ) :
    undirDisjPresheaf X Y ⟶ undirDisjPresheaf X' Y where
  app _ := ↾fun C ↦
    ⟨C.1 ∩ (S.curves ∪ curvesThrough τ Y.carrier), fun _ ⟨hC, hSY⟩ ↦
      ⟨(C.2 hC).1, hSY.imp (fun hS ↦ S.subset_right hS) id⟩⟩
  naturality {_ _} _ := ConcreteCategory.ext_apply fun _ ↦
    Subtype.ext (inter_right_comm _ _ _)

@[simp] theorem undirDisjMapLeft_app_val {X X' : UndirSliceObj τ} (S : X ⟶ X')
    (Y : UndirSliceObj τ) (Z : (UndirSliceObj τ)ᵒᵖ) (C : (undirDisjPresheaf X Y).obj Z) :
    ((undirDisjMapLeft S Y).app Z C).1 = C.1 ∩ (S.curves ∪ curvesThrough τ Y.carrier) := rfl

/-- Right natural action `(X ∨ T) : (X ∨ Y)(-) ⟶ (X ∨ Y')(-)` sending `C` to `C ∩ (C[X] ∪ T)`. -/
@[expose] def undirDisjMapRight (X : UndirSliceObj τ) {Y Y' : UndirSliceObj τ} (T : Y ⟶ Y') :
    undirDisjPresheaf X Y ⟶ undirDisjPresheaf X Y' where
  app _ := ↾fun C ↦
    ⟨C.1 ∩ (curvesThrough τ X.carrier ∪ T.curves), fun _ ⟨hC, hXT⟩ ↦
      ⟨(C.2 hC).1, hXT.imp id (fun hT ↦ T.subset_right hT)⟩⟩
  naturality {_ _} _ := ConcreteCategory.ext_apply fun _ ↦
    Subtype.ext (inter_right_comm _ _ _)

@[simp] theorem undirDisjMapRight_app_val (X : UndirSliceObj τ) {Y Y' : UndirSliceObj τ}
    (T : Y ⟶ Y') (Z : (UndirSliceObj τ)ᵒᵖ) (C : (undirDisjPresheaf X Y).obj Z) :
    ((undirDisjMapRight X T).app Z C).1 = C.1 ∩ (curvesThrough τ X.carrier ∪ T.curves) := rfl

/-- Left-variable functor `X ↦ undirDisjPresheaf X Y` at a fixed slice `Y`. -/
@[expose] def undirDisjLeftFunctor (Y : UndirSliceObj τ) :
    UndirSliceObj τ ⥤ (UndirSliceObj τ)ᵒᵖ ⥤ Type u where
  obj X := undirDisjPresheaf X Y
  map S := undirDisjMapLeft S Y
  map_id X := NatTrans.ext <| funext fun _ ↦ ConcreteCategory.ext_apply fun C ↦
    Subtype.ext (inter_eq_left.mpr (C.2.trans inter_subset_right))
  map_comp f k := NatTrans.ext <| funext fun _ ↦ ConcreteCategory.ext_apply fun C ↦
    Subtype.ext <| by
      ext γ; change γ ∈ C.1 ∩ ((f.curves ∩ k.curves) ∪ curvesThrough τ Y.carrier) ↔
        γ ∈ (C.1 ∩ (f.curves ∪ curvesThrough τ Y.carrier)) ∩
          (k.curves ∪ curvesThrough τ Y.carrier)
      simp only [mem_inter_iff, mem_union]; tauto

theorem undirDisjLeftFunctor_obj (Y X : UndirSliceObj τ) :
    (undirDisjLeftFunctor Y).obj X = undirDisjPresheaf X Y := rfl

@[simp] theorem undirDisjLeftFunctor_map (Y : UndirSliceObj τ) {X X' : UndirSliceObj τ}
    (S : X ⟶ X') : (undirDisjLeftFunctor Y).map S = undirDisjMapLeft S Y := rfl

/-- Right-variable functor `Y ↦ undirDisjPresheaf X Y` at a fixed slice `X`. -/
@[expose] def undirDisjRightFunctor (X : UndirSliceObj τ) :
    UndirSliceObj τ ⥤ (UndirSliceObj τ)ᵒᵖ ⥤ Type u where
  obj Y := undirDisjPresheaf X Y
  map T := undirDisjMapRight X T
  map_id Y := NatTrans.ext <| funext fun _ ↦ ConcreteCategory.ext_apply fun C ↦
    Subtype.ext (inter_eq_left.mpr (C.2.trans inter_subset_right))
  map_comp f k := NatTrans.ext <| funext fun _ ↦ ConcreteCategory.ext_apply fun C ↦
    Subtype.ext <| by
      ext γ; change γ ∈ C.1 ∩ (curvesThrough τ X.carrier ∪ (f.curves ∩ k.curves)) ↔
        γ ∈ (C.1 ∩ (curvesThrough τ X.carrier ∪ f.curves)) ∩
          (curvesThrough τ X.carrier ∪ k.curves)
      simp only [mem_inter_iff, mem_union]; tauto

theorem undirDisjRightFunctor_obj (X Y : UndirSliceObj τ) :
    (undirDisjRightFunctor X).obj Y = undirDisjPresheaf X Y := rfl

@[simp] theorem undirDisjRightFunctor_map (X : UndirSliceObj τ) {Y Y' : UndirSliceObj τ}
    (T : Y ⟶ Y') : (undirDisjRightFunctor X).map T = undirDisjMapRight X T := rfl

/-- The disjunction functor `UndirSlice □ UndirSlice ⥤ UndirSliceᵒᵖ ⥤ Type u` out of the funny
tensor product, assembled via `FunnyTensor.lift` from separate functoriality in each argument. -/
@[expose] def undirDisjFunnyFunctor (τ : TimeOrientation g) :
    FunnyTensor (UndirSliceObj τ) (UndirSliceObj τ) ⥤ (UndirSliceObj τ)ᵒᵖ ⥤ Type u :=
  FunnyTensor.lift undirDisjLeftFunctor undirDisjRightFunctor (fun _ _ ↦ rfl)

@[simp] theorem undirDisjFunnyFunctor_obj (τ : TimeOrientation g)
    (x : FunnyTensor (UndirSliceObj τ) (UndirSliceObj τ)) :
    (undirDisjFunnyFunctor τ).obj x = undirDisjPresheaf x.fst x.snd := rfl

@[simp] theorem undirDisjFunnyFunctor_map_inl {X X' : UndirSliceObj τ}
    (S : X ⟶ X') (Y : UndirSliceObj τ) :
    (undirDisjFunnyFunctor τ).map (FunnyTensor.inl S Y) = undirDisjMapLeft S Y :=
  FunnyTensor.lift_map_inl undirDisjLeftFunctor undirDisjRightFunctor (fun _ _ ↦ rfl) S Y

@[simp] theorem undirDisjFunnyFunctor_map_inr (X : UndirSliceObj τ)
    {Y Y' : UndirSliceObj τ} (T : Y ⟶ Y') :
    (undirDisjFunnyFunctor τ).map (FunnyTensor.inr X T) = undirDisjMapRight X T := by
  have h := FunnyTensor.lift_map_inr undirDisjLeftFunctor undirDisjRightFunctor (fun _ _ ↦ rfl) X T
  change (undirDisjFunnyFunctor τ).map (FunnyTensor.inr X T) =
    𝟙 (undirDisjPresheaf X Y) ≫ undirDisjMapRight X T ≫ 𝟙 (undirDisjPresheaf X Y') at h
  simpa only [Category.id_comp, Category.comp_id] using h

/-- When `X` and `Y` are jointly spacelike slices, `undirDisjPresheaf X Y` is naturally isomorphic
to `yoneda.obj (UndirSliceObj.union X Y hjoint)`. -/
def undirDisjPresheafIsoYonedaUnion (X Y : UndirSliceObj τ)
    (hjoint : IsJointlySpacelike τ X.carrier Y.carrier) :
    undirDisjPresheaf X Y ≅ yoneda.obj (UndirSliceObj.union X Y hjoint) :=
  NatIso.ofComponents
    (fun Z ↦ {
      hom := ↾fun C ↦
        ⟨C.1, by rw [UndirSliceObj.union_carrier, curvesThrough_union]; exact C.2⟩
      inv := ↾fun S ↦
        ⟨S.curves, by
          have h := S.subset; rw [UndirSliceObj.union_carrier, curvesThrough_union] at h; exact h⟩
      hom_inv_id := ConcreteCategory.ext_apply fun _ ↦ rfl
      inv_hom_id := ConcreteCategory.ext_apply fun _ ↦ rfl })
    fun {_ _} _ ↦ ConcreteCategory.ext_apply fun _ ↦ UndirSliceObj.hom_ext (inter_comm _ _)

/-- When `X` and `Y` are jointly spacelike slices, `undirDisjPresheaf X Y` is representable. -/
theorem undirDisjPresheaf_isRepresentable_of_isJointlySpacelike (X Y : UndirSliceObj τ)
    (hjoint : IsJointlySpacelike τ X.carrier Y.carrier) :
    (undirDisjPresheaf X Y).IsRepresentable :=
  Functor.IsRepresentable.mk' (undirDisjPresheafIsoYonedaUnion X Y hjoint).symm

private theorem undirDisj_curves_eq_of_representableBy {A B Z : UndirSliceObj τ}
    (e : (undirDisjPresheaf A B).RepresentableBy Z) (W : UndirSliceObj τ) :
    curvesThrough τ W.carrier ∩ (curvesThrough τ A.carrier ∪ curvesThrough τ B.carrier) =
      curvesThrough τ W.carrier ∩ curvesThrough τ Z.carrier := by
  ext γ
  by_cases hγ : γ ∈ curvesThrough τ W.carrier
  · let S : W ⟶ W := ⟨{γ}, singleton_subset_iff.mpr ⟨hγ, hγ⟩⟩
    have hAB_iff :
        γ ∈ curvesThrough τ W.carrier ∩ (curvesThrough τ A.carrier ∪ curvesThrough τ B.carrier) ↔
          ∃ C₁ C₂ : (undirDisjPresheaf A B).obj (op W),
            (undirDisjPresheaf A B).map S.op C₁ ≠ (undirDisjPresheaf A B).map S.op C₂ := by
      constructor
      · intro hγAB
        refine ⟨⟨∅, empty_subset _⟩, ⟨{γ}, singleton_subset_iff.mpr hγAB⟩, fun heq ↦ ?_⟩
        have hmem : γ ∈ ((undirDisjPresheaf A B).map S.op ⟨∅, empty_subset _⟩).1 ↔
            γ ∈ ((undirDisjPresheaf A B).map S.op ⟨{γ}, singleton_subset_iff.mpr hγAB⟩).1 :=
          iff_of_eq (congrArg (fun C ↦ γ ∈ C.1) heq)
        exact (hmem.mpr ⟨mem_singleton γ, mem_singleton γ⟩).1
      · rintro ⟨C₁, C₂, hne⟩
        by_contra hnot
        apply hne; apply Subtype.ext; ext δ
        change δ ∈ C₁.1 ∩ {γ} ↔ δ ∈ C₂.1 ∩ {γ}
        simp only [mem_inter_iff, mem_singleton_iff]
        exact ⟨fun ⟨h1, hδ⟩ ↦ (hnot (hδ ▸ C₁.2 h1)).elim,
          fun ⟨h2, hδ⟩ ↦ (hnot (hδ ▸ C₂.2 h2)).elim⟩
    have hZ_iff : γ ∈ curvesThrough τ W.carrier ∩ curvesThrough τ Z.carrier ↔
        ∃ T₁ T₂ : W ⟶ Z, S ≫ T₁ ≠ S ≫ T₂ := by
      constructor
      · intro hγZ
        refine ⟨UndirSliceHom.empty W Z, ⟨{γ}, singleton_subset_iff.mpr hγZ⟩, fun heq ↦ ?_⟩
        have hmem := congrArg (fun T ↦ γ ∈ T.curves) heq
        simp only [UndirSliceHom.comp_curves, UndirSliceHom.empty_curves, inter_empty,
          mem_empty_iff_false, S, inter_self, mem_singleton_iff, eq_iff_iff, false_iff,
          not_true_eq_false] at hmem
      · rintro ⟨T₁, T₂, hne⟩
        by_contra hnot
        apply hne; apply UndirSliceObj.hom_ext; ext δ
        simp only [UndirSliceHom.comp_curves, S, mem_inter_iff, mem_singleton_iff]
        exact ⟨fun ⟨hδ, h1⟩ ↦ (hnot (hδ ▸ T₁.subset h1)).elim,
          fun ⟨hδ, h2⟩ ↦ (hnot (hδ ▸ T₂.subset h2)).elim⟩
    rw [hAB_iff, hZ_iff]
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
  · exact ⟨fun h ↦ (hγ h.1).elim, fun h ↦ (hγ h.1).elim⟩

/-- If `undirDisjPresheaf A B` is represented by a slice `Z` on a complete boundaryless spacetime,
then `Z.carrier = A.carrier ∪ B.carrier`. -/
theorem carrier_eq_union_of_undirDisjPresheaf_representableBy
    [CompleteSpace E] [BoundarylessManifold I X]
    {A B Z : UndirSliceObj τ} (e : (undirDisjPresheaf A B).RepresentableBy Z) :
    Z.carrier = A.carrier ∪ B.carrier := by
  have hZ := undirDisj_curves_eq_of_representableBy e
  apply subset_antisymm
  · intro z hz
    by_contra hzAB
    obtain ⟨γ, hγz, hγnAB⟩ := exists_causalCurve_mem_not_mem τ
      (A.isSlice.isClosed.union B.isSlice.isClosed) hzAB
    have hγZ : γ ∈ curvesThrough τ Z.carrier := curvesThrough_mono (singleton_subset_iff.mpr hz) hγz
    have hγmem : γ ∈ curvesThrough τ Z.carrier ∩
        (curvesThrough τ A.carrier ∪ curvesThrough τ B.carrier) :=
      (hZ Z).symm ▸ ⟨hγZ, hγZ⟩
    rw [← curvesThrough_union] at hγmem
    exact hγnAB hγmem.2
  · rintro p (hpA | hpB)
    · by_contra hpZ
      obtain ⟨γ, hγp, hγnZ⟩ := exists_causalCurve_mem_not_mem τ Z.isSlice.isClosed hpZ
      have hγA : γ ∈ curvesThrough τ A.carrier :=
        curvesThrough_mono (singleton_subset_iff.mpr hpA) hγp
      have hγAZ : γ ∈ curvesThrough τ A.carrier ∩ curvesThrough τ Z.carrier :=
        (hZ A) ▸ ⟨hγA, Or.inl hγA⟩
      exact hγnZ hγAZ.2
    · by_contra hpZ
      obtain ⟨γ, hγp, hγnZ⟩ := exists_causalCurve_mem_not_mem τ Z.isSlice.isClosed hpZ
      have hγB : γ ∈ curvesThrough τ B.carrier :=
        curvesThrough_mono (singleton_subset_iff.mpr hpB) hγp
      have hγBZ : γ ∈ curvesThrough τ B.carrier ∩ curvesThrough τ Z.carrier :=
        (hZ B) ▸ ⟨hγB, Or.inr hγB⟩
      exact hγnZ hγBZ.2

/-- When `A` and `B` are not jointly spacelike slices on a complete boundaryless spacetime,
`undirDisjPresheaf A B` is not representable. -/
theorem not_undirDisjPresheaf_isRepresentable_of_not_isJointlySpacelike
    [CompleteSpace E] [BoundarylessManifold I X]
    (A B : UndirSliceObj τ) (hnot : ¬ IsJointlySpacelike τ A.carrier B.carrier) :
    ¬ (undirDisjPresheaf A B).IsRepresentable := by
  intro hrep
  obtain ⟨Z, ⟨e⟩⟩ := hrep.has_representation
  have hZeq := carrier_eq_union_of_undirDisjPresheaf_representableBy e
  exact hnot ((isJointlySpacelike_def τ A.carrier B.carrier).mpr (hZeq ▸ Z.isSlice.isSpacelike))

/-- On a complete boundaryless spacetime, the undirected disjunction presheaf `(A ∨ B)(-)` is
representable if and only if `A` and `B` are jointly spacelike slices. -/
theorem undirDisjPresheaf_isRepresentable_iff_isJointlySpacelike
    [CompleteSpace E] [BoundarylessManifold I X] (A B : UndirSliceObj τ) :
    (undirDisjPresheaf A B).IsRepresentable ↔ IsJointlySpacelike τ A.carrier B.carrier :=
  ⟨fun hrep ↦ by_contra fun hnot ↦
      not_undirDisjPresheaf_isRepresentable_of_not_isJointlySpacelike A B hnot hrep,
    undirDisjPresheaf_isRepresentable_of_isJointlySpacelike A B⟩

/-! ### 3. Multiplicative Kernel Theorem on `UndirSliceObj τ` -/

/-- For a fixed slice `A : UndirSliceObj τ`, the endoprofunctor `X ↦ A ∨ X` on `UndirSliceObj τ`.
-/
@[expose] def undirDisjEndoProf (A : UndirSliceObj τ) :
    Profunctor.{u} (UndirSliceObj τ) (UndirSliceObj τ) :=
  undirDisjRightFunctor A

theorem undirDisjEndoProf_obj (A X : UndirSliceObj τ) :
    (undirDisjEndoProf A).obj X = undirDisjPresheaf A X := rfl

@[simp] theorem undirDisjEndoProf_map_app_val (A : UndirSliceObj τ) {X X' : UndirSliceObj τ}
    (T : X ⟶ X') (W : (UndirSliceObj τ)ᵒᵖ) (C : (undirDisjPresheaf A X).obj W) :
    (((undirDisjEndoProf A).map T).app W C).1 =
      C.1 ∩ (curvesThrough τ A.carrier ∪ T.curves) := rfl

/-- Unit compatibility isomorphism `∫^ X, I(X) × (A ∨ X)(W) ≅ I(W)` for the multiplicative
kernel `undirDisjEndoProf A`. -/
def undirDisjKernelUnitIso (A : UndirSliceObj τ) :
    presheafCompProf.{u, u, u, u, u} (undirSliceUnitPresheaf τ) (undirDisjEndoProf A) ≅
      undirSliceUnitPresheaf τ :=
  NatIso.ofComponents
    (fun ⟨W⟩ ↦ {
      hom := ↾presheafCompProf.desc
        (fun _ T S ↦ ⟨S.1 ∩ (T.1 ∪ curvesThrough τ A.carrier), fun _ ⟨hS, _⟩ ↦ (S.2 hS).1⟩)
        (fun f T S ↦ Subtype.ext <| by
          ext γ; change γ ∈ S.1 ∩ ((T.1 ∩ f.curves) ∪ curvesThrough τ A.carrier) ↔
            γ ∈ (S.1 ∩ (curvesThrough τ A.carrier ∪ f.curves)) ∩
              (T.1 ∪ curvesThrough τ A.carrier)
          simp only [mem_inter_iff, mem_union]; tauto)
      inv := ↾fun S ↦ presheafCompProf.mk W W S ⟨S.1, fun _ hS ↦ ⟨S.2 hS, Or.inr (S.2 hS)⟩⟩
      hom_inv_id := ConcreteCategory.ext_apply fun z ↦ by
        refine presheafCompProf.inductionOn z fun X T S ↦ ?_
        let M : Set (CausalCurve τ) := S.1 ∩ (T.1 ∪ curvesThrough τ A.carrier)
        have hM_W : M ⊆ curvesThrough τ W.carrier := fun _ ⟨hS, _⟩ ↦ (S.2 hS).1
        let iM : (undirSliceUnitPresheaf τ).obj (op W) := ⟨M, hM_W⟩
        let qM_X : ((undirDisjEndoProf A).obj X).obj (op W) := ⟨M, fun _ ⟨hS, _⟩ ↦ S.2 hS⟩
        let qM_W : ((undirDisjEndoProf A).obj W).obj (op W) :=
          ⟨M, fun _ hM ↦ ⟨hM_W hM, Or.inr (hM_W hM)⟩⟩
        let iST : (undirSliceUnitPresheaf τ).obj (op W) :=
          ⟨S.1 ∩ T.1, fun _ ⟨hS, _⟩ ↦ (S.2 hS).1⟩
        let fT : X ⟶ X := ⟨T.1, subset_inter T.2 T.2⟩
        have hstep1 := presheafCompProf.mk_eq_of_map (F := undirSliceUnitPresheaf τ)
          (Q := undirDisjEndoProf A) (Y := W) fT T S
        have hT_eq : (undirSliceUnitPresheaf τ).map fT.op T = T := Subtype.ext (inter_self T.1)
        have hS_eq : ((undirDisjEndoProf A).map fT).app (op W) S = qM_X := Subtype.ext <| by
          ext γ; change γ ∈ S.1 ∩ (curvesThrough τ A.carrier ∪ T.1) ↔ γ ∈ M
          simp only [M, mem_inter_iff, mem_union]; tauto
        rw [hT_eq, hS_eq] at hstep1
        let fST : W ⟶ X := ⟨S.1 ∩ T.1, fun _ ⟨hS, hT⟩ ↦ ⟨(S.2 hS).1, T.2 hT⟩⟩
        have hstep2 := presheafCompProf.mk_eq_of_map (F := undirSliceUnitPresheaf τ)
          (Q := undirDisjEndoProf A) (Y := W) fST T qM_W
        have h2L : (undirSliceUnitPresheaf τ).map fST.op T = iST := Subtype.ext <| by
          ext γ; change γ ∈ T.1 ∩ (S.1 ∩ T.1) ↔ γ ∈ S.1 ∩ T.1
          simp only [mem_inter_iff]; tauto
        have h2R : ((undirDisjEndoProf A).map fST).app (op W) qM_W = qM_X := Subtype.ext <| by
          ext γ; change γ ∈ M ∩ (curvesThrough τ A.carrier ∪ (S.1 ∩ T.1)) ↔ γ ∈ M
          simp only [M, mem_inter_iff, mem_union]; tauto
        rw [h2L, h2R] at hstep2
        let fST_W : W ⟶ W := ⟨S.1 ∩ T.1, fun _ ⟨hS, _⟩ ↦ ⟨(S.2 hS).1, (S.2 hS).1⟩⟩
        have hstep3 := presheafCompProf.mk_eq_of_map (F := undirSliceUnitPresheaf τ)
          (Q := undirDisjEndoProf A) (Y := W) fST_W iM qM_W
        have h3L : (undirSliceUnitPresheaf τ).map fST_W.op iM = iST := Subtype.ext <| by
          ext γ; change γ ∈ M ∩ (S.1 ∩ T.1) ↔ γ ∈ S.1 ∩ T.1
          simp only [M, mem_inter_iff, mem_union]; tauto
        have h3R : ((undirDisjEndoProf A).map fST_W).app (op W) qM_W = qM_W := Subtype.ext <| by
          ext γ; change γ ∈ M ∩ (curvesThrough τ A.carrier ∪ (S.1 ∩ T.1)) ↔ γ ∈ M
          simp only [M, mem_inter_iff, mem_union]; tauto
        rw [h3L, h3R] at hstep3
        exact hstep3.symm.trans (hstep2.trans hstep1.symm)
      inv_hom_id := ConcreteCategory.ext_apply fun S ↦ Subtype.ext <| by
        ext γ; change γ ∈ S.1 ∩ (S.1 ∪ curvesThrough τ A.carrier) ↔ γ ∈ S.1
        simp only [mem_inter_iff, mem_union]; tauto })
    fun {W₁ W₂} k ↦ by
      rcases W₁ with ⟨W₁⟩; rcases W₂ with ⟨W₂⟩
      apply ConcreteCategory.ext_apply; intro z
      refine presheafCompProf.inductionOn z fun X T S ↦ ?_
      apply Subtype.ext
      exact inter_right_comm S.1 k.unop.curves (T.1 ∪ curvesThrough τ A.carrier)

/-- Intermediate carrier `Λ(W, A, X, Y) = 𝒫(C[W] ∩ (C[A] ∪ (C[X] ∩ C[Y])))` factoring both sides
of the multiplicative kernel tensor isomorphism. -/
private abbrev UndirKernelElem (W A X Y : UndirSliceObj τ) : Type u :=
  { C : Set (CausalCurve τ) //
    C ⊆ curvesThrough τ W.carrier ∩
      (curvesThrough τ A.carrier ∪ (curvesThrough τ X.carrier ∩ curvesThrough τ Y.carrier)) }

private def undirKernelLeftIsoElem (A X Y W : UndirSliceObj τ) :
    ((kernelTensorLeftProf.{u, u, u, u, u} (undirConjProfunctor τ)
      (undirDisjEndoProf A)).obj (X, Y)).obj (op W) ≅ UndirKernelElem W A X Y where
  hom := ↾kernelTensorLeftProf.desc.{u}
    (fun _ T S ↦
      ⟨S.1 ∩ (T.1 ∪ curvesThrough τ A.carrier), fun _ ⟨hS, hTA⟩ ↦
        ⟨(S.2 hS).1, hTA.elim (fun hT ↦ Or.inr ⟨(T.2 hT).1.2, (T.2 hT).2⟩) Or.inl⟩⟩)
    (fun f T S ↦ Subtype.ext <| by
      ext γ; change γ ∈ S.1 ∩ ((T.1 ∩ f.curves) ∪ curvesThrough τ A.carrier) ↔
        γ ∈ (S.1 ∩ (curvesThrough τ A.carrier ∪ f.curves)) ∩
          (T.1 ∪ curvesThrough τ A.carrier)
      simp only [mem_inter_iff, mem_union]; tauto)
  inv := ↾fun M ↦
    kernelTensorLeftProf.mk.{u} (undirConjProfunctor τ) (undirDisjEndoProf A) X Y W W
      ⟨M.1 ∩ curvesThrough τ X.carrier ∩ curvesThrough τ Y.carrier,
        fun _ ⟨⟨hM, hX⟩, hY⟩ ↦ ⟨⟨(M.2 hM).1, hX⟩, hY⟩⟩
      ⟨M.1, fun _ hM ↦ ⟨(M.2 hM).1, Or.inr (M.2 hM).1⟩⟩
  hom_inv_id := ConcreteCategory.ext_apply fun z ↦ by
    refine kernelTensorLeftProf.inductionOn.{u} z fun Z T S ↦ ?_
    let M : Set (CausalCurve τ) := S.1 ∩ (T.1 ∪ curvesThrough τ A.carrier)
    have hM_W : M ⊆ curvesThrough τ W.carrier := fun _ ⟨hS, _⟩ ↦ (S.2 hS).1
    let tM : ((undirConjProfunctor τ).obj (X, Y)).obj (op W) :=
      ⟨M ∩ curvesThrough τ X.carrier ∩ curvesThrough τ Y.carrier,
        fun _ ⟨⟨hM, hX⟩, hY⟩ ↦ ⟨⟨hM_W hM, hX⟩, hY⟩⟩
    let tST : ((undirConjProfunctor τ).obj (X, Y)).obj (op W) :=
      ⟨S.1 ∩ T.1, fun _ ⟨hS, hT⟩ ↦ ⟨⟨(S.2 hS).1, (T.2 hT).1.2⟩, (T.2 hT).2⟩⟩
    let qM_Z : ((undirDisjEndoProf A).obj Z).obj (op W) := ⟨M, fun _ ⟨hS, _⟩ ↦ S.2 hS⟩
    let qM_W : ((undirDisjEndoProf A).obj W).obj (op W) :=
      ⟨M, fun _ hM ↦ ⟨hM_W hM, Or.inr (hM_W hM)⟩⟩
    let fT : Z ⟶ Z := ⟨T.1, fun _ hT ↦ ⟨(T.2 hT).1.1, (T.2 hT).1.1⟩⟩
    have hstep1 := kernelTensorLeftProf.mk_eq_of_map.{u} (P := undirConjProfunctor τ)
      (K := undirDisjEndoProf A) (X := X) (Y := Y) (W := W) fT T S
    have h1L : ((undirConjProfunctor τ).obj (X, Y)).map fT.op T = T :=
      Subtype.ext (inter_self T.1)
    have h1R : ((undirDisjEndoProf A).map fT).app (op W) S = qM_Z := Subtype.ext <| by
      ext γ; change γ ∈ S.1 ∩ (curvesThrough τ A.carrier ∪ T.1) ↔ γ ∈ M
      simp only [M, mem_inter_iff, mem_union]; tauto
    rw [h1L, h1R] at hstep1
    let fST : W ⟶ Z := ⟨S.1 ∩ T.1, fun _ ⟨hS, hT⟩ ↦ ⟨(S.2 hS).1, (T.2 hT).1.1⟩⟩
    have hstep2 := kernelTensorLeftProf.mk_eq_of_map.{u} (P := undirConjProfunctor τ)
      (K := undirDisjEndoProf A) (X := X) (Y := Y) (W := W) fST T qM_W
    have h2L : ((undirConjProfunctor τ).obj (X, Y)).map fST.op T = tST := Subtype.ext <| by
      ext γ; change γ ∈ T.1 ∩ (S.1 ∩ T.1) ↔ γ ∈ S.1 ∩ T.1
      simp only [mem_inter_iff]; tauto
    have h2R : ((undirDisjEndoProf A).map fST).app (op W) qM_W = qM_Z := Subtype.ext <| by
      ext γ; change γ ∈ M ∩ (curvesThrough τ A.carrier ∪ (S.1 ∩ T.1)) ↔ γ ∈ M
      simp only [M, mem_inter_iff, mem_union]; tauto
    rw [h2L, h2R] at hstep2
    let fST_W : W ⟶ W := ⟨S.1 ∩ T.1, fun _ ⟨hS, _⟩ ↦ ⟨(S.2 hS).1, (S.2 hS).1⟩⟩
    have hstep3 := kernelTensorLeftProf.mk_eq_of_map.{u} (P := undirConjProfunctor τ)
      (K := undirDisjEndoProf A) (X := X) (Y := Y) (W := W) fST_W tM qM_W
    have h3L : ((undirConjProfunctor τ).obj (X, Y)).map fST_W.op tM = tST := Subtype.ext <| by
      ext γ; change γ ∈ (M ∩ curvesThrough τ X.carrier ∩ curvesThrough τ Y.carrier) ∩
          (S.1 ∩ T.1) ↔ γ ∈ S.1 ∩ T.1
      simp only [M, mem_inter_iff, mem_union]
      exact ⟨fun h ↦ h.2, fun ⟨hS, hT⟩ ↦
        ⟨⟨⟨⟨hS, Or.inl hT⟩, (T.2 hT).1.2⟩, (T.2 hT).2⟩, hS, hT⟩⟩
    have h3R : ((undirDisjEndoProf A).map fST_W).app (op W) qM_W = qM_W := Subtype.ext <| by
      ext γ; change γ ∈ M ∩ (curvesThrough τ A.carrier ∪ (S.1 ∩ T.1)) ↔ γ ∈ M
      simp only [M, mem_inter_iff, mem_union]; tauto
    rw [h3L, h3R] at hstep3
    exact hstep3.symm.trans (hstep2.trans hstep1.symm)
  inv_hom_id := ConcreteCategory.ext_apply fun M ↦ Subtype.ext <| by
    ext γ; change γ ∈ M.1 ∩ ((M.1 ∩ curvesThrough τ X.carrier ∩ curvesThrough τ Y.carrier) ∪
        curvesThrough τ A.carrier) ↔ γ ∈ M.1
    simp only [mem_inter_iff, mem_union]
    exact ⟨fun h ↦ h.1, fun hM ↦
      ⟨hM, (M.2 hM).2.elim Or.inr (fun ⟨hX, hY⟩ ↦ Or.inl ⟨⟨hM, hX⟩, hY⟩)⟩⟩

private def undirKernelRightIsoElem (A X Y W : UndirSliceObj τ) :
    ((kernelTensorRightProf.{u, u, u, u, u} (undirDisjEndoProf A)
      (undirConjProfunctor τ)).obj (X, Y)).obj (op W) ≅ UndirKernelElem W A X Y where
  hom := ↾kernelTensorRightProf.desc.{u}
    (fun _ _ S T V ↦
      ⟨S.1 ∩ T.1 ∩ V.1, fun _ ⟨⟨hS, hT⟩, hV⟩ ↦
        ⟨(V.2 hV).1.1, by
          rcases (S.2 hS).2 with hA | hX
          · exact Or.inl hA
          · exact (T.2 hT).2.imp id (fun hY ↦ ⟨hX, hY⟩)⟩⟩)
    (fun f g S T V ↦ Subtype.ext <| by
      ext γ; change γ ∈ (S.1 ∩ f.curves) ∩ (T.1 ∩ g.curves) ∩ V.1 ↔
        γ ∈ S.1 ∩ T.1 ∩ (V.1 ∩ f.curves ∩ g.curves)
      simp only [mem_inter_iff]; tauto)
  inv := ↾fun M ↦
    kernelTensorRightProf.mk.{u} (undirDisjEndoProf A) (undirConjProfunctor τ) X Y W W W
      ⟨M.1, fun _ hM ↦ ⟨(M.2 hM).1, (M.2 hM).2.imp id And.left⟩⟩
      ⟨M.1, fun _ hM ↦ ⟨(M.2 hM).1, (M.2 hM).2.imp id And.right⟩⟩
      ⟨M.1, fun _ hM ↦ ⟨⟨(M.2 hM).1, (M.2 hM).1⟩, (M.2 hM).1⟩⟩
  hom_inv_id := ConcreteCategory.ext_apply fun z ↦ by
    refine kernelTensorRightProf.inductionOn.{u} z fun Z Z' S T V ↦ ?_
    let N : Set (CausalCurve τ) := S.1 ∩ T.1 ∩ V.1
    have hN_W : N ⊆ curvesThrough τ W.carrier := fun _ h ↦ (V.2 h.2).1.1
    let vN_ZZ' : ((undirConjProfunctor τ).obj (Z, Z')).obj (op W) := ⟨N, fun _ h ↦ V.2 h.2⟩
    let vN_W : ((undirConjProfunctor τ).obj (W, W)).obj (op W) :=
      ⟨N, fun _ h ↦ ⟨⟨hN_W h, hN_W h⟩, hN_W h⟩⟩
    let sN : ((undirDisjEndoProf A).obj X).obj (op W) :=
      ⟨N, fun _ h ↦ ⟨hN_W h, (S.2 h.1.1).2⟩⟩
    let tN : ((undirDisjEndoProf A).obj Y).obj (op W) :=
      ⟨N, fun _ h ↦ ⟨hN_W h, (T.2 h.1.2).2⟩⟩
    let fS : Z ⟶ Z := ⟨S.1, fun _ h ↦ ⟨(S.2 h).1, (S.2 h).1⟩⟩
    let fT : Z' ⟶ Z' := ⟨T.1, fun _ h ↦ ⟨(T.2 h).1, (T.2 h).1⟩⟩
    have hstep1 := kernelTensorRightProf.mk_eq_of_map.{u} (K := undirDisjEndoProf A)
      (Q := undirConjProfunctor τ) (X := X) (Y := Y) (W := W) fS fT S T V
    have h1S : ((undirDisjEndoProf A).obj X).map fS.op S = S := Subtype.ext (inter_self S.1)
    have h1T : ((undirDisjEndoProf A).obj Y).map fT.op T = T := Subtype.ext (inter_self T.1)
    have h1V : ((undirConjProfunctor τ).map ((fS, fT) : (Z, Z') ⟶ (Z, Z'))).app (op W) V =
        vN_ZZ' := Subtype.ext <| by
      ext γ; change γ ∈ V.1 ∩ S.1 ∩ T.1 ↔ γ ∈ N; simp only [N, mem_inter_iff]; tauto
    rw [h1S, h1T, h1V] at hstep1
    let fNZ : W ⟶ Z := ⟨N, fun _ h ↦ ⟨hN_W h, (S.2 h.1.1).1⟩⟩
    let fNZ' : W ⟶ Z' := ⟨N, fun _ h ↦ ⟨hN_W h, (T.2 h.1.2).1⟩⟩
    have hstep2 := kernelTensorRightProf.mk_eq_of_map.{u} (K := undirDisjEndoProf A)
      (Q := undirConjProfunctor τ) (X := X) (Y := Y) (W := W) fNZ fNZ' S T vN_W
    have h2S : ((undirDisjEndoProf A).obj X).map fNZ.op S = sN := Subtype.ext <| by
      ext γ; change γ ∈ S.1 ∩ N ↔ γ ∈ N; simp only [N, mem_inter_iff]; tauto
    have h2T : ((undirDisjEndoProf A).obj Y).map fNZ'.op T = tN := Subtype.ext <| by
      ext γ; change γ ∈ T.1 ∩ N ↔ γ ∈ N; simp only [N, mem_inter_iff]; tauto
    have h2V : ((undirConjProfunctor τ).map ((fNZ, fNZ') : (W, W) ⟶ (Z, Z'))).app (op W) vN_W =
        vN_ZZ' := Subtype.ext <| by
      ext γ; change γ ∈ N ∩ N ∩ N ↔ γ ∈ N; simp only [mem_inter_iff]; tauto
    rw [h2S, h2T, h2V] at hstep2
    exact hstep2.trans hstep1.symm
  inv_hom_id := ConcreteCategory.ext_apply fun M ↦ Subtype.ext <| by
    ext γ; change γ ∈ M.1 ∩ M.1 ∩ M.1 ↔ γ ∈ M.1; simp only [mem_inter_iff, and_self]

/-- Tensor compatibility isomorphism `K ∘ P ≅ P ∘ (K × K)` for `K = undirDisjEndoProf A` and
`P = undirConjProfunctor τ`. -/
def undirDisjKernelTensorIso (A : UndirSliceObj τ) :
    kernelTensorLeftProf.{u, u, u, u, u} (undirConjProfunctor τ) (undirDisjEndoProf A) ≅
      kernelTensorRightProf.{u, u, u, u, u} (undirDisjEndoProf A) (undirConjProfunctor τ) :=
  NatIso.ofComponents
    (fun ⟨X, Y⟩ ↦ NatIso.ofComponents
      (fun ⟨W⟩ ↦ undirKernelLeftIsoElem A X Y W ≪≫ (undirKernelRightIsoElem A X Y W).symm)
      fun {W₁ W₂} k ↦ by
        rcases W₁ with ⟨W₁⟩; rcases W₂ with ⟨W₂⟩
        apply ConcreteCategory.ext_apply; intro z
        refine kernelTensorLeftProf.inductionOn.{u} z fun Z T S ↦ ?_
        have h : (undirKernelLeftIsoElem A X Y W₂).hom
            (((kernelTensorLeftProf.{u} (undirConjProfunctor τ) (undirDisjEndoProf A)).obj
              (X, Y)).map k (kernelTensorLeftProf.mk.{u} (undirConjProfunctor τ)
                (undirDisjEndoProf A) X Y W₁ Z T S)) =
          (undirKernelRightIsoElem A X Y W₂).hom
            (((kernelTensorRightProf.{u} (undirDisjEndoProf A) (undirConjProfunctor τ)).obj
              (X, Y)).map k ((undirKernelRightIsoElem A X Y W₁).inv
                ((undirKernelLeftIsoElem A X Y W₁).hom
                  (kernelTensorLeftProf.mk.{u} (undirConjProfunctor τ) (undirDisjEndoProf A)
                    X Y W₁ Z T S)))) := Subtype.ext <| by
          ext γ; change γ ∈ (S.1 ∩ k.unop.curves) ∩ (T.1 ∪ curvesThrough τ A.carrier) ↔
            γ ∈ (S.1 ∩ (T.1 ∪ curvesThrough τ A.carrier)) ∩
              (S.1 ∩ (T.1 ∪ curvesThrough τ A.carrier)) ∩
              ((S.1 ∩ (T.1 ∪ curvesThrough τ A.carrier)) ∩ k.unop.curves)
          simp only [mem_inter_iff, mem_union]; tauto
        have h' := congrArg (undirKernelRightIsoElem A X Y W₂).inv h
        simpa only [Iso.trans_hom, Iso.symm_hom, ConcreteCategory.comp_apply,
          Iso.hom_inv_id_apply] using h')
    fun {XY XY'} fg ↦ by
      rcases XY with ⟨X, Y⟩; rcases XY' with ⟨X', Y'⟩; rcases fg with ⟨f, g⟩
      apply NatTrans.ext; funext ⟨W⟩; apply ConcreteCategory.ext_apply; intro z
      refine kernelTensorLeftProf.inductionOn.{u} z fun Z T S ↦ ?_
      have h : (undirKernelLeftIsoElem A X' Y' W).hom
          (((kernelTensorLeftProf.{u} (undirConjProfunctor τ) (undirDisjEndoProf A)).map
            ((f, g) : (X, Y) ⟶ (X', Y'))).app (op W)
            (kernelTensorLeftProf.mk.{u} (undirConjProfunctor τ) (undirDisjEndoProf A)
              X Y W Z T S)) =
        (undirKernelRightIsoElem A X' Y' W).hom
          (((kernelTensorRightProf.{u} (undirDisjEndoProf A) (undirConjProfunctor τ)).map
            ((f, g) : (X, Y) ⟶ (X', Y'))).app (op W)
            ((undirKernelRightIsoElem A X Y W).inv
              ((undirKernelLeftIsoElem A X Y W).hom
                (kernelTensorLeftProf.mk.{u} (undirConjProfunctor τ) (undirDisjEndoProf A)
                  X Y W Z T S)))) := Subtype.ext <| by
        ext γ; change γ ∈ S.1 ∩ ((T.1 ∩ f.curves ∩ g.curves) ∪ curvesThrough τ A.carrier) ↔
          γ ∈ ((S.1 ∩ (T.1 ∪ curvesThrough τ A.carrier)) ∩
              (curvesThrough τ A.carrier ∪ f.curves)) ∩
            ((S.1 ∩ (T.1 ∪ curvesThrough τ A.carrier)) ∩
              (curvesThrough τ A.carrier ∪ g.curves)) ∩
            (S.1 ∩ (T.1 ∪ curvesThrough τ A.carrier))
        simp only [mem_inter_iff, mem_union]; tauto
      have h' := congrArg (undirKernelRightIsoElem A X' Y' W).inv h
      simpa only [NatIso.ofComponents_hom_app, NatTrans.comp_app, Iso.trans_hom, Iso.symm_hom,
        ConcreteCategory.comp_apply, Iso.hom_inv_id_apply] using h'

/-- Multiplicative kernel theorem (`thm:kernel`) on `UndirSliceObj τ`: for every slice
`A : UndirSliceObj τ`, the endoprofunctor `X ↦ A ∨ X` is a multiplicative kernel with respect to
the symmetric promonoidal conjunction structure on `UndirSliceObj τ`. -/
def undirDisjMultiplicativeKernel (A : UndirSliceObj τ) :
    MultiplicativeKernel.{u, u, u, u, u, u, u} (undirDisjEndoProf A) :=
  MultiplicativeKernel.ofSameUniv (undirDisjEndoProf A)
    (undirDisjKernelTensorIso A) (undirDisjKernelUnitIso A)

end UndirPromonoidal

section UndirDisjInterchangeCounterexample

/-- In 2D Minkowski space, the left and right natural actions on the undirected disjunction presheaf
fail the interchange law: `(X ∨ T) ≫ (S ∨ Y') ≠ (S ∨ Y) ≫ (X' ∨ T)` for
`X = Y' = {(0, 0)}`, `X' = Y = ∅`, and `S = T = ∅`. -/
theorem exists_undirDisj_interchange_failure_minkowski :
    ∃ (X X' Y Y' : UndirSliceObj minkowskiTimeOrientation2) (S : X ⟶ X') (T : Y ⟶ Y'),
      undirDisjMapRight X T ≫ undirDisjMapLeft S Y' ≠
        undirDisjMapLeft S Y ≫ undirDisjMapRight X' T := by
  let X : UndirSliceObj minkowskiTimeOrientation2 :=
    ⟨{((0 : ℝ), (0 : ℝ))}, isSlice_minkowski_singleton (0, 0)⟩
  let X' : UndirSliceObj minkowskiTimeOrientation2 :=
    UndirSliceObj.empty minkowskiTimeOrientation2
  let Y : UndirSliceObj minkowskiTimeOrientation2 :=
    UndirSliceObj.empty minkowskiTimeOrientation2
  let Y' : UndirSliceObj minkowskiTimeOrientation2 :=
    ⟨{((0 : ℝ), (0 : ℝ))}, isSlice_minkowski_singleton (0, 0)⟩
  let S : X ⟶ X' := UndirSliceHom.empty X X'
  let T : Y ⟶ Y' := UndirSliceHom.empty Y Y'
  refine ⟨X, X', Y, Y', S, T, fun heq ↦ ?_⟩
  let C : (undirDisjPresheaf X Y).obj (op X) :=
    ⟨{minkowskiCurve0Half}, singleton_subset_iff.mpr
      ⟨minkowskiCurve0Half_mem_origin, Or.inl minkowskiCurve0Half_mem_origin⟩⟩
  have hmem := congrArg (fun η ↦ minkowskiCurve0Half ∈ (η.app (op X) C).1) heq
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, undirDisjMapLeft_app_val,
    undirDisjMapRight_app_val, S, T, UndirSliceHom.empty_curves, X, X', Y, Y',
    UndirSliceObj.empty_carrier, curvesThrough_empty, union_empty, empty_union, inter_empty,
    mem_inter_iff, mem_empty_iff_false, eq_iff_iff, iff_false] at hmem
  exact hmem ⟨⟨rfl, minkowskiCurve0Half_mem_origin⟩, minkowskiCurve0Half_mem_origin⟩

end UndirDisjInterchangeCounterexample

end Papers.arxiv_2206_09678
