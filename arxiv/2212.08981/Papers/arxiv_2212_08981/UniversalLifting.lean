module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sridhar Mahadevan, "A Layered Architecture
   for Universal Causality", arXiv:2212.08981 (v1), https://arxiv.org/abs/2212.08981. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_08981.Defs
public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Category.Quiv
public import Mathlib.CategoryTheory.Functor.KanExtension.DenseAtYoneda
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.CategoryTheory.Localization.Construction
public import Mathlib.CategoryTheory.Yoneda

/-!
# Universal Arrows, Lifting Properties, Yoneda Lemma, and Causal Reproducing Property

This module formalizes the universal-arrow constructions, hom-functors, category-of-fractions
existence and source-erratum counterexample, set-theoretic right lifting characterizations,
universal-arrow representation theorem, covariant Yoneda lemma, diagram limit/colimit universal
factorizations, canonical density of representable presheaves, and Causal Reproducing Property from
Sridhar Mahadevan, *A Layered Architecture for Universal Causality* (`arXiv:2212.08981v1`), all
proved from standard Lean axioms on canonical `Mathlib` category-theoretic carriers.

## Main declarations

* `Papers.arxiv_2212_08981.isUniversalArrow_adjunction_unit`, `isUniversalArrow_freeCategory`,
  `existsUnique_paths_functor_of_prefunctor`: Every adjunction unit is a universal arrow; in
  particular `(Cat.free.obj G, Quiv.adj.unit.app G)` is universal from `G` to `Quiv.forget`.
* `Papers.arxiv_2212_08981.covariantHomFunctor`, `contravariantHomFunctor`,
  `contravariantFunctor_map_comp`: Pushforward and pullback hom-functors and functoriality laws.
* `Papers.arxiv_2212_08981.freeModuleBasisMap`, `isUniversalArrow_freeModule`,
  `isUniversalArrow_freeVectorSpace`: Free module / vector space universal arrow.
* `Papers.arxiv_2212_08981.isCategoryOfFractions_localization`,
  `not_exists_isLiteralAllIsoFractions_fin2_bot`: Unconditional category-of-fractions existence
  alongside the `Fin 2` counterexample to the unguarded all-morphisms-invertible clause.
* `Papers.arxiv_2212_08981.emptyToUnitMap`, `twoToUnitMap`,
  `hasLiftingProperty_emptyToUnitMap_iff_surjective`,
  `hasLiftingProperty_twoToUnitMap_iff_injective`: Right lifting characterizations in `Type u`.
* `Papers.arxiv_2212_08981.universalArrowHomEquiv`, `universalArrowCoyonedaIso`,
  `isUniversalArrow_of_coyonedaIso`, `isUniversalArrow_iff_exists_coyonedaIso`: Natural bijection
  `(r ⟶ d) ≃ (c ⟶ S.obj d)` induced by a universal arrow and its converse.
* `Papers.arxiv_2212_08981.covariantYonedaEquiv`, `contravariantYonedaEquiv`: Covariant and
  contravariant Yoneda bijections and their naturality squares.
* `Papers.arxiv_2212_08981.existsUnique_binaryCofan_desc`, `existsUnique_isPullback_lift`,
  `existsUnique_isPushout_desc`, `existsUnique_isLimit_lift`, `existsUnique_isColimit_desc`:
  Unique factorization for binary coproducts, pullbacks, pushouts, limits, and colimits.
* `Papers.arxiv_2212_08981.presheafRepresentableDiagram`, `presheafRepresentableCocone`,
  `presheafIsColimitOfRepresentables`, `presheafIsoColimitOfRepresentables`: Canonical colimit of
  representables for any presheaf `P : Cᵒᵖ ⥤ Type v`.
* `Papers.arxiv_2212_08981.causalReproducingEquiv`: Causal Reproducing Property bijection
  `(X ⟶ Y) ≃ (yoneda.obj X ⟶ yoneda.obj Y)` derived from the contravariant Yoneda equivalence.

## Source correspondence

* `uci.tex`, lines 236, 289 (`\label{universal-arrow}`), 310–327,
  339–341, 347–353, 400–423, 1051–1066, 1068–1081, 1083–1139 (`\label{univpr}`), 1143–1146
  (`\label{presheaf-theorem}`), and 1151–1159 (`\label{crp}`).
-/

public section

namespace Papers.arxiv_2212_08981

open CategoryTheory Opposite

universe v v₁ v₂ u u₁ u₂

section FreeCategoryAndModuleUniversalArrows

/-- For any adjunction `adj : F ⊣ G`, `(F.obj c, adj.unit.app c)` is a universal arrow to `G`. -/
theorem isUniversalArrow_adjunction_unit {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) (c : C) :
    IsUniversalArrow G c (F.obj c) (adj.unit.app c) := by
  rw [isUniversalArrow_iff]
  intro d f
  refine ⟨(adj.homEquiv c d).symm f, ?_, ?_⟩
  · dsimp only
    rw [← Adjunction.homEquiv_unit, Equiv.apply_symm_apply]
  · intro f' hf'
    apply (adj.homEquiv c d).injective
    rw [Adjunction.homEquiv_unit, hf', Equiv.apply_symm_apply]

/-- For every quiver `G : Quiv.{max u v, u}`, `(Cat.free.obj G, Quiv.adj.unit.app G)` is a
universal arrow from `G` to the forgetful functor `Quiv.forget`. -/
theorem isUniversalArrow_freeCategory (G : Quiv.{max u v, u}) :
    IsUniversalArrow Quiv.forget G (Cat.free.obj G) (Quiv.adj.unit.app G) :=
  isUniversalArrow_adjunction_unit Quiv.adj G

/-- Every prefunctor `φ : V ⥤q D` from a quiver `V` into the underlying quiver of a category `D`
extends to a unique functor `F : Paths V ⥤ D` satisfying `(Paths.of V).comp F.toPrefunctor = φ`. -/
theorem existsUnique_paths_functor_of_prefunctor {V : Type u₁} [Quiver.{v₁} V]
    {D : Type u₂} [Category.{v₂} D] (φ : V ⥤q D) :
    ∃! F : Paths V ⥤ D, (Paths.of V).comp F.toPrefunctor = φ :=
  ⟨Quiv.pathsEquiv.symm φ, Quiv.pathsEquiv.apply_symm_apply φ, fun _ hF ↦
    Quiv.pathsEquiv.injective (hF.trans (Quiv.pathsEquiv.apply_symm_apply φ).symm)⟩

/-- The basis map $\lambda : X \to U(V_X)$ sending each `x : X` to its free generator. -/
noncomputable def freeModuleBasisMap (K : Type u) [Ring K] (X : Type u) :
    X ⟶ (forget (ModuleCat.{u} K)).obj ((ModuleCat.free K).obj X) :=
  (ModuleCat.adj K).unit.app X

lemma freeModuleBasisMap_def (K : Type u) [Ring K] (X : Type u) :
    freeModuleBasisMap K X = (ModuleCat.adj K).unit.app X := by rfl
@[simp] lemma freeModuleBasisMap_apply (K : Type u) [Ring K] (X : Type u) (x : X) :
    freeModuleBasisMap K X x = ModuleCat.freeMk x := by
  rw [freeModuleBasisMap_def, ← Adjunction.homEquiv_id, ModuleCat.adj_homEquiv]; rfl

/-- For any ring `K` and set `X : Type u`, `((ModuleCat.free K).obj X, freeModuleBasisMap K X)` is
a universal arrow from `X` to `forget (ModuleCat.{u} K)`. -/
theorem isUniversalArrow_freeModule (K : Type u) [Ring K] (X : Type u) :
    IsUniversalArrow (forget (ModuleCat.{u} K)) X ((ModuleCat.free K).obj X)
      (freeModuleBasisMap K X) :=
  isUniversalArrow_adjunction_unit (ModuleCat.adj K) X

/-- Specialization to vector spaces over a field `K`: `(ModuleCat.free K).obj X` and
`freeModuleBasisMap K X` form a universal arrow from `X` to `forget (ModuleCat.{u} K)`. -/
theorem isUniversalArrow_freeVectorSpace (K : Type u) [Field K] (X : Type u) :
    IsUniversalArrow (forget (ModuleCat.{u} K)) X ((ModuleCat.free K).obj X)
      (freeModuleBasisMap K X) :=
  isUniversalArrow_freeModule K X

/-- Every map `γ : X ⟶ (forget (ModuleCat.{u} K)).obj W` into a `K`-vector space `W` extends to a
unique `K`-linear morphism `δ : (ModuleCat.free K).obj X ⟶ W` along `freeModuleBasisMap K X`. -/
theorem existsUnique_freeVectorSpace_linear_extension (K : Type u) [Field K] (X : Type u)
    (W : ModuleCat.{u} K) (γ : X ⟶ (forget (ModuleCat.{u} K)).obj W) :
    ∃! δ : (ModuleCat.free K).obj X ⟶ W,
      freeModuleBasisMap K X ≫ (forget (ModuleCat.{u} K)).map δ = γ :=
  isUniversalArrow_iff.mp (isUniversalArrow_freeVectorSpace K X) W γ

end FreeCategoryAndModuleUniversalArrows

section FunctorsAndHomFunctors

/-- A contravariant functor `F : Cᵒᵖ ⥤ D` reverses composition:
`F.map (f ≫ g).op = F.map g.op ≫ F.map f.op`. -/
theorem contravariantFunctor_map_comp {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (F : Cᵒᵖ ⥤ D) {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    F.map (f ≫ g).op = F.map g.op ≫ F.map f.op := by simp

/-- The covariant hom-functor $\mathcal{C}(X, -) : \mathcal{C} \to \mathbf{Set}$ realized as
`coyoneda.obj (op X)`, mapping `f : Y ⟶ Z` to pushforward postcomposition `h ↦ h ≫ f`. -/
@[expose] def covariantHomFunctor (C : Type u) [Category.{v} C] (X : C) : C ⥤ Type v :=
  coyoneda.obj (op X)

lemma covariantHomFunctor_def (C : Type u) [Category.{v} C] (X : C) :
    covariantHomFunctor C X = coyoneda.obj (op X) := by rfl
@[simp] lemma covariantHomFunctor_obj {C : Type u} [Category.{v} C] (X Z : C) :
    (covariantHomFunctor C X).obj Z = (X ⟶ Z) := by rfl
@[simp] lemma covariantHomFunctor_map_apply {C : Type u} [Category.{v} C] (X : C) {Y Z : C}
    (f : Y ⟶ Z) (h : X ⟶ Y) : dsimp% (covariantHomFunctor C X).map f h = h ≫ f := by rfl

/-- Pushforward along `f ≫ g` under `covariantHomFunctor` composes `f_*` and `g_*` covariantly. -/
theorem covariantHomFunctor_pushforward_comp {C : Type u} [Category.{v} C] (X : C)
    {Y Z W : C} (f : Y ⟶ Z) (g : Z ⟶ W) (h : X ⟶ Y) :
    (covariantHomFunctor C X).map (f ≫ g) h =
      (covariantHomFunctor C X).map g ((covariantHomFunctor C X).map f h) := by
  rw [covariantHomFunctor_map_apply, covariantHomFunctor_map_apply,
    covariantHomFunctor_map_apply, Category.assoc]

/-- The contravariant hom-functor $\mathcal{C}(-, X) : \mathcal{C}^{\mathrm{op}} \to \mathbf{Set}$
realized as `yoneda.obj X`, mapping `f : Y ⟶ Z` contravariantly to pullback `h ↦ f ≫ h`. -/
@[expose] def contravariantHomFunctor (C : Type u) [Category.{v} C] (X : C) : Cᵒᵖ ⥤ Type v :=
  yoneda.obj X

lemma contravariantHomFunctor_def (C : Type u) [Category.{v} C] (X : C) :
    contravariantHomFunctor C X = yoneda.obj X := by rfl
@[simp] lemma contravariantHomFunctor_obj {C : Type u} [Category.{v} C] (X Z : C) :
    (contravariantHomFunctor C X).obj (op Z) = (Z ⟶ X) := by rfl
@[simp] lemma contravariantHomFunctor_map_apply {C : Type u} [Category.{v} C] (X : C) {Y Z : C}
    (f : Y ⟶ Z) (h : Z ⟶ X) : dsimp% (contravariantHomFunctor C X).map f.op h = f ≫ h := by rfl

/-- Pullback along `f ≫ g` under `contravariantHomFunctor` reverses order (`(f ≫ g)^* = f^* ∘ g^*`).
-/
theorem contravariantHomFunctor_pullback_comp {C : Type u} [Category.{v} C] (X : C)
    {Y Z W : C} (f : Y ⟶ Z) (g : Z ⟶ W) (h : W ⟶ X) :
    (contravariantHomFunctor C X).map (f ≫ g).op h =
      (contravariantHomFunctor C X).map f.op ((contravariantHomFunctor C X).map g.op h) := by
  rw [op_comp, ← op_comp, contravariantHomFunctor_map_apply, contravariantHomFunctor_map_apply,
    contravariantHomFunctor_map_apply, Category.assoc]

end FunctorsAndHomFunctors

section CategoryOfFractionsAndErratum

/-- Existence of the strict category of fractions: for every category `C` and morphism property
`Sigma : MorphismProperty C`, `Sigma.Q : C ⥤ Sigma.Localization` satisfies `IsCategoryOfFractions`.
-/
theorem isCategoryOfFractions_localization {C : Type u₁} [Category.{v₁} C]
    (Sigma : MorphismProperty C) :
    IsCategoryOfFractions Sigma Sigma.Q :=
  (isCategoryOfFractions_iff_strictUniversalProperty Sigma Sigma.Q).mpr
    ⟨Sigma.Q_inverts, fun D _ ↦ ⟨Localization.strictUniversalPropertyFixedTargetQ Sigma D⟩⟩

/-- If `φ : C ⥤ LCat` satisfies the literal unrestricted condition `IsLiteralAllIsoFractions ⊥ φ`,
then every morphism in `C` must already be an isomorphism. -/
theorem isIso_of_isLiteralAllIsoFractions_bot {C : Type u₁} [Category.{v₁} C]
    {LCat : Type u₂} [Category.{v₂} LCat] {φ : C ⥤ LCat}
    (hφ : IsLiteralAllIsoFractions (⊥ : MorphismProperty C) φ) {X Y : C} (f : X ⟶ Y) :
    IsIso f := by
  rw [isLiteralAllIsoFractions_def] at hφ
  rcases hφ with ⟨hAllIso, hUniv⟩
  obtain ⟨G, hG, _⟩ := hUniv C (𝟭 C) (fun _ _ _ hf ↦ False.elim hf)
  have hMapIso : IsIso ((φ ⋙ G).map f) := by
    have : IsIso (φ.map f) := hAllIso f
    dsimp; infer_instance
  have hEq : f = eqToHom (Functor.congr_obj hG.symm X) ≫ (φ ⋙ G).map f ≫
      eqToHom (Functor.congr_obj hG Y) :=
    Functor.congr_hom hG.symm f
  rw [hEq]; infer_instance

private lemma not_isIso_fin2_zero_to_one :
    ¬ IsIso (homOfLE (by decide : (0 : Fin 2) ≤ 1)) := by
  rw [PartialOrder.isIso_iff_eq]; decide

/-- Errata counterexample: on `Fin 2` (`0 ⟶ 1`) with `Sigma = ⊥`, no category `LCat` and functor
`φ : Fin 2 ⥤ LCat` satisfy the literal unrestricted condition `IsLiteralAllIsoFractions ⊥ φ`. -/
theorem not_exists_isLiteralAllIsoFractions_fin2_bot :
    ¬ ∃ (LCat : Type u) (_ : Category.{v} LCat) (φ : Fin 2 ⥤ LCat),
      IsLiteralAllIsoFractions (⊥ : MorphismProperty (Fin 2)) φ := fun ⟨_, _, _, hφ⟩ ↦
  not_isIso_fin2_zero_to_one
    (isIso_of_isLiteralAllIsoFractions_bot hφ (homOfLE (by decide : (0 : Fin 2) ≤ 1)))

/-- By contrast, the standard Gabriel–Zisman category of fractions exists on `Fin 2` for `⊥`. -/
theorem isCategoryOfFractions_fin2_bot :
    IsCategoryOfFractions (⊥ : MorphismProperty (Fin 2))
      (⊥ : MorphismProperty (Fin 2)).Q :=
  isCategoryOfFractions_localization (⊥ : MorphismProperty (Fin 2))

end CategoryOfFractionsAndErratum

section RightLiftingInTypes

/-- The paradigmatic non-surjective map $\emptyset \to \{\bullet\}$ in `Type u`. -/
def emptyToUnitMap : PEmpty.{u + 1} ⟶ PUnit.{u + 1} := ↾PEmpty.elim
lemma emptyToUnitMap_def :
    (emptyToUnitMap : PEmpty.{u + 1} ⟶ PUnit.{u + 1}) = ↾PEmpty.elim := by rfl

/-- The paradigmatic non-injective map $\{\bullet, \bullet\} \to \{\bullet\}$ in `Type u`. -/
def twoToUnitMap : ULift.{u} Bool ⟶ PUnit.{u + 1} := ↾fun _ ↦ PUnit.unit
lemma twoToUnitMap_def :
    (twoToUnitMap : ULift.{u} Bool ⟶ PUnit.{u + 1}) = ↾fun _ ↦ PUnit.unit := by rfl
@[simp] lemma twoToUnitMap_apply (b : ULift.{u} Bool) : twoToUnitMap b = PUnit.unit := by rfl

/-- Right lifting characterization of surjectivity in `Type u`:
`HasLiftingProperty emptyToUnitMap p` holds if and only if `p : X ⟶ Y` is surjective. -/
theorem hasLiftingProperty_emptyToUnitMap_iff_surjective {X Y : Type u} (p : X ⟶ Y) :
    HasLiftingProperty emptyToUnitMap p ↔ Function.Surjective p := by
  constructor
  · intro hp y
    have sq : CommSq (↾PEmpty.elim : PEmpty.{u + 1} ⟶ X) emptyToUnitMap p (↾fun _ ↦ y) :=
      ⟨by ext ⟨⟩⟩
    have : sq.HasLift := hp.sq_hasLift sq
    exact ⟨sq.lift PUnit.unit, ConcreteCategory.congr_hom sq.fac_right PUnit.unit⟩
  · exact fun hp ↦ ⟨fun {μ ν} _ ↦ ⟨⟨{
      l := ↾fun u ↦ (hp (ν u)).choose
      fac_left := by ext ⟨⟩
      fac_right := by ext u; exact (hp (ν u)).choose_spec }⟩⟩⟩

/-- Right lifting characterization of injectivity in `Type u`: `HasLiftingProperty twoToUnitMap p`
holds if and only if `p : X ⟶ Y` is injective. -/
theorem hasLiftingProperty_twoToUnitMap_iff_injective {X Y : Type u} (p : X ⟶ Y) :
    HasLiftingProperty twoToUnitMap p ↔ Function.Injective p := by
  constructor
  · intro hp x₁ x₂ hpx
    let μ : ULift.{u} Bool ⟶ X := ↾fun b ↦ if b.down then x₁ else x₂
    let ν : PUnit.{u + 1} ⟶ Y := ↾fun _ ↦ p x₁
    have sq : CommSq μ twoToUnitMap p ν := ⟨by ext ⟨b⟩; cases b <;> simp [μ, ν, hpx]⟩
    have : sq.HasLift := hp.sq_hasLift sq
    have h₁ := (ConcreteCategory.congr_hom sq.fac_left ⟨true⟩).symm
    have h₂ := (ConcreteCategory.congr_hom sq.fac_left ⟨false⟩).symm
    simpa [μ] using h₁.trans h₂.symm
  · intro hp
    refine ⟨fun {μ ν} sq ↦ ?_⟩
    have hμt : p (μ ⟨true⟩) = ν PUnit.unit := ConcreteCategory.congr_hom sq.w ⟨true⟩
    have hμf : p (μ ⟨false⟩) = ν PUnit.unit := ConcreteCategory.congr_hom sq.w ⟨false⟩
    have heq : μ ⟨true⟩ = μ ⟨false⟩ := hp (hμt.trans hμf.symm)
    exact ⟨⟨{
      l := ↾fun _ ↦ μ ⟨true⟩
      fac_left := by ext ⟨b⟩; cases b; exacts [heq, rfl]
      fac_right := by ext ⟨⟩; exact hμt }⟩⟩

/-- Concrete non-vacuity check: `Bool ⟶ PUnit` satisfies `HasLiftingProperty emptyToUnitMap` and
refutes `HasLiftingProperty twoToUnitMap`. -/
theorem lifting_nonvacuity_surjective_not_injective :
    HasLiftingProperty emptyToUnitMap (↾(fun _ : Bool ↦ PUnit.unit) : Bool ⟶ PUnit) ∧
      ¬ HasLiftingProperty twoToUnitMap (↾(fun _ : Bool ↦ PUnit.unit) : Bool ⟶ PUnit) := by
  rw [hasLiftingProperty_emptyToUnitMap_iff_surjective,
    hasLiftingProperty_twoToUnitMap_iff_injective]
  refine ⟨fun ⟨⟩ ↦ ⟨true, rfl⟩, fun hInj ↦ ?_⟩
  have htf : true = false := hInj (rfl : PUnit.unit = PUnit.unit)
  exact Bool.noConfusion htf

/-- Concrete non-vacuity check: `PUnit ⟶ Bool` (`unit ↦ true`) satisfies
`HasLiftingProperty twoToUnitMap` and refutes `HasLiftingProperty emptyToUnitMap`. -/
theorem lifting_nonvacuity_injective_not_surjective :
    HasLiftingProperty twoToUnitMap (↾(fun _ : PUnit ↦ true) : PUnit ⟶ Bool) ∧
      ¬ HasLiftingProperty emptyToUnitMap (↾(fun _ : PUnit ↦ true) : PUnit ⟶ Bool) := by
  rw [hasLiftingProperty_twoToUnitMap_iff_injective,
    hasLiftingProperty_emptyToUnitMap_iff_surjective]
  refine ⟨fun ⟨⟩ ⟨⟩ _ ↦ rfl, fun hSurj ↦ ?_⟩
  obtain ⟨⟨⟩, hfalse⟩ := hSurj false
  exact Bool.noConfusion hfalse

end RightLiftingInTypes

section UniversalArrowRepresentation

section GeneralUniverses

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {S : D ⥤ C} {c : C} {r : D} {u : c ⟶ S.obj r}

/-- Hom-set bijection `(r ⟶ d) ≃ (c ⟶ S.obj d)` induced by `hu : IsUniversalArrow S c r u`. -/
noncomputable def universalArrowHomEquiv (hu : IsUniversalArrow S c r u) (d : D) :
    (r ⟶ d) ≃ (c ⟶ S.obj d) where
  toFun f' := u ≫ S.map f'
  invFun f := (isUniversalArrow_iff.mp hu d f).choose
  left_inv f' := ((isUniversalArrow_iff.mp hu d (u ≫ S.map f')).choose_spec.2 f' rfl).symm
  right_inv f := (isUniversalArrow_iff.mp hu d f).choose_spec.1

@[simp]
lemma universalArrowHomEquiv_apply (hu : IsUniversalArrow S c r u) (d : D) (f' : r ⟶ d) :
    universalArrowHomEquiv hu d f' = u ≫ S.map f' := by rfl

@[simp]
lemma universalArrowHomEquiv_symm_spec (hu : IsUniversalArrow S c r u) (d : D) (f : c ⟶ S.obj d) :
    u ≫ S.map ((universalArrowHomEquiv hu d).symm f) = f :=
  (isUniversalArrow_iff.mp hu d f).choose_spec.1

/-- Evaluation of `universalArrowHomEquiv` on `𝟙 r` recovers `u : c ⟶ S.obj r`. -/
lemma universalArrowHomEquiv_id (hu : IsUniversalArrow S c r u) :
    universalArrowHomEquiv hu r (𝟙 r) = u := by simp

/-- Commutative naturality square for `universalArrowHomEquiv` along `g : d ⟶ d'`. -/
theorem universalArrowHomEquiv_naturality (hu : IsUniversalArrow S c r u) {d d' : D}
    (h : r ⟶ d) (g : d ⟶ d') :
    universalArrowHomEquiv hu d' (h ≫ g) = universalArrowHomEquiv hu d h ≫ S.map g := by
  simp [Category.assoc]

end GeneralUniverses

section SharedMorphismUniverse

variable {C : Type u₁} [Category.{v} C] {D : Type u₂} [Category.{v} D]

/-- Natural isomorphism `coyoneda.obj (op r) ≅ S ⋙ coyoneda.obj (op c)` induced by a universal
arrow `hu : IsUniversalArrow S c r u`. -/
noncomputable def universalArrowCoyonedaIso {S : D ⥤ C} {c : C} {r : D} {u : c ⟶ S.obj r}
    (hu : IsUniversalArrow S c r u) :
    coyoneda.obj (op r) ≅ S ⋙ coyoneda.obj (op c) :=
  NatIso.ofComponents (fun d ↦ Equiv.toIso (universalArrowHomEquiv hu d))
    (fun g ↦ by ext h; exact universalArrowHomEquiv_naturality hu h g)

@[simp]
lemma universalArrowCoyonedaIso_hom_app_apply {S : D ⥤ C} {c : C} {r : D} {u : c ⟶ S.obj r}
    (hu : IsUniversalArrow S c r u) (d : D) (f' : r ⟶ d) :
    dsimp% (universalArrowCoyonedaIso hu).hom.app d f' = u ≫ S.map f' := by rfl

@[simp]
lemma universalArrowCoyonedaIso_inv_app_apply {S : D ⥤ C} {c : C} {r : D} {u : c ⟶ S.obj r}
    (hu : IsUniversalArrow S c r u) (d : D) (f : c ⟶ S.obj d) :
    dsimp% (universalArrowCoyonedaIso hu).inv.app d f =
      (universalArrowHomEquiv hu d).symm f := by rfl

/-- Converse universal representation property: any natural isomorphism
`φ : coyoneda.obj (op r) ≅ S ⋙ coyoneda.obj (op c)` induces a universal arrow `φ.hom.app r (𝟙 r)`.
-/
theorem isUniversalArrow_of_coyonedaIso {S : D ⥤ C} {c : C} {r : D}
    (φ : coyoneda.obj (op r) ≅ S ⋙ coyoneda.obj (op c)) :
    IsUniversalArrow S c r (φ.hom.app r (𝟙 r)) := by
  rw [isUniversalArrow_iff]
  have hNat : ∀ {d : D} (f' : r ⟶ d), φ.hom.app r (𝟙 r) ≫ S.map f' = φ.hom.app d f' := fun f' ↦ by
    simpa using (ConcreteCategory.congr_hom (φ.hom.naturality f') (𝟙 r)).symm
  refine fun d f ↦ ⟨φ.inv.app d f, ?_, ?_⟩
  · dsimp only; rw [hNat]; exact ConcreteCategory.congr_hom (φ.inv_hom_id_app d) f
  · intro f' hf'
    dsimp only at hf'; rw [hNat] at hf'
    simpa [ConcreteCategory.congr_hom (φ.hom_inv_id_app d) f'] using congrArg (φ.inv.app d) hf'

/-- `IsUniversalArrow S c r u` holds if and only if `u = φ.hom.app r (𝟙 r)` for some natural
isomorphism `φ : coyoneda.obj (op r) ≅ S ⋙ coyoneda.obj (op c)`. -/
theorem isUniversalArrow_iff_exists_coyonedaIso (S : D ⥤ C) (c : C) (r : D) (u : c ⟶ S.obj r) :
    IsUniversalArrow S c r u ↔
      ∃ φ : coyoneda.obj (op r) ≅ S ⋙ coyoneda.obj (op c), φ.hom.app r (𝟙 r) = u :=
  ⟨fun hu ↦ ⟨universalArrowCoyonedaIso hu, by simp⟩,
    fun ⟨φ, hφ⟩ ↦ hφ ▸ isUniversalArrow_of_coyonedaIso φ⟩

end SharedMorphismUniverse

end UniversalArrowRepresentation

section CovariantYonedaLemma

variable {D : Type u} [Category.{v} D]

/-- The covariant Yoneda bijection `(coyoneda.obj (op r) ⟶ K) ≃ K.obj r` evaluating at `𝟙 r`. -/
def covariantYonedaEquiv (K : D ⥤ Type v) (r : D) : (coyoneda.obj (op r) ⟶ K) ≃ K.obj r :=
  coyonedaEquiv
lemma covariantYonedaEquiv_def (K : D ⥤ Type v) (r : D) :
    covariantYonedaEquiv K r = coyonedaEquiv := by rfl
@[simp] lemma covariantYonedaEquiv_apply (K : D ⥤ Type v) (r : D) (α : coyoneda.obj (op r) ⟶ K) :
    covariantYonedaEquiv K r α = α.app r (𝟙 r) := by rfl
@[simp] lemma covariantYonedaEquiv_symm_app_apply (K : D ⥤ Type v) (r : D) (x : K.obj r) (d : D)
    (f' : r ⟶ d) : ((covariantYonedaEquiv K r).symm x).app d f' = K.map f' x := by rfl

/-- Naturality square for the covariant Yoneda lemma: `K.map f' (α.app r (𝟙 r)) = α.app d f'`. -/
theorem covariantYonedaEquiv_map_eq_app (K : D ⥤ Type v) {r d : D}
    (α : coyoneda.obj (op r) ⟶ K) (f' : r ⟶ d) :
    K.map f' (covariantYonedaEquiv K r α) = α.app d f' :=
  map_coyonedaEquiv α f'

/-- Naturality of `covariantYonedaEquiv` in the representing object `r : D`. -/
theorem covariantYonedaEquiv_naturality_obj (K : D ⥤ Type v) {r d : D}
    (α : coyoneda.obj (op r) ⟶ K) (g : r ⟶ d) :
    K.map g (covariantYonedaEquiv K r α) =
      covariantYonedaEquiv K d (coyoneda.map g.op ≫ α) :=
  coyonedaEquiv_naturality α g

/-- Naturality of `covariantYonedaEquiv` in the set-valued functor `K : D ⥤ Type v`. -/
theorem covariantYonedaEquiv_naturality_functor {K K' : D ⥤ Type v} (r : D)
    (α : coyoneda.obj (op r) ⟶ K) (β : K ⟶ K') :
    covariantYonedaEquiv K' r (α ≫ β) = β.app r (covariantYonedaEquiv K r α) := by rfl

end CovariantYonedaLemma

section DiagramsLimitsPresheafDensityAndCRP

variable {C : Type u} [Category.{v} C]

/-- Binary coproduct unique factorization property for a colimit `Limits.BinaryCofan X Y`. -/
theorem existsUnique_binaryCofan_desc {X Y : C} {s : Limits.BinaryCofan X Y}
    (hs : Limits.IsColimit s) {R : C} (h : X ⟶ R) (i : Y ⟶ R) :
    ∃! r : s.pt ⟶ R, s.inl ≫ r = h ∧ s.inr ≫ r = i :=
  ⟨Limits.BinaryCofan.IsColimit.desc hs h i,
    ⟨Limits.BinaryCofan.IsColimit.inl_desc hs h i,
      Limits.BinaryCofan.IsColimit.inr_desc hs h i⟩,
    fun _ ⟨hr₁, hr₂⟩ ↦ Limits.BinaryCofan.IsColimit.hom_ext hs
      (hr₁.trans (Limits.BinaryCofan.IsColimit.inl_desc hs h i).symm)
      (hr₂.trans (Limits.BinaryCofan.IsColimit.inr_desc hs h i).symm)⟩

/-- Pullback cone unique factorization property for `IsPullback g' f' f g`. -/
theorem existsUnique_isPullback_lift {U X Y Z : C} {g' : U ⟶ X} {f' : U ⟶ Y} {f : X ⟶ Z}
    {g : Y ⟶ Z} (hpb : IsPullback g' f' f g) {T : C} (x : T ⟶ X) (y : T ⟶ Y)
    (hxy : x ≫ f = y ≫ g) : ∃! k : T ⟶ U, k ≫ g' = x ∧ k ≫ f' = y :=
  ⟨hpb.lift x y hxy, ⟨hpb.lift_fst x y hxy, hpb.lift_snd x y hxy⟩, fun _ ⟨hk₁, hk₂⟩ ↦
    hpb.hom_ext (hk₁.trans (hpb.lift_fst x y hxy).symm)
      (hk₂.trans (hpb.lift_snd x y hxy).symm)⟩

/-- Dual pushout cocone unique factorization property for `IsPushout g' f' f g`. -/
theorem existsUnique_isPushout_desc {U X Y Z : C} {g' : U ⟶ X} {f' : U ⟶ Y} {f : X ⟶ Z}
    {g : Y ⟶ Z} (hpo : IsPushout g' f' f g) {R : C} (h : X ⟶ R) (i : Y ⟶ R)
    (hhi : g' ≫ h = f' ≫ i) : ∃! r : Z ⟶ R, f ≫ r = h ∧ g ≫ r = i :=
  ⟨hpo.desc h i hhi, ⟨hpo.inl_desc h i hhi, hpo.inr_desc h i hhi⟩, fun _ ⟨hr₁, hr₂⟩ ↦
    hpo.hom_ext (hr₁.trans (hpo.inl_desc h i hhi).symm)
      (hr₂.trans (hpo.inr_desc h i hhi).symm)⟩

/-- Limit cone unique factorization property for any diagram `F : J ⥤ C'`. -/
theorem existsUnique_isLimit_lift {J : Type u₁} [Category.{v₁} J] {C' : Type u₂} [Category.{v₂} C']
    {F : J ⥤ C'} {η : Limits.Cone F} (hη : Limits.IsLimit η) (γ : Limits.Cone F) :
    ∃! h : γ.pt ⟶ η.pt, ∀ j : J, h ≫ η.π.app j = γ.π.app j :=
  ⟨hη.lift γ, hη.fac γ, hη.uniq γ⟩

/-- Colimit cocone unique factorization property for any diagram `F : J ⥤ C'`. -/
theorem existsUnique_isColimit_desc {J : Type u₁} [Category.{v₁} J]
    {C' : Type u₂} [Category.{v₂} C'] {F : J ⥤ C'} {ε : Limits.Cocone F}
    (hε : Limits.IsColimit ε) (γ : Limits.Cocone F) :
    ∃! h : ε.pt ⟶ γ.pt, ∀ j : J, ε.ι.app j ≫ h = γ.ι.app j :=
  ⟨hε.desc γ, hε.fac γ, hε.uniq γ⟩

/-- Canonical diagram `(P.Elements)ᵒᵖ ⥤ (Cᵒᵖ ⥤ Type v)` of representable presheaves over `P`. -/
@[expose] def presheafRepresentableDiagram (P : Cᵒᵖ ⥤ Type v) :
    (P.Elements)ᵒᵖ ⥤ (Cᵒᵖ ⥤ Type v) := (Functor.Elements.π P).leftOp ⋙ yoneda
lemma presheafRepresentableDiagram_def (P : Cᵒᵖ ⥤ Type v) :
    presheafRepresentableDiagram P = (Functor.Elements.π P).leftOp ⋙ yoneda := by rfl
@[simp] lemma presheafRepresentableDiagram_obj (P : Cᵒᵖ ⥤ Type v) (x : (P.Elements)ᵒᵖ) :
    (presheafRepresentableDiagram P).obj x = yoneda.obj x.unop.1.unop := by rfl

/-- Canonical Yoneda cocone with nadir `P` over `presheafRepresentableDiagram P`. -/
@[expose] def presheafRepresentableCocone (P : Cᵒᵖ ⥤ Type v) :
    Limits.Cocone (presheafRepresentableDiagram P) := Functor.Elements.yonedaCocone P
lemma presheafRepresentableCocone_def (P : Cᵒᵖ ⥤ Type v) :
    presheafRepresentableCocone P = Functor.Elements.yonedaCocone P := by rfl
@[simp] lemma presheafRepresentableCocone_pt (P : Cᵒᵖ ⥤ Type v) :
    (presheafRepresentableCocone P).pt = P := by rfl

/-- Every presheaf `P : Cᵒᵖ ⥤ Type v` is canonically the colimit of `presheafRepresentableDiagram P`
via `Functor.Elements.yonedaCocone P`. -/
noncomputable def presheafIsColimitOfRepresentables (P : Cᵒᵖ ⥤ Type v) :
    Limits.IsColimit (presheafRepresentableCocone P) :=
  Functor.Elements.isColimitYonedaCocone P

/-- Canonical isomorphism `P ≅ colimit (presheafRepresentableDiagram P)` when the colimit exists.
-/
noncomputable def presheafIsoColimitOfRepresentables (P : Cᵒᵖ ⥤ Type v)
    [Limits.HasColimit (presheafRepresentableDiagram P)] :
    P ≅ Limits.colimit (presheafRepresentableDiagram P) :=
  (presheafIsColimitOfRepresentables P).coconePointUniqueUpToIso (Limits.colimit.isColimit _)

/-- Contravariant Yoneda equivalence `(yoneda.obj X ⟶ F) ≃ F.obj (op X)` evaluating at `𝟙 X`. -/
def contravariantYonedaEquiv (F : Cᵒᵖ ⥤ Type v) (X : C) : (yoneda.obj X ⟶ F) ≃ F.obj (op X) :=
  yonedaEquiv
lemma contravariantYonedaEquiv_def (F : Cᵒᵖ ⥤ Type v) (X : C) :
    contravariantYonedaEquiv F X = yonedaEquiv := by rfl
@[simp] lemma contravariantYonedaEquiv_apply (F : Cᵒᵖ ⥤ Type v) (X : C) (η : yoneda.obj X ⟶ F) :
    contravariantYonedaEquiv F X η = η.app (op X) (𝟙 X) := by rfl

/-- Causal Reproducing Property: canonical bijection `(X ⟶ Y) ≃ (yoneda.obj X ⟶ yoneda.obj Y)`
proved by specializing `contravariantYonedaEquiv` at `F = yoneda.obj Y`. -/
def causalReproducingEquiv (X Y : C) : (X ⟶ Y) ≃ (yoneda.obj X ⟶ yoneda.obj Y) :=
  (contravariantYonedaEquiv (yoneda.obj Y) X).symm
lemma causalReproducingEquiv_def (X Y : C) :
    causalReproducingEquiv X Y = (contravariantYonedaEquiv (yoneda.obj Y) X).symm := by rfl
@[simp] theorem causalReproducingEquiv_apply (X Y : C) (f : X ⟶ Y) :
    causalReproducingEquiv X Y f = yoneda.map f := by
  apply (contravariantYonedaEquiv (yoneda.obj Y) X).injective
  rw [causalReproducingEquiv_def, Equiv.apply_symm_apply, contravariantYonedaEquiv_def,
    yonedaEquiv_yoneda_map]
@[simp] theorem causalReproducingEquiv_symm_apply (X Y : C) (α : yoneda.obj X ⟶ yoneda.obj Y) :
    (causalReproducingEquiv X Y).symm α = α.app (op X) (𝟙 X) := by rfl

/-- The Causal Reproducing Property bijection sends `𝟙 X` to `𝟙 (yoneda.obj X)`. -/
theorem causalReproducingEquiv_id (X : C) :
    causalReproducingEquiv X X (𝟙 X) = 𝟙 (yoneda.obj X) := by simp

/-- The Causal Reproducing Property bijection preserves morphism composition. -/
theorem causalReproducingEquiv_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    causalReproducingEquiv X Z (f ≫ g) =
      causalReproducingEquiv X Y f ≫ causalReproducingEquiv Y Z g := by simp

end DiagramsLimitsPresheafDensityAndCRP

end Papers.arxiv_2212_08981
