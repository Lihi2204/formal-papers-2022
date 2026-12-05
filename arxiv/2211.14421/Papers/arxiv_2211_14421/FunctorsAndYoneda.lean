module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. E. Sánchez-Guevara, R. A. Zúñiga-Rojas,
   "Introducci\'on a la teor\'ia de categor\'ias, l\'ogica y topos elementales para una mente
   curiosa", arXiv:2211.14421, https://arxiv.org/abs/2211.14421. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.CategoryTheory.Functor.Const
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.Order.Category.PartOrd
public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.Topology.Order.UpperLowerSetTopology

/-!
# Functors, Natural Transformations, and Yoneda's Lemma

Formalization under standard Lean axioms of Subsections 2.2, 2.3, and 2.4 of
Sánchez-Guevara and Zúñiga-Rojas (`arXiv:2211.14421`), covering covariant and contravariant
functors, opposite categories and mono–epi duality, constant and forgetful functors, the discrete
and Alexandrov (upper-set) topology functors, natural transformations and functor categories, and
Yoneda's lemma.

## Main declarations

* **Functors, opposite categories, and mono–epi duality**:
  `functor_map_id`, `functor_map_comp`, `contravariant_map_id`, `contravariant_map_comp`,
  `mono_iff_op_epi`, `epi_iff_op_mono`.
* **Constant and forgetful functors**:
  `constFunctor_obj`, `constFunctor_map`, `forgetGrp_map_apply`, `forgetRing_map_apply`,
  `forgetPartOrd_map_apply`, `forgetVect_map_apply`, `forgetTop_map_apply`,
  `forgetful_functors_faithful`.
* **Discrete and Alexandrov topology functors**:
  `discrete_isOpen`, `discrete_map_continuous`, `discrete_comp_forget_iso`,
  `discrete_forget_finer`, `discrete_forget_isOpen`, `discrete_forget_ne_of_not_discrete`,
  `indiscreteBool`, `discrete_forget_ne_indiscreteBool`, `alexandrovFunctor`,
  `alexandrovFunctor_isOpen_iff`, `alexandrovFunctor_map_continuous`.
* **Natural transformations and functor categories**:
  `natTrans_naturality`, `functorCategory_inst_eq`, `functorCategory_id_app`,
  `functorCategory_comp_app`.
* **Yoneda's lemma**:
  `yonedaBijection`, `yonedaBijection_def`, `yonedaBijection_apply`,
  `yonedaBijection_symm_app_apply`, `yonedaBijection_naturality_morphism`,
  `yonedaBijection_naturality_functor`, `yoneda_encoding_unique`, `yoneda_encoding_app_eq`.

## Source correspondence

Formalized from `Sanchez-Zunniga-Articulo-Teoria-de-Cat-y-Topos-para-Filo-Arxiv.tex`
(`arXiv:2211.14421`):
* Subsection 2.2 (*Funtores entre categorías*, lines 627–699): functoriality, `Cᵒᵖ`, mono–epi
  duality, constant functor, forgetful functors on `GrpCat`, `RingCat`, `PartOrd`, `ModuleCat k`,
  and `TopCat`, discrete topology functor (`TopCat.discrete`), and Alexandrov upper-set functor
  (`alexandrovFunctor`).
* Subsection 2.3 (*Transformaciones naturales*, lines 743–766): naturality square
  (`natTrans_naturality`) and functor category `Functor.category C D`.
* Subsection 2.4 (*Lema de Yoneda*, lines 792–864): bijection `(coyoneda.obj (op X) ⟶ F) ≃ F.obj X`
  (`yonedaBijection`), naturality in morphisms and functors, and unique encoding of elements of
  `F.obj X` (`yoneda_encoding_unique`).

-/

@[expose] public section

namespace Papers.arxiv_2211_14421

open CategoryTheory Opposite

section FunctorsAndDuality

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- A covariant functor `F : C ⥤ D` preserves identity morphisms. -/
theorem functor_map_id (F : C ⥤ D) (X : C) : F.map (𝟙 X) = 𝟙 (F.obj X) :=
  F.map_id X

/-- A covariant functor `F : C ⥤ D` preserves composition of morphisms. -/
theorem functor_map_comp (F : C ⥤ D) {A B E : C} (f : A ⟶ B) (g : B ⟶ E) :
    F.map (f ≫ g) = F.map f ≫ F.map g :=
  F.map_comp f g

/-- A contravariant functor `F : Cᵒᵖ ⥤ D` sends identity morphisms in `C` to identity
morphisms in `D`. -/
theorem contravariant_map_id (F : Cᵒᵖ ⥤ D) (X : C) :
    F.map (𝟙 X).op = 𝟙 (F.obj (Opposite.op X)) := by
  simp

/-- A contravariant functor `F : Cᵒᵖ ⥤ D` reverses composition: for `f : A ⟶ B` and `g : B ⟶ E`
in `C`, `F.map (f ≫ g).op = F.map g.op ≫ F.map f.op`. -/
theorem contravariant_map_comp (F : Cᵒᵖ ⥤ D) {A B E : C} (f : A ⟶ B) (g : B ⟶ E) :
    F.map (f ≫ g).op = F.map g.op ≫ F.map f.op := by
  simp

/-- Mono–epi duality: a morphism `f : A ⟶ B` in `C` is a monomorphism if and only if `f.op` is
an epimorphism in `Cᵒᵖ`. -/
theorem mono_iff_op_epi {A B : C} (f : A ⟶ B) : Mono f ↔ Epi f.op :=
  (CategoryTheory.op_epi_iff f).symm

/-- Dual mono–epi duality: a morphism `f : A ⟶ B` in `C` is an epimorphism if and only if `f.op`
is a monomorphism in `Cᵒᵖ`. -/
theorem epi_iff_op_mono {A B : C} (f : A ⟶ B) : Epi f ↔ Mono f.op :=
  (CategoryTheory.op_mono_iff f).symm

end FunctorsAndDuality

section ConstantAndForgetful

universe v₁ u₁ u₂

/-- The constant functor `(Functor.const C).obj X : C ⥤ C` maps every object `A : C` to `X`. -/
theorem constFunctor_obj {C : Type u₁} [Category.{v₁} C] (X A : C) :
    ((Functor.const C).obj X).obj A = X :=
  rfl

/-- The constant functor `(Functor.const C).obj X : C ⥤ C` maps every morphism `f : A ⟶ B` to
`𝟙 X`. -/
theorem constFunctor_map {C : Type u₁} [Category.{v₁} C] (X : C) {A B : C} (f : A ⟶ B) :
    ((Functor.const C).obj X).map f = 𝟙 X :=
  rfl

/-- The forgetful functor `forget GrpCat.{u}` evaluates morphisms as their underlying functions. -/
theorem forgetGrp_map_apply {G H : GrpCat.{u₁}} (f : G ⟶ H) (x : G) :
    (forget GrpCat.{u₁}).map f x = f x :=
  rfl

/-- The forgetful functor `forget RingCat.{u}` evaluates morphisms as their underlying functions. -/
theorem forgetRing_map_apply {R S : RingCat.{u₁}} (f : R ⟶ S) (x : R) :
    (forget RingCat.{u₁}).map f x = f x :=
  rfl

/-- The forgetful functor `forget PartOrd.{u}` evaluates morphisms as their underlying
functions. -/
theorem forgetPartOrd_map_apply {P Q : PartOrd.{u₁}} (f : P ⟶ Q) (x : P) :
    (forget PartOrd.{u₁}).map f x = f x :=
  rfl

/-- The forgetful functor `forget (ModuleCat.{v₁} k)` from `k`-vector spaces evaluates morphisms
as their underlying functions. -/
theorem forgetVect_map_apply {k : Type u₁} [Field k] {V W : ModuleCat.{v₁} k}
    (f : V ⟶ W) (x : V) :
    (forget (ModuleCat.{v₁} k)).map f x = f x :=
  rfl

/-- The forgetful functor `forget TopCat.{u}` evaluates morphisms as their underlying
functions. -/
theorem forgetTop_map_apply {X Y : TopCat.{u₁}} (f : X ⟶ Y) (x : X) :
    (forget TopCat.{u₁}).map f x = f x :=
  rfl

/-- The forgetful functors from groups, rings, partial orders, vector spaces over a field `k`,
and topological spaces to `Type` are each faithful. -/
theorem forgetful_functors_faithful (k : Type u₁) [Field k] :
    (forget GrpCat.{u₂}).Faithful ∧
      (forget RingCat.{u₂}).Faithful ∧
      (forget PartOrd.{u₂}).Faithful ∧
      (forget (ModuleCat.{v₁} k)).Faithful ∧
      (forget TopCat.{u₂}).Faithful :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩

end ConstantAndForgetful

section TopologicalFunctors

open scoped Topology

universe u

/-- Every subset of `TopCat.discrete.obj X` is open. -/
theorem discrete_isOpen (X : Type u) (s : Set (TopCat.discrete.obj X)) : IsOpen s :=
  isOpen_discrete s

/-- Every function `f : X ⟶ Y` in `Type u` becomes continuous under `TopCat.discrete`. -/
theorem discrete_map_continuous {X Y : Type u} (f : X ⟶ Y) :
    Continuous (TopCat.discrete.map f) :=
  continuous_of_discreteTopology

/-- Applying the forgetful functor `forget TopCat` after `TopCat.discrete` is naturally
isomorphic to the identity functor on `Type u`. -/
def discrete_comp_forget_iso : TopCat.discrete ⋙ forget TopCat.{u} ≅ 𝟭 (Type u) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _)

@[simp]
theorem discrete_comp_forget_iso_hom_app (X : Type u) :
    discrete_comp_forget_iso.hom.app X = 𝟙 X :=
  rfl

@[simp]
theorem discrete_comp_forget_iso_inv_app (X : Type u) :
    discrete_comp_forget_iso.inv.app X = 𝟙 X :=
  rfl

/-- For any topological space `Y : TopCat.{u}`, equipping `(forget TopCat).obj Y` with the
discrete topology yields a topology finer than `Y`'s topology (i.e., `≤` in Mathlib's
`TopologicalSpace` order). -/
theorem discrete_forget_finer (Y : TopCat.{u}) :
    (TopCat.discrete.obj ((forget TopCat).obj Y)).str ≤ Y.str :=
  bot_le

/-- Every open set of `Y : TopCat.{u}` is open in
`TopCat.discrete.obj ((forget TopCat).obj Y)`. -/
theorem discrete_forget_isOpen (Y : TopCat.{u}) {s : Set Y} (hs : IsOpen s) :
    IsOpen[(TopCat.discrete.obj ((forget TopCat).obj Y)).str] s :=
  discrete_forget_finer Y s hs

/-- If `Y : TopCat.{u}` does not carry the discrete topology, then equipping its underlying
type with the discrete topology does not recover `Y`. -/
theorem discrete_forget_ne_of_not_discrete {Y : TopCat.{u}} (hY : ¬ DiscreteTopology Y) :
    TopCat.discrete.obj ((forget TopCat).obj Y) ≠ Y := by
  intro h
  exact hY (h ▸ (inferInstance : DiscreteTopology (TopCat.discrete.obj ((forget TopCat).obj Y))))

/-- The two-point space `Bool` equipped with the indiscrete (trivial) topology `⊤`. -/
def indiscreteBool : TopCat.{0} := @TopCat.of Bool ⊤

/-- Equipping the underlying set of `indiscreteBool` with the discrete topology does not
recover `indiscreteBool`, because `{true}` is open in the discrete topology but not in `⊤`. -/
theorem discrete_forget_ne_indiscreteBool :
    TopCat.discrete.obj ((forget TopCat).obj indiscreteBool) ≠ indiscreteBool := by
  apply discrete_forget_ne_of_not_discrete
  intro h
  have hopen : IsOpen[⊤] ({true} : Set Bool) := @isOpen_discrete Bool ⊤ h {true}
  rw [TopologicalSpace.isOpen_top_iff] at hopen
  rcases hopen with h_empty | h_univ
  · have hmem : true ∈ ({true} : Set Bool) := Set.mem_singleton true
    rw [h_empty] at hmem
    exact Set.notMem_empty true hmem
  · have hmem : false ∈ (Set.univ : Set Bool) := Set.mem_univ false
    rw [← h_univ] at hmem
    exact Bool.false_ne_true (Set.mem_singleton_iff.mp hmem)

/-- The Alexandrov (upper-set) topology functor `PartOrd.{u} ⥤ TopCat.{u}`, sending a poset `X`
to `TopCat.of (Topology.WithUpperSet X)` and each monotone map to the induced continuous map. -/
@[simps]
def alexandrovFunctor : PartOrd.{u} ⥤ TopCat.{u} where
  obj X := TopCat.of (Topology.WithUpperSet X)
  map f := TopCat.ofHom (Topology.WithUpperSet.map f.hom)

/-- A subset `s` of `Topology.WithUpperSet X` is open in the Alexandrov upper-set topology if
and only if it is upward closed: `∀ x ∈ s, ∀ y, x ≤ y → y ∈ s`. -/
theorem alexandrovFunctor_isOpen_iff {X : PartOrd.{u}} (s : Set (Topology.WithUpperSet X)) :
    IsOpen s ↔ ∀ x ∈ s, ∀ y, x ≤ y → y ∈ s := by
  rw [Topology.IsUpperSet.isOpen_iff_isUpperSet]
  exact ⟨fun h x hx y hxy ↦ h hxy hx, fun h x y hxy hx ↦ h x hx y hxy⟩

/-- Every monotone map `f : X ⟶ Y` in `PartOrd.{u}` induces a continuous map under
`alexandrovFunctor`. -/
theorem alexandrovFunctor_map_continuous {X Y : PartOrd.{u}} (f : X ⟶ Y) :
    Continuous (alexandrovFunctor.map f) :=
  (alexandrovFunctor.map f).hom.continuous

end TopologicalFunctors

section NaturalTransformations

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- The naturality square for a natural transformation `α : F ⟶ G` and morphism `f : A ⟶ B`
in `C`: `F.map f ≫ α.app B = α.app A ≫ G.map f`. -/
theorem natTrans_naturality {F G : C ⥤ D} (α : F ⟶ G) {A B : C} (f : A ⟶ B) :
    F.map f ≫ α.app B = α.app A ≫ G.map f :=
  α.naturality f

/-- Functors `C ⥤ D` and natural transformations between them carry the canonical category
structure `CategoryTheory.Functor.category`. -/
theorem functorCategory_inst_eq :
    (inferInstance : Category (C ⥤ D)) = Functor.category :=
  rfl

/-- Identity natural transformations in `Functor.category C D` have components `𝟙 (F.obj X)`. -/
theorem functorCategory_id_app (F : C ⥤ D) (X : C) :
    (𝟙 F : F ⟶ F).app X = 𝟙 (F.obj X) :=
  rfl

/-- Composition of morphisms in `Functor.category C D` is vertical (componentwise) composition
of natural transformations. -/
theorem functorCategory_comp_app {F G H : C ⥤ D} (α : F ⟶ G) (β : G ⟶ H) (X : C) :
    (α ≫ β).app X = α.app X ≫ β.app X :=
  rfl

end NaturalTransformations

section YonedaLemma

universe v u

variable {C : Type u} [Category.{v} C]

/-- Yoneda's lemma (covariant form): for any object `X : C` and functor `F : C ⥤ Type v`,
natural transformations `coyoneda.obj (Opposite.op X) ⟶ F` are in bijection with elements of
`F.obj X`. -/
def yonedaBijection {X : C} {F : C ⥤ Type v} :
    (coyoneda.obj (Opposite.op X) ⟶ F) ≃ F.obj X :=
  CategoryTheory.coyonedaEquiv

/-- Unfolding lemma for `yonedaBijection`. -/
theorem yonedaBijection_def {X : C} {F : C ⥤ Type v} :
    (yonedaBijection : (coyoneda.obj (Opposite.op X) ⟶ F) ≃ F.obj X) =
      CategoryTheory.coyonedaEquiv :=
  rfl

/-- Evaluating `yonedaBijection` at `α : coyoneda.obj (Opposite.op X) ⟶ F` yields
`α.app X (𝟙 X)`. -/
@[simp, grind =]
theorem yonedaBijection_apply {X : C} {F : C ⥤ Type v}
    (α : coyoneda.obj (Opposite.op X) ⟶ F) :
    yonedaBijection α = α.app X (𝟙 X) :=
  rfl

/-- The inverse of `yonedaBijection` sends `x : F.obj X` to the natural transformation whose
`Y`-component maps `g : X ⟶ Y` to `F.map g x`. -/
@[simp, grind =]
theorem yonedaBijection_symm_app_apply {X : C} {F : C ⥤ Type v} (x : F.obj X) (Y : C)
    (g : X ⟶ Y) :
    dsimp% (yonedaBijection.symm x).app Y g = F.map g x :=
  rfl

/-- Naturality of `yonedaBijection` in the representing object along any morphism `f : X ⟶ Y`:
`F.map f (yonedaBijection α) = yonedaBijection (coyoneda.map f.op ≫ α)`. -/
theorem yonedaBijection_naturality_morphism {X Y : C} {F : C ⥤ Type v}
    (α : coyoneda.obj (Opposite.op X) ⟶ F) (f : X ⟶ Y) :
    F.map f (yonedaBijection α) = yonedaBijection (coyoneda.map f.op ≫ α) :=
  CategoryTheory.coyonedaEquiv_naturality α f

/-- Naturality of `yonedaBijection` in the functor along any natural transformation
`η : F ⟶ G`: `η.app X (yonedaBijection α) = yonedaBijection (α ≫ η)`. -/
theorem yonedaBijection_naturality_functor {X : C} {F G : C ⥤ Type v}
    (α : coyoneda.obj (Opposite.op X) ⟶ F) (η : F ⟶ G) :
    η.app X (yonedaBijection α) = yonedaBijection (α ≫ η) :=
  rfl

/-- Every element `x : F.obj X` determines a unique natural transformation
`α : coyoneda.obj (Opposite.op X) ⟶ F` satisfying `α.app X (𝟙 X) = x` (namely
`yonedaBijection.symm x`, whose components act by `α.app Y g = F.map g x`). -/
theorem yoneda_encoding_unique {F : C ⥤ Type v} {X : C} (x : F.obj X) :
    ∃! α : coyoneda.obj (Opposite.op X) ⟶ F, α.app X (𝟙 X) = x := by
  refine ⟨yonedaBijection.symm x, ?_, ?_⟩
  · simp
  · intro β hβ
    apply yonedaBijection.injective
    simpa [yonedaBijection_apply] using hβ

/-- Any natural transformation `α : coyoneda.obj (Opposite.op X) ⟶ F` with `α.app X (𝟙 X) = x`
satisfies `α.app Y g = F.map g x` for every `Y : C` and `g : X ⟶ Y`. -/
theorem yoneda_encoding_app_eq {F : C ⥤ Type v} {X : C} {x : F.obj X}
    (α : coyoneda.obj (Opposite.op X) ⟶ F) (hα : α.app X (𝟙 X) = x)
    {Y : C} (g : X ⟶ Y) :
    α.app Y g = F.map g x := by
  have h : α = yonedaBijection.symm x :=
    yonedaBijection.injective (by simpa [yonedaBijection_apply] using hα)
  rw [h, yonedaBijection_symm_app_apply]

end YonedaLemma

end Papers.arxiv_2211_14421
