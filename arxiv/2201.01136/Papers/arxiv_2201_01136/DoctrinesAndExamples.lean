module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Genovese, Fosco Loregian, Caterina
   Puca, "Fibrational linguistics: First concepts", arXiv:2201.01136,
   https://arxiv.org/abs/2201.01136. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.Adjunction.Codiscrete
public import PaperLib.CategoryTheory.FiberedCategory.PresheafEquivalence
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
public import Papers.arxiv_2201_01136.Basic

import Mathlib.Tactic.FinCases

/-!
# Presheaf Equivalence, Linguistic Doctrines, Maximally Connected Groupoids, and Examples

Formalization of `arXiv:2201.01136`, Section 4 (`sections/gifts.tex`), Definition
 (`sections/foundations.tex`), and the illustrative linguistic models in
Sections 2–4:

- **Discrete fibration–presheaf equivalence**:
  equivalence `speakerPresheafEquivalence L : DiscreteFibrationOver L ≌ (Lᵒᵖ ⥤ Type u)` between
  fibrational speakers over a language category `L` and contravariant set-valued presheaves
  `Lᵒᵖ ⥤ Type u`, together with strict two-sided inverses `E ≌ p.fiberPresheaf.CoElements` over
  `L`.
- **Linguistic doctrines**: subcategories `LD ⊆ Cat.{v, u}` equipped with a faithful,
  object-injective,
  morphism-injective forgetful functor `LD.forget : LD.Obj ⥤ Cat.{v, u}`, instantiated on the full
  doctrine `allCat`, thin/pregroup grammars `thinCategories`, syntactic categories with finite
  products `finiteProductCategories`, and maximally connected groupoids `mcg`.
- **Maximally connected groupoids (MCGs)**: unique
  determination of functors `E ⥤ ULiftHom.{v} (Codiscrete A)` by their object maps,
  equicardinality of all fibers of a discrete fibration over `ULiftHom.{v} (Codiscrete A)`, and
  strict trivialization `E ≌ Discrete X × ULiftHom.{v} (Codiscrete A)` over the base.
- **Concrete linguistic models**: explicit finite discrete fibration over `0 → 1 → 2` with
  fibers of cardinalities `3, 3, 2` and reindexing rules from Figure `fig_fibres`, plus a thin
  grammatical reduction demonstrating well-defined yet non-injective coalgebraic decomposition of
  sentence meanings into constituent meanings.

## Main declarations

- `Papers.arxiv_2201_01136.speakerPresheafEquivalence`,
  `Papers.arxiv_2201_01136.speaker_presheaf_strict_iso`,
  `Papers.arxiv_2201_01136.grothendieck_speaker_embedding`: equivalence between fibrational
  speakers and presheaves.
- `Papers.arxiv_2201_01136.LinguisticDoctrine`,
  `Papers.arxiv_2201_01136.LinguisticDoctrine.allCat`,
  `Papers.arxiv_2201_01136.LinguisticDoctrine.thinCategories`,
  `Papers.arxiv_2201_01136.LinguisticDoctrine.finiteProductCategories`,
  `Papers.arxiv_2201_01136.LinguisticDoctrine.mcg`: linguistic doctrines
  and concrete examples.
- `Papers.arxiv_2201_01136.mcg_functor_determined_by_objects`,
  `Papers.arxiv_2201_01136.mcg_fibers_equicardinal`,
  `Papers.arxiv_2201_01136.mcg_fibration_trivialization`: maximally connected groupoid theorems.
- `Papers.arxiv_2201_01136.figFibresPresheaf`,
  `Papers.arxiv_2201_01136.figFibresProj`,
  `Papers.arxiv_2201_01136.exists_coalgebraic_meaning_decomposition`: concrete linguistic models.

## Source correspondence

-  (`sections/gifts.tex`):
  `speakerPresheafEquivalence`, `speaker_presheaf_strict_iso`, `grothendieck_speaker_embedding`.
-  (`sections/foundations.tex`): `LinguisticDoctrine`,
  `LinguisticDoctrine.Obj`, `LinguisticDoctrine.forget`, `LinguisticDoctrine.ofObjectProperty`,
  `LinguisticDoctrine.allCat`.
-  (`sections/whatLanguage.tex`): `LinguisticDoctrine.thinCategories`.
-  (`sections/whatLanguage.tex`): `LinguisticDoctrine.finiteProductCategories`.
- ,  (`sections/gifts.tex`):
  `LinguisticDoctrine.mcg`, `mcg_functor_determined_by_objects`, `mcg_fibers_equicardinal`,
  `mcg_fibration_trivialization`, `mcg_finite_cardinal_witnesses`.
-  (`sections/fibrations.tex`): `figFibresPresheaf`, `figFibresProj`,
  `figFibresProj_isFibrational`, `figFibres_cardinals`, `figFibres_reindex_laws`.
- ,  (`sections/gifts.tex`):
  `exists_coalgebraic_meaning_decomposition`.
-/

@[expose] public section

namespace Papers.arxiv_2201_01136

open CategoryTheory Opposite Limits

universe v v₁ v₂ u u₁ u₂

/-! ### 1. Equivalence Between Fibrational Speakers and Presheaves -/

section PresheafEquivalence

/-- **Fibration–Presheaf Equivalence.**
For any language category `L`, the category `DiscreteFibrationOver L` of fibrational speakers over
`L` is equivalent to the presheaf category `Lᵒᵖ ⥤ Type u`. -/
noncomputable def speakerPresheafEquivalence (L : Type u) [Category.{v} L] :
    DiscreteFibrationOver L ≌ (Lᵒᵖ ⥤ Type u) :=
  discreteFibrationOverEquivalence L

lemma speakerPresheafEquivalence_def (L : Type u) [Category.{v} L] :
    speakerPresheafEquivalence L = discreteFibrationOverEquivalence L := rfl

/-- Every fibrational speaker `p : E ⥤ L` (`E, L : Type u`) admits strictly mutually inverse
functors `Ψ : E ⥤ p.fiberPresheaf.CoElements` and `Φ : p.fiberPresheaf.CoElements ⥤ E`
commuting strictly with the projections onto `L`. -/
theorem speaker_presheaf_strict_iso {L : Type u} [Category.{v₁} L] {E : Type u} [Category.{v₂} E]
    (p : Speaker E L) [p.IsDiscreteFibration] :
    ∃ (Ψ : E ⥤ p.fiberPresheaf.CoElements) (Φ : p.fiberPresheaf.CoElements ⥤ E),
      Ψ ⋙ Φ = 𝟭 E ∧ Φ ⋙ Ψ = 𝟭 p.fiberPresheaf.CoElements ∧
        Ψ ⋙ Functor.CoElements.π p.fiberPresheaf = p ∧
        Φ ⋙ p = Functor.CoElements.π p.fiberPresheaf :=
  ⟨p.toCoElementsFiberPresheaf, p.fromCoElementsFiberPresheaf,
   p.toCoElementsFiberPresheaf_comp_fromCoElementsFiberPresheaf,
   p.fromCoElementsFiberPresheaf_comp_toCoElementsFiberPresheaf,
   p.toCoElementsFiberPresheaf_comp_π, p.fromCoElementsFiberPresheaf_comp⟩

/-- The contravariant Grothendieck construction `(Lᵒᵖ ⥤ Type u) ⥤ Over (Cat.of L)` is fully
faithful and has essential image precisely the fibrational speakers over `L`. -/
theorem grothendieck_speaker_embedding (L : Type u) [Category.{v} L] :
    (coElementsOverFunctor L).Full ∧ (coElementsOverFunctor L).Faithful ∧
      ∀ X : Over (Cat.of L),
        (coElementsOverFunctor L).essImage X ↔ IsFibrationalSpeaker X.hom.toFunctor :=
  ⟨inferInstance, inferInstance, fun X ↦ essImage_coElementsOverFunctor_iff X⟩

end PresheafEquivalence

/-! ### 2. Linguistic Doctrines and Canonical Examples -/

section LinguisticDoctrines

/-- A *linguistic doctrine* is a subcategory `LD ⊆ Cat.{v, u}`: a
set `obj` selecting admissible language categories together with a multiplicative family `hom`
selecting structure-preserving functors between them. -/
structure LinguisticDoctrine : Type (max (u + 1) (v + 1)) where
  /-- Set of objects (languages) of the doctrine. -/
  obj : Set (Cat.{v, u})
  /-- Set of admissible morphisms (translations) of the doctrine. -/
  hom : ∀ {C D : Cat.{v, u}}, C ∈ obj → D ∈ obj → Set (C ⥤ D)
  /-- Every identity functor belongs to the doctrine. -/
  id_mem : ∀ {C : Cat.{v, u}} (hC : C ∈ obj), 𝟭 C ∈ hom hC hC
  /-- Admissible morphisms are closed under composition. -/
  comp_mem : ∀ {C D E : Cat.{v, u}} {hC : C ∈ obj} {hD : D ∈ obj} {hE : E ∈ obj}
    {F : C ⥤ D} {G : D ⥤ E}, F ∈ hom hC hD → G ∈ hom hD hE → (F ⋙ G) ∈ hom hC hE

namespace LinguisticDoctrine

/-- Objects of a linguistic doctrine `LD : LinguisticDoctrine.{v, u}`. -/
abbrev Obj (LD : LinguisticDoctrine.{v, u}) : Type (max (u + 1) (v + 1)) :=
  { C : Cat.{v, u} // C ∈ LD.obj }

/-- Morphisms in `LD.Obj` are functors satisfying `LD.hom`. -/
@[ext]
structure Hom {LD : LinguisticDoctrine.{v, u}} (L₁ L₂ : LD.Obj) where
  /-- Underlying functor in `Cat.{v, u}`. -/
  toFunctor : L₁.1 ⥤ L₂.1
  /-- Membership of `toFunctor` in the doctrine `LD`. -/
  mem : toFunctor ∈ LD.hom L₁.2 L₂.2

/-- Category structure on `LD.Obj` inherited from `Cat.{v, u}`. -/
@[simps! id_toFunctor comp_toFunctor]
instance instCategoryObj (LD : LinguisticDoctrine.{v, u}) : Category LD.Obj where
  Hom := Hom
  id L := ⟨𝟭 L.1, LD.id_mem L.2⟩
  comp f g := ⟨f.toFunctor ⋙ g.toFunctor, LD.comp_mem f.mem g.mem⟩

/-- Extensionality for morphisms in `LD.Obj`. -/
@[ext]
lemma hom_ext {LD : LinguisticDoctrine.{v, u}} {L₁ L₂ : LD.Obj} {f g : L₁ ⟶ L₂}
    (h : f.toFunctor = g.toFunctor) : f = g := Hom.ext h

/-- The forgetful functor `U : LD ⥤ Cat.{v, u}` discarding the
linguistic doctrine structure on objects and morphisms. -/
@[simps]
def forget (LD : LinguisticDoctrine.{v, u}) : LD.Obj ⥤ Cat.{v, u} where
  obj L := L.1
  map f := f.toFunctor.toCatHom

/-- `LD.forget` is faithful (injective on morphisms). -/
instance instFaithfulForget (LD : LinguisticDoctrine.{v, u}) : LD.forget.Faithful where
  map_injective h := hom_ext (congrArg Cat.Hom.toFunctor h)

/-- `LD.forget` is injective on objects. -/
theorem forget_obj_injective (LD : LinguisticDoctrine.{v, u}) :
    Function.Injective LD.forget.obj :=
  Subtype.val_injective

/-- Construct a full linguistic doctrine from an `ObjectProperty (Cat.{v, u})`. -/
def ofObjectProperty (P : ObjectProperty (Cat.{v, u})) : LinguisticDoctrine.{v, u} where
  obj := { C | P C }
  hom _ _ := Set.univ
  id_mem _ := trivial
  comp_mem _ _ := trivial

/-- The maximal linguistic doctrine `allCat` consisting of all categories and functors in
`Cat.{v, u}`. -/
def allCat : LinguisticDoctrine.{v, u} :=
  ofObjectProperty ⊤

/-- The linguistic doctrine `thinCategories` of thin categories (including pregroups and posetal
grammars, ). -/
def thinCategories : LinguisticDoctrine.{v, u} :=
  ofObjectProperty fun C ↦ Quiver.IsThin C

/-- The linguistic doctrine `finiteProductCategories` of syntactic categories admitting finite
products together with finite-product-preserving functors. -/
def finiteProductCategories : LinguisticDoctrine.{v, u} where
  obj := { C | HasFiniteProducts C }
  hom := fun {C D} _ _ ↦ { F : C ⥤ D | @PreservesFiniteProducts C _ D _ F }
  id_mem _ := inferInstance
  comp_mem hF hG := by
    have : PreservesFiniteProducts _ := hF
    have : PreservesFiniteProducts _ := hG
    infer_instance

/-- The linguistic doctrine `mcg` of maximally connected groupoids:
categories in which there is a unique morphism between any two objects. -/
def mcg : LinguisticDoctrine.{v, u} :=
  ofObjectProperty fun C ↦ ∀ x y : C, Nonempty (Unique (x ⟶ y))

end LinguisticDoctrine

end LinguisticDoctrines

/-! ### 3. Maximally Connected Groupoids -/

section MaximallyConnectedGroupoids

/-- Any functor `p : E ⥤ ULiftHom.{v} (Codiscrete A)` into a maximally connected groupoid is
uniquely determined by its object assignment `E → A`. -/
def mcg_functor_determined_by_objects (E : Type u₁) [Category.{v₁} E] (A : Type u₂) :
    (E ⥤ ULiftHom.{v} (Codiscrete A)) ≃ (E → A) :=
  PaperLib.CategoryTheory.Codiscrete.functorToULiftHomEquiv E A

/-- In a fibrational speaker `p : E ⥤ ULiftHom.{v} (Codiscrete A)` over a maximally connected
groupoid, all meaning fibers have the same cardinality. -/
theorem mcg_fibers_equicardinal {A : Type u₁} {E : Type u} [Category.{v₁} E]
    (p : Speaker E (ULiftHom.{v} (Codiscrete A))) [p.IsDiscreteFibration]
    (a b : ULiftHom.{v} (Codiscrete A)) :
    Cardinal.mk { e : E // p.obj e = a } = Cardinal.mk { e : E // p.obj e = b } :=
  cardinal_mk_uliftHom_codiscrete_fiber_eq p a b

/-- **Trivialization Over Maximally Connected Groupoids.** Every
fibrational speaker `p : E ⥤ ULiftHom.{v} (Codiscrete A)` (`E : Type u`) is strictly isomorphic
over `ULiftHom.{v} (Codiscrete A)` to a trivial product projection
`Prod.snd (Discrete X) (ULiftHom.{v} (Codiscrete A))` for some meaning set `X : Type u`. -/
theorem mcg_fibration_trivialization {A : Type u₁} {E : Type u} [Category.{v₁} E]
    (p : Speaker E (ULiftHom.{v} (Codiscrete A))) [p.IsDiscreteFibration] :
    ∃ (X : Type u) (H : E ⥤ Discrete X × ULiftHom.{v} (Codiscrete A))
        (K : Discrete X × ULiftHom.{v} (Codiscrete A) ⥤ E),
      K ⋙ H = 𝟭 (Discrete X × ULiftHom.{v} (Codiscrete A)) ∧ H ⋙ K = 𝟭 E ∧
      H ⋙ CategoryTheory.Prod.snd (Discrete X) (ULiftHom.{v} (Codiscrete A)) = p ∧
      K ⋙ p = CategoryTheory.Prod.snd (Discrete X) (ULiftHom.{v} (Codiscrete A)) :=
  exists_strict_iso_discrete_prod_uliftHom_codiscrete p

/-- Realization of the finite maximally connected groupoids `G(Fin n)` (`n = 1, 2, 3, 4`,
) inside `LinguisticDoctrine.mcg`. -/
theorem mcg_finite_cardinal_witnesses (n : ℕ) :
    Cat.of (Codiscrete (Fin n)) ∈ (LinguisticDoctrine.mcg.{0, 0}).obj ∧
      Cardinal.mk (Codiscrete (Fin n)) = n :=
  ⟨fun x y ↦ ⟨Codiscrete.uniqueHom x y⟩,
    (Cardinal.mk_congr codiscreteEquiv).trans (Cardinal.mk_fin n)⟩

end MaximallyConnectedGroupoids

/-! ### 4. Concrete Linguistic Models -/

section ConcreteModels

/-- Fiber types of Figure `fig_fibres` (`sections/fibrations.tex`) over `Fin 3` (`0 = A`, `1 = B`,
`2 = C`), having cardinalities `3`, `3`, and `2` respectively. -/
abbrev figFibresObj : (Fin 3)ᵒᵖ → Type 0
  | ⟨0⟩ => Fin 3
  | ⟨1⟩ => Fin 3
  | ⟨2⟩ => Fin 2

/-- Reindexing functions of Figure `fig_fibres` (`sections/fibrations.tex`):
`f^* : E_B → E_A` sends `B₀ ↦ A₀`, `B₁ ↦ A₂`, `B₂ ↦ A₂`;
`g^* : E_C → E_B` sends `C₀ ↦ B₂`, `C₁ ↦ B₀`;
`(g ∘ f)^* : E_C → E_A` sends `C₀ ↦ A₂`, `C₁ ↦ A₀`. -/
def figFibresMap : {X Y : (Fin 3)ᵒᵖ} → (X ⟶ Y) → figFibresObj X → figFibresObj Y
  | ⟨0⟩, ⟨0⟩, _ => id
  | ⟨1⟩, ⟨1⟩, _ => id
  | ⟨2⟩, ⟨2⟩, _ => id
  | ⟨1⟩, ⟨0⟩, _ => fun b ↦ match b with
      | 0 => 0
      | 1 => 2
      | 2 => 2
  | ⟨2⟩, ⟨1⟩, _ => fun c ↦ match c with
      | 0 => 2
      | 1 => 0
  | ⟨2⟩, ⟨0⟩, _ => fun c ↦ match c with
      | 0 => 2
      | 1 => 0
  | ⟨0⟩, ⟨1⟩, h => nomatch leOfHom h.unop
  | ⟨0⟩, ⟨2⟩, h => nomatch leOfHom h.unop
  | ⟨1⟩, ⟨2⟩, h => nomatch leOfHom h.unop

/-- The presheaf on `Fin 3` encoding Figure `fig_fibres` (`sections/fibrations.tex`). -/
def figFibresPresheaf : (Fin 3)ᵒᵖ ⥤ Type 0 where
  obj := figFibresObj
  map f := ↾figFibresMap f
  map_id X := by
    rcases X with ⟨⟨_ | _ | _ | _, hi⟩⟩ <;> ext x <;> first | rfl | omega
  map_comp {X Y Z} u v := by
    have hu : Y.unop.1 ≤ X.unop.1 := leOfHom u.unop
    have hv : Z.unop.1 ≤ Y.unop.1 := leOfHom v.unop
    rcases X with ⟨⟨_ | _ | _ | _, hi⟩⟩ <;>
      rcases Y with ⟨⟨_ | _ | _ | _, hj⟩⟩ <;>
      rcases Z with ⟨⟨_ | _ | _ | _, hk⟩⟩ <;>
      (dsimp at hu hv; first | omega | (ext x; fin_cases x <;> rfl))

/-- Helper computing `Speaker.reindex` for `Functor.CoElements.π W`. -/
private lemma coElements_reindex_eq {C : Type u} [Category.{v} C] (W : Cᵒᵖ ⥤ Type u₁)
    {c c' : C} (f : c ⟶ c') (y : W.obj (Opposite.op c')) :
    Speaker.reindex (Functor.CoElements.π W) f ⟨⟨c', y⟩, rfl⟩ =
      ⟨⟨c, W.map f.op y⟩, rfl⟩ := by
  apply Functor.Fiber.fiberInclusion_obj_inj
  let φ : (⟨c, W.map f.op y⟩ : W.CoElements) ⟶ ⟨c', y⟩ := Functor.CoElements.homMk f rfl
  have hlift : (Functor.CoElements.π W).IsHomLift f φ :=
    IsHomLift.map (p := Functor.CoElements.π W) φ
  exact congrArg Subtype.val
    (@Functor.eq_fiberPresheaf_map_of_isHomLift _ _ _ _ (Functor.CoElements.π W) _
      c c' _ _ rfl rfl f φ hlift)

/-- The concrete fibrational speaker `p♯ : E → Fin 3` of Figure `fig_fibres`
(`sections/fibrations.tex`). -/
def figFibresProj : Speaker figFibresPresheaf.CoElements (Fin 3) :=
  Functor.CoElements.π figFibresPresheaf

/-- `figFibresProj` is a fibrational speaker (`IsFibrationalSpeaker`). -/
instance figFibresProj_isFibrational : IsFibrationalSpeaker figFibresProj :=
  Functor.CoElements.instIsDiscreteFibrationπ figFibresPresheaf

/-- Fiber cardinalities in Figure `fig_fibres`: `|E_A| = 3`, `|E_B| = 3`, `|E_C| = 2`. -/
theorem figFibres_cardinals :
    Cardinal.mk (figFibresProj.meaningFibre (0 : Fin 3)) = 3 ∧
      Cardinal.mk (figFibresProj.meaningFibre (1 : Fin 3)) = 3 ∧
      Cardinal.mk (figFibresProj.meaningFibre (2 : Fin 3)) = 2 := by
  refine ⟨?_, ?_, ?_⟩
  · have e : figFibresProj.meaningFibre (0 : Fin 3) ≃ Fin 3 :=
      (Speaker.meaningFibreEquiv figFibresProj 0).trans
        ((Functor.CoElements.fiberPresheafπIso figFibresPresheaf).app (Opposite.op 0)).toEquiv
    simpa using Cardinal.mk_congr e
  · have e : figFibresProj.meaningFibre (1 : Fin 3) ≃ Fin 3 :=
      (Speaker.meaningFibreEquiv figFibresProj 1).trans
        ((Functor.CoElements.fiberPresheafπIso figFibresPresheaf).app (Opposite.op 1)).toEquiv
    simpa using Cardinal.mk_congr e
  · have e : figFibresProj.meaningFibre (2 : Fin 3) ≃ Fin 2 :=
      (Speaker.meaningFibreEquiv figFibresProj 2).trans
        ((Functor.CoElements.fiberPresheafπIso figFibresPresheaf).app (Opposite.op 2)).toEquiv
    simpa using Cardinal.mk_congr e

/-- Verification of the reindexing assignments `f^*(B₀) = A₀`, `f^*(B₁) = A₂`, `f^*(B₂) = A₂`,
`g^*(C₀) = B₂`, `g^*(C₁) = B₀` depicted in Figure `fig_fibres` (`sections/fibrations.tex`). -/
theorem figFibres_reindex_laws :
    let f : (0 : Fin 3) ⟶ 1 := homOfLE (by decide)
    let g : (1 : Fin 3) ⟶ 2 := homOfLE (by decide)
    let b₀ : figFibresProj.meaningFibre 1 := ⟨⟨1, (0 : Fin 3)⟩, rfl⟩
    let b₁ : figFibresProj.meaningFibre 1 := ⟨⟨1, (1 : Fin 3)⟩, rfl⟩
    let b₂ : figFibresProj.meaningFibre 1 := ⟨⟨1, (2 : Fin 3)⟩, rfl⟩
    let c₀ : figFibresProj.meaningFibre 2 := ⟨⟨2, (0 : Fin 2)⟩, rfl⟩
    let c₁ : figFibresProj.meaningFibre 2 := ⟨⟨2, (1 : Fin 2)⟩, rfl⟩
    Speaker.reindex figFibresProj f b₀ = ⟨⟨0, (0 : Fin 3)⟩, rfl⟩ ∧
      Speaker.reindex figFibresProj f b₁ = ⟨⟨0, (2 : Fin 3)⟩, rfl⟩ ∧
      Speaker.reindex figFibresProj f b₂ = ⟨⟨0, (2 : Fin 3)⟩, rfl⟩ ∧
      Speaker.reindex figFibresProj g c₀ = b₂ ∧
      Speaker.reindex figFibresProj g c₁ = b₀ := by
  intro f g b₀ b₁ b₂ c₀ c₁
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (coElements_reindex_eq figFibresPresheaf f (0 : Fin 3)).trans rfl
  · exact (coElements_reindex_eq figFibresPresheaf f (1 : Fin 3)).trans rfl
  · exact (coElements_reindex_eq figFibresPresheaf f (2 : Fin 3)).trans rfl
  · exact (coElements_reindex_eq figFibresPresheaf g (0 : Fin 2)).trans rfl
  · exact (coElements_reindex_eq figFibresPresheaf g (1 : Fin 2)).trans rfl

/-- Fiber types of the two-stage reduction model over `Fin 2`. -/
abbrev reductionExampleObj : (Fin 2)ᵒᵖ → Type 0
  | ⟨0⟩ => PUnit
  | ⟨1⟩ => Bool

/-- Reindexing map collapsing two sentence meanings (`Bool`) onto a single constituent meaning
pair (`PUnit`). -/
def reductionExampleMap :
    {X Y : (Fin 2)ᵒᵖ} → (X ⟶ Y) → reductionExampleObj X → reductionExampleObj Y
  | ⟨0⟩, ⟨0⟩, _ => fun _ ↦ PUnit.unit
  | ⟨1⟩, ⟨1⟩, _ => id
  | ⟨1⟩, ⟨0⟩, _ => fun _ ↦ PUnit.unit
  | ⟨0⟩, ⟨1⟩, h => nomatch leOfHom h.unop

/-- **Coalgebraic Meaning Decomposition.** Over a thin
reduction morphism `f : 0 ⟶ 1` in `Fin 2` (modeling `(the cat, n) ⊗ (sleeps, n^l · s) →
(the cat sleeps, s)`), there exists a fibrational speaker `p : E ⥤ Fin 2` whose reindexing map
`Speaker.reindex p f` sends two distinct sentence meanings `m₁ ≠ m₂` in the fiber over `1` to the
same constituent meaning in the fiber over `0`. -/
theorem exists_coalgebraic_meaning_decomposition :
    ∃ (E : Type 0) (_ : SmallCategory E) (p : Speaker E (Fin 2)) (_ : IsFibrationalSpeaker p)
      (m₁ m₂ : p.meaningFibre (1 : Fin 2)),
      m₁ ≠ m₂ ∧
        Speaker.reindex p (homOfLE (by decide : (0 : Fin 2) ≤ 1)) m₁ =
          Speaker.reindex p (homOfLE (by decide : (0 : Fin 2) ≤ 1)) m₂ := by
  let W' : (Fin 2)ᵒᵖ ⥤ Type 0 :=
    { obj := reductionExampleObj
      map := fun h ↦ ↾reductionExampleMap h
      map_id := fun X ↦ by
        rcases X with ⟨⟨_ | _ | _, hi⟩⟩ <;> ext x <;> first | rfl | omega
      map_comp := fun {X Y Z} u v ↦ by
        have hu : Y.unop.1 ≤ X.unop.1 := leOfHom u.unop
        have hv : Z.unop.1 ≤ Y.unop.1 := leOfHom v.unop
        rcases X with ⟨⟨_ | _ | _, hi⟩⟩ <;>
          rcases Y with ⟨⟨_ | _ | _, hj⟩⟩ <;>
          rcases Z with ⟨⟨_ | _ | _, hk⟩⟩ <;>
          dsimp at hu hv
        all_goals first | omega | (ext x; first | done | (dsimp at x; cases x <;> rfl)) }
  let f : (0 : Fin 2) ⟶ 1 := homOfLE (by decide : (0 : Fin 2) ≤ 1)
  let p' : Speaker W'.CoElements (Fin 2) := Functor.CoElements.π W'
  let m₁ : p'.meaningFibre (1 : Fin 2) := ⟨⟨1, false⟩, rfl⟩
  let m₂ : p'.meaningFibre (1 : Fin 2) := ⟨⟨1, true⟩, rfl⟩
  refine ⟨W'.CoElements, inferInstance, p',
    Functor.CoElements.instIsDiscreteFibrationπ W', m₁, m₂, ?_, ?_⟩
  · intro h
    have hval : (⟨1, false⟩ : W'.CoElements) = ⟨1, true⟩ := congrArg Subtype.val h
    cases hval
  · exact (coElements_reindex_eq W' f false).trans (coElements_reindex_eq W' f true).symm

end ConcreteModels

end Papers.arxiv_2201_01136
