module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruben Van Belle, "A categorical proof of
   the Carath\'eodory extension theorem", arXiv:2210.01720, https://arxiv.org/abs/2210.01720.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.MeasureTheory.MeasurableSpace.Basic
public import Papers.arxiv_2210_01720.ColaxCoends
public import Papers.arxiv_2210_01720.PartPremeasures
public import Papers.arxiv_2210_01720.Transformations

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Rat.Encodable
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Counterexamples for Source Discrepancies in `arXiv:2210.01720`

Genuine-carrier counterexamples under the standing and local assumptions of `arXiv:2210.01720`
for all five verified source discrepancies, proved under standard Lean axioms.

## Main declarations
- `BoolTwoCat`, `constPUnitFunctor`, `UnquotLaxLift`, `UnquotColaxLift`,
  `erratum1_unquotiented_laxLift_not_laxCoend`, `erratum1_unquotiented_colaxLift_not_colaxCoend`:
  unquotiented pre-morphisms fail the 2-cell coherence axiom of (co)lax cowedges on a strict
  2-category with a non-identity 2-cell.
- `erratum2_countableFinSet_no_pullback`, `erratum2_countablePartFinSet_no_pullback`:
  `CountableFinSet` (`Set_c^f`) and `CountablePartFinSet` (`Part_c^f`) lack pullbacks.
- `erratum3_partG_not_preservesInfOn_inj`, `sigmaInclEmpty`, `colaxSigmaInclEmpty`,
  `erratum3_sigmaIncl_no_leftAdjoint`: `partG` fails to preserve empty meets on injective partial
  maps, and the forgetful inclusions `[F_ℬ, G]^Σ → [F_ℬ, G]^∅` and `[F_ℬ, G]_c^Σ → [F_ℬ, G]_c^∅`
  admit no left adjoints.
- `emptyToOnePart`, `erratum4_partF_no_leftAdjoint_of_inj`: `(partF X).map f` admits no left
  adjoint for a non-surjective injective partial map `f ∈ Σ`.
- `ratIntervalAlg`, `isSetAlgebra_ratIntervalAlg`, `ratIntervalAlg_exists_ne`,
  `ratIntervalAlg_sigma_eq_univ`, `ratSigmaAlg`, `isSetAlgebra_ratSigmaAlg`, `ratFinPremeasure`,
  `restrictPremeasure`, `erratum5_finite_premeasure_no_leftExtension`: a strictly positive finite
  premeasure on `(ℚ, ℬ_ℚ)` admits no left Carathéodory extension in `M(ℚ, σ(ℬ_ℚ))`.

## Source correspondence
- Ruben Van Belle, *"A categorical proof of the Carathéodory extension theorem"*,
  `arXiv:2210.01720`, Propositions 4.1–4.5, Lemmas 6.3 and 6.8, Section 6.2, Proposition 7.5,
  and Remark 7.7.
-/

public section

namespace Papers.arxiv_2210_01720

open CategoryTheory Bicategory Limits Function
open scoped ENNReal MeasureTheory

attribute [local instance] StrictPosetFunctor.instPartialOrder
attribute [local instance] CountableFinSet.countable
attribute [local instance] CountablePreMble.countable
attribute [local instance] CountablePartFinSet.countable
attribute [local instance] CountablePartPreMble.countable
universe w v u v₁ u₁

/-! ### Erratum 1: Unquotiented `(Co)laxLiftPreHom` Fail 2-Cell Cowedge Coherence -/

section Erratum1

attribute [local instance] uliftCategory

/-- A one-object strict 2-category whose hom-category is the poset `Bool` (`false ≤ true`) with
horizontal composition `||` and identity `false`. -/
inductive BoolTwoCat : Type where
  | pt : BoolTwoCat
  deriving DecidableEq

instance BoolTwoCat.instBicategory : Bicategory.{0, 0} BoolTwoCat where
  Hom _ _ := Bool
  id _ := false
  comp a b := a || b
  homCategory _ _ := inferInstanceAs (Category Bool)
  whiskerLeft f g h η := homOfLE (by
    have hη := leOfHom η
    cases f <;> cases g <;> cases h <;> simp_all)
  whiskerRight {a b c f g} η h := homOfLE (by
    have hη := leOfHom η
    cases f <;> cases g <;> cases h <;> simp_all)
  associator a b c := eqToIso (Bool.or_assoc a b c)
  leftUnitor a := eqToIso (Bool.false_or a)
  rightUnitor a := eqToIso (Bool.or_false a)
  whiskerLeft_id _ _ := Subsingleton.elim _ _
  whiskerLeft_comp _ _ _ _ _ _ := Subsingleton.elim _ _
  id_whiskerLeft _ := Subsingleton.elim _ _
  comp_whiskerLeft _ _ _ _ _ := Subsingleton.elim _ _
  id_whiskerRight _ _ := Subsingleton.elim _ _
  comp_whiskerRight _ _ _ := Subsingleton.elim _ _
  whiskerRight_id _ := Subsingleton.elim _ _
  whiskerRight_comp _ _ _ := Subsingleton.elim _ _
  whisker_assoc _ _ _ _ _ := Subsingleton.elim _ _
  whisker_exchange _ _ := Subsingleton.elim _ _
  pentagon _ _ _ _ := Subsingleton.elim _ _
  triangle _ _ := Subsingleton.elim _ _

instance BoolTwoCat.instStrict : Bicategory.Strict BoolTwoCat where
  id_comp := Bool.false_or
  comp_id := Bool.or_false
  assoc := Bool.or_assoc
  leftUnitor_eqToIso _ := rfl
  rightUnitor_eqToIso _ := rfl
  associator_eqToIso _ _ _ := rfl

/-- Constant poset-valued strict 2-functor on `BoolTwoCat` with fiber `PUnit`. -/
@[expose] def constPUnitPosetFunctor : StrictPosetFunctor.{0, 0, 0, 0} BoolTwoCat where
  obj _ := PUnit
  instPartialOrder _ := inferInstance
  map _ := OrderHom.id
  map_id _ := rfl
  map_comp _ _ := rfl
  map₂ _ _ := le_rfl

/-- Constant strict 2-functor `BoolTwoCat → Cat` with fiber `Cat.of PUnit`. -/
@[expose] def constPUnitFunctor : StrictPseudofunctor BoolTwoCat Cat.{0, 0} :=
  constPUnitPosetFunctor.toStrictPseudofunctor

/-- Unquotiented lax lift category whose morphisms are raw `LaxLiftPreHom` triples. -/
structure UnquotLaxLift {C : Type u} [Bicategory.{w, v} C] [Bicategory.Strict C]
    (F : StrictPseudofunctor C Cat.{v₁, u₁}) (A : C) : Type (max u v u₁) where
  /-- Underlying object `(B, g, y)` of the lax lift. -/
  obj : LaxLiftObj F A

instance instCategoryUnquotLaxLift {C : Type u} [Bicategory.{w, v} C] [Bicategory.Strict C]
    (F : StrictPseudofunctor C Cat.{v₁, u₁}) (A : C) :
    Category.{max v w v₁} (UnquotLaxLift F A) where
  Hom x y := LaxLiftPreHom x.obj y.obj
  id x := LaxLiftPreHom.id x.obj
  comp φ ψ := φ.comp ψ
  id_comp := LaxLiftPreHom.id_comp
  comp_id := LaxLiftPreHom.comp_id
  assoc := LaxLiftPreHom.assoc

/-- Unquotiented colax lift category whose morphisms are raw `ColaxLiftPreHom` triples. -/
structure UnquotColaxLift {C : Type u} [Bicategory.{w, v} C] [Bicategory.Strict C]
    (F : StrictPseudofunctor C Cat.{v₁, u₁}) (A : C) : Type (max u v u₁) where
  /-- Underlying object `(B, g, y)` of the colax lift. -/
  obj : ColaxLiftObj F A

instance instCategoryUnquotColaxLift {C : Type u} [Bicategory.{w, v} C] [Bicategory.Strict C]
    (F : StrictPseudofunctor C Cat.{v₁, u₁}) (A : C) :
    Category.{max v w v₁} (UnquotColaxLift F A) where
  Hom x y := ColaxLiftPreHom x.obj y.obj
  id x := ColaxLiftPreHom.id x.obj
  comp φ ψ := φ.comp ψ
  id_comp := ColaxLiftPreHom.id_comp
  comp_id := ColaxLiftPreHom.comp_id
  assoc := ColaxLiftPreHom.assoc

/-- Canonical component functor `e_B : C(B, A) × F B ⥤ UnquotLaxLift F A`. -/
def unquotLaxApp {C : Type u} [Bicategory.{w, v} C] [Bicategory.Strict C]
    (F : StrictPseudofunctor C Cat.{v₁, u₁}) (A B : C) :
    (homProdBifunctor F A).obj B B ⟶ Cat.of (UnquotLaxLift F A) :=
  Functor.toCatHom
    (homProdDown F A B B ⋙
      ({ obj := fun p ↦ ⟨⟨B, p.1, p.2⟩⟩
         map := fun {p₁ p₂} h ↦
           (⟨𝟙 B, eqToHom (Strict.id_comp p₁.1) ≫ h.1,
             h.2 ≫ eqToHom (strict_map_id_obj F B p₂.2).symm⟩ :
             LaxLiftPreHom ⟨B, p₁.1, p₁.2⟩ ⟨B, p₂.1, p₂.2⟩)
         map_id := fun p ↦ by
           change (⟨𝟙 B, eqToHom (Strict.id_comp p.1) ≫ 𝟙 p.1,
               𝟙 p.2 ≫ eqToHom (strict_map_id_obj F B p.2).symm⟩ :
               LaxLiftPreHom ⟨B, p.1, p.2⟩ ⟨B, p.1, p.2⟩) = LaxLiftPreHom.id ⟨B, p.1, p.2⟩
           rw [LaxLiftPreHom.id_mk]
           refine LaxLiftPreHom.ext_mk_rfl ?_ ?_ <;> simp
         map_comp := fun {p₁ p₂ p₃} h₁ h₂ ↦ by
           change (⟨𝟙 B, _, _⟩ : LaxLiftPreHom ⟨B, p₁.1, p₁.2⟩ ⟨B, p₃.1, p₃.2⟩) =
             LaxLiftPreHom.comp _ _
           rw [LaxLiftPreHom.comp_mk]
           refine LaxLiftPreHom.ext_mk (Strict.id_comp _).symm ?_ ?_
           · simp only [whiskerLeft_comp, whiskerLeft_eqToHom, strict_whiskerLeft_id,
               Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
             rfl
           · simp only [strict_map_id_map, Category.assoc, eqToHom_trans_assoc,
               eqToHom_trans, eqToHom_refl, Category.id_comp]
             exact Category.assoc _ _ _ } : ((B ⟶ A) × F.obj B) ⥤ UnquotLaxLift F A))

/-- Canonical lax dinaturality 2-cell `e_s(g, y) = ⟨s, 𝟙, 𝟙⟩` into `UnquotLaxLift F A`. -/
def unquotLaxCell {C : Type u} [Bicategory.{w, v} C] [Bicategory.Strict C]
    (F : StrictPseudofunctor C Cat.{v₁, u₁}) (A : C) {B₁ B₂ : C} (s : B₂ ⟶ B₁) :
    (homProdBifunctor F A).mapR B₁ s ≫ unquotLaxApp F A B₁ ⟶
      (homProdBifunctor F A).mapL s B₂ ≫ unquotLaxApp F A B₂ :=
  NatTrans.toCatHom₂
    { app := fun p ↦
        (⟨s, 𝟙 (s ≫ ((homProdDown F A B₁ B₂).obj p).1),
          𝟙 ((F.map s).toFunctor.obj ((homProdDown F A B₁ B₂).obj p).2)⟩ :
          LaxLiftPreHom _ _)
      naturality := fun {p₁ p₂} h ↦ by
        let g₁ := ((homProdDown F A B₁ B₂).obj p₁).1
        let y₁ := ((homProdDown F A B₁ B₂).obj p₁).2
        let g₂ := ((homProdDown F A B₁ B₂).obj p₂).1
        let y₂ := ((homProdDown F A B₁ B₂).obj p₂).2
        let α := ((homProdDown F A B₁ B₂).map h).1
        let u := ((homProdDown F A B₁ B₂).map h).2
        change LaxLiftPreHom.comp
            (x₁ := (⟨B₁, g₁, (F.map s).toFunctor.obj y₁⟩ : LaxLiftObj F A))
            (x₂ := ⟨B₁, g₂, (F.map s).toFunctor.obj y₂⟩) (x₃ := ⟨B₂, s ≫ g₂, y₂⟩)
            ⟨𝟙 B₁, eqToHom (Strict.id_comp g₁) ≫ α,
              (F.map s).toFunctor.map u ≫ eqToHom (strict_map_id_obj F B₁ _).symm⟩
            ⟨s, 𝟙 (s ≫ g₂), 𝟙 _⟩ =
          LaxLiftPreHom.comp
            (x₁ := (⟨B₁, g₁, (F.map s).toFunctor.obj y₁⟩ : LaxLiftObj F A))
            (x₂ := ⟨B₂, s ≫ g₁, y₁⟩) (x₃ := ⟨B₂, s ≫ g₂, y₂⟩)
            ⟨s, 𝟙 (s ≫ g₁), 𝟙 _⟩
            ⟨𝟙 B₂, eqToHom (Strict.id_comp (s ≫ g₁)) ≫ (s ◁ α),
              u ≫ eqToHom (strict_map_id_obj F B₂ y₂).symm⟩
        rw [LaxLiftPreHom.comp_mk, LaxLiftPreHom.comp_mk]
        refine LaxLiftPreHom.ext_mk' ((Strict.comp_id s).trans (Strict.id_comp s).symm) ?_ ?_
        · simp only [whiskerLeft_comp, whiskerLeft_eqToHom, strict_whiskerLeft_id,
            eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id]
        · simp only [Functor.map_comp, strict_map_id_map, eqToHom_map, Category.assoc,
            eqToHom_trans, eqToHom_refl, Category.id_comp] }

/-- Canonical component functor `e_B : C(B, A) × F B ⥤ UnquotColaxLift F A`. -/
def unquotColaxApp {C : Type u} [Bicategory.{w, v} C] [Bicategory.Strict C]
    (F : StrictPseudofunctor C Cat.{v₁, u₁}) (A B : C) :
    (homProdBifunctor F A).obj B B ⟶ Cat.of (UnquotColaxLift F A) :=
  Functor.toCatHom
    (homProdDown F A B B ⋙
      ({ obj := fun p ↦ ⟨⟨B, p.1, p.2⟩⟩
         map := fun {p₁ p₂} h ↦
           (⟨𝟙 B, h.1 ≫ eqToHom (Strict.id_comp p₂.1).symm,
             eqToHom (strict_map_id_obj F B p₁.2) ≫ h.2⟩ :
             ColaxLiftPreHom ⟨B, p₁.1, p₁.2⟩ ⟨B, p₂.1, p₂.2⟩)
         map_id := fun p ↦ by
           change (⟨𝟙 B, 𝟙 p.1 ≫ eqToHom (Strict.id_comp p.1).symm,
               eqToHom (strict_map_id_obj F B p.2) ≫ 𝟙 p.2⟩ :
               ColaxLiftPreHom ⟨B, p.1, p.2⟩ ⟨B, p.1, p.2⟩) = ColaxLiftPreHom.id ⟨B, p.1, p.2⟩
           rw [ColaxLiftPreHom.id_mk]
           refine ColaxLiftPreHom.ext_mk_rfl ?_ ?_ <;> simp
         map_comp := fun {p₁ p₂ p₃} h₁ h₂ ↦ by
           change (⟨𝟙 B, _, _⟩ : ColaxLiftPreHom ⟨B, p₁.1, p₁.2⟩ ⟨B, p₃.1, p₃.2⟩) =
             ColaxLiftPreHom.comp _ _
           rw [ColaxLiftPreHom.comp_mk]
           refine ColaxLiftPreHom.ext_mk (Strict.id_comp _).symm ?_ ?_
           · simp only [whiskerLeft_comp, whiskerLeft_eqToHom, strict_whiskerLeft_id,
               Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
             exact Category.assoc _ _ _
           · simp only [strict_map_id_map, Category.assoc, eqToHom_trans_assoc,
               eqToHom_refl, Category.id_comp]
             rfl } : ((B ⟶ A) × F.obj B) ⥤ UnquotColaxLift F A))

/-- Canonical colax dinaturality 2-cell `e_s(g, y) = ⟨s, 𝟙, 𝟙⟩` into `UnquotColaxLift F A`. -/
def unquotColaxCell {C : Type u} [Bicategory.{w, v} C] [Bicategory.Strict C]
    (F : StrictPseudofunctor C Cat.{v₁, u₁}) (A : C) {B₁ B₂ : C} (s : B₁ ⟶ B₂) :
    (homProdBifunctor F A).mapL s B₁ ≫ unquotColaxApp F A B₁ ⟶
      (homProdBifunctor F A).mapR B₂ s ≫ unquotColaxApp F A B₂ :=
  NatTrans.toCatHom₂
    { app := fun p ↦
        (⟨s, 𝟙 (s ≫ ((homProdDown F A B₂ B₁).obj p).1),
          𝟙 ((F.map s).toFunctor.obj ((homProdDown F A B₂ B₁).obj p).2)⟩ :
          ColaxLiftPreHom _ _)
      naturality := fun {p₁ p₂} h ↦ by
        let g₁ := ((homProdDown F A B₂ B₁).obj p₁).1
        let y₁ := ((homProdDown F A B₂ B₁).obj p₁).2
        let g₂ := ((homProdDown F A B₂ B₁).obj p₂).1
        let y₂ := ((homProdDown F A B₂ B₁).obj p₂).2
        let α := ((homProdDown F A B₂ B₁).map h).1
        let u := ((homProdDown F A B₂ B₁).map h).2
        change ColaxLiftPreHom.comp
            (x₁ := (⟨B₁, s ≫ g₁, y₁⟩ : ColaxLiftObj F A))
            (x₂ := ⟨B₁, s ≫ g₂, y₂⟩) (x₃ := ⟨B₂, g₂, (F.map s).toFunctor.obj y₂⟩)
            ⟨𝟙 B₁, (s ◁ α) ≫ eqToHom (Strict.id_comp (s ≫ g₂)).symm,
              eqToHom (strict_map_id_obj F B₁ y₁) ≫ u⟩
            ⟨s, 𝟙 (s ≫ g₂), 𝟙 _⟩ =
          ColaxLiftPreHom.comp
            (x₁ := (⟨B₁, s ≫ g₁, y₁⟩ : ColaxLiftObj F A))
            (x₂ := ⟨B₂, g₁, (F.map s).toFunctor.obj y₁⟩)
            (x₃ := ⟨B₂, g₂, (F.map s).toFunctor.obj y₂⟩)
            ⟨s, 𝟙 (s ≫ g₁), 𝟙 _⟩
            ⟨𝟙 B₂, α ≫ eqToHom (Strict.id_comp g₂).symm,
              eqToHom (strict_map_id_obj F B₂ _) ≫ (F.map s).toFunctor.map u⟩
        rw [ColaxLiftPreHom.comp_mk, ColaxLiftPreHom.comp_mk]
        refine ColaxLiftPreHom.ext_mk' ((Strict.id_comp s).trans (Strict.comp_id s).symm) ?_ ?_
        · simp only [whiskerLeft_comp, whiskerLeft_eqToHom, strict_whiskerLeft_id,
            Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
        · simp only [Functor.map_comp, strict_map_id_map, eqToHom_map, eqToHom_trans_assoc,
            eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id] }

/-- Without quotienting by the 2-cell congruence `LaxLiftRel`, two distinct pre-morphisms from
`⟨.pt, false, ()⟩` to `⟨.pt, true, ()⟩` are identified in the quotient, and no `LaxCowedge` with
apex `UnquotLaxLift constPUnitFunctor .pt` can carry the canonical component functors and
dinaturality 2-cells. -/
theorem erratum1_unquotiented_laxLift_not_laxCoend :
    (∃ φ₁ φ₂ : LaxLiftPreHom (F := constPUnitFunctor) (A := .pt)
        ⟨.pt, (false : BoolTwoCat.pt ⟶ BoolTwoCat.pt), PUnit.unit⟩
        ⟨.pt, (true : BoolTwoCat.pt ⟶ BoolTwoCat.pt), PUnit.unit⟩,
      φ₁ ≠ φ₂ ∧ LaxLiftHom.mk φ₁ = LaxLiftHom.mk φ₂) ∧
    (¬ ∃ (ω : LaxCowedge (homProdBifunctor constPUnitFunctor .pt))
        (_hpt : ω.pt = Cat.of (UnquotLaxLift constPUnitFunctor .pt)),
      (∀ B, HEq (ω.app B) (unquotLaxApp constPUnitFunctor .pt B)) ∧
      (∀ {B₁ B₂ : BoolTwoCat} (s : B₂ ⟶ B₁),
        HEq (ω.cell s) (unquotLaxCell constPUnitFunctor .pt s))) := by
  refine ⟨?_, ?_⟩
  · let x₁ : LaxLiftObj constPUnitFunctor .pt := ⟨.pt, (false : Bool), PUnit.unit⟩
    let x₂ : LaxLiftObj constPUnitFunctor .pt := ⟨.pt, (true : Bool), PUnit.unit⟩
    let f : BoolTwoCat.pt ⟶ BoolTwoCat.pt := false
    let t : BoolTwoCat.pt ⟶ BoolTwoCat.pt := true
    let γ : f ⟶ t := homOfLE (X := Bool) (by decide)
    let α : (t ≫ f) ⟶ t := homOfLE (X := Bool) (by decide)
    let u : x₁.elem ⟶ (constPUnitFunctor.map f).toFunctor.obj x₂.elem := 𝟙 PUnit.unit
    let φ₁ : LaxLiftPreHom x₁ x₂ := ⟨f, (γ ▷ f) ≫ α, u⟩
    let φ₂ : LaxLiftPreHom x₁ x₂ :=
      ⟨t, α, u ≫ (constPUnitFunctor.map₂ γ).toNatTrans.app x₂.elem⟩
    refine ⟨φ₁, φ₂, ?_, laxLiftHom_sound (LaxLiftRel.mk γ α u)⟩
    intro heq
    have hs : φ₁.s = φ₂.s := congrArg LaxLiftPreHom.s heq
    exact Bool.false_ne_true hs
  · rintro ⟨⟨pt, app, cell, cell_id, cell_comp, cell_map₂⟩, hpt, happ, hcell⟩
    dsimp only at hpt happ hcell
    subst hpt
    have happ_fun : app = unquotLaxApp constPUnitFunctor .pt :=
      funext fun B ↦ eq_of_heq (happ B)
    subst happ_fun
    have hcell' : ∀ {B₁ B₂ : BoolTwoCat} (s : B₂ ⟶ B₁),
        cell s = unquotLaxCell constPUnitFunctor .pt s :=
      fun s ↦ eq_of_heq (hcell s)
    let γ : (false : BoolTwoCat.pt ⟶ BoolTwoCat.pt) ⟶
        (true : BoolTwoCat.pt ⟶ BoolTwoCat.pt) := homOfLE (by decide)
    have h2 := cell_map₂ (A₁ := .pt) (A₂ := .pt) γ
    have hcell_f := hcell' (B₁ := .pt) (B₂ := .pt) (false : BoolTwoCat.pt ⟶ BoolTwoCat.pt)
    have hcell_t := hcell' (B₁ := .pt) (B₂ := .pt) (true : BoolTwoCat.pt ⟶ BoolTwoCat.pt)
    rw [hcell_f, hcell_t] at h2
    let p : HomProdCat constPUnitFunctor .pt .pt .pt :=
      (homProdUp constPUnitFunctor .pt .pt .pt).obj ((false : Bool), PUnit.unit)
    have hp := congrArg (fun η ↦ (η.toNatTrans.app p).s) h2
    change ((true : Bool) || false) = ((false : Bool) || false) at hp
    exact Bool.false_ne_true hp.symm

/-- Dual to `erratum1_unquotiented_laxLift_not_laxCoend`: without quotienting by `ColaxLiftRel`,
two distinct pre-morphisms from `⟨.pt, false, ()⟩` to `⟨.pt, true, ()⟩` are identified in the
quotient, and no `ColaxCowedge` with apex `UnquotColaxLift constPUnitFunctor .pt` can carry the
canonical component functors and dinaturality 2-cells. -/
theorem erratum1_unquotiented_colaxLift_not_colaxCoend :
    (∃ φ₁ φ₂ : ColaxLiftPreHom (F := constPUnitFunctor) (A := .pt)
        ⟨.pt, (false : BoolTwoCat.pt ⟶ BoolTwoCat.pt), PUnit.unit⟩
        ⟨.pt, (true : BoolTwoCat.pt ⟶ BoolTwoCat.pt), PUnit.unit⟩,
      φ₁ ≠ φ₂ ∧ ColaxLiftHom.mk φ₁ = ColaxLiftHom.mk φ₂) ∧
    (¬ ∃ (ω : ColaxCowedge (homProdBifunctor constPUnitFunctor .pt))
        (_hpt : ω.pt = Cat.of (UnquotColaxLift constPUnitFunctor .pt)),
      (∀ B, HEq (ω.app B) (unquotColaxApp constPUnitFunctor .pt B)) ∧
      (∀ {B₁ B₂ : BoolTwoCat} (s : B₁ ⟶ B₂),
        HEq (ω.cell s) (unquotColaxCell constPUnitFunctor .pt s))) := by
  refine ⟨?_, ?_⟩
  · let x₁ : ColaxLiftObj constPUnitFunctor .pt := ⟨.pt, (false : Bool), PUnit.unit⟩
    let x₂ : ColaxLiftObj constPUnitFunctor .pt := ⟨.pt, (true : Bool), PUnit.unit⟩
    let f : BoolTwoCat.pt ⟶ BoolTwoCat.pt := false
    let t : BoolTwoCat.pt ⟶ BoolTwoCat.pt := true
    let γ : f ⟶ t := homOfLE (X := Bool) (by decide)
    let α : f ⟶ (f ≫ t) := homOfLE (X := Bool) (by decide)
    let u : (constPUnitFunctor.map t).toFunctor.obj x₁.elem ⟶ x₂.elem := 𝟙 PUnit.unit
    let φ₁ : ColaxLiftPreHom x₁ x₂ :=
      ⟨f, α, (constPUnitFunctor.map₂ γ).toNatTrans.app x₁.elem ≫ u⟩
    let φ₂ : ColaxLiftPreHom x₁ x₂ := ⟨t, α ≫ (γ ▷ t), u⟩
    refine ⟨φ₁, φ₂, ?_, colaxLiftHom_sound (ColaxLiftRel.mk γ α u)⟩
    intro heq
    have hs : φ₁.s = φ₂.s := congrArg ColaxLiftPreHom.s heq
    exact Bool.false_ne_true hs
  · rintro ⟨⟨pt, app, cell, cell_id, cell_comp, cell_map₂⟩, hpt, happ, hcell⟩
    dsimp only at hpt happ hcell
    subst hpt
    have happ_fun : app = unquotColaxApp constPUnitFunctor .pt :=
      funext fun B ↦ eq_of_heq (happ B)
    subst happ_fun
    have hcell' : ∀ {B₁ B₂ : BoolTwoCat} (s : B₁ ⟶ B₂),
        cell s = unquotColaxCell constPUnitFunctor .pt s :=
      fun s ↦ eq_of_heq (hcell s)
    let γ : (false : BoolTwoCat.pt ⟶ BoolTwoCat.pt) ⟶
        (true : BoolTwoCat.pt ⟶ BoolTwoCat.pt) := homOfLE (by decide)
    have h2 := cell_map₂ (A₁ := .pt) (A₂ := .pt) γ
    have hcell_f := hcell' (B₁ := .pt) (B₂ := .pt) (false : BoolTwoCat.pt ⟶ BoolTwoCat.pt)
    have hcell_t := hcell' (B₁ := .pt) (B₂ := .pt) (true : BoolTwoCat.pt ⟶ BoolTwoCat.pt)
    rw [hcell_f, hcell_t] at h2
    let p : HomProdCat constPUnitFunctor .pt .pt .pt :=
      (homProdUp constPUnitFunctor .pt .pt .pt).obj ((false : Bool), PUnit.unit)
    have hp := congrArg (fun η ↦ (η.toNatTrans.app p).s) h2
    change ((false : Bool) || true) = ((false : Bool) || false) at hp
    exact Bool.false_ne_true hp.symm

end Erratum1

/-! ### Erratum 2: `CountableFinSet` and `CountablePartFinSet` Lack Pullbacks -/

section Erratum2

/-- The finite map `ℕ → Fin 2` sending `0 ↦ 0` and `n + 1 ↦ 1` in `CountableFinSet`. -/
def natToFin2FinMap :
    (⟨ℕ, inferInstance⟩ : CountableFinSet.{0}) ⟶ ⟨Fin 2, inferInstance⟩ where
  toFun (n : ℕ) : Fin 2 := if n = 0 then 0 else 1
  preimage_mem {S} _ := by
    let S' : Set (Fin 2) := S
    change ((fun n : ℕ ↦ if n = 0 then (0 : Fin 2) else 1) ⁻¹' S') ∈ cofiniteAlgebra ℕ
    rw [mem_cofiniteAlgebra_iff]
    by_cases h1 : (1 : Fin 2) ∈ S'
    · refine Or.inr ((Set.finite_singleton 0).subset fun n hn ↦ ?_)
      simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_singleton_iff] at hn ⊢
      by_contra h0
      exact hn (by simp [h0, h1])
    · refine Or.inl ((Set.finite_singleton 0).subset fun n hn ↦ ?_)
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hn ⊢
      by_contra h0
      exact h1 (by simpa [h0] using hn)

/-- The category `CountableFinSet` (`Set_c^f`) does not admit all pullbacks: the cospan of
`natToFin2FinMap` with itself has no pullback. -/
theorem erratum2_countableFinSet_no_pullback :
    ¬ Limits.HasPullback natToFin2FinMap natToFin2FinMap := by
  intro hpb
  have hcomp_apply : ∀ {A B C : CountableFinSet.{0}} (f : A ⟶ B) (g : B ⟶ C) (a : A.carrier),
      (f ≫ g) a = g (f a) := fun f g a ↦ PremeasurableHom.comp_apply f g a
  let P : CountableFinSet.{0} := Limits.pullback natToFin2FinMap natToFin2FinMap
  let p₁ : P ⟶ ⟨ℕ, inferInstance⟩ := Limits.pullback.fst natToFin2FinMap natToFin2FinMap
  let p₂ : P ⟶ ⟨ℕ, inferInstance⟩ := Limits.pullback.snd natToFin2FinMap natToFin2FinMap
  let T : CountableFinSet.{0} := ⟨PUnit, inferInstance⟩
  let constNat : ℕ → (T ⟶ ⟨ℕ, inferInstance⟩) := fun m ↦
    ⟨fun _ ↦ m, fun _ ↦ mem_cofiniteAlgebra_iff.mpr (Or.inl (Set.toFinite _))⟩
  have hsq : ∀ a b : ℕ, a ≠ 0 → b ≠ 0 →
      constNat a ≫ natToFin2FinMap = constNat b ≫ natToFin2FinMap := fun a b ha hb ↦ by
    apply PremeasurableHom.ext
    intro x
    have h1 := hcomp_apply (constNat a) natToFin2FinMap x
    have h2 := hcomp_apply (constNat b) natToFin2FinMap x
    refine h1.trans (Eq.trans ?_ h2.symm)
    change (if a = 0 then (0 : Fin 2) else 1) = if b = 0 then 0 else 1
    simp [ha, hb]
  let x : ℕ → P.carrier := fun n ↦
    (Limits.pullback.lift (constNat 1) (constNat (n + 1))
      (hsq 1 (n + 1) (by omega) (by omega))) PUnit.unit
  let y : ℕ → P.carrier := fun n ↦
    (Limits.pullback.lift (constNat 2) (constNat (n + 1))
      (hsq 2 (n + 1) (by omega) (by omega))) PUnit.unit
  have hx₁ : ∀ n, p₁ (x n) = 1 := fun n ↦ by
    have h := Limits.pullback.lift_fst (constNat 1) (constNat (n + 1))
      (hsq 1 (n + 1) (by omega) (by omega))
    have h' := congrArg (fun f : T ⟶ ⟨ℕ, inferInstance⟩ ↦ f PUnit.unit) h
    have h'' := (hcomp_apply (Limits.pullback.lift (constNat 1) (constNat (n + 1))
      (hsq 1 (n + 1) (by omega) (by omega))) p₁ PUnit.unit).symm.trans h'
    exact h''
  have hx₂ : ∀ n, p₂ (x n) = n + 1 := fun n ↦ by
    have h := Limits.pullback.lift_snd (constNat 1) (constNat (n + 1))
      (hsq 1 (n + 1) (by omega) (by omega))
    have h' := congrArg (fun f : T ⟶ ⟨ℕ, inferInstance⟩ ↦ f PUnit.unit) h
    have h'' := (hcomp_apply (Limits.pullback.lift (constNat 1) (constNat (n + 1))
      (hsq 1 (n + 1) (by omega) (by omega))) p₂ PUnit.unit).symm.trans h'
    exact h''
  have hy₁ : ∀ n, p₁ (y n) = 2 := fun n ↦ by
    have h := Limits.pullback.lift_fst (constNat 2) (constNat (n + 1))
      (hsq 2 (n + 1) (by omega) (by omega))
    have h' := congrArg (fun f : T ⟶ ⟨ℕ, inferInstance⟩ ↦ f PUnit.unit) h
    have h'' := (hcomp_apply (Limits.pullback.lift (constNat 2) (constNat (n + 1))
      (hsq 2 (n + 1) (by omega) (by omega))) p₁ PUnit.unit).symm.trans h'
    exact h''
  have hy₂ : ∀ n, p₂ (y n) = n + 1 := fun n ↦ by
    have h := Limits.pullback.lift_snd (constNat 2) (constNat (n + 1))
      (hsq 2 (n + 1) (by omega) (by omega))
    have h' := congrArg (fun f : T ⟶ ⟨ℕ, inferInstance⟩ ↦ f PUnit.unit) h
    have h'' := (hcomp_apply (Limits.pullback.lift (constNat 2) (constNat (n + 1))
      (hsq 2 (n + 1) (by omega) (by omega))) p₂ PUnit.unit).symm.trans h'
    exact h''
  have hx_inj : Injective x := fun n₁ n₂ h ↦ by
    have h2 : n₁ + 1 = n₂ + 1 := (hx₂ n₁).symm.trans ((congrArg p₂ h).trans (hx₂ n₂))
    omega
  have hy_inj : Injective y := fun n₁ n₂ h ↦ by
    have h2 : n₁ + 1 = n₂ + 1 := (hy₂ n₁).symm.trans ((congrArg p₂ h).trans (hy₂ n₂))
    omega
  have hpre_inf : (p₁.toFun ⁻¹' {(1 : ℕ)}).Infinite :=
    (Set.infinite_range_of_injective hx_inj).mono (by
      rintro _ ⟨n, rfl⟩
      exact hx₁ n)
  have hcompl_inf : (p₁.toFun ⁻¹' {(1 : ℕ)})ᶜ.Infinite :=
    (Set.infinite_range_of_injective hy_inj).mono (by
      rintro _ ⟨n, rfl⟩ hmem
      have h1 : p₁ (y n) = 1 := hmem
      have h2 : (2 : ℕ) = 1 := (hy₁ n).symm.trans h1
      omega)
  rcases mem_cofiniteAlgebra_iff.mp (p₁.preimage_mem (singleton_mem_cofiniteAlgebra 1)) with h | h
  · exact hpre_inf h
  · exact hcompl_inf h

/-- The total constant finite partial map `ℕ →. PUnit` in `CountablePartFinSet`. -/
def natToUnitPartFinMap :
    (⟨ℕ, inferInstance⟩ : CountablePartFinSet.{0}) ⟶ ⟨PUnit, inferInstance⟩ where
  toFun (_ : ℕ) : Part PUnit := Part.some PUnit.unit
  preimage_mem {S} _ := by
    let S' : Set PUnit := S
    change PFun.preimage (fun _ : ℕ ↦ Part.some PUnit.unit) S' ∈ cofiniteAlgebra ℕ
    rw [mem_cofiniteAlgebra_iff]
    by_cases h : PUnit.unit ∈ S'
    · refine Or.inr ?_
      have heq : PFun.preimage (fun _ : ℕ ↦ Part.some PUnit.unit) S' = Set.univ := by
        ext n
        exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨PUnit.unit, h, Part.mem_some _⟩⟩
      rw [heq, Set.compl_univ]
      exact Set.finite_empty
    · refine Or.inl ?_
      have heq : PFun.preimage (fun _ : ℕ ↦ Part.some PUnit.unit) S' = ∅ := by
        ext n
        exact ⟨fun ⟨u, huS, _⟩ ↦ h (by cases u; exact huS), False.elim⟩
      rw [heq]
      exact Set.finite_empty

/-- The category `CountablePartFinSet` (`Part_c^f`) does not admit all pullbacks: the cospan of
`natToUnitPartFinMap` with itself has no pullback. -/
theorem erratum2_countablePartFinSet_no_pullback :
    ¬ Limits.HasPullback natToUnitPartFinMap natToUnitPartFinMap := by
  intro hpb
  let P : CountablePartFinSet.{0} := Limits.pullback natToUnitPartFinMap natToUnitPartFinMap
  let p₁ : P ⟶ ⟨ℕ, inferInstance⟩ := Limits.pullback.fst natToUnitPartFinMap natToUnitPartFinMap
  let p₂ : P ⟶ ⟨ℕ, inferInstance⟩ := Limits.pullback.snd natToUnitPartFinMap natToUnitPartFinMap
  let T : CountablePartFinSet.{0} := ⟨PUnit, inferInstance⟩
  let constPartNat : ℕ → (T ⟶ ⟨ℕ, inferInstance⟩) := fun m ↦
    ⟨fun _ ↦ Part.some m, fun _ ↦ mem_cofiniteAlgebra_iff.mpr (Or.inl (Set.toFinite _))⟩
  have hsq : ∀ a b : ℕ,
      constPartNat a ≫ natToUnitPartFinMap = constPartNat b ≫ natToUnitPartFinMap := fun a b ↦ by
    apply PartPreMbleHom.ext
    intro x u
    change u ∈ (PartPreMbleHom.comp (constPartNat a) natToUnitPartFinMap).toFun x ↔
      u ∈ (PartPreMbleHom.comp (constPartNat b) natToUnitPartFinMap).toFun x
    rw [PartPreMbleHom.mem_comp_iff, PartPreMbleHom.mem_comp_iff]
    simp only [constPartNat, natToUnitPartFinMap]
    exact ⟨fun ⟨_, _, hu⟩ ↦ ⟨b, Part.mem_some b, hu⟩, fun ⟨_, _, hu⟩ ↦ ⟨a, Part.mem_some a, hu⟩⟩
  have hex : ∀ a n : ℕ, ∃ z : P.carrier, a ∈ p₁.toFun z ∧ n ∈ p₂.toFun z := fun a n ↦ by
    let u : T ⟶ P := Limits.pullback.lift (constPartNat a) (constPartNat n) (hsq a n)
    have hu₁ : u ≫ p₁ = constPartNat a :=
      Limits.pullback.lift_fst (constPartNat a) (constPartNat n) (hsq a n)
    have hu₂ : u ≫ p₂ = constPartNat n :=
      Limits.pullback.lift_snd (constPartNat a) (constPartNat n) (hsq a n)
    have ha : a ∈ (u.comp p₁).toFun PUnit.unit := by
      change a ∈ (u ≫ p₁).toFun PUnit.unit
      rw [hu₁]
      exact Part.mem_some a
    have hn : n ∈ (u.comp p₂).toFun PUnit.unit := by
      change n ∈ (u ≫ p₂).toFun PUnit.unit
      rw [hu₂]
      exact Part.mem_some n
    obtain ⟨z₁, hz₁, hza⟩ := (PartPreMbleHom.mem_comp_iff u p₁ PUnit.unit a).mp ha
    obtain ⟨z₂, hz₂, hzn⟩ := (PartPreMbleHom.mem_comp_iff u p₂ PUnit.unit n).mp hn
    have hzeq : z₁ = z₂ := Part.mem_unique hz₁ hz₂
    exact ⟨z₁, hza, hzeq ▸ hzn⟩
  choose x hx₁ hx₂ using fun n ↦ hex 0 n
  choose y hy₁ hy₂ using fun n ↦ hex 1 n
  have hx_inj : Injective x := fun n₁ n₂ h ↦ Part.mem_unique (hx₂ n₁) (h ▸ hx₂ n₂)
  have hy_inj : Injective y := fun n₁ n₂ h ↦ Part.mem_unique (hy₂ n₁) (h ▸ hy₂ n₂)
  have hpre_inf : (p₁.toFun.preimage {(0 : ℕ)}).Infinite :=
    (Set.infinite_range_of_injective hx_inj).mono (by
      rintro _ ⟨n, rfl⟩
      exact ⟨(0 : ℕ), rfl, hx₁ n⟩)
  have hcompl_inf : (p₁.toFun.preimage {(0 : ℕ)})ᶜ.Infinite :=
    (Set.infinite_range_of_injective hy_inj).mono (by
      rintro _ ⟨n, rfl⟩ hmem
      obtain ⟨m, hm, hym⟩ := hmem
      let m' : ℕ := m
      have hm0 : m' = (0 : ℕ) := hm
      have hym' : m' ∈ p₁.toFun (y n) := hym
      have h01 : (0 : ℕ) = 1 := Part.mem_unique (hm0 ▸ hym') (hy₁ n)
      omega)
  rcases mem_cofiniteAlgebra_iff.mp (p₁.preimage_mem (singleton_mem_cofiniteAlgebra 0)) with h | h
  · exact hpre_inf h
  · exact hcompl_inf h

end Erratum2

/-! ### Erratum 3: `partG` Fails Empty Meets on `Σ` and `[F_ℬ, G]^Σ → [F_ℬ, G]^∅` Has No Adjoint -/

section Erratum3

/-- `partG` does not preserve empty meets on injective partial maps: the unique empty partial map
`∅ ⇀ 1` lies in `Σ` and maps `sInf ∅ = ⊤` to `0 ≠ ⊤`. -/
theorem erratum3_partG_not_preservesInfOn_inj :
    ¬ PreservesInfOn partG.{0} injPartMorphism := by
  intro hInf
  let A : CountablePartPreMble.{0} := CountablePartPreMble.ofCofinite PEmpty.{1}
  let B : CountablePartPreMble.{0} := CountablePartPreMble.ofCofinite PUnit.{1}
  let f : A ⟶ B :=
    ⟨fun a ↦ PEmpty.elim a, fun _ ↦ mem_cofiniteAlgebra_iff.mpr (Or.inl (Set.toFinite _))⟩
  have hf : injPartMorphism f := (injPartMorphism_iff f).mpr fun a _ _ _ _ ↦ PEmpty.elim a
  have hglb : IsGLB (partG.map f '' (∅ : Set (partG.obj A))) (partG.map f (⊤ : partG.obj A)) :=
    hInf.map_isGLB hf ∅ (⊤ : partG.obj A) isGLB_empty
  rw [Set.image_empty] at hglb
  have htop : partG.map f (⊤ : partG.obj A) = (⊤ : partG.obj B) :=
    hglb.unique isGLB_empty
  have hval : (partG.map f (⊤ : partG.obj A)) PUnit.unit = (⊤ : ℝ≥0∞) := congrFun htop PUnit.unit
  have hempty : IsEmpty { a : A.carrier // PUnit.unit ∈ f.toFun a } :=
    ⟨fun a ↦ PEmpty.elim a.1⟩
  have hzero : (partG.map f (⊤ : partG.obj A)) PUnit.unit = 0 := tsum_empty
  exact ENNReal.zero_ne_top (hzero.symm.trans hval)

/-- Forgetful inclusion `[F_ℬ, G]^Σ → [F_ℬ, G]^∅` of general transformations. -/
def sigmaInclEmpty (X : PremeasurableSpace.{u}) :
    SigmaTrans (partF X).toStrictPseudofunctor partG injPartMorphism →o
      SigmaTrans (partF X).toStrictPseudofunctor partG (MorphismSet.empty _) where
  toFun τ := ⟨τ.app, fun hf ↦ False.elim hf⟩
  monotone' _ _ h := h

/-- Forgetful inclusion `[F_ℬ, G]_c^Σ → [F_ℬ, G]_c^∅` of colax transformations. -/
def colaxSigmaInclEmpty (X : PremeasurableSpace.{u}) :
    ColaxSigmaTrans (partF X).toStrictPseudofunctor partG injPartMorphism →o
      ColaxSigmaTrans (partF X).toStrictPseudofunctor partG (MorphismSet.empty _) where
  toFun σ := ⟨⟨σ.app, fun hf ↦ False.elim hf⟩, σ.colax⟩
  monotone' _ _ h := h

/-- Neither the general nor the colax forgetful inclusion from `Σ`-transformations to
`∅`-transformations admits a left adjoint for `partF X` and `partG`. -/
theorem erratum3_sigmaIncl_no_leftAdjoint (X : PremeasurableSpace.{u}) :
    (¬ ∃ L, GaloisConnection L (sigmaInclEmpty X)) ∧
    (¬ ∃ L, GaloisConnection L (colaxSigmaInclEmpty X)) := by
  let topColax : ColaxSigmaTrans (partF X).toStrictPseudofunctor partG (MorphismSet.empty _) :=
    { app := fun A ↦
        { obj := fun _ _ ↦ (⊤ : ℝ≥0∞)
          map := fun _ ↦ homOfLE fun _ ↦ le_rfl
          map_id := fun _ ↦ rfl
          map_comp := fun _ _ ↦ rfl }
      strict_mem := fun hf ↦ False.elim hf
      colax := fun _ _ _ ↦ le_top }
  let topSigma : SigmaTrans (partF X).toStrictPseudofunctor partG (MorphismSet.empty _) :=
    ColaxSigmaTrans.forget topColax
  refine ⟨?_, ?_⟩
  · rintro ⟨L, hgc⟩
    have hle : topSigma ≤ sigmaInclEmpty X (L topSigma) := (hgc topSigma (L topSigma)).mp le_rfl
    have hpt : (⊤ : ℝ≥0∞) ≤
        (((L topSigma).app onePartObj).obj
          (partResOne (X := X) ∅ X.isSetAlgebra.empty_mem)) ⟨PUnit.unit⟩ := by
      have h1 := hle onePartObj (partResOne (X := X) ∅ X.isSetAlgebra.empty_mem) ⟨PUnit.unit⟩
      have htop_eq : (topSigma.app onePartObj).obj
          (partResOne (X := X) ∅ X.isSetAlgebra.empty_mem) ⟨PUnit.unit⟩ = (⊤ : ℝ≥0∞) :=
        congrFun (ColaxSigmaTrans.forget_app_obj topColax onePartObj
          (partResOne (X := X) ∅ X.isSetAlgebra.empty_mem)) ⟨PUnit.unit⟩
      exact htop_eq ▸ h1
    have h0 : (((L topSigma).app onePartObj).obj
        (partResOne (X := X) ∅ X.isSetAlgebra.empty_mem)) ⟨PUnit.unit⟩ = 0 :=
      empty_of_sigmaTrans (X := X.carrier) (ℬ := X.sets) (hℬ := X.isSetAlgebra) (L topSigma)
    rw [h0] at hpt
    exact ENNReal.zero_ne_top (le_antisymm zero_le hpt)
  · rintro ⟨L, hgc⟩
    have hle : topColax ≤ colaxSigmaInclEmpty X (L topColax) :=
      (hgc topColax (L topColax)).mp le_rfl
    have hpt : (⊤ : ℝ≥0∞) ≤
        (((L topColax).app onePartObj).obj
          (partResOne (X := X) ∅ X.isSetAlgebra.empty_mem)) ⟨PUnit.unit⟩ :=
      hle onePartObj (partResOne (X := X) ∅ X.isSetAlgebra.empty_mem) ⟨PUnit.unit⟩
    have h0 : (((L topColax).app onePartObj).obj
        (partResOne (X := X) ∅ X.isSetAlgebra.empty_mem)) ⟨PUnit.unit⟩ = 0 :=
      empty_of_sigmaTrans (X := X.carrier) (ℬ := X.sets) (hℬ := X.isSetAlgebra)
        (L topColax).toSigmaTrans
    rw [h0] at hpt
    exact ENNReal.zero_ne_top (le_antisymm zero_le hpt)

end Erratum3

/-! ### Erratum 4: `(partF X).map f` Has No Left Adjoint for Non-Surjective `f ∈ Σ` -/

section Erratum4

/-- The unique injective finite partial map from the empty object to `onePartObj`. -/
def emptyToOnePart :
    CountablePartPreMble.ofCofinite (ULift.{u, 0} PEmpty.{1}) ⟶ onePartObj.{u} where
  toFun a := PEmpty.elim a.down
  preimage_mem _ := mem_cofiniteAlgebra_iff.mpr (Or.inl (Set.toFinite _))

/-- For any nonempty premeasurable space `X`, the injective partial map `emptyToOnePart` lies in
`Σ`, yet `(partF X).map emptyToOnePart` admits neither a Galois-connection left adjoint nor a
categorical left adjoint. -/
theorem erratum4_partF_no_leftAdjoint_of_inj (X : PremeasurableSpace.{u}) [Nonempty X.carrier] :
    injPartMorphism emptyToOnePart.{u} ∧
    (¬ ∃ L : (partF X).obj onePartObj.{u} →o
        (partF X).obj (CountablePartPreMble.ofCofinite (ULift.{u, 0} PEmpty.{1})),
      GaloisConnection L ((partF X).map emptyToOnePart.{u})) ∧
    (¬ ∃ L : (partF X).toStrictPseudofunctor.obj onePartObj.{u} ⥤
        (partF X).toStrictPseudofunctor.obj
          (CountablePartPreMble.ofCofinite (ULift.{u, 0} PEmpty.{1})),
      Nonempty (L ⊣ ((partF X).toStrictPseudofunctor.map emptyToOnePart.{u}).toFunctor)) := by
  have hno : ∀ y : (partF X).obj (CountablePartPreMble.ofCofinite (ULift.{u, 0} PEmpty.{1})),
      ¬ partResOne (X := X) Set.univ X.isSetAlgebra.univ_mem ≤
        (partF X).map emptyToOnePart.{u} y := by
    intro y hle
    obtain ⟨x₀⟩ := ‹Nonempty X.carrier›
    have hmem : (⟨PUnit.unit⟩ : onePartObj.{u}.carrier) ∈
        (partResOne (X := X) Set.univ X.isSetAlgebra.univ_mem).toFun x₀ :=
      (mem_partResOne_iff Set.univ X.isSetAlgebra.univ_mem x₀ ⟨PUnit.unit⟩).mpr trivial
    have hcomp : (⟨PUnit.unit⟩ : onePartObj.{u}.carrier) ∈ (y.comp emptyToOnePart.{u}).toFun x₀ :=
      (PartPreMbleHom.le_iff.mp hle) x₀ ⟨PUnit.unit⟩ hmem
    obtain ⟨a, _, _⟩ := (PartPreMbleHom.mem_comp_iff y emptyToOnePart.{u} x₀ ⟨PUnit.unit⟩).mp hcomp
    exact PEmpty.elim a.down
  refine ⟨(injPartMorphism_iff emptyToOnePart.{u}).mpr fun a _ _ _ _ ↦ PEmpty.elim a.down, ?_, ?_⟩
  · rintro ⟨L, hgc⟩
    let xU : (partF X).obj onePartObj.{u} := partResOne (X := X) Set.univ X.isSetAlgebra.univ_mem
    exact hno (L xU) ((hgc xU (L xU)).mp le_rfl)
  · rintro ⟨L, ⟨adj⟩⟩
    let xU : (partF X).obj onePartObj.{u} := partResOne (X := X) Set.univ X.isSetAlgebra.univ_mem
    exact hno (L.obj xU) (leOfHom (adj.unit.app xU))

end Erratum4

/-! ### Erratum 5: A Finite Premeasure on `(ℚ, ℬ_ℚ)` Has No Left Carathéodory Extension -/

section Erratum5

/-- The algebra of subsets of `ℚ` generated by half-open rational intervals `(a, b]`. -/
def ratIntervalAlg : Set (Set ℚ) :=
  MeasureTheory.generateSetAlgebra { s : Set ℚ | ∃ a b : ℚ, s = Set.Ioc a b }

/-- `ratIntervalAlg` is a set algebra on `ℚ`. -/
lemma isSetAlgebra_ratIntervalAlg : MeasureTheory.IsSetAlgebra ratIntervalAlg :=
  MeasureTheory.isSetAlgebra_generateSetAlgebra

private lemma ratIntervalAlg_exists_finset_breakpoints {B : Set ℚ} (hB : B ∈ ratIntervalAlg) :
    ∃ F : Finset ℚ, ∀ q₁ q₂ : ℚ, (∀ x ∈ F, q₁ ≤ x ↔ q₂ ≤ x) → (q₁ ∈ B ↔ q₂ ∈ B) := by
  refine MeasureTheory.generateSetAlgebra_induction
    (motive := fun s _ ↦ ∃ F : Finset ℚ, ∀ q₁ q₂ : ℚ,
      (∀ x ∈ F, q₁ ≤ x ↔ q₂ ≤ x) → (q₁ ∈ s ↔ q₂ ∈ s))
    ?_ ?_ ?_ ?_ hB
  · rintro _ ⟨a, b, rfl⟩
    refine ⟨{a, b}, fun q₁ q₂ h ↦ ?_⟩
    have ha : q₁ ≤ a ↔ q₂ ≤ a := h a (by simp)
    have hb : q₁ ≤ b ↔ q₂ ≤ b := h b (by simp)
    simp only [Set.mem_Ioc, ← not_le, ha, hb]
  · exact ⟨∅, fun _ _ _ ↦ Iff.rfl⟩
  · rintro s _ ⟨F, hF⟩
    exact ⟨F, fun q₁ q₂ h ↦ not_congr (hF q₁ q₂ h)⟩
  · rintro s t _ _ ⟨Fs, hFs⟩ ⟨Ft, hFt⟩
    classical
    refine ⟨Fs ∪ Ft, fun q₁ q₂ h ↦ ?_⟩
    exact or_congr
      (hFs q₁ q₂ fun x hx ↦ h x (Finset.mem_union_left Ft hx))
      (hFt q₁ q₂ fun x hx ↦ h x (Finset.mem_union_right Fs hx))

/-- Every nonempty set in `ratIntervalAlg` contains a point different from any given `q₀ : ℚ`. -/
lemma ratIntervalAlg_exists_ne {B : Set ℚ} (hB : B ∈ ratIntervalAlg) (hne : B.Nonempty)
    (q₀ : ℚ) : ∃ q ∈ B, q ≠ q₀ := by
  obtain ⟨q₁, hq₁⟩ := hne
  by_cases hne1 : q₁ ≠ q₀
  · exact ⟨q₁, hq₁, hne1⟩
  · push Not at hne1
    subst hne1
    obtain ⟨F, hF⟩ := ratIntervalAlg_exists_finset_breakpoints hB
    let Flt : Finset ℚ := F.filter (· < q₁)
    by_cases hlt : Flt.Nonempty
    · let m : ℚ := Flt.max' hlt
      have hm_lt : m < q₁ := (Finset.mem_filter.mp (Finset.max'_mem Flt hlt)).2
      let q : ℚ := (m + q₁) / 2
      have hmq : m < q := by dsimp only [q]; linarith
      have hqq₁ : q < q₁ := by dsimp only [q]; linarith
      refine ⟨q, (hF q q₁ ?_).mpr hq₁, ne_of_lt hqq₁⟩
      intro x hx
      constructor
      · intro hqx
        by_contra hlt'
        have hxF : x ∈ Flt := Finset.mem_filter.mpr ⟨hx, not_le.mp hlt'⟩
        have hxm : x ≤ m := Finset.le_max' Flt x hxF
        exact not_lt_of_ge hqx (lt_of_le_of_lt hxm hmq)
      · intro hq₁x
        exact le_of_lt (lt_of_lt_of_le hqq₁ hq₁x)
    · rw [Finset.not_nonempty_iff_eq_empty] at hlt
      refine ⟨q₁ - 1, (hF (q₁ - 1) q₁ ?_).mpr hq₁, by linarith⟩
      intro x hx
      have hq₁x : q₁ ≤ x := by
        by_contra hlt'
        have hxF : x ∈ Flt := Finset.mem_filter.mpr ⟨hx, not_le.mp hlt'⟩
        rw [hlt] at hxF
        exact Finset.notMem_empty x hxF
      exact ⟨fun _ ↦ hq₁x, fun _ ↦ by linarith⟩

/-- Every subset of `ℚ` is measurable in the σ-algebra generated by `ratIntervalAlg`. -/
lemma ratIntervalAlg_sigma_eq_univ (S : Set ℚ) :
    MeasurableSet[MeasurableSpace.generateFrom ratIntervalAlg] S := by
  have hsingle : ∀ q : ℚ,
      MeasurableSet[MeasurableSpace.generateFrom ratIntervalAlg] ({q} : Set ℚ) :=
    fun q ↦ by
      have heq : ({q} : Set ℚ) = ⋂ n : ℕ, Set.Ioc (q - 1 / ((n : ℚ) + 1)) q := by
        ext x
        simp only [Set.mem_singleton_iff, Set.mem_iInter, Set.mem_Ioc]
        constructor
        · rintro rfl n
          have hpos : (0 : ℚ) < 1 / ((n : ℚ) + 1) := by positivity
          exact ⟨by linarith, le_rfl⟩
        · intro h
          have hle : x ≤ q := (h 0).2
          refine le_antisymm hle ?_
          by_contra hlt
          have hpos : (0 : ℚ) < q - x := sub_pos.mpr (not_le.mp hlt)
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
          have hxn := (h n).1
          linarith
      rw [heq]
      refine MeasurableSet.iInter fun n ↦ MeasurableSpace.measurableSet_generateFrom ?_
      exact MeasureTheory.self_subset_generateSetAlgebra ⟨q - 1 / ((n : ℚ) + 1), q, rfl⟩
  have hS : S = ⋃ q : S, ({q.1} : Set ℚ) := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_singleton_iff]
    exact ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, fun ⟨⟨_, hq⟩, hx⟩ ↦ hx ▸ hq⟩
  rw [hS]
  exact MeasurableSet.iUnion fun q ↦ hsingle q.1

/-- The σ-algebra generated by `ratIntervalAlg`, viewed as a set of subsets of `ℚ`. -/
def ratSigmaAlg : Set (Set ℚ) :=
  { S : Set ℚ | MeasurableSet[MeasurableSpace.generateFrom ratIntervalAlg] S }

/-- `ratSigmaAlg` is a set algebra on `ℚ`. -/
lemma isSetAlgebra_ratSigmaAlg : MeasureTheory.IsSetAlgebra ratSigmaAlg := by
  let _ : MeasurableSpace ℚ := MeasurableSpace.generateFrom ratIntervalAlg
  refine ⟨?_, ?_, ?_⟩
  · change MeasurableSet (∅ : Set ℚ)
    exact MeasurableSet.empty
  · intro s hs
    change MeasurableSet s at hs
    change MeasurableSet sᶜ
    exact hs.compl
  · intro s t hs ht
    change MeasurableSet s at hs
    change MeasurableSet t at ht
    change MeasurableSet (s ∪ t)
    exact hs.union ht

private lemma sum_half_pow_add_half_pow (N : ℕ) :
    (∑ k ∈ Finset.range N, (1 / 2 : ℝ≥0∞) ^ (k + 1)) + (1 / 2 : ℝ≥0∞) ^ N = 1 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_assoc]
    have hhalf : (1 / 2 : ℝ≥0∞) ^ (n + 1) + (1 / 2 : ℝ≥0∞) ^ (n + 1) = (1 / 2 : ℝ≥0∞) ^ n := by
      rw [pow_succ, ← mul_add, ENNReal.add_halves, mul_one]
    rw [hhalf, ih]

private noncomputable def ratWeight (q : ℚ) : ℝ≥0∞ :=
  (1 / 2 : ℝ≥0∞) ^ (Encodable.encode q + 1)

/-- Strictly positive finite premeasure on `(ℚ, ratIntervalAlg)` induced by
`q ↦ (1 / 2) ^ (Encodable.encode q + 1)`. -/
noncomputable def ratFinPremeasure : Premeasure ℚ isSetAlgebra_ratIntervalAlg where
  toFun B := ∑' q : B.1, ratWeight q.1
  map_empty := tsum_empty
  m_iUnion B hdisj hU := by
    classical
    let U : Set ℚ := ⋃ n, (B n).1
    let e : U ≃ Σ n : ℕ, (B n).1 :=
      { toFun := fun q ↦
          let n := (Set.mem_iUnion.mp q.2).choose
          ⟨n, ⟨q.1, (Set.mem_iUnion.mp q.2).choose_spec⟩⟩
        invFun := fun s ↦ ⟨s.2.1, Set.mem_iUnion.mpr ⟨s.1, s.2.2⟩⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun ⟨n, ⟨q, hq⟩⟩ ↦ by
          have hmem : q ∈ U := Set.mem_iUnion.mpr ⟨n, hq⟩
          set m := (Set.mem_iUnion.mp hmem).choose
          have hm : q ∈ (B m).1 := (Set.mem_iUnion.mp hmem).choose_spec
          have hmn : m = n := by
            by_contra hne
            exact Set.disjoint_left.mp (hdisj hne) hm hq
          subst hmn
          rfl }
    exact (Equiv.tsum_eq e (fun s : Σ n : ℕ, (B n).1 ↦ ratWeight s.2.1)).trans
      (tsum_sigma' (fun s : Σ n : ℕ, (B n).1 ↦ ratWeight s.2.1))

/-- `ratFinPremeasure` is finite (`μ(ℚ) < ⊤`). -/
lemma ratFinPremeasure_univ_lt_top :
    ratFinPremeasure ⟨Set.univ, isSetAlgebra_ratIntervalAlg.univ_mem⟩ < ⊤ := by
  have hle1 : ratFinPremeasure ⟨Set.univ, isSetAlgebra_ratIntervalAlg.univ_mem⟩ ≤ 1 := by
    change (∑' q : (Set.univ : Set ℚ), (1 / 2 : ℝ≥0∞) ^ (Encodable.encode q.1 + 1)) ≤ 1
    have hinj : Injective (fun q : (Set.univ : Set ℚ) ↦ Encodable.encode q.1) :=
      fun _ _ h ↦ Subtype.ext (Encodable.encode_injective h)
    have hcomp :=
      tsum_comp_le_tsum_of_injective hinj (fun n : ℕ ↦ (1 / 2 : ℝ≥0∞) ^ (n + 1))
    refine hcomp.trans ?_
    refine ENNReal.tsum_le_of_sum_range_le fun N ↦ ?_
    exact le_trans le_self_add (le_of_eq (sum_half_pow_add_half_pow N))
  exact lt_of_le_of_lt hle1 ENNReal.one_lt_top

/-- `ratFinPremeasure` is strictly positive (`0 < μ(ℚ)`). -/
lemma ratFinPremeasure_univ_pos :
    0 < ratFinPremeasure ⟨Set.univ, isSetAlgebra_ratIntervalAlg.univ_mem⟩ := by
  have h0 : (0 : ℝ≥0∞) < ratWeight 0 := by
    rw [pos_iff_ne_zero]
    exact pow_ne_zero _ (by simp)
  exact lt_of_lt_of_le h0
    (le_tsum (f := fun q : (Set.univ : Set ℚ) ↦ ratWeight q.1)
      (⟨(0 : ℚ), Set.mem_univ 0⟩ : (Set.univ : Set ℚ)))

/-- Restriction map `M(ℚ, σ(ℬ_ℚ)) → M(ℚ, ℬ_ℚ)` along the inclusion `ratIntervalAlg ⊆ ratSigmaAlg`.
-/
def restrictPremeasure :
    Premeasure ℚ isSetAlgebra_ratSigmaAlg →o Premeasure ℚ isSetAlgebra_ratIntervalAlg where
  toFun μ :=
    { toFun := fun B ↦ μ ⟨B.1, MeasurableSpace.measurableSet_generateFrom B.2⟩
      map_empty := μ.map_empty
      m_iUnion := fun B hdisj hU ↦
        μ.m_iUnion (fun n ↦ ⟨(B n).1, MeasurableSpace.measurableSet_generateFrom (B n).2⟩)
          hdisj (MeasurableSpace.measurableSet_generateFrom hU) }
  monotone' _ _ h B := h ⟨B.1, MeasurableSpace.measurableSet_generateFrom B.2⟩

/-- The strictly positive finite premeasure `ratFinPremeasure` on `(ℚ, ℬ_ℚ)` admits no left
Carathéodory extension in `M(ℚ, σ(ℬ_ℚ))`. -/
theorem erratum5_finite_premeasure_no_leftExtension :
    ¬ ∃ μ : Premeasure ℚ isSetAlgebra_ratSigmaAlg,
      IsLeftExtension restrictPremeasure ratFinPremeasure μ := by
  classical
  rintro ⟨μ, h⟩
  rw [isLeftExtension_iff] at h
  obtain ⟨hle, hmin⟩ := h
  have hsingle : ∀ q₀ : ℚ,
      μ ⟨{q₀}, ratIntervalAlg_sigma_eq_univ {q₀}⟩ = 0 := fun q₀ ↦ by
    let ν : Premeasure ℚ isSetAlgebra_ratSigmaAlg :=
      { toFun := fun S ↦ if (S.1 \ {q₀}).Nonempty then (⊤ : ℝ≥0∞) else 0
        map_empty := by simp
        m_iUnion := fun B _ hU ↦ by
          dsimp only
          split_ifs with h
          · obtain ⟨q, hqU, hqne⟩ := h
            obtain ⟨n, hqn⟩ := Set.mem_iUnion.mp hqU
            have hne : ((B n).1 \ {q₀}).Nonempty := ⟨q, hqn, hqne⟩
            exact (tsum_eq_top_of_eq_top ⟨n, by simp [hne]⟩).symm
          · symm
            rw [tsum_eq_zero_iff]
            intro n
            have hne : ¬ ((B n).1 \ {q₀}).Nonempty := fun ⟨q, hqn, hqne⟩ ↦
              h ⟨q, Set.mem_iUnion.mpr ⟨n, hqn⟩, hqne⟩
            simp [hne] }
    have hdom : ratFinPremeasure ≤ restrictPremeasure ν := fun B ↦ by
      by_cases hne : B.1.Nonempty
      · obtain ⟨q, hqB, hqne⟩ := ratIntervalAlg_exists_ne B.2 hne q₀
        have hdiff : (B.1 \ {q₀}).Nonempty := ⟨q, hqB, hqne⟩
        change ratFinPremeasure B ≤ if (B.1 \ {q₀}).Nonempty then (⊤ : ℝ≥0∞) else 0
        simp only [hdiff, ↓reduceIte]
        exact le_top
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        have hB : B = ⟨∅, isSetAlgebra_ratIntervalAlg.empty_mem⟩ := Subtype.ext hne
        rw [hB]
        exact le_trans (le_of_eq ratFinPremeasure.map_empty) zero_le
    have hμν : μ ≤ ν := hmin ν hdom
    have hle0 := hμν ⟨{q₀}, ratIntervalAlg_sigma_eq_univ {q₀}⟩
    have hν0 : ν ⟨{q₀}, ratIntervalAlg_sigma_eq_univ {q₀}⟩ = 0 := by
      change (if (({q₀} : Set ℚ) \ {q₀}).Nonempty then (⊤ : ℝ≥0∞) else 0) = 0
      simp
    rw [hν0] at hle0
    exact le_antisymm hle0 zero_le
  have huniv_eq : (⋃ q : ℚ, ({q} : Set ℚ)) = Set.univ := by
    ext q; simp
  have hdisj : Pairwise (Disjoint on fun q : ℚ ↦ ({q} : Set ℚ)) := fun q₁ q₂ hne ↦
    Set.disjoint_singleton.mpr hne
  have hμ_univ : μ ⟨Set.univ, isSetAlgebra_ratSigmaAlg.univ_mem⟩ = 0 := by
    have hm := μ.m_iUnion_countable
      (fun q : ℚ ↦ ⟨{q}, ratIntervalAlg_sigma_eq_univ {q}⟩) hdisj
      (huniv_eq ▸ isSetAlgebra_ratSigmaAlg.univ_mem)
    have hsub : (⟨Set.univ, isSetAlgebra_ratSigmaAlg.univ_mem⟩ :
        { s : Set ℚ // s ∈ ratSigmaAlg }) =
        ⟨⋃ q : ℚ, ({q} : Set ℚ), huniv_eq ▸ isSetAlgebra_ratSigmaAlg.univ_mem⟩ :=
      Subtype.ext huniv_eq.symm
    rw [hsub, hm]
    simp [hsingle]
  have hfin_le := hle ⟨Set.univ, isSetAlgebra_ratIntervalAlg.univ_mem⟩
  change ratFinPremeasure ⟨Set.univ, isSetAlgebra_ratIntervalAlg.univ_mem⟩ ≤
    μ ⟨Set.univ, isSetAlgebra_ratSigmaAlg.univ_mem⟩ at hfin_le
  rw [hμ_univ] at hfin_le
  exact not_lt_of_ge hfin_le ratFinPremeasure_univ_pos

end Erratum5

end Papers.arxiv_2210_01720
