module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arthur Azevedo de Amorim, "On Pitts'
   Relational Properties of Domains", arXiv:2207.07053, https://arxiv.org/abs/2207.07053.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import Mathlib.CategoryTheory.Products.Basic
public import Mathlib.Order.Category.OmegaCompletePartialOrder
public import Mathlib.Order.OmegaCompletePartialOrder

/-!
# CPO-Categories, Pointed Objects, and Minimal Invariants

This module formalizes the foundational domain-theoretic definitions from Section 1
(`sec:original`, `main.tex:179-231`) of Arthur Azevedo de Amorim, *"On Pitts' Relational
Properties of Domains"* (`arXiv:2207.07053`):

- `CpoCategory`: categories enriched over `ω`-complete partial orders (`OmegaCompletePartialOrder`)
  with `ω`-Scott continuous composition, together with opposite, product, and functor
  `CpoCategory` instances and concrete instances for `ωCPO`, `PointedCPO` (all continuous maps),
  and `StrictPointedCPO` (strict continuous maps).
- `CpoFunctor`: functors whose action on morphisms is `ω`-Scott continuous.
- `PointedObj` and `PointedCpoCategory`: pointed objects (`⊥` least morphism with `f ≫ ⊥ = ⊥`)
  and pointed CPO-categories (every object pointed plus a terminal object).
- `projStep`, `projChain`, and `IsMinimalInvariant`: the projection approximants
  `π_n = Φ^n(⊥)` associated with an isomorphism `i : F(D, D) ≅ D`, their idempotence and
  commutation laws (`π_j ∘ π_i = π_{min i j}`), the general inequality `ωSup π ≤ 𝟙 D`, the
  minimal invariant property `ωSup π = 𝟙 D`, and uniqueness of minimal invariants up to
  canonical isomorphism.
-/

public section

universe u v u' v'

open CategoryTheory CategoryTheory.Limits OmegaCompletePartialOrder

namespace Papers.arxiv_2207_07053

/-! ### Chain Utilities -/

section ChainUtils

variable {α : Type*} [OmegaCompletePartialOrder α]

/-- The `ωSup` of a chain equals the `ωSup` of its `1`-shifted tail. -/
theorem ωSup_shift (c : Chain α) :
    ωSup ⟨fun n ↦ c (n + 1), fun _ _ h ↦ c.monotone (Nat.add_le_add_right h 1)⟩ = ωSup c := by
  let c' : Chain α := ⟨fun n ↦ c (n + 1), fun _ _ h ↦ c.monotone (Nat.add_le_add_right h 1)⟩
  change ωSup c' = ωSup c
  apply le_antisymm
  · exact ωSup_le c' (ωSup c) fun i ↦ le_ωSup c (i + 1)
  · exact ωSup_le c (ωSup c') fun i ↦ le_trans (c.monotone (Nat.le_succ i)) (le_ωSup c' i)

/-- If a chain is eventually constant at `a`, then its `ωSup` equals `a`. -/
theorem ωSup_eq_of_eventually_const (c : Chain α) (a : α) {N : ℕ}
    (h : ∀ n, N ≤ n → c n = a) : ωSup c = a := by
  apply le_antisymm
  · refine ωSup_le _ _ fun i ↦ ?_
    calc
      c i ≤ c (max i N) := c.monotone (le_max_left i N)
      _ = a := h _ (le_max_right i N)
  · rw [← h N le_rfl]
    exact le_ωSup c N

/-- An `ω`-Scott continuous function on a product preserves `ωSup` of zipped chains. -/
private theorem ωScottContinuous_map_zip {β γ : Type*} [OmegaCompletePartialOrder β]
    [OmegaCompletePartialOrder γ] {f : α × β → γ} (hf : ωScottContinuous f)
    (c₁ : Chain α) (c₂ : Chain β) :
    f (ωSup c₁, ωSup c₂) =
      ωSup ((c₁.zip c₂).map ⟨f, hf.monotone⟩) := by
  rw [← Prod.ωSup_zip, hf.map_ωSup]

/-- Evaluating an `ω`-Scott continuous binary map on `(ωSup c₁, ωSup c₂)` equals the `ωSup` of
the diagonal chain `n ↦ f (c₁ n, c₂ n)`. -/
theorem ωSup_apply₂_eq {β γ : Type*} [OmegaCompletePartialOrder β]
    [OmegaCompletePartialOrder γ] {f : α × β → γ} (hf : ωScottContinuous f)
    (c₁ : Chain α) (c₂ : Chain β) :
    f (ωSup c₁, ωSup c₂) =
      ωSup ⟨fun n ↦ f (c₁ n, c₂ n), fun _ _ h ↦
        hf.monotone ⟨c₁.monotone h, c₂.monotone h⟩⟩ :=
  ωScottContinuous_map_zip hf c₁ c₂

end ChainUtils

/-! ### CPO-Categories and CPO-Functors -/

/-- A `CPO`-category (`main.tex:189-192`) is a category whose hom-sets carry
`OmegaCompletePartialOrder` structures such that composition is `ω`-Scott continuous. -/
class CpoCategory (C : Type u) [Category.{v} C] where
  /-- The `ω`-complete partial order on each hom-set `X ⟶ Y`. -/
  homCpo : ∀ (X Y : C), OmegaCompletePartialOrder (X ⟶ Y)
  /-- Categorical composition `(f, g) ↦ f ≫ g` is `ω`-Scott continuous. -/
  comp_continuous : ∀ {X Y Z : C},
    @ωScottContinuous ((X ⟶ Y) × (Y ⟶ Z)) (X ⟶ Z)
      (@Prod.instOmegaCompletePartialOrder _ _ (homCpo X Y) (homCpo Y Z)) (homCpo X Z)
      (fun p : (X ⟶ Y) × (Y ⟶ Z) ↦ p.1 ≫ p.2)

attribute [instance_reducible, instance] CpoCategory.homCpo

section CpoCategoryAPI

variable {C : Type u} [Category.{v} C] [CpoCategory C]

/-- Composition in a `CpoCategory` is `ω`-Scott continuous in both arguments. -/
@[fun_prop]
theorem comp_ωScottContinuous {X Y Z : C} :
    ωScottContinuous (fun p : (X ⟶ Y) × (Y ⟶ Z) ↦ p.1 ≫ p.2) :=
  CpoCategory.comp_continuous

/-- Composition in a `CpoCategory` is monotone in both arguments. -/
@[gcongr]
theorem comp_le_comp {X Y Z : C} {f₁ f₂ : X ⟶ Y} {g₁ g₂ : Y ⟶ Z}
    (hf : f₁ ≤ f₂) (hg : g₁ ≤ g₂) : f₁ ≫ g₁ ≤ f₂ ≫ g₂ :=
  comp_ωScottContinuous.monotone (a := (f₁, g₁)) (b := (f₂, g₂)) ⟨hf, hg⟩

/-- Precomposition `(· ≫ g)` is `ω`-Scott continuous. -/
@[fun_prop]
theorem comp_left_ωScottContinuous {X Y Z : C} (g : Y ⟶ Z) :
    ωScottContinuous (fun f : X ⟶ Y ↦ f ≫ g) :=
  comp_ωScottContinuous.comp
    (Prod.ωScottContinuous.prodMk ωScottContinuous.id ωScottContinuous.const)

/-- Postcomposition `(f ≫ ·)` is `ω`-Scott continuous. -/
@[fun_prop]
theorem comp_right_ωScottContinuous {X Y Z : C} (f : X ⟶ Y) :
    ωScottContinuous (fun g : Y ⟶ Z ↦ f ≫ g) :=
  comp_ωScottContinuous.comp
    (Prod.ωScottContinuous.prodMk ωScottContinuous.const ωScottContinuous.id)

/-- Precomposition preserves `ωSup` of chains. -/
theorem ωSup_comp {X Y Z : C} (c : Chain (X ⟶ Y)) (g : Y ⟶ Z) :
    ωSup c ≫ g =
      ωSup (c.map ⟨(· ≫ g), (comp_left_ωScottContinuous g).monotone⟩) :=
  (comp_left_ωScottContinuous g).map_ωSup c

/-- Postcomposition preserves `ωSup` of chains. -/
theorem comp_ωSup {X Y Z : C} (f : X ⟶ Y) (c : Chain (Y ⟶ Z)) :
    f ≫ ωSup c =
      ωSup (c.map ⟨(f ≫ ·), (comp_right_ωScottContinuous f).monotone⟩) :=
  (comp_right_ωScottContinuous f).map_ωSup c

/-- Composition of two `ωSup`s equals the `ωSup` of the diagonal composition chain. -/
theorem ωSup_comp_ωSup {X Y Z : C} (c₁ : Chain (X ⟶ Y)) (c₂ : Chain (Y ⟶ Z)) :
    ωSup c₁ ≫ ωSup c₂ =
      ωSup ⟨fun n ↦ c₁ n ≫ c₂ n, fun _ _ h ↦
        comp_le_comp (c₁.monotone h) (c₂.monotone h)⟩ :=
  ωSup_apply₂_eq comp_ωScottContinuous c₁ c₂

end CpoCategoryAPI

/-- A `CPO`-functor (`main.tex:201-203`) is a functor between `CPO`-categories whose action on
morphisms is `ω`-Scott continuous. -/
class CpoFunctor {C : Type u} [Category.{v} C] [CpoCategory C]
    {D : Type u'} [Category.{v'} D] [CpoCategory D] (F : C ⥤ D) : Prop where
  /-- The map on hom-sets is `ω`-Scott continuous. -/
  map_continuous : ∀ {X Y : C}, ωScottContinuous (F.map : (X ⟶ Y) → (F.obj X ⟶ F.obj Y))

section CpoFunctorAPI

variable {C : Type u} [Category.{v} C] [CpoCategory C]
variable {D : Type u'} [Category.{v'} D] [CpoCategory D]

/-- The action of a `CpoFunctor` on morphisms is `ω`-Scott continuous. -/
@[fun_prop]
theorem CpoFunctor.map_ωScottContinuous (F : C ⥤ D) [CpoFunctor F] {X Y : C} :
    ωScottContinuous (F.map : (X ⟶ Y) → (F.obj X ⟶ F.obj Y)) :=
  CpoFunctor.map_continuous

/-- The action of a `CpoFunctor` on morphisms is monotone. -/
@[gcongr]
theorem CpoFunctor.map_le_map (F : C ⥤ D) [CpoFunctor F] {X Y : C} {f g : X ⟶ Y}
    (h : f ≤ g) : F.map f ≤ F.map g :=
  (CpoFunctor.map_ωScottContinuous F).monotone h

/-- A `CpoFunctor` preserves `ωSup` of chains of morphisms. -/
theorem CpoFunctor.map_ωSup (F : C ⥤ D) [CpoFunctor F] {X Y : C} (c : Chain (X ⟶ Y)) :
    F.map (ωSup c) =
      ωSup (c.map ⟨F.map, (CpoFunctor.map_ωScottContinuous F).monotone⟩) :=
  (CpoFunctor.map_ωScottContinuous F).map_ωSup c

instance instCpoFunctorId : CpoFunctor (𝟭 C) where
  map_continuous := fun {_ _} ↦ ωScottContinuous.id

instance instCpoFunctorComp {E : Type*} [Category* E] [CpoCategory E]
    (F : C ⥤ D) (G : D ⥤ E) [CpoFunctor F] [CpoFunctor G] :
    CpoFunctor (F ⋙ G) where
  map_continuous := fun {_ _} ↦
    (CpoFunctor.map_ωScottContinuous G).comp (CpoFunctor.map_ωScottContinuous F)

end CpoFunctorAPI

/-! ### Opposite, Product, and Functor CPO-Categories -/

section CpoCategoryConstructions

/-- Auxiliary `OmegaCompletePartialOrder` on morphisms of `Cᵒᵖ` inherited from `C`. -/
@[expose, instance_reducible]
def opHomCpo {C : Type u} [Category.{v} C] [CpoCategory C] (X Y : Cᵒᵖ) :
    OmegaCompletePartialOrder (X ⟶ Y) :=
  let _ : PartialOrder (X ⟶ Y) :=
    PartialOrder.lift Quiver.Hom.unop (fun _ _ h ↦ Quiver.Hom.unop_inj h)
  OmegaCompletePartialOrder.lift
    ⟨Quiver.Hom.unop, fun _ _ h ↦ h⟩
    (fun c ↦ (ωSup (c.map ⟨Quiver.Hom.unop, fun _ _ h ↦ h⟩)).op)
    (fun _ _ h ↦ h)
    (fun _ ↦ rfl)

/-- The opposite of a `CPO`-category inherits the `ω`-CPO structure on hom-sets
(`main.tex:199-201`). -/
instance instCpoCategoryOp (C : Type u) [Category.{v} C] [CpoCategory C] :
    CpoCategory Cᵒᵖ where
  homCpo X Y := opHomCpo X Y
  comp_continuous := fun {X Y Z} ↦ by
    let _ := opHomCpo X Y
    let _ := opHomCpo Y Z
    let _ := opHomCpo X Z
    refine ωScottContinuous.of_monotone_map_ωSup ⟨?_, ?_⟩
    · intro p q hpq
      exact comp_le_comp hpq.2 hpq.1
    · intro c
      apply Quiver.Hom.unop_inj
      change (ωSup (c.map OrderHom.snd)).unop ≫ (ωSup (c.map OrderHom.fst)).unop =
        ωSup ((c.map _).map ⟨Quiver.Hom.unop, fun _ _ h ↦ h⟩)
      have h1 : (ωSup (c.map OrderHom.snd)).unop =
          ωSup (c.map ⟨fun p ↦ p.2.unop, fun _ _ h ↦ h.2⟩) := rfl
      have h2 : (ωSup (c.map OrderHom.fst)).unop =
          ωSup (c.map ⟨fun p ↦ p.1.unop, fun _ _ h ↦ h.1⟩) := rfl
      rw [h1, h2, ωSup_comp_ωSup]
      rfl

/-- In `Cᵒᵖ`, `f ≤ g` holds iff `f.unop ≤ g.unop`. -/
theorem op_le_iff {C : Type u} [Category.{v} C] [CpoCategory C]
    {X Y : Cᵒᵖ} {f g : X ⟶ Y} : f ≤ g ↔ f.unop ≤ g.unop :=
  Iff.rfl

/-- Applying `Quiver.Hom.op` is `ω`-Scott continuous. -/
@[fun_prop]
theorem op_ωScottContinuous {C : Type u} [Category.{v} C] [CpoCategory C] {X Y : C} :
    ωScottContinuous (Quiver.Hom.op : (X ⟶ Y) → (Opposite.op Y ⟶ Opposite.op X)) := by
  refine ωScottContinuous.of_monotone_map_ωSup ⟨fun _ _ h ↦ h, fun c ↦ ?_⟩
  apply Quiver.Hom.unop_inj
  rfl

/-- The product of two `CPO`-categories is a `CPO`-category with componentwise ordering
(`main.tex:192`). -/
instance instCpoCategoryProd (C : Type u) [Category.{v} C] [CpoCategory C]
    (D : Type u') [Category.{v'} D] [CpoCategory D] :
    CpoCategory (C × D) where
  homCpo X Y := Prod.instOmegaCompletePartialOrder
  comp_continuous := fun {X Y Z} ↦ by
    let _ : OmegaCompletePartialOrder (X ⟶ Y) := Prod.instOmegaCompletePartialOrder
    let _ : OmegaCompletePartialOrder (Y ⟶ Z) := Prod.instOmegaCompletePartialOrder
    let _ : OmegaCompletePartialOrder (X ⟶ Z) := Prod.instOmegaCompletePartialOrder
    have h1 : ωScottContinuous (fun p : (X ⟶ Y) × (Y ⟶ Z) ↦ p.1.1 ≫ p.2.1) :=
      comp_ωScottContinuous.comp
        (Prod.ωScottContinuous.prodMk
          (Prod.ωScottContinuous_fst.comp Prod.ωScottContinuous_fst)
          (Prod.ωScottContinuous_fst.comp Prod.ωScottContinuous_snd))
    have h2 : ωScottContinuous (fun p : (X ⟶ Y) × (Y ⟶ Z) ↦ p.1.2 ≫ p.2.2) :=
      comp_ωScottContinuous.comp
        (Prod.ωScottContinuous.prodMk
          (Prod.ωScottContinuous_snd.comp Prod.ωScottContinuous_fst)
          (Prod.ωScottContinuous_snd.comp Prod.ωScottContinuous_snd))
    exact Prod.ωScottContinuous.prodMk h1 h2

/-- Auxiliary `OmegaCompletePartialOrder` on natural transformations `F ⟶ G` ordered pointwise. -/
@[expose, instance_reducible]
def functorHomCpo {I : Type u'} [Category.{v'} I] {C : Type u} [Category.{v} C] [CpoCategory C]
    (F G : I ⥤ C) : OmegaCompletePartialOrder (F ⟶ G) :=
  let _ : PartialOrder (F ⟶ G) :=
    PartialOrder.lift (fun η ↦ η.app) (fun _ _ h ↦ NatTrans.ext h)
  OmegaCompletePartialOrder.lift
    ⟨fun η ↦ η.app, fun _ _ h ↦ h⟩
    (fun c ↦
      { app := fun i ↦ ωSup (c.map ⟨fun η ↦ η.app i, fun _ _ h ↦ h i⟩)
        naturality := fun {i j} u ↦ by
          rw [comp_ωSup, ωSup_comp]
          congr 1
          ext n
          exact (c n).naturality u })
    (fun _ _ h ↦ h)
    (fun _ ↦ by
      funext i
      rfl)

/-- A functor category `I ⥤ C` into a `CPO`-category is a `CPO`-category ordered pointwise
(`main.tex:194-199`). -/
instance instCpoCategoryFunctor (I : Type u') [Category.{v'} I]
    (C : Type u) [Category.{v} C] [CpoCategory C] :
    CpoCategory (I ⥤ C) where
  homCpo F G := functorHomCpo F G
  comp_continuous := fun {F G H} ↦ by
    let _ := functorHomCpo F G
    let _ := functorHomCpo G H
    let _ := functorHomCpo F H
    refine ωScottContinuous.of_monotone_map_ωSup ⟨?_, ?_⟩
    · intro p q hpq i
      exact comp_le_comp (hpq.1 i) (hpq.2 i)
    · intro c
      ext i
      change ωSup _ ≫ ωSup _ = ωSup _
      rw [ωSup_comp_ωSup]
      rfl

end CpoCategoryConstructions

/-! ### Pointed Objects and Pointed CPO-Categories -/

/-- An object `Y` of a `CPO`-category is *pointed* (`main.tex:205-207`) if every hom-set `X ⟶ Y`
has a least element `⊥` satisfying `f ≫ ⊥ = ⊥` (in mathematical notation, `⊥ ∘ f = ⊥`). -/
class PointedObj {C : Type u} [Category.{v} C] [CpoCategory C] (Y : C) where
  /-- Each hom-set into `Y` has a least element `⊥`. -/
  homBot : ∀ (X : C), OrderBot (X ⟶ Y)
  /-- Precomposing the least morphism into `Y` with any morphism yields the least morphism. -/
  comp_bot : ∀ {W X : C} (f : W ⟶ X),
    f ≫ (homBot X).bot = (homBot W).bot

attribute [instance_reducible, instance] PointedObj.homBot

section PointedObjAPI

variable {C : Type u} [Category.{v} C] [CpoCategory C]

/-- Precomposing `⊥ : X ⟶ Y` with `f : W ⟶ X` gives `⊥ : W ⟶ Y`. -/
@[simp]
theorem comp_bot_eq {W X Y : C} [PointedObj Y] (f : W ⟶ X) :
    f ≫ (⊥ : X ⟶ Y) = ⊥ :=
  PointedObj.comp_bot f

/-- Postcomposing `⊥` with any morphism below the identity stays `⊥`. -/
theorem bot_comp_eq_of_le_id {X Y : C} [PointedObj Y] {q : Y ⟶ Y} (hq : q ≤ 𝟙 Y) :
    (⊥ : X ⟶ Y) ≫ q = ⊥ :=
  le_antisymm
    (calc
      (⊥ : X ⟶ Y) ≫ q ≤ ⊥ ≫ 𝟙 Y := comp_le_comp le_rfl hq
      _ = ⊥ := Category.comp_id _)
    bot_le

/-- Postcomposing `⊥` with an isomorphism gives `⊥` (`main.tex:735`). -/
theorem bot_comp_iso_hom {W X Y : C} [PointedObj X] [PointedObj Y] (e : X ≅ Y) :
    (⊥ : W ⟶ X) ≫ e.hom = ⊥ := by
  apply le_antisymm _ bot_le
  calc
    (⊥ : W ⟶ X) ≫ e.hom ≤ ((⊥ : W ⟶ Y) ≫ e.inv) ≫ e.hom :=
      comp_le_comp bot_le le_rfl
    _ = ⊥ := by rw [Category.assoc, e.inv_hom_id, Category.comp_id]

/-- Every terminal object in a `CPO`-category is pointed (`main.tex:208-209`). -/
@[instance_reducible]
def pointedObjOfIsTerminal {T : C} (hT : IsTerminal T) : PointedObj T where
  homBot X :=
    { bot := hT.from X
      bot_le := fun f ↦ le_of_eq (hT.hom_ext (hT.from X) f) }
  comp_bot _ := hT.hom_ext _ _

end PointedObjAPI

/-- A `CPO`-category is *pointed* (`main.tex:209-212`) if every object is pointed and it has a
terminal object `1`. -/
class PointedCpoCategory (C : Type u) [Category.{v} C] extends
    CpoCategory C, HasTerminal C where
  /-- Every object of `C` is pointed. -/
  pointedObj : ∀ (Y : C), PointedObj Y

attribute [instance_reducible, instance] PointedCpoCategory.pointedObj

/-- In a pointed `CPO`-category, every bottom morphism factors through the terminal object
(`main.tex:211-212`). -/
theorem bot_eq_terminal_from_comp_bot {C : Type u} [Category.{v} C] [PointedCpoCategory C]
    (X Y : C) : (⊥ : X ⟶ Y) = terminal.from X ≫ (⊥ : ⊤_ C ⟶ Y) :=
  (comp_bot_eq (terminal.from X)).symm

/-! ### Concrete CPO-Categories: `ωCPO`, `PointedCPO`, and `StrictPointedCPO` -/

/-- Composition of `ω`-Scott continuous functions `(f, g) ↦ g.comp f` is `ω`-Scott continuous. -/
theorem continuousHom_comp_ωScottContinuous {α β γ : Type*}
    [OmegaCompletePartialOrder α] [OmegaCompletePartialOrder β] [OmegaCompletePartialOrder γ] :
    ωScottContinuous (fun p : (α →𝒄 β) × (β →𝒄 γ) ↦ p.2.comp p.1) := by
  refine ωScottContinuous.of_monotone_map_ωSup ⟨?_, ?_⟩
  · intro p q hpq x
    exact le_trans (p.2.monotone (hpq.1 x)) (hpq.2 (q.1 x))
  · intro c
    ext x
    have hpt : ωScottContinuous (fun p : (α →𝒄 β) × (β →𝒄 γ) ↦ p.2 (p.1 x)) :=
      ContinuousHom.ωScottContinuous_apply Prod.ωScottContinuous_snd
        (ContinuousHom.ωScottContinuous_apply Prod.ωScottContinuous_fst ωScottContinuous.const)
    exact hpt.map_ωSup c

/-- The category `ωCPO` of `ω`-complete partial orders and continuous functions is a
`CPO`-category (`main.tex:192-194`). -/
instance instCpoCategoryωCPO : CpoCategory ωCPO.{u} where
  homCpo X Y := inferInstanceAs (OmegaCompletePartialOrder (X →𝒄 Y))
  comp_continuous := fun {_ _ _} ↦ continuousHom_comp_ωScottContinuous

/-- The full subcategory `PointedCPO` (`CPO_⊥` as defined in `main.tex:213-216`) of pointed
`ω`-complete partial orders and all `ω`-Scott continuous functions. -/
structure PointedCPO : Type (u + 1) where
  /-- Construct a bundled pointed `ω`-CPO. -/
  of ::
  /-- The underlying carrier type. -/
  carrier : Type u
  /-- The `ω`-complete partial order on `carrier`. -/
  [str : OmegaCompletePartialOrder carrier]
  /-- The bottom element on `carrier`. -/
  [orderBot : OrderBot carrier]

namespace PointedCPO

instance instOmegaCompletePartialOrder (X : PointedCPO.{u}) :
    OmegaCompletePartialOrder X.carrier :=
  X.str

instance instOrderBot (X : PointedCPO.{u}) : OrderBot X.carrier :=
  X.orderBot

instance : CoeSort PointedCPO.{u} (Type u) :=
  ⟨PointedCPO.carrier⟩

instance : Inhabited PointedCPO.{u} :=
  ⟨of PUnit⟩

instance : LargeCategory.{u} PointedCPO.{u} where
  Hom X Y := X →𝒄 Y
  id _ := ContinuousHom.id
  comp f g := g.comp f

instance : ConcreteCategory PointedCPO.{u} (ContinuousHom · ·) where
  hom f := f
  ofHom f := f

instance : CpoCategory PointedCPO.{u} where
  homCpo X Y := inferInstanceAs (OmegaCompletePartialOrder (X →𝒄 Y))
  comp_continuous := fun {_ _ _} ↦ continuousHom_comp_ωScottContinuous

/-- The terminal object `PUnit` in `PointedCPO`. -/
def isTerminalPUnit : IsTerminal (of PUnit.{u + 1}) :=
  IsTerminal.ofUniqueHom (fun _ ↦ ContinuousHom.const PUnit.unit) fun _ f ↦
    ContinuousHom.ext f _ fun x ↦ by
      cases (f : _ →𝒄 PUnit.{u + 1}) x
      rfl

instance : HasTerminal PointedCPO.{u} :=
  let _ : ∀ Y : PointedCPO.{u}, Nonempty (Y ⟶ of PUnit.{u + 1}) :=
    fun _ ↦ ⟨ContinuousHom.const PUnit.unit⟩
  let _ : ∀ Y : PointedCPO.{u}, Subsingleton (Y ⟶ of PUnit.{u + 1}) :=
    fun _ ↦ ⟨fun f g ↦ ContinuousHom.ext f g fun x ↦ by
      cases (f : _ →𝒄 PUnit.{u + 1}) x
      cases (g : _ →𝒄 PUnit.{u + 1}) x
      rfl⟩
  hasTerminal_of_unique (of PUnit.{u + 1})

instance : PointedCpoCategory PointedCPO.{u} where
  pointedObj Y :=
    { homBot := fun _ ↦
        { bot := ContinuousHom.const (⊥ : Y)
          bot_le := fun _ _ ↦ bot_le }
      comp_bot := fun _ ↦ ContinuousHom.ext _ _ fun _ ↦ rfl }

end PointedCPO

/-- A strict continuous function between pointed `ω`-complete partial orders, preserving both
`⊥` and `ωSup`. -/
@[ext]
structure StrictContinuousHom (α : Type u) (β : Type v)
    [OmegaCompletePartialOrder α] [OrderBot α]
    [OmegaCompletePartialOrder β] [OrderBot β] extends α →𝒄 β where
  /-- Strictness: the least element `⊥` is preserved. -/
  map_bot' : toContinuousHom ⊥ = ⊥

namespace StrictContinuousHom

variable {α : Type*} {β : Type*} {γ : Type*}
variable [OmegaCompletePartialOrder α] [OrderBot α]
variable [OmegaCompletePartialOrder β] [OrderBot β]
variable [OmegaCompletePartialOrder γ] [OrderBot γ]

instance : FunLike (StrictContinuousHom α β) α β where
  coe f := f.toContinuousHom
  coe_injective f g h := by
    cases f
    cases g
    congr
    exact DFunLike.ext' h

/-- Strictness of a `StrictContinuousHom`. -/
@[simp]
theorem map_bot (f : StrictContinuousHom α β) : f ⊥ = ⊥ :=
  f.map_bot'

/-- Monotonicity of a `StrictContinuousHom`. -/
theorem monotone (f : StrictContinuousHom α β) : Monotone f :=
  f.toContinuousHom.monotone

/-- `ω`-Scott continuity of a `StrictContinuousHom`. -/
@[fun_prop]
theorem ωScottContinuous (f : StrictContinuousHom α β) :
    OmegaCompletePartialOrder.ωScottContinuous f :=
  f.toContinuousHom.ωScottContinuous

/-- Preservation of `ωSup` by a `StrictContinuousHom`. -/
theorem map_ωSup (f : StrictContinuousHom α β) (c : Chain α) :
    f (ωSup c) = ωSup (c.map f.toContinuousHom.toOrderHom) :=
  f.toContinuousHom.continuous c

/-- Identity strict continuous function. -/
@[expose]
def id : StrictContinuousHom α α where
  toContinuousHom := ContinuousHom.id
  map_bot' := rfl

/-- Evaluation of `StrictContinuousHom.id`. -/
@[simp]
theorem id_apply (x : α) : (id : StrictContinuousHom α α) x = x :=
  rfl

/-- Composition of strict continuous functions. -/
@[expose]
def comp (g : StrictContinuousHom β γ) (f : StrictContinuousHom α β) :
    StrictContinuousHom α γ where
  toContinuousHom := g.toContinuousHom.comp f.toContinuousHom
  map_bot' := by
    change g (f ⊥) = ⊥
    rw [f.map_bot, g.map_bot]

/-- Evaluation of `StrictContinuousHom.comp`. -/
@[simp]
theorem comp_apply (g : StrictContinuousHom β γ) (f : StrictContinuousHom α β) (x : α) :
    (g.comp f) x = g (f x) :=
  rfl

/-- Constant bottom strict continuous function. -/
@[expose]
def constBot : StrictContinuousHom α β where
  toContinuousHom := ContinuousHom.const ⊥
  map_bot' := rfl

/-- Evaluation of `StrictContinuousHom.constBot`. -/
@[simp]
theorem constBot_apply (x : α) : (constBot : StrictContinuousHom α β) x = ⊥ :=
  rfl

instance : PartialOrder (StrictContinuousHom α β) :=
  PartialOrder.lift (fun f : StrictContinuousHom α β ↦ f.toContinuousHom)
    (fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by cases h; rfl)

/-- The forgetful monotone map from strict continuous functions to continuous functions. -/
@[expose, simps]
def toContinuousOrderHom : StrictContinuousHom α β →o (α →𝒄 β) where
  toFun f := f.toContinuousHom
  monotone' _ _ h := h

instance : OmegaCompletePartialOrder (StrictContinuousHom α β) :=
  OmegaCompletePartialOrder.lift toContinuousOrderHom
    (fun c ↦
      { toContinuousHom := ωSup (c.map toContinuousOrderHom)
        map_bot' := by
          change ωSup _ = ⊥
          apply le_antisymm
          · exact ωSup_le _ _ fun i ↦ le_of_eq (c i).map_bot
          · exact bot_le })
    (fun _ _ h ↦ h)
    (fun _ ↦ rfl)

instance : OrderBot (StrictContinuousHom α β) where
  bot := constBot
  bot_le _ _ := bot_le

/-- Evaluation of `ωSup` on `StrictContinuousHom` is pointwise. -/
@[simp]
theorem ωSup_apply (c : Chain (StrictContinuousHom α β)) (x : α) :
    (ωSup c) x = ωSup (c.map ⟨fun f ↦ f x, fun _ _ h ↦ h x⟩) :=
  rfl

/-- Evaluation of `⊥` on `StrictContinuousHom` is `⊥`. -/
@[simp]
theorem bot_apply (x : α) : (⊥ : StrictContinuousHom α β) x = ⊥ :=
  rfl

end StrictContinuousHom

/-- The category `StrictPointedCPO` of pointed `ω`-complete partial orders and strict continuous
functions (`f ⊥ = ⊥`). This category is a pointed `CPO`-category on which pointed chain-closed
binary relations form an admissible relational structure (repairing `main.tex:292-299`). -/
structure StrictPointedCPO : Type (u + 1) where
  /-- Construct a bundled strict pointed `ω`-CPO. -/
  of ::
  /-- The underlying carrier type. -/
  carrier : Type u
  /-- The `ω`-complete partial order on `carrier`. -/
  [str : OmegaCompletePartialOrder carrier]
  /-- The bottom element on `carrier`. -/
  [orderBot : OrderBot carrier]

namespace StrictPointedCPO

instance instOmegaCompletePartialOrder (X : StrictPointedCPO.{u}) :
    OmegaCompletePartialOrder X.carrier :=
  X.str

instance instOrderBot (X : StrictPointedCPO.{u}) : OrderBot X.carrier :=
  X.orderBot

instance : CoeSort StrictPointedCPO.{u} (Type u) :=
  ⟨StrictPointedCPO.carrier⟩

instance : Inhabited StrictPointedCPO.{u} :=
  ⟨of PUnit⟩

instance : LargeCategory.{u} StrictPointedCPO.{u} where
  Hom X Y := StrictContinuousHom X Y
  id _ := StrictContinuousHom.id
  comp f g := g.comp f

instance : ConcreteCategory StrictPointedCPO.{u} (StrictContinuousHom · ·) where
  hom f := f
  ofHom f := f

instance : CpoCategory StrictPointedCPO.{u} where
  homCpo X Y := inferInstanceAs (OmegaCompletePartialOrder (StrictContinuousHom X Y))
  comp_continuous := fun {X Y Z} ↦ by
    let _ : OmegaCompletePartialOrder (X ⟶ Y) :=
      inferInstanceAs (OmegaCompletePartialOrder (StrictContinuousHom X Y))
    let _ : OmegaCompletePartialOrder (Y ⟶ Z) :=
      inferInstanceAs (OmegaCompletePartialOrder (StrictContinuousHom Y Z))
    let _ : OmegaCompletePartialOrder (X ⟶ Z) :=
      inferInstanceAs (OmegaCompletePartialOrder (StrictContinuousHom X Z))
    refine ωScottContinuous.of_monotone_map_ωSup ⟨?_, ?_⟩
    · intro p q hpq x
      let f₁ : StrictContinuousHom X Y := p.1
      let g₁ : StrictContinuousHom Y Z := p.2
      let f₂ : StrictContinuousHom X Y := q.1
      let g₂ : StrictContinuousHom Y Z := q.2
      exact le_trans (g₁.monotone (hpq.1 x)) (hpq.2 (f₂ x))
    · intro c
      apply DFunLike.ext (F := StrictContinuousHom X Z)
      intro x
      have hcomp := continuousHom_comp_ωScottContinuous.map_ωSup
        (c.map ⟨fun p ↦ (p.1.toContinuousHom, p.2.toContinuousHom),
          fun _ _ h ↦ ⟨h.1, h.2⟩⟩)
      exact DFunLike.congr_fun hcomp x

instance : HasTerminal StrictPointedCPO.{u} :=
  let _ : ∀ Y : StrictPointedCPO.{u}, Nonempty (Y ⟶ of PUnit.{u + 1}) :=
    fun _ ↦ ⟨StrictContinuousHom.constBot⟩
  let _ : ∀ Y : StrictPointedCPO.{u}, Subsingleton (Y ⟶ of PUnit.{u + 1}) :=
    fun _ ↦ ⟨fun f g ↦ DFunLike.ext (F := StrictContinuousHom _ PUnit.{u + 1}) f g fun x ↦ by
      cases (f : StrictContinuousHom _ PUnit.{u + 1}) x
      cases (g : StrictContinuousHom _ PUnit.{u + 1}) x
      rfl⟩
  hasTerminal_of_unique (of PUnit.{u + 1})

instance : PointedCpoCategory StrictPointedCPO.{u} where
  pointedObj Y :=
    { homBot := fun X ↦ inferInstanceAs (OrderBot (StrictContinuousHom X Y))
      comp_bot := fun {W _} _ ↦
        DFunLike.ext (F := StrictContinuousHom W Y) _ _ fun _ ↦ rfl }

end StrictPointedCPO

/-! ### Minimal Invariants and Projection Approximants (`main.tex:218-231`) -/

/-- The projection-update operator `Φ(π) = i ∘ F(π, π) ∘ i⁻¹` on `D ⟶ D` (`main.tex:222`),
written in diagrammatic order as `i.inv ≫ F.map (π.op, π) ≫ i.hom`. -/
def projStep {C : Type u} [Category.{v} C] (F : Cᵒᵖ × C ⥤ C)
    (D : C) (i : F.obj (Opposite.op D, D) ≅ D) (π : D ⟶ D) : D ⟶ D :=
  i.inv ≫ F.map (π.op, π) ≫ i.hom

/-- Evaluation formula for `projStep`. -/
theorem projStep_eq {C : Type u} [Category.{v} C] (F : Cᵒᵖ × C ⥤ C)
    (D : C) (i : F.obj (Opposite.op D, D) ≅ D) (π : D ⟶ D) :
    projStep F D i π = i.inv ≫ F.map (π.op, π) ≫ i.hom := by
  unfold projStep
  rfl

/-- `projStep` fixes the identity `𝟙 D`. -/
@[simp]
theorem projStep_id {C : Type u} [Category.{v} C] (F : Cᵒᵖ × C ⥤ C)
    (D : C) (i : F.obj (Opposite.op D, D) ≅ D) : projStep F D i (𝟙 D) = 𝟙 D := by
  unfold projStep
  rw [op_id]
  change i.inv ≫ F.map (𝟙 (Opposite.op D, D)) ≫ i.hom = 𝟙 D
  rw [F.map_id, Category.id_comp, i.inv_hom_id]

section MinimalInvariant

variable {C : Type u} [Category.{v} C] [CpoCategory C]
variable (F : Cᵒᵖ × C ⥤ C) [CpoFunctor F]
variable (D : C) (i : F.obj (Opposite.op D, D) ≅ D)

/-- `projStep` is `ω`-Scott continuous. -/
@[fun_prop]
theorem projStep_ωScottContinuous : ωScottContinuous (projStep F D i) := by
  unfold projStep
  have hpair : ωScottContinuous
      (fun π : D ⟶ D ↦ ((π.op, π) : (Opposite.op D, D) ⟶ (Opposite.op D, D))) :=
    Prod.ωScottContinuous.prodMk (op_ωScottContinuous (X := D) (Y := D)) ωScottContinuous.id
  have hF : ωScottContinuous (fun π : D ⟶ D ↦ F.map (π.op, π)) :=
    (CpoFunctor.map_ωScottContinuous F
      (X := (Opposite.op D, D)) (Y := (Opposite.op D, D))).comp hpair
  exact (comp_right_ωScottContinuous i.inv).comp
    ((comp_left_ωScottContinuous i.hom).comp hF)

/-- `projStep` is monotone. -/
@[gcongr]
theorem projStep_mono {π₁ π₂ : D ⟶ D} (h : π₁ ≤ π₂) :
    projStep F D i π₁ ≤ projStep F D i π₂ :=
  (projStep_ωScottContinuous F D i).monotone h

variable [PointedObj D]

/-- The increasing chain of projection approximants `π_n = Φ^n(⊥)` (`main.tex:223`). -/
def projChain : Chain (D ⟶ D) :=
  fixedPoints.iterateChain ⟨projStep F D i, (projStep_ωScottContinuous F D i).monotone⟩ ⊥ bot_le

/-- `π_0 = ⊥`. -/
@[simp]
theorem projChain_zero : projChain F D i 0 = ⊥ := by
  unfold projChain
  rfl

/-- `π_{n+1} = Φ(π_n) = i.inv ≫ F.map (π_n.op, π_n) ≫ i.hom`. -/
@[simp]
theorem projChain_succ (n : ℕ) :
    projChain F D i (n + 1) = projStep F D i (projChain F D i n) :=
  Function.iterate_succ_apply' (projStep F D i) n ⊥

/-- Every projection approximant satisfies `π_n ≤ 𝟙 D`. -/
theorem projChain_le_id (n : ℕ) : projChain F D i n ≤ 𝟙 D := by
  induction n with
  | zero =>
    rw [projChain_zero]
    exact bot_le
  | succ n ih =>
    rw [projChain_succ, ← projStep_id F D i]
    exact projStep_mono F D i ih

/-- In general, `ωSup π ≤ 𝟙 D` (`main.tex:229-230`). -/
theorem ωSup_projChain_le_id : ωSup (projChain F D i) ≤ 𝟙 D :=
  ωSup_le _ _ (projChain_le_id F D i)

/-- Simultaneous left and right absorption of projection approximants: for `m ≤ n`,
`π_m ≫ π_n = π_m` and `π_n ≫ π_m = π_m` (`main.tex:689`). -/
theorem projChain_comp_of_le_aux {m n : ℕ} (h : m ≤ n) :
    projChain F D i m ≫ projChain F D i n = projChain F D i m ∧
    projChain F D i n ≫ projChain F D i m = projChain F D i m := by
  induction m generalizing n with
  | zero =>
    rw [projChain_zero]
    constructor
    · exact bot_comp_eq_of_le_id (projChain_le_id F D i n)
    · exact comp_bot_eq _
  | succ m ih =>
    cases n with
    | zero => exact absurd h (Nat.not_succ_le_zero m)
    | succ n =>
      obtain ⟨h1, h2⟩ := ih (Nat.le_of_succ_le_succ h)
      have hstep : ∀ a b : D ⟶ D,
          projStep F D i a ≫ projStep F D i b =
            i.inv ≫ F.map ((b ≫ a).op, a ≫ b) ≫ i.hom := fun a b ↦ by
        simp only [projStep, Category.assoc]
        congr 1
        rw [i.hom_inv_id_assoc, ← Category.assoc, ← F.map_comp]
        rfl
      constructor
      · rw [projChain_succ, projChain_succ, hstep, h1, h2]
        rfl
      · rw [projChain_succ, projChain_succ, hstep, h1, h2]
        rfl

/-- For `m ≤ n`, `π_m ≫ π_n = π_m`. -/
theorem projChain_comp_of_le {m n : ℕ} (h : m ≤ n) :
    projChain F D i m ≫ projChain F D i n = projChain F D i m :=
  (projChain_comp_of_le_aux F D i h).1

/-- For `n ≤ m`, `π_m ≫ π_n = π_n`. -/
theorem projChain_comp_of_ge {m n : ℕ} (h : n ≤ m) :
    projChain F D i m ≫ projChain F D i n = projChain F D i n :=
  (projChain_comp_of_le_aux F D i h).2

/-- Projection approximants are idempotent: `π_n ≫ π_n = π_n`. -/
@[simp]
theorem projChain_idem (n : ℕ) :
    projChain F D i n ≫ projChain F D i n = projChain F D i n :=
  projChain_comp_of_le F D i le_rfl

/-- Projection approximants commute: `π_m ≫ π_n = π_n ≫ π_m`. -/
theorem projChain_comp_comm (m n : ℕ) :
    projChain F D i m ≫ projChain F D i n = projChain F D i n ≫ projChain F D i m := by
  rcases le_total m n with h | h
  · rw [projChain_comp_of_le F D i h, projChain_comp_of_ge F D i h]
  · rw [projChain_comp_of_ge F D i h, projChain_comp_of_le F D i h]

/-- The *minimal invariant property* (`main.tex:218-231`): an isomorphism `i : F(D, D) ≅ D` on a
pointed object `D` satisfies `ωSup_n π_n = 𝟙 D`. -/
def IsMinimalInvariant : Prop :=
  ωSup (projChain F D i) = 𝟙 D

/-- Characterization of `IsMinimalInvariant`. -/
theorem isMinimalInvariant_iff :
    IsMinimalInvariant F D i ↔ ωSup (projChain F D i) = 𝟙 D := by
  unfold IsMinimalInvariant
  rfl

end MinimalInvariant

/-- Unpacking `IsMinimalInvariant` yields `ωSup (projChain F D i) = 𝟙 D`. -/
theorem IsMinimalInvariant.ωSup_projChain_eq_id {C : Type u} [Category.{v} C] [CpoCategory C]
    {F : Cᵒᵖ × C ⥤ C} [CpoFunctor F] {D : C} [PointedObj D] {i : F.obj (Opposite.op D, D) ≅ D}
    (h : IsMinimalInvariant F D i) : ωSup (projChain F D i) = 𝟙 D :=
  (isMinimalInvariant_iff F D i).1 h

/-- Uniqueness of minimal invariants: any two minimal invariants `(D₁, i₁)` and `(D₂, i₂)` of the
same `CPO`-functor `F : Cᵒᵖ × C ⥤ C` are isomorphic via an isomorphism commuting with the
structure isomorphisms (`main.tex:539-541`). -/
noncomputable def minimalInvariantIso {C : Type u} [Category.{v} C] [CpoCategory C]
    (F : Cᵒᵖ × C ⥤ C) [CpoFunctor F] {D₁ D₂ : C} [PointedObj D₁] [PointedObj D₂]
    (i₁ : F.obj (Opposite.op D₁, D₁) ≅ D₁) (i₂ : F.obj (Opposite.op D₂, D₂) ≅ D₂)
    (h₁ : IsMinimalInvariant F D₁ i₁) (h₂ : IsMinimalInvariant F D₂ i₂) :
    { e : D₁ ≅ D₂ // i₁.hom ≫ e.hom = F.map (e.inv.op, e.hom) ≫ i₂.hom } := by
  let step : (D₁ ⟶ D₂) × (D₂ ⟶ D₁) → (D₁ ⟶ D₂) × (D₂ ⟶ D₁) :=
    fun p ↦ (i₁.inv ≫ F.map (p.2.op, p.1) ≫ i₂.hom, i₂.inv ≫ F.map (p.1.op, p.2) ≫ i₁.hom)
  have hstep : ωScottContinuous step := by
    have hp1 : ωScottContinuous
        (fun p : (D₁ ⟶ D₂) × (D₂ ⟶ D₁) ↦
          ((p.2.op, p.1) : (Opposite.op D₁, D₁) ⟶ (Opposite.op D₂, D₂))) :=
      Prod.ωScottContinuous.prodMk
        ((op_ωScottContinuous (X := D₂) (Y := D₁)).comp Prod.ωScottContinuous_snd)
        Prod.ωScottContinuous_fst
    have hp2 : ωScottContinuous
        (fun p : (D₁ ⟶ D₂) × (D₂ ⟶ D₁) ↦
          ((p.1.op, p.2) : (Opposite.op D₂, D₂) ⟶ (Opposite.op D₁, D₁))) :=
      Prod.ωScottContinuous.prodMk
        ((op_ωScottContinuous (X := D₁) (Y := D₂)).comp Prod.ωScottContinuous_fst)
        Prod.ωScottContinuous_snd
    have h1 : ωScottContinuous (fun p : (D₁ ⟶ D₂) × (D₂ ⟶ D₁) ↦
        i₁.inv ≫ F.map (p.2.op, p.1) ≫ i₂.hom) :=
      (comp_right_ωScottContinuous i₁.inv).comp
        ((comp_left_ωScottContinuous i₂.hom).comp
          ((CpoFunctor.map_ωScottContinuous F).comp hp1))
    have h2 : ωScottContinuous (fun p : (D₁ ⟶ D₂) × (D₂ ⟶ D₁) ↦
        i₂.inv ≫ F.map (p.1.op, p.2) ≫ i₁.hom) :=
      (comp_right_ωScottContinuous i₂.inv).comp
        ((comp_left_ωScottContinuous i₁.hom).comp
          ((CpoFunctor.map_ωScottContinuous F).comp hp2))
    exact Prod.ωScottContinuous.prodMk h1 h2
  let ch : Chain ((D₁ ⟶ D₂) × (D₂ ⟶ D₁)) :=
    fixedPoints.iterateChain ⟨step, hstep.monotone⟩ (⊥, ⊥) ⟨bot_le, bot_le⟩
  let u : D₁ ⟶ D₂ := (ωSup ch).1
  let v : D₂ ⟶ D₁ := (ωSup ch).2
  have hfix : step (u, v) = (u, v) :=
    fixedPoints.ωSup_iterate_mem_fixedPoint
      (ContinuousHom.ofFun step hstep) (⊥, ⊥) ⟨bot_le, bot_le⟩
  have huv_comp : ∀ n, (ch n).1 ≫ (ch n).2 = projChain F D₁ i₁ n ∧
      (ch n).2 ≫ (ch n).1 = projChain F D₂ i₂ n := by
    intro n
    induction n with
    | zero =>
      rw [projChain_zero, projChain_zero]
      exact ⟨comp_bot_eq _, comp_bot_eq _⟩
    | succ n ih =>
      have hsucc : ch (n + 1) = step (ch n) := Function.iterate_succ_apply' step n (⊥, ⊥)
      constructor
      · rw [hsucc, projChain_succ]
        dsimp [step, projStep]
        simp only [Category.assoc]
        congr 1
        rw [i₂.hom_inv_id_assoc, ← Category.assoc]
        have hcomp : F.map (((ch n).2.op, (ch n).1) : (Opposite.op D₁, D₁) ⟶ (Opposite.op D₂, D₂)) ≫
            F.map (((ch n).1.op, (ch n).2) : (Opposite.op D₂, D₂) ⟶ (Opposite.op D₁, D₁)) =
            F.map ((((ch n).1 ≫ (ch n).2).op, (ch n).1 ≫ (ch n).2) :
              (Opposite.op D₁, D₁) ⟶ (Opposite.op D₁, D₁)) := by
          rw [← F.map_comp]
          rfl
        rw [hcomp, ih.1]
      · rw [hsucc, projChain_succ]
        dsimp [step, projStep]
        simp only [Category.assoc]
        congr 1
        rw [i₁.hom_inv_id_assoc, ← Category.assoc]
        have hcomp : F.map (((ch n).1.op, (ch n).2) : (Opposite.op D₂, D₂) ⟶ (Opposite.op D₁, D₁)) ≫
            F.map (((ch n).2.op, (ch n).1) : (Opposite.op D₁, D₁) ⟶ (Opposite.op D₂, D₂)) =
            F.map ((((ch n).2 ≫ (ch n).1).op, (ch n).2 ≫ (ch n).1) :
              (Opposite.op D₂, D₂) ⟶ (Opposite.op D₂, D₂)) := by
          rw [← F.map_comp]
          rfl
        rw [hcomp, ih.2]
  have huv : u ≫ v = 𝟙 D₁ := by
    change ωSup (ch.map OrderHom.fst) ≫ ωSup (ch.map OrderHom.snd) = 𝟙 D₁
    rw [ωSup_comp_ωSup, ← h₁]
    congr 1
    ext n
    exact (huv_comp n).1
  have hvu : v ≫ u = 𝟙 D₂ := by
    change ωSup (ch.map OrderHom.snd) ≫ ωSup (ch.map OrderHom.fst) = 𝟙 D₂
    rw [ωSup_comp_ωSup, ← h₂]
    congr 1
    ext n
    exact (huv_comp n).2
  refine ⟨⟨u, v, huv, hvu⟩, ?_⟩
  have hfix1 : i₁.inv ≫ F.map (v.op, u) ≫ i₂.hom = u := congrArg Prod.fst hfix
  calc
    i₁.hom ≫ u = i₁.hom ≫ i₁.inv ≫ F.map (v.op, u) ≫ i₂.hom := by rw [hfix1]
    _ = F.map (v.op, u) ≫ i₂.hom := by rw [← Category.assoc, i₁.hom_inv_id, Category.id_comp]

end Papers.arxiv_2207_07053
