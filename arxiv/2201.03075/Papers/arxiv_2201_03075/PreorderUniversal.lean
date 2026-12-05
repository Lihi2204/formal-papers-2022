module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Talal H. Alrawajfeh, "A Logical Analysis of Universal Properties", arXiv:2201.03075v2
(submitted 2022-01-09, updated 2022-02-14), https://arxiv.org/abs/2201.03075. Original paper
copyright (c) 2022 Talal H. Alrawajfeh, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryFan
public import Papers.arxiv_2201_03075.Defs

/-!
# A Logical Analysis of Universal Properties: Preorder Universality

Formalization of preorder-based universal properties from Section 3 of Talal H. Alrawajfeh,
*"A Logical Analysis of Universal Properties"* (`arXiv:2201.03075v2`, submitted `2022-01-09`,
updated `2022-02-14`, https://arxiv.org/abs/2201.03075).

This module develops:
1. Preorders, induced equivalence relations (`AntisymmRel`), and preorders lifted from partial
   orders on quotients and antisymmetrizations.
2. General properties and specializations of `Papers.arxiv_2201_03075.IsPreorderRelUniversal`,
   including reduction to equality universality on partial orders, logical equivalence universality
   on `Prop`, uniqueness up to `AntisymmRel`, and order-dual invariance.
3. Implication-induced universal mapping property characterizations via
   `Papers.arxiv_2201_03075.relOfImpliesLe` and `Papers.arxiv_2201_03075.relOfImpliesGe`.
4. Counterexamples demonstrating that the existence of a unique cone morphism `∃! m : c₁ ⟶ c₂`
   between binary fans fails both reflexivity and transitivity in general categories, together with
   the positive characterization via the arrow-reachability preorder
   `Papers.arxiv_2201_03075.ArrowPreorder (Limits.BinaryFan A B)`.

## Main declarations

- Preorders and quotient partial orders:
  `Papers.arxiv_2201_03075.antisymmRel_iff_le_and_le`,
  `Papers.arxiv_2201_03075.preorder_lift_quotient_le_iff`,
  `Papers.arxiv_2201_03075.antisymmRel_preorder_lift_quotient_iff`,
  `Papers.arxiv_2201_03075.preorder_lift_antisymmetrization_le_iff`,
  `Papers.arxiv_2201_03075.antisymmRel_lift_antisymmetrization_iff`.
- Preorder-universal properties and specializations:
  `Papers.arxiv_2201_03075.isPreorderRelUniversal_iff_isEqUniversal`,
  `Papers.arxiv_2201_03075.isPreorderRelUniversal_prop_iff_isPropEquivUniversal`,
  `Papers.arxiv_2201_03075.antisymmRel_of_isPreorderRelUniversal`,
  `Papers.arxiv_2201_03075.isPreorderRelUniversal_orderDual_iff`.
- Implication-induced universal mapping properties:
  `Papers.arxiv_2201_03075.isPreorderRelUniversal_relOfImpliesLe_iff`,
  `Papers.arxiv_2201_03075.isPreorderRelUniversal_relOfImpliesGe_iff`,
  `Papers.arxiv_2201_03075.isPreorderRelUniversal_relOfImpliesGe_iff_dual`,
  `Papers.arxiv_2201_03075.antisymmRel_of_relOfImpliesLe`.
- Product-cone preorder counterexamples and `HomPreorder` characterization:
  `Papers.arxiv_2201_03075.not_refl_uniqueConeHom_type`,
  `Papers.arxiv_2201_03075.FourObj`, `Papers.arxiv_2201_03075.FourHom`,
  `Papers.arxiv_2201_03075.instCategoryFourObj`, `Papers.arxiv_2201_03075.fourHom_xz₀_ne_xz₁`,
  `Papers.arxiv_2201_03075.cx`, `Papers.arxiv_2201_03075.cy`, `Papers.arxiv_2201_03075.cz` (with
  `Papers.arxiv_2201_03075.cx_def`, `Papers.arxiv_2201_03075.cy_def`,
  `Papers.arxiv_2201_03075.cz_def`),
  `Papers.arxiv_2201_03075.not_trans_uniqueConeHom`,
  `Papers.arxiv_2201_03075.ArrowPreorder`,
  `Papers.arxiv_2201_03075.instPreorderArrowPreorder`,
  `Papers.arxiv_2201_03075.arrowPreorder_le_iff`,
  `Papers.arxiv_2201_03075.binaryFan_homPreorder_isPreorderRelUniversal_iff`,
  `Papers.arxiv_2201_03075.binaryFan_isLimit_implies_homPreorder_universal`.

## Source correspondence

- Section 3 (lines 146–154, preorders and quotient partial orders):
  `Papers.arxiv_2201_03075.antisymmRel_iff_le_and_le`,
  `Papers.arxiv_2201_03075.preorder_lift_quotient_le_iff`,
  `Papers.arxiv_2201_03075.antisymmRel_preorder_lift_quotient_iff`,
  `Papers.arxiv_2201_03075.preorder_lift_antisymmetrization_le_iff`,
  `Papers.arxiv_2201_03075.antisymmRel_lift_antisymmetrization_iff`.
- Definition 3.1:
  `Papers.arxiv_2201_03075.isPreorderRelUniversal_iff_isEqUniversal`,
  `Papers.arxiv_2201_03075.isPreorderRelUniversal_prop_iff_isPropEquivUniversal`,
  `Papers.arxiv_2201_03075.antisymmRel_of_isPreorderRelUniversal`,
  `Papers.arxiv_2201_03075.isPreorderRelUniversal_orderDual_iff`.
- Remark 3.2:
  `Papers.arxiv_2201_03075.isPreorderRelUniversal_relOfImpliesLe_iff`,
  `Papers.arxiv_2201_03075.isPreorderRelUniversal_relOfImpliesGe_iff`,
  `Papers.arxiv_2201_03075.isPreorderRelUniversal_relOfImpliesGe_iff_dual`,
  `Papers.arxiv_2201_03075.antisymmRel_of_relOfImpliesLe`.
- Section 3 product-cone example (lines 188–196):
  `Papers.arxiv_2201_03075.not_refl_uniqueConeHom_type`,
  `Papers.arxiv_2201_03075.FourObj`, `Papers.arxiv_2201_03075.FourHom`,
  `Papers.arxiv_2201_03075.cx`, `Papers.arxiv_2201_03075.cy`, `Papers.arxiv_2201_03075.cz`,
  `Papers.arxiv_2201_03075.not_trans_uniqueConeHom`,
  `Papers.arxiv_2201_03075.binaryFan_homPreorder_isPreorderRelUniversal_iff`,
  `Papers.arxiv_2201_03075.binaryFan_isLimit_implies_homPreorder_universal`.
-/

public section

namespace Papers.arxiv_2201_03075

universe v u

section QuotientPreorders

/-- In a preorder, two elements are `≤`-equivalent (`AntisymmRel (· ≤ ·)`) if and only if
`a ≤ b` and `b ≤ a`. -/
theorem antisymmRel_iff_le_and_le {C : Type u} [Preorder C] {a b : C} :
    AntisymmRel (· ≤ ·) a b ↔ a ≤ b ∧ b ≤ a :=
  Iff.rfl

/-- Pulling back a partial order on `Quotient s` along `Quotient.mk s` defines a preorder whose
comparison `a ≤ b` is `Quotient.mk s a ≤ Quotient.mk s b`. -/
theorem preorder_lift_quotient_le_iff {C : Type u} {s : Setoid C} [PartialOrder (Quotient s)]
    {a b : C} :
    (@Preorder.lift C (Quotient s) _ (Quotient.mk s)).le a b ↔
      Quotient.mk s a ≤ Quotient.mk s b :=
  Iff.rfl

/-- Two elements `a b : C` are `≤`-equivalent under the preorder lifted from a partial order on
`Quotient s` if and only if they are related by `s`. -/
theorem antisymmRel_preorder_lift_quotient_iff {C : Type u} {s : Setoid C}
    [PartialOrder (Quotient s)] {a b : C} :
    AntisymmRel (@Preorder.lift C (Quotient s) _ (Quotient.mk s)).le a b ↔ s.r a b := by
  refine ⟨fun ⟨hab, hba⟩ ↦ Quotient.exact (le_antisymm hab hba), fun h ↦ ?_⟩
  have heq : Quotient.mk s a = Quotient.mk s b := Quotient.sound h
  exact ⟨preorder_lift_quotient_le_iff.mpr (le_of_eq heq),
    preorder_lift_quotient_le_iff.mpr (le_of_eq heq.symm)⟩

/-- Lifting the partial order on `Antisymmetrization C (· ≤ ·)` along `toAntisymmetrization`
recovers the original preorder comparison `a ≤ b`. -/
theorem preorder_lift_antisymmetrization_le_iff {C : Type u} [Preorder C] {a b : C} :
    (@Preorder.lift C (Antisymmetrization C (· ≤ ·)) _
      (toAntisymmetrization (· ≤ ·))).le a b ↔ a ≤ b :=
  toAntisymmetrization_le_toAntisymmetrization_iff

/-- Two elements `a b : C` are `≤`-equivalent under the preorder lifted from
`Antisymmetrization C (· ≤ ·)` if and only if `AntisymmRel (· ≤ ·) a b`. -/
theorem antisymmRel_lift_antisymmetrization_iff {C : Type u} [Preorder C] {a b : C} :
    AntisymmRel (@Preorder.lift C (Antisymmetrization C (· ≤ ·)) _
      (toAntisymmetrization (· ≤ ·))).le a b ↔ AntisymmRel (· ≤ ·) a b :=
  (and_congr preorder_lift_antisymmetrization_le_iff
    preorder_lift_antisymmetrization_le_iff).trans antisymmRel_iff_le_and_le.symm

end QuotientPreorders

section PreorderUniversalProps

/-- On a partial order, `IsPreorderRelUniversal R u` coincides with equality universality
`IsEqUniversal R u`. -/
theorem isPreorderRelUniversal_iff_isEqUniversal {C : Type u} [PartialOrder C]
    {R : C → C → Prop} {u : C} :
    IsPreorderRelUniversal R u ↔ IsEqUniversal R u := by
  simp only [isPreorderRelUniversal_iff, isEqUniversal_iff, antisymmRel_iff_eq]

/-- On `Prop` ordered by implication, `IsPreorderRelUniversal R u` coincides with logical
equivalence universality `IsPropEquivUniversal R u`. -/
theorem isPreorderRelUniversal_prop_iff_isPropEquivUniversal
    {R : Prop → Prop → Prop} {u : Prop} :
    IsPreorderRelUniversal R u ↔ IsPropEquivUniversal R u := by
  rw [isPreorderRelUniversal_iff_isEqUniversal, isEqUniversal_iff, isPropEquivUniversal_iff]
  simp only [eq_iff_iff]

/-- Any two `R`-universal elements in a preorder are `≤`-equivalent (`AntisymmRel (· ≤ ·)`). -/
theorem antisymmRel_of_isPreorderRelUniversal {C : Type u} [Preorder C] {R : C → C → Prop}
    {u₁ u₂ : C} (h₁ : IsPreorderRelUniversal R u₁) (h₂ : IsPreorderRelUniversal R u₂) :
    AntisymmRel (· ≤ ·) u₁ u₂ :=
  (isPreorderRelUniversal_iff.mp h₂).2 u₁ (isPreorderRelUniversal_iff.mp h₁).1

/-- Preorder universality is invariant under passing to the order dual `Cᵒᵈ` and pulling back
the relation along `OrderDual.ofDual`. -/
theorem isPreorderRelUniversal_orderDual_iff {C : Type u} [Preorder C]
    {R : C → C → Prop} {u : C} :
    IsPreorderRelUniversal (C := Cᵒᵈ)
      (fun a b ↦ R (OrderDual.ofDual a) (OrderDual.ofDual b)) (OrderDual.toDual u) ↔
      IsPreorderRelUniversal R u := by
  rw [isPreorderRelUniversal_iff, isPreorderRelUniversal_iff]
  simp only [OrderDual.forall, OrderDual.ofDual_toDual]
  refine and_congr Iff.rfl (forall_congr' fun v ↦ imp_congr Iff.rfl ?_)
  rw [antisymmRel_iff_le_and_le, antisymmRel_iff_le_and_le,
    OrderDual.toDual_le_toDual, OrderDual.toDual_le_toDual, and_comm]

end PreorderUniversalProps

section ImplicationRelations

/-- Characterization of `IsPreorderRelUniversal (relOfImpliesLe Q) u` in terms of
`Q _ _ → _ ≤ _`. -/
theorem isPreorderRelUniversal_relOfImpliesLe_iff {C : Type u} [Preorder C]
    {Q : C → C → Prop} {u : C} :
    IsPreorderRelUniversal (relOfImpliesLe Q) u ↔
      (∀ x, Q x u → x ≤ u) ∧ ∀ v, (∀ x, Q x v → x ≤ v) → AntisymmRel (· ≤ ·) v u := by
  simp only [isPreorderRelUniversal_iff, relOfImpliesLe_iff]

/-- Characterization of `IsPreorderRelUniversal (relOfImpliesGe Q) u` in terms of `Q _ _ → _ ≤ _`
in the opposite direction. -/
theorem isPreorderRelUniversal_relOfImpliesGe_iff {C : Type u} [Preorder C]
    {Q : C → C → Prop} {u : C} :
    IsPreorderRelUniversal (relOfImpliesGe Q) u ↔
      (∀ x, Q x u → u ≤ x) ∧ ∀ v, (∀ x, Q x v → v ≤ x) → AntisymmRel (· ≤ ·) v u := by
  simp only [isPreorderRelUniversal_iff, relOfImpliesGe_iff]

/-- Dual implication-induced preorder universality is equivalent to primal implication-induced
preorder universality on the order dual `Cᵒᵈ`. -/
theorem isPreorderRelUniversal_relOfImpliesGe_iff_dual {C : Type u} [Preorder C]
    {Q : C → C → Prop} {u : C} :
    IsPreorderRelUniversal (relOfImpliesGe Q) u ↔
      IsPreorderRelUniversal (C := Cᵒᵈ)
        (relOfImpliesLe (fun a b ↦ Q (OrderDual.ofDual a) (OrderDual.ofDual b)))
        (OrderDual.toDual u) := by
  rw [isPreorderRelUniversal_relOfImpliesGe_iff, isPreorderRelUniversal_relOfImpliesLe_iff]
  simp only [OrderDual.forall, OrderDual.ofDual_toDual, OrderDual.toDual_le_toDual]
  refine and_congr Iff.rfl (forall_congr' fun v ↦ imp_congr Iff.rfl ?_)
  rw [antisymmRel_iff_le_and_le, antisymmRel_iff_le_and_le,
    OrderDual.toDual_le_toDual, OrderDual.toDual_le_toDual, and_comm]

/-- If `u` is `relOfImpliesLe Q`-universal in a preorder and `v` satisfies `∀ x, Q x v → x ≤ v`,
then `v` is `≤`-equivalent to `u`. -/
theorem antisymmRel_of_relOfImpliesLe {C : Type u} [Preorder C] {Q : C → C → Prop} {u v : C}
    (hu : IsPreorderRelUniversal (relOfImpliesLe Q) u) (hv : ∀ x, Q x v → x ≤ v) :
    AntisymmRel (· ≤ ·) v u :=
  (isPreorderRelUniversal_relOfImpliesLe_iff.mp hu).2 v hv

end ImplicationRelations

section ProductCones

open CategoryTheory

/-- The binary fan over `PUnit.{1}` and `PUnit.{1}` with vertex `Bool` and constant projections in
`Type 0` has multiple cone endomorphisms, refuting reflexivity of unique cone-morphism
reachability. -/
theorem not_refl_uniqueConeHom_type :
    let c : Limits.BinaryFan PUnit.{1} PUnit.{1} :=
      Limits.BinaryFan.mk (TypeCat.ofHom fun _ : Bool ↦ PUnit.unit)
        (TypeCat.ofHom fun _ : Bool ↦ PUnit.unit)
    ¬ (∃ m : c ⟶ c, ∀ m' : c ⟶ c, m' = m) := by
  intro c ⟨m, hm⟩
  let m₀ : c ⟶ c :=
    { hom := TypeCat.ofHom (fun _ : Bool ↦ false)
      w := fun j ↦ by rcases j with ⟨⟨⟩⟩ <;> rfl }
  let m₁ : c ⟶ c :=
    { hom := TypeCat.ofHom (fun _ : Bool ↦ true)
      w := fun j ↦ by rcases j with ⟨⟨⟩⟩ <;> rfl }
  have h01 : m₀ = m₁ := (hm m₀).trans (hm m₁).symm
  have hhom : m₀.hom = m₁.hom := congrArg Limits.ConeMorphism.hom h01
  have hbool : m₀.hom false = m₁.hom false := congrArg (fun f : Bool ⟶ Bool ↦ f false) hhom
  simp only [m₀, m₁, TypeCat.ofHom_apply] at hbool
  cases hbool

/-- Four-object finite category `x, y, z, t` where `t` is terminal, `x ⟶ y` and `y ⟶ z` have
unique arrows, and `x ⟶ z` has two distinct arrows, refuting transitivity of unique cone-morphism
reachability. -/
inductive FourObj : Type
  | x
  | y
  | z
  | t
  deriving DecidableEq

/-- Morphisms of `Papers.arxiv_2201_03075.FourObj`, with identities, unique arrows `x ⟶ y`, `y ⟶ z`,
and into `t`, plus two distinct morphisms `xz₀ ≠ xz₁ : FourHom .x .z`. -/
inductive FourHom : FourObj → FourObj → Type
  | id (a : FourObj) : FourHom a a
  | xy : FourHom .x .y
  | yz : FourHom .y .z
  | xz₀ : FourHom .x .z
  | xz₁ : FourHom .x .z
  | xt : FourHom .x .t
  | yt : FourHom .y .t
  | zt : FourHom .z .t
  deriving DecidableEq

/-- Category structure on `Papers.arxiv_2201_03075.FourObj` with morphism type
`Papers.arxiv_2201_03075.FourHom`. -/
instance instCategoryFourObj : Category.{0} FourObj where
  Hom := FourHom
  id := FourHom.id
  comp := @fun a b c f g ↦ match a, b, c, f, g with
    | _, _, _, .id _, g => g
    | _, _, _, f, .id _ => f
    | _, _, _, .xy, .yz => .xz₀
    | _, _, _, .xy, .yt => .xt
    | _, _, _, .yz, .zt => .yt
    | _, _, _, .xz₀, .zt => .xt
    | _, _, _, .xz₁, .zt => .xt
  id_comp f := by cases f <;> rfl
  comp_id f := by cases f <;> rfl
  assoc f g h := by cases f <;> cases g <;> cases h <;> rfl

/-- The two parallel arrows `FourHom.xz₀` and `FourHom.xz₁` from `FourObj.x` to `FourObj.z` are
distinct. -/
theorem fourHom_xz₀_ne_xz₁ : (FourHom.xz₀ : FourObj.x ⟶ FourObj.z) ≠ FourHom.xz₁ := by
  intro h
  cases h

/-- Canonical binary fan over `(FourObj.t, FourObj.t)` with vertex `FourObj.x`. -/
@[expose] def cx : Limits.BinaryFan FourObj.t FourObj.t :=
  Limits.BinaryFan.mk (FourHom.xt : FourObj.x ⟶ FourObj.t) FourHom.xt

/-- Definitional formula for `Papers.arxiv_2201_03075.cx`. -/
theorem cx_def :
    cx = Limits.BinaryFan.mk (FourHom.xt : FourObj.x ⟶ FourObj.t) FourHom.xt := by
  rfl

/-- Canonical binary fan over `(FourObj.t, FourObj.t)` with vertex `FourObj.y`. -/
@[expose] def cy : Limits.BinaryFan FourObj.t FourObj.t :=
  Limits.BinaryFan.mk (FourHom.yt : FourObj.y ⟶ FourObj.t) FourHom.yt

/-- Definitional formula for `Papers.arxiv_2201_03075.cy`. -/
theorem cy_def :
    cy = Limits.BinaryFan.mk (FourHom.yt : FourObj.y ⟶ FourObj.t) FourHom.yt := by
  rfl

/-- Canonical binary fan over `(FourObj.t, FourObj.t)` with vertex `FourObj.z`. -/
@[expose] def cz : Limits.BinaryFan FourObj.t FourObj.t :=
  Limits.BinaryFan.mk (FourHom.zt : FourObj.z ⟶ FourObj.t) FourHom.zt

/-- Definitional formula for `Papers.arxiv_2201_03075.cz`. -/
theorem cz_def :
    cz = Limits.BinaryFan.mk (FourHom.zt : FourObj.z ⟶ FourObj.t) FourHom.zt := by
  rfl

/-- Existence of a unique cone morphism fails transitivity: on `FourObj`, there are unique cone
morphisms `cx ⟶ cy` and `cy ⟶ cz`, yet no unique cone morphism `cx ⟶ cz`. -/
theorem not_trans_uniqueConeHom :
    (∃ m : cx ⟶ cy, ∀ m', m' = m) ∧
      (∃ m : cy ⟶ cz, ∀ m', m' = m) ∧
      ¬ (∃ m : cx ⟶ cz, ∀ m', m' = m) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨{ hom := FourHom.xy, w := fun j ↦ by rcases j with ⟨⟨⟩⟩ <;> rfl }, fun m' ↦ ?_⟩
    apply Limits.ConeMorphism.ext
    cases m'.hom
    rfl
  · refine ⟨{ hom := FourHom.yz, w := fun j ↦ by rcases j with ⟨⟨⟩⟩ <;> rfl }, fun m' ↦ ?_⟩
    apply Limits.ConeMorphism.ext
    cases m'.hom
    rfl
  · rintro ⟨m, hm⟩
    let n₀ : cx ⟶ cz :=
      { hom := FourHom.xz₀, w := fun j ↦ by rcases j with ⟨⟨⟩⟩ <;> rfl }
    let n₁ : cx ⟶ cz :=
      { hom := FourHom.xz₁, w := fun j ↦ by rcases j with ⟨⟨⟩⟩ <;> rfl }
    have h01 : n₀ = n₁ := (hm n₀).trans (hm n₁).symm
    exact fourHom_xz₀_ne_xz₁ (congrArg Limits.ConeMorphism.hom h01)

/-- Type synonym for a category `C` equipped with the arrow-reachability preorder
`a ≤ b ↔ Nonempty (a.as ⟶ b.as)`. -/
@[ext]
structure ArrowPreorder (C : Type u) where
  /-- The underlying object in `C`. -/
  as : C

/-- Arrow-reachability preorder on `Papers.arxiv_2201_03075.ArrowPreorder C`:
`a ≤ b` holds if and only if `Nonempty (a.as ⟶ b.as)`. -/
instance instPreorderArrowPreorder {C : Type u} [Category.{v} C] : Preorder (ArrowPreorder C) where
  le a b := Nonempty (a.as ⟶ b.as)
  le_refl a := ⟨𝟙 a.as⟩
  le_trans _ _ _ hab hbc := hab.elim fun f ↦ hbc.elim fun g ↦ ⟨f ≫ g⟩

/-- Characterization of `≤` in `Papers.arxiv_2201_03075.ArrowPreorder C`. -/
@[simp]
theorem arrowPreorder_le_iff {C : Type u} [Category.{v} C] {a b : ArrowPreorder C} :
    a ≤ b ↔ Nonempty (a.as ⟶ b.as) :=
  Iff.rfl

/-- In the arrow-reachability preorder `ArrowPreorder (Limits.BinaryFan A B)`, a fan `p` is
`relOfImpliesLe (fun _ _ ↦ True)`-universal if and only if every binary fan `s` admits at least
one cone morphism `s ⟶ p`. -/
theorem binaryFan_homPreorder_isPreorderRelUniversal_iff {C : Type u} [Category.{v} C]
    {A B : C} (p : Limits.BinaryFan A B) :
    IsPreorderRelUniversal (relOfImpliesLe (fun _ _ ↦ True)) (ArrowPreorder.mk p) ↔
      ∀ s : Limits.BinaryFan A B, Nonempty (s ⟶ p) := by
  rw [isPreorderRelUniversal_relOfImpliesLe_iff]
  constructor
  · intro ⟨h, _⟩ s
    exact arrowPreorder_le_iff.mp (h (ArrowPreorder.mk s) trivial)
  · intro hs
    refine ⟨fun x _ ↦ arrowPreorder_le_iff.mpr (hs x.as), fun v hv ↦ ?_⟩
    rw [antisymmRel_iff_le_and_le]
    exact ⟨arrowPreorder_le_iff.mpr (hs v.as), hv (ArrowPreorder.mk p) trivial⟩

/-- Every limit binary fan `p` over `A` and `B` is `relOfImpliesLe (fun _ _ ↦ True)`-universal in
`Papers.arxiv_2201_03075.ArrowPreorder (Limits.BinaryFan A B)`. -/
theorem binaryFan_isLimit_implies_homPreorder_universal {C : Type u} [Category.{v} C]
    {A B : C} {p : Limits.BinaryFan A B} (hp : Nonempty (Limits.IsLimit p)) :
    IsPreorderRelUniversal (relOfImpliesLe (fun _ _ ↦ True)) (ArrowPreorder.mk p) := by
  obtain ⟨hlim⟩ := hp
  exact (binaryFan_homPreorder_isPreorderRelUniversal_iff p).mpr fun s ↦
    ⟨hlim.liftConeMorphism s⟩

end ProductCones

end Papers.arxiv_2201_03075
