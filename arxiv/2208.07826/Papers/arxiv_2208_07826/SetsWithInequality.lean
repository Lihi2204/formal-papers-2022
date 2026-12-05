module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iosif Petrakis, "Sets completely separated
   by functions in Bishop Set Theory", arXiv:2208.07826, https://arxiv.org/abs/2208.07826.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.TopologicalSpace.BishopSpace.Setoid
public import Mathlib.Basic.Rel
public import Mathlib.CategoryTheory.Iso
public import Mathlib.Order.Setoid.Basic
public import Mathlib.Topology.MetricSpace.Defs

import Mathlib.Algebra.Order.CauSeq.Basic

/-!
# Sets with an Inequality in Bishop Set Theory

This module formalizes the foundational objects and morphisms of Section 2
of Iosif Petrakis, *Sets completely separated by functions in Bishop Set Theory*
(`arXiv:2208.07826`): Bishop sets `(X, =_X)` and equality-preserving functions `\mathbb{F}(X, Y)`
(reusing `Topology.BishopSet`, `Topology.BishopFun`, and `Topology.BishopSubset` from
`PaperLib.Topology.BishopSpace.Setoid`), sets with an abstract inequality
`\mathbf{X} = (X, =_X, \neq_X)`, the axioms `(\mathrm{Ineq}_1)`–`(\mathrm{Ineq}_6)`
(extensionality, tightness, symmetry, cotransitivity / apartness, discreteness), strongly
extensional functions, the category `\mathbf{SetIneq}`, canonical inequalities on products,
function sets, subsets, `\mathbb{R}`, metric spaces, `\mathbb{N}`, and `\mathbf{2}`, and
separating non-examples.

## Main declarations

- `BishopHom`, `instCategoryBishopSet`, `bishopSetComap`, `bishopFunComapIncl`,
  `bishopSetBool2`, `bishopSetOfMetric`: paper-specific Bishop set helpers and the scoped
  category `\mathbf{Set}` on `Topology.BishopSet`.
- `IneqSet`, `IneqSet.ne`, `IneqSet.IsExtensional`, `IneqSet.IsTight`, `IneqSet.IsSymmetric`,
  `IneqSet.IsCotransitive`, `IneqSet.IsDiscrete`, `IneqSet.IsApartness`: sets with an abstract
  inequality and axioms `(\mathrm{Ineq}_1)`–`(\mathrm{Ineq}_6)`.
- `IneqSet.IsApartness.isExtensional`: every apartness relation is an extensional inequality.
- `IsStronglyExtensional`, `StrongExtFun`, `StrongExtHom`, `IneqSet.instCategory`,
  `IneqSet.UnivEq`: strongly extensional functions, the category `\mathbf{SetIneq}`, and equality
  on `\mathbb{V}_0^{\neq}`.
- `IneqSet.prod`, `IneqSet.funSet`, `IneqSet.sub`, `IneqSet.ofBishopSubset`, `IneqSet.real`,
  `IneqSet.ofMetric`, `IneqSet.nat`, `IneqSet.bool2`: canonical sets with an inequality.

## Source correspondence

-  (`main.tex:1152-1196`): `IneqSet`, `IneqSet.IsExtensional`,
  `IneqSet.IsTight`, `IneqSet.IsSymmetric`, `IneqSet.IsCotransitive`, `IneqSet.IsDiscrete`,
  `IneqSet.IsApartness`, `IsStronglyExtensional`, `StrongExtFun`, `IneqSet.instCategory`,
  `IneqSet.UnivEq`.
- `main.tex:1201-1210`: `not_extensional_cauSeq_zero` (non-extensional property on Cauchy reals)
  and `StrongExtFun.const` (strong extensionality of constant functions via ex falso).
-  (`main.tex:1213-1224`): `IneqSet.IsApartness.isExtensional`.
-  (`main.tex:1235-1258`): `IneqSet.prod`, `IneqSet.funSet`, `IneqSet.sub`,
  `IneqSet.ofBishopSubset`, `IneqSet.real`, `IneqSet.ofMetric`, `IneqSet.nat`, `IneqSet.bool2`,
  `StrongExtFun.fst`, `StrongExtFun.snd`, `StrongExtFun.subIncl`,
  `StrongExtFun.bishopSubsetIncl`, and their properties.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_07826

open PaperLib.Topology

universe u v w

/-! ### 1. Paper-specific Bishop set helpers and `\mathbf{Set}` morphisms -/

/-- Subset / pullback Bishop set induced on `A` by an embedding `i : A → X`. -/
abbrev bishopSetComap (X : BishopSet.{u}) {A : Type v} (i : A → X) : BishopSet.{v} :=
  ⟨A, Setoid.comap i X.setoid⟩

lemma bishopSetComap_rel {X : BishopSet.{u}} {A : Type v} (i : A → X) (a a' : A) :
    (bishopSetComap X i).setoid.r a a' ↔ i a ≈ i a' := Iff.rfl

/-- Canonical inclusion function `bishopSetComap X i → X`. -/
def bishopFunComapIncl (X : BishopSet.{u}) {A : Type v} (i : A → X) :
    BishopFun (bishopSetComap X i) X where
  toFun := i
  map_rel' _ _ h := h

@[simp, grind =]
lemma bishopFunComapIncl_apply (X : BishopSet.{u}) {A : Type v} (i : A → X) (a : A) :
    bishopFunComapIncl X i a = i a := rfl

/-- The two-element subset `{x : ℕ // x = 0 ∨ x = 1}` as a Bishop set `\mathbb{2}`. -/
abbrev bishopSetBool2 : BishopSet.{0} := BishopSet.ofType {x : ℕ // x = 0 ∨ x = 1}

/-- The Bishop set associated to a pseudometric space `(Z, d)` with `z ≈ z' ↔ dist z z' = 0`. -/
abbrev bishopSetOfMetric (Z : Type u) [PseudoMetricSpace Z] : BishopSet.{u} :=
  ⟨Z,
    { r := fun x y ↦ dist x y = 0
      iseqv :=
        ⟨dist_self, fun h ↦ by rwa [dist_comm],
          fun {x y z} hxy hyz ↦ le_antisymm
            ((dist_triangle x y z).trans (by rw [hxy, hyz, add_zero]))
            dist_nonneg⟩ }⟩

lemma bishopSetOfMetric_rel {Z : Type u} [PseudoMetricSpace Z] (x y : Z) :
    (bishopSetOfMetric Z).setoid.r x y ↔ dist x y = 0 := Iff.rfl

lemma bishopSetOfMetric_rel_iff_eq {Z : Type u} [MetricSpace Z] (x y : Z) :
    (bishopSetOfMetric Z).setoid.r x y ↔ x = y := by
  rw [bishopSetOfMetric_rel, dist_eq_zero]

/-- Equivalence-class morphisms in the category `\mathbf{Set}` of Bishop sets. -/
abbrev BishopHom (X Y : BishopSet.{u}) : Type u :=
  Quotient (BishopFun.instSetoid (X := X) (Y := Y))

namespace BishopHom

/-- Quotient representative of a `BishopFun`. -/
def mk {X Y : BishopSet.{u}} (f : BishopFun X Y) : BishopHom X Y :=
  Quotient.mk BishopFun.instSetoid f

@[simp]
lemma mk_eq_mk {X Y : BishopSet.{u}} (f g : BishopFun X Y) :
    mk f = mk g ↔ ∀ x : X, f x ≈ g x :=
  Quotient.eq (r := BishopFun.instSetoid)

/-- Composition of `BishopHom` morphisms. -/
def comp {X Y Z : BishopSet.{u}} (f : BishopHom X Y) (g : BishopHom Y Z) :
    BishopHom X Z :=
  Quotient.liftOn₂ f g (fun f' g' ↦ mk (g'.comp f')) fun f₁ _g₁ _f₂ g₂ hf hg ↦
    Quotient.sound fun x ↦ Setoid.trans (hg (f₁ x)) (g₂.map_rel (hf x))

@[simp]
lemma comp_mk {X Y Z : BishopSet.{u}} (f : BishopFun X Y) (g : BishopFun Y Z) :
    comp (mk f) (mk g) = mk (g.comp f) := rfl

end BishopHom

/-- The category `\mathbf{Set}` of Bishop sets and equality-preserving functions up to pointwise
equivalence. -/
scoped instance instCategoryBishopSet : CategoryTheory.Category.{u, u + 1} BishopSet.{u} where
  Hom := BishopHom
  id X := BishopHom.mk (BishopFun.id X)
  comp := BishopHom.comp
  id_comp f := Quotient.inductionOn f fun _ ↦ rfl
  comp_id f := Quotient.inductionOn f fun _ ↦ rfl
  assoc f g h := Quotient.inductionOn₃ f g h fun _ _ _ ↦ rfl

/-! ### 2. Sets with an inequality and axioms `(\mathrm{Ineq}_1)`–`(\mathrm{Ineq}_6)` -/

/-- A set with an inequality `\mathbf{X} = (X, =_X, \neq_X)`, where
`\neq_X` satisfies `(\mathrm{Ineq}_1)`: `x =_X y ∧ x \neq_X y → ⊥`. -/
@[ext]
structure IneqSet : Type (u + 1) where
  /-- The underlying Bishop set `(X, =_X)`. -/
  toBishopSet : BishopSet.{u}
  /-- The inequality relation `\neq_X` on `toBishopSet`. -/
  neRel : SetRel toBishopSet toBishopSet
  /-- Condition `(\mathrm{Ineq}_1)`: equality and inequality are incompatible. -/
  irrefl' : ∀ ⦃x y : toBishopSet⦄, x ≈ y → (x, y) ∈ neRel → False

/-- Coercion from an `IneqSet` to its underlying carrier type. -/
instance : CoeSort IneqSet.{u} (Type u) := ⟨fun X ↦ X.toBishopSet⟩

/-- The `Setoid` equality relation carried by an `IneqSet`. -/
instance (X : IneqSet.{u}) : Setoid X := X.toBishopSet.setoid

namespace IneqSet

section Core

/-- The inequality predicate `x \neq_X y` of a set with an inequality `X`. -/
def ne (X : IneqSet.{u}) (x y : X) : Prop := (x, y) ∈ X.neRel

lemma ne_def (X : IneqSet.{u}) (x y : X) : X.ne x y = ((x, y) ∈ X.neRel) := rfl

/-- Condition `(\mathrm{Ineq}_1)` in `X.ne` form. -/
lemma irrefl (X : IneqSet.{u}) {x y : X} (heq : x ≈ y) (hne : X.ne x y) : False :=
  X.irrefl' heq hne

lemma ne_self_false (X : IneqSet.{u}) (x : X) : ¬ X.ne x x :=
  fun h ↦ X.irrefl (Setoid.refl x) h

/-- Construct an `IneqSet` from a `Setoid` type and an inequality relation. -/
def of (α : Type u) [Setoid α] (neRel : SetRel α α)
    (h : ∀ ⦃x y : α⦄, x ≈ y → (x, y) ∈ neRel → False) : IneqSet.{u} :=
  ⟨⟨α, inferInstance⟩, neRel, h⟩

@[simp, grind =]
lemma of_ne (α : Type u) [Setoid α] (neRel : SetRel α α)
    (h : ∀ ⦃x y : α⦄, x ≈ y → (x, y) ∈ neRel → False) (x y : α) :
    (of α neRel h).ne x y ↔ (x, y) ∈ neRel := Iff.rfl

/-- Condition `(\mathrm{Ineq}_2)`: extensionality of `\neq_X` with respect to `=_X`. -/
def IsExtensional (X : IneqSet.{u}) : Prop :=
  ∀ ⦃x x' y y' : X⦄, x ≈ x' → y ≈ y' → X.ne x y → X.ne x' y'

@[simp, grind =]
lemma isExtensional_iff (X : IneqSet.{u}) :
    X.IsExtensional ↔ ∀ ⦃x x' y y' : X⦄, x ≈ x' → y ≈ y' → X.ne x y → X.ne x' y' := Iff.rfl

/-- Condition `(\mathrm{Ineq}_3)`: tightness of `\neq_X`. -/
def IsTight (X : IneqSet.{u}) : Prop :=
  ∀ ⦃x y : X⦄, ¬ X.ne x y → x ≈ y

@[simp, grind =]
lemma isTight_iff (X : IneqSet.{u}) :
    X.IsTight ↔ ∀ ⦃x y : X⦄, ¬ X.ne x y → x ≈ y := Iff.rfl

/-- Condition `(\mathrm{Ineq}_4)`: symmetry of `\neq_X`. -/
def IsSymmetric (X : IneqSet.{u}) : Prop :=
  ∀ ⦃x y : X⦄, X.ne x y → X.ne y x

@[simp, grind =]
lemma isSymmetric_iff (X : IneqSet.{u}) :
    X.IsSymmetric ↔ ∀ ⦃x y : X⦄, X.ne x y → X.ne y x := Iff.rfl

/-- Condition `(\mathrm{Ineq}_5)`: cotransitivity of `\neq_X`. -/
def IsCotransitive (X : IneqSet.{u}) : Prop :=
  ∀ ⦃x y : X⦄, X.ne x y → ∀ z : X, X.ne z x ∨ X.ne z y

@[simp, grind =]
lemma isCotransitive_iff (X : IneqSet.{u}) :
    X.IsCotransitive ↔ ∀ ⦃x y : X⦄, X.ne x y → ∀ z : X, X.ne z x ∨ X.ne z y := Iff.rfl

/-- Condition `(\mathrm{Ineq}_6)`: discreteness of `\mathbf{X}`. -/
def IsDiscrete (X : IneqSet.{u}) : Prop :=
  ∀ x y : X, x ≈ y ∨ X.ne x y

@[simp, grind =]
lemma isDiscrete_iff (X : IneqSet.{u}) :
    X.IsDiscrete ↔ ∀ x y : X, x ≈ y ∨ X.ne x y := Iff.rfl

/-- An inequality satisfying `(\mathrm{Ineq}_4)` and `(\mathrm{Ineq}_5)` is an apartness
relation. -/
def IsApartness (X : IneqSet.{u}) : Prop :=
  X.IsSymmetric ∧ X.IsCotransitive

@[simp, grind =]
lemma isApartness_iff (X : IneqSet.{u}) :
    X.IsApartness ↔ X.IsSymmetric ∧ X.IsCotransitive := Iff.rfl

/-- Remark : every apartness relation is an extensional inequality. -/
theorem IsApartness.isExtensional {X : IneqSet.{u}} (h : X.IsApartness) :
    X.IsExtensional := by
  intro x x' y y' hx hy hxy
  have h1 : X.ne x' x ∨ X.ne x' y := h.2 hxy x'
  have hx'y : X.ne x' y :=
    h1.elim (fun hxx' ↦ False.elim (X.irrefl (Setoid.symm hx) hxx')) id
  have h2 : X.ne y' x' ∨ X.ne y' y := h.2 hx'y y'
  have hy'x' : X.ne y' x' :=
    h2.elim id (fun hyy' ↦ False.elim (X.irrefl (Setoid.symm hy) hyy'))
  exact h.1 hy'x'

/-- Every discrete set with an inequality is symmetric. -/
theorem IsDiscrete.isSymmetric {X : IneqSet.{u}} (h : X.IsDiscrete) : X.IsSymmetric := by
  intro x y hxy
  exact (h y x).elim (fun hyx ↦ False.elim (X.irrefl (Setoid.symm hyx) hxy)) id

/-- Every discrete set with an inequality is cotransitive. -/
theorem IsDiscrete.isCotransitive {X : IneqSet.{u}} (h : X.IsDiscrete) :
    X.IsCotransitive := by
  intro x y hxy z
  rcases h z x with hzx | hzx
  · rcases h z y with hzy | hzy
    · exact False.elim (X.irrefl (Setoid.trans (Setoid.symm hzx) hzy) hxy)
    · exact Or.inr hzy
  · exact Or.inl hzx

/-- Every discrete set with an inequality carries an apartness relation. -/
theorem IsDiscrete.isApartness {X : IneqSet.{u}} (h : X.IsDiscrete) : X.IsApartness :=
  ⟨h.isSymmetric, h.isCotransitive⟩

/-- Every discrete set with an inequality is tight. -/
theorem IsDiscrete.isTight {X : IneqSet.{u}} (h : X.IsDiscrete) : X.IsTight :=
  fun x y hne ↦ (h x y).elim id (fun hxy ↦ False.elim (hne hxy))

/-- In a tight `IneqSet`, `x ≈ y` iff `¬ X.ne x y`. -/
lemma IsTight.rel_iff_not_ne {X : IneqSet.{u}} (h : X.IsTight) {x y : X} :
    x ≈ y ↔ ¬ X.ne x y :=
  ⟨fun heq hne ↦ X.irrefl heq hne, fun hne ↦ h hne⟩

end Core

end IneqSet

/-! ### 3. Strongly extensional functions and the category `\mathbf{SetIneq}` -/

/-- Strong extensionality for a `BishopFun`: `f x \neq_Y f y → x \neq_X y`. -/
def IsStronglyExtensional {X : IneqSet.{u}} {Y : IneqSet.{v}}
    (f : BishopFun X.toBishopSet Y.toBishopSet) : Prop :=
  ∀ ⦃x y : X⦄, Y.ne (f x) (f y) → X.ne x y

@[simp, grind =]
lemma isStronglyExtensional_iff {X : IneqSet.{u}} {Y : IneqSet.{v}}
    (f : BishopFun X.toBishopSet Y.toBishopSet) :
    IsStronglyExtensional f ↔ ∀ ⦃x y : X⦄, Y.ne (f x) (f y) → X.ne x y := Iff.rfl

/-- A strongly extensional function between sets with an inequality. -/
@[ext]
structure StrongExtFun (X : IneqSet.{u}) (Y : IneqSet.{v}) : Type (max u v) where
  /-- The underlying equality-preserving function. -/
  toBishopFun : BishopFun X.toBishopSet Y.toBishopSet
  /-- Strong extensionality: `Y.ne (f x) (f y) → X.ne x y`. -/
  strongExt' : ∀ ⦃x y : X⦄, Y.ne (toBishopFun x) (toBishopFun y) → X.ne x y

/-- Coercion and extensionality of `StrongExtFun` as a `FunLike` map. -/
instance {X : IneqSet.{u}} {Y : IneqSet.{v}} :
    FunLike (StrongExtFun X Y) X.toBishopSet.carrier Y.toBishopSet.carrier where
  coe f := f.toBishopFun
  coe_injective f g h := by
    cases f; cases g; congr 1; exact DFunLike.ext _ _ (congrFun h)

namespace StrongExtFun

section Basic

variable {X : IneqSet.{u}} {Y : IneqSet.{v}} {Z : IneqSet.{w}}

@[simp]
lemma coe_toBishopFun (f : StrongExtFun X Y) (x : X) : f.toBishopFun x = f x := rfl

lemma map_rel (f : StrongExtFun X Y) {x x' : X} (h : x ≈ x') : f x ≈ f x' :=
  f.toBishopFun.map_rel h

lemma strongExt (f : StrongExtFun X Y) {x y : X} (h : Y.ne (f x) (f y)) : X.ne x y :=
  f.strongExt' h

/-- Pointwise setoid on `StrongExtFun X Y`, inherited from `BishopFun`. -/
instance instSetoid : Setoid (StrongExtFun X Y) :=
  Setoid.comap StrongExtFun.toBishopFun BishopFun.instSetoid

@[simp, grind =]
lemma rel_iff (f g : StrongExtFun X Y) : f ≈ g ↔ ∀ x : X, f x ≈ g x := Iff.rfl

/-- Identity strongly extensional function. -/
def id (X : IneqSet.{u}) : StrongExtFun X X where
  toBishopFun := BishopFun.id X.toBishopSet
  strongExt' _ _ h := h

@[simp, grind =]
lemma id_apply (X : IneqSet.{u}) (x : X) : id X x = x := rfl

/-- Composition of strongly extensional functions. -/
def comp (g : StrongExtFun Y Z) (f : StrongExtFun X Y) : StrongExtFun X Z where
  toBishopFun := g.toBishopFun.comp f.toBishopFun
  strongExt' _ _ h := f.strongExt (g.strongExt h)

@[simp, grind =]
lemma comp_apply (g : StrongExtFun Y Z) (f : StrongExtFun X Y) (x : X) :
    g.comp f x = g (f x) := rfl

@[simp]
lemma id_comp (f : StrongExtFun X Y) : (id Y).comp f = f := rfl

@[simp]
lemma comp_id (f : StrongExtFun X Y) : f.comp (id X) = f := rfl

@[simp]
lemma comp_assoc {W : IneqSet.{_}} (h : StrongExtFun Z W) (g : StrongExtFun Y Z)
    (f : StrongExtFun X Y) : (h.comp g).comp f = h.comp (g.comp f) := rfl

/-- Constant strongly extensional function (`main.tex:1209-1210`): in classical / intuitionistic
logic (`\neg \bot`), `y \neq_Y y → x \neq_X x'` holds ex falso. -/
def const (X : IneqSet.{u}) {Y : IneqSet.{v}} (y : Y) : StrongExtFun X Y where
  toBishopFun := BishopFun.constFun X.toBishopSet y
  strongExt' _ _ h := False.elim (Y.ne_self_false y h)

@[simp, grind =]
lemma const_apply (X : IneqSet.{u}) {Y : IneqSet.{v}} (y : Y) (x : X) :
    const X y x = y := rfl

end Basic

end StrongExtFun

/-- The Bishop set `\mathbb{F}^{\neq}(\mathbf{X}, \mathbf{Y})` of strongly extensional
functions equipped with pointwise equality. -/
abbrev strongExtFunBishopSet (X : IneqSet.{u}) (Y : IneqSet.{v}) : BishopSet.{max u v} :=
  ⟨StrongExtFun X Y, inferInstance⟩

/-- Morphisms in `\mathbf{SetIneq}`: strongly extensional functions modulo pointwise equality. -/
abbrev StrongExtHom (X Y : IneqSet.{u}) : Type u :=
  Quotient (StrongExtFun.instSetoid (X := X) (Y := Y))

namespace StrongExtHom

/-- Quotient representative of a `StrongExtFun`. -/
def mk {X Y : IneqSet.{u}} (f : StrongExtFun X Y) : StrongExtHom X Y :=
  Quotient.mk StrongExtFun.instSetoid f

@[simp]
lemma mk_eq_mk {X Y : IneqSet.{u}} (f g : StrongExtFun X Y) :
    mk f = mk g ↔ ∀ x : X, f x ≈ g x :=
  Quotient.eq (r := StrongExtFun.instSetoid)

/-- Composition of `StrongExtHom` morphisms. -/
def comp {X Y Z : IneqSet.{u}} (f : StrongExtHom X Y) (g : StrongExtHom Y Z) :
    StrongExtHom X Z :=
  Quotient.liftOn₂ f g (fun f' g' ↦ mk (g'.comp f')) fun f₁ _g₁ _f₂ g₂ hf hg ↦
    Quotient.sound fun x ↦ Setoid.trans (hg (f₁ x)) (g₂.map_rel (hf x))

@[simp]
lemma comp_mk {X Y Z : IneqSet.{u}} (f : StrongExtFun X Y) (g : StrongExtFun Y Z) :
    comp (mk f) (mk g) = mk (g.comp f) := rfl

end StrongExtHom

/-- The category `\mathbf{SetIneq}` of sets with an inequality and strongly extensional
functions. -/
instance IneqSet.instCategory : CategoryTheory.Category.{u, u + 1} IneqSet.{u} where
  Hom := StrongExtHom
  id X := StrongExtHom.mk (StrongExtFun.id X)
  comp := StrongExtHom.comp
  id_comp f := Quotient.inductionOn f fun _ ↦ rfl
  comp_id f := Quotient.inductionOn f fun _ ↦ rfl
  assoc f g h := Quotient.inductionOn₃ f g h fun _ _ _ ↦ rfl

namespace IneqSet

/-- Equality on `\mathbb{V}_0^{\neq}`: mutual inverse strongly extensional
functions witnessing `X =_{\mathbb{V}_0^{\neq}} Y`. -/
def UnivEq (X : IneqSet.{u}) (Y : IneqSet.{v}) : Prop :=
  ∃ (f : StrongExtFun X Y) (g : StrongExtFun Y X),
    (∀ x : X, g (f x) ≈ x) ∧ (∀ y : Y, f (g y) ≈ y)

lemma univEq_refl (X : IneqSet.{u}) : UnivEq X X :=
  ⟨StrongExtFun.id X, StrongExtFun.id X, fun x ↦ Setoid.refl x, fun x ↦ Setoid.refl x⟩

lemma univEq_symm {X : IneqSet.{u}} {Y : IneqSet.{v}} (h : UnivEq X Y) : UnivEq Y X :=
  let ⟨f, g, hfg, hgf⟩ := h
  ⟨g, f, hgf, hfg⟩

lemma univEq_trans {X : IneqSet.{u}} {Y : IneqSet.{v}} {Z : IneqSet.{w}}
    (h₁ : UnivEq X Y) (h₂ : UnivEq Y Z) : UnivEq X Z := by
  rcases h₁ with ⟨f₁, g₁, hfg₁, hgf₁⟩
  rcases h₂ with ⟨f₂, g₂, hfg₂, hgf₂⟩
  exact ⟨f₂.comp f₁, g₁.comp g₂,
    fun x ↦ Setoid.trans (g₁.map_rel (hfg₂ (f₁ x))) (hfg₁ x),
    fun z ↦ Setoid.trans (f₂.map_rel (hgf₁ (g₂ z))) (hgf₂ z)⟩

lemma univEq_iff_nonempty_iso {X Y : IneqSet.{u}} :
    UnivEq X Y ↔ Nonempty (CategoryTheory.Iso X Y) := by
  constructor
  · rintro ⟨f, g, hfg, hgf⟩
    exact ⟨{
      hom := StrongExtHom.mk f
      inv := StrongExtHom.mk g
      hom_inv_id := Quotient.sound hfg
      inv_hom_id := Quotient.sound hgf }⟩
  · rintro ⟨e⟩
    induction h : e.hom using Quotient.inductionOn with | _ f =>
    induction hi : e.inv using Quotient.inductionOn with | _ g =>
    change e.hom = StrongExtHom.mk f at h
    change e.inv = StrongExtHom.mk g at hi
    have h1 : StrongExtHom.comp (StrongExtHom.mk f) (StrongExtHom.mk g) =
        StrongExtHom.mk (StrongExtFun.id X) := by
      rw [← h, ← hi]; exact e.hom_inv_id
    have h2 : StrongExtHom.comp (StrongExtHom.mk g) (StrongExtHom.mk f) =
        StrongExtHom.mk (StrongExtFun.id Y) := by
      rw [← h, ← hi]; exact e.inv_hom_id
    exact ⟨f, g, Quotient.exact h1, Quotient.exact h2⟩

/-! ### 4. Canonical sets with an inequality -/

/-- Canonical product set with inequality `(X × Y, =_{X × Y}, \neq_{X × Y})`. -/
abbrev prod (X : IneqSet.{u}) (Y : IneqSet.{v}) : IneqSet.{max u v} where
  toBishopSet := X.toBishopSet.prod Y.toBishopSet
  neRel := {p | X.ne p.1.1 p.2.1 ∨ Y.ne p.1.2 p.2.2}
  irrefl' _ _ hpq hne := hne.elim (fun hx ↦ X.irrefl hpq.1 hx) (fun hy ↦ Y.irrefl hpq.2 hy)

@[simp]
lemma prod_ne (X : IneqSet.{u}) (Y : IneqSet.{v}) (p q : X × Y) :
    (prod X Y).ne p q ↔ X.ne p.1 q.1 ∨ Y.ne p.2 q.2 := Iff.rfl

/-- Canonical inequality on `\mathbb{F}(X, Y)`: `f \neq g ↔ ∃ x, Y.ne (f x) (g x)`. -/
abbrev funSet (X : BishopSet.{u}) (Y : IneqSet.{v}) : IneqSet.{max u v} where
  toBishopSet := X.funSet Y.toBishopSet
  neRel := {p | ∃ x : X, Y.ne (p.1 x) (p.2 x)}
  irrefl' _ _ hfg hne := by rcases hne with ⟨x, hx⟩; exact Y.irrefl (hfg x) hx

@[simp]
lemma funSet_ne (X : BishopSet.{u}) (Y : IneqSet.{v})
    (f g : BishopFun X Y.toBishopSet) :
    (funSet X Y).ne f g ↔ ∃ x : X, Y.ne (f x) (g x) := Iff.rfl

/-- Canonical inequality on a subset `(A, i_A) ⊆ X`. -/
abbrev sub (X : IneqSet.{u}) {A : Type v} (i : A → X) : IneqSet.{v} where
  toBishopSet := bishopSetComap X.toBishopSet i
  neRel := {p | X.ne (i p.1) (i p.2)}
  irrefl' _ _ haa' hne := X.irrefl haa' hne

@[simp]
lemma sub_ne (X : IneqSet.{u}) {A : Type v} (i : A → X) (a a' : A) :
    (sub X i).ne a a' ↔ X.ne (i a) (i a') := Iff.rfl

/-- Canonical inequality on a `BishopSubset` `(A, i_A) ⊆ X`. -/
abbrev ofBishopSubset (X : IneqSet.{u}) (A : BishopSubset.{v, u} X.toBishopSet) : IneqSet.{v} where
  toBishopSet := A.carrier
  neRel := {p | X.ne (A.emb p.1) (A.emb p.2)}
  irrefl' _ _ haa' hne := X.irrefl (A.emb.map_rel haa') hne

@[simp]
lemma ofBishopSubset_ne (X : IneqSet.{u}) (A : BishopSubset.{v, u} X.toBishopSet)
    (a a' : A.carrier) :
    (ofBishopSubset X A).ne a a' ↔ X.ne (A.emb a) (A.emb a') := Iff.rfl

/-- Canonical inequality on `\mathbb{F}^{\neq}(\mathbf{X}, \mathbf{Y})`. -/
abbrev strongExtFunSet (X : IneqSet.{u}) (Y : IneqSet.{v}) : IneqSet.{max u v} :=
  sub (funSet X.toBishopSet Y) (fun f : StrongExtFun X Y ↦ f.toBishopFun)

lemma strongExtFunSet_ne (X : IneqSet.{u}) (Y : IneqSet.{v})
    (f g : StrongExtFun X Y) :
    (strongExtFunSet X Y).ne f g ↔ ∃ x : X, Y.ne (f x) (g x) := Iff.rfl

/-- The canonical set of real numbers with inequality `\mathbf{R} = (ℝ, =_ℝ, \neq_ℝ)`. -/
abbrev real : IneqSet.{0} where
  toBishopSet := BishopSet.real
  neRel := {p : ℝ × ℝ | |p.1 - p.2| > 0}
  irrefl' (a b : ℝ) hab hne := by
    change a = b at hab
    change |a - b| > 0 at hne
    rw [hab, sub_self, abs_zero] at hne
    exact lt_irrefl 0 hne

@[simp]
lemma real_ne (a b : ℝ) : real.ne a b ↔ |a - b| > 0 := Iff.rfl

lemma real_ne_iff_gt_or_lt (a b : ℝ) : real.ne a b ↔ a > b ∨ a < b := by
  rw [real_ne, gt_iff_lt, abs_pos, sub_ne_zero]
  exact ne_iff_lt_or_gt.trans or_comm

lemma real_ne_iff_ne (a b : ℝ) : real.ne a b ↔ a ≠ b := by
  rw [real_ne, gt_iff_lt, abs_pos, sub_ne_zero]

/-- The canonical inequality on a pseudometric space `(Z, d)`: `d(z, z') > 0`. -/
abbrev ofMetric (Z : Type u) [PseudoMetricSpace Z] : IneqSet.{u} where
  toBishopSet := bishopSetOfMetric Z
  neRel := {p : Z × Z | dist p.1 p.2 > 0}
  irrefl' x y hxy hne := by
    change dist x y = 0 at hxy
    change dist x y > 0 at hne
    rw [hxy] at hne
    exact lt_irrefl 0 hne

@[simp]
lemma ofMetric_ne {Z : Type u} [PseudoMetricSpace Z] (x y : Z) :
    (ofMetric Z).ne x y ↔ dist x y > 0 := Iff.rfl

lemma ofMetric_ne_iff_ne {Z : Type u} [MetricSpace Z] (x y : Z) :
    (ofMetric Z).ne x y ↔ x ≠ y := by
  rw [ofMetric_ne, gt_iff_lt, dist_pos]

/-- The canonical discrete set of natural numbers `\mathbf{N} = (ℕ, =_ℕ, \neq_ℕ)`. -/
abbrev nat : IneqSet.{0} where
  toBishopSet := BishopSet.nat
  neRel := {p : ℕ × ℕ | p.1 ≠ p.2}
  irrefl' _ _ hab hne := hne hab

@[simp]
lemma nat_ne (m n : ℕ) : nat.ne m n ↔ m ≠ n := Iff.rfl

/-- The canonical two-element set `\mathbf{2} = (\mathbb{2}, =_{\mathbb{2}}, \neq_{\mathbb{2}})`. -/
abbrev bool2 : IneqSet.{0} := sub nat (Subtype.val : {x : ℕ // x = 0 ∨ x = 1} → ℕ)

lemma bool2_ne (a b : {x : ℕ // x = 0 ∨ x = 1}) : bool2.ne a b ↔ a.1 ≠ b.1 := Iff.rfl

lemma bool2_rel (a b : {x : ℕ // x = 0 ∨ x = 1}) :
    bool2.toBishopSet.setoid.r a b ↔ a.1 = b.1 := Iff.rfl

/-- The canonical pseudometric inequality on `(Z, d)` is an apartness relation. -/
lemma isApartness_ofMetric (Z : Type u) [PseudoMetricSpace Z] : (ofMetric Z).IsApartness := by
  refine ⟨fun x y hxy ↦ ?_, fun x y hxy z ↦ ?_⟩
  · rw [ofMetric_ne, dist_comm]; exact hxy
  · by_contra hcon
    push Not at hcon
    have hzx : dist z x = 0 := le_antisymm (not_lt.mp hcon.1) dist_nonneg
    have hzy : dist z y = 0 := le_antisymm (not_lt.mp hcon.2) dist_nonneg
    have hle : dist x y ≤ 0 :=
      (dist_triangle x z y).trans (by rw [dist_comm x z, hzx, hzy, add_zero])
    exact not_lt.mpr hle hxy

/-- The canonical pseudometric inequality on `(Z, d)` is tight. -/
lemma isTight_ofMetric (Z : Type u) [PseudoMetricSpace Z] : (ofMetric Z).IsTight := by
  intro x y hne
  change dist x y = 0
  exact le_antisymm (not_lt.mp hne) dist_nonneg

/-- The canonical inequality on `ℝ` is an apartness relation. -/
lemma isApartness_real : real.IsApartness := by
  refine ⟨fun (a b : ℝ) hab ↦ ?_, fun (a b : ℝ) hab (z : ℝ) ↦ ?_⟩
  · rw [real_ne, abs_sub_comm]; exact hab
  · by_contra hcon
    push Not at hcon
    have hza : z = a := sub_eq_zero.mp (abs_nonpos_iff.mp (not_lt.mp hcon.1))
    have hzb : z = b := sub_eq_zero.mp (abs_nonpos_iff.mp (not_lt.mp hcon.2))
    have hab' : |a - b| > 0 := hab
    rw [← hza, ← hzb, sub_self, abs_zero] at hab'
    exact lt_irrefl 0 hab'

/-- The canonical inequality on `ℝ` is tight. -/
lemma isTight_real : real.IsTight := by
  intro (a : ℝ) (b : ℝ) hne
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (not_lt.mp hne))

/-- The canonical inequality on `ℕ` is discrete. -/
lemma isDiscrete_nat : nat.IsDiscrete := fun m n ↦ eq_or_ne m n

/-- The canonical inequality on `ℕ` is an apartness relation. -/
lemma isApartness_nat : nat.IsApartness := isDiscrete_nat.isApartness

/-- The canonical inequality on `ℕ` is tight. -/
lemma isTight_nat : nat.IsTight := isDiscrete_nat.isTight

/-- The canonical inequality on `\mathbf{2}` is discrete. -/
lemma isDiscrete_bool2 : bool2.IsDiscrete := by
  intro a b
  change a.1 = b.1 ∨ a.1 ≠ b.1
  exact eq_or_ne a.1 b.1

/-- The canonical inequality on `\mathbf{2}` is an apartness relation. -/
lemma isApartness_bool2 : bool2.IsApartness := isDiscrete_bool2.isApartness

/-- The canonical inequality on `\mathbf{2}` is tight. -/
lemma isTight_bool2 : bool2.IsTight := isDiscrete_bool2.isTight

/-- The canonical product of two apartness sets carries an apartness relation. -/
lemma prod_isApartness {X : IneqSet.{u}} {Y : IneqSet.{v}}
    (hX : X.IsApartness) (hY : Y.IsApartness) : (prod X Y).IsApartness := by
  refine ⟨fun p q hpq ↦ hpq.elim (fun hx ↦ Or.inl (hX.1 hx)) (fun hy ↦ Or.inr (hY.1 hy)),
    fun p q hpq r ↦ ?_⟩
  rcases hpq with hx | hy
  · exact (hX.2 hx r.1).imp Or.inl Or.inl
  · exact (hY.2 hy r.2).imp Or.inr Or.inr

/-- The canonical product of two tight sets with inequality is tight. -/
lemma prod_isTight {X : IneqSet.{u}} {Y : IneqSet.{v}}
    (hX : X.IsTight) (hY : Y.IsTight) : (prod X Y).IsTight := by
  intro p q hne
  change ¬ (X.ne p.1 q.1 ∨ Y.ne p.2 q.2) at hne
  rw [not_or] at hne
  exact ⟨hX hne.1, hY hne.2⟩

end IneqSet

namespace StrongExtFun

/-- First projection `X × Y → X` is strongly extensional (`main.tex:1257`). -/
def fst (X : IneqSet.{u}) (Y : IneqSet.{v}) : StrongExtFun (X.prod Y) X where
  toBishopFun := BishopFun.fst X.toBishopSet Y.toBishopSet
  strongExt' _ _ h := Or.inl h

@[simp, grind =]
lemma fst_apply (X : IneqSet.{u}) (Y : IneqSet.{v}) (p : X × Y) :
    fst X Y p = p.1 := rfl

/-- Second projection `X × Y → Y` is strongly extensional (`main.tex:1257`). -/
def snd (X : IneqSet.{u}) (Y : IneqSet.{v}) : StrongExtFun (X.prod Y) Y where
  toBishopFun := BishopFun.snd X.toBishopSet Y.toBishopSet
  strongExt' _ _ h := Or.inr h

@[simp, grind =]
lemma snd_apply (X : IneqSet.{u}) (Y : IneqSet.{v}) (p : X × Y) :
    snd X Y p = p.2 := rfl

/-- Canonical subset embedding `i_A : A → X` is strongly extensional (`main.tex:1258`). -/
def subIncl (X : IneqSet.{u}) {A : Type v} (i : A → X) :
    StrongExtFun (X.sub i) X where
  toBishopFun := bishopFunComapIncl X.toBishopSet i
  strongExt' _ _ h := h

@[simp, grind =]
lemma subIncl_apply (X : IneqSet.{u}) {A : Type v} (i : A → X) (a : A) :
    subIncl X i a = i a := rfl

/-- Canonical subset embedding `i_A : A → X` of a `BishopSubset` is strongly extensional
(`main.tex:1258`). -/
def bishopSubsetIncl (X : IneqSet.{u}) (A : BishopSubset.{v, u} X.toBishopSet) :
    StrongExtFun (X.ofBishopSubset A) X where
  toBishopFun := A.emb
  strongExt' _ _ h := h

@[simp, grind =]
lemma bishopSubsetIncl_apply (X : IneqSet.{u}) (A : BishopSubset.{v, u} X.toBishopSet)
    (a : A.carrier) :
    bishopSubsetIncl X A a = A.emb a := rfl

end StrongExtFun

/-! ### 5. Separating non-examples (`main.tex:1201-1205`) -/

/-- Witness of a non-extensional property on rational Cauchy sequences (`main.tex:1203-1205`):
for `q = 0 : ℚ`, `P(x) := (x 0 = 0)` is not invariant under Cauchy equivalence. -/
theorem not_extensional_cauSeq_zero :
    ∃ x y : CauSeq ℚ abs, x ≈ y ∧ x 0 = 0 ∧ y 0 ≠ 0 := by
  let x : CauSeq ℚ abs := CauSeq.const abs 0
  let y : CauSeq ℚ abs := ⟨fun n ↦ if n = 0 then 1 else 0, by
    intro ε hε
    refine ⟨1, fun j hj ↦ ?_⟩
    have hj0 : j ≠ 0 := Nat.ne_of_gt hj
    simp [hj0, hε]⟩
  refine ⟨x, y, ?_, rfl, by change (1 : ℚ) ≠ 0; norm_num⟩
  intro ε hε
  refine ⟨1, fun j hj ↦ ?_⟩
  have hj0 : j ≠ 0 := Nat.ne_of_gt hj
  change |(0 : ℚ) - (if j = 0 then (1 : ℚ) else 0)| < ε
  simpa [hj0] using hε

/-- An `IneqSet` on `Fin 3` with `0 ≈ 1` and `neRel = {(0, 2)}` satisfying `(\mathrm{Ineq}_1)`
while failing extensionality `(\mathrm{Ineq}_2)` and symmetry `(\mathrm{Ineq}_4)`. -/
def fin3NonExtIneqSet : IneqSet.{0} :=
  @IneqSet.of (Fin 3)
    { r := fun a b ↦ a = b ∨ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)
      iseqv :=
        ⟨fun _ ↦ Or.inl rfl,
         fun h ↦ by rcases h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp,
         fun h₁ h₂ ↦ by
           rcases h₁ with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
             rcases h₂ with rfl | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ <;> simp_all⟩ }
    {p : Fin 3 × Fin 3 | p.1 = 0 ∧ p.2 = 2}
    (by
      intro a b hab ⟨ha, hb⟩
      rcases hab with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all)

lemma not_isExtensional_fin3NonExtIneqSet : ¬ fin3NonExtIneqSet.IsExtensional := by
  intro h
  have h01 : fin3NonExtIneqSet.toBishopSet.setoid.r (0 : Fin 3) (1 : Fin 3) :=
    Or.inr (Or.inl ⟨rfl, rfl⟩)
  have h22 : fin3NonExtIneqSet.toBishopSet.setoid.r (2 : Fin 3) (2 : Fin 3) := Or.inl rfl
  have h02 : fin3NonExtIneqSet.ne (0 : Fin 3) (2 : Fin 3) := ⟨rfl, rfl⟩
  have h12 : fin3NonExtIneqSet.ne (1 : Fin 3) (2 : Fin 3) := h h01 h22 h02
  exact absurd h12.1 (by decide)

/-- A concrete non-discrete, non-tight `IneqSet` on `Bool` equipped with the empty inequality. -/
def boolEmptyIneqSet : IneqSet.{0} :=
  @IneqSet.of Bool ⊥ ∅ (fun _ _ _ h ↦ h)

lemma boolEmptyIneqSet_isApartness : boolEmptyIneqSet.IsApartness :=
  ⟨fun _ _ h ↦ False.elim h, fun _ _ h _ ↦ False.elim h⟩

lemma not_isDiscrete_boolEmptyIneqSet : ¬ boolEmptyIneqSet.IsDiscrete := by
  intro h
  rcases h true false with heq | hne
  · exact Bool.noConfusion heq
  · exact hne

lemma not_isTight_boolEmptyIneqSet : ¬ boolEmptyIneqSet.IsTight := by
  intro h
  have heq : boolEmptyIneqSet.toBishopSet.setoid.r true false := h (fun hne ↦ hne)
  exact Bool.noConfusion heq

end Papers.arxiv_2208_07826
