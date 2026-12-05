module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Talal H. Alrawajfeh, "A Logical Analysis of Universal Properties", arXiv:2201.03075v2
(submitted 2022-01-09, updated 2022-02-14), https://arxiv.org/abs/2201.03075. Original paper
copyright (c) 2022 Talal H. Alrawajfeh, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.CategoryTheory.Iso
public import Mathlib.Order.Antisymmetrization

/-!
# A Logical Analysis of Universal Properties: Core Definitions

Core definitions and same-file unfolding APIs for Talal H. Alrawajfeh,
*"A Logical Analysis of Universal Properties"* (`arXiv:2201.03075v2`, submitted `2022-01-09`,
updated `2022-02-14`, https://arxiv.org/abs/2201.03075).

This module defines relation-based and predicate-based notions of universality across equality,
propositional logic, category theory, and preorders, together with their `*_def` equations and
`@[simp, grind =]` `*_iff` characterizations. All definitions live in a non-`@[expose]`
`public section` so downstream modules interact solely through the exported `_def` and `_iff` APIs.

## Main declarations

- Equality universality: `Papers.arxiv_2201_03075.IsEqUniversal`,
  `Papers.arxiv_2201_03075.isEqUniversal_def`, `Papers.arxiv_2201_03075.isEqUniversal_iff`,
  `Papers.arxiv_2201_03075.isEqUniversal_iff_existsUnique_and`.
- Propositional universality: `Papers.arxiv_2201_03075.IsPropEquivUniversal`,
  `Papers.arxiv_2201_03075.IsPropImplUniversal`, `Papers.arxiv_2201_03075.IsPropDualImplUniversal`
  (with `*_def` and `*_iff`).
- Categorical universality: `Papers.arxiv_2201_03075.IsCatIsoUniversal`,
  `Papers.arxiv_2201_03075.IsCatUniqueArrowUniversal`,
  `Papers.arxiv_2201_03075.IsCatDualUniqueArrowUniversal` (with `*_def` and `*_iff`), plus
  `Papers.arxiv_2201_03075.exists_unique_hom_iff_nonempty_unique` and
  `Papers.arxiv_2201_03075.exists_unique_hom_iff_existsUnique`.
- Preorder universality and implication relations:
  `Papers.arxiv_2201_03075.IsPreorderRelUniversal`, `Papers.arxiv_2201_03075.relOfImpliesLe`,
  `Papers.arxiv_2201_03075.relOfImpliesGe` (with `*_def` and `*_iff`).
- Property-induced relations and predicate universality: `Papers.arxiv_2201_03075.propRelBoth`,
  `Papers.arxiv_2201_03075.propRelSep`, `Papers.arxiv_2201_03075.propRel`,
  `Papers.arxiv_2201_03075.IsPredUniversal`, `Papers.arxiv_2201_03075.IsPredUMPUnamended`,
  `Papers.arxiv_2201_03075.IsPredUMPDualUnamended`, `Papers.arxiv_2201_03075.IsPredUMP`,
  `Papers.arxiv_2201_03075.IsPredUMPDual` (with `*_def` and `*_iff`).

## Source correspondence

- Definition 2.1: `Papers.arxiv_2201_03075.IsEqUniversal`,
  `Papers.arxiv_2201_03075.isEqUniversal_def`, `Papers.arxiv_2201_03075.isEqUniversal_iff`,
  `Papers.arxiv_2201_03075.isEqUniversal_iff_existsUnique_and`.
- Equation (1): `Papers.arxiv_2201_03075.IsPropEquivUniversal`,
  `Papers.arxiv_2201_03075.isPropEquivUniversal_def`,
  `Papers.arxiv_2201_03075.isPropEquivUniversal_iff`.
- Equation (2) (and dual `\impliedby`):
  `Papers.arxiv_2201_03075.IsPropImplUniversal`,
  `Papers.arxiv_2201_03075.IsPropDualImplUniversal` (with `*_def` and `*_iff`).
- Equation (3): `Papers.arxiv_2201_03075.IsCatIsoUniversal`,
  `Papers.arxiv_2201_03075.isCatIsoUniversal_def`,
  `Papers.arxiv_2201_03075.isCatIsoUniversal_iff`.
- Equation (4) (and dual `\dashleftarrow`):
  `Papers.arxiv_2201_03075.IsCatUniqueArrowUniversal`,
  `Papers.arxiv_2201_03075.IsCatDualUniqueArrowUniversal` (with `*_def` and `*_iff`),
  `Papers.arxiv_2201_03075.exists_unique_hom_iff_nonempty_unique`,
  `Papers.arxiv_2201_03075.exists_unique_hom_iff_existsUnique`.
- Definition 3.1: `Papers.arxiv_2201_03075.IsPreorderRelUniversal`,
  `Papers.arxiv_2201_03075.isPreorderRelUniversal_def`,
  `Papers.arxiv_2201_03075.isPreorderRelUniversal_iff`.
- Remark 3.2: `Papers.arxiv_2201_03075.relOfImpliesLe`,
  `Papers.arxiv_2201_03075.relOfImpliesGe` (with `*_def` and `*_iff`).
- Section 4 (`R(a,b) := P(a) \land P(b)`, `P(a) \land \neg P(b)`, `\phi(P(a), P(b))`):
  `Papers.arxiv_2201_03075.propRelBoth`, `Papers.arxiv_2201_03075.propRelSep`,
  `Papers.arxiv_2201_03075.propRel` (with `*_def` and `*_iff`).
- Definition 4.1: `Papers.arxiv_2201_03075.IsPredUniversal`,
  `Papers.arxiv_2201_03075.isPredUniversal_def`, `Papers.arxiv_2201_03075.isPredUniversal_iff`.
- Remark 4.2 and Proposition 4.3:
  `Papers.arxiv_2201_03075.IsPredUMPUnamended`, `Papers.arxiv_2201_03075.IsPredUMPDualUnamended`,
  `Papers.arxiv_2201_03075.IsPredUMP`, `Papers.arxiv_2201_03075.IsPredUMPDual` (with `*_def` and
  `*_iff`).
-/

public section

namespace Papers.arxiv_2201_03075

universe v u

section EqUniversal

/-- An element `u : C` is `R`-universal with respect to equality if `∀ x, R x u` holds and every
`v : C` satisfying `∀ x, R x v` equals `u`. -/
def IsEqUniversal {C : Type u} (R : C → C → Prop) (u : C) : Prop :=
  (∀ x, R x u) ∧ ∀ v, (∀ x, R x v) → v = u

/-- Definitional formula for `Papers.arxiv_2201_03075.IsEqUniversal`. -/
theorem isEqUniversal_def {C : Type u} (R : C → C → Prop) (u : C) :
    IsEqUniversal R u = ((∀ x, R x u) ∧ ∀ v, (∀ x, R x v) → v = u) := by
  rfl

/-- Characterization of `Papers.arxiv_2201_03075.IsEqUniversal`. -/
@[simp, grind =]
theorem isEqUniversal_iff {C : Type u} {R : C → C → Prop} {u : C} :
    IsEqUniversal R u ↔ (∀ x, R x u) ∧ ∀ v, (∀ x, R x v) → v = u :=
  Iff.rfl

/-- An element `u : C` is `R`-universal with respect to equality if and only if there exists a
unique `v : C` satisfying `∀ x, R x v` and `u` itself satisfies `∀ x, R x u`. -/
theorem isEqUniversal_iff_existsUnique_and {C : Type u} {R : C → C → Prop} {u : C} :
    IsEqUniversal R u ↔ (∃! v, ∀ x, R x v) ∧ ∀ x, R x u := by
  rw [isEqUniversal_iff]
  exact ⟨fun ⟨hu, huniq⟩ ↦ ⟨⟨u, hu, huniq⟩, hu⟩,
    fun ⟨⟨_, _, hvuniq⟩, hu⟩ ↦ ⟨hu, fun w hw ↦ (hvuniq w hw).trans (hvuniq u hu).symm⟩⟩

end EqUniversal

section PropUniversal

/-- A proposition `u` is `R`-universal with respect to logical equivalence if `∀ x, R x u` holds
and every proposition `v` satisfying `∀ x, R x v` is logically equivalent to `u`. -/
def IsPropEquivUniversal (R : Prop → Prop → Prop) (u : Prop) : Prop :=
  (∀ x, R x u) ∧ ∀ v, (∀ x, R x v) → (v ↔ u)

/-- Definitional formula for `Papers.arxiv_2201_03075.IsPropEquivUniversal`. -/
theorem isPropEquivUniversal_def (R : Prop → Prop → Prop) (u : Prop) :
    IsPropEquivUniversal R u = ((∀ x, R x u) ∧ ∀ v, (∀ x, R x v) → (v ↔ u)) := by
  rfl

/-- Characterization of `Papers.arxiv_2201_03075.IsPropEquivUniversal`. -/
@[simp, grind =]
theorem isPropEquivUniversal_iff {R : Prop → Prop → Prop} {u : Prop} :
    IsPropEquivUniversal R u ↔ (∀ x, R x u) ∧ ∀ v, (∀ x, R x v) → (v ↔ u) :=
  Iff.rfl

/-- A proposition `u` is `R`-universal with respect to implication if `∀ x, R x u` holds and
every proposition `v` satisfying `∀ x, R x v` implies `u`. -/
def IsPropImplUniversal (R : Prop → Prop → Prop) (u : Prop) : Prop :=
  (∀ x, R x u) ∧ ∀ v, (∀ x, R x v) → (v → u)

/-- Definitional formula for `Papers.arxiv_2201_03075.IsPropImplUniversal`. -/
theorem isPropImplUniversal_def (R : Prop → Prop → Prop) (u : Prop) :
    IsPropImplUniversal R u = ((∀ x, R x u) ∧ ∀ v, (∀ x, R x v) → (v → u)) := by
  rfl

/-- Characterization of `Papers.arxiv_2201_03075.IsPropImplUniversal`. -/
@[simp, grind =]
theorem isPropImplUniversal_iff {R : Prop → Prop → Prop} {u : Prop} :
    IsPropImplUniversal R u ↔ (∀ x, R x u) ∧ ∀ v, (∀ x, R x v) → (v → u) :=
  Iff.rfl

/-- A proposition `u` is `R`-universal with respect to reverse implication if `∀ x, R x u` holds
and `u` implies every proposition `v` satisfying `∀ x, R x v`. -/
def IsPropDualImplUniversal (R : Prop → Prop → Prop) (u : Prop) : Prop :=
  (∀ x, R x u) ∧ ∀ v, (∀ x, R x v) → (u → v)

/-- Definitional formula for `Papers.arxiv_2201_03075.IsPropDualImplUniversal`. -/
theorem isPropDualImplUniversal_def (R : Prop → Prop → Prop) (u : Prop) :
    IsPropDualImplUniversal R u = ((∀ x, R x u) ∧ ∀ v, (∀ x, R x v) → (u → v)) := by
  rfl

/-- Characterization of `Papers.arxiv_2201_03075.IsPropDualImplUniversal`. -/
@[simp, grind =]
theorem isPropDualImplUniversal_iff {R : Prop → Prop → Prop} {u : Prop} :
    IsPropDualImplUniversal R u ↔ (∀ x, R x u) ∧ ∀ v, (∀ x, R x v) → (u → v) :=
  Iff.rfl

end PropUniversal

section CategoryUniversal

open CategoryTheory

/-- An object `u : C` in a category is `R`-universal up to isomorphism if `∀ x, R x u` holds and
every object `v : C` satisfying `∀ x, R x v` is isomorphic to `u`. -/
def IsCatIsoUniversal {C : Type u} [Category.{v} C] (R : C → C → Prop) (u : C) : Prop :=
  (∀ x, R x u) ∧ ∀ v, (∀ x, R x v) → Nonempty (v ≅ u)

/-- Definitional formula for `Papers.arxiv_2201_03075.IsCatIsoUniversal`. -/
theorem isCatIsoUniversal_def {C : Type u} [Category.{v} C] (R : C → C → Prop) (u : C) :
    IsCatIsoUniversal R u = ((∀ x, R x u) ∧ ∀ v, (∀ x, R x v) → Nonempty (v ≅ u)) := by
  rfl

/-- Characterization of `Papers.arxiv_2201_03075.IsCatIsoUniversal`. -/
@[simp, grind =]
theorem isCatIsoUniversal_iff {C : Type u} [Category.{v} C] {R : C → C → Prop} {u : C} :
    IsCatIsoUniversal R u ↔ (∀ x, R x u) ∧ ∀ v, (∀ x, R x v) → Nonempty (v ≅ u) :=
  Iff.rfl

/-- An object `u : C` in a category is `R`-universal with respect to a unique incoming morphism
if `∀ x, R x u` holds and every object `v : C` satisfying `∀ x, R x v` admits a unique morphism
`v ⟶ u`. -/
def IsCatUniqueArrowUniversal {C : Type u} [Category.{v} C] (R : C → C → Prop) (u : C) : Prop :=
  (∀ x, R x u) ∧ ∀ v, (∀ x, R x v) → ∃ m : v ⟶ u, ∀ m' : v ⟶ u, m' = m

/-- Definitional formula for `Papers.arxiv_2201_03075.IsCatUniqueArrowUniversal`. -/
theorem isCatUniqueArrowUniversal_def {C : Type u} [Category.{v} C] (R : C → C → Prop)
    (u : C) :
    IsCatUniqueArrowUniversal R u =
      ((∀ x, R x u) ∧ ∀ v, (∀ x, R x v) → ∃ m : v ⟶ u, ∀ m' : v ⟶ u, m' = m) := by
  rfl

/-- Characterization of `Papers.arxiv_2201_03075.IsCatUniqueArrowUniversal`. -/
@[simp, grind =]
theorem isCatUniqueArrowUniversal_iff {C : Type u} [Category.{v} C] {R : C → C → Prop} {u : C} :
    IsCatUniqueArrowUniversal R u ↔
      (∀ x, R x u) ∧ ∀ v, (∀ x, R x v) → ∃ m : v ⟶ u, ∀ m' : v ⟶ u, m' = m :=
  Iff.rfl

/-- An object `u : C` in a category is `R`-universal with respect to a unique outgoing morphism
if `∀ x, R x u` holds and every object `v : C` satisfying `∀ x, R x v` admits a unique morphism
`u ⟶ v`. -/
def IsCatDualUniqueArrowUniversal {C : Type u} [Category.{v} C] (R : C → C → Prop)
    (u : C) : Prop :=
  (∀ x, R x u) ∧ ∀ v, (∀ x, R x v) → ∃ m : u ⟶ v, ∀ m' : u ⟶ v, m' = m

/-- Definitional formula for `Papers.arxiv_2201_03075.IsCatDualUniqueArrowUniversal`. -/
theorem isCatDualUniqueArrowUniversal_def {C : Type u} [Category.{v} C] (R : C → C → Prop)
    (u : C) :
    IsCatDualUniqueArrowUniversal R u =
      ((∀ x, R x u) ∧ ∀ v, (∀ x, R x v) → ∃ m : u ⟶ v, ∀ m' : u ⟶ v, m' = m) := by
  rfl

/-- Characterization of `Papers.arxiv_2201_03075.IsCatDualUniqueArrowUniversal`. -/
@[simp, grind =]
theorem isCatDualUniqueArrowUniversal_iff {C : Type u} [Category.{v} C] {R : C → C → Prop}
    {u : C} :
    IsCatDualUniqueArrowUniversal R u ↔
      (∀ x, R x u) ∧ ∀ v, (∀ x, R x v) → ∃ m : u ⟶ v, ∀ m' : u ⟶ v, m' = m :=
  Iff.rfl

/-- Existence of a unique morphism `X ⟶ Y` holds if and only if `Unique (X ⟶ Y)` is
inhabited. -/
theorem exists_unique_hom_iff_nonempty_unique {C : Type u} [Category.{v} C] {X Y : C} :
    (∃ m : X ⟶ Y, ∀ m' : X ⟶ Y, m' = m) ↔ Nonempty (Unique (X ⟶ Y)) :=
  ⟨fun ⟨m, hm⟩ ↦ ⟨{ default := m, uniq := hm }⟩, fun ⟨h⟩ ↦ ⟨h.default, h.uniq⟩⟩

/-- Existence of a unique morphism `X ⟶ Y` holds if and only if `∃! _ : X ⟶ Y, True`. -/
theorem exists_unique_hom_iff_existsUnique {C : Type u} [Category.{v} C] {X Y : C} :
    (∃ m : X ⟶ Y, ∀ m' : X ⟶ Y, m' = m) ↔ (∃! _ : X ⟶ Y, True) :=
  ⟨fun ⟨m, hm⟩ ↦ ⟨m, trivial, fun m' _ ↦ hm m'⟩,
    fun ⟨m, _, hm⟩ ↦ ⟨m, fun m' ↦ hm m' trivial⟩⟩

end CategoryUniversal

section PropRel

/-- The symmetric conjunction relation induced by a predicate `P`: `P a ∧ P b`. -/
def propRelBoth {C : Type u} (P : C → Prop) (a b : C) : Prop :=
  P a ∧ P b

/-- Definitional formula for `Papers.arxiv_2201_03075.propRelBoth`. -/
theorem propRelBoth_def {C : Type u} (P : C → Prop) :
    propRelBoth P = fun a b ↦ P a ∧ P b := by
  rfl

/-- Characterization of `Papers.arxiv_2201_03075.propRelBoth`. -/
@[simp, grind =]
theorem propRelBoth_iff {C : Type u} {P : C → Prop} {a b : C} :
    propRelBoth P a b ↔ P a ∧ P b :=
  Iff.rfl

/-- The separating relation induced by a predicate `P`: `P a ∧ ¬ P b`. -/
def propRelSep {C : Type u} (P : C → Prop) (a b : C) : Prop :=
  P a ∧ ¬ P b

/-- Definitional formula for `Papers.arxiv_2201_03075.propRelSep`. -/
theorem propRelSep_def {C : Type u} (P : C → Prop) :
    propRelSep P = fun a b ↦ P a ∧ ¬ P b := by
  rfl

/-- Characterization of `Papers.arxiv_2201_03075.propRelSep`. -/
@[simp, grind =]
theorem propRelSep_iff {C : Type u} {P : C → Prop} {a b : C} :
    propRelSep P a b ↔ P a ∧ ¬ P b :=
  Iff.rfl

/-- The binary relation induced by a predicate `P` and a binary propositional connective `φ`:
`φ (P a) (P b)`. -/
def propRel {C : Type u} (φ : Prop → Prop → Prop) (P : C → Prop) (a b : C) : Prop :=
  φ (P a) (P b)

/-- Definitional formula for `Papers.arxiv_2201_03075.propRel`. -/
theorem propRel_def {C : Type u} (φ : Prop → Prop → Prop) (P : C → Prop) :
    propRel φ P = fun a b ↦ φ (P a) (P b) := by
  rfl

/-- Characterization of `Papers.arxiv_2201_03075.propRel`. -/
@[simp, grind =]
theorem propRel_iff {C : Type u} {φ : Prop → Prop → Prop} {P : C → Prop} {a b : C} :
    propRel φ P a b ↔ φ (P a) (P b) :=
  Iff.rfl

end PropRel

section PreorderUniversal

/-- An element `u : C` of a preorder is `R`-universal with respect to the preorder if `∀ x, R x u`
holds and any `v : C` satisfying `∀ x, R x v` is `≤`-equivalent to `u`. -/
def IsPreorderRelUniversal {C : Type u} [Preorder C] (R : C → C → Prop) (u : C) : Prop :=
  (∀ x, R x u) ∧ ∀ v, (∀ x, R x v) → AntisymmRel (· ≤ ·) v u

/-- Definitional formula for `Papers.arxiv_2201_03075.IsPreorderRelUniversal`. -/
theorem isPreorderRelUniversal_def {C : Type u} [Preorder C] (R : C → C → Prop) (u : C) :
    IsPreorderRelUniversal R u =
      ((∀ x, R x u) ∧ ∀ v, (∀ x, R x v) → AntisymmRel (· ≤ ·) v u) := by
  rfl

/-- Characterization of `Papers.arxiv_2201_03075.IsPreorderRelUniversal`. -/
@[simp, grind =]
theorem isPreorderRelUniversal_iff {C : Type u} [Preorder C] {R : C → C → Prop} {u : C} :
    IsPreorderRelUniversal R u ↔
      (∀ x, R x u) ∧ ∀ v, (∀ x, R x v) → AntisymmRel (· ≤ ·) v u :=
  Iff.rfl

/-- The relation derived from `Q` by requiring `Q a b → a ≤ b`. -/
def relOfImpliesLe {C : Type u} [Preorder C] (Q : C → C → Prop) (a b : C) : Prop :=
  Q a b → a ≤ b

/-- Definitional formula for `Papers.arxiv_2201_03075.relOfImpliesLe`. -/
theorem relOfImpliesLe_def {C : Type u} [Preorder C] (Q : C → C → Prop) :
    relOfImpliesLe Q = fun a b ↦ Q a b → a ≤ b := by
  rfl

/-- Characterization of `Papers.arxiv_2201_03075.relOfImpliesLe`. -/
@[simp, grind =]
theorem relOfImpliesLe_iff {C : Type u} [Preorder C] {Q : C → C → Prop} {a b : C} :
    relOfImpliesLe Q a b ↔ (Q a b → a ≤ b) :=
  Iff.rfl

/-- The dual relation derived from `Q` by requiring `Q a b → b ≤ a`. -/
def relOfImpliesGe {C : Type u} [Preorder C] (Q : C → C → Prop) (a b : C) : Prop :=
  Q a b → b ≤ a

/-- Definitional formula for `Papers.arxiv_2201_03075.relOfImpliesGe`. -/
theorem relOfImpliesGe_def {C : Type u} [Preorder C] (Q : C → C → Prop) :
    relOfImpliesGe Q = fun a b ↦ Q a b → b ≤ a := by
  rfl

/-- Characterization of `Papers.arxiv_2201_03075.relOfImpliesGe`. -/
@[simp, grind =]
theorem relOfImpliesGe_iff {C : Type u} [Preorder C] {Q : C → C → Prop} {a b : C} :
    relOfImpliesGe Q a b ↔ (Q a b → b ≤ a) :=
  Iff.rfl

/-- An element `u : C` of a preorder is `P`-universal with respect to a connective `φ` if `P u`,
`∀ x, φ (P x) (P u)`, and any `v : C` satisfying `∀ x, φ (P x) (P v)` is `≤`-equivalent to
`u`. -/
def IsPredUniversal {C : Type u} [Preorder C] (P : C → Prop) (φ : Prop → Prop → Prop)
    (u : C) : Prop :=
  P u ∧ (∀ x, φ (P x) (P u)) ∧ ∀ v, (∀ x, φ (P x) (P v)) → AntisymmRel (· ≤ ·) v u

/-- Definitional formula for `Papers.arxiv_2201_03075.IsPredUniversal`. -/
theorem isPredUniversal_def {C : Type u} [Preorder C] (P : C → Prop) (φ : Prop → Prop → Prop)
    (u : C) :
    IsPredUniversal P φ u =
      (P u ∧ (∀ x, φ (P x) (P u)) ∧ ∀ v, (∀ x, φ (P x) (P v)) → AntisymmRel (· ≤ ·) v u) := by
  rfl

/-- Characterization of `Papers.arxiv_2201_03075.IsPredUniversal`. -/
@[simp, grind =]
theorem isPredUniversal_iff {C : Type u} [Preorder C] {P : C → Prop} {φ : Prop → Prop → Prop}
    {u : C} :
    IsPredUniversal P φ u ↔
      P u ∧ (∀ x, φ (P x) (P u)) ∧ ∀ v, (∀ x, φ (P x) (P v)) → AntisymmRel (· ≤ ·) v u :=
  Iff.rfl

/-- Unamended predicate-UMP condition requiring `P u`, `∀ x, P x ∧ P u → x ≤ u`, and
`∀ v, (∀ x, P x ∧ P v → x ≤ v) → AntisymmRel (· ≤ ·) v u` (without guarding `v` by `P v`). -/
def IsPredUMPUnamended {C : Type u} [Preorder C] (P : C → Prop) (u : C) : Prop :=
  P u ∧ (∀ x, P x ∧ P u → x ≤ u) ∧ ∀ v, (∀ x, P x ∧ P v → x ≤ v) → AntisymmRel (· ≤ ·) v u

/-- Definitional formula for `Papers.arxiv_2201_03075.IsPredUMPUnamended`. -/
theorem isPredUMPUnamended_def {C : Type u} [Preorder C] (P : C → Prop) (u : C) :
    IsPredUMPUnamended P u =
      (P u ∧ (∀ x, P x ∧ P u → x ≤ u) ∧
        ∀ v, (∀ x, P x ∧ P v → x ≤ v) → AntisymmRel (· ≤ ·) v u) := by
  rfl

/-- Characterization of `Papers.arxiv_2201_03075.IsPredUMPUnamended`. -/
@[simp, grind =]
theorem isPredUMPUnamended_iff {C : Type u} [Preorder C] {P : C → Prop} {u : C} :
    IsPredUMPUnamended P u ↔
      P u ∧ (∀ x, P x ∧ P u → x ≤ u) ∧
        ∀ v, (∀ x, P x ∧ P v → x ≤ v) → AntisymmRel (· ≤ ·) v u :=
  Iff.rfl

/-- Unamended dual predicate-UMP condition requiring `P u`, `∀ x, P x ∧ P u → u ≤ x`, and
`∀ v, (∀ x, P x ∧ P v → v ≤ x) → AntisymmRel (· ≤ ·) v u` (without guarding `v` by `P v`). -/
def IsPredUMPDualUnamended {C : Type u} [Preorder C] (P : C → Prop) (u : C) : Prop :=
  P u ∧ (∀ x, P x ∧ P u → u ≤ x) ∧ ∀ v, (∀ x, P x ∧ P v → v ≤ x) → AntisymmRel (· ≤ ·) v u

/-- Definitional formula for `Papers.arxiv_2201_03075.IsPredUMPDualUnamended`. -/
theorem isPredUMPDualUnamended_def {C : Type u} [Preorder C] (P : C → Prop) (u : C) :
    IsPredUMPDualUnamended P u =
      (P u ∧ (∀ x, P x ∧ P u → u ≤ x) ∧
        ∀ v, (∀ x, P x ∧ P v → v ≤ x) → AntisymmRel (· ≤ ·) v u) := by
  rfl

/-- Characterization of `Papers.arxiv_2201_03075.IsPredUMPDualUnamended`. -/
@[simp, grind =]
theorem isPredUMPDualUnamended_iff {C : Type u} [Preorder C] {P : C → Prop} {u : C} :
    IsPredUMPDualUnamended P u ↔
      P u ∧ (∀ x, P x ∧ P u → u ≤ x) ∧
        ∀ v, (∀ x, P x ∧ P v → v ≤ x) → AntisymmRel (· ≤ ·) v u :=
  Iff.rfl

/-- Predicate-UMP condition requiring `P u`, `∀ x, P x ∧ P u → x ≤ u`, and for every `v`
satisfying `P v` with `∀ x, P x ∧ P v → x ≤ v`, `AntisymmRel (· ≤ ·) v u`. -/
def IsPredUMP {C : Type u} [Preorder C] (P : C → Prop) (u : C) : Prop :=
  P u ∧ (∀ x, P x ∧ P u → x ≤ u) ∧ ∀ v, P v → (∀ x, P x ∧ P v → x ≤ v) → AntisymmRel (· ≤ ·) v u

/-- Definitional formula for `Papers.arxiv_2201_03075.IsPredUMP`. -/
theorem isPredUMP_def {C : Type u} [Preorder C] (P : C → Prop) (u : C) :
    IsPredUMP P u =
      (P u ∧ (∀ x, P x ∧ P u → x ≤ u) ∧
        ∀ v, P v → (∀ x, P x ∧ P v → x ≤ v) → AntisymmRel (· ≤ ·) v u) := by
  rfl

/-- Characterization of `Papers.arxiv_2201_03075.IsPredUMP`. -/
@[simp, grind =]
theorem isPredUMP_iff {C : Type u} [Preorder C] {P : C → Prop} {u : C} :
    IsPredUMP P u ↔
      P u ∧ (∀ x, P x ∧ P u → x ≤ u) ∧
        ∀ v, P v → (∀ x, P x ∧ P v → x ≤ v) → AntisymmRel (· ≤ ·) v u :=
  Iff.rfl

/-- Dual predicate-UMP condition requiring `P u`, `∀ x, P x ∧ P u → u ≤ x`, and for every `v`
satisfying `P v` with `∀ x, P x ∧ P v → v ≤ x`, `AntisymmRel (· ≤ ·) v u`. -/
def IsPredUMPDual {C : Type u} [Preorder C] (P : C → Prop) (u : C) : Prop :=
  P u ∧ (∀ x, P x ∧ P u → u ≤ x) ∧ ∀ v, P v → (∀ x, P x ∧ P v → v ≤ x) → AntisymmRel (· ≤ ·) v u

/-- Definitional formula for `Papers.arxiv_2201_03075.IsPredUMPDual`. -/
theorem isPredUMPDual_def {C : Type u} [Preorder C] (P : C → Prop) (u : C) :
    IsPredUMPDual P u =
      (P u ∧ (∀ x, P x ∧ P u → u ≤ x) ∧
        ∀ v, P v → (∀ x, P x ∧ P v → v ≤ x) → AntisymmRel (· ≤ ·) v u) := by
  rfl

/-- Characterization of `Papers.arxiv_2201_03075.IsPredUMPDual`. -/
@[simp, grind =]
theorem isPredUMPDual_iff {C : Type u} [Preorder C] {P : C → Prop} {u : C} :
    IsPredUMPDual P u ↔
      P u ∧ (∀ x, P x ∧ P u → u ≤ x) ∧
        ∀ v, P v → (∀ x, P x ∧ P v → v ≤ x) → AntisymmRel (· ≤ ·) v u :=
  Iff.rfl

end PreorderUniversal

end Papers.arxiv_2201_03075
