module

/- Source paper attribution (adapted work): Szabolcs Mikulás,
"Finite Model Properties for Residuated Semigroups", arXiv:2211.11685v1 (2022-11-21),
https://arxiv.org/abs/2211.11685, Copyright © 2022 Szabolcs Mikulás.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (Section 5).
Modified/adapted as an AI-generated Lean 4 formalization. No endorsement implied. -/

public import PaperLib.Order.Lattice.RepresentableResiduatedSemigroup

/-!
# Definitions for Residuated Semigroups and Representability (`arXiv:2211.11685v1`, Section 1)

This module instantiates and recalls inside `namespace Papers.arxiv_2211_11685` the canonical
definitions from Section 1 of Szabolcs Mikulás, *Finite Model Properties for
Residuated Semigroups* (`arXiv:2211.11685v1`, dated 2022-11-21), built directly on the shared
`PaperLib.Order.Lattice.{ResiduatedSemigroup,ResiduatedSemigroupSubalgebra,
RepresentableResiduatedSemigroup}` library:

- **Definition 1.1**: Partially ordered residuated semigroups
  `ResiduatedSemigroup` (`(A, ≤, *, ldiv, rdiv)` where `ldiv x z` is `x \ z` and `rdiv z y` is
  `z / y`), subalgebras `Subalgebra`, and isomorphisms `Iso`.
- **Definition 1.2**: Relational base `relField W` (smallest `U` with
  `W ⊆ U × U`), relational powerset residuated semigroup `RelPower W` over a transitive relation
  `W`, representability `IsRepresentable` (`RRS`), and square representability
  `IsSquareRepresentable` (`RRS^□`).
- **Definition 1.3**: Finite-base representability `IsFinitelyRepresentable`,
  square finite-base representability `IsSquareFinitelyRepresentable`, and the finite representation
  property `HasFiniteRepresentationPropertyFor` / `HasFiniteRepresentationProperty` (`frp`).
-/

public section

namespace Papers.arxiv_2211_11685

open scoped SetRel

universe u v

/-! ## Definition 1.1: Residuated Semigroups -/

/-- Definition 1.1: A partially ordered residuated semigroup
`𝒜 = (A, ≤, ∘, \, /)` (using canonical `_root_.ResiduatedSemigroup`, where `ldiv x z` is the
right residual `x \ z` and `rdiv z y` is the left residual `z / y`). -/
public abbrev ResiduatedSemigroup := _root_.ResiduatedSemigroup

/-- Definition 1.1: Predicate asserting that binary operations `ldiv` (`\`)
and `rdiv` (`/`) satisfy the residuation equivalences `x * y ≤ z ↔ y ≤ ldiv x z` and
`x * y ≤ z ↔ x ≤ rdiv z y`. -/
public abbrev IsResiduated := _root_.ResiduatedSemigroup.IsResiduated

/-- Definition 1.1: Bundled subalgebras of a residuated semigroup. -/
public abbrev Subalgebra := _root_.ResiduatedSemigroup.Subalgebra

/-- Definition 1.1: Bundled isomorphisms of residuated semigroups. -/
public abbrev Iso := _root_.ResiduatedSemigroup.Iso

/-- Every `ResiduatedSemigroup` satisfies the residuation equivalences. -/
public theorem residuatedSemigroup_isResiduated (A : Type u) [ResiduatedSemigroup A] :
    IsResiduated A _root_.ResiduatedSemigroup.ldiv _root_.ResiduatedSemigroup.rdiv :=
  _root_.ResiduatedSemigroup.isResiduated

/-- Definition 1.1: Multiplication in any `ResiduatedSemigroup` is monotonic
with respect to `≤` in both arguments. -/
public theorem residuatedSemigroup_mul_mono {A : Type u} [ResiduatedSemigroup A]
    {x₁ x₂ y₁ y₂ : A} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) : x₁ * y₁ ≤ x₂ * y₂ :=
  _root_.ResiduatedSemigroup.mul_le_mul hx hy

/-! ## Definition 1.2: Representable and Square-Representable Classes -/

/-- Definition 1.2: The relational base `U = relField W` of a binary relation
`W`, i.e. the smallest set `U` such that `W ⊆ U × U`. -/
public abbrev relField {V : Type*} (W : SetRel V V) := _root_.ResiduatedSemigroup.relField W

/-- Definition 1.2: The full relational powerset residuated semigroup
`(℘(W), ⊆, ∘_W, \_W, /_W)` over a transitive binary relation `W`. -/
public abbrev RelPower {V : Type u} (W : SetRel V V) := _root_.ResiduatedSemigroup.RelPower W

/-- Definition 1.2: `IsRepresentedBy A W` holds when `A` is isomorphic to a
subalgebra of `RelPower W`. -/
public abbrev IsRepresentedBy := _root_.ResiduatedSemigroup.IsRepresentedBy

/-- Definition 1.2: Membership in the class `RRS` of representable residuated
semigroups. -/
public abbrev IsRepresentable := _root_.ResiduatedSemigroup.IsRepresentable

/-- Definition 1.2: Membership in the square subclass `RRS^□` of residuated
semigroups representable on a square unit `W = U × U`. -/
public abbrev IsSquareRepresentable := _root_.ResiduatedSemigroup.IsSquareRepresentable

/-- Membership in the reflexively representable class of residuated semigroups representable on
a transitive relation `W` reflexive on its relational base `relField W`. -/
public abbrev IsReflRepresentable := _root_.ResiduatedSemigroup.IsReflRepresentable

/-- `relField W` is the smallest subset `S` such that `W ⊆ S ×ˢ S` (Definition 1.2). -/
public theorem relField_eq_smallest {V : Type*} (W : SetRel V V) (S : Set V) :
    S = relField W ↔ W ⊆ S ×ˢ S ∧ ∀ T : Set V, W ⊆ T ×ˢ T → S ⊆ T :=
  _root_.ResiduatedSemigroup.eq_relField_iff_smallest W S

/-- Relational composition formula in `RelPower W` (Definition 1.2, Eq. (2)). -/
public theorem relPower_mem_mul_iff {V : Type*} {W : SetRel V V} [W.IsTrans]
    (x y : RelPower W) (p : V × V) :
    p ∈ x * y ↔ ∃ w : V, (p.1, w) ∈ x ∧ (w, p.2) ∈ y :=
  _root_.ResiduatedSemigroup.RelPower.mem_mul_iff x y p

/-- Right residual `x \_W y` (`ldiv x y`) formula in `RelPower W` (Definition 1.2, Eq. (3)). -/
public theorem relPower_mem_ldiv_iff {V : Type*} {W : SetRel V V} [W.IsTrans]
    (x y : RelPower W) (p : V × V) :
    p ∈ _root_.ResiduatedSemigroup.ldiv x y ↔ p ∈ W ∧ ∀ w : V, (w, p.1) ∈ x → (w, p.2) ∈ y :=
  _root_.ResiduatedSemigroup.RelPower.mem_ldiv_iff x y p

/-- Left residual `x /_W y` (`rdiv x y`) formula in `RelPower W` (Definition 1.2, Eq. (4)). -/
public theorem relPower_mem_rdiv_iff {V : Type*} {W : SetRel V V} [W.IsTrans]
    (x y : RelPower W) (p : V × V) :
    p ∈ _root_.ResiduatedSemigroup.rdiv x y ↔ p ∈ W ∧ ∀ w : V, (p.2, w) ∈ y → (p.1, w) ∈ x :=
  _root_.ResiduatedSemigroup.RelPower.mem_rdiv_iff x y p

/-- Section 1 remark (line 259): when `W` is irreflexive, `(u, u) ∉ x \_W x` for every `u` and
`x : RelPower W`. -/
public theorem not_diag_mem_ldiv_self_of_isIrrefl {V : Type*} {W : SetRel V V}
    [W.IsTrans] [W.IsIrrefl] (x : RelPower W) (u : V) :
    (u, u) ∉ _root_.ResiduatedSemigroup.ldiv x x :=
  _root_.ResiduatedSemigroup.RelPower.not_diag_mem_ldiv_self_of_isIrrefl x u

/-- Left-residual companion to the Section 1 remark (line 259) and Section 3 (line 414):
when `W` is irreflexive, `(u, u) ∉ x /_W x`. -/
public theorem not_diag_mem_rdiv_self_of_isIrrefl {V : Type*} {W : SetRel V V}
    [W.IsTrans] [W.IsIrrefl] (x : RelPower W) (u : V) :
    (u, u) ∉ _root_.ResiduatedSemigroup.rdiv x x :=
  _root_.ResiduatedSemigroup.RelPower.not_diag_mem_rdiv_self_of_isIrrefl x u

/-- Section 1 remark (line 259): when `W` is reflexive on `S`, `(v, v) ∈ y \_W y` for every
`v ∈ S` and `y : RelPower W`. -/
public theorem diag_mem_ldiv_self_of_reflOn {V : Type*} {W : SetRel V V} [W.IsTrans]
    {S : Set V} (hrefl : ∀ v ∈ S, (v, v) ∈ W) (y : RelPower W) {v : V} (hv : v ∈ S) :
    (v, v) ∈ _root_.ResiduatedSemigroup.ldiv y y :=
  _root_.ResiduatedSemigroup.RelPower.diag_mem_ldiv_self_of_reflOn hrefl y hv

/-- Section 3 (line 414): when `W` is reflexive on `S`, `(v, v) ∈ y /_W y` for every
`v ∈ S` and `y : RelPower W`. -/
public theorem diag_mem_rdiv_self_of_reflOn {V : Type*} {W : SetRel V V} [W.IsTrans]
    {S : Set V} (hrefl : ∀ v ∈ S, (v, v) ∈ W) (y : RelPower W) {v : V} (hv : v ∈ S) :
    (v, v) ∈ _root_.ResiduatedSemigroup.rdiv y y :=
  _root_.ResiduatedSemigroup.RelPower.diag_mem_rdiv_self_of_reflOn hrefl y hv

/-- Cross-universe constructor for `IsRepresentable`. -/
public theorem isRepresentable_of_isRepresentedBy {A : Type u} [ResiduatedSemigroup A]
    {V : Type v} (W : SetRel V V) [W.IsTrans] (hA : IsRepresentedBy A W) :
    IsRepresentable A :=
  _root_.ResiduatedSemigroup.isRepresentable_of_isRepresentedBy W hA

/-- Cross-universe constructor for `IsReflRepresentable`. -/
public theorem isReflRepresentable_of_isReflRepresentedBy {A : Type u} [ResiduatedSemigroup A]
    {V : Type v} (W : SetRel V V) [W.IsTrans]
    (hrefl : ∀ v ∈ relField W, (v, v) ∈ W) (hA : IsRepresentedBy A W) :
    IsReflRepresentable A :=
  _root_.ResiduatedSemigroup.isReflRepresentable_of_isReflRepresentedBy W hrefl hA

/-- Every square-representable residuated semigroup is reflexively representable. -/
public theorem isReflRepresentable_of_isSquareRepresentable {A : Type u} [ResiduatedSemigroup A]
    (hA : IsSquareRepresentable A) : IsReflRepresentable A :=
  _root_.ResiduatedSemigroup.isReflRepresentable_of_isSquareRepresentable hA

/-- Every reflexively representable residuated semigroup is representable. -/
public theorem isRepresentable_of_isReflRepresentable {A : Type u} [ResiduatedSemigroup A]
    (hA : IsReflRepresentable A) : IsRepresentable A :=
  _root_.ResiduatedSemigroup.isRepresentable_of_isReflRepresentable hA

/-- `IsSquareRepresentable` is preserved by residuated-semigroup isomorphisms. -/
public theorem isSquareRepresentable_of_iso {A : Type u} {B : Type v}
    [ResiduatedSemigroup A] [ResiduatedSemigroup B]
    (e : Iso A B) (hA : IsSquareRepresentable A) : IsSquareRepresentable B :=
  _root_.ResiduatedSemigroup.isSquareRepresentable_of_iso e hA

/-! ## Definition 1.3: Finite-Base Representability and FRP -/

/-- Definition 1.3: `A` is *representable on a finite base* (`finitely
representable`) if `A` is represented on some transitive relation `W` whose base `relField W` is
finite. -/
public abbrev IsFinitelyRepresentable := _root_.ResiduatedSemigroup.IsFinitelyRepresentable

/-- Definition 1.3: `A` is *square finitely representable* if `A` is
represented on `Set.univ : SetRel U U` for some finite base `U`. -/
public abbrev IsSquareFinitelyRepresentable :=
  _root_.ResiduatedSemigroup.IsSquareFinitelyRepresentable

/-- Cross-universe constructor for `IsFinitelyRepresentable`. -/
public theorem isFinitelyRepresentable_of_isRepresentedBy_finite {A : Type u}
    [ResiduatedSemigroup A] {V : Type v} [Finite V] (W : SetRel V V) [W.IsTrans]
    (hA : IsRepresentedBy A W) : IsFinitelyRepresentable A :=
  _root_.ResiduatedSemigroup.isFinitelyRepresentable_of_isRepresentedBy_finite W hA

/-- Representation by a relation with finite `relField W` implies finite representability. -/
public theorem isFinitelyRepresentable_of_relField_finite {A : Type u} [ResiduatedSemigroup A]
    {V : Type v} (W : SetRel V V) [W.IsTrans] (hfin : (relField W).Finite)
    (hA : IsRepresentedBy A W) : IsFinitelyRepresentable A :=
  _root_.ResiduatedSemigroup.isFinitelyRepresentable_of_relField_finite W hfin hA

/-- Finite representability in terms of a finite relational field `relField W`. -/
public theorem isFinitelyRepresentable_iff_exists_relField_finite (A : Type u)
    [ResiduatedSemigroup A] :
    IsFinitelyRepresentable A ↔
      ∃ (V : Type u) (W : SetRel V V) (_ : W.IsTrans),
        (relField W).Finite ∧ IsRepresentedBy A W :=
  _root_.ResiduatedSemigroup.isFinitelyRepresentable_iff_exists_relField_finite A

/-- Square finite representability in terms of a square relation `W = relField W ×ˢ relField W`
with finite relational field. -/
public theorem isSquareFinitelyRepresentable_iff_field_prod (A : Type u)
    [ResiduatedSemigroup A] :
    IsSquareFinitelyRepresentable A ↔
      ∃ (V : Type u) (W : SetRel V V) (_ : W.IsTrans),
        (relField W).Finite ∧ W = relField W ×ˢ relField W ∧ IsRepresentedBy A W :=
  _root_.ResiduatedSemigroup.isSquareFinitelyRepresentable_iff_field_prod A

/-- Definition 1.3: Parametric *finite representation property* (`frp`) for a
class `K` of representable algebras relative to its finite-base subclass `Kfin`. -/
public def HasFiniteRepresentationPropertyFor
    (K Kfin : ∀ (A : Type u) [ResiduatedSemigroup A], Prop) : Prop :=
  ∀ (A : Type u) [ResiduatedSemigroup A], Finite A → K A → Kfin A

/-- Definitional unfolding of `HasFiniteRepresentationPropertyFor`. -/
@[simp, grind =]
public lemma hasFiniteRepresentationPropertyFor_iff
    {K Kfin : ∀ (A : Type u) [ResiduatedSemigroup A], Prop} :
    HasFiniteRepresentationPropertyFor K Kfin ↔
      ∀ (A : Type u) [ResiduatedSemigroup A], Finite A → K A → Kfin A := Iff.rfl

/-- Definition 1.3: The canonical *finite representation property* (`frp`) for
`RRS`. -/
public abbrev HasFiniteRepresentationProperty :=
  _root_.ResiduatedSemigroup.HasFiniteRepresentationProperty

end Papers.arxiv_2211_11685
