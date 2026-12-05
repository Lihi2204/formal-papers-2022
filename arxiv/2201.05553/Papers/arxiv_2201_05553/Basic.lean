module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilia Pirashvili, "Elliptic groups and rings",
   arXiv:2201.05553 (source dated 2022-01-14), https://arxiv.org/abs/2201.05553. Original paper
   copyright (c) 2022 Ilia Pirashvili, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md. -/

public import PaperLib.Algebra.Loop.Basic
public import Mathlib.Algebra.Group.Equiv.Basic
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.Tactic.Abel

/-!
# Elliptic Groups: Axioms, Morphisms, Associated Abelian Groups, and Affine Maps

Foundational formalization of Sections 2–4 of Ilia Pirashvili, *Elliptic groups and rings*
(`arXiv:2201.05553`):

1. **Elliptic groups and quasigroup structure** (`EllipticGroup`, `EllipticGroup.toQuasigroup`,
   `EllipticGroup.leftMul`): commutative, involutive, entropic magmas satisfying `(EG1)`–`(EG3)`,
   binary products, left-multiplication involutions `ℓ_a`, and total distinctness.
2. **Morphisms and isomorphisms** (`EllipticGroup.Hom`, `EllipticGroup.Equiv`): bundled
   structure-preserving maps and equivalences with `FunLike`/`EquivLike` APIs and projections.
3. **Associated abelian groups** (`EllipticGroup.assocAdd`, `EllipticGroup.AssocAdd`,
   `EllipticGroup.assocAddEquiv`, `EllipticGroup.Hom.toAddMonoidHom`): the abelian group `(S, +_c)`
   for each `c : S`, the base-point isomorphism `(S, +_c) ≃+ (S, +_d)`, and functoriality.
4. **Abelian shifts and the structure theorem** (`EllipticGroup.Shift`,
   `EllipticGroup.Shift.assocAddEquiv`, `EllipticGroup.equivShiftAssocAdd`): the elliptic group
   `_a A` on an abelian group `A` (`x ⋆ y = a - x - y`) and recovery of every nonempty elliptic
   group `S` as `_{(o ⋆ o)}(S, +_o)`.
5. **Affine maps and morphism/isomorphism criteria** (`EllipticGroup.IsAffineMap`,
   `EllipticGroup.Shift.homEquiv`, `EllipticGroup.Shift.equivEquiv`,
   `EllipticGroup.Shift.homImageSet`, `EllipticGroup.Shift.isoImageSet`,
   `EllipticGroup.Shift.nonempty_hom_iff`, `EllipticGroup.Shift.nonempty_equiv_iff`,
   `EllipticGroup.Shift.nonempty_equiv_zero_of_three_nsmul_surjective`).

## Main declarations

- `EllipticGroup`, `EllipticGroup.toQuasigroup`, `EllipticGroup.leftMul`,
  `EllipticGroup.eq_of_leftMul_apply_eq`, `EllipticGroup.op_medial`.
- `EllipticGroup.Hom`, `EllipticGroup.Equiv`.
- `EllipticGroup.AssocAdd`, `EllipticGroup.assocAddEquiv`,
  `EllipticGroup.Hom.toAddMonoidHom`, `EllipticGroup.Equiv.toAddEquiv`.
- `EllipticGroup.Shift`, `EllipticGroup.Shift.homOfAddMonoidHom`,
  `EllipticGroup.Shift.assocAddEquiv`, `EllipticGroup.equivAssocAddShiftZero`,
  `EllipticGroup.op_eq_assocSub_assocSub`, `EllipticGroup.equivShiftAssocAdd`.
- `EllipticGroup.IsAffineMap`, `EllipticGroup.Shift.isHom_iff`,
  `EllipticGroup.Shift.homEquiv`, `EllipticGroup.Shift.equivEquiv`,
  `EllipticGroup.Shift.nonempty_hom_iff`, `EllipticGroup.Shift.nonempty_equiv_iff`,
  `EllipticGroup.Shift.nonempty_equiv_zero_of_three_nsmul_surjective`.

## Source correspondence

- Section 2, Definition `\label{21}`: `EllipticGroup`, `EllipticGroup.Hom`.
- Section 2, Proposition `\label{12}`: `EllipticGroup.AssocAdd`, `EllipticGroup.assocAddEquiv`.
- Section 2, Lemma (homomorphism of associated groups): `EllipticGroup.Hom.toAddMonoidHom`.
- Section 3.1 (products) and Section 3.2 (`\label{sec21}`): `Prod.instEllipticGroup`,
  `EllipticGroup.leftMul`, `EllipticGroup.leftMul_involutive`,
  `EllipticGroup.eq_of_leftMul_apply_eq`.
- Section 3.3, Lemma `\label{ab-el}`, Corollary, and Theorem `\label{2.3}`:
  `EllipticGroup.Shift`, `EllipticGroup.Shift.homOfAddMonoidHom`,
  `EllipticGroup.Shift.assocAddEquiv`, `EllipticGroup.equivAssocAddShiftZero`,
  `EllipticGroup.op_eq_assocSub_assocSub`, `EllipticGroup.equivShiftAssocAdd`.
- Section 4, Proposition `\label{mor_el}`, Corollary `\label{homiso}`, and Corollary
  `\label{3invertible}`: `EllipticGroup.IsAffineMap`, `EllipticGroup.Shift.homEquiv`,
  `EllipticGroup.Shift.nonempty_hom_iff`, `EllipticGroup.Shift.nonempty_equiv_iff`,
  `EllipticGroup.Shift.nonempty_equiv_zero_of_three_nsmul_surjective`.
-/

@[expose] public section

namespace Papers.arxiv_2201_05553

/-- An **elliptic group** (totally symmetric entropic quasigroup) is a set `S` equipped with a
binary operation `op` satisfying commutativity (`EG1`), left involutivity (`EG2`), and the
entropic/four-variable swap law (`EG3`). -/
class EllipticGroup (S : Type*) where
  /-- The binary chord-tangent operation on `S`. -/
  op : S → S → S
  /-- Axiom (EG1): `op` is commutative. -/
  op_comm : ∀ x y : S, op x y = op y x
  /-- Axiom (EG2): left multiplication by `x` is involutive. -/
  op_op_left : ∀ x y : S, op x (op x y) = y
  /-- Axiom (EG3): `op x (op y (op z w)) = op w (op y (op z x))`. -/
  op_entropic : ∀ x y z w : S, op x (op y (op z w)) = op w (op y (op z x))

namespace EllipticGroup

/-- Scoped infix notation `x ⋆ y` for the elliptic group operation `EllipticGroup.op x y`. -/
scoped infixl:70 " ⋆ " => EllipticGroup.op

attribute [simp, grind =] op_op_left

section Basic

variable {S : Type*} [EllipticGroup S]

/-- Right involutivity in an elliptic group: `(x ⋆ y) ⋆ y = x`. -/
@[simp, grind =]
theorem op_op_right (x y : S) : (x ⋆ y) ⋆ y = x := by
  rw [op_comm (x ⋆ y) y, op_comm x y, op_op_left]

/-- Left cancellation in an elliptic group. -/
theorem op_left_cancel {x y z : S} (h : x ⋆ y = x ⋆ z) : y = z := by
  have h' := congrArg (op x) h
  simpa only [op_op_left] using h'

/-- Right cancellation in an elliptic group. -/
theorem op_right_cancel {x y z : S} (h : y ⋆ x = z ⋆ x) : y = z := by
  rw [op_comm y x, op_comm z x] at h
  exact op_left_cancel h

/-- Left multiplication permutation `ℓ_a : S ≃ S`, `x ↦ a ⋆ x`, whose inverse is itself. -/
def leftMul (a : S) : Equiv.Perm S where
  toFun x := a ⋆ x
  invFun x := a ⋆ x
  left_inv := op_op_left a
  right_inv := op_op_left a

/-- Definitional unfolding of `EllipticGroup.leftMul`. -/
theorem leftMul_def (a : S) :
    leftMul a = ⟨fun x ↦ a ⋆ x, fun x ↦ a ⋆ x, op_op_left a, op_op_left a⟩ := rfl

@[simp, grind =]
theorem leftMul_apply (a x : S) : leftMul a x = a ⋆ x := rfl

@[simp, grind =]
theorem leftMul_symm_apply (a x : S) : (leftMul a).symm x = a ⋆ x := rfl

/-- `leftMul a` is self-inverse (`ℓ_a⁻¹ = ℓ_a`). -/
@[simp]
theorem leftMul_symm (a : S) : (leftMul a).symm = leftMul a := rfl

/-- `leftMul a` is an involution (`ℓ_a ∘ ℓ_a = id`). -/
theorem leftMul_involutive (a : S) : Function.Involutive (leftMul a) :=
  op_op_left a

/-- `leftMul a ∘ leftMul a = id`. -/
@[simp]
theorem leftMul_comp_leftMul (a : S) : (leftMul a) ∘ (leftMul a) = id :=
  funext (op_op_left a)

/-- `leftMul a` is bijective. -/
theorem leftMul_bijective (a : S) : Function.Bijective (leftMul a) :=
  (leftMul a).bijective

/-- Symmetry reformulation of (EG1): `ℓ_a(b) = ℓ_b(a)`. -/
theorem leftMul_comm_apply (a b : S) : leftMul a b = leftMul b a :=
  op_comm a b

/-- Total distinctness of the family `ℓ_a`: if `ℓ_a(x) = ℓ_b(x)` for some `x`, then `a = b`. -/
theorem eq_of_leftMul_apply_eq {a b x : S} (h : leftMul a x = leftMul b x) : a = b := by
  rw [leftMul_apply, leftMul_apply] at h
  exact op_right_cancel h

end Basic

/-- Every elliptic group yields a `Quasigroup` with `mul := op`, `ldiv := op`, `rdiv := op`. -/
@[instance_reducible]
def toQuasigroup (S : Type*) [EllipticGroup S] : Quasigroup S where
  mul := op
  ldiv := op
  rdiv := op
  mul_ldiv_cancel := op_op_left
  ldiv_mul_cancel := op_op_left
  rdiv_mul_cancel := op_op_right
  mul_rdiv_cancel := op_op_right

/-! ### Standard Instances (`Empty`, `PEmpty`, `PUnit`, `Prod`, `ULift`) -/

section Instances

/-- The empty type carries a vacuous `EllipticGroup` structure. -/
instance Empty.instEllipticGroup : EllipticGroup Empty where
  op x _ := x.elim
  op_comm x := x.elim
  op_op_left x := x.elim
  op_entropic x := x.elim

/-- Any universe-polymorphic empty type carries a vacuous `EllipticGroup` structure. -/
instance PEmpty.instEllipticGroup : EllipticGroup PEmpty where
  op x _ := x.elim
  op_comm x := x.elim
  op_op_left x := x.elim
  op_entropic x := x.elim

/-- The terminal singleton `PUnit` carries a unique `EllipticGroup` structure. -/
instance PUnit.instEllipticGroup : EllipticGroup PUnit where
  op _ _ := PUnit.unit
  op_comm _ _ := rfl
  op_op_left _ _ := rfl
  op_entropic _ _ _ _ := rfl

/-- Coordinatewise elliptic group structure on a binary product `S × T`. -/
instance Prod.instEllipticGroup {S T : Type*} [EllipticGroup S] [EllipticGroup T] :
    EllipticGroup (S × T) where
  op p q := (p.1 ⋆ q.1, p.2 ⋆ q.2)
  op_comm p q := Prod.ext (op_comm p.1 q.1) (op_comm p.2 q.2)
  op_op_left p q := Prod.ext (op_op_left p.1 q.1) (op_op_left p.2 q.2)
  op_entropic a b c d := Prod.ext (op_entropic a.1 b.1 c.1 d.1) (op_entropic a.2 b.2 c.2 d.2)

@[simp, grind =]
theorem Prod.fst_op {S T : Type*} [EllipticGroup S] [EllipticGroup T] (p q : S × T) :
    (p ⋆ q).1 = p.1 ⋆ q.1 := rfl

@[simp, grind =]
theorem Prod.snd_op {S T : Type*} [EllipticGroup S] [EllipticGroup T] (p q : S × T) :
    (p ⋆ q).2 = p.2 ⋆ q.2 := rfl

/-- Universe-lifted elliptic group structure on `ULift S`. -/
instance ULift.instEllipticGroup {S : Type*} [EllipticGroup S] : EllipticGroup (ULift S) where
  op x y := ⟨x.down ⋆ y.down⟩
  op_comm x y := congrArg ULift.up (op_comm x.down y.down)
  op_op_left x y := congrArg ULift.up (op_op_left x.down y.down)
  op_entropic a b c d := congrArg ULift.up (op_entropic a.down b.down c.down d.down)

@[simp, grind =]
theorem ULift.down_op {S : Type*} [EllipticGroup S] (x y : ULift S) :
    (x ⋆ y).down = x.down ⋆ y.down := rfl

end Instances

/-! ### Morphisms and Isomorphisms -/

/-- A **morphism of elliptic groups** `f : S →ₑ T` is a map preserving the binary operation `⋆`. -/
@[ext]
structure Hom (S T : Type*) [EllipticGroup S] [EllipticGroup T] where
  /-- The underlying function of an elliptic group morphism. -/
  toFun : S → T
  /-- Compatibility with the elliptic group operation `⋆`. -/
  map_op' : ∀ x y : S, toFun (x ⋆ y) = toFun x ⋆ toFun y

/-- Scoped notation `S →ₑ T` for morphisms of elliptic groups. -/
scoped infixr:25 " →ₑ " => EllipticGroup.Hom

/-- An **isomorphism of elliptic groups** `e : S ≃ₑ T` is a bijective map preserving `⋆`. -/
@[ext]
structure Equiv (S T : Type*) [EllipticGroup S] [EllipticGroup T] where
  /-- The forward function of an elliptic group isomorphism. -/
  toFun : S → T
  /-- The inverse function of an elliptic group isomorphism. -/
  invFun : T → S
  /-- Left-inverse proof. -/
  left_inv : Function.LeftInverse invFun toFun
  /-- Right-inverse proof. -/
  right_inv : Function.RightInverse invFun toFun
  /-- Compatibility of the forward map with `⋆`. -/
  map_op' : ∀ x y : S, toFun (x ⋆ y) = toFun x ⋆ toFun y

/-- Scoped notation `S ≃ₑ T` for isomorphisms of elliptic groups. -/
scoped infixl:25 " ≃ₑ " => EllipticGroup.Equiv

namespace Hom

/-- The identity morphism on an elliptic group. -/
protected def id (S : Type*) [EllipticGroup S] : S →ₑ S where
  toFun x := x
  map_op' _ _ := rfl

/-- First projection from a product elliptic group `S × T →ₑ S`. -/
def fst (S T : Type*) [EllipticGroup S] [EllipticGroup T] : S × T →ₑ S where
  toFun p := p.1
  map_op' _ _ := rfl

/-- Second projection from a product elliptic group `S × T →ₑ T`. -/
def snd (S T : Type*) [EllipticGroup S] [EllipticGroup T] : S × T →ₑ T where
  toFun p := p.2
  map_op' _ _ := rfl

section API

variable {S T U : Type*} [EllipticGroup S] [EllipticGroup T] [EllipticGroup U]

instance instFunLike : FunLike (S →ₑ T) S T where
  coe := Hom.toFun
  coe_injective f g h := by cases f; cases g; simp_all

/-- Definitional evaluation of `Hom`. -/
theorem coe_mk (f : S → T) (hf : ∀ x y : S, f (x ⋆ y) = f x ⋆ f y) :
    ((⟨f, hf⟩ : S →ₑ T) : S → T) = f := rfl

@[simp, grind =]
theorem map_op (f : S →ₑ T) (x y : S) : f (x ⋆ y) = f x ⋆ f y :=
  f.map_op' x y

@[simp]
theorem id_apply (x : S) : Hom.id S x = x := rfl

/-- Composition of morphisms of elliptic groups. -/
def comp (g : T →ₑ U) (f : S →ₑ T) : S →ₑ U where
  toFun x := g (f x)
  map_op' x y := by rw [f.map_op, g.map_op]

@[simp]
theorem comp_apply (g : T →ₑ U) (f : S →ₑ T) (x : S) : g.comp f x = g (f x) := rfl

@[simp]
theorem comp_id (f : S →ₑ T) : f.comp (Hom.id S) = f := rfl

@[simp]
theorem id_comp (f : S →ₑ T) : (Hom.id T).comp f = f := rfl

@[simp]
theorem fst_apply (p : S × T) : fst S T p = p.1 := rfl

@[simp]
theorem snd_apply (p : S × T) : snd S T p = p.2 := rfl

/-- Pairing of morphisms into a product elliptic group. -/
def prod (f : S →ₑ T) (g : S →ₑ U) : S →ₑ T × U where
  toFun x := (f x, g x)
  map_op' x y := Prod.ext (f.map_op x y) (g.map_op x y)

@[simp]
theorem prod_apply (f : S →ₑ T) (g : S →ₑ U) (x : S) : f.prod g x = (f x, g x) := rfl

end API

end Hom

namespace Equiv

/-- Reflexivity isomorphism `S ≃ₑ S`. -/
def refl (S : Type*) [EllipticGroup S] : S ≃ₑ S where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_op' _ _ := rfl

section API

variable {S T U : Type*} [EllipticGroup S] [EllipticGroup T] [EllipticGroup U]

instance instEquivLike : EquivLike (S ≃ₑ T) S T where
  coe := Equiv.toFun
  inv := Equiv.invFun
  left_inv := Equiv.left_inv
  right_inv := Equiv.right_inv
  coe_injective' e₁ e₂ h₁ h₂ := by cases e₁; cases e₂; simp_all

/-- Underlying `Equiv` forgetting the elliptic group operation. -/
def toEquiv (e : S ≃ₑ T) : S ≃ T :=
  ⟨e.toFun, e.invFun, e.left_inv, e.right_inv⟩

/-- Underlying `EllipticGroup.Hom` of an isomorphism. -/
def toHom (e : S ≃ₑ T) : S →ₑ T :=
  ⟨e.toFun, e.map_op'⟩

@[simp, grind =]
theorem map_op (e : S ≃ₑ T) (x y : S) : e (x ⋆ y) = e x ⋆ e y :=
  e.map_op' x y

@[simp]
theorem coe_toHom (e : S ≃ₑ T) (x : S) : e.toHom x = e x := rfl

@[simp]
theorem coe_toEquiv (e : S ≃ₑ T) (x : S) : e.toEquiv x = e x := rfl

@[simp]
theorem refl_apply (x : S) : refl S x = x := rfl

/-- Inverse isomorphism `e.symm : T ≃ₑ S`. -/
def symm (e : S ≃ₑ T) : T ≃ₑ S where
  toFun := e.invFun
  invFun := e.toFun
  left_inv := e.right_inv
  right_inv := e.left_inv
  map_op' y₁ y₂ := by
    apply e.toEquiv.injective
    change e.toFun (e.invFun (y₁ ⋆ y₂)) = e.toFun (e.invFun y₁ ⋆ e.invFun y₂)
    rw [e.map_op', e.right_inv, e.right_inv, e.right_inv]

@[simp]
theorem apply_symm_apply (e : S ≃ₑ T) (y : T) : e (e.symm y) = y :=
  e.right_inv y

@[simp]
theorem symm_apply_apply (e : S ≃ₑ T) (x : S) : e.symm (e x) = x :=
  e.left_inv x

@[simp]
theorem symm_symm (e : S ≃ₑ T) : e.symm.symm = e := rfl

theorem symm_apply_eq (e : S ≃ₑ T) {x : T} {y : S} : e.symm x = y ↔ x = e y :=
  ⟨fun h ↦ by rw [← h, e.apply_symm_apply], fun h ↦ by rw [h, e.symm_apply_apply]⟩

theorem apply_eq_iff_eq_symm_apply (e : S ≃ₑ T) {x : S} {y : T} : e x = y ↔ x = e.symm y :=
  ⟨fun h ↦ by rw [← h, e.symm_apply_apply], fun h ↦ by rw [h, e.apply_symm_apply]⟩

protected theorem bijective (e : S ≃ₑ T) : Function.Bijective e :=
  e.toEquiv.bijective

protected theorem injective (e : S ≃ₑ T) : Function.Injective e :=
  e.toEquiv.injective

protected theorem surjective (e : S ≃ₑ T) : Function.Surjective e :=
  e.toEquiv.surjective

/-- Transitivity of elliptic group isomorphisms. -/
def trans (e₁ : S ≃ₑ T) (e₂ : T ≃ₑ U) : S ≃ₑ U where
  toFun x := e₂ (e₁ x)
  invFun z := e₁.symm (e₂.symm z)
  left_inv x := by simp
  right_inv z := by simp
  map_op' x y := by rw [e₁.map_op, e₂.map_op]

@[simp]
theorem trans_apply (e₁ : S ≃ₑ T) (e₂ : T ≃ₑ U) (x : S) : e₁.trans e₂ x = e₂ (e₁ x) := rfl

/-- Construct an isomorphism from a bijective elliptic group morphism. -/
noncomputable def ofBijective (f : S →ₑ T) (hf : Function.Bijective f) : S ≃ₑ T :=
  let eqv := _root_.Equiv.ofBijective f hf
  { toFun := f
    invFun := eqv.symm
    left_inv := eqv.left_inv
    right_inv := eqv.right_inv
    map_op' := f.map_op }

@[simp]
theorem coe_ofBijective (f : S →ₑ T) (hf : Function.Bijective f) (x : S) :
    ofBijective f hf x = f x := rfl

end API

end Equiv

/-! ### Associated Abelian Group `(S, +_c)` (Proposition 2.4 & Lemma 2.5) -/

section AssocAdd

variable {S T : Type*} [EllipticGroup S] [EllipticGroup T]

/-- The associated abelian addition `x +_c y := c ⋆ (x ⋆ y)` based at `c : S`. -/
def assocAdd (c x y : S) : S := c ⋆ (x ⋆ y)

/-- Definitional unfolding of `EllipticGroup.assocAdd`. -/
theorem assocAdd_def (c x y : S) : assocAdd c x y = c ⋆ (x ⋆ y) := rfl

/-- The associated negation `-_c x := x ⋆ (c ⋆ c)` based at `c : S`. -/
def assocNeg (c x : S) : S := x ⋆ (c ⋆ c)

/-- Definitional unfolding of `EllipticGroup.assocNeg`. -/
theorem assocNeg_def (c x : S) : assocNeg c x = x ⋆ (c ⋆ c) := rfl

/-- The associated subtraction `x -_c y := x +_c (-_c y)` based at `c : S`. -/
def assocSub (c x y : S) : S := assocAdd c x (assocNeg c y)

/-- Explicit expression `x -_c y = c ⋆ (x ⋆ (y ⋆ (c ⋆ c)))`. -/
theorem assocSub_eq (c x y : S) : assocSub c x y = c ⋆ (x ⋆ (y ⋆ (c ⋆ c))) := rfl

theorem assocAdd_comm (c x y : S) : assocAdd c x y = assocAdd c y x := by
  rw [assocAdd_def, assocAdd_def, op_comm x y]

@[simp]
theorem assocAdd_zero_left (c y : S) : assocAdd c c y = y := by
  rw [assocAdd_def, op_op_left]

@[simp]
theorem assocAdd_zero_right (c x : S) : assocAdd c x c = x := by
  rw [assocAdd_comm, assocAdd_zero_left]

@[simp]
theorem assocNeg_add_cancel_left (c x : S) : assocAdd c (assocNeg c x) x = c := by
  rw [assocAdd_def, assocNeg_def, op_comm (x ⋆ (c ⋆ c)) x, op_op_left, op_op_left]

theorem assocAdd_assoc (c x y z : S) :
    assocAdd c (assocAdd c x y) z = assocAdd c x (assocAdd c y z) := by
  rw [assocAdd_def, assocAdd_def, assocAdd_def, assocAdd_def]
  have h : (c ⋆ (x ⋆ y)) ⋆ z = x ⋆ (c ⋆ (y ⋆ z)) := by
    calc (c ⋆ (x ⋆ y)) ⋆ z
      _ = z ⋆ (c ⋆ (y ⋆ x)) := by rw [op_comm (c ⋆ (x ⋆ y)) z, op_comm x y]
      _ = x ⋆ (c ⋆ (y ⋆ z)) := op_entropic z c y x
  rw [h]

/-- Type wrapper equipping an elliptic group `S` with the abelian group `(S, +_c)` based at
`c : S`. -/
@[ext]
structure AssocAdd (S : Type*) (c : S) where
  /-- Wrap an element `x : S` as an element of `(S, +_c)`. -/
  ofAssoc ::
  /-- Unwrap an element of `(S, +_c)` to `S`. -/
  val : S

/-- Canonical equivalence `S ≃ AssocAdd S c`. -/
def assocEquiv (S : Type*) (c : S) : S ≃ AssocAdd S c where
  toFun := AssocAdd.ofAssoc
  invFun := AssocAdd.val
  left_inv _ := rfl
  right_inv _ := rfl

omit [EllipticGroup S] in
@[simp]
theorem AssocAdd.val_ofAssoc {c : S} (x : S) : (AssocAdd.ofAssoc x : AssocAdd S c).val = x := rfl

omit [EllipticGroup S] in
@[simp]
theorem AssocAdd.ofAssoc_val {c : S} (x : AssocAdd S c) : AssocAdd.ofAssoc x.val = x := rfl

/-- **Proposition 2.4 (i)**: For any `c : S`, `(S, +_c)` is an abelian group with zero `c` and
negation `-_c x = x ⋆ (c ⋆ c)`. -/
instance AssocAdd.instAddCommGroup (c : S) : AddCommGroup (AssocAdd S c) :=
  let _instZero : Zero (AssocAdd S c) := ⟨⟨c⟩⟩
  let _instAdd : Add (AssocAdd S c) := ⟨fun x y ↦ ⟨assocAdd c x.val y.val⟩⟩
  let _instNeg : Neg (AssocAdd S c) := ⟨fun x ↦ ⟨assocNeg c x.val⟩⟩
  { zero := ⟨c⟩
    add x y := ⟨assocAdd c x.val y.val⟩
    neg x := ⟨assocNeg c x.val⟩
    sub x y := ⟨assocSub c x.val y.val⟩
    sub_eq_add_neg _ _ := rfl
    add_assoc x y z := AssocAdd.ext (assocAdd_assoc c x.val y.val z.val)
    zero_add x := AssocAdd.ext (assocAdd_zero_left c x.val)
    add_zero x := AssocAdd.ext (assocAdd_zero_right c x.val)
    neg_add_cancel x := AssocAdd.ext (assocNeg_add_cancel_left c x.val)
    add_comm x y := AssocAdd.ext (assocAdd_comm c x.val y.val)
    nsmul := nsmulRec
    nsmul_zero _ := rfl
    nsmul_succ _ _ := rfl
    zsmul := zsmulRec
    zsmul_zero' _ := rfl
    zsmul_succ' _ _ := rfl
    zsmul_neg' _ _ := rfl }

@[simp, grind =]
theorem AssocAdd.val_zero (c : S) : (0 : AssocAdd S c).val = c := rfl

@[simp, grind =]
theorem AssocAdd.val_add {c : S} (x y : AssocAdd S c) :
    (x + y).val = assocAdd c x.val y.val := rfl

@[simp, grind =]
theorem AssocAdd.val_neg {c : S} (x : AssocAdd S c) : (-x).val = assocNeg c x.val := rfl

@[simp, grind =]
theorem AssocAdd.val_sub {c : S} (x y : AssocAdd S c) :
    (x - y).val = assocSub c x.val y.val := rfl

/-- Cancellation identity from Proposition 2.4 (ii): `(x +_c d) +_d z = x +_c z`. -/
theorem assocAdd_cancel_law (c d x z : S) :
    assocAdd d (assocAdd c x d) z = assocAdd c x z := by
  rw [assocAdd_def, assocAdd_def, assocAdd_def]
  calc d ⋆ ((c ⋆ (x ⋆ d)) ⋆ z)
    _ = d ⋆ (z ⋆ ((x ⋆ d) ⋆ c)) := by rw [op_comm (c ⋆ (x ⋆ d)) z, op_comm c (x ⋆ d)]
    _ = c ⋆ (z ⋆ ((x ⋆ d) ⋆ d)) := op_entropic d z (x ⋆ d) c
    _ = c ⋆ (z ⋆ x) := by rw [op_op_right]
    _ = c ⋆ (x ⋆ z) := by rw [op_comm z x]

/-- **Proposition 2.4 (ii)**: For any `c d : S`, `x ↦ c ⋆ (x ⋆ d)` is a group isomorphism
`(S, +_c) ≃+ (S, +_d)`. -/
def assocAddEquiv (c d : S) : AssocAdd S c ≃+ AssocAdd S d where
  toFun x := ⟨assocAdd c x.val d⟩
  invFun y := ⟨assocAdd d y.val c⟩
  left_inv x := AssocAdd.ext <| by
    change assocAdd d (assocAdd c x.val d) c = x.val
    rw [assocAdd_def, assocAdd_def, op_comm (c ⋆ (x.val ⋆ d)) c, op_op_left, op_comm x.val d,
      op_op_left]
  right_inv y := AssocAdd.ext <| by
    change assocAdd c (assocAdd d y.val c) d = y.val
    rw [assocAdd_def, assocAdd_def, op_comm (d ⋆ (y.val ⋆ c)) d, op_op_left, op_comm y.val c,
      op_op_left]
  map_add' x y := AssocAdd.ext <| by
    change assocAdd c (assocAdd c x.val y.val) d =
      assocAdd d (assocAdd c x.val d) (assocAdd c y.val d)
    rw [assocAdd_assoc, ← assocAdd_cancel_law c d x.val (assocAdd c y.val d)]

@[simp, grind =]
theorem assocAddEquiv_apply (c d : S) (x : AssocAdd S c) :
    (assocAddEquiv c d x).val = c ⋆ (x.val ⋆ d) := rfl

@[simp, grind =]
theorem assocAddEquiv_symm_apply (c d : S) (y : AssocAdd S d) :
    ((assocAddEquiv c d).symm y).val = d ⋆ (y.val ⋆ c) := rfl

/-- **Lemma (Section 2)**: Any elliptic group morphism `f : S →ₑ T` induces a group
homomorphism `(S, +_c) →+ (T, +_{f c})` for every `c : S`. -/
def Hom.toAddMonoidHom (f : S →ₑ T) (c : S) : AssocAdd S c →+ AssocAdd T (f c) where
  toFun x := ⟨f x.val⟩
  map_zero' := AssocAdd.ext rfl
  map_add' x y := AssocAdd.ext <| by
    simp only [AssocAdd.val_add, assocAdd_def, f.map_op]

@[simp, grind =]
theorem Hom.toAddMonoidHom_apply (f : S →ₑ T) (c : S) (x : AssocAdd S c) :
    (f.toAddMonoidHom c x).val = f x.val := rfl

/-- An elliptic group isomorphism `e : S ≃ₑ T` induces a group isomorphism
`(S, +_c) ≃+ (T, +_{e c})` for every `c : S`. -/
def Equiv.toAddEquiv (e : S ≃ₑ T) (c : S) : AssocAdd S c ≃+ AssocAdd T (e c) where
  toFun x := ⟨e x.val⟩
  invFun y := ⟨e.symm y.val⟩
  left_inv x := AssocAdd.ext (e.symm_apply_apply x.val)
  right_inv y := AssocAdd.ext (e.apply_symm_apply y.val)
  map_add' x y := AssocAdd.ext <| by
    simp only [AssocAdd.val_add, assocAdd_def, e.map_op]

@[simp, grind =]
theorem Equiv.toAddEquiv_apply (e : S ≃ₑ T) (c : S) (x : AssocAdd S c) :
    (e.toAddEquiv c x).val = e x.val := rfl

@[simp, grind =]
theorem Equiv.toAddEquiv_symm_apply (e : S ≃ₑ T) (c : S) (y : AssocAdd T (e c)) :
    ((e.toAddEquiv c).symm y).val = e.symm y.val := rfl

end AssocAdd

/-! ### Elliptic Groups from Abelian Groups (`_a A`) and Theorem 3.3 -/

/-- Type wrapper representing the elliptic group `_a A` built from an additive abelian group `A`
and a base point `a : A` via `x ⋆ y = a - x - y`. -/
@[ext]
structure Shift {A : Type*} (a : A) where
  /-- Embed an element `x : A` into `_a A`. -/
  ofAdd ::
  /-- Extract the underlying element of `A`. -/
  val : A
  deriving DecidableEq

namespace Shift

/-- Equivalence between `A` and the carrier of `Shift a`. -/
def equiv {A : Type*} (a : A) : A ≃ Shift a where
  toFun := ofAdd
  invFun := val
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem val_ofAdd {A : Type*} (a x : A) : (ofAdd x : Shift a).val = x := rfl

@[simp]
theorem ofAdd_val {A : Type*} {a : A} (x : Shift a) : ofAdd x.val = x := rfl

section AbelianShift

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- **Lemma 3.1 (i)**: An additive abelian group `A` with `a : A` becomes an elliptic group
`_a A` under `x ⋆ y := a - x - y`. -/
instance instEllipticGroup (a : A) : EllipticGroup (Shift a) where
  op x y := ⟨a - x.val - y.val⟩
  op_comm x y := Shift.ext (by dsimp only; rw [sub_sub, add_comm x.val y.val, ← sub_sub])
  op_op_left x y := Shift.ext (by dsimp only; abel)
  op_entropic x y z w := Shift.ext (by dsimp only; abel)

@[simp, grind =]
theorem op_val (a : A) (x y : Shift a) : (x ⋆ y).val = a - x.val - y.val := rfl

@[simp, grind =]
theorem op_ofAdd (a x y : A) : (ofAdd x : Shift a) ⋆ ofAdd y = ofAdd (a - x - y) := rfl

/-- **Lemma 3.1 (ii)**: Any group homomorphism `f : A →+ B` defines a morphism of elliptic
groups `_a A →ₑ _{f a} B`. -/
def homOfAddMonoidHom (f : A →+ B) (a : A) : Shift a →ₑ Shift (f a) where
  toFun x := ⟨f x.val⟩
  map_op' x y := Shift.ext (by simp [map_sub])

@[simp, grind =]
theorem homOfAddMonoidHom_apply (f : A →+ B) (a : A) (x : Shift a) :
    (homOfAddMonoidHom f a x).val = f x.val := rfl

/-- Any group isomorphism `e : A ≃+ B` defines an isomorphism of elliptic groups
`_a A ≃ₑ _{e a} B`. -/
def equivOfAddEquiv (e : A ≃+ B) (a : A) : Shift a ≃ₑ Shift (e a) where
  toFun x := ⟨e x.val⟩
  invFun y := ⟨e.symm y.val⟩
  left_inv x := Shift.ext (e.symm_apply_apply x.val)
  right_inv y := Shift.ext (e.apply_symm_apply y.val)
  map_op' x y := Shift.ext (by simp [map_sub])

@[simp, grind =]
theorem equivOfAddEquiv_apply (e : A ≃+ B) (a : A) (x : Shift a) :
    (equivOfAddEquiv e a x).val = e x.val := rfl

@[simp, grind =]
theorem equivOfAddEquiv_symm_apply (e : A ≃+ B) (a : A) (y : Shift (e a)) :
    ((equivOfAddEquiv e a).symm y).val = e.symm y.val := rfl

/-- **Lemma 3.1 (iii)**: For any `c : A`, `x ↦ x + c` is a group isomorphism
`A ≃+ (Shift a, +_c)`. -/
def assocAddEquiv (a c : A) : A ≃+ AssocAdd (Shift a) ⟨c⟩ where
  toFun x := ⟨⟨x + c⟩⟩
  invFun y := y.val.val - c
  left_inv x := by simp
  right_inv y := AssocAdd.ext (Shift.ext (by simp))
  map_add' x y := AssocAdd.ext <| Shift.ext <| by
    simp only [AssocAdd.val_add, assocAdd_def, op_val]
    abel

@[simp, grind =]
theorem assocAddEquiv_apply (a c x : A) : (assocAddEquiv a c x).val.val = x + c := rfl

@[simp, grind =]
theorem assocAddEquiv_symm_apply (a c : A) (y : AssocAdd (Shift a) ⟨c⟩) :
    (assocAddEquiv a c).symm y = y.val.val - c := rfl

/-- At `c = 0`, the associated addition on `Shift a` literally coincides with addition in `A`. -/
theorem assocAdd_zero_val (a x y : A) :
    (⟨⟨x⟩⟩ + ⟨⟨y⟩⟩ : AssocAdd (Shift a) ⟨0⟩).val.val = x + y := by
  simp only [AssocAdd.val_add, assocAdd_def, op_val]
  abel

end AbelianShift

end Shift

/-- **Corollary (Section 3.3)**: Any abelian group `A` is isomorphic to the associated group
`(Shift 0, +_0)` of the elliptic group `_0 A`. -/
def equivAssocAddShiftZero (A : Type*) [AddCommGroup A] :
    A ≃+ AssocAdd (Shift (0 : A)) ⟨0⟩ :=
  Shift.assocAddEquiv 0 0

section StructureTheorem

variable {S : Type*} [EllipticGroup S]

/-- Explicit operation identity for **Theorem 3.3 (`\label{2.3}`)**: for any `o : S`, the
elliptic group operation on `S` equals `x ⋆ y = (o ⋆ o) -_o x -_o y` in `(S, +_o)`. -/
theorem op_eq_assocSub_assocSub (o x y : S) :
    x ⋆ y = assocSub o (assocSub o (o ⋆ o) x) y := by
  let c : AssocAdd S o := ⟨o ⋆ o⟩
  have h1 : ∀ u z : AssocAdd S o, u + ⟨o ⋆ (u + z).val⟩ = (⟨o ⋆ z.val⟩ : AssocAdd S o) := by
    intro u z
    apply AssocAdd.ext
    simp only [AssocAdd.val_add, assocAdd_def, op_op_left]
  have h2 : ∀ u : AssocAdd S o, (⟨o ⋆ (u + c).val⟩ : AssocAdd S o) = -u := by
    intro u
    apply eq_neg_of_add_eq_zero_left
    rw [add_comm, h1 u c]
    apply AssocAdd.ext
    simp only [AssocAdd.val_zero, c, op_op_left]
  have h3 : ∀ v : AssocAdd S o, (⟨o ⋆ v.val⟩ : AssocAdd S o) = c - v := by
    intro v
    have hv := h2 (v - c)
    rwa [sub_add_cancel, neg_sub] at hv
  have h4 : (⟨x ⋆ y⟩ : AssocAdd S o) = c - ⟨x⟩ - ⟨y⟩ := by
    calc (⟨x ⋆ y⟩ : AssocAdd S o)
      _ = ⟨o ⋆ (o ⋆ (x ⋆ y))⟩ := AssocAdd.ext (op_op_left o (x ⋆ y)).symm
      _ = ⟨o ⋆ (⟨x⟩ + ⟨y⟩ : AssocAdd S o).val⟩ := AssocAdd.ext rfl
      _ = c - (⟨x⟩ + ⟨y⟩) := h3 (⟨x⟩ + ⟨y⟩)
      _ = c - ⟨x⟩ - ⟨y⟩ := by abel
  simpa only [AssocAdd.val_sub, c] using congrArg AssocAdd.val h4

/-- **Theorem 3.3 (`\label{2.3}`)**: For any nonempty elliptic group `S` and any `o : S`,
`S` is isomorphic (and operation-identical) to `_{(o ⋆ o)}(S, +_o)`. -/
def equivShiftAssocAdd (o : S) : S ≃ₑ Shift (⟨o ⋆ o⟩ : AssocAdd S o) where
  toFun x := ⟨⟨x⟩⟩
  invFun y := y.val.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_op' x y := Shift.ext <| AssocAdd.ext <| by
    simpa only [Shift.op_val, AssocAdd.val_sub] using op_eq_assocSub_assocSub o x y

@[simp, grind =]
theorem equivShiftAssocAdd_apply (o x : S) : (equivShiftAssocAdd o x).val.val = x := rfl

@[simp, grind =]
theorem equivShiftAssocAdd_symm_apply (o : S) (y : Shift (⟨o ⋆ o⟩ : AssocAdd S o)) :
    (equivShiftAssocAdd o).symm y = y.val.val := rfl

/-- Four-variable medial identity `(x ⋆ y) ⋆ (z ⋆ w) = (x ⋆ z) ⋆ (y ⋆ w)` in any elliptic group. -/
theorem op_medial (x y z w : S) : (x ⋆ y) ⋆ (z ⋆ w) = (x ⋆ z) ⋆ (y ⋆ w) := by
  let e := equivShiftAssocAdd x
  apply e.injective
  apply Shift.ext
  apply AssocAdd.ext
  simp only [e.map_op, Shift.op_val, sub_eq_add_neg]
  abel_nf

end StructureTheorem

/-! ### Morphisms of Elliptic Groups and Affine Maps (Section 4) -/

section AffineMorphisms

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- A map `f : A → B` between additive abelian groups is **affine** if it decomposes as a
constant plus an additive group homomorphism, `f(x) = f₀ + f₁(x)`. -/
def IsAffineMap (f : A → B) : Prop :=
  ∃ f₀ : B, ∃ f₁ : A →+ B, ∀ x : A, f x = f₀ + f₁ x

/-- Unfolding characterization of `EllipticGroup.IsAffineMap`. -/
theorem isAffineMap_def (f : A → B) :
    IsAffineMap f ↔ ∃ f₀ : B, ∃ f₁ : A →+ B, ∀ x : A, f x = f₀ + f₁ x := Iff.rfl

/-- Equivalently, `f : A → B` is affine iff `x ↦ f(x) - f(0)` is a group homomorphism. -/
theorem isAffineMap_iff_sub_zero (f : A → B) :
    IsAffineMap f ↔ ∃ f₁ : A →+ B, ∀ x : A, f x - f 0 = f₁ x := by
  constructor
  · rintro ⟨f₀, f₁, hf⟩
    refine ⟨f₁, fun x ↦ ?_⟩
    rw [hf x, hf 0, map_zero, add_zero, add_sub_cancel_left]
  · rintro ⟨f₁, hf⟩
    refine ⟨f 0, f₁, fun x ↦ ?_⟩
    rw [← hf x, add_sub_cancel]

/-- Compatibility `3 • φ(0) + (φ(a) - φ(0)) = b` for a morphism `φ : Shift a →ₑ Shift b`. -/
theorem Shift.hom_compat {a : A} {b : B} (φ : Shift a →ₑ Shift b) :
    3 • (φ ⟨0⟩).val + ((φ ⟨a⟩).val - (φ ⟨0⟩).val) = b := by
  have h00 := congrArg Shift.val (φ.map_op ⟨0⟩ ⟨0⟩)
  simp only [Shift.op_ofAdd, sub_zero, Shift.op_val] at h00
  rw [h00, show (3 : ℕ) • (φ ⟨0⟩).val = (φ ⟨0⟩).val + (φ ⟨0⟩).val + (φ ⟨0⟩).val by
    simp [succ_nsmul, add_assoc]]
  abel

/-- Additivity of the linear part `x ↦ φ(x) - φ(0)` of a morphism `φ : Shift a →ₑ Shift b`. -/
theorem Shift.hom_linear_add {a : A} {b : B} (φ : Shift a →ₑ Shift b) (x y : A) :
    (φ ⟨x + y⟩).val - (φ ⟨0⟩).val =
      ((φ ⟨x⟩).val - (φ ⟨0⟩).val) + ((φ ⟨y⟩).val - (φ ⟨0⟩).val) := by
  let f₀ : B := (φ ⟨0⟩).val
  let f₁fun : A → B := fun z ↦ (φ ⟨z⟩).val - f₀
  have hcompat : 3 • f₀ + f₁fun a = b := Shift.hom_compat φ
  have h3 : (3 : ℕ) • f₀ = f₀ + f₀ + f₀ := by simp [succ_nsmul, add_assoc]
  have hf₁_sub : ∀ z : A, f₁fun (a - z) = f₁fun a - f₁fun z := by
    intro z
    have hz := congrArg Shift.val (φ.map_op ⟨z⟩ ⟨0⟩)
    simp only [Shift.op_ofAdd, sub_zero, Shift.op_val] at hz
    have hz' : (φ ⟨a - z⟩).val = (3 • f₀ + f₁fun a) - (φ ⟨z⟩).val - f₀ :=
      hz.trans (congrArg (fun t ↦ t - (φ ⟨z⟩).val - f₀) hcompat.symm)
    change (φ ⟨a - z⟩).val - f₀ = f₁fun a - f₁fun z
    rw [hz', h3]
    change (f₀ + f₀ + f₀ + ((φ ⟨a⟩).val - f₀) - (φ ⟨z⟩).val - f₀) - f₀ =
      ((φ ⟨a⟩).val - f₀) - ((φ ⟨z⟩).val - f₀)
    abel
  have hxy := congrArg Shift.val (φ.map_op ⟨x⟩ ⟨y⟩)
  simp only [Shift.op_ofAdd, Shift.op_val] at hxy
  have hxy' : (φ ⟨a - x - y⟩).val = (3 • f₀ + f₁fun a) - (φ ⟨x⟩).val - (φ ⟨y⟩).val :=
    hxy.trans (congrArg (fun t ↦ t - (φ ⟨x⟩).val - (φ ⟨y⟩).val) hcompat.symm)
  have hsub := hf₁_sub (x + y)
  rw [show a - (x + y) = a - x - y by abel] at hsub
  have h1 : f₁fun (a - x - y) = f₁fun a - f₁fun x - f₁fun y := by
    change (φ ⟨a - x - y⟩).val - f₀ = f₁fun a - f₁fun x - f₁fun y
    rw [hxy', h3]
    change (f₀ + f₀ + f₀ + ((φ ⟨a⟩).val - f₀) - (φ ⟨x⟩).val - (φ ⟨y⟩).val) - f₀ =
      ((φ ⟨a⟩).val - f₀) - ((φ ⟨x⟩).val - f₀) - ((φ ⟨y⟩).val - f₀)
    abel
  have h2 : f₁fun a - f₁fun (x + y) = f₁fun a - f₁fun x - f₁fun y := hsub.symm.trans h1
  calc f₁fun (x + y)
    _ = f₁fun a - (f₁fun a - f₁fun (x + y)) := by abel
    _ = f₁fun a - (f₁fun a - f₁fun x - f₁fun y) := by rw [h2]
    _ = f₁fun x + f₁fun y := by abel

/-- **Proposition 4.1 (`\label{mor_el}`)**: A map `f : Shift a → Shift b` is a morphism of
elliptic groups iff it is affine on `A → B` (`f(x) = f₀ + f₁(x)`) and satisfies the
compatibility condition `3 • f₀ + f₁(a) = b`. -/
theorem Shift.isHom_iff (a : A) (b : B) (f : Shift a → Shift b) :
    (∃ φ : Shift a →ₑ Shift b, ⇑φ = f) ↔
      ∃ f₀ : B, ∃ f₁ : A →+ B, (∀ x : A, f ⟨x⟩ = ⟨f₀ + f₁ x⟩) ∧ 3 • f₀ + f₁ a = b := by
  constructor
  · rintro ⟨φ, rfl⟩
    refine ⟨(φ ⟨0⟩).val,
      AddMonoidHom.mk' (fun x ↦ (φ ⟨x⟩).val - (φ ⟨0⟩).val) (Shift.hom_linear_add φ),
      fun x ↦ Shift.ext ?_, Shift.hom_compat φ⟩
    change (φ ⟨x⟩).val = (φ ⟨0⟩).val + ((φ ⟨x⟩).val - (φ ⟨0⟩).val)
    abel
  · rintro ⟨f₀, f₁, hf, hcompat⟩
    refine ⟨⟨fun x ↦ ⟨f₀ + f₁ x.val⟩, fun x y ↦ Shift.ext ?_⟩, funext fun ⟨x⟩ ↦ (hf x).symm⟩
    simp only [Shift.op_val, map_sub, ← hcompat]
    rw [show (3 : ℕ) • f₀ = f₀ + f₀ + f₀ by simp [succ_nsmul, add_assoc]]
    abel

/-- Bundled bijection between morphisms `Shift a →ₑ Shift b` and compatible affine data
`(f₀, f₁)` satisfying `3 • f₀ + f₁(a) = b`. -/
def Shift.homEquiv (a : A) (b : B) :
    (Shift a →ₑ Shift b) ≃ {p : B × (A →+ B) // 3 • p.1 + p.2 a = b} where
  toFun φ :=
    ⟨((φ ⟨0⟩).val, AddMonoidHom.mk' (fun x ↦ (φ ⟨x⟩).val - (φ ⟨0⟩).val) (Shift.hom_linear_add φ)),
      Shift.hom_compat φ⟩
  invFun p :=
    { toFun x := ⟨p.1.1 + p.1.2 x.val⟩
      map_op' x y := Shift.ext <| by
        simp only [Shift.op_val, map_sub, ← p.2]
        rw [show (3 : ℕ) • p.1.1 = p.1.1 + p.1.1 + p.1.1 by simp [succ_nsmul, add_assoc]]
        abel }
  left_inv φ := by
    ext x
    simp only [AddMonoidHom.mk'_apply]
    abel
  right_inv p := by
    ext x
    · change p.1.1 + p.1.2 0 = p.1.1
      simp
    · change (p.1.1 + p.1.2 x) - (p.1.1 + p.1.2 0) = p.1.2 x
      simp

@[simp, grind =]
theorem Shift.homEquiv_symm_apply (a : A) (b : B)
    (p : {p : B × (A →+ B) // 3 • p.1 + p.2 a = b}) (x : Shift a) :
    ((Shift.homEquiv a b).symm p x).val = p.1.1 + p.1.2 x.val := rfl

@[simp, grind =]
theorem Shift.homEquiv_apply_fst (a : A) (b : B) (φ : Shift a →ₑ Shift b) :
    ((Shift.homEquiv a b φ).1).1 = (φ ⟨0⟩).val := rfl

@[simp, grind =]
theorem Shift.homEquiv_apply_snd (a : A) (b : B) (φ : Shift a →ₑ Shift b) (x : A) :
    ((Shift.homEquiv a b φ).1).2 x = (φ ⟨x⟩).val - (φ ⟨0⟩).val := rfl

/-- Bundled bijection between isomorphisms `Shift a ≃ₑ Shift b` and compatible pairs
`(f₀, f₁)` with `f₁ : A ≃+ B` and `3 • f₀ + f₁(a) = b`. -/
def Shift.equivEquiv (a : A) (b : B) :
    (Shift a ≃ₑ Shift b) ≃ {p : B × (A ≃+ B) // 3 • p.1 + p.2 a = b} where
  toFun e :=
    let g : A ≃+ B :=
      { toFun x := (e ⟨x⟩).val - (e ⟨0⟩).val
        invFun y := (e.symm ⟨y + (e ⟨0⟩).val⟩).val
        left_inv x := by
          dsimp only
          have hx : (⟨(e ⟨x⟩).val - (e ⟨0⟩).val + (e ⟨0⟩).val⟩ : Shift b) = e ⟨x⟩ :=
            Shift.ext (sub_add_cancel _ _)
          rw [hx, e.symm_apply_apply]
        right_inv y := by
          dsimp only
          have hy : e ⟨(e.symm ⟨y + (e ⟨0⟩).val⟩).val⟩ = ⟨y + (e ⟨0⟩).val⟩ := by
            simpa only [Shift.ofAdd_val] using e.apply_symm_apply ⟨y + (e ⟨0⟩).val⟩
          rw [hy]
          exact add_sub_cancel_right y _
        map_add' := Shift.hom_linear_add e.toHom }
    ⟨((e ⟨0⟩).val, g), Shift.hom_compat e.toHom⟩
  invFun p :=
    { toFun x := ⟨p.1.1 + p.1.2 x.val⟩
      invFun y := ⟨p.1.2.symm (y.val - p.1.1)⟩
      left_inv x := Shift.ext (by simp)
      right_inv y := Shift.ext (by simp)
      map_op' x y := Shift.ext <| by
        simp only [Shift.op_val, map_sub, ← p.2]
        rw [show (3 : ℕ) • p.1.1 = p.1.1 + p.1.1 + p.1.1 by simp [succ_nsmul, add_assoc]]
        abel }
  left_inv e := by
    apply DFunLike.coe_injective
    funext x
    apply Shift.ext
    change (e ⟨0⟩).val + ((e ⟨x.val⟩).val - (e ⟨0⟩).val) = (e x).val
    rw [Shift.ofAdd_val]
    abel
  right_inv p := by
    ext x
    · change p.1.1 + p.1.2 0 = p.1.1
      simp
    · change (p.1.1 + p.1.2 x) - (p.1.1 + p.1.2 0) = p.1.2 x
      simp

@[simp, grind =]
theorem Shift.equivEquiv_symm_apply (a : A) (b : B)
    (p : {p : B × (A ≃+ B) // 3 • p.1 + p.2 a = b}) (x : Shift a) :
    ((Shift.equivEquiv a b).symm p x).val = p.1.1 + p.1.2 x.val := rfl

@[simp, grind =]
theorem Shift.equivEquiv_apply_fst (a : A) (b : B) (e : Shift a ≃ₑ Shift b) :
    ((Shift.equivEquiv a b e).1).1 = (e ⟨0⟩).val := rfl

@[simp, grind =]
theorem Shift.equivEquiv_apply_snd (a : A) (b : B) (e : Shift a ≃ₑ Shift b) (x : A) :
    ((Shift.equivEquiv a b e).1).2 x = (e ⟨x⟩).val - (e ⟨0⟩).val := rfl

end AffineMorphisms

/-- The set `ℋ(a) ⊆ B` of values `f(a)` as `f` ranges over group homomorphisms `A →+ B`. -/
def Shift.homImageSet (A B : Type*) [AddCommGroup A] [AddCommGroup B] (a : A) : Set B :=
  {b : B | ∃ f : A →+ B, f a = b}

/-- The set `ℐ(a) ⊆ B` of values `f(a)` as `f` ranges over group isomorphisms `A ≃+ B`. -/
def Shift.isoImageSet (A B : Type*) [AddCommGroup A] [AddCommGroup B] (a : A) : Set B :=
  {b : B | ∃ f : A ≃+ B, f a = b}

section HomIso

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

@[simp, grind =]
theorem Shift.mem_homImageSet {a : A} {b : B} :
    b ∈ Shift.homImageSet A B a ↔ ∃ f : A →+ B, f a = b := Iff.rfl

@[simp, grind =]
theorem Shift.mem_isoImageSet {a : A} {b : B} :
    b ∈ Shift.isoImageSet A B a ↔ ∃ f : A ≃+ B, f a = b := Iff.rfl

/-- **Corollary 4.2 (`\label{homiso}`, morphisms)**: `Hom (Shift a) (Shift b)` is nonempty iff
`b ∈ 3B + ℋ(a)`. -/
theorem Shift.nonempty_hom_iff (a : A) (b : B) :
    Nonempty (Shift a →ₑ Shift b) ↔
      ∃ f₀ : B, ∃ h ∈ Shift.homImageSet A B a, 3 • f₀ + h = b := by
  constructor
  · rintro ⟨φ⟩
    obtain ⟨⟨f₀, f₁⟩, hcompat⟩ := Shift.homEquiv a b φ
    exact ⟨f₀, f₁ a, ⟨f₁, rfl⟩, hcompat⟩
  · rintro ⟨f₀, h, ⟨f₁, rfl⟩, hcompat⟩
    exact ⟨(Shift.homEquiv a b).symm ⟨(f₀, f₁), hcompat⟩⟩

/-- **Corollary 4.2 (`\label{homiso}`, isomorphisms)**: `Shift a` and `Shift b` are isomorphic
iff `b ∈ 3B + ℐ(a)`. -/
theorem Shift.nonempty_equiv_iff (a : A) (b : B) :
    Nonempty (Shift a ≃ₑ Shift b) ↔
      ∃ f₀ : B, ∃ h ∈ Shift.isoImageSet A B a, 3 • f₀ + h = b := by
  constructor
  · rintro ⟨e⟩
    obtain ⟨⟨f₀, f₁⟩, hcompat⟩ := Shift.equivEquiv a b e
    exact ⟨f₀, f₁ a, ⟨f₁, rfl⟩, hcompat⟩
  · rintro ⟨f₀, h, ⟨f₁, rfl⟩, hcompat⟩
    exact ⟨(Shift.equivEquiv a b).symm ⟨(f₀, f₁), hcompat⟩⟩

/-- **Corollary 4.3 (`\label{3invertible}`)**: If multiplication by `3` is surjective on `A`,
then `Shift a` and `Shift 0` are isomorphic for every `a : A`. -/
theorem Shift.nonempty_equiv_zero_of_three_nsmul_surjective
    (h3 : Function.Surjective (fun x : A ↦ 3 • x)) (a : A) :
    Nonempty (Shift a ≃ₑ Shift (0 : A)) := by
  obtain ⟨u, hu⟩ := h3 (-a)
  dsimp only at hu
  rw [Shift.nonempty_equiv_iff]
  exact ⟨u, a, ⟨AddEquiv.refl A, rfl⟩, by rw [hu, neg_add_cancel]⟩

/-! #### Intended-domain sanity checks on `ℤ/3ℤ` -/

/-- No elliptic group morphism exists from `_0 (ℤ/3ℤ)` to `_1 (ℤ/3ℤ)` since `1 ∉ 3(ℤ/3ℤ)`. -/
theorem isEmpty_hom_shift_zero_one_zmod_three :
    IsEmpty (Shift (0 : ZMod 3) →ₑ Shift (1 : ZMod 3)) := by
  rw [← not_nonempty_iff, Shift.nonempty_hom_iff]
  rintro ⟨f₀, h, ⟨f₁, rfl⟩, hc⟩
  rw [map_zero, add_zero] at hc
  have h3 : (3 : ℕ) • f₀ = 0 := by
    rw [nsmul_eq_mul, show ((3 : ℕ) : ZMod 3) = 0 by decide, zero_mul]
  rw [h3] at hc
  exact absurd hc (by decide)

/-- A morphism `_1 (ℤ/3ℤ) →ₑ _0 (ℤ/3ℤ)` exists (the constant map to `0`). -/
theorem nonempty_hom_shift_one_zero_zmod_three :
    Nonempty (Shift (1 : ZMod 3) →ₑ Shift (0 : ZMod 3)) := by
  rw [Shift.nonempty_hom_iff]
  exact ⟨0, 0, ⟨0, rfl⟩, by simp⟩

end HomIso

end EllipticGroup

end Papers.arxiv_2201_05553
