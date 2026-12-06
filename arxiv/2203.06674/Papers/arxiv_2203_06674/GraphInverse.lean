module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yanhui Wang and Dazhi Meng, "Quasi-semilattices on networks", arXiv:2203.06674 (v1),
https://arxiv.org/abs/2203.06674. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Algebra.Group.InverseSemigroup
public import PaperLib.Combinatorics.Quiver.Subpath
public import Mathlib.Algebra.Free
public import Mathlib.GroupTheory.Congruence.Basic

/-!
# Tensor Generators and Graph Inverse Semigroups (`arXiv:2203.06674v1`)

This module formalizes the primitive tensor generators, the graph inverse semigroup `I(\Gamma)` via
relations `(I1)`–`(I4)`, and the carrier and multiplication of the tensor path semigroup
`T(\Gamma)` from Section 5 of Yanhui Wang and Dazhi Meng, *Quasi-semilattices
on networks* (`arXiv:2203.06674v1`), over an arbitrary quiver `(V : Type u) [Quiver.{v} V]`:

1. **Primitive tensor generators (`T^0`, `T`, `T^*`)**: `NetworkTensor` with covariant
   (`cov`, `\psi`), contra-variant (`contra`, `\varphi`), and adjoint (`rev`, `*`) operations.
2. **Graph inverse semigroup `I(\Gamma)`**: `GraphInvRel` encoding relations `(I1)`–`(I4)` on
   `Option (FreeSemigroup (NetworkTensor V))`, the quotient `GraphInvSemigroup V`, its
   `SemigroupWithZero` and `StarMul` structures, and its universal property
   `GraphInvSemigroup.liftHom`.
3. **Tensor path semigroup `T(\Gamma)`**: `TensorPathSemigroup V` of `0` (`empty`) and coterminal
   path pairs `p q^*`, generator embedding `gen`, prefix-matching multiplication `mul`, its
   associativity `mul_assoc_tensor`, and its `SemigroupWithZero` and `StarMul` structures.

## Main declarations

- `Papers.arxiv_2203_06674.NetworkTensor`, `NetworkTensor.cov`, `NetworkTensor.contra`,
  `NetworkTensor.rev`: primitive tensor generators and index/involution maps.
- `Papers.arxiv_2203_06674.GraphInvRel`, `Papers.arxiv_2203_06674.GraphInvSemigroup`,
  `GraphInvSemigroup.liftHom`: presenting congruence `(I1)`–`(I4)`, graph inverse semigroup, and
  universal property.
- `Papers.arxiv_2203_06674.TensorPathSemigroup`, `TensorPathSemigroup.gen`,
  `TensorPathSemigroup.pair_inj_same`, `TensorPathSemigroup.totalPath_isPrefix_same_iff`,
  `TensorPathSemigroup.mul`, `TensorPathSemigroup.instSemigroupWithZero`,
  `TensorPathSemigroup.instStarMul`: tensor path semigroup carrier, multiplication, and involution.

## Source correspondence

- `main.tex` (Section 5, lines 472–564):
  - Relations `(I1)`–`(I4)` and `I(\Gamma)` (lines 476–485): `GraphInvRel`, `GraphInvSemigroup`,
    `GraphInvSemigroup.liftHom`.
  - Tensor generators `T^0`, `T`, `T^*` (line 488): `NetworkTensor`.
  - Tensor path semigroup `T(\Gamma)` and associative product (lines 494–547):
    `TensorPathSemigroup`, `TensorPathSemigroup.gen`, `TensorPathSemigroup.mul`,
    `TensorPathSemigroup.mul_assoc_tensor`, `TensorPathSemigroup.instSemigroupWithZero`,
    `TensorPathSemigroup.instStarMul`.

## Formalization Notes

- Formalization notes on `main.tex` (`arXiv:2203.06674v1`):
  - In the proof of the inverse semigroup lemma (lines 525–545), line 525 omits `\emptyset` and
    writes `T` / `T^1` for `T(\Gamma)` / `T`; line 543 (Case III) leaves `p w_1^* z_2 h^*` unreduced
    without splitting into prefix subcases between `w_1` and `z_2`; line 545 (Case IV) writes
    `p(hw_1 w_2)^*` on the left-hand side instead of `p(hw_2 w_1)^*`. The statement holds as
    written.
-/

public section

namespace Papers.arxiv_2203_06674

open Quiver

universe u v

section TensorGenerators

/-- Primitive tensor generators `T^0 ∪ T ∪ T^*` associated to a quiver `V`. -/
inductive NetworkTensor (V : Type u) [Quiver.{v} V] : Type (max u v)
  | /-- Empty (trivial) tensor `v_v^v` at a vertex `v : V`. -/
    vertex (v : V) : NetworkTensor V
  | /-- Forward edge tensor `e_u^w` for an arrow `e : u ⟶ w`. -/
    edge {u w : V} (e : u ⟶ w) : NetworkTensor V
  | /-- Reversed edge tensor `e_w^u` for an arrow `e : u ⟶ w`. -/
    invEdge {u w : V} (e : u ⟶ w) : NetworkTensor V

namespace NetworkTensor

variable {V : Type u} [Quiver.{v} V]

/-- Covariant index `\psi` (source vertex) of a primitive tensor generator. -/
@[expose] def cov : NetworkTensor V → V
  | vertex v => v
  | @edge _ _ u _ _ => u
  | @invEdge _ _ _ w _ => w
/-- Defining equation for `NetworkTensor.cov`. -/
theorem cov_def (x : NetworkTensor V) :
    x.cov = match x with
      | vertex v => v | @edge _ _ u _ _ => u | @invEdge _ _ _ w _ => w := by
  cases x <;> rfl
@[simp, grind =] theorem cov_vertex (v : V) : (vertex v).cov = v := rfl
@[simp, grind =] theorem cov_edge {u w : V} (e : u ⟶ w) : (edge e).cov = u := rfl
@[simp, grind =] theorem cov_invEdge {u w : V} (e : u ⟶ w) : (invEdge e).cov = w := rfl

/-- Contra-variant index `\varphi` (range vertex) of a primitive tensor generator. -/
@[expose] def contra : NetworkTensor V → V
  | vertex v => v
  | @edge _ _ _ w _ => w
  | @invEdge _ _ u _ _ => u
/-- Defining equation for `NetworkTensor.contra`. -/
theorem contra_def (x : NetworkTensor V) :
    x.contra = match x with
      | vertex v => v | @edge _ _ _ w _ => w | @invEdge _ _ u _ _ => u := by
  cases x <;> rfl
@[simp, grind =] theorem contra_vertex (v : V) : (vertex v).contra = v := rfl
@[simp, grind =] theorem contra_edge {u w : V} (e : u ⟶ w) : (edge e).contra = w := rfl
@[simp, grind =] theorem contra_invEdge {u w : V} (e : u ⟶ w) : (invEdge e).contra = u := rfl

/-- Adjoint involution `*` on primitive tensor generators, fixing vertices and swapping `edge`
with `invEdge`. -/
@[expose] def rev : NetworkTensor V → NetworkTensor V
  | vertex v => vertex v
  | edge e => invEdge e
  | invEdge e => edge e
/-- Defining equation for `NetworkTensor.rev`. -/
theorem rev_def (x : NetworkTensor V) :
    x.rev = match x with
      | vertex v => vertex v | edge e => invEdge e | invEdge e => edge e := by
  cases x <;> rfl
@[simp, grind =] theorem rev_vertex (v : V) : (vertex v).rev = vertex v := rfl
@[simp, grind =] theorem rev_edge {u w : V} (e : u ⟶ w) : (edge e).rev = invEdge e := rfl
@[simp, grind =] theorem rev_invEdge {u w : V} (e : u ⟶ w) : (invEdge e).rev = edge e := rfl
@[simp, grind =] theorem rev_rev (x : NetworkTensor V) : x.rev.rev = x := by cases x <;> rfl
@[simp, grind =] theorem cov_rev (x : NetworkTensor V) : x.rev.cov = x.contra := by cases x <;> rfl
@[simp, grind =] theorem contra_rev (x : NetworkTensor V) : x.rev.contra = x.cov := by
  cases x <;> rfl

end NetworkTensor

end TensorGenerators

section GraphInverseSemigroupSection

/-- Defining relations `(I1)`–`(I4)` for the graph inverse semigroup `I(\Gamma)` on words over
`NetworkTensor V` with an adjoined zero element `none`. -/
inductive GraphInvRel (V : Type u) [Quiver.{v} V] :
    Option (FreeSemigroup (NetworkTensor V)) →
    Option (FreeSemigroup (NetworkTensor V)) → Prop
  | /-- `(I1)` left unit: `s(x) * x = x`. -/
    left_unit (x : NetworkTensor V) :
      GraphInvRel V (some (FreeSemigroup.of (.vertex x.cov) * FreeSemigroup.of x))
        (some (FreeSemigroup.of x))
  | /-- `(I1)` right unit: `x * r(x) = x`. -/
    right_unit (x : NetworkTensor V) :
      GraphInvRel V (some (FreeSemigroup.of x * FreeSemigroup.of (.vertex x.contra)))
        (some (FreeSemigroup.of x))
  | /-- `(I2)` orthogonality of distinct vertices: `u * v = 0` for `u ≠ v`. -/
    vertex_mul_vertex_ne {u v : V} (h : u ≠ v) :
      GraphInvRel V (some (FreeSemigroup.of (.vertex u) * FreeSemigroup.of (.vertex v))) none
  | /-- `(I3)` orthogonality of distinct edges: `e^* * f = 0` for `⟨u₁, w₁, e⟩ ≠ ⟨u₂, w₂, f⟩`. -/
    invEdge_mul_edge_ne {u₁ w₁ u₂ w₂ : V} (e : u₁ ⟶ w₁) (f : u₂ ⟶ w₂)
      (h : (⟨u₁, w₁, e⟩ : Σ a b, a ⟶ b) ≠ ⟨u₂, w₂, f⟩) :
      GraphInvRel V (some (FreeSemigroup.of (.invEdge e) * FreeSemigroup.of (.edge f))) none
  | /-- `(I4)` right inverse relation on edges: `e^* * e = r(e)`. -/
    invEdge_mul_edge_self {u w : V} (e : u ⟶ w) :
      GraphInvRel V (some (FreeSemigroup.of (.invEdge e) * FreeSemigroup.of (.edge e)))
        (some (FreeSemigroup.of (.vertex w)))

namespace GraphInvRel

/-- Semigroup multiplication on `Option (FreeSemigroup (NetworkTensor V))` extending
`FreeSemigroup` multiplication by absorbing `none` as zero. -/
scoped instance instSemigroupOption (V : Type u) [Quiver.{v} V] :
    Semigroup (Option (FreeSemigroup (NetworkTensor V))) where
  mul
    | none, _ => none
    | _, none => none
    | some x, some y => some (x * y)
  mul_assoc a b c := by
    cases a <;> cases b <;> cases c <;>
      first | rfl | exact congrArg some (Semigroup.mul_assoc _ _ _)

@[simp] theorem none_mul_opt {V : Type u} [Quiver.{v} V]
    (a : Option (FreeSemigroup (NetworkTensor V))) : none * a = none := rfl
@[simp] theorem opt_mul_none {V : Type u} [Quiver.{v} V]
    (a : Option (FreeSemigroup (NetworkTensor V))) : a * none = none := by cases a <;> rfl
@[simp] theorem some_mul_some {V : Type u} [Quiver.{v} V]
    (x y : FreeSemigroup (NetworkTensor V)) : (some x) * (some y) = some (x * y) := rfl

end GraphInvRel

section GraphInvBuild

open scoped GraphInvRel

/-- The graph inverse semigroup `I(\Gamma)` of a quiver `V`, constructed as the quotient of
`Option (FreeSemigroup (NetworkTensor V))` by the congruence generated by `(I1)`–`(I4)`. -/
@[expose] def GraphInvSemigroup (V : Type u) [Quiver.{v} V] : Type (max u v) :=
  (conGen (GraphInvRel V)).Quotient

namespace GraphInvSemigroup

variable {V : Type u} [Quiver.{v} V]

/-- Quotient projection from `Option (FreeSemigroup (NetworkTensor V))` to
`GraphInvSemigroup V`. -/
@[expose] def mk (x : Option (FreeSemigroup (NetworkTensor V))) : GraphInvSemigroup V :=
  (x : (conGen (GraphInvRel V)).Quotient)
/-- Defining equation for `GraphInvSemigroup.mk`. -/
theorem mk_def (x : Option (FreeSemigroup (NetworkTensor V))) :
    mk x = (x : (conGen (GraphInvRel V)).Quotient) := rfl

/-- Semigroup with zero structure on `GraphInvSemigroup V`, with `0` given by the class of
`none`. -/
instance instSemigroupWithZero : SemigroupWithZero (GraphInvSemigroup V) where
  mul := (Con.semigroup (conGen (GraphInvRel V))).mul
  mul_assoc := (Con.semigroup (conGen (GraphInvRel V))).mul_assoc
  zero := mk none
  zero_mul x := Con.induction_on x fun _ ↦ rfl
  mul_zero x := Con.induction_on x fun a ↦ by cases a <;> rfl

@[simp] theorem mk_none : (mk none : GraphInvSemigroup V) = 0 := rfl
@[simp] theorem mk_mul (a b : Option (FreeSemigroup (NetworkTensor V))) :
    (mk a * mk b : GraphInvSemigroup V) = mk (a * b) := rfl

/-- Quotient induction principle for `GraphInvSemigroup V`. -/
theorem induction_on {P : GraphInvSemigroup V → Prop} (x : GraphInvSemigroup V)
    (h : ∀ a, P (mk a)) : P x :=
  Con.induction_on x h

/-- Reverse a word in `FreeSemigroup (NetworkTensor V)` while applying `NetworkTensor.rev`
letterwise. -/
@[expose] def revWord (w : FreeSemigroup (NetworkTensor V)) : FreeSemigroup (NetworkTensor V) :=
  (FreeSemigroup.lift (fun t ↦ MulOpposite.op (FreeSemigroup.of t.rev)) w).unop
@[simp] theorem revWord_of (t : NetworkTensor V) :
    revWord (FreeSemigroup.of t : FreeSemigroup (NetworkTensor V)) = FreeSemigroup.of t.rev := rfl
@[simp] theorem revWord_mul (w₁ w₂ : FreeSemigroup (NetworkTensor V)) :
    revWord (w₁ * w₂) = revWord w₂ * revWord w₁ := by simp [revWord, MulOpposite.unop_mul]
@[simp] theorem revWord_revWord (w : FreeSemigroup (NetworkTensor V)) :
    revWord (revWord w) = w := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 t => simp
  | ih2 t w' _ ihw => simp [ihw]

/-- Lift `revWord` to `Option (FreeSemigroup (NetworkTensor V))` fixing `none`. -/
@[expose] def revOpt :
    Option (FreeSemigroup (NetworkTensor V)) → Option (FreeSemigroup (NetworkTensor V))
  | none => none
  | some w => some (revWord w)
@[simp] theorem revOpt_mul (a b : Option (FreeSemigroup (NetworkTensor V))) :
    revOpt (a * b) = revOpt b * revOpt a := by cases a <;> cases b <;> simp [revOpt]
@[simp] theorem revOpt_revOpt (a : Option (FreeSemigroup (NetworkTensor V))) :
    revOpt (revOpt a) = a := by cases a <;> simp [revOpt]

/-- Word reversal `revOpt` preserves the congruence generated by `GraphInvRel V`. -/
theorem conGen_revOpt {a b : Option (FreeSemigroup (NetworkTensor V))}
    (h : conGen (GraphInvRel V) a b) : conGen (GraphInvRel V) (revOpt a) (revOpt b) := by
  induction h with
  | of x y hrel =>
    cases hrel with
    | left_unit t => apply ConGen.Rel.of; simpa [revOpt] using GraphInvRel.right_unit t.rev
    | right_unit t => apply ConGen.Rel.of; simpa [revOpt] using GraphInvRel.left_unit t.rev
    | vertex_mul_vertex_ne hne =>
      apply ConGen.Rel.of; simpa [revOpt] using GraphInvRel.vertex_mul_vertex_ne hne.symm
    | invEdge_mul_edge_ne e f hne =>
      apply ConGen.Rel.of; simpa [revOpt] using GraphInvRel.invEdge_mul_edge_ne f e hne.symm
    | invEdge_mul_edge_self e =>
      apply ConGen.Rel.of; simpa [revOpt] using GraphInvRel.invEdge_mul_edge_self e
  | refl x => exact ConGen.Rel.refl (revOpt x)
  | symm _ ih => exact ConGen.Rel.symm ih
  | trans _ _ ih₁ ih₂ => exact ConGen.Rel.trans ih₁ ih₂
  | mul _ _ ih₁ ih₂ => rw [revOpt_mul, revOpt_mul]; exact ConGen.Rel.mul ih₂ ih₁

/-- `StarMul` structure on `GraphInvSemigroup V` reversing words and applying `NetworkTensor.rev`.
-/
instance instStarMul : StarMul (GraphInvSemigroup V) where
  star x := Con.liftOn x (fun a ↦ mk (revOpt a)) fun _ _ h ↦ (Con.eq _).mpr (conGen_revOpt h)
  star_involutive x := Con.induction_on x fun a ↦ by
    change mk (revOpt (revOpt a)) = mk a; rw [revOpt_revOpt]
  star_mul x y := Con.induction_on₂ x y fun a b ↦ by
    change mk (revOpt (a * b)) = mk (revOpt b) * mk (revOpt a); rw [revOpt_mul, mk_mul]

/-- Embed a primitive tensor `x : NetworkTensor V` into `GraphInvSemigroup V`. -/
@[expose] def ofTensor (x : NetworkTensor V) : GraphInvSemigroup V := mk (some (FreeSemigroup.of x))
/-- Defining equation for `GraphInvSemigroup.ofTensor`. -/
theorem ofTensor_def (x : NetworkTensor V) : ofTensor x = mk (some (FreeSemigroup.of x)) := rfl
/-- Embed a vertex `v : V` as the generator `v_v^v` in `GraphInvSemigroup V`. -/
@[expose] def ofVertex (v : V) : GraphInvSemigroup V := ofTensor (.vertex v)
/-- Defining equation for `GraphInvSemigroup.ofVertex`. -/
theorem ofVertex_def (v : V) : ofVertex v = ofTensor (.vertex v) := rfl
/-- Embed an arrow `e : u ⟶ w` as the generator `e_u^w` in `GraphInvSemigroup V`. -/
@[expose] def ofEdge {u w : V} (e : u ⟶ w) : GraphInvSemigroup V := ofTensor (.edge e)
/-- Defining equation for `GraphInvSemigroup.ofEdge`. -/
theorem ofEdge_def {u w : V} (e : u ⟶ w) : ofEdge e = ofTensor (.edge e) := rfl
/-- Embed the inverse of an arrow `e : u ⟶ w` as `e_w^u` in `GraphInvSemigroup V`. -/
@[expose] def ofInvEdge {u w : V} (e : u ⟶ w) : GraphInvSemigroup V := ofTensor (.invEdge e)
/-- Defining equation for `GraphInvSemigroup.ofInvEdge`. -/
theorem ofInvEdge_def {u w : V} (e : u ⟶ w) : ofInvEdge e = ofTensor (.invEdge e) := rfl

/-- Prepended letter multiplication on word classes in `GraphInvSemigroup V`. -/
theorem mk_cons_word (t : NetworkTensor V) (w : FreeSemigroup (NetworkTensor V)) :
    (mk (some (FreeSemigroup.of t * w)) : GraphInvSemigroup V) =
      ofTensor t * mk (some w) := rfl

/-- The involution `star` fixes `0` in `GraphInvSemigroup V`. -/
theorem star_zero : star (0 : GraphInvSemigroup V) = 0 := rfl
@[simp, grind =] theorem star_ofTensor (x : NetworkTensor V) :
    star (ofTensor x) = ofTensor x.rev := rfl
@[simp, grind =] theorem star_ofVertex (v : V) : star (ofVertex v) = ofVertex v := rfl
@[simp, grind =] theorem star_ofEdge {u w : V} (e : u ⟶ w) : star (ofEdge e) = ofInvEdge e := rfl
@[simp, grind =] theorem star_ofInvEdge {u w : V} (e : u ⟶ w) : star (ofInvEdge e) = ofEdge e := rfl

/-- Relation `(I1)` (left unit) in `GraphInvSemigroup V`. -/
@[simp] theorem ofVertex_cov_mul_ofTensor (x : NetworkTensor V) :
    ofVertex x.cov * ofTensor x = ofTensor x :=
  (Con.eq (conGen (GraphInvRel V))).mpr (ConGen.Rel.of _ _ (GraphInvRel.left_unit x))
/-- Relation `(I1)` (right unit) in `GraphInvSemigroup V`. -/
@[simp] theorem ofTensor_mul_ofVertex_contra (x : NetworkTensor V) :
    ofTensor x * ofVertex x.contra = ofTensor x :=
  (Con.eq (conGen (GraphInvRel V))).mpr (ConGen.Rel.of _ _ (GraphInvRel.right_unit x))
@[simp] theorem ofVertex_mul_self (v : V) : ofVertex v * ofVertex v = ofVertex v :=
  ofVertex_cov_mul_ofTensor (.vertex v)
@[simp] theorem ofVertex_mul_ofEdge {u w : V} (e : u ⟶ w) : ofVertex u * ofEdge e = ofEdge e :=
  ofVertex_cov_mul_ofTensor (.edge e)
@[simp] theorem ofEdge_mul_ofVertex {u w : V} (e : u ⟶ w) : ofEdge e * ofVertex w = ofEdge e :=
  ofTensor_mul_ofVertex_contra (.edge e)
@[simp] theorem ofVertex_mul_ofInvEdge {u w : V} (e : u ⟶ w) :
    ofVertex w * ofInvEdge e = ofInvEdge e := ofVertex_cov_mul_ofTensor (.invEdge e)
@[simp] theorem ofInvEdge_mul_ofVertex {u w : V} (e : u ⟶ w) :
    ofInvEdge e * ofVertex u = ofInvEdge e := ofTensor_mul_ofVertex_contra (.invEdge e)

/-- Relation `(I2)` in `GraphInvSemigroup V`: distinct vertices multiply to `0`. -/
theorem ofVertex_mul_ofVertex_ne {u v : V} (h : u ≠ v) : ofVertex u * ofVertex v = 0 :=
  (Con.eq (conGen (GraphInvRel V))).mpr (ConGen.Rel.of _ _ (GraphInvRel.vertex_mul_vertex_ne h))
/-- Relation `(I3)` in `GraphInvSemigroup V`: distinct edges satisfy `e^* * f = 0`. -/
theorem ofInvEdge_mul_ofEdge_ne {u₁ w₁ u₂ w₂ : V} (e : u₁ ⟶ w₁) (f : u₂ ⟶ w₂)
    (h : (⟨u₁, w₁, e⟩ : Σ a b, a ⟶ b) ≠ ⟨u₂, w₂, f⟩) : ofInvEdge e * ofEdge f = 0 :=
  (Con.eq (conGen (GraphInvRel V))).mpr
    (ConGen.Rel.of _ _ (GraphInvRel.invEdge_mul_edge_ne e f h))
/-- Relation `(I4)` in `GraphInvSemigroup V`: `e^* * e = r(e)`. -/
@[simp] theorem ofInvEdge_mul_ofEdge_self {u w : V} (e : u ⟶ w) :
    ofInvEdge e * ofEdge e = ofVertex w :=
  (Con.eq (conGen (GraphInvRel V))).mpr (ConGen.Rel.of _ _ (GraphInvRel.invEdge_mul_edge_self e))

/-- Extensionality for semigroup homomorphisms out of `GraphInvSemigroup V`: two `MulHom`s agree
if they agree on `0` and on all tensor generators `ofTensor x`. -/
theorem hom_ext {S : Type*} [Mul S] {g₁ g₂ : GraphInvSemigroup V →ₙ* S}
    (h0 : g₁ 0 = g₂ 0) (ht : ∀ x : NetworkTensor V, g₁ (ofTensor x) = g₂ (ofTensor x)) :
    g₁ = g₂ := by
  ext y
  induction y using induction_on with
  | h a =>
    cases a with
    | none => exact h0
    | some w =>
      induction w using FreeSemigroup.recOnMul with
      | ih1 t => exact ht t
      | ih2 t w' _ ihw =>
        have hmul : (mk (some (FreeSemigroup.of t * w')) : GraphInvSemigroup V) =
            ofTensor t * mk (some w') := rfl
        rw [hmul, map_mul, map_mul, ht t, ihw]

section UniversalProperty

variable {S : Type*} [Semigroup S] [Zero S]
  (f : NetworkTensor V → S) (h0l : ∀ s : S, 0 * s = 0) (h0r : ∀ s : S, s * 0 = 0)
  (hI1l : ∀ x : NetworkTensor V, f (.vertex x.cov) * f x = f x)
  (hI1r : ∀ x : NetworkTensor V, f x * f (.vertex x.contra) = f x)
  (hI2 : ∀ {u v : V}, u ≠ v → f (.vertex u) * f (.vertex v) = 0)
  (hI3 : ∀ {u₁ w₁ u₂ w₂ : V} (e : u₁ ⟶ w₁) (e' : u₂ ⟶ w₂),
    (⟨u₁, w₁, e⟩ : Σ a b, a ⟶ b) ≠ ⟨u₂, w₂, e'⟩ → f (.invEdge e) * f (.edge e') = 0)
  (hI4 : ∀ {u w : V} (e : u ⟶ w), f (.invEdge e) * f (.edge e) = f (.vertex w))

/-- Universal property of `GraphInvSemigroup V`: any map `f : NetworkTensor V → S` into a
semigroup with absorbing zero satisfying `(I1)`–`(I4)` lifts uniquely to a semigroup homomorphism
`GraphInvSemigroup V →ₙ* S` sending `0` to `0`. -/
@[expose] def liftHom : GraphInvSemigroup V →ₙ* S :=
  let liftOpt : Option (FreeSemigroup (NetworkTensor V)) →ₙ* S :=
    { toFun := fun | none => 0 | some w => FreeSemigroup.lift f w
      map_mul' := fun a b ↦ by
        cases a with
        | none => exact (h0l _).symm
        | some w₁ => cases b with
          | none => exact (h0r _).symm
          | some w₂ => exact map_mul (FreeSemigroup.lift f) w₁ w₂ }
  have hrel : GraphInvRel V ≤ ⇑(Con.ker liftOpt) := by
    intro a b hab
    cases hab with
    | left_unit x => exact hI1l x
    | right_unit x => exact hI1r x
    | vertex_mul_vertex_ne h => exact hI2 h
    | invEdge_mul_edge_ne e e' h => exact hI3 e e' h
    | invEdge_mul_edge_self e => exact hI4 e
  have hcon : ∀ a b, conGen (GraphInvRel V) a b → liftOpt a = liftOpt b :=
    fun a b hab ↦ Con.conGen_le.mpr hrel hab
  { toFun := fun x ↦ Con.liftOn x liftOpt hcon
    map_mul' := fun x y ↦ Con.induction_on₂ x y fun a b ↦ liftOpt.map_mul a b }

@[simp, grind =] theorem liftHom_zero :
    liftHom f h0l h0r hI1l hI1r hI2 hI3 hI4 0 = 0 := rfl
@[simp, grind =] theorem liftHom_ofTensor (x : NetworkTensor V) :
    liftHom f h0l h0r hI1l hI1r hI2 hI3 hI4 (ofTensor x) = f x := rfl
@[simp, grind =] theorem liftHom_ofVertex (v : V) :
    liftHom f h0l h0r hI1l hI1r hI2 hI3 hI4 (ofVertex v) = f (.vertex v) := rfl
@[simp, grind =] theorem liftHom_ofEdge {u w : V} (e : u ⟶ w) :
    liftHom f h0l h0r hI1l hI1r hI2 hI3 hI4 (ofEdge e) = f (.edge e) := rfl
@[simp, grind =] theorem liftHom_ofInvEdge {u w : V} (e : u ⟶ w) :
    liftHom f h0l h0r hI1l hI1r hI2 hI3 hI4 (ofInvEdge e) = f (.invEdge e) := rfl

/-- Uniqueness part of the universal property of `GraphInvSemigroup V`. -/
theorem liftHom_unique (g : GraphInvSemigroup V →ₙ* S) (hg0 : g 0 = 0)
    (hg : ∀ x : NetworkTensor V, g (ofTensor x) = f x) :
    g = liftHom f h0l h0r hI1l hI1r hI2 hI3 hI4 :=
  hom_ext (by simp [hg0]) (by simp [hg])

end UniversalProperty

end GraphInvSemigroup

end GraphInvBuild

end GraphInverseSemigroupSection

section TensorPathSemigroupSection

open TauCeti.Quiver

/-- Elements of the tensor path semigroup `T(\Gamma)`: either the empty element `empty`
(`\emptyset`) or a formal pair `p q^*` of directed paths `p : Path u t` and `q : Path w t`
sharing a target vertex `t`. -/
inductive TensorPathSemigroup (V : Type u) [Quiver.{v} V] : Type (max u v)
  | /-- The empty element `\emptyset` (zero of `T(\Gamma)`). -/
    empty : TensorPathSemigroup V
  | /-- Coterminal path pair `p q^*` with common range vertex `t`. -/
    pair {u w t : V} (p : Path u t) (q : Path w t) : TensorPathSemigroup V

namespace TensorPathSemigroup

variable {V : Type u} [Quiver.{v} V]

@[simp] theorem empty_ne_pair {u w t : V} (p : Path u t) (q : Path w t) :
    (empty : TensorPathSemigroup V) ≠ pair p q := by intro h; cases h
@[simp] theorem pair_ne_empty {u w t : V} (p : Path u t) (q : Path w t) :
    (pair p q : TensorPathSemigroup V) ≠ empty := by intro h; cases h
@[grind =] theorem pair_inj {u w t u' w' t' : V} {p : Path u t} {q : Path w t}
    {p' : Path u' t'} {q' : Path w' t'} :
    pair p q = pair p' q' ↔ u = u' ∧ w = w' ∧ t = t' ∧ HEq p p' ∧ HEq q q' := by
  constructor
  · intro h; cases h; exact ⟨rfl, rfl, rfl, .rfl, .rfl⟩
  · rintro ⟨rfl, rfl, rfl, hp, hq⟩; obtain rfl := eq_of_heq hp; obtain rfl := eq_of_heq hq; rfl
/-- Injectivity of `TensorPathSemigroup.pair` when endpoints agree. -/
theorem pair_inj_same {u w t : V} {p p' : Path u t} {q q' : Path w t} :
    pair p q = pair p' q' ↔ p = p' ∧ q = q' := by simp

/-- Embed `Option (NetworkTensor V)` generators into `TensorPathSemigroup V`. -/
@[expose] def gen : Option (NetworkTensor V) → TensorPathSemigroup V
  | none => empty
  | some (.vertex v) => pair (.nil : Path v v) .nil
  | some (.edge e) => pair e.toPath .nil
  | some (.invEdge e) => pair .nil e.toPath
/-- Defining equation for `TensorPathSemigroup.gen`. -/
theorem gen_def (a : Option (NetworkTensor V)) :
    gen a = match a with
      | none => empty
      | some (.vertex v) => pair (.nil : Path v v) .nil
      | some (.edge e) => pair e.toPath .nil
      | some (.invEdge e) => pair .nil e.toPath := by
  cases a with | none => rfl | some x => cases x <;> rfl
@[simp, grind =] theorem gen_none : (gen none : TensorPathSemigroup V) = empty := rfl
@[simp, grind =] theorem gen_vertex (v : V) :
    gen (some (.vertex v)) = pair (.nil : Path v v) .nil := rfl
@[simp, grind =] theorem gen_edge {u w : V} (e : u ⟶ w) :
    gen (some (.edge e)) = pair e.toPath .nil := rfl
@[simp, grind =] theorem gen_invEdge {u w : V} (e : u ⟶ w) :
    gen (some (.invEdge e)) = pair .nil e.toPath := rfl

/-- Characterization of prefix divisibility `TotalPath.IsPrefix` via explicit path concatenation.
-/
theorem totalPath_isPrefix_iff {u₁ t₁ u₂ t₂ : V} {p : Path u₁ t₁} {q : Path u₂ t₂} :
    TotalPath.IsPrefix ⟨u₁, t₁, p⟩ ⟨u₂, t₂, q⟩ ↔
      ∃ (h : u₁ = u₂) (z : Path t₁ t₂), (h ▸ p).comp z = q := by
  rw [TotalPath.isPrefix_iff]
  constructor
  · rintro ⟨r, hr⟩
    obtain ⟨hr1, hmk⟩ := TotalPath.mul?_eq_some_iff.mp hr
    obtain ⟨a, b, r'⟩ := r
    change t₁ = a at hr1; subst hr1
    have hu : u₂ = u₁ := (Sigma.mk.inj hmk).1; subst hu
    have hmk' := Sigma.mk.inj (eq_of_heq (Sigma.mk.inj hmk).2)
    have hb : t₂ = b := hmk'.1; subst hb
    exact ⟨rfl, r', (eq_of_heq hmk'.2).symm⟩
  · rintro ⟨rfl, z, rfl⟩; exact ⟨⟨t₁, t₂, z⟩, by simp⟩

/-- Characterization of prefix divisibility `TotalPath.IsPrefix` for paths with a common source
vertex. -/
theorem totalPath_isPrefix_same_iff {u t₁ t₂ : V} {p : Path u t₁} {q : Path u t₂} :
    TotalPath.IsPrefix ⟨u, t₁, p⟩ ⟨u, t₂, q⟩ ↔ ∃ z : Path t₁ t₂, p.comp z = q := by
  rw [totalPath_isPrefix_iff]; exact ⟨fun ⟨_, z, hz⟩ ↦ ⟨z, hz⟩, fun ⟨z, hz⟩ ↦ ⟨rfl, z, hz⟩⟩

private theorem totalPath_isPrefix_comp_left_iff {u t₀ t₁ t₂ : V}
    (x : Path u t₀) (p : Path t₀ t₁) (q : Path t₀ t₂) :
    TotalPath.IsPrefix ⟨u, t₁, x.comp p⟩ ⟨u, t₂, x.comp q⟩ ↔
      TotalPath.IsPrefix ⟨t₀, t₁, p⟩ ⟨t₀, t₂, q⟩ := by
  simp only [totalPath_isPrefix_same_iff]
  constructor
  · rintro ⟨z, hz⟩; rw [Path.comp_assoc] at hz; exact ⟨z, Path.comp_injective_right x hz⟩
  · rintro ⟨z, rfl⟩; exact ⟨z, Path.comp_assoc x p z⟩

private theorem prefix_dichotomy_of_prefix_comp {u t₁ t₂ t₃ : V}
    {q : Path u t₁} {x : Path u t₂} {z : Path t₂ t₃}
    (h : TotalPath.IsPrefix ⟨u, t₁, q⟩ ⟨u, t₃, x.comp z⟩) :
    TotalPath.IsPrefix ⟨u, t₁, q⟩ ⟨u, t₂, x⟩ ∨ TotalPath.IsPrefix ⟨u, t₂, x⟩ ⟨u, t₁, q⟩ := by
  obtain ⟨r, hr⟩ := totalPath_isPrefix_same_iff.mp h
  by_cases hlen : q.length ≤ x.length
  · obtain ⟨s, ⟨hs, -⟩, -⟩ := Path.levi hr hlen
    exact Or.inl (totalPath_isPrefix_same_iff.mpr ⟨s, hs.symm⟩)
  · obtain ⟨s, ⟨hs, -⟩, -⟩ := Path.levi hr.symm (Nat.le_of_not_ge hlen)
    exact Or.inr (totalPath_isPrefix_same_iff.mpr ⟨s, hs.symm⟩)

private theorem not_isPrefix_comp_of_not_isPrefix {w t₁ u t₂ t₃ : V}
    {q : Path w t₁} {x : Path u t₂} (z : Path t₂ t₃)
    (h₁ : ¬ TotalPath.IsPrefix ⟨w, t₁, q⟩ ⟨u, t₂, x⟩)
    (h₂ : ¬ TotalPath.IsPrefix ⟨u, t₂, x⟩ ⟨w, t₁, q⟩) :
    ¬ TotalPath.IsPrefix ⟨w, t₁, q⟩ ⟨u, t₃, x.comp z⟩ ∧
      ¬ TotalPath.IsPrefix ⟨u, t₃, x.comp z⟩ ⟨w, t₁, q⟩ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨rfl, r, hr⟩ := totalPath_isPrefix_iff.mp h
    rcases prefix_dichotomy_of_prefix_comp (totalPath_isPrefix_same_iff.mpr ⟨r, hr⟩) with hq | hx
    · exact h₁ hq
    · exact h₂ hx
  · obtain ⟨rfl, r, hr⟩ := totalPath_isPrefix_iff.mp h
    rw [Path.comp_assoc] at hr; exact h₂ (totalPath_isPrefix_same_iff.mpr ⟨z.comp r, hr⟩)

/-- Multiplication of two pairs `pair p q` and `pair x y` in `TensorPathSemigroup V` via
extended chain addition `\overline{\oplus}`. -/
@[expose] noncomputable def mulPair {u w t u' w' t' : V}
    (p : Path u t) (q : Path w t) (x : Path u' t') (y : Path w' t') :
    TensorPathSemigroup V := by
  classical
  exact
    if h₁ : TotalPath.IsPrefix ⟨w, t, q⟩ ⟨u', t', x⟩ then
      let z : Path t t' := (totalPath_isPrefix_iff.mp h₁).choose_spec.choose
      pair (p.comp z) y
    else if h₂ : TotalPath.IsPrefix ⟨u', t', x⟩ ⟨w, t, q⟩ then
      let z : Path t' t := (totalPath_isPrefix_iff.mp h₂).choose_spec.choose
      pair p (y.comp z)
    else
      empty

/-- Multiplication on `TensorPathSemigroup V` matching extended chain addition `\overline{\oplus}`.
-/
@[expose] noncomputable def mul :
    TensorPathSemigroup V → TensorPathSemigroup V → TensorPathSemigroup V
  | empty, _ => empty
  | _, empty => empty
  | pair p q, pair x y => mulPair p q x y

/-- Left absorption of `empty` under `TensorPathSemigroup.mul`. -/
theorem mul_empty_left (a : TensorPathSemigroup V) : mul empty a = empty := rfl
/-- Right absorption of `empty` under `TensorPathSemigroup.mul`. -/
theorem mul_empty_right (a : TensorPathSemigroup V) : mul a empty = empty := by cases a <;> rfl

private theorem mulPair_of_eq_comp {u w t u' w' t' : V}
    (p : Path u t) (q : Path w t) (x : Path u' t') (y : Path w' t')
    (h : w = u') (z : Path t t') (hz : (h ▸ q).comp z = x) :
    mul (pair p q) (pair x y) = pair (p.comp z) y := by
  subst h
  have hp : TotalPath.IsPrefix ⟨w, t, q⟩ ⟨w, t', x⟩ :=
    totalPath_isPrefix_iff.mpr ⟨rfl, z, hz⟩
  classical
  change mulPair p q x y = pair (p.comp z) y
  rw [mulPair, dite_eq_left hp]
  have hz' := (totalPath_isPrefix_iff.mp hp).choose_spec.choose_spec
  rw [Path.comp_injective_right q (hz'.trans hz.symm)]

private theorem mulPair_of_comp_eq {u w t u' w' t' : V}
    (p : Path u t) (q : Path w t) (x : Path u' t') (y : Path w' t')
    (h : u' = w) (z : Path t' t) (hz : (h ▸ x).comp z = q) :
    mul (pair p q) (pair x y) = pair p (y.comp z) := by
  subst h
  have hp₂ : TotalPath.IsPrefix ⟨u', t', x⟩ ⟨u', t, q⟩ :=
    totalPath_isPrefix_iff.mpr ⟨rfl, z, hz⟩
  classical
  by_cases hp₁ : TotalPath.IsPrefix ⟨u', t, q⟩ ⟨u', t', x⟩
  · have hqt := TotalPath.IsPrefix.antisymm hp₁ hp₂
    have ht : t = t' := (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj hqt).2)).1
    subst ht
    have hqx : q = x := eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj hqt).2)).2
    subst hqx
    have hz_nil : z = .nil := Path.comp_injective_right q (by simpa using hz)
    subst hz_nil
    simpa using mulPair_of_eq_comp p q q y rfl (.nil : Path t t) (by simp)
  · change mulPair p q x y = pair p (y.comp z)
    rw [mulPair, dite_eq_right hp₁, dite_eq_left hp₂]
    have hz' := (totalPath_isPrefix_iff.mp hp₂).choose_spec.choose_spec
    rw [Path.comp_injective_right x (hz'.trans hz.symm)]

private theorem mulPair_eq_empty {u w t u' w' t' : V}
    (p : Path u t) (q : Path w t) (x : Path u' t') (y : Path w' t')
    (h₁ : ¬ TotalPath.IsPrefix ⟨w, t, q⟩ ⟨u', t', x⟩)
    (h₂ : ¬ TotalPath.IsPrefix ⟨u', t', x⟩ ⟨w, t, q⟩) :
    mul (pair p q) (pair x y) = empty := by
  classical
  change mulPair p q x y = empty
  rw [mulPair, dite_eq_right h₁, dite_eq_right h₂]

private theorem mulPair_cases {u w t u' w' t' : V}
    (p : Path u t) (q : Path w t) (x : Path u' t') (y : Path w' t') :
    (∃ (h : w = u') (z : Path t t'), (h ▸ q).comp z = x ∧
      mul (pair p q) (pair x y) = pair (p.comp z) y) ∨
    (∃ (h : u' = w) (z : Path t' t), (h ▸ x).comp z = q ∧
      mul (pair p q) (pair x y) = pair p (y.comp z)) ∨
    (¬ TotalPath.IsPrefix ⟨w, t, q⟩ ⟨u', t', x⟩ ∧
      ¬ TotalPath.IsPrefix ⟨u', t', x⟩ ⟨w, t, q⟩ ∧ mul (pair p q) (pair x y) = empty) := by
  by_cases h₁ : TotalPath.IsPrefix ⟨w, t, q⟩ ⟨u', t', x⟩
  · obtain ⟨h, z, hz⟩ := totalPath_isPrefix_iff.mp h₁
    exact Or.inl ⟨h, z, hz, mulPair_of_eq_comp p q x y h z hz⟩
  · by_cases h₂ : TotalPath.IsPrefix ⟨u', t', x⟩ ⟨w, t, q⟩
    · obtain ⟨h, z, hz⟩ := totalPath_isPrefix_iff.mp h₂
      exact Or.inr (Or.inl ⟨h, z, hz, mulPair_of_comp_eq p q x y h z hz⟩)
    · exact Or.inr (Or.inr ⟨h₁, h₂, mulPair_eq_empty p q x y h₁ h₂⟩)

/-- Associativity of extended chain addition `\overline{\oplus}` on `TensorPathSemigroup V`. -/
theorem mul_assoc_tensor (a b c : TensorPathSemigroup V) :
    mul (mul a b) c = mul a (mul b c) := by
  cases a with
  | empty => simp [mul_empty_left]
  | @pair u₁ w₁ t₁ p q =>
    cases b with
    | empty => simp [mul_empty_left, mul_empty_right]
    | @pair u₂ w₂ t₂ x y =>
      cases c with
      | empty => simp [mul_empty_right]
      | @pair u₃ w₃ t₃ g h =>
        rcases mulPair_cases p q x y with
          ⟨rfl, z₁, hz₁, hab⟩ | ⟨rfl, z₁, hz₁, hab⟩ | ⟨h1l, h1r, hab⟩ <;>
          rcases mulPair_cases x y g h with
            ⟨rfl, z₂, hz₂, hbc⟩ | ⟨rfl, z₂, hz₂, hbc⟩ | ⟨h2l, h2r, hbc⟩
        · dsimp only at hz₁ hz₂; subst hz₁; subst hz₂
          rw [hab, hbc, mulPair_of_eq_comp (p.comp z₁) y (y.comp z₂) h rfl z₂ rfl,
            mulPair_of_eq_comp p q ((q.comp z₁).comp z₂) h rfl (z₁.comp z₂)
              (Path.comp_assoc _ _ _).symm, Path.comp_assoc]
        · dsimp only at hz₁ hz₂
          rw [hab, hbc, mulPair_of_comp_eq (p.comp z₁) y g h rfl z₂ hz₂,
            mulPair_of_eq_comp p q x (h.comp z₂) rfl z₁ hz₁]
        · dsimp only at hz₁; subst hz₁
          rw [hab, hbc, mul_empty_right, mulPair_eq_empty (p.comp z₁) y g h h2l h2r]
        · dsimp only at hz₁ hz₂; subst hz₁; subst hz₂
          rw [hab, hbc]
          rcases mulPair_cases p (y.comp z₁) (y.comp z₂) h with
            ⟨h₃, z₃, hz₃, hl⟩ | ⟨h₃, z₃, hz₃, hl⟩ | ⟨hl₁, hl₂, hl⟩
          · dsimp only at hz₃; rw [Path.comp_assoc] at hz₃
            rw [hl, mulPair_of_eq_comp p (x.comp z₁) (x.comp z₂) h rfl z₃
              (by rw [Path.comp_assoc, Path.comp_injective_right y hz₃])]
          · dsimp only at hz₃; rw [Path.comp_assoc] at hz₃
            rw [hl, mulPair_of_comp_eq p (x.comp z₁) (x.comp z₂) h rfl z₃
              (by rw [Path.comp_assoc, Path.comp_injective_right y hz₃])]
          · rw [totalPath_isPrefix_comp_left_iff] at hl₁ hl₂
            rw [hl, mulPair_eq_empty p (x.comp z₁) (x.comp z₂) h
              (mt (totalPath_isPrefix_comp_left_iff x z₁ z₂).mp hl₁)
              (mt (totalPath_isPrefix_comp_left_iff x z₂ z₁).mp hl₂)]
        · dsimp only at hz₁ hz₂
          rw [hab, hbc,
            mulPair_of_comp_eq p (y.comp z₁) g h rfl (z₂.comp z₁) (by rw [← Path.comp_assoc, hz₂]),
            mulPair_of_comp_eq p q x (h.comp z₂) rfl z₁ hz₁, Path.comp_assoc]
        · dsimp only at hz₁
          obtain ⟨hno1, hno2⟩ := not_isPrefix_comp_of_not_isPrefix z₁ h2r h2l
          rw [hab, hbc, mul_empty_right, mulPair_eq_empty p (y.comp z₁) g h hno2 hno1]
        · dsimp only at hz₂
          obtain ⟨hno1, hno2⟩ := not_isPrefix_comp_of_not_isPrefix z₂ h1l h1r
          rw [hab, hbc, mul_empty_left, mulPair_eq_empty p q (x.comp z₂) h hno1 hno2]
        · rw [hab, hbc, mul_empty_left, mulPair_eq_empty p q x (h.comp z₂) h1l h1r]
        · rw [hab, hbc, mul_empty_left, mul_empty_right]

/-- Semigroup with zero structure on `TensorPathSemigroup V` with `empty` as zero and extended
chain addition `\overline{\oplus}` as multiplication. -/
noncomputable instance instSemigroupWithZero : SemigroupWithZero (TensorPathSemigroup V) where
  mul := mul
  mul_assoc := mul_assoc_tensor
  zero := empty
  zero_mul := mul_empty_left
  mul_zero := mul_empty_right

/-- The empty element of `TensorPathSemigroup V` equals `0`. -/
theorem empty_eq_zero : (empty : TensorPathSemigroup V) = 0 := rfl

/-- `pair p q * pair x y = pair (p.comp z) y` when `x = q z`. -/
theorem pair_mul_pair_of_eq_comp {u w t u' w' t' : V}
    (p : Path u t) (q : Path w t) (x : Path u' t') (y : Path w' t')
    (h : w = u') (z : Path t t') (hz : (h ▸ q).comp z = x) :
    pair p q * pair x y = pair (p.comp z) y :=
  mulPair_of_eq_comp p q x y h z hz

/-- `pair p q * pair x y = pair p (y.comp z)` when `q = x z`. -/
theorem pair_mul_pair_of_comp_eq {u w t u' w' t' : V}
    (p : Path u t) (q : Path w t) (x : Path u' t') (y : Path w' t')
    (h : u' = w) (z : Path t' t) (hz : (h ▸ x).comp z = q) :
    pair p q * pair x y = pair p (y.comp z) :=
  mulPair_of_comp_eq p q x y h z hz

/-- `pair p q * pair x y = 0` when neither `q` nor `x` is a prefix of the other. -/
theorem pair_mul_pair_eq_zero {u w t u' w' t' : V}
    (p : Path u t) (q : Path w t) (x : Path u' t') (y : Path w' t')
    (h₁ : ¬ TotalPath.IsPrefix ⟨w, t, q⟩ ⟨u', t', x⟩)
    (h₂ : ¬ TotalPath.IsPrefix ⟨u', t', x⟩ ⟨w, t, q⟩) :
    pair p q * pair x y = 0 :=
  mulPair_eq_empty p q x y h₁ h₂

/-- Same-source specialization: `pair p q * pair x y = pair (p.comp z) y` when `q.comp z = x`. -/
theorem pair_mul_pair_of_comp {u w t w' t' : V}
    (p : Path u t) (q : Path w t) (x : Path w t') (y : Path w' t')
    (z : Path t t') (hz : q.comp z = x) :
    pair p q * pair x y = pair (p.comp z) y := pair_mul_pair_of_eq_comp p q x y rfl z hz

/-- Same-source specialization: `pair p q * pair x y = pair p (y.comp z)` when `x.comp z = q`. -/
theorem pair_mul_pair_of_comp' {u w t w' t' : V}
    (p : Path u t) (q : Path w t) (x : Path w t') (y : Path w' t')
    (z : Path t' t) (hz : x.comp z = q) :
    pair p q * pair x y = pair p (y.comp z) := pair_mul_pair_of_comp_eq p q x y rfl z hz

/-- Three-way case split for products `pair p q * pair x y` in `TensorPathSemigroup V`. -/
theorem pair_mul_pair_cases {u w t u' w' t' : V}
    (p : Path u t) (q : Path w t) (x : Path u' t') (y : Path w' t') :
    (∃ (h : w = u') (z : Path t t'), (h ▸ q).comp z = x ∧
      pair p q * pair x y = pair (p.comp z) y) ∨
    (∃ (h : u' = w) (z : Path t' t), (h ▸ x).comp z = q ∧
      pair p q * pair x y = pair p (y.comp z)) ∨
    (¬ TotalPath.IsPrefix ⟨w, t, q⟩ ⟨u', t', x⟩ ∧
      ¬ TotalPath.IsPrefix ⟨u', t', x⟩ ⟨w, t, q⟩ ∧ pair p q * pair x y = 0) :=
  mulPair_cases p q x y

/-- Involution `star` on `TensorPathSemigroup V` sending `0` to `0` and `p q^*` to `q p^*`. -/
noncomputable instance instStarMul : StarMul (TensorPathSemigroup V) where
  star
    | empty => empty
    | pair p q => pair q p
  star_involutive s := by cases s <;> rfl
  star_mul a b := by
    cases a with
    | empty => simp [empty_eq_zero]
    | @pair u₁ w₁ t₁ p q =>
      cases b with
      | empty => simp [empty_eq_zero]
      | @pair u₂ w₂ t₂ x y =>
        rcases pair_mul_pair_cases p q x y with
          ⟨rfl, z, hz, hmul⟩ | ⟨rfl, z, hz, hmul⟩ | ⟨h₁, h₂, hmul⟩
        · rw [hmul]; change pair y (p.comp z) = pair y x * pair q p
          rw [pair_mul_pair_of_comp' y x q p z hz]
        · rw [hmul]; change pair (y.comp z) p = pair y x * pair q p
          rw [pair_mul_pair_of_comp y x q p z hz]
        · rw [hmul]; change (0 : TensorPathSemigroup V) = pair y x * pair q p
          rw [pair_mul_pair_eq_zero y x q p h₂ h₁]

/-- The involution `star` fixes `0` in `TensorPathSemigroup V`. -/
theorem star_zero : star (0 : TensorPathSemigroup V) = 0 := rfl
@[simp, grind =] theorem star_pair {u w t : V} (p : Path u t) (q : Path w t) :
    star (pair p q) = pair q p := rfl

end TensorPathSemigroup

end TensorPathSemigroupSection

end Papers.arxiv_2203_06674
