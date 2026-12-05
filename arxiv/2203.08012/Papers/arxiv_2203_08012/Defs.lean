module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: J. P. Fatelo and N. Martins-Ferreira,
"A refinement of ternary Boolean algebras", arXiv:2203.08012 (v1, 2022-03-15),
https://arxiv.org/abs/2203.08012. Original paper copyright (c) 2022 J. P. Fatelo and
N. Martins-Ferreira, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (CC BY 4.0 Section 5;
see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors or
licensors is implied. See README.md. -/

public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Order.BoundedOrder.Basic
public import Mathlib.Order.Lattice

/-!
# Refined Ternary Boolean Systems and Derived Operations

This module formalizes the algebraic system `(A, p, 0, 1)` of Fatelo and Martins-Ferreira
(`arXiv:2203.08012v1`), consisting of a carrier `A` equipped with two constants `0, 1 : A` and a
ternary operation `p : A → A → A → A` satisfying the four axioms `(T1)`–`(T4)`, together with its
derived unary complement `ternCompl`, associative binary operations `ternMul`, `ternJoin`, and
`ternAdd`, canonical carrier wrappers, and all identities and structural implications of Lemma 1.

## Main declarations

* `Papers.arxiv_2203_08012.IsRefinedTernary`,
  `Papers.arxiv_2203_08012.isRefinedTernary_iff`,
  `Papers.arxiv_2203_08012.tern_zero_one`,
  `Papers.arxiv_2203_08012.tern_idem_outer`,
  `Papers.arxiv_2203_08012.tern_distrib_mid`,
  `Papers.arxiv_2203_08012.tern_mid_zero`,
  `Papers.arxiv_2203_08012.tern_mid_one`: Prop-valued typeclass encoding axioms `(T1)`–`(T4)` on
  `(A, p, 0, 1)` and its rewrite rules.
* `Papers.arxiv_2203_08012.ternCompl`, `Papers.arxiv_2203_08012.ternMul`,
  `Papers.arxiv_2203_08012.ternJoin`, `Papers.arxiv_2203_08012.ternAdd`: the derived operations
  `p 1 a 0`, `p 0 a b`, `p a b 1`, and `p a b (ternCompl p a)`.
* `Papers.arxiv_2203_08012.JoinCarrier`, `Papers.arxiv_2203_08012.DerivedAlg`,
  `Papers.arxiv_2203_08012.DerivedLattice`: canonical type wrappers equipping `A` with its
  derived monoid, additive/multiplicative monoid, and lattice/complement typeclass instances,
  together with `Papers.arxiv_2203_08012.joinCarrierEquiv`,
  `Papers.arxiv_2203_08012.derivedAlgEquiv`, and `Papers.arxiv_2203_08012.derivedLatticeEquiv`.
* `Papers.arxiv_2203_08012.ternCompl_involutive`,
  `Papers.arxiv_2203_08012.ternCompl_tern`,
  `Papers.arxiv_2203_08012.tern_flip_ternCompl`,
  `Papers.arxiv_2203_08012.ternCompl_ternMul`,
  `Papers.arxiv_2203_08012.ternCompl_ternJoin`,
  `Papers.arxiv_2203_08012.ternCompl_ternAdd_left`,
  `Papers.arxiv_2203_08012.ternCompl_ternAdd_right`: involutive and De Morgan laws `(L1)`–`(L3)`.
* `Papers.arxiv_2203_08012.ternMul_assoc`, `Papers.arxiv_2203_08012.ternJoin_assoc`,
  `Papers.arxiv_2203_08012.ternAdd_assoc`,
  `Papers.arxiv_2203_08012.exists_monoid_ternMul`,
  `Papers.arxiv_2203_08012.exists_monoid_ternJoin`,
  `Papers.arxiv_2203_08012.exists_addMonoid_ternAdd`: derived monoid structures `(L4)` alongside
  absorbing and unit-addition identities `(L5)`–`(L6)`.
* `Papers.arxiv_2203_08012.ternAdd_tern_eq_ternMul_ternAdd`,
  `Papers.arxiv_2203_08012.tern_eq_ternAdd_ternMul_ternAdd`: characteristic-two outer-addition
  identities.
* `Papers.arxiv_2203_08012.ternAdd_comm_and_right_distrib_of_ternAdd_self_eq_zero`,
  `Papers.arxiv_2203_08012.comm_and_compl_of_zero_eq_diag`,
  `Papers.arxiv_2203_08012.forall_ternMul_self_of_ternCompl_ternMul_eq_zero`,
  `Papers.arxiv_2203_08012.forall_ternJoin_self_of_ternCompl_ternJoin_eq_one`,
  `Papers.arxiv_2203_08012.IsDerivedBoundedDistribLattice`,
  `Papers.arxiv_2203_08012.derivedDistribLattice`,
  `Papers.arxiv_2203_08012.derivedBoundedOrder`,
  `Papers.arxiv_2203_08012.isDerivedBoundedDistribLattice_of_ternMul_or_ternJoin`: conditional
  structural properties `(L7)`–`(L10)`.

## Source correspondence

* `main.tex` (`arXiv:2203.08012v1`):
  * Axioms `(T1)`–`(T4)` (–, lines 95–102):
    `Papers.arxiv_2203_08012.IsRefinedTernary`.
  * Derived operations (line 103): `Papers.arxiv_2203_08012.ternCompl`,
    `Papers.arxiv_2203_08012.ternMul`, `Papers.arxiv_2203_08012.ternJoin`,
    `Papers.arxiv_2203_08012.ternAdd`.
  * Lemma 1 (, `(L1)`–`(L10)`, , , ,
    , , , , , lines 104–121).
  * Equation `(1)` (, line 174):
    `Papers.arxiv_2203_08012.ternAdd_tern_eq_ternMul_ternAdd`,
    `Papers.arxiv_2203_08012.tern_eq_ternAdd_ternMul_ternAdd`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2203_08012

/-! ### Axioms of a refined ternary Boolean system -/

/-- A ternary operation `p : A → A → A → A` on a type `A` with constants `0` and `1` is a refined
ternary Boolean operation if it satisfies `p 0 a 1 = a`, outer idempotency `p a b a = a`, middle
distributivity `p a (p b₁ b₂ b₃) c = p (p a b₁ c) b₂ (p a b₃ c)`, and middle-constant projections
`p a 0 b = a` and `p b 1 a = a`. -/
class IsRefinedTernary {A : Type*} [Zero A] [One A] (p : A → A → A → A) : Prop where
  /-- Left-zero right-one identity: `p 0 a 1 = a`. -/
  zero_one : ∀ a : A, p 0 a 1 = a
  /-- Outer idempotency: `p a b a = a`. -/
  idem_outer : ∀ a b : A, p a b a = a
  /-- Middle distributivity: `p a (p b₁ b₂ b₃) c = p (p a b₁ c) b₂ (p a b₃ c)`. -/
  distrib_mid : ∀ a b₁ b₂ b₃ c : A, p a (p b₁ b₂ b₃) c = p (p a b₁ c) b₂ (p a b₃ c)
  /-- Middle zero selects the first argument: `p a 0 b = a`. -/
  mid_zero : ∀ a b : A, p a 0 b = a
  /-- Middle one selects the third argument: `p b 1 a = a`. -/
  mid_one : ∀ a b : A, p b 1 a = a

/-- Characterization of `IsRefinedTernary p` in terms of its five defining identities. -/
@[simp, grind =]
theorem isRefinedTernary_iff {A : Type*} [Zero A] [One A] {p : A → A → A → A} :
    IsRefinedTernary p ↔
      (∀ a : A, p 0 a 1 = a) ∧
        (∀ a b : A, p a b a = a) ∧
        (∀ a b₁ b₂ b₃ c : A, p a (p b₁ b₂ b₃) c = p (p a b₁ c) b₂ (p a b₃ c)) ∧
        (∀ a b : A, p a 0 b = a) ∧
        (∀ a b : A, p b 1 a = a) :=
  ⟨fun h ↦ ⟨h.zero_one, h.idem_outer, h.distrib_mid, h.mid_zero, h.mid_one⟩,
    fun ⟨h₁, h₂, h₃, h₄, h₅⟩ ↦ ⟨h₁, h₂, h₃, h₄, h₅⟩⟩

section AxiomLemmas

variable {A : Type*} [Zero A] [One A] {p : A → A → A → A} [IsRefinedTernary p]

/-- Left-zero right-one identity `p 0 a 1 = a` for a refined ternary operation. -/
theorem tern_zero_one (a : A) : p 0 a 1 = a :=
  IsRefinedTernary.zero_one a

/-- Outer idempotency `p a b a = a` for a refined ternary operation. -/
theorem tern_idem_outer (a b : A) : p a b a = a :=
  IsRefinedTernary.idem_outer a b

/-- Middle distributivity `p a (p b₁ b₂ b₃) c = p (p a b₁ c) b₂ (p a b₃ c)` for a refined ternary
operation. -/
theorem tern_distrib_mid (a b₁ b₂ b₃ c : A) :
    p a (p b₁ b₂ b₃) c = p (p a b₁ c) b₂ (p a b₃ c) :=
  IsRefinedTernary.distrib_mid a b₁ b₂ b₃ c

/-- Middle-zero projection `p a 0 b = a` for a refined ternary operation. -/
theorem tern_mid_zero (a b : A) : p a 0 b = a :=
  IsRefinedTernary.mid_zero a b

/-- Middle-one projection `p a 1 b = b` for a refined ternary operation. -/
theorem tern_mid_one (a b : A) : p a 1 b = b :=
  IsRefinedTernary.mid_one b a

end AxiomLemmas

/-! ### Derived operations -/

section DerivedOps

/-- Derived unary complement `p 1 a 0` associated with a ternary operation `p`. -/
def ternCompl {A : Type*} [Zero A] [One A] (p : A → A → A → A) (a : A) : A :=
  p 1 a 0

/-- Definitional unfolding of `ternCompl`. -/
theorem ternCompl_def {A : Type*} [Zero A] [One A] (p : A → A → A → A) (a : A) :
    ternCompl p a = p 1 a 0 :=
  rfl

/-- Derived binary multiplication (meet) `p 0 a b` associated with a ternary operation `p`. -/
def ternMul {A : Type*} [Zero A] (p : A → A → A → A) (a b : A) : A :=
  p 0 a b

/-- Definitional unfolding of `ternMul`. -/
theorem ternMul_def {A : Type*} [Zero A] (p : A → A → A → A) (a b : A) :
    ternMul p a b = p 0 a b :=
  rfl

/-- Derived binary join `p a b 1` associated with a ternary operation `p`. -/
def ternJoin {A : Type*} [One A] (p : A → A → A → A) (a b : A) : A :=
  p a b 1

/-- Definitional unfolding of `ternJoin`. -/
theorem ternJoin_def {A : Type*} [One A] (p : A → A → A → A) (a b : A) :
    ternJoin p a b = p a b 1 :=
  rfl

/-- Derived binary addition `p a b (ternCompl p a)` associated with a ternary operation `p`. -/
def ternAdd {A : Type*} [Zero A] [One A] (p : A → A → A → A) (a b : A) : A :=
  p a b (ternCompl p a)

/-- Definitional unfolding of `ternAdd`. -/
theorem ternAdd_def {A : Type*} [Zero A] [One A] (p : A → A → A → A) (a b : A) :
    ternAdd p a b = p a b (ternCompl p a) :=
  rfl

end DerivedOps

/-! ### Canonical carrier wrappers -/

/-- Type wrapper around `A` equipping `ternJoin p` as multiplication with identity `0`. -/
@[ext]
structure JoinCarrier {A : Type*} (p : A → A → A → A) where
  /-- The underlying element of `A`. -/
  val : A

/-- Canonical equivalence between `JoinCarrier p` and the underlying type `A`. -/
def joinCarrierEquiv {A : Type*} (p : A → A → A → A) : JoinCarrier p ≃ A where
  toFun := JoinCarrier.val
  invFun := JoinCarrier.mk
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem joinCarrierEquiv_apply {A : Type*} {p : A → A → A → A} (x : JoinCarrier p) :
    joinCarrierEquiv p x = x.val :=
  rfl

@[simp, grind =]
theorem joinCarrierEquiv_symm_apply {A : Type*} {p : A → A → A → A} (a : A) :
    (joinCarrierEquiv p).symm a = ⟨a⟩ :=
  rfl

/-- The multiplicative identity of `JoinCarrier p` is the underlying `0 : A`. -/
instance {A : Type*} [Zero A] {p : A → A → A → A} : One (JoinCarrier p) :=
  ⟨⟨0⟩⟩

/-- Multiplication on `JoinCarrier p` is given by `ternJoin p`. -/
instance {A : Type*} [One A] {p : A → A → A → A} : Mul (JoinCarrier p) :=
  ⟨fun x y ↦ ⟨ternJoin p x.val y.val⟩⟩

@[simp, grind =]
theorem JoinCarrier.val_one {A : Type*} [Zero A] {p : A → A → A → A} :
    (1 : JoinCarrier p).val = 0 :=
  rfl

@[simp, grind =]
theorem JoinCarrier.val_mul {A : Type*} [One A] {p : A → A → A → A} (x y : JoinCarrier p) :
    (x * y).val = ternJoin p x.val y.val :=
  rfl

/-- Type wrapper around `A` equipping `ternAdd p` as `+` and `ternMul p` as `*`. -/
@[ext]
structure DerivedAlg {A : Type*} (p : A → A → A → A) where
  /-- The underlying element of `A`. -/
  val : A

/-- Canonical equivalence between `DerivedAlg p` and the underlying type `A`. -/
def derivedAlgEquiv {A : Type*} (p : A → A → A → A) : DerivedAlg p ≃ A where
  toFun := DerivedAlg.val
  invFun := DerivedAlg.mk
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem derivedAlgEquiv_apply {A : Type*} {p : A → A → A → A} (x : DerivedAlg p) :
    derivedAlgEquiv p x = x.val :=
  rfl

@[simp, grind =]
theorem derivedAlgEquiv_symm_apply {A : Type*} {p : A → A → A → A} (a : A) :
    (derivedAlgEquiv p).symm a = ⟨a⟩ :=
  rfl

/-- Zero on `DerivedAlg p` is the underlying `0 : A`. -/
instance {A : Type*} [Zero A] {p : A → A → A → A} : Zero (DerivedAlg p) :=
  ⟨⟨0⟩⟩

/-- One on `DerivedAlg p` is the underlying `1 : A`. -/
instance {A : Type*} [One A] {p : A → A → A → A} : One (DerivedAlg p) :=
  ⟨⟨1⟩⟩

/-- Addition on `DerivedAlg p` is given by `ternAdd p`. -/
instance {A : Type*} [Zero A] [One A] {p : A → A → A → A} : Add (DerivedAlg p) :=
  ⟨fun x y ↦ ⟨ternAdd p x.val y.val⟩⟩

/-- Multiplication on `DerivedAlg p` is given by `ternMul p`. -/
instance {A : Type*} [Zero A] {p : A → A → A → A} : Mul (DerivedAlg p) :=
  ⟨fun x y ↦ ⟨ternMul p x.val y.val⟩⟩

@[simp, grind =]
theorem DerivedAlg.val_zero {A : Type*} [Zero A] {p : A → A → A → A} :
    (0 : DerivedAlg p).val = 0 :=
  rfl

@[simp, grind =]
theorem DerivedAlg.val_one {A : Type*} [One A] {p : A → A → A → A} :
    (1 : DerivedAlg p).val = 1 :=
  rfl

@[simp, grind =]
theorem DerivedAlg.val_add {A : Type*} [Zero A] [One A] {p : A → A → A → A}
    (x y : DerivedAlg p) : (x + y).val = ternAdd p x.val y.val :=
  rfl

@[simp, grind =]
theorem DerivedAlg.val_mul {A : Type*} [Zero A] {p : A → A → A → A}
    (x y : DerivedAlg p) : (x * y).val = ternMul p x.val y.val :=
  rfl

/-- Type wrapper around `A` equipping `0`, `1`, `ternJoin p`, `ternMul p`, and `ternCompl p` as
`⊥`, `⊤`, `⊔`, `⊓`, and `ᶜ`. -/
@[ext]
structure DerivedLattice {A : Type*} (p : A → A → A → A) where
  /-- The underlying element of `A`. -/
  val : A

/-- Canonical equivalence between `DerivedLattice p` and the underlying type `A`. -/
def derivedLatticeEquiv {A : Type*} (p : A → A → A → A) : DerivedLattice p ≃ A where
  toFun := DerivedLattice.val
  invFun := DerivedLattice.mk
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem derivedLatticeEquiv_apply {A : Type*} {p : A → A → A → A} (x : DerivedLattice p) :
    derivedLatticeEquiv p x = x.val :=
  rfl

@[simp, grind =]
theorem derivedLatticeEquiv_symm_apply {A : Type*} {p : A → A → A → A} (a : A) :
    (derivedLatticeEquiv p).symm a = ⟨a⟩ :=
  rfl

/-- Bottom element on `DerivedLattice p` is the underlying `0 : A`. -/
instance {A : Type*} [Zero A] {p : A → A → A → A} : Bot (DerivedLattice p) :=
  ⟨⟨0⟩⟩

/-- Top element on `DerivedLattice p` is the underlying `1 : A`. -/
instance {A : Type*} [One A] {p : A → A → A → A} : Top (DerivedLattice p) :=
  ⟨⟨1⟩⟩

/-- Supremum (`⊔`) on `DerivedLattice p` is given by `ternJoin p`. -/
instance {A : Type*} [One A] {p : A → A → A → A} : Max (DerivedLattice p) :=
  ⟨fun x y ↦ ⟨ternJoin p x.val y.val⟩⟩

/-- Infimum (`⊓`) on `DerivedLattice p` is given by `ternMul p`. -/
instance {A : Type*} [Zero A] {p : A → A → A → A} : Min (DerivedLattice p) :=
  ⟨fun x y ↦ ⟨ternMul p x.val y.val⟩⟩

/-- Complement (`ᶜ`) on `DerivedLattice p` is given by `ternCompl p`. -/
instance {A : Type*} [Zero A] [One A] {p : A → A → A → A} : Compl (DerivedLattice p) :=
  ⟨fun x ↦ ⟨ternCompl p x.val⟩⟩

@[simp, grind =]
theorem DerivedLattice.val_bot {A : Type*} [Zero A] {p : A → A → A → A} :
    (⊥ : DerivedLattice p).val = 0 :=
  rfl

@[simp, grind =]
theorem DerivedLattice.val_top {A : Type*} [One A] {p : A → A → A → A} :
    (⊤ : DerivedLattice p).val = 1 :=
  rfl

@[simp, grind =]
theorem DerivedLattice.val_sup {A : Type*} [One A] {p : A → A → A → A}
    (x y : DerivedLattice p) : (x ⊔ y).val = ternJoin p x.val y.val :=
  rfl

@[simp, grind =]
theorem DerivedLattice.val_inf {A : Type*} [Zero A] {p : A → A → A → A}
    (x y : DerivedLattice p) : (x ⊓ y).val = ternMul p x.val y.val :=
  rfl

@[simp, grind =]
theorem DerivedLattice.val_compl {A : Type*} [Zero A] [One A] {p : A → A → A → A}
    (x : DerivedLattice p) : xᶜ.val = ternCompl p x.val :=
  rfl

/-! ### Unconditional identities of refined ternary systems -/

section BasicProperties

variable {A : Type*} [Zero A] [One A] {p : A → A → A → A} [IsRefinedTernary p]

/-- The derived complement sends `1` to `0`. -/
@[simp, grind =]
theorem ternCompl_one : ternCompl p (1 : A) = 0 := by
  rw [ternCompl_def, tern_mid_one (p := p)]

/-- The derived complement sends `0` to `1`. -/
@[simp, grind =]
theorem ternCompl_zero : ternCompl p (0 : A) = 1 := by
  rw [ternCompl_def, tern_mid_zero (p := p)]

/-- Double complement `ternCompl p (ternCompl p a) = a`. -/
@[simp, grind =]
theorem ternCompl_ternCompl (a : A) : ternCompl p (ternCompl p a) = a := by
  rw [ternCompl_def, ternCompl_def, tern_distrib_mid (p := p), tern_mid_one (p := p),
    tern_mid_zero (p := p), tern_zero_one (p := p)]

/-- The derived complement `ternCompl p` is an involution on `A`. -/
theorem ternCompl_involutive : Function.Involutive (ternCompl p) :=
  ternCompl_ternCompl

/-- Complement distributes into the outer arguments of `p`:
`ternCompl p (p a b c) = p (ternCompl p a) b (ternCompl p c)`. -/
theorem ternCompl_tern (a b c : A) :
    ternCompl p (p a b c) = p (ternCompl p a) b (ternCompl p c) := by
  rw [ternCompl_def, tern_distrib_mid (p := p), ← ternCompl_def p, ← ternCompl_def p]

/-- Reversing the outer arguments of `p` complements the middle argument:
`p a b c = p c (ternCompl p b) a`. -/
theorem tern_flip_ternCompl (a b c : A) : p a b c = p c (ternCompl p b) a := by
  rw [ternCompl_def, tern_distrib_mid (p := p), tern_mid_one (p := p), tern_mid_zero (p := p)]

/-- Evaluating `p a b 0` yields `ternMul p (ternCompl p b) a`. -/
theorem tern_zero_right (a b : A) : p a b 0 = ternMul p (ternCompl p b) a := by
  rw [tern_flip_ternCompl (p := p) a b 0, ← ternMul_def p]

/-- Non-commutative De Morgan law for `ternMul`:
`ternCompl p (ternMul p a b) = ternJoin p (ternCompl p b) (ternCompl p a)`. -/
theorem ternCompl_ternMul (a b : A) :
    ternCompl p (ternMul p a b) = ternJoin p (ternCompl p b) (ternCompl p a) := by
  rw [ternMul_def, ternCompl_tern, ternCompl_zero, tern_flip_ternCompl (p := p) 1 a,
    ← ternJoin_def p]

/-- Non-commutative De Morgan law for `ternJoin`:
`ternCompl p (ternJoin p a b) = ternMul p (ternCompl p b) (ternCompl p a)`. -/
theorem ternCompl_ternJoin (a b : A) :
    ternCompl p (ternJoin p a b) = ternMul p (ternCompl p b) (ternCompl p a) := by
  rw [ternJoin_def, ternCompl_tern, ternCompl_one, tern_zero_right (p := p)]

/-- Complementing a derived sum complements the left summand:
`ternCompl p (ternAdd p a b) = ternAdd p (ternCompl p a) b`. -/
theorem ternCompl_ternAdd_left (a b : A) :
    ternCompl p (ternAdd p a b) = ternAdd p (ternCompl p a) b := by
  rw [ternAdd_def, ternCompl_tern, ← ternAdd_def p]

/-- Complementing a derived sum complements the right summand:
`ternCompl p (ternAdd p a b) = ternAdd p a (ternCompl p b)`. -/
theorem ternCompl_ternAdd_right (a b : A) :
    ternCompl p (ternAdd p a b) = ternAdd p a (ternCompl p b) := by
  rw [ternAdd_def, ternCompl_tern, ternCompl_ternCompl,
    tern_flip_ternCompl (p := p) (ternCompl p a), ← ternAdd_def p]

/-- Moving `ternCompl p` between summands of `ternAdd p`:
`ternAdd p (ternCompl p a) b = ternAdd p a (ternCompl p b)`. -/
theorem ternAdd_ternCompl_left_eq_right (a b : A) :
    ternAdd p (ternCompl p a) b = ternAdd p a (ternCompl p b) :=
  (ternCompl_ternAdd_left a b).symm.trans (ternCompl_ternAdd_right a b)

/-- Right-multiplication by `d` distributes over `p a b c` in the outer arguments. -/
theorem ternMul_tern_left (a b c d : A) :
    ternMul p (p a b c) d = p (ternMul p a d) b (ternMul p c d) := by
  rw [ternMul_def, tern_distrib_mid (p := p), ← ternMul_def p, ← ternMul_def p]

/-- Left-join by `d` distributes over `p a b c` in the outer arguments. -/
theorem ternJoin_tern_right (d a b c : A) :
    ternJoin p d (p a b c) = p (ternJoin p d a) b (ternJoin p d c) := by
  rw [ternJoin_def, tern_distrib_mid (p := p), ← ternJoin_def p, ← ternJoin_def p]

/-- Left-addition by `d` distributes over `p a b c` in the outer arguments. -/
theorem ternAdd_tern_right (d a b c : A) :
    ternAdd p d (p a b c) = p (ternAdd p d a) b (ternAdd p d c) := by
  rw [ternAdd_def, tern_distrib_mid (p := p), ← ternAdd_def p, ← ternAdd_def p]

/-- Left multiplicative identity `ternMul p 1 a = a`. -/
@[simp, grind =]
theorem one_ternMul (a : A) : ternMul p 1 a = a := by
  rw [ternMul_def, tern_mid_one (p := p)]

/-- Right multiplicative identity `ternMul p a 1 = a`. -/
@[simp, grind =]
theorem ternMul_one (a : A) : ternMul p a 1 = a := by
  rw [ternMul_def, tern_zero_one (p := p)]

/-- Right zero absorption `ternMul p a 0 = 0`. -/
@[simp, grind =]
theorem ternMul_zero (a : A) : ternMul p a 0 = 0 := by
  rw [ternMul_def, tern_idem_outer (p := p)]

/-- Left zero absorption `ternMul p 0 a = 0`. -/
@[simp, grind =]
theorem zero_ternMul (a : A) : ternMul p 0 a = 0 := by
  rw [ternMul_def, tern_mid_zero (p := p)]

/-- Associativity of `ternMul p`. -/
theorem ternMul_assoc (a b c : A) :
    ternMul p (ternMul p a b) c = ternMul p a (ternMul p b c) := by
  rw [ternMul_def p a b, ternMul_tern_left, zero_ternMul, ← ternMul_def p]

/-- The carrier `A` equipped with `ternMul p` and `1` forms a `Monoid`. -/
theorem exists_monoid_ternMul : ∃ inst : Monoid A, inst.mul = ternMul p ∧ inst.one = 1 :=
  ⟨{ mul := ternMul p, one := 1, mul_assoc := ternMul_assoc,
     one_mul := one_ternMul, mul_one := ternMul_one }, rfl, rfl⟩

/-- Left join identity `ternJoin p 0 a = a`. -/
@[simp, grind =]
theorem zero_ternJoin (a : A) : ternJoin p 0 a = a := by
  rw [ternJoin_def, tern_zero_one (p := p)]

/-- Right join identity `ternJoin p a 0 = a`. -/
@[simp, grind =]
theorem ternJoin_zero (a : A) : ternJoin p a 0 = a := by
  rw [ternJoin_def, tern_mid_zero (p := p)]

/-- Right unit absorption for join: `ternJoin p a 1 = 1`. -/
@[simp, grind =]
theorem ternJoin_one (a : A) : ternJoin p a 1 = 1 := by
  rw [ternJoin_def, tern_mid_one (p := p)]

/-- Left unit absorption for join: `ternJoin p 1 a = 1`. -/
@[simp, grind =]
theorem one_ternJoin (a : A) : ternJoin p 1 a = 1 := by
  rw [ternJoin_def, tern_idem_outer (p := p)]

/-- Associativity of `ternJoin p`. -/
theorem ternJoin_assoc (a b c : A) :
    ternJoin p (ternJoin p a b) c = ternJoin p a (ternJoin p b c) := by
  rw [ternJoin_def p b c, ternJoin_tern_right, ternJoin_one, ← ternJoin_def p]

/-- The carrier `A` equipped with `ternJoin p` and `0` forms a `Monoid`. -/
theorem exists_monoid_ternJoin : ∃ inst : Monoid A, inst.mul = ternJoin p ∧ inst.one = 0 :=
  ⟨{ mul := ternJoin p, one := 0, mul_assoc := ternJoin_assoc,
     one_mul := zero_ternJoin, mul_one := ternJoin_zero }, rfl, rfl⟩

/-- Left additive identity `ternAdd p 0 a = a`. -/
@[simp, grind =]
theorem zero_ternAdd (a : A) : ternAdd p 0 a = a := by
  rw [ternAdd_def, ternCompl_zero, tern_zero_one (p := p)]

/-- Right additive identity `ternAdd p a 0 = a`. -/
@[simp, grind =]
theorem ternAdd_zero (a : A) : ternAdd p a 0 = a := by
  rw [ternAdd_def, tern_mid_zero (p := p)]

/-- Associativity of `ternAdd p`. -/
theorem ternAdd_assoc (a b c : A) :
    ternAdd p (ternAdd p a b) c = ternAdd p a (ternAdd p b c) := by
  rw [ternAdd_def p b c, ternAdd_tern_right, ← ternCompl_ternAdd_right, ← ternAdd_def p]

/-- The carrier `A` equipped with `ternAdd p` and `0` forms an `AddMonoid`. -/
theorem exists_addMonoid_ternAdd : ∃ inst : AddMonoid A, inst.add = ternAdd p ∧ inst.zero = 0 :=
  ⟨{ add := ternAdd p, zero := 0, add_assoc := ternAdd_assoc,
     zero_add := zero_ternAdd, add_zero := ternAdd_zero,
     nsmul := @nsmulRec A ⟨0⟩ ⟨ternAdd p⟩,
     nsmul_zero := fun _ ↦ rfl,
     nsmul_succ := fun _ _ ↦ rfl }, rfl, rfl⟩

/-- Adding `1` on the right yields the complement: `ternAdd p a 1 = ternCompl p a`. -/
@[simp, grind =]
theorem ternAdd_one (a : A) : ternAdd p a 1 = ternCompl p a := by
  rw [ternAdd_def, tern_mid_one (p := p)]

/-- Adding `1` on the left yields the complement: `ternAdd p 1 a = ternCompl p a`. -/
@[simp, grind =]
theorem one_ternAdd (a : A) : ternAdd p 1 a = ternCompl p a := by
  rw [ternAdd_def, ternCompl_one, ← ternCompl_def p]

/-- Adding `1` to itself yields `0`: `ternAdd p 1 1 = 0`. -/
@[grind =]
theorem one_ternAdd_one : ternAdd p (1 : A) 1 = 0 := by
  rw [ternAdd_one, ternCompl_one]

end BasicProperties

/-! ### Canonical monoid instances on wrapper carriers -/

/-- `JoinCarrier p` is a `Monoid` under `ternJoin p` with identity `0`. -/
instance {A : Type*} [Zero A] [One A] {p : A → A → A → A} [IsRefinedTernary p] :
    Monoid (JoinCarrier p) where
  mul_assoc x y z := JoinCarrier.ext (ternJoin_assoc x.val y.val z.val)
  one_mul x := JoinCarrier.ext (zero_ternJoin x.val)
  mul_one x := JoinCarrier.ext (ternJoin_zero x.val)

/-- `DerivedAlg p` is an `AddMonoid` under `ternAdd p` with zero `0`. -/
instance {A : Type*} [Zero A] [One A] {p : A → A → A → A} [IsRefinedTernary p] :
    AddMonoid (DerivedAlg p) where
  add_assoc x y z := DerivedAlg.ext (ternAdd_assoc x.val y.val z.val)
  zero_add x := DerivedAlg.ext (zero_ternAdd x.val)
  add_zero x := DerivedAlg.ext (ternAdd_zero x.val)
  nsmul := nsmulRec

/-- `DerivedAlg p` is a `MonoidWithZero` under `ternMul p` with identity `1` and zero `0`. -/
instance {A : Type*} [Zero A] [One A] {p : A → A → A → A} [IsRefinedTernary p] :
    MonoidWithZero (DerivedAlg p) where
  mul_assoc x y z := DerivedAlg.ext (ternMul_assoc x.val y.val z.val)
  one_mul x := DerivedAlg.ext (one_ternMul x.val)
  mul_one x := DerivedAlg.ext (ternMul_one x.val)
  zero_mul x := DerivedAlg.ext (zero_ternMul x.val)
  mul_zero x := DerivedAlg.ext (ternMul_zero x.val)

/-! ### Conditional structural properties -/

section ConditionalProperties

variable {A : Type*} [Zero A] [One A] {p : A → A → A → A} [IsRefinedTernary p]

/-- When `ternAdd p` has characteristic two (`∀ x, ternAdd p x x = 0`), adding `a` on the left of
`p a b c` yields `ternMul p b (ternAdd p a c)`. -/
theorem ternAdd_tern_eq_ternMul_ternAdd (h : ∀ x : A, ternAdd p x x = 0) (a b c : A) :
    ternAdd p a (p a b c) = ternMul p b (ternAdd p a c) := by
  rw [ternAdd_tern_right, h a, ← ternMul_def p]

/-- When `ternAdd p` has characteristic two (`∀ x, ternAdd p x x = 0`), the ternary operation is
recovered as `p a b c = ternAdd p a (ternMul p b (ternAdd p a c))`. -/
theorem tern_eq_ternAdd_ternMul_ternAdd (h : ∀ x : A, ternAdd p x x = 0) (a b c : A) :
    p a b c = ternAdd p a (ternMul p b (ternAdd p a c)) := by
  rw [← ternAdd_tern_eq_ternMul_ternAdd h, ← ternAdd_assoc, h a, zero_ternAdd]

/-- If `∀ a, ternAdd p a a = 0`, then `ternAdd p` is commutative. -/
theorem ternAdd_comm_of_ternAdd_self_eq_zero (h : ∀ a : A, ternAdd p a a = 0) (a b : A) :
    ternAdd p a b = ternAdd p b a := by
  calc
    ternAdd p a b
      = ternAdd p a (ternAdd p (ternAdd p (ternAdd p a b) (ternAdd p a b)) b) := by
        rw [h (ternAdd p a b), zero_ternAdd]
    _ = ternAdd p (ternAdd p a (ternAdd p a b)) (ternAdd p (ternAdd p a b) b) := by
        rw [ternAdd_assoc (ternAdd p a b), ← ternAdd_assoc a]
    _ = ternAdd p b a := by
        rw [← ternAdd_assoc a a b, h a, zero_ternAdd, ternAdd_assoc a b b, h b, ternAdd_zero]

/-- If `∀ a, ternAdd p a a = 0`, then `ternMul p` right-distributes over `ternAdd p`. -/
theorem ternMul_right_distrib_of_ternAdd_self_eq_zero
    (h : ∀ a : A, ternAdd p a a = 0) (a b c : A) :
    ternMul p (ternAdd p a b) c = ternAdd p (ternMul p a c) (ternMul p b c) := by
  have hcompl : ternMul p (ternCompl p a) c = ternAdd p c (ternMul p a c) := by
    rw [ternMul_def p a c, ternAdd_tern_right, ternAdd_zero, h c, tern_zero_right (p := p)]
  calc
    ternMul p (ternAdd p a b) c
      = p (ternMul p a c) b (ternMul p (ternCompl p a) c) := by
        rw [ternAdd_def, ternMul_tern_left]
    _ = p (ternMul p a c) b (ternAdd p (ternMul p a c) c) := by
        rw [hcompl, ternAdd_comm_of_ternAdd_self_eq_zero h c]
    _ = ternAdd p (ternMul p a c) (ternMul p b c) := by
        rw [tern_eq_ternAdd_ternMul_ternAdd h (ternMul p a c) b, ← ternAdd_assoc,
          h (ternMul p a c), zero_ternAdd]

/-- If `∀ a, ternAdd p a a = 0`, then `ternAdd p` is commutative and `ternMul p` right-distributes
over `ternAdd p`. -/
theorem ternAdd_comm_and_right_distrib_of_ternAdd_self_eq_zero (h : ∀ a : A, ternAdd p a a = 0) :
    (∀ a b : A, ternAdd p a b = ternAdd p b a) ∧
      (∀ a b c : A, ternMul p (ternAdd p a b) c = ternAdd p (ternMul p a c) (ternMul p b c)) :=
  ⟨ternAdd_comm_of_ternAdd_self_eq_zero h, ternMul_right_distrib_of_ternAdd_self_eq_zero h⟩

/-- If `∀ a b, p 0 a b = p a a b`, then `ternMul p (ternCompl p a) a = 0`. -/
theorem ternCompl_ternMul_self_of_zero_eq_diag (h : ∀ a b : A, p 0 a b = p a a b) (a : A) :
    ternMul p (ternCompl p a) a = 0 := by
  rw [← tern_zero_right (p := p), ← h a 0, tern_idem_outer (p := p)]

/-- If `∀ a b, p 0 a b = p a a b`, then `ternMul p a (ternCompl p a) = 0`. -/
theorem ternMul_ternCompl_self_of_zero_eq_diag (h : ∀ a b : A, p 0 a b = p a a b) (a : A) :
    ternMul p a (ternCompl p a) = 0 := by
  have h' := ternCompl_ternMul_self_of_zero_eq_diag h (ternCompl p a)
  rwa [ternCompl_ternCompl] at h'

/-- If `∀ a b, p 0 a b = p a a b`, then `ternJoin p a (ternCompl p a) = 1`. -/
theorem ternJoin_ternCompl_self_of_zero_eq_diag (h : ∀ a b : A, p 0 a b = p a a b) (a : A) :
    ternJoin p a (ternCompl p a) = 1 := by
  apply (ternCompl_involutive (p := p)).injective
  rw [ternCompl_ternJoin, ternCompl_ternCompl, ternMul_ternCompl_self_of_zero_eq_diag h a,
    ternCompl_one]

/-- If `∀ a b, p 0 a b = p a a b`, then `ternJoin p (ternCompl p a) a = 1`. -/
theorem ternCompl_ternJoin_self_of_zero_eq_diag (h : ∀ a b : A, p 0 a b = p a a b) (a : A) :
    ternJoin p (ternCompl p a) a = 1 := by
  have h' := ternJoin_ternCompl_self_of_zero_eq_diag h (ternCompl p a)
  rwa [ternCompl_ternCompl] at h'

/-- If `∀ a b, p 0 a b = p a a b`, then `ternMul p` is commutative. -/
theorem ternMul_comm_of_zero_eq_diag (h : ∀ a b : A, p 0 a b = p a a b) (a b : A) :
    ternMul p a b = ternMul p b a := by
  have h_idem (x : A) : ternMul p x x = x := by
    rw [ternMul_def, h x x, tern_idem_outer (p := p)]
  have h_add_self (x : A) : ternAdd p x x = 0 := by
    rw [ternAdd_def, ← h x, ← ternMul_def p, ternMul_ternCompl_self_of_zero_eq_diag h]
  have h_add_comm := ternAdd_comm_of_ternAdd_self_eq_zero h_add_self
  have h_left_self (x y : A) : ternMul p x (ternAdd p x y) = ternAdd p x (ternMul p x y) := by
    rw [← ternAdd_tern_eq_ternMul_ternAdd h_add_self x x y, ← h x y, ← ternMul_def p]
  let s := ternAdd p a b
  let u := ternMul p a b
  let v := ternMul p b a
  have hs : s = ternAdd p s (ternAdd p u v) := by
    calc
      s = ternMul p s s := (h_idem s).symm
      _ = ternAdd p (ternMul p a s) (ternMul p b s) :=
        ternMul_right_distrib_of_ternAdd_self_eq_zero h_add_self a b s
      _ = ternAdd p (ternAdd p a u) (ternAdd p b v) := by
        rw [show ternMul p a s = ternAdd p a u from h_left_self a b,
          show ternMul p b s = ternAdd p b v by
            change ternMul p b (ternAdd p a b) = ternAdd p b (ternMul p b a)
            rw [h_add_comm a b, h_left_self b a]]
      _ = ternAdd p s (ternAdd p u v) := by
        change ternAdd p (ternAdd p a u) (ternAdd p b v) =
          ternAdd p (ternAdd p a b) (ternAdd p u v)
        rw [ternAdd_assoc a u, ← ternAdd_assoc u b v, h_add_comm u b, ternAdd_assoc b u v,
          ← ternAdd_assoc a b]
  have huv : ternAdd p u v = 0 := by
    calc
      ternAdd p u v = ternAdd p 0 (ternAdd p u v) := (zero_ternAdd (ternAdd p u v)).symm
      _ = ternAdd p (ternAdd p s s) (ternAdd p u v) := by rw [h_add_self s]
      _ = ternAdd p s (ternAdd p s (ternAdd p u v)) := ternAdd_assoc s s (ternAdd p u v)
      _ = ternAdd p s s := by rw [← hs]
      _ = 0 := h_add_self s
  calc
    u = ternAdd p u 0 := (ternAdd_zero u).symm
    _ = ternAdd p u (ternAdd p u v) := by rw [huv]
    _ = ternAdd p (ternAdd p u u) v := (ternAdd_assoc u u v).symm
    _ = v := by rw [h_add_self u, zero_ternAdd]

/-- If `∀ a b, p 0 a b = p a a b`, then `ternJoin p` is commutative. -/
theorem ternJoin_comm_of_zero_eq_diag (h : ∀ a b : A, p 0 a b = p a a b) (a b : A) :
    ternJoin p a b = ternJoin p b a := by
  apply (ternCompl_involutive (p := p)).injective
  rw [ternCompl_ternJoin, ternMul_comm_of_zero_eq_diag h, ← ternCompl_ternJoin]

/-- If `∀ a b, p 0 a b = p a a b`, then both `ternMul p` and `ternJoin p` are commutative and
satisfy `ternMul p a (ternCompl p a) = 0` and `ternJoin p a (ternCompl p a) = 1`. -/
theorem comm_and_compl_of_zero_eq_diag (h : ∀ a b : A, p 0 a b = p a a b) :
    (∀ a b : A, ternMul p a b = ternMul p b a) ∧
      (∀ a b : A, ternJoin p a b = ternJoin p b a) ∧
      (∀ a : A, ternMul p a (ternCompl p a) = 0) ∧
      (∀ a : A, ternJoin p a (ternCompl p a) = 1) :=
  ⟨ternMul_comm_of_zero_eq_diag h, ternJoin_comm_of_zero_eq_diag h,
    ternMul_ternCompl_self_of_zero_eq_diag h, ternJoin_ternCompl_self_of_zero_eq_diag h⟩

/-- Pointwise idempotency of `ternMul p`: if `ternMul p (ternCompl p a) a = 0`, then
`ternMul p a a = a`. -/
theorem ternMul_self_of_ternCompl_ternMul_eq_zero
    {a : A} (h : ternMul p (ternCompl p a) a = 0) : ternMul p a a = a := by
  have ha0 : p a a 0 = 0 := (tern_zero_right (p := p) a a).trans h
  calc
    ternMul p a a = p 0 a a := ternMul_def p a a
    _ = p (p a a 0) a (p a 0 0) := by rw [ha0, tern_mid_zero (p := p)]
    _ = p a (p a a 0) 0 := (tern_distrib_mid (p := p) a a a 0 0).symm
    _ = a := by rw [ha0, tern_mid_zero (p := p)]

/-- Pointwise idempotency of `ternJoin p`: if `ternJoin p a (ternCompl p a) = 1`, then
`ternJoin p a a = a`. -/
theorem ternJoin_self_of_ternJoin_ternCompl_eq_one
    {a : A} (h : ternJoin p a (ternCompl p a) = 1) : ternJoin p a a = a := by
  have hmul : ternMul p (ternCompl p (ternCompl p a)) (ternCompl p a) = 0 := by
    rw [← ternCompl_ternJoin, h, ternCompl_one]
  have hidem := ternMul_self_of_ternCompl_ternMul_eq_zero hmul
  apply (ternCompl_involutive (p := p)).injective
  rw [ternCompl_ternJoin, hidem]

/-- Universal idempotency of `ternMul p` when `∀ a, ternMul p (ternCompl p a) a = 0`. -/
theorem forall_ternMul_self_of_ternCompl_ternMul_eq_zero
    (h : ∀ a : A, ternMul p (ternCompl p a) a = 0) (a : A) : ternMul p a a = a :=
  ternMul_self_of_ternCompl_ternMul_eq_zero (h a)

/-- Universal idempotency of `ternJoin p` when `∀ a, ternJoin p (ternCompl p a) a = 1`. -/
theorem forall_ternJoin_self_of_ternCompl_ternJoin_eq_one
    (h : ∀ a : A, ternJoin p (ternCompl p a) a = 1) (a : A) : ternJoin p a a = a := by
  apply ternJoin_self_of_ternJoin_ternCompl_eq_one
  have h' := h (ternCompl p a)
  rwa [ternCompl_ternCompl] at h'

end ConditionalProperties

/-! ### Bounded distributive lattice structure -/

/-- Predicate asserting that `(A, ternJoin p, ternMul p, 0, 1)` carries a `DistribLattice` and
compatible `BoundedOrder` structure with join `ternJoin p`, meet `ternMul p`, bottom `0`, and
top `1`. -/
def IsDerivedBoundedDistribLattice {A : Type*} [Zero A] [One A] (p : A → A → A → A) : Prop :=
  ∃ (instDL : DistribLattice A) (instBO : @BoundedOrder A instDL.toLE),
    instDL.sup = ternJoin p ∧
      instDL.inf = ternMul p ∧
      @Bot.bot A (@OrderBot.toBot A instDL.toLE instBO.toOrderBot) = 0 ∧
      @Top.top A (@OrderTop.toTop A instDL.toLE instBO.toOrderTop) = 1

/-- Definitional unfolding of `IsDerivedBoundedDistribLattice`. -/
theorem isDerivedBoundedDistribLattice_def {A : Type*} [Zero A] [One A] (p : A → A → A → A) :
    IsDerivedBoundedDistribLattice p =
      ∃ (instDL : DistribLattice A) (instBO : @BoundedOrder A instDL.toLE),
        instDL.sup = ternJoin p ∧
          instDL.inf = ternMul p ∧
          @Bot.bot A (@OrderBot.toBot A instDL.toLE instBO.toOrderBot) = 0 ∧
          @Top.top A (@OrderTop.toTop A instDL.toLE instBO.toOrderTop) = 1 :=
  rfl

/-- Logical equivalence unfolding `IsDerivedBoundedDistribLattice p`. -/
@[simp, grind =]
theorem isDerivedBoundedDistribLattice_iff {A : Type*} [Zero A] [One A] {p : A → A → A → A} :
    IsDerivedBoundedDistribLattice p ↔
      ∃ (instDL : DistribLattice A) (instBO : @BoundedOrder A instDL.toLE),
        instDL.sup = ternJoin p ∧
          instDL.inf = ternMul p ∧
          @Bot.bot A (@OrderBot.toBot A instDL.toLE instBO.toOrderBot) = 0 ∧
          @Top.top A (@OrderTop.toTop A instDL.toLE instBO.toOrderTop) = 1 :=
  Iff.rfl

section DistribLatticeConstruction

variable {A : Type*} [Zero A] [One A] {p : A → A → A → A} [IsRefinedTernary p]

/-- By De Morgan duality, `ternMul p` is commutative and idempotent if and only if `ternJoin p` is
commutative and idempotent. -/
theorem ternMul_comm_and_idem_iff_ternJoin_comm_and_idem :
    ((∀ a b : A, ternMul p a b = ternMul p b a) ∧ (∀ a : A, ternMul p a a = a)) ↔
      ((∀ a b : A, ternJoin p a b = ternJoin p b a) ∧ (∀ a : A, ternJoin p a a = a)) := by
  constructor
  · rintro ⟨hcomm, hidem⟩
    refine ⟨fun a b ↦ ?_, fun a ↦ ?_⟩
    · rw [← ternCompl_ternCompl (p := p) (ternJoin p a b), ternCompl_ternJoin, hcomm,
        ← ternCompl_ternJoin, ternCompl_ternCompl]
    · rw [← ternCompl_ternCompl (p := p) (ternJoin p a a), ternCompl_ternJoin, hidem,
        ternCompl_ternCompl]
  · rintro ⟨hcomm, hidem⟩
    refine ⟨fun a b ↦ ?_, fun a ↦ ?_⟩
    · rw [← ternCompl_ternCompl (p := p) (ternMul p a b), ternCompl_ternMul, hcomm,
        ← ternCompl_ternMul, ternCompl_ternCompl]
    · rw [← ternCompl_ternCompl (p := p) (ternMul p a a), ternCompl_ternMul, hidem,
        ternCompl_ternCompl]

/-- Commutativity, absorption, and left distributivity of `ternJoin p` and `ternMul p` whenever
either `(A, ternMul p, 1)` or `(A, ternJoin p, 0)` is commutative and idempotent. -/
theorem lattice_laws_of_ternMul_or_ternJoin
    (h : ((∀ a b : A, ternMul p a b = ternMul p b a) ∧ (∀ a : A, ternMul p a a = a)) ∨
      ((∀ a b : A, ternJoin p a b = ternJoin p b a) ∧ (∀ a : A, ternJoin p a a = a))) :
    (∀ a b : A, ternJoin p a b = ternJoin p b a) ∧
      (∀ a b : A, ternMul p a b = ternMul p b a) ∧
      (∀ a b : A, ternJoin p a (ternMul p a b) = a) ∧
      (∀ a b : A, ternMul p a (ternJoin p a b) = a) ∧
      (∀ a b c : A, ternMul p a (ternJoin p b c) =
        ternJoin p (ternMul p a b) (ternMul p a c)) := by
  obtain ⟨hmul_comm, hmul_idem⟩ :
      (∀ a b : A, ternMul p a b = ternMul p b a) ∧ (∀ a : A, ternMul p a a = a) :=
    h.elim id ternMul_comm_and_idem_iff_ternJoin_comm_and_idem.mpr
  obtain ⟨hjoin_comm, hjoin_idem⟩ :=
    ternMul_comm_and_idem_iff_ternJoin_comm_and_idem.mp ⟨hmul_comm, hmul_idem⟩
  have hsup_inf (a b : A) : ternJoin p a (ternMul p a b) = a := by
    rw [hmul_comm a b, ternMul_def, ternJoin_tern_right, ternJoin_zero, hjoin_idem,
      tern_idem_outer (p := p)]
  have hinf_sup (a b : A) : ternMul p a (ternJoin p a b) = a := by
    rw [hmul_comm a, ternJoin_def, ternMul_tern_left, hmul_idem, one_ternMul,
      tern_idem_outer (p := p)]
  have hdistrib_right (a b c : A) :
      ternMul p (ternJoin p a b) c = ternJoin p (ternMul p a c) (ternMul p b c) := by
    have habs : ternJoin p (ternMul p a c) c = c := by
      rw [hjoin_comm, hmul_comm a c, hsup_inf]
    calc
      ternMul p (ternJoin p a b) c
        = p (ternMul p a c) b (ternMul p 1 c) := by rw [ternJoin_def, ternMul_tern_left]
      _ = p (ternJoin p (ternMul p a c) 0) b (ternJoin p (ternMul p a c) c) := by
          rw [one_ternMul, ternJoin_zero, habs]
      _ = ternJoin p (ternMul p a c) (ternMul p b c) := by
          rw [← ternJoin_tern_right (p := p), ← ternMul_def p]
  have hdistrib_left (a b c : A) :
      ternMul p a (ternJoin p b c) = ternJoin p (ternMul p a b) (ternMul p a c) := by
    rw [hmul_comm a, hdistrib_right, hmul_comm b a, hmul_comm c a]
  exact ⟨hjoin_comm, hmul_comm, hsup_inf, hinf_sup, hdistrib_left⟩

/-- Distributive lattice structure on `DerivedLattice p` when either `(A, ternMul p, 1)` or
`(A, ternJoin p, 0)` is commutative and idempotent. -/
@[instance_reducible]
def derivedDistribLattice
    (h : ((∀ a b : A, ternMul p a b = ternMul p b a) ∧ (∀ a : A, ternMul p a a = a)) ∨
      ((∀ a b : A, ternJoin p a b = ternJoin p b a) ∧ (∀ a : A, ternJoin p a a = a))) :
    DistribLattice (DerivedLattice p) :=
  let laws := lattice_laws_of_ternMul_or_ternJoin h
  let instLat : Lattice (DerivedLattice p) :=
    Lattice.mk'
      (fun x y ↦ DerivedLattice.ext (laws.1 x.val y.val))
      (fun x y z ↦ DerivedLattice.ext (ternJoin_assoc x.val y.val z.val))
      (fun x y ↦ DerivedLattice.ext (laws.2.1 x.val y.val))
      (fun x y z ↦ DerivedLattice.ext (ternMul_assoc x.val y.val z.val))
      (fun x y ↦ DerivedLattice.ext (laws.2.2.1 x.val y.val))
      (fun x y ↦ DerivedLattice.ext (laws.2.2.2.1 x.val y.val))
  @DistribLattice.ofInfSupLe (DerivedLattice p) instLat fun x y z ↦
    @le_of_eq (DerivedLattice p) instLat.toPreorder _ _
      (DerivedLattice.ext (laws.2.2.2.2 x.val y.val z.val))

@[simp, grind =]
theorem derivedDistribLattice_sup
    (h : ((∀ a b : A, ternMul p a b = ternMul p b a) ∧ (∀ a : A, ternMul p a a = a)) ∨
      ((∀ a b : A, ternJoin p a b = ternJoin p b a) ∧ (∀ a : A, ternJoin p a a = a)))
    (x y : DerivedLattice p) :
    (derivedDistribLattice h).sup x y = x ⊔ y :=
  rfl

@[simp, grind =]
theorem derivedDistribLattice_inf
    (h : ((∀ a b : A, ternMul p a b = ternMul p b a) ∧ (∀ a : A, ternMul p a a = a)) ∨
      ((∀ a b : A, ternJoin p a b = ternJoin p b a) ∧ (∀ a : A, ternJoin p a a = a)))
    (x y : DerivedLattice p) :
    (derivedDistribLattice h).inf x y = x ⊓ y :=
  rfl

/-- Characterization of the partial order of `derivedDistribLattice h` in terms of `ternJoin p`. -/
theorem derivedDistribLattice_le_iff
    (h : ((∀ a b : A, ternMul p a b = ternMul p b a) ∧ (∀ a : A, ternMul p a a = a)) ∨
      ((∀ a b : A, ternJoin p a b = ternJoin p b a) ∧ (∀ a : A, ternJoin p a a = a)))
    (x y : DerivedLattice p) :
    (derivedDistribLattice h).le x y ↔ ternJoin p x.val y.val = y.val :=
  DerivedLattice.ext_iff

/-- Bounded order structure on `DerivedLattice p` compatible with `derivedDistribLattice h` when
either `(A, ternMul p, 1)` or `(A, ternJoin p, 0)` is commutative and idempotent. -/
@[instance_reducible]
def derivedBoundedOrder
    (h : ((∀ a b : A, ternMul p a b = ternMul p b a) ∧ (∀ a : A, ternMul p a a = a)) ∨
      ((∀ a b : A, ternJoin p a b = ternJoin p b a) ∧ (∀ a : A, ternJoin p a a = a))) :
    @BoundedOrder (DerivedLattice p) (derivedDistribLattice h).toLE :=
  @BoundedOrder.mk (DerivedLattice p) (derivedDistribLattice h).toLE
    (@OrderTop.mk (DerivedLattice p) (derivedDistribLattice h).toLE ⟨⊤⟩
      fun x ↦ (derivedDistribLattice_le_iff h x ⊤).mpr (ternJoin_one x.val))
    (@OrderBot.mk (DerivedLattice p) (derivedDistribLattice h).toLE ⟨⊥⟩
      fun x ↦ (derivedDistribLattice_le_iff h ⊥ x).mpr (zero_ternJoin x.val))

@[simp, grind =]
theorem derivedBoundedOrder_bot
    (h : ((∀ a b : A, ternMul p a b = ternMul p b a) ∧ (∀ a : A, ternMul p a a = a)) ∨
      ((∀ a b : A, ternJoin p a b = ternJoin p b a) ∧ (∀ a : A, ternJoin p a a = a))) :
    @Bot.bot (DerivedLattice p)
        (@OrderBot.toBot (DerivedLattice p) (derivedDistribLattice h).toLE
          (derivedBoundedOrder h).toOrderBot) = ⊥ :=
  rfl

@[simp, grind =]
theorem derivedBoundedOrder_top
    (h : ((∀ a b : A, ternMul p a b = ternMul p b a) ∧ (∀ a : A, ternMul p a a = a)) ∨
      ((∀ a b : A, ternJoin p a b = ternJoin p b a) ∧ (∀ a : A, ternJoin p a a = a))) :
    @Top.top (DerivedLattice p)
        (@OrderTop.toTop (DerivedLattice p) (derivedDistribLattice h).toLE
          (derivedBoundedOrder h).toOrderTop) = ⊤ :=
  rfl

/-- If either `(A, ternMul p, 1)` or `(A, ternJoin p, 0)` is commutative and idempotent, then
`(A, ternJoin p, ternMul p, 0, 1)` is a bounded distributive lattice. -/
theorem isDerivedBoundedDistribLattice_of_ternMul_or_ternJoin
    (h : ((∀ a b : A, ternMul p a b = ternMul p b a) ∧ (∀ a : A, ternMul p a a = a)) ∨
      ((∀ a b : A, ternJoin p a b = ternJoin p b a) ∧ (∀ a : A, ternJoin p a a = a))) :
    IsDerivedBoundedDistribLattice p := by
  obtain ⟨hjoin_comm, hmul_comm, hsup_inf, hinf_sup, hdistrib_left⟩ :=
    lattice_laws_of_ternMul_or_ternJoin h
  let instLat : Lattice A :=
    @Lattice.mk' A ⟨ternJoin p⟩ ⟨ternMul p⟩ hjoin_comm ternJoin_assoc hmul_comm ternMul_assoc
      hsup_inf hinf_sup
  let instDL : DistribLattice A :=
    @DistribLattice.ofInfSupLe A instLat fun a b c ↦
      @le_of_eq A instLat.toPreorder _ _ (hdistrib_left a b c)
  let instBO : @BoundedOrder A instDL.toLE :=
    @BoundedOrder.mk A instLat.toLE
      { top := 1, le_top := ternJoin_one }
      { bot := 0, bot_le := zero_ternJoin }
  exact ⟨instDL, instBO, rfl, rfl, rfl, rfl⟩

end DistribLatticeConstruction

end Papers.arxiv_2203_08012
