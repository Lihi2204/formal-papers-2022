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

public import Papers.arxiv_2203_08012.NearringSubvarieties

import Mathlib.Tactic.TFAE

/-!
# The Boolean Subvariety of Refined Ternary Boolean Systems

This module formalizes the characterization of Boolean algebras and Boolean rings as a subvariety
of refined ternary Boolean systems `(A, p, 0, 1)` via Church's conditioned disjunction from
J. P. Fatelo and N. Martins-Ferreira, *A refinement of ternary Boolean algebras*
(`arXiv:2203.08012v1`), together with the coincidence of the conditioned disjunction, ring,
near-ring, and affine ternary formulas on Boolean rings, concrete order-`8` instantiation and
separation witnesses, and the comparison with the group Mal'tsev ternary operation.

## Main declarations

* `Papers.arxiv_2203_08012.IsDerivedBooleanAlgebra`,
  `Papers.arxiv_2203_08012.isDerivedBooleanAlgebra_def`,
  `Papers.arxiv_2203_08012.isDerivedBooleanAlgebra_iff`,
  `Papers.arxiv_2203_08012.IsDerivedBooleanAlgebra.isDerivedBoundedDistribLattice`: predicate
  asserting that `(A, ternJoin p, ternMul p, ternCompl p, 0, 1)` forms a `BooleanAlgebra`.
* `Papers.arxiv_2203_08012.IsDerivedBooleanRing`,
  `Papers.arxiv_2203_08012.isDerivedBooleanRing_def`,
  `Papers.arxiv_2203_08012.isDerivedBooleanRing_iff`,
  `Papers.arxiv_2203_08012.IsDerivedBooleanRing.isDerivedCharTwoRing`: predicate asserting that
  `(A, ternAdd p, ternMul p, 0, 1)` forms a `BooleanRing`.
* `Papers.arxiv_2203_08012.conditionedDisjunction`,
  `Papers.arxiv_2203_08012.conditionedDisjunction_def`: derived Church conditioned disjunction
  `ternJoin p (ternMul p (ternCompl p b) a) (ternMul p b c)` and its boundary evaluation rules
  under `[IsRefinedTernary p]`.
* `Papers.arxiv_2203_08012.derivedBooleanAlgebra`,
  `Papers.arxiv_2203_08012.derivedBooleanRing`: bundled `BooleanAlgebra (DerivedLattice p)` and
  `BooleanRing (DerivedAlg p)` constructors from the left-diagonal law
  `∀ a b, p a a b = ternMul p a b`, with `@[simp, grind =]` projection lemmas.
* `Papers.arxiv_2203_08012.ternMul_tern_eq_ternMul_conditionedDisjunction`,
  `Papers.arxiv_2203_08012.ternJoin_tern_eq_ternJoin_conditionedDisjunction`,
  `Papers.arxiv_2203_08012.tern_satisfies_conditionedDisjunction_system`,
  `Papers.arxiv_2203_08012.eq_conditionedDisjunction_iff_system`,
  `Papers.arxiv_2203_08012.existsUnique_conditionedDisjunction_system`: the two-equation lattice
  system characterizing `p a b c` uniquely as `conditionedDisjunction p a b c` whenever `p` induces
  a derived Boolean algebra.
* `Papers.arxiv_2203_08012.booleanAlgebra_subvariety_tfae`,
  `Papers.arxiv_2203_08012.diag_left_eq_ternMul_iff_diag_right_eq_ternJoin`,
  `Papers.arxiv_2203_08012.isDerivedBooleanAlgebra_iff_isDerivedBooleanRing`,
  `Papers.arxiv_2203_08012.isDerivedBooleanAlgebra_iff_tern_eq`,
  `Papers.arxiv_2203_08012.isDerivedBooleanAlgebra_iff_conditionedDisjunction`,
  `Papers.arxiv_2203_08012.isDerivedBooleanAlgebra_iff_diag_left`,
  `Papers.arxiv_2203_08012.isDerivedBooleanAlgebra_iff_diag_right`: equivalence of the five
  Boolean subvariety conditions inside refined ternary Boolean systems.
* `Papers.arxiv_2203_08012.boolAlgConditionedTernary`,
  `Papers.arxiv_2203_08012.boolRingConditionedTernary`,
  `Papers.arxiv_2203_08012.isRefinedTernary_boolAlgConditionedTernary`,
  `Papers.arxiv_2203_08012.instIsRefinedTernaryBoolRingConditionedTernary`,
  `Papers.arxiv_2203_08012.boolRingConditionedTernary_eq_charTwoRingTernary`,
  `Papers.arxiv_2203_08012.boolRingConditionedTernary_eq_charTwoNearringTernary`,
  `Papers.arxiv_2203_08012.boolRingConditionedTernary_eq_affineTernary`,
  `Papers.arxiv_2203_08012.exists_not_comm_boolRingConditionedTernary`: Church's conditioned
  disjunction on Boolean algebras and Boolean rings, recovery of ambient operations (including
  symmetric-difference addition), coincidence with the ring, near-ring, and affine ternary
  formulas, and failure of complete commutativity on nontrivial Boolean rings.
* `Papers.arxiv_2203_08012.finThreeBool_booleanAlgebra_subvariety`,
  `Papers.arxiv_2203_08012.not_isDerivedBooleanAlgebra_upperTriBinMat`,
  `Papers.arxiv_2203_08012.not_isDerivedBooleanRing_upperTriBinMat`: concrete order-`8` Boolean
  subvariety witness on `Fin 3 → Bool` and strict separation from the order-`8` characteristic-two
  matrix ring `upperTriBinMatSubring`.
* `Papers.arxiv_2203_08012.maltsevOp`, `Papers.arxiv_2203_08012.maltsevOp_self_right`,
  `Papers.arxiv_2203_08012.maltsevOp_self_left`,
  `Papers.arxiv_2203_08012.maltsevOp_idem_outer_iff`,
  `Papers.arxiv_2203_08012.not_forall_maltsevOp_idem_outer`,
  `Papers.arxiv_2203_08012.not_forall_tern_self_right`,
  `Papers.arxiv_2203_08012.not_forall_tern_self_left`: the group Mal'tsev ternary operation
  `a * b⁻¹ * c` and its equational separation from refined ternary Boolean operations on nontrivial
  carriers.

## Source correspondence

* `main.tex` (`arXiv:2203.08012v1`):
  * Church's conditioned disjunction, non-commutativity, and coincidence of the Boolean,
    characteristic-two ring, characteristic-two near-ring, and affine ternary formulas on Boolean
    algebras and Boolean rings (lines 67, 81–86):
    `Papers.arxiv_2203_08012.conditionedDisjunction`,
    `Papers.arxiv_2203_08012.boolAlgConditionedTernary`,
    `Papers.arxiv_2203_08012.boolRingConditionedTernary`,
    `Papers.arxiv_2203_08012.isRefinedTernary_boolAlgConditionedTernary`,
    `Papers.arxiv_2203_08012.isDerivedBooleanAlgebra_boolAlgConditionedTernary`,
    `Papers.arxiv_2203_08012.isDerivedBooleanRing_boolAlgConditionedTernary`,
    `Papers.arxiv_2203_08012.instIsRefinedTernaryBoolRingConditionedTernary`,
    `Papers.arxiv_2203_08012.isDerivedBooleanAlgebra_boolRingConditionedTernary`,
    `Papers.arxiv_2203_08012.isDerivedBooleanRing_boolRingConditionedTernary`,
    `Papers.arxiv_2203_08012.boolRingConditionedTernary_eq_charTwoRingTernary`,
    `Papers.arxiv_2203_08012.boolRingConditionedTernary_eq_charTwoNearringTernary`,
    `Papers.arxiv_2203_08012.boolRingConditionedTernary_eq_affineTernary`,
    `Papers.arxiv_2203_08012.exists_not_comm_boolRingConditionedTernary`,
    `Papers.arxiv_2203_08012.finThreeBool_booleanAlgebra_subvariety`,
    `Papers.arxiv_2203_08012.not_isDerivedBooleanAlgebra_upperTriBinMat`,
    `Papers.arxiv_2203_08012.not_isDerivedBooleanRing_upperTriBinMat`.
  * Theorem 1 (, conditions , , , ,
    , lines 130–140) and its proof via De Morgan duality and the two-equation lattice
    uniqueness system (lines 141–151):
    `Papers.arxiv_2203_08012.IsDerivedBooleanAlgebra`,
    `Papers.arxiv_2203_08012.IsDerivedBooleanRing`,
    `Papers.arxiv_2203_08012.derivedBooleanAlgebra`,
    `Papers.arxiv_2203_08012.derivedBooleanRing`,
    `Papers.arxiv_2203_08012.tern_satisfies_conditionedDisjunction_system`,
    `Papers.arxiv_2203_08012.eq_conditionedDisjunction_iff_system`,
    `Papers.arxiv_2203_08012.existsUnique_conditionedDisjunction_system`,
    `Papers.arxiv_2203_08012.diag_left_eq_ternMul_iff_diag_right_eq_ternJoin`,
    `Papers.arxiv_2203_08012.booleanAlgebra_subvariety_tfae`,
    `Papers.arxiv_2203_08012.isDerivedBooleanAlgebra_iff_isDerivedBooleanRing`,
    `Papers.arxiv_2203_08012.isDerivedBooleanAlgebra_iff_tern_eq`,
    `Papers.arxiv_2203_08012.isDerivedBooleanAlgebra_iff_conditionedDisjunction`,
    `Papers.arxiv_2203_08012.isDerivedBooleanAlgebra_iff_diag_left`,
    `Papers.arxiv_2203_08012.isDerivedBooleanAlgebra_iff_diag_right`.
  * Comparison with the ternary Mal'tsev operation `a * b⁻¹ * c` in a group (line 152):
    `Papers.arxiv_2203_08012.maltsevOp`, `Papers.arxiv_2203_08012.maltsevOp_self_right`,
    `Papers.arxiv_2203_08012.maltsevOp_self_left`,
    `Papers.arxiv_2203_08012.maltsevOp_idem_outer_iff`,
    `Papers.arxiv_2203_08012.not_forall_maltsevOp_idem_outer`,
    `Papers.arxiv_2203_08012.not_forall_tern_self_right`,
    `Papers.arxiv_2203_08012.not_forall_tern_self_left`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2203_08012

open scoped symmDiff

/-! ### Derived Boolean algebra and Boolean ring predicates -/

section DerivedPredicates

/-- Predicate asserting that `(A, ternJoin p, ternMul p, ternCompl p, 0, 1)` carries a
`BooleanAlgebra` structure with join `ternJoin p`, meet `ternMul p`, complement `ternCompl p`,
bottom `0`, and top `1`. -/
def IsDerivedBooleanAlgebra {A : Type*} [Zero A] [One A] (p : A → A → A → A) : Prop :=
  ∃ inst : BooleanAlgebra A,
    inst.sup = ternJoin p ∧ inst.inf = ternMul p ∧ inst.compl = ternCompl p ∧
      inst.bot = 0 ∧ inst.top = 1

/-- Definitional unfolding of `IsDerivedBooleanAlgebra`. -/
theorem isDerivedBooleanAlgebra_def {A : Type*} [Zero A] [One A] (p : A → A → A → A) :
    IsDerivedBooleanAlgebra p =
      ∃ inst : BooleanAlgebra A,
        inst.sup = ternJoin p ∧ inst.inf = ternMul p ∧ inst.compl = ternCompl p ∧
          inst.bot = 0 ∧ inst.top = 1 := rfl

/-- Logical equivalence unfolding `IsDerivedBooleanAlgebra p`. -/
@[simp, grind =]
theorem isDerivedBooleanAlgebra_iff {A : Type*} [Zero A] [One A] {p : A → A → A → A} :
    IsDerivedBooleanAlgebra p ↔
      ∃ inst : BooleanAlgebra A,
        inst.sup = ternJoin p ∧ inst.inf = ternMul p ∧ inst.compl = ternCompl p ∧
          inst.bot = 0 ∧ inst.top = 1 := Iff.rfl

/-- Every derived Boolean algebra structure induces a derived bounded distributive lattice
structure with join `ternJoin p`, meet `ternMul p`, bottom `0`, and top `1`. -/
theorem IsDerivedBooleanAlgebra.isDerivedBoundedDistribLattice {A : Type*} [Zero A] [One A]
    {p : A → A → A → A} (h : IsDerivedBooleanAlgebra p) :
    IsDerivedBoundedDistribLattice p := by
  rcases h with ⟨inst, hsup, hinf, _, hbot, htop⟩
  rw [isDerivedBoundedDistribLattice_iff]
  exact ⟨inst.toDistribLattice, @BooleanAlgebra.toBoundedOrder A inst, hsup, hinf, hbot, htop⟩

/-- Predicate asserting that `(A, ternAdd p, ternMul p, 0, 1)` carries a `BooleanRing` structure
with addition `ternAdd p`, multiplication `ternMul p`, zero `0`, and one `1`. -/
def IsDerivedBooleanRing {A : Type*} [Zero A] [One A] (p : A → A → A → A) : Prop :=
  ∃ inst : BooleanRing A,
    inst.add = ternAdd p ∧ inst.mul = ternMul p ∧ inst.zero = 0 ∧ inst.one = 1

/-- Definitional unfolding of `IsDerivedBooleanRing`. -/
theorem isDerivedBooleanRing_def {A : Type*} [Zero A] [One A] (p : A → A → A → A) :
    IsDerivedBooleanRing p =
      ∃ inst : BooleanRing A,
        inst.add = ternAdd p ∧ inst.mul = ternMul p ∧ inst.zero = 0 ∧ inst.one = 1 := rfl

/-- Logical equivalence unfolding `IsDerivedBooleanRing p`. -/
@[simp, grind =]
theorem isDerivedBooleanRing_iff {A : Type*} [Zero A] [One A] {p : A → A → A → A} :
    IsDerivedBooleanRing p ↔
      ∃ inst : BooleanRing A,
        inst.add = ternAdd p ∧ inst.mul = ternMul p ∧ inst.zero = 0 ∧ inst.one = 1 := Iff.rfl

/-- Every derived Boolean ring is in particular a derived unitary associative ring of
characteristic two. -/
theorem IsDerivedBooleanRing.isDerivedCharTwoRing {A : Type*} [Zero A] [One A]
    {p : A → A → A → A} (h : IsDerivedBooleanRing p) :
    IsDerivedCharTwoRing p := by
  rcases h with ⟨inst, hadd, hmul, hzero, hone⟩
  rw [isDerivedCharTwoRing_iff]
  refine ⟨inst.toRing, hadd, hmul, hzero, hone, fun a ↦ ?_⟩
  have hself : inst.add a a = inst.zero := @BooleanRing.add_self A inst a
  rwa [hadd, hzero] at hself

end DerivedPredicates

/-! ### Derived Church conditioned disjunction -/

section ConditionedDisjunction

/-- The derived Church conditioned disjunction
`ternJoin p (ternMul p (ternCompl p b) a) (ternMul p b c)` built from the derived operations of a
ternary operation `p`. -/
def conditionedDisjunction {A : Type*} [Zero A] [One A] (p : A → A → A → A) (a b c : A) : A :=
  ternJoin p (ternMul p (ternCompl p b) a) (ternMul p b c)

/-- Definitional unfolding of `conditionedDisjunction`. -/
theorem conditionedDisjunction_def {A : Type*} [Zero A] [One A]
    (p : A → A → A → A) (a b c : A) :
    conditionedDisjunction p a b c =
      ternJoin p (ternMul p (ternCompl p b) a) (ternMul p b c) :=
  rfl

section RefinedConditionedDisjunction

variable {A : Type*} [Zero A] [One A] {p : A → A → A → A} [IsRefinedTernary p]

/-- Evaluating `conditionedDisjunction p` at middle argument `0` selects the first argument. -/
@[simp, grind =]
theorem conditionedDisjunction_mid_zero (a c : A) :
    conditionedDisjunction p a 0 c = a := by
  rw [conditionedDisjunction_def, ternCompl_zero, one_ternMul, zero_ternMul, ternJoin_zero]

/-- Evaluating `conditionedDisjunction p` at middle argument `1` selects the third argument. -/
@[simp, grind =]
theorem conditionedDisjunction_mid_one (a c : A) :
    conditionedDisjunction p a 1 c = c := by
  rw [conditionedDisjunction_def, ternCompl_one, zero_ternMul, one_ternMul, zero_ternJoin]

/-- Evaluating `conditionedDisjunction p` at left argument `0` yields `ternMul p b c`. -/
@[simp, grind =]
theorem conditionedDisjunction_zero_left (b c : A) :
    conditionedDisjunction p 0 b c = ternMul p b c := by
  rw [conditionedDisjunction_def, ternMul_zero, zero_ternJoin]

/-- Evaluating `conditionedDisjunction p` at right argument `0` yields
`ternMul p (ternCompl p b) a`. -/
@[simp, grind =]
theorem conditionedDisjunction_zero_right (a b : A) :
    conditionedDisjunction p a b 0 = ternMul p (ternCompl p b) a := by
  rw [conditionedDisjunction_def, ternMul_zero, ternJoin_zero]

/-- Evaluating `conditionedDisjunction p` at outer arguments `0` and `1` recovers the middle
argument `b`. -/
@[grind =]
theorem conditionedDisjunction_zero_one (b : A) :
    conditionedDisjunction p 0 b 1 = b := by
  rw [conditionedDisjunction_zero_left, ternMul_one]

/-- Evaluating `conditionedDisjunction p` at outer arguments `1` and `0` recovers the derived
complement `ternCompl p b`. -/
@[grind =]
theorem conditionedDisjunction_one_zero (b : A) :
    conditionedDisjunction p 1 b 0 = ternCompl p b := by
  rw [conditionedDisjunction_zero_right, ternMul_one]

end RefinedConditionedDisjunction

end ConditionedDisjunction

/-! ### Bundled Boolean algebra and Boolean ring constructors on wrapper carriers -/

section BundledWrapperConstructors

variable {A : Type*} [Zero A] [One A] {p : A → A → A → A} [IsRefinedTernary p]

/-- Left distributivity of `ternMul p` over `ternAdd p` deduced from the left-diagonal identity
`∀ a b, p a a b = ternMul p a b`. -/
theorem ternMul_left_distrib_of_diag_eq_ternMul
    (h : ∀ a b : A, p a a b = ternMul p a b) (a b c : A) :
    ternMul p a (ternAdd p b c) = ternAdd p (ternMul p a b) (ternMul p a c) := by
  have h0 : ∀ x y : A, p 0 x y = p x x y :=
    fun x y ↦ (ternMul_def p x y).symm.trans (h x y).symm
  have hcomm := ternMul_comm_of_zero_eq_diag h0
  have hself : ∀ x : A, ternAdd p x x = 0 := fun x ↦ by
    rw [ternAdd_def, h x (ternCompl p x), ternMul_ternCompl_self_of_zero_eq_diag h0]
  have hright := ternMul_right_distrib_of_ternAdd_self_eq_zero hself
  rw [hcomm a, hright, hcomm b a, hcomm c a]

/-- `BooleanAlgebra` structure on `DerivedLattice p` induced by a refined ternary operation `p`
satisfying `∀ a b, p a a b = ternMul p a b`. -/
@[instance_reducible]
def derivedBooleanAlgebra (h : ∀ a b : A, p a a b = ternMul p a b) :
    BooleanAlgebra (DerivedLattice p) :=
  let h0 : ∀ a b : A, p 0 a b = p a a b :=
    fun a b ↦ (ternMul_def p a b).symm.trans (h a b).symm
  let hc := comm_and_compl_of_zero_eq_diag h0
  let hidem := forall_ternMul_self_of_ternCompl_ternMul_eq_zero
    (ternCompl_ternMul_self_of_zero_eq_diag h0)
  let hdisj : ((∀ a b : A, ternMul p a b = ternMul p b a) ∧ (∀ a : A, ternMul p a a = a)) ∨
      ((∀ a b : A, ternJoin p a b = ternJoin p b a) ∧ (∀ a : A, ternJoin p a a = a)) :=
    Or.inl ⟨hc.1, hidem⟩
  let instDL : DistribLattice (DerivedLattice p) := derivedDistribLattice hdisj
  { instDL with
    compl := Compl.compl
    top := ⊤
    bot := ⊥
    sdiff := fun x y ↦ x ⊓ yᶜ
    himp := fun x y ↦ y ⊔ xᶜ
    sdiff_eq := fun _ _ ↦ rfl
    himp_eq := fun _ _ ↦ rfl
    inf_compl_le_bot := fun x ↦
      (derivedDistribLattice_le_iff hdisj (x ⊓ xᶜ) ⊥).mpr
        ((ternJoin_zero _).trans (hc.2.2.1 x.val))
    top_le_sup_compl := fun x ↦
      (derivedDistribLattice_le_iff hdisj ⊤ (x ⊔ xᶜ)).mpr
        ((one_ternJoin _).trans (hc.2.2.2 x.val).symm)
    le_top := fun x ↦
      (derivedDistribLattice_le_iff hdisj x ⊤).mpr (ternJoin_one x.val)
    bot_le := fun x ↦
      (derivedDistribLattice_le_iff hdisj ⊥ x).mpr (zero_ternJoin x.val) }

@[simp, grind =]
theorem derivedBooleanAlgebra_sup (h : ∀ a b : A, p a a b = ternMul p a b)
    (x y : DerivedLattice p) : (derivedBooleanAlgebra h).sup x y = x ⊔ y := rfl

@[simp, grind =]
theorem derivedBooleanAlgebra_inf (h : ∀ a b : A, p a a b = ternMul p a b)
    (x y : DerivedLattice p) : (derivedBooleanAlgebra h).inf x y = x ⊓ y := rfl

@[simp, grind =]
theorem derivedBooleanAlgebra_compl (h : ∀ a b : A, p a a b = ternMul p a b)
    (x : DerivedLattice p) : (derivedBooleanAlgebra h).compl x = xᶜ := rfl

@[simp, grind =]
theorem derivedBooleanAlgebra_bot (h : ∀ a b : A, p a a b = ternMul p a b) :
    (derivedBooleanAlgebra h).bot = ⊥ := rfl

@[simp, grind =]
theorem derivedBooleanAlgebra_top (h : ∀ a b : A, p a a b = ternMul p a b) :
    (derivedBooleanAlgebra h).top = ⊤ := rfl

/-- `BooleanRing` structure on `DerivedAlg p` induced by a refined ternary operation `p`
satisfying `∀ a b, p a a b = ternMul p a b`. -/
@[instance_reducible]
def derivedBooleanRing (h : ∀ a b : A, p a a b = ternMul p a b) :
    BooleanRing (DerivedAlg p) :=
  { derivedCharTwoRing (ternMul_left_distrib_of_diag_eq_ternMul h) with
    isIdempotentElem := fun x ↦
      DerivedAlg.ext ((h x.val x.val).symm.trans (tern_idem_outer x.val x.val)) }

@[simp, grind =]
theorem derivedBooleanRing_add (h : ∀ a b : A, p a a b = ternMul p a b)
    (x y : DerivedAlg p) : (derivedBooleanRing h).add x y = x + y := rfl

@[simp, grind =]
theorem derivedBooleanRing_mul (h : ∀ a b : A, p a a b = ternMul p a b)
    (x y : DerivedAlg p) : (derivedBooleanRing h).mul x y = x * y := rfl

@[simp, grind =]
theorem derivedBooleanRing_zero (h : ∀ a b : A, p a a b = ternMul p a b) :
    (derivedBooleanRing h).zero = 0 := rfl

@[simp, grind =]
theorem derivedBooleanRing_one (h : ∀ a b : A, p a a b = ternMul p a b) :
    (derivedBooleanRing h).one = 1 := rfl

@[simp, grind =]
theorem derivedBooleanRing_neg (h : ∀ a b : A, p a a b = ternMul p a b)
    (x : DerivedAlg p) : (derivedBooleanRing h).neg x = x := rfl

@[simp, grind =]
theorem derivedBooleanRing_sub (h : ∀ a b : A, p a a b = ternMul p a b)
    (x y : DerivedAlg p) : (derivedBooleanRing h).sub x y = x + y := rfl

end BundledWrapperConstructors

/-! ### Two-equation uniqueness system for Church's conditioned disjunction -/

section UniquenessSystem

section UniquenessFromBooleanAlgebra

variable {A : Type*} [Zero A] [One A] {p : A → A → A → A}

/-- In any system `(A, p, 0, 1)` whose derived operations form a Boolean algebra, an element `q : A`
equals `conditionedDisjunction p a b c` if and only if `q` has the same meet and join with `c` as
`conditionedDisjunction p a b c`. -/
theorem eq_conditionedDisjunction_iff_system (hBA : IsDerivedBooleanAlgebra p)
    {a b c q : A} :
    q = conditionedDisjunction p a b c ↔
      ternMul p q c = ternMul p (conditionedDisjunction p a b c) c ∧
        ternJoin p c q = ternJoin p c (conditionedDisjunction p a b c) := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rcases hBA with ⟨inst, hsup, hinf, _, _, _⟩
    let _ : BooleanAlgebra A := inst
    rintro ⟨hmul, hjoin⟩
    have hinf_eq : q ⊓ c = conditionedDisjunction p a b c ⊓ c := by
      change inst.inf q c = inst.inf (conditionedDisjunction p a b c) c
      rwa [hinf]
    have hsup_c : c ⊔ q = c ⊔ conditionedDisjunction p a b c := by
      change inst.sup c q = inst.sup c (conditionedDisjunction p a b c)
      rwa [hsup]
    have hsup_eq : q ⊔ c = conditionedDisjunction p a b c ⊔ c := by
      rw [sup_comm q c, sup_comm (conditionedDisjunction p a b c) c]
      exact hsup_c
    exact eq_of_inf_eq_sup_eq hinf_eq hsup_eq

/-- Whenever `IsDerivedBooleanAlgebra p` holds, `conditionedDisjunction p a b c` is the unique
solution `q : A` to the simultaneous meet-and-join system with `c`. -/
theorem existsUnique_conditionedDisjunction_system (hBA : IsDerivedBooleanAlgebra p)
    (a b c : A) :
    ∃! q : A,
      ternMul p q c = ternMul p (conditionedDisjunction p a b c) c ∧
        ternJoin p c q = ternJoin p c (conditionedDisjunction p a b c) :=
  ⟨conditionedDisjunction p a b c, ⟨rfl, rfl⟩,
    fun _ hq ↦ (eq_conditionedDisjunction_iff_system hBA).mpr hq⟩

end UniquenessFromBooleanAlgebra

section RefinedSystemSatisfaction

variable {A : Type*} [Zero A] [One A] {p : A → A → A → A} [IsRefinedTernary p]

/-- In a refined ternary Boolean system whose derived operations form a Boolean algebra, `p a b c`
has the same right-meet with `c` as `conditionedDisjunction p a b c`. -/
theorem ternMul_tern_eq_ternMul_conditionedDisjunction (hBA : IsDerivedBooleanAlgebra p)
    (a b c : A) :
    ternMul p (p a b c) c = ternMul p (conditionedDisjunction p a b c) c := by
  rcases hBA with ⟨inst, hsup, hinf, hcompl, _, _⟩
  let _ : BooleanAlgebra A := inst
  have hsup_app (x y : A) : ternJoin p x y = x ⊔ y := (congrFun (congrFun hsup x) y).symm
  have hinf_app (x y : A) : ternMul p x y = x ⊓ y := (congrFun (congrFun hinf x) y).symm
  have hcompl_app (x : A) : ternCompl p x = xᶜ := (congrFun hcompl x).symm
  have hcc : ternMul p c c = c := by rw [hinf_app, inf_idem]
  have habsorb : ternJoin p (ternMul p a c) c = c := by
    rw [hsup_app, hinf_app, sup_comm, inf_comm a c, sup_inf_self]
  have hlhs : ternMul p (p a b c) c = (a ⊓ c) ⊔ (b ⊓ c) := by
    calc
      ternMul p (p a b c) c = p (ternMul p a c) b c := by
        rw [ternMul_tern_left, hcc]
      _ = p (ternJoin p (ternMul p a c) 0) b (ternJoin p (ternMul p a c) c) := by
        rw [ternJoin_zero, habsorb]
      _ = ternJoin p (ternMul p a c) (ternMul p b c) := by
        rw [← ternJoin_tern_right (p := p), ← ternMul_def p]
      _ = (a ⊓ c) ⊔ (b ⊓ c) := by
        rw [hsup_app, hinf_app, hinf_app]
  have hrhs : ternMul p (conditionedDisjunction p a b c) c = (a ⊓ c) ⊔ (b ⊓ c) := by
    rw [conditionedDisjunction_def, hinf_app, hsup_app, hinf_app, hinf_app, hcompl_app]
    calc
      ((bᶜ ⊓ a) ⊔ (b ⊓ c)) ⊓ c = (bᶜ ⊓ (a ⊓ c)) ⊔ (b ⊓ c) := by
        rw [inf_sup_right, inf_assoc, inf_assoc b c c, inf_idem]
      _ = (bᶜ ⊓ (a ⊓ c)) ⊔ ((b ⊓ (a ⊓ c)) ⊔ (b ⊓ c)) := by
        rw [sup_eq_right.mpr (inf_le_inf_left b inf_le_right)]
      _ = ((bᶜ ⊔ b) ⊓ (a ⊓ c)) ⊔ (b ⊓ c) := by
        rw [← sup_assoc, ← inf_sup_right]
      _ = (a ⊓ c) ⊔ (b ⊓ c) := by
        rw [compl_sup_eq_top, top_inf_eq]
  exact hlhs.trans hrhs.symm

/-- In a refined ternary Boolean system whose derived operations form a Boolean algebra, `p a b c`
has the same left-join with `c` as `conditionedDisjunction p a b c`. -/
theorem ternJoin_tern_eq_ternJoin_conditionedDisjunction (hBA : IsDerivedBooleanAlgebra p)
    (a b c : A) :
    ternJoin p c (p a b c) = ternJoin p c (conditionedDisjunction p a b c) := by
  rcases hBA with ⟨inst, hsup, hinf, hcompl, _, _⟩
  let _ : BooleanAlgebra A := inst
  have hsup_app (x y : A) : ternJoin p x y = x ⊔ y := (congrFun (congrFun hsup x) y).symm
  have hinf_app (x y : A) : ternMul p x y = x ⊓ y := (congrFun (congrFun hinf x) y).symm
  have hcompl_app (x : A) : ternCompl p x = xᶜ := (congrFun hcompl x).symm
  have hcc : ternJoin p c c = c := by rw [hsup_app, sup_idem]
  have habsorb : ternMul p c (ternJoin p c a) = c := by
    rw [hinf_app, hsup_app, inf_sup_self]
  have hlhs : ternJoin p c (p a b c) = c ⊔ (bᶜ ⊓ a) := by
    calc
      ternJoin p c (p a b c) = p (ternJoin p c a) b c := by
        rw [ternJoin_tern_right, hcc]
      _ = p (ternMul p 1 (ternJoin p c a)) b (ternMul p c (ternJoin p c a)) := by
        rw [one_ternMul, habsorb]
      _ = ternMul p (p 1 b c) (ternJoin p c a) :=
        (ternMul_tern_left 1 b c (ternJoin p c a)).symm
      _ = ternMul p (ternJoin p c (ternCompl p b)) (ternJoin p c a) := by
        rw [tern_flip_ternCompl (p := p) 1 b c, ← ternJoin_def p]
      _ = (c ⊔ bᶜ) ⊓ (c ⊔ a) := by
        rw [hinf_app, hsup_app, hsup_app, hcompl_app]
      _ = c ⊔ (bᶜ ⊓ a) := (sup_inf_left c bᶜ a).symm
  have hrhs : ternJoin p c (conditionedDisjunction p a b c) = c ⊔ (bᶜ ⊓ a) := by
    have hc : c ⊔ (b ⊓ c) = c := sup_eq_left.mpr inf_le_right
    rw [conditionedDisjunction_def, hsup_app, hsup_app, hinf_app, hinf_app, hcompl_app,
      sup_comm (bᶜ ⊓ a) (b ⊓ c), ← sup_assoc, hc]
  exact hlhs.trans hrhs.symm

/-- In a refined ternary Boolean system whose derived operations form a Boolean algebra, `p a b c`
satisfies the two-equation meet-and-join system for `conditionedDisjunction p a b c`. -/
theorem tern_satisfies_conditionedDisjunction_system (hBA : IsDerivedBooleanAlgebra p)
    (a b c : A) :
    ternMul p (p a b c) c = ternMul p (conditionedDisjunction p a b c) c ∧
      ternJoin p c (p a b c) = ternJoin p c (conditionedDisjunction p a b c) :=
  ⟨ternMul_tern_eq_ternMul_conditionedDisjunction hBA a b c,
    ternJoin_tern_eq_ternJoin_conditionedDisjunction hBA a b c⟩

end RefinedSystemSatisfaction

end UniquenessSystem

/-! ### Subvariety characterization of Boolean algebras and Boolean rings -/

section BooleanSubvarietyCharacterization

variable {A : Type*} [Zero A] [One A] {p : A → A → A → A} [IsRefinedTernary p]

/-- By De Morgan duality, the left-diagonal identity `∀ a b, p a a b = ternMul p a b` is equivalent
to the right-diagonal identity `∀ a b, p a b b = ternJoin p a b`. -/
theorem diag_left_eq_ternMul_iff_diag_right_eq_ternJoin :
    (∀ a b : A, p a a b = ternMul p a b) ↔ (∀ a b : A, p a b b = ternJoin p a b) := by
  constructor
  · intro h4 a b
    apply (ternCompl_involutive (p := p)).injective
    rw [ternCompl_tern, tern_flip_ternCompl (p := p) (ternCompl p a) b (ternCompl p b),
      h4 (ternCompl p b) (ternCompl p a), ← ternCompl_ternJoin]
  · intro h5 a b
    apply (ternCompl_involutive (p := p)).injective
    rw [ternCompl_tern, tern_flip_ternCompl (p := p) (ternCompl p a) a (ternCompl p b),
      h5 (ternCompl p b) (ternCompl p a), ← ternCompl_ternMul]

/-- Characterization of the Boolean subvariety inside refined ternary Boolean systems: the following
five conditions are equivalent:
1. `(A, ternJoin p, ternMul p, ternCompl p, 0, 1)` is a Boolean algebra;
2. `(A, ternAdd p, ternMul p, 0, 1)` is a Boolean ring;
3. `∀ a b c, p a b c = ternJoin p (ternMul p (ternCompl p b) a) (ternMul p b c)`;
4. `∀ a b, p a a b = ternMul p a b`;
5. `∀ a b, p a b b = ternJoin p a b`. -/
theorem booleanAlgebra_subvariety_tfae :
    List.TFAE
      [IsDerivedBooleanAlgebra p,
       IsDerivedBooleanRing p,
       ∀ a b c : A, p a b c = ternJoin p (ternMul p (ternCompl p b) a) (ternMul p b c),
       ∀ a b : A, p a a b = ternMul p a b,
       ∀ a b : A, p a b b = ternJoin p a b] := by
  tfae_have 4 ↔ 5 := diag_left_eq_ternMul_iff_diag_right_eq_ternJoin
  tfae_have 4 → 1
  | h4 => by
    have h0 : ∀ a b : A, p 0 a b = p a a b :=
      fun a b ↦ (ternMul_def p a b).symm.trans (h4 a b).symm
    obtain ⟨hmul_comm, _, hmul_compl, hjoin_compl⟩ := comm_and_compl_of_zero_eq_diag h0
    have hidem := forall_ternMul_self_of_ternCompl_ternMul_eq_zero
      (ternCompl_ternMul_self_of_zero_eq_diag h0)
    have hbdl := isDerivedBoundedDistribLattice_of_ternMul_or_ternJoin (p := p)
      (Or.inl ⟨hmul_comm, hidem⟩)
    rw [isDerivedBoundedDistribLattice_iff] at hbdl
    rcases hbdl with ⟨instDL, instBO, hsup, hinf, hbot, htop⟩
    let _ : DistribLattice A := instDL
    let _ : BoundedOrder A := instBO
    let instBA : BooleanAlgebra A :=
      { instDL with
        compl := ternCompl p
        top := 1
        bot := 0
        sdiff := fun x y ↦ x ⊓ ternCompl p y
        himp := fun x y ↦ y ⊔ ternCompl p x
        sdiff_eq := fun _ _ ↦ rfl
        himp_eq := fun _ _ ↦ rfl
        inf_compl_le_bot := fun x ↦
          le_of_eq ((congrFun (congrFun hinf x) (ternCompl p x)).trans (hmul_compl x))
        top_le_sup_compl := fun x ↦
          le_of_eq ((congrFun (congrFun hsup x) (ternCompl p x)).trans (hjoin_compl x)).symm
        le_top := fun x ↦ htop ▸ instBO.le_top x
        bot_le := fun x ↦ hbot ▸ instBO.bot_le x }
    exact ⟨instBA, hsup, hinf, rfl, rfl, rfl⟩
  tfae_have 1 → 3
  | hBA, a, b, c => by
    rw [← conditionedDisjunction_def]
    exact (eq_conditionedDisjunction_iff_system hBA).mpr
      (tern_satisfies_conditionedDisjunction_system hBA a b c)
  tfae_have 3 → 4
  | h3, a, b => by
    have hjoin_one : ternJoin p (ternCompl p a) a = 1 := by
      have h1 := h3 1 a 1
      rwa [tern_idem_outer (p := p), ternMul_one, ternMul_one, eq_comm] at h1
    have hmul_zero : ternMul p (ternCompl p a) a = 0 := by
      have hc := congrArg (ternCompl p) hjoin_one
      rwa [ternCompl_ternJoin, ternCompl_ternCompl, ternCompl_one] at hc
    rw [h3 a a b, hmul_zero, zero_ternJoin]
  tfae_have 4 → 2
  | h4 => by
    have hleft := ternMul_left_distrib_of_diag_eq_ternMul h4
    have hring := isDerivedCharTwoRing_iff_left_distrib.mpr hleft
    rw [isDerivedCharTwoRing_iff] at hring
    rcases hring with ⟨instR, hadd, hmul, hzero, hone, _⟩
    let instBR : BooleanRing A :=
      { instR with
        isIdempotentElem := fun a ↦ by
          change instR.mul a a = a
          rw [hmul, ← h4 a a, tern_idem_outer (p := p)] }
    exact ⟨instBR, hadd, hmul, hzero, hone⟩
  tfae_have 2 → 4
  | hBR, a, b => by
    have hform := isDerivedCharTwoRing_iff_tern_eq.mp hBR.isDerivedCharTwoRing
    rcases hBR with ⟨inst, hadd, hmul, hzero, hone⟩
    have hcompl_mul : ternMul p (ternCompl p a) a = 0 := by
      have h0 : inst.mul (inst.add inst.one a) a = inst.zero :=
        (inst.toCommRing.mul_comm _ _).trans (@BooleanRing.mul_one_add_self A inst a)
      rwa [hadd, hmul, hone, hzero, one_ternAdd (p := p)] at h0
    rw [hform a a b, hcompl_mul, zero_ternAdd]
  tfae_finish

/-- In a refined ternary Boolean system, `(A, ternJoin p, ternMul p, ternCompl p, 0, 1)` is a
Boolean algebra if and only if `(A, ternAdd p, ternMul p, 0, 1)` is a Boolean ring. -/
theorem isDerivedBooleanAlgebra_iff_isDerivedBooleanRing :
    IsDerivedBooleanAlgebra p ↔ IsDerivedBooleanRing p :=
  booleanAlgebra_subvariety_tfae.out 1 2

/-- In a refined ternary Boolean system, `(A, ternJoin p, ternMul p, ternCompl p, 0, 1)` is a
Boolean algebra if and only if
`∀ a b c, p a b c = ternJoin p (ternMul p (ternCompl p b) a) (ternMul p b c)`. -/
theorem isDerivedBooleanAlgebra_iff_tern_eq :
    IsDerivedBooleanAlgebra p ↔
      ∀ a b c : A, p a b c = ternJoin p (ternMul p (ternCompl p b) a) (ternMul p b c) :=
  booleanAlgebra_subvariety_tfae.out 1 3

/-- In a refined ternary Boolean system, `(A, ternJoin p, ternMul p, ternCompl p, 0, 1)` is a
Boolean algebra if and only if `p` coincides everywhere with `conditionedDisjunction p`. -/
theorem isDerivedBooleanAlgebra_iff_conditionedDisjunction :
    IsDerivedBooleanAlgebra p ↔ ∀ a b c : A, p a b c = conditionedDisjunction p a b c :=
  isDerivedBooleanAlgebra_iff_tern_eq

/-- In a refined ternary Boolean system, `(A, ternJoin p, ternMul p, ternCompl p, 0, 1)` is a
Boolean algebra if and only if `∀ a b, p a a b = ternMul p a b`. -/
theorem isDerivedBooleanAlgebra_iff_diag_left :
    IsDerivedBooleanAlgebra p ↔ ∀ a b : A, p a a b = ternMul p a b :=
  booleanAlgebra_subvariety_tfae.out 1 4

/-- In a refined ternary Boolean system, `(A, ternJoin p, ternMul p, ternCompl p, 0, 1)` is a
Boolean algebra if and only if `∀ a b, p a b b = ternJoin p a b`. -/
theorem isDerivedBooleanAlgebra_iff_diag_right :
    IsDerivedBooleanAlgebra p ↔ ∀ a b : A, p a b b = ternJoin p a b :=
  booleanAlgebra_subvariety_tfae.out 1 5

/-- Every derived Boolean algebra in a refined ternary Boolean system is also a derived unitary
associative ring of characteristic two. -/
theorem IsDerivedBooleanAlgebra.isDerivedCharTwoRing (h : IsDerivedBooleanAlgebra p) :
    IsDerivedCharTwoRing p :=
  (isDerivedBooleanAlgebra_iff_isDerivedBooleanRing.mp h).isDerivedCharTwoRing

/-- Every derived Boolean algebra in a refined ternary Boolean system is also a derived unitary
right near-ring of characteristic two. -/
theorem IsDerivedBooleanAlgebra.isDerivedCharTwoNearring (h : IsDerivedBooleanAlgebra p) :
    IsDerivedCharTwoNearring p :=
  h.isDerivedCharTwoRing.isDerivedCharTwoNearring

end BooleanSubvarietyCharacterization

/-! ### Conditioned disjunction on Boolean algebras and Boolean rings -/

section ConcreteConditionedDisjunction

/-- Church's conditioned disjunction `(bᶜ ⊓ a) ⊔ (b ⊓ c)` on a carrier equipped with join, meet,
and complement. -/
def boolAlgConditionedTernary {B : Type*} [Max B] [Min B] [Compl B] (a b c : B) : B :=
  (bᶜ ⊓ a) ⊔ (b ⊓ c)

/-- Explicit formula for `boolAlgConditionedTernary`. -/
theorem boolAlgConditionedTernary_def {B : Type*} [Max B] [Min B] [Compl B] (a b c : B) :
    boolAlgConditionedTernary a b c = (bᶜ ⊓ a) ⊔ (b ⊓ c) :=
  rfl

/-- Evaluating `boolAlgConditionedTernary` at middle `⊥` yields the first argument. -/
@[simp, grind =]
theorem boolAlgConditionedTernary_bot_mid {B : Type*} [BooleanAlgebra B] (a c : B) :
    boolAlgConditionedTernary a ⊥ c = a := by
  rw [boolAlgConditionedTernary_def, compl_bot, top_inf_eq, bot_inf_eq, sup_bot_eq]

/-- Evaluating `boolAlgConditionedTernary` at middle `⊤` yields the third argument. -/
@[simp, grind =]
theorem boolAlgConditionedTernary_top_mid {B : Type*} [BooleanAlgebra B] (a c : B) :
    boolAlgConditionedTernary a ⊤ c = c := by
  rw [boolAlgConditionedTernary_def, compl_top, bot_inf_eq, top_inf_eq, bot_sup_eq]

/-- Outer idempotency `boolAlgConditionedTernary a b a = a` on a Boolean algebra. -/
@[simp, grind =]
theorem boolAlgConditionedTernary_idem_outer {B : Type*} [BooleanAlgebra B] (a b : B) :
    boolAlgConditionedTernary a b a = a := by
  rw [boolAlgConditionedTernary_def, ← inf_sup_right, compl_sup_eq_top, top_inf_eq]

/-- Left-diagonal evaluation `boolAlgConditionedTernary a a b = a ⊓ b` on a Boolean algebra. -/
@[simp, grind =]
theorem boolAlgConditionedTernary_diag_left {B : Type*} [BooleanAlgebra B] (a b : B) :
    boolAlgConditionedTernary a a b = a ⊓ b := by
  rw [boolAlgConditionedTernary_def, compl_inf_self, bot_sup_eq]

/-- Right-diagonal evaluation `boolAlgConditionedTernary a b b = a ⊔ b` on a Boolean algebra. -/
@[simp, grind =]
theorem boolAlgConditionedTernary_diag_right {B : Type*} [BooleanAlgebra B] (a b : B) :
    boolAlgConditionedTernary a b b = a ⊔ b := by
  rw [boolAlgConditionedTernary_def, inf_idem, sup_inf_right, compl_sup_eq_top, top_inf_eq,
    sup_comm]

/-- Church's conditioned disjunction transported to a `BooleanRing R` via `toBoolAlg` and
`ofBoolAlg`. -/
def boolRingConditionedTernary {R : Type*} [BooleanRing R] (a b c : R) : R :=
  ofBoolAlg (boolAlgConditionedTernary (toBoolAlg a) (toBoolAlg b) (toBoolAlg c))

/-- Explicit polynomial formula for `boolRingConditionedTernary`:
`(1 + b) * a + b * c + ((1 + b) * a) * (b * c)`. -/
theorem boolRingConditionedTernary_def {R : Type*} [BooleanRing R] (a b c : R) :
    boolRingConditionedTernary a b c = (1 + b) * a + b * c + ((1 + b) * a) * (b * c) :=
  rfl

/-- Unfolding `boolRingConditionedTernary` in terms of `ofBoolAlg`, `boolAlgConditionedTernary`,
and `toBoolAlg`. -/
theorem boolRingConditionedTernary_eq_ofBoolAlg {R : Type*} [BooleanRing R] (a b c : R) :
    boolRingConditionedTernary a b c =
      ofBoolAlg (boolAlgConditionedTernary (toBoolAlg a) (toBoolAlg b) (toBoolAlg c)) :=
  rfl

/-- On any `BooleanRing R`, `boolRingConditionedTernary` coincides with the characteristic-two ring
ternary operation `charTwoRingTernary a b c = (1 + b) * a + b * c`. -/
theorem boolRingConditionedTernary_eq_charTwoRingTernary {R : Type*} [BooleanRing R] :
    boolRingConditionedTernary (R := R) = charTwoRingTernary (R := R) := by
  ext a b c
  rw [boolRingConditionedTernary_def, charTwoRingTernary_def]
  have horth : ((1 + b) * a) * (b * c) = 0 := by
    calc
      ((1 + b) * a) * (b * c) = (b * (1 + b)) * (a * c) := by ring
      _ = 0 := by rw [BooleanRing.mul_one_add_self, zero_mul]
  rw [horth, add_zero]

/-- On any `BooleanRing R`, `boolRingConditionedTernary` coincides with `affineTernary`. -/
theorem boolRingConditionedTernary_eq_affineTernary {R : Type*} [BooleanRing R] :
    boolRingConditionedTernary (R := R) = affineTernary (A := R) :=
  boolRingConditionedTernary_eq_charTwoRingTernary.trans
    (charTwoRingTernary_eq_affineTernary_of_add_self_eq_zero BooleanRing.add_self)

/-- On any `BooleanRing R`, `boolRingConditionedTernary` coincides with the characteristic-two
near-ring ternary operation `charTwoNearringTernary a b c = a + b * (a + c)`. -/
theorem boolRingConditionedTernary_eq_charTwoNearringTernary {R : Type*} [BooleanRing R] :
    boolRingConditionedTernary (R := R) = charTwoNearringTernary (A := R) :=
  boolRingConditionedTernary_eq_affineTernary.trans
    (charTwoNearringTernary_eq_affineTernary_of_add_self_eq_zero BooleanRing.add_self).symm

/-- On any `BooleanRing R`, `boolRingConditionedTernary` satisfies the refined ternary Boolean
axioms. -/
instance instIsRefinedTernaryBoolRingConditionedTernary {R : Type*} [BooleanRing R] :
    IsRefinedTernary (boolRingConditionedTernary (R := R)) := by
  rw [boolRingConditionedTernary_eq_charTwoRingTernary]
  exact isRefinedTernary_charTwoRingTernary BooleanRing.add_self

/-- The derived binary multiplication of `boolRingConditionedTernary` recovers `a * b`. -/
@[simp, grind =]
theorem ternMul_boolRingConditionedTernary {R : Type*} [BooleanRing R] (a b : R) :
    ternMul (boolRingConditionedTernary (R := R)) a b = a * b := by
  rw [boolRingConditionedTernary_eq_charTwoRingTernary, ternMul_charTwoRingTernary]

/-- The derived unary complement of `boolRingConditionedTernary` evaluates to `1 + a`. -/
@[simp, grind =]
theorem ternCompl_boolRingConditionedTernary {R : Type*} [BooleanRing R] (a : R) :
    ternCompl (boolRingConditionedTernary (R := R)) a = 1 + a := by
  rw [boolRingConditionedTernary_eq_charTwoRingTernary]
  exact ternCompl_charTwoRingTernary_of_add_self_eq_zero BooleanRing.add_self a

/-- The derived binary addition of `boolRingConditionedTernary` recovers `a + b`. -/
@[simp, grind =]
theorem ternAdd_boolRingConditionedTernary {R : Type*} [BooleanRing R] (a b : R) :
    ternAdd (boolRingConditionedTernary (R := R)) a b = a + b := by
  rw [boolRingConditionedTernary_eq_charTwoRingTernary]
  exact ternAdd_charTwoRingTernary_of_add_self_eq_zero BooleanRing.add_self a b

/-- The derived binary join of `boolRingConditionedTernary` evaluates to `a + b + a * b`. -/
@[simp, grind =]
theorem ternJoin_boolRingConditionedTernary {R : Type*} [BooleanRing R] (a b : R) :
    ternJoin (boolRingConditionedTernary (R := R)) a b = a + b + a * b := by
  rw [ternJoin_def, boolRingConditionedTernary_eq_charTwoRingTernary, charTwoRingTernary_def]
  ring

/-- On any `BooleanRing R`, `boolRingConditionedTernary` induces a derived Boolean ring structure
recovering the ambient Boolean ring `R`. -/
theorem isDerivedBooleanRing_boolRingConditionedTernary {R : Type*} [BooleanRing R] :
    IsDerivedBooleanRing (boolRingConditionedTernary (R := R)) := by
  refine ⟨inferInstance, ?_, ?_, rfl, rfl⟩
  · ext a b
    exact (ternAdd_boolRingConditionedTernary a b).symm
  · ext a b
    exact (ternMul_boolRingConditionedTernary a b).symm

/-- On any `BooleanRing R`, `boolRingConditionedTernary` induces a derived Boolean algebra
structure on `R`. -/
theorem isDerivedBooleanAlgebra_boolRingConditionedTernary {R : Type*} [BooleanRing R] :
    IsDerivedBooleanAlgebra (boolRingConditionedTernary (R := R)) :=
  isDerivedBooleanAlgebra_iff_isDerivedBooleanRing.mpr
    isDerivedBooleanRing_boolRingConditionedTernary

/-- On any nontrivial `BooleanRing R`, `boolRingConditionedTernary` is not commutative in its first
two arguments (witnessed at `(1, 0, 0)` versus `(0, 1, 0)`). -/
theorem exists_not_comm_boolRingConditionedTernary {R : Type*} [BooleanRing R] [Nontrivial R] :
    ∃ a b c : R, boolRingConditionedTernary a b c ≠ boolRingConditionedTernary b a c := by
  refine ⟨1, 0, 0, ?_⟩
  rw [tern_mid_zero (p := boolRingConditionedTernary),
    tern_mid_one (p := boolRingConditionedTernary)]
  exact one_ne_zero

/-- Transporting `boolAlgConditionedTernary` across `toBoolRing` on a `BooleanAlgebra B` yields
`boolRingConditionedTernary` on `AsBoolRing B`. -/
theorem toBoolRing_boolAlgConditionedTernary {B : Type*} [BooleanAlgebra B] (a b c : B) :
    toBoolRing (boolAlgConditionedTernary a b c) =
      boolRingConditionedTernary (toBoolRing a) (toBoolRing b) (toBoolRing c) := by
  rw [boolAlgConditionedTernary_def, toBoolRing_sup, toBoolRing_inf, toBoolRing_inf,
    toBoolRing_compl, ← boolRingConditionedTernary_def]

/-- When `0 = ⊥` on a `BooleanAlgebra B`, the derived multiplication of
`boolAlgConditionedTernary` recovers meet `a ⊓ b`. -/
theorem ternMul_boolAlgConditionedTernary {B : Type*} [BooleanAlgebra B] [Zero B]
    (h0 : (0 : B) = ⊥) (a b : B) :
    ternMul (boolAlgConditionedTernary (B := B)) a b = a ⊓ b := by
  rw [ternMul_def, h0, boolAlgConditionedTernary_def, inf_bot_eq, bot_sup_eq]

/-- When `1 = ⊤` on a `BooleanAlgebra B`, the derived join of `boolAlgConditionedTernary` recovers
join `a ⊔ b`. -/
theorem ternJoin_boolAlgConditionedTernary {B : Type*} [BooleanAlgebra B] [One B]
    (h1 : (1 : B) = ⊤) (a b : B) :
    ternJoin (boolAlgConditionedTernary (B := B)) a b = a ⊔ b := by
  rw [ternJoin_def, h1, boolAlgConditionedTernary_def, inf_top_eq, sup_inf_right,
    compl_sup_eq_top, top_inf_eq, sup_comm]

/-- When `0 = ⊥` and `1 = ⊤` on a `BooleanAlgebra B`, the derived complement of
`boolAlgConditionedTernary` recovers complement `aᶜ`. -/
theorem ternCompl_boolAlgConditionedTernary {B : Type*} [BooleanAlgebra B] [Zero B] [One B]
    (h0 : (0 : B) = ⊥) (h1 : (1 : B) = ⊤) (a : B) :
    ternCompl (boolAlgConditionedTernary (B := B)) a = aᶜ := by
  rw [ternCompl_def, h0, h1, boolAlgConditionedTernary_def, inf_top_eq, inf_bot_eq, sup_bot_eq]

/-- When `0 = ⊥` and `1 = ⊤` on a `BooleanAlgebra B`, the derived addition `ternAdd` of
`boolAlgConditionedTernary` evaluates to the Boolean symmetric difference `a ∆ b`. -/
theorem ternAdd_boolAlgConditionedTernary {B : Type*} [BooleanAlgebra B] [Zero B] [One B]
    (h0 : (0 : B) = ⊥) (h1 : (1 : B) = ⊤) (a b : B) :
    ternAdd (boolAlgConditionedTernary (B := B)) a b = a ∆ b := by
  rw [ternAdd_def, ternCompl_boolAlgConditionedTernary h0 h1, boolAlgConditionedTernary_def,
    inf_comm bᶜ a, ← sdiff_eq, ← sdiff_eq, ← symmDiff_def]

/-- On any `BooleanAlgebra B` equipped with constants `0 = ⊥` and `1 = ⊤`,
`boolAlgConditionedTernary` satisfies the refined ternary Boolean axioms. -/
theorem isRefinedTernary_boolAlgConditionedTernary {B : Type*} [BooleanAlgebra B] [Zero B] [One B]
    (h0 : (0 : B) = ⊥) (h1 : (1 : B) = ⊤) :
    IsRefinedTernary (boolAlgConditionedTernary (B := B)) := by
  refine
    { zero_one := fun a ↦ ?_
      idem_outer := boolAlgConditionedTernary_idem_outer
      distrib_mid := fun a b₁ b₂ b₃ c ↦ ?_
      mid_zero := fun a b ↦ h0 ▸ boolAlgConditionedTernary_bot_mid a b
      mid_one := fun a b ↦ h1 ▸ boolAlgConditionedTernary_top_mid b a }
  · rw [h0, h1, boolAlgConditionedTernary_def, inf_bot_eq, inf_top_eq, bot_sup_eq]
  · apply toBoolRing_inj.mp
    simp only [toBoolRing_boolAlgConditionedTernary]
    exact tern_distrib_mid (p := boolRingConditionedTernary (R := AsBoolRing B))
      (toBoolRing a) (toBoolRing b₁) (toBoolRing b₂) (toBoolRing b₃) (toBoolRing c)

/-- On any `BooleanAlgebra B` equipped with constants `0 = ⊥` and `1 = ⊤`,
`boolAlgConditionedTernary` induces a derived Boolean algebra structure recovering `B`. -/
theorem isDerivedBooleanAlgebra_boolAlgConditionedTernary {B : Type*} [BooleanAlgebra B] [Zero B]
    [One B] (h0 : (0 : B) = ⊥) (h1 : (1 : B) = ⊤) :
    IsDerivedBooleanAlgebra (boolAlgConditionedTernary (B := B)) := by
  refine ⟨inferInstance, ?_, ?_, ?_, h0.symm, h1.symm⟩
  · ext a b
    exact (ternJoin_boolAlgConditionedTernary h1 a b).symm
  · ext a b
    exact (ternMul_boolAlgConditionedTernary h0 a b).symm
  · ext a
    exact (ternCompl_boolAlgConditionedTernary h0 h1 a).symm

/-- On any `BooleanAlgebra B` equipped with constants `0 = ⊥` and `1 = ⊤`,
`boolAlgConditionedTernary` induces a derived Boolean ring structure on `B`. -/
theorem isDerivedBooleanRing_boolAlgConditionedTernary {B : Type*} [BooleanAlgebra B] [Zero B]
    [One B] (h0 : (0 : B) = ⊥) (h1 : (1 : B) = ⊤) :
    IsDerivedBooleanRing (boolAlgConditionedTernary (B := B)) := by
  let _ : IsRefinedTernary (boolAlgConditionedTernary (B := B)) :=
    isRefinedTernary_boolAlgConditionedTernary h0 h1
  exact isDerivedBooleanAlgebra_iff_isDerivedBooleanRing.mp
    (isDerivedBooleanAlgebra_boolAlgConditionedTernary h0 h1)

end ConcreteConditionedDisjunction

/-! ### Concrete order-`8` Boolean subvariety witness and subvariety separation -/

section ConcreteWitnessAndSeparation

/-- On `Bool`, `boolAlgConditionedTernary` coincides with `boolRingConditionedTernary`. -/
theorem boolAlgConditionedTernary_eq_boolRingConditionedTernary_bool :
    boolAlgConditionedTernary (B := Bool) = boolRingConditionedTernary (R := Bool) := by
  decide

/-- Joint non-vacuity and subvariety hierarchy witness on the `8`-element Boolean algebra
`Fin 3 → Bool`: its carrier has cardinality `8`, and `boolAlgConditionedTernary` simultaneously
satisfies `IsRefinedTernary`, `IsDerivedBooleanAlgebra`, `IsDerivedBooleanRing`,
`IsDerivedCharTwoRing`, and `IsDerivedCharTwoNearring`. -/
theorem finThreeBool_booleanAlgebra_subvariety :
    Fintype.card (Fin 3 → Bool) = 8 ∧
      IsRefinedTernary (boolAlgConditionedTernary (B := Fin 3 → Bool)) ∧
      IsDerivedBooleanAlgebra (boolAlgConditionedTernary (B := Fin 3 → Bool)) ∧
      IsDerivedBooleanRing (boolAlgConditionedTernary (B := Fin 3 → Bool)) ∧
      IsDerivedCharTwoRing (boolAlgConditionedTernary (B := Fin 3 → Bool)) ∧
      IsDerivedCharTwoNearring (boolAlgConditionedTernary (B := Fin 3 → Bool)) := by
  have hcard : Fintype.card (Fin 3 → Bool) = 8 := by decide
  have href : IsRefinedTernary (boolAlgConditionedTernary (B := Fin 3 → Bool)) :=
    isRefinedTernary_boolAlgConditionedTernary rfl rfl
  have hba : IsDerivedBooleanAlgebra (boolAlgConditionedTernary (B := Fin 3 → Bool)) :=
    isDerivedBooleanAlgebra_boolAlgConditionedTernary rfl rfl
  have hbr : IsDerivedBooleanRing (boolAlgConditionedTernary (B := Fin 3 → Bool)) :=
    isDerivedBooleanRing_boolAlgConditionedTernary rfl rfl
  exact ⟨hcard, href, hba, hbr, hbr.isDerivedCharTwoRing,
    hbr.isDerivedCharTwoRing.isDerivedCharTwoNearring⟩

/-- Strict separation of the Boolean subvariety from the characteristic-two ring subvariety at
cardinality `8`: on `upperTriBinMatSubring`, `charTwoRingTernary` does not satisfy
`IsDerivedBooleanAlgebra`. -/
theorem not_isDerivedBooleanAlgebra_upperTriBinMat :
    ¬ IsDerivedBooleanAlgebra (charTwoRingTernary (R := upperTriBinMatSubring)) := by
  rw [isDerivedBooleanAlgebra_iff_diag_left]
  exact not_forall_diag_eq_ternMul_upperTriBinMat

/-- Strict separation of the Boolean ring subvariety from the characteristic-two ring subvariety at
cardinality `8`: on `upperTriBinMatSubring`, `charTwoRingTernary` does not satisfy
`IsDerivedBooleanRing`. -/
theorem not_isDerivedBooleanRing_upperTriBinMat :
    ¬ IsDerivedBooleanRing (charTwoRingTernary (R := upperTriBinMatSubring)) := by
  rw [← isDerivedBooleanAlgebra_iff_isDerivedBooleanRing]
  exact not_isDerivedBooleanAlgebra_upperTriBinMat

end ConcreteWitnessAndSeparation

/-! ### Comparison with the group Mal'tsev ternary operation -/

section MaltsevComparison

/-- The ternary Mal'tsev operation `a * b⁻¹ * c` on a group `G`. -/
def maltsevOp {G : Type*} [Group G] (a b c : G) : G :=
  a * b⁻¹ * c

/-- Definitional unfolding of `maltsevOp`. -/
theorem maltsevOp_def {G : Type*} [Group G] (a b c : G) :
    maltsevOp a b c = a * b⁻¹ * c :=
  rfl

/-- Right Mal'tsev identity `maltsevOp a b b = a` in any group. -/
@[simp, grind =]
theorem maltsevOp_self_right {G : Type*} [Group G] (a b : G) :
    maltsevOp a b b = a := by
  rw [maltsevOp_def, inv_mul_cancel_right]

/-- Left Mal'tsev identity `maltsevOp b b a = a` in any group. -/
@[simp, grind =]
theorem maltsevOp_self_left {G : Type*} [Group G] (a b : G) :
    maltsevOp b b a = a := by
  rw [maltsevOp_def, mul_inv_cancel, one_mul]

/-- In any group `G`, the outer-idempotent equation `maltsevOp a b a = a` holds if and only if
`b = a`. -/
theorem maltsevOp_idem_outer_iff {G : Type*} [Group G] (a b : G) :
    maltsevOp a b a = a ↔ b = a := by
  rw [maltsevOp_def]
  constructor
  · intro h
    have h1 : a * b⁻¹ = 1 := mul_right_cancel (h.trans (one_mul a).symm)
    exact (mul_inv_eq_one.mp h1).symm
  · rintro rfl
    rw [mul_inv_cancel, one_mul]

/-- On any nontrivial group `G`, `maltsevOp` does not satisfy universal outer idempotency
`∀ a b, maltsevOp a b a = a`. -/
theorem not_forall_maltsevOp_idem_outer {G : Type*} [Group G] [Nontrivial G] :
    ¬ ∀ a b : G, maltsevOp a b a = a := by
  intro h
  obtain ⟨a, b, hab⟩ := exists_pair_ne G
  exact hab ((maltsevOp_idem_outer_iff b a).mp (h b a))

/-- On any nontrivial carrier `A`, no refined ternary Boolean operation `p` can satisfy the right
Mal'tsev law `∀ a b, p a b b = a`. -/
theorem not_forall_tern_self_right {A : Type*} [Zero A] [One A] [Nontrivial A]
    {p : A → A → A → A} [IsRefinedTernary p] :
    ¬ ∀ a b : A, p a b b = a := by
  intro h
  obtain ⟨a, b, hab⟩ := exists_pair_ne A
  have ha : a = 1 := (h a 1).symm.trans (tern_mid_one a 1)
  have hb : b = 1 := (h b 1).symm.trans (tern_mid_one b 1)
  exact hab (ha.trans hb.symm)

/-- On any nontrivial carrier `A`, no refined ternary Boolean operation `p` can satisfy the left
Mal'tsev law `∀ a b, p b b a = a`. -/
theorem not_forall_tern_self_left {A : Type*} [Zero A] [One A] [Nontrivial A]
    {p : A → A → A → A} [IsRefinedTernary p] :
    ¬ ∀ a b : A, p b b a = a := by
  intro h
  obtain ⟨a, b, hab⟩ := exists_pair_ne A
  have ha : a = 0 := (h a 0).symm.trans (tern_mid_zero 0 a)
  have hb : b = 0 := (h b 0).symm.trans (tern_mid_zero 0 b)
  exact hab (ha.trans hb.symm)

end MaltsevComparison

end Papers.arxiv_2203_08012
