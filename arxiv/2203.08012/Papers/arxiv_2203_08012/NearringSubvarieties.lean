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

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2203_08012.ConcreteAlgebras
public import Papers.arxiv_2203_08012.Defs

import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.TFAE

/-!
# Affine Operations and Characteristic-Two Ring and Near-Ring Subvarieties

This module formalizes the affine ternary operation on unitary Abelian zero-symmetric right
near-rings and the subvariety characterizations of unitary rings of characteristic `2` and unitary
right near-rings of characteristic `2` inside refined ternary Boolean systems `(A, p, 0, 1)` from
J. P. Fatelo and N. Martins-Ferreira, *A refinement of ternary Boolean algebras*
(`arXiv:2203.08012v1`), together with concrete finite and infinite separation witnesses.

## Main declarations

* `Papers.arxiv_2203_08012.affineTernary`,
  `Papers.arxiv_2203_08012.affineTernary_def`,
  `Papers.arxiv_2203_08012.isRefinedTernary_affineTernary`,
  `Papers.arxiv_2203_08012.isRefinedTernary_affineTernary_of_nearring`,
  `Papers.arxiv_2203_08012.instIsRefinedTernaryAffineRing`: the affine ternary operation
  `a + b * (c - a)` and verification of the refined ternary axioms `(T1)`–`(T4)` on any unitary
  Abelian zero-symmetric right near-ring (and hence on any associative ring), alongside derived
  operation formulas (`Papers.arxiv_2203_08012.ternCompl_affineTernary`,
  `Papers.arxiv_2203_08012.ternMul_affineTernary`,
  `Papers.arxiv_2203_08012.ternJoin_affineTernary`,
  `Papers.arxiv_2203_08012.affineTernary_eq_of_add_self_eq_zero`,
  `Papers.arxiv_2203_08012.ternAdd_affineTernary_of_add_self_eq_zero`), non-characteristic-two
  witnesses on `ℤ` (`Papers.arxiv_2203_08012.ternAdd_affineTernary_int_one_one`,
  `Papers.arxiv_2203_08012.ternAdd_affineTernary_int_two_two`,
  `Papers.arxiv_2203_08012.ternAdd_affineTernary_int_ne_add`), and sharpness of `a * 0 = 0` on
  `BoolEndNearring`
  (`Papers.arxiv_2203_08012.not_isRefinedTernary_affineTernary_boolEndNearring`).
* `Papers.arxiv_2203_08012.IsDerivedCharTwoRing`,
  `Papers.arxiv_2203_08012.derivedCharTwoRing`,
  `Papers.arxiv_2203_08012.isDerivedCharTwoRing_iff_exists_ring_charP`,
  `Papers.arxiv_2203_08012.charTwoRing_subvariety_tfae`,
  `Papers.arxiv_2203_08012.tern_eq_charTwoRing_iff_one_add_formula`: equivalence of derived
  unitary characteristic-two rings, the ternary representation
  `p a b c = ternAdd p (ternMul p (ternCompl p b) a) (ternMul p b c)` (equivalently
  `ternAdd p (ternMul p (ternAdd p 1 b) a) (ternMul p b c)`), and left distributivity of `ternMul p`
  over `ternAdd p`.
* `Papers.arxiv_2203_08012.charTwoRingTernary`,
  `Papers.arxiv_2203_08012.isRefinedTernary_charTwoRingTernary`,
  `Papers.arxiv_2203_08012.isDerivedCharTwoRing_charTwoRingTernary`,
  `Papers.arxiv_2203_08012.instIsRefinedTernaryCharTwoRing`,
  `Papers.arxiv_2203_08012.isRefinedTernary_upperTriBinMat`,
  `Papers.arxiv_2203_08012.isDerivedCharTwoRing_upperTriBinMat`,
  `Papers.arxiv_2203_08012.not_forall_diag_eq_ternMul_upperTriBinMat`: converse
  characteristic-two ring constructor `(1 + b) * a + b * c` and concrete order-`8` non-Boolean
  instantiation on `upperTriBinMatSubring`.
* `Papers.arxiv_2203_08012.IsDerivedCharTwoNearring`,
  `Papers.arxiv_2203_08012.derivedCharTwoNearring`,
  `Papers.arxiv_2203_08012.charTwoNearring_subvariety_tfae`: equivalence of derived unitary
  characteristic-two right near-rings, the ternary representation
  `p a b c = ternAdd p a (ternMul p b (ternAdd p a c))`, the characteristic-two law
  `ternAdd p a a = 0`, and right distributivity of `ternMul p` over `ternAdd p`.
* `Papers.arxiv_2203_08012.charTwoNearringTernary`,
  `Papers.arxiv_2203_08012.isRefinedTernary_charTwoNearringTernary`,
  `Papers.arxiv_2203_08012.isDerivedCharTwoNearring_charTwoNearringTernary`,
  `Papers.arxiv_2203_08012.instIsRefinedTernaryFourElem`,
  `Papers.arxiv_2203_08012.isDerivedCharTwoNearring_fourElem`,
  `Papers.arxiv_2203_08012.not_isDerivedCharTwoRing_fourElem`,
  `Papers.arxiv_2203_08012.not_isRefinedTernary_fourElemAltTernary`,
  `Papers.arxiv_2203_08012.ternJoin_ternCompl_elV_fourElem`,
  `Papers.arxiv_2203_08012.ternJoin_elV_self_ne_elV_fourElem`: converse characteristic-two
  near-ring constructor `a + b * (a + c)` and concrete four-element instantiation on
  `FourElemNearring` separating near-rings from rings and witnessing that universal quantification
  is required in the join idempotence implication `(L8)`.

## Source correspondence

* `main.tex` (`arXiv:2203.08012v1`):
  * Introductory subvariety formulas (lines 84–86) and transition remarks (lines 154, 160):
    `Papers.arxiv_2203_08012.affineTernary`,
    `Papers.arxiv_2203_08012.affineTernary_eq_of_add_self_eq_zero`,
    `Papers.arxiv_2203_08012.ternAdd_affineTernary_int_one_one`,
    `Papers.arxiv_2203_08012.ternAdd_affineTernary_int_two_two`,
    `Papers.arxiv_2203_08012.ternAdd_affineTernary_int_ne_add`,
    `Papers.arxiv_2203_08012.tern_eq_charTwoRing_iff_one_add_formula`,
    `Papers.arxiv_2203_08012.charTwoRingTernary_eq_affineTernary_of_add_self_eq_zero`,
    `Papers.arxiv_2203_08012.charTwoNearringTernary_eq_affineTernary_of_add_self_eq_zero`.
  * Proposition 1 (, lines 155–158):
    `Papers.arxiv_2203_08012.isRefinedTernary_affineTernary`,
    `Papers.arxiv_2203_08012.isRefinedTernary_affineTernary_of_nearring`,
    `Papers.arxiv_2203_08012.instIsRefinedTernaryAffineRing`,
    `Papers.arxiv_2203_08012.not_isRefinedTernary_affineTernary_boolEndNearring`.
  * Theorem 2 (, conditions , , , lines
    161–181) and order-`8` upper-triangular binary matrix example (line 182):
    `Papers.arxiv_2203_08012.IsDerivedCharTwoRing`,
    `Papers.arxiv_2203_08012.derivedCharTwoRing`,
    `Papers.arxiv_2203_08012.isDerivedCharTwoRing_iff_exists_ring_charP`,
    `Papers.arxiv_2203_08012.charTwoRing_subvariety_tfae`,
    `Papers.arxiv_2203_08012.isDerivedCharTwoRing_iff_tern_eq`,
    `Papers.arxiv_2203_08012.isDerivedCharTwoRing_iff_left_distrib`,
    `Papers.arxiv_2203_08012.charTwoRingTernary`,
    `Papers.arxiv_2203_08012.isRefinedTernary_charTwoRingTernary`,
    `Papers.arxiv_2203_08012.isDerivedCharTwoRing_charTwoRingTernary`,
    `Papers.arxiv_2203_08012.isRefinedTernary_upperTriBinMat`,
    `Papers.arxiv_2203_08012.isDerivedCharTwoRing_upperTriBinMat`,
    `Papers.arxiv_2203_08012.not_forall_diag_eq_ternMul_upperTriBinMat`.
  * Theorem 3 (, conditions , , ,
    , lines 184–200) and four-element near-ring example (lines 201–229):
    `Papers.arxiv_2203_08012.IsDerivedCharTwoNearring`,
    `Papers.arxiv_2203_08012.derivedCharTwoNearring`,
    `Papers.arxiv_2203_08012.charTwoNearring_subvariety_tfae`,
    `Papers.arxiv_2203_08012.isDerivedCharTwoNearring_iff_tern_eq`,
    `Papers.arxiv_2203_08012.isDerivedCharTwoNearring_iff_ternAdd_self_eq_zero`,
    `Papers.arxiv_2203_08012.isDerivedCharTwoNearring_iff_right_distrib`,
    `Papers.arxiv_2203_08012.charTwoNearringTernary`,
    `Papers.arxiv_2203_08012.isRefinedTernary_charTwoNearringTernary`,
    `Papers.arxiv_2203_08012.isDerivedCharTwoNearring_charTwoNearringTernary`,
    `Papers.arxiv_2203_08012.instIsRefinedTernaryFourElem`,
    `Papers.arxiv_2203_08012.isDerivedCharTwoNearring_fourElem`,
    `Papers.arxiv_2203_08012.not_isDerivedCharTwoRing_fourElem`,
    `Papers.arxiv_2203_08012.not_isRefinedTernary_fourElemAltTernary`.
  * Universal-quantification benchmark for `(L8)` (, line 118):
    `Papers.arxiv_2203_08012.ternJoin_ternCompl_elV_fourElem`,
    `Papers.arxiv_2203_08012.ternJoin_elV_self_ne_elV_fourElem`,
    `Papers.arxiv_2203_08012.exists_ternJoin_ternCompl_eq_one_and_ternJoin_self_ne_fourElem`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2203_08012

/-! ### Affine ternary operations on unitary Abelian zero-symmetric right near-rings -/

section AffineTernary

/-- Private helper: in any additive group of exponent dividing `2`, negation is the identity. -/
private theorem neg_eq_self_of_add_self_eq_zero {A : Type*} [AddGroup A]
    (h : ∀ a : A, a + a = 0) (a : A) : -a = a :=
  neg_eq_iff_add_eq_zero.mpr (h a)

/-- Private helper: any additive group satisfying `∀ a, a + a = 0` has commutative addition. -/
private theorem add_comm_of_add_self_eq_zero {A : Type*} [AddGroup A]
    (h : ∀ a : A, a + a = 0) (a b : A) : a + b = b + a := by
  calc
    a + b = -(a + b) := (neg_eq_self_of_add_self_eq_zero h (a + b)).symm
    _ = -b + -a := neg_add_rev a b
    _ = b + a := by
        rw [neg_eq_self_of_add_self_eq_zero h, neg_eq_self_of_add_self_eq_zero h]

/-- The affine ternary operation `a + b * (c - a)` on a carrier equipped with an additive group
structure and multiplication. -/
def affineTernary {A : Type*} [AddGroup A] [Mul A] (a b c : A) : A :=
  a + b * (c - a)

/-- Explicit formula for `affineTernary`. -/
theorem affineTernary_def {A : Type*} [AddGroup A] [Mul A] (a b c : A) :
    affineTernary a b c = a + b * (c - a) :=
  rfl

/-- If `A` carries a commutative additive group structure, a multiplicative monoid structure, and
right distributivity `(x + y) * z = x * z + y * z` with right zero-absorption `∀ a, a * 0 = 0`, then
`affineTernary a b c = a + b * (c - a)` satisfies the refined ternary Boolean axioms. -/
theorem isRefinedTernary_affineTernary {A : Type*} [AddCommGroup A] [Monoid A]
    [RightDistribClass A] (hmul_zero : ∀ a : A, a * 0 = 0) :
    IsRefinedTernary (affineTernary (A := A)) := by
  let _ : Nearring A := { right_distrib := RightDistribClass.right_distrib }
  refine
    { zero_one := fun a ↦ ?_
      idem_outer := fun a b ↦ ?_
      distrib_mid := fun a b₁ b₂ b₃ c ↦ ?_
      mid_zero := fun a b ↦ ?_
      mid_one := fun a b ↦ ?_ }
  · rw [affineTernary_def, sub_zero, zero_add, mul_one]
  · rw [affineTernary_def, sub_self, hmul_zero, add_zero]
  · rw [affineTernary_def a (affineTernary b₁ b₂ b₃) c, affineTernary_def b₁ b₂ b₃, right_distrib,
      mul_assoc, ← add_assoc, Nearring.sub_mul,
      ← add_sub_add_left_eq_sub (b₃ * (c - a)) (b₁ * (c - a)) a,
      ← affineTernary_def a b₁ c, ← affineTernary_def a b₃ c, ← affineTernary_def]
  · rw [affineTernary_def, Nearring.zero_mul, add_zero]
  · rw [affineTernary_def, one_mul, add_comm, sub_add_cancel]

/-- Companion refined ternary verification directly over a right `Nearring A` equipped with `1 : A`
satisfying additive commutativity, two-sided multiplicative identity laws, and right
zero-absorption `∀ a, a * 0 = 0`. -/
theorem isRefinedTernary_affineTernary_of_nearring {A : Type*} [Nearring A] [One A]
    (hadd_comm : ∀ a b : A, a + b = b + a) (hone_mul : ∀ a : A, 1 * a = a)
    (hmul_one : ∀ a : A, a * 1 = a) (hmul_zero : ∀ a : A, a * 0 = 0) :
    IsRefinedTernary (affineTernary (A := A)) := by
  let instACG : AddCommGroup A :=
    { toAddGroup := inferInstance
      add_comm := hadd_comm }
  let instM : Monoid A :=
    { toSemigroup := inferInstance
      one := 1
      one_mul := hone_mul
      mul_one := hmul_one }
  exact @isRefinedTernary_affineTernary A instACG instM inferInstance hmul_zero

/-- On any associative ring `R`, the affine ternary operation
`affineTernary a b c = a + b * (c - a)` satisfies `IsRefinedTernary`. -/
instance instIsRefinedTernaryAffineRing {R : Type*} [Ring R] :
    IsRefinedTernary (affineTernary (A := R)) :=
  isRefinedTernary_affineTernary mul_zero

/-- The derived binary multiplication of `affineTernary` recovers the ambient multiplication
`a * b`. -/
@[simp, grind =]
theorem ternMul_affineTernary {A : Type*} [AddGroup A] [Mul A] (a b : A) :
    ternMul (affineTernary (A := A)) a b = a * b := by
  rw [ternMul_def, affineTernary_def, sub_zero, zero_add]

/-- On any associative ring `A`, the derived unary complement of `affineTernary` is `1 - a`. -/
@[simp, grind =]
theorem ternCompl_affineTernary {A : Type*} [Ring A] (a : A) :
    ternCompl (affineTernary (A := A)) a = 1 - a := by
  rw [ternCompl_def, affineTernary_def, zero_sub, mul_neg, mul_one, ← sub_eq_add_neg]

/-- The derived binary join of `affineTernary` evaluates to `a + b * (1 - a)`. -/
@[simp, grind =]
theorem ternJoin_affineTernary {A : Type*} [AddGroup A] [Mul A] [One A] (a b : A) :
    ternJoin (affineTernary (A := A)) a b = a + b * (1 - a) := by
  rw [ternJoin_def, affineTernary_def]

/-- When every element of an additive group `A` satisfies `a + a = 0`, `affineTernary a b c`
simplifies to `a + b * (a + c)`. -/
theorem affineTernary_eq_of_add_self_eq_zero {A : Type*} [AddGroup A] [Mul A]
    (h : ∀ a : A, a + a = 0) (a b c : A) :
    affineTernary a b c = a + b * (a + c) := by
  rw [affineTernary_def, sub_eq_add_neg, neg_eq_self_of_add_self_eq_zero h,
    add_comm_of_add_self_eq_zero h c a]

/-- When every element of `A` satisfies `a + a = 0`, the derived complement of `affineTernary`
equals `1 + a`. -/
theorem ternCompl_affineTernary_of_add_self_eq_zero {A : Type*} [AddGroup A] [MulOneClass A]
    (h : ∀ a : A, a + a = 0) (a : A) :
    ternCompl (affineTernary (A := A)) a = 1 + a := by
  rw [ternCompl_def, affineTernary_eq_of_add_self_eq_zero h, add_zero, mul_one]

/-- When every element of `A` satisfies `a + a = 0`, the derived addition `ternAdd` of
`affineTernary` recovers the ambient addition `a + b`. -/
theorem ternAdd_affineTernary_of_add_self_eq_zero {A : Type*} [AddGroup A] [MulOneClass A]
    (h : ∀ a : A, a + a = 0) (a b : A) :
    ternAdd (affineTernary (A := A)) a b = a + b := by
  have hcancel : a + (1 + a) = 1 := by
    rw [add_comm_of_add_self_eq_zero h 1 a, ← add_assoc, h a, zero_add]
  rw [ternAdd_def, ternCompl_affineTernary_of_add_self_eq_zero h,
    affineTernary_eq_of_add_self_eq_zero h, hcancel, mul_one]

/-- Explicit formula for the derived addition of `affineTernary` on the ring of integers `ℤ`:
`ternAdd affineTernary a b = a + b * (1 - a - a)`. -/
theorem ternAdd_affineTernary_int (a b : ℤ) :
    ternAdd (affineTernary (A := ℤ)) a b = a + b * (1 - a - a) := by
  rw [ternAdd_def, ternCompl_affineTernary, affineTernary_def]

/-- On `ℤ`, the derived addition of `affineTernary` satisfies `ternAdd affineTernary 1 1 = 0`. -/
theorem ternAdd_affineTernary_int_one_one :
    ternAdd (affineTernary (A := ℤ)) 1 1 = 0 := by
  rw [ternAdd_affineTernary_int]
  decide

/-- On `ℤ`, `ternAdd affineTernary 1 1 = 0` holds whereas the ambient integer sum `(1 : ℤ) + 1` is
nonzero. -/
theorem ternAdd_affineTernary_int_one_one_and_add_ne_zero :
    ternAdd (affineTernary (A := ℤ)) 1 1 = 0 ∧ ((1 : ℤ) + 1) ≠ 0 :=
  ⟨ternAdd_affineTernary_int_one_one, by decide⟩

/-- On `ℤ`, the derived addition of `affineTernary` at `(2, 2)` evaluates to `-4`, witnessing
failure of the characteristic-two law `ternAdd p a a = 0`. -/
theorem ternAdd_affineTernary_int_two_two :
    ternAdd (affineTernary (A := ℤ)) 2 2 = -4 := by
  rw [ternAdd_affineTernary_int]
  decide

/-- On `ℤ`, `ternAdd affineTernary 2 2` is nonzero. -/
theorem ternAdd_affineTernary_int_two_two_ne_zero :
    ternAdd (affineTernary (A := ℤ)) 2 2 ≠ 0 := by
  rw [ternAdd_affineTernary_int_two_two]
  decide

/-- On `ℤ`, the derived addition `ternAdd (affineTernary (A := ℤ))` is distinct from the ambient
ring addition `(· + ·)`. -/
theorem ternAdd_affineTernary_int_ne_add :
    ternAdd (affineTernary (A := ℤ)) ≠ (· + ·) := by
  intro h
  have h11 : ternAdd (affineTernary (A := ℤ)) 1 1 = (1 : ℤ) + 1 :=
    congrFun (congrFun h 1) 1
  rw [ternAdd_affineTernary_int_one_one] at h11
  exact absurd h11 (by decide)

/-- On the non-zero-symmetric Boolean transformation near-ring `BoolEndNearring`, evaluating
`affineTernary` at `(0, boolEndConstOne, 0)` yields a nonzero element. -/
theorem affineTernary_zero_boolEndConstOne_zero_ne_zero :
    affineTernary (0 : BoolEndNearring) boolEndConstOne 0 ≠ 0 := by
  rw [affineTernary_def, sub_self, zero_add]
  exact boolEndConstOne_mul_zero_ne_zero

/-- Sharpness of right zero-absorption `∀ a, a * 0 = 0`: on `BoolEndNearring` (which is a unitary
Abelian right near-ring of characteristic `2` failing `a * 0 = 0`), `affineTernary` violates outer
idempotency and hence fails `IsRefinedTernary`. -/
theorem not_isRefinedTernary_affineTernary_boolEndNearring :
    ¬ IsRefinedTernary (affineTernary (A := BoolEndNearring)) :=
  fun h ↦ affineTernary_zero_boolEndConstOne_zero_ne_zero (h.idem_outer 0 boolEndConstOne)

end AffineTernary

/-! ### Subvariety of unitary associative rings of characteristic two -/

section CharTwoRingSubvariety

/-- Predicate asserting that `(A, ternAdd p, ternMul p, 0, 1)` carries an associative ring structure
with addition `ternAdd p`, multiplication `ternMul p`, zero `0`, and one `1` satisfying the
characteristic-two identity `∀ a, ternAdd p a a = 0`. -/
def IsDerivedCharTwoRing {A : Type*} [Zero A] [One A] (p : A → A → A → A) : Prop :=
  ∃ inst : Ring A,
    inst.add = ternAdd p ∧
      inst.mul = ternMul p ∧
      inst.zero = 0 ∧
      inst.one = 1 ∧
      ∀ a : A, ternAdd p a a = 0

/-- Definitional unfolding of `IsDerivedCharTwoRing`. -/
theorem isDerivedCharTwoRing_def {A : Type*} [Zero A] [One A] (p : A → A → A → A) :
    IsDerivedCharTwoRing p =
      ∃ inst : Ring A,
        inst.add = ternAdd p ∧
          inst.mul = ternMul p ∧
          inst.zero = 0 ∧
          inst.one = 1 ∧
          ∀ a : A, ternAdd p a a = 0 :=
  rfl

/-- Logical equivalence unfolding `IsDerivedCharTwoRing p`. -/
@[simp, grind =]
theorem isDerivedCharTwoRing_iff {A : Type*} [Zero A] [One A] {p : A → A → A → A} :
    IsDerivedCharTwoRing p ↔
      ∃ inst : Ring A,
        inst.add = ternAdd p ∧
          inst.mul = ternMul p ∧
          inst.zero = 0 ∧
          inst.one = 1 ∧
          ∀ a : A, ternAdd p a a = 0 :=
  Iff.rfl

private theorem charTwo_of_ring_one_add_one {A : Type*} [Nontrivial A] (inst : Ring A)
    (h11 : inst.add inst.one inst.one = inst.zero) :
    @CharP A inst.toAddMonoidWithOne 2 := by
  let _ : Ring A := inst
  have htwo : (2 : A) = 0 := (one_add_one_eq_two (R := A)).symm.trans h11
  exact CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero htwo

private theorem ring_add_self_of_charTwo {A : Type*} (inst : Ring A)
    (hchar : @CharP A inst.toAddMonoidWithOne 2) (a : A) :
    inst.add a a = inst.zero := by
  let _ : Ring A := inst
  exact @CharTwo.add_self_eq_zero A _ hchar a

/-- On any nontrivial carrier `A` (`0 ≠ 1` in any ring structure on `A`), `IsDerivedCharTwoRing p`
is equivalent to the existence of a `Ring A` structure with operations `ternAdd p`, `ternMul p`,
`0`, and `1` having strict ring characteristic `CharP A 2`. -/
theorem isDerivedCharTwoRing_iff_exists_ring_charP {A : Type*} [Zero A] [One A] [Nontrivial A]
    {p : A → A → A → A} :
    IsDerivedCharTwoRing p ↔
      ∃ inst : Ring A,
        inst.add = ternAdd p ∧
          inst.mul = ternMul p ∧
          inst.zero = 0 ∧
          inst.one = 1 ∧
          @CharP A inst.toAddMonoidWithOne 2 := by
  constructor
  · rintro ⟨inst, hadd, hmul, hzero, hone, hself⟩
    refine ⟨inst, hadd, hmul, hzero, hone, charTwo_of_ring_one_add_one inst ?_⟩
    rw [hadd, hone, hzero]
    exact hself 1
  · rintro ⟨inst, hadd, hmul, hzero, hone, hchar⟩
    refine ⟨inst, hadd, hmul, hzero, hone, fun a ↦ ?_⟩
    have htwo := ring_add_self_of_charTwo inst hchar a
    rwa [hadd, hzero] at htwo

section RefinedCharTwoRing

variable {A : Type*} [Zero A] [One A] {p : A → A → A → A} [IsRefinedTernary p]

/-- In any refined ternary Boolean system, left distributivity of `ternMul p` over `ternAdd p`
forces every element to satisfy `ternAdd p a a = 0`. -/
theorem ternAdd_self_eq_zero_of_ternMul_left_distrib
    (hleft : ∀ a b c : A, ternMul p a (ternAdd p b c) = ternAdd p (ternMul p a b) (ternMul p a c))
    (a : A) :
    ternAdd p a a = 0 := by
  calc
    ternAdd p a a = ternAdd p (ternMul p a 1) (ternMul p a 1) := by rw [ternMul_one]
    _ = ternMul p a (ternAdd p 1 1) := (hleft a 1 1).symm
    _ = 0 := by rw [one_ternAdd_one, ternMul_zero]

/-- Associative ring structure of characteristic two on `DerivedAlg p` induced whenever `ternMul p`
left-distributes over `ternAdd p`. -/
@[instance_reducible]
def derivedCharTwoRing
    (hleft : ∀ a b c : A,
      ternMul p a (ternAdd p b c) = ternAdd p (ternMul p a b) (ternMul p a c)) :
    Ring (DerivedAlg p) :=
  let hself := ternAdd_self_eq_zero_of_ternMul_left_distrib hleft
  let laws := ternAdd_comm_and_right_distrib_of_ternAdd_self_eq_zero hself
  let instAM : AddMonoid (DerivedAlg p) := inferInstance
  let instMWZ : MonoidWithZero (DerivedAlg p) := inferInstance
  { instAM, instMWZ with
    neg := fun x ↦ x
    sub := fun x y ↦ x + y
    neg_add_cancel := fun x ↦ DerivedAlg.ext (hself x.val)
    sub_eq_add_neg := fun _ _ ↦ rfl
    zsmul := @zsmulRec (DerivedAlg p) ⟨0⟩ ⟨(· + ·)⟩ ⟨fun x ↦ x⟩ instAM.nsmul
    zsmul_zero' := fun _ ↦ rfl
    zsmul_succ' := fun _ _ ↦ rfl
    zsmul_neg' := fun _ _ ↦ rfl
    add_comm := fun x y ↦ DerivedAlg.ext (laws.1 x.val y.val)
    left_distrib := fun x y z ↦ DerivedAlg.ext (hleft x.val y.val z.val)
    right_distrib := fun x y z ↦ DerivedAlg.ext (laws.2 x.val y.val z.val) }

@[simp, grind =]
theorem derivedCharTwoRing_add
    (hleft : ∀ a b c : A,
      ternMul p a (ternAdd p b c) = ternAdd p (ternMul p a b) (ternMul p a c))
    (x y : DerivedAlg p) : (derivedCharTwoRing hleft).add x y = x + y := rfl

@[simp, grind =]
theorem derivedCharTwoRing_mul
    (hleft : ∀ a b c : A,
      ternMul p a (ternAdd p b c) = ternAdd p (ternMul p a b) (ternMul p a c))
    (x y : DerivedAlg p) : (derivedCharTwoRing hleft).mul x y = x * y := rfl

@[simp, grind =]
theorem derivedCharTwoRing_zero
    (hleft : ∀ a b c : A,
      ternMul p a (ternAdd p b c) = ternAdd p (ternMul p a b) (ternMul p a c)) :
    (derivedCharTwoRing hleft).zero = 0 := rfl

@[simp, grind =]
theorem derivedCharTwoRing_one
    (hleft : ∀ a b c : A,
      ternMul p a (ternAdd p b c) = ternAdd p (ternMul p a b) (ternMul p a c)) :
    (derivedCharTwoRing hleft).one = 1 := rfl

@[simp, grind =]
theorem derivedCharTwoRing_neg
    (hleft : ∀ a b c : A,
      ternMul p a (ternAdd p b c) = ternAdd p (ternMul p a b) (ternMul p a c))
    (x : DerivedAlg p) : (derivedCharTwoRing hleft).neg x = x := rfl

@[simp, grind =]
theorem derivedCharTwoRing_sub
    (hleft : ∀ a b c : A,
      ternMul p a (ternAdd p b c) = ternAdd p (ternMul p a b) (ternMul p a c))
    (x y : DerivedAlg p) : (derivedCharTwoRing hleft).sub x y = x + y := rfl

/-- When `A` is nontrivial, `derivedCharTwoRing hleft` equips `DerivedAlg p` with characteristic
`2`. -/
theorem charP_derivedCharTwoRing [Nontrivial A]
    (hleft : ∀ a b c : A,
      ternMul p a (ternAdd p b c) = ternAdd p (ternMul p a b) (ternMul p a c)) :
    @CharP (DerivedAlg p) (derivedCharTwoRing hleft).toAddMonoidWithOne 2 := by
  let _ : Ring (DerivedAlg p) := derivedCharTwoRing hleft
  have _ : Nontrivial (DerivedAlg p) := (derivedAlgEquiv p).symm.injective.nontrivial
  have htwo : (2 : DerivedAlg p) = 0 := by
    rw [← one_add_one_eq_two]
    exact DerivedAlg.ext (one_ternAdd_one (p := p))
  exact CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero htwo

/-- In any refined ternary Boolean system, expressing `p a b c` as
`ternAdd p (ternMul p (ternCompl p b) a) (ternMul p b c)` is equivalent to expressing `p a b c` as
`ternAdd p (ternMul p (ternAdd p 1 b) a) (ternMul p b c)`. -/
theorem tern_eq_charTwoRing_iff_one_add_formula :
    (∀ a b c : A, p a b c = ternAdd p (ternMul p (ternCompl p b) a) (ternMul p b c)) ↔
      (∀ a b c : A, p a b c = ternAdd p (ternMul p (ternAdd p 1 b) a) (ternMul p b c)) := by
  simp_rw [one_ternAdd]

/-- Subvariety characterization of unitary associative rings of characteristic two inside refined
ternary Boolean systems: the following three conditions are equivalent:
1. `(A, ternAdd p, ternMul p, 0, 1)` is a unitary ring satisfying `∀ a, ternAdd p a a = 0`;
2. `∀ a b c, p a b c = ternAdd p (ternMul p (ternCompl p b) a) (ternMul p b c)`;
3. `∀ a b c, ternMul p a (ternAdd p b c) = ternAdd p (ternMul p a b) (ternMul p a c)`. -/
theorem charTwoRing_subvariety_tfae :
    List.TFAE
      [IsDerivedCharTwoRing p,
       ∀ a b c : A, p a b c = ternAdd p (ternMul p (ternCompl p b) a) (ternMul p b c),
       ∀ a b c : A, ternMul p a (ternAdd p b c) = ternAdd p (ternMul p a b) (ternMul p a c)] := by
  tfae_have 1 → 3
  | ⟨inst, hadd, hmul, _, _, _⟩, a, b, c => by
    have hd : inst.mul a (inst.add b c) = inst.add (inst.mul a b) (inst.mul a c) :=
      inst.left_distrib a b c
    rwa [hadd, hmul] at hd
  tfae_have 3 → 1
  | hleft => by
    have hself := ternAdd_self_eq_zero_of_ternMul_left_distrib hleft
    obtain ⟨hcomm, hright⟩ := ternAdd_comm_and_right_distrib_of_ternAdd_self_eq_zero hself
    let instAM : AddMonoid A :=
      { add := ternAdd p
        add_assoc := ternAdd_assoc
        zero := 0
        zero_add := zero_ternAdd
        add_zero := ternAdd_zero
        nsmul := @nsmulRec A ⟨0⟩ ⟨ternAdd p⟩
        nsmul_zero := fun _ ↦ rfl
        nsmul_succ := fun _ _ ↦ rfl }
    let instMWZ : MonoidWithZero A :=
      { mul := ternMul p
        mul_assoc := ternMul_assoc
        one := 1
        one_mul := one_ternMul
        mul_one := ternMul_one
        zero := 0
        zero_mul := zero_ternMul
        mul_zero := ternMul_zero
        npow := @npowRec A ⟨1⟩ ⟨ternMul p⟩
        npow_zero := fun _ ↦ rfl
        npow_succ := fun _ _ ↦ rfl }
    let instR : Ring A :=
      { instAM, instMWZ with
        neg := id
        sub := ternAdd p
        neg_add_cancel := hself
        sub_eq_add_neg := fun _ _ ↦ rfl
        zsmul := @zsmulRec A ⟨0⟩ ⟨ternAdd p⟩ ⟨id⟩ instAM.nsmul
        zsmul_zero' := fun _ ↦ rfl
        zsmul_succ' := fun _ _ ↦ rfl
        zsmul_neg' := fun _ _ ↦ rfl
        add_comm := hcomm
        left_distrib := hleft
        right_distrib := hright }
    exact ⟨instR, rfl, rfl, rfl, rfl, hself⟩
  tfae_have 3 → 2
  | hleft, a, b, c => by
    have hself := ternAdd_self_eq_zero_of_ternMul_left_distrib hleft
    have hright := ternMul_right_distrib_of_ternAdd_self_eq_zero hself
    calc
      p a b c = ternAdd p a (ternMul p b (ternAdd p a c)) :=
        tern_eq_ternAdd_ternMul_ternAdd hself a b c
      _ = ternAdd p a (ternAdd p (ternMul p b a) (ternMul p b c)) := by rw [hleft]
      _ = ternAdd p (ternAdd p (ternMul p 1 a) (ternMul p b a)) (ternMul p b c) := by
        rw [← ternAdd_assoc, one_ternMul]
      _ = ternAdd p (ternMul p (ternCompl p b) a) (ternMul p b c) := by
        rw [← hright 1 b a, one_ternAdd]
  tfae_have 2 → 3
  | hform, a, b, c => by
    have hself : ∀ x : A, ternAdd p x x = 0 := fun x ↦ by
      have h1 : (1 : A) = ternAdd p 1 (ternAdd p x x) := by
        calc
          (1 : A) = p 1 x 1 := (tern_idem_outer 1 x).symm
          _ = ternAdd p (ternMul p (ternCompl p x) 1) (ternMul p x 1) := hform 1 x 1
          _ = ternAdd p (ternAdd p 1 x) x := by rw [ternMul_one, ternMul_one, one_ternAdd]
          _ = ternAdd p 1 (ternAdd p x x) := ternAdd_assoc 1 x x
      have h2 := congrArg (ternAdd p 1) h1
      rwa [← ternAdd_assoc, one_ternAdd_one, zero_ternAdd, eq_comm] at h2
    have hright := ternMul_right_distrib_of_ternAdd_self_eq_zero hself
    calc
      ternMul p a (ternAdd p b c) = ternAdd p b (p b a c) :=
        (ternAdd_tern_eq_ternMul_ternAdd hself b a c).symm
      _ = ternAdd p b (ternAdd p (ternMul p (ternAdd p 1 a) b) (ternMul p a c)) := by
        rw [hform b a c, one_ternAdd]
      _ = ternAdd p b (ternAdd p (ternAdd p b (ternMul p a b)) (ternMul p a c)) := by
        rw [hright 1 a b, one_ternMul]
      _ = ternAdd p (ternAdd p b b) (ternAdd p (ternMul p a b) (ternMul p a c)) := by
        rw [ternAdd_assoc b (ternMul p a b) (ternMul p a c), ← ternAdd_assoc b b]
      _ = ternAdd p (ternMul p a b) (ternMul p a c) := by rw [hself b, zero_ternAdd]
  tfae_finish

/-- In a refined ternary Boolean system, `(A, ternAdd p, ternMul p, 0, 1)` is a unitary ring of
characteristic two if and only if
`∀ a b c, p a b c = ternAdd p (ternMul p (ternCompl p b) a) (ternMul p b c)`. -/
theorem isDerivedCharTwoRing_iff_tern_eq :
    IsDerivedCharTwoRing p ↔
      ∀ a b c : A, p a b c = ternAdd p (ternMul p (ternCompl p b) a) (ternMul p b c) :=
  charTwoRing_subvariety_tfae.out 1 2

/-- In a refined ternary Boolean system, `(A, ternAdd p, ternMul p, 0, 1)` is a unitary ring of
characteristic two if and only if `ternMul p` left-distributes over `ternAdd p`. -/
theorem isDerivedCharTwoRing_iff_left_distrib :
    IsDerivedCharTwoRing p ↔
      ∀ a b c : A, ternMul p a (ternAdd p b c) = ternAdd p (ternMul p a b) (ternMul p a c) :=
  charTwoRing_subvariety_tfae.out 1 3

/-- In a refined ternary Boolean system, `(A, ternAdd p, ternMul p, 0, 1)` is a unitary ring of
characteristic two if and only if
`∀ a b c, p a b c = ternAdd p (ternMul p (ternAdd p 1 b) a) (ternMul p b c)`. -/
theorem isDerivedCharTwoRing_iff_one_add_formula :
    IsDerivedCharTwoRing p ↔
      ∀ a b c : A, p a b c = ternAdd p (ternMul p (ternAdd p 1 b) a) (ternMul p b c) :=
  isDerivedCharTwoRing_iff_tern_eq.trans tern_eq_charTwoRing_iff_one_add_formula

end RefinedCharTwoRing

/-- The characteristic-two ring ternary operation `(1 + b) * a + b * c` on an associative ring
`R`. -/
def charTwoRingTernary {R : Type*} [Ring R] (a b c : R) : R :=
  (1 + b) * a + b * c

/-- Explicit formula for `charTwoRingTernary`. -/
theorem charTwoRingTernary_def {R : Type*} [Ring R] (a b c : R) :
    charTwoRingTernary a b c = (1 + b) * a + b * c :=
  rfl

/-- The derived binary multiplication of `charTwoRingTernary` on any associative ring `R` recovers
`a * b`. -/
@[simp, grind =]
theorem ternMul_charTwoRingTernary {R : Type*} [Ring R] (a b : R) :
    ternMul (charTwoRingTernary (R := R)) a b = a * b := by
  rw [ternMul_def, charTwoRingTernary_def, mul_zero, zero_add]

/-- On any associative ring `R` satisfying `∀ a, a + a = 0`, `charTwoRingTernary` coincides with
`affineTernary`. -/
theorem charTwoRingTernary_eq_affineTernary_of_add_self_eq_zero {R : Type*} [Ring R]
    (h : ∀ a : R, a + a = 0) :
    charTwoRingTernary (R := R) = affineTernary (A := R) := by
  ext a b c
  rw [charTwoRingTernary_def, affineTernary_eq_of_add_self_eq_zero h, right_distrib, one_mul,
    left_distrib, ← add_assoc]

/-- On any associative ring `R` satisfying `∀ a, a + a = 0`, the derived complement of
`charTwoRingTernary` equals `1 + a`. -/
theorem ternCompl_charTwoRingTernary_of_add_self_eq_zero {R : Type*} [Ring R]
    (h : ∀ a : R, a + a = 0) (a : R) :
    ternCompl (charTwoRingTernary (R := R)) a = 1 + a := by
  rw [charTwoRingTernary_eq_affineTernary_of_add_self_eq_zero h]
  exact ternCompl_affineTernary_of_add_self_eq_zero h a

/-- On any associative ring `R` satisfying `∀ a, a + a = 0`, the derived addition of
`charTwoRingTernary` recovers `a + b`. -/
theorem ternAdd_charTwoRingTernary_of_add_self_eq_zero {R : Type*} [Ring R]
    (h : ∀ a : R, a + a = 0) (a b : R) :
    ternAdd (charTwoRingTernary (R := R)) a b = a + b := by
  rw [charTwoRingTernary_eq_affineTernary_of_add_self_eq_zero h]
  exact ternAdd_affineTernary_of_add_self_eq_zero h a b

/-- On any associative ring `R` satisfying `∀ a, a + a = 0`, `charTwoRingTernary` satisfies the
refined ternary Boolean axioms. -/
theorem isRefinedTernary_charTwoRingTernary {R : Type*} [Ring R] (h : ∀ a : R, a + a = 0) :
    IsRefinedTernary (charTwoRingTernary (R := R)) := by
  rw [charTwoRingTernary_eq_affineTernary_of_add_self_eq_zero h]
  infer_instance

/-- On any associative ring `R` satisfying `∀ a, a + a = 0`, `charTwoRingTernary` induces a derived
characteristic-two ring structure recovering the ambient ring `R`. -/
theorem isDerivedCharTwoRing_charTwoRingTernary {R : Type*} [Ring R] (h : ∀ a : R, a + a = 0) :
    IsDerivedCharTwoRing (charTwoRingTernary (R := R)) := by
  refine ⟨inferInstance, ?_, ?_, rfl, rfl, ?_⟩
  · ext a b
    exact (ternAdd_charTwoRingTernary_of_add_self_eq_zero h a b).symm
  · ext a b
    exact (ternMul_charTwoRingTernary a b).symm
  · intro a
    rw [ternAdd_charTwoRingTernary_of_add_self_eq_zero h, h a]

/-- On any associative ring `R` of characteristic `2` (`[CharP R 2]`), `charTwoRingTernary` is a
refined ternary Boolean operation. -/
instance instIsRefinedTernaryCharTwoRing {R : Type*} [Ring R] [CharP R 2] :
    IsRefinedTernary (charTwoRingTernary (R := R)) :=
  isRefinedTernary_charTwoRingTernary CharTwo.add_self_eq_zero

/-- On any associative ring `R` of characteristic `2` (`[CharP R 2]`), `charTwoRingTernary`
satisfies `IsDerivedCharTwoRing`. -/
theorem isDerivedCharTwoRing_charTwoRingTernary_of_charTwo {R : Type*} [Ring R] [CharP R 2] :
    IsDerivedCharTwoRing (charTwoRingTernary (R := R)) :=
  isDerivedCharTwoRing_charTwoRingTernary CharTwo.add_self_eq_zero

/-- Concrete instantiation on the order-`8` non-commutative upper-triangular `2 × 2` binary matrix
ring `upperTriBinMatSubring`: `charTwoRingTernary` satisfies `IsRefinedTernary`. -/
theorem isRefinedTernary_upperTriBinMat :
    IsRefinedTernary (charTwoRingTernary (R := upperTriBinMatSubring)) :=
  inferInstance

/-- Concrete instantiation on `upperTriBinMatSubring`: `charTwoRingTernary` satisfies
`IsDerivedCharTwoRing`. -/
theorem isDerivedCharTwoRing_upperTriBinMat :
    IsDerivedCharTwoRing (charTwoRingTernary (R := upperTriBinMatSubring)) :=
  isDerivedCharTwoRing_charTwoRingTernary_of_charTwo

/-- Separation of the characteristic-two ring subvariety from the Boolean subvariety: on
`upperTriBinMatSubring`, the Boolean diagonal identity `p M M N = ternMul p M N` fails because the
strictly upper-triangular matrix unit `upperTriE01` is non-idempotent. -/
theorem not_forall_diag_eq_ternMul_upperTriBinMat :
    ¬ (∀ M N : upperTriBinMatSubring,
        charTwoRingTernary M M N = ternMul charTwoRingTernary M N) := by
  intro h
  have hidem := h upperTriE01 upperTriE01
  rw [tern_idem_outer (p := charTwoRingTernary), ternMul_charTwoRingTernary] at hidem
  exact upperTriBinMat_mul_not_idem hidem.symm

end CharTwoRingSubvariety

/-! ### Subvariety of unitary right near-rings of characteristic two -/

section CharTwoNearringSubvariety

/-- Predicate asserting that `(A, ternAdd p, ternMul p, 0, 1)` carries a right `Nearring A`
structure and compatible `Monoid A` structure with addition `ternAdd p`, multiplication `ternMul p`,
zero `0`, and multiplicative identity `1` satisfying `∀ a, ternAdd p a a = 0`. -/
def IsDerivedCharTwoNearring {A : Type*} [Zero A] [One A] (p : A → A → A → A) : Prop :=
  ∃ (instN : Nearring A) (instM : Monoid A),
    instN.add = ternAdd p ∧ instN.mul = ternMul p ∧ instM.mul = ternMul p ∧
      instN.zero = 0 ∧ instM.one = 1 ∧ ∀ a : A, ternAdd p a a = 0

/-- Definitional unfolding of `IsDerivedCharTwoNearring`. -/
theorem isDerivedCharTwoNearring_def {A : Type*} [Zero A] [One A] (p : A → A → A → A) :
    IsDerivedCharTwoNearring p =
      ∃ (instN : Nearring A) (instM : Monoid A),
        instN.add = ternAdd p ∧ instN.mul = ternMul p ∧ instM.mul = ternMul p ∧
          instN.zero = 0 ∧ instM.one = 1 ∧ ∀ a : A, ternAdd p a a = 0 := rfl

/-- Logical equivalence unfolding `IsDerivedCharTwoNearring p`. -/
@[simp, grind =]
theorem isDerivedCharTwoNearring_iff {A : Type*} [Zero A] [One A] {p : A → A → A → A} :
    IsDerivedCharTwoNearring p ↔
      ∃ (instN : Nearring A) (instM : Monoid A),
        instN.add = ternAdd p ∧ instN.mul = ternMul p ∧ instM.mul = ternMul p ∧
          instN.zero = 0 ∧ instM.one = 1 ∧ ∀ a : A, ternAdd p a a = 0 := Iff.rfl

/-- Every derived characteristic-two unitary associative ring is in particular a derived
characteristic-two unitary right near-ring. -/
theorem IsDerivedCharTwoRing.isDerivedCharTwoNearring {A : Type*} [Zero A] [One A]
    {p : A → A → A → A} (h : IsDerivedCharTwoRing p) :
    IsDerivedCharTwoNearring p := by
  rcases h with ⟨instR, hadd, hmul, hzero, hone, hself⟩
  exact ⟨@NonUnitalRing.toNearring A instR.toNonUnitalRing, instR.toMonoid,
    hadd, hmul, hmul, hzero, hone, hself⟩

section RefinedCharTwoNearring

variable {A : Type*} [Zero A] [One A] {p : A → A → A → A} [IsRefinedTernary p]

/-- Right near-ring structure of characteristic two on `DerivedAlg p` induced whenever
`∀ a, ternAdd p a a = 0`. -/
@[instance_reducible]
def derivedCharTwoNearring (hself : ∀ a : A, ternAdd p a a = 0) : Nearring (DerivedAlg p) :=
  let instAM : AddMonoid (DerivedAlg p) := inferInstance
  let instM : Monoid (DerivedAlg p) := inferInstance
  { instAM, instM.toSemigroup with
    neg := fun x ↦ x
    sub := fun x y ↦ x + y
    neg_add_cancel := fun x ↦ DerivedAlg.ext (hself x.val)
    sub_eq_add_neg := fun _ _ ↦ rfl
    zsmul := @zsmulRec (DerivedAlg p) ⟨0⟩ ⟨(· + ·)⟩ ⟨fun x ↦ x⟩ instAM.nsmul
    zsmul_zero' := fun _ ↦ rfl
    zsmul_succ' := fun _ _ ↦ rfl
    zsmul_neg' := fun _ _ ↦ rfl
    right_distrib := fun x y z ↦
      DerivedAlg.ext (ternMul_right_distrib_of_ternAdd_self_eq_zero hself x.val y.val z.val) }

@[simp, grind =]
theorem derivedCharTwoNearring_add (hself : ∀ a : A, ternAdd p a a = 0) (x y : DerivedAlg p) :
    (derivedCharTwoNearring hself).add x y = x + y := rfl

@[simp, grind =]
theorem derivedCharTwoNearring_mul (hself : ∀ a : A, ternAdd p a a = 0) (x y : DerivedAlg p) :
    (derivedCharTwoNearring hself).mul x y = x * y := rfl

@[simp, grind =]
theorem derivedCharTwoNearring_zero (hself : ∀ a : A, ternAdd p a a = 0) :
    (derivedCharTwoNearring hself).zero = 0 := rfl

@[simp, grind =]
theorem derivedCharTwoNearring_neg (hself : ∀ a : A, ternAdd p a a = 0) (x : DerivedAlg p) :
    (derivedCharTwoNearring hself).neg x = x := rfl

@[simp, grind =]
theorem derivedCharTwoNearring_sub (hself : ∀ a : A, ternAdd p a a = 0) (x y : DerivedAlg p) :
    (derivedCharTwoNearring hself).sub x y = x + y := rfl

/-- Subvariety characterization of unitary right near-rings of characteristic two inside refined
ternary Boolean systems: the following four conditions are equivalent:
1. `(A, ternAdd p, ternMul p, 0, 1)` is a unitary right near-ring satisfying
   `∀ a, ternAdd p a a = 0`;
2. `∀ a b c, p a b c = ternAdd p a (ternMul p b (ternAdd p a c))`;
3. `∀ a, ternAdd p a a = 0`;
4. `∀ a b c, ternMul p (ternAdd p a b) c = ternAdd p (ternMul p a c) (ternMul p b c)`. -/
theorem charTwoNearring_subvariety_tfae :
    List.TFAE
      [IsDerivedCharTwoNearring p,
       ∀ a b c : A, p a b c = ternAdd p a (ternMul p b (ternAdd p a c)),
       ∀ a : A, ternAdd p a a = 0,
       ∀ a b c : A, ternMul p (ternAdd p a b) c = ternAdd p (ternMul p a c) (ternMul p b c)] := by
  tfae_have 1 → 3
  | ⟨_, _, _, _, _, _, _, hself⟩ => hself
  tfae_have 3 → 1
  | hself => by
    let instAM : AddMonoid A :=
      { add := ternAdd p
        add_assoc := ternAdd_assoc
        zero := 0
        zero_add := zero_ternAdd
        add_zero := ternAdd_zero
        nsmul := @nsmulRec A ⟨0⟩ ⟨ternAdd p⟩
        nsmul_zero := fun _ ↦ rfl
        nsmul_succ := fun _ _ ↦ rfl }
    let instM : Monoid A :=
      { mul := ternMul p
        mul_assoc := ternMul_assoc
        one := 1
        one_mul := one_ternMul
        mul_one := ternMul_one
        npow := @npowRec A ⟨1⟩ ⟨ternMul p⟩
        npow_zero := fun _ ↦ rfl
        npow_succ := fun _ _ ↦ rfl }
    let instN : Nearring A :=
      { instAM, instM.toSemigroup with
        neg := id
        sub := ternAdd p
        neg_add_cancel := hself
        sub_eq_add_neg := fun _ _ ↦ rfl
        zsmul := @zsmulRec A ⟨0⟩ ⟨ternAdd p⟩ ⟨id⟩ instAM.nsmul
        zsmul_zero' := fun _ ↦ rfl
        zsmul_succ' := fun _ _ ↦ rfl
        zsmul_neg' := fun _ _ ↦ rfl
        right_distrib := ternMul_right_distrib_of_ternAdd_self_eq_zero hself }
    exact ⟨instN, instM, rfl, rfl, rfl, rfl, rfl, hself⟩
  tfae_have 3 → 2
  | hself, a, b, c => tern_eq_ternAdd_ternMul_ternAdd hself a b c
  tfae_have 2 → 3
  | hform, a => by
    have h0 := hform a 1 0
    rwa [tern_mid_one (p := p), ternAdd_zero, one_ternMul, eq_comm] at h0
  tfae_have 3 → 4
  | hself, a, b, c => ternMul_right_distrib_of_ternAdd_self_eq_zero hself a b c
  tfae_have 4 → 3
  | hright, c => by
    have h1 := hright 1 1 c
    rwa [one_ternAdd_one, zero_ternMul, one_ternMul, eq_comm] at h1
  tfae_finish

/-- In a refined ternary Boolean system, `(A, ternAdd p, ternMul p, 0, 1)` is a unitary right
near-ring of characteristic two if and only if
`∀ a b c, p a b c = ternAdd p a (ternMul p b (ternAdd p a c))`. -/
theorem isDerivedCharTwoNearring_iff_tern_eq :
    IsDerivedCharTwoNearring p ↔
      ∀ a b c : A, p a b c = ternAdd p a (ternMul p b (ternAdd p a c)) :=
  charTwoNearring_subvariety_tfae.out 1 2

/-- In a refined ternary Boolean system, `(A, ternAdd p, ternMul p, 0, 1)` is a unitary right
near-ring of characteristic two if and only if `∀ a, ternAdd p a a = 0`. -/
theorem isDerivedCharTwoNearring_iff_ternAdd_self_eq_zero :
    IsDerivedCharTwoNearring p ↔ ∀ a : A, ternAdd p a a = 0 :=
  charTwoNearring_subvariety_tfae.out 1 3

/-- In a refined ternary Boolean system, `(A, ternAdd p, ternMul p, 0, 1)` is a unitary right
near-ring of characteristic two if and only if `ternMul p` right-distributes over `ternAdd p`. -/
theorem isDerivedCharTwoNearring_iff_right_distrib :
    IsDerivedCharTwoNearring p ↔
      ∀ a b c : A, ternMul p (ternAdd p a b) c = ternAdd p (ternMul p a c) (ternMul p b c) :=
  charTwoNearring_subvariety_tfae.out 1 4

end RefinedCharTwoNearring

/-- On `ℤ`, although `affineTernary` satisfies `IsRefinedTernary`, it does not belong to the
characteristic-two unitary right near-ring subvariety. -/
theorem not_isDerivedCharTwoNearring_affineTernary_int :
    ¬ IsDerivedCharTwoNearring (affineTernary (A := ℤ)) := by
  rw [isDerivedCharTwoNearring_iff_ternAdd_self_eq_zero]
  intro h
  exact ternAdd_affineTernary_int_two_two_ne_zero (h 2)

/-- On `ℤ`, `affineTernary` does not belong to the characteristic-two unitary ring subvariety. -/
theorem not_isDerivedCharTwoRing_affineTernary_int :
    ¬ IsDerivedCharTwoRing (affineTernary (A := ℤ)) :=
  fun h ↦ not_isDerivedCharTwoNearring_affineTernary_int h.isDerivedCharTwoNearring

/-- The characteristic-two near-ring ternary operation `a + b * (a + c)` on a carrier equipped with
addition and multiplication. -/
def charTwoNearringTernary {A : Type*} [Add A] [Mul A] (a b c : A) : A :=
  a + b * (a + c)

/-- Explicit formula for `charTwoNearringTernary`. -/
theorem charTwoNearringTernary_def {A : Type*} [Add A] [Mul A] (a b c : A) :
    charTwoNearringTernary a b c = a + b * (a + c) :=
  rfl

/-- The derived binary multiplication of `charTwoNearringTernary` recovers `a * b`. -/
@[simp, grind =]
theorem ternMul_charTwoNearringTernary {A : Type*} [AddMonoid A] [Mul A] (a b : A) :
    ternMul (charTwoNearringTernary (A := A)) a b = a * b := by
  rw [ternMul_def, charTwoNearringTernary_def, zero_add, zero_add]

/-- The derived binary join of `charTwoNearringTernary` evaluates to `a + b * (a + 1)`. -/
@[simp, grind =]
theorem ternJoin_charTwoNearringTernary {A : Type*} [Add A] [Mul A] [One A] (a b : A) :
    ternJoin (charTwoNearringTernary (A := A)) a b = a + b * (a + 1) := by
  rw [ternJoin_def, charTwoNearringTernary_def]

/-- On any additive group `A` with multiplication satisfying `∀ a, a + a = 0`,
`charTwoNearringTernary` coincides with `affineTernary`. -/
theorem charTwoNearringTernary_eq_affineTernary_of_add_self_eq_zero {A : Type*} [AddGroup A]
    [Mul A] (h : ∀ a : A, a + a = 0) :
    charTwoNearringTernary (A := A) = affineTernary (A := A) := by
  ext a b c
  exact (affineTernary_eq_of_add_self_eq_zero h a b c).symm

/-- When every element of `A` satisfies `a + a = 0`, the derived complement of
`charTwoNearringTernary` equals `1 + a`. -/
theorem ternCompl_charTwoNearringTernary_of_add_self_eq_zero {A : Type*} [AddGroup A]
    [MulOneClass A] (h : ∀ a : A, a + a = 0) (a : A) :
    ternCompl (charTwoNearringTernary (A := A)) a = 1 + a := by
  rw [charTwoNearringTernary_eq_affineTernary_of_add_self_eq_zero h]
  exact ternCompl_affineTernary_of_add_self_eq_zero h a

/-- When every element of `A` satisfies `a + a = 0`, the derived addition of
`charTwoNearringTernary` recovers `a + b`. -/
theorem ternAdd_charTwoNearringTernary_of_add_self_eq_zero {A : Type*} [AddGroup A] [MulOneClass A]
    (h : ∀ a : A, a + a = 0) (a b : A) :
    ternAdd (charTwoNearringTernary (A := A)) a b = a + b := by
  rw [charTwoNearringTernary_eq_affineTernary_of_add_self_eq_zero h]
  exact ternAdd_affineTernary_of_add_self_eq_zero h a b

/-- On any unitary Abelian right-distributive structure `A` satisfying `∀ a, a * 0 = 0` and
`∀ a, a + a = 0`, `charTwoNearringTernary` satisfies the refined ternary Boolean axioms. -/
theorem isRefinedTernary_charTwoNearringTernary {A : Type*} [AddCommGroup A] [Monoid A]
    [RightDistribClass A] (hmul_zero : ∀ a : A, a * 0 = 0) (hself : ∀ a : A, a + a = 0) :
    IsRefinedTernary (charTwoNearringTernary (A := A)) := by
  rw [charTwoNearringTernary_eq_affineTernary_of_add_self_eq_zero hself]
  exact isRefinedTernary_affineTernary hmul_zero

/-- On any unitary right-distributive additive group `A` satisfying `∀ a, a + a = 0`,
`charTwoNearringTernary` induces a derived characteristic-two unitary right near-ring structure
recovering the ambient operations on `A`. -/
theorem isDerivedCharTwoNearring_charTwoNearringTernary {A : Type*} [AddGroup A] [Monoid A]
    [RightDistribClass A] (hself : ∀ a : A, a + a = 0) :
    IsDerivedCharTwoNearring (charTwoNearringTernary (A := A)) := by
  let instN : Nearring A := { right_distrib := RightDistribClass.right_distrib }
  refine ⟨instN, inferInstance, ?_, ?_, ?_, rfl, rfl, ?_⟩
  · ext a b
    exact (ternAdd_charTwoNearringTernary_of_add_self_eq_zero hself a b).symm
  · ext a b
    exact (ternMul_charTwoNearringTernary a b).symm
  · ext a b
    exact (ternMul_charTwoNearringTernary a b).symm
  · intro a
    rw [ternAdd_charTwoNearringTernary_of_add_self_eq_zero hself, hself a]

/-- Concrete instantiation on the four-element unitary right near-ring `FourElemNearring`:
`charTwoNearringTernary` satisfies `IsRefinedTernary`. -/
instance instIsRefinedTernaryFourElem :
    IsRefinedTernary (charTwoNearringTernary (A := FourElemNearring)) :=
  isRefinedTernary_charTwoNearringTernary fourElem_mul_zero fourElem_add_self

/-- Concrete instantiation on `FourElemNearring`: `charTwoNearringTernary` satisfies
`IsDerivedCharTwoNearring`. -/
theorem isDerivedCharTwoNearring_fourElem :
    IsDerivedCharTwoNearring (charTwoNearringTernary (A := FourElemNearring)) :=
  isDerivedCharTwoNearring_charTwoNearringTernary fourElem_add_self

/-- Strict separation of the characteristic-two near-ring subvariety from the characteristic-two
ring subvariety: on `FourElemNearring`, `charTwoNearringTernary` does not satisfy
`IsDerivedCharTwoRing`. -/
theorem not_isDerivedCharTwoRing_fourElem :
    ¬ IsDerivedCharTwoRing (charTwoNearringTernary (A := FourElemNearring)) := by
  rw [isDerivedCharTwoRing_iff_left_distrib]
  intro hleft
  have hv := hleft .elV .elU 1
  rw [ternAdd_charTwoNearringTernary_of_add_self_eq_zero fourElem_add_self,
    ternMul_charTwoNearringTernary, ternMul_charTwoNearringTernary,
    ternMul_charTwoNearringTernary,
    ternAdd_charTwoNearringTernary_of_add_self_eq_zero fourElem_add_self] at hv
  exact fourElem_not_left_distrib hv

/-- On `FourElemNearring`, the ring-style ternary operation `fourElemAltTernary x y z = (1 + y) * x
+ y * z` fails middle ternary distributivity and therefore does not satisfy `IsRefinedTernary`. -/
theorem not_isRefinedTernary_fourElemAltTernary :
    ¬ IsRefinedTernary fourElemAltTernary :=
  fun h ↦ fourElemAltTernary_not_distrib_mid (h.distrib_mid .elV 0 .elU .elU 1)

/-- On `FourElemNearring` under `p = charTwoNearringTernary`, the element `v` satisfies the
left-complemented join identity `ternJoin p (ternCompl p .elV) .elV = 1`. -/
theorem ternJoin_ternCompl_elV_fourElem :
    ternJoin (charTwoNearringTernary (A := FourElemNearring))
      (ternCompl (charTwoNearringTernary (A := FourElemNearring)) .elV) .elV = 1 := by
  rw [ternCompl_charTwoNearringTernary_of_add_self_eq_zero fourElem_add_self,
    ternJoin_charTwoNearringTernary]
  decide

/-- On `FourElemNearring` under `p = charTwoNearringTernary`, the element `v` is not join-idempotent
(`ternJoin p .elV .elV ≠ .elV`), even though `ternJoin p (ternCompl p .elV) .elV = 1`. -/
theorem ternJoin_elV_self_ne_elV_fourElem :
    ternJoin (charTwoNearringTernary (A := FourElemNearring)) .elV .elV ≠ .elV := by
  rw [ternJoin_charTwoNearringTernary]
  decide

/-- Witness that the join-idempotency implication from `ternJoin p (ternCompl p a) a = 1` to
`ternJoin p a a = a` requires universal quantification over `a` rather than holding pointwise. -/
theorem exists_ternJoin_ternCompl_eq_one_and_ternJoin_self_ne_fourElem :
    ∃ a : FourElemNearring,
      ternJoin (charTwoNearringTernary (A := FourElemNearring))
          (ternCompl (charTwoNearringTernary (A := FourElemNearring)) a) a = 1 ∧
        ternJoin (charTwoNearringTernary (A := FourElemNearring)) a a ≠ a :=
  ⟨.elV, ternJoin_ternCompl_elV_fourElem, ternJoin_elV_self_ne_elV_fourElem⟩

end CharTwoNearringSubvariety

end Papers.arxiv_2203_08012
