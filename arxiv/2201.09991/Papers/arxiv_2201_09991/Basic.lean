module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hussin Albahboh, Harry Gingold, Jocelyn
   Quaintance, "Arrow Spaces: An Approach to Inner Product Spaces and Affine Geometry",
   arXiv:2201.09991, https://arxiv.org/abs/2201.09991. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Arrow Space Foundations

This module formalizes the foundational definitions, axioms, and basic properties of arrow spaces
from Hussin Albahboh, Harry Gingold, and Jocelyn Quaintance, *Arrow Spaces: An Approach to Inner
Product Spaces and Affine Geometry* (`arXiv:2201.09991v1`), covering the directed triangle paths
in Section 1 and all definitions, axioms, propositions, lemmas, and theorems of Section 2.
All results in this module are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2201.09991».Arrow`, `Papers.«arxiv-2201.09991».mkArrow`, and
  `Papers.«arxiv-2201.09991».Arrow.equivProd`: directed arrows `(tail, head)` over a point type `P`.
* `Papers.«arxiv-2201.09991».Arrow.Composable`, `Papers.«arxiv-2201.09991».Arrow.add`, and
  `Papers.«arxiv-2201.09991».Arrow.add?`: partial head-to-tail arrow addition, its `Option`-valued
  counterpart, and arrow negation (`Neg`, `InvolutiveNeg`).
* `Papers.«arxiv-2201.09991».PreArrowSpace`, `Papers.«arxiv-2201.09991».arrowNorm`, and
  `Papers.«arxiv-2201.09991».IsUnitArrow`: arrow pre-inner product, induced length, and unit arrows.
* `Papers.«arxiv-2201.09991».ScalarArrowSpace`: real scalar multiplication on arrows with fixed
  tail, collapse on degenerate/zero-scaled arrows, and left scalar linearity in `arrowInner`.
* `Papers.«arxiv-2201.09991».normalizeArrow`, `Papers.«arxiv-2201.09991».SameDirection`,
  `Papers.«arxiv-2201.09991».OppositeDirection`, `Papers.«arxiv-2201.09991».ArePerpendicular`, and
  `Papers.«arxiv-2201.09991».eq_of_smul_eq_smul`: direction predicates and scalar injectivity.
* `Papers.«arxiv-2201.09991».instPreArrowSpaceOfInner` and
  `Papers.«arxiv-2201.09991».instScalarArrowSpaceOfInner`: canonical model on any real inner
  product space via displacement vectors `head - tail`.

## Source correspondence

* Section 1, Eq. (1.1) (`[eq:NONCOMMUTATIVE]`): `triangle_cycle_first`, `triangle_cycle_second`,
  `triangle_cycle_third`.
* Section 2, Axiom 0 & Definitions 1–5: `Arrow`, `mkArrow`, `Arrow.equivProd`, `instNegArrow`,
  `ne_neg_of_ne`, `Arrow.Composable`, `Arrow.add`, `Arrow.add?`, `neg_add_Arrow`.
* Section 2, Axiom 1, Eqs. (2.1)–(2.6), & Proposition 6 (`prop:AACDZERO`): `PreArrowSpace`,
  `arrowInner_add_add`, `arrowInner_neg_right`, `arrowInner_self_left`, `arrowInner_self_right`.
* Section 2, Definition 7 & Lemma 8 (`lem:||AB||=00003D0 IFF`): `arrowNorm`, `IsUnitArrow`,
  `arrowNorm_mkArrow_eq_zero_iff`, `arrowNorm_eq_zero_iff`.
* Section 2, Definitions 9–10, Axiom 2, Lemma 12 (`lem:tAB`), & Theorem 13 (`thm:aABbAB`):
  `ScalarArrowSpace`, `arrowNorm_smul`, `arrowNorm_neg`, `arrowNorm_swap`, `normalizeArrow`,
  `SameDirection`, `OppositeDirection`, `ArePerpendicular`, `eq_of_smul_eq_smul`.
-/

@[expose] public section

namespace Papers.arxiv_2201_09991

/-! ### Arrows, point-pair equivalence, and arrow equality (Axiom 0, Definitions 1–3) -/

/-- A directed arrow over a point type `P`, determined by its `tail` and `head` points. -/
@[ext]
structure Arrow (P : Type*) where
  /-- The starting point (tail) of the arrow. -/
  tail : P
  /-- The ending point (head) of the arrow. -/
  head : P

/-- Constructs the directed arrow from tail `A` to head `B`. -/
def mkArrow {P : Type*} (A B : P) : Arrow P := ⟨A, B⟩
/-- Explicit constructor equation for `mkArrow`. -/
theorem mkArrow_def {P : Type*} (A B : P) : mkArrow A B = ⟨A, B⟩ := rfl
/-- The tail of `mkArrow A B` is `A`. -/
@[simp] theorem mkArrow_tail {P : Type*} (A B : P) : (mkArrow A B).tail = A := rfl
/-- The head of `mkArrow A B` is `B`. -/
@[simp] theorem mkArrow_head {P : Type*} (A B : P) : (mkArrow A B).head = B := rfl
/-- Reassembling the tail and head of an arrow recovers the original arrow. -/
@[simp] theorem mkArrow_eta {P : Type*} (u : Arrow P) : mkArrow u.tail u.head = u := rfl

/-- Two arrows are equal if and only if their tails are equal and their heads are equal. -/
@[simp] theorem mkArrow_inj {P : Type*} (A B C D : P) :
    mkArrow A B = mkArrow C D ↔ A = C ∧ B = D := by
  constructor
  · rintro ⟨⟩; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- Two arrows are distinct if and only if their tails differ or their heads differ. -/
theorem mkArrow_ne_iff {P : Type*} (A B C D : P) :
    mkArrow A B ≠ mkArrow C D ↔ A ≠ C ∨ B ≠ D := by
  rw [ne_eq, mkArrow_inj, not_and_or]

/-- Canonical equivalence between the arrow space `Arrow P` and the Cartesian product `P × P`. -/
def Arrow.equivProd (P : Type*) : Arrow P ≃ P × P where
  toFun u := (u.tail, u.head)
  invFun p := mkArrow p.1 p.2
  left_inv _ := rfl
  right_inv _ := rfl

/-- Evaluating `Arrow.equivProd` extracts the ordered pair `(tail, head)`. -/
@[simp] theorem Arrow.equivProd_apply {P : Type*} (u : Arrow P) :
    Arrow.equivProd P u = (u.tail, u.head) := rfl
/-- Evaluating the inverse of `Arrow.equivProd` forms the arrow from `p.1` to `p.2`. -/
@[simp] theorem Arrow.equivProd_symm_apply {P : Type*} (p : P × P) :
    (Arrow.equivProd P).symm p = mkArrow p.1 p.2 := rfl

/-! ### Negation of an arrow (Definition 4) -/

/-- Negation of an arrow swaps its tail and head. -/
instance instNegArrow {P : Type*} : Neg (Arrow P) where neg u := ⟨u.head, u.tail⟩
/-- Arrow negation is an involution since swapping tail and head twice is the identity. -/
instance instInvolutiveNegArrow {P : Type*} : InvolutiveNeg (Arrow P) where neg_neg _ := rfl

/-- The tail of the negated arrow `-u` is the head of `u`. -/
@[simp] theorem neg_tail {P : Type*} (u : Arrow P) : (-u).tail = u.head := rfl
/-- The head of the negated arrow `-u` is the tail of `u`. -/
@[simp] theorem neg_head {P : Type*} (u : Arrow P) : (-u).head = u.tail := rfl
/-- Negating `mkArrow A B` reverses its endpoints to `mkArrow B A`. -/
@[simp] theorem neg_mkArrow {P : Type*} (A B : P) : -(mkArrow A B) = mkArrow B A := rfl
/-- Double negation of an arrow returns the original arrow. -/
theorem neg_neg_arrow {P : Type*} (u : Arrow P) : -(-u) = u := neg_neg u

/-- An arrow with distinct endpoints is not equal to its negation. -/
theorem ne_neg_of_ne {P : Type*} {A B : P} (hAB : A ≠ B) : mkArrow A B ≠ -mkArrow A B := by
  rw [neg_mkArrow, mkArrow_ne_iff]; exact Or.inl hAB

/-! ### Partial head-to-tail arrow addition and triangle cycles (Eq. (1.1), Definition 5) -/

/-- Two arrows `u` and `v` are composable when the head of `u` equals the tail of `v`. -/
def Arrow.Composable {P : Type*} (u v : Arrow P) : Prop := u.head = v.tail
/-- Unfolding characterization of `Arrow.Composable`. -/
@[simp] theorem composable_iff {P : Type*} (u v : Arrow P) :
    u.Composable v ↔ u.head = v.tail := Iff.rfl
/-- Two explicit arrows `mkArrow A B` and `mkArrow C D` are composable iff `B = C`. -/
theorem composable_mkArrow {P : Type*} (A B C D : P) :
    (mkArrow A B).Composable (mkArrow C D) ↔ B = C := Iff.rfl
/-- Negating two composable arrows reverses the order of composability. -/
theorem Arrow.Composable.neg {P : Type*} {u v : Arrow P} (h : u.Composable v) :
    (-v).Composable (-u) := h.symm

/-- Head-to-tail addition of two composable arrows `u` and `v`, producing `⟨u.tail, v.head⟩`. -/
def Arrow.add {P : Type*} (u v : Arrow P) (_ : u.Composable v := by rfl) : Arrow P :=
  ⟨u.tail, v.head⟩
/-- Explicit definition of `Arrow.add` in terms of endpoints. -/
theorem Arrow.add_def {P : Type*} (u v : Arrow P) (h : u.Composable v) :
    Arrow.add u v h = ⟨u.tail, v.head⟩ := rfl
/-- The tail of a head-to-tail sum `Arrow.add u v h` is `u.tail`. -/
@[simp] theorem add_tail {P : Type*} (u v : Arrow P) (h : u.Composable v) :
    (Arrow.add u v h).tail = u.tail := rfl
/-- The head of a head-to-tail sum `Arrow.add u v h` is `v.head`. -/
@[simp] theorem add_head {P : Type*} (u v : Arrow P) (h : u.Composable v) :
    (Arrow.add u v h).head = v.head := rfl
/-- Adding `mkArrow A B` and `mkArrow B C` head-to-tail yields `mkArrow A C`. -/
@[simp] theorem add_mkArrow {P : Type*} (A B C : P) :
    Arrow.add (mkArrow A B) (mkArrow B C) rfl = mkArrow A C := rfl

/-- Partial `Option`-valued arrow addition returning `some ⟨u.tail, v.head⟩` when `u.head = v.tail`
and `none` otherwise. -/
noncomputable def Arrow.add? {P : Type*} (u v : Arrow P) : Option (Arrow P) := by
  classical
  exact if u.head = v.tail then some ⟨u.tail, v.head⟩ else none

/-- `u.add? v` evaluates to `some w` iff `u` and `v` are composable and `w = ⟨u.tail, v.head⟩`. -/
@[simp] theorem add?_eq_some_iff {P : Type*} (u v w : Arrow P) :
    u.add? v = some w ↔ u.Composable v ∧ w = ⟨u.tail, v.head⟩ := by
  classical
  unfold Arrow.add?
  split_ifs with h
  · simp [h, eq_comm]
  · simp [h]

/-- `u.add? v` evaluates to `none` iff `u` and `v` are not composable. -/
@[simp] theorem add?_eq_none_iff {P : Type*} (u v : Arrow P) :
    u.add? v = none ↔ ¬ u.Composable v := by
  classical
  unfold Arrow.add?
  split_ifs with h <;> simp [h]

/-- When `u` and `v` are composable, `u.add? v` agrees with `some (Arrow.add u v h)`. -/
theorem add?_of_composable {P : Type*} {u v : Arrow P} (h : u.Composable v) :
    u.add? v = some (Arrow.add u v h) := by rw [add?_eq_some_iff]; exact ⟨h, rfl⟩
/-- `Option`-valued addition on `mkArrow A B` and `mkArrow B C` yields `some (mkArrow A C)`. -/
@[simp] theorem add?_mkArrow_same {P : Type*} (A B C : P) :
    (mkArrow A B).add? (mkArrow B C) = some (mkArrow A C) :=
  add?_of_composable (u := mkArrow A B) (v := mkArrow B C) rfl

/-- Traversing a directed triangle `A → B → C → A` via arrow addition begins and ends at `A`. -/
theorem triangle_cycle_first {P : Type*} (A B C : P) :
    Arrow.add (Arrow.add (mkArrow A B) (mkArrow B C) rfl) (mkArrow C A) rfl = mkArrow A A := rfl
/-- Traversing a directed triangle `B → C → A → B` via arrow addition begins and ends at `B`. -/
theorem triangle_cycle_second {P : Type*} (A B C : P) :
    Arrow.add (Arrow.add (mkArrow B C) (mkArrow C A) rfl) (mkArrow A B) rfl = mkArrow B B := rfl
/-- Traversing a directed triangle `C → A → B → C` via arrow addition begins and ends at `C`. -/
theorem triangle_cycle_third {P : Type*} (A B C : P) :
    Arrow.add (Arrow.add (mkArrow C A) (mkArrow A B) rfl) (mkArrow B C) rfl = mkArrow C C := rfl
/-- Negating a composable sum reverses the order of summation and negates each summand. -/
theorem neg_add_Arrow {P : Type*} (u v : Arrow P) (h : u.Composable v) :
    -(Arrow.add u v h) = Arrow.add (-v) (-u) h.neg := rfl

/-! ### Arrow pre-inner product and zero-arrow orthogonality (Axiom 1, Proposition 6) -/

/-- A point type `P` equipped with a real-valued arrow pre-inner product satisfying positive
definiteness, symmetry, head-to-tail additivity, and left negation linearity. -/
class PreArrowSpace (P : Type*) where
  /-- The real-valued pre-inner product of two arrows over `P`. -/
  arrowInner : Arrow P → Arrow P → ℝ
  /-- Self pre-inner products are nonnegative. -/
  arrowInner_self_nonneg (u : Arrow P) : 0 ≤ arrowInner u u
  /-- The self pre-inner product of `mkArrow A B` vanishes if and only if `A = B`. -/
  arrowInner_self_eq_zero_iff (A B : P) : arrowInner (mkArrow A B) (mkArrow A B) = 0 ↔ A = B
  /-- Symmetry of the arrow pre-inner product. -/
  arrowInner_symm (u v : Arrow P) : arrowInner u v = arrowInner v u
  /-- Left additivity of the arrow pre-inner product under head-to-tail arrow addition. -/
  arrowInner_add_left (A B C L M : P) :
    arrowInner (Arrow.add (mkArrow A B) (mkArrow B C) rfl) (mkArrow L M) =
      arrowInner (mkArrow A B) (mkArrow L M) + arrowInner (mkArrow B C) (mkArrow L M)
  /-- Negating the first arrow negates the arrow pre-inner product. -/
  arrowInner_neg_left (u v : Arrow P) : arrowInner (-u) v = -arrowInner u v

export PreArrowSpace (arrowInner arrowInner_self_nonneg arrowInner_self_eq_zero_iff
  arrowInner_symm arrowInner_add_left arrowInner_neg_left)

attribute [local simp] arrowInner_neg_left

/-- Left negation rule expressed as multiplication by `-1`. -/
theorem arrowInner_neg_left_eq_neg_one_mul {P : Type*} [PreArrowSpace P] (u v : Arrow P) :
    arrowInner (-u) v = (-1 : ℝ) * arrowInner u v := by rw [arrowInner_neg_left, neg_one_mul]
/-- The self pre-inner product of an arrow vanishes if and only if its tail equals its head. -/
theorem arrowInner_self_eq_zero_iff' {P : Type*} [PreArrowSpace P] (u : Arrow P) :
    arrowInner u u = 0 ↔ u.tail = u.head := arrowInner_self_eq_zero_iff u.tail u.head

/-- The self pre-inner product of `mkArrow A B` is strictly positive iff `A ≠ B`. -/
theorem arrowInner_self_pos_iff {P : Type*} [PreArrowSpace P] (A B : P) :
    0 < arrowInner (mkArrow A B) (mkArrow A B) ↔ A ≠ B := by
  rw [lt_iff_le_and_ne, ne_comm, ne_eq, arrowInner_self_eq_zero_iff]
  exact ⟨fun h => h.2, fun h => ⟨arrowInner_self_nonneg _, h⟩⟩

/-- Left additivity of `arrowInner` for arbitrary composable arrows `u` and `v`. -/
theorem arrowInner_add_left_composable {P : Type*} [PreArrowSpace P] {u v : Arrow P}
    (h : u.Composable v) (w : Arrow P) :
    arrowInner (Arrow.add u v h) w = arrowInner u w + arrowInner v w := by
  rcases u with ⟨A, B⟩; rcases v with ⟨_, C⟩; rcases w with ⟨L, M⟩
  cases h; exact arrowInner_add_left A B C L M

/-- Right additivity of `arrowInner` under head-to-tail arrow addition on explicit endpoints. -/
theorem arrowInner_add_right {P : Type*} [PreArrowSpace P] (L M A B C : P) :
    arrowInner (mkArrow L M) (Arrow.add (mkArrow A B) (mkArrow B C) rfl) =
      arrowInner (mkArrow L M) (mkArrow A B) + arrowInner (mkArrow L M) (mkArrow B C) := by
  rw [arrowInner_symm, arrowInner_add_left, arrowInner_symm (mkArrow A B),
    arrowInner_symm (mkArrow B C)]

/-- Right additivity of `arrowInner` for arbitrary composable arrows `u` and `v`. -/
theorem arrowInner_add_right_composable {P : Type*} [PreArrowSpace P] (w : Arrow P)
    {u v : Arrow P} (h : u.Composable v) :
    arrowInner w (Arrow.add u v h) = arrowInner w u + arrowInner w v := by
  rw [arrowInner_symm, arrowInner_add_left_composable h, arrowInner_symm u, arrowInner_symm v]

/-- Bilinear expansion of `arrowInner` across composable sums in both arguments. -/
theorem arrowInner_add_add {P : Type*} [PreArrowSpace P] (A B C L M R : P) :
    arrowInner (Arrow.add (mkArrow A B) (mkArrow B C) rfl)
        (Arrow.add (mkArrow L M) (mkArrow M R) rfl) =
      arrowInner (mkArrow A B) (mkArrow L M) + arrowInner (mkArrow A B) (mkArrow M R) +
        arrowInner (mkArrow B C) (mkArrow L M) + arrowInner (mkArrow B C) (mkArrow M R) := by
  rw [arrowInner_add_left_composable (u := mkArrow A B) (v := mkArrow B C) rfl,
    arrowInner_add_right, arrowInner_add_right]
  ring

/-- Negating the second arrow negates the arrow pre-inner product. -/
@[simp] theorem arrowInner_neg_right {P : Type*} [PreArrowSpace P] (u v : Arrow P) :
    arrowInner u (-v) = -arrowInner u v := by
  rw [arrowInner_symm, arrowInner_neg_left, arrowInner_symm]
/-- Negating both arrows preserves the arrow pre-inner product. -/
theorem arrowInner_neg_neg {P : Type*} [PreArrowSpace P] (u v : Arrow P) :
    arrowInner (-u) (-v) = arrowInner u v := by simp

/-- Any degenerate arrow `mkArrow A A` has zero pre-inner product on the left with every arrow. -/
@[simp] theorem arrowInner_self_left {P : Type*} [PreArrowSpace P] (A : P) (v : Arrow P) :
    arrowInner (mkArrow A A) v = 0 := by
  rcases v with ⟨C, D⟩
  have h1 : mkArrow A A = Arrow.add (mkArrow A D) (mkArrow D A) rfl := rfl
  have h2 : (⟨C, D⟩ : Arrow P) = Arrow.add (mkArrow C A) (mkArrow A D) rfl := rfl
  rw [h1, h2, arrowInner_add_add, ← neg_mkArrow A D, arrowInner_neg_left, arrowInner_neg_left]
  ring

/-- Any degenerate arrow `mkArrow A A` has zero pre-inner product on the right with every arrow. -/
@[simp] theorem arrowInner_self_right {P : Type*} [PreArrowSpace P] (u : Arrow P) (A : P) :
    arrowInner u (mkArrow A A) = 0 := by rw [arrowInner_symm, arrowInner_self_left]

/-! ### Measure (length) of an arrow and negation invariance (Definition 7, Lemma 8, Lemma 12(2)) -/

/-- The measure (length) of an arrow `u`, defined as the square root of `arrowInner u u`. -/
noncomputable def arrowNorm {P : Type*} [PreArrowSpace P] (u : Arrow P) : ℝ :=
  Real.sqrt (arrowInner u u)
/-- Explicit definition of `arrowNorm` in terms of `Real.sqrt` and `arrowInner`. -/
theorem arrowNorm_def {P : Type*} [PreArrowSpace P] (u : Arrow P) :
    arrowNorm u = Real.sqrt (arrowInner u u) := rfl
/-- An arrow is a unit arrow when its measure equals `1`. -/
def IsUnitArrow {P : Type*} [PreArrowSpace P] (u : Arrow P) : Prop := arrowNorm u = 1
/-- Unfolding characterization of `IsUnitArrow`. -/
@[simp] theorem isUnitArrow_iff {P : Type*} [PreArrowSpace P] (u : Arrow P) :
    IsUnitArrow u ↔ arrowNorm u = 1 := Iff.rfl

/-- The measure of any arrow is nonnegative. -/
@[simp] theorem arrowNorm_nonneg {P : Type*} [PreArrowSpace P] (u : Arrow P) :
    0 ≤ arrowNorm u := Real.sqrt_nonneg _
/-- Squaring the measure of an arrow recovers its self pre-inner product. -/
@[simp] theorem arrowNorm_sq {P : Type*} [PreArrowSpace P] (u : Arrow P) :
    arrowNorm u ^ 2 = arrowInner u u := Real.sq_sqrt (arrowInner_self_nonneg u)
/-- Multiplying the measure of an arrow by itself recovers its self pre-inner product. -/
@[simp] theorem arrowNorm_mul_self {P : Type*} [PreArrowSpace P] (u : Arrow P) :
    arrowNorm u * arrowNorm u = arrowInner u u := Real.mul_self_sqrt (arrowInner_self_nonneg u)

/-- The measure of an arrow vanishes if and only if its tail equals its head. -/
theorem arrowNorm_eq_zero_iff {P : Type*} [PreArrowSpace P] (u : Arrow P) :
    arrowNorm u = 0 ↔ u.tail = u.head := by
  rw [arrowNorm_def, Real.sqrt_eq_zero (arrowInner_self_nonneg u), arrowInner_self_eq_zero_iff']
/-- The measure of `mkArrow A B` vanishes if and only if `A = B`. -/
@[simp] theorem arrowNorm_mkArrow_eq_zero_iff {P : Type*} [PreArrowSpace P] (A B : P) :
    arrowNorm (mkArrow A B) = 0 ↔ A = B := arrowNorm_eq_zero_iff (mkArrow A B)
/-- Every degenerate arrow `mkArrow A A` has measure zero. -/
@[simp] theorem arrowNorm_self {P : Type*} [PreArrowSpace P] (A : P) :
    arrowNorm (mkArrow A A) = 0 := (arrowNorm_mkArrow_eq_zero_iff A A).mpr rfl

/-- The measure of `mkArrow A B` is strictly positive if and only if `A ≠ B`. -/
theorem arrowNorm_pos_iff {P : Type*} [PreArrowSpace P] (A B : P) :
    0 < arrowNorm (mkArrow A B) ↔ A ≠ B := by
  rw [lt_iff_le_and_ne, ne_comm, ne_eq, arrowNorm_mkArrow_eq_zero_iff]
  exact ⟨fun h => h.2, fun h => ⟨arrowNorm_nonneg _, h⟩⟩
/-- The measure of `mkArrow A B` is nonzero if and only if `A ≠ B`. -/
theorem arrowNorm_ne_zero_iff {P : Type*} [PreArrowSpace P] (A B : P) :
    arrowNorm (mkArrow A B) ≠ 0 ↔ A ≠ B := (arrowNorm_mkArrow_eq_zero_iff A B).not
/-- The measure of an arrow `u` is nonzero if and only if `u.tail ≠ u.head`. -/
theorem arrowNorm_ne_zero_iff_ne {P : Type*} [PreArrowSpace P] (u : Arrow P) :
    arrowNorm u ≠ 0 ↔ u.tail ≠ u.head := (arrowNorm_eq_zero_iff u).not

/-- Negating an arrow preserves its measure. -/
@[simp] theorem arrowNorm_neg {P : Type*} [PreArrowSpace P] (u : Arrow P) :
    arrowNorm (-u) = arrowNorm u := by rw [arrowNorm_def, arrowNorm_def, arrowInner_neg_neg]
/-- Reversing the endpoints of `mkArrow A B` preserves its measure. -/
theorem arrowNorm_swap {P : Type*} [PreArrowSpace P] (A B : P) :
    arrowNorm (mkArrow A B) = arrowNorm (mkArrow B A) := by rw [← neg_mkArrow A B, arrowNorm_neg]

/-! ### Scalar multiplication, direction relations, and injectivity (Defs 9–10, Axiom 2, Thm 13) -/

/-- An arrow space equipped with real scalar multiplication fixing the tail, collapsing trivial and
zero-scaled arrows to degenerate arrows, and satisfying left scalar linearity in `arrowInner`. -/
class ScalarArrowSpace (P : Type*) extends PreArrowSpace P, SMul ℝ (Arrow P) where
  /-- Scalar multiplication preserves the tail of every arrow. -/
  smul_tail (t : ℝ) (u : Arrow P) : (t • u).tail = u.tail
  /-- Scaling a degenerate arrow yields the same degenerate arrow at its tail. -/
  smul_of_tail_eq_head (t : ℝ) {u : Arrow P} (h : u.tail = u.head) :
    t • u = mkArrow u.tail u.tail
  /-- Scaling any arrow by `0` collapses it to the degenerate arrow at its tail. -/
  zero_smul_arrow (u : Arrow P) : (0 : ℝ) • u = mkArrow u.tail u.tail
  /-- Left linearity of `arrowInner` with respect to real scalar multiplication. -/
  arrowInner_smul_left (t : ℝ) (u v : Arrow P) : arrowInner (t • u) v = t * arrowInner u v

export ScalarArrowSpace (smul_tail smul_of_tail_eq_head zero_smul_arrow arrowInner_smul_left)

attribute [local simp] arrowInner_smul_left

/-- Scalar multiplication leaves the tail of an arrow unchanged. -/
@[simp] theorem smul_tail_eq {P : Type*} [ScalarArrowSpace P] (t : ℝ) (u : Arrow P) :
    (t • u).tail = u.tail := smul_tail t u
/-- Scaling the degenerate arrow `mkArrow A A` by any real scalar returns `mkArrow A A`. -/
@[simp] theorem smul_mkArrow_self {P : Type*} [ScalarArrowSpace P] (t : ℝ) (A : P) :
    t • mkArrow A A = mkArrow A A := smul_of_tail_eq_head t rfl
/-- Scaling `mkArrow A B` by `0` collapses it to `mkArrow A A`. -/
@[simp] theorem zero_smul_mkArrow {P : Type*} [ScalarArrowSpace P] (A B : P) :
    (0 : ℝ) • mkArrow A B = mkArrow A A := zero_smul_arrow (mkArrow A B)
/-- Any scalar multiple `t • mkArrow A B` has tail `A` and head `(t • mkArrow A B).head`. -/
theorem smul_eq_mkArrow_head {P : Type*} [ScalarArrowSpace P] (t : ℝ) (A B : P) :
    t • mkArrow A B = mkArrow A (t • mkArrow A B).head := by ext <;> simp

/-- Right linearity of `arrowInner` with respect to real scalar multiplication. -/
@[simp] theorem arrowInner_smul_right {P : Type*} [ScalarArrowSpace P] (u : Arrow P) (s : ℝ)
    (v : Arrow P) : arrowInner u (s • v) = s * arrowInner u v := by
  rw [arrowInner_symm, arrowInner_smul_left, arrowInner_symm]
/-- Bilinear scaling rule for `arrowInner` in both arrow arguments simultaneously. -/
theorem arrowInner_smul_smul {P : Type*} [ScalarArrowSpace P] (t s : ℝ) (u v : Arrow P) :
    arrowInner (t • u) (s • v) = t * s * arrowInner u v := by
  rw [arrowInner_smul_left, arrowInner_smul_right, mul_assoc]

/-- The measure of a scalar multiple `t • u` equals `|t| * arrowNorm u`. -/
@[simp] theorem arrowNorm_smul {P : Type*} [ScalarArrowSpace P] (t : ℝ) (u : Arrow P) :
    arrowNorm (t • u) = |t| * arrowNorm u := by
  rw [arrowNorm_def, arrowNorm_def, arrowInner_smul_smul, ← sq, Real.sqrt_mul (sq_nonneg t),
    Real.sqrt_sq_eq_abs]

/-- For `0 < t`, the pre-inner product of `u` with `t • u` equals the product of their measures. -/
theorem arrowInner_smul_self_pos {P : Type*} [ScalarArrowSpace P] {t : ℝ} (u : Arrow P)
    (ht : 0 < t) : arrowInner u (t • u) = arrowNorm u * arrowNorm (t • u) := by
  rw [arrowInner_smul_right, arrowNorm_smul, abs_of_pos ht, ← arrowNorm_mul_self u]; ring
/-- For `t < 0`, `arrowInner u (t • u)` is the negative product of the arrow measures. -/
theorem arrowInner_smul_self_neg {P : Type*} [ScalarArrowSpace P] {t : ℝ} (u : Arrow P)
    (ht : t < 0) : arrowInner u (t • u) = -(arrowNorm u * arrowNorm (t • u)) := by
  rw [arrowInner_smul_right, arrowNorm_smul, abs_of_neg ht, ← arrowNorm_mul_self u]; ring

/-- For `A ≠ B`, the head of `t • mkArrow A B` coincides with the tail `A` iff `t = 0`. -/
@[simp] theorem smul_head_eq_tail_iff {P : Type*} [ScalarArrowSpace P] {t : ℝ} {A B : P}
    (hAB : A ≠ B) : (t • mkArrow A B).head = A ↔ t = 0 := by
  have hnorm : arrowNorm (mkArrow A B) ≠ 0 := (arrowNorm_ne_zero_iff A B).mpr hAB
  calc
    (t • mkArrow A B).head = A
      ↔ (t • mkArrow A B).tail = (t • mkArrow A B).head := by
        rw [smul_tail_eq, mkArrow_tail, eq_comm]
    _ ↔ arrowNorm (t • mkArrow A B) = 0 := (arrowNorm_eq_zero_iff _).symm
    _ ↔ |t| * arrowNorm (mkArrow A B) = 0 := by rw [arrowNorm_smul]
    _ ↔ t = 0 := by simp [hnorm]

/-- Unit normalization of an arrow `u` obtained by scaling `u` by `(arrowNorm u)⁻¹`. -/
noncomputable def normalizeArrow {P : Type*} [ScalarArrowSpace P] (u : Arrow P) : Arrow P :=
  (arrowNorm u)⁻¹ • u
/-- Explicit definition of `normalizeArrow`. -/
theorem normalizeArrow_def {P : Type*} [ScalarArrowSpace P] (u : Arrow P) :
    normalizeArrow u = (arrowNorm u)⁻¹ • u := rfl
/-- Normalization preserves the tail of an arrow. -/
@[simp] theorem normalizeArrow_tail {P : Type*} [ScalarArrowSpace P] (u : Arrow P) :
    (normalizeArrow u).tail = u.tail := smul_tail _ u

/-- Normalizing any non-degenerate arrow produces an arrow of unit measure. -/
theorem arrowNorm_normalizeArrow {P : Type*} [ScalarArrowSpace P] {u : Arrow P}
    (hu : u.tail ≠ u.head) : arrowNorm (normalizeArrow u) = 1 := by
  rw [normalizeArrow_def, arrowNorm_smul, abs_inv, abs_of_nonneg (arrowNorm_nonneg u),
    inv_mul_cancel₀ ((arrowNorm_ne_zero_iff_ne u).mpr hu)]

/-- Pre-inner product of two normalized arrows expressed as the normalized inner-product ratio. -/
theorem arrowInner_normalizeArrow {P : Type*} [ScalarArrowSpace P] (u v : Arrow P) :
    arrowInner (normalizeArrow u) (normalizeArrow v) =
      arrowInner u v / (arrowNorm u * arrowNorm v) := by
  rw [normalizeArrow_def, normalizeArrow_def, arrowInner_smul_smul, div_eq_mul_inv, mul_inv]; ring

/-- Two non-degenerate arrows `u` and `v` have the same direction when the pre-inner product of
their unit normalizations equals `1`. -/
def SameDirection {P : Type*} [ScalarArrowSpace P] (u v : Arrow P) : Prop :=
  u.tail ≠ u.head ∧ v.tail ≠ v.head ∧ arrowInner (normalizeArrow u) (normalizeArrow v) = 1
/-- Explicit definition of `SameDirection`. -/
theorem sameDirection_def {P : Type*} [ScalarArrowSpace P] (u v : Arrow P) :
    SameDirection u v ↔
      u.tail ≠ u.head ∧ v.tail ≠ v.head ∧ arrowInner (normalizeArrow u) (normalizeArrow v) = 1 :=
  Iff.rfl
/-- Characterization of `SameDirection` via the normalized inner-product ratio equaling `1`. -/
theorem sameDirection_iff_div_eq_one {P : Type*} [ScalarArrowSpace P] (u v : Arrow P) :
    SameDirection u v ↔
      u.tail ≠ u.head ∧ v.tail ≠ v.head ∧ arrowInner u v / (arrowNorm u * arrowNorm v) = 1 := by
  rw [sameDirection_def, arrowInner_normalizeArrow]

/-- Characterization of `SameDirection` via `arrowInner u v = arrowNorm u * arrowNorm v`. -/
theorem sameDirection_iff_inner_eq {P : Type*} [ScalarArrowSpace P] (u v : Arrow P) :
    SameDirection u v ↔
      u.tail ≠ u.head ∧ v.tail ≠ v.head ∧ arrowInner u v = arrowNorm u * arrowNorm v := by
  rw [sameDirection_iff_div_eq_one]
  refine and_congr_right fun hu => and_congr_right fun hv => ?_
  have hprod : arrowNorm u * arrowNorm v ≠ 0 :=
    mul_ne_zero ((arrowNorm_ne_zero_iff_ne u).mpr hu) ((arrowNorm_ne_zero_iff_ne v).mpr hv)
  exact div_eq_one_iff_eq hprod

/-- Two non-degenerate arrows `u` and `v` have opposite direction when the pre-inner product of
their unit normalizations equals `-1`. -/
def OppositeDirection {P : Type*} [ScalarArrowSpace P] (u v : Arrow P) : Prop :=
  u.tail ≠ u.head ∧ v.tail ≠ v.head ∧ arrowInner (normalizeArrow u) (normalizeArrow v) = -1
/-- Explicit definition of `OppositeDirection`. -/
theorem oppositeDirection_def {P : Type*} [ScalarArrowSpace P] (u v : Arrow P) :
    OppositeDirection u v ↔
      u.tail ≠ u.head ∧ v.tail ≠ v.head ∧ arrowInner (normalizeArrow u) (normalizeArrow v) = -1 :=
  Iff.rfl
/-- Characterization of `OppositeDirection` via the normalized inner-product ratio equaling `-1`. -/
theorem oppositeDirection_iff_div_eq_neg_one {P : Type*} [ScalarArrowSpace P] (u v : Arrow P) :
    OppositeDirection u v ↔
      u.tail ≠ u.head ∧ v.tail ≠ v.head ∧ arrowInner u v / (arrowNorm u * arrowNorm v) = -1 := by
  rw [oppositeDirection_def, arrowInner_normalizeArrow]

/-- Characterization of `OppositeDirection` via `arrowInner u v = -(arrowNorm u * arrowNorm v)`. -/
theorem oppositeDirection_iff_inner_eq {P : Type*} [ScalarArrowSpace P] (u v : Arrow P) :
    OppositeDirection u v ↔
      u.tail ≠ u.head ∧ v.tail ≠ v.head ∧ arrowInner u v = -(arrowNorm u * arrowNorm v) := by
  rw [oppositeDirection_iff_div_eq_neg_one]
  refine and_congr_right fun hu => and_congr_right fun hv => ?_
  have hprod : arrowNorm u * arrowNorm v ≠ 0 :=
    mul_ne_zero ((arrowNorm_ne_zero_iff_ne u).mpr hu) ((arrowNorm_ne_zero_iff_ne v).mpr hv)
  rw [div_eq_iff hprod, neg_one_mul]

/-- Two arrows `u` and `v` are perpendicular when their arrow pre-inner product vanishes. -/
def ArePerpendicular {P : Type*} [PreArrowSpace P] (u v : Arrow P) : Prop := arrowInner u v = 0
/-- Unfolding characterization of `ArePerpendicular`. -/
@[simp] theorem arePerpendicular_iff {P : Type*} [PreArrowSpace P] (u v : Arrow P) :
    ArePerpendicular u v ↔ arrowInner u v = 0 := Iff.rfl

/-- Scalar multiplication on a non-degenerate arrow `mkArrow A B` (`A ≠ B`) is injective in the
real scalar. -/
theorem eq_of_smul_eq_smul {P : Type*} [ScalarArrowSpace P] {A B : P} (hAB : A ≠ B) {a b : ℝ}
    (h : a • mkArrow A B = b • mkArrow A B) : a = b := by
  by_cases ha : a = 0
  · subst ha; rw [zero_smul_mkArrow] at h
    have hb : (b • mkArrow A B).head = A := by rw [← h, mkArrow_head]
    exact ((smul_head_eq_tail_iff hAB).mp hb).symm
  · have hnorm_ne : arrowNorm (mkArrow A B) ^ 2 ≠ 0 :=
      pow_ne_zero 2 ((arrowNorm_ne_zero_iff A B).mpr hAB)
    have hsq : a ^ 2 * arrowNorm (mkArrow A B) ^ 2 = a * b * arrowNorm (mkArrow A B) ^ 2 := calc
      a ^ 2 * arrowNorm (mkArrow A B) ^ 2
        = (|a| * arrowNorm (mkArrow A B)) ^ 2 := by rw [mul_pow, sq_abs]
      _ = arrowNorm (a • mkArrow A B) ^ 2 := by rw [arrowNorm_smul]
      _ = arrowInner (a • mkArrow A B) (a • mkArrow A B) := arrowNorm_sq _
      _ = arrowInner (a • mkArrow A B) (b • mkArrow A B) := by rw [← h]
      _ = a * b * arrowInner (mkArrow A B) (mkArrow A B) := arrowInner_smul_smul a b _ _
      _ = a * b * arrowNorm (mkArrow A B) ^ 2 := by rw [arrowNorm_sq]
    have hab : a * a = a * b := by rw [← sq]; exact mul_right_cancel₀ hnorm_ne hsq
    exact mul_left_cancel₀ ha hab

/-! ### Canonical realization on any real inner product space -/

/-- Canonical `PreArrowSpace` structure on any real inner product space `E` via displacement
vectors `u.head - u.tail`. -/
noncomputable instance instPreArrowSpaceOfInner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : PreArrowSpace E where
  arrowInner u v := inner ℝ (u.head - u.tail) (v.head - v.tail)
  arrowInner_self_nonneg _ := real_inner_self_nonneg
  arrowInner_self_eq_zero_iff A B := by
    rw [inner_self_eq_zero, mkArrow_head, mkArrow_tail, sub_eq_zero, eq_comm]
  arrowInner_symm _ _ := real_inner_comm _ _
  arrowInner_add_left A B C L M := by
    change inner ℝ (C - A) (M - L) = inner ℝ (B - A) (M - L) + inner ℝ (C - B) (M - L)
    rw [← inner_add_left, add_comm (B - A), sub_add_sub_cancel]
  arrowInner_neg_left u v := by
    change inner ℝ (u.tail - u.head) (v.head - v.tail) =
      -inner ℝ (u.head - u.tail) (v.head - v.tail)
    rw [← neg_sub u.head u.tail, inner_neg_left]

/-- Canonical `ScalarArrowSpace` structure on any real inner product space `E`, scaling an arrow by
scaling its displacement from its fixed tail. -/
noncomputable instance instScalarArrowSpaceOfInner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : ScalarArrowSpace E where
  smul t u := ⟨u.tail, u.tail + t • (u.head - u.tail)⟩
  smul_tail _ _ := rfl
  smul_of_tail_eq_head t {u} h := by
    ext
    · rfl
    · change u.tail + t • (u.head - u.tail) = u.tail
      simp [sub_eq_zero.mpr h.symm]
  zero_smul_arrow u := by
    ext
    · rfl
    · change u.tail + (0 : ℝ) • (u.head - u.tail) = u.tail
      simp
  arrowInner_smul_left t u v := by
    change inner ℝ ((u.tail + t • (u.head - u.tail)) - u.tail) (v.head - v.tail) =
      t * inner ℝ (u.head - u.tail) (v.head - v.tail)
    rw [add_sub_cancel_left, real_inner_smul_left]

/-- Evaluation of `arrowInner` in the canonical real inner-product-space model. -/
@[simp] theorem innerModel_arrowInner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : Arrow E) : arrowInner u v = inner ℝ (u.head - u.tail) (v.head - v.tail) := rfl
/-- Evaluation of `arrowNorm` on `mkArrow A B` in the canonical real inner-product-space model. -/
@[simp] theorem innerModel_arrowNorm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A B : E) : arrowNorm (mkArrow A B) = ‖B - A‖ := by
  rw [arrowNorm_def]; exact (norm_eq_sqrt_real_inner (B - A)).symm
/-- Evaluation of real scalar multiplication on `mkArrow A B` in the canonical real
inner-product-space model. -/
@[simp] theorem innerModel_smul_mkArrow {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (t : ℝ) (A B : E) : t • mkArrow A B = mkArrow A (A + t • (B - A)) := rfl

end Papers.arxiv_2201_09991
end
