module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Lyubimtsev, Askar Tuganbaev,
   "Centrally Essential Semirings", arXiv:2204.10503, https://arxiv.org/abs/2204.10503. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Semiring.CentrallyEssential.Basic
public import PaperLib.Algebra.Semimodule.Boolean
public import Mathlib.Algebra.Group.IsCommutative
public import Mathlib.Algebra.GroupWithZero.Basic
public import Mathlib.Algebra.Ring.Subsemiring.Basic
public import Mathlib.Data.Finset.NAry
public import Mathlib.Data.Fintype.Powerset

/-!
# Five-Element Semigroup and Its Subset Semiring

This file formalizes the five-element non-commutative monoid with zero `FiveSemigroup` and its
32-element subset semiring `SubsetSemiring`, providing a concrete non-commutative centrally
essential semiring that is additively and multiplicatively idempotent, zero-sum-free, reduced
(has no nonzero nilpotent elements), and admits non-central idempotents.

## Main declarations

* `Papers.arxiv_2204_10503.FiveSemigroup`: the 5-element monoid with zero $\{0, 1, a, b, c\}$.
* `Papers.arxiv_2204_10503.SubsetSemiring`: the 32-element semiring of subsets under union and
  elementwise product.
* `Papers.arxiv_2204_10503.SubsetSemiring.subsetSemiring_isZeroSumFree`,
  `Papers.arxiv_2204_10503.SubsetSemiring.subsetSemiring_add_idem`,
  `Papers.arxiv_2204_10503.SubsetSemiring.subsetSemiring_mul_idem`,
  `Papers.arxiv_2204_10503.SubsetSemiring.subsetSemiring_isReduced`: idempotence,
  zero-sum-freeness, and absence of nonzero nilpotents.
* `Papers.arxiv_2204_10503.SubsetSemiring.mem_center_subsetSemiring_iff`,
  `Papers.arxiv_2204_10503.SubsetSemiring.center_subsetSemiring_card`,
  `Papers.arxiv_2204_10503.SubsetSemiring.forall_ne_zero_mul_cSingleton`,
  `Papers.arxiv_2204_10503.SubsetSemiring.subsetSemiring_centrallyEssential`: explicit description
  of the 8-element center and proof that `SubsetSemiring` is non-commutative and centrally
  essential.
* `Papers.arxiv_2204_10503.SubsetSemiring.subsetSemiring_exists_noncentral_idempotent`,
  `Papers.arxiv_2204_10503.SubsetSemiring.not_isCancelAdd_subsetSemiring`,
  `Papers.arxiv_2204_10503.SubsetSemiring.not_isSemisubtractive_subsetSemiring`,
  `Papers.arxiv_2204_10503.SubsetSemiring.not_isChermnykhReduced_subsetSemiring`: failure of
  centrality of idempotents, additive cancellativity, semisubtractivity, and Chermnykh-reducedness,
  alongside `Semiring.IsCentrallyEssential SubsetSemiring` and
  `Semiring.IsSemiprimeSemiring SubsetSemiring`.

## Source correspondence

* `main.tex`:
  * Example 1.1: `FiveSemigroup`, `SubsetSemiring`, `SubsetSemiring.subsetSemiring_card`,
    `SubsetSemiring.subsetSemiring_isZeroSumFree`, `SubsetSemiring.subsetSemiring_add_idem`,
    `SubsetSemiring.subsetSemiring_mul_idem`, `SubsetSemiring.mem_center_subsetSemiring_iff`,
    `SubsetSemiring.center_filter_eq_explicit`, `SubsetSemiring.forall_ne_zero_mul_cSingleton`,
    `SubsetSemiring.subsetSemiring_centrallyEssential`,
    `SubsetSemiring.subsetSemiring_not_commutative`.
  * Remark 2.2 and Section 2 (non-central idempotents):
    `SubsetSemiring.subsetSemiring_isReduced`,
    `SubsetSemiring.subsetSemiring_no_nonzero_nilpotent_subset`,
    `SubsetSemiring.not_isCancelAdd_subsetSemiring`,
    `SubsetSemiring.not_isSemisubtractive_subsetSemiring`,
    `SubsetSemiring.not_isChermnykhReduced_subsetSemiring`,
    `SubsetSemiring.subsetSemiring_exists_noncentral_idempotent`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_10503

open Semiring

/-! ### The Five-Element Monoid With Zero -/

/-- The five-element monoid with zero $\{0, 1, a, b, c\}$ used to construct the subset semiring
counterexample. -/
inductive FiveSemigroup : Type
  | zero
  | one
  | a
  | b
  | c
  deriving DecidableEq, Repr

attribute [nolint defsWithUnderscore]
  instDecidableEqFiveSemigroup
  instReprFiveSemigroup
  instReprFiveSemigroup.repr

namespace FiveSemigroup

/-- Zero element of `FiveSemigroup`. -/
@[nolint defsWithUnderscore]
instance : Zero FiveSemigroup := ⟨.zero⟩
/-- Identity element of `FiveSemigroup`. -/
@[nolint defsWithUnderscore]
instance : One FiveSemigroup := ⟨.one⟩

/-- Binary multiplication on `FiveSemigroup`. -/
@[nolint defsWithUnderscore]
def mul : FiveSemigroup → FiveSemigroup → FiveSemigroup
  | .zero, _ => .zero
  | _, .zero => .zero
  | .one, y => y
  | x, .one => x
  | .a, .a => .a
  | .a, .b => .a
  | .a, .c => .c
  | .b, .a => .b
  | .b, .b => .b
  | .b, .c => .c
  | .c, .a => .c
  | .c, .b => .c
  | .c, .c => .c

/-- Multiplication operation on `FiveSemigroup`. -/
@[nolint defsWithUnderscore]
instance : Mul FiveSemigroup := ⟨mul⟩

/-- Zero literal `.zero` in `FiveSemigroup`. -/
@[simp] theorem zero_def : (0 : FiveSemigroup) = .zero := rfl
/-- Identity literal `.one` in `FiveSemigroup`. -/
@[simp] theorem one_def : (1 : FiveSemigroup) = .one := rfl

/-- Unfolds `*` on `FiveSemigroup` to `FiveSemigroup.mul`. -/
theorem mul_def (x y : FiveSemigroup) : x * y = mul x y := rfl

/-- Finite enumeration of `FiveSemigroup`. -/
@[nolint defsWithUnderscore]
instance : Fintype FiveSemigroup :=
  ⟨{.zero, .one, .a, .b, .c}, fun x ↦ by cases x <;> decide⟩

/-- `FiveSemigroup` is nontrivial (`0 ≠ 1`). -/
instance : Nontrivial FiveSemigroup :=
  ⟨⟨.zero, .one, by decide⟩⟩

/-- `FiveSemigroup` has cardinality `5`. -/
@[simp]
theorem card_eq_five : Fintype.card FiveSemigroup = 5 := rfl

/-- Monoid-with-zero structure on `FiveSemigroup`. -/
@[nolint defsWithUnderscore]
instance : MonoidWithZero FiveSemigroup where
  mul := (· * ·)
  mul_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl
  one := 1
  one_mul x := by cases x <;> rfl
  mul_one x := by cases x <;> rfl
  zero := 0
  zero_mul x := by cases x <;> rfl
  mul_zero x := by cases x <;> rfl

/-- Every element of `FiveSemigroup` is multiplicatively idempotent. -/
@[simp]
theorem mul_idem (x : FiveSemigroup) : x * x = x := by
  cases x <;> rfl

/-- Every product `x * y` in `FiveSemigroup` equals either `x` or `y`. -/
theorem mul_eq_left_or_right (x y : FiveSemigroup) : x * y = x ∨ x * y = y := by
  cases x <;> cases y <;> simp [mul_def, mul]

/-- Multiplying on the right by `.c` in `FiveSemigroup` yields either `.zero` or `.c`. -/
theorem mul_c (x : FiveSemigroup) : x * .c = .zero ∨ x * .c = .c := by
  cases x <;> simp [mul_def, mul]

/-- An element of `FiveSemigroup` commutes with every element if and only if it is `.zero`, `.one`,
or `.c`. -/
theorem central_iff (x : FiveSemigroup) :
    (∀ y : FiveSemigroup, y * x = x * y) ↔ x = .zero ∨ x = .one ∨ x = .c := by
  constructor
  · intro hx
    cases x with
    | zero => exact Or.inl rfl
    | one => exact Or.inr (Or.inl rfl)
    | a =>
      have h := hx .b
      cases h
    | b =>
      have h := hx .a
      cases h
    | c => exact Or.inr (Or.inr rfl)
  · intro hx y
    rcases hx with rfl | rfl | rfl
    · cases y <;> rfl
    · cases y <;> rfl
    · cases y <;> rfl

/-- Multiplication in `FiveSemigroup` is not commutative (`a * b ≠ b * a`). -/
theorem not_commutative : (FiveSemigroup.a : FiveSemigroup) * .b ≠ .b * .a := by
  decide

end FiveSemigroup

/-! ### The 32-Element Subset Semiring -/

/-- The semiring of subsets of `FiveSemigroup`, with addition given by union and multiplication
given by elementwise product. -/
@[ext]
structure SubsetSemiring : Type where
  /-- The underlying finite subset of `FiveSemigroup`. -/
  carrier : Finset FiveSemigroup
  deriving DecidableEq

attribute [nolint defsWithUnderscore]
  instDecidableEqSubsetSemiring
  instDecidableEqSubsetSemiring.decEq
  SubsetSemiring.carrier

namespace SubsetSemiring

/-- Equivalence between `SubsetSemiring` and `Finset FiveSemigroup`. -/
@[nolint defsWithUnderscore]
def equivFinset : SubsetSemiring ≃ Finset FiveSemigroup where
  toFun := SubsetSemiring.carrier
  invFun := SubsetSemiring.mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- Finite enumeration of `SubsetSemiring` via `Finset FiveSemigroup`. -/
@[nolint defsWithUnderscore]
instance : Fintype SubsetSemiring :=
  Fintype.ofEquiv (Finset FiveSemigroup) equivFinset.symm

/-- Zero element `∅` of `SubsetSemiring`. -/
@[nolint defsWithUnderscore]
instance : Zero SubsetSemiring := ⟨⟨∅⟩⟩
/-- Identity element `{1}` of `SubsetSemiring`. -/
@[nolint defsWithUnderscore]
instance : One SubsetSemiring := ⟨⟨{.one}⟩⟩
/-- Addition on `SubsetSemiring` given by set union. -/
@[nolint defsWithUnderscore]
instance : Add SubsetSemiring := ⟨fun A B ↦ ⟨A.carrier ∪ B.carrier⟩⟩
/-- Multiplication on `SubsetSemiring` given by elementwise subset product. -/
@[nolint defsWithUnderscore]
instance : Mul SubsetSemiring := ⟨fun A B ↦ ⟨Finset.image₂ (· * ·) A.carrier B.carrier⟩⟩

/-- Underlying carrier of `0 : SubsetSemiring`. -/
@[simp] theorem zero_carrier : (0 : SubsetSemiring).carrier = ∅ := rfl
/-- Underlying carrier of `1 : SubsetSemiring`. -/
@[simp] theorem one_carrier : (1 : SubsetSemiring).carrier = {.one} := rfl
/-- Underlying carrier of `A + B` in `SubsetSemiring`. -/
@[simp] theorem add_carrier (A B : SubsetSemiring) :
    (A + B).carrier = A.carrier ∪ B.carrier := rfl
/-- Underlying carrier of `A * B` in `SubsetSemiring`. -/
@[simp] theorem mul_carrier (A B : SubsetSemiring) :
    (A * B).carrier = Finset.image₂ (· * ·) A.carrier B.carrier := rfl

/-- `SubsetSemiring` is nontrivial (`∅ ≠ {1}`). -/
instance : Nontrivial SubsetSemiring :=
  ⟨⟨0, 1, by decide⟩⟩

/-- Unital semiring structure on `SubsetSemiring`. -/
@[nolint defsWithUnderscore]
instance : Semiring SubsetSemiring where
  add := (· + ·)
  add_assoc A B C := by ext x; simp [Finset.union_assoc]
  zero := 0
  zero_add A := by ext x; simp
  add_zero A := by ext x; simp
  nsmul := nsmulRec
  add_comm A B := by ext x; simp [Finset.union_comm]
  mul := (· * ·)
  left_distrib A B C := by
    ext x
    simp [Finset.image₂_union_right]
  right_distrib A B C := by
    ext x
    simp [Finset.image₂_union_left]
  zero_mul A := by ext x; simp
  mul_zero A := by ext x; simp
  mul_assoc A B C := by
    ext x
    simp only [mul_carrier]
    rw [Finset.image₂_assoc mul_assoc]
  one := 1
  one_mul A := by
    ext x
    simp [Finset.image₂_singleton_left, ← FiveSemigroup.one_def]
  mul_one A := by
    ext x
    simp [Finset.image₂_singleton_right, ← FiveSemigroup.one_def]
  npow := npowRec

/-- `SubsetSemiring` has cardinality $2^5 = 32$. -/
theorem subsetSemiring_card : Fintype.card SubsetSemiring = 32 := by
  rw [Fintype.card_congr equivFinset, Fintype.card_finset, FiveSemigroup.card_eq_five]
  decide

/-- Every element of `SubsetSemiring` is additively idempotent. -/
@[simp]
theorem subsetSemiring_add_idem (A : SubsetSemiring) : A + A = A := by
  ext x
  simp

/-- `SubsetSemiring` is zero-sum-free: `A + B = 0` forces `A = 0` and `B = 0`. -/
theorem subsetSemiring_isZeroSumFree : IsZeroSumFree SubsetSemiring :=
  IsZeroSumFree.of_add_idem subsetSemiring_add_idem

/-- `IsZeroSumFree` instance for `SubsetSemiring`. -/
instance : IsZeroSumFree SubsetSemiring := subsetSemiring_isZeroSumFree

/-- Every element of `SubsetSemiring` is multiplicatively idempotent. -/
@[simp]
theorem subsetSemiring_mul_idem (A : SubsetSemiring) : A * A = A := by
  ext x
  simp only [mul_carrier, Finset.mem_image₂]
  constructor
  · rintro ⟨u, hu, v, hv, rfl⟩
    rcases FiveSemigroup.mul_eq_left_or_right u v with h | h <;> rwa [h]
  · intro hx
    exact ⟨x, hx, x, hx, FiveSemigroup.mul_idem x⟩

/-- Positive powers in `SubsetSemiring` are the identity map. -/
theorem subsetSemiring_pow_eq_self (A : SubsetSemiring) {n : ℕ} (hn : n ≠ 0) : A ^ n = A := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih (Nat.succ_ne_zero k), subsetSemiring_mul_idem]

/-- `SubsetSemiring` has no nonzero nilpotent elements. -/
theorem subsetSemiring_eq_zero_of_pow_eq_zero (A : SubsetSemiring) {n : ℕ} (h : A ^ n = 0) :
    A = 0 := by
  by_cases hn : n = 0
  · subst hn
    simp only [pow_zero] at h
    exact absurd h one_ne_zero
  · rwa [subsetSemiring_pow_eq_self A hn] at h

/-- `SubsetSemiring` is reduced in the sense of having no nonzero nilpotent elements. -/
theorem subsetSemiring_isReduced : IsReduced SubsetSemiring where
  eq_zero A hA := by
    obtain ⟨n, hn⟩ := hA
    exact subsetSemiring_eq_zero_of_pow_eq_zero A hn

/-- `IsReduced` instance for `SubsetSemiring`. -/
instance : IsReduced SubsetSemiring := subsetSemiring_isReduced

/-- `SubsetSemiring` is not commutative. -/
theorem subsetSemiring_not_commutative : ∃ A B : SubsetSemiring, A * B ≠ B * A := by
  refine ⟨⟨{.a}⟩, ⟨{.b}⟩, ?_⟩
  decide

/-- `SubsetSemiring` does not satisfy `IsMulCommutative`. -/
theorem not_isMulCommutative_subsetSemiring : ¬ IsMulCommutative SubsetSemiring := by
  intro h
  obtain ⟨A, B, hAB⟩ := subsetSemiring_not_commutative
  exact hAB (h.is_comm.comm A B)

/-! ### Center and Central Essentiality -/

/-- The singleton $\{c\}$ in `SubsetSemiring`. -/
@[expose, nolint defsWithUnderscore] def cSingleton : SubsetSemiring := ⟨{.c}⟩

/-- Underlying carrier of `cSingleton`. -/
@[simp]
theorem cSingleton_carrier : cSingleton.carrier = {.c} := rfl

/-- The singleton $\{c\}$ is nonzero. -/
theorem cSingleton_ne_zero : cSingleton ≠ 0 := by
  decide

/-- Characterization of the center of `SubsetSemiring`: an element belongs to the center if and
only if its carrier is a subset of $\{0, 1, c\}$. -/
theorem mem_center_subsetSemiring_iff (A : SubsetSemiring) :
    A ∈ Subsemiring.center SubsetSemiring ↔
      A.carrier ⊆ {FiveSemigroup.zero, FiveSemigroup.one, FiveSemigroup.c} := by
  rw [Subsemiring.mem_center_iff]
  constructor
  · intro hA x hx
    have hab : (⟨{.b}⟩ * A).carrier = (A * ⟨{.b}⟩).carrier := congrArg carrier (hA ⟨{.b}⟩)
    have haa : (⟨{.a}⟩ * A).carrier = (A * ⟨{.a}⟩).carrier := congrArg carrier (hA ⟨{.a}⟩)
    cases x with
    | zero => simp
    | one => simp
    | c => simp
    | a =>
      have hmem : FiveSemigroup.a ∈ (A * ⟨{.b}⟩).carrier := by
        simp only [mul_carrier, Finset.mem_image₂, Finset.mem_singleton]
        exact ⟨.a, hx, .b, rfl, rfl⟩
      rw [← hab] at hmem
      simp only [mul_carrier, Finset.mem_image₂, Finset.mem_singleton] at hmem
      obtain ⟨_, rfl, y, _, hy⟩ := hmem
      cases y <;> simp [FiveSemigroup.mul_def, FiveSemigroup.mul] at hy
    | b =>
      have hmem : FiveSemigroup.b ∈ (A * ⟨{.a}⟩).carrier := by
        simp only [mul_carrier, Finset.mem_image₂, Finset.mem_singleton]
        exact ⟨.b, hx, .a, rfl, rfl⟩
      rw [← haa] at hmem
      simp only [mul_carrier, Finset.mem_image₂, Finset.mem_singleton] at hmem
      obtain ⟨_, rfl, y, _, hy⟩ := hmem
      cases y <;> simp [FiveSemigroup.mul_def, FiveSemigroup.mul] at hy
  · intro hA B
    ext z
    simp only [mul_carrier, Finset.mem_image₂]
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩
      have hx' := hA hy
      have hcomm : x * y = y * x := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
        exact (FiveSemigroup.central_iff y).mpr hx' x
      exact ⟨y, hy, x, hx, hcomm.symm⟩
    · rintro ⟨y, hy, x, hx, rfl⟩
      have hy' := hA hy
      have hcomm : x * y = y * x := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy'
        exact (FiveSemigroup.central_iff y).mpr hy' x
      exact ⟨x, hx, y, hy, hcomm⟩

/-- The singleton $\{c\}$ lies in the center of `SubsetSemiring`. -/
theorem cSingleton_mem_center : cSingleton ∈ Subsemiring.center SubsetSemiring := by
  rw [mem_center_subsetSemiring_iff]
  simp

/-- The filtered finset of central elements equals the image of powerset of $\{0, 1, c\}$. -/
theorem center_filter_eq_powerset_image :
    Finset.univ.filter (· ∈ Subsemiring.center SubsetSemiring) =
      ({FiveSemigroup.zero, FiveSemigroup.one, FiveSemigroup.c} :
        Finset FiveSemigroup).powerset.image SubsetSemiring.mk := by
  ext A
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_center_subsetSemiring_iff,
    Finset.mem_image, Finset.mem_powerset]
  constructor
  · intro hA
    exact ⟨A.carrier, hA, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    exact hs

/-- Explicit 8-element enumeration of the center of `SubsetSemiring`. -/
theorem center_filter_eq_explicit :
    Finset.univ.filter (· ∈ Subsemiring.center SubsetSemiring) =
      {0, ⟨{.zero}⟩, 1, ⟨{.zero, .one}⟩, cSingleton,
        ⟨{.zero, .c}⟩, ⟨{.zero, .one, .c}⟩, ⟨{.one, .c}⟩} := by
  rw [center_filter_eq_powerset_image]
  decide

/-- The center of `SubsetSemiring` has cardinality 8. -/
theorem center_subsetSemiring_card :
    (Finset.univ.filter (· ∈ Subsemiring.center SubsetSemiring)).card = 8 := by
  rw [center_filter_eq_powerset_image, Finset.card_image_of_injective _ fun _ _ h ↦ by cases h; rfl,
    Finset.card_powerset]
  decide

/-- Multiplying any nonzero element of `SubsetSemiring` on the right by `{c}` yields a nonzero
central element. -/
theorem forall_ne_zero_mul_cSingleton (A : SubsetSemiring) (hA : A ≠ 0) :
    A * cSingleton ∈ Subsemiring.center SubsetSemiring ∧ A * cSingleton ≠ 0 := by
  constructor
  · rw [mem_center_subsetSemiring_iff]
    intro z hz
    simp only [mul_carrier, cSingleton_carrier, Finset.mem_image₂, Finset.mem_singleton] at hz
    obtain ⟨x, _, _, rfl, rfl⟩ := hz
    rcases FiveSemigroup.mul_c x with h | h <;> simp [h]
  · intro hzero
    apply hA
    ext x
    simp only [zero_carrier, Finset.notMem_empty, iff_false]
    intro hx
    have hmem : x * .c ∈ (A * cSingleton).carrier := by
      simp only [mul_carrier, cSingleton_carrier, Finset.mem_image₂, Finset.mem_singleton]
      exact ⟨x, hx, .c, rfl, rfl⟩
    rw [hzero] at hmem
    simp at hmem

/-- `SubsetSemiring` is centrally essential: every nonzero element admits nonzero central
elements `y, z` with `A * y = z`. -/
theorem subsetSemiring_centrallyEssential (A : SubsetSemiring) (hA : A ≠ 0) :
    ∃ y ∈ Subsemiring.center SubsetSemiring,
      ∃ z ∈ Subsemiring.center SubsetSemiring, y ≠ 0 ∧ z ≠ 0 ∧ A * y = z := by
  obtain ⟨hmem, hne⟩ := forall_ne_zero_mul_cSingleton A hA
  exact ⟨cSingleton, cSingleton_mem_center, A * cSingleton, hmem, cSingleton_ne_zero, hne, rfl⟩

/-- `IsCentrallyEssential` instance for `SubsetSemiring`. -/
instance : IsCentrallyEssential SubsetSemiring where
  exists_mul_mem_center_ne_zero {A} hA := subsetSemiring_centrallyEssential A hA

/-! ### Non-Central Idempotents and Failure of Cancellativity / Semisubtractivity -/

/-- `SubsetSemiring` admits a non-central idempotent, showing that idempotents in a centrally
essential semiring need not be central without additive cancellativity. -/
theorem subsetSemiring_exists_noncentral_idempotent :
    ∃ e : SubsetSemiring, e * e = e ∧ e ∉ Subsemiring.center SubsetSemiring := by
  refine ⟨⟨{.a}⟩, subsetSemiring_mul_idem _, ?_⟩
  rw [mem_center_subsetSemiring_iff]
  decide

/-- `SubsetSemiring` is not additively cancellative. -/
theorem subsetSemiring_not_add_cancel :
    ∃ x y z : SubsetSemiring, x + z = y + z ∧ x ≠ y := by
  refine ⟨0, 1, 1, ?_, by decide⟩
  simp [subsetSemiring_add_idem]

/-- `SubsetSemiring` does not satisfy `IsCancelAdd`. -/
theorem not_isCancelAdd_subsetSemiring : ¬ IsCancelAdd SubsetSemiring := by
  intro _
  obtain ⟨x, y, z, hxy, hne⟩ := subsetSemiring_not_add_cancel
  exact hne (add_right_cancel hxy)

/-- `SubsetSemiring` is not semisubtractive. -/
theorem subsetSemiring_not_semisubtractive :
    ∃ x y : SubsetSemiring, x ≠ y ∧
      (∀ z : SubsetSemiring, x + z ≠ y) ∧ (∀ z : SubsetSemiring, y + z ≠ x) := by
  refine ⟨⟨{.a}⟩, ⟨{.b}⟩, by decide, ?_, ?_⟩
  · intro z h
    have ha : FiveSemigroup.a ∈ ((⟨{.a}⟩ : SubsetSemiring) + z).carrier := by simp
    rw [h] at ha
    simp at ha
  · intro z h
    have hb : FiveSemigroup.b ∈ ((⟨{.b}⟩ : SubsetSemiring) + z).carrier := by simp
    rw [h] at hb
    simp at hb

/-- `SubsetSemiring` does not satisfy `IsSemisubtractive`. -/
theorem not_isSemisubtractive_subsetSemiring : ¬ IsSemisubtractive SubsetSemiring := by
  intro h
  obtain ⟨x, y, _, hx, hy⟩ := subsetSemiring_not_semisubtractive
  obtain ⟨z, hz | hz⟩ := h.exists_add_eq_or_add_eq x y
  · exact hx z hz
  · exact hy z hz

/-- Any subset `I` of `SubsetSemiring` whose `n`-fold products vanish (for some `n ≠ 0`) consists
only of `0`; in particular, `SubsetSemiring` is semiprime. -/
theorem subsetSemiring_no_nonzero_nilpotent_subset (I : Set SubsetSemiring) {n : ℕ}
    (hn : n ≠ 0) (hI : ∀ L : List SubsetSemiring, L.length = n → (∀ x ∈ L, x ∈ I) → L.prod = 0) :
    ∀ x ∈ I, x = 0 := by
  intro x hx
  have hprod : (List.replicate n x).prod = 0 := by
    refine hI (List.replicate n x) (List.length_replicate) ?_
    intro y hy
    rwa [List.eq_of_mem_replicate hy]
  rw [List.prod_replicate, subsetSemiring_pow_eq_self x hn] at hprod
  exact hprod

/-- `SubsetSemiring` is semiprime (`IsSemiprimeSemiring`). -/
instance : IsSemiprimeSemiring SubsetSemiring :=
  IsSemiprimeSemiring.of_isReduced

/-- `SubsetSemiring` fails the equation-based reducedness condition $x^2 + y^2 = xy + yx \implies
x = y$ (witnessed by $\{a\}$ and $\{b\}$), even though it has no nonzero nilpotent elements. -/
theorem subsetSemiring_not_equation_reduced :
    ∃ x y : SubsetSemiring, x ^ 2 + y ^ 2 = x * y + y * x ∧ x ≠ y := by
  refine ⟨⟨{.a}⟩, ⟨{.b}⟩, ?_, by decide⟩
  decide

/-- `SubsetSemiring` does not satisfy `IsChermnykhReduced`. -/
theorem not_isChermnykhReduced_subsetSemiring : ¬ IsChermnykhReduced SubsetSemiring := by
  intro h
  obtain ⟨x, y, hxy, hne⟩ := subsetSemiring_not_equation_reduced
  exact hne (h.eq_of_sq_add_sq_eq_mul_add_mul hxy)

end SubsetSemiring

end Papers.arxiv_2204_10503
