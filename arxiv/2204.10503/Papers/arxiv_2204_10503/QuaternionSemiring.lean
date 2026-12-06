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
public import PaperLib.Algebra.Semiring.CentrallyEssential.Commutativity
public import PaperLib.Algebra.Semimodule.Boolean
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Group.Conj
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Quaternion
public import Mathlib.Data.NNRat.Defs
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.GroupTheory.Subgroup.Center
public import TauCeti.Algebra.MonoidAlgebra.Augmentation

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Quaternion Group Semiring $\mathbb{Q}_{\ge 0}[Q_8]$ and Its Ring of Differences

This module formalizes the quaternion group semiring construction over the nonnegative rationals on
the shared `Mathlib`, `TauCeti`, and `PaperLib` carriers: the quaternion group
`QuaternionGroup 2` of order $8$, its center and five conjugacy classes, the explicit class-sum
identities on `MonoidAlgebra.centerSum` and augmentation characterization on
`TauCeti.MonoidAlgebra.augmentation`, the non-semisubtractive and non-multiplicatively-cancellative
witnesses in `MonoidAlgebra ℚ≥0 (QuaternionGroup 2)`, the ring of differences embedding
`nnratToRatQ8` into `MonoidAlgebra ℚ (QuaternionGroup 2)` (compatible with
`Algebra.GrothendieckAddGroup.monoidAlgebraNNRatEquivRat`), the tuple-form Wedderburn isomorphism
`MonoidAlgebra ℚ (QuaternionGroup 2) ≃+* (ℚ × ℚ × ℚ × ℚ) × ℍ[ℚ]` derived from
`MonoidAlgebra.ratQuaternionGroupTwoEquiv`, and the explicit central orthogonal idempotents
`ePlus` and `eMinus` in `MonoidAlgebra ℚ (QuaternionGroup 2)`.

## Main declarations

* `Papers.arxiv_2204_10503.q8_card`,
  `Papers.arxiv_2204_10503.q8_a_pow_four`,
  `Papers.arxiv_2204_10503.q8_a_sq_eq_b_sq`,
  `Papers.arxiv_2204_10503.q8_a_mul_b_mul_a_inv`,
  `Papers.arxiv_2204_10503.q8_not_isMulCommutative`,
  `Papers.arxiv_2204_10503.mem_center_q8_iff`,
  `Papers.arxiv_2204_10503.center_q8_card`,
  `Papers.arxiv_2204_10503.q8_quot_center_isMulCommutative`,
  `Papers.arxiv_2204_10503.conjClass_q8_one`,
  `Papers.arxiv_2204_10503.conjClass_q8_a_two`,
  `Papers.arxiv_2204_10503.conjClass_q8_a_one`,
  `Papers.arxiv_2204_10503.conjClass_q8_xa_zero`,
  `Papers.arxiv_2204_10503.conjClass_q8_xa_one`: presentation, center, abelian central
  quotient, and five conjugacy classes of `QuaternionGroup 2`.
* `Papers.arxiv_2204_10503.centerSum_q8_eq`,
  `Papers.arxiv_2204_10503.single_a_one_mul_centerSum`,
  `Papers.arxiv_2204_10503.single_xa_zero_mul_centerSum`,
  `Papers.arxiv_2204_10503.single_ab_mul_centerSum`,
  `Papers.arxiv_2204_10503.single_a_three_mul_centerSum`,
  `Papers.arxiv_2204_10503.single_a_two_b_mul_centerSum`,
  `Papers.arxiv_2204_10503.single_a_three_b_mul_centerSum`,
  `Papers.arxiv_2204_10503.augmentation_nnrat_q8_eq_zero_iff`,
  `Papers.arxiv_2204_10503.nnrat_q8_not_semisubtractive_witness`,
  `Papers.arxiv_2204_10503.nnrat_q8_not_cancel_mul`: explicit expansion of
  `MonoidAlgebra.centerSum R (QuaternionGroup 2)`, the six conjugacy-class product equations,
  zero-sum-free augmentation kernel on `TauCeti.MonoidAlgebra.augmentation`, and explicit
  witnesses failing semisubtractivity and multiplicative cancellation.
* `Papers.arxiv_2204_10503.nnratToRatQ8`,
  `Papers.arxiv_2204_10503.nnratToRatQ8_isRingOfDifferences`,
  `Papers.arxiv_2204_10503.wedderburnEquiv`,
  `Papers.arxiv_2204_10503.isReduced_nnrat_q8`,
  `Papers.arxiv_2204_10503.isSemiprimeSemiring_nnrat_q8`: ring-of-differences embedding into
  `MonoidAlgebra ℚ (QuaternionGroup 2)`, tuple-form Wedderburn isomorphism onto
  `(ℚ × ℚ × ℚ × ℚ) × ℍ[ℚ]`, and reducedness/semiprimeness of
  `MonoidAlgebra ℚ≥0 (QuaternionGroup 2)`.
* `Papers.arxiv_2204_10503.ePlus`,
  `Papers.arxiv_2204_10503.eMinus`,
  `Papers.arxiv_2204_10503.ePlus_mul_eMinus`,
  `Papers.arxiv_2204_10503.ePlus_add_eMinus`,
  `Papers.arxiv_2204_10503.rat_q8_exists_mul_eq_zero`,
  `Papers.arxiv_2204_10503.not_isCentrallyEssential_quaternion_rat`,
  `Papers.arxiv_2204_10503.exists_noncommutative_cancelAdd_chermnykhReduced_centrallyEssential`:
  orthogonal central idempotents and zero-divisors in `MonoidAlgebra ℚ (QuaternionGroup 2)`,
  non-central-essentiality of `ℍ[ℚ]`, and the non-commutative Chermnykh-reduced centrally
  essential semiring witness.

## Source correspondence

* `main.tex`:
  * Theorem 1.2 (existence witness) and Section 3 (Example 3.2, lines 206--230):
    `q8_card`, `q8_a_pow_four`, `q8_a_sq_eq_b_sq`, `q8_a_mul_b_mul_a_inv`,
    `mem_center_q8_iff`, `q8_commutator_mem_center`, `q8_quot_center_isMulCommutative`,
    `conjClass_q8_one`, `conjClass_q8_a_two`, `conjClass_q8_a_one`,
    `conjClass_q8_xa_zero`, `conjClass_q8_xa_one`, `centerSum_q8_eq`,
    `single_a_one_mul_centerSum`, `single_xa_zero_mul_centerSum`, `single_ab_mul_centerSum`,
    `single_a_three_mul_centerSum`, `single_a_two_b_mul_centerSum`,
    `single_a_three_b_mul_centerSum`, `augmentation_nnrat_q8_eq_zero_iff`,
    `nnratToRatQ8_isRingOfDifferences`, `wedderburnEquiv`,
    `isReduced_nnrat_q8`, `isSemiprimeSemiring_nnrat_q8`,
    `ePlus`, `eMinus`, `ePlus_mul_eMinus`, `rat_q8_exists_mul_eq_zero`,
    `exists_noncommutative_cancelAdd_chermnykhReduced_centrallyEssential` (together with
    `MonoidAlgebra.isCentrallyEssential_nnrat_quaternionGroupTwo`,
    `MonoidAlgebra.noZeroDivisors_nnrat_quaternionGroupTwo`,
    `MonoidAlgebra.not_isMulCommutative_nnrat_quaternionGroupTwo`,
    `Algebra.GrothendieckAddGroup.monoidAlgebraNNRatEquivRat`,
    `MonoidAlgebra.isReduced_rat_quaternionGroupTwo`,
    `MonoidAlgebra.isChermnykhReduced_nnrat_quaternionGroupTwo`, and
    `MonoidAlgebra.not_isCentrallyEssential_rat_quaternionGroupTwo`).
  * Remark 2.2 (failure of semisubtractivity): `nnrat_q8_not_semisubtractive_witness` (and
    `MonoidAlgebra.not_isSemisubtractive_nnrat_quaternionGroupTwo`).
  * Section 4 (failure of multiplicative cancellativity): `nnrat_q8_not_cancel_mul` (and
    `MonoidAlgebra.not_isLeftCancelMulZero_nnrat_quaternionGroupTwo`,
    `MonoidAlgebra.not_isRightCancelMulZero_nnrat_quaternionGroupTwo`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_10503

open Semiring RingHom
open scoped NNRat Quaternion

/-! ### 1. Presentation, Center, and Conjugacy Classes of `QuaternionGroup 2` -/

private lemma zmod4_eq (i : ZMod 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

private lemma q8_a_inv (i : ZMod 4) : (QuaternionGroup.a i : QuaternionGroup 2)⁻¹ = .a (-i) := by
  rw [inv_eq_iff_mul_eq_one, QuaternionGroup.a_mul_a, add_neg_cancel, QuaternionGroup.a_zero]

private lemma q8_xa_inv (i : ZMod 4) :
    (QuaternionGroup.xa i : QuaternionGroup 2)⁻¹ = .xa (2 + i) := by
  rw [inv_eq_iff_mul_eq_one, QuaternionGroup.xa_mul_xa]
  have h0 : ((2 : ℕ) : ZMod 4) + (2 + i) - i = 0 := by
    rcases zmod4_eq i with rfl | rfl | rfl | rfl <;> decide
  change QuaternionGroup.a (((2 : ℕ) : ZMod 4) + (2 + i) - i) = 1
  rw [h0, QuaternionGroup.a_zero]

/-- `QuaternionGroup 2` has cardinality $8$. -/
theorem q8_card : Fintype.card (QuaternionGroup 2) = 8 := by
  rw [QuaternionGroup.card]

/-- Exhaustive enumeration of all eight elements of `QuaternionGroup 2`. -/
theorem q8_eq_mem (g : QuaternionGroup 2) :
    g = 1 ∨ g = .a 1 ∨ g = .a 2 ∨ g = .a 3 ∨
      g = .xa 0 ∨ g = .xa 1 ∨ g = .xa 2 ∨ g = .xa 3 := by
  rcases g with i | i
  · rcases zmod4_eq i with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · rcases zmod4_eq i with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))

/-- Explicit `Finset.univ` enumeration of `QuaternionGroup 2`. -/
theorem q8_univ :
    (Finset.univ : Finset (QuaternionGroup 2)) =
      {1, .a 1, .a 2, .a 3, .xa 0, .xa 1, .xa 2, .xa 3} := by
  ext g
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  exact q8_eq_mem g

/-- Defining relation $a^4 = 1$ for `a := QuaternionGroup.a 1`. -/
theorem q8_a_pow_four : (QuaternionGroup.a 1 : QuaternionGroup 2) ^ 4 = 1 := by
  simpa using (QuaternionGroup.a_one_pow_n (n := 2))

/-- The square of `a := QuaternionGroup.a 1` equals `a 2`. -/
theorem q8_a_sq_eq_a_two : (QuaternionGroup.a 1 : QuaternionGroup 2) ^ 2 = .a 2 := by
  rw [sq, QuaternionGroup.a_mul_a]
  rfl

private lemma q8_b_sq_eq_a_two : (QuaternionGroup.xa 0 : QuaternionGroup 2) ^ 2 = .a 2 :=
  QuaternionGroup.xa_sq 0

/-- Defining relation $a^2 = b^2$ for `a := QuaternionGroup.a 1` and
`b := QuaternionGroup.xa 0`. -/
theorem q8_a_sq_eq_b_sq :
    (QuaternionGroup.a 1 : QuaternionGroup 2) ^ 2 =
      (QuaternionGroup.xa 0 : QuaternionGroup 2) ^ 2 :=
  q8_a_sq_eq_a_two.trans q8_b_sq_eq_a_two.symm

/-- Defining relation $a b a^{-1} = b^{-1}$ in `QuaternionGroup 2`. -/
theorem q8_a_mul_b_mul_a_inv :
    (QuaternionGroup.a 1 : QuaternionGroup 2) * .xa 0 * (.a 1)⁻¹ = (.xa 0)⁻¹ := by
  rw [q8_a_inv, q8_xa_inv, QuaternionGroup.a_mul_xa, QuaternionGroup.xa_mul_a]
  decide

/-- `QuaternionGroup.a 2` has order $2$ in `QuaternionGroup 2`. -/
theorem q8_orderOf_a_two : orderOf (QuaternionGroup.a 2 : QuaternionGroup 2) = 2 := by
  rw [QuaternionGroup.orderOf_a]
  decide

private lemma q8_a_two_ne_one : (QuaternionGroup.a 2 : QuaternionGroup 2) ≠ 1 := by
  decide

/-- `QuaternionGroup 2` is not commutative. -/
theorem q8_not_isMulCommutative : ¬ IsMulCommutative (QuaternionGroup 2) := by
  intro h
  have hcomm : (QuaternionGroup.a 1 : QuaternionGroup 2) * .xa 0 = .xa 0 * .a 1 :=
    h.is_comm.comm _ _
  revert hcomm
  decide

/-- An element of `QuaternionGroup 2` belongs to the center if and only if it is `1` or `a 2`. -/
theorem mem_center_q8_iff (g : QuaternionGroup 2) :
    g ∈ Subgroup.center (QuaternionGroup 2) ↔ g = 1 ∨ g = .a 2 := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro hg
    rcases q8_eq_mem g with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact absurd (hg (.xa 0)) (by decide)
    · exact Or.inr rfl
    · exact absurd (hg (.xa 0)) (by decide)
    · exact absurd (hg (.a 1)) (by decide)
    · exact absurd (hg (.a 1)) (by decide)
    · exact absurd (hg (.a 1)) (by decide)
    · exact absurd (hg (.a 1)) (by decide)
  · rintro (rfl | rfl) h
    · simp
    · rcases q8_eq_mem h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- The center of `QuaternionGroup 2` as a set equals `{1, a 2}`. -/
theorem center_q8_coe :
    (Subgroup.center (QuaternionGroup 2) : Set (QuaternionGroup 2)) = {1, .a 2} := by
  ext g
  simp [mem_center_q8_iff]

/-- The center of `QuaternionGroup 2` as a `Finset` equals `{1, a 2}`. -/
theorem center_q8_filter :
    Finset.univ.filter (· ∈ Subgroup.center (QuaternionGroup 2)) = {1, .a 2} := by
  ext g
  simp [mem_center_q8_iff]

/-- The center of `QuaternionGroup 2` has cardinality $2$, matching the two elements `1` and
`a 2` in `center_q8_filter`. -/
theorem center_q8_card :
    (Finset.univ.filter (· ∈ Subgroup.center (QuaternionGroup 2))).card = 2 := by
  rw [center_q8_filter, Finset.card_pair q8_a_two_ne_one.symm]

/-- Every commutator $g^{-1} h^{-1} g h$ in `QuaternionGroup 2` lies in the center. -/
theorem q8_commutator_mem_center (g h : QuaternionGroup 2) :
    g⁻¹ * h⁻¹ * g * h ∈ Subgroup.center (QuaternionGroup 2) :=
  QuaternionGroup.commQuotient_center_two g h

/-- The central quotient `QuaternionGroup 2 ⧸ Subgroup.center (QuaternionGroup 2)` is abelian
(so `QuaternionGroup 2` has nilpotency class $2$). -/
theorem q8_quot_center_isMulCommutative :
    IsMulCommutative (QuaternionGroup 2 ⧸ Subgroup.center (QuaternionGroup 2)) :=
  Group.isMulCommutative_quotient_center_iff.mpr QuaternionGroup.commQuotient_center_two

private lemma isConj_q8_iff_exists_mem (x y : QuaternionGroup 2) :
    IsConj x y ↔
      y = x ∨ y = (.a 1) * x * (.a 1)⁻¹ ∨ y = (.xa 0) * x * (.xa 0)⁻¹ ∨
        y = (.xa 1) * x * (.xa 1)⁻¹ ∨ y = (.a 2) * x * (.a 2)⁻¹ ∨
        y = (.a 3) * x * (.a 3)⁻¹ ∨ y = (.xa 2) * x * (.xa 2)⁻¹ ∨
        y = (.xa 3) * x * (.xa 3)⁻¹ := by
  rw [isConj_iff]
  constructor
  · rintro ⟨c, rfl⟩
    rcases q8_eq_mem c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · left; simp
    · right; left; rfl
    · right; right; right; right; left; rfl
    · right; right; right; right; right; left; rfl
    · right; right; left; rfl
    · right; right; right; left; rfl
    · right; right; right; right; right; right; left; rfl
    · right; right; right; right; right; right; right; rfl
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨1, by simp⟩
    · exact ⟨.a 1, rfl⟩
    · exact ⟨.xa 0, rfl⟩
    · exact ⟨.xa 1, rfl⟩
    · exact ⟨.a 2, rfl⟩
    · exact ⟨.a 3, rfl⟩
    · exact ⟨.xa 2, rfl⟩
    · exact ⟨.xa 3, rfl⟩

/-- Conjugacy class of `1` in `QuaternionGroup 2`. -/
theorem isConj_q8_one_iff (y : QuaternionGroup 2) :
    IsConj (1 : QuaternionGroup 2) y ↔ y = 1 :=
  isConj_one_right

/-- Conjugacy class of `a 2` in `QuaternionGroup 2`. -/
theorem isConj_q8_a_two_iff (y : QuaternionGroup 2) :
    IsConj (.a 2 : QuaternionGroup 2) y ↔ y = .a 2 := by
  rw [isConj_iff]
  constructor
  · rintro ⟨c, rfl⟩
    have hc : (.a 2 : QuaternionGroup 2) ∈ Subgroup.center (QuaternionGroup 2) :=
      (mem_center_q8_iff (.a 2)).mpr (Or.inr rfl)
    rw [Subgroup.mem_center_iff.mp hc c, mul_inv_cancel_right]
  · rintro rfl
    exact ⟨1, by simp⟩

/-- Conjugacy class of `a 1` in `QuaternionGroup 2`. -/
theorem isConj_q8_a_one_iff (y : QuaternionGroup 2) :
    IsConj (.a 1 : QuaternionGroup 2) y ↔ y = .a 1 ∨ y = .a 3 := by
  rw [isConj_q8_iff_exists_mem]
  constructor
  · intro h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl (by decide)))

/-- Conjugacy class of `xa 0` (`b`) in `QuaternionGroup 2`. -/
theorem isConj_q8_xa_zero_iff (y : QuaternionGroup 2) :
    IsConj (.xa 0 : QuaternionGroup 2) y ↔ y = .xa 0 ∨ y = .xa 2 := by
  rw [isConj_q8_iff_exists_mem]
  constructor
  · intro h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (by decide))

/-- Conjugacy class of `xa 1` (`a^3 b`) in `QuaternionGroup 2`. -/
theorem isConj_q8_xa_one_iff (y : QuaternionGroup 2) :
    IsConj (.xa 1 : QuaternionGroup 2) y ↔ y = .xa 1 ∨ y = .xa 3 := by
  rw [isConj_q8_iff_exists_mem]
  constructor
  · intro h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (by decide))

/-- The conjugacy class `K_e` as a `Finset`. -/
theorem conjClass_q8_one :
    Finset.univ.filter (IsConj (1 : QuaternionGroup 2)) = {1} := by
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact isConj_q8_one_iff y

/-- The conjugacy class `K_{a^2}` as a `Finset`. -/
theorem conjClass_q8_a_two :
    Finset.univ.filter (IsConj (.a 2 : QuaternionGroup 2)) = {.a 2} := by
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact isConj_q8_a_two_iff y

/-- The conjugacy class `K_a` as a `Finset`. -/
theorem conjClass_q8_a_one :
    Finset.univ.filter (IsConj (.a 1 : QuaternionGroup 2)) = {.a 1, .a 3} := by
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  exact isConj_q8_a_one_iff y

/-- The conjugacy class `K_b` as a `Finset`. -/
theorem conjClass_q8_xa_zero :
    Finset.univ.filter (IsConj (.xa 0 : QuaternionGroup 2)) = {.xa 0, .xa 2} := by
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  exact isConj_q8_xa_zero_iff y

/-- The conjugacy class `K_{ab}` as a `Finset`. -/
theorem conjClass_q8_xa_one :
    Finset.univ.filter (IsConj (.xa 1 : QuaternionGroup 2)) = {.xa 1, .xa 3} := by
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  exact isConj_q8_xa_one_iff y

/-! ### 2. Conjugacy-Class Products and Augmentation in `MonoidAlgebra ℚ≥0 (QuaternionGroup 2)` -/

/-- Explicit two-term expansion `z₀ = 1 + a^2` of the canonical central sum
`MonoidAlgebra.centerSum R (QuaternionGroup 2)`. -/
theorem centerSum_q8_eq (R : Type*) [Semiring R] :
    MonoidAlgebra.centerSum R (QuaternionGroup 2) =
      MonoidAlgebra.single 1 1 + MonoidAlgebra.single (.a 2) 1 := by
  ext g
  rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.coeff_single,
    MonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
  by_cases hg : g ∈ Subgroup.center (QuaternionGroup 2)
  · rw [MonoidAlgebra.coeff_centerSum_of_mem hg]
    rcases (mem_center_q8_iff g).mp hg with rfl | rfl
    · simp [q8_a_two_ne_one]
    · simp [q8_a_two_ne_one.symm]
  · rw [MonoidAlgebra.coeff_centerSum_of_notMem hg]
    have h1 : g ≠ 1 := fun h ↦ hg ((mem_center_q8_iff g).mpr (Or.inl h))
    have h2 : g ≠ .a 2 := fun h ↦ hg ((mem_center_q8_iff g).mpr (Or.inr h))
    simp [h1.symm, h2.symm]

/-- Class-sum identity $a z_0 = a + a^3 = \sum K_a$ on `MonoidAlgebra.centerSum`. -/
theorem single_a_one_mul_centerSum (R : Type*) [Semiring R] :
    MonoidAlgebra.single (.a 1) (1 : R) * MonoidAlgebra.centerSum R (QuaternionGroup 2) =
      MonoidAlgebra.single (.a 1) 1 + MonoidAlgebra.single (.a 3) 1 := by
  rw [centerSum_q8_eq, mul_add, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
    mul_one, mul_one, QuaternionGroup.a_mul_a]
  rw [show (1 : ZMod 4) + 2 = 3 by decide]

/-- Class-sum identity $b z_0 = b + a^2 b = \sum K_b$ on `MonoidAlgebra.centerSum`. -/
theorem single_xa_zero_mul_centerSum (R : Type*) [Semiring R] :
    MonoidAlgebra.single (.xa 0) (1 : R) * MonoidAlgebra.centerSum R (QuaternionGroup 2) =
      MonoidAlgebra.single (.xa 0) 1 + MonoidAlgebra.single (.xa 2) 1 := by
  rw [centerSum_q8_eq, mul_add, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
    mul_one, mul_one, QuaternionGroup.xa_mul_a]
  rw [show (0 : ZMod 4) + 2 = 2 by decide]

/-- Class-sum identity $(a b) z_0 = a^3 b + a b = \sum K_{ab}$ on `MonoidAlgebra.centerSum`. -/
theorem single_ab_mul_centerSum (R : Type*) [Semiring R] :
    MonoidAlgebra.single (.a 1 * .xa 0) (1 : R) * MonoidAlgebra.centerSum R (QuaternionGroup 2) =
      MonoidAlgebra.single (.xa 1) 1 + MonoidAlgebra.single (.xa 3) 1 := by
  rw [centerSum_q8_eq, mul_add, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
    mul_one, mul_one, QuaternionGroup.a_mul_xa, QuaternionGroup.xa_mul_a]
  have h1 : (0 : ZMod 4) - 1 = 3 := by decide
  have h2 : (3 : ZMod 4) + 2 = 1 := by decide
  rw [h1, h2, add_comm]

/-- Class-sum identity $a^3 z_0 = a + a^3 = \sum K_a$ on `MonoidAlgebra.centerSum`. -/
theorem single_a_three_mul_centerSum (R : Type*) [Semiring R] :
    MonoidAlgebra.single (.a 3) (1 : R) * MonoidAlgebra.centerSum R (QuaternionGroup 2) =
      MonoidAlgebra.single (.a 1) 1 + MonoidAlgebra.single (.a 3) 1 := by
  rw [centerSum_q8_eq, mul_add, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
    mul_one, mul_one, QuaternionGroup.a_mul_a]
  have h1 : (3 : ZMod 4) + 2 = 1 := by decide
  rw [h1, add_comm]

/-- Class-sum identity $(a^2 b) z_0 = b + a^2 b = \sum K_b$ on `MonoidAlgebra.centerSum`. -/
theorem single_a_two_b_mul_centerSum (R : Type*) [Semiring R] :
    MonoidAlgebra.single (.a 2 * .xa 0) (1 : R) * MonoidAlgebra.centerSum R (QuaternionGroup 2) =
      MonoidAlgebra.single (.xa 0) 1 + MonoidAlgebra.single (.xa 2) 1 := by
  rw [centerSum_q8_eq, mul_add, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
    mul_one, mul_one, QuaternionGroup.a_mul_xa, QuaternionGroup.xa_mul_a]
  have h1 : (0 : ZMod 4) - 2 = 2 := by decide
  have h2 : (2 : ZMod 4) + 2 = 0 := by decide
  rw [h1, h2, add_comm]

/-- Class-sum identity $(a^3 b) z_0 = a^3 b + a b = \sum K_{ab}$ on `MonoidAlgebra.centerSum`. -/
theorem single_a_three_b_mul_centerSum (R : Type*) [Semiring R] :
    MonoidAlgebra.single (.a 3 * .xa 0) (1 : R) * MonoidAlgebra.centerSum R (QuaternionGroup 2) =
      MonoidAlgebra.single (.xa 1) 1 + MonoidAlgebra.single (.xa 3) 1 := by
  rw [centerSum_q8_eq, mul_add, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
    mul_one, mul_one, QuaternionGroup.a_mul_xa, QuaternionGroup.xa_mul_a]
  have h1 : (0 : ZMod 4) - 3 = 1 := by decide
  have h2 : (1 : ZMod 4) + 2 = 3 := by decide
  rw [h1, h2]

/-- Over `ℚ≥0`, the canonical augmentation homomorphism `TauCeti.MonoidAlgebra.augmentation`
vanishes on `x : MonoidAlgebra ℚ≥0 (QuaternionGroup 2)` if and only if `x = 0`. -/
theorem augmentation_nnrat_q8_eq_zero_iff (x : MonoidAlgebra ℚ≥0 (QuaternionGroup 2)) :
    MonoidAlgebra.augmentation ℚ≥0 (QuaternionGroup 2) x = 0 ↔ x = 0 :=
  MonoidAlgebra.augmentation_eq_zero_iff_of_isZeroSumFree

/-- Explicit witness that `MonoidAlgebra ℚ≥0 (QuaternionGroup 2)` fails semisubtractivity:
`1` and `single (.a 1) 1` admit no `z` with `1 + z = single (.a 1) 1` or
`single (.a 1) 1 + z = 1`. -/
theorem nnrat_q8_not_semisubtractive_witness :
    ∃ x y : MonoidAlgebra ℚ≥0 (QuaternionGroup 2), x ≠ y ∧
      (∀ z, x + z ≠ y) ∧ (∀ z, y + z ≠ x) := by
  have hne : (QuaternionGroup.a 1 : QuaternionGroup 2) ≠ 1 := by decide
  refine ⟨1, MonoidAlgebra.single (.a 1) 1, ?_, ?_, ?_⟩
  · intro h
    have hc := congrArg (fun f : MonoidAlgebra ℚ≥0 (QuaternionGroup 2) ↦ f.coeff 1) h
    simp [MonoidAlgebra.one_def, hne] at hc
  · intro z h
    have hc := congrArg (fun f : MonoidAlgebra ℚ≥0 (QuaternionGroup 2) ↦ f.coeff 1) h
    simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.coeff_one_one,
      MonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne.symm] at hc
    exact one_ne_zero (IsZeroSumFree.eq_zero_of_add_eq_zero_left hc)
  · intro z h
    have hc := congrArg (fun f : MonoidAlgebra ℚ≥0 (QuaternionGroup 2) ↦ f.coeff (.a 1)) h
    simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.coeff_single,
      Finsupp.single_eq_same, MonoidAlgebra.one_def, Finsupp.single_eq_of_ne hne] at hc
    exact one_ne_zero (IsZeroSumFree.eq_zero_of_add_eq_zero_left hc)

/-- Explicit witness that multiplicative cancellativity fails in
`MonoidAlgebra ℚ≥0 (QuaternionGroup 2)`: `single (.a 1) 1 ≠ single (.a 3) 1`, yet both give the
same product with `MonoidAlgebra.centerSum ℚ≥0 (QuaternionGroup 2) ≠ 0`. -/
theorem nnrat_q8_not_cancel_mul :
    ∃ c x y : MonoidAlgebra ℚ≥0 (QuaternionGroup 2),
      c ≠ 0 ∧ x ≠ y ∧ x * c = y * c ∧ c * x = c * y := by
  refine ⟨MonoidAlgebra.centerSum ℚ≥0 (QuaternionGroup 2),
    MonoidAlgebra.single (.a 1) 1, MonoidAlgebra.single (.a 3) 1,
    MonoidAlgebra.centerSum_ne_zero, ?_, ?_, ?_⟩
  · intro h
    have hc := congrArg (fun f : MonoidAlgebra ℚ≥0 (QuaternionGroup 2) ↦ f.coeff (.a 1)) h
    have hne : (QuaternionGroup.a 3 : QuaternionGroup 2) ≠ .a 1 := by decide
    simp [hne] at hc
  · rw [single_a_one_mul_centerSum, single_a_three_mul_centerSum]
  · have hc := Subsemiring.mem_center_iff.mp
      (MonoidAlgebra.centerSum_mem_center (S := ℚ≥0) (G := QuaternionGroup 2))
    rw [← hc (MonoidAlgebra.single (.a 1) 1), ← hc (MonoidAlgebra.single (.a 3) 1),
      single_a_one_mul_centerSum, single_a_three_mul_centerSum]

/-! ### 3. Ring of Differences Embedding and Tuple Wedderburn Decomposition -/

/-- Canonical embedding
`MonoidAlgebra ℚ≥0 (QuaternionGroup 2) →+* MonoidAlgebra ℚ (QuaternionGroup 2)` induced by
`NNRat.coeHom`. -/
@[nolint defsWithUnderscore]
noncomputable def nnratToRatQ8 :
    MonoidAlgebra ℚ≥0 (QuaternionGroup 2) →+* MonoidAlgebra ℚ (QuaternionGroup 2) :=
  MonoidAlgebra.mapRingHom (QuaternionGroup 2) NNRat.coeHom

/-- `nnratToRatQ8` maps `single g q` to `single g (q : ℚ)`. -/
@[simp]
theorem nnratToRatQ8_single (g : QuaternionGroup 2) (q : ℚ≥0) :
    nnratToRatQ8 (MonoidAlgebra.single g q) = MonoidAlgebra.single g (q : ℚ) := by
  simp [nnratToRatQ8]

/-- Coefficient formula for `nnratToRatQ8`. -/
@[simp]
theorem coeff_nnratToRatQ8 (x : MonoidAlgebra ℚ≥0 (QuaternionGroup 2)) (g : QuaternionGroup 2) :
    (nnratToRatQ8 x).coeff g = (x.coeff g : ℚ) := by
  simp [nnratToRatQ8]

/-- `nnratToRatQ8` is compatible with the canonical Grothendieck ring isomorphism
`Algebra.GrothendieckAddGroup.monoidAlgebraNNRatEquivRat (QuaternionGroup 2)`. -/
theorem monoidAlgebraNNRatEquivRat_q8_ofRingHom (x : MonoidAlgebra ℚ≥0 (QuaternionGroup 2)) :
    Algebra.GrothendieckAddGroup.monoidAlgebraNNRatEquivRat (QuaternionGroup 2)
        (Algebra.GrothendieckAddGroup.ofRingHom x) =
      nnratToRatQ8 x :=
  Algebra.GrothendieckAddGroup.monoidAlgebraNNRatEquivRat_ofRingHom (QuaternionGroup 2) x

/-- `nnratToRatQ8` exhibits `MonoidAlgebra ℚ (QuaternionGroup 2)` as a ring of differences of
`MonoidAlgebra ℚ≥0 (QuaternionGroup 2)`. -/
theorem nnratToRatQ8_isRingOfDifferences : IsRingOfDifferences nnratToRatQ8 := by
  let e := Algebra.GrothendieckAddGroup.monoidAlgebraNNRatEquivRat (QuaternionGroup 2)
  have hcomp : ∀ x, e (Algebra.GrothendieckAddGroup.ofRingHom x) = nnratToRatQ8 x :=
    monoidAlgebraNNRatEquivRat_q8_ofRingHom
  refine ⟨?_, ?_⟩
  · intro x y hxy
    have hinj : Function.Injective
        (Algebra.GrothendieckAddGroup.ofRingHom :
          MonoidAlgebra ℚ≥0 (QuaternionGroup 2) →+*
            Algebra.GrothendieckAddGroup (MonoidAlgebra ℚ≥0 (QuaternionGroup 2))) :=
      (Algebra.GrothendieckAddGroup.ofRingHom_injective_iff_isCancelAdd _).mpr inferInstance
    apply hinj
    apply e.injective
    rw [hcomp x, hcomp y, hxy]
  · intro a
    obtain ⟨x, y, hxy⟩ := Algebra.GrothendieckAddGroup.exists_eq_sub_of (e.symm a)
    refine ⟨x, y, ?_⟩
    calc
      a = e (e.symm a) := (e.apply_symm_apply a).symm
      _ = e (Algebra.GrothendieckAddGroup.ofRingHom x -
            Algebra.GrothendieckAddGroup.ofRingHom y) := by
          rw [hxy, Algebra.GrothendieckAddGroup.ofRingHom_apply,
            Algebra.GrothendieckAddGroup.ofRingHom_apply]
      _ = nnratToRatQ8 x - nnratToRatQ8 y := by
          rw [map_sub, hcomp x, hcomp y]

/-- Rational Wedderburn--Artin isomorphism
`MonoidAlgebra ℚ (QuaternionGroup 2) ≃+* (ℚ × ℚ × ℚ × ℚ) × ℍ[ℚ]`, obtained directly from
`MonoidAlgebra.ratQuaternionGroupTwoEquiv`. -/
@[nolint defsWithUnderscore]
noncomputable def wedderburnEquiv :
    MonoidAlgebra ℚ (QuaternionGroup 2) ≃+* (ℚ × ℚ × ℚ × ℚ) × ℍ[ℚ] :=
  MonoidAlgebra.ratQuaternionGroupTwoEquiv.trans
    (RingEquiv.prodCongr
      { toFun := fun f ↦ (f (false, false), f (true, false), f (false, true), f (true, true))
        invFun := fun t p ↦
          match p.1, p.2 with
          | false, false => t.1
          | true, false => t.2.1
          | false, true => t.2.2.1
          | true, true => t.2.2.2
        left_inv := fun f ↦ by
          ext ⟨b₁, b₂⟩
          cases b₁ <;> cases b₂ <;> rfl
        right_inv := fun ⟨_, _, _, _⟩ ↦ rfl
        map_mul' := fun _ _ ↦ rfl
        map_add' := fun _ _ ↦ rfl }
      (RingEquiv.refl ℍ[ℚ]))

/-- `MonoidAlgebra ℚ≥0 (QuaternionGroup 2)` is reduced. -/
theorem isReduced_nnrat_q8 : IsReduced (MonoidAlgebra ℚ≥0 (QuaternionGroup 2)) :=
  let _ := MonoidAlgebra.isChermnykhReduced_nnrat_quaternionGroupTwo
  IsChermnykhReduced.to_isReduced

/-- `MonoidAlgebra ℚ≥0 (QuaternionGroup 2)` is semiprime (`IsSemiprimeSemiring`). -/
theorem isSemiprimeSemiring_nnrat_q8 :
    IsSemiprimeSemiring (MonoidAlgebra ℚ≥0 (QuaternionGroup 2)) :=
  let _ := isReduced_nnrat_q8
  inferInstance

/-! ### 4. Orthogonal Central Idempotents in `ℚ[Q8]` and Non-Commutative Witness -/

/-- The central idempotent $e_+ = \frac{1}{2}(1 + a^2)$ in
`MonoidAlgebra ℚ (QuaternionGroup 2)`. -/
@[nolint defsWithUnderscore]
noncomputable def ePlus : MonoidAlgebra ℚ (QuaternionGroup 2) :=
  MonoidAlgebra.single 1 (1 / 2) + MonoidAlgebra.single (.a 2) (1 / 2)

/-- The central idempotent $e_- = \frac{1}{2}(1 - a^2)$ in
`MonoidAlgebra ℚ (QuaternionGroup 2)`. -/
@[nolint defsWithUnderscore]
noncomputable def eMinus : MonoidAlgebra ℚ (QuaternionGroup 2) :=
  MonoidAlgebra.single 1 (1 / 2) - MonoidAlgebra.single (.a 2) (1 / 2)

private lemma q8_a_two_sq_eq_one : (QuaternionGroup.a 2 : QuaternionGroup 2) * .a 2 = 1 := by
  decide

/-- `ePlus` is nonzero. -/
theorem ePlus_ne_zero : ePlus ≠ 0 := by
  intro h
  have hc := congrArg (fun f : MonoidAlgebra ℚ (QuaternionGroup 2) ↦ f.coeff 1) h
  simp [ePlus, q8_a_two_ne_one.symm] at hc

/-- `eMinus` is nonzero. -/
theorem eMinus_ne_zero : eMinus ≠ 0 := by
  intro h
  have hc := congrArg (fun f : MonoidAlgebra ℚ (QuaternionGroup 2) ↦ f.coeff 1) h
  simp [eMinus, q8_a_two_ne_one.symm] at hc

/-- Orthogonality $e_+ e_- = 0$ in `MonoidAlgebra ℚ (QuaternionGroup 2)`. -/
theorem ePlus_mul_eMinus : ePlus * eMinus = 0 := by
  simp only [ePlus, eMinus, sub_eq_add_neg, add_mul, mul_add, MonoidAlgebra.single_mul_single,
    mul_neg]
  simp only [one_mul, mul_one, q8_a_two_sq_eq_one]
  abel

/-- Idempotence $e_+^2 = e_+$. -/
theorem ePlus_mul_self : ePlus * ePlus = ePlus := by
  simp only [ePlus, add_mul, mul_add, MonoidAlgebra.single_mul_single, one_mul, mul_one,
    q8_a_two_sq_eq_one]
  have h1 :
      MonoidAlgebra.single (1 : QuaternionGroup 2) ((1 / 2 : ℚ) * (1 / 2)) +
          MonoidAlgebra.single (.a 2) ((1 / 2 : ℚ) * (1 / 2)) +
        (MonoidAlgebra.single (.a 2) ((1 / 2 : ℚ) * (1 / 2)) +
          MonoidAlgebra.single 1 ((1 / 2 : ℚ) * (1 / 2))) =
      (MonoidAlgebra.single (1 : QuaternionGroup 2) ((1 / 2 : ℚ) * (1 / 2)) +
          MonoidAlgebra.single 1 ((1 / 2 : ℚ) * (1 / 2))) +
        (MonoidAlgebra.single (.a 2) ((1 / 2 : ℚ) * (1 / 2)) +
          MonoidAlgebra.single (.a 2) ((1 / 2 : ℚ) * (1 / 2))) := by
    abel
  rw [h1, ← MonoidAlgebra.single_add, ← MonoidAlgebra.single_add]
  norm_num

/-- Idempotence $e_-^2 = e_-$. -/
theorem eMinus_mul_self : eMinus * eMinus = eMinus := by
  simp only [eMinus, sub_mul, mul_sub, MonoidAlgebra.single_mul_single, one_mul, mul_one,
    q8_a_two_sq_eq_one]
  have h1 :
      MonoidAlgebra.single (1 : QuaternionGroup 2) ((1 / 2 : ℚ) * (1 / 2)) -
          MonoidAlgebra.single (.a 2) ((1 / 2 : ℚ) * (1 / 2)) -
        (MonoidAlgebra.single (.a 2) ((1 / 2 : ℚ) * (1 / 2)) -
          MonoidAlgebra.single 1 ((1 / 2 : ℚ) * (1 / 2))) =
      (MonoidAlgebra.single (1 : QuaternionGroup 2) ((1 / 2 : ℚ) * (1 / 2)) +
          MonoidAlgebra.single 1 ((1 / 2 : ℚ) * (1 / 2))) -
        (MonoidAlgebra.single (.a 2) ((1 / 2 : ℚ) * (1 / 2)) +
          MonoidAlgebra.single (.a 2) ((1 / 2 : ℚ) * (1 / 2))) := by
    abel
  rw [h1, ← MonoidAlgebra.single_add, ← MonoidAlgebra.single_add]
  norm_num

/-- Partition of unity $e_+ + e_- = 1$. -/
theorem ePlus_add_eMinus : ePlus + eMinus = 1 := by
  have h1 : ePlus + eMinus =
      MonoidAlgebra.single (1 : QuaternionGroup 2) (1 / 2 : ℚ) +
        MonoidAlgebra.single 1 (1 / 2 : ℚ) := by
    simp only [ePlus, eMinus]
    abel
  rw [h1, ← MonoidAlgebra.single_add, MonoidAlgebra.one_def]
  norm_num

/-- `MonoidAlgebra ℚ (QuaternionGroup 2)` has nontrivial zero-divisors (`ePlus * eMinus = 0`). -/
theorem rat_q8_exists_mul_eq_zero :
    ∃ x y : MonoidAlgebra ℚ (QuaternionGroup 2), x ≠ 0 ∧ y ≠ 0 ∧ x * y = 0 :=
  ⟨ePlus, eMinus, ePlus_ne_zero, eMinus_ne_zero, ePlus_mul_eMinus⟩

/-- The rational quaternion division ring `ℍ[ℚ]` is reduced and non-commutative, hence not
centrally essential. -/
theorem not_isCentrallyEssential_quaternion_rat : ¬ IsCentrallyEssential ℍ[ℚ] := by
  intro hce
  have hcomm : IsMulCommutative ℍ[ℚ] := IsCentrallyEssential.isMulCommutative_of_isReduced
  have hij : (⟨0, 1, 0, 0⟩ : ℍ[ℚ]) * ⟨0, 0, 1, 0⟩ = ⟨0, 0, 1, 0⟩ * ⟨0, 1, 0, 0⟩ :=
    hcomm.is_comm.comm _ _
  have himK := congrArg QuaternionAlgebra.imK hij
  norm_num at himK

/-- Existence of a nontrivial non-commutative additively cancellative Chermnykh-reduced centrally
essential semiring without zero-divisors. -/
theorem exists_noncommutative_cancelAdd_chermnykhReduced_centrallyEssential :
    ∃ (S : Type) (_ : Semiring S),
      Nontrivial S ∧ ¬ IsMulCommutative S ∧ IsCancelAdd S ∧ IsChermnykhReduced S ∧
        IsCentrallyEssential S ∧ NoZeroDivisors S :=
  ⟨MonoidAlgebra ℚ≥0 (QuaternionGroup 2), inferInstance, inferInstance,
    MonoidAlgebra.not_isMulCommutative_nnrat_quaternionGroupTwo, inferInstance,
    MonoidAlgebra.isChermnykhReduced_nnrat_quaternionGroupTwo,
    MonoidAlgebra.isCentrallyEssential_nnrat_quaternionGroupTwo,
    MonoidAlgebra.noZeroDivisors_nnrat_quaternionGroupTwo⟩

end Papers.arxiv_2204_10503
