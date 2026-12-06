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
public import Mathlib.Algebra.Group.IsCommutative
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Data.NNRat.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.LinearAlgebra.Matrix.Block
public import Papers.arxiv_2204_10503.Example25
public import Papers.arxiv_2204_10503.Example26Ring
public import Papers.arxiv_2204_10503.Example26Subsemirings
public import Papers.arxiv_2204_10503.SubsetSemiring

import Mathlib.Tactic.Abel
import Mathlib.Tactic.TFAE
import Papers.arxiv_2204_10503.QuaternionSemiring

/-!
# Centrally Essential Semirings: Main Results

This file assembles the complete paper-level formalization of Oleg Lyubimtsev and Askar
Tuganbaev, *Centrally Essential Semirings* (`arXiv:2204.10503`), connecting the general structure
theorems in `PaperLib.Algebra.Semiring.CentrallyEssential` with the concrete counterexamples
and separating witnesses in `SubsetSemiring`, `Example25`, `Example26Ring`, `Example26Subsemirings`,
and `QuaternionSemiring`.

## Main declarations

* `Papers.arxiv_2204_10503.chermnykhReduced_iff_isReduced_ring`,
  `Papers.arxiv_2204_10503.isCancelAdd_of_isRingOfDifferences`,
  `Papers.arxiv_2204_10503.ringOfDifferences_unique_over`,
  `Papers.arxiv_2204_10503.oneSidedZeroDivisor_iff_twoSidedZeroDivisor`,
  `Papers.arxiv_2204_10503.exists_mul_eq_zero_central_of_left_or_right`: ring specialization of
  Chermnykh-reducedness, uniqueness of rings of differences over `S`, and two-sidedness of
  one-sided zero-divisors in centrally essential semirings.
* `Papers.arxiv_2204_10503.theorem_1_2_existence`,
  `Papers.arxiv_2204_10503.theorem_1_2_grothendieck`,
  `Papers.arxiv_2204_10503.theorem_1_2_ringOfDifferences`: existence of a non-commutative
  additively cancellative reduced centrally essential semiring without zero-divisors, and
  characterization of commutativity via central essentiality of the ring of differences.
* `Papers.arxiv_2204_10503.proposition_2_1_grothendieck`,
  `Papers.arxiv_2204_10503.proposition_2_1_tfae`,
  `Papers.arxiv_2204_10503.remark_2_2_subsetSemiring`,
  `Papers.arxiv_2204_10503.remark_2_2_quaternionSemiring`: four-way semiprime equivalence for
  additively cancellative semisubtractive centrally essential semirings and separating witnesses.
* `Papers.arxiv_2204_10503.proposition_2_3_complementedIdempotent`,
  `Papers.arxiv_2204_10503.proposition_2_3`,
  `Papers.arxiv_2204_10503.corollary_2_4_matrix`,
  `Papers.arxiv_2204_10503.corollary_2_4_upperTriangular`,
  `Papers.arxiv_2204_10503.erratum_corollary_2_4_trivial_semiring`: centrality of complemented
  idempotents, non-central-essentiality of matrix and upper-triangular matrix semirings for ranks
  `n ≥ 2` over nontrivial additively cancellative semirings, and the trivial-semiring
  counterexample `ZMod 1`.
* `Papers.arxiv_2204_10503.example_2_5_summary`,
  `Papers.arxiv_2204_10503.example_2_6_summary`,
  `Papers.arxiv_2204_10503.lemma_2_7_grothendieck`,
  `Papers.arxiv_2204_10503.lemma_2_7_ringOfDifferences`,
  `Papers.arxiv_2204_10503.proposition_2_8_grothendieck`,
  `Papers.arxiv_2204_10503.proposition_2_8`,
  `Papers.arxiv_2204_10503.nonCancelAdd_grothendieck_witness`: matrix ring-of-differences
  examples, center preservation into rings of differences, commutativity when the ring of
  differences has no zero-divisors, and a non-cancellative sharpness witness.
* `Papers.arxiv_2204_10503.proposition_3_1_noZeroDivisors`,
  `Papers.arxiv_2204_10503.proposition_3_1_groupSemiring`: absence of zero-divisors and central
  essentiality of group semirings of finite nilpotent groups of class at most `2` over commutative
  zero-sum-free domains.
* `Papers.arxiv_2204_10503.remark_4_1_leftCancelMulZero`,
  `Papers.arxiv_2204_10503.remark_4_1_rightCancelMulZero`,
  `Papers.arxiv_2204_10503.corollary_4_1_divisionSemiring`,
  `Papers.arxiv_2204_10503.divisionSemiringToSemifield`,
  `Papers.arxiv_2204_10503.divisionSemiring_non_ring_witnesses`: commutativity of
  multiplicatively cancellative centrally essential semirings and division semirings, with strict
  semiring witnesses `ℚ≥0` and `BoolSemifield`.

## Source correspondence

* `main.tex`:
  * Section 1 (lines 65–71): `chermnykhReduced_iff_isReduced_ring`,
    `isCancelAdd_of_isRingOfDifferences`, `ringOfDifferences_unique_over`,
    `oneSidedZeroDivisor_iff_twoSidedZeroDivisor`,
    `exists_mul_eq_zero_central_of_left_or_right`, `theorem_1_2_existence`,
    `theorem_1_2_grothendieck`, `theorem_1_2_ringOfDifferences`.
  * Section 2 (lines 79–180): `proposition_2_1_grothendieck`, `proposition_2_1_tfae`,
    `remark_2_2_subsetSemiring`, `remark_2_2_quaternionSemiring`,
    `proposition_2_3_complementedIdempotent`, `proposition_2_3`, `corollary_2_4_matrix`,
    `corollary_2_4_upperTriangular`, `example_2_5_summary`, `example_2_6_summary`,
    `lemma_2_7_grothendieck`, `lemma_2_7_ringOfDifferences`, `proposition_2_8_grothendieck`,
    `proposition_2_8`.
  * Section 3 (lines 191–237): `proposition_3_1_noZeroDivisors`,
    `proposition_3_1_groupSemiring`, `isReduced_of_isRingOfDifferences`,
    `theorem_1_2_existence`, `theorem_1_2_grothendieck`, `theorem_1_2_ringOfDifferences`.
  * Section 4 (lines 245–260): `remark_4_1_leftCancelMulZero`, `remark_4_1_rightCancelMulZero`,
    `corollary_4_1_divisionSemiring`, `divisionSemiringToSemifield`. Open Questions 4.2 and 4.3
    are recorded as open problems in `README.md`.

## Formalization Notes

* Corollary 2.4 (`main.tex`, line 115) omits the nontriviality hypothesis `1 ≠ 0` (`[Nontrivial S]`)
  for `S`. Over the trivial additively cancellative semiring `ZMod 1`, `Matrix (Fin n) (Fin n)
  (ZMod 1)` and `Matrix.blockTriangularSubsemiring (ZMod 1) id` are singletons and therefore
  vacuously centrally essential (`erratum_corollary_2_4_trivial_semiring`).
* Example 2.5 (`main.tex`, line 151) incorrectly states `D(S) = M_3(ℤ)` and cites non-central
  idempotents as the obstruction to central essentiality of `D(S)`; see `Example25.lean` and
  `example_2_5_summary`.
-/

public section

namespace Papers.arxiv_2204_10503

open Semiring RingHom
open scoped NNRat

/-! ### Preliminaries, Rings of Differences, Zero-Divisors, and Main Equivalence -/

/-- For a unital ring `R`, Chermnykh-reducedness (`x^2 + y^2 = x*y + y*x → x = y`) coincides with
standard reducedness (`IsReduced R`, absence of nonzero nilpotents). -/
theorem chermnykhReduced_iff_isReduced_ring {R : Type*} [Ring R] :
    IsChermnykhReduced R ↔ IsReduced R :=
  isChermnykhReduced_iff_isReduced_of_ring

/-- Any semiring `S` admitting a ring of differences `ι : S →+* R` is additively cancellative. -/
theorem isCancelAdd_of_isRingOfDifferences {S R : Type*} [Semiring S] [Ring R] {ι : S →+* R}
    (hD : IsRingOfDifferences ι) : IsCancelAdd S where
  add_left_cancel a b c hab := by
    change a + b = a + c at hab
    exact hD.injective (add_left_cancel (a := ι a) (by rw [← map_add, ← map_add, hab]))
  add_right_cancel a b c hab := by
    change b + a = c + a at hab
    exact hD.injective (add_right_cancel (b := ι a) (by rw [← map_add, ← map_add, hab]))

/-- Uniqueness of the ring of differences up to isomorphism over `S`: for any two rings of
differences `ι₁ : S →+* R₁` and `ι₂ : S →+* R₂`, there exists a unique ring isomorphism
`e : R₁ ≃+* R₂` satisfying `e (ι₁ s) = ι₂ s` for all `s : S`. -/
theorem ringOfDifferences_unique_over {S R₁ R₂ : Type*} [Semiring S] [Ring R₁] [Ring R₂]
    {ι₁ : S →+* R₁} {ι₂ : S →+* R₂}
    (h₁ : IsRingOfDifferences ι₁) (h₂ : IsRingOfDifferences ι₂) :
    ∃! e : R₁ ≃+* R₂, ∀ s : S, e (ι₁ s) = ι₂ s := by
  let e₁ := Algebra.GrothendieckAddGroup.ringOfDifferencesEquiv h₁.injective h₁.exists_eq_sub
  let e₂ := Algebra.GrothendieckAddGroup.ringOfDifferencesEquiv h₂.injective h₂.exists_eq_sub
  let e : R₁ ≃+* R₂ := e₁.symm.trans e₂
  refine ⟨e, fun s ↦ ?_, fun e' he' ↦ ?_⟩
  · have hsymm : e₁.symm (ι₁ s) = Algebra.GrothendieckAddGroup.ofRingHom s := by
      apply e₁.injective
      rw [e₁.apply_symm_apply, Algebra.GrothendieckAddGroup.ringOfDifferencesEquiv_ofRingHom]
    change e₂ (e₁.symm (ι₁ s)) = ι₂ s
    rw [hsymm, Algebra.GrothendieckAddGroup.ringOfDifferencesEquiv_ofRingHom]
  · ext a
    obtain ⟨x, y, rfl⟩ := h₁.exists_eq_sub a
    have hsymm_x : e₁.symm (ι₁ x) = Algebra.GrothendieckAddGroup.ofRingHom x := by
      apply e₁.injective
      rw [e₁.apply_symm_apply, Algebra.GrothendieckAddGroup.ringOfDifferencesEquiv_ofRingHom]
    have hsymm_y : e₁.symm (ι₁ y) = Algebra.GrothendieckAddGroup.ofRingHom y := by
      apply e₁.injective
      rw [e₁.apply_symm_apply, Algebra.GrothendieckAddGroup.ringOfDifferencesEquiv_ofRingHom]
    have hex : e (ι₁ x) = ι₂ x := by
      change e₂ (e₁.symm (ι₁ x)) = ι₂ x
      rw [hsymm_x, Algebra.GrothendieckAddGroup.ringOfDifferencesEquiv_ofRingHom]
    have hey : e (ι₁ y) = ι₂ y := by
      change e₂ (e₁.symm (ι₁ y)) = ι₂ y
      rw [hsymm_y, Algebra.GrothendieckAddGroup.ringOfDifferencesEquiv_ofRingHom]
    rw [map_sub, map_sub, he' x, he' y, hex, hey]

/-- In a centrally essential semiring, one-sided zero-divisors are two-sided: `a` is a left
zero-divisor if and only if `a` is a right zero-divisor. -/
theorem oneSidedZeroDivisor_iff_twoSidedZeroDivisor {S : Type*} [Semiring S]
    [IsCentrallyEssential S] (a : S) :
    (∃ b : S, b ≠ 0 ∧ a * b = 0) ↔ (∃ c : S, c ≠ 0 ∧ c * a = 0) := by
  constructor
  · rintro ⟨b, hb, hab⟩
    obtain ⟨c, _, hc0, hca⟩ := IsCentrallyEssential.exists_mul_eq_zero_right_of_left hb hab
    exact ⟨c, hc0, hca⟩
  · rintro ⟨b, hb, hba⟩
    obtain ⟨c, _, hc0, hac⟩ := IsCentrallyEssential.exists_mul_eq_zero_left_of_right hb hba
    exact ⟨c, hc0, hac⟩

/-- In a centrally essential semiring, every left or right zero-divisor is annihilated on both
sides by a nonzero central element. -/
theorem exists_mul_eq_zero_central_of_left_or_right {S : Type*} [Semiring S]
    [IsCentrallyEssential S] (a : S) :
    ((∃ b : S, b ≠ 0 ∧ a * b = 0) →
      ∃ c ∈ Subsemiring.center S, c ≠ 0 ∧ c * a = 0 ∧ a * c = 0) ∧
    ((∃ b : S, b ≠ 0 ∧ b * a = 0) →
      ∃ c ∈ Subsemiring.center S, c ≠ 0 ∧ c * a = 0 ∧ a * c = 0) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨b, hb, hab⟩
    obtain ⟨c, hc, hc0, hca⟩ := IsCentrallyEssential.exists_mul_eq_zero_right_of_left hb hab
    exact ⟨c, hc, hc0, hca, (Subsemiring.mem_center_iff.mp hc a).symm ▸ hca⟩
  · rintro ⟨b, hb, hba⟩
    obtain ⟨c, hc, hc0, hac⟩ := IsCentrallyEssential.exists_mul_eq_zero_left_of_right hb hba
    exact ⟨c, hc, hc0, (Subsemiring.mem_center_iff.mp hc a) ▸ hac, hac⟩

/-- If `ι : S →+* R` exhibits `R` as a ring of differences of a Chermnykh-reduced semiring `S`,
then `R` is a reduced ring (`IsReduced R`). -/
theorem isReduced_of_isRingOfDifferences {S R : Type*} [Semiring S] [Ring R]
    [IsChermnykhReduced S] {ι : S →+* R} (hD : IsRingOfDifferences ι) : IsReduced R := by
  rw [isReduced_iff_pow_one_lt 2 one_lt_two]
  intro a ha
  obtain ⟨x, y, rfl⟩ := hD.exists_eq_sub a
  have hdiff : ι (x ^ 2 + y ^ 2) - ι (x * y + y * x) = 0 := by
    rw [map_add, map_add, map_pow, map_pow, map_mul, map_mul]
    have hsq : (ι x - ι y) ^ 2 = ι x ^ 2 + ι y ^ 2 - (ι x * ι y + ι y * ι x) := by
      simp only [sq, sub_mul, mul_sub]
      abel
    rwa [← hsq]
  have heq : x ^ 2 + y ^ 2 = x * y + y * x := hD.injective (sub_eq_zero.mp hdiff)
  rw [IsChermnykhReduced.eq_of_sq_add_sq_eq_mul_add_mul heq, sub_self]

/-- Existence of a nontrivial, non-commutative, additively cancellative, Chermnykh-reduced (and
hence reduced), centrally essential semiring without zero-divisors, witnessed by
`MonoidAlgebra ℚ≥0 (QuaternionGroup 2)`. -/
theorem theorem_1_2_existence :
    ∃ (S : Type) (_ : Semiring S),
      Nontrivial S ∧ ¬ IsMulCommutative S ∧ IsCancelAdd S ∧ IsChermnykhReduced S ∧
        IsReduced S ∧ IsCentrallyEssential S ∧ NoZeroDivisors S :=
  ⟨MonoidAlgebra ℚ≥0 (QuaternionGroup 2), inferInstance, inferInstance,
    MonoidAlgebra.not_isMulCommutative_nnrat_quaternionGroupTwo, inferInstance,
    MonoidAlgebra.isChermnykhReduced_nnrat_quaternionGroupTwo,
    isReduced_nnrat_q8,
    MonoidAlgebra.isCentrallyEssential_nnrat_quaternionGroupTwo,
    MonoidAlgebra.noZeroDivisors_nnrat_quaternionGroupTwo⟩

/-- An additively cancellative Chermnykh-reduced semiring `S` is commutative if and only if its
Grothendieck ring of differences `Algebra.GrothendieckAddGroup S` is centrally essential. -/
theorem theorem_1_2_grothendieck {S : Type*} [Semiring S] [IsCancelAdd S]
    [IsChermnykhReduced S] :
    IsMulCommutative S ↔ IsCentrallyEssential (Algebra.GrothendieckAddGroup S) :=
  Algebra.GrothendieckAddGroup.isMulCommutative_iff_isCentrallyEssential

/-- For any Chermnykh-reduced semiring `S` with ring of differences `ι : S →+* R`, `S` is
commutative if and only if `R` is centrally essential. -/
theorem theorem_1_2_ringOfDifferences {S R : Type*} [Semiring S] [Ring R]
    [IsChermnykhReduced S] {ι : S →+* R} (hD : IsRingOfDifferences ι) :
    IsMulCommutative S ↔ IsCentrallyEssential R := by
  constructor
  · intro hcomm
    have hcommR : IsMulCommutative R := by
      refine IsMulCommutative.of_comm fun a b ↦ ?_
      obtain ⟨x₁, y₁, rfl⟩ := hD.exists_eq_sub a
      obtain ⟨x₂, y₂, rfl⟩ := hD.exists_eq_sub b
      simp only [sub_mul, mul_sub, ← map_mul]
      rw [mul_comm' x₁ x₂, mul_comm' y₁ x₂, mul_comm' x₁ y₂, mul_comm' y₁ y₂]
      abel
    exact IsCentrallyEssential.of_isMulCommutative
  · intro _
    have hredR : IsReduced R := isReduced_of_isRingOfDifferences hD
    have hcommR : IsMulCommutative R := IsCentrallyEssential.isMulCommutative_of_isReduced
    exact IsMulCommutative.of_comm fun a b ↦
      hD.injective (by rw [map_mul, map_mul, mul_comm'])

/-! ### Additively Cancellative Centrally Essential Semirings -/

/-- The Grothendieck ring of differences `Algebra.GrothendieckAddGroup S` of an additively
cancellative, semisubtractive, centrally essential semiring `S` is centrally essential. -/
theorem proposition_2_1_grothendieck {S : Type*} [Semiring S] [IsCancelAdd S]
    [IsSemisubtractive S] [IsCentrallyEssential S] :
    IsCentrallyEssential (Algebra.GrothendieckAddGroup S) :=
  IsCentrallyEssential.grothendieckAddGroup

/-- In an additively cancellative, semisubtractive, centrally essential semiring `S` with center
`C`, semiprimeness of `S`, semiprimeness of `C`, absence of nonzero nilpotents (`IsReduced S`),
and commutativity together with absence of nonzero nilpotents are equivalent. -/
theorem proposition_2_1_tfae {S : Type*} [Semiring S] [IsCancelAdd S] [IsSemisubtractive S]
    [IsCentrallyEssential S] :
    List.TFAE
      [ IsSemiprimeSemiring S,
        IsSemiprimeSemiring (Subsemiring.center S),
        IsReduced S,
        IsMulCommutative S ∧ IsReduced S ] :=
  IsCentrallyEssential.semiprime_tfae

/-- `SubsetSemiring` is centrally essential, semiprime, has semiprime center, and is reduced
(`IsReduced`), yet is neither additively cancellative, nor semisubtractive, nor commutative,
showing that the four-way semiprime equivalence fails without additive cancellativity and
semisubtractivity. -/
theorem remark_2_2_subsetSemiring :
    IsCentrallyEssential SubsetSemiring ∧
      IsSemiprimeSemiring SubsetSemiring ∧
      IsSemiprimeSemiring (Subsemiring.center SubsetSemiring) ∧
      IsReduced SubsetSemiring ∧
      ¬ IsCancelAdd SubsetSemiring ∧
      ¬ IsSemisubtractive SubsetSemiring ∧
      ¬ IsMulCommutative SubsetSemiring :=
  ⟨inferInstance, inferInstance, IsSemiprimeSemiring.center, inferInstance,
    SubsetSemiring.not_isCancelAdd_subsetSemiring,
    SubsetSemiring.not_isSemisubtractive_subsetSemiring,
    SubsetSemiring.not_isMulCommutative_subsetSemiring⟩

/-- `MonoidAlgebra ℚ≥0 (QuaternionGroup 2)` is centrally essential, has no zero-divisors (hence is
reduced and semiprime with semiprime center), and is additively cancellative, yet is neither
semisubtractive nor commutative. -/
theorem remark_2_2_quaternionSemiring :
    IsCentrallyEssential (MonoidAlgebra ℚ≥0 (QuaternionGroup 2)) ∧
      NoZeroDivisors (MonoidAlgebra ℚ≥0 (QuaternionGroup 2)) ∧
      IsSemiprimeSemiring (MonoidAlgebra ℚ≥0 (QuaternionGroup 2)) ∧
      IsSemiprimeSemiring (Subsemiring.center (MonoidAlgebra ℚ≥0 (QuaternionGroup 2))) ∧
      IsReduced (MonoidAlgebra ℚ≥0 (QuaternionGroup 2)) ∧
      IsCancelAdd (MonoidAlgebra ℚ≥0 (QuaternionGroup 2)) ∧
      ¬ IsSemisubtractive (MonoidAlgebra ℚ≥0 (QuaternionGroup 2)) ∧
      ¬ IsMulCommutative (MonoidAlgebra ℚ≥0 (QuaternionGroup 2)) :=
  ⟨MonoidAlgebra.isCentrallyEssential_nnrat_quaternionGroupTwo,
    MonoidAlgebra.noZeroDivisors_nnrat_quaternionGroupTwo,
    isSemiprimeSemiring_nnrat_q8,
    @IsSemiprimeSemiring.center _ _ isSemiprimeSemiring_nnrat_q8,
    isReduced_nnrat_q8,
    inferInstance,
    MonoidAlgebra.not_isSemisubtractive_nnrat_quaternionGroupTwo,
    MonoidAlgebra.not_isMulCommutative_nnrat_quaternionGroupTwo⟩

/-- In an additively cancellative centrally essential semiring `S`, any complemented idempotent `e`
belongs to `Subsemiring.center S`. -/
theorem proposition_2_3_complementedIdempotent {S : Type*} [Semiring S] [IsCancelAdd S]
    [IsCentrallyEssential S] {e : S} (he : IsComplementedIdempotent e) :
    e ∈ Subsemiring.center S :=
  he.mem_center_of_isCentrallyEssential

/-- In an additively cancellative centrally essential semiring `S`, any idempotent `e` with an
idempotent complement `f` (`e + f = 1`) belongs to `Subsemiring.center S`. -/
theorem proposition_2_3 {S : Type*} [Semiring S] [IsCancelAdd S] [IsCentrallyEssential S]
    {e f : S} (he : e * e = e) (hf : f * f = f) (hsum : e + f = 1) :
    e ∈ Subsemiring.center S :=
  (IsComplementedIdempotent.of_add_eq_one he hf hsum).mem_center_of_isCentrallyEssential

/-- For `2 ≤ n` and any nontrivial additively cancellative semiring `S`, `Matrix (Fin n) (Fin n) S`
is not centrally essential. -/
theorem corollary_2_4_matrix {n : ℕ} {S : Type*} [Semiring S] [IsCancelAdd S] [Nontrivial S]
    (hn : 2 ≤ n) : ¬ IsCentrallyEssential (Matrix (Fin n) (Fin n) S) :=
  Matrix.not_isCentrallyEssential_fin hn

/-- For `2 ≤ n` and any nontrivial additively cancellative semiring `S`,
`Matrix.blockTriangularSubsemiring S id` is not centrally essential. -/
theorem corollary_2_4_upperTriangular {n : ℕ} {S : Type*} [Semiring S] [IsCancelAdd S]
    [Nontrivial S] (hn : 2 ≤ n) :
    ¬ IsCentrallyEssential (Matrix.blockTriangularSubsemiring S (_root_.id : Fin n → Fin n)) :=
  Matrix.not_isCentrallyEssential_blockTriangular_fin hn

/-- Over the trivial additively cancellative semiring `ZMod 1`, both `Matrix (Fin n) (Fin n)
(ZMod 1)` and `Matrix.blockTriangularSubsemiring (ZMod 1) id` are singletons and therefore
vacuously centrally essential for every `n : ℕ`. -/
theorem erratum_corollary_2_4_trivial_semiring (n : ℕ) :
    IsCancelAdd (ZMod 1) ∧
      IsCentrallyEssential (Matrix (Fin n) (Fin n) (ZMod 1)) ∧
      IsCentrallyEssential
        (Matrix.blockTriangularSubsemiring (ZMod 1) (_root_.id : Fin n → Fin n)) :=
  ⟨inferInstance, IsCentrallyEssential.of_subsingleton, IsCentrallyEssential.of_subsingleton⟩

/-- `S₂₅` is a non-commutative, additively cancellative, centrally essential `3 × 3` matrix
semiring whose ring of differences `D(S₂₅) ≃+* R₂₅` is strictly contained in `T_3(ℤ)` and `M_3(ℤ)`,
is not abstractly isomorphic to `M_3(ℤ)`, has only trivial central idempotents `{0, 1}`, and is not
centrally essential. -/
theorem example_2_5_summary :
    ¬ IsMulCommutative S₂₅ ∧
      IsCancelAdd S₂₅ ∧
      IsCentrallyEssential S₂₅ ∧
      IsRingOfDifferences incl₂₅ ∧
      R₂₅.toSubsemiring < Matrix.blockTriangularSubsemiring ℤ (_root_.id : Fin 3 → Fin 3) ∧
      IsEmpty (Algebra.GrothendieckAddGroup S₂₅ ≃+* Matrix (Fin 3) (Fin 3) ℤ) ∧
      (∀ e : R₂₅, e * e = e → e ∈ Subring.center R₂₅) ∧
      ¬ IsCentrallyEssential R₂₅ ∧
      ¬ IsCentrallyEssential (Algebra.GrothendieckAddGroup S₂₅) :=
  ⟨not_isMulCommutative_S₂₅, inferInstance, inferInstance, isRingOfDifferences_incl₂₅,
    R₂₅_lt_blockTriangular, isEmpty_grothendieck_S₂₅_ringEquiv_matrix,
    fun _ he ↦ R₂₅_idempotent_mem_center he, not_isCentrallyEssential_R₂₅,
    not_isCentrallyEssential_grothendieck_S₂₅⟩

/-- `R₂₆` is a non-commutative centrally essential `7 × 7` integer matrix ring serving as the ring
of differences for two proper subsemirings `S₁ < S₂ < R₂₆`, where `S₁` has no zero-divisors and
fails central essentiality while `S₂` is non-commutative and centrally essential. -/
theorem example_2_6_summary :
    ¬ IsMulCommutative R₂₆ ∧
      IsCentrallyEssential R₂₆ ∧
      S₁ < S₂ ∧
      S₂ < R₂₆.toSubsemiring ∧
      IsRingOfDifferences incl₁ ∧
      IsRingOfDifferences incl₂ ∧
      NoZeroDivisors S₁ ∧
      ¬ IsCentrallyEssential S₁ ∧
      IsCentrallyEssential (Algebra.GrothendieckAddGroup S₁) ∧
      ¬ IsMulCommutative S₂ ∧
      IsCentrallyEssential S₂ ∧
      IsCentrallyEssential (Algebra.GrothendieckAddGroup S₂) :=
  ⟨not_isMulCommutative_R₂₆, inferInstance, S₁_lt_S₂, S₂_lt_R₂₆, isRingOfDifferences_incl₁,
    isRingOfDifferences_incl₂, inferInstance, not_isCentrallyEssential_S₁,
    isCentrallyEssential_grothendieck_S₁, not_isMulCommutative_S₂, inferInstance,
    isCentrallyEssential_grothendieck_S₂⟩

/-- Every central element of `S` maps into the center of `Algebra.GrothendieckAddGroup S`. -/
theorem lemma_2_7_grothendieck {S : Type*} [Semiring S] {c : S}
    (hc : c ∈ Subsemiring.center S) :
    Algebra.GrothendieckAddGroup.ofRingHom c ∈ Subring.center (Algebra.GrothendieckAddGroup S) :=
  Algebra.GrothendieckAddGroup.ofRingHom_mem_center_of_mem_center hc

/-- For any ring of differences `ι : S →+* R` of `S`, every central element of `S` maps into
`Subring.center R`. -/
theorem lemma_2_7_ringOfDifferences {S R : Type*} [Semiring S] [Ring R]
    {ι : S →+* R} (hD : IsRingOfDifferences ι) {c : S} (hc : c ∈ Subsemiring.center S) :
    ι c ∈ Subring.center R := by
  rw [Subring.mem_center_iff]
  intro a
  obtain ⟨x, y, rfl⟩ := hD.exists_eq_sub a
  rw [sub_mul, mul_sub, ← map_mul, ← map_mul, ← map_mul, ← map_mul,
    Subsemiring.mem_center_iff.mp hc x, Subsemiring.mem_center_iff.mp hc y]

/-- Every semiring `S` admitting a ring of differences `ι : S →+* R` without zero-divisors also
has no zero-divisors. -/
theorem noZeroDivisors_of_isRingOfDifferences {S R : Type*} [Semiring S] [Ring R]
    [NoZeroDivisors R] {ι : S →+* R} (hD : IsRingOfDifferences ι) : NoZeroDivisors S :=
  hD.injective.noZeroDivisors ι (map_zero ι) (map_mul ι)

/-- An additively cancellative centrally essential semiring `S` whose Grothendieck ring of
differences has no zero-divisors (which automatically implies `NoZeroDivisors S`) is commutative. -/
theorem proposition_2_8_grothendieck {S : Type*} [Semiring S] [IsCancelAdd S]
    [IsCentrallyEssential S] (hnz : NoZeroDivisors (Algebra.GrothendieckAddGroup S)) :
    IsMulCommutative S :=
  IsCentrallyEssential.isMulCommutative_of_noZeroDivisors_grothendieck hnz

/-- If `S` is a centrally essential semiring whose ring of differences `ι : S →+* R` has no
zero-divisors (which automatically implies `NoZeroDivisors S`), then `S` is commutative. -/
theorem proposition_2_8 {S R : Type*} [Semiring S] [Ring R] [IsCentrallyEssential S]
    [NoZeroDivisors R] {ι : S →+* R} (hD : IsRingOfDifferences ι) :
    IsMulCommutative S := by
  let _ : NoZeroDivisors S := noZeroDivisors_of_isRingOfDifferences hD
  have hceR : IsCentrallyEssential R := by
    refine isCentrallyEssential_iff.mpr fun a ha ↦ ?_
    obtain ⟨x, y, rfl⟩ := hD.exists_eq_sub a
    rcases subsingleton_or_nontrivial S with hS | hS
    · exact False.elim (ha (by rw [Subsingleton.elim x y, sub_self]))
    · have hc_x : ∃ c ∈ Subsemiring.center S, c ≠ 0 ∧ x * c ∈ Subsemiring.center S := by
        by_cases hx0 : x = 0
        · refine ⟨1, one_mem _, one_ne_zero, ?_⟩
          rw [hx0, MulZeroClass.zero_mul]
          exact zero_mem _
        · obtain ⟨c, hc, hc0, hxc, _⟩ := IsCentrallyEssential.exists_mul_mem_center hx0
          exact ⟨c, hc, hc0, hxc⟩
      have hf_y : ∃ f ∈ Subsemiring.center S, f ≠ 0 ∧ y * f ∈ Subsemiring.center S := by
        by_cases hy0 : y = 0
        · refine ⟨1, one_mem _, one_ne_zero, ?_⟩
          rw [hy0, MulZeroClass.zero_mul]
          exact zero_mem _
        · obtain ⟨f, hf, hf0, hyf, _⟩ := IsCentrallyEssential.exists_mul_mem_center hy0
          exact ⟨f, hf, hf0, hyf⟩
      obtain ⟨c, hcC, hc0, hxcC⟩ := hc_x
      obtain ⟨f, hfC, hf0, hyfC⟩ := hf_y
      have hcf0 : c * f ≠ 0 := mul_ne_zero hc0 hf0
      have hcfC : c * f ∈ Subsemiring.center S := mul_mem hcC hfC
      have hprodC : (ι x - ι y) * ι (c * f) ∈ Subring.center R := by
        have hid : (ι x - ι y) * ι (c * f) = ι ((x * c) * f) - ι ((y * f) * c) := by
          rw [sub_mul, ← map_mul, ← map_mul, mul_assoc x c f,
            ← Subsemiring.mem_center_iff.mp hcC f, mul_assoc y f c]
        rw [hid]
        exact sub_mem
          (lemma_2_7_ringOfDifferences hD (mul_mem hxcC hfC))
          (lemma_2_7_ringOfDifferences hD (mul_mem hyfC hcC))
      have hicfC : ι (c * f) ∈ Subring.center R := lemma_2_7_ringOfDifferences hD hcfC
      have hicf0 : ι (c * f) ≠ 0 :=
        fun h ↦ hcf0 (hD.injective (h.trans (map_zero ι).symm))
      refine ⟨ι (c * f), ?_, (ι x - ι y) * ι (c * f), ?_, hicf0, mul_ne_zero ha hicf0, rfl⟩
      · rwa [← Subring.center_toSubsemiring]
      · rwa [← Subring.center_toSubsemiring]
  have hcommR : IsMulCommutative R := IsCentrallyEssential.isMulCommutative_of_isReduced
  exact IsMulCommutative.of_comm fun a b ↦ hD.injective (by rw [map_mul, map_mul, mul_comm'])

/-- Non-cancellative sharpness witness: `MonoidAlgebra BoolSemifield (QuaternionGroup 2)` is a
non-commutative centrally essential semiring without zero-divisors, yet its
`Algebra.GrothendieckAddGroup` collapses to the zero ring (which vacuously has
`NoZeroDivisors`). -/
theorem nonCancelAdd_grothendieck_witness :
    IsCentrallyEssential (MonoidAlgebra BoolSemifield (QuaternionGroup 2)) ∧
      NoZeroDivisors (MonoidAlgebra BoolSemifield (QuaternionGroup 2)) ∧
      ¬ IsMulCommutative (MonoidAlgebra BoolSemifield (QuaternionGroup 2)) ∧
      Subsingleton
        (Algebra.GrothendieckAddGroup (MonoidAlgebra BoolSemifield (QuaternionGroup 2))) ∧
      NoZeroDivisors
        (Algebra.GrothendieckAddGroup (MonoidAlgebra BoolSemifield (QuaternionGroup 2))) := by
  let S := MonoidAlgebra BoolSemifield (QuaternionGroup 2)
  have hce : IsCentrallyEssential S :=
    let _ := QuaternionGroup.isNilpotent_two
    MonoidAlgebra.isCentrallyEssential_of_nilpotencyClass_le_two
      (le_of_eq QuaternionGroup.nilpotencyClass_two)
  have hnz : NoZeroDivisors S := MonoidAlgebra.noZeroDivisors_of_isZeroSumFree
  have hncomm : ¬ IsMulCommutative S := by
    intro h
    have hcomm : MonoidAlgebra.single (.a 1 : QuaternionGroup 2) (1 : BoolSemifield) *
        MonoidAlgebra.single (.xa 0) 1 =
        MonoidAlgebra.single (.xa 0) 1 * MonoidAlgebra.single (.a 1) 1 := h.is_comm.comm _ _
    rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, mul_one,
      QuaternionGroup.a_mul_xa, QuaternionGroup.xa_mul_a] at hcomm
    have heq : (QuaternionGroup.xa (0 - 1) : QuaternionGroup 2) = .xa (0 + 1) :=
      (MonoidAlgebra.single_left_inj (one_ne_zero (α := BoolSemifield))).mp hcomm
    injection heq with hidx
    exact absurd hidx (by decide)
  have hsub : Subsingleton (Algebra.GrothendieckAddGroup S) := by
    refine subsingleton_iff_forall_eq 0 |>.mpr fun z ↦ ?_
    have hof : ∀ x : S, Algebra.GrothendieckAddGroup.of x = 0 := by
      intro x
      have hidem : x + x = 0 + x := by
        rw [zero_add]
        exact MonoidAlgebra.ext (Finsupp.ext fun g ↦ by
          rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, BoolSemifield.add_idem])
      have hsum : Algebra.GrothendieckAddGroup.of x + Algebra.GrothendieckAddGroup.of x =
          0 + Algebra.GrothendieckAddGroup.of x := by
        rw [← map_add, hidem, map_add, map_zero, zero_add]
      exact add_right_cancel hsum
    obtain ⟨a, b, rfl⟩ := Algebra.GrothendieckAddGroup.exists_eq_sub_of z
    rw [hof a, hof b, sub_self]
  exact ⟨hce, hnz, hncomm, hsub, inferInstance⟩

/-! ### Group Semirings of Nilpotency Class at Most Two -/

/-- Monoid algebras over zero-sum-free domains have no nonzero zero-divisors. -/
theorem proposition_3_1_noZeroDivisors {S M : Type*} [Semiring S] [IsZeroSumFree S]
    [NoZeroDivisors S] [Monoid M] :
    NoZeroDivisors (MonoidAlgebra S M) :=
  MonoidAlgebra.noZeroDivisors_of_isZeroSumFree

/-- If `G` is a finite nilpotent group of nilpotency class at most `2` and `S` is a commutative
zero-sum-free semiring without zero-divisors, then the group semiring `MonoidAlgebra S G` is
centrally essential. -/
theorem proposition_3_1_groupSemiring {S G : Type*} [CommSemiring S] [IsZeroSumFree S]
    [NoZeroDivisors S] [Group G] [Group.IsNilpotent G] [Finite G]
    (hG : Group.nilpotencyClass G ≤ 2) :
    IsCentrallyEssential (MonoidAlgebra S G) :=
  MonoidAlgebra.isCentrallyEssential_of_nilpotencyClass_le_two hG

/-! ### Multiplicatively Cancellative Centrally Essential Semirings and Division Semirings -/

/-- Every left multiplicatively cancellative centrally essential semiring is commutative. -/
theorem remark_4_1_leftCancelMulZero {S : Type*} [Semiring S] [IsCentrallyEssential S]
    [IsLeftCancelMulZero S] : IsMulCommutative S :=
  IsCentrallyEssential.isMulCommutative_of_isLeftCancelMulZero

/-- Every right multiplicatively cancellative centrally essential semiring is commutative. -/
theorem remark_4_1_rightCancelMulZero {S : Type*} [Semiring S] [IsCentrallyEssential S]
    [IsRightCancelMulZero S] : IsMulCommutative S :=
  IsCentrallyEssential.isMulCommutative_of_isRightCancelMulZero

/-- Every centrally essential division semiring is multiplicatively commutative. -/
theorem corollary_4_1_divisionSemiring {S : Type*} [DivisionSemiring S] [IsCentrallyEssential S] :
    IsMulCommutative S :=
  IsCentrallyEssential.isMulCommutative_of_divisionSemiring

/-- Canonical upgrade of a centrally essential division semiring `S` to a commutative
`Semifield S`. -/
@[instance_reducible, nolint defsWithUnderscore]
def divisionSemiringToSemifield (S : Type*) [DivisionSemiring S] [IsCentrallyEssential S] :
    Semifield S :=
  IsCentrallyEssential.toSemifield S

/-- Both `ℚ≥0` and `BoolSemifield` are nontrivial centrally essential division semirings (hence
semifields) that are not rings (`1 + y ≠ 0` for every element `y`). -/
theorem divisionSemiring_non_ring_witnesses :
    (Nontrivial ℚ≥0 ∧ IsCentrallyEssential ℚ≥0 ∧ (∀ y : ℚ≥0, (1 : ℚ≥0) + y ≠ 0)) ∧
    (Nontrivial BoolSemifield ∧ IsCentrallyEssential BoolSemifield ∧
      ∀ y : BoolSemifield, (1 : BoolSemifield) + y ≠ 0) :=
  ⟨⟨inferInstance, inferInstance, fun _ h ↦
      one_ne_zero (IsZeroSumFree.eq_zero_of_add_eq_zero_left h)⟩,
   ⟨inferInstance, inferInstance, fun _ h ↦
      one_ne_zero (IsZeroSumFree.eq_zero_of_add_eq_zero_left h)⟩⟩

end Papers.arxiv_2204_10503
