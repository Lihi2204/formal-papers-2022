module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
O. G. Styrt, "Orthogonality graphs of matrices over commutative rings", arXiv:2208.03039
(2022-08-05), https://arxiv.org/abs/2208.03039. Original paper copyright (c) 2022 O. G. Styrt,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.ZeroDivisorCycles
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Ideal.Colon

import Mathlib.Algebra.Ring.Regular

/-!
# Zero-Divisors, Annihilators, and Orthogonality Graphs of Rings

Foundational definitions and graph-metric bridges for the orthogonality graph of a ring and of
matrix rings over commutative rings. All declarations live in `Papers.arxiv_2208_03039`.

## Main declarations

- **Zero-divisors and annihilator ideals** (`Papers.arxiv_2208_03039`):
  `Papers.arxiv_2208_03039.IsLeftZeroDivisor`, `Papers.arxiv_2208_03039.IsRightZeroDivisor`,
  `Papers.arxiv_2208_03039.IsZeroDivisor`, `Papers.arxiv_2208_03039.IsTwoSidedZeroDivisor`,
  `Papers.arxiv_2208_03039.twoSidedZeroDivisors`,
  `Papers.arxiv_2208_03039.nonZeroTwoSidedZeroDivisors`,
  `Papers.arxiv_2208_03039.annihilatorIdeal`,
  `Papers.arxiv_2208_03039.mem_twoSidedZeroDivisors_iff_annihilatorIdeal_ne_bot`,
  `Papers.arxiv_2208_03039.twoSidedZeroDivisors_ne_singleton_zero_iff`,
  `Papers.arxiv_2208_03039.isDomain_iff_nontrivial_and_twoSidedZeroDivisors_eq_singleton_zero`,
  `Papers.arxiv_2208_03039.twoSidedZeroDivisors_eq_zeroDivisors`,
  `Papers.arxiv_2208_03039.nonZeroTwoSidedZeroDivisors_eq_nonZeroZeroDivisors`.
- **Orthogonality relation, orthogonality graph, and distance bridges**:
  `Papers.arxiv_2208_03039.IsOrthogonal`, `Papers.arxiv_2208_03039.orthogonalityGraph`,
  `Papers.arxiv_2208_03039.orthogonalityNeighbors`,
  `Papers.arxiv_2208_03039.orthogonalityGraph_edist_le_two_of_isOrthogonal`,
  `Papers.arxiv_2208_03039.orthogonalityGraph_edist_le_three_of_isOrthogonal`,
  `Papers.arxiv_2208_03039.orthogonalityGraph_edist_le_four_of_isOrthogonal`,
  `Papers.arxiv_2208_03039.exists_isOrthogonal_of_orthogonalityGraph_edist_eq_two`,
  `Papers.arxiv_2208_03039.exists_isOrthogonal_of_orthogonalityGraph_edist_eq_three`,
  `Papers.arxiv_2208_03039.orthogonalityGraphIsoZeroDivisorGraph`.
- **Matrix determinant annihilators, scalar embedding, and zero-divisor-free ideals**:
  `Papers.arxiv_2208_03039.detAnnihilator`, `Papers.arxiv_2208_03039.scalarVertex`,
  `Papers.arxiv_2208_03039.orthogonalityGraphScalarEmbedding`,
  `Papers.arxiv_2208_03039.IdealHasNoZeroDivisors`.
- **Graph radius/diameter remarks and commutative zero-divisor graph diameter**:
  `Papers.arxiv_2208_03039.radius_le_ediam_and_ediam_le_two_mul_radius`,
  `Papers.arxiv_2208_03039.connected_of_ediam_lt_top`,
  `Papers.arxiv_2208_03039.natPathGraph`, `Papers.arxiv_2208_03039.connected_natPathGraph`,
  `Papers.arxiv_2208_03039.ediam_natPathGraph_eq_top`,
  `Papers.arxiv_2208_03039.orthogonalityGraph_preconnected_of_commRing`,
  `Papers.arxiv_2208_03039.orthogonalityGraph_connected_of_commRing`,
  `Papers.arxiv_2208_03039.orthogonalityGraph_ediam_le_three_of_commRing`.

## Source correspondence

- `main.tex` (Section 2, lines 627–708; Section 3, lines 711–723,
  827–829):
  - Zero-divisor conventions (lines 658–672): `Papers.arxiv_2208_03039.IsLeftZeroDivisor`,
    `Papers.arxiv_2208_03039.IsRightZeroDivisor`, `Papers.arxiv_2208_03039.IsZeroDivisor`,
    `Papers.arxiv_2208_03039.IsTwoSidedZeroDivisor`,
    `Papers.arxiv_2208_03039.isLeftZeroDivisor_iff_isRightZeroDivisor`,
    `Papers.arxiv_2208_03039.isZeroDivisor_iff_isLeftZeroDivisor`,
    `Papers.arxiv_2208_03039.isTwoSidedZeroDivisor_iff_isLeftZeroDivisor`,
    `Papers.arxiv_2208_03039.zero_mem_twoSidedZeroDivisors`,
    `Papers.arxiv_2208_03039.isDomain_iff_nontrivial_and_twoSidedZeroDivisors_eq_singleton_zero`.
  - Radius/diameter inequality `\eqref{radi}` (lines 692–694):
    `Papers.arxiv_2208_03039.radius_le_ediam_and_ediam_le_two_mul_radius`.
  - Graph remark (lines 696–698): `Papers.arxiv_2208_03039.connected_of_ediam_lt_top`,
    `Papers.arxiv_2208_03039.natPathGraph`, `Papers.arxiv_2208_03039.connected_natPathGraph`,
    `Papers.arxiv_2208_03039.ediam_natPathGraph_eq_top`.
  - Orthogonality graph & neighborhoods (lines 701–707):
    `Papers.arxiv_2208_03039.IsOrthogonal`, `Papers.arxiv_2208_03039.orthogonalityGraph`,
    `Papers.arxiv_2208_03039.orthogonalityNeighbors`.
  - Annihilator & scalar embedding (lines 713–715): `Papers.arxiv_2208_03039.annihilatorIdeal`,
    `Papers.arxiv_2208_03039.twoSidedZeroDivisors`, `Papers.arxiv_2208_03039.detAnnihilator`,
    `Papers.arxiv_2208_03039.scalarVertex`,
    `Papers.arxiv_2208_03039.orthogonalityGraphScalarEmbedding`.
  - Anderson–Livingston Theorem 2.3 (line 717):
    `Papers.arxiv_2208_03039.orthogonalityGraphIsoZeroDivisorGraph`,
    `Papers.arxiv_2208_03039.orthogonalityGraph_connected_of_commRing`,
    `Papers.arxiv_2208_03039.orthogonalityGraph_ediam_le_three_of_commRing`.
  - Ideal without zero-divisors (lines 827–829):
    `Papers.arxiv_2208_03039.IdealHasNoZeroDivisors`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_03039

/-! ### 1. Zero-divisors in associative and commutative rings -/

section RingZeroDivisors

variable {R : Type*} [Ring R]

/-- An element `a : R` is a *left zero-divisor* if `a * b = 0` for some nonzero `b : R`. -/
def IsLeftZeroDivisor (a : R) : Prop :=
  ∃ b : R, b ≠ 0 ∧ a * b = 0

/-- Definitional unfolding of `IsLeftZeroDivisor`. -/
theorem isLeftZeroDivisor_def (a : R) :
    IsLeftZeroDivisor a = (∃ b : R, b ≠ 0 ∧ a * b = 0) := by
  rw [IsLeftZeroDivisor]

/-- Unfolding equivalence for `IsLeftZeroDivisor`. -/
@[simp, grind =]
theorem isLeftZeroDivisor_iff {a : R} :
    IsLeftZeroDivisor a ↔ ∃ b : R, b ≠ 0 ∧ a * b = 0 := Iff.rfl

/-- An element `a : R` is a *right zero-divisor* if `b * a = 0` for some nonzero `b : R`. -/
def IsRightZeroDivisor (a : R) : Prop :=
  ∃ b : R, b ≠ 0 ∧ b * a = 0

/-- Definitional unfolding of `IsRightZeroDivisor`. -/
theorem isRightZeroDivisor_def (a : R) :
    IsRightZeroDivisor a = (∃ b : R, b ≠ 0 ∧ b * a = 0) := by
  rw [IsRightZeroDivisor]

/-- Unfolding equivalence for `IsRightZeroDivisor`. -/
@[simp, grind =]
theorem isRightZeroDivisor_iff {a : R} :
    IsRightZeroDivisor a ↔ ∃ b : R, b ≠ 0 ∧ b * a = 0 := Iff.rfl

/-- An element `a : R` is a *zero-divisor* if it is a left or right zero-divisor. -/
def IsZeroDivisor (a : R) : Prop :=
  IsLeftZeroDivisor a ∨ IsRightZeroDivisor a

/-- Definitional unfolding of `IsZeroDivisor`. -/
theorem isZeroDivisor_def (a : R) :
    IsZeroDivisor a = (IsLeftZeroDivisor a ∨ IsRightZeroDivisor a) := by
  rw [IsZeroDivisor]

/-- Unfolding equivalence for `IsZeroDivisor`. -/
@[simp, grind =]
theorem isZeroDivisor_iff {a : R} :
    IsZeroDivisor a ↔ IsLeftZeroDivisor a ∨ IsRightZeroDivisor a := Iff.rfl

/-- An element `a : R` is a *two-sided zero-divisor* if it is both a left and a right
zero-divisor. -/
def IsTwoSidedZeroDivisor (a : R) : Prop :=
  IsLeftZeroDivisor a ∧ IsRightZeroDivisor a

/-- Definitional unfolding of `IsTwoSidedZeroDivisor`. -/
theorem isTwoSidedZeroDivisor_def (a : R) :
    IsTwoSidedZeroDivisor a = (IsLeftZeroDivisor a ∧ IsRightZeroDivisor a) := by
  rw [IsTwoSidedZeroDivisor]

/-- Unfolding equivalence for `IsTwoSidedZeroDivisor`. -/
@[simp, grind =]
theorem isTwoSidedZeroDivisor_iff {a : R} :
    IsTwoSidedZeroDivisor a ↔ IsLeftZeroDivisor a ∧ IsRightZeroDivisor a := Iff.rfl

/-- `a` is a left zero-divisor iff `a ∉ nonZeroDivisorsLeft R`. -/
theorem isLeftZeroDivisor_iff_notMem_nonZeroDivisorsLeft {a : R} :
    IsLeftZeroDivisor a ↔ a ∉ nonZeroDivisorsLeft R := by
  rw [notMem_nonZeroDivisorsLeft_iff, isLeftZeroDivisor_iff]
  exact ⟨fun ⟨b, hb, hab⟩ ↦ ⟨b, hab, hb⟩, fun ⟨b, hab, hb⟩ ↦ ⟨b, hb, hab⟩⟩

/-- `a` is a right zero-divisor iff `a ∉ nonZeroDivisorsRight R`. -/
theorem isRightZeroDivisor_iff_notMem_nonZeroDivisorsRight {a : R} :
    IsRightZeroDivisor a ↔ a ∉ nonZeroDivisorsRight R := by
  rw [notMem_nonZeroDivisorsRight_iff, isRightZeroDivisor_iff]
  exact ⟨fun ⟨b, hb, hba⟩ ↦ ⟨b, hba, hb⟩, fun ⟨b, hba, hb⟩ ↦ ⟨b, hb, hba⟩⟩

/-- `a` is a zero-divisor iff `a ∉ nonZeroDivisors R`. -/
theorem isZeroDivisor_iff_notMem_nonZeroDivisors {a : R} :
    IsZeroDivisor a ↔ a ∉ nonZeroDivisors R := by
  rw [isZeroDivisor_iff, isLeftZeroDivisor_iff_notMem_nonZeroDivisorsLeft,
    isRightZeroDivisor_iff_notMem_nonZeroDivisorsRight, mem_nonZeroDivisors_iff', not_and_or]

/-- Every two-sided zero-divisor is a zero-divisor. -/
theorem IsTwoSidedZeroDivisor.isZeroDivisor {a : R} (ha : IsTwoSidedZeroDivisor a) :
    IsZeroDivisor a :=
  Or.inl ha.1

/-- Zero is a two-sided zero-divisor in every nontrivial ring. -/
theorem isTwoSidedZeroDivisor_zero [Nontrivial R] : IsTwoSidedZeroDivisor (0 : R) :=
  ⟨⟨1, one_ne_zero, zero_mul 1⟩, ⟨1, one_ne_zero, mul_zero 1⟩⟩

/-- No unit is a left zero-divisor. -/
theorem not_isLeftZeroDivisor_of_isUnit {a : R} (ha : IsUnit a) : ¬ IsLeftZeroDivisor a := by
  rintro ⟨b, hb, hab⟩
  exact hb (ha.mul_right_eq_zero.mp hab)

/-- No unit is a right zero-divisor. -/
theorem not_isRightZeroDivisor_of_isUnit {a : R} (ha : IsUnit a) : ¬ IsRightZeroDivisor a := by
  rintro ⟨b, hb, hba⟩
  exact hb (ha.mul_left_eq_zero.mp hba)

/-- In particular, `1` is not a zero-divisor in any ring. -/
theorem not_isZeroDivisor_one : ¬ IsZeroDivisor (1 : R) :=
  fun h ↦ h.elim (not_isLeftZeroDivisor_of_isUnit isUnit_one)
    (not_isRightZeroDivisor_of_isUnit isUnit_one)

variable (R) in
/-- The set `Z_R` of all two-sided zero-divisors of `R`. -/
def twoSidedZeroDivisors : Set R :=
  {a : R | IsTwoSidedZeroDivisor a}

/-- Definitional unfolding of `twoSidedZeroDivisors`. -/
theorem twoSidedZeroDivisors_def :
    twoSidedZeroDivisors R = {a : R | IsTwoSidedZeroDivisor a} := by
  rw [twoSidedZeroDivisors]

/-- Membership characterization for `twoSidedZeroDivisors`. -/
@[simp, grind =]
theorem mem_twoSidedZeroDivisors_iff {a : R} :
    a ∈ twoSidedZeroDivisors R ↔ IsTwoSidedZeroDivisor a := Iff.rfl

variable (R) in
/-- The set `Z_R^*` of all nonzero two-sided zero-divisors of `R`. -/
def nonZeroTwoSidedZeroDivisors : Set R :=
  {a : R | a ≠ 0 ∧ IsTwoSidedZeroDivisor a}

/-- Definitional unfolding of `nonZeroTwoSidedZeroDivisors`. -/
theorem nonZeroTwoSidedZeroDivisors_def :
    nonZeroTwoSidedZeroDivisors R = {a : R | a ≠ 0 ∧ IsTwoSidedZeroDivisor a} := by
  rw [nonZeroTwoSidedZeroDivisors]

/-- Membership characterization for `nonZeroTwoSidedZeroDivisors`. -/
@[simp, grind =]
theorem mem_nonZeroTwoSidedZeroDivisors_iff {a : R} :
    a ∈ nonZeroTwoSidedZeroDivisors R ↔ a ≠ 0 ∧ IsTwoSidedZeroDivisor a := Iff.rfl

/-- `nonZeroTwoSidedZeroDivisors R` is `twoSidedZeroDivisors R \ {0}`. -/
theorem nonZeroTwoSidedZeroDivisors_eq_diff_zero :
    nonZeroTwoSidedZeroDivisors R = twoSidedZeroDivisors R \ {0} := by
  ext a
  simp [and_comm]

/-- In a nontrivial ring, `0 ∈ twoSidedZeroDivisors R`. -/
theorem zero_mem_twoSidedZeroDivisors [Nontrivial R] : (0 : R) ∈ twoSidedZeroDivisors R :=
  isTwoSidedZeroDivisor_zero

/-- If `R` has no zero-divisors and is nontrivial, then `twoSidedZeroDivisors R = {0}`. -/
theorem twoSidedZeroDivisors_eq_singleton_zero_of_noZeroDivisors [Nontrivial R]
    [NoZeroDivisors R] : twoSidedZeroDivisors R = {0} := by
  ext a
  simp only [mem_twoSidedZeroDivisors_iff, isTwoSidedZeroDivisor_iff, isLeftZeroDivisor_iff,
    isRightZeroDivisor_iff, mul_eq_zero, Set.mem_singleton_iff]
  refine ⟨fun ⟨⟨b, hb, hab⟩, _⟩ ↦ hab.resolve_right hb, ?_⟩
  rintro rfl
  exact ⟨⟨1, one_ne_zero, Or.inl rfl⟩, ⟨1, one_ne_zero, Or.inr rfl⟩⟩

end RingZeroDivisors

section CommRingZeroDivisors

variable {R : Type*} [CommRing R]

/-- In a commutative ring, left and right zero-divisors coincide. -/
theorem isLeftZeroDivisor_iff_isRightZeroDivisor {a : R} :
    IsLeftZeroDivisor a ↔ IsRightZeroDivisor a := by
  rw [isLeftZeroDivisor_iff, isRightZeroDivisor_iff]
  simp_rw [mul_comm a]

/-- In a commutative ring, zero-divisors coincide with left zero-divisors. -/
theorem isZeroDivisor_iff_isLeftZeroDivisor {a : R} :
    IsZeroDivisor a ↔ IsLeftZeroDivisor a := by
  rw [isZeroDivisor_iff, isLeftZeroDivisor_iff_isRightZeroDivisor, or_self]

/-- In a commutative ring, two-sided zero-divisors coincide with left zero-divisors. -/
theorem isTwoSidedZeroDivisor_iff_isLeftZeroDivisor {a : R} :
    IsTwoSidedZeroDivisor a ↔ IsLeftZeroDivisor a := by
  rw [isTwoSidedZeroDivisor_iff, isLeftZeroDivisor_iff_isRightZeroDivisor, and_self]

/-- In a commutative ring, two-sided zero-divisors coincide with zero-divisors. -/
theorem isTwoSidedZeroDivisor_iff_isZeroDivisor {a : R} :
    IsTwoSidedZeroDivisor a ↔ IsZeroDivisor a := by
  rw [isTwoSidedZeroDivisor_iff_isLeftZeroDivisor, isZeroDivisor_iff_isLeftZeroDivisor]

/-- Over a commutative ring, `twoSidedZeroDivisors R` equals `Ring.zeroDivisors R`. -/
theorem twoSidedZeroDivisors_eq_zeroDivisors :
    twoSidedZeroDivisors R = Ring.zeroDivisors R := by
  ext a
  rw [mem_twoSidedZeroDivisors_iff, isTwoSidedZeroDivisor_iff_isLeftZeroDivisor,
    isLeftZeroDivisor_iff, Ring.mem_zeroDivisors_iff]

/-- Over a commutative ring, `nonZeroTwoSidedZeroDivisors R` equals
`Ring.nonZeroZeroDivisors R`. -/
theorem nonZeroTwoSidedZeroDivisors_eq_nonZeroZeroDivisors :
    nonZeroTwoSidedZeroDivisors R = Ring.nonZeroZeroDivisors R := by
  ext a
  rw [mem_nonZeroTwoSidedZeroDivisors_iff, isTwoSidedZeroDivisor_iff_isLeftZeroDivisor,
    isLeftZeroDivisor_iff, Ring.mem_nonZeroZeroDivisors_iff]

/-- In a commutative ring, the annihilator ideal `Ann(a) = {x ∈ R | a * x = 0}`. -/
def annihilatorIdeal (a : R) : Ideal R :=
  (⊥ : Ideal R).colon {a}

/-- Definitional unfolding of `annihilatorIdeal`. -/
theorem annihilatorIdeal_def (a : R) :
    annihilatorIdeal a = (⊥ : Ideal R).colon {a} := by
  rw [annihilatorIdeal]

/-- Membership characterization for `annihilatorIdeal`. -/
@[simp, grind =]
theorem mem_annihilatorIdeal_iff {a x : R} :
    x ∈ annihilatorIdeal a ↔ a * x = 0 := by
  rw [annihilatorIdeal_def, Submodule.mem_colon_singleton, Submodule.mem_bot, smul_eq_mul,
    mul_comm]

/-- In a commutative ring, `Ann(0) = ⊤`. -/
@[simp]
theorem annihilatorIdeal_zero : annihilatorIdeal (0 : R) = ⊤ := by
  ext x
  simp

/-- In a commutative ring, `Ann(1) = ⊥`. -/
@[simp]
theorem annihilatorIdeal_one : annihilatorIdeal (1 : R) = ⊥ := by
  ext x
  simp

/-- In a commutative ring, `Ann(-a) = Ann(a)`. -/
@[simp]
theorem annihilatorIdeal_neg (a : R) : annihilatorIdeal (-a) = annihilatorIdeal a := by
  ext x
  simp

/-- In a commutative ring, `a ∈ twoSidedZeroDivisors R` iff `Ann(a) ≠ ⊥`. -/
theorem mem_twoSidedZeroDivisors_iff_annihilatorIdeal_ne_bot {a : R} :
    a ∈ twoSidedZeroDivisors R ↔ annihilatorIdeal a ≠ ⊥ := by
  rw [mem_twoSidedZeroDivisors_iff, isTwoSidedZeroDivisor_iff_isLeftZeroDivisor,
    isLeftZeroDivisor_iff, Submodule.ne_bot_iff]
  simp only [mem_annihilatorIdeal_iff]
  exact ⟨fun ⟨b, hb, hab⟩ ↦ ⟨b, hab, hb⟩, fun ⟨b, hab, hb⟩ ↦ ⟨b, hb, hab⟩⟩

/-- In a commutative ring, `a ∈ nonZeroTwoSidedZeroDivisors R` iff `a ≠ 0` and `Ann(a) ≠ ⊥`. -/
theorem mem_nonZeroTwoSidedZeroDivisors_iff_annihilatorIdeal_ne_bot {a : R} :
    a ∈ nonZeroTwoSidedZeroDivisors R ↔ a ≠ 0 ∧ annihilatorIdeal a ≠ ⊥ := by
  rw [mem_nonZeroTwoSidedZeroDivisors_iff, ← mem_twoSidedZeroDivisors_iff,
    mem_twoSidedZeroDivisors_iff_annihilatorIdeal_ne_bot]

/-- In a nontrivial commutative ring, `Z_R ≠ {0}` iff `Z_R^*` is nonempty. -/
theorem twoSidedZeroDivisors_ne_singleton_zero_iff [Nontrivial R] :
    twoSidedZeroDivisors R ≠ {0} ↔ (nonZeroTwoSidedZeroDivisors R).Nonempty := by
  rw [Set.Nonempty]
  refine ⟨fun hne ↦ ?_, fun ⟨a, ha0, ha⟩ heq ↦ ha0 ?_⟩
  · by_contra! hall
    apply hne
    ext a
    simp only [Set.mem_singleton_iff]
    refine ⟨fun ha ↦ by_contra fun ha0 ↦ hall a ⟨ha0, ha⟩, ?_⟩
    rintro rfl
    exact zero_mem_twoSidedZeroDivisors
  · have ha' : a ∈ ({0} : Set R) := heq ▸ ha
    exact Set.mem_singleton_iff.mp ha'

/-- A commutative ring is an integral domain iff it is nontrivial and `Z_R = {0}`. -/
theorem isDomain_iff_nontrivial_and_twoSidedZeroDivisors_eq_singleton_zero :
    IsDomain R ↔ Nontrivial R ∧ twoSidedZeroDivisors R = {0} := by
  refine ⟨fun _ ↦ ⟨inferInstance, twoSidedZeroDivisors_eq_singleton_zero_of_noZeroDivisors⟩,
    fun ⟨_, hzero⟩ ↦ ?_⟩
  refine @NoZeroDivisors.to_isDomain R _ inferInstance ⟨fun {a b} hab ↦ ?_⟩
  by_contra! hne
  have ha : a ∈ twoSidedZeroDivisors R := by
    rw [mem_twoSidedZeroDivisors_iff, isTwoSidedZeroDivisor_iff_isLeftZeroDivisor]
    exact ⟨b, hne.2, hab⟩
  rw [hzero, Set.mem_singleton_iff] at ha
  exact hne.1 ha

end CommRingZeroDivisors

/-! ### 2. Orthogonality relation and orthogonality graph -/

section Orthogonality

/-- Two elements `x, y` of a `MulZeroClass` are *orthogonal* (`x ⊥ y`) if `x * y = 0` and
`y * x = 0`. -/
def IsOrthogonal {R : Type*} [MulZeroClass R] (x y : R) : Prop :=
  x * y = 0 ∧ y * x = 0

/-- Definitional unfolding of `IsOrthogonal`. -/
theorem isOrthogonal_def {R : Type*} [MulZeroClass R] (x y : R) :
    IsOrthogonal x y = (x * y = 0 ∧ y * x = 0) := by
  rw [IsOrthogonal]

/-- Unfolding equivalence for `IsOrthogonal`. -/
@[simp, grind =]
theorem isOrthogonal_iff {R : Type*} [MulZeroClass R] {x y : R} :
    IsOrthogonal x y ↔ x * y = 0 ∧ y * x = 0 := Iff.rfl

/-- Symmetry of `IsOrthogonal`. -/
theorem IsOrthogonal.symm {R : Type*} [MulZeroClass R] {x y : R} (h : IsOrthogonal x y) :
    IsOrthogonal y x :=
  ⟨h.2, h.1⟩

/-- Commutativity equivalence for `IsOrthogonal`. -/
theorem isOrthogonal_comm {R : Type*} [MulZeroClass R] {x y : R} :
    IsOrthogonal x y ↔ IsOrthogonal y x :=
  ⟨IsOrthogonal.symm, IsOrthogonal.symm⟩

/-- Every element orthogonal to a nonzero partner is a two-sided zero-divisor. -/
theorem isTwoSidedZeroDivisor_of_isOrthogonal {R : Type*} [Ring R] {x y : R}
    (hy : y ≠ 0) (h : IsOrthogonal x y) : IsTwoSidedZeroDivisor x :=
  ⟨⟨y, hy, h.1⟩, ⟨y, hy, h.2⟩⟩

variable (R : Type*) [Ring R]

/-- The *orthogonality graph* `O(R)` of a ring `R`: vertices are nonzero two-sided zero-divisors
`nonZeroTwoSidedZeroDivisors R`, and distinct vertices `x ≠ y` are adjacent iff `x * y = 0` and
`y * x = 0`. -/
def orthogonalityGraph : SimpleGraph (nonZeroTwoSidedZeroDivisors R) where
  Adj x y := x.1 ≠ y.1 ∧ IsOrthogonal x.1 y.1
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

variable {R}

/-- Definitional characterization of adjacency in `orthogonalityGraph`. -/
@[simp, grind =]
theorem orthogonalityGraph_adj {x y : nonZeroTwoSidedZeroDivisors R} :
    (orthogonalityGraph R).Adj x y ↔ x.1 ≠ y.1 ∧ IsOrthogonal x.1 y.1 := Iff.rfl

/-- The set `O_R(x)` of all vertices of `O(R)` orthogonal to `x : R`. -/
def orthogonalityNeighbors (x : R) : Set (nonZeroTwoSidedZeroDivisors R) :=
  {y | IsOrthogonal x y.1}

/-- Definitional unfolding of `orthogonalityNeighbors`. -/
theorem orthogonalityNeighbors_def (x : R) :
    orthogonalityNeighbors x = {y : nonZeroTwoSidedZeroDivisors R | IsOrthogonal x y.1} := by
  rw [orthogonalityNeighbors]

/-- Membership characterization for `orthogonalityNeighbors`. -/
@[simp, grind =]
theorem mem_orthogonalityNeighbors_iff {x : R} {y : nonZeroTwoSidedZeroDivisors R} :
    y ∈ orthogonalityNeighbors x ↔ IsOrthogonal x y.1 := Iff.rfl

/-- If `x` and `y` are orthogonal vertices of `O(R)`, then `edist x y ≤ 1`. -/
theorem orthogonalityGraph_edist_le_one_of_isOrthogonal {x y : nonZeroTwoSidedZeroDivisors R}
    (h : IsOrthogonal x.1 y.1) : (orthogonalityGraph R).edist x y ≤ 1 := by
  by_cases hxy : x = y
  · subst hxy; simp
  · exact ((orthogonalityGraph_adj.mpr ⟨Subtype.coe_ne_coe.mpr hxy, h⟩).toWalk).edist_le

/-- A two-step orthogonality chain `x ⊥ y ⊥ z` in `O(R)` gives `edist x z ≤ 2`. -/
theorem orthogonalityGraph_edist_le_two_of_isOrthogonal
    {x y z : nonZeroTwoSidedZeroDivisors R}
    (hxy : IsOrthogonal x.1 y.1) (hyz : IsOrthogonal y.1 z.1) :
    (orthogonalityGraph R).edist x z ≤ 2 := by
  calc
    (orthogonalityGraph R).edist x z
      ≤ (orthogonalityGraph R).edist x y + (orthogonalityGraph R).edist y z :=
        (orthogonalityGraph R).edist_triangle
    _ ≤ 1 + 1 := add_le_add
        (orthogonalityGraph_edist_le_one_of_isOrthogonal hxy)
        (orthogonalityGraph_edist_le_one_of_isOrthogonal hyz)
    _ = 2 := by norm_num

/-- A three-step orthogonality chain `x ⊥ y ⊥ z ⊥ w` in `O(R)` gives `edist x w ≤ 3`. -/
theorem orthogonalityGraph_edist_le_three_of_isOrthogonal
    {x y z w : nonZeroTwoSidedZeroDivisors R}
    (hxy : IsOrthogonal x.1 y.1) (hyz : IsOrthogonal y.1 z.1) (hzw : IsOrthogonal z.1 w.1) :
    (orthogonalityGraph R).edist x w ≤ 3 := by
  calc
    (orthogonalityGraph R).edist x w
      ≤ (orthogonalityGraph R).edist x y + (orthogonalityGraph R).edist y w :=
        (orthogonalityGraph R).edist_triangle
    _ ≤ 1 + 2 := add_le_add
        (orthogonalityGraph_edist_le_one_of_isOrthogonal hxy)
        (orthogonalityGraph_edist_le_two_of_isOrthogonal hyz hzw)
    _ = 3 := by norm_num

/-- A four-step orthogonality chain `x ⊥ y ⊥ z ⊥ w ⊥ u` in `O(R)` gives `edist x u ≤ 4`. -/
theorem orthogonalityGraph_edist_le_four_of_isOrthogonal
    {x y z w u : nonZeroTwoSidedZeroDivisors R}
    (hxy : IsOrthogonal x.1 y.1) (hyz : IsOrthogonal y.1 z.1)
    (hzw : IsOrthogonal z.1 w.1) (hwu : IsOrthogonal w.1 u.1) :
    (orthogonalityGraph R).edist x u ≤ 4 := by
  calc
    (orthogonalityGraph R).edist x u
      ≤ (orthogonalityGraph R).edist x y + (orthogonalityGraph R).edist y u :=
        (orthogonalityGraph R).edist_triangle
    _ ≤ 1 + 3 := add_le_add
        (orthogonalityGraph_edist_le_one_of_isOrthogonal hxy)
        (orthogonalityGraph_edist_le_three_of_isOrthogonal hyz hzw hwu)
    _ = 4 := by norm_num

/-- If `edist x z = 2` in `O(R)`, there exists a common neighbor `y` with `x ⊥ y` and `y ⊥ z`. -/
theorem exists_isOrthogonal_of_orthogonalityGraph_edist_eq_two
    {x z : nonZeroTwoSidedZeroDivisors R}
    (h : (orthogonalityGraph R).edist x z = 2) :
    ∃ y : nonZeroTwoSidedZeroDivisors R,
      x ≠ y ∧ y ≠ z ∧ IsOrthogonal x.1 y.1 ∧ IsOrthogonal y.1 z.1 := by
  obtain ⟨y, hy⟩ := (SimpleGraph.edist_eq_two_iff.mp h).2.2
  rw [SimpleGraph.mem_commonNeighbors, orthogonalityGraph_adj, orthogonalityGraph_adj] at hy
  exact ⟨y, fun hxy ↦ hy.1.1 (congrArg Subtype.val hxy),
    fun hyz ↦ hy.2.1 (congrArg Subtype.val hyz.symm), hy.1.2, hy.2.2.symm⟩

/-- If `edist x w = 3` in `O(R)`, there exists a length-3 path `x - y - z - w` of orthogonal
vertices. -/
theorem exists_isOrthogonal_of_orthogonalityGraph_edist_eq_three
    {x w : nonZeroTwoSidedZeroDivisors R}
    (h : (orthogonalityGraph R).edist x w = 3) :
    ∃ y z : nonZeroTwoSidedZeroDivisors R,
      IsOrthogonal x.1 y.1 ∧ IsOrthogonal y.1 z.1 ∧ IsOrthogonal z.1 w.1 := by
  obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_eq_coe h
  cases p with
  | nil => simp at hp
  | cons hxy p₁ =>
    cases p₁ with
    | nil => simp at hp
    | cons hyz p₂ =>
      cases p₂ with
      | nil => simp at hp
      | cons hzw p₃ =>
        cases p₃ with
        | nil =>
          exact ⟨_, _, (orthogonalityGraph_adj.mp hxy).2, (orthogonalityGraph_adj.mp hyz).2,
            (orthogonalityGraph_adj.mp hzw).2⟩
        | cons _ _ =>
          simp only [SimpleGraph.Walk.length_cons] at hp
          omega

end Orthogonality

/-! ### 3. Matrix determinant annihilators, scalar embedding, and zero-divisor-free ideals -/

section CommRingMatrix

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

/-- For a square matrix `A` over a commutative ring `R`, `I_A := Ann(det A)`. -/
def detAnnihilator (A : Matrix ι ι R) : Ideal R :=
  annihilatorIdeal A.det

/-- Definitional unfolding of `detAnnihilator`. -/
theorem detAnnihilator_def (A : Matrix ι ι R) :
    detAnnihilator A = annihilatorIdeal A.det := by
  rw [detAnnihilator]

/-- Membership characterization for `detAnnihilator`. -/
@[simp, grind =]
theorem mem_detAnnihilator_iff {A : Matrix ι ι R} {c : R} :
    c ∈ detAnnihilator A ↔ A.det * c = 0 :=
  mem_annihilatorIdeal_iff

/-- Scalar matrices of zero-divisors of `R` are two-sided zero-divisors in `Matrix ι ι R`. -/
theorem scalar_mem_twoSidedZeroDivisors [Nonempty ι] {a : R}
    (ha : a ∈ twoSidedZeroDivisors R) :
    Matrix.scalar ι a ∈ twoSidedZeroDivisors (Matrix ι ι R) := by
  obtain ⟨⟨b, hb, hab⟩, _⟩ := mem_twoSidedZeroDivisors_iff.mp ha
  have hbM : Matrix.scalar ι b ≠ 0 := by
    intro h0
    have h := congrFun (congrFun h0 (Classical.arbitrary ι)) (Classical.arbitrary ι)
    simp only [Matrix.scalar_apply, Matrix.diagonal_apply_eq, Matrix.zero_apply] at h
    exact hb h
  refine ⟨⟨Matrix.scalar ι b, hbM, ?_⟩, ⟨Matrix.scalar ι b, hbM, ?_⟩⟩
  · rw [← map_mul, hab, map_zero]
  · rw [← map_mul, mul_comm b a, hab, map_zero]

/-- Scalar matrices of nonzero zero-divisors of `R` lie in `Z_S^*`. -/
theorem scalar_mem_nonZeroTwoSidedZeroDivisors [Nonempty ι] {a : R}
    (ha : a ∈ nonZeroTwoSidedZeroDivisors R) :
    Matrix.scalar ι a ∈ nonZeroTwoSidedZeroDivisors (Matrix ι ι R) := by
  rw [mem_nonZeroTwoSidedZeroDivisors_iff] at ha ⊢
  refine ⟨fun h0 ↦ ha.1 ?_, scalar_mem_twoSidedZeroDivisors ha.2⟩
  have h := congrFun (congrFun h0 (Classical.arbitrary ι)) (Classical.arbitrary ι)
  simpa only [Matrix.scalar_apply, Matrix.diagonal_apply_eq, Matrix.zero_apply] using h

/-- Embedding of vertices of `O(R)` as scalar matrices in `O(Matrix ι ι R)`. -/
def scalarVertex [Nonempty ι] (a : nonZeroTwoSidedZeroDivisors R) :
    nonZeroTwoSidedZeroDivisors (Matrix ι ι R) :=
  ⟨Matrix.scalar ι a.1, scalar_mem_nonZeroTwoSidedZeroDivisors a.2⟩

/-- Definitional unfolding of `scalarVertex`. -/
theorem scalarVertex_def [Nonempty ι] (a : nonZeroTwoSidedZeroDivisors R) :
    (scalarVertex (ι := ι) a : Matrix ι ι R) = Matrix.scalar ι a.1 := by
  rw [scalarVertex]

/-- Underlying matrix of `scalarVertex`. -/
@[simp, grind =]
theorem coe_scalarVertex [Nonempty ι] (a : nonZeroTwoSidedZeroDivisors R) :
    (scalarVertex (ι := ι) a : Matrix ι ι R) = Matrix.scalar ι a.1 := by
  rw [scalarVertex]

/-- Injectivity of `scalarVertex`. -/
theorem scalarVertex_injective [Nonempty ι] :
    Function.Injective (scalarVertex (R := R) (ι := ι)) := by
  intro a b hab
  ext1
  have h := congrFun (congrFun (congrArg Subtype.val hab) (Classical.arbitrary ι))
    (Classical.arbitrary ι)
  simpa only [coe_scalarVertex, Matrix.scalar_apply, Matrix.diagonal_apply_eq] using h

end CommRingMatrix

/-- Canonical induced graph embedding `O(R) ↪g O(Matrix ι ι R)` via scalar matrices. -/
def orthogonalityGraphScalarEmbedding (R ι : Type*) [CommRing R] [Fintype ι] [Nonempty ι]
    [DecidableEq ι] :
    orthogonalityGraph R ↪g orthogonalityGraph (Matrix ι ι R) where
  toFun := scalarVertex
  inj' := scalarVertex_injective
  map_rel_iff' {a b} := by
    change ((orthogonalityGraph (Matrix ι ι R)).Adj
      (scalarVertex (ι := ι) a) (scalarVertex (ι := ι) b)) ↔
      (orthogonalityGraph R).Adj a b
    simp only [orthogonalityGraph_adj, isOrthogonal_iff, coe_scalarVertex]
    constructor
    · rintro ⟨hne, hab, hba⟩
      refine ⟨fun h ↦ hne (by rw [h]), ?_, ?_⟩
      · rw [← map_mul] at hab
        have h := congrFun (congrFun hab (Classical.arbitrary ι)) (Classical.arbitrary ι)
        simpa using h
      · rw [← map_mul] at hba
        have h := congrFun (congrFun hba (Classical.arbitrary ι)) (Classical.arbitrary ι)
        simpa using h
    · rintro ⟨hne, hab, hba⟩
      refine ⟨fun h ↦ hne ?_, ?_, ?_⟩
      · have h' := congrFun (congrFun h (Classical.arbitrary ι)) (Classical.arbitrary ι)
        simpa using h'
      · rw [← map_mul, hab, map_zero]
      · rw [← map_mul, hba, map_zero]

/-- Definitional application formula for `orthogonalityGraphScalarEmbedding`. -/
@[simp]
theorem orthogonalityGraphScalarEmbedding_apply {R ι : Type*} [CommRing R] [Fintype ι]
    [Nonempty ι] [DecidableEq ι] (a : nonZeroTwoSidedZeroDivisors R) :
    orthogonalityGraphScalarEmbedding R ι a = scalarVertex a := by
  rw [orthogonalityGraphScalarEmbedding]
  rfl

/-- An ideal `I` of a commutative ring *does not have zero-divisors* if `I^* * I^*` does not
contain `0`, i.e. the product of any two nonzero elements of `I` is nonzero. -/
def IdealHasNoZeroDivisors {R : Type*} [CommRing R] (I : Ideal R) : Prop :=
  ∀ a ∈ I, ∀ b ∈ I, a ≠ 0 → b ≠ 0 → a * b ≠ 0

/-- Definitional unfolding of `IdealHasNoZeroDivisors`. -/
theorem idealHasNoZeroDivisors_def {R : Type*} [CommRing R] (I : Ideal R) :
    IdealHasNoZeroDivisors I = (∀ a ∈ I, ∀ b ∈ I, a ≠ 0 → b ≠ 0 → a * b ≠ 0) := by
  rw [IdealHasNoZeroDivisors]

/-- Unfolding equivalence for `IdealHasNoZeroDivisors`. -/
@[grind =]
theorem idealHasNoZeroDivisors_iff {R : Type*} [CommRing R] {I : Ideal R} :
    IdealHasNoZeroDivisors I ↔ ∀ a ∈ I, ∀ b ∈ I, a ≠ 0 → b ≠ 0 → a * b ≠ 0 := Iff.rfl

/-- Negation characterization of `IdealHasNoZeroDivisors`: an ideal has zero-divisors iff
there exist two nonzero elements in `I` whose product is zero. -/
theorem not_idealHasNoZeroDivisors_iff {R : Type*} [CommRing R] {I : Ideal R} :
    ¬ IdealHasNoZeroDivisors I ↔ ∃ a ∈ I, ∃ b ∈ I, a ≠ 0 ∧ b ≠ 0 ∧ a * b = 0 := by
  rw [idealHasNoZeroDivisors_iff]
  push Not
  rfl

/-! ### 4. Radius/diameter remarks and Anderson–Livingston diameter ≤ 3 -/

/-- For any graph on a nonempty vertex set, `radius ≤ ediam ≤ 2 * radius`. -/
theorem radius_le_ediam_and_ediam_le_two_mul_radius {V : Type*} [Nonempty V]
    (G : SimpleGraph V) : G.radius ≤ G.ediam ∧ G.ediam ≤ 2 * G.radius :=
  ⟨SimpleGraph.radius_le_ediam, SimpleGraph.ediam_le_two_mul_radius⟩

/-- Every graph on a nonempty vertex set with finite extended diameter is connected. -/
theorem connected_of_ediam_lt_top {V : Type*} [Nonempty V] (G : SimpleGraph V)
    (h : G.ediam < ⊤) : G.Connected :=
  SimpleGraph.connected_of_ediam_ne_top h.ne

/-- The neighborhood path graph on `ℕ` (isomorphic to `ℤ_{>0}`), where `m` and `n` are adjacent iff
`|m - n| = 1`, giving a connected graph with infinite diameter. -/
def natPathGraph : SimpleGraph ℕ where
  Adj m n := m + 1 = n ∨ n + 1 = m
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by omega⟩

/-- Adjacency characterization for `natPathGraph`. -/
@[simp, grind =]
theorem natPathGraph_adj {m n : ℕ} :
    natPathGraph.Adj m n ↔ m + 1 = n ∨ n + 1 = m := Iff.rfl

private lemma reachable_zero_natPathGraph (n : ℕ) : natPathGraph.Reachable 0 n := by
  induction n with
  | zero => exact SimpleGraph.Reachable.refl 0
  | succ n ih => exact ih.trans (SimpleGraph.Adj.reachable (Or.inl rfl))

/-- `natPathGraph` is connected. -/
theorem connected_natPathGraph : natPathGraph.Connected := by
  refine SimpleGraph.Connected.mk fun m n ↦ ?_
  exact (reachable_zero_natPathGraph m).symm.trans (reachable_zero_natPathGraph n)

private lemma nat_le_add_walk_length_natPathGraph :
    ∀ {m n : ℕ} (p : natPathGraph.Walk m n), n ≤ m + p.length
  | _, _, .nil => le_rfl
  | _, _, .cons hadj q => by
    have ih := nat_le_add_walk_length_natPathGraph q
    simp only [natPathGraph_adj] at hadj
    simp only [SimpleGraph.Walk.length_cons]
    omega

/-- `natPathGraph` has infinite extended diameter (`ediam = ⊤`). -/
theorem ediam_natPathGraph_eq_top : natPathGraph.ediam = ⊤ := by
  rw [SimpleGraph.ediam_eq_top]
  intro b hb
  obtain ⟨k, rfl⟩ := ENat.ne_top_iff_exists.mp hb.ne
  refine ⟨0, k + 1, lt_of_not_ge fun hle ↦ ?_⟩
  have hne : natPathGraph.edist 0 (k + 1) ≠ ⊤ := ne_top_of_le_ne_top (by simp) hle
  obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne
  have hle_len := nat_le_add_walk_length_natPathGraph p
  have hpk : p.length ≤ k := by
    rw [← Nat.cast_le (α := ℕ∞), hp]
    exact hle
  omega

/-- Over a commutative ring `R`, the orthogonality graph `orthogonalityGraph R` is isomorphic to
`SimpleGraph.zeroDivisorGraph R`. -/
def orthogonalityGraphIsoZeroDivisorGraph (R : Type*) [CommRing R] :
    orthogonalityGraph R ≃g SimpleGraph.zeroDivisorGraph R where
  toFun x := ⟨x.1, nonZeroTwoSidedZeroDivisors_eq_nonZeroZeroDivisors (R := R) ▸ x.2⟩
  invFun x := ⟨x.1, (nonZeroTwoSidedZeroDivisors_eq_nonZeroZeroDivisors (R := R)).symm ▸ x.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_rel_iff' {x y} := by
    rw [SimpleGraph.zeroDivisorGraph_adj_iff_val_ne, orthogonalityGraph_adj, isOrthogonal_iff]
    exact ⟨fun ⟨hne, hmul⟩ ↦ ⟨hne, hmul, mul_comm y.1 x.1 ▸ hmul⟩,
      fun ⟨hne, hmul, _⟩ ↦ ⟨hne, hmul⟩⟩

/-- Underlying ring-element value of `orthogonalityGraphIsoZeroDivisorGraph`. -/
@[simp]
theorem orthogonalityGraphIsoZeroDivisorGraph_apply (R : Type*) [CommRing R]
    (x : nonZeroTwoSidedZeroDivisors R) :
    (orthogonalityGraphIsoZeroDivisorGraph R x : R) = x.1 := by
  rw [orthogonalityGraphIsoZeroDivisorGraph]
  rfl

/-- Underlying ring-element value of `(orthogonalityGraphIsoZeroDivisorGraph R).symm`. -/
@[simp]
theorem orthogonalityGraphIsoZeroDivisorGraph_symm_apply (R : Type*) [CommRing R]
    (x : Ring.nonZeroZeroDivisors R) :
    ((orthogonalityGraphIsoZeroDivisorGraph R).symm x : R) = x.1 := by
  rw [orthogonalityGraphIsoZeroDivisorGraph]
  rfl

/-- Distance bound in commutative rings: any two vertices of `O(R)` have extended distance at
most `3`. -/
theorem orthogonalityGraph_edist_le_three_of_commRing {R : Type*} [CommRing R]
    (x y : nonZeroTwoSidedZeroDivisors R) :
    (orthogonalityGraph R).edist x y ≤ 3 := by
  let e := orthogonalityGraphIsoZeroDivisorGraph R
  rw [← e.edist_eq x y]
  exact SimpleGraph.zeroDivisorGraph_edist_le_three R (e x) (e y)

/-- Preconnectivity in commutative rings: the orthogonality graph of any commutative ring is
preconnected. -/
theorem orthogonalityGraph_preconnected_of_commRing (R : Type*) [CommRing R] :
    (orthogonalityGraph R).Preconnected := by
  intro x y
  exact SimpleGraph.reachable_of_edist_ne_top <|
    ne_top_of_le_ne_top (by simp) (orthogonalityGraph_edist_le_three_of_commRing x y)

/-- Connectivity in commutative rings: if `Z_R^*` is nonempty, `O(R)` is connected. -/
theorem orthogonalityGraph_connected_of_commRing {R : Type*} [CommRing R]
    (hZR : (nonZeroTwoSidedZeroDivisors R).Nonempty) :
    (orthogonalityGraph R).Connected :=
  have : Nonempty (nonZeroTwoSidedZeroDivisors R) := hZR.to_subtype
  ⟨orthogonalityGraph_preconnected_of_commRing R⟩

/-- Diameter bound in commutative rings: for any commutative ring `R`, `ediam (O(R)) ≤ 3`. -/
theorem orthogonalityGraph_ediam_le_three_of_commRing (R : Type*) [CommRing R] :
    (orthogonalityGraph R).ediam ≤ 3 :=
  SimpleGraph.ediam_le_of_edist_le orthogonalityGraph_edist_le_three_of_commRing

end Papers.arxiv_2208_03039
