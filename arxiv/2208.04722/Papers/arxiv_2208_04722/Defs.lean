module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Didem Yeşil, Didem K. Camcı, "The Source Of
   Primeness Of Rings", arXiv:2208.04722, https://arxiv.org/abs/2208.04722. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Regular.Defs
public import Mathlib.Algebra.Ring.Prod
public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.RingTheory.NonUnitalSubring.Basic

/-!
# Definitions and Basic Set-Theoretic Properties of the Source of Primeness

This module formalizes Definition 2.1, its immediate observations, the direct-product formula,
subset/subring monotonicity, and the inclusion into the source of semiprimeness from Didem Yeşil
and Didem Karalarlıoğlu Camcı, *The Source Of Primeness Of Rings* (`arXiv:2208.04722`):

- `Papers.arxiv_2208_04722.sourceOfPrimenessAt`: the local set
  `S_R^a(A) = {b ∈ R | ∀ x ∈ A, a * x * b = 0}`.
- `Papers.arxiv_2208_04722.sourceOfPrimenessOf`: the source of primeness
  `P_R(A) = ⋂ a : R, S_R^a(A)` of a subset `A ⊆ R`.
- `Papers.arxiv_2208_04722.sourceOfPrimenessAtUniv` and
  `Papers.arxiv_2208_04722.sourceOfPrimeness`: the ambient cases `S_R^a = S_R^a(Set.univ)` and
  `P_R = P_R(Set.univ)`.
- `Papers.arxiv_2208_04722.sourceOfSemiprimenessOf` and
  `Papers.arxiv_2208_04722.sourceOfSemiprimeness`: the source of semiprimeness
  `S_R(A) = {b ∈ R | ∀ x ∈ A, b * x * b = 0}` and `S_R = S_R(Set.univ)`.
- `Papers.arxiv_2208_04722.IsLeftZeroDivisor`,
  `Papers.arxiv_2208_04722.IsRightZeroDivisor`,
  `Papers.arxiv_2208_04722.IsZeroDivisor`, and
  `Papers.arxiv_2208_04722.IsNilpotentElem`: zero-divisor and positive-power nilpotency
  predicates in associative non-unital rings, together with canonical bridges to Mathlib's
  `IsLeftRegular`, `IsRightRegular`, and `IsNilpotent`.
- Bundled subrings `Papers.arxiv_2208_04722.sourceOfPrimenessAtSubring`,
  `Papers.arxiv_2208_04722.sourceOfPrimenessOfSubring`, and
  `Papers.arxiv_2208_04722.sourceOfPrimenessSubring`.
- Product compatibility `sourceOfPrimenessOf_prod`, monotonicity `sourceOfPrimenessOf_anti`,
  subring compatibility `inter_sourceOfPrimenessOf_subset_subtype`, and
  `sourceOfPrimenessOf_subset_sourceOfSemiprimenessOf`.

## Main declarations

* `Papers.arxiv_2208_04722.sourceOfPrimenessAt`
* `Papers.arxiv_2208_04722.sourceOfPrimenessOf`
* `Papers.arxiv_2208_04722.sourceOfPrimenessAtUniv`
* `Papers.arxiv_2208_04722.sourceOfPrimeness`
* `Papers.arxiv_2208_04722.sourceOfSemiprimenessOf`
* `Papers.arxiv_2208_04722.sourceOfSemiprimeness`
* `Papers.arxiv_2208_04722.IsLeftZeroDivisor`
* `Papers.arxiv_2208_04722.IsRightZeroDivisor`
* `Papers.arxiv_2208_04722.IsZeroDivisor`
* `Papers.arxiv_2208_04722.IsNilpotentElem`
* `Papers.arxiv_2208_04722.isLeftZeroDivisor_iff_not_isLeftRegular`
* `Papers.arxiv_2208_04722.isRightZeroDivisor_iff_not_isRightRegular`
* `Papers.arxiv_2208_04722.isNilpotentElem_iff_isNilpotent`
* `Papers.arxiv_2208_04722.sourceOfPrimenessOf_prod`
* `Papers.arxiv_2208_04722.sourceOfPrimenessOf_anti`
* `Papers.arxiv_2208_04722.inter_sourceOfPrimenessOf_subset_subtype`
* `Papers.arxiv_2208_04722.sourceOfPrimenessOf_subset_sourceOfSemiprimenessOf`

## Source correspondence

* `main.tex`:
  * Section 1 (`main.tex:59-70`, `88-89`) — `IsLeftZeroDivisor`, `IsRightZeroDivisor`,
    `IsZeroDivisor`, `IsNilpotentElem`, `notMem_sourceOfPrimeness_iff`.
  * Definition 2.1 (`main.tex:105-109`) — `sourceOfPrimenessAt`,
    `sourceOfPrimenessOf`, `sourceOfPrimenessAtUniv`, `sourceOfPrimeness`.
  * Immediate inferences (`main.tex:111-116`) — `zero_mem_sourceOfPrimenessAt`,
    `nonempty_sourceOfPrimenessAt`, `zero_mem_sourceOfPrimeness`, `nonempty_sourceOfPrimeness`,
    `sourceOfPrimenessAt_zero`, `subtype_image_sourceOfPrimenessAt_subset`,
    `mem_sourceOfPrimenessOf_iff`, `sourceOfPrimenessOf_eq`.
  * Theorem 2.2 (`main.tex:117-120`) — `sourceOfPrimenessOf_prod`, `sourceOfPrimeness_prod`.
  * Lemma 2.8 (`main.tex:151-157`) — `sourceOfPrimenessOf_anti`,
    `sourceOfPrimeness_subset_sourceOfPrimenessOf`,
    `mem_sourceOfPrimeness_of_mem_sourceOfPrimenessOf`,
    `inter_sourceOfPrimenessOf_subset_subtype`.
  * Theorem 2.10 (`main.tex:165-167`) — `sourceOfSemiprimenessOf`, `sourceOfSemiprimeness`,
    `sourceOfPrimenessOf_subset_sourceOfSemiprimenessOf`,
    `sourceOfPrimeness_subset_sourceOfSemiprimeness`.
-/

public section

namespace Papers.arxiv_2208_04722

section Definitions

variable (R : Type*) [NonUnitalRing R]

/-- For an associative (possibly non-unital) ring `R`, an element `a : R`, and a subset
`A : Set R`, the set `S_R^a(A) = {b ∈ R | ∀ x ∈ A, a * x * b = 0}`. -/
def sourceOfPrimenessAt (a : R) (A : Set R) : Set R :=
  {b : R | ∀ x ∈ A, a * x * b = 0}

/-- Definitional expansion of `sourceOfPrimenessAt`. -/
theorem sourceOfPrimenessAt_def (a : R) (A : Set R) :
    sourceOfPrimenessAt R a A = {b : R | ∀ x ∈ A, a * x * b = 0} := by
  rfl

variable {R} in
/-- Membership characterization for `sourceOfPrimenessAt`. -/
@[simp, grind =]
theorem mem_sourceOfPrimenessAt_iff {a b : R} {A : Set R} :
    b ∈ sourceOfPrimenessAt R a A ↔ ∀ x ∈ A, a * x * b = 0 :=
  Iff.rfl

/-- The *source of primeness* `P_R(A) = ⋂ a : R, S_R^a(A)` of a subset `A` in an associative
(possibly non-unital) ring `R`. -/
def sourceOfPrimenessOf (A : Set R) : Set R :=
  ⋂ a : R, sourceOfPrimenessAt R a A

/-- Definitional expansion of `sourceOfPrimenessOf`. -/
theorem sourceOfPrimenessOf_def (A : Set R) :
    sourceOfPrimenessOf R A = ⋂ a : R, sourceOfPrimenessAt R a A := by
  rfl

variable {R} in
/-- Membership characterization for `sourceOfPrimenessOf`. -/
@[simp, grind =]
theorem mem_sourceOfPrimenessOf_iff {b : R} {A : Set R} :
    b ∈ sourceOfPrimenessOf R A ↔ ∀ a : R, ∀ x ∈ A, a * x * b = 0 := by
  simp only [sourceOfPrimenessOf_def, Set.mem_iInter, mem_sourceOfPrimenessAt_iff]

/-- Set-builder characterization `P_R(A) = {x ∈ R | ∀ r ∈ R, ∀ a ∈ A, r * a * x = 0}`. -/
theorem sourceOfPrimenessOf_eq (A : Set R) :
    sourceOfPrimenessOf R A = {x : R | ∀ r : R, ∀ a ∈ A, r * a * x = 0} := by
  ext x
  exact mem_sourceOfPrimenessOf_iff

/-- The ambient local set `S_R^a = S_R^a(Set.univ) = {b ∈ R | ∀ x : R, a * x * b = 0}`. -/
def sourceOfPrimenessAtUniv (a : R) : Set R :=
  sourceOfPrimenessAt R a Set.univ

/-- Definitional expansion of `sourceOfPrimenessAtUniv`. -/
theorem sourceOfPrimenessAtUniv_def (a : R) :
    sourceOfPrimenessAtUniv R a = sourceOfPrimenessAt R a Set.univ := by
  rfl

variable {R} in
/-- Membership characterization for `sourceOfPrimenessAtUniv`. -/
@[simp, grind =]
theorem mem_sourceOfPrimenessAtUniv_iff {a b : R} :
    b ∈ sourceOfPrimenessAtUniv R a ↔ ∀ x : R, a * x * b = 0 := by
  simp only [sourceOfPrimenessAtUniv_def, mem_sourceOfPrimenessAt_iff, Set.mem_univ,
    forall_true_left]

/-- The *source of primeness* `P_R = P_R(Set.univ) = ⋂ a : R, S_R^a` of an associative
(possibly non-unital) ring `R`. -/
def sourceOfPrimeness : Set R :=
  sourceOfPrimenessOf R Set.univ

/-- Definitional expansion of `sourceOfPrimeness`. -/
theorem sourceOfPrimeness_def :
    sourceOfPrimeness R = sourceOfPrimenessOf R Set.univ := by
  rfl

variable {R} in
/-- Membership characterization for `sourceOfPrimeness`. -/
@[simp, grind =]
theorem mem_sourceOfPrimeness_iff {b : R} :
    b ∈ sourceOfPrimeness R ↔ ∀ a x : R, a * x * b = 0 := by
  simp only [sourceOfPrimeness_def, mem_sourceOfPrimenessOf_iff, Set.mem_univ, forall_true_left]

/-- Expression of `sourceOfPrimeness R` as `⋂ a : R, sourceOfPrimenessAtUniv R a`. -/
theorem sourceOfPrimeness_eq_iInter :
    sourceOfPrimeness R = ⋂ a : R, sourceOfPrimenessAtUniv R a := by
  ext b
  simp only [mem_sourceOfPrimeness_iff, Set.mem_iInter, mem_sourceOfPrimenessAtUniv_iff]

variable {R} in
/-- Non-membership characterization for `sourceOfPrimeness`: `b ∉ P_R` if and only if
`R * R * b ≠ (0)`. -/
theorem notMem_sourceOfPrimeness_iff {b : R} :
    b ∉ sourceOfPrimeness R ↔ ∃ a x : R, a * x * b ≠ 0 := by
  simp only [mem_sourceOfPrimeness_iff, not_forall]

/-- The *source of semiprimeness* `S_R(A) = {b ∈ R | ∀ x ∈ A, b * x * b = 0}` of a subset `A`
in an associative (possibly non-unital) ring `R`. -/
def sourceOfSemiprimenessOf (A : Set R) : Set R :=
  {b : R | ∀ x ∈ A, b * x * b = 0}

/-- Definitional expansion of `sourceOfSemiprimenessOf`. -/
theorem sourceOfSemiprimenessOf_def (A : Set R) :
    sourceOfSemiprimenessOf R A = {b : R | ∀ x ∈ A, b * x * b = 0} := by
  rfl

variable {R} in
/-- Membership characterization for `sourceOfSemiprimenessOf`. -/
@[simp, grind =]
theorem mem_sourceOfSemiprimenessOf_iff {b : R} {A : Set R} :
    b ∈ sourceOfSemiprimenessOf R A ↔ ∀ x ∈ A, b * x * b = 0 :=
  Iff.rfl

/-- The *source of semiprimeness* `S_R = S_R(Set.univ) = {b ∈ R | ∀ x : R, b * x * b = 0}` of an
associative (possibly non-unital) ring `R`. -/
def sourceOfSemiprimeness : Set R :=
  sourceOfSemiprimenessOf R Set.univ

/-- Definitional expansion of `sourceOfSemiprimeness`. -/
theorem sourceOfSemiprimeness_def :
    sourceOfSemiprimeness R = sourceOfSemiprimenessOf R Set.univ := by
  rfl

variable {R} in
/-- Membership characterization for `sourceOfSemiprimeness`. -/
@[simp, grind =]
theorem mem_sourceOfSemiprimeness_iff {b : R} :
    b ∈ sourceOfSemiprimeness R ↔ ∀ x : R, b * x * b = 0 := by
  simp only [sourceOfSemiprimeness_def, mem_sourceOfSemiprimenessOf_iff, Set.mem_univ,
    forall_true_left]

variable {R}

/-- An element `a : R` is a *left zero-divisor* if there exists `b ≠ 0` such that `a * b = 0`. -/
def IsLeftZeroDivisor (a : R) : Prop :=
  ∃ b : R, b ≠ 0 ∧ a * b = 0

/-- Characterization of `IsLeftZeroDivisor`. -/
@[grind =]
theorem isLeftZeroDivisor_iff {a : R} : IsLeftZeroDivisor a ↔ ∃ b : R, b ≠ 0 ∧ a * b = 0 :=
  Iff.rfl

/-- An element `a` is a left zero-divisor if and only if it is not left-regular. -/
theorem isLeftZeroDivisor_iff_not_isLeftRegular {a : R} :
    IsLeftZeroDivisor a ↔ ¬ IsLeftRegular a := by
  refine ⟨fun ⟨b, hb, hab⟩ hreg ↦ hb (hreg ?_), fun hnot ↦ ?_⟩
  · simpa only [mul_zero] using hab
  · by_contra hzd
    refine hnot fun x y hxy ↦ ?_
    dsimp only at hxy
    rw [← sub_eq_zero]
    by_contra hsub
    exact hzd ⟨x - y, hsub, by rw [mul_sub, hxy, sub_self]⟩

/-- An element `a : R` is a *right zero-divisor* if there exists `b ≠ 0` such that `b * a = 0`. -/
def IsRightZeroDivisor (a : R) : Prop :=
  ∃ b : R, b ≠ 0 ∧ b * a = 0

/-- Characterization of `IsRightZeroDivisor`. -/
@[grind =]
theorem isRightZeroDivisor_iff {a : R} : IsRightZeroDivisor a ↔ ∃ b : R, b ≠ 0 ∧ b * a = 0 :=
  Iff.rfl

/-- An element `a` is a right zero-divisor if and only if it is not right-regular. -/
theorem isRightZeroDivisor_iff_not_isRightRegular {a : R} :
    IsRightZeroDivisor a ↔ ¬ IsRightRegular a := by
  refine ⟨fun ⟨b, hb, hba⟩ hreg ↦ hb (hreg ?_), fun hnot ↦ ?_⟩
  · simpa only [zero_mul] using hba
  · by_contra hzd
    refine hnot fun x y hxy ↦ ?_
    dsimp only at hxy
    rw [← sub_eq_zero]
    by_contra hsub
    exact hzd ⟨x - y, hsub, by rw [sub_mul, hxy, sub_self]⟩

/-- An element `a : R` is a *(two-sided) zero-divisor* if it is both a left zero-divisor and a
right zero-divisor. -/
def IsZeroDivisor (a : R) : Prop :=
  IsLeftZeroDivisor a ∧ IsRightZeroDivisor a

/-- Characterization of `IsZeroDivisor`. -/
@[grind =]
theorem isZeroDivisor_iff {a : R} :
    IsZeroDivisor a ↔ IsLeftZeroDivisor a ∧ IsRightZeroDivisor a :=
  Iff.rfl

/-- Positive integer power `a ^ (n + 1)` in an associative (possibly non-unital) ring `R`:
`posPow a 0 = a` and `posPow a (n + 1) = posPow a n * a`. -/
@[expose] def posPow (a : R) : ℕ → R
  | 0 => a
  | n + 1 => posPow a n * a

/-- Base case `posPow a 0 = a`. -/
@[simp, grind =]
theorem posPow_zero (a : R) : posPow a 0 = a := rfl

/-- Step equation `posPow a (n + 1) = posPow a n * a`. -/
@[simp, grind =]
theorem posPow_succ (a : R) (n : ℕ) : posPow a (n + 1) = posPow a n * a := rfl

/-- Compatibility of `posPow` with unital exponentiation: `posPow a n = a ^ (n + 1)`. -/
@[simp]
theorem posPow_eq_pow_succ {R : Type*} [Ring R] (a : R) (n : ℕ) :
    posPow a n = a ^ (n + 1) := by
  induction n with
  | zero => simp only [posPow_zero, zero_add, pow_one]
  | succ n ih => rw [posPow_succ, ih, ← pow_succ]

/-- An element `a : R` of an associative (possibly non-unital) ring `R` is *nilpotent* if
`a ^ (n + 1) = 0` for some `n : ℕ` (i.e. some positive integer exponent `n + 1 ≥ 1`). -/
def IsNilpotentElem (a : R) : Prop :=
  ∃ n : ℕ, posPow a n = 0

/-- Characterization of `IsNilpotentElem`. -/
@[grind =]
theorem isNilpotentElem_iff {a : R} : IsNilpotentElem a ↔ ∃ n : ℕ, posPow a n = 0 :=
  Iff.rfl

/-- Unital compatibility bridging `IsNilpotentElem` to Mathlib's `IsNilpotent`, valid for all
unital rings including trivial rings. -/
theorem isNilpotentElem_iff_isNilpotent {R : Type*} [Ring R] {a : R} :
    IsNilpotentElem a ↔ IsNilpotent a := by
  refine ⟨fun ⟨n, hn⟩ ↦ ⟨n + 1, by simpa only [posPow_eq_pow_succ] using hn⟩, fun ⟨n, hn⟩ ↦ ?_⟩
  cases n with
  | zero =>
    have h10 : (1 : R) = 0 := by simpa only [pow_zero] using hn
    refine ⟨0, ?_⟩
    rw [posPow_zero, ← mul_one a, h10, mul_zero]
  | succ k =>
    exact ⟨k, by simpa only [posPow_eq_pow_succ] using hn⟩

end Definitions

section BasicProperties

variable {R : Type*} [NonUnitalRing R]

/-- Zero always belongs to `sourceOfPrimenessAt R a A`. -/
theorem zero_mem_sourceOfPrimenessAt (a : R) (A : Set R) :
    (0 : R) ∈ sourceOfPrimenessAt R a A :=
  fun _ _ ↦ mul_zero _

/-- Every `sourceOfPrimenessAt R a A` is nonempty. -/
theorem nonempty_sourceOfPrimenessAt (a : R) (A : Set R) :
    (sourceOfPrimenessAt R a A).Nonempty :=
  ⟨0, zero_mem_sourceOfPrimenessAt a A⟩

/-- Zero always belongs to `sourceOfPrimenessOf R A`. -/
theorem zero_mem_sourceOfPrimenessOf (A : Set R) :
    (0 : R) ∈ sourceOfPrimenessOf R A :=
  mem_sourceOfPrimenessOf_iff.mpr fun _ _ _ ↦ mul_zero _

/-- Every `sourceOfPrimenessOf R A` is nonempty. -/
theorem nonempty_sourceOfPrimenessOf (A : Set R) :
    (sourceOfPrimenessOf R A).Nonempty :=
  ⟨0, zero_mem_sourceOfPrimenessOf A⟩

/-- Zero always belongs to `sourceOfPrimeness R`. -/
theorem zero_mem_sourceOfPrimeness :
    (0 : R) ∈ sourceOfPrimeness R :=
  zero_mem_sourceOfPrimenessOf Set.univ

/-- The source of primeness `sourceOfPrimeness R` is always nonempty. -/
theorem nonempty_sourceOfPrimeness :
    (sourceOfPrimeness R).Nonempty :=
  ⟨0, zero_mem_sourceOfPrimeness⟩

/-- For `a = 0`, `sourceOfPrimenessAt R 0 A` is the entire ring `Set.univ`. -/
@[simp]
theorem sourceOfPrimenessAt_zero (A : Set R) :
    sourceOfPrimenessAt R 0 A = Set.univ := by
  ext b
  simp only [mem_sourceOfPrimenessAt_iff, zero_mul, implies_true, Set.mem_univ]

/-- For a non-unital subring `A : NonUnitalSubring R` and `a : A`, the image of
`sourceOfPrimenessAtUniv A a` in `R` is contained in `sourceOfPrimenessAt R (a : R) (A : Set R)`. -/
theorem subtype_image_sourceOfPrimenessAt_subset (A : NonUnitalSubring R) (a : A) :
    Subtype.val '' sourceOfPrimenessAtUniv A a ⊆ sourceOfPrimenessAt R (a : R) (A : Set R) := by
  rintro _ ⟨b, hb, rfl⟩ x hx
  have hmul : a * ⟨x, hx⟩ * b = 0 := mem_sourceOfPrimenessAtUniv_iff.mp hb ⟨x, hx⟩
  exact congrArg Subtype.val hmul

variable (R) in
/-- The set `sourceOfPrimenessAt R a I` bundled as a `NonUnitalSubring R`. -/
def sourceOfPrimenessAtSubring (a : R) (I : Set R) :
    NonUnitalSubring R where
  carrier := sourceOfPrimenessAt R a I
  zero_mem' := zero_mem_sourceOfPrimenessAt a I
  add_mem' {x y} hx hy z hz := by
    rw [mul_add, hx z hz, hy z hz, add_zero]
  neg_mem' {x} hx z hz := by
    rw [mul_neg, hx z hz, neg_zero]
  mul_mem' {x y} hx _ z hz := by
    rw [← mul_assoc, hx z hz, zero_mul]

/-- Carrier set of `sourceOfPrimenessAtSubring`. -/
@[simp, grind =]
theorem coe_sourceOfPrimenessAtSubring (a : R) (I : Set R) :
    (sourceOfPrimenessAtSubring R a I : Set R) = sourceOfPrimenessAt R a I := by
  rfl

/-- Membership characterization for `sourceOfPrimenessAtSubring`. -/
@[simp, grind =]
theorem mem_sourceOfPrimenessAtSubring_iff {a b : R} {I : Set R} :
    b ∈ sourceOfPrimenessAtSubring R a I ↔ b ∈ sourceOfPrimenessAt R a I :=
  Iff.rfl

variable (R) in
/-- The set `sourceOfPrimenessOf R I` bundled as a `NonUnitalSubring R`. -/
def sourceOfPrimenessOfSubring (I : Set R) :
    NonUnitalSubring R :=
  ⨅ a : R, sourceOfPrimenessAtSubring R a I

/-- Definitional expansion of `sourceOfPrimenessOfSubring`. -/
theorem sourceOfPrimenessOfSubring_def (I : Set R) :
    sourceOfPrimenessOfSubring R I = ⨅ a : R, sourceOfPrimenessAtSubring R a I := by
  rfl

/-- Carrier set of `sourceOfPrimenessOfSubring`. -/
@[simp, grind =]
theorem coe_sourceOfPrimenessOfSubring (I : Set R) :
    (sourceOfPrimenessOfSubring R I : Set R) = sourceOfPrimenessOf R I := by
  ext x
  simp only [sourceOfPrimenessOfSubring_def, NonUnitalSubring.coe_iInf, Set.mem_iInter,
    coe_sourceOfPrimenessAtSubring, sourceOfPrimenessOf_def]

/-- Membership characterization for `sourceOfPrimenessOfSubring`. -/
@[simp, grind =]
theorem mem_sourceOfPrimenessOfSubring_iff {b : R} {I : Set R} :
    b ∈ sourceOfPrimenessOfSubring R I ↔ b ∈ sourceOfPrimenessOf R I := by
  rw [← SetLike.mem_coe, coe_sourceOfPrimenessOfSubring]

variable (R) in
/-- The ambient source of primeness `sourceOfPrimeness R` bundled as a `NonUnitalSubring R`. -/
def sourceOfPrimenessSubring : NonUnitalSubring R :=
  sourceOfPrimenessOfSubring R Set.univ

/-- Definitional expansion of `sourceOfPrimenessSubring`. -/
theorem sourceOfPrimenessSubring_def :
    sourceOfPrimenessSubring R = sourceOfPrimenessOfSubring R Set.univ := by
  rfl

/-- Carrier set of `sourceOfPrimenessSubring`. -/
@[simp, grind =]
theorem coe_sourceOfPrimenessSubring :
    (sourceOfPrimenessSubring R : Set R) = sourceOfPrimeness R :=
  coe_sourceOfPrimenessOfSubring Set.univ

/-- Membership characterization for `sourceOfPrimenessSubring`. -/
@[simp, grind =]
theorem mem_sourceOfPrimenessSubring_iff {b : R} :
    b ∈ sourceOfPrimenessSubring R ↔ b ∈ sourceOfPrimeness R :=
  mem_sourceOfPrimenessOfSubring_iff

/-- Direct-product formula for two associative (possibly non-unital) rings `R` and `S` and
nonempty subsets `A ⊆ R`, `B ⊆ S`: `P_{R × S}(A ×ˢ B) = P_R(A) ×ˢ P_S(B)`. -/
theorem sourceOfPrimenessOf_prod_hetero {S : Type*} [NonUnitalRing S] {A : Set R} {B : Set S}
    (hA : A.Nonempty) (hB : B.Nonempty) :
    sourceOfPrimenessOf (R × S) (A ×ˢ B) =
      sourceOfPrimenessOf R A ×ˢ sourceOfPrimenessOf S B := by
  ext ⟨x, y⟩
  simp only [mem_sourceOfPrimenessOf_iff, Set.mem_prod, Prod.forall, Prod.mk_mul_mk,
    Prod.mk_eq_zero]
  refine ⟨fun h ↦ ⟨fun r₁ a ha ↦ ?_, fun r₂ b hb ↦ ?_⟩,
    fun ⟨hx, hy⟩ r₁ r₂ a b ⟨ha, hb⟩ ↦ ⟨hx r₁ a ha, hy r₂ b hb⟩⟩
  · obtain ⟨b₀, hb₀⟩ := hB
    exact (h r₁ 0 a b₀ ⟨ha, hb₀⟩).1
  · obtain ⟨a₀, ha₀⟩ := hA
    exact (h 0 r₂ a₀ b ⟨ha₀, hb⟩).2

/-- **Direct-product formula (Theorem 2.2)**: for nonempty subsets `A, B ⊆ R` of an associative
(possibly non-unital) ring `R`, `P_{R × R}(A ×ˢ B) = P_R(A) ×ˢ P_R(B)`. -/
theorem sourceOfPrimenessOf_prod {A B : Set R} (hA : A.Nonempty) (hB : B.Nonempty) :
    sourceOfPrimenessOf (R × R) (A ×ˢ B) =
      sourceOfPrimenessOf R A ×ˢ sourceOfPrimenessOf R B :=
  sourceOfPrimenessOf_prod_hetero hA hB

/-- Direct-product formula for the ambient source of primeness across two rings:
`P_{R × S} = P_R ×ˢ P_S`. -/
theorem sourceOfPrimeness_prod_hetero {S : Type*} [NonUnitalRing S] :
    sourceOfPrimeness (R × S) = sourceOfPrimeness R ×ˢ sourceOfPrimeness S := by
  simpa only [sourceOfPrimeness_def, Set.univ_prod_univ] using
    sourceOfPrimenessOf_prod_hetero (Set.univ_nonempty (α := R)) (Set.univ_nonempty (α := S))

/-- Direct-product formula for the ambient source of primeness:
`P_{R × R} = P_R ×ˢ P_R`. -/
theorem sourceOfPrimeness_prod :
    sourceOfPrimeness (R × R) = sourceOfPrimeness R ×ˢ sourceOfPrimeness R :=
  sourceOfPrimeness_prod_hetero

/-- **Antitonicity in the subset argument (Lemma 2.8(1))**: if `A ⊆ B`, then
`sourceOfPrimenessOf R B ⊆ sourceOfPrimenessOf R A`. -/
theorem sourceOfPrimenessOf_anti {A B : Set R} (hAB : A ⊆ B) :
    sourceOfPrimenessOf R B ⊆ sourceOfPrimenessOf R A := by
  intro x hx
  rw [mem_sourceOfPrimenessOf_iff] at hx ⊢
  exact fun r a ha ↦ hx r a (hAB ha)

/-- Specialization of Lemma 2.8(1): `sourceOfPrimeness R ⊆ sourceOfPrimenessOf R A` for every
subset `A ⊆ R`. -/
theorem sourceOfPrimeness_subset_sourceOfPrimenessOf (A : Set R) :
    sourceOfPrimeness R ⊆ sourceOfPrimenessOf R A :=
  sourceOfPrimenessOf_anti (Set.subset_univ A)

/-- **Subring compatibility (Lemma 2.8(2), elementwise)**: if `A` is a non-unital subring of `R`
and `x ∈ A` belongs to `sourceOfPrimenessOf R A`, then `x ∈ sourceOfPrimeness A`. -/
theorem mem_sourceOfPrimeness_of_mem_sourceOfPrimenessOf (A : NonUnitalSubring R) (x : A)
    (hx : (x : R) ∈ sourceOfPrimenessOf R (A : Set R)) :
    x ∈ sourceOfPrimeness A := by
  rw [mem_sourceOfPrimeness_iff]
  intro a r
  apply Subtype.ext
  exact mem_sourceOfPrimenessOf_iff.mp hx (a : R) (r : R) r.2

/-- **Subring compatibility (Lemma 2.8(2), set-theoretic)**: for a non-unital subring `A` of `R`,
`(A : Set R) ∩ sourceOfPrimenessOf R (A : Set R) ⊆ Subtype.val '' sourceOfPrimeness A`. -/
theorem inter_sourceOfPrimenessOf_subset_subtype (A : NonUnitalSubring R) :
    (A : Set R) ∩ sourceOfPrimenessOf R (A : Set R) ⊆ Subtype.val '' sourceOfPrimeness A := by
  rintro x ⟨hxA, hxP⟩
  exact ⟨⟨x, hxA⟩, mem_sourceOfPrimeness_of_mem_sourceOfPrimenessOf A ⟨x, hxA⟩ hxP, rfl⟩

/-- **Inclusion in the source of semiprimeness (Theorem 2.10)**: for every subset `A ⊆ R`,
`sourceOfPrimenessOf R A ⊆ sourceOfSemiprimenessOf R A`. -/
theorem sourceOfPrimenessOf_subset_sourceOfSemiprimenessOf (A : Set R) :
    sourceOfPrimenessOf R A ⊆ sourceOfSemiprimenessOf R A := by
  intro b hb x hx
  exact mem_sourceOfPrimenessOf_iff.mp hb b x hx

/-- Ambient inclusion `sourceOfPrimeness R ⊆ sourceOfSemiprimeness R`. -/
theorem sourceOfPrimeness_subset_sourceOfSemiprimeness :
    sourceOfPrimeness R ⊆ sourceOfSemiprimeness R :=
  sourceOfPrimenessOf_subset_sourceOfSemiprimenessOf Set.univ

end BasicProperties

end Papers.arxiv_2208_04722

end
