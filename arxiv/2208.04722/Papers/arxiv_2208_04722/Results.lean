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

public import PaperLib.RingTheory.NonUnitalSubring.Idealizer
public import PaperLib.RingTheory.TwoSidedIdeal.Prime
public import PaperLib.RingTheory.TwoSidedIdeal.PrimeRadical
public import Mathlib.Algebra.Group.Idempotent
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2208_04722.Defs

/-!
# Structural Theorems, Ideals, Prime Rings, and Functoriality for the Source of Primeness

This module formalizes Theorem 2.4, Lemmas 2.6, 2.14, 2.16, and 2.18, Propositions 2.12 and 2.21,
and Corollary 2.20 from Didem Yeşil and Didem Karalarlıoğlu Camcı, *The Source Of Primeness Of
Rings* (`arXiv:2208.04722`), together with bundled `TwoSidedIdeal` APIs, prime-ideal bridges for
`S_R`, isomorphism invariance, and non-vacuity and counterexample constructions:

- Commutative unital square-zero inclusion `P_R ⊆ {x ∈ R | x ^ 2 = 0}` (Theorem 2.4).
- Right-, left-, and two-sided ideal properties and bundled `TwoSidedIdeal R` realizations for
  `S_R^a(I)`, `P_R(I)`, and `P_R` (Proposition 2.12, Lemma 2.14, and Introduction).
- Containment of `P_R` and `S_R` in every prime two-sided ideal and in the Baer–McCoy prime
  radical `(⊥ : TwoSidedIdeal R).primeRadical`, and `P_R = {0}` in prime rings (Introduction,
  Lemma 2.6, and Lemma 2.16).
- Boolean rings, zero-divisors in nontrivial rings, unital rings, and elementwise idempotent and
  nilpotent properties of `P_R` (Lemma 2.18 and Corollary 2.20).
- Functoriality under non-unital ring homomorphisms, embeddings, and ring isomorphisms
  (Proposition 2.21 and Introduction).
- Disproofs and non-degenerate witnesses on `PUnit`, `ℤ × ℤ`, and `ℤ × strictUpperTri3Int`.

## Main declarations

* `Papers.arxiv_2208_04722.sourceOfPrimeness_subset_sq_eq_zero`
* `Papers.arxiv_2208_04722.isTwoSidedIdeal_sourceOfPrimenessAtSubring`
* `Papers.arxiv_2208_04722.sourceOfPrimenessAtIdeal`
* `Papers.arxiv_2208_04722.isTwoSidedIdeal_sourceOfPrimenessOfSubring`
* `Papers.arxiv_2208_04722.sourceOfPrimenessOfIdeal`
* `Papers.arxiv_2208_04722.sourceOfPrimenessIdeal`
* `Papers.arxiv_2208_04722.sourceOfPrimeness_subset_of_isPrime`
* `Papers.arxiv_2208_04722.sourceOfPrimenessIdeal_le_of_isPrime`
* `Papers.arxiv_2208_04722.sourceOfPrimeness_subset_primeRadical_bot`
* `Papers.arxiv_2208_04722.sourceOfPrimenessIdeal_le_primeRadical_bot`
* `Papers.arxiv_2208_04722.sourceOfSemiprimeness_subset_of_isPrime`
* `Papers.arxiv_2208_04722.sourceOfSemiprimeness_subset_primeRadical_bot`
* `Papers.arxiv_2208_04722.sourceOfPrimeness_eq_singleton_zero_of_isPrimeRing`
* `Papers.arxiv_2208_04722.sourceOfPrimeness_eq_singleton_zero_of_forall_mul_mul_eq_zero`
* `Papers.arxiv_2208_04722.isZeroDivisor_of_mem_sourceOfPrimeness`
* `Papers.arxiv_2208_04722.sourceOfPrimeness_eq_singleton_zero_of_ring`
* `Papers.arxiv_2208_04722.isNilpotentElem_of_mem_sourceOfPrimeness`
* `Papers.arxiv_2208_04722.rangeRestrict_image_sourceOfPrimeness_eq_of_injective`
* `Papers.arxiv_2208_04722.image_sourceOfPrimeness_equiv`
* `Papers.arxiv_2208_04722.image_sourceOfSemiprimeness_equiv`
* `Papers.arxiv_2208_04722.exists_not_isPrimeRing_sourceOfPrimeness_eq_singleton_zero`
* `Papers.arxiv_2208_04722.exists_nonzero_mem_sourceOfPrimeness_isZeroDivisor_and_isNilpotentElem`

## Source correspondence

* `main.tex`:
  * Introduction (`main.tex:74-75, 83, 85-86, 93-95`) — `sourceOfPrimenessIdeal`,
    `sourceOfPrimeness_subset_primeRadical_bot`, `sourceOfPrimenessIdeal_le_primeRadical_bot`,
    `sourceOfSemiprimeness_subset_primeRadical_bot`, `image_sourceOfPrimeness_equiv`,
    `image_sourceOfSemiprimeness_equiv`, and
    `exists_not_isPrimeRing_sourceOfPrimeness_eq_singleton_zero` (disproving `main.tex:83`).
  * Theorem 2.4 (`main.tex:135-137`) — `sourceOfPrimeness_subset_sq_eq_zero`.
  * Lemma 2.6 (`main.tex:144-146`) — `sourceOfPrimeness_eq_singleton_zero_of_isPrimeRing`,
    `sourceOfPrimeness_eq_singleton_zero_of_forall_mul_mul_eq_zero`.
  * Proposition 2.12 (`main.tex:173-180`) —
    `isRightIdeal_sourceOfPrimenessAtSubring`, `isLeftIdeal_sourceOfPrimenessAtSubring`,
    `isTwoSidedIdeal_sourceOfPrimenessAtSubring`, `sourceOfPrimenessAtIdeal`.
  * Lemma 2.14 (`main.tex:188-190`) — `isRightIdeal_sourceOfPrimenessOfSubring`,
    `isTwoSidedIdeal_sourceOfPrimenessOfSubring`, `isTwoSidedIdeal_sourceOfPrimenessSubring`,
    `sourceOfPrimenessOfIdeal`, `sourceOfPrimenessIdeal`.
  * Lemma 2.16 (`main.tex:197-203`) — `sourceOfPrimeness_eq_singleton_zero_of_isPrimeRing`,
    `sourceOfPrimeness_subset_of_isPrime`, `sourceOfPrimenessIdeal_le_of_isPrime`.
  * Lemma 2.18 (`main.tex:211-218`) —
    `sourceOfPrimeness_eq_singleton_zero_of_forall_isIdempotentElem`,
    `isZeroDivisor_of_mem_sourceOfPrimeness`,
    `sourceOfPrimeness_eq_singleton_zero_of_exists_two_sided_one`,
    `sourceOfPrimeness_eq_singleton_zero_of_ring`.
  * Corollary 2.20 (`main.tex:228-236`) — `eq_zero_of_mem_sourceOfPrimeness_of_isIdempotentElem`,
    `isNilpotentElem_of_mem_sourceOfPrimeness`, `forall_mem_sourceOfPrimeness_isZeroDivisor`.
  * Proposition 2.21 (`main.tex:237-239`) — `rangeRestrict_image_sourceOfPrimeness_subset`,
    `rangeRestrict_image_sourceOfPrimeness_eq_of_injective`, `image_sourceOfPrimeness_subset`,
    `image_sourceOfPrimeness_eq_of_injective`, `image_sourceOfPrimeness_equiv`,
    `image_sourceOfSemiprimeness_equiv`.
-/

public section

namespace Papers.arxiv_2208_04722

section CommutativeUnital

/-- **Commutative unital square-zero inclusion (Theorem 2.4)**: in a commutative unital ring `R`,
`sourceOfPrimeness R ⊆ {x : R | x ^ 2 = 0}`. -/
theorem sourceOfPrimeness_subset_sq_eq_zero {R : Type*} [CommRing R] :
    sourceOfPrimeness R ⊆ {x : R | x ^ 2 = 0} := by
  intro x hx
  rw [Set.mem_ofPred_eq, sq]
  have h1 : x * 1 * x = 0 := mem_sourceOfPrimeness_iff.mp hx x 1
  simpa only [mul_one] using h1

end CommutativeUnital

section IdealStructure

variable {R : Type*} [NonUnitalRing R]

/-- **Right-ideal property of `S_R^a(I)` (Proposition 2.12(1))**: for any `a : R` and any subset
`I : Set R`, `sourceOfPrimenessAtSubring R a I` is a right ideal subring of `R`. -/
theorem isRightIdeal_sourceOfPrimenessAtSubring (a : R) (I : Set R) :
    (sourceOfPrimenessAtSubring R a I).IsRightIdeal := by
  rw [NonUnitalSubring.isRightIdeal_iff]
  intro r x hx
  rw [mem_sourceOfPrimenessAtSubring_iff, mem_sourceOfPrimenessAt_iff] at hx ⊢
  intro z hz
  rw [← mul_assoc, hx z hz, zero_mul]

/-- **Left-ideal property of `S_R^a(I)` (Proposition 2.12(2))**: if `I : NonUnitalSubring R` is a
right ideal subring of `R`, then `sourceOfPrimenessAtSubring R a (I : Set R)` is a left ideal
subring of `R`. -/
theorem isLeftIdeal_sourceOfPrimenessAtSubring (a : R) {I : NonUnitalSubring R}
    (hI : I.IsRightIdeal) :
    (sourceOfPrimenessAtSubring R a (I : Set R)).IsLeftIdeal := by
  rw [NonUnitalSubring.isLeftIdeal_iff]
  intro r x hx
  rw [mem_sourceOfPrimenessAtSubring_iff, mem_sourceOfPrimenessAt_iff] at hx ⊢
  intro z hz
  have hzr : z * r ∈ I := hI.mul_mem_right r hz
  calc
    a * z * (r * x) = a * (z * r) * x := by simp only [mul_assoc]
    _ = 0 := hx (z * r) hzr

/-- **Two-sided ideal property of `S_R^a(I)` (Proposition 2.12(3))**: if `I : NonUnitalSubring R` is
a right ideal subring of `R`, then `sourceOfPrimenessAtSubring R a (I : Set R)` is a two-sided
ideal subring of `R`. -/
theorem isTwoSidedIdeal_sourceOfPrimenessAtSubring (a : R) {I : NonUnitalSubring R}
    (hI : I.IsRightIdeal) :
    (sourceOfPrimenessAtSubring R a (I : Set R)).IsTwoSidedIdeal :=
  ⟨isLeftIdeal_sourceOfPrimenessAtSubring a hI,
    isRightIdeal_sourceOfPrimenessAtSubring a (I : Set R)⟩

/-- For any subset `I : Set R`, `sourceOfPrimenessOfSubring R I` is a right ideal subring of `R`. -/
theorem isRightIdeal_sourceOfPrimenessOfSubring (I : Set R) :
    (sourceOfPrimenessOfSubring R I).IsRightIdeal := by
  rw [sourceOfPrimenessOfSubring_def]
  exact NonUnitalSubring.isRightIdeal_iInf fun a ↦ isRightIdeal_sourceOfPrimenessAtSubring a I

/-- **Two-sided ideal property of `P_R(I)` (Lemma 2.14)**: if `I : NonUnitalSubring R` is a right
ideal subring of `R`, then `sourceOfPrimenessOfSubring R (I : Set R)` is a two-sided ideal
subring of `R`. -/
theorem isTwoSidedIdeal_sourceOfPrimenessOfSubring {I : NonUnitalSubring R} (hI : I.IsRightIdeal) :
    (sourceOfPrimenessOfSubring R (I : Set R)).IsTwoSidedIdeal := by
  rw [sourceOfPrimenessOfSubring_def]
  exact NonUnitalSubring.isTwoSidedIdeal_iInf fun a ↦
    isTwoSidedIdeal_sourceOfPrimenessAtSubring a hI

/-- The ambient source of primeness `sourceOfPrimenessSubring R` is a two-sided ideal subring of
`R`. -/
theorem isTwoSidedIdeal_sourceOfPrimenessSubring :
    (sourceOfPrimenessSubring R).IsTwoSidedIdeal := by
  rw [sourceOfPrimenessSubring_def]
  simpa only [NonUnitalSubring.coe_top] using
    isTwoSidedIdeal_sourceOfPrimenessOfSubring (NonUnitalSubring.isRightIdeal_top (R := R))

private def twoSidedIdealOfNonUnitalSubring (S : NonUnitalSubring R) (hS : S.IsTwoSidedIdeal) :
    TwoSidedIdeal R :=
  TwoSidedIdeal.mk' (S : Set R) S.zero_mem
    (fun hx hy ↦ S.add_mem hx hy) (fun hx ↦ S.neg_mem hx)
    (fun {x _} hy ↦ hS.1.mul_mem_left x hy) (fun {_ y} hx ↦ hS.2.mul_mem_right y hx)

variable (R) in
/-- **Bundled two-sided ideal `S_R^a(I)` (Proposition 2.12(3))**: if `I : NonUnitalSubring R` is a
right ideal subring of `R`, then `sourceOfPrimenessAt R a (I : Set R)` bundled as a
`TwoSidedIdeal R`. -/
def sourceOfPrimenessAtIdeal (a : R) {I : NonUnitalSubring R} (hI : I.IsRightIdeal) :
    TwoSidedIdeal R :=
  twoSidedIdealOfNonUnitalSubring (sourceOfPrimenessAtSubring R a (I : Set R))
    (isTwoSidedIdeal_sourceOfPrimenessAtSubring a hI)

private theorem sourceOfPrimenessAtIdeal_def (a : R) {I : NonUnitalSubring R}
    (hI : I.IsRightIdeal) :
    sourceOfPrimenessAtIdeal R a hI = twoSidedIdealOfNonUnitalSubring
      (sourceOfPrimenessAtSubring R a (I : Set R))
      (isTwoSidedIdeal_sourceOfPrimenessAtSubring a hI) := rfl

variable (R) in
/-- Carrier set of `sourceOfPrimenessAtIdeal`. -/
@[simp, grind =]
theorem coe_sourceOfPrimenessAtIdeal (a : R) {I : NonUnitalSubring R} (hI : I.IsRightIdeal) :
    (sourceOfPrimenessAtIdeal R a hI : Set R) = sourceOfPrimenessAt R a (I : Set R) := by
  rw [sourceOfPrimenessAtIdeal_def, twoSidedIdealOfNonUnitalSubring, TwoSidedIdeal.coe_mk',
    coe_sourceOfPrimenessAtSubring]

/-- Membership characterization for `sourceOfPrimenessAtIdeal`. -/
@[simp, grind =]
theorem mem_sourceOfPrimenessAtIdeal_iff {a b : R} {I : NonUnitalSubring R} (hI : I.IsRightIdeal) :
    b ∈ sourceOfPrimenessAtIdeal R a hI ↔ b ∈ sourceOfPrimenessAt R a (I : Set R) := by
  rw [← SetLike.mem_coe, coe_sourceOfPrimenessAtIdeal]

variable (R) in
/-- **Bundled two-sided ideal `P_R(I)` (Lemma 2.14)**: if `I : NonUnitalSubring R` is a right ideal
subring of `R`, then `sourceOfPrimenessOf R (I : Set R)` bundled as a `TwoSidedIdeal R`. -/
def sourceOfPrimenessOfIdeal {I : NonUnitalSubring R} (hI : I.IsRightIdeal) : TwoSidedIdeal R :=
  twoSidedIdealOfNonUnitalSubring (sourceOfPrimenessOfSubring R (I : Set R))
    (isTwoSidedIdeal_sourceOfPrimenessOfSubring hI)

private theorem sourceOfPrimenessOfIdeal_def {I : NonUnitalSubring R} (hI : I.IsRightIdeal) :
    sourceOfPrimenessOfIdeal R hI = twoSidedIdealOfNonUnitalSubring
      (sourceOfPrimenessOfSubring R (I : Set R))
      (isTwoSidedIdeal_sourceOfPrimenessOfSubring hI) := rfl

variable (R) in
/-- Carrier set of `sourceOfPrimenessOfIdeal`. -/
@[simp, grind =]
theorem coe_sourceOfPrimenessOfIdeal {I : NonUnitalSubring R} (hI : I.IsRightIdeal) :
    (sourceOfPrimenessOfIdeal R hI : Set R) = sourceOfPrimenessOf R (I : Set R) := by
  rw [sourceOfPrimenessOfIdeal_def, twoSidedIdealOfNonUnitalSubring, TwoSidedIdeal.coe_mk',
    coe_sourceOfPrimenessOfSubring]

/-- Membership characterization for `sourceOfPrimenessOfIdeal`. -/
@[simp, grind =]
theorem mem_sourceOfPrimenessOfIdeal_iff {b : R} {I : NonUnitalSubring R} (hI : I.IsRightIdeal) :
    b ∈ sourceOfPrimenessOfIdeal R hI ↔ b ∈ sourceOfPrimenessOf R (I : Set R) := by
  rw [← SetLike.mem_coe, coe_sourceOfPrimenessOfIdeal]

variable (R) in
/-- **Bundled two-sided ideal `P_R` (Introduction and Lemma 2.14)**: the ambient source of
primeness `sourceOfPrimeness R` bundled as a `TwoSidedIdeal R`. -/
def sourceOfPrimenessIdeal : TwoSidedIdeal R :=
  twoSidedIdealOfNonUnitalSubring (sourceOfPrimenessSubring R)
    (isTwoSidedIdeal_sourceOfPrimenessSubring (R := R))

private theorem sourceOfPrimenessIdeal_def :
    sourceOfPrimenessIdeal R = twoSidedIdealOfNonUnitalSubring (sourceOfPrimenessSubring R)
      (isTwoSidedIdeal_sourceOfPrimenessSubring (R := R)) := rfl

variable (R) in
/-- Carrier set of `sourceOfPrimenessIdeal`. -/
@[simp, grind =]
theorem coe_sourceOfPrimenessIdeal :
    (sourceOfPrimenessIdeal R : Set R) = sourceOfPrimeness R := by
  rw [sourceOfPrimenessIdeal_def, twoSidedIdealOfNonUnitalSubring, TwoSidedIdeal.coe_mk',
    coe_sourceOfPrimenessSubring]

/-- Membership characterization for `sourceOfPrimenessIdeal`. -/
@[simp, grind =]
theorem mem_sourceOfPrimenessIdeal_iff {b : R} :
    b ∈ sourceOfPrimenessIdeal R ↔ b ∈ sourceOfPrimeness R := by
  rw [← SetLike.mem_coe, coe_sourceOfPrimenessIdeal]

end IdealStructure

section PrimeIdealsAndPrimeRings

variable {R : Type*} [NonUnitalRing R]

private lemma top_mul_top_mul_span_singleton_le_of_mem_sourceOfPrimeness {x : R}
    (hx : x ∈ sourceOfPrimeness R) (P : TwoSidedIdeal R) :
    (⊤ : TwoSidedIdeal R) * ((⊤ : TwoSidedIdeal R) * TwoSidedIdeal.span {x}) ≤ P := by
  refine TwoSidedIdeal.mul_le.mpr fun a _ v hv ↦ ?_
  refine TwoSidedIdeal.mul_induction_on hv ?_
    (by rw [mul_zero]; exact P.zero_mem)
    (fun _ _ h₁ h₂ ↦ by rw [mul_add]; exact P.add_mem h₁ h₂)
    (fun _ h₁ ↦ by rw [mul_neg]; exact P.neg_mem h₁)
  intro r _ y hy
  revert r
  induction hy using TwoSidedIdeal.span_induction with
  | mem w hw =>
    intro r _
    obtain rfl : w = x := hw
    rw [← mul_assoc, mem_sourceOfPrimeness_iff.mp hx a r]
    exact P.zero_mem
  | zero =>
    intro r _
    rw [mul_zero, mul_zero]
    exact P.zero_mem
  | add u v _ _ ihu ihv =>
    intro r _
    rw [mul_add, mul_add]
    exact P.add_mem (ihu r trivial) (ihv r trivial)
  | neg u _ ihu =>
    intro r _
    rw [mul_neg, mul_neg]
    exact P.neg_mem (ihu r trivial)
  | left_absorb s u _ ihu =>
    intro r _
    have heq : a * (r * (s * u)) = a * ((r * s) * u) := by simp only [mul_assoc]
    rw [heq]
    exact ihu (r * s) trivial
  | right_absorb s u _ ihu =>
    intro r _
    have heq : a * (r * (u * s)) = (a * (r * u)) * s := by simp only [mul_assoc]
    rw [heq]
    exact P.mul_mem_right _ s (ihu r trivial)

/-- **Containment in every prime two-sided ideal (Lemma 2.16(2))**: for every prime two-sided
ideal `P` of an associative (possibly non-unital) ring `R`, `sourceOfPrimeness R ⊆ (P : Set R)`. -/
theorem sourceOfPrimeness_subset_of_isPrime {P : TwoSidedIdeal R} (hP : P.IsPrime) :
    sourceOfPrimeness R ⊆ (P : Set R) := by
  intro x hx
  have htop : ¬ ((⊤ : TwoSidedIdeal R) ≤ P) := fun hle ↦ hP.ne_top (top_le_iff.mp hle)
  have hprod : (⊤ : TwoSidedIdeal R) * ((⊤ : TwoSidedIdeal R) * TwoSidedIdeal.span {x}) ≤ P :=
    top_mul_top_mul_span_singleton_le_of_mem_sourceOfPrimeness hx P
  have h1 : (⊤ : TwoSidedIdeal R) * TwoSidedIdeal.span {x} ≤ P :=
    (hP.le_or_le hprod).resolve_left htop
  have h2 : TwoSidedIdeal.span {x} ≤ P :=
    (hP.le_or_le h1).resolve_left htop
  exact h2 (TwoSidedIdeal.subset_span rfl)

/-- **Ideal-order containment in every prime two-sided ideal (Lemma 2.16(2))**: for every prime
two-sided ideal `P` of `R`, `sourceOfPrimenessIdeal R ≤ P`. -/
theorem sourceOfPrimenessIdeal_le_of_isPrime {P : TwoSidedIdeal R} (hP : P.IsPrime) :
    sourceOfPrimenessIdeal R ≤ P := fun _ hx ↦
  sourceOfPrimeness_subset_of_isPrime hP (mem_sourceOfPrimenessIdeal_iff.mp hx)

/-- **Containment in the Baer–McCoy prime radical (Introduction)**: in any associative (possibly
non-unital) ring `R`, `sourceOfPrimeness R` is contained in `(⊥ : TwoSidedIdeal R).primeRadical`. -/
theorem sourceOfPrimeness_subset_primeRadical_bot :
    sourceOfPrimeness R ⊆ ((⊥ : TwoSidedIdeal R).primeRadical : Set R) := by
  intro x hx
  rw [SetLike.mem_coe, TwoSidedIdeal.mem_primeRadical_iff]
  intro P hP _
  exact sourceOfPrimeness_subset_of_isPrime hP hx

/-- **Ideal-order containment in the Baer–McCoy prime radical (Introduction)**: in any associative
(possibly non-unital) ring `R`, `sourceOfPrimenessIdeal R ≤ (⊥ : TwoSidedIdeal R).primeRadical`. -/
theorem sourceOfPrimenessIdeal_le_primeRadical_bot :
    sourceOfPrimenessIdeal R ≤ (⊥ : TwoSidedIdeal R).primeRadical := fun _ hx ↦
  sourceOfPrimeness_subset_primeRadical_bot (mem_sourceOfPrimenessIdeal_iff.mp hx)

private lemma mul_mul_eq_zero_of_mem_span_singleton_sourceOfSemiprimeness {x : R}
    (hx : x ∈ sourceOfSemiprimeness R) {u : R} (hu : u ∈ TwoSidedIdeal.span {x}) (r : R) :
    x * r * u = 0 := by
  revert r
  induction hu using TwoSidedIdeal.span_induction with
  | mem w hw => intro r; obtain rfl : w = x := hw; exact mem_sourceOfSemiprimeness_iff.mp hx r
  | zero => intro r; rw [mul_zero]
  | add _ _ _ _ ih₁ ih₂ => intro r; rw [mul_add, ih₁ r, ih₂ r, add_zero]
  | neg _ _ ih₁ => intro r; rw [mul_neg, ih₁ r, neg_zero]
  | left_absorb s u₁ _ ih₁ =>
    intro r; have heq : x * r * (s * u₁) = x * (r * s) * u₁ := by simp only [mul_assoc]
    rw [heq, ih₁ (r * s)]
  | right_absorb s u₁ _ ih₁ =>
    intro r; have heq : x * r * (u₁ * s) = x * r * u₁ * s := by simp only [mul_assoc]
    rw [heq, ih₁ r, zero_mul]

private lemma mem_span_mul_mul_eq_zero_of_mem_sourceOfSemiprimeness {x : R}
    (hx : x ∈ sourceOfSemiprimeness R) {u : R} (hu : u ∈ TwoSidedIdeal.span {x}) (r : R)
    {v : R} (hv : v ∈ TwoSidedIdeal.span {x}) :
    u * (r * v) = 0 := by
  revert r
  induction hu using TwoSidedIdeal.span_induction with
  | mem w hw =>
    intro r; obtain rfl : w = x := hw; rw [← mul_assoc]
    exact mul_mul_eq_zero_of_mem_span_singleton_sourceOfSemiprimeness hx hv r
  | zero => intro r; rw [zero_mul]
  | add _ _ _ _ ih₁ ih₂ => intro r; rw [add_mul, ih₁ r, ih₂ r, add_zero]
  | neg _ _ ih₁ => intro r; rw [neg_mul, ih₁ r, neg_zero]
  | left_absorb s u₁ _ ih₁ =>
    intro r; have heq : s * u₁ * (r * v) = s * (u₁ * (r * v)) := by simp only [mul_assoc]
    rw [heq, ih₁ r, mul_zero]
  | right_absorb s u₁ _ ih₁ =>
    intro r; have heq : u₁ * s * (r * v) = u₁ * (s * r * v) := by simp only [mul_assoc]
    rw [heq, ih₁ (s * r)]

private lemma span_mul_top_mul_span_le_of_mem_sourceOfSemiprimeness {x : R}
    (hx : x ∈ sourceOfSemiprimeness R) (P : TwoSidedIdeal R) :
    TwoSidedIdeal.span {x} * ((⊤ : TwoSidedIdeal R) * TwoSidedIdeal.span {x}) ≤ P := by
  refine TwoSidedIdeal.mul_le.mpr fun u hu w hw ↦ ?_
  refine TwoSidedIdeal.mul_induction_on hw ?_
    (by rw [mul_zero]; exact P.zero_mem)
    (fun _ _ h₁ h₂ ↦ by rw [mul_add]; exact P.add_mem h₁ h₂)
    (fun _ h₁ ↦ by rw [mul_neg]; exact P.neg_mem h₁)
  intro r _ v hv
  rw [mem_span_mul_mul_eq_zero_of_mem_sourceOfSemiprimeness hx hu r hv]
  exact P.zero_mem

/-- **Containment of the source of semiprimeness in every prime two-sided ideal**: for every prime
two-sided ideal `P` of an associative (possibly non-unital) ring `R`,
`sourceOfSemiprimeness R ⊆ (P : Set R)`. -/
theorem sourceOfSemiprimeness_subset_of_isPrime {P : TwoSidedIdeal R} (hP : P.IsPrime) :
    sourceOfSemiprimeness R ⊆ (P : Set R) := by
  intro x hx
  have hprod : TwoSidedIdeal.span {x} * ((⊤ : TwoSidedIdeal R) * TwoSidedIdeal.span {x}) ≤ P :=
    span_mul_top_mul_span_le_of_mem_sourceOfSemiprimeness hx P
  rcases hP.le_or_le hprod with h1 | h2
  · exact h1 (TwoSidedIdeal.subset_span rfl)
  · have htop : ¬ ((⊤ : TwoSidedIdeal R) ≤ P) := fun hle ↦ hP.ne_top (top_le_iff.mp hle)
    exact (hP.le_or_le h2).resolve_left htop (TwoSidedIdeal.subset_span rfl)

/-- **Containment of the source of semiprimeness in the Baer–McCoy prime radical**: in any
associative (possibly non-unital) ring `R`, `sourceOfSemiprimeness R` is contained in
`(⊥ : TwoSidedIdeal R).primeRadical`. -/
theorem sourceOfSemiprimeness_subset_primeRadical_bot :
    sourceOfSemiprimeness R ⊆ ((⊥ : TwoSidedIdeal R).primeRadical : Set R) := by
  intro x hx
  rw [SetLike.mem_coe, TwoSidedIdeal.mem_primeRadical_iff]
  intro P hP _
  exact sourceOfSemiprimeness_subset_of_isPrime hP hx

/-- **Triviality in prime rings (Lemma 2.6 and Lemma 2.16(1))**: if `R` is an associative prime
ring, then `sourceOfPrimeness R = {0}`. -/
theorem sourceOfPrimeness_eq_singleton_zero_of_isPrimeRing [IsPrimeRing R] :
    sourceOfPrimeness R = {0} := by
  apply Set.Subset.antisymm
  · intro x hx
    have hbot : x ∈ (⊥ : TwoSidedIdeal R) :=
      sourceOfPrimeness_subset_of_isPrime IsPrimeRing.isPrime_bot hx
    exact (TwoSidedIdeal.mem_bot R).mp hbot
  · exact Set.singleton_subset_iff.mpr zero_mem_sourceOfPrimeness

/-- **Elementwise prime-ring criterion (Lemma 2.6)**: if `∀ a b : R, (∀ r : R, a * r * b = 0) →
a = 0 ∨ b = 0`, then `sourceOfPrimeness R = {0}`. -/
theorem sourceOfPrimeness_eq_singleton_zero_of_forall_mul_mul_eq_zero
    (hprime : ∀ a b : R, (∀ r : R, a * r * b = 0) → a = 0 ∨ b = 0) :
    sourceOfPrimeness R = {0} := by
  apply Set.Subset.antisymm
  · intro x hx
    rcases hprime x x (fun r ↦ mem_sourceOfPrimeness_iff.mp hx x r) with h0 | h0 <;> exact h0
  · exact Set.singleton_subset_iff.mpr zero_mem_sourceOfPrimeness

end PrimeIdealsAndPrimeRings

section SpecialElements

variable {R : Type*} [NonUnitalRing R]

/-- **Boolean rings (Lemma 2.18(1))**: if every element of `R` is idempotent, then
`sourceOfPrimeness R = {0}`. -/
theorem sourceOfPrimeness_eq_singleton_zero_of_forall_isIdempotentElem
    (hidem : ∀ x : R, IsIdempotentElem x) :
    sourceOfPrimeness R = {0} := by
  apply Set.Subset.antisymm
  · intro a ha
    have h3 : a * a * a = 0 := mem_sourceOfPrimeness_iff.mp ha a a
    have ha2 : a * a = a := hidem a
    rw [ha2, ha2] at h3
    exact h3
  · exact Set.singleton_subset_iff.mpr zero_mem_sourceOfPrimeness

/-- **Zero-divisors in nontrivial rings (Lemma 2.18(2))**: in any nontrivial associative
(possibly non-unital) ring `R`, every element `a ∈ sourceOfPrimeness R` is both a left and a
right zero-divisor. -/
theorem isZeroDivisor_of_mem_sourceOfPrimeness [Nontrivial R] {a : R}
    (ha : a ∈ sourceOfPrimeness R) :
    IsZeroDivisor a := by
  rw [isZeroDivisor_iff, isLeftZeroDivisor_iff, isRightZeroDivisor_iff]
  by_cases ha0 : a = 0
  · subst ha0
    obtain ⟨b, hb⟩ := exists_ne (0 : R)
    exact ⟨⟨b, hb, zero_mul b⟩, ⟨b, hb, mul_zero b⟩⟩
  · refine ⟨?_, ?_⟩
    · by_cases hxa : ∃ x : R, x * a ≠ 0
      · obtain ⟨x, hx⟩ := hxa
        exact ⟨x * a, hx, by rw [← mul_assoc]; exact mem_sourceOfPrimeness_iff.mp ha a x⟩
      · push Not at hxa
        exact ⟨a, ha0, hxa a⟩
    · by_cases haa : a * a = 0
      · exact ⟨a, ha0, haa⟩
      · exact ⟨a * a, haa, mem_sourceOfPrimeness_iff.mp ha a a⟩

/-- **Rings with a two-sided identity element (Lemma 2.18(3), non-unital formulation)**: if `R`
admits a two-sided multiplicative identity `e`, then `sourceOfPrimeness R = {0}`. -/
theorem sourceOfPrimeness_eq_singleton_zero_of_exists_two_sided_one
    (hone : ∃ e : R, ∀ x : R, e * x = x ∧ x * e = x) :
    sourceOfPrimeness R = {0} := by
  obtain ⟨e, he⟩ := hone
  apply Set.Subset.antisymm
  · intro a ha
    have h0 : e * e * a = 0 := mem_sourceOfPrimeness_iff.mp ha e e
    rw [(he e).1, (he a).1] at h0
    exact h0
  · exact Set.singleton_subset_iff.mpr zero_mem_sourceOfPrimeness

/-- **Unital rings (Lemma 2.18(3))**: if `R` is a unital associative ring (`Ring R`), then
`sourceOfPrimeness R = {0}`. -/
theorem sourceOfPrimeness_eq_singleton_zero_of_ring {R : Type*} [Ring R] :
    sourceOfPrimeness R = {0} :=
  sourceOfPrimeness_eq_singleton_zero_of_exists_two_sided_one
    ⟨1, fun x ↦ ⟨one_mul x, mul_one x⟩⟩

/-- **No nonzero idempotents in `P_R` (Corollary 2.20(1))**: every idempotent element in
`sourceOfPrimeness R` equals `0`. -/
theorem eq_zero_of_mem_sourceOfPrimeness_of_isIdempotentElem {a : R}
    (ha : a ∈ sourceOfPrimeness R) (hidem : IsIdempotentElem a) :
    a = 0 := by
  have h3 : a * a * a = 0 := mem_sourceOfPrimeness_iff.mp ha a a
  have ha2 : a * a = a := hidem
  rw [ha2, ha2] at h3
  exact h3

/-- **Nilpotency of elements in `P_R` (Corollary 2.20(2))**: every element `a ∈ sourceOfPrimeness R`
is nilpotent (specifically `posPow a 2 = a * a * a = 0`). -/
theorem isNilpotentElem_of_mem_sourceOfPrimeness {a : R} (ha : a ∈ sourceOfPrimeness R) :
    IsNilpotentElem a := by
  rw [isNilpotentElem_iff]
  refine ⟨2, ?_⟩
  simp only [posPow_succ, posPow_zero]
  exact mem_sourceOfPrimeness_iff.mp ha a a

/-- **Every element of `P_R` is a zero-divisor in nontrivial rings (Corollary 2.20(3))**. -/
theorem forall_mem_sourceOfPrimeness_isZeroDivisor [Nontrivial R] :
    ∀ a ∈ sourceOfPrimeness R, IsZeroDivisor a :=
  fun _ ha ↦ isZeroDivisor_of_mem_sourceOfPrimeness ha

end SpecialElements

section Homomorphisms

variable {R T : Type*} [NonUnitalRing R] [NonUnitalRing T]

/-- **Forward image under non-unital ring homomorphisms (Proposition 2.21(1))**: for any
`f : R →ₙ+* T`, `f.rangeRestrict '' sourceOfPrimeness R ⊆ sourceOfPrimeness f.range`. -/
theorem rangeRestrict_image_sourceOfPrimeness_subset (f : R →ₙ+* T) :
    f.rangeRestrict '' sourceOfPrimeness R ⊆ sourceOfPrimeness f.range := by
  rintro _ ⟨a, ha, rfl⟩
  rw [mem_sourceOfPrimeness_iff]
  rintro ⟨_, ⟨r₁, rfl⟩⟩ ⟨_, ⟨r₂, rfl⟩⟩
  apply Subtype.ext
  change f r₁ * f r₂ * f a = 0
  rw [← map_mul, ← map_mul, mem_sourceOfPrimeness_iff.mp ha r₁ r₂, map_zero]

/-- **Exact image under injective non-unital ring homomorphisms (Proposition 2.21(2))**: if
`f : R →ₙ+* T` is injective, then
`f.rangeRestrict '' sourceOfPrimeness R = sourceOfPrimeness f.range`. -/
theorem rangeRestrict_image_sourceOfPrimeness_eq_of_injective (f : R →ₙ+* T)
    (hf : Function.Injective f) :
    f.rangeRestrict '' sourceOfPrimeness R = sourceOfPrimeness f.range := by
  apply Set.Subset.antisymm (rangeRestrict_image_sourceOfPrimeness_subset f)
  rintro ⟨y, ⟨r, rfl⟩⟩ hy
  refine ⟨r, ?_, rfl⟩
  rw [mem_sourceOfPrimeness_iff]
  intro r₁ r₂
  apply hf
  rw [map_mul, map_mul, map_zero]
  have hmem := mem_sourceOfPrimeness_iff.mp hy (f.rangeRestrict r₁) (f.rangeRestrict r₂)
  exact congrArg Subtype.val hmem

/-- Ambient `T`-image formulation of Proposition 2.21(1). -/
theorem image_sourceOfPrimeness_subset (f : R →ₙ+* T) :
    f '' sourceOfPrimeness R ⊆ Subtype.val '' sourceOfPrimeness f.range := by
  rintro _ ⟨a, ha, rfl⟩
  exact ⟨f.rangeRestrict a, rangeRestrict_image_sourceOfPrimeness_subset f ⟨a, ha, rfl⟩, rfl⟩

/-- Ambient `T`-image formulation of Proposition 2.21(2). -/
theorem image_sourceOfPrimeness_eq_of_injective (f : R →ₙ+* T) (hf : Function.Injective f) :
    f '' sourceOfPrimeness R = Subtype.val '' sourceOfPrimeness f.range := by
  rw [← rangeRestrict_image_sourceOfPrimeness_eq_of_injective f hf, Set.image_image]
  rfl

/-- **Invariance of `P_R` under ring isomorphisms (Introduction)**: for any `e : R ≃+* T`,
`e '' sourceOfPrimeness R = sourceOfPrimeness T`. -/
theorem image_sourceOfPrimeness_equiv (e : R ≃+* T) :
    e '' sourceOfPrimeness R = sourceOfPrimeness T := by
  apply Set.Subset.antisymm
  · rintro _ ⟨a, ha, rfl⟩
    rw [mem_sourceOfPrimeness_iff]
    intro t₁ t₂
    simpa only [map_mul, RingEquiv.apply_symm_apply, map_zero] using
      congrArg e (mem_sourceOfPrimeness_iff.mp ha (e.symm t₁) (e.symm t₂))
  · intro y hy
    refine ⟨e.symm y, ?_, RingEquiv.apply_symm_apply e y⟩
    rw [mem_sourceOfPrimeness_iff]
    intro r₁ r₂
    apply e.injective
    rw [map_mul, map_mul, RingEquiv.apply_symm_apply, map_zero]
    exact mem_sourceOfPrimeness_iff.mp hy (e r₁) (e r₂)

/-- **Invariance of `S_R` under ring isomorphisms (Introduction)**: for any `e : R ≃+* T`,
`e '' sourceOfSemiprimeness R = sourceOfSemiprimeness T`. -/
theorem image_sourceOfSemiprimeness_equiv (e : R ≃+* T) :
    e '' sourceOfSemiprimeness R = sourceOfSemiprimeness T := by
  apply Set.Subset.antisymm
  · rintro _ ⟨a, ha, rfl⟩
    rw [mem_sourceOfSemiprimeness_iff]
    intro t
    simpa only [map_mul, RingEquiv.apply_symm_apply, map_zero] using
      congrArg e (mem_sourceOfSemiprimeness_iff.mp ha (e.symm t))
  · intro y hy
    refine ⟨e.symm y, ?_, RingEquiv.apply_symm_apply e y⟩
    rw [mem_sourceOfSemiprimeness_iff]
    intro r
    apply e.injective
    rw [map_mul, map_mul, RingEquiv.apply_symm_apply, map_zero]
    exact mem_sourceOfSemiprimeness_iff.mp hy (e r)

end Homomorphisms

section Witnesses

/-- In the zero ring `PUnit`, `0` belongs to `sourceOfPrimeness PUnit`. -/
theorem zero_mem_sourceOfPrimeness_punit :
    (0 : PUnit) ∈ sourceOfPrimeness PUnit :=
  zero_mem_sourceOfPrimeness

/-- In the zero ring `PUnit`, `0` is not a left zero-divisor. -/
theorem not_isLeftZeroDivisor_punit : ¬ IsLeftZeroDivisor (0 : PUnit) := by
  rw [isLeftZeroDivisor_iff]
  rintro ⟨b, hb, _⟩
  exact hb (Subsingleton.elim b 0)

/-- In the zero ring `PUnit`, `0` is not a right zero-divisor. -/
theorem not_isRightZeroDivisor_punit : ¬ IsRightZeroDivisor (0 : PUnit) := by
  rw [isRightZeroDivisor_iff]
  rintro ⟨b, hb, _⟩
  exact hb (Subsingleton.elim b 0)

/-- Counterexample showing `[Nontrivial R]` is necessary in Lemma 2.18(2) and Corollary 2.20(3):
in `PUnit`, `0 ∈ sourceOfPrimeness PUnit` is not a zero-divisor because no nonzero element
exists. -/
theorem not_isZeroDivisor_punit :
    ¬ IsZeroDivisor (0 : PUnit) := by
  intro hzd
  rw [isZeroDivisor_iff, isLeftZeroDivisor_iff] at hzd
  obtain ⟨⟨b, hb, _⟩, _⟩ := hzd
  exact hb (Subsingleton.elim b 0)

/-- The unital ring `ℤ × ℤ` has trivial source of primeness `sourceOfPrimeness (ℤ × ℤ) = {0}`. -/
theorem sourceOfPrimeness_int_prod_int : sourceOfPrimeness (ℤ × ℤ) = {0} :=
  sourceOfPrimeness_eq_singleton_zero_of_ring

/-- The commutative unital ring `ℤ × ℤ` is not a prime ring, witnessed by
`(1, 0) * r * (0, 1) = (0, 0)` for all `r : ℤ × ℤ`. -/
theorem not_isPrimeRing_int_prod_int : ¬ IsPrimeRing (ℤ × ℤ) := by
  rw [isPrimeRing_iff_forall_mul_mul_eq_zero]
  rintro ⟨_, hprime⟩
  have hmul : ∀ r : ℤ × ℤ, ((1 : ℤ), (0 : ℤ)) * r * ((0 : ℤ), (1 : ℤ)) = 0 := fun ⟨a, b⟩ ↦ by
    simp only [Prod.mk_mul_mk, mul_zero, zero_mul, Prod.mk_eq_zero, and_self]
  rcases hprime ((1 : ℤ), (0 : ℤ)) ((0 : ℤ), (1 : ℤ)) hmul with h1 | h2
  · exact one_ne_zero (congrArg Prod.fst h1)
  · exact one_ne_zero (congrArg Prod.snd h2)

/-- **Disproof of the necessity claim in Section 1 (`main.tex:83`)**: under all standing
hypotheses of the paper, `sourceOfPrimeness R = {0}` does not imply that `R` is a prime ring,
witnessed by the nontrivial associative ring `ℤ × ℤ`. -/
theorem exists_not_isPrimeRing_sourceOfPrimeness_eq_singleton_zero :
    ∃ (R : Type) (_ : NonUnitalRing R),
      Nontrivial R ∧ sourceOfPrimeness R = {0} ∧ ¬ IsPrimeRing R :=
  ⟨ℤ × ℤ, inferInstance, inferInstance, sourceOfPrimeness_int_prod_int,
    not_isPrimeRing_int_prod_int⟩

/-- The non-unital subring of strictly upper triangular `3 × 3` integer matrices. -/
def strictUpperTri3Int : NonUnitalSubring (Matrix (Fin 3) (Fin 3) ℤ) where
  carrier := {M : Matrix (Fin 3) (Fin 3) ℤ | ∀ i j : Fin 3, j ≤ i → M i j = 0}
  zero_mem' _ _ _ := rfl
  add_mem' {A B} hA hB i j hij := by
    simp only [Matrix.add_apply, hA i j hij, hB i j hij, add_zero]
  neg_mem' {A} hA i j hij := by
    simp only [Matrix.neg_apply, hA i j hij, neg_zero]
  mul_mem' {A B} hA hB i j hij := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k ≤ i
    · rw [hA i k hk, zero_mul]
    · have hjk : j ≤ k := hij.trans (le_of_not_ge hk)
      rw [hB k j hjk, mul_zero]

/-- `strictUpperTri3Int` has non-zero multiplication: `E_{0,1} * E_{1,2} = E_{0,2} ≠ 0`. -/
theorem strictUpperTri3Int_mul_ne_zero :
    ∃ x y : strictUpperTri3Int, x * y ≠ 0 := by
  let e01 : strictUpperTri3Int :=
    ⟨Matrix.single (0 : Fin 3) (1 : Fin 3) (1 : ℤ), fun i j hij ↦ by
      rw [Matrix.single_apply]
      split_ifs with h
      · omega
      · rfl⟩
  let e12 : strictUpperTri3Int :=
    ⟨Matrix.single (1 : Fin 3) (2 : Fin 3) (1 : ℤ), fun i j hij ↦ by
      rw [Matrix.single_apply]
      split_ifs with h
      · omega
      · rfl⟩
  refine ⟨e01, e12, fun hmul ↦ ?_⟩
  have hentry : ((e01 * e12 : strictUpperTri3Int) : Matrix (Fin 3) (Fin 3) ℤ) 0 2 = 0 := by
    rw [hmul]
    rfl
  change (Matrix.single (0 : Fin 3) (1 : Fin 3) (1 : ℤ) *
    Matrix.single (1 : Fin 3) (2 : Fin 3) (1 : ℤ)) 0 2 = 0 at hentry
  simp [Matrix.mul_apply, Fin.sum_univ_three] at hentry

/-- Every triple product in `strictUpperTri3Int` vanishes, so
`sourceOfPrimeness strictUpperTri3Int = Set.univ`. -/
theorem sourceOfPrimeness_strictUpperTri3Int :
    sourceOfPrimeness strictUpperTri3Int = Set.univ := by
  ext z
  simp only [mem_sourceOfPrimeness_iff, Set.mem_univ, iff_true]
  intro x y
  apply Subtype.ext
  ext i j
  change ((x : Matrix (Fin 3) (Fin 3) ℤ) * (y : Matrix (Fin 3) (Fin 3) ℤ) *
    (z : Matrix (Fin 3) (Fin 3) ℤ)) i j = 0
  simp only [Matrix.mul_apply, Finset.sum_mul]
  apply Finset.sum_eq_zero
  intro l _
  apply Finset.sum_eq_zero
  intro k _
  by_cases h1 : k ≤ i
  · rw [x.2 i k h1, zero_mul, zero_mul]
  · by_cases h2 : l ≤ k
    · rw [y.2 k l h2, mul_zero, zero_mul]
    · by_cases h3 : j ≤ l
      · rw [z.2 l j h3, mul_zero]
      · omega

/-- In the non-commutative non-unital ring `ℤ × strictUpperTri3Int`,
`sourceOfPrimeness (ℤ × strictUpperTri3Int) = {0} ×ˢ Set.univ`. -/
theorem sourceOfPrimeness_prod_int_strictUpperTri3Int :
    sourceOfPrimeness (ℤ × strictUpperTri3Int) =
      ({0} : Set ℤ) ×ˢ (Set.univ : Set strictUpperTri3Int) := by
  rw [sourceOfPrimeness_prod_hetero, sourceOfPrimeness_eq_singleton_zero_of_ring,
    sourceOfPrimeness_strictUpperTri3Int]

private def strictUpperTri3IntE02 : strictUpperTri3Int :=
  ⟨Matrix.single (0 : Fin 3) (2 : Fin 3) (1 : ℤ), fun i j hij ↦ by
    rw [Matrix.single_apply]; split_ifs with h <;> [omega; rfl]⟩

private lemma strictUpperTri3IntE02_ne_zero : strictUpperTri3IntE02 ≠ 0 := by
  intro h0
  have h02 : (strictUpperTri3IntE02 : Matrix (Fin 3) (Fin 3) ℤ) 0 2 = 0 := by rw [h0]; rfl
  simp [strictUpperTri3IntE02] at h02

/-- Non-vacuity witness showing `{0}` is a proper subset of
`sourceOfPrimeness (ℤ × strictUpperTri3Int)`. -/
theorem singleton_zero_ssubset_sourceOfPrimeness_prod_int_strictUpperTri3Int :
    ({0} : Set (ℤ × strictUpperTri3Int)) ⊂ sourceOfPrimeness (ℤ × strictUpperTri3Int) := by
  rw [sourceOfPrimeness_prod_int_strictUpperTri3Int, Set.ssubset_iff_of_subset]
  · refine ⟨(0, strictUpperTri3IntE02), ⟨rfl, trivial⟩, fun hmem ↦ ?_⟩
    exact strictUpperTri3IntE02_ne_zero (Prod.mk.inj hmem).2
  · intro p hp
    obtain rfl := Set.mem_singleton_iff.mp hp
    exact ⟨rfl, trivial⟩

/-- Non-vacuity witness showing `sourceOfPrimeness (ℤ × strictUpperTri3Int)` is a proper subset
of `Set.univ`. -/
theorem sourceOfPrimeness_prod_int_strictUpperTri3Int_ssubset_univ :
    sourceOfPrimeness (ℤ × strictUpperTri3Int) ⊂ Set.univ := by
  rw [sourceOfPrimeness_prod_int_strictUpperTri3Int, Set.ssubset_univ_iff]
  intro huniv
  have hmem : ((1 : ℤ), (0 : strictUpperTri3Int)) ∈
      ({0} : Set ℤ) ×ˢ (Set.univ : Set strictUpperTri3Int) := by
    rw [huniv]
    trivial
  exact one_ne_zero (Set.mem_singleton_iff.mp hmem.1)

/-- Non-vacuity witness for Lemma 2.18(2) and Corollary 2.20(2)–(3): `ℤ × strictUpperTri3Int`
contains a nonzero element `a ∈ sourceOfPrimeness (ℤ × strictUpperTri3Int)` that is both a
two-sided zero-divisor and nilpotent. -/
theorem exists_nonzero_mem_sourceOfPrimeness_isZeroDivisor_and_isNilpotentElem :
    ∃ a : ℤ × strictUpperTri3Int,
      a ≠ 0 ∧ a ∈ sourceOfPrimeness (ℤ × strictUpperTri3Int) ∧
        IsZeroDivisor a ∧ IsNilpotentElem a := by
  have ha_mem : ((0 : ℤ), strictUpperTri3IntE02) ∈ sourceOfPrimeness (ℤ × strictUpperTri3Int) := by
    rw [sourceOfPrimeness_prod_int_strictUpperTri3Int]; exact ⟨rfl, trivial⟩
  have : Nontrivial (ℤ × strictUpperTri3Int) :=
    ⟨⟨(0, 0), (1, 0), fun h ↦ one_ne_zero (congrArg Prod.fst h).symm⟩⟩
  exact ⟨(0, strictUpperTri3IntE02), fun h ↦ strictUpperTri3IntE02_ne_zero (Prod.mk.inj h).2,
    ha_mem, isZeroDivisor_of_mem_sourceOfPrimeness ha_mem,
    isNilpotentElem_of_mem_sourceOfPrimeness ha_mem⟩

end Witnesses

end Papers.arxiv_2208_04722

end
