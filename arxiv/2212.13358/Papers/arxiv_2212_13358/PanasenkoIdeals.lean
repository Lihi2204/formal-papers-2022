module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. S. Panasenko, "On radicals of Novikov
   algebras", arXiv:2212.13358 (v1), https://arxiv.org/abs/2212.13358, DOI:
   https://doi.org/10.1080/00927872.2023.2235420. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_13358.Defs
import Mathlib.Order.Zorn

/-!
# Associator, Nucleus, Left Annihilator, and Hereditary Ideals in Novikov Algebras

This module formalizes the foundational structural results on associators, the nucleus, left
annihilators, and ideal hereditariness of primeness and semiprimeness in left Novikov algebras:

1. **Associator, nucleus, and left annihilators**: right-multiplication commutativity identities for
   the associator (`associator_mul_left_eq_mul_right`, `associator_mul_mid_eq_mul_right`),
   annihilation of associators by nuclear elements (`nucleus_mul_associator_eq_zero`,
   `subalgebra_nucleus_mul_associator_eq_zero`), the nucleus as a two-sided ideal
   (`nucleusAlgIdeal`), the associator ideal (`associatorAlgIdeal`), triviality of the nucleus in
   prime non-associative Novikov algebras (`nucleusAlgIdeal_eq_bot_of_isPrime_not_isAssociative`),
   and the two-sided ideal property of left annihilators of left ideals (`leftAnnihilatorIdeal`)
   with its consequences in semiprime and prime Novikov algebras.
2. **Ideal extensions and semiprime/prime hereditariness**: the ideals `M + M * a`, `M + a * M`,
   `M + (M * a)²`, and `M + (a * M)²` inside an ideal `↥I` (`supMulRightIdeal`, `supMulLeftIdeal`,
   `supSqMulRightIdeal`, `supSqMulLeftIdeal`), membership of `(a * m₁) * (a * m₂)` and (in
   characteristic not `2`) `(m₁ * a) * (m₂ * a)` in `M`, zero-square quotient results, lifting
   ideals with semiprime quotient (`isTwoSidedIdeal_of_semiprime_quotient`,
   `liftIdealOfSemiprimeQuotient`), and hereditariness of semiprimeness and primeness to arbitrary
   ideals (`isSemiprimeAlgebra_ideal`, `isPrimeAlgebra_ideal`).

## Main declarations

- `associator_mul_left_eq_mul_right`, `associator_mul_mid_eq_mul_right`,
  `nucleus_mul_associator_eq_zero`, `subalgebra_nucleus_mul_associator_eq_zero`,
  `nucleusAlgIdeal`, `associatorAlgIdeal`, `nucleus_eq_bot_of_isPrime_not_isAssociative`,
  `leftAnnihilatorIdeal`, `leftAnnihilator_eq_bot_of_isPrime`.
- `supMulRightIdeal`, `supMulLeftIdeal`, `supSqMulRightIdeal`, `supSqMulLeftIdeal`,
  `mul_left_mul_mul_left_mem`, `mul_right_mul_mul_right_mem`, `liftIdealOfSemiprimeQuotient`,
  `isSemiprimeAlgebra_ideal`, `isPrimeAlgebra_ideal`.

## Source correspondence

- `main.tex` (`arXiv:2212.13358v1`): lines 93–110 and 127 (associator
  identities, nucleus ideal and triviality in prime non-associative algebras, left annihilator
  ideal, and hereditariness of primeness); lines 159, 167, 175–186, 188, 196–206, 224 (ideal
  extensions `M + Ma`, `M + aM`, `M + (Ma)²`, `M + (aM)²`, quotient triviality, and lifting
  semiprime-quotient ideals), reproducing the cited results of Tulenbaev–Umirbaev–Zhelyabin
  (2022) and Panasenko (2022, Int. J. Algebra Comput. 32:7, 1369–1378).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_13358

open NonAssocAlgebra NonAssocRing

private theorem mul_mul_eq_sub_add {B : Type*} [LeftPreLieRing B] (x y z : B) :
    x * (y * z) = (x * y) * z - (y * x) * z + y * (x * z) := by
  have h := LeftPreLieRing.assoc_symm x y z
  rw [associator_apply, associator_apply] at h
  rw [← sub_eq_zero]
  calc x * (y * z) - ((x * y) * z - (y * x) * z + y * (x * z))
      = -((x * y * z - x * (y * z)) - (y * x * z - y * (x * z))) := by abel
    _ = 0 := by rw [sub_eq_zero.mpr h, neg_zero]

private theorem mul_mul_eq_add_sub {B : Type*} [LeftPreLieRing B] (x y z : B) :
    (x * y) * z = x * (y * z) + (y * x) * z - y * (x * z) := by
  have h := LeftPreLieRing.assoc_symm x y z
  rw [associator_apply, associator_apply] at h
  rw [← sub_eq_zero]
  calc (x * y) * z - (x * (y * z) + (y * x) * z - y * (x * z))
      = (x * y * z - x * (y * z)) - (y * x * z - y * (x * z)) := by abel
    _ = 0 := sub_eq_zero.mpr h

/-! ### 1. Associator identities, nucleus ideal, and left annihilators -/

section AssociatorAndNucleus
variable {A : Type*} [LeftNovikovRing A]

/-- In a left Novikov ring, right multiplication in the first slot commutes out of the associator:
`associator (a * d) b c = associator a b c * d`. -/
theorem associator_mul_left_eq_mul_right (a b c d : A) :
    associator (a * d) b c = associator a b c * d := by
  simp only [associator_apply, sub_mul]
  rw [LeftNovikovRing.mul_right_comm a d b, LeftNovikovRing.mul_right_comm (a * b) d c,
    LeftNovikovRing.mul_right_comm a d (b * c)]

/-- In a left Novikov ring, right multiplication in the middle slot commutes out of the associator:
`associator a (b * d) c = associator a b c * d`. -/
theorem associator_mul_mid_eq_mul_right (a b c d : A) :
    associator a (b * d) c = associator a b c * d := by
  rw [LeftPreLieRing.assoc_symm a (b * d) c, associator_mul_left_eq_mul_right,
    LeftPreLieRing.assoc_symm b a c]

/-- Every element of the nucleus of a left Novikov ring annihilates every associator on the left. -/
theorem nucleus_mul_associator_eq_zero {n : A} (hn : n ∈ nucleus A) (x y z : A) :
    n * associator x y z = 0 := by
  have hnL := (mem_leftNucleus_iff_mul_assoc).mp ((mem_nucleus_iff.mp hn).1)
  have hn0 : associator n y z = 0 := (mem_leftNucleus_iff.mp (mem_nucleus_iff.mp hn).1) y z
  rw [associator_apply, mul_sub, ← hnL (x * y) z, ← hnL x y, ← hnL x (y * z), ← associator_apply,
    associator_mul_left_eq_mul_right, hn0, zero_mul]

end AssociatorAndNucleus

section SubalgebraNucleus
variable {F A : Type*} [CommRing F] [LeftNovikovRing A] [Module F A]

/-- Every element in the nucleus of an ideal `↥I` left-annihilates associators of elements of `I`
inside the ambient left Novikov algebra `A`. -/
theorem subalgebra_nucleus_mul_associator_eq_zero (I : AlgIdeal F A) {n : ↥I}
    (hn : n ∈ nucleus ↥I) {x y z : A} (hx : x ∈ I) (hy : y ∈ I) (hz : z ∈ I) :
    (n : A) * associator x y z = 0 := by
  have h := congrArg Subtype.val (nucleus_mul_associator_eq_zero hn ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩)
  simpa only [AlgIdeal.coe_mul, AlgIdeal.coe_associator, ZeroMemClass.coe_zero] using h

end SubalgebraNucleus

section NucleusAndAssociatorIdeals
variable {F A : Type*} [CommRing F] [LeftNovikovRing A] [LeftNovikovAlgebra F A]

private theorem nucleus_mul_comm_ann {n : A} (hn : n ∈ nucleus A) (z w : A) :
    z * (n * w - w * n) = 0 := by
  have hnR : associator z w n = 0 := (mem_rightNucleus_iff.mp (mem_nucleus_iff.mp hn).2.2) z w
  have hnM : associator z n w = 0 := (mem_middleNucleus_iff.mp (mem_nucleus_iff.mp hn).2.1) z w
  calc z * (n * w - w * n) = z * (n * w) - z * (w * n) := mul_sub _ _ _
    _ = -(associator z n w - associator z w n) := by
          simp only [associator_apply]; rw [LeftNovikovRing.mul_right_comm z n w]; abel
    _ = 0 := by rw [hnM, hnR, sub_self, neg_zero]

private theorem nucleus_mul_left_assoc_left {n : A} (hn : n ∈ nucleus A) (a x y : A) :
    associator (a * n) x y = 0 := by
  have hnL := mem_leftNucleus_iff.mp (mem_nucleus_iff.mp hn).1
  have hnM := mem_middleNucleus_iff.mp (mem_nucleus_iff.mp hn).2.1
  have h0 : x * (n * a - a * n) = 0 := nucleus_mul_comm_ann hn x a
  have h1 : x * ((n * a - a * n) * y) = 0 := by
    rw [sub_mul, sub_eq_zero.mp (hnL a y), LeftNovikovRing.mul_right_comm a n y]
    exact nucleus_mul_comm_ann hn x (a * y)
  have hassoc : associator x (n * a - a * n) y = 0 := by
    rw [associator_apply, h0, zero_mul, h1, sub_zero]
  have hdiff : associator x (n * a) y - associator x (a * n) y = 0 := by
    rw [← hassoc]; simp only [associator_apply, mul_sub, sub_mul]; abel
  have hna_mid : associator x (n * a) y = 0 := by
    rw [associator_mul_mid_eq_mul_right, hnM x y, zero_mul]
  rw [LeftPreLieRing.assoc_symm]
  rwa [hna_mid, zero_sub, neg_eq_zero] at hdiff

private theorem nucleus_mul_right_mem {n : A} (hn : n ∈ nucleus A) (a : A) :
    n * a ∈ nucleus A := by
  have hnL := mem_leftNucleus_iff.mp (mem_nucleus_iff.mp hn).1
  have hnM := mem_middleNucleus_iff.mp (mem_nucleus_iff.mp hn).2.1
  have hnR := mem_rightNucleus_iff.mp (mem_nucleus_iff.mp hn).2.2
  rw [mem_nucleus_iff, mem_leftNucleus_iff, mem_middleNucleus_iff, mem_rightNucleus_iff]
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · rw [associator_mul_left_eq_mul_right, hnL x y, zero_mul]
  · rw [associator_mul_mid_eq_mul_right, hnM x y, zero_mul]
  · have hxn : associator x y a * n = 0 := by
      rw [← associator_mul_left_eq_mul_right]; exact nucleus_mul_left_assoc_left hn x y a
    have hyn : associator x (y * n) a = 0 := by rw [associator_mul_mid_eq_mul_right, hxn]
    have hcoc := associator_cocycle x y n a
    rw [hnM y a, hnM (x * y) a, hyn, hnR x y] at hcoc
    simpa only [mul_zero, zero_mul, sub_zero, zero_sub, add_zero, neg_eq_zero] using hcoc

private theorem nucleus_mul_left_mem {n : A} (hn : n ∈ nucleus A) (a : A) :
    a * n ∈ nucleus A := by
  have hrR := mem_rightNucleus_iff.mp (mem_nucleus_iff.mp (nucleus_mul_right_mem hn a)).2.2
  rw [mem_nucleus_iff, mem_leftNucleus_iff, mem_middleNucleus_iff, mem_rightNucleus_iff]
  refine ⟨fun x y ↦ nucleus_mul_left_assoc_left hn a x y,
    fun x y ↦ by rw [LeftPreLieRing.assoc_symm]; exact nucleus_mul_left_assoc_left hn a x y,
    fun x y ↦ ?_⟩
  have h1 : (x * y) * (a * n) = (x * y) * (n * a) :=
    (sub_eq_zero.mp (by rw [← mul_sub]; exact nucleus_mul_comm_ann hn (x * y) a)).symm
  have h2 : y * (a * n) = y * (n * a) :=
    (sub_eq_zero.mp (by rw [← mul_sub]; exact nucleus_mul_comm_ann hn y a)).symm
  rw [associator_apply, h1, h2, ← associator_apply, hrR x y]

variable (F A) in
/-- The nucleus `NonAssocRing.nucleus A` of a left Novikov `F`-algebra `A` as a two-sided
algebra ideal. -/
def nucleusAlgIdeal : AlgIdeal F A where
  toSubmodule := (nucleusSubalgebra F A).toSubmodule
  mul_mem_left' a {_} hx :=
    mem_nucleusSubalgebra_iff.mpr (nucleus_mul_left_mem (mem_nucleusSubalgebra_iff.mp hx) a)
  mul_mem_right' {_} a hx :=
    mem_nucleusSubalgebra_iff.mpr (nucleus_mul_right_mem (mem_nucleusSubalgebra_iff.mp hx) a)

@[simp] theorem mem_nucleusAlgIdeal {x : A} : x ∈ nucleusAlgIdeal F A ↔ x ∈ nucleus A :=
  mem_nucleusSubalgebra_iff

theorem coe_nucleusAlgIdeal : (nucleusAlgIdeal F A : Set A) = (nucleus A : Set A) :=
  Set.ext fun _ ↦ mem_nucleusAlgIdeal

variable (F A) in
/-- The two-sided ideal generated by all associators `associator x y z` in a left Novikov
`F`-algebra `A`. -/
def associatorAlgIdeal : AlgIdeal F A where
  toSubmodule := Submodule.span F {w : A | ∃ x y z : A, w = associator x y z}
  mul_mem_left' a {w} hw := by
    refine Submodule.span_induction (p := fun u _ ↦ a * u ∈ Submodule.span F
      {w : A | ∃ x y z : A, w = associator x y z}) (fun _ hu ↦ ?_)
      (by rw [mul_zero]; exact Submodule.zero_mem _)
      (fun _ _ _ _ hu hv ↦ by rw [mul_add]; exact Submodule.add_mem _ hu hv)
      (fun r _ _ hu ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ r hu) hw
    rcases hu with ⟨x, y, z, rfl⟩
    have hcoc := associator_cocycle a x y z
    rw [← associator_mul_left_eq_mul_right a x y z] at hcoc
    have hrew : a * associator x y z = associator (a * x) y z - associator a (x * y) z +
        associator a x (y * z) - associator (a * z) x y := by
      rw [← sub_eq_zero, ← hcoc]; abel
    rw [hrew]
    refine Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.sub_mem _ ?_ ?_) ?_) ?_ <;>
      exact Submodule.subset_span ⟨_, _, _, rfl⟩
  mul_mem_right' {w} a hw := by
    refine Submodule.span_induction (p := fun u _ ↦ u * a ∈ Submodule.span F
      {w : A | ∃ x y z : A, w = associator x y z}) (fun _ hu ↦ ?_)
      (by rw [zero_mul]; exact Submodule.zero_mem _)
      (fun _ _ _ _ hu hv ↦ by rw [add_mul]; exact Submodule.add_mem _ hu hv)
      (fun r _ _ hu ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hu) hw
    rcases hu with ⟨x, y, z, rfl⟩
    rw [← associator_mul_left_eq_mul_right]
    exact Submodule.subset_span ⟨x * a, y, z, rfl⟩

theorem toSubmodule_associatorAlgIdeal :
    (associatorAlgIdeal F A).toSubmodule =
      Submodule.span F {w : A | ∃ x y z : A, w = associator x y z} := by rfl

theorem associator_mem_associatorAlgIdeal (x y z : A) :
    associator x y z ∈ associatorAlgIdeal F A :=
  Submodule.subset_span ⟨x, y, z, rfl⟩

/-- The associator ideal vanishes if and only if `A` is associative. -/
theorem associatorAlgIdeal_eq_bot_iff :
    associatorAlgIdeal F A = ⊥ ↔ IsAssociativeAlgebra A := by
  rw [isAssociativeAlgebra_iff_associator_eq_zero, AlgIdeal.eq_bot_iff]
  refine ⟨fun h x y z ↦ h _ (associator_mem_associatorAlgIdeal x y z), fun h w hw ↦ ?_⟩
  change w ∈ Submodule.span F {w : A | ∃ x y z : A, w = associator x y z} at hw
  refine Submodule.span_induction (p := fun u _ ↦ u = 0)
    (fun _ hw' ↦ by rcases hw' with ⟨x, y, z, rfl⟩; exact h x y z) rfl
    (fun _ _ _ _ hu hv ↦ by rw [hu, hv, add_zero])
    (fun r _ _ hu ↦ by rw [hu, smul_zero]) hw

/-- The product of the nucleus ideal and the associator ideal in a left Novikov algebra is zero. -/
theorem nucleusAlgIdeal_mul_associatorAlgIdeal_eq_bot :
    nucleusAlgIdeal F A * associatorAlgIdeal F A = ⊥ := by
  rw [AlgIdeal.mul_eq_bot_iff]
  intro n hn w hw
  rw [mem_nucleusAlgIdeal] at hn
  change w ∈ Submodule.span F {w : A | ∃ x y z : A, w = associator x y z} at hw
  refine Submodule.span_induction (p := fun u _ ↦ n * u = 0)
    (fun _ hw' ↦ by rcases hw' with ⟨x, y, z, rfl⟩; exact nucleus_mul_associator_eq_zero hn x y z)
    (mul_zero n) (fun _ _ _ _ hu hv ↦ by rw [mul_add, hu, hv, add_zero])
    (fun r _ _ hu ↦ by rw [mul_smul_comm, hu, smul_zero]) hw

/-- In a prime non-associative left Novikov algebra, the nucleus ideal is zero. -/
theorem nucleusAlgIdeal_eq_bot_of_isPrime_not_isAssociative
    (hP : IsPrimeAlgebra F A) (hNA : ¬ IsAssociativeAlgebra A) :
    nucleusAlgIdeal F A = ⊥ := by
  have hassoc : associatorAlgIdeal F A ≠ ⊥ := by rwa [ne_eq, associatorAlgIdeal_eq_bot_iff]
  by_contra hN
  exact (isPrimeAlgebra_iff.mp hP).2 _ _ hN hassoc nucleusAlgIdeal_mul_associatorAlgIdeal_eq_bot

/-- In a prime non-associative left Novikov algebra, the nucleus is zero. -/
theorem nucleus_eq_bot_of_isPrime_not_isAssociative
    (hP : IsPrimeAlgebra F A) (hNA : ¬ IsAssociativeAlgebra A) :
    nucleus A = ⊥ := by
  have hbot := nucleusAlgIdeal_eq_bot_of_isPrime_not_isAssociative (F := F) hP hNA
  ext x; rw [← mem_nucleusAlgIdeal (F := F), hbot, AlgIdeal.mem_bot, NonUnitalSubring.mem_bot]

end NucleusAndAssociatorIdeals

section IdealSubmoduleBridge
variable {F A : Type*} [Semiring F] [NonUnitalNonAssocSemiring A] [Module F A]

/-- View the underlying submodule of an `AlgIdeal` as a left-ideal submodule. -/
theorem AlgIdeal.isLeftIdealSubmodule_toSubmodule (I : AlgIdeal F A) :
    IsLeftIdealSubmodule F I.toSubmodule :=
  ((isTwoSidedIdealSubmodule_iff F I.toSubmodule).mp I.isTwoSidedIdealSubmodule_toSubmodule).1

end IdealSubmoduleBridge

section LeftAnnihilator
variable {F A : Type*} [CommRing F] [LeftNovikovRing A] [LeftNovikovAlgebra F A]

variable (F) in
/-- In a left Novikov `F`-algebra `A`, the left annihilator `leftAnnihilator F (L : Set A)` of any
left-ideal submodule `L` is a two-sided algebra ideal. -/
def leftAnnihilatorIdeal (L : Submodule F A) (hL : IsLeftIdealSubmodule F L) : AlgIdeal F A where
  toSubmodule := leftAnnihilator F (L : Set A)
  mul_mem_left' a {x} hx := by
    have hx' : ∀ m ∈ (L : Set A), x * m = 0 := mem_leftAnnihilator_iff.mp hx
    refine mem_leftAnnihilator_iff.mpr fun l hl ↦ ?_
    have hassoc := LeftPreLieRing.assoc_symm a x l
    rw [associator_apply, associator_apply, hx' l hl, mul_zero, sub_zero,
      LeftNovikovRing.mul_right_comm x a l, hx' l hl, zero_mul,
      hx' (a * l) ((isLeftIdealSubmodule_iff F L).mp hL a l hl), sub_zero] at hassoc
    exact hassoc
  mul_mem_right' {x} a hx := by
    have hx' : ∀ m ∈ (L : Set A), x * m = 0 := mem_leftAnnihilator_iff.mp hx
    refine mem_leftAnnihilator_iff.mpr fun l hl ↦ ?_
    rw [LeftNovikovRing.mul_right_comm, hx' l hl, zero_mul]

@[simp] theorem toSubmodule_leftAnnihilatorIdeal (L : Submodule F A)
    (hL : IsLeftIdealSubmodule F L) :
    (leftAnnihilatorIdeal F L hL).toSubmodule = leftAnnihilator F (L : Set A) := by rfl

@[simp] theorem mem_leftAnnihilatorIdeal {L : Submodule F A} (hL : IsLeftIdealSubmodule F L)
    {x : A} : x ∈ leftAnnihilatorIdeal F L hL ↔ ∀ l ∈ L, x * l = 0 :=
  mem_leftAnnihilator_iff

/-- In a semiprime left Novikov algebra, any ideal `J` intersects its left annihilator trivially. -/
theorem inf_leftAnnihilatorIdeal_eq_bot_of_isSemiprime
    (hsp : IsSemiprimeAlgebra F A) (J : AlgIdeal F A) :
    J ⊓ leftAnnihilatorIdeal F J.toSubmodule J.isLeftIdealSubmodule_toSubmodule = ⊥ := by
  refine (isSemiprimeAlgebra_iff.mp hsp) _ ?_
  rw [AlgIdeal.mul_eq_bot_iff]
  intro x hx y hy
  exact (mem_leftAnnihilatorIdeal _).mp (AlgIdeal.mem_inf.mp hx).2 y (AlgIdeal.mem_inf.mp hy).1

/-- In a semiprime left Novikov algebra, any element of `J` that left-annihilates `J` is zero. -/
theorem eq_zero_of_mem_of_mul_eq_zero_of_isSemiprime
    (hsp : IsSemiprimeAlgebra F A) {J : AlgIdeal F A} {x : A} (hxJ : x ∈ J)
    (hxAnn : ∀ y ∈ J, x * y = 0) : x = 0 := by
  have hinf := inf_leftAnnihilatorIdeal_eq_bot_of_isSemiprime hsp J
  have hx : x ∈ J ⊓ leftAnnihilatorIdeal F J.toSubmodule J.isLeftIdealSubmodule_toSubmodule :=
    AlgIdeal.mem_inf.mpr ⟨hxJ, (mem_leftAnnihilatorIdeal _).mpr hxAnn⟩
  rwa [hinf, AlgIdeal.mem_bot] at hx

/-- In a prime left Novikov algebra, the left annihilator ideal of any nonzero ideal `I` is zero. -/
theorem leftAnnihilatorIdeal_eq_bot_of_isPrime
    (hp : IsPrimeAlgebra F A) {I : AlgIdeal F A} (hI : I ≠ ⊥) :
    leftAnnihilatorIdeal F I.toSubmodule I.isLeftIdealSubmodule_toSubmodule = ⊥ := by
  by_contra hAnn
  refine (isPrimeAlgebra_iff.mp hp).2 _ _ hAnn hI ?_
  rw [AlgIdeal.mul_eq_bot_iff]
  exact fun x hx y hy ↦ (mem_leftAnnihilatorIdeal _).mp hx y hy

/-- In a prime left Novikov algebra, the left annihilator of any nonzero ideal `I` is `⊥`. -/
theorem leftAnnihilator_eq_bot_of_isPrime
    (hp : IsPrimeAlgebra F A) {I : AlgIdeal F A} (hI : I ≠ ⊥) :
    leftAnnihilator F (I : Set A) = ⊥ := by
  have hbot := leftAnnihilatorIdeal_eq_bot_of_isPrime hp hI
  rw [← AlgIdeal.coe_toSubmodule,
    ← toSubmodule_leftAnnihilatorIdeal I.toSubmodule I.isLeftIdealSubmodule_toSubmodule, hbot,
    AlgIdeal.toSubmodule_bot]

end LeftAnnihilator

/-! ### 2. Ideal extensions, quotient triviality, and semiprime/prime hereditariness -/

section IdealExtensions
variable {F A : Type*} [CommRing F] [LeftNovikovRing A] [LeftNovikovAlgebra F A]

private def mulRightInIdeal (I : AlgIdeal F A) (a : A) : ↥I →ₗ[F] ↥I where
  toFun m := ⟨(m : A) * a, I.mul_mem_right a m.2⟩
  map_add' m n := Subtype.ext <| add_mul (m : A) (n : A) a
  map_smul' r m := Subtype.ext <| smul_mul_assoc r (m : A) a

private def mulLeftInIdeal (I : AlgIdeal F A) (a : A) : ↥I →ₗ[F] ↥I where
  toFun m := ⟨a * (m : A), I.mul_mem_left a m.2⟩
  map_add' m n := Subtype.ext <| mul_add a (m : A) (n : A)
  map_smul' r m := Subtype.ext <| mul_smul_comm r a (m : A)

private theorem leftMul_mulRightInIdeal {I : AlgIdeal F A} (a : A) (x m : ↥I) :
    x * mulRightInIdeal I a m =
      mulRightInIdeal I a (x * m) - mulRightInIdeal I a (m * x) +
        m * ⟨(x : A) * a, I.mul_mem_right a x.2⟩ :=
  Subtype.ext <| mul_mul_eq_sub_add (x : A) (m : A) a

/-- Given an ideal `I` of `A`, an ideal `M` of `↥I`, and `a : A`, `supMulRightIdeal M a` is the
ideal `M + M * a` of `↥I`. -/
def supMulRightIdeal {I : AlgIdeal F A} (M : AlgIdeal F ↥I) (a : A) : AlgIdeal F ↥I where
  toSubmodule := M.toSubmodule ⊔ M.toSubmodule.map (mulRightInIdeal I a)
  mul_mem_left' x {z} hz := by
    rcases Submodule.mem_sup.mp hz with ⟨m₁, hm₁, y, hy, rfl⟩
    rcases Submodule.mem_map.mp hy with ⟨m₂, hm₂, rfl⟩
    rw [mul_add, leftMul_mulRightInIdeal]
    refine Submodule.add_mem _ (Submodule.mem_sup_left (M.mul_mem_left x hm₁))
      (Submodule.add_mem _ (Submodule.sub_mem _
        (Submodule.mem_sup_right (Submodule.mem_map.mpr ⟨_, M.mul_mem_left x hm₂, rfl⟩))
        (Submodule.mem_sup_right (Submodule.mem_map.mpr ⟨_, M.mul_mem_right x hm₂, rfl⟩)))
        (Submodule.mem_sup_left (M.mul_mem_right _ hm₂)))
  mul_mem_right' {z} x hz := by
    rcases Submodule.mem_sup.mp hz with ⟨m₁, hm₁, y, hy, rfl⟩
    rcases Submodule.mem_map.mp hy with ⟨m₂, hm₂, rfl⟩
    have hrew : mulRightInIdeal I a m₂ * x = mulRightInIdeal I a (m₂ * x) :=
      Subtype.ext <| LeftNovikovRing.mul_right_comm (m₂ : A) a (x : A)
    rw [add_mul, hrew]
    exact Submodule.add_mem_sup (M.mul_mem_right x hm₁)
      (Submodule.mem_map.mpr ⟨_, M.mul_mem_right x hm₂, rfl⟩)

theorem le_supMulRightIdeal {I : AlgIdeal F A} (M : AlgIdeal F ↥I) (a : A) :
    M ≤ supMulRightIdeal M a := fun _ hx ↦ Submodule.mem_sup_left hx

theorem mul_right_mem_supMulRightIdeal {I : AlgIdeal F A} (M : AlgIdeal F ↥I) (a : A)
    {m : ↥I} (hm : m ∈ M) : (⟨(m : A) * a, I.mul_mem_right a m.2⟩ : ↥I) ∈ supMulRightIdeal M a :=
  Submodule.mem_sup_right <| Submodule.mem_map.mpr ⟨m, hm, rfl⟩

theorem mem_supMulRightIdeal {I : AlgIdeal F A} {M : AlgIdeal F ↥I} {a : A} {x : ↥I} :
    x ∈ supMulRightIdeal M a ↔ ∃ m₁ ∈ M, ∃ m₂ ∈ M, (x : A) = (m₁ : A) + (m₂ : A) * a := by
  change x ∈ M.toSubmodule ⊔ M.toSubmodule.map (mulRightInIdeal I a) ↔ _
  rw [Submodule.mem_sup]
  refine ⟨fun ⟨m₁, hm₁, y, hy, hx⟩ ↦ ?_, fun ⟨m₁, hm₁, m₂, hm₂, hx⟩ ↦
    ⟨m₁, hm₁, mulRightInIdeal I a m₂, Submodule.mem_map.mpr ⟨m₂, hm₂, rfl⟩, Subtype.ext hx.symm⟩⟩
  rcases Submodule.mem_map.mp hy with ⟨m₂, hm₂, rfl⟩
  exact ⟨m₁, hm₁, m₂, hm₂, by rw [← hx]; rfl⟩

/-- Given an ideal `I` of `A`, an ideal `M` of `↥I`, and `a : A`, `supMulLeftIdeal M a` is the
ideal `M + a * M` of `↥I`. -/
def supMulLeftIdeal {I : AlgIdeal F A} (M : AlgIdeal F ↥I) (a : A) : AlgIdeal F ↥I where
  toSubmodule := M.toSubmodule ⊔ M.toSubmodule.map (mulLeftInIdeal I a)
  mul_mem_left' x {z} hz := by
    rcases Submodule.mem_sup.mp hz with ⟨m₁, hm₁, y, hy, rfl⟩
    rcases Submodule.mem_map.mp hy with ⟨m₂, hm₂, rfl⟩
    have hsplit : x * mulLeftInIdeal I a m₂ =
        ⟨(x : A) * a, I.mul_mem_right a x.2⟩ * m₂ - ⟨a * (x : A), I.mul_mem_left a x.2⟩ * m₂ +
          mulLeftInIdeal I a (x * m₂) := Subtype.ext <| mul_mul_eq_sub_add (x : A) a (m₂ : A)
    rw [mul_add, hsplit]
    refine Submodule.add_mem _ (Submodule.mem_sup_left (M.mul_mem_left x hm₁))
      (Submodule.add_mem _ (Submodule.sub_mem _
        (Submodule.mem_sup_left (M.mul_mem_left _ hm₂))
        (Submodule.mem_sup_left (M.mul_mem_left _ hm₂)))
        (Submodule.mem_sup_right (Submodule.mem_map.mpr ⟨_, M.mul_mem_left x hm₂, rfl⟩)))
  mul_mem_right' {z} x hz := by
    rcases Submodule.mem_sup.mp hz with ⟨m₁, hm₁, y, hy, rfl⟩
    rcases Submodule.mem_map.mp hy with ⟨m₂, hm₂, rfl⟩
    have hrew : mulLeftInIdeal I a m₂ * x = ⟨a * (x : A), I.mul_mem_left a x.2⟩ * m₂ :=
      Subtype.ext <| LeftNovikovRing.mul_right_comm a (m₂ : A) (x : A)
    rw [add_mul, hrew]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (M.mul_mem_right x hm₁))
      (Submodule.mem_sup_left (M.mul_mem_left _ hm₂))

theorem le_supMulLeftIdeal {I : AlgIdeal F A} (M : AlgIdeal F ↥I) (a : A) :
    M ≤ supMulLeftIdeal M a := fun _ hx ↦ Submodule.mem_sup_left hx

theorem mul_left_mem_supMulLeftIdeal {I : AlgIdeal F A} (M : AlgIdeal F ↥I) (a : A)
    {m : ↥I} (hm : m ∈ M) : (⟨a * (m : A), I.mul_mem_left a m.2⟩ : ↥I) ∈ supMulLeftIdeal M a :=
  Submodule.mem_sup_right <| Submodule.mem_map.mpr ⟨m, hm, rfl⟩

theorem mem_supMulLeftIdeal {I : AlgIdeal F A} {M : AlgIdeal F ↥I} {a : A} {x : ↥I} :
    x ∈ supMulLeftIdeal M a ↔ ∃ m₁ ∈ M, ∃ m₂ ∈ M, (x : A) = (m₁ : A) + a * (m₂ : A) := by
  change x ∈ M.toSubmodule ⊔ M.toSubmodule.map (mulLeftInIdeal I a) ↔ _
  rw [Submodule.mem_sup]
  refine ⟨fun ⟨m₁, hm₁, y, hy, hx⟩ ↦ ?_, fun ⟨m₁, hm₁, m₂, hm₂, hx⟩ ↦
    ⟨m₁, hm₁, mulLeftInIdeal I a m₂, Submodule.mem_map.mpr ⟨m₂, hm₂, rfl⟩, Subtype.ext hx.symm⟩⟩
  rcases Submodule.mem_map.mp hy with ⟨m₂, hm₂, rfl⟩
  exact ⟨m₁, hm₁, m₂, hm₂, by rw [← hx]; rfl⟩

/-- Unconditionally over any commutative ring `F`, `(a * m₁) * (a * i) ∈ M` for any ideal
`M` of an ideal `↥I`, any `a : A`, and any `i : ↥I`. -/
theorem mul_left_mul_mul_left_mem {I : AlgIdeal F A} (M : AlgIdeal F ↥I) (a : A)
    {m₁ : ↥I} (hm₁ : m₁ ∈ M) (i : ↥I) :
    (⟨(a * (m₁ : A)) * (a * (i : A)),
      I.mul_mem_right (a * (i : A)) (I.mul_mem_left a m₁.2)⟩ : ↥I) ∈ M := by
  have hrew : (⟨(a * (m₁ : A)) * (a * (i : A)),
      I.mul_mem_right (a * (i : A)) (I.mul_mem_left a m₁.2)⟩ : ↥I) =
      ⟨a * (a * (i : A)), I.mul_mem_left a (I.mul_mem_left a i.2)⟩ * m₁ :=
    Subtype.ext <| LeftNovikovRing.mul_right_comm a (m₁ : A) (a * (i : A))
  rw [hrew]; exact M.mul_mem_left _ hm₁

/-- Given an ideal `I` of `A`, an ideal `M` of `↥I`, and `a : A`, `supSqMulRightIdeal M a` is
the ideal `M + (M * a)²` of `↥I`. -/
def supSqMulRightIdeal {I : AlgIdeal F A} (M : AlgIdeal F ↥I) (a : A) : AlgIdeal F ↥I where
  toSubmodule := M.toSubmodule ⊔ mulSubmodule F
    (M.toSubmodule.map (mulRightInIdeal I a)) (M.toSubmodule.map (mulRightInIdeal I a))
  mul_mem_left' x {z} hz := by
    let R := M.toSubmodule.map (mulRightInIdeal I a)
    let U := M.toSubmodule ⊔ mulSubmodule F R R
    rcases Submodule.mem_sup.mp hz with ⟨m, hm, w, hw, rfl⟩
    rw [mul_add]
    refine Submodule.add_mem _ (Submodule.mem_sup_left (M.mul_mem_left x hm)) ?_
    have hw' : w ∈ Submodule.span F {z : ↥I | ∃ u ∈ R, ∃ v ∈ R, z = u * v} := by
      rwa [← mulSubmodule_def]
    refine Submodule.span_induction (p := fun s _ ↦ x * s ∈ U) (fun _ hs ↦ ?_)
      (by rw [mul_zero]; exact U.zero_mem)
      (fun _ _ _ _ hs ht ↦ by rw [mul_add]; exact U.add_mem hs ht)
      (fun r _ _ hs ↦ by rw [mul_smul_comm]; exact U.smul_mem r hs) hw'
    rcases hs with ⟨u, hu, v, hv, rfl⟩
    rcases Submodule.mem_map.mp hu with ⟨m₁, hm₁, rfl⟩
    rcases Submodule.mem_map.mp hv with ⟨m₂, hm₂, rfl⟩
    let xa : ↥I := ⟨(x : A) * a, I.mul_mem_right a x.2⟩
    have hx1 := leftMul_mulRightInIdeal a x m₁
    have hx2 := leftMul_mulRightInIdeal a x m₂
    have hmid : mulRightInIdeal I a m₁ * x = mulRightInIdeal I a (m₁ * x) :=
      Subtype.ext <| LeftNovikovRing.mul_right_comm (m₁ : A) a (x : A)
    have hRR : ∀ {p q : ↥I}, p ∈ M → q ∈ M →
        mulRightInIdeal I a p * mulRightInIdeal I a q ∈ U := fun hp hq ↦
      Submodule.mem_sup_right <|
        mul_mem_mulSubmodule (Submodule.mem_map.mpr ⟨_, hp, rfl⟩)
          (Submodule.mem_map.mpr ⟨_, hq, rfl⟩)
    rw [mul_mul_eq_sub_add, hx1, hx2, hmid]
    simp only [add_mul, sub_mul, mul_add, mul_sub]
    refine U.add_mem
      (U.sub_mem (U.add_mem (U.sub_mem ?_ ?_) ?_) ?_) (U.add_mem (U.sub_mem ?_ ?_) ?_)
    · exact hRR (M.mul_mem_left x hm₁) hm₂
    · exact hRR (M.mul_mem_right x hm₁) hm₂
    · exact Submodule.mem_sup_left (M.mul_mem_right _ (M.mul_mem_right xa hm₁))
    · exact hRR (M.mul_mem_right x hm₁) hm₂
    · exact hRR hm₁ (M.mul_mem_left x hm₂)
    · exact hRR hm₁ (M.mul_mem_right x hm₂)
    · exact Submodule.mem_sup_left (M.mul_mem_left _ (M.mul_mem_right xa hm₂))
  mul_mem_right' {z} x hz := by
    let R := M.toSubmodule.map (mulRightInIdeal I a)
    let U := M.toSubmodule ⊔ mulSubmodule F R R
    rcases Submodule.mem_sup.mp hz with ⟨m, hm, w, hw, rfl⟩
    rw [add_mul]
    refine Submodule.add_mem _ (Submodule.mem_sup_left (M.mul_mem_right x hm)) ?_
    have hw' : w ∈ Submodule.span F {z : ↥I | ∃ u ∈ R, ∃ v ∈ R, z = u * v} := by
      rwa [← mulSubmodule_def]
    refine Submodule.span_induction (p := fun s _ ↦ s * x ∈ U) (fun _ hs ↦ ?_)
      (by rw [zero_mul]; exact U.zero_mem)
      (fun _ _ _ _ hs ht ↦ by rw [add_mul]; exact U.add_mem hs ht)
      (fun r _ _ hs ↦ by rw [smul_mul_assoc]; exact U.smul_mem r hs) hw'
    rcases hs with ⟨u, hu, v, hv, rfl⟩
    rcases Submodule.mem_map.mp hu with ⟨m₁, hm₁, rfl⟩
    rcases Submodule.mem_map.mp hv with ⟨m₂, hm₂, rfl⟩
    have hrew : (mulRightInIdeal I a m₁ * mulRightInIdeal I a m₂) * x =
        mulRightInIdeal I a (m₁ * x) * mulRightInIdeal I a m₂ := by
      apply Subtype.ext
      change (((m₁ : A) * a) * ((m₂ : A) * a)) * (x : A) =
        (((m₁ : A) * (x : A)) * a) * ((m₂ : A) * a)
      rw [LeftNovikovRing.mul_right_comm ((m₁ : A) * a) ((m₂ : A) * a) (x : A),
        LeftNovikovRing.mul_right_comm (m₁ : A) a (x : A)]
    rw [hrew]
    exact Submodule.mem_sup_right <| mul_mem_mulSubmodule
      (Submodule.mem_map.mpr ⟨_, M.mul_mem_right x hm₁, rfl⟩)
      (Submodule.mem_map.mpr ⟨_, hm₂, rfl⟩)

theorem le_supSqMulRightIdeal {I : AlgIdeal F A} (M : AlgIdeal F ↥I) (a : A) :
    M ≤ supSqMulRightIdeal M a := fun _ hx ↦ Submodule.mem_sup_left hx

theorem supSqMulRightIdeal_le_supMulRightIdeal {I : AlgIdeal F A} (M : AlgIdeal F ↥I) (a : A) :
    supSqMulRightIdeal M a ≤ supMulRightIdeal M a := by
  change M.toSubmodule ⊔ mulSubmodule F _ _ ≤ (supMulRightIdeal M a).toSubmodule
  refine sup_le (le_supMulRightIdeal M a) ?_
  rw [mulSubmodule_le_iff]
  rintro u hu v _
  rcases Submodule.mem_map.mp hu with ⟨m₁, hm₁, rfl⟩
  exact (supMulRightIdeal M a).mul_mem_right v (mul_right_mem_supMulRightIdeal M a hm₁)

private theorem mulSubmodule_mulLeft_le {I : AlgIdeal F A} (M : AlgIdeal F ↥I) (a : A) :
    mulSubmodule F (M.toSubmodule.map (mulLeftInIdeal I a))
      (M.toSubmodule.map (mulLeftInIdeal I a)) ≤ M.toSubmodule := by
  rw [mulSubmodule_le_iff]
  intro u hu v hv
  rcases Submodule.mem_map.mp hu with ⟨m₁, hm₁, rfl⟩
  rcases Submodule.mem_map.mp hv with ⟨m₂, hm₂, rfl⟩
  exact mul_left_mul_mul_left_mem M a hm₁ m₂

/-- Given an ideal `I` of `A`, an ideal `M` of `↥I`, and `a : A`, `supSqMulLeftIdeal M a` is
the ideal `M + (a * M)²` of `↥I`. -/
def supSqMulLeftIdeal {I : AlgIdeal F A} (M : AlgIdeal F ↥I) (a : A) : AlgIdeal F ↥I where
  toSubmodule := M.toSubmodule ⊔ mulSubmodule F
    (M.toSubmodule.map (mulLeftInIdeal I a)) (M.toSubmodule.map (mulLeftInIdeal I a))
  mul_mem_left' x {z} hz := by
    change x * z ∈ M.toSubmodule ⊔ _
    rw [sup_eq_left.mpr (mulSubmodule_mulLeft_le M a)] at hz ⊢
    exact M.mul_mem_left x hz
  mul_mem_right' {z} x hz := by
    change z * x ∈ M.toSubmodule ⊔ _
    rw [sup_eq_left.mpr (mulSubmodule_mulLeft_le M a)] at hz ⊢
    exact M.mul_mem_right x hz

theorem le_supSqMulLeftIdeal {I : AlgIdeal F A} (M : AlgIdeal F ↥I) (a : A) :
    M ≤ supSqMulLeftIdeal M a := fun _ hx ↦ Submodule.mem_sup_left hx

theorem supSqMulLeftIdeal_le_supMulLeftIdeal {I : AlgIdeal F A} (M : AlgIdeal F ↥I) (a : A) :
    supSqMulLeftIdeal M a ≤ supMulLeftIdeal M a := by
  change M.toSubmodule ⊔ mulSubmodule F _ _ ≤ (supMulLeftIdeal M a).toSubmodule
  refine sup_le (le_supMulLeftIdeal M a) ?_
  rw [mulSubmodule_le_iff]
  rintro u hu v _
  rcases Submodule.mem_map.mp hu with ⟨m₁, hm₁, rfl⟩
  exact (supMulLeftIdeal M a).mul_mem_right v (mul_left_mem_supMulLeftIdeal M a hm₁)

/-- Unconditionally over any commutative ring `F`, `(M + (a * M)²) / M` has zero square in
`↥I ⧸ M`. -/
theorem supSqMulLeftIdeal_quotient_sq_eq_bot {I : AlgIdeal F A} (M : AlgIdeal F ↥I) (a : A) :
    AlgIdeal.map (AlgIdeal.Quotient.mk M) (AlgIdeal.Quotient.mk_surjective M)
      (supSqMulLeftIdeal M a) *
    AlgIdeal.map (AlgIdeal.Quotient.mk M) (AlgIdeal.Quotient.mk_surjective M)
      (supSqMulLeftIdeal M a) = ⊥ := by
  rw [AlgIdeal.mul_eq_bot_in_quotient_iff,
    AlgIdeal.comap_map_mk_of_le (le_supSqMulLeftIdeal M a)]
  have hle : supSqMulLeftIdeal M a ≤ M := by
    change M.toSubmodule ⊔ mulSubmodule F (M.toSubmodule.map (mulLeftInIdeal I a))
      (M.toSubmodule.map (mulLeftInIdeal I a)) ≤ M.toSubmodule
    exact sup_le le_rfl (mulSubmodule_mulLeft_le M a)
  exact (AlgIdeal.mul_mono hle hle).trans AlgIdeal.mul_le_left

end IdealExtensions

section CharacteristicNotTwo
variable {F A : Type*} [Field F] [LeftNovikovRing A] [LeftNovikovAlgebra F A]

/-- Over a field `F` of characteristic not `2`, `(m₁ * a) * (m₂ * a) ∈ M` for any ideal `M` of
an ideal `↥I` and any `a : A`. -/
theorem mul_right_mul_mul_right_mem (hchar : (2 : F) ≠ 0) {I : AlgIdeal F A}
    (M : AlgIdeal F ↥I) (a : A) {m₁ m₂ : ↥I} (hm₁ : m₁ ∈ M) (hm₂ : m₂ ∈ M) :
    (⟨((m₁ : A) * a) * ((m₂ : A) * a),
      I.mul_mem_right ((m₂ : A) * a) (I.mul_mem_right a m₁.2)⟩ : ↥I) ∈ M := by
  let ma₁ : ↥I := ⟨(m₁ : A) * a, I.mul_mem_right a m₁.2⟩
  let ma₂ : ↥I := ⟨(m₂ : A) * a, I.mul_mem_right a m₂.2⟩
  let maa₁ : ↥I := ⟨((m₁ : A) * a) * a, I.mul_mem_right a ma₁.2⟩
  let maa₂ : ↥I := ⟨((m₂ : A) * a) * a, I.mul_mem_right a ma₂.2⟩
  have hmem : m₁ * maa₂ + maa₁ * m₂ ∈ M :=
    M.add_mem (M.mul_mem_right maa₂ hm₁) (M.mul_mem_left maa₁ hm₂)
  have hsum : (2 : F) • (ma₁ * ma₂) = m₁ * maa₂ + maa₁ * m₂ := by
    rw [two_smul]; apply Subtype.ext
    change ((m₁ : A) * a) * ((m₂ : A) * a) + ((m₁ : A) * a) * ((m₂ : A) * a) =
      (m₁ : A) * (((m₂ : A) * a) * a) + (((m₁ : A) * a) * a) * (m₂ : A)
    have hs1 := LeftPreLieRing.assoc_symm (m₁ : A) ((m₂ : A) * a) a
    rw [associator_apply, associator_apply,
      LeftNovikovRing.mul_right_comm (m₁ : A) ((m₂ : A) * a) a,
      LeftNovikovRing.mul_right_comm ((m₂ : A) * a) (m₁ : A) a] at hs1
    have hs2 := congrArg (· * a) (LeftPreLieRing.assoc_symm (m₁ : A) (m₂ : A) a)
    simp only [associator_apply, sub_mul] at hs2
    rw [LeftNovikovRing.mul_right_comm (m₁ : A) (m₂ : A) a,
      LeftNovikovRing.mul_right_comm ((m₁ : A) * a) (m₂ : A) a,
      LeftNovikovRing.mul_right_comm (m₁ : A) ((m₂ : A) * a) a,
      LeftNovikovRing.mul_right_comm (m₂ : A) (m₁ : A) a,
      LeftNovikovRing.mul_right_comm ((m₂ : A) * a) (m₁ : A) a,
      LeftNovikovRing.mul_right_comm (m₂ : A) ((m₁ : A) * a) a] at hs2
    rw [← sub_eq_zero, ← sub_eq_zero.mpr (hs1.trans hs2.symm)]; abel
  have hdiv : (2 : F)⁻¹ • ((2 : F) • (ma₁ * ma₂)) = ma₁ * ma₂ := by
    rw [← mul_smul, inv_mul_cancel₀ hchar, one_smul]
  change ma₁ * ma₂ ∈ M; rw [← hdiv, hsum]; exact M.smul_mem (2 : F)⁻¹ hmem

/-- Over a field `F` of characteristic not `2`, `(M + (M * a)²) / M` has zero square in
`↥I ⧸ M`. -/
theorem supSqMulRightIdeal_quotient_sq_eq_bot (hchar : (2 : F) ≠ 0) {I : AlgIdeal F A}
    (M : AlgIdeal F ↥I) (a : A) :
    AlgIdeal.map (AlgIdeal.Quotient.mk M) (AlgIdeal.Quotient.mk_surjective M)
      (supSqMulRightIdeal M a) *
    AlgIdeal.map (AlgIdeal.Quotient.mk M) (AlgIdeal.Quotient.mk_surjective M)
      (supSqMulRightIdeal M a) = ⊥ := by
  rw [AlgIdeal.mul_eq_bot_in_quotient_iff,
    AlgIdeal.comap_map_mk_of_le (le_supSqMulRightIdeal M a)]
  have hle : supSqMulRightIdeal M a ≤ M := by
    change M.toSubmodule ⊔ mulSubmodule F (M.toSubmodule.map (mulRightInIdeal I a))
      (M.toSubmodule.map (mulRightInIdeal I a)) ≤ M.toSubmodule
    refine sup_le le_rfl ?_
    rw [mulSubmodule_le_iff]
    intro u hu v hv
    rcases Submodule.mem_map.mp hu with ⟨m₁, hm₁, rfl⟩
    rcases Submodule.mem_map.mp hv with ⟨m₂, hm₂, rfl⟩
    exact mul_right_mul_mul_right_mem hchar M a hm₁ hm₂
  exact (AlgIdeal.mul_mono hle hle).trans AlgIdeal.mul_le_left

/-- Over a field `F` of characteristic not `2`, any ideal `J` of `↥I` whose quotient `↥I ⧸ J` is
semiprime absorbs left and right multiplication by all ambient elements of `A`. -/
theorem isTwoSidedIdeal_of_semiprime_quotient (hchar : (2 : F) ≠ 0) {I : AlgIdeal F A}
    (J : AlgIdeal F ↥I) (hsp : IsSemiprimeAlgebra F (↥I ⧸ J)) :
    ∀ a : A, ∀ x ∈ J,
      (⟨a * x.1, I.mul_mem_left a x.2⟩ : ↥I) ∈ J ∧
      (⟨x.1 * a, I.mul_mem_right a x.2⟩ : ↥I) ∈ J := by
  intro a
  have hL : supMulLeftIdeal J a ≤ J := by
    refine (isSemiprimeAlgebra_quotient_iff.mp hsp) (supMulLeftIdeal J a) ?_
    rw [AlgIdeal.mul_le]; intro u hu v hv
    rcases mem_supMulLeftIdeal.mp hu with ⟨j₁, hj₁, m₁, hm₁, hu_eq⟩
    rcases mem_supMulLeftIdeal.mp hv with ⟨j₂, hj₂, m₂, hm₂, hv_eq⟩
    let am₁ : ↥I := ⟨a * m₁.1, I.mul_mem_left a m₁.2⟩
    let am₂ : ↥I := ⟨a * m₂.1, I.mul_mem_left a m₂.2⟩
    have hu' : u = j₁ + am₁ := Subtype.ext hu_eq
    have hv' : v = j₂ + am₂ := Subtype.ext hv_eq
    rw [hu', hv', add_mul, mul_add, mul_add]
    exact J.add_mem (J.add_mem (J.mul_mem_right j₂ hj₁) (J.mul_mem_right am₂ hj₁))
      (J.add_mem (J.mul_mem_left am₁ hj₂) (mul_left_mul_mul_left_mem J a hm₁ m₂))
  have hR : supMulRightIdeal J a ≤ J := by
    refine (isSemiprimeAlgebra_quotient_iff.mp hsp) (supMulRightIdeal J a) ?_
    rw [AlgIdeal.mul_le]; intro u hu v hv
    rcases mem_supMulRightIdeal.mp hu with ⟨j₁, hj₁, m₁, hm₁, hu_eq⟩
    rcases mem_supMulRightIdeal.mp hv with ⟨j₂, hj₂, m₂, hm₂, hv_eq⟩
    let ma₁ : ↥I := ⟨m₁.1 * a, I.mul_mem_right a m₁.2⟩
    let ma₂ : ↥I := ⟨m₂.1 * a, I.mul_mem_right a m₂.2⟩
    have hu' : u = j₁ + ma₁ := Subtype.ext hu_eq
    have hv' : v = j₂ + ma₂ := Subtype.ext hv_eq
    rw [hu', hv', add_mul, mul_add, mul_add]
    exact J.add_mem (J.add_mem (J.mul_mem_right j₂ hj₁) (J.mul_mem_right ma₂ hj₁))
      (J.add_mem (J.mul_mem_left ma₁ hj₂) (mul_right_mul_mul_right_mem hchar J a hm₁ hm₂))
  intro x hx
  exact ⟨hL (mul_left_mem_supMulLeftIdeal J a hx), hR (mul_right_mem_supMulRightIdeal J a hx)⟩

/-- Lift an ideal `J` of an ideal `↥I` with semiprime quotient `↥I ⧸ J` to a two-sided ideal
of `A` contained in `I`. -/
def liftIdealOfSemiprimeQuotient (hchar : (2 : F) ≠ 0) {I : AlgIdeal F A} (J : AlgIdeal F ↥I)
    (hsp : IsSemiprimeAlgebra F (↥I ⧸ J)) : AlgIdeal F A :=
  AlgIdeal.ofSubIdeal J
    (fun a x hx ↦ (isTwoSidedIdeal_of_semiprime_quotient hchar J hsp a x hx).1)
    (fun x hx a ↦ (isTwoSidedIdeal_of_semiprime_quotient hchar J hsp a x hx).2)

@[simp] theorem mem_liftIdealOfSemiprimeQuotient (hchar : (2 : F) ≠ 0) {I : AlgIdeal F A}
    {J : AlgIdeal F ↥I} {hsp : IsSemiprimeAlgebra F (↥I ⧸ J)} {y : A} :
    y ∈ liftIdealOfSemiprimeQuotient hchar J hsp ↔ ∃ hy : y ∈ I, (⟨y, hy⟩ : ↥I) ∈ J :=
  AlgIdeal.mem_ofSubIdeal

theorem liftIdealOfSemiprimeQuotient_le (hchar : (2 : F) ≠ 0) {I : AlgIdeal F A}
    (J : AlgIdeal F ↥I) (hsp : IsSemiprimeAlgebra F (↥I ⧸ J)) :
    liftIdealOfSemiprimeQuotient hchar J hsp ≤ I :=
  AlgIdeal.ofSubIdeal_le J _ _

@[simp] theorem restrict_liftIdealOfSemiprimeQuotient (hchar : (2 : F) ≠ 0) {I : AlgIdeal F A}
    (J : AlgIdeal F ↥I) (hsp : IsSemiprimeAlgebra F (↥I ⧸ J)) :
    AlgIdeal.restrict I (liftIdealOfSemiprimeQuotient hchar J hsp) = J :=
  AlgIdeal.restrict_ofSubIdeal J _ _

private theorem mem_sSup_of_isChain {B : Type*} [NonUnitalNonAssocRing B] [Module F B]
    {c : Set (AlgIdeal F B)} (hc : IsChain (· ≤ ·) c) (hcne : c.Nonempty) {x : B}
    (hx : x ∈ sSup c) : ∃ N ∈ c, x ∈ N := by
  let U : Submodule F B :=
    { carrier := {y : B | ∃ N ∈ c, y ∈ N}
      add_mem' := fun {y z} ⟨N₁, hN₁, hyN⟩ ⟨N₂, hN₂, hzN⟩ ↦ by
        rcases hc.total hN₁ hN₂ with h12 | h21
        · exact ⟨N₂, hN₂, N₂.add_mem (h12 hyN) hzN⟩
        · exact ⟨N₁, hN₁, N₁.add_mem hyN (h21 hzN)⟩
      zero_mem' := by rcases hcne with ⟨N₀, hN₀⟩; exact ⟨N₀, hN₀, N₀.zero_mem⟩
      smul_mem' := fun r {y} ⟨N, hN, hyN⟩ ↦ ⟨N, hN, N.smul_mem r hyN⟩ }
  have hle : (sSup c).toSubmodule ≤ U := by
    rw [AlgIdeal.toSubmodule_sSup]; exact iSup₂_le fun N hN y hy ↦ ⟨N, hN, hy⟩
  exact hle hx

private theorem semiprime_stepA {J : AlgIdeal F A} {N : AlgIdeal F ↥J}
    (hsp : IsSemiprimeAlgebra F A) (hNsq : N * N = ⊥)
    (hNmax : ∀ N' : AlgIdeal F ↥J, N ≤ N' → N' * N' = ⊥ → N' = N)
    (a : A) {n : ↥J} (hn : n ∈ N) :
    (⟨a * n.1, J.mul_mem_left a n.2⟩ : ↥J) ∈ N := by
  let L := supMulLeftIdeal N a
  have hNN : ∀ p q : ↥J, p ∈ N → q ∈ N → p * q = 0 :=
    fun p q hp hq ↦ (AlgIdeal.mul_eq_bot_iff.mp hNsq) p hp q hq
  have hLN : ∀ (b : A) {m q : ↥J}, m ∈ N → q ∈ N → ∀ r : ↥J,
      (⟨b * m.1, J.mul_mem_left b m.2⟩ : ↥J) * q * r = 0 := fun b {m q} hm hq r ↦ by
    apply Subtype.ext; change (b * m.1) * q.1 * r.1 = 0
    rw [LeftNovikovRing.mul_right_comm (b * m.1) q.1 r.1, LeftNovikovRing.mul_right_comm b m.1 r.1]
    exact congrArg (Subtype.val : ↥J → A)
      (hNN _ q (N.mul_mem_left ⟨b * r.1, J.mul_mem_left b r.2⟩ hm) hq)
  have hLsq : L * L = ⊥ := by
    rw [AlgIdeal.mul_eq_bot_iff]; intro u hu v hv
    refine Subtype.ext <| eq_zero_of_mem_of_mul_eq_zero_of_isSemiprime hsp (u * v).2 fun y hy ↦ ?_
    change ((u * v) * ⟨y, hy⟩ : ↥J).1 = 0
    refine eq_zero_of_mem_of_mul_eq_zero_of_isSemiprime hsp ((u * v) * ⟨y, hy⟩).2 fun w hw ↦ ?_
    change (((u * v) * ⟨y, hy⟩) * ⟨w, hw⟩ : ↥J).1 = 0
    rcases mem_supMulLeftIdeal.mp hu with ⟨n₁, hn₁, m₁, hm₁, hu_eq⟩
    rcases mem_supMulLeftIdeal.mp hv with ⟨n₂, hn₂, m₂, hm₂, hv_eq⟩
    let am₁ : ↥J := ⟨a * m₁.1, J.mul_mem_left a m₁.2⟩
    let am₂ : ↥J := ⟨a * m₂.1, J.mul_mem_left a m₂.2⟩
    let z : ↥J := ⟨y, hy⟩
    let wz : ↥J := ⟨w, hw⟩
    have ht1 : (n₁ * n₂) * z * wz = 0 := by rw [hNN n₁ n₂ hn₁ hn₂, zero_mul, zero_mul]
    have ht2 : (am₁ * n₂) * z * wz = 0 := by rw [hLN a hm₁ hn₂ z, zero_mul]
    have ht3 : (n₁ * am₂) * z * wz = 0 := by
      have hrew : n₁ * am₂ = -(⟨a * n₁.1, J.mul_mem_left a n₁.2⟩ * m₂) := by
        apply Subtype.ext; change n₁.1 * (a * m₂.1) = -(a * n₁.1 * m₂.1)
        have ha := LeftPreLieRing.assoc_symm a n₁.1 m₂.1
        have hn12 : n₁.1 * m₂.1 = 0 := congrArg (Subtype.val : ↥J → A) (hNN n₁ m₂ hn₁ hm₂)
        have h12a : (n₁.1 * a) * m₂.1 = 0 := by rw [LeftNovikovRing.mul_right_comm, hn12, zero_mul]
        rw [associator_apply, associator_apply, hn12, mul_zero, sub_zero, h12a, zero_sub] at ha
        rw [← neg_inj, neg_neg]; exact ha.symm
      rw [hrew, neg_mul, neg_mul, hLN a hn₁ hm₂ z, zero_mul, neg_zero]
    have ht4 : (am₁ * am₂) * z * wz = 0 := by
      let az : ↥J := ⟨a * z.1, J.mul_mem_left a z.2⟩
      let aaz : ↥J := ⟨a * az.1, J.mul_mem_left a az.2⟩
      let aaz2 : ↥J := ⟨(a * a) * z.1, J.mul_mem_left (a * a) z.2⟩
      have h01 : (aaz2 * m₂) * m₁ = 0 := hNN _ m₁ (N.mul_mem_left aaz2 hm₂) hm₁
      have h02 : (aaz * m₂) * m₁ = 0 := hNN _ m₁ (N.mul_mem_left aaz hm₂) hm₁
      have hfull : (am₁ * am₂) * z = ⟨a * (az * m₂).1, J.mul_mem_left a (az * m₂).2⟩ * m₁ := by
        apply Subtype.ext
        have h3 := mul_mul_eq_add_sub a (a * m₂.1) z.1
        rw [LeftNovikovRing.mul_right_comm a m₂.1 z.1, LeftNovikovRing.mul_right_comm a m₂.1 a,
          LeftNovikovRing.mul_right_comm (a * a) m₂.1 z.1,
          LeftNovikovRing.mul_right_comm a m₂.1 (a * z.1)] at h3
        change (a * m₁.1) * (a * m₂.1) * z.1 = a * ((a * z.1) * m₂.1) * m₁.1
        rw [LeftNovikovRing.mul_right_comm a m₁.1 (a * m₂.1),
          LeftNovikovRing.mul_right_comm (a * (a * m₂.1)) m₁.1 z.1, h3, sub_mul, add_mul,
          show (a * a * z.1) * m₂.1 * m₁.1 = 0 from congrArg (Subtype.val : ↥J → A) h01,
          show (a * (a * z.1)) * m₂.1 * m₁.1 = 0 from congrArg (Subtype.val : ↥J → A) h02,
          add_zero, sub_zero]
      rw [hfull]; exact hLN a (N.mul_mem_left az hm₂) hm₁ wz
    have hu' : u = n₁ + am₁ := Subtype.ext hu_eq
    have hv' : v = n₂ + am₂ := Subtype.ext hv_eq
    have heq : (u * v) * z * wz = ((n₁ * n₂) * z * wz + (n₁ * am₂) * z * wz) +
        ((am₁ * n₂) * z * wz + (am₁ * am₂) * z * wz) := by
      rw [hu', hv']; simp only [add_mul, mul_add]; abel
    exact congrArg (Subtype.val : ↥J → A)
      (by change ((u * v) * z * wz : ↥J) = 0; rw [heq, ht1, ht2, ht3, ht4]; simp only [add_zero])
  exact (hNmax L (le_supMulLeftIdeal N a) hLsq) ▸ mul_left_mem_supMulLeftIdeal N a hn

private theorem semiprime_stepC (hchar : (2 : F) ≠ 0) {J : AlgIdeal F A} {N : AlgIdeal F ↥J}
    (hsp : IsSemiprimeAlgebra F A) (hNsq : N * N = ⊥)
    (hNmax : ∀ N' : AlgIdeal F ↥J, N ≤ N' → N' * N' = ⊥ → N' = N)
    (hstepA : ∀ b : A, ∀ n ∈ N, (⟨b * n.1, J.mul_mem_left b n.2⟩ : ↥J) ∈ N)
    (hstepB : ∀ x ∈ J, ∀ n ∈ N, x * n.1 = 0)
    (a : A) {n : ↥J} (hn : n ∈ N) :
    (⟨n.1 * a, J.mul_mem_right a n.2⟩ : ↥J) ∈ N := by
  let AnnJ := leftAnnihilatorIdeal F J.toSubmodule J.isLeftIdealSubmodule_toSubmodule
  have hNN : ∀ p q : ↥J, p ∈ N → q ∈ N → p.1 * q.1 = 0 := fun p q hp hq ↦
    congrArg (Subtype.val : ↥J → A) ((AlgIdeal.mul_eq_bot_iff.mp hNsq) p hp q hq)
  have htriple : ∀ (b : A) {m₀ m₁ : ↥J}, m₀ ∈ N → m₁ ∈ N → m₀.1 * (m₁.1 * b) ∈ AnnJ := by
    intro b m₀ m₁ hm₀ hm₁; rw [mem_leftAnnihilatorIdeal]; intro z hz
    let m1b : ↥J := ⟨m₁.1 * b, J.mul_mem_right b m₁.2⟩
    have hm0m1b : z * (m₀.1 * (m₁.1 * b)) = 0 := hstepB z hz (m₀ * m1b) (N.mul_mem_right m1b hm₀)
    have hm0z : (m₁.1 * b) * (m₀.1 * z) = 0 :=
      hstepB (m₁.1 * b) m1b.2 (m₀ * ⟨z, hz⟩) (N.mul_mem_right ⟨z, hz⟩ hm₀)
    have hm1zb : m₀.1 * (m₁.1 * (z * b)) = 0 :=
      hstepB m₀.1 m₀.2 _ (N.mul_mem_right ⟨z * b, J.mul_mem_right b hz⟩ hm₁)
    have h1 : (m₀.1 * z) * (m₁.1 * b) = m₀.1 * (z * (m₁.1 * b)) := by
      have ha := LeftPreLieRing.assoc_symm z m₀.1 (m₁.1 * b)
      rw [associator_apply, associator_apply, hstepB z hz m₀ hm₀, zero_mul, hm0m1b, sub_self,
        eq_comm, sub_eq_zero] at ha
      exact ha
    have h2 : m₀.1 * (z * (m₁.1 * b)) = -(m₀.1 * ((m₁.1 * b) * z)) := by
      have ha := mul_mul_eq_add_sub z m₁.1 b
      rw [hstepB z hz m₁ hm₁, zero_mul, LeftNovikovRing.mul_right_comm m₁.1 z b] at ha
      have ha' : z * (m₁.1 * b) = m₁.1 * (z * b) - (m₁.1 * b) * z := by
        rw [← sub_eq_zero]
        calc z * (m₁.1 * b) - (m₁.1 * (z * b) - (m₁.1 * b) * z)
            = z * (m₁.1 * b) + (m₁.1 * b) * z - m₁.1 * (z * b) := by abel
          _ = 0 := ha.symm
      rw [ha', mul_sub, hm1zb, zero_sub]
    have h4 : (m₀.1 * (m₁.1 * b)) * z = m₀.1 * ((m₁.1 * b) * z) := by
      have ha := LeftPreLieRing.assoc_symm m₀.1 (m₁.1 * b) z
      rw [associator_apply, associator_apply, hstepB (m₁.1 * b) m1b.2 m₀ hm₀, zero_mul, hm0z,
        sub_self, sub_eq_zero] at ha
      exact ha
    have hneg : (m₀.1 * (m₁.1 * b)) * z = -((m₀.1 * (m₁.1 * b)) * z) := by
      calc (m₀.1 * (m₁.1 * b)) * z = (m₀.1 * z) * (m₁.1 * b) :=
            (LeftNovikovRing.mul_right_comm m₀.1 z (m₁.1 * b)).symm
        _ = m₀.1 * (z * (m₁.1 * b)) := h1
        _ = -(m₀.1 * ((m₁.1 * b) * z)) := h2
        _ = -((m₀.1 * (m₁.1 * b)) * z) := by rw [← h4]
    have htwo : (2 : F) • ((m₀.1 * (m₁.1 * b)) * z) = 0 := by
      rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hneg
    have hdiv : (2 : F)⁻¹ • ((2 : F) • ((m₀.1 * (m₁.1 * b)) * z)) = (m₀.1 * (m₁.1 * b)) * z := by
      rw [← mul_smul, inv_mul_cancel₀ hchar, one_smul]
    rw [← hdiv, htwo, smul_zero]
  let R := supMulRightIdeal N a
  have hRsq : R * R = ⊥ := by
    rw [AlgIdeal.mul_eq_bot_iff]; intro u hu v hv
    refine Subtype.ext <| eq_zero_of_mem_of_mul_eq_zero_of_isSemiprime hsp (u * v).2 fun y hy ↦ ?_
    change ((u * v) * ⟨y, hy⟩ : ↥J).1 = 0
    rcases mem_supMulRightIdeal.mp hu with ⟨n₁, hn₁, m₁, hm₁, hu_eq⟩
    rcases mem_supMulRightIdeal.mp hv with ⟨n₂, hn₂, m₂, hm₂, hv_eq⟩
    let ma₁ : ↥J := ⟨m₁.1 * a, J.mul_mem_right a m₁.2⟩
    let ma₂ : ↥J := ⟨m₂.1 * a, J.mul_mem_right a m₂.2⟩
    let z : ↥J := ⟨y, hy⟩
    have ht1 : (n₁ * n₂) * z = 0 := by
      have h0 : n₁ * n₂ = 0 := Subtype.ext (hNN n₁ n₂ hn₁ hn₂)
      rw [h0, zero_mul]
    have ht2 : (ma₁ * n₂) * z = 0 := by
      have h1 : ma₁ * n₂ = 0 := Subtype.ext <| by
        change (m₁.1 * a) * n₂.1 = 0
        rw [LeftNovikovRing.mul_right_comm, hNN m₁ n₂ hm₁ hn₂, zero_mul]
      rw [h1, zero_mul]
    have ht3 : (n₁ * ma₂) * z = 0 :=
      Subtype.ext <| (mem_leftAnnihilatorIdeal _).mp (htriple a hn₁ hm₂) z.1 z.2
    have ht4 : (ma₁ * ma₂) * z = 0 := by
      have heq_comm : ma₁ * ma₂ = ma₂ * ma₁ := by
        apply Subtype.ext; change (m₁.1 * a) * (m₂.1 * a) = (m₂.1 * a) * (m₁.1 * a)
        have ha := LeftPreLieRing.assoc_symm m₁.1 m₂.1 a
        rw [associator_apply, associator_apply, hNN m₁ m₂ hm₁ hm₂, hNN m₂ m₁ hm₂ hm₁] at ha
        simp only [zero_mul, zero_sub, neg_inj] at ha
        have haa := congrArg (· * a) ha
        rwa [LeftNovikovRing.mul_right_comm m₁.1 (m₂.1 * a) a,
          LeftNovikovRing.mul_right_comm m₂.1 (m₁.1 * a) a] at haa
      have hsum_ann : (ma₁ * ma₂).1 + (ma₂ * ma₁).1 ∈ AnnJ := by
        have ha1 : (m₁.1 * a) * (m₂.1 * a) =
            -((m₂.1 * (m₁.1 * a)) * a) + m₂.1 * ((m₁.1 * a) * a) := by
          have ha := LeftPreLieRing.assoc_symm m₂.1 (m₁.1 * a) a
          rw [associator_apply, associator_apply, hstepB (m₁.1 * a) ma₁.2 m₂ hm₂, zero_mul,
            zero_sub] at ha
          rw [← sub_eq_zero]
          calc (m₁.1 * a) * (m₂.1 * a) - (-((m₂.1 * (m₁.1 * a)) * a) + m₂.1 * ((m₁.1 * a) * a))
              = ((m₂.1 * (m₁.1 * a)) * a - m₂.1 * ((m₁.1 * a) * a)) -
                  (-(m₁.1 * a * (m₂.1 * a))) := by abel
            _ = 0 := sub_eq_zero.mpr ha
        have ha2 : (m₁.1 * a) * a = m₁.1 * (a * a) + (a * a) * m₁.1 - a * (m₁.1 * a) := by
          have h := mul_mul_eq_add_sub m₁.1 a a
          rwa [LeftNovikovRing.mul_right_comm a m₁.1 a] at h
        have ha3 := mul_mul_eq_sub_add m₂.1 a (m₁.1 * a)
        have hid : (ma₁ * ma₂).1 + (ma₂ * ma₁).1 =
            -((m₂.1 * (m₁.1 * a)) * a) + m₂.1 * (m₁.1 * (a * a)) +
            m₂.1 * ((a * a) * m₁.1) + (a * m₂.1) * (m₁.1 * a) - a * (m₂.1 * (m₁.1 * a)) := by
          change (m₁.1 * a) * (m₂.1 * a) + (m₂.1 * a) * (m₁.1 * a) = _
          rw [ha1, ha2, mul_sub, mul_add, ha3]; abel
        rw [hid]
        have p3 : m₂.1 * ((a * a) * m₁.1) ∈ AnnJ := by
          rw [hNN m₂ _ hm₂ (hstepA (a * a) m₁ hm₁)]; exact AnnJ.zero_mem
        exact AnnJ.sub_mem (AnnJ.add_mem (AnnJ.add_mem (AnnJ.add_mem
          (AnnJ.neg_mem (AnnJ.mul_mem_right a (htriple a hm₂ hm₁)))
          (htriple (a * a) hm₂ hm₁)) p3) (htriple a (hstepA a m₂ hm₂) hm₁))
          (AnnJ.mul_mem_left a (htriple a hm₂ hm₁))
      rw [← heq_comm, ← two_smul F] at hsum_ann
      have hmem : (ma₁ * ma₂).1 ∈ AnnJ := by
        have h := AnnJ.smul_mem (2 : F)⁻¹ hsum_ann
        rwa [← mul_smul, inv_mul_cancel₀ hchar, one_smul] at h
      exact Subtype.ext <| (mem_leftAnnihilatorIdeal _).mp hmem z.1 z.2
    have hu' : u = n₁ + ma₁ := Subtype.ext hu_eq
    have hv' : v = n₂ + ma₂ := Subtype.ext hv_eq
    have heq : (u * v) * z = (n₁ * n₂) * z + (n₁ * ma₂) * z + (ma₁ * n₂) * z + (ma₁ * ma₂) * z := by
      rw [hu', hv']; simp only [add_mul, mul_add]; abel
    exact congrArg (Subtype.val : ↥J → A)
      (by change ((u * v) * z : ↥J) = 0; rw [heq, ht1, ht2, ht3, ht4]; simp only [add_zero])
  exact (hNmax R (le_supMulRightIdeal N a) hRsq) ▸ mul_right_mem_supMulRightIdeal N a hn

/-- Over a field `F` of characteristic not `2`, every ideal `I` of a semiprime left Novikov
`F`-algebra `A` is itself a semiprime left Novikov `F`-algebra. -/
theorem isSemiprimeAlgebra_ideal (hchar : (2 : F) ≠ 0) (hA : IsSemiprimeAlgebra F A)
    (I : AlgIdeal F A) : IsSemiprimeAlgebra F ↥I := by
  rw [isSemiprimeAlgebra_iff]; intro M hMM; by_contra hMne
  change M ≠ ⊥ at hMne
  let J : AlgIdeal F A := AlgIdeal.span F {x : A | ∃ m ∈ M, x = (m : A)}
  have hJI : J ≤ I := AlgIdeal.span_le.mpr fun _ ⟨m, _, hx⟩ ↦ hx ▸ m.2
  let incl : ↥J →ₙₐ[F] ↥I :=
    { toFun := fun x ↦ ⟨x.1, hJI x.2⟩
      map_smul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  let M_J : AlgIdeal F ↥J := AlgIdeal.comap incl M
  have hMJne : M_J ≠ ⊥ := by
    rw [AlgIdeal.ne_bot_iff] at hMne ⊢
    rcases hMne with ⟨m, hmM, hm0⟩
    refine ⟨⟨m.1, AlgIdeal.subset_span ⟨m, hmM, rfl⟩⟩, ?_,
      fun h ↦ hm0 (Subtype.ext (congrArg (Subtype.val : ↥J → A) h))⟩
    rw [AlgIdeal.mem_comap]; exact hmM
  have hMJsq : M_J * M_J = ⊥ := by
    rw [AlgIdeal.mul_eq_bot_iff]; intro x hx y hy
    rw [AlgIdeal.mem_comap] at hx hy
    exact Subtype.ext <|
      congrArg (Subtype.val : ↥I → A) ((AlgIdeal.mul_eq_bot_iff.mp hMM) (incl x) hx (incl y) hy)
  let S : Set (AlgIdeal F ↥J) := {N : AlgIdeal F ↥J | M_J ≤ N ∧ N * N = ⊥}
  obtain ⟨N, hMJN, hNmax⟩ := zorn_le_nonempty₀ S (fun c hcS hc y hy ↦ by
    refine ⟨sSup c, ⟨(hcS hy).1.trans (le_sSup hy), ?_⟩, fun _ hNc ↦ le_sSup hNc⟩
    rw [AlgIdeal.mul_eq_bot_iff]; intro x hx y' hy'
    rcases mem_sSup_of_isChain hc ⟨y, hy⟩ hx with ⟨N₁, hN₁c, hxN⟩
    rcases mem_sSup_of_isChain hc ⟨y, hy⟩ hy' with ⟨N₂, hN₂c, hyN⟩
    rcases hc.total hN₁c hN₂c with h12 | h21
    · exact (AlgIdeal.mul_eq_bot_iff.mp (hcS hN₂c).2) x (h12 hxN) y' hyN
    · exact (AlgIdeal.mul_eq_bot_iff.mp (hcS hN₁c).2) x hxN y' (h21 hyN)) M_J ⟨le_rfl, hMJsq⟩
  have hNsq : N * N = ⊥ := hNmax.prop.2
  have hNmax' : ∀ N' : AlgIdeal F ↥J, N ≤ N' → N' * N' = ⊥ → N' = N :=
    fun N' hle hsq ↦ le_antisymm (hNmax.2 ⟨hMJN.trans hle, hsq⟩ hle) hle
  have hNne : N ≠ ⊥ := fun hbot ↦ hMJne (le_bot_iff.mp (hbot ▸ hMJN))
  have hstepA : ∀ a : A, ∀ n ∈ N, (⟨a * n.1, J.mul_mem_left a n.2⟩ : ↥J) ∈ N :=
    fun a n hn ↦ semiprime_stepA hA hNsq hNmax' a hn
  let N_sub : Submodule F A := N.toSubmodule.map J.toSubmodule.subtype
  have hNsub_left : IsLeftIdealSubmodule F N_sub := by
    rw [isLeftIdealSubmodule_iff]; intro a x hx
    rcases Submodule.mem_map.mp hx with ⟨n, hn, rfl⟩
    exact Submodule.mem_map.mpr ⟨⟨a * n.1, J.mul_mem_left a n.2⟩, hstepA a n hn, rfl⟩
  have hJ_le_Ann : J ≤ leftAnnihilatorIdeal F N_sub hNsub_left := by
    rw [AlgIdeal.span_le]; rintro x ⟨m, hm, rfl⟩
    change m.1 ∈ leftAnnihilatorIdeal F N_sub hNsub_left
    rw [mem_leftAnnihilatorIdeal]; intro y hy
    rcases Submodule.mem_map.mp hy with ⟨n, hn, rfl⟩
    have hmJ : m.1 ∈ J := AlgIdeal.subset_span ⟨m, hm, rfl⟩
    have hmN : (⟨m.1, hmJ⟩ : ↥J) ∈ N := hMJN (by rw [AlgIdeal.mem_comap]; exact hm)
    exact congrArg (Subtype.val : ↥J → A) ((AlgIdeal.mul_eq_bot_iff.mp hNsq) ⟨m.1, hmJ⟩ hmN n hn)
  have hstepB : ∀ x ∈ J, ∀ n ∈ N, x * n.1 = 0 := fun x hx n hn ↦
    (mem_leftAnnihilatorIdeal _).mp (hJ_le_Ann hx) n.1 (Submodule.mem_map.mpr ⟨n, hn, rfl⟩)
  have hstepC : ∀ x ∈ N, ∀ a : A, (⟨x.1 * a, J.mul_mem_right a x.2⟩ : ↥J) ∈ N :=
    fun x hx a ↦ semiprime_stepC hchar hA hNsq hNmax' hstepA hstepB a hx
  let N_ideal : AlgIdeal F A := AlgIdeal.ofSubIdeal N hstepA hstepC
  have hN_ideal_sq : N_ideal * N_ideal = ⊥ := by
    rw [AlgIdeal.mul_eq_bot_iff]; intro x hx y hy
    rcases AlgIdeal.mem_ofSubIdeal.mp hx with ⟨hxJ, hxN⟩
    rcases AlgIdeal.mem_ofSubIdeal.mp hy with ⟨hyJ, hyN⟩
    exact congrArg (Subtype.val : ↥J → A)
      ((AlgIdeal.mul_eq_bot_iff.mp hNsq) ⟨x, hxJ⟩ hxN ⟨y, hyJ⟩ hyN)
  have hN_ideal_bot : N_ideal = ⊥ := (isSemiprimeAlgebra_iff.mp hA) N_ideal hN_ideal_sq
  exact hNne <| by
    rw [← AlgIdeal.restrict_ofSubIdeal N hstepA hstepC]
    exact (congrArg (AlgIdeal.restrict J) hN_ideal_bot).trans (AlgIdeal.restrict_bot J)

private theorem exists_lift_of_inf_eq_bot (hchar : (2 : F) ≠ 0) {I : AlgIdeal F A}
    (hIsp : IsSemiprimeAlgebra F ↥I) {M N : AlgIdeal F ↥I} (hNne : N ≠ ⊥) (hMN : M ⊓ N = ⊥) :
    ∃ (P : AlgIdeal F ↥I) (P_A : AlgIdeal F A),
      N ≤ P ∧ M ⊓ P = ⊥ ∧ P_A ≠ ⊥ ∧ P_A ≤ I ∧ AlgIdeal.restrict I P_A = P := by
  let S : Set (AlgIdeal F ↥I) := {P : AlgIdeal F ↥I | N ≤ P ∧ M ⊓ P = ⊥}
  obtain ⟨P, hNP, hPmax⟩ := zorn_le_nonempty₀ S (fun c hcS hc y hy ↦ by
    refine ⟨sSup c, ⟨(hcS hy).1.trans (le_sSup hy), ?_⟩, fun _ hPc ↦ le_sSup hPc⟩
    rw [AlgIdeal.eq_bot_iff]; intro x hx
    rcases AlgIdeal.mem_inf.mp hx with ⟨hxM, hxs⟩
    rcases mem_sSup_of_isChain hc ⟨y, hy⟩ hxs with ⟨P, hPc, hxP⟩
    have hinf : x ∈ M ⊓ P := AlgIdeal.mem_inf.mpr ⟨hxM, hxP⟩
    rwa [(hcS hPc).2, AlgIdeal.mem_bot] at hinf) N ⟨le_rfl, hMN⟩
  have hMP : M ⊓ P = ⊥ := hPmax.prop.2
  have hPsp : IsSemiprimeAlgebra F (↥I ⧸ P) := by
    rw [isSemiprimeAlgebra_quotient_iff]; intro L hLL; by_contra hnot
    have hPL_ne : M ⊓ (P ⊔ L) ≠ ⊥ := fun hbot ↦
      hnot (le_sup_right.trans (hPmax.2 ⟨hNP.trans le_sup_left, hbot⟩ le_sup_left))
    have hPLsq : (P ⊔ L) * (P ⊔ L) ≤ P := by
      rw [AlgIdeal.mul_le]; intro x hx y hy
      rcases AlgIdeal.mem_sup.mp hx with ⟨p₁, hp₁, l₁, hl₁, rfl⟩
      rcases AlgIdeal.mem_sup.mp hy with ⟨p₂, hp₂, l₂, hl₂, rfl⟩
      rw [add_mul, mul_add, mul_add]
      exact P.add_mem (P.add_mem (P.mul_mem_right p₂ hp₁) (P.mul_mem_right l₂ hp₁))
        (P.add_mem (P.mul_mem_left l₁ hp₂) (hLL (AlgIdeal.mul_mem_mul hl₁ hl₂)))
    let X := M ⊓ (P ⊔ L)
    have hXsq : X * X = ⊥ := by
      rw [← le_bot_iff, ← hMP]
      exact le_inf ((AlgIdeal.mul_mono inf_le_left inf_le_left).trans AlgIdeal.mul_le_left)
        ((AlgIdeal.mul_mono inf_le_right inf_le_right).trans hPLsq)
    exact hPL_ne ((isSemiprimeAlgebra_iff.mp hIsp) X hXsq)
  let P_A := liftIdealOfSemiprimeQuotient hchar P hPsp
  have hPrestrict : AlgIdeal.restrict I P_A = P :=
    restrict_liftIdealOfSemiprimeQuotient hchar P hPsp
  have hPAne : P_A ≠ ⊥ := fun hbot ↦ by
    rw [hbot, AlgIdeal.restrict_bot] at hPrestrict
    exact hNne (le_bot_iff.mp (hPrestrict ▸ hNP))
  exact ⟨P, P_A, hNP, hMP, hPAne, liftIdealOfSemiprimeQuotient_le hchar P hPsp, hPrestrict⟩

/-- Over a field `F` of characteristic not `2`, every nonzero ideal `I` of a prime left Novikov
`F`-algebra `A` is itself a prime left Novikov `F`-algebra. -/
theorem isPrimeAlgebra_ideal (hchar : (2 : F) ≠ 0) (hA : IsPrimeAlgebra F A)
    {I : AlgIdeal F A} (hI : I ≠ ⊥) : IsPrimeAlgebra F ↥I := by
  have hIsp : IsSemiprimeAlgebra F ↥I :=
    isSemiprimeAlgebra_ideal hchar hA.isSemiprimeAlgebra I
  rw [isPrimeAlgebra_iff]
  refine ⟨AlgIdeal.nontrivial_elem_iff.mpr hI, fun M N hM hN hMN ↦ ?_⟩
  have hMNinf : M ⊓ N = ⊥ := (isSemiprimeAlgebra_iff.mp hIsp) (M ⊓ N) <| by
    rw [← le_bot_iff, ← hMN]; exact AlgIdeal.mul_mono inf_le_left inf_le_right
  rcases exists_lift_of_inf_eq_bot hchar hIsp hN hMNinf with
    ⟨P, P_A, _, _, hPAne, hPAI, hPrestrict⟩
  have hPM : P ⊓ M = ⊥ := by rwa [inf_comm]
  rcases exists_lift_of_inf_eq_bot hchar hIsp hM hPM with
    ⟨Q, Q_A, _, hPQ, hQAne, _, hQrestrict⟩
  have hPQA_inf : P_A ⊓ Q_A = ⊥ := by
    have hbot := AlgIdeal.restrict_eq_bot_iff.mp (by
      rw [AlgIdeal.restrict_inf, hPrestrict, hQrestrict, hPQ] :
        AlgIdeal.restrict I (P_A ⊓ Q_A) = ⊥)
    rwa [inf_of_le_right (inf_le_left.trans hPAI)] at hbot
  exact (isPrimeAlgebra_iff.mp hA).2 P_A Q_A hPAne hQAne
    (le_bot_iff.mp (AlgIdeal.mul_le_inf.trans hPQA_inf.le))

end CharacteristicNotTwo

end Papers.arxiv_2212_13358
