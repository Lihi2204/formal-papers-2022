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

public import PaperLib.Algebra.NonAssoc.SimpleNovikov
public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2212_13358.Semiprime
public import Papers.arxiv_2212_13358.ShestakovZhang
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.Ring

/-!
# Quasiregular Elements, Ideals, and Radicals in Novikov Algebras

This module completes Corollary 1 from Section 2 and formalizes Section 4 of Panasenko's paper on
radicals of left Novikov algebras, together with joint non-vacuity witnesses (see
`Papers.arxiv_2212_13358.Counterexample` for the nine-dimensional multivariate Gel'fand–Dorfman
counterexample to the univariate prime-characteristic reduction remark):

1. **Simplicity and non-associativity of the heart**: combining `isSimple_heart_of_inClassB` and
   `corollary1_heart_nonassociative` shows that the heart of a subdirectly irreducible
   non-associative left Novikov algebra with idempotent heart over a field of characteristic not `2`
   is both simple and non-associative (`corollary1_heart_simple_nonassociative`).
2. **Failure of right and two-sided quasiregular radicals (`Example1Alg`)**: realized via
   `TwoDimAlgebra.StructMatrix.Alg`, the two-dimensional left Novikov algebra `F a ⊕ F b` with
   `a * b = b` and all other basis products zero is solvable (`example1_solvableRadical_eq_top`),
   has `α • a` and `β • b` two-sided quasiregular while `a + b` is not right quasiregular
   (`example1_not_isRightQuasiregularElem_add`), admits `F b` as its largest right/two-sided
   quasiregular ideal (`example1IdealB_largest_rightQuasiregular`), and has two-sided quasiregular
   quotient `A ⧸ F b`, demonstrating failure of extension closure
   (`example1_quasiregular_extension_failure`).
3. **One-sided nilpotency and quasiregularity**: every right-nilpotent algebra is left quasiregular
   (`lemma4_isLeftQuasiregular_of_isRightNilpotent`), every left-nilpotent algebra is right
   quasiregular (`lemma4_isRightQuasiregular_of_isLeftNilpotent`), and the Baer radical of any
   finite-dimensional left Novikov algebra is left quasiregular
   (`isLeftQuasiregular_baerRadical_of_finiteDimensional`).
4. **Albert–Xu algebras and characterization of left quasiregular Novikov algebras**: bridge API
   for `Example2Alg` (`LeftNovikovRing.AlbertXu F (p ^ n) a b`) and equivalence of left
   quasiregularity with solvability for finite-dimensional left Novikov algebras over fields of
   characteristic zero (`theorem4_isLeftQuasiregular_iff_isSolvable_charZero`) or algebraically
   closed fields (`theorem4_isLeftQuasiregular_iff_isSolvable_algClosed_charP`), identifying
   `baerRadical F A` as the largest left quasiregular ideal
   (`baerRadical_eq_sSup_leftQuasiregular_ideals`).

## Main declarations

- `corollary1_heart_simple_nonassociative`.
- `Example1Alg`, `example1IdealB`, `example1_not_isRightQuasiregularElem_add`,
  `example1IdealB_largest_rightQuasiregular`, `example1_solvableRadical_eq_top`,
  `example1_quasiregular_extension_failure`.
- `lemma4_isLeftQuasiregular_of_isRightNilpotent`, `lemma4_isRightQuasiregular_of_isLeftNilpotent`,
  `isLeftQuasiregular_baerRadical_of_finiteDimensional`.
- `Example2Alg`, `example2_finrank`, `example2_y_neg_one_mul_y_neg_one`,
  `example2_y_neg_one_mul_y_zero`, `example2_y_mul_y_neg_one`, `example2_y_mul_y_of_nonneg`,
  `example2_y_of_gt`, `example2_isSimpleRing`, `example2_not_isLeftQuasiregular`.
- `theorem4_isLeftQuasiregular_iff_isSolvable_charZero`,
  `theorem4_isLeftQuasiregular_iff_isSolvable_algClosed_charP`,
  `theorem4_isLeftQuasiregular_iff_isSolvable`, `baerRadical_eq_sSup_leftQuasiregular_ideals`,
  `nonvacuity_example1_rational`, `nonvacuity_albertXu_prime`.

## Source correspondence

- `main.tex` (`arXiv:2212.13358v1`): line 133 (Corollary 1) and
  lines 270–309 (Section 4: Definition 7 applications, Example 1, Lemma 4, Example 2, Theorem 4).

## Formalization Notes

At `main.tex:296, 304` (`arXiv:2212.13358v1`), the text states after Xu (1996) that over an
algebraically closed field of characteristic `p > 2` every finite-dimensional simple Novikov algebra
is isomorphic to one of the univariate algebras `A_{p^n}(a, b)`. As formalized in
`Papers.arxiv_2212_13358.Counterexample` (`xu_multivariate_counterexample`), there exists a
nine-dimensional simple left Novikov algebra over `AlgebraicClosure (ZMod 3)` not isomorphic to
`LeftNovikovRing.AlbertXu K (3 ^ n) a b` for any `n`, `a`, `b`. Nevertheless, Theorem 4
(`main.tex:300`) holds without change (and in arbitrary characteristic over any algebraically
closed field) via the operator-algebraic proof in
`LeftNovikovRing.not_forall_exists_add_eq_mul_of_isSimpleRing`.
-/

public section


open scoped NonUnitalAlgEquiv
namespace Papers.arxiv_2212_13358

open NonAssocAlgebra NonAssocRing

universe u v

/-! ### 0. Full Corollary 1: Simplicity and Non-Associativity of the Heart -/

/-- In a subdirectly irreducible non-associative left Novikov algebra with idempotent heart over a
field of characteristic not `2`, the heart is a simple non-associative left Novikov algebra. -/
theorem corollary1_heart_simple_nonassociative {F A : Type*} [Field F] [LeftNovikovRing A]
    [LeftNovikovAlgebra F A] (hchar : (2 : F) ≠ 0) (hB : InClassB F A)
    (hNA : ¬ IsAssociativeAlgebra A) :
    NonAssocAlgebra.IsSimple F ↥(heart F A) ∧
      IsSimpleRing ↥(heart F A) ∧
      ¬ IsAssociativeAlgebra ↥(heart F A) := by
  obtain ⟨hS, hSR⟩ := isSimple_heart_of_inClassB hB
  exact ⟨hS, hSR, (corollary1_heart_nonassociative hchar hB hNA).2⟩

/-! ### 1. Two-Dimensional Counterexample to Right Quasiregular Radicals (`Example1Alg`) -/

/-- Structure-constants matrix of Example 1 (`a * b = b` and `a^2 = b^2 = b * a = 0`). -/
@[expose] def example1Matrix (F : Type*) [Zero F] [One F] : TwoDimAlgebra.StructMatrix F :=
  ⟨0, 0, 0, 0, 0, 1, 0, 0⟩

/-- The two-dimensional left Novikov `F`-algebra `F a ⊕ F b` with multiplication `a * b = b` and
`a * a = b * b = b * a = 0`, realized on the canonical carrier `TwoDimAlgebra.StructMatrix.Alg`. -/
abbrev Example1Alg (F : Type*) [Zero F] [One F] :=
  (example1Matrix F).Alg

section Example1

@[simp] theorem example1Matrix_α₁ {F : Type*} [Zero F] [One F] :
    (example1Matrix F).α₁ = 0 := by rfl
@[simp] theorem example1Matrix_α₂ {F : Type*} [Zero F] [One F] :
    (example1Matrix F).α₂ = 0 := by rfl
@[simp] theorem example1Matrix_α₃ {F : Type*} [Zero F] [One F] :
    (example1Matrix F).α₃ = 0 := by rfl
@[simp] theorem example1Matrix_α₄ {F : Type*} [Zero F] [One F] :
    (example1Matrix F).α₄ = 0 := by rfl
@[simp] theorem example1Matrix_β₁ {F : Type*} [Zero F] [One F] :
    (example1Matrix F).β₁ = 0 := by rfl
@[simp] theorem example1Matrix_β₂ {F : Type*} [Zero F] [One F] :
    (example1Matrix F).β₂ = 1 := by rfl
@[simp] theorem example1Matrix_β₃ {F : Type*} [Zero F] [One F] :
    (example1Matrix F).β₃ = 0 := by rfl
@[simp] theorem example1Matrix_β₄ {F : Type*} [Zero F] [One F] :
    (example1Matrix F).β₄ = 0 := by rfl

/-- Left-symmetric (left pre-Lie) ring structure on `Example1Alg F`. -/
instance instLeftPreLieRingExample1Alg {F : Type*} [CommRing F] :
    LeftPreLieRing (Example1Alg F) where
  assoc_symm' _ _ _ := by ext <;> simp [associator_apply]; ring

/-- Left Novikov ring structure on `Example1Alg F`. -/
instance instLeftNovikovRingExample1Alg {F : Type*} [CommRing F] :
    LeftNovikovRing (Example1Alg F) where
  mul_right_comm' _ _ _ := by ext <;> simp

/-- Left Novikov `F`-algebra structure on `Example1Alg F`. -/
instance instLeftNovikovAlgebraExample1Alg {F : Type*} [CommRing F] :
    LeftNovikovAlgebra F (Example1Alg F) where
  smul_assoc _ _ _ := by ext <;> simp; ring
  smul_comm _ _ _ := by ext <;> simp; ring

/-- First basis element `a = (1, 0)` of `Example1Alg F`. -/
abbrev ex1A (F : Type*) [Zero F] [One F] : Example1Alg F := (example1Matrix F).e₁

/-- Second basis element `b = (0, 1)` of `Example1Alg F`. -/
abbrev ex1B (F : Type*) [Zero F] [One F] : Example1Alg F := (example1Matrix F).e₂

/-- Basis product `a * a = 0` in `Example1Alg F`. -/
theorem ex1A_mul_ex1A (F : Type*) [CommRing F] : ex1A F * ex1A F = 0 := by ext <;> simp

/-- Basis product `b * b = 0` in `Example1Alg F`. -/
theorem ex1B_mul_ex1B (F : Type*) [CommRing F] : ex1B F * ex1B F = 0 := by ext <;> simp

/-- Basis product `b * a = 0` in `Example1Alg F`. -/
theorem ex1B_mul_ex1A (F : Type*) [CommRing F] : ex1B F * ex1A F = 0 := by ext <;> simp

/-- Basis product `a * b = b` in `Example1Alg F`. -/
theorem ex1A_mul_ex1B (F : Type*) [CommRing F] :
    ex1A F * ex1B F = ex1B F := by ext <;> simp

/-- Noncommutativity `a * b ≠ b * a` of `Example1Alg F` over any nontrivial commutative ring. -/
theorem ex1A_mul_ex1B_ne_mul {F : Type*} [CommRing F] [Nontrivial F] :
    ex1A F * ex1B F ≠ ex1B F * ex1A F := by
  rw [ex1A_mul_ex1B, ex1B_mul_ex1A]
  intro h
  exact (one_ne_zero : (1 : F) ≠ 0) (by simpa using congrArg TwoDimAlgebra.StructMatrix.Alg.snd h)

/-- Over any nontrivial commutative ring `F`, `Example1Alg F` is non-associative since
`(a * a) * b = 0` whereas `a * (a * b) = b ≠ 0`. -/
theorem example1_not_isAssociativeAlgebra {F : Type*} [CommRing F] [Nontrivial F] :
    ¬ IsAssociativeAlgebra (Example1Alg F) := by
  rw [isAssociativeAlgebra_iff]
  intro h
  have hab := h (ex1A F) (ex1A F) (ex1B F)
  simp only [ex1A_mul_ex1A, zero_mul, ex1A_mul_ex1B] at hab
  exact (zero_ne_one : (0 : F) ≠ 1)
    (by simpa using congrArg TwoDimAlgebra.StructMatrix.Alg.snd hab)

/-- `Example1Alg F` has `F`-dimension `2`. -/
theorem finrank_example1Alg (F : Type*) [Field F] : Module.finrank F (Example1Alg F) = 2 :=
  (example1Matrix F).finrank_alg

/-- Every scalar multiple `α • a` in `Example1Alg F` is two-sided quasiregular. -/
theorem example1_smul_ex1A_isQuasiregular {F : Type*} [Field F] (α : F) :
    IsQuasiregularElem (α • ex1A F) := by
  rw [isQuasiregularElem_iff]
  refine ⟨-(α • ex1A F), ?_, ?_⟩ <;> (ext <;> simp)

/-- Every scalar multiple `β • b` in `Example1Alg F` is two-sided quasiregular. -/
theorem example1_smul_ex1B_isQuasiregular {F : Type*} [Field F] (β : F) :
    IsQuasiregularElem (β • ex1B F) := by
  rw [isQuasiregularElem_iff]
  refine ⟨-(β • ex1B F), ?_, ?_⟩ <;> (ext <;> simp)

/-- In `Example1Alg F` over a field `F`, `a + b` is not right quasiregular. -/
theorem example1_not_isRightQuasiregularElem_add {F : Type*} [Field F] :
    ¬ IsRightQuasiregularElem (ex1A F + ex1B F) := by
  rw [isRightQuasiregularElem_iff]
  rintro ⟨y, hy⟩
  have hsnd := congrArg TwoDimAlgebra.StructMatrix.Alg.snd hy
  simp only [TwoDimAlgebra.StructMatrix.add_snd, TwoDimAlgebra.StructMatrix.mul_snd,
    TwoDimAlgebra.StructMatrix.add_fst, TwoDimAlgebra.StructMatrix.e₁_fst,
    TwoDimAlgebra.StructMatrix.e₂_fst, TwoDimAlgebra.StructMatrix.e₁_snd,
    TwoDimAlgebra.StructMatrix.e₂_snd, example1Matrix_β₁, example1Matrix_β₂,
    example1Matrix_β₃, example1Matrix_β₄, zero_add, add_zero, zero_mul, one_mul] at hsnd
  exact one_ne_zero (add_eq_right.mp hsnd)

/-- The one-dimensional two-sided ideal `F b = (example1Matrix F).spanE2` of `Example1Alg F`. -/
def example1IdealB (F : Type*) [Field F] : AlgIdeal F (Example1Alg F) where
  toSubmodule := (example1Matrix F).spanE2
  mul_mem_left' _ {_} _ := by simp
  mul_mem_right' {_} _ _ := by simp

@[simp] theorem toSubmodule_example1IdealB {F : Type*} [Field F] :
    (example1IdealB F).toSubmodule = (example1Matrix F).spanE2 := by rfl

@[simp] theorem mem_example1IdealB {F : Type*} [Field F] {x : Example1Alg F} :
    x ∈ example1IdealB F ↔ x.fst = 0 :=
  (example1Matrix F).mem_spanE2_iff x

/-- `example1IdealB F` is nonzero. -/
theorem example1IdealB_ne_bot {F : Type*} [Field F] : example1IdealB F ≠ ⊥ := by
  intro h
  have hs := congrArg AlgIdeal.toSubmodule h
  rw [toSubmodule_example1IdealB, AlgIdeal.toSubmodule_bot] at hs
  exact (example1Matrix F).spanE2_ne_bot hs

/-- `example1IdealB F` is a proper ideal of `Example1Alg F`. -/
theorem example1IdealB_ne_top {F : Type*} [Field F] : example1IdealB F ≠ ⊤ := by
  intro h
  have hs := congrArg AlgIdeal.toSubmodule h
  rw [toSubmodule_example1IdealB, AlgIdeal.toSubmodule_top] at hs
  exact (example1Matrix F).spanE2_ne_top hs

/-- Every element of `example1IdealB F` is two-sided quasiregular inside `example1IdealB F`. -/
theorem isQuasiregularAlgebra_example1IdealB {F : Type*} [Field F] :
    IsQuasiregularAlgebra ↥(example1IdealB F) := by
  rw [isQuasiregularAlgebra_iff]
  intro x
  rw [isQuasiregularElem_iff]
  have hx : x.1.fst = 0 := mem_example1IdealB.mp x.2
  refine ⟨-x, ?_, ?_⟩
  · apply Subtype.ext
    change x.1 + (-x).1 = x.1 * (-x).1
    have hneg : (-x).1 = -x.1 := rfl
    rw [hneg]
    ext <;> simp [hx]
  · apply Subtype.ext
    change x.1 * (-x).1 = (-x).1 * x.1
    have hneg : (-x).1 = -x.1 := rfl
    rw [hneg]
    ext <;> simp [hx]

/-- `example1IdealB F` contains every right quasiregular two-sided ideal of `Example1Alg F`, so it
is the largest right quasiregular (and largest two-sided quasiregular) ideal of `Example1Alg F`. -/
theorem example1IdealB_largest_rightQuasiregular {F : Type*} [Field F]
    {I : AlgIdeal F (Example1Alg F)} (hI : IsRightQuasiregularAlgebra ↥I) :
    I ≤ example1IdealB F := by
  intro x hxI
  rw [mem_example1IdealB]
  by_contra hxfst
  let u : Example1Alg F := x.fst⁻¹ • x
  have huI : u ∈ I := SMulMemClass.smul_mem x.fst⁻¹ hxI
  have hu_fst : u.fst = 1 := inv_mul_cancel₀ hxfst
  have hwI : ex1A F * u ∈ I := I.mul_mem_left (ex1A F) huI
  have ha_eq : u - ex1A F * u = ex1A F := by ext <;> simp [hu_fst]
  have haI : ex1A F ∈ I := ha_eq ▸ sub_mem huI hwI
  have hbI : ex1B F ∈ I := ex1A_mul_ex1B F ▸ I.mul_mem_right (ex1B F) haI
  have habI : ex1A F + ex1B F ∈ I := add_mem haI hbI
  obtain ⟨y, hy⟩ := isRightQuasiregularElem_iff.mp
    ((isRightQuasiregularAlgebra_iff.mp hI) ⟨ex1A F + ex1B F, habI⟩)
  have hy' : (ex1A F + ex1B F) + y.1 = (ex1A F + ex1B F) * y.1 := congrArg Subtype.val hy
  exact example1_not_isRightQuasiregularElem_add (isRightQuasiregularElem_iff.mpr ⟨y.1, hy'⟩)

/-- `example1IdealB F` contains every two-sided quasiregular ideal of `Example1Alg F`. -/
theorem example1IdealB_largest_quasiregular {F : Type*} [Field F]
    {I : AlgIdeal F (Example1Alg F)} (hI : IsQuasiregularAlgebra ↥I) :
    I ≤ example1IdealB F := by
  refine example1IdealB_largest_rightQuasiregular (isRightQuasiregularAlgebra_iff.mpr fun x ↦ ?_)
  obtain ⟨y, hy, _⟩ := isQuasiregularElem_iff.mp ((isQuasiregularAlgebra_iff.mp hI) x)
  exact isRightQuasiregularElem_iff.mpr ⟨y, hy⟩

/-- `Example1Alg F` is solvable of derived length at most `2`. -/
theorem example1_isSolvable (F : Type*) [Field F] : IsSolvable F (Example1Alg F) := by
  refine ⟨2, ?_⟩
  have h1 : derivedSeries F (Example1Alg F) 1 ≤ (example1IdealB F).toSubmodule := by
    rw [derivedSeries_one, squareSubmodule_def, mulSubmodule_le_iff]
    intro x _ y _
    rw [AlgIdeal.mem_toSubmodule, mem_example1IdealB]
    simp
  rw [show (2 : ℕ) = 1 + 1 from rfl, derivedSeries_succ, ← le_bot_iff]
  refine (mulSubmodule_mono h1 h1).trans ?_
  rw [mulSubmodule_le_iff]
  intro u hu v _
  have hu0 : u.fst = 0 := mem_example1IdealB.mp (AlgIdeal.mem_toSubmodule.mp hu)
  rw [Submodule.mem_bot]
  ext <;> simp [hu0]

/-- The solvable radical of `Example1Alg F` is the whole algebra `⊤`. -/
theorem example1_solvableRadical_eq_top (F : Type*) [Field F] :
    solvableRadical F (Example1Alg F) = ⊤ := by
  rw [eq_top_iff, solvableRadical_def]
  have hmem : (⊤ : AlgIdeal F (Example1Alg F)) ∈
      {I : AlgIdeal F (Example1Alg F) | IsSolvable F ↥I} :=
    isSolvable_ideal (example1_isSolvable F) ⊤
  exact le_sSup hmem

/-- `Example1Alg F` is not right quasiregular. -/
theorem example1_not_isRightQuasiregularAlgebra {F : Type*} [Field F] :
    ¬ IsRightQuasiregularAlgebra (Example1Alg F) := fun h ↦
  example1_not_isRightQuasiregularElem_add ((isRightQuasiregularAlgebra_iff.mp h) (ex1A F + ex1B F))

/-- `Example1Alg F` is not two-sided quasiregular. -/
theorem example1_not_isQuasiregularAlgebra {F : Type*} [Field F] :
    ¬ IsQuasiregularAlgebra (Example1Alg F) := fun h ↦
  example1_not_isRightQuasiregularAlgebra <| isRightQuasiregularAlgebra_iff.mpr fun x ↦ by
    obtain ⟨y, hy, _⟩ := isQuasiregularElem_iff.mp ((isQuasiregularAlgebra_iff.mp h) x)
    exact isRightQuasiregularElem_iff.mpr ⟨y, hy⟩

/-- The quotient `Example1Alg F ⧸ example1IdealB F` has zero multiplication and is therefore
two-sided quasiregular. -/
theorem example1_quotient_isQuasiregular (F : Type*) [Field F] :
    IsQuasiregularAlgebra (Example1Alg F ⧸ example1IdealB F) := by
  have hzero_mul : ∀ u v : Example1Alg F ⧸ example1IdealB F, u * v = 0 := fun u v ↦ by
    obtain ⟨x, rfl⟩ := AlgIdeal.Quotient.mk_surjective (example1IdealB F) u
    obtain ⟨y, rfl⟩ := AlgIdeal.Quotient.mk_surjective (example1IdealB F) v
    rw [← AlgIdeal.Quotient.mk_mul, AlgIdeal.Quotient.eq_zero_iff_mem, mem_example1IdealB]
    simp
  rw [isQuasiregularAlgebra_iff]
  intro u
  rw [isQuasiregularElem_iff]
  exact ⟨-u, by rw [add_neg_cancel, hzero_mul], by rw [hzero_mul, hzero_mul]⟩

/-- **Failure of extension closure for right and two-sided quasiregularity**: both the ideal
`example1IdealB F` and the quotient `Example1Alg F ⧸ example1IdealB F` are two-sided quasiregular,
whereas `Example1Alg F` itself is neither right quasiregular nor two-sided quasiregular. -/
theorem example1_quasiregular_extension_failure (F : Type*) [Field F] :
    IsQuasiregularAlgebra ↥(example1IdealB F) ∧
      IsQuasiregularAlgebra (Example1Alg F ⧸ example1IdealB F) ∧
      ¬ IsRightQuasiregularAlgebra (Example1Alg F) ∧
      ¬ IsQuasiregularAlgebra (Example1Alg F) :=
  ⟨isQuasiregularAlgebra_example1IdealB, example1_quotient_isQuasiregular F,
    example1_not_isRightQuasiregularAlgebra, example1_not_isQuasiregularAlgebra⟩

end Example1

/-! ### 2. Lemma 4: One-Sided Nilpotency Implies Opposite Quasiregularity -/

section Lemma4

private theorem neg_sum_principalPow_eq {A : Type*} [NonUnitalNonAssocRing A] (x : A) :
    ∀ m : ℕ,
      x + (-∑ k ∈ Finset.range m, principalPow x (k + 1)) =
        (-∑ k ∈ Finset.range m, principalPow x (k + 1)) * x + principalPow x (m + 1)
  | 0 => by simp [principalPow_one]
  | m + 1 => by
    let s := ∑ k ∈ Finset.range m, principalPow x (k + 1)
    let p := principalPow x (m + 1)
    have ih : x + -s = (-s) * x + p := neg_sum_principalPow_eq x m
    have hsucc : principalPow x (m + 1 + 1) = p * x :=
      principalPow_succ x (Nat.succ_le_succ m.zero_le)
    rw [Finset.sum_range_succ, hsucc]
    change x + -(s + p) = -(s + p) * x + p * x
    rw [neg_add, ← add_assoc, ih, add_mul, neg_mul p x]
    abel

/-- Every right-nilpotent algebra over a commutative ring is left quasiregular. -/
theorem lemma4_isLeftQuasiregular_of_isRightNilpotent {F A : Type*} [CommRing F]
    [NonUnitalNonAssocRing A] [Module F A] (h : IsRightNilpotent F A) :
    IsLeftQuasiregularAlgebra A := by
  rw [isLeftQuasiregularAlgebra_iff]
  intro x
  obtain ⟨n, hn1, hpow0⟩ := (isPrincipalNil_iff A).mp h.isPrincipalNil x
  rw [isLeftQuasiregularElem_iff]
  refine ⟨-∑ k ∈ Finset.range (n - 1), principalPow x (k + 1), ?_⟩
  have htel := neg_sum_principalPow_eq x (n - 1)
  rwa [Nat.sub_add_cancel hn1, hpow0, add_zero] at htel

private def leftPrincipalPow {A : Type*} [Zero A] [Mul A] (x : A) : ℕ → A
  | 0 => 0
  | 1 => x
  | k + 2 => x * leftPrincipalPow x (k + 1)

private theorem leftPrincipalPow_mem_leftPower {F A : Type*} [CommSemiring F]
    [NonUnitalNonAssocSemiring A] [Module F A] (x : A) :
    ∀ {k : ℕ}, 1 ≤ k → leftPrincipalPow x k ∈ leftPower F A k
  | 0, hk => absurd hk (by decide)
  | 1, _ => by
    rw [leftPower_one]
    exact Submodule.mem_top
  | k + 2, _ => by
    rw [leftPower_succ F A (Nat.succ_le_succ k.zero_le)]
    exact mul_mem_mulSubmodule Submodule.mem_top
      (leftPrincipalPow_mem_leftPower x (Nat.succ_le_succ k.zero_le))

private theorem neg_sum_leftPrincipalPow_eq {A : Type*} [NonUnitalNonAssocRing A] (x : A) :
    ∀ m : ℕ,
      x + (-∑ k ∈ Finset.range m, leftPrincipalPow x (k + 1)) =
        x * (-∑ k ∈ Finset.range m, leftPrincipalPow x (k + 1)) + leftPrincipalPow x (m + 1)
  | 0 => by simp [leftPrincipalPow]
  | m + 1 => by
    let s := ∑ k ∈ Finset.range m, leftPrincipalPow x (k + 1)
    let p := leftPrincipalPow x (m + 1)
    have ih : x + -s = x * (-s) + p := neg_sum_leftPrincipalPow_eq x m
    have hsucc : leftPrincipalPow x (m + 1 + 1) = x * p := rfl
    rw [Finset.sum_range_succ, hsucc]
    change x + -(s + p) = x * -(s + p) + x * p
    rw [neg_add, ← add_assoc, ih, mul_add, mul_neg x p]
    abel

/-- Every left-nilpotent algebra over a commutative ring is right quasiregular. -/
theorem lemma4_isRightQuasiregular_of_isLeftNilpotent {F A : Type*} [CommRing F]
    [NonUnitalNonAssocRing A] [Module F A] (h : IsLeftNilpotent F A) :
    IsRightQuasiregularAlgebra A := by
  obtain ⟨n, hn1, hn_bot⟩ := isLeftNilpotent_iff.mp h
  rw [isRightQuasiregularAlgebra_iff]
  intro x
  have hpow0 : leftPrincipalPow x n = 0 := by
    have hmem := leftPrincipalPow_mem_leftPower (F := F) x hn1
    rwa [hn_bot, Submodule.mem_bot] at hmem
  rw [isRightQuasiregularElem_iff]
  refine ⟨-∑ k ∈ Finset.range (n - 1), leftPrincipalPow x (k + 1), ?_⟩
  have htel := neg_sum_leftPrincipalPow_eq x (n - 1)
  rwa [Nat.sub_add_cancel hn1, hpow0, add_zero] at htel

/-- In any finite-dimensional left Novikov algebra over a field `F`, the Baer radical is left
quasiregular. -/
theorem isLeftQuasiregular_baerRadical_of_finiteDimensional {F A : Type*} [Field F]
    [LeftNovikovRing A] [LeftNovikovAlgebra F A] [FiniteDimensional F A] :
    IsLeftQuasiregularAlgebra ↥(baerRadical F A) := by
  rw [baerRadical_eq_solvableRadical_of_finiteDimensional]
  exact lemma4_isLeftQuasiregular_of_isRightNilpotent
    (isRightNilpotent_of_isSolvable (isSolvable_solvableRadical F A))

end Lemma4

/-! ### 3. Example 2: Prime-Characteristic Albert–Xu Novikov Algebras -/

section Example2

/-- The `p ^ n`-dimensional Albert–Xu left Novikov algebra `A_{p^n}(a, b)` over `F`. Equipped
canonically with `[LeftNovikovRing]` and `[LeftNovikovAlgebra F]` instances whenever
`[CommRing F]`, `[Fact p.Prime]`, and `[CharP F p]`. -/
abbrev Example2Alg (F : Type*) (p n : ℕ) (a b : F) :=
  LeftNovikovRing.AlbertXu F (p ^ n) a b

/-- Dimension formula `finrank_F A_{p^n}(a, b) = p ^ n`. -/
theorem example2_finrank (F : Type*) [CommRing F] [StrongRankCondition F] (p n : ℕ) (a b : F) :
    Module.finrank F (Example2Alg F p n a b) = p ^ n :=
  LeftNovikovRing.AlbertXu.finrank_eq (p ^ n) a b

/-- Basis multiplication `y_{-1} * y_{-1} = a • y_{p^n - 2}` in `Example2Alg`. -/
theorem example2_y_neg_one_mul_y_neg_one {F : Type*} [CommRing F] {p : ℕ} [hp : Fact p.Prime]
    (n : ℕ) (a b : F) :
    LeftNovikovRing.AlbertXu.y F (p ^ n) a b (-1) *
      LeftNovikovRing.AlbertXu.y F (p ^ n) a b (-1) =
        a • LeftNovikovRing.AlbertXu.y F (p ^ n) a b ((p ^ n : ℤ) - 2) :=
  LeftNovikovRing.AlbertXu.y_neg_one_mul_y_neg_one (Nat.one_le_pow n p hp.out.pos) a b

/-- Basis multiplication `y_{-1} * y_0 = y_{-1} + b • y_{p^n - 2}` in `Example2Alg` when `1 ≤ n`. -/
theorem example2_y_neg_one_mul_y_zero {F : Type*} [CommRing F] {p : ℕ} [hp : Fact p.Prime]
    {n : ℕ} (hn : 1 ≤ n) (a b : F) :
    LeftNovikovRing.AlbertXu.y F (p ^ n) a b (-1) *
      LeftNovikovRing.AlbertXu.y F (p ^ n) a b 0 =
        LeftNovikovRing.AlbertXu.y F (p ^ n) a b (-1) +
          b • LeftNovikovRing.AlbertXu.y F (p ^ n) a b ((p ^ n : ℤ) - 2) := by
  have hm : 2 ≤ p ^ n := le_trans hp.out.two_le (Nat.le_self_pow (by omega) p)
  exact LeftNovikovRing.AlbertXu.y_neg_one_mul_y_zero hm a b

/-- Basis multiplication `y_i * y_{-1} = 0` for `0 ≤ i` in `Example2Alg`. -/
theorem example2_y_mul_y_neg_one {F : Type*} [CommRing F] {p n : ℕ} {i : ℤ} (hi : 0 ≤ i)
    (a b : F) :
    LeftNovikovRing.AlbertXu.y F (p ^ n) a b i *
      LeftNovikovRing.AlbertXu.y F (p ^ n) a b (-1) = 0 :=
  LeftNovikovRing.AlbertXu.y_mul_y_neg_one hi a b

/-- Binomial basis multiplication `y_i * y_j = C(i + j + 1, j) • y_{i + j}` in `Example2Alg` for
`-1 ≤ i ≤ p^n - 2`, `0 ≤ j ≤ p^n - 2`, and `(i, j) ≠ (-1, 0)`. -/
theorem example2_y_mul_y_of_nonneg {F : Type*} [CommRing F] {p n : ℕ} {i j : ℤ}
    (hi1 : -1 ≤ i) (hi2 : i ≤ (p ^ n : ℤ) - 2) (hj1 : 0 ≤ j)
    (hj2 : j ≤ (p ^ n : ℤ) - 2) (hne : ¬ (i = -1 ∧ j = 0)) (a b : F) :
    LeftNovikovRing.AlbertXu.y F (p ^ n) a b i *
      LeftNovikovRing.AlbertXu.y F (p ^ n) a b j =
        ((i + j + 1).toNat.choose j.toNat : F) •
          LeftNovikovRing.AlbertXu.y F (p ^ n) a b (i + j) :=
  LeftNovikovRing.AlbertXu.y_mul_y_of_nonneg hi1 hi2 hj1 hj2 hne a b

/-- Truncation rule `y_k = 0` for `k > p^n - 2` in `Example2Alg`. -/
theorem example2_y_of_gt {F : Type*} [CommRing F] {p n : ℕ} (a b : F) {k : ℤ}
    (hk : (p ^ n : ℤ) - 2 < k) :
    LeftNovikovRing.AlbertXu.y F (p ^ n) a b k = 0 :=
  LeftNovikovRing.AlbertXu.y_of_le_add_one a b (by push_cast; omega)

/-- Simplicity of `Example2Alg` for odd prime characteristic `p > 2` and `1 ≤ n`. -/
theorem example2_isSimpleRing {F : Type*} [Field F] {p : ℕ} [Fact p.Prime] [CharP F p]
    (hp : 2 < p) {n : ℕ} (hn : 1 ≤ n) (a b : F) :
    IsSimpleRing (Example2Alg F p n a b) :=
  LeftNovikovRing.AlbertXu.isSimpleRing_of_two_lt_prime hp hn a b

/-- Whenever `3 ≤ p ^ n`, `Example2Alg` is not left quasiregular (`y_0` has no left quasiregular
inverse). -/
theorem example2_not_isLeftQuasiregular_of_three_le_pow {F : Type*} [CommRing F] [Nontrivial F]
    {p n : ℕ} (hq : 3 ≤ p ^ n) (a b : F) :
    ¬ IsLeftQuasiregularAlgebra (Example2Alg F p n a b) := by
  rw [isLeftQuasiregularAlgebra_iff]
  intro h
  exact LeftNovikovRing.AlbertXu.not_exists_add_eq_mul_y_zero hq a b
    (isLeftQuasiregularElem_iff.mp (h _))

/-- `Example2Alg` is not left quasiregular whenever `(1 ≤ n ∧ 2 < p)` or `(n = 0 ∧ a ≠ 0)`. -/
theorem example2_not_isLeftQuasiregular {F : Type*} [Field F] {p : ℕ}
    {n : ℕ} {a b : F} (h : (1 ≤ n ∧ 2 < p) ∨ (n = 0 ∧ a ≠ 0)) :
    ¬ IsLeftQuasiregularAlgebra (Example2Alg F p n a b) := by
  rcases h with ⟨hn, hp⟩ | ⟨rfl, ha⟩
  · have hq : 3 ≤ p ^ n := le_trans (by omega : 3 ≤ p) (Nat.le_self_pow (by omega) p)
    exact example2_not_isLeftQuasiregular_of_three_le_pow hq a b
  · rw [isLeftQuasiregularAlgebra_iff]
    intro hlqr
    exact LeftNovikovRing.AlbertXu.not_exists_add_eq_mul_rank_one ha b
      (isLeftQuasiregularElem_iff.mp (hlqr _))

end Example2

/-! ### 4. Theorem 4: Equivalence of Left Quasiregularity and Solvability -/

section Theorem4

private theorem isLeftQuasiregularAlgebra_ideal {F A : Type*} [CommRing F]
    [NonUnitalNonAssocRing A] [Module F A] (hA : IsLeftQuasiregularAlgebra A)
    (I : AlgIdeal F A) : IsLeftQuasiregularAlgebra ↥I := by
  rw [isLeftQuasiregularAlgebra_iff]
  intro x
  obtain ⟨y, hy⟩ := isLeftQuasiregularElem_iff.mp ((isLeftQuasiregularAlgebra_iff.mp hA) x.1)
  have hyI : y ∈ I := by
    have hsub : y * x.1 - x.1 ∈ I := sub_mem (I.mul_mem_left y x.2) x.2
    rwa [← hy, add_sub_cancel_left] at hsub
  exact isLeftQuasiregularElem_iff.mpr ⟨⟨y, hyI⟩, Subtype.ext hy⟩

private theorem isLeftQuasiregularAlgebra_of_surjective {F A B : Type*} [CommRing F]
    [NonUnitalNonAssocRing A] [Module F A] [NonUnitalNonAssocRing B] [Module F B]
    (f : A →ₙₐ[F] B) (hf : Function.Surjective f) (hA : IsLeftQuasiregularAlgebra A) :
    IsLeftQuasiregularAlgebra B := by
  rw [isLeftQuasiregularAlgebra_iff]
  intro b
  obtain ⟨x, rfl⟩ := hf b
  obtain ⟨y, hy⟩ := isLeftQuasiregularElem_iff.mp ((isLeftQuasiregularAlgebra_iff.mp hA) x)
  refine isLeftQuasiregularElem_iff.mpr ⟨f y, ?_⟩
  rw [← map_add, ← map_mul, hy]

private theorem isSolvable_of_isLeftQuasiregular_of_no_simple {F : Type u} [Field F]
    (hNoSimple : ∀ (B : Type v) [LeftNovikovRing B] [LeftNovikovAlgebra F B]
      [FiniteDimensional F B] [IsSimpleRing B],
      (∃ x y : B, x * y ≠ 0) → ¬ IsLeftQuasiregularAlgebra B) :
    ∀ (d : ℕ) (A : Type v) [LeftNovikovRing A] [LeftNovikovAlgebra F A] [FiniteDimensional F A],
      Module.finrank F A = d → IsLeftQuasiregularAlgebra A → IsSolvable F A := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro A _ _ _ hd hA
    by_cases hmul : ∃ x y : A, x * y ≠ 0
    · by_cases hprop : ∃ I : AlgIdeal F A, I ≠ ⊥ ∧ I ≠ ⊤
      · rcases hprop with ⟨I, hIbot, hItop⟩
        have hIsub_ne_top : I.toSubmodule ≠ ⊤ := fun h ↦ hItop <| by
          ext x
          exact ⟨fun _ ↦ AlgIdeal.mem_top x,
            fun _ ↦ AlgIdeal.mem_toSubmodule.mp (h ▸ Submodule.mem_top)⟩
        have hlt_I : Module.finrank F ↥I < d := by
          rw [← hd]
          exact Submodule.finrank_lt hIsub_ne_top
        obtain ⟨x, hxI, hx0⟩ := (AlgIdeal.ne_bot_iff I).mp hIbot
        have _ : Nontrivial ↥I.toSubmodule :=
          ⟨⟨⟨x, hxI⟩, ⟨0, I.toSubmodule.zero_mem⟩, fun h ↦ hx0 (congrArg Subtype.val h)⟩⟩
        have hpos_I : 0 < Module.finrank F ↥I.toSubmodule := Module.finrank_pos
        have hsum_Q : Module.finrank F (A ⧸ I) + Module.finrank F ↥I.toSubmodule = d := by
          rw [← hd]
          exact Submodule.finrank_quotient_add_finrank I.toSubmodule
        have hlt_Q : Module.finrank F (A ⧸ I) < d := by omega
        have hsolv_I : IsSolvable F ↥I :=
          ih (Module.finrank F ↥I) hlt_I ↥I rfl (isLeftQuasiregularAlgebra_ideal hA I)
        have hsolv_Q : IsSolvable F (A ⧸ I) :=
          ih (Module.finrank F (A ⧸ I)) hlt_Q (A ⧸ I) rfl
            (isLeftQuasiregularAlgebra_of_surjective (AlgIdeal.Quotient.mk I)
              (AlgIdeal.Quotient.mk_surjective I) hA)
        exact isSolvable_of_ideal_and_quotient hsolv_I hsolv_Q
      · have hsimp_ideals : ∀ I : AlgIdeal F A, I = ⊥ ∨ I = ⊤ := fun I ↦ by
          by_contra hnot
          exact hprop ⟨I, fun hb ↦ hnot (Or.inl hb), fun ht ↦ hnot (Or.inr ht)⟩
        have hSimpleAlg : NonAssocAlgebra.IsSimple F A :=
          AlgIdeal.isSimple_iff_algIdeal.mpr ⟨hmul, hsimp_ideals⟩
        have _ : IsSimpleRing A :=
          (AlgIdeal.isSimple_iff_isSimpleRing_and_nonZeroMul.mp hSimpleAlg).1
        exact False.elim (hNoSimple A hmul hA)
    · push Not at hmul
      refine ⟨1, ?_⟩
      rw [derivedSeries_one, squareSubmodule_def, mulSubmodule_def, Submodule.span_eq_bot]
      rintro _ ⟨x, _, y, _, rfl⟩
      exact hmul x y

/-- Over a field `F` of characteristic zero, a finite-dimensional left Novikov `F`-algebra is left
quasiregular if and only if it is solvable. -/
theorem theorem4_isLeftQuasiregular_iff_isSolvable_charZero {F A : Type*} [Field F] [CharZero F]
    [LeftNovikovRing A] [LeftNovikovAlgebra F A] [FiniteDimensional F A] :
    IsLeftQuasiregularAlgebra A ↔ IsSolvable F A := by
  refine ⟨fun hA ↦ ?_,
    fun hS ↦ lemma4_isLeftQuasiregular_of_isRightNilpotent (isRightNilpotent_of_isSolvable hS)⟩
  refine isSolvable_of_isLeftQuasiregular_of_no_simple (F := F)
    (fun B _ _ _ _ hmul hB ↦ ?_) (Module.finrank F A) A rfl hA
  obtain ⟨e, he⟩ := LeftNovikovRing.zelmanov_simple_exists_left_id (F := F) hmul
  obtain ⟨y, hy⟩ := isLeftQuasiregularElem_iff.mp ((isLeftQuasiregularAlgebra_iff.mp hB) e)
  rw [LeftNovikovRing.mul_right_id_of_left_id he y] at hy
  have he0 : e = 0 := add_eq_right.mp hy
  obtain ⟨x, z, hxz⟩ := hmul
  exact hxz (by rw [← he x, he0, zero_mul, zero_mul])

/-- Over an algebraically closed field `F` (in arbitrary characteristic), a finite-dimensional
left Novikov `F`-algebra is left quasiregular if and only if it is solvable. -/
theorem theorem4_isLeftQuasiregular_iff_isSolvable_algClosed_charP {F A : Type*} [Field F]
    [IsAlgClosed F] [LeftNovikovRing A] [LeftNovikovAlgebra F A] [FiniteDimensional F A] :
    IsLeftQuasiregularAlgebra A ↔ IsSolvable F A := by
  refine ⟨fun hA ↦ ?_,
    fun hS ↦ lemma4_isLeftQuasiregular_of_isRightNilpotent (isRightNilpotent_of_isSolvable hS)⟩
  refine isSolvable_of_isLeftQuasiregular_of_no_simple (F := F)
    (fun B _ _ _ _ hmul hB ↦ ?_) (Module.finrank F A) A rfl hA
  exact LeftNovikovRing.not_forall_exists_add_eq_mul_of_isSimpleRing (F := F) hmul
    fun y ↦ isLeftQuasiregularElem_iff.mp ((isLeftQuasiregularAlgebra_iff.mp hB) y)

/-- Over a field `F` that is either of characteristic zero or algebraically closed (in particular,
any algebraically closed field of odd prime characteristic `p > 2`), a finite-dimensional left
Novikov `F`-algebra is left quasiregular if and only if it is solvable. -/
theorem theorem4_isLeftQuasiregular_iff_isSolvable {F A : Type*} [Field F] [LeftNovikovRing A]
    [LeftNovikovAlgebra F A] [FiniteDimensional F A] (hF : CharZero F ∨ IsAlgClosed F) :
    IsLeftQuasiregularAlgebra A ↔ IsSolvable F A := by
  rcases hF with h0 | halg
  · exact theorem4_isLeftQuasiregular_iff_isSolvable_charZero
  · exact theorem4_isLeftQuasiregular_iff_isSolvable_algClosed_charP

/-- Over a field `F` that is either of characteristic zero or algebraically closed, the Baer radical
`baerRadical F A` of any finite-dimensional left Novikov `F`-algebra `A` is the largest left
quasiregular two-sided ideal of `A` and coincides with the supremum of all left quasiregular
two-sided ideals of `A`. -/
theorem baerRadical_eq_sSup_leftQuasiregular_ideals {F A : Type*} [Field F] [LeftNovikovRing A]
    [LeftNovikovAlgebra F A] [FiniteDimensional F A] (hF : CharZero F ∨ IsAlgClosed F) :
    IsLeftQuasiregularAlgebra ↥(baerRadical F A) ∧
      (∀ I : AlgIdeal F A, IsLeftQuasiregularAlgebra ↥I → I ≤ baerRadical F A) ∧
      baerRadical F A = sSup {I : AlgIdeal F A | IsLeftQuasiregularAlgebra ↥I} := by
  have hbaer : IsLeftQuasiregularAlgebra ↥(baerRadical F A) :=
    isLeftQuasiregular_baerRadical_of_finiteDimensional
  have hmax : ∀ I : AlgIdeal F A, IsLeftQuasiregularAlgebra ↥I → I ≤ baerRadical F A :=
    fun I hI ↦ by
      rw [baerRadical_eq_solvableRadical_of_finiteDimensional, solvableRadical_def]
      have hmem : I ∈ {J : AlgIdeal F A | IsSolvable F ↥J} := by
        rcases hF with hchar0 | halg
        · exact (theorem4_isLeftQuasiregular_iff_isSolvable_charZero (F := F) (A := ↥I)).mp hI
        · exact
            (theorem4_isLeftQuasiregular_iff_isSolvable_algClosed_charP (F := F) (A := ↥I)).mp hI
      exact le_sSup hmem
  exact ⟨hbaer, hmax, le_antisymm (le_sSup (a := baerRadical F A) hbaer) (sSup_le hmax)⟩

end Theorem4

/-! ### 5. Joint Non-Vacuity Witnesses -/

section NonVacuity

local instance instFactPrimeThreeNonVacuity : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- **Joint non-vacuity on `Example1Alg ℚ`**: `Example1Alg ℚ` is a two-dimensional, noncommutative,
non-associative, solvable, left quasiregular left Novikov `ℚ`-algebra that is not right
quasiregular, with `baerRadical ℚ (Example1Alg ℚ) = solvableRadical ℚ (Example1Alg ℚ) = ⊤`. -/
theorem nonvacuity_example1_rational :
    Module.finrank ℚ (Example1Alg ℚ) = 2 ∧
      (∃ x y : Example1Alg ℚ, x * y ≠ y * x) ∧
      ¬ IsAssociativeAlgebra (Example1Alg ℚ) ∧
      IsSolvable ℚ (Example1Alg ℚ) ∧
      IsLeftQuasiregularAlgebra (Example1Alg ℚ) ∧
      ¬ IsRightQuasiregularAlgebra (Example1Alg ℚ) ∧
      baerRadical ℚ (Example1Alg ℚ) = ⊤ ∧
      solvableRadical ℚ (Example1Alg ℚ) = ⊤ := by
  have _ : FiniteDimensional ℚ (Example1Alg ℚ) :=
    Module.Finite.of_basis (example1Matrix ℚ).stdBasis
  have hsolv : IsSolvable ℚ (Example1Alg ℚ) := example1_isSolvable ℚ
  have hsrad : solvableRadical ℚ (Example1Alg ℚ) = ⊤ := example1_solvableRadical_eq_top ℚ
  exact ⟨finrank_example1Alg ℚ, ⟨ex1A ℚ, ex1B ℚ, ex1A_mul_ex1B_ne_mul⟩,
    example1_not_isAssociativeAlgebra, hsolv,
    (theorem4_isLeftQuasiregular_iff_isSolvable_charZero (F := ℚ)).mpr hsolv,
    example1_not_isRightQuasiregularAlgebra,
    (baerRadical_eq_solvableRadical_of_finiteDimensional ℚ (Example1Alg ℚ)).trans hsrad, hsrad⟩

/-- **Joint non-vacuity on `LeftNovikovRing.AlbertXu (ZMod 3) (3 ^ 1) 0 0`**: over `ZMod 3`
(`(2 : ZMod 3) ≠ 0`), the three-dimensional Albert–Xu left Novikov algebra is simple,
non-associative, subdirectly irreducible with idempotent heart (`InClassB`), satisfies Theorem 1 and
Corollary 1, is not left quasiregular, and has trivial Baer and solvable radicals. -/
theorem nonvacuity_albertXu_prime :
    let B := LeftNovikovRing.AlbertXu (ZMod 3) (3 ^ 1) 0 0
    Module.finrank (ZMod 3) B = 3 ∧
      IsSimpleRing B ∧
      ¬ IsAssociativeAlgebra B ∧
      InClassB (ZMod 3) B ∧
      (∀ I : AlgIdeal (ZMod 3) B, I ≠ ⊥ → IsPrimeAlgebra (ZMod 3) ↥I ∧ ¬ IsAssociativeAlgebra ↥I) ∧
      (NonAssocAlgebra.IsSimple (ZMod 3) ↥(heart (ZMod 3) B) ∧
        IsSimpleRing ↥(heart (ZMod 3) B) ∧
        ¬ IsAssociativeAlgebra ↥(heart (ZMod 3) B)) ∧
      ¬ IsLeftQuasiregularAlgebra B ∧
      baerRadical (ZMod 3) B = ⊥ ∧
      solvableRadical (ZMod 3) B = ⊥ := by
  let B := LeftNovikovRing.AlbertXu (ZMod 3) (3 ^ 1) 0 0
  have hchar : (2 : ZMod 3) ≠ 0 := by decide
  have hfin : Module.finrank (ZMod 3) B = 3 := example2_finrank (ZMod 3) 3 1 0 0
  have hSR : IsSimpleRing B := example2_isSimpleRing (by decide : 2 < 3) (le_refl 1) 0 0
  have hNA : ¬ IsAssociativeAlgebra B := by
    rw [isAssociativeAlgebra_iff]
    push Not
    exact LeftNovikovRing.AlbertXu.exists_mul_assoc_ne (by decide : 3 ≤ 3 ^ 1) 0 0
  let b0 : B := LeftNovikovRing.AlbertXu.basis (ZMod 3) (3 ^ 1) 0 0 ⟨0, by decide⟩
  let b1 : B := LeftNovikovRing.AlbertXu.basis (ZMod 3) (3 ^ 1) 0 0 ⟨1, by decide⟩
  have hb01 : b0 * b1 = b0 := by
    simpa [b0, b1] using LeftNovikovRing.AlbertXu.basis_zero_mul_basis_one
      (R := ZMod 3) (m := 3 ^ 1) (a := 0) (b := 0) (by decide : 2 ≤ 3 ^ 1)
  have hb0_ne : b0 ≠ 0 := LeftNovikovRing.AlbertXu.basis_ne_zero ⟨0, by decide⟩
  have hmul : ∃ x y : B, x * y ≠ 0 := ⟨b0, b1, hb01.symm ▸ hb0_ne⟩
  have hSimpAlg : NonAssocAlgebra.IsSimple (ZMod 3) B :=
    AlgIdeal.isSimple_iff_isSimpleRing_and_nonZeroMul.mpr ⟨hSR, hmul⟩
  have hsimp_ideals : ∀ I : AlgIdeal (ZMod 3) B, I = ⊥ ∨ I = ⊤ :=
    (AlgIdeal.isSimple_iff_algIdeal.mp hSimpAlg).2
  have htop_ne : (⊤ : AlgIdeal (ZMod 3) B) ≠ ⊥ := by
    rw [AlgIdeal.ne_bot_iff]
    exact ⟨b0, AlgIdeal.mem_top b0, hb0_ne⟩
  have hheart : heart (ZMod 3) B = ⊤ :=
    le_antisymm le_top (le_heart_iff.mpr fun I hI ↦ ((hsimp_ideals I).resolve_left hI).symm.le)
  have htop_sq_ne : (⊤ : AlgIdeal (ZMod 3) B) * ⊤ ≠ ⊥ := by
    rw [ne_eq, AlgIdeal.mul_eq_bot_iff]
    push Not
    exact ⟨b0, AlgIdeal.mem_top b0, b1, AlgIdeal.mem_top b1, hb01.symm ▸ hb0_ne⟩
  have hB_class : InClassB (ZMod 3) B := by
    rw [inClassB_iff, hasIdempotentHeart_iff, isSubdirectlyIrreducible_iff, hheart]
    exact ⟨htop_ne, (hsimp_ideals (⊤ * ⊤)).resolve_left htop_sq_ne⟩
  have hPrime : IsPrimeAlgebra (ZMod 3) B := (inClassB_iff.mp hB_class).isPrimeAlgebra
  have hsrad_bot : solvableRadical (ZMod 3) B = ⊥ := by
    rcases hsimp_ideals (solvableRadical (ZMod 3) B) with h0 | h1
    · exact h0
    · exfalso
      have hsolv_top : IsSolvable (ZMod 3) ↥(⊤ : AlgIdeal (ZMod 3) B) :=
        h1 ▸ isSolvable_solvableRadical (ZMod 3) B
      let eTop : ↥(⊤ : AlgIdeal (ZMod 3) B) ≃ₙₐ[ZMod 3] B :=
        { toFun := Subtype.val
          invFun := fun x ↦ ⟨x, AlgIdeal.mem_top x⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_mul' := fun _ _ ↦ rfl
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      have hsolv_B : IsSolvable (ZMod 3) B := (isSolvable_congr eTop).mp hsolv_top
      have hlqr_B : IsLeftQuasiregularAlgebra B :=
        lemma4_isLeftQuasiregular_of_isRightNilpotent (isRightNilpotent_of_isSolvable hsolv_B)
      exact example2_not_isLeftQuasiregular_of_three_le_pow (by decide : 3 ≤ 3 ^ 1) 0 0 hlqr_B
  exact ⟨hfin, hSR, hNA, hB_class,
    fun I hI ↦ theorem1_prime_nonassociative_ideal hchar hPrime hNA hI,
    corollary1_heart_simple_nonassociative hchar hB_class hNA,
    example2_not_isLeftQuasiregular_of_three_le_pow (by decide : 3 ≤ 3 ^ 1) 0 0,
    (baerRadical_eq_solvableRadical_of_finiteDimensional (ZMod 3) B).trans hsrad_bot, hsrad_bot⟩

end NonVacuity

end Papers.arxiv_2212_13358
