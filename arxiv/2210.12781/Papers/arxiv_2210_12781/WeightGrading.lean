module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bakhyt Aitzhanova, Ualbai Umirbaev,
   "Automorphisms of affine Veronese surfaces", arXiv:2210.12781,
   https://arxiv.org/abs/2210.12781. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_12781.CoordinateRing
public import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.PlaneRentschler

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Triangular Derivations and Weight Grading on K[x, y]

This module formalizes the definitions and positive-weight structure results from Section 5 of
Bakhyt Aitzhanova and Ualbai Umirbaev, "Automorphisms of affine Veronese surfaces"
(`arXiv:2210.12781`).

## Main declarations

- `Papers.«arxiv-2210.12781».IsTriangularPlaneDerivation`,
  `Papers.«arxiv-2210.12781».IsTriangulablePlaneDerivation`: triangular and triangulable
  `K`-derivations of `K[X_0, X_1]`, together with local nilpotency
  (`IsTriangularPlaneDerivation.isLocallyNilpotent`,
  `IsTriangulablePlaneDerivation.isLocallyNilpotent`).
- `Papers.«arxiv-2210.12781».weightDeg`, `Papers.«arxiv-2210.12781».weightPiece`,
  `Papers.«arxiv-2210.12781».weightHomogComponent`: integer weight grading `w = (w_1, w_2)` on
  `K[X_0, X_1]`.
- `Papers.«arxiv-2210.12781».derivationSupp`, `Papers.«arxiv-2210.12781».weightHomogDerivation`,
  `Papers.«arxiv-2210.12781».weightSupport`, `Papers.«arxiv-2210.12781».weightDegDerivation`,
  `Papers.«arxiv-2210.12781».isLocallyNilpotent_top_weightHomogDerivation`: strength support,
  `w`-homogeneous components, `w`-degree of derivations of `K[X_0, X_1]`, and preservation of
  local nilpotency by the highest `w`-homogeneous component.
- `Papers.«arxiv-2210.12781».posWeight_homog_lnd_structure`: structural normal form for a
  nonzero `w`-homogeneous locally nilpotent derivation with positive weights `w_1, w_2 > 0`.

## Source correspondence

- Section 5 (triangular derivations, weight decompositions, and positive-weight locally nilpotent
  derivations): `IsTriangularPlaneDerivation`, `IsTriangulablePlaneDerivation`, `weightDeg`,
  `weightPiece`, `weightHomogComponent`, `derivationSupp`, `weightHomogDerivation`,
  `weightSupport`, `weightDegDerivation`, `isLocallyNilpotent_top_weightHomogDerivation`,
  `posWeight_homog_lnd_structure`.
-/

@[expose] public section

namespace Papers.arxiv_2210_12781

open MvPolynomial

open scoped Polynomial

private abbrev PlaneDer (K : Type*) [Field K] :=
  Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)

/-! ### Triangular and triangulable derivations of K[X_0, X_1] -/

section TriangularPlaneDerivations

/-- A `K`-derivation `D` of `K[X_0, X_1]` is *triangular* if `D(X_0) = f(X_1)` for some
`f : K[X]` and `D(X_1) = C α` for some `α : K`. -/
def IsTriangularPlaneDerivation {K : Type*} [Field K]
    (D : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)) : Prop :=
  (∃ f : K[X], D (X 0) = Polynomial.aeval (X 1) f) ∧ (∃ α : K, D (X 1) = C α)

@[simp, grind =]
theorem isTriangularPlaneDerivation_iff {K : Type*} [Field K]
    (D : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)) :
    IsTriangularPlaneDerivation D ↔
      (∃ f : K[X], D (X 0) = Polynomial.aeval (X 1) f) ∧ (∃ α : K, D (X 1) = C α) := Iff.rfl

/-- A `K`-derivation `D` of `K[X_0, X_1]` is *triangulable* if `D.conjAlgEquiv α.symm` is
triangular for some `K`-algebra automorphism `α` of `K[X_0, X_1]`. -/
def IsTriangulablePlaneDerivation {K : Type*} [Field K]
    (D : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)) : Prop :=
  ∃ α : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K,
    IsTriangularPlaneDerivation (D.conjAlgEquiv α.symm)

@[simp, grind =]
theorem isTriangulablePlaneDerivation_iff {K : Type*} [Field K]
    (D : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)) :
    IsTriangulablePlaneDerivation D ↔
      ∃ α : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K,
        IsTriangularPlaneDerivation (D.conjAlgEquiv α.symm) := Iff.rfl

private lemma iterate_aeval_X_one_eq_zero {K : Type*} [Field K] {D : PlaneDer K} {α : K}
    (hX1 : D (X 1) = C α) :
    ∀ d : ℕ, ∀ f : K[X], f.natDegree ≤ d →
      (⇑D)^[d + 1] (Polynomial.aeval (X (1 : Fin 2)) f) = 0 := by
  intro d; induction d with
  | zero =>
    intro f hf; rw [Polynomial.eq_C_of_natDegree_le_zero hf, Polynomial.aeval_C, algebraMap_eq]
    simp
  | succ d ih =>
    intro f hf
    rw [Function.iterate_succ_apply, Derivation.map_aeval, hX1, smul_eq_mul, mul_comm _ (C α),
      show C α * Polynomial.aeval (X (1 : Fin 2)) (Polynomial.derivative f) =
        Polynomial.aeval (X (1 : Fin 2)) (Polynomial.C α * Polynomial.derivative f) by
        simp [algebraMap_eq]]
    exact ih _ (le_trans (Polynomial.natDegree_C_mul_le α _)
      (by have := Polynomial.natDegree_derivative_le f; omega))

/-- Every triangular derivation of `K[X_0, X_1]` is locally nilpotent. -/
theorem IsTriangularPlaneDerivation.isLocallyNilpotent {K : Type*} [Field K]
    {D : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)}
    (hD : IsTriangularPlaneDerivation D) : D.IsLocallyNilpotent := by
  rcases hD with ⟨⟨f, hf⟩, ⟨α, hα⟩⟩
  rw [MvPolynomial.isLocallyNilpotent_iff_forall_X]; intro i; fin_cases i
  · dsimp; exact ⟨f.natDegree + 2, by
      rw [Function.iterate_succ_apply, hf]
      exact iterate_aeval_X_one_eq_zero hα f.natDegree f le_rfl⟩
  · dsimp; exact ⟨2, by rw [Function.iterate_succ_apply, Function.iterate_one, hα,
      ← algebraMap_eq, D.map_algebraMap]⟩

/-- Every triangulable derivation of `K[X_0, X_1]` is locally nilpotent. -/
theorem IsTriangulablePlaneDerivation.isLocallyNilpotent {K : Type*} [Field K]
    {D : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)}
    (hD : IsTriangulablePlaneDerivation D) : D.IsLocallyNilpotent := by
  rcases hD with ⟨α, htri⟩
  exact (D.isLocallyNilpotent_conjAlgEquiv_iff α.symm).mp htri.isLocallyNilpotent

end TriangularPlaneDerivations

/-! ### Weight grading, derivation strength, and w-homogeneous decomposition -/

section WeightDecomposition

/-- The `w`-degree `(d 0 : ℤ) * w.1 + (d 1 : ℤ) * w.2` of a bivariate exponent `d : Fin 2 →₀ ℕ`. -/
def weightDeg (w : ℤ × ℤ) (d : Fin 2 →₀ ℕ) : ℤ := (d 0 : ℤ) * w.1 + (d 1 : ℤ) * w.2

theorem weightDeg_def (w : ℤ × ℤ) (d : Fin 2 →₀ ℕ) :
    weightDeg w d = (d 0 : ℤ) * w.1 + (d 1 : ℤ) * w.2 := rfl

@[simp] theorem weightDeg_zero (w : ℤ × ℤ) : weightDeg w 0 = 0 := by simp [weightDeg]
@[simp] theorem weightDeg_add (w : ℤ × ℤ) (d₁ d₂ : Fin 2 →₀ ℕ) :
    weightDeg w (d₁ + d₂) = weightDeg w d₁ + weightDeg w d₂ := by
  simp only [weightDeg, Finsupp.coe_add, Pi.add_apply, Nat.cast_add]; ring
theorem weightDeg_single_zero (w : ℤ × ℤ) (a : ℕ) :
    weightDeg w (Finsupp.single 0 a) = (a : ℤ) * w.1 := by simp [weightDeg]
theorem weightDeg_single_one (w : ℤ × ℤ) (b : ℕ) :
    weightDeg w (Finsupp.single 1 b) = (b : ℤ) * w.2 := by simp [weightDeg]

/-- Coordinate weight `w.1` for `i = 0` and `w.2` for `i = 1`. -/
def coordWeight (w : ℤ × ℤ) (i : Fin 2) : ℤ := if i = 0 then w.1 else w.2

/-- Definitional unfolding of `coordWeight`. -/
theorem coordWeight_def (w : ℤ × ℤ) (i : Fin 2) :
    coordWeight w i = if i = 0 then w.1 else w.2 := rfl

@[simp] theorem coordWeight_zero (w : ℤ × ℤ) : coordWeight w 0 = w.1 := rfl
@[simp] theorem coordWeight_one (w : ℤ × ℤ) : coordWeight w 1 = w.2 := rfl

@[simp] theorem weightDeg_single (w : ℤ × ℤ) (i : Fin 2) (a : ℕ) :
    weightDeg w (Finsupp.single i a) = (a : ℤ) * coordWeight w i := by
  fin_cases i <;> simp [coordWeight, weightDeg_single_zero, weightDeg_single_one]

/-- The `w`-homogeneous subspace `W_p ⊆ K[X_0, X_1]` of `w`-degree `p : ℤ`. -/
def weightPiece (w : ℤ × ℤ) (K : Type*) [Field K] (p : ℤ) :
    Submodule K (MvPolynomial (Fin 2) K) where
  carrier := { f | ∀ d ∈ f.support, weightDeg w d = p }
  zero_mem' d hd := by simp at hd
  add_mem' {f g} hf hg d hd := by
    classical
    rcases Finset.mem_union.mp (support_add hd) with h | h <;> [exact hf d h; exact hg d h]
  smul_mem' c {f} hf d hd := hf d (support_smul hd)

@[simp, grind =]
theorem mem_weightPiece_iff (w : ℤ × ℤ) (K : Type*) [Field K] (p : ℤ)
    (f : MvPolynomial (Fin 2) K) :
    f ∈ weightPiece w K p ↔ ∀ d ∈ f.support, weightDeg w d = p := Iff.rfl

theorem weightPiece_mul (w : ℤ × ℤ) (K : Type*) [Field K] (p q : ℤ)
    {f g : MvPolynomial (Fin 2) K} (hf : f ∈ weightPiece w K p) (hg : g ∈ weightPiece w K q) :
    f * g ∈ weightPiece w K (p + q) := by
  classical
  intro d hd; rcases Finset.mem_add.mp (support_mul f g hd) with ⟨d₁, hd₁, d₂, hd₂, rfl⟩
  rw [weightDeg_add, hf d₁ hd₁, hg d₂ hd₂]

theorem C_mem_weightPiece_zero (w : ℤ × ℤ) (K : Type*) [Field K] (c : K) :
    (C c : MvPolynomial (Fin 2) K) ∈ weightPiece w K 0 := by
  classical
  intro d hd; rw [C_apply, support_monomial] at hd
  split_ifs at hd <;> [simp at hd; rw [Finset.mem_singleton.mp hd, weightDeg_zero]]

theorem X_mem_weightPiece (w : ℤ × ℤ) (K : Type*) [Field K] (i : Fin 2) :
    (X i : MvPolynomial (Fin 2) K) ∈ weightPiece w K (coordWeight w i) := by
  classical
  intro d hd; rw [X, support_monomial] at hd
  simp only [one_ne_zero, ↓reduceIte, Finset.mem_singleton] at hd
  rw [hd, weightDeg_single, Nat.cast_one, one_mul]

private lemma coeff_add_single_ne_zero {K : Type*} [Field K] {f : MvPolynomial (Fin 2) K}
    {i : Fin 2} {d : Fin 2 →₀ ℕ} (hd : d ∈ (pderiv i f).support) :
    f.coeff (d + Finsupp.single i 1) ≠ 0 := by
  rw [mem_support_iff, coeff_pderiv] at hd; exact left_ne_zero_of_mul hd

private lemma pderiv_maps_weightPiece (w : ℤ × ℤ) (K : Type*) [Field K] (i : Fin 2) (p : ℤ)
    {f : MvPolynomial (Fin 2) K} (hf : f ∈ weightPiece w K p) :
    pderiv i f ∈ weightPiece w K (p - coordWeight w i) := by
  classical
  intro d hd
  have hdeg := hf (d + Finsupp.single i 1) (mem_support_iff.mpr (coeff_add_single_ne_zero hd))
  rw [weightDeg_add, weightDeg_single, Nat.cast_one, one_mul] at hdeg; omega

/-- The `w`-homogeneous component of `f ∈ K[X_0, X_1]` of `w`-degree `p : ℤ`. -/
noncomputable def weightHomogComponent (w : ℤ × ℤ) {K : Type*} [Field K] (p : ℤ)
    (f : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K :=
  let _ := Classical.decEq (Fin 2 →₀ ℕ)
  ∑ d ∈ f.support.filter (fun d ↦ weightDeg w d = p), monomial d (f.coeff d)

@[simp]
theorem weightHomogComponent_zero (w : ℤ × ℤ) {K : Type*} [Field K] (p : ℤ) :
    weightHomogComponent w p (0 : MvPolynomial (Fin 2) K) = 0 := by
  simp [weightHomogComponent]

@[simp]
theorem coeff_weightHomogComponent (w : ℤ × ℤ) {K : Type*} [Field K] (p : ℤ)
    (f : MvPolynomial (Fin 2) K) (d : Fin 2 →₀ ℕ) :
    (weightHomogComponent w p f).coeff d = if weightDeg w d = p then f.coeff d else 0 := by
  classical
  unfold weightHomogComponent; rw [coeff_sum]; simp_rw [coeff_monomial]
  by_cases h : weightDeg w d = p
  · simp only [h, ↓reduceIte]; by_cases hd : d ∈ f.support
    · rw [Finset.sum_eq_single d] <;> simp_all
    · have hf0 : f.coeff d = 0 := notMem_support_iff.mp hd; rw [hf0]
      exact Finset.sum_eq_zero fun e _ ↦ by by_cases hed : e = d <;> simp [hed, hf0]
  · simp only [h, ↓reduceIte]; exact Finset.sum_eq_zero fun e he ↦ by
      by_cases hed : e = d <;> [subst hed; simp [hed]]
      exact absurd (Finset.mem_filter.mp he).2 h

theorem weightHomogComponent_mem_weightPiece (w : ℤ × ℤ) {K : Type*} [Field K] (p : ℤ)
    (f : MvPolynomial (Fin 2) K) : weightHomogComponent w p f ∈ weightPiece w K p := by
  intro d hd; rw [mem_support_iff, coeff_weightHomogComponent] at hd
  by_contra hne; simp [hne] at hd

theorem weightHomogComponent_eq_self_of_mem (w : ℤ × ℤ) {K : Type*} [Field K] {p : ℤ}
    {f : MvPolynomial (Fin 2) K} (hf : f ∈ weightPiece w K p) : weightHomogComponent w p f = f := by
  ext d; rw [coeff_weightHomogComponent]
  split_ifs with h <;> [rfl; exact (notMem_support_iff.mp fun hd ↦ h (hf d hd)).symm]

theorem weightHomogComponent_eq_zero_of_forall_ne (w : ℤ × ℤ) {K : Type*} [Field K] (p : ℤ)
    {f : MvPolynomial (Fin 2) K} (hf : ∀ d ∈ f.support, weightDeg w d ≠ p) :
    weightHomogComponent w p f = 0 := by
  ext d; rw [coeff_weightHomogComponent, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  split_ifs with h <;> [exact notMem_support_iff.mp fun hd ↦ hf d hd h; rfl]

theorem weightHomogComponent_ne_zero_of_mem (w : ℤ × ℤ) {K : Type*} [Field K]
    {f : MvPolynomial (Fin 2) K} {d : Fin 2 →₀ ℕ} (hd : d ∈ f.support) :
    weightHomogComponent w (weightDeg w d) f ≠ 0 := fun h0 ↦ by
  have hc := congr_arg (fun p : MvPolynomial (Fin 2) K ↦ p.coeff d) h0
  rw [coeff_weightHomogComponent, ite_eq_left rfl, AddMonoidAlgebra.coeff_zero,
    Finsupp.zero_apply] at hc; exact (mem_support_iff.mp hd) hc

/-- The strength support `supp D ⊆ ℤ × ℤ` of a `K`-derivation `D` of `K[X_0, X_1]`. -/
def derivationSupp {K : Type*} [Field K]
    (D : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)) : Set (ℤ × ℤ) :=
  { st : ℤ × ℤ |
    (∃ a b : ℕ, st = ((a : ℤ) - 1, (b : ℤ)) ∧
      (D (X 0)).coeff (Finsupp.single 0 a + Finsupp.single 1 b) ≠ 0) ∨
    (∃ a b : ℕ, st = ((a : ℤ), (b : ℤ) - 1) ∧
      (D (X 1)).coeff (Finsupp.single 0 a + Finsupp.single 1 b) ≠ 0) }

theorem mem_derivationSupp_iff {K : Type*} [Field K]
    (D : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)) (st : ℤ × ℤ) :
    st ∈ derivationSupp D ↔
      (∃ a b : ℕ, st = ((a : ℤ) - 1, (b : ℤ)) ∧
        (D (X 0)).coeff (Finsupp.single 0 a + Finsupp.single 1 b) ≠ 0) ∨
      (∃ a b : ℕ, st = ((a : ℤ), (b : ℤ) - 1) ∧
        (D (X 1)).coeff (Finsupp.single 0 a + Finsupp.single 1 b) ≠ 0) := Iff.rfl

theorem fin2_finsupp_eq_add (d : Fin 2 →₀ ℕ) :
    d = Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) := by ext i; fin_cases i <;> simp

theorem fin2_monomial_eq (K : Type*) [Field K] (d : Fin 2 →₀ ℕ) (c : K) :
    monomial d c = C c * (X 0 ^ d 0 * X 1 ^ d 1) := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul,
    ← fin2_finsupp_eq_add d, C_mul_monomial, mul_one]

/-- The strength support `derivationSupp D` of any `K`-derivation `D` of `K[X_0, X_1]` is
finite. -/
theorem derivationSupp_finite {K : Type*} [Field K]
    (D : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)) :
    (derivationSupp D).Finite := by
  classical
  let s₀ := (D (X 0)).support.image (fun d : Fin 2 →₀ ℕ ↦ ((d 0 : ℤ) - 1, (d 1 : ℤ)))
  let s₁ := (D (X 1)).support.image (fun d : Fin 2 →₀ ℕ ↦ ((d 0 : ℤ), (d 1 : ℤ) - 1))
  refine (s₀ ∪ s₁).finite_toSet.subset ?_; rintro st (⟨a, b, rfl, h⟩ | ⟨a, b, rfl, h⟩)
  · exact Finset.mem_coe.mpr (Finset.mem_union_left s₁ (Finset.mem_image.mpr
      ⟨Finsupp.single 0 a + Finsupp.single 1 b, mem_support_iff.mpr h, by simp⟩))
  · exact Finset.mem_coe.mpr (Finset.mem_union_right s₀ (Finset.mem_image.mpr
      ⟨Finsupp.single 0 a + Finsupp.single 1 b, mem_support_iff.mpr h, by simp⟩))

/-- The `w`-homogeneous component `D_p` of `w`-degree `p : ℤ` of a derivation `D`. -/
noncomputable def weightHomogDerivation (w : ℤ × ℤ) {K : Type*} [Field K]
    (D : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)) (p : ℤ) :
    Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K) :=
  weightHomogComponent w (p + w.1) (D (X 0)) • pderiv 0 +
    weightHomogComponent w (p + w.2) (D (X 1)) • pderiv 1

@[simp]
theorem weightHomogDerivation_apply_X (w : ℤ × ℤ) {K : Type*} [Field K]
    (D : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)) (p : ℤ) (i : Fin 2) :
    weightHomogDerivation w D p (X i) = weightHomogComponent w (p + coordWeight w i) (D (X i)) := by
  change weightHomogComponent w (p + w.1) (D (X 0)) * pderiv (0 : Fin 2) (X i) +
    weightHomogComponent w (p + w.2) (D (X 1)) * pderiv (1 : Fin 2) (X i) = _
  fin_cases i <;> simp [coordWeight]

theorem weightHomogDerivation_maps_weightPiece (w : ℤ × ℤ) {K : Type*} [Field K]
    (D : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)) (p d : ℤ)
    {f : MvPolynomial (Fin 2) K} (hf : f ∈ weightPiece w K d) :
    weightHomogDerivation w D p f ∈ weightPiece w K (p + d) := by
  change weightHomogComponent w (p + w.1) (D (X 0)) * pderiv 0 f +
    weightHomogComponent w (p + w.2) (D (X 1)) * pderiv 1 f ∈ weightPiece w K (p + d)
  refine (weightPiece w K (p + d)).add_mem ?_ ?_
  · have h := weightPiece_mul w K (p + w.1) (d - w.1)
      (weightHomogComponent_mem_weightPiece w (p + w.1) (D (X 0)))
      (pderiv_maps_weightPiece w K 0 d hf)
    rwa [show p + w.1 + (d - w.1) = p + d by ring] at h
  · have h := weightPiece_mul w K (p + w.2) (d - w.2)
      (weightHomogComponent_mem_weightPiece w (p + w.2) (D (X 1)))
      (pderiv_maps_weightPiece w K 1 d hf)
    rwa [show p + w.2 + (d - w.2) = p + d by ring] at h

/-- The finite set of `w`-degrees of `w`-homogeneous components of `D`. -/
noncomputable def weightSupport (w : ℤ × ℤ) {K : Type*} [Field K]
    (D : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)) : Finset ℤ :=
  let _ := Classical.decEq (ℤ × ℤ)
  (derivationSupp_finite D).toFinset.image (fun st ↦ st.1 * w.1 + st.2 * w.2)

/-- Definitional characterization of membership in `weightSupport` via `derivationSupp`. -/
theorem mem_weightSupport_iff_exists_derivationSupp (w : ℤ × ℤ) {K : Type*} [Field K]
    (D : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)) (q : ℤ) :
    q ∈ weightSupport w D ↔ ∃ st ∈ derivationSupp D, st.1 * w.1 + st.2 * w.2 = q := by
  simp [weightSupport]

theorem coeff_eq_zero_of_weightHomogDerivation_eq_zero (w : ℤ × ℤ) {K : Type*} [Field K]
    (D : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K))
    (p : ℤ) (i : Fin 2) (d : Fin 2 →₀ ℕ)
    (h0 : weightHomogDerivation w D p = 0) (hdeg : weightDeg w d = p + coordWeight w i) :
    (D (X i)).coeff d = 0 := by
  have hc := congr_arg (fun E : PlaneDer K ↦ (E (X i)).coeff d) h0
  rwa [weightHomogDerivation_apply_X, coeff_weightHomogComponent, ite_eq_left hdeg, zero_apply,
    AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc

theorem mem_weightSupport_iff (w : ℤ × ℤ) {K : Type*} [Field K]
    (D : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)) (p : ℤ) :
    p ∈ weightSupport w D ↔ weightHomogDerivation w D p ≠ 0 := by
  classical
  simp only [weightSupport, Finset.mem_image, Set.Finite.mem_toFinset, mem_derivationSupp_iff]
  constructor
  · rintro ⟨st, (⟨a, b, rfl, h⟩ | ⟨a, b, rfl, h⟩), rfl⟩ h0
    · exact h (coeff_eq_zero_of_weightHomogDerivation_eq_zero w D _ 0 _ h0 (by
        rw [weightDeg_add, weightDeg_single_zero, weightDeg_single_one]; simp [coordWeight]; ring))
    · exact h (coeff_eq_zero_of_weightHomogDerivation_eq_zero w D _ 1 _ h0 (by
        rw [weightDeg_add, weightDeg_single_zero, weightDeg_single_one]; simp [coordWeight]; ring))
  · intro hne; have hX : ∃ i : Fin 2, weightHomogDerivation w D p (X i) ≠ 0 := by
      by_contra! h0; exact hne (MvPolynomial.derivation_ext h0)
    obtain ⟨i, hi⟩ := hX; rw [weightHomogDerivation_apply_X] at hi
    obtain ⟨d, hd⟩ := support_nonempty.mpr hi
    rw [mem_support_iff, coeff_weightHomogComponent] at hd
    split_ifs at hd with hdeg
    · fin_cases i
      · refine ⟨((d 0 : ℤ) - 1, (d 1 : ℤ)),
          Or.inl ⟨d 0, d 1, rfl, by rwa [← fin2_finsupp_eq_add d]⟩, ?_⟩
        rw [weightDeg_def] at hdeg; simp [coordWeight] at hdeg; linarith
      · refine ⟨((d 0 : ℤ), (d 1 : ℤ) - 1),
          Or.inr ⟨d 0, d 1, rfl, by rwa [← fin2_finsupp_eq_add d]⟩, ?_⟩
        rw [weightDeg_def] at hdeg; simp [coordWeight] at hdeg; linarith
    · exact absurd rfl hd

private lemma weightSupport_nonempty_of_ne_zero (w : ℤ × ℤ) {K : Type*} [Field K]
    {D : PlaneDer K} (hD : D ≠ 0) : (weightSupport w D).Nonempty := by
  classical
  have hX : ∃ i : Fin 2, D (X i) ≠ 0 := by by_contra! h0; exact hD (MvPolynomial.derivation_ext h0)
  obtain ⟨i, hi⟩ := hX; obtain ⟨d, hd⟩ := support_nonempty.mpr hi; fin_cases i
  · exact ⟨_, Finset.mem_image.mpr ⟨_, (derivationSupp_finite D).mem_toFinset.mpr
      (Or.inl ⟨d 0, d 1, rfl, by rwa [← fin2_finsupp_eq_add d, ← mem_support_iff]⟩), rfl⟩⟩
  · exact ⟨_, Finset.mem_image.mpr ⟨_, (derivationSupp_finite D).mem_toFinset.mpr
      (Or.inr ⟨d 0, d 1, rfl, by rwa [← fin2_finsupp_eq_add d, ← mem_support_iff]⟩), rfl⟩⟩

/-- The `w`-degree of a derivation `D` of `K[X_0, X_1]`. -/
noncomputable def weightDegDerivation (w : ℤ × ℤ) {K : Type*} [Field K]
    (D : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)) : ℤ :=
  if h : (weightSupport w D).Nonempty then (weightSupport w D).max' h else 0

/-- Equality of weight supports implies equality of derivation `w`-degrees. -/
theorem weightDegDerivation_eq_of_weightSupport_eq (w₁ w₂ : ℤ × ℤ) {K : Type*} [Field K]
    {D₁ D₂ : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)}
    (h : weightSupport w₁ D₁ = weightSupport w₂ D₂) :
    weightDegDerivation w₁ D₁ = weightDegDerivation w₂ D₂ := by
  simp only [weightDegDerivation, h]

theorem le_weightDegDerivation_of_mem (w : ℤ × ℤ) {K : Type*} [Field K]
    {D : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)}
    {q : ℤ} (hq : q ∈ weightSupport w D) : q ≤ weightDegDerivation w D := by
  rw [weightDegDerivation, dite_eq_left ⟨q, hq⟩]; exact Finset.le_max' (weightSupport w D) q hq

theorem weightHomogDerivation_top_ne_zero (w : ℤ × ℤ) {K : Type*} [Field K]
    {D : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)}
    (hD : D ≠ 0) : weightHomogDerivation w D (weightDegDerivation w D) ≠ 0 := by
  classical
  have hne := weightSupport_nonempty_of_ne_zero w hD
  rw [← mem_weightSupport_iff, weightDegDerivation, dite_eq_left hne]
  exact Finset.max'_mem (weightSupport w D) hne

private lemma derivation_finsetSum_apply {K : Type*} [Field K] {ι : Type*}
    (s : Finset ι) (F : ι → PlaneDer K) (f : MvPolynomial (Fin 2) K) :
    (∑ i ∈ s, F i) f = ∑ i ∈ s, F i f := by
  classical
  induction s using Finset.induction_on with | empty => simp | insert _ _ ha ih => simp [ha, ih]

private lemma derivation_eq_sum_weightHomogDerivation (w : ℤ × ℤ) {K : Type*} [Field K]
    (D : PlaneDer K) : D = ∑ q ∈ weightSupport w D, weightHomogDerivation w D q := by
  classical
  apply MvPolynomial.derivation_ext; intro i; rw [derivation_finsetSum_apply]; ext d; rw [coeff_sum]
  simp_rw [weightHomogDerivation_apply_X, coeff_weightHomogComponent]
  by_cases hc : (D (X i)).coeff d = 0
  · simp [hc]
  · set q₀ : ℤ := weightDeg w d - coordWeight w i
    have hmem : q₀ ∈ weightSupport w D := (mem_weightSupport_iff w D q₀).mpr fun h0 ↦
      hc (coeff_eq_zero_of_weightHomogDerivation_eq_zero w D q₀ i d h0 (by simp [q₀]))
    rw [Finset.sum_eq_single q₀]
    · rw [ite_eq_left (by simp [q₀])]
    · intro q _ hne; rw [ite_eq_right (fun h ↦ hne (by simp [q₀, h]))]
    · intro hnot; exact absurd hmem hnot

private lemma derivation_apply_eq_sum_weightHomog (w : ℤ × ℤ) {K : Type*} [Field K]
    (D : PlaneDer K) (f : MvPolynomial (Fin 2) K) :
    D f = ∑ q ∈ weightSupport w D, weightHomogDerivation w D q f := by
  conv_lhs => rw [derivation_eq_sum_weightHomogDerivation w D]
  exact derivation_finsetSum_apply (weightSupport w D) (weightHomogDerivation w D) f

/-- Submodule of `K[X_0, X_1]` spanned by monomials of `w`-degree strictly less than `bound`. -/
def weightLt (w : ℤ × ℤ) (K : Type*) [Field K] (bound : ℤ) :
    Submodule K (MvPolynomial (Fin 2) K) where
  carrier := { f | ∀ d ∈ f.support, weightDeg w d < bound }
  zero_mem' d hd := by simp at hd
  add_mem' {f g} hf hg d hd := by
    classical
    rcases Finset.mem_union.mp (support_add hd) with h | h <;> [exact hf d h; exact hg d h]
  smul_mem' c {f} hf d hd := hf d (support_smul hd)

@[simp, grind =]
theorem mem_weightLt_iff (w : ℤ × ℤ) (K : Type*) [Field K] (bound : ℤ)
    (f : MvPolynomial (Fin 2) K) :
    f ∈ weightLt w K bound ↔ ∀ d ∈ f.support, weightDeg w d < bound := Iff.rfl

theorem weightPiece_le_weightLt (w : ℤ × ℤ) (K : Type*) [Field K] {e bound : ℤ}
    (h : e < bound) : weightPiece w K e ≤ weightLt w K bound :=
  fun _ hf d hd ↦ by rw [hf d hd]; exact h

private lemma weightLt_mono (w : ℤ × ℤ) (K : Type*) [Field K] {b₁ b₂ : ℤ} (h : b₁ ≤ b₂) :
    weightLt w K b₁ ≤ weightLt w K b₂ := fun _ hf d hd ↦ lt_of_lt_of_le (hf d hd) h

private lemma eq_zero_of_mem_weightPiece_of_mem_weightLt (w : ℤ × ℤ) {K : Type*} [Field K]
    (b : ℤ) {f : MvPolynomial (Fin 2) K}
    (hp : f ∈ weightPiece w K b) (hlt : f ∈ weightLt w K b) : f = 0 := by
  by_contra hne; obtain ⟨d, hd⟩ := support_nonempty.mpr hne
  have h1 := hp d hd; have h2 := hlt d hd; omega

private lemma pderiv_maps_weightLt (w : ℤ × ℤ) (K : Type*) [Field K] (i : Fin 2) (bound : ℤ)
    {f : MvPolynomial (Fin 2) K} (hf : f ∈ weightLt w K bound) :
    pderiv i f ∈ weightLt w K (bound - coordWeight w i) := by
  classical
  intro d hd
  have hdeg := hf (d + Finsupp.single i 1) (mem_support_iff.mpr (coeff_add_single_ne_zero hd))
  rw [weightDeg_add, weightDeg_single, Nat.cast_one, one_mul] at hdeg; omega

theorem weightPiece_mul_weightLt (w : ℤ × ℤ) (K : Type*) [Field K] (p bound : ℤ)
    {f g : MvPolynomial (Fin 2) K} (hf : f ∈ weightPiece w K p) (hg : g ∈ weightLt w K bound) :
    f * g ∈ weightLt w K (p + bound) := by
  classical
  intro d hd; rcases Finset.mem_add.mp (support_mul f g hd) with ⟨d₁, hd₁, d₂, hd₂, rfl⟩
  rw [weightDeg_add, hf d₁ hd₁]; linarith [hg d₂ hd₂]

private lemma weightHomogDerivation_maps_weightLt (w : ℤ × ℤ) {K : Type*} [Field K]
    (D : PlaneDer K) (q bound : ℤ) {f : MvPolynomial (Fin 2) K} (hf : f ∈ weightLt w K bound) :
    weightHomogDerivation w D q f ∈ weightLt w K (bound + q) := by
  change weightHomogComponent w (q + w.1) (D (X 0)) * pderiv 0 f +
    weightHomogComponent w (q + w.2) (D (X 1)) * pderiv 1 f ∈ weightLt w K (bound + q)
  refine (weightLt w K (bound + q)).add_mem ?_ ?_
  · have h := weightPiece_mul_weightLt w K (q + w.1) (bound - w.1)
      (weightHomogComponent_mem_weightPiece w (q + w.1) (D (X 0)))
      (pderiv_maps_weightLt w K 0 bound hf)
    rwa [show q + w.1 + (bound - w.1) = bound + q by ring] at h
  · have h := weightPiece_mul_weightLt w K (q + w.2) (bound - w.2)
      (weightHomogComponent_mem_weightPiece w (q + w.2) (D (X 1)))
      (pderiv_maps_weightLt w K 1 bound hf)
    rwa [show q + w.2 + (bound - w.2) = bound + q by ring] at h

private lemma iterate_top_weightHomogDerivation_diff (w : ℤ × ℤ) {K : Type*} [Field K]
    {D : PlaneDer K} (hD : D ≠ 0) :
    ∀ (m : ℕ) (b : ℤ) (f : MvPolynomial (Fin 2) K), f ∈ weightPiece w K b →
      (⇑(weightHomogDerivation w D (weightDegDerivation w D)))^[m] f ∈
        weightPiece w K (b + (m : ℤ) * weightDegDerivation w D) ∧
      (⇑D)^[m] f - (⇑(weightHomogDerivation w D (weightDegDerivation w D)))^[m] f ∈
        weightLt w K (b + (m : ℤ) * weightDegDerivation w D) := by
  classical
  set p := weightDegDerivation w D; set Dp := weightHomogDerivation w D p
  have hp_mem : p ∈ weightSupport w D :=
    (mem_weightSupport_iff w D p).mpr (weightHomogDerivation_top_ne_zero w hD)
  intro m; induction m with
  | zero =>
    intro b f hf
    simp only [Function.iterate_zero, id_eq, Nat.cast_zero, zero_mul, add_zero, sub_self]
    exact ⟨hf, (weightLt w K b).zero_mem⟩
  | succ m ih =>
    intro b f hf; obtain ⟨hg_piece, hr_lt⟩ := ih b f hf
    set g := (⇑Dp)^[m] f; set r := (⇑D)^[m] f - (⇑Dp)^[m] f
    have hnext_piece : (⇑Dp)^[m + 1] f ∈ weightPiece w K (b + ((m + 1 : ℕ) : ℤ) * p) := by
      rw [Function.iterate_succ_apply']
      have h1 := weightHomogDerivation_maps_weightPiece w D p (b + (m : ℤ) * p) hg_piece
      rwa [show p + (b + (m : ℤ) * p) = b + ((m + 1 : ℕ) : ℤ) * p by push_cast; ring] at h1
    refine ⟨hnext_piece, ?_⟩
    have hsplit : (⇑D)^[m + 1] f - (⇑Dp)^[m + 1] f = D r + (D g - Dp g) := by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      change D ((⇑D)^[m] f) - Dp g = D ((⇑D)^[m] f - g) + (D g - Dp g); rw [map_sub]; ring
    rw [hsplit]; refine (weightLt w K (b + ((m + 1 : ℕ) : ℤ) * p)).add_mem ?_ ?_
    · rw [derivation_apply_eq_sum_weightHomog]
      refine (weightLt w K _).sum_mem fun q hq ↦ weightLt_mono w K
        (by push_cast; linarith [le_weightDegDerivation_of_mem w hq])
        (weightHomogDerivation_maps_weightLt w D q (b + (m : ℤ) * p) hr_lt)
    · have herase : D g - Dp g =
          ∑ q ∈ (weightSupport w D).erase p, weightHomogDerivation w D q g := by
        rw [derivation_apply_eq_sum_weightHomog, ← Finset.add_sum_erase (weightSupport w D)
          (fun q ↦ weightHomogDerivation w D q g) hp_mem]; ring
      rw [herase]; refine (weightLt w K _).sum_mem fun q hq ↦ ?_
      rw [Finset.mem_erase] at hq
      have hlt_qp := lt_of_le_of_ne (le_weightDegDerivation_of_mem w hq.2) hq.1
      exact weightPiece_le_weightLt w K (by push_cast; linarith)
        (weightHomogDerivation_maps_weightPiece w D q (b + (m : ℤ) * p) hg_piece)

/-- For any weight vector `w : ℤ × ℤ` and any locally nilpotent `K`-derivation `D` of
`K[X_0, X_1]`, the highest `w`-homogeneous component `weightHomogDerivation w D
(weightDegDerivation w D)` is locally nilpotent. -/
theorem isLocallyNilpotent_top_weightHomogDerivation (w : ℤ × ℤ) {K : Type*} [Field K]
    {D : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)}
    (hD : D.IsLocallyNilpotent) :
    (weightHomogDerivation w D (weightDegDerivation w D)).IsLocallyNilpotent := by
  by_cases hD0 : D = 0
  · subst hD0
    have hzero : weightHomogDerivation w (0 : PlaneDer K) (weightDegDerivation w (0 : PlaneDer K)) =
        0 := MvPolynomial.derivation_ext fun i ↦ by fin_cases i <;> simp [weightHomogComponent]
    rw [hzero]; exact fun a ↦ ⟨1, rfl⟩
  · rw [MvPolynomial.isLocallyNilpotent_iff_forall_X]; intro i; obtain ⟨m, hm⟩ := hD (X i)
    obtain ⟨hp, hlt⟩ :=
      iterate_top_weightHomogDerivation_diff w hD0 m (coordWeight w i) (X i)
        (X_mem_weightPiece w K i)
    rw [hm, zero_sub] at hlt
    exact ⟨m, neg_eq_zero.mp (eq_zero_of_mem_weightPiece_of_mem_weightLt w _
      ((weightPiece w K _).neg_mem hp) hlt)⟩

end WeightDecomposition

/-! ### Positive-weight homogeneous locally nilpotent derivations -/

section PosWeightStructure

theorem weightHomogComponent_mul_of_rel (w : ℤ × ℤ) {K : Type*} [Field K]
    (R : ℤ → ℤ → Prop) (hR : ∀ x y z u : ℤ, R x z → R y u → x + y = z + u → x = z ∧ y = u)
    {a b : MvPolynomial (Fin 2) K} {Ma Mb : ℤ}
    (ha : ∀ d ∈ a.support, R (weightDeg w d) Ma) (hb : ∀ d ∈ b.support, R (weightDeg w d) Mb) :
    weightHomogComponent w (Ma + Mb) (a * b) =
      weightHomogComponent w Ma a * weightHomogComponent w Mb b := by
  classical
  ext d; rw [coeff_weightHomogComponent, coeff_mul, coeff_mul]; split_ifs with hdeg
  · refine Finset.sum_congr rfl fun xy hxy ↦ ?_
    have hadd : xy.1 + xy.2 = d := Finset.mem_antidiagonal.mp hxy
    rw [coeff_weightHomogComponent, coeff_weightHomogComponent]
    by_cases h1 : a.coeff xy.1 = 0
    · simp [h1]
    · by_cases h2 : b.coeff xy.2 = 0
      · simp [h2]
      · obtain ⟨heq1, heq2⟩ := hR _ _ _ _ (ha xy.1 (mem_support_iff.mpr h1))
          (hb xy.2 (mem_support_iff.mpr h2)) (by rw [← weightDeg_add, hadd, hdeg])
        simp [heq1, heq2]
  · symm; refine Finset.sum_eq_zero fun xy hxy ↦ ?_
    have hadd : xy.1 + xy.2 = d := Finset.mem_antidiagonal.mp hxy
    rw [coeff_weightHomogComponent, coeff_weightHomogComponent]
    split_ifs with h1 h2 <;> [exact absurd (by rw [← hadd, weightDeg_add, h1, h2]) hdeg;
      simp; simp; simp]

private lemma isWeightHomog_mul_factors (w : ℤ × ℤ) {K : Type*} [Field K]
    {a b : MvPolynomial (Fin 2) K} (ha : a ≠ 0) (hb : b ≠ 0) {d : ℤ}
    (hab : a * b ∈ weightPiece w K d) :
    ∃ da db : ℤ, a ∈ weightPiece w K da ∧ b ∈ weightPiece w K db := by
  classical
  have has := support_nonempty.mpr ha; have hbs := support_nonempty.mpr hb
  set Ma := a.support.sup' has (weightDeg w); set ma := a.support.inf' has (weightDeg w)
  set Mb := b.support.sup' hbs (weightDeg w); set mb := b.support.inf' hbs (weightDeg w)
  obtain ⟨da₀, hda₀, hMa⟩ := Finset.exists_mem_eq_sup' has (weightDeg w)
  obtain ⟨db₀, hdb₀, hMb⟩ := Finset.exists_mem_eq_sup' hbs (weightDeg w)
  obtain ⟨da₁, hda₁, hma⟩ := Finset.exists_mem_eq_inf' has (weightDeg w)
  obtain ⟨db₁, hdb₁, hmb⟩ := Finset.exists_mem_eq_inf' hbs (weightDeg w)
  have htop_eq : weightHomogComponent w (Ma + Mb) (a * b) ≠ 0 := by
    rw [weightHomogComponent_mul_of_rel w (· ≤ ·) (fun _ _ _ _ _ _ _ ↦ by constructor <;> omega)
      (fun x hx ↦ Finset.le_sup' (weightDeg w) hx) (fun x hx ↦ Finset.le_sup' (weightDeg w) hx)]
    exact mul_ne_zero
      (by change weightHomogComponent w (a.support.sup' has (weightDeg w)) a ≠ 0
          rw [hMa]; exact weightHomogComponent_ne_zero_of_mem w hda₀)
      (by change weightHomogComponent w (b.support.sup' hbs (weightDeg w)) b ≠ 0
          rw [hMb]; exact weightHomogComponent_ne_zero_of_mem w hdb₀)
  have hbot_eq : weightHomogComponent w (ma + mb) (a * b) ≠ 0 := by
    rw [weightHomogComponent_mul_of_rel w (· ≥ ·) (fun _ _ _ _ _ _ _ ↦ by constructor <;> omega)
      (fun x hx ↦ Finset.inf'_le (weightDeg w) hx) (fun x hx ↦ Finset.inf'_le (weightDeg w) hx)]
    exact mul_ne_zero
      (by change weightHomogComponent w (a.support.inf' has (weightDeg w)) a ≠ 0
          rw [hma]; exact weightHomogComponent_ne_zero_of_mem w hda₁)
      (by change weightHomogComponent w (b.support.inf' hbs (weightDeg w)) b ≠ 0
          rw [hmb]; exact weightHomogComponent_ne_zero_of_mem w hdb₁)
  have hd_top : Ma + Mb = d := by
    by_contra hne; exact htop_eq (weightHomogComponent_eq_zero_of_forall_ne w (Ma + Mb)
      fun x hx ↦ by rw [hab x hx]; exact Ne.symm hne)
  have hd_bot : ma + mb = d := by
    by_contra hne; exact hbot_eq (weightHomogComponent_eq_zero_of_forall_ne w (ma + mb)
      fun x hx ↦ by rw [hab x hx]; exact Ne.symm hne)
  have hle_a : ma ≤ Ma :=
    (Finset.inf'_le (weightDeg w) hda₀).trans (Finset.le_sup' (weightDeg w) hda₀)
  have hle_b : mb ≤ Mb :=
    (Finset.inf'_le (weightDeg w) hdb₀).trans (Finset.le_sup' (weightDeg w) hdb₀)
  refine ⟨Ma, Mb, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have h1 := Finset.inf'_le (weightDeg w) hx; have h2 := Finset.le_sup' (weightDeg w) hx; omega
  · have h1 := Finset.inf'_le (weightDeg w) hx; have h2 := Finset.le_sup' (weightDeg w) hx; omega

private lemma pow_weight_bounds (w : ℤ × ℤ) {K : Type*} [Field K]
    (h : MvPolynomial (Fin 2) K) {mh Mh : ℤ}
    (hle : ∀ d ∈ h.support, weightDeg w d ≤ Mh) (hge : ∀ d ∈ h.support, mh ≤ weightDeg w d) :
    ∀ k : ℕ,
      (∀ d ∈ (h ^ k).support, (k : ℤ) * mh ≤ weightDeg w d ∧ weightDeg w d ≤ (k : ℤ) * Mh) ∧
      weightHomogComponent w ((k : ℤ) * Mh) (h ^ k) = (weightHomogComponent w Mh h) ^ k ∧
      weightHomogComponent w ((k : ℤ) * mh) (h ^ k) = (weightHomogComponent w mh h) ^ k := by
  intro k; induction k with
  | zero =>
    have h1 : (1 : MvPolynomial (Fin 2) K) ∈ weightPiece w K 0 := by
      rw [← C_1]; exact C_mem_weightPiece_zero w K 1
    refine ⟨fun d hd ↦ ?_, ?_, ?_⟩
    · rw [pow_zero] at hd; simp [h1 d hd]
    · simp only [pow_zero, Nat.cast_zero, zero_mul]; exact weightHomogComponent_eq_self_of_mem w h1
    · simp only [pow_zero, Nat.cast_zero, zero_mul]; exact weightHomogComponent_eq_self_of_mem w h1
  | succ k ih =>
    obtain ⟨ih_bnd, ih_top, ih_bot⟩ := ih; refine ⟨fun d hd ↦ ?_, ?_, ?_⟩
    · rw [pow_succ] at hd
      rcases Finset.mem_add.mp (support_mul (h ^ k) h hd) with ⟨d₁, hd₁, d₂, hd₂, rfl⟩
      rw [weightDeg_add]; have h1 := ih_bnd d₁ hd₁; have h21 := hge d₂ hd₂; have h22 := hle d₂ hd₂
      push_cast; constructor <;> linarith
    · rw [pow_succ, pow_succ, show ((k + 1 : ℕ) : ℤ) * Mh = (k : ℤ) * Mh + Mh by push_cast; ring,
        weightHomogComponent_mul_of_rel w (· ≤ ·) (fun _ _ _ _ _ _ _ ↦ by constructor <;> omega)
          (fun d hd ↦ (ih_bnd d hd).2) hle, ih_top]
    · rw [pow_succ, pow_succ, show ((k + 1 : ℕ) : ℤ) * mh = (k : ℤ) * mh + mh by push_cast; ring,
        weightHomogComponent_mul_of_rel w (· ≥ ·) (fun _ _ _ _ _ _ _ ↦ by constructor <;> omega)
          (fun d hd ↦ (ih_bnd d hd).1) hge, ih_bot]

private lemma pos_weightDeg_of_coeff_zero (w : ℤ × ℤ) (hw1 : 0 < w.1) (hw2 : 0 < w.2)
    {K : Type*} [Field K] {h : MvPolynomial (Fin 2) K} (hh0 : h.coeff 0 = 0)
    {d : Fin 2 →₀ ℕ} (hd : d ∈ h.support) : 0 < weightDeg w d := by
  have hne0 : d ≠ 0 := fun h0 ↦ (mem_support_iff.mp hd) (h0 ▸ hh0)
  have hpos : 0 < d 0 ∨ 0 < d 1 := by
    by_contra! h0; exact hne0 (Finsupp.ext fun i ↦ by fin_cases i <;> simp <;> omega)
  rw [weightDeg_def]; rcases hpos with h0 | h1
  · have := mul_pos (Nat.cast_pos.mpr h0) hw1
    have := mul_nonneg (Nat.cast_nonneg (d 1)) (le_of_lt hw2); omega
  · have := mul_nonneg (Nat.cast_nonneg (d 0)) (le_of_lt hw1)
    have := mul_pos (Nat.cast_pos.mpr h1) hw2; omega

private lemma weightHomogComponent_aeval_extremal (w : ℤ × ℤ) {K : Type*} [Field K]
    (h : MvPolynomial (Fin 2) K) (Q : K[X]) (m : ℤ) (k₀ : ℕ) (hk₀ : k₀ ∈ Q.support)
    (hother : ∀ k ∈ Q.support, k ≠ k₀ → weightHomogComponent w ((k₀ : ℤ) * m) (h ^ k) = 0) :
    weightHomogComponent w ((k₀ : ℤ) * m) (Polynomial.aeval h Q) =
      C (Q.coeff k₀) * weightHomogComponent w ((k₀ : ℤ) * m) (h ^ k₀) := by
  have hsum : Polynomial.aeval h Q = ∑ k ∈ Q.support, C (Q.coeff k) * h ^ k := by
    conv_lhs => rw [Q.as_sum_support_C_mul_X_pow]
    rw [map_sum]; exact Finset.sum_congr rfl fun k _ ↦ by simp [algebraMap_eq]
  have hsep : weightHomogComponent w ((k₀ : ℤ) * m) (∑ k ∈ Q.support, C (Q.coeff k) * h ^ k) =
      ∑ k ∈ Q.support, C (Q.coeff k) * weightHomogComponent w ((k₀ : ℤ) * m) (h ^ k) := by
    ext d; rw [coeff_weightHomogComponent, coeff_sum, coeff_sum]; split_ifs with hd
    · exact Finset.sum_congr rfl fun k _ ↦ by
        rw [coeff_C_mul, coeff_C_mul, coeff_weightHomogComponent, ite_eq_left hd]
    · exact (Finset.sum_eq_zero fun k _ ↦ by
        rw [coeff_C_mul, coeff_weightHomogComponent, ite_eq_right hd, mul_zero]).symm
  rw [hsum, hsep, Finset.sum_eq_single k₀]
  · intro k hk hne; rw [hother k hk hne, mul_zero]
  · intro hnot; exact absurd hk₀ hnot

private lemma isWeightHomog_aeval_poly (w : ℤ × ℤ) (hw1 : 0 < w.1) (hw2 : 0 < w.2)
    {K : Type*} [Field K] {h : MvPolynomial (Fin 2) K} (hh : h ≠ 0) (hh0 : h.coeff 0 = 0)
    {Q : K[X]} (hQ : Q ≠ 0) :
    Polynomial.aeval h Q ≠ 0 ∧
      (∀ DQ : ℤ, Polynomial.aeval h Q ∈ weightPiece w K DQ →
        (∃ c : K, c ≠ 0 ∧ Q = Polynomial.C c * Polynomial.X ^ Q.natDegree) ∧
        (1 ≤ Q.natDegree → ∃ Dh : ℤ, 0 < Dh ∧ h ∈ weightPiece w K Dh)) := by
  classical
  have hhs := support_nonempty.mpr hh
  set Mh := h.support.sup' hhs (weightDeg w); set mh := h.support.inf' hhs (weightDeg w)
  obtain ⟨dh₀, hdh₀, hMh⟩ := Finset.exists_mem_eq_sup' hhs (weightDeg w)
  obtain ⟨dh₁, hdh₁, hmh⟩ := Finset.exists_mem_eq_inf' hhs (weightDeg w)
  have hpos_mh : 0 < mh := by
    dsimp only [mh]; rw [hmh]; exact pos_weightDeg_of_coeff_zero w hw1 hw2 hh0 hdh₁
  have hpos_Mh : 0 < Mh := lt_of_lt_of_le hpos_mh
    ((Finset.inf'_le (weightDeg w) hdh₀).trans (Finset.le_sup' (weightDeg w) hdh₀))
  have hpows := pow_weight_bounds w h (mh := mh) (Mh := Mh)
    (fun d hd ↦ Finset.le_sup' (weightDeg w) hd) (fun d hd ↦ Finset.inf'_le (weightDeg w) hd)
  have ha_top : weightHomogComponent w Mh h ≠ 0 := by
    change weightHomogComponent w (h.support.sup' hhs (weightDeg w)) h ≠ 0
    rw [hMh]; exact weightHomogComponent_ne_zero_of_mem w hdh₀
  have ha_bot : weightHomogComponent w mh h ≠ 0 := by
    change weightHomogComponent w (h.support.inf' hhs (weightDeg w)) h ≠ 0
    rw [hmh]; exact weightHomogComponent_ne_zero_of_mem w hdh₁
  set N := Q.natDegree
  have hN_mem : N ∈ Q.support := Polynomial.natDegree_mem_support_of_ne_zero hQ
  have hQs := Polynomial.support_nonempty.mpr hQ; set k₀ := Q.support.min' hQs
  have hk₀_mem : k₀ ∈ Q.support := Finset.min'_mem Q.support hQs
  have htop_ne : weightHomogComponent w ((N : ℤ) * Mh) (Polynomial.aeval h Q) ≠ 0 := by
    rw [weightHomogComponent_aeval_extremal w h Q Mh N hN_mem fun k hk hkN ↦ ?_, (hpows N).2.1]
    · exact mul_ne_zero (C_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hQ))
        (pow_ne_zero N ha_top)
    · have hk_lt :=
        lt_of_le_of_ne (Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hk)) hkN
      exact weightHomogComponent_eq_zero_of_forall_ne w _ fun d hd ↦ by
        have hle := ((hpows k).1 d hd).2
        have hlt := mul_lt_mul_of_pos_right (Int.ofNat_lt.mpr hk_lt) hpos_Mh
        change weightDeg w d ≠ (N : ℤ) * Mh; linarith
  refine ⟨fun h0 ↦ htop_ne (by rw [h0]; simp [weightHomogComponent]), fun DQ haeval ↦ ?_⟩
  have hDQ_of_ne : ∀ m : ℤ, weightHomogComponent w m (Polynomial.aeval h Q) ≠ 0 → DQ = m :=
    fun m hm ↦ by
      obtain ⟨d, hd⟩ := support_nonempty.mpr hm
      have h1 := weightHomogComponent_mem_weightPiece w m (Polynomial.aeval h Q) d hd
      have h2 : d ∈ (Polynomial.aeval h Q).support := by
        rw [mem_support_iff, coeff_weightHomogComponent, ite_eq_left h1] at hd
        exact mem_support_iff.mpr hd
      exact (haeval d h2).symm.trans h1
  have hbot_ne : weightHomogComponent w ((k₀ : ℤ) * mh) (Polynomial.aeval h Q) ≠ 0 := by
    rw [weightHomogComponent_aeval_extremal w h Q mh k₀ hk₀_mem fun k hk hkk₀ ↦ ?_, (hpows k₀).2.2]
    · exact mul_ne_zero (C_ne_zero.mpr (Polynomial.mem_support_iff.mp hk₀_mem))
        (pow_ne_zero k₀ ha_bot)
    · have hk_gt := lt_of_le_of_ne (Finset.min'_le Q.support k hk) (Ne.symm hkk₀)
      exact weightHomogComponent_eq_zero_of_forall_ne w _ fun d hd ↦ by
        have hge := ((hpows k).1 d hd).1
        have hgt := mul_lt_mul_of_pos_right (Int.ofNat_lt.mpr hk_gt) hpos_mh
        change weightDeg w d ≠ (k₀ : ℤ) * mh; linarith
  have heq_deg : (N : ℤ) * Mh = (k₀ : ℤ) * mh :=
    (hDQ_of_ne _ htop_ne).symm.trans (hDQ_of_ne _ hbot_ne)
  have hk₀_le : k₀ ≤ N := Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hk₀_mem)
  have hk₀_eq : k₀ = N := by
    have hmh_le : mh ≤ Mh :=
      (Finset.inf'_le (weightDeg w) hdh₀).trans (Finset.le_sup' (weightDeg w) hdh₀)
    have h1 : ((N : ℤ) - (k₀ : ℤ)) * Mh = (k₀ : ℤ) * (mh - Mh) := by linarith
    have h2 : (k₀ : ℤ) * (mh - Mh) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)
    have h3 : 0 ≤ ((N : ℤ) - (k₀ : ℤ)) * Mh := mul_nonneg (by omega) (le_of_lt hpos_Mh)
    rcases mul_eq_zero.mp (by omega : ((N : ℤ) - (k₀ : ℤ)) * Mh = 0) with hsub | _ <;> omega
  refine ⟨⟨Q.coeff N, Polynomial.leadingCoeff_ne_zero.mpr hQ, ?_⟩, fun hN1 ↦ ?_⟩
  · conv_lhs => rw [Q.as_sum_support_C_mul_X_pow]
    rw [Finset.sum_eq_single N]
    · intro k hk hkN; have h1 := Finset.min'_le Q.support k hk
      have h2 := Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hk); omega
    · intro hnot; exact absurd hN_mem hnot
  · have hmM : mh = Mh := by
      rw [hk₀_eq] at heq_deg; have hNpos : (0 : ℤ) < (N : ℤ) := Nat.cast_pos.mpr hN1; nlinarith
    exact ⟨Mh, hpos_Mh, fun d hd ↦ by
      have h1 := Finset.inf'_le (s := h.support) (weightDeg w) hd
      have h2 := Finset.le_sup' (s := h.support) (weightDeg w) hd; omega⟩

private lemma eq_linear_add_pow_of_weightPiece (w : ℤ × ℤ) (hw1 : 0 < w.1) (hw2 : 0 < w.2)
    {K : Type*} [Field K] {h : MvPolynomial (Fin 2) K} (hh0 : h.coeff 0 = 0)
    {Dh : ℤ} (hDh : h ∈ weightPiece w K Dh)
    (i j : Fin 2) (hij : i ≠ j) (hi : h.coeff (Finsupp.single i 1) ≠ 0) :
    ∃ (α β : K) (r : ℕ), α ≠ 0 ∧ h = C α * X i + C β * X j ^ (r + 1) ∧
      (β ≠ 0 → ((r : ℤ) + 1) * coordWeight w j = coordWeight w i) := by
  have hwi : 0 < coordWeight w i := by fin_cases i <;> simp [coordWeight, hw1, hw2]
  have hwj : 0 < coordWeight w j := by fin_cases j <;> simp [coordWeight, hw1, hw2]
  have hDh_eq : Dh = coordWeight w i := by
    have := hDh (Finsupp.single i 1) (mem_support_iff.mpr hi)
    rw [weightDeg_single, Nat.cast_one, one_mul] at this; exact this.symm
  rw [hDh_eq] at hDh; set r : ℕ := (coordWeight w i / coordWeight w j).toNat - 1
  set β : K := h.coeff (Finsupp.single j (r + 1))
  refine ⟨h.coeff (Finsupp.single i 1), β, r, hi, ?_, fun hβ ↦ ?_⟩
  · have hsupp : ∀ d ∈ h.support, d = Finsupp.single i 1 ∨ d = Finsupp.single j (r + 1) := by
      intro d hd; have hdeg := hDh d hd
      have hdeg' : (d i : ℤ) * coordWeight w i + (d j : ℤ) * coordWeight w j =
          coordWeight w i := by
        rw [weightDeg_def] at hdeg; fin_cases i <;> fin_cases j <;>
          first | exact absurd rfl hij | (dsimp [coordWeight] at hdeg ⊢; linarith)
      have hne0 : d ≠ 0 := fun h0 ↦ (mem_support_iff.mp hd) (h0 ▸ hh0)
      rcases Nat.lt_trichotomy (d i) 1 with hdi_lt | hdi_eq | hdi_gt
      · have hdi_0 : d i = 0 := by omega
        have hdj_pos : 0 < d j := by
          by_contra! hdj_0; exact hne0 (Finsupp.ext fun k ↦ by
            fin_cases k <;> fin_cases i <;> fin_cases j <;> simp_all)
        rw [hdi_0, Nat.cast_zero, zero_mul, zero_add] at hdeg'
        have hdiv := Int.ediv_eq_of_eq_mul_left (by omega) hdeg'.symm
        have hr1 : r + 1 = d j := by simp only [r, hdiv, Int.toNat_natCast]; omega
        right; exact Finsupp.ext fun k ↦ by fin_cases k <;> fin_cases i <;> fin_cases j <;> simp_all
      · have hdj_0 : d j = 0 := by
          rw [hdi_eq, Nat.cast_one, one_mul] at hdeg'
          exact Int.ofNat.inj
            ((mul_eq_zero.mp (by omega : (d j : ℤ) * coordWeight w j = 0)).resolve_right (by omega))
        left; exact Finsupp.ext fun k ↦ by fin_cases k <;> fin_cases i <;> fin_cases j <;> simp_all
      · have h1 : 2 * coordWeight w i ≤ (d i : ℤ) * coordWeight w i := by nlinarith
        have h2 : 0 ≤ (d j : ℤ) * coordWeight w j := mul_nonneg (Nat.cast_nonneg _) (le_of_lt hwj)
        omega
    ext d; rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul, coeff_X,
      coeff_C_mul, coeff_X_pow]
    have hne : Finsupp.single j (r + 1) ≠ Finsupp.single i 1 := fun h0 ↦ by
      have := DFunLike.congr_fun h0 i; simp [hij] at this
    by_cases h1 : d = Finsupp.single i 1
    · subst h1; rw [ite_eq_left rfl, ite_eq_right hne, mul_one, mul_zero, add_zero]
    · by_cases h2 : d = Finsupp.single j (r + 1)
      · subst h2; rw [ite_eq_right hne.symm, ite_eq_left rfl, mul_zero, mul_one, zero_add]
      · rw [notMem_support_iff.mp fun hd ↦ (hsupp d hd).elim h1 h2,
          ite_eq_right (Ne.symm h1), ite_eq_right (Ne.symm h2), mul_zero, mul_zero, add_zero]
  · have hdeg := hDh (Finsupp.single j (r + 1)) (mem_support_iff.mpr hβ)
    rw [weightDeg_single, Nat.cast_add, Nat.cast_one] at hdeg; exact hdeg

/-- Shifting a nonzero monomial exponent `d` of `h` down by `1` in coordinate `i` when `d i > 0`
gives a monomial in the support of `pderiv i h`. -/
theorem pderiv_sub_single_mem_support {K : Type*} [Field K] [CharZero K]
    (h : MvPolynomial (Fin 2) K) (i : Fin 2) {d : Fin 2 →₀ ℕ} (hd : d ∈ h.support)
    (hdi : 0 < d i) :
    d - Finsupp.single i 1 ∈ (pderiv i h).support ∧
      (d - Finsupp.single i 1) + Finsupp.single i 1 = d := by
  have hadd : d - Finsupp.single i 1 + Finsupp.single i 1 = d := Finsupp.ext fun k ↦ by
    by_cases hk : k = i
    · subst hk; simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
        Finsupp.single_eq_same]; omega
    · simp [hk]
  refine ⟨?_, hadd⟩; rw [mem_support_iff, coeff_pderiv, hadd]
  have hnz : ((((d - Finsupp.single i 1 : Fin 2 →₀ ℕ) i : ℕ) + 1 : ℕ) : K) ≠ 0 := by
    have hsum : (d - Finsupp.single i 1 : Fin 2 →₀ ℕ) i + 1 = d i := by
      simpa using DFunLike.congr_fun hadd i
    rw [hsum]; exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt hdi)
  exact mul_ne_zero (mem_support_iff.mp hd) (by simpa using hnz)

/-- Normal form for a nonzero `w`-homogeneous locally nilpotent derivation `Dp` on `K[X_0, X_1]`
with positive weights `w_1, w_2 > 0` over a field of characteristic zero. -/
theorem posWeight_homog_lnd_structure (w : ℤ × ℤ) (hw1 : 0 < w.1) (hw2 : 0 < w.2)
    {K : Type*} [Field K] [CharZero K] (p : ℤ)
    {Dp : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)}
    (hDp : Dp.IsLocallyNilpotent) (hDp0 : Dp ≠ 0)
    (hHom0 : Dp (X 0) ∈ weightPiece w K (p + w.1)) (hHom1 : Dp (X 1) ∈ weightPiece w K (p + w.2)) :
    ∃ (u : K) (_ : u ≠ 0) (N : ℕ) (h : MvPolynomial (Fin 2) K),
      Dp (X 0) = C u * h ^ N * pderiv 1 h ∧ Dp (X 1) = -(C u * h ^ N * pderiv 0 h) ∧
      ((∃ (α β : K) (r : ℕ), α ≠ 0 ∧ h = C α * X 1 + C β * X 0 ^ (r + 1) ∧
          (β ≠ 0 → ((r : ℤ) + 1) * w.1 = w.2)) ∨
       (∃ (α β : K) (r : ℕ), α ≠ 0 ∧ h = C α * X 0 + C β * X 1 ^ (r + 1) ∧
          (β ≠ 0 → ((r : ℤ) + 1) * w.2 = w.1))) := by
  classical
  obtain ⟨σ, P, hσ⟩ :=
    MvPolynomial.PlaneAutomorphism.exists_conjAlgEquiv_eq_aeval_smul_pderiv_zero Dp hDp
  set x := σ.symm (X 0); set y := σ.symm (X 1)
  have hDpx : Dp x = Polynomial.aeval y P := by
    apply σ.injective; have h1 : σ (Dp (σ.symm (X 0))) = (Dp.conjAlgEquiv σ) (X 0) := rfl
    rw [h1, hσ, smul_apply, pderiv_X_self, smul_eq_mul, mul_one]
    change Polynomial.aeval (X 1) P = σ.toAlgHom (Polynomial.aeval (σ.symm (X 1)) P)
    rw [← Polynomial.aeval_algHom_apply]; simp
  have hDpy : Dp y = 0 := by
    apply σ.injective; have h1 : σ (Dp (σ.symm (X 1))) = (Dp.conjAlgEquiv σ) (X 1) := rfl
    rw [h1, hσ, smul_apply, pderiv_X_of_ne (by decide), smul_zero, map_zero]
  obtain ⟨j₀, hj₀, hJac⟩ := MvPolynomial.PlaneAutomorphism.exists_jacobian_eq_C_ne_zero σ.symm
  have hJac_xy : pderiv 0 x * pderiv 1 y - pderiv 1 x * pderiv 0 y = C j₀ := hJac
  have hchain : ∀ f : MvPolynomial (Fin 2) K,
      Dp f = Dp (X 0) * pderiv 0 f + Dp (X 1) * pderiv 1 f :=
    fun f ↦ DFunLike.congr_fun (derivation_eq_smul_pderiv_add Dp) f
  have hDpx' : Dp (X 0) * pderiv 0 x + Dp (X 1) * pderiv 1 x = Polynomial.aeval y P := by
    rw [← hchain x, hDpx]
  have hDpy' : Dp (X 0) * pderiv 0 y + Dp (X 1) * pderiv 1 y = 0 := by rw [← hchain y, hDpy]
  have hmul0 : C j₀ * Dp (X 0) = Polynomial.aeval y P * pderiv 1 y := by
    rw [← hJac_xy]; linear_combination pderiv 1 y * hDpx' - pderiv 1 x * hDpy'
  have hmul1 : C j₀ * Dp (X 1) = -(Polynomial.aeval y P * pderiv 0 y) := by
    rw [← hJac_xy]; linear_combination -(pderiv 0 y * hDpx' - pderiv 0 x * hDpy')
  set c₀ := y.coeff 0; set h := y - C c₀; set Q := P.comp (Polynomial.X + Polynomial.C c₀)
  have hh0 : h.coeff 0 = 0 := by simp [h, c₀]
  have hp0 : pderiv 0 y = pderiv 0 h := by simp [h]
  have hp1 : pderiv 1 y = pderiv 1 h := by simp [h]
  have haeval_eq : Polynomial.aeval y P = Polynomial.aeval h Q := by
    dsimp only [Q]; rw [Polynomial.aeval_comp]; simp [h, algebraMap_eq]
  rw [haeval_eq, hp1] at hmul0; rw [haeval_eq, hp0] at hmul1
  have hJac_xh : pderiv 0 x * pderiv 1 h - pderiv 1 x * pderiv 0 h = C j₀ := by rwa [← hp0, ← hp1]
  have hh_ne : h ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero, map_zero, mul_zero, mul_zero, sub_zero, ← C_0] at hJac_xh
    exact hj₀ (C_injective (Fin 2) K hJac_xh.symm)
  have hQ_ne : Q ≠ 0 := fun hQ0 ↦ by
    rw [hQ0, map_zero, zero_mul] at hmul0 hmul1
    have hX0 := (mul_eq_zero.mp hmul0).resolve_left (C_ne_zero.mpr hj₀)
    rw [neg_zero] at hmul1; have hX1 := (mul_eq_zero.mp hmul1).resolve_left (C_ne_zero.mpr hj₀)
    exact hDp0 (MvPolynomial.derivation_ext fun i ↦ by fin_cases i <;> assumption)
  obtain ⟨haeval_ne, haeval_hom⟩ := isWeightHomog_aeval_poly w hw1 hw2 hh_ne hh0 hQ_ne
  have hDQ_ex : ∃ DQ : ℤ, Polynomial.aeval h Q ∈ weightPiece w K DQ := by
    by_cases hp1_ne : pderiv 1 h = 0
    · have hp0_ne : pderiv 0 h ≠ 0 := fun hp0_eq ↦ by
        rw [hp1_ne, hp0_eq, mul_zero, mul_zero, sub_zero, ← C_0] at hJac_xh
        exact hj₀ (C_injective (Fin 2) K hJac_xh.symm)
      have hmem : Polynomial.aeval h Q * pderiv 0 h ∈ weightPiece w K (p + w.2) := by
        rw [← neg_eq_iff_eq_neg.mpr hmul1]; exact (weightPiece w K (p + w.2)).neg_mem
          (by rw [← smul_eq_C_mul]; exact (weightPiece w K (p + w.2)).smul_mem j₀ hHom1)
      obtain ⟨DQ, _, hDQ, _⟩ := isWeightHomog_mul_factors w haeval_ne hp0_ne hmem; exact ⟨DQ, hDQ⟩
    · have hmem : Polynomial.aeval h Q * pderiv 1 h ∈ weightPiece w K (p + w.1) := by
        rw [← hmul0, ← smul_eq_C_mul]; exact (weightPiece w K (p + w.1)).smul_mem j₀ hHom0
      obtain ⟨DQ, _, hDQ, _⟩ := isWeightHomog_mul_factors w haeval_ne hp1_ne hmem; exact ⟨DQ, hDQ⟩
  obtain ⟨DQ, hDQ⟩ := hDQ_ex; obtain ⟨⟨c, hc0, hQ_eq⟩, h_hom_of_pos⟩ := haeval_hom DQ hDQ
  set N := Q.natDegree
  have haeval_form : Polynomial.aeval h Q = C c * h ^ N := by rw [hQ_eq]; simp [algebraMap_eq]
  set u := j₀⁻¹ * c; have hu0 : u ≠ 0 := mul_ne_zero (inv_ne_zero hj₀) hc0
  have hinv_j : (C j₀⁻¹ * C j₀ : MvPolynomial (Fin 2) K) = 1 := by
    rw [← C_mul, inv_mul_cancel₀ hj₀, C_1]
  have hDp0_eq : Dp (X 0) = C u * h ^ N * pderiv 1 h := by
    rw [← one_mul (Dp (X 0)), ← hinv_j, mul_assoc, hmul0, haeval_form]; simp only [u, C_mul]; ring
  have hDp1_eq : Dp (X 1) = -(C u * h ^ N * pderiv 0 h) := by
    rw [← one_mul (Dp (X 1)), ← hinv_j, mul_assoc, hmul1, haeval_form]; simp only [u, C_mul]; ring
  have hh_hom : ∃ Dh : ℤ, h ∈ weightPiece w K Dh := by
    by_cases hN : 1 ≤ N
    · obtain ⟨Dh, _, hDh⟩ := h_hom_of_pos hN; exact ⟨Dh, hDh⟩
    · have hN0 : N = 0 := by omega
      have hinv_u : (C u⁻¹ * C u : MvPolynomial (Fin 2) K) = 1 := by
        rw [← C_mul, inv_mul_cancel₀ hu0, C_1]
      have hp1_mem : pderiv 1 h ∈ weightPiece w K (p + w.1) := by
        rw [show pderiv 1 h = u⁻¹ • Dp (X 0) by
          rw [hDp0_eq, hN0, pow_zero, mul_one, smul_eq_C_mul, ← mul_assoc, hinv_u, one_mul]]
        exact (weightPiece w K (p + w.1)).smul_mem u⁻¹ hHom0
      have hp0_mem : pderiv 0 h ∈ weightPiece w K (p + w.2) := by
        rw [show pderiv 0 h = -(u⁻¹ • Dp (X 1)) by
          rw [hDp1_eq, hN0, pow_zero, mul_one, smul_eq_C_mul, mul_neg, ← mul_assoc, hinv_u, one_mul,
            neg_neg]]
        exact (weightPiece w K (p + w.2)).neg_mem ((weightPiece w K (p + w.2)).smul_mem u⁻¹ hHom1)
      refine ⟨p + w.1 + w.2, fun d hd ↦ ?_⟩
      have hne0 : d ≠ 0 := fun h0 ↦ (mem_support_iff.mp hd) (h0 ▸ hh0)
      have hpos : 0 < d 0 ∨ 0 < d 1 := by
        by_contra! h0; exact hne0 (Finsupp.ext fun i ↦ by fin_cases i <;> simp <;> omega)
      rcases hpos with hd0 | hd1
      · obtain ⟨hmem', hadd⟩ := pderiv_sub_single_mem_support h 0 hd hd0
        rw [← hadd, weightDeg_add, weightDeg_single_zero, Nat.cast_one, one_mul, hp0_mem _ hmem']
        ring
      · obtain ⟨hmem', hadd⟩ := pderiv_sub_single_mem_support h 1 hd hd1
        rw [← hadd, weightDeg_add, weightDeg_single_one, Nat.cast_one, one_mul, hp1_mem _ hmem']
  obtain ⟨Dh, hDh⟩ := hh_hom
  have hlin_ne : (pderiv 1 h).coeff 0 ≠ 0 ∨ (pderiv 0 h).coeff 0 ≠ 0 := by
    by_contra! h0
    have hmul_c0 : ∀ f g : MvPolynomial (Fin 2) K, g.coeff 0 = 0 → (f * g).coeff 0 = 0 :=
      fun f g hg ↦ by
        rw [coeff_mul]; exact Finset.sum_eq_zero fun xy hxy ↦ by
          have h2 : xy.2 = 0 := Finsupp.ext fun i ↦ (Nat.add_eq_zero_iff.mp (by
            simpa using DFunLike.congr_fun (Finset.mem_antidiagonal.mp hxy) i)).2
          simp [h2, hg]
    have hc := congr_arg (fun q : MvPolynomial (Fin 2) K ↦ q.coeff 0) hJac_xh
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hmul_c0 _ _ h0.1, hmul_c0 _ _ h0.2,
      sub_zero, coeff_C] at hc
    simp only [↓reduceIte] at hc; exact hj₀ hc.symm
  refine ⟨u, hu0, N, h, hDp0_eq, hDp1_eq, ?_⟩
  rcases hlin_ne with hs1 | hs0
  · rw [show (pderiv 1 h).coeff 0 = h.coeff (Finsupp.single 1 1) by
      rw [coeff_pderiv, zero_add]; simp] at hs1
    exact Or.inl (eq_linear_add_pow_of_weightPiece w hw1 hw2 hh0 hDh 1 0 (by decide) hs1)
  · rw [show (pderiv 0 h).coeff 0 = h.coeff (Finsupp.single 0 1) by
      rw [coeff_pderiv, zero_add]; simp] at hs0
    exact Or.inr (eq_linear_add_pow_of_weightPiece w hw1 hw2 hh0 hDh 0 1 (by decide) hs0)

end PosWeightStructure

end Papers.arxiv_2210_12781
