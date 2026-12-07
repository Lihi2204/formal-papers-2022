module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Natali, Geert Leus, "Blind
   Polynomial Regression", arXiv:2210.11874 (v2), https://arxiv.org/abs/2210.11874. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.LinearIndependent.GeneralPosition
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.LinearAlgebra.Matrix.PascalVandermonde
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Data.Set.Card
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Blind Polynomial Regression: Problem Formulation, OLS Recovery, and Identifiability

Formalization of the mathematical model, ordinary least squares (OLS) recovery, ambiguity
structure, Vandermonde-to-Vandermonde classification (`Theorem 1`), and model identifiability for
blind polynomial regression under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2210.11874».polyEval`, `polyEval_def`, `polyEval_eq_dotProduct`: single-point
  polynomial regression evaluation `∑ j : Fin K, w j * x ^ (j : ℕ)`.
- `Papers.«arxiv-2210.11874».polySample`, `polySample_def`, `polySample_apply`: multi-sample
  polynomial evaluation `Matrix.vandermondeMat x K *ᵥ w`.
- `Papers.«arxiv-2210.11874».isUnit_vandermondeMat_transpose_mul_self`,
  `pinv_vandermondeMat_eq`, `ols_unique_recovery`, `ols_minimizes_norm_sq`: invertibility of the
  Gram matrix `(V(x))ᵀ * V(x)`, closed-form Moore–Penrose pseudoinverse, unique exact recovery,
  and strict global optimality of the OLS estimator for injective nodes with `K ≤ N`.
- `Papers.«arxiv-2210.11874».IsBlindPolyFactorization`, `isBlindPolyFactorization_iff`,
  `blindRegLoss`, `blindRegLoss_nonneg`, `blindRegLoss_eq_zero_iff`: blind polynomial matrix
  factorization `Y = V(x) * W` and Frobenius data-fitting objective.
- `Papers.«arxiv-2210.11874».isBlindPolyFactorization_mul_inv`,
  `vandermonde_to_vandermonde_on_set_iff`, `vandermonde_to_vandermonde_iff`,
  `vandermondeMat_mul_eq_iff_exists_genUpperPascal`: ambiguity action by invertible matrices and
  full polynomial-degree proof of `Theorem 1` classifying Vandermonde-preserving linear maps as
  generalized upper-triangular Pascal matrices `Matrix.genUpperPascal K t₀ t₁`.
- `Papers.«arxiv-2210.11874».IsPascalEquivalent`, `isPascalEquivalent_def`,
  `isPascalEquivalent_iff`, `equivalence_isPascalEquivalent`,
  `isBlindPolyFactorization_of_isPascalEquivalent`,
  `identifiability_of_blindPolyFactorization`: affine shift-scale equivalence on node vectors
  and full identifiability up to `Matrix.genUpperPascal` transformations when `2 ≤ K`,
  `(K - 1) ^ 2 < N`, `Function.Injective x`, and `W.rank = K`.
- `Papers.«arxiv-2210.11874».errata_independent_xy_vandermonde_false`,
  `errata_small_N_non_pascal_vandermonde_inv`,
  `errata_small_N_non_pascal_factorization`: counterexamples clarifying the parameter dependence
  `y = y(x)` and sharpness of `(K - 1) ^ 2 < N` for Vandermonde-to-Vandermonde classification and
  affine identifiability.

## Source correspondence

- `arXiv:2210.11874v2`, Section 2 (`02-problem.tex`, `\label{sec:preliminaries}`):
  - Eqs. (1)–(2) (`\label{eq:polynomial}`): `polyEval`, `polyEval_eq_dotProduct`.
  - Eqs. (3)–(4) (`\label{eq:polynomial-regression}`, `\label{eq:vandermonde}`) & OLS discussion:
    `polySample`, `isUnit_vandermondeMat_transpose_mul_self`, `pinv_vandermondeMat_eq`,
    `ols_unique_recovery`, `ols_minimizes_norm_sq`.
  - Eq. (5) (`\label{eq:matrix-factorization}`) & Problem Statement: `IsBlindPolyFactorization`.
- `arXiv:2210.11874v2`, Section 3 (`03-proposed.tex`, `\label{sec:ambiguities}` &
  `\label{eq:original}`):
  - Eqs. (6)–(8) (`\label{eq:model-ambiguity}`, `\label{eq:vandermonde-to-vandermonde}`):
    `isBlindPolyFactorization_mul_inv`, `vandermonde_to_vandermonde_on_set_iff`,
    `vandermonde_to_vandermonde_iff`, `vandermondeMat_mul_eq_iff_exists_genUpperPascal`.
  - Theorem 1 (`\label{eq:theorem}`) & Identifiability discussion: `IsPascalEquivalent`,
    `equivalence_isPascalEquivalent`, `isBlindPolyFactorization_of_isPascalEquivalent`,
    `identifiability_of_blindPolyFactorization`.
  - Eq. (12) (`\label{eq:original}`, Frobenius data-fitting loss): `blindRegLoss`,
    `blindRegLoss_nonneg`, `blindRegLoss_eq_zero_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2210_11874

open scoped Matrix

/-! ### 1. Single-point and multi-sample polynomial regression models -/

section PolynomialModel

/-- Single-point polynomial regression evaluation `∑ j : Fin K, w j * x ^ (j : ℕ)` of degree
bound `K` with coefficient vector `w : Fin K → ℝ` at regressor `x : ℝ`. -/
def polyEval {K : ℕ} (w : Fin K → ℝ) (x : ℝ) : ℝ :=
  ∑ j : Fin K, w j * x ^ (j : ℕ)

/-- Definitional equality for `polyEval`. -/
theorem polyEval_def {K : ℕ} (w : Fin K → ℝ) (x : ℝ) :
    polyEval w x = ∑ j : Fin K, w j * x ^ (j : ℕ) :=
  rfl

/-- Single-point polynomial evaluation equals the dot product of the coefficient vector `w` with
the Vandermonde row vector `TauCeti.vandermondeVec K x`. -/
theorem polyEval_eq_dotProduct {K : ℕ} (w : Fin K → ℝ) (x : ℝ) :
    polyEval w x = dotProduct w (TauCeti.vandermondeVec K x) := by
  simp only [polyEval_def, dotProduct, TauCeti.vandermondeVec_apply]

/-- Multi-sample polynomial regression map `Matrix.vandermondeMat x K *ᵥ w` evaluating the
polynomial with coefficients `w : Fin K → ℝ` at the sample locations `x : Fin N → ℝ`. -/
def polySample {N K : ℕ} (x : Fin N → ℝ) (w : Fin K → ℝ) : Fin N → ℝ :=
  Matrix.vandermondeMat x K *ᵥ w

/-- Definitional equality for `polySample`. -/
theorem polySample_def {N K : ℕ} (x : Fin N → ℝ) (w : Fin K → ℝ) :
    polySample x w = Matrix.vandermondeMat x K *ᵥ w :=
  rfl

/-- Pointwise evaluation of `polySample x w` at sample index `i` equals `polyEval w (x i)`. -/
@[simp]
theorem polySample_apply {N K : ℕ} (x : Fin N → ℝ) (w : Fin K → ℝ) (i : Fin N) :
    polySample x w i = polyEval w (x i) := by
  rw [polySample_def, Matrix.mulVec, dotProduct, polyEval_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.vandermondeMat_apply, mul_comm]

end PolynomialModel

/-! ### 2. Ordinary least squares (OLS) unique recovery and optimality -/

section OrdinaryLeastSquares

private lemma conjTranspose_eq_transpose_real {m n : Type*} (A : Matrix m n ℝ) :
    Aᴴ = Aᵀ := by
  ext i j
  simp

/-- When sample locations `x : Fin N → ℝ` are pairwise distinct and `K ≤ N`, the Vandermonde Gram
matrix `(Matrix.vandermondeMat x K)ᵀ * Matrix.vandermondeMat x K` is invertible. -/
theorem isUnit_vandermondeMat_transpose_mul_self {N K : ℕ} {x : Fin N → ℝ}
    (hx : Function.Injective x) (hK : K ≤ N) :
    IsUnit ((Matrix.vandermondeMat x K)ᵀ * Matrix.vandermondeMat x K) := by
  have hinj : Function.Injective (Matrix.vandermondeMat x K).mulVec :=
    Matrix.mulVec_injective_vandermondeMat_of_injective hx (by simpa using hK)
  have hunit := (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective
    (Matrix.vandermondeMat x K)).mpr hinj
  rwa [conjTranspose_eq_transpose_real] at hunit

/-- When sample locations `x : Fin N → ℝ` are pairwise distinct and `K ≤ N`, the Moore–Penrose
pseudoinverse of `Matrix.vandermondeMat x K` equals
`((Matrix.vandermondeMat x K)ᵀ * Matrix.vandermondeMat x K)⁻¹ * (Matrix.vandermondeMat x K)ᵀ`. -/
theorem pinv_vandermondeMat_eq {N K : ℕ} {x : Fin N → ℝ}
    (hx : Function.Injective x) (hK : K ≤ N) :
    (Matrix.vandermondeMat x K).pinv =
      ((Matrix.vandermondeMat x K)ᵀ * Matrix.vandermondeMat x K)⁻¹ *
        (Matrix.vandermondeMat x K)ᵀ := by
  have hinj : Function.Injective (Matrix.vandermondeMat x K).mulVec :=
    Matrix.mulVec_injective_vandermondeMat_of_injective hx (by simpa using hK)
  have hpinv := Matrix.pinv_eq_of_mulVec_injective hinj
  rwa [conjTranspose_eq_transpose_real] at hpinv

/-- Exact OLS recovery: for distinct sample locations `x : Fin N → ℝ` with `K ≤ N`, if
`y = polySample x w`, then `w` is recovered by the normal-equation inverse and by the
Moore–Penrose pseudoinverse, and `w` is the unique solution of `polySample x w' = y`. -/
theorem ols_unique_recovery {N K : ℕ} {x : Fin N → ℝ} {w : Fin K → ℝ} {y : Fin N → ℝ}
    (hx : Function.Injective x) (hK : K ≤ N) (hy : y = polySample x w) :
    w = ((Matrix.vandermondeMat x K)ᵀ * Matrix.vandermondeMat x K)⁻¹ *ᵥ
        ((Matrix.vandermondeMat x K)ᵀ *ᵥ y) ∧
      w = (Matrix.vandermondeMat x K).pinv *ᵥ y ∧
      ∀ w' : Fin K → ℝ, polySample x w' = y → w' = w := by
  set V := Matrix.vandermondeMat x K
  have hunit : IsUnit (Vᵀ * V) := isUnit_vandermondeMat_transpose_mul_self hx hK
  have hdet : IsUnit (Vᵀ * V).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hinj : Function.Injective V.mulVec :=
    Matrix.mulVec_injective_vandermondeMat_of_injective hx (by simpa using hK)
  have h1 : w = (Vᵀ * V)⁻¹ *ᵥ (Vᵀ *ᵥ y) := by
    rw [hy, polySample_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  have h2 : w = V.pinv *ᵥ y := by
    rw [pinv_vandermondeMat_eq hx hK, ← Matrix.mulVec_mulVec]
    exact h1
  refine ⟨h1, h2, fun w' hw' ↦ hinj ?_⟩
  rw [← polySample_def, ← polySample_def, hw', hy]

/-- Global optimality of the OLS estimator: for distinct sample locations `x : Fin N → ℝ` with
`K ≤ N` and any observation vector `y : Fin N → ℝ`, the normal-equation estimator `wHat` uniquely
minimizes the squared residual norm `∑ i, (y i - polySample x w' i) ^ 2` over all
`w' : Fin K → ℝ`. -/
theorem ols_minimizes_norm_sq {N K : ℕ} {x : Fin N → ℝ}
    (hx : Function.Injective x) (hK : K ≤ N) (y : Fin N → ℝ) :
    let wHat : Fin K → ℝ :=
      ((Matrix.vandermondeMat x K)ᵀ * Matrix.vandermondeMat x K)⁻¹ *ᵥ
        ((Matrix.vandermondeMat x K)ᵀ *ᵥ y)
    (∀ w' : Fin K → ℝ,
      ∑ i : Fin N, (y i - polySample x wHat i) ^ 2 ≤
        ∑ i : Fin N, (y i - polySample x w' i) ^ 2) ∧
    (∀ w' : Fin K → ℝ,
      ∑ i : Fin N, (y i - polySample x wHat i) ^ 2 =
        ∑ i : Fin N, (y i - polySample x w' i) ^ 2 ↔ w' = wHat) := by
  intro wHat
  set V := Matrix.vandermondeMat x K
  have hunit : IsUnit (Vᵀ * V) := isUnit_vandermondeMat_transpose_mul_self hx hK
  have hdet : IsUnit (Vᵀ * V).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hinj : Function.Injective V.mulVec :=
    Matrix.mulVec_injective_vandermondeMat_of_injective hx (by simpa using hK)
  have hnormal : Vᵀ *ᵥ (y - V *ᵥ wHat) = 0 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec]
    change Vᵀ *ᵥ y - (Vᵀ * V) *ᵥ ((Vᵀ * V)⁻¹ *ᵥ (Vᵀ *ᵥ y)) = 0
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec, sub_self]
  have hpythag : ∀ w' : Fin K → ℝ,
      ∑ i : Fin N, (y i - polySample x w' i) ^ 2 =
        (∑ i : Fin N, (y i - polySample x wHat i) ^ 2) +
          ∑ i : Fin N, (polySample x wHat i - polySample x w' i) ^ 2 := by
    intro w'
    set r : Fin N → ℝ := y - V *ᵥ wHat
    set d : Fin N → ℝ := V *ᵥ (wHat - w')
    have horth : dotProduct r d = 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hnormal, zero_dotProduct]
    have hsplit : ∀ i : Fin N, y i - polySample x w' i = r i + d i := by
      intro i
      simp only [r, d, polySample_def, Matrix.mulVec_sub, Pi.sub_apply]
      ring
    have hr : (∑ i : Fin N, r i ^ 2) = ∑ i : Fin N, (y i - polySample x wHat i) ^ 2 := rfl
    have hd : (∑ i : Fin N, d i ^ 2) =
        ∑ i : Fin N, (polySample x wHat i - polySample x w' i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [d, V, polySample_def, Matrix.mulVec_sub, Pi.sub_apply]
    calc
      ∑ i : Fin N, (y i - polySample x w' i) ^ 2
          = ∑ i : Fin N, (r i + d i) ^ 2 :=
              Finset.sum_congr rfl fun i _ ↦ by rw [hsplit i]
      _ = ∑ i : Fin N, (r i ^ 2 + 2 * (r i * d i) + d i ^ 2) :=
              Finset.sum_congr rfl fun i _ ↦ by ring
      _ = (∑ i : Fin N, r i ^ 2) + 2 * dotProduct r d + ∑ i : Fin N, d i ^ 2 := by
              simp only [Finset.sum_add_distrib, ← Finset.mul_sum, dotProduct]
      _ = (∑ i : Fin N, (y i - polySample x wHat i) ^ 2) +
            ∑ i : Fin N, (polySample x wHat i - polySample x w' i) ^ 2 := by
              rw [horth, mul_zero, add_zero, hr, hd]
  refine ⟨fun w' ↦ ?_, fun w' ↦ ?_⟩
  · rw [hpythag w']
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  · rw [hpythag w', left_eq_add,
      Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
    constructor
    · intro hzero
      apply hinj
      ext i
      have hi : (polySample x wHat i - polySample x w' i) ^ 2 = 0 := hzero i (Finset.mem_univ i)
      rw [sq_eq_zero_iff, sub_eq_zero, polySample_def, polySample_def] at hi
      exact hi.symm
    · rintro rfl i _
      simp

end OrdinaryLeastSquares

/-! ### 3. Blind polynomial regression model and Frobenius data-fitting loss -/

section BlindModel

/-- Blind polynomial matrix factorization predicate: `Y = Matrix.vandermondeMat x K * W`,
expressing that the columns of `Y : Matrix (Fin N) (Fin L) ℝ` are obtained by sampling `L`
polynomials of degree bound `K` with coefficient matrix `W : Matrix (Fin K) (Fin L) ℝ` at the
shared unknown sample locations `x : Fin N → ℝ`. -/
def IsBlindPolyFactorization {N K L : ℕ} (Y : Matrix (Fin N) (Fin L) ℝ)
    (x : Fin N → ℝ) (W : Matrix (Fin K) (Fin L) ℝ) : Prop :=
  Y = Matrix.vandermondeMat x K * W

/-- Definitional characterization of `IsBlindPolyFactorization`. -/
theorem isBlindPolyFactorization_def {N K L : ℕ} (Y : Matrix (Fin N) (Fin L) ℝ)
    (x : Fin N → ℝ) (W : Matrix (Fin K) (Fin L) ℝ) :
    IsBlindPolyFactorization Y x W ↔ Y = Matrix.vandermondeMat x K * W :=
  Iff.rfl

/-- Characterization of `IsBlindPolyFactorization Y x W` as `Y = Matrix.vandermondeMat x K * W`. -/
@[simp]
theorem isBlindPolyFactorization_iff {N K L : ℕ} (Y : Matrix (Fin N) (Fin L) ℝ)
    (x : Fin N → ℝ) (W : Matrix (Fin K) (Fin L) ℝ) :
    IsBlindPolyFactorization Y x W ↔ Y = Matrix.vandermondeMat x K * W :=
  Iff.rfl

section Loss

open scoped Matrix.Norms.Frobenius

/-- Frobenius data-fitting objective `(1 / 2 : ℝ) * ‖Y - Matrix.vandermondeMat x K * W‖ ^ 2` for
blind polynomial regression. -/
noncomputable def blindRegLoss {N K L : ℕ} (Y : Matrix (Fin N) (Fin L) ℝ)
    (x : Fin N → ℝ) (W : Matrix (Fin K) (Fin L) ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖Y - Matrix.vandermondeMat x K * W‖ ^ 2

/-- Definitional equality for `blindRegLoss`. -/
theorem blindRegLoss_def {N K L : ℕ} (Y : Matrix (Fin N) (Fin L) ℝ)
    (x : Fin N → ℝ) (W : Matrix (Fin K) (Fin L) ℝ) :
    blindRegLoss Y x W = (1 / 2 : ℝ) * ‖Y - Matrix.vandermondeMat x K * W‖ ^ 2 :=
  rfl

/-- The blind polynomial regression Frobenius loss `blindRegLoss Y x W` is nonnegative. -/
theorem blindRegLoss_nonneg {N K L : ℕ} (Y : Matrix (Fin N) (Fin L) ℝ)
    (x : Fin N → ℝ) (W : Matrix (Fin K) (Fin L) ℝ) :
    0 ≤ blindRegLoss Y x W := by
  rw [blindRegLoss_def]
  positivity

/-- The blind polynomial regression Frobenius loss `blindRegLoss Y x W` vanishes if and only if
`IsBlindPolyFactorization Y x W` holds. -/
theorem blindRegLoss_eq_zero_iff {N K L : ℕ} (Y : Matrix (Fin N) (Fin L) ℝ)
    (x : Fin N → ℝ) (W : Matrix (Fin K) (Fin L) ℝ) :
    blindRegLoss Y x W = 0 ↔ IsBlindPolyFactorization Y x W := by
  rw [blindRegLoss_def, isBlindPolyFactorization_iff, mul_eq_zero]
  have hhalf : (1 / 2 : ℝ) ≠ 0 := by norm_num
  rw [or_iff_right hhalf, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]

end Loss

end BlindModel

/-! ### 4. Ambiguities, Theorem 1 (Vandermonde classification), and identifiability -/

section Identifiability

open Polynomial

/-- Inserting an invertible `K × K` matrix `T` and its inverse `T⁻¹` preserves the factorization
`Y = (Matrix.vandermondeMat x K * T) * (T⁻¹ * W)`. -/
theorem isBlindPolyFactorization_mul_inv {N K L : ℕ} {Y : Matrix (Fin N) (Fin L) ℝ}
    {x : Fin N → ℝ} {W : Matrix (Fin K) (Fin L) ℝ}
    (hY : IsBlindPolyFactorization Y x W) {T : Matrix (Fin K) (Fin K) ℝ} (hT : IsUnit T) :
    Y = (Matrix.vandermondeMat x K * T) * (T⁻¹ * W) := by
  have hdet : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp hT
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc T T⁻¹ W, Matrix.mul_nonsing_inv T hdet,
    Matrix.one_mul, ← isBlindPolyFactorization_iff]
  exact hY

private lemma exists_finset_subset_of_infinite_or_lt_ncard {α : Type*} {S : Set α} {m : ℕ}
    (hS : S.Infinite ∨ m < S.ncard) : ∃ s : Finset α, (s : Set α) ⊆ S ∧ m < s.card := by
  rcases hS with hInf | hm
  · obtain ⟨s, hs, hcard⟩ := hInf.exists_subset_card_eq (m + 1)
    exact ⟨s, hs, by omega⟩
  · have hfin : S.Finite := Set.finite_of_ncard_pos (lt_of_le_of_lt (Nat.zero_le m) hm)
    refine ⟨hfin.toFinset, hfin.coe_toFinset.subset, ?_⟩
    rwa [← Set.ncard_coe_finset, hfin.coe_toFinset]

private lemma eq_zero_of_forall_mem_isRoot {F : Type*} [Field F] {p : F[X]}
    {s : Finset F} (hdeg : p.natDegree < s.card) (hroot : ∀ z ∈ s, p.IsRoot z) : p = 0 := by
  by_contra hp0
  have hsub : s.val ⊆ p.roots := fun z hz ↦ (mem_roots hp0).mpr (hroot z hz)
  exact absurd (card_le_degree_of_subset_roots hsub) (not_le_of_gt hdeg)

private lemma vandermondeVec_vecMul_eq_eval {R : Type*} [CommSemiring R]
    (x : R) (K : ℕ) (T : Matrix (Fin K) (Fin K) R) (j : Fin K) :
    (TauCeti.vandermondeVec K x ᵥ* T) j =
      (∑ i : Fin K, C (T i j) * X ^ (i : ℕ)).eval x := by
  rw [eval_finsetSum]
  simp only [Matrix.vecMul, dotProduct, TauCeti.vandermondeVec_apply, eval_mul, eval_C,
    eval_pow, eval_X, mul_comm]

private lemma coeff_vandermondeVec_X_vecMul_map_C {R : Type*} [CommSemiring R] {K : ℕ}
    (M : Matrix (Fin K) (Fin K) R) (i j : Fin K) :
    ((TauCeti.vandermondeVec K (X : R[X]) ᵥ* M.map C) j).coeff (i : ℕ) = M i j := by
  rw [Matrix.vecMul, dotProduct]
  simp_rw [TauCeti.vandermondeVec_apply, Matrix.map_apply]
  rw [finsetSum_coeff]
  rw [Finset.sum_eq_single i]
  · rw [mul_comm, coeff_C_mul_X_pow, ite_eq_left rfl]
  · intro k _ hk
    rw [mul_comm, coeff_C_mul_X_pow, ite_eq_right (Fin.val_injective.ne hk.symm)]
  · simp

private lemma genUpperPascal_map_C {F : Type*} [CommSemiring F] (K : ℕ) (t₀ t₁ : F) :
    (Matrix.genUpperPascal K t₀ t₁).map (C : F →+* F[X]) =
      Matrix.genUpperPascal K (C t₀) (C t₁) := by
  ext i j
  by_cases hij : (i : ℕ) ≤ (j : ℕ)
  · simp [Matrix.map_apply, Matrix.genUpperPascal_apply_of_le _ _ hij]
  · have hlt : (j : ℕ) < (i : ℕ) := Nat.lt_of_not_ge hij
    simp [Matrix.map_apply, Matrix.genUpperPascal_apply_of_gt _ _ hlt]

/-- **Theorem 1 (`\label{eq:theorem}`, subset form):** Over any field `F`, for a set `S : Set F`
with `K = 0`, `S.Infinite`, or `(K - 1) ^ 2 < S.ncard`, a `K × K` matrix `T` maps every
Vandermonde row vector `TauCeti.vandermondeVec K x` (`x ∈ S`) to another Vandermonde row vector
`TauCeti.vandermondeVec K y` if and only if `T = Matrix.genUpperPascal K t₀ t₁` for some
`t₀, t₁ : F`. -/
theorem vandermonde_to_vandermonde_on_set_iff {F : Type*} [Field F] {K : ℕ}
    {T : Matrix (Fin K) (Fin K) F} {S : Set F}
    (hS : K = 0 ∨ S.Infinite ∨ (K - 1) ^ 2 < S.ncard) :
    (∀ x ∈ S, ∃ y : F, TauCeti.vandermondeVec K y = TauCeti.vandermondeVec K x ᵥ* T) ↔
      ∃ t₀ t₁ : F, T = Matrix.genUpperPascal K t₀ t₁ := by
  constructor
  · intro h
    rcases eq_or_ne K 0 with rfl | hK0
    · exact ⟨0, 0, by ext i; exact Fin.elim0 i⟩
    have hS' : S.Infinite ∨ (K - 1) ^ 2 < S.ncard := hS.resolve_left hK0
    obtain ⟨s, hsS, hscard⟩ := exists_finset_subset_of_infinite_or_lt_ncard hS'
    rcases Nat.lt_trichotomy K 2 with hK1 | rfl | hK2
    · have hKeq : K = 1 := by omega
      subst hKeq
      have hspos : 0 < s.card := by omega
      obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp hspos
      obtain ⟨y₀, hy₀⟩ := h x₀ (hsS hx₀)
      have h00 := congr_arg (fun v ↦ v 0) hy₀
      rw [TauCeti.vandermondeVec_apply, vandermondeVec_vecMul_eq_eval, Fin.sum_univ_one] at h00
      simp only [Fin.val_zero, pow_zero, mul_one, eval_C] at h00
      refine ⟨0, 1, ?_⟩
      ext i j
      fin_cases i
      fin_cases j
      simp [h00.symm]
    · refine ⟨T 0 1, T 1 1, ?_⟩
      let P : Fin 2 → F[X] := fun j ↦ ∑ i : Fin 2, C (T i j) * X ^ (i : ℕ)
      have hroot0 : ∀ x ∈ s, (P 0 - 1).IsRoot x := by
        intro x hx
        obtain ⟨y, hy⟩ := h x (hsS hx)
        have hy0 := congr_arg (fun v ↦ v 0) hy
        rw [TauCeti.vandermondeVec_apply, vandermondeVec_vecMul_eq_eval] at hy0
        simp only [Fin.val_zero, pow_zero] at hy0
        rw [IsRoot, eval_sub, eval_one, ← hy0, sub_self]
      have hdeg0 : (P 0 - 1).natDegree < s.card := by
        have h1 : (P 0).natDegree ≤ 1 :=
          natDegree_sum_le_of_forall_le _ _ fun i _ ↦
            (natDegree_C_mul_X_pow_le (T i 0) (i : ℕ)).trans (Nat.le_sub_one_of_lt i.isLt)
        have h2 : (P 0 - 1).natDegree ≤ 1 :=
          (natDegree_sub_le (P 0) 1).trans (by simp [h1])
        omega
      have hP0 : P 0 = 1 := sub_eq_zero.mp (eq_zero_of_forall_mem_isRoot hdeg0 hroot0)
      have hT00 : T 0 0 = 1 := by
        have hc := congr_arg (fun p ↦ p.coeff 0) hP0
        simpa [P, Fin.sum_univ_two] using hc
      have hT10 : T 1 0 = 0 := by
        have h10 : (1 : F[X]).coeff 1 = 0 := by
          rw [← C_1, coeff_C, ite_eq_right one_ne_zero]
        have hc : (P 0).coeff 1 = (1 : F[X]).coeff 1 := congr_arg (fun p ↦ p.coeff 1) hP0
        rw [h10] at hc
        simpa [P, Fin.sum_univ_two] using hc
      ext i j
      fin_cases i <;> fin_cases j
      · simpa [Matrix.genUpperPascal_apply_of_le] using hT00
      · simp [Matrix.genUpperPascal_apply_of_le]
      · simpa [Matrix.genUpperPascal_apply_of_gt] using hT10
      · simp
    · have h2le : 2 ≤ K := le_of_lt hK2
      let i₁ : Fin K := ⟨1, by omega⟩
      let P : Fin K → F[X] := fun j ↦ ∑ i : Fin K, C (T i j) * X ^ (i : ℕ)
      have hdegP : ∀ m : Fin K, (P m).natDegree ≤ K - 1 := fun m ↦
        natDegree_sum_le_of_forall_le _ _ fun i _ ↦
          (natDegree_C_mul_X_pow_le (T i m) (i : ℕ)).trans (Nat.le_sub_one_of_lt i.isLt)
      have hPj : ∀ j : Fin K, P j = P i₁ ^ (j : ℕ) := by
        intro j
        have hroot : ∀ x ∈ s, (P j - P i₁ ^ (j : ℕ)).IsRoot x := by
          intro x hx
          obtain ⟨y, hy⟩ := h x (hsS hx)
          have hy1 : y = (P i₁).eval x := by
            have := congr_arg (fun v ↦ v i₁) hy
            simpa [TauCeti.vandermondeVec_apply, i₁, vandermondeVec_vecMul_eq_eval] using this
          have hyj : y ^ (j : ℕ) = (P j).eval x := by
            have := congr_arg (fun v ↦ v j) hy
            simpa [TauCeti.vandermondeVec_apply, vandermondeVec_vecMul_eq_eval] using this
          rw [IsRoot, eval_sub, eval_pow, ← hyj, ← hy1, sub_self]
        have hdeg_sub : (P j - P i₁ ^ (j : ℕ)).natDegree ≤ (K - 1) ^ 2 := by
          refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
          · have h1 : K - 1 ≤ (K - 1) * (K - 1) :=
              Nat.le_mul_of_pos_right (K - 1) (by omega)
            exact (hdegP j).trans (by simpa [sq] using h1)
          · refine (natDegree_pow_le).trans ?_
            have hjle : (j : ℕ) ≤ K - 1 := Nat.le_sub_one_of_lt j.isLt
            calc
              (j : ℕ) * (P i₁).natDegree ≤ (K - 1) * (K - 1) :=
                Nat.mul_le_mul hjle (hdegP i₁)
              _ = (K - 1) ^ 2 := (sq (K - 1)).symm
        exact sub_eq_zero.mp (eq_zero_of_forall_mem_isRoot (lt_of_le_of_lt hdeg_sub hscard) hroot)
      have hdeg1 : (P i₁).natDegree ≤ 1 := by
        by_contra hgt
        have hge2 : 2 ≤ (P i₁).natDegree := Nat.lt_of_not_le hgt
        have hPi1_ne : P i₁ ≠ 0 := fun hz ↦ by simp [hz] at hge2
        let jlast : Fin K := ⟨K - 1, by omega⟩
        have hpow_deg := natDegree_pow (P i₁) (K - 1)
        have hpow_eq : P i₁ ^ (K - 1) = P jlast := (hPj jlast).symm
        rw [hpow_eq] at hpow_deg
        have hle := hpow_deg.symm.le.trans (hdegP jlast)
        have hKpos : 0 < K - 1 := by omega
        have hle1 : (P i₁).natDegree ≤ 1 :=
          Nat.le_of_mul_le_mul_left (by simpa using hle) hKpos
        omega
      let t₀ : F := (P i₁).coeff 0
      let t₁ : F := (P i₁).coeff 1
      have hPi1_eq : P i₁ = C t₀ + C t₁ * X := by
        rw [eq_X_add_C_of_natDegree_le_one hdeg1]
        ring
      refine ⟨t₀, t₁, ?_⟩
      have hvec : TauCeti.vandermondeVec K (X : F[X]) ᵥ* T.map C =
          TauCeti.vandermondeVec K (X : F[X]) ᵥ* (Matrix.genUpperPascal K t₀ t₁).map C := by
        ext j
        rw [genUpperPascal_map_C, Matrix.vandermondeVec_vecMul_genUpperPascal,
          TauCeti.vandermondeVec_apply, ← hPi1_eq, ← hPj j]
        simp only [P, Matrix.vecMul, dotProduct, TauCeti.vandermondeVec_apply, Matrix.map_apply,
          mul_comm]
      ext i j
      rw [← coeff_vandermondeVec_X_vecMul_map_C T i j,
        ← coeff_vandermondeVec_X_vecMul_map_C (Matrix.genUpperPascal K t₀ t₁) i j, hvec]
  · rintro ⟨t₀, t₁, rfl⟩ x _
    exact ⟨t₀ + t₁ * x, (Matrix.vandermondeVec_vecMul_genUpperPascal x K t₀ t₁).symm⟩

/-- **Theorem 1 (`\label{eq:theorem}`):** Over any infinite field `F`, a `K × K` matrix `T` maps
every Vandermonde row vector `TauCeti.vandermondeVec K x` (`x : F`) to another Vandermonde row
vector `TauCeti.vandermondeVec K y` if and only if `T = Matrix.genUpperPascal K t₀ t₁` for some
`t₀, t₁ : F`. -/
theorem vandermonde_to_vandermonde_iff {F : Type*} [Field F] [Infinite F]
    (K : ℕ) (T : Matrix (Fin K) (Fin K) F) :
    (∀ x : F, ∃ y : F, TauCeti.vandermondeVec K y = TauCeti.vandermondeVec K x ᵥ* T) ↔
      ∃ t₀ t₁ : F, T = Matrix.genUpperPascal K t₀ t₁ := by
  have hS : K = 0 ∨ (Set.univ : Set F).Infinite ∨ (K - 1) ^ 2 < (Set.univ : Set F).ncard :=
    .inr (.inl Set.infinite_univ)
  simpa using vandermonde_to_vandermonde_on_set_iff (T := T) hS

/-- **Matrix Vandermonde-to-Vandermonde classification:** Over any field `F`, for an injective
node vector `x : Fin N → F` with `K = 0` or `(K - 1) ^ 2 < N`, there exists `y : Fin N → F`
satisfying `Matrix.vandermondeMat x K * T = Matrix.vandermondeMat y K` if and only if
`T = Matrix.genUpperPascal K t₀ t₁` for some `t₀, t₁ : F`. -/
theorem vandermondeMat_mul_eq_iff_exists_genUpperPascal {F : Type*} [Field F] {N K : ℕ}
    {x : Fin N → F} {T : Matrix (Fin K) (Fin K) F}
    (hx : Function.Injective x) (hN : K = 0 ∨ (K - 1) ^ 2 < N) :
    (∃ y : Fin N → F, Matrix.vandermondeMat x K * T = Matrix.vandermondeMat y K) ↔
      ∃ t₀ t₁ : F, T = Matrix.genUpperPascal K t₀ t₁ := by
  constructor
  · rintro ⟨y, hy⟩
    have hncard : (Set.range x).ncard = N := by
      rw [← Set.image_univ, Set.ncard_image_of_injective _ hx, Set.ncard_univ, Nat.card_fin]
    have hS : K = 0 ∨ (Set.range x).Infinite ∨ (K - 1) ^ 2 < (Set.range x).ncard := by
      rcases hN with rfl | hlt
      · exact .inl rfl
      · exact .inr (.inr (by rwa [hncard]))
    refine (vandermonde_to_vandermonde_on_set_iff hS).mp ?_
    rintro z ⟨i, rfl⟩
    refine ⟨y i, ?_⟩
    ext j
    have hij := congr_arg (fun M ↦ M i j) hy
    simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct, TauCeti.vandermondeVec_apply,
      Matrix.vandermondeMat_apply] using hij.symm
  · rintro ⟨t₀, t₁, rfl⟩
    exact ⟨fun i ↦ t₀ + t₁ * x i, Matrix.vandermondeMat_mul_genUpperPascal x K t₀ t₁⟩

/-- Affine shift-and-scale equivalence on sample-location vectors `x, x' : Fin N → ℝ`: there
exist `t₀, t₁ : ℝ` with `t₁ ≠ 0` such that `x' i = t₀ + t₁ * x i` for all `i : Fin N`. -/
def IsPascalEquivalent {N : ℕ} (x x' : Fin N → ℝ) : Prop :=
  ∃ t₀ t₁ : ℝ, t₁ ≠ 0 ∧ x' = fun i ↦ t₀ + t₁ * x i

/-- Definitional characterization of `IsPascalEquivalent`. -/
theorem isPascalEquivalent_def {N : ℕ} (x x' : Fin N → ℝ) :
    IsPascalEquivalent x x' ↔ ∃ t₀ t₁ : ℝ, t₁ ≠ 0 ∧ x' = fun i ↦ t₀ + t₁ * x i :=
  Iff.rfl

/-- Characterization of `IsPascalEquivalent x x'` as non-degenerate affine equivalence. -/
@[simp]
theorem isPascalEquivalent_iff {N : ℕ} (x x' : Fin N → ℝ) :
    IsPascalEquivalent x x' ↔ ∃ t₀ t₁ : ℝ, t₁ ≠ 0 ∧ x' = fun i ↦ t₀ + t₁ * x i :=
  Iff.rfl

/-- `IsPascalEquivalent` is an equivalence relation on `Fin N → ℝ`. -/
theorem equivalence_isPascalEquivalent {N : ℕ} :
    Equivalence (IsPascalEquivalent (N := N)) where
  refl x := ⟨0, 1, one_ne_zero, by ext i; ring⟩
  symm := by
    rintro x x' ⟨t₀, t₁, ht₁, rfl⟩
    refine ⟨-t₀ / t₁, t₁⁻¹, inv_ne_zero ht₁, ?_⟩
    ext i
    field_simp
    ring
  trans := by
    rintro x₁ x₂ x₃ ⟨t₀, t₁, ht₁, rfl⟩ ⟨s₀, s₁, hs₁, rfl⟩
    refine ⟨s₀ + s₁ * t₀, s₁ * t₁, mul_ne_zero hs₁ ht₁, ?_⟩
    ext i
    ring

/-- Any node vector `x'` affinely equivalent to `x` (`IsPascalEquivalent x x'`) admits a
corresponding coefficient matrix `W'` realizing the same blind polynomial factorization
`IsBlindPolyFactorization Y x' W'`. -/
theorem isBlindPolyFactorization_of_isPascalEquivalent {N K L : ℕ}
    {Y : Matrix (Fin N) (Fin L) ℝ} {x x' : Fin N → ℝ} {W : Matrix (Fin K) (Fin L) ℝ}
    (hY : IsBlindPolyFactorization Y x W) (hxx' : IsPascalEquivalent x x') :
    ∃ W' : Matrix (Fin K) (Fin L) ℝ, IsBlindPolyFactorization Y x' W' := by
  rcases hxx' with ⟨t₀, t₁, ht₁, rfl⟩
  refine ⟨Matrix.genUpperPascal K (-t₀ / t₁) t₁⁻¹ * W, ?_⟩
  rw [isBlindPolyFactorization_iff, ← Matrix.vandermondeMat_mul_genUpperPascal x K t₀ t₁,
    Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.genUpperPascal K t₀ t₁),
    Matrix.genUpperPascal_mul_inv K ht₁, Matrix.one_mul, ← isBlindPolyFactorization_iff]
  exact hY

private lemma two_le_imp_sq_pred_lt_imp_le {K N : ℕ} (hK : 2 ≤ K) (hN : (K - 1) ^ 2 < N) :
    K ≤ N := by
  have h1 : 1 ≤ K - 1 := by omega
  have h2 : K - 1 ≤ (K - 1) * (K - 1) := Nat.le_mul_of_pos_right (K - 1) h1
  rw [← sq] at h2
  omega

/-- **Identifiability of blind polynomial regression.** Under `2 ≤ K`, `(K - 1) ^ 2 < N`,
pairwise distinct sample locations `Function.Injective x`, full row rank `W.rank = K`, and
`IsBlindPolyFactorization Y x W`, a pair `(x', W')` satisfies `IsBlindPolyFactorization Y x' W'`
if and only if `x' = fun i ↦ t₀ + t₁ * x i` and
`W' = Matrix.genUpperPascal K (-t₀ / t₁) t₁⁻¹ * W` for some `t₀, t₁ : ℝ` with `t₁ ≠ 0`. In
particular, `x` and `x'` are `IsPascalEquivalent`. -/
theorem identifiability_of_blindPolyFactorization {N K L : ℕ}
    {Y : Matrix (Fin N) (Fin L) ℝ} {x : Fin N → ℝ} {W : Matrix (Fin K) (Fin L) ℝ}
    (hK : 2 ≤ K) (hN : (K - 1) ^ 2 < N) (hx : Function.Injective x)
    (hW : W.rank = K) (hY : IsBlindPolyFactorization Y x W)
    (x' : Fin N → ℝ) (W' : Matrix (Fin K) (Fin L) ℝ) :
    (IsBlindPolyFactorization Y x' W' ↔
      ∃ t₀ t₁ : ℝ, t₁ ≠ 0 ∧ x' = (fun i ↦ t₀ + t₁ * x i) ∧
        W' = Matrix.genUpperPascal K (-t₀ / t₁) t₁⁻¹ * W) ∧
    (IsBlindPolyFactorization Y x' W' → IsPascalEquivalent x x') := by
  have hiff : IsBlindPolyFactorization Y x' W' ↔
      ∃ t₀ t₁ : ℝ, t₁ ≠ 0 ∧ x' = (fun i ↦ t₀ + t₁ * x i) ∧
        W' = Matrix.genUpperPascal K (-t₀ / t₁) t₁⁻¹ * W := by
    constructor
    · intro hY'
      have hKN : K ≤ N := two_le_imp_sq_pred_lt_imp_le hK hN
      set V := Matrix.vandermondeMat x K
      set V' := Matrix.vandermondeMat x' K
      have hVinj : Function.Injective V.mulVec :=
        Matrix.mulVec_injective_vandermondeMat_of_injective hx (by simpa using hKN)
      have hVrank : V.rank = K :=
        Matrix.rank_vandermondeMat_of_injective hx (by simpa using hKN)
      have hWcard : W.rank = Fintype.card (Fin K) := by simpa using hW
      have hWWt : IsUnit (W * Wᵀ) := by
        have h := (Matrix.isUnit_self_mul_conjTranspose_iff_rank_eq_card W).mpr hWcard
        rwa [conjTranspose_eq_transpose_real] at h
      have hWWtdet : IsUnit (W * Wᵀ).det := (Matrix.isUnit_iff_isUnit_det _).mp hWWt
      let Rinv : Matrix (Fin L) (Fin K) ℝ := Wᵀ * (W * Wᵀ)⁻¹
      have hWR : W * Rinv = 1 := by
        rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hWWtdet]
      have hVeq : V * W = V' * W' :=
        (isBlindPolyFactorization_iff Y x W).mp hY ▸
          (isBlindPolyFactorization_iff Y x' W').mp hY'
      let M : Matrix (Fin K) (Fin K) ℝ := W' * Rinv
      have hVM : V = V' * M := by
        calc
          V = V * 1 := (Matrix.mul_one V).symm
          _ = V * (W * Rinv) := by rw [hWR]
          _ = (V * W) * Rinv := (Matrix.mul_assoc V W Rinv).symm
          _ = (V' * W') * Rinv := by rw [hVeq]
          _ = V' * M := Matrix.mul_assoc V' W' Rinv
      have hMrank : M.rank = Fintype.card (Fin K) := by
        refine le_antisymm M.rank_le_card_width ?_
        calc
          Fintype.card (Fin K) = K := Fintype.card_fin K
          _ = V.rank := hVrank.symm
          _ = (V' * M).rank := by rw [hVM]
          _ ≤ M.rank := Matrix.rank_mul_le_right V' M
      have hMunit : IsUnit M :=
        Matrix.mulVec_injective_iff_isUnit.mp
          ((Matrix.rank_eq_card_iff_mulVec_injective M).mp hMrank)
      have hMdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hMunit
      let T : Matrix (Fin K) (Fin K) ℝ := M⁻¹
      have hVT : V * T = V' := by
        rw [hVM, Matrix.mul_assoc, Matrix.mul_nonsing_inv M hMdet, Matrix.mul_one]
      have hN' : K = 0 ∨ (K - 1) ^ 2 < N := .inr hN
      obtain ⟨t₀, t₁, hT_eq⟩ :=
        (vandermondeMat_mul_eq_iff_exists_genUpperPascal hx hN').mp ⟨x', hVT⟩
      have hTunit : IsUnit T := by
        refine ⟨⟨T, M, Matrix.nonsing_inv_mul M hMdet, Matrix.mul_nonsing_inv M hMdet⟩, rfl⟩
      rw [hT_eq, Matrix.isUnit_genUpperPascal_iff] at hTunit
      have ht₁ : t₁ ≠ 0 := hTunit.resolve_left (by omega)
      have hx' : x' = fun i ↦ t₀ + t₁ * x i := by
        have hmat : Matrix.vandermondeMat x' K =
            Matrix.vandermondeMat (fun i ↦ t₀ + t₁ * x i) K := by
          change V' = Matrix.vandermondeMat (fun i ↦ t₀ + t₁ * x i) K
          rw [← hVT, hT_eq]
          exact Matrix.vandermondeMat_mul_genUpperPascal x K t₀ t₁
        ext i
        let i₁ : Fin K := ⟨1, by omega⟩
        have hi₁ := congr_arg (fun A ↦ A i i₁) hmat
        simpa [Matrix.vandermondeMat_apply, i₁] using hi₁
      have hWeq : W = T * W' := by
        have hVW : V * W = V * (T * W') := by
          rw [hVeq, ← hVT, Matrix.mul_assoc]
        ext k j
        have hcol : V *ᵥ (fun r ↦ W r j) = V *ᵥ (fun r ↦ (T * W') r j) := by
          ext i
          have hij := congr_arg (fun A ↦ A i j) hVW
          simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using hij
        exact congr_fun (hVinj hcol) k
      have hTdet : IsUnit T.det := by
        refine (Matrix.isUnit_iff_isUnit_det T).mp ?_
        rw [hT_eq, Matrix.isUnit_genUpperPascal_iff]
        exact .inr ht₁
      have hW' : W' = Matrix.genUpperPascal K (-t₀ / t₁) t₁⁻¹ * W := by
        calc
          W' = 1 * W' := (Matrix.one_mul W').symm
          _ = (T⁻¹ * T) * W' := by rw [Matrix.nonsing_inv_mul T hTdet]
          _ = T⁻¹ * (T * W') := Matrix.mul_assoc T⁻¹ T W'
          _ = T⁻¹ * W := by rw [← hWeq]
          _ = Matrix.genUpperPascal K (-t₀ / t₁) t₁⁻¹ * W := by
                rw [hT_eq, Matrix.inv_genUpperPascal K ht₁]
      exact ⟨t₀, t₁, ht₁, hx', hW'⟩
    · rintro ⟨t₀, t₁, ht₁, rfl, rfl⟩
      rw [isBlindPolyFactorization_iff, ← Matrix.vandermondeMat_mul_genUpperPascal x K t₀ t₁,
        Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.genUpperPascal K t₀ t₁),
        Matrix.genUpperPascal_mul_inv K ht₁, Matrix.one_mul, ← isBlindPolyFactorization_iff]
      exact hY
  refine ⟨hiff, fun hY' ↦ ?_⟩
  obtain ⟨t₀, t₁, ht₁, hx', _⟩ := hiff.mp hY'
  exact ⟨t₀, t₁, ht₁, hx'⟩

end Identifiability

/-! ### 5. Errata counterexamples for Section 3 -/

section Errata

/-- Counterexample showing that `x` and `y` cannot vary independently in the Vandermonde relation
`TauCeti.vandermondeVec K y = TauCeti.vandermondeVec K x ᵥ* T` when `2 ≤ K`: `y = y(x)` must
depend on `x`. -/
theorem errata_independent_xy_vandermonde_false {K : ℕ} (hK : 2 ≤ K) :
    ¬ ∃ T : Matrix (Fin K) (Fin K) ℝ,
      ∀ x y : ℝ, TauCeti.vandermondeVec K y = TauCeti.vandermondeVec K x ᵥ* T := by
  rintro ⟨T, hT⟩
  have h01 : TauCeti.vandermondeVec K (0 : ℝ) = TauCeti.vandermondeVec K (1 : ℝ) :=
    (hT 0 0).trans (hT 0 1).symm
  let i₁ : Fin K := ⟨1, by omega⟩
  have hi₁ := congr_arg (fun v ↦ v i₁) h01
  simp [TauCeti.vandermondeVec_apply, i₁] at hi₁

/-- Sharpness counterexample for `K = 3, N = 4 = (3 - 1) ^ 2` over `ℝ`: for injective
`x = ![0, 1, 2, -3]` and `x' = ![0, 1, 4, 9]`, there exists an invertible `3 × 3` matrix `T` with
`Matrix.vandermondeMat x 3 * T = Matrix.vandermondeMat x' 3` that is not of the form
`Matrix.genUpperPascal 3 t₀ t₁`. -/
theorem errata_small_N_non_pascal_vandermonde_inv :
    Function.Injective (![0, 1, 2, -3] : Fin 4 → ℝ) ∧
      Function.Injective (![0, 1, 4, 9] : Fin 4 → ℝ) ∧
      ∃ T : Matrix (Fin 3) (Fin 3) ℝ,
        IsUnit T ∧
          Matrix.vandermondeMat (![0, 1, 2, -3] : Fin 4 → ℝ) 3 * T =
            Matrix.vandermondeMat (![0, 1, 4, 9] : Fin 4 → ℝ) 3 ∧
          ¬ ∃ t₀ t₁ : ℝ, T = Matrix.genUpperPascal 3 t₀ t₁ := by
  refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all <;> linarith
  · fin_cases i <;> fin_cases j <;> simp_all
  let T : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![1, 0, 0], ![0, 0, -6], ![0, 1, 7]]
  let Tinv : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![1, 0, 0], ![0, 7 / 6, 1], ![0, -1 / 6, 0]]
  refine ⟨T, ⟨⟨T, Tinv, ?_, ?_⟩, rfl⟩, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [T, Tinv]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [T, Tinv]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, T] <;> norm_num
  · rintro ⟨t₀, t₁, hT⟩
    have h21 : T 2 1 = Matrix.genUpperPascal 3 t₀ t₁ 2 1 := congr_arg (fun M ↦ M 2 1) hT
    rw [Matrix.genUpperPascal_apply_of_gt t₀ t₁ (by decide : ((1 : Fin 3) : ℕ) < (2 : Fin 3))]
      at h21
    norm_num [T] at h21

/-- Sharpness counterexample at the quadratic threshold `N = 4 = (K - 1) ^ 2 > 3 = K` (`L = 3`):
for injective `x = ![0, 1, 2, -3]`, full-rank `W = 1`, and `Y = Matrix.vandermondeMat x 3 * W`,
there exists `W'` such that the injective vector `x' = ![0, 1, 4, 9]` (`x' i = (x i) ^ 2`) also
satisfies `IsBlindPolyFactorization Y x' W'` with `W.rank = 3`, even though
`¬ IsPascalEquivalent x x'`. This demonstrates that `(K - 1) ^ 2 < N` is sharp even when
`K < N` and `K ≤ L`. -/
theorem errata_small_N_non_pascal_factorization :
    let x : Fin 4 → ℝ := ![0, 1, 2, -3]
    let W : Matrix (Fin 3) (Fin 3) ℝ := 1
    let Y : Matrix (Fin 4) (Fin 3) ℝ := Matrix.vandermondeMat x 3 * W
    let x' : Fin 4 → ℝ := ![0, 1, 4, 9]
    Function.Injective x ∧ Function.Injective x' ∧
      ∃ W' : Matrix (Fin 3) (Fin 3) ℝ,
        IsBlindPolyFactorization Y x' W' ∧ W.rank = 3 ∧ ¬ IsPascalEquivalent x x' := by
  intro x W Y x'
  have hx : Function.Injective x := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [x] <;> norm_num at hij
  have hx' : Function.Injective x' := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [x']
  let W' : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![1, 0, 0], ![0, 7 / 6, 1], ![0, -1 / 6, 0]]
  refine ⟨hx, hx', W', ?_, ?_, ?_⟩
  · rw [isBlindPolyFactorization_iff]
    dsimp [Y, W]
    rw [Matrix.mul_one]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.vandermondeMat_apply, Matrix.mul_apply, Fin.sum_univ_three, x, x', W'] <;>
      norm_num
  · dsimp [W]
    rw [Matrix.rank_one, Fintype.card_fin]
  · rintro ⟨t₀, t₁, _, hxx'⟩
    have h0 : x' 0 = t₀ + t₁ * x 0 := congr_fun hxx' 0
    have h1 : x' 1 = t₀ + t₁ * x 1 := congr_fun hxx' 1
    have h2 : x' 2 = t₀ + t₁ * x 2 := congr_fun hxx' 2
    simp only [x, x', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
    linarith

end Errata

end Papers.arxiv_2210_11874
