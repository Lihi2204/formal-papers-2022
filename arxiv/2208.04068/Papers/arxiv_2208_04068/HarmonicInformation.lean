module

/- Source paper attribution (adapted work):
   Adapted from: Alexander Stotsky, "Systematic Review of Newton-Schulz Iterations with Unified
   Factorizations : Integration in the Richardson Method and Application to Robust Failure
   Detection in Electrical Networks", arXiv:2208.04068 (2022-08-08),
   https://arxiv.org/abs/2208.04068. Copyright (c) 2022 Alexander Stotsky, licensed under
   Creative Commons Attribution 4.0 International (CC BY 4.0:
   https://creativecommons.org/licenses/by/4.0/, legalcode:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original author is implied.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import PaperLib.NumericalAnalysis.SaddlePoint.Spectral
public import PaperLib.Probability.Queueing.HypoexponentialRate
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import PaperLib.NumericalAnalysis.LinearAlgebra.LowRankPreconditioning
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Harmonic Regressor Information Matrices and Missing-Data Rank Deficiency

Formalization of Section 1 (regressor least squares, normal equations, and Gram condition-number
squaring) and the harmonic-regressor and missing-data rank-deficiency results of Sections 5.1–5.2
of Alexander Stotsky, *Systematic Review of Newton-Schulz Iterations with Unified Factorizations :
Integration in the Richardson Method and Application to Robust Failure Detection in Electrical
Networks* (`arXiv:2208.04068 (2022-08-08)`).

## Main declarations

- `Papers.arxiv_2208_04068.lsRegressorError`,
  `Papers.arxiv_2208_04068.normalInfoMatrix`,
  `Papers.arxiv_2208_04068.normalRhsVec`,
  `Papers.arxiv_2208_04068.regressorDesignMatrix`,
  `Papers.arxiv_2208_04068.regressorRhsVec`:
  regressor least-squares mismatch, normal information matrix, normal right-hand-side vector,
  and design-matrix representation.
- `Papers.arxiv_2208_04068.transpose_regressorDesignMatrix_mul_self`,
  `Papers.arxiv_2208_04068.transpose_regressorDesignMatrix_mulVec_regressorRhsVec`,
  `Papers.arxiv_2208_04068.forall_lsRegressorError_le_iff_isLeastSquaresSol`,
  `Papers.arxiv_2208_04068.isLeastSquaresSol_regressorDesignMatrix_iff_normal_mulVec`,
  `Papers.arxiv_2208_04068.forall_lsRegressorError_le_iff_normal_mulVec`,
  `Papers.arxiv_2208_04068.lsRegressorError_tfae`,
  `Papers.arxiv_2208_04068.posDef_normalInfoMatrix_of_span`,
  `Papers.arxiv_2208_04068.normalInfoMatrix_mulVec_eq_iff_eq_of_noiseless`,
  `Papers.arxiv_2208_04068.transpose_mul_self_mulVec_eq_iff`,
  `Papers.arxiv_2208_04068.l2CondNumber_transpose_mul_self`,
  `Papers.arxiv_2208_04068.gram_system_equivalence`:
  three-way equivalence with `Matrix.IsLeastSquaresSol`, span SPD criterion, exact noiseless
  recovery, and Gram transformation SPD + condition-number squaring.
- `Papers.arxiv_2208_04068.harmonicRegressor`,
  `Papers.arxiv_2208_04068.movingWindowSet`,
  `Papers.arxiv_2208_04068.harmonicInfoMatrix`,
  `Papers.arxiv_2208_04068.posDef_harmonicInfoMatrix`,
  `Papers.arxiv_2208_04068.posDef_harmonicInfoMatrix_of_mul_lt_pi`:
  harmonic regressor, moving-window index set, harmonic information matrix, and positive
  definiteness under non-aliasing and window length `s ≥ 2 * m`.
- `Papers.arxiv_2208_04068.zeroCols`,
  `Papers.arxiv_2208_04068.zeroVecEntries`,
  `Papers.arxiv_2208_04068.rank_zeroCols_le`,
  `Papers.arxiv_2208_04068.rank_zeroCols_eq_of_isUnit`,
  `Papers.arxiv_2208_04068.rank_zeroCols_fin_ten_three`,
  `Papers.arxiv_2208_04068.rank_zeroCols_fin_ten_cols_three_four_five`:
  zeroed-column rank upper bound, exact rank drop for invertible matrices, and Section 5.2
  `10 × 10` rank-`7` specialization.

## Source correspondence

- `Review_Stotsky_1.tex` (`arXiv:2208.04068 (2022-08-08)`):
  - Section 1 (–, lines 196–226):
    `lsRegressorError`, `normalInfoMatrix`, `normalRhsVec`,
    `regressorDesignMatrix`, `regressorRhsVec`,
    `transpose_regressorDesignMatrix_mul_self`,
    `transpose_regressorDesignMatrix_mulVec_regressorRhsVec`,
    `forall_lsRegressorError_le_iff_isLeastSquaresSol`,
    `isLeastSquaresSol_regressorDesignMatrix_iff_normal_mulVec`,
    `forall_lsRegressorError_le_iff_normal_mulVec`, `lsRegressorError_tfae`,
    `isSymm_normalInfoMatrix`, `posSemidef_normalInfoMatrix`,
    `posDef_normalInfoMatrix_of_span`,
    `normalInfoMatrix_mulVec_eq_iff_eq_of_noiseless`,
    `transpose_mul_self_mulVec_eq_iff`, `l2CondNumber_transpose_mul_self`,
    `gram_system_equivalence`.
  - Section 5 (–, lines 556–595):
    `harmonicRegressor`, `movingWindowSet`, `card_movingWindowSet`,
    `harmonicInfoMatrix`, `posDef_harmonicInfoMatrix`,
    `posDef_harmonicInfoMatrix_of_mul_lt_pi`.
  - Sections 5.1–5.2 (lines 592–626):
    `zeroCols`, `zeroVecEntries`, `rank_zeroCols_le`,
    `rank_zeroCols_eq_of_isUnit`, `rank_zeroCols_fin_ten_three`,
    `rank_zeroCols_fin_ten_cols_three_four_five`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix
open scoped MatrixOrder Topology

namespace Papers.arxiv_2208_04068

/-! ### Section 1: Regressor Least Squares, Normal Equations, and Gram Conditioning -/

section LeastSquaresRegressors

variable {n : Type*}

/-- Sum-of-squares mismatch `∑ p ∈ s, (φ p ⬝ᵥ θ - y p) ^ 2` for regressor family `φ` and
observations `y` over finite index set `s`. -/
def lsRegressorError [Fintype n] (φ : ℕ → n → ℝ) (y : ℕ → ℝ) (s : Finset ℕ) (θ : n → ℝ) :
    ℝ :=
  ∑ p ∈ s, (φ p ⬝ᵥ θ - y p) ^ 2

/-- Definitional expansion of `Matrix.lsRegressorError`. -/
theorem lsRegressorError_def [Fintype n] (φ : ℕ → n → ℝ) (y : ℕ → ℝ) (s : Finset ℕ)
    (θ : n → ℝ) :
    lsRegressorError φ y s θ = ∑ p ∈ s, (φ p ⬝ᵥ θ - y p) ^ 2 :=
  rfl

/-- Over the empty sample set, `Matrix.lsRegressorError` vanishes. -/
@[simp, grind =]
theorem lsRegressorError_empty [Fintype n] (φ : ℕ → n → ℝ) (y : ℕ → ℝ) (θ : n → ℝ) :
    lsRegressorError φ y ∅ θ = 0 := by
  simp [lsRegressorError_def]

/-- `Matrix.lsRegressorError` is always nonnegative. -/
theorem lsRegressorError_nonneg [Fintype n] (φ : ℕ → n → ℝ) (y : ℕ → ℝ) (s : Finset ℕ)
    (θ : n → ℝ) : 0 ≤ lsRegressorError φ y s θ :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Least-squares normal information matrix `∑ p ∈ s, vecMulVec (φ p) (φ p)`. -/
def normalInfoMatrix (φ : ℕ → n → ℝ) (s : Finset ℕ) : Matrix n n ℝ :=
  ∑ p ∈ s, Matrix.vecMulVec (φ p) (φ p)

/-- Definitional expansion of `Matrix.normalInfoMatrix`. -/
theorem normalInfoMatrix_def (φ : ℕ → n → ℝ) (s : Finset ℕ) :
    normalInfoMatrix φ s = ∑ p ∈ s, Matrix.vecMulVec (φ p) (φ p) :=
  rfl

/-- Over the empty sample set, `Matrix.normalInfoMatrix` vanishes. -/
@[simp, grind =]
theorem normalInfoMatrix_empty (φ : ℕ → n → ℝ) : normalInfoMatrix φ ∅ = 0 := by
  simp [normalInfoMatrix_def]

/-- Entrywise formula for `Matrix.normalInfoMatrix`. -/
@[simp, grind =]
theorem normalInfoMatrix_apply (φ : ℕ → n → ℝ) (s : Finset ℕ) (i j : n) :
    normalInfoMatrix φ s i j = ∑ p ∈ s, φ p i * φ p j := by
  simp [normalInfoMatrix_def, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- Normal-equations right-hand-side vector `∑ p ∈ s, y p • φ p`. -/
def normalRhsVec (φ : ℕ → n → ℝ) (y : ℕ → ℝ) (s : Finset ℕ) : n → ℝ :=
  ∑ p ∈ s, y p • φ p

/-- Definitional expansion of `Matrix.normalRhsVec`. -/
theorem normalRhsVec_def (φ : ℕ → n → ℝ) (y : ℕ → ℝ) (s : Finset ℕ) :
    normalRhsVec φ y s = ∑ p ∈ s, y p • φ p :=
  rfl

/-- Over the empty sample set, `Matrix.normalRhsVec` vanishes. -/
@[simp, grind =]
theorem normalRhsVec_empty (φ : ℕ → n → ℝ) (y : ℕ → ℝ) : normalRhsVec φ y ∅ = 0 := by
  simp [normalRhsVec_def]

/-- For zero observations, `Matrix.normalRhsVec` vanishes. -/
@[simp, grind =]
theorem normalRhsVec_zero_right (φ : ℕ → n → ℝ) (s : Finset ℕ) : normalRhsVec φ 0 s = 0 := by
  simp [normalRhsVec_def]

/-- Entrywise evaluation of `Matrix.normalRhsVec`. -/
@[simp, grind =]
theorem normalRhsVec_apply (φ : ℕ → n → ℝ) (y : ℕ → ℝ) (s : Finset ℕ) (i : n) :
    normalRhsVec φ y s i = ∑ p ∈ s, y p * φ p i := by
  simp [normalRhsVec_def, Finset.sum_apply, smul_eq_mul]

/-- Design matrix whose rows are `φ p` for `p ∈ s`. -/
def regressorDesignMatrix (φ : ℕ → n → ℝ) (s : Finset ℕ) : Matrix s n ℝ :=
  Matrix.of fun p j ↦ φ p.1 j

/-- Definitional expansion of `Matrix.regressorDesignMatrix`. -/
theorem regressorDesignMatrix_def (φ : ℕ → n → ℝ) (s : Finset ℕ) :
    regressorDesignMatrix φ s = Matrix.of fun p j ↦ φ p.1 j :=
  rfl

/-- Entrywise evaluation of `Matrix.regressorDesignMatrix`. -/
@[simp, grind =]
theorem regressorDesignMatrix_apply (φ : ℕ → n → ℝ) (s : Finset ℕ) (p : s) (j : n) :
    regressorDesignMatrix φ s p j = φ p.1 j :=
  rfl

/-- Observation vector indexed by `p : s`. -/
def regressorRhsVec (y : ℕ → ℝ) (s : Finset ℕ) : s → ℝ :=
  fun p ↦ y p.1

/-- Definitional expansion of `Matrix.regressorRhsVec`. -/
theorem regressorRhsVec_def (y : ℕ → ℝ) (s : Finset ℕ) :
    regressorRhsVec y s = fun p ↦ y p.1 :=
  rfl

/-- Entrywise evaluation of `Matrix.regressorRhsVec`. -/
@[simp, grind =]
theorem regressorRhsVec_apply (y : ℕ → ℝ) (s : Finset ℕ) (p : s) :
    regressorRhsVec y s p = y p.1 :=
  rfl

/-- Gram identity: `(regressorDesignMatrix φ s)ᵀ * regressorDesignMatrix φ s =
normalInfoMatrix φ s`. -/
theorem transpose_regressorDesignMatrix_mul_self (φ : ℕ → n → ℝ) (s : Finset ℕ) :
    (regressorDesignMatrix φ s)ᵀ * regressorDesignMatrix φ s = normalInfoMatrix φ s := by
  ext i j
  rw [Matrix.mul_apply, normalInfoMatrix_apply]
  simp only [transpose_apply, regressorDesignMatrix_apply]
  exact Finset.sum_coe_sort s fun p ↦ φ p i * φ p j

/-- Right-hand-side identity: `(regressorDesignMatrix φ s)ᵀ *ᵥ regressorRhsVec y s =
normalRhsVec φ y s`. -/
theorem transpose_regressorDesignMatrix_mulVec_regressorRhsVec (φ : ℕ → n → ℝ) (y : ℕ → ℝ)
    (s : Finset ℕ) :
    (regressorDesignMatrix φ s)ᵀ *ᵥ regressorRhsVec y s = normalRhsVec φ y s := by
  ext i
  rw [mulVec, dotProduct, normalRhsVec_apply]
  simp only [transpose_apply, regressorDesignMatrix_apply, regressorRhsVec_apply]
  exact (Finset.sum_coe_sort s fun p ↦ φ p i * y p).trans
    (Finset.sum_congr rfl fun p _ ↦ mul_comm (φ p i) (y p))

/-- `Matrix.normalInfoMatrix φ s` is symmetric. -/
theorem isSymm_normalInfoMatrix (φ : ℕ → n → ℝ) (s : Finset ℕ) :
    (normalInfoMatrix φ s).IsSymm := by
  rw [IsSymm]
  ext i j
  simp only [transpose_apply, normalInfoMatrix_apply]
  exact Finset.sum_congr rfl fun p _ ↦ mul_comm (φ p j) (φ p i)

section FintypeDomain

variable [Fintype n]

/-- Action of `Matrix.normalInfoMatrix φ s` on a vector `θ`:
`normalInfoMatrix φ s *ᵥ θ = ∑ p ∈ s, (φ p ⬝ᵥ θ) • φ p`. -/
theorem mulVec_normalInfoMatrix (φ : ℕ → n → ℝ) (s : Finset ℕ) (θ : n → ℝ) :
    normalInfoMatrix φ s *ᵥ θ = ∑ p ∈ s, (φ p ⬝ᵥ θ) • φ p := by
  ext i
  rw [mulVec, dotProduct, Finset.sum_apply]
  simp only [normalInfoMatrix_apply, Finset.sum_mul, Pi.smul_apply, smul_eq_mul, dotProduct]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Bilinear form of `Matrix.normalInfoMatrix φ s`:
`c ⬝ᵥ (normalInfoMatrix φ s *ᵥ d) = ∑ p ∈ s, (φ p ⬝ᵥ c) * (φ p ⬝ᵥ d)`. -/
theorem dotProduct_mulVec_normalInfoMatrix (φ : ℕ → n → ℝ) (s : Finset ℕ) (c d : n → ℝ) :
    c ⬝ᵥ (normalInfoMatrix φ s *ᵥ d) = ∑ p ∈ s, (φ p ⬝ᵥ c) * (φ p ⬝ᵥ d) := by
  rw [mulVec_normalInfoMatrix, dotProduct]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  calc ∑ i, c i * ((φ p ⬝ᵥ d) * φ p i)
      = ∑ i, (φ p i * c i) * (φ p ⬝ᵥ d) := Finset.sum_congr rfl fun i _ ↦ by ring
    _ = (φ p ⬝ᵥ c) * (φ p ⬝ᵥ d) := (Finset.sum_mul _ _ _).symm

/-- Quadratic form of `Matrix.normalInfoMatrix φ s`:
`c ⬝ᵥ (normalInfoMatrix φ s *ᵥ c) = ∑ p ∈ s, (φ p ⬝ᵥ c) ^ 2`. -/
theorem dotProduct_mulVec_normalInfoMatrix_self (φ : ℕ → n → ℝ) (s : Finset ℕ) (c : n → ℝ) :
    c ⬝ᵥ (normalInfoMatrix φ s *ᵥ c) = ∑ p ∈ s, (φ p ⬝ᵥ c) ^ 2 := by
  rw [dotProduct_mulVec_normalInfoMatrix]
  exact Finset.sum_congr rfl fun p _ ↦ (sq (φ p ⬝ᵥ c)).symm

omit [Fintype n] in
/-- `Matrix.normalInfoMatrix φ s` is positive semidefinite. -/
theorem posSemidef_normalInfoMatrix [Finite n] (φ : ℕ → n → ℝ) (s : Finset ℕ) :
    (normalInfoMatrix φ s).PosSemidef :=
  posSemidef_sum s fun p _ ↦ by
    simpa only [star_trivial] using posSemidef_vecMulVec_self_star (φ p)

/-- Spanning / persistent excitation criterion for positive definiteness of
`Matrix.normalInfoMatrix`: if every nonzero vector `c` has nonzero inner product with `φ p` for
some `p ∈ s`, then `normalInfoMatrix φ s` is positive definite. -/
theorem posDef_normalInfoMatrix_of_span (φ : ℕ → n → ℝ) (s : Finset ℕ)
    (hspan : ∀ c : n → ℝ, c ≠ 0 → ∃ p ∈ s, φ p ⬝ᵥ c ≠ 0) :
    (normalInfoMatrix φ s).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos
    (isHermitian_iff_isSymm.mpr (isSymm_normalInfoMatrix φ s)) fun c hc ↦ ?_
  rw [star_trivial, dotProduct_mulVec_normalInfoMatrix_self]
  obtain ⟨p, hp, hne⟩ := hspan c hc
  exact lt_of_lt_of_le (sq_pos_iff.mpr hne)
    (Finset.single_le_sum (fun q _ ↦ sq_nonneg (φ q ⬝ᵥ c)) hp)

/-- Squared Euclidean residual of `regressorDesignMatrix φ s` against `regressorRhsVec y s` equals
`lsRegressorError φ y s θ`. -/
theorem norm_toEuclideanLin_regressorDesignMatrix_sub_sq [DecidableEq n] (φ : ℕ → n → ℝ)
    (y : ℕ → ℝ) (s : Finset ℕ) (θ : n → ℝ) :
    ‖(regressorDesignMatrix φ s).toEuclideanLin (WithLp.toLp 2 θ) -
        WithLp.toLp 2 (regressorRhsVec y s)‖ ^ 2 =
      lsRegressorError φ y s θ := by
  rw [EuclideanSpace.norm_sq_eq, lsRegressorError_def]
  have hsum : (∑ p : s,
      ‖((regressorDesignMatrix φ s).toEuclideanLin (WithLp.toLp 2 θ) -
          WithLp.toLp 2 (regressorRhsVec y s)) p‖ ^ 2) =
      ∑ p : s, (φ p.1 ⬝ᵥ θ - y p.1) ^ 2 := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hcoord : ((regressorDesignMatrix φ s).toEuclideanLin (WithLp.toLp 2 θ) -
        WithLp.toLp 2 (regressorRhsVec y s)) p = φ p.1 ⬝ᵥ θ - y p.1 := by
      simp [toLpLin_apply, mulVec, dotProduct]
    rw [hcoord, Real.norm_eq_abs, sq_abs]
  rw [hsum]
  exact Finset.sum_coe_sort s fun p ↦ (φ p ⬝ᵥ θ - y p) ^ 2

/-- Variational equivalence between minimizing `Matrix.lsRegressorError` and
`Matrix.IsLeastSquaresSol` for `Matrix.regressorDesignMatrix`. -/
theorem forall_lsRegressorError_le_iff_isLeastSquaresSol [DecidableEq n] (φ : ℕ → n → ℝ)
    (y : ℕ → ℝ) (s : Finset ℕ) (θ : n → ℝ) :
    (∀ θ' : n → ℝ, lsRegressorError φ y s θ ≤ lsRegressorError φ y s θ') ↔
      (regressorDesignMatrix φ s).IsLeastSquaresSol
        (WithLp.toLp 2 (regressorRhsVec y s)) (WithLp.toLp 2 θ) := by
  rw [isLeastSquaresSol_iff]
  refine ⟨fun hmin x' ↦ ?_, fun hls θ' ↦ ?_⟩
  · refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_toEuclideanLin_regressorDesignMatrix_sub_sq]
    have hx' : x' = WithLp.toLp 2 x'.ofLp := rfl
    rw [hx', norm_toEuclideanLin_regressorDesignMatrix_sub_sq]
    exact hmin x'.ofLp
  · have hnorm := hls (WithLp.toLp 2 θ')
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    rwa [norm_toEuclideanLin_regressorDesignMatrix_sub_sq,
      norm_toEuclideanLin_regressorDesignMatrix_sub_sq] at hsq

/-- Normal-equations equivalence for `Matrix.regressorDesignMatrix`:
`(regressorDesignMatrix φ s).IsLeastSquaresSol (WithLp.toLp 2 (regressorRhsVec y s))
(WithLp.toLp 2 θ) ↔ normalInfoMatrix φ s *ᵥ θ = normalRhsVec φ y s`. -/
theorem isLeastSquaresSol_regressorDesignMatrix_iff_normal_mulVec [DecidableEq n]
    (φ : ℕ → n → ℝ) (y : ℕ → ℝ) (s : Finset ℕ) (θ : n → ℝ) :
    (regressorDesignMatrix φ s).IsLeastSquaresSol
        (WithLp.toLp 2 (regressorRhsVec y s)) (WithLp.toLp 2 θ) ↔
      normalInfoMatrix φ s *ᵥ θ = normalRhsVec φ y s := by
  rw [isLeastSquaresSol_iff_normal_mulVec, conjTranspose_eq_transpose_of_trivial,
    transpose_regressorDesignMatrix_mul_self,
    transpose_regressorDesignMatrix_mulVec_regressorRhsVec]

/-- Direct equivalence between minimizing `Matrix.lsRegressorError` and solving the normal
equations `normalInfoMatrix φ s *ᵥ θ = normalRhsVec φ y s`. -/
theorem forall_lsRegressorError_le_iff_normal_mulVec (φ : ℕ → n → ℝ) (y : ℕ → ℝ) (s : Finset ℕ)
    (θ : n → ℝ) :
    (∀ θ' : n → ℝ, lsRegressorError φ y s θ ≤ lsRegressorError φ y s θ') ↔
      normalInfoMatrix φ s *ᵥ θ = normalRhsVec φ y s := by
  classical
  exact (forall_lsRegressorError_le_iff_isLeastSquaresSol φ y s θ).trans
    (isLeastSquaresSol_regressorDesignMatrix_iff_normal_mulVec φ y s θ)

/-- Three-way equivalence (`List.TFAE`) for regressor least squares: minimizing
`lsRegressorError`, `IsLeastSquaresSol` of the design matrix, and the normal equations
`normalInfoMatrix φ s *ᵥ θ = normalRhsVec φ y s`. -/
theorem lsRegressorError_tfae [DecidableEq n] (φ : ℕ → n → ℝ) (y : ℕ → ℝ) (s : Finset ℕ)
    (θ : n → ℝ) :
    List.TFAE [∀ θ' : n → ℝ, lsRegressorError φ y s θ ≤ lsRegressorError φ y s θ',
      (regressorDesignMatrix φ s).IsLeastSquaresSol
        (WithLp.toLp 2 (regressorRhsVec y s)) (WithLp.toLp 2 θ),
      normalInfoMatrix φ s *ᵥ θ = normalRhsVec φ y s] := by
  tfae_have 1 ↔ 2 := forall_lsRegressorError_le_iff_isLeastSquaresSol φ y s θ
  tfae_have 2 ↔ 3 := isLeastSquaresSol_regressorDesignMatrix_iff_normal_mulVec φ y s θ
  tfae_finish

/-- Exact noiseless parameter recovery from the normal equations: if `y p = φ p ⬝ᵥ θ_star` for
all `p ∈ s` and `normalInfoMatrix φ s` is invertible, then `θ` solves the normal system if and
only if `θ = θ_star`. -/
theorem normalInfoMatrix_mulVec_eq_iff_eq_of_noiseless [DecidableEq n] (φ : ℕ → n → ℝ)
    (y : ℕ → ℝ) (s : Finset ℕ) (θ_star θ : n → ℝ) (hy : ∀ p ∈ s, y p = φ p ⬝ᵥ θ_star)
    (hunit : IsUnit (normalInfoMatrix φ s)) :
    normalInfoMatrix φ s *ᵥ θ = normalRhsVec φ y s ↔ θ = θ_star := by
  have hrhs : normalRhsVec φ y s = normalInfoMatrix φ s *ᵥ θ_star := by
    rw [mulVec_normalInfoMatrix, normalRhsVec_def]
    exact Finset.sum_congr rfl fun p hp ↦ by rw [hy p hp]
  rw [hrhs]
  exact (mulVec_injective_iff_isUnit.mpr hunit).eq_iff

end FintypeDomain

section GramTransformation

variable [Fintype n] [DecidableEq n]

/-- Equivalence of the Gram system `(Aᵀ * A) *ᵥ θ = Aᵀ *ᵥ b` with `A *ᵥ θ = b` when `A` is
invertible. -/
theorem transpose_mul_self_mulVec_eq_iff {A : Matrix n n ℝ} (hA : IsUnit A) (θ b : n → ℝ) :
    (Aᵀ * A) *ᵥ θ = Aᵀ *ᵥ b ↔ A *ᵥ θ = b := by
  rw [← mulVec_mulVec]
  exact (mulVec_injective_iff_isUnit.mpr ((isUnit_transpose (A := A)).mpr hA)).eq_iff

open scoped Matrix.Norms.L2Operator in
/-- Condition-number squaring under Gram transformation over any `RCLike` scalar field:
`(Aᴴ * A).l2CondNumber = A.l2CondNumber ^ 2`. -/
theorem l2CondNumber_conjTranspose_mul_self {𝕜 : Type*} [RCLike 𝕜] (A : Matrix n n 𝕜) :
    (Aᴴ * A).l2CondNumber = A.l2CondNumber ^ 2 := by
  by_cases hA : IsUnit A
  · have hinv_gram : (Aᴴ * A)⁻¹ = (A⁻¹ᴴ)ᴴ * A⁻¹ᴴ := by
      rw [conjTranspose_conjTranspose, Matrix.mul_inv_rev, ← conjTranspose_nonsing_inv]
    have hnorm_gram : ‖Aᴴ * A‖ = ‖A‖ * ‖A‖ := l2_opNorm_conjTranspose_mul_self A
    have hnorm_inv : ‖(Aᴴ * A)⁻¹‖ = ‖A⁻¹‖ * ‖A⁻¹‖ := by
      rw [hinv_gram, l2_opNorm_conjTranspose_mul_self, l2_opNorm_conjTranspose]
    rw [l2CondNumber_def, l2CondNumber_def, hnorm_gram, hnorm_inv]
    ring
  · have hdet0 : A.det = 0 := by
      by_contra hne
      exact hA (A.isUnit_iff_isUnit_det.mpr (Ne.isUnit hne))
    have hdet_gram : (Aᴴ * A).det = 0 := by
      rw [det_mul, det_conjTranspose, hdet0, star_zero, zero_mul]
    rw [l2CondNumber_eq_zero_of_det_eq_zero hdet_gram,
      l2CondNumber_eq_zero_of_det_eq_zero hdet0, zero_pow two_ne_zero]

/-- **Gram condition-number squaring**: `(Aᵀ * A).l2CondNumber = A.l2CondNumber ^ 2`. -/
theorem l2CondNumber_transpose_mul_self (A : Matrix n n ℝ) :
    (Aᵀ * A).l2CondNumber = A.l2CondNumber ^ 2 := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    l2CondNumber_conjTranspose_mul_self A

/-- **Gram system transformation**: for any invertible square matrix `A`, `Aᵀ * A` is
positive definite, `(Aᵀ * A) *ᵥ θ = Aᵀ *ᵥ b ↔ A *ᵥ θ = b`, and
`(Aᵀ * A).l2CondNumber = A.l2CondNumber ^ 2`. -/
theorem gram_system_equivalence {A : Matrix n n ℝ} (hA : IsUnit A) (θ b : n → ℝ) :
    (Aᵀ * A).PosDef ∧ ((Aᵀ * A) *ᵥ θ = Aᵀ *ᵥ b ↔ A *ᵥ θ = b) ∧
      (Aᵀ * A).l2CondNumber = A.l2CondNumber ^ 2 :=
  ⟨posDef_transpose_mul_self_of_isUnit hA, transpose_mul_self_mulVec_eq_iff hA θ b,
    l2CondNumber_transpose_mul_self A⟩

end GramTransformation

end LeastSquaresRegressors

/-! ### Section 5: Harmonic Regressor and Moving-Window Positive Definiteness -/

section HarmonicRegressor

/-- Harmonic regressor vector
`[cos(q₀ p), sin(q₀ p), cos(2 q₀ p), sin(2 q₀ p), ..., cos(m q₀ p), sin(m q₀ p)]`
at sample index `p` with fundamental frequency `q₀` and `m` harmonics. -/
noncomputable def harmonicRegressor (q₀ : ℝ) (m p : ℕ) : Fin (2 * m) → ℝ :=
  fun i ↦
    if i.1 % 2 = 0 then Real.cos (((i.1 / 2 + 1 : ℕ) : ℝ) * q₀ * (p : ℝ))
    else Real.sin (((i.1 / 2 + 1 : ℕ) : ℝ) * q₀ * (p : ℝ))

/-- Definitional expansion of `Matrix.harmonicRegressor`. -/
theorem harmonicRegressor_def (q₀ : ℝ) (m p : ℕ) :
    harmonicRegressor q₀ m p = fun i ↦
      if i.1 % 2 = 0 then Real.cos (((i.1 / 2 + 1 : ℕ) : ℝ) * q₀ * (p : ℝ))
      else Real.sin (((i.1 / 2 + 1 : ℕ) : ℝ) * q₀ * (p : ℝ)) :=
  rfl

/-- Even-indexed entries of `Matrix.harmonicRegressor` evaluate to cosines. -/
@[simp, grind =]
theorem harmonicRegressor_even (q₀ : ℝ) (m p j : ℕ) (hj : 2 * j < 2 * m) :
    harmonicRegressor q₀ m p ⟨2 * j, hj⟩ = Real.cos (((j + 1 : ℕ) : ℝ) * q₀ * (p : ℝ)) := by
  simp [harmonicRegressor_def]

/-- Odd-indexed entries of `Matrix.harmonicRegressor` evaluate to sines. -/
@[simp, grind =]
theorem harmonicRegressor_odd (q₀ : ℝ) (m p j : ℕ) (hj : 2 * j + 1 < 2 * m) :
    harmonicRegressor q₀ m p ⟨2 * j + 1, hj⟩ = Real.sin (((j + 1 : ℕ) : ℝ) * q₀ * (p : ℝ)) := by
  have hmod : (2 * j + 1) % 2 = 1 := by omega
  have hdiv : (2 * j + 1) / 2 = j := by omega
  simp [harmonicRegressor_def, hmod, hdiv]

/-- Moving-window sample index set `Finset.Icc (k - (s - 1)) k` of size `s` ending at `k`. -/
def movingWindowSet (k s : ℕ) : Finset ℕ :=
  Finset.Icc (k - (s - 1)) k

/-- Definitional expansion of `Matrix.movingWindowSet`. -/
theorem movingWindowSet_def (k s : ℕ) :
    movingWindowSet k s = Finset.Icc (k - (s - 1)) k :=
  rfl

/-- Membership characterization for `Matrix.movingWindowSet`. -/
@[simp, grind =]
theorem mem_movingWindowSet {k s p : ℕ} :
    p ∈ movingWindowSet k s ↔ k - (s - 1) ≤ p ∧ p ≤ k := by
  simp [movingWindowSet_def]

/-- Cardinality of `Matrix.movingWindowSet k s` when `1 ≤ s` and `s ≤ k`. -/
theorem card_movingWindowSet {k s : ℕ} (hs : 1 ≤ s) (hk : s ≤ k) :
    (movingWindowSet k s).card = s := by
  rw [movingWindowSet_def, Nat.card_Icc]
  omega

/-- Shifted index `k - (s - 1) + t` lies in `Matrix.movingWindowSet k s` whenever `t < s` and
`s ≤ k`. -/
theorem sub_add_mem_movingWindowSet {k s t : ℕ} (ht : t < s) (hk : s ≤ k) :
    k - (s - 1) + t ∈ movingWindowSet k s := by
  rw [mem_movingWindowSet]
  omega

/-- Harmonic information matrix `A_k = ∑ p ∈ movingWindowSet k s, φ_p φ_p^T`. -/
noncomputable def harmonicInfoMatrix (q₀ : ℝ) (m k s : ℕ) :
    Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ :=
  normalInfoMatrix (harmonicRegressor q₀ m) (movingWindowSet k s)

/-- Definitional expansion of `Matrix.harmonicInfoMatrix`. -/
theorem harmonicInfoMatrix_def (q₀ : ℝ) (m k s : ℕ) :
    harmonicInfoMatrix q₀ m k s =
      normalInfoMatrix (harmonicRegressor q₀ m) (movingWindowSet k s) :=
  rfl

/-- `Matrix.harmonicInfoMatrix` is symmetric. -/
theorem isSymm_harmonicInfoMatrix (q₀ : ℝ) (m k s : ℕ) :
    (harmonicInfoMatrix q₀ m k s).IsSymm :=
  isSymm_normalInfoMatrix (harmonicRegressor q₀ m) (movingWindowSet k s)

/-- `Matrix.harmonicInfoMatrix` is positive semidefinite. -/
theorem posSemidef_harmonicInfoMatrix (q₀ : ℝ) (m k s : ℕ) :
    (harmonicInfoMatrix q₀ m k s).PosSemidef :=
  posSemidef_normalInfoMatrix (harmonicRegressor q₀ m) (movingWindowSet k s)

private lemma sum_fin_two_mul {m : ℕ} (f : Fin (2 * m) → ℝ) :
    ∑ i : Fin (2 * m), f i =
      ∑ j : Fin m, (f ⟨2 * j.1, by omega⟩ + f ⟨2 * j.1 + 1, by omega⟩) := by
  let e : Fin m × Fin 2 ≃ Fin (2 * m) :=
    { toFun := fun p ↦ ⟨2 * p.1.1 + p.2.1, by omega⟩
      invFun := fun i ↦ (⟨i.1 / 2, by omega⟩, ⟨i.1 % 2, by omega⟩)
      left_inv := fun p ↦ by
        ext
        · dsimp only; omega
        · dsimp only; omega
      right_inv := fun i ↦ by
        ext; dsimp only; omega }
  rw [← Fintype.sum_equiv e (fun p ↦ f (e p)) f (fun _ ↦ rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fin.sum_univ_two]
  rfl

private lemma sum_fin_add_same {m : ℕ} (f : Fin (2 * m) → ℂ) :
    ∑ i : Fin (2 * m), f i =
      ∑ j : Fin m, (f ⟨j.1, by omega⟩ + f ⟨m + j.1, by omega⟩) := by
  let e : Fin m × Fin 2 ≃ Fin (2 * m) :=
    { toFun := fun p ↦ ⟨if p.2.1 = 0 then p.1.1 else m + p.1.1, by
        split_ifs <;> omega⟩
      invFun := fun i ↦
        if h : i.1 < m then (⟨i.1, h⟩, 0) else (⟨i.1 - m, by omega⟩, 1)
      left_inv := fun p ↦ by
        rcases p with ⟨j, b⟩
        fin_cases b
        · simp [j.isLt]
        · have hj : ¬ m + j.1 < m := by omega
          simp only [Nat.one_ne_zero, ↓reduceIte, hj, ↓reduceDIte]
          ext <;> dsimp only <;> omega
      right_inv := fun i ↦ by
        by_cases h : i.1 < m
        · simp [h]
        · simp only [h, ↓reduceDIte, Fin.val_one, Nat.one_ne_zero, ↓reduceIte]
          ext; dsimp only; omega }
  rw [← Fintype.sum_equiv e (fun p ↦ f (e p)) f (fun _ ↦ rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fin.sum_univ_two]
  rfl

private lemma euler_cos_sin_comb (a b θ : ℝ) :
    (((a : ℂ) - Complex.I * (b : ℂ)) / 2) * Complex.exp (Complex.I * (θ : ℂ)) +
      (((a : ℂ) + Complex.I * (b : ℂ)) / 2) * Complex.exp (-Complex.I * (θ : ℂ)) =
      ((a * Real.cos θ + b * Real.sin θ : ℝ) : ℂ) := by
  have hexp1 : Complex.exp (Complex.I * (θ : ℂ)) =
      (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hexp2 : Complex.exp (-Complex.I * (θ : ℂ)) =
      (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
    rw [show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos (-θ), ← Complex.ofReal_sin (-θ),
      Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  rw [hexp1, hexp2]
  simp only [Complex.ofReal_add, Complex.ofReal_mul]
  linear_combination -((b : ℂ) * (Real.sin θ : ℂ)) * Complex.I_sq

private lemma harmonicExp_injective {m : ℕ} {q₀ : ℝ}
    (hfreq : ∀ r : ℕ, 1 ≤ r → r ≤ 2 * m → ∀ z : ℤ, (r : ℝ) * q₀ ≠ z * (2 * Real.pi)) :
    let freq : Fin (2 * m) → ℤ := fun l ↦
      if l.1 < m then ((l.1 + 1 : ℕ) : ℤ) else -(((l.1 - m + 1 : ℕ) : ℤ))
    Function.Injective fun l : Fin (2 * m) ↦ Complex.exp (Complex.I * (freq l : ℝ) * q₀) := by
  intro freq l₁ l₂ hζ
  obtain ⟨z, hz⟩ := Complex.exp_eq_exp_iff_exists_int.mp hζ
  have him := congrArg Complex.im hz
  have him_prod : ∀ k : ℤ, (Complex.I * ((k : ℝ) : ℂ) * (q₀ : ℂ)).im = (k : ℝ) * q₀ := fun k ↦ by
    rw [mul_assoc, show ((k : ℝ) : ℂ) * (q₀ : ℂ) = (((k : ℝ) * q₀ : ℝ) : ℂ) by
      push_cast; ring, Complex.mul_im, Complex.I_re, Complex.I_im]
    simp
  have him3 : ((z : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)).im = (z : ℝ) * (2 * Real.pi) := by
    rw [show (z : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
      (((z : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.mul_im, Complex.I_re, Complex.I_im]
    simp
  rw [Complex.add_im, him_prod (freq l₁), him_prod (freq l₂), him3] at him
  set d : ℤ := freq l₁ - freq l₂
  have hd_mul : (d : ℝ) * q₀ = (z : ℝ) * (2 * Real.pi) := by
    dsimp [d]; push_cast; linarith
  have hd0 : d = 0 := by
    by_contra hdne
    have hbd1 : -((m : ℤ)) ≤ freq l₁ ∧ freq l₁ ≤ m := by dsimp [freq]; split_ifs <;> omega
    have hbd2 : -((m : ℤ)) ≤ freq l₂ ∧ freq l₂ ≤ m := by dsimp [freq]; split_ifs <;> omega
    have hnat_pos : 1 ≤ d.natAbs := Int.natAbs_pos.mpr hdne
    have hnat_le : d.natAbs ≤ 2 * m := by omega
    rcases le_or_gt 0 d with hd_nn | hd_neg
    · have hdz : (d.natAbs : ℤ) = d := by omega
      have hd_nat : (d.natAbs : ℝ) = (d : ℝ) := by
        simpa only [Int.cast_natCast] using congrArg (Int.cast : ℤ → ℝ) hdz
      exact hfreq d.natAbs hnat_pos hnat_le z (by rw [hd_nat, hd_mul])
    · have hdz : (d.natAbs : ℤ) = -d := by omega
      have hd_nat : (d.natAbs : ℝ) = -(d : ℝ) := by
        simpa only [Int.cast_natCast, Int.cast_neg] using congrArg (Int.cast : ℤ → ℝ) hdz
      refine hfreq d.natAbs hnat_pos hnat_le (-z) ?_
      rw [hd_nat]; push_cast; linarith
  have hfreq_eq : freq l₁ = freq l₂ := sub_eq_zero.mp hd0
  dsimp [freq] at hfreq_eq
  split_ifs at hfreq_eq
  · exact Fin.ext (by omega)
  · omega
  · omega
  · exact Fin.ext (by omega)

/-- **Positive definiteness of the moving-window harmonic information matrix**: if `1 ≤ m`,
`2 * m ≤ s`, `s ≤ k`, and no integer multiple `r * q₀` (`1 ≤ r ≤ 2 * m`) is an integer multiple of
`2 * π`, then `harmonicInfoMatrix q₀ m k s` is positive definite. -/
theorem posDef_harmonicInfoMatrix {q₀ : ℝ} {m k s : ℕ} (hm : 1 ≤ m) (hs : 2 * m ≤ s)
    (hk : s ≤ k) (hfreq : ∀ r : ℕ, 1 ≤ r → r ≤ 2 * m → ∀ z : ℤ, (r : ℝ) * q₀ ≠ z * (2 * Real.pi)) :
    (harmonicInfoMatrix q₀ m k s).PosDef := by
  rw [harmonicInfoMatrix_def]
  refine posDef_normalInfoMatrix_of_span _ _ fun c hc ↦ ?_
  by_contra hzero
  push Not at hzero
  set p₀ : ℕ := k - (s - 1)
  have hp₀_mem : ∀ t : Fin (2 * m), p₀ + t.1 ∈ movingWindowSet k s := fun t ↦
    sub_add_mem_movingWindowSet (lt_of_lt_of_le t.isLt hs) hk
  let freq : Fin (2 * m) → ℤ := fun l ↦
    if l.1 < m then ((l.1 + 1 : ℕ) : ℤ) else -(((l.1 - m + 1 : ℕ) : ℤ))
  let ζ : Fin (2 * m) → ℂ := fun l ↦ Complex.exp (Complex.I * (freq l : ℝ) * q₀)
  have hζ_inj : Function.Injective ζ := harmonicExp_injective hfreq
  let w : Fin (2 * m) → ℂ := fun l ↦
    if h : l.1 < m then
      ((c ⟨2 * l.1, by omega⟩ : ℂ) - Complex.I * (c ⟨2 * l.1 + 1, by omega⟩ : ℂ)) / 2 *
        Complex.exp (Complex.I * (((l.1 + 1 : ℕ) : ℝ) * q₀ * (p₀ : ℝ)))
    else
      ((c ⟨2 * (l.1 - m), by omega⟩ : ℂ) +
          Complex.I * (c ⟨2 * (l.1 - m) + 1, by omega⟩ : ℂ)) / 2 *
        Complex.exp (-Complex.I * (((l.1 - m + 1 : ℕ) : ℝ) * q₀ * (p₀ : ℝ)))
  have hsum : ∀ t : Fin (2 * m), (∑ l : Fin (2 * m), w l * ζ l ^ (t : ℕ)) = 0 := by
    intro t
    rw [sum_fin_add_same]
    have hpair : ∀ j : Fin m,
        w ⟨j.1, by omega⟩ * ζ ⟨j.1, by omega⟩ ^ t.1 +
          w ⟨m + j.1, by omega⟩ * ζ ⟨m + j.1, by omega⟩ ^ t.1 =
        ((c ⟨2 * j.1, by omega⟩ * Real.cos (((j.1 + 1 : ℕ) : ℝ) * q₀ * ((p₀ + t.1 : ℕ) : ℝ)) +
          c ⟨2 * j.1 + 1, by omega⟩ *
            Real.sin (((j.1 + 1 : ℕ) : ℝ) * q₀ * ((p₀ + t.1 : ℕ) : ℝ)) : ℝ) : ℂ) := by
      intro j
      have hj_lt : j.1 < m := j.isLt
      have hmj_nlt : ¬ m + j.1 < m := by omega
      have hsub : m + j.1 - m = j.1 := by omega
      have hpow1 : ζ ⟨j.1, by omega⟩ ^ t.1 =
          Complex.exp (Complex.I * (((j.1 + 1 : ℕ) : ℝ) * q₀ * (t.1 : ℝ))) := by
        dsimp [ζ, freq]; simp only [hj_lt, ↓reduceIte]
        rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
      have hpow2 : ζ ⟨m + j.1, by omega⟩ ^ t.1 =
          Complex.exp (-Complex.I * (((j.1 + 1 : ℕ) : ℝ) * q₀ * (t.1 : ℝ))) := by
        dsimp [ζ, freq]; simp only [hmj_nlt, ↓reduceIte, hsub]
        rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
      have hw1 : w ⟨j.1, by omega⟩ =
          ((c ⟨2 * j.1, by omega⟩ : ℂ) - Complex.I * (c ⟨2 * j.1 + 1, by omega⟩ : ℂ)) / 2 *
            Complex.exp (Complex.I * (((j.1 + 1 : ℕ) : ℝ) * q₀ * (p₀ : ℝ))) := by
        dsimp [w]; simp only [hj_lt, ↓reduceDIte]
      have hw2 : w ⟨m + j.1, by omega⟩ =
          ((c ⟨2 * j.1, by omega⟩ : ℂ) + Complex.I * (c ⟨2 * j.1 + 1, by omega⟩ : ℂ)) / 2 *
            Complex.exp (-Complex.I * (((j.1 + 1 : ℕ) : ℝ) * q₀ * (p₀ : ℝ))) := by
        dsimp [w]; simp only [hmj_nlt, ↓reduceDIte, hsub]
      rw [hw1, hw2, hpow1, hpow2]
      simp_rw [mul_assoc _ (Complex.exp _) (Complex.exp _), ← Complex.exp_add]
      rw [show Complex.I * (((j.1 + 1 : ℕ) : ℝ) * q₀ * (p₀ : ℝ)) +
            Complex.I * (((j.1 + 1 : ℕ) : ℝ) * q₀ * (t.1 : ℝ)) =
          Complex.I * ((((j.1 + 1 : ℕ) : ℝ) * q₀ * ((p₀ + t.1 : ℕ) : ℝ) : ℝ) : ℂ) by
        push_cast; ring,
        show -Complex.I * (((j.1 + 1 : ℕ) : ℝ) * q₀ * (p₀ : ℝ)) +
            -Complex.I * (((j.1 + 1 : ℕ) : ℝ) * q₀ * (t.1 : ℝ)) =
          -Complex.I * ((((j.1 + 1 : ℕ) : ℝ) * q₀ * ((p₀ + t.1 : ℕ) : ℝ) : ℝ) : ℂ) by
        push_cast; ring]
      exact euler_cos_sin_comb (c ⟨2 * j.1, by omega⟩) (c ⟨2 * j.1 + 1, by omega⟩)
        (((j.1 + 1 : ℕ) : ℝ) * q₀ * ((p₀ + t.1 : ℕ) : ℝ))
    simp_rw [hpair, ← Complex.ofReal_sum]
    have hdot_zero : (∑ j : Fin m,
        (c ⟨2 * j.1, by omega⟩ * Real.cos (((j.1 + 1 : ℕ) : ℝ) * q₀ * ((p₀ + t.1 : ℕ) : ℝ)) +
         c ⟨2 * j.1 + 1, by omega⟩ *
           Real.sin (((j.1 + 1 : ℕ) : ℝ) * q₀ * ((p₀ + t.1 : ℕ) : ℝ)))) = 0 := by
      have hdot := hzero (p₀ + t.1) (hp₀_mem t)
      rw [dotProduct, sum_fin_two_mul] at hdot
      simp only [harmonicRegressor_even, harmonicRegressor_odd] at hdot
      rw [← hdot]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hdot_zero, Complex.ofReal_zero]
  have hw0 := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hζ_inj hsum
  have hc0 : c = 0 := by
    ext i
    let j : Fin m := ⟨i.1 / 2, by omega⟩
    have hwj := congr_fun hw0 ⟨j.1, by omega⟩
    dsimp [w] at hwj
    simp only [j.isLt, ↓reduceDIte, mul_eq_zero] at hwj
    have hcomb0 :
        ((c ⟨2 * j.1, by omega⟩ : ℂ) - Complex.I * (c ⟨2 * j.1 + 1, by omega⟩ : ℂ)) / 2 = 0 :=
      hwj.resolve_right (Complex.exp_ne_zero _)
    have hdiff0 :
        (c ⟨2 * j.1, by omega⟩ : ℂ) - Complex.I * (c ⟨2 * j.1 + 1, by omega⟩ : ℂ) = 0 := by
      simpa using congrArg (· * (2 : ℂ)) hcomb0
    have hre := congrArg Complex.re hdiff0
    have him := congrArg Complex.im hdiff0
    rw [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, Complex.zero_re] at hre
    rw [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.zero_im] at him
    rcases Nat.mod_two_eq_zero_or_one i.1 with hm0 | hm1
    · have hi_eq : i = ⟨2 * j.1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
      rw [hi_eq, show c ⟨2 * j.1, by omega⟩ = 0 by linarith, Pi.zero_apply]
    · have hi_eq : i = ⟨2 * j.1 + 1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
      rw [hi_eq, show c ⟨2 * j.1 + 1, by omega⟩ = 0 by linarith, Pi.zero_apply]
  exact hc hc0

/-- Positive definiteness of `Matrix.harmonicInfoMatrix` under the sufficient non-aliasing
condition `0 < q₀` and `(m : ℝ) * q₀ < Real.pi` with window size `s ≥ 2 * m` and `s ≤ k`. -/
theorem posDef_harmonicInfoMatrix_of_mul_lt_pi {q₀ : ℝ} {m k s : ℕ} (hm : 1 ≤ m)
    (hs : 2 * m ≤ s) (hk : s ≤ k) (hq₀ : 0 < q₀) (hpi : (m : ℝ) * q₀ < Real.pi) :
    (harmonicInfoMatrix q₀ m k s).PosDef := by
  refine posDef_harmonicInfoMatrix hm hs hk fun r hr1 hr2 z heq ↦ ?_
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hr1)
  have hlo : (0 : ℝ) < (z : ℝ) * (2 * Real.pi) := heq ▸ mul_pos hr_pos hq₀
  have hhi : (z : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi) := by
    have hr_le : (r : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hr2
    have h1 : (r : ℝ) * q₀ ≤ (2 * (m : ℝ)) * q₀ := mul_le_mul_of_nonneg_right hr_le hq₀.le
    have h2 : (2 * (m : ℝ)) * q₀ < 2 * Real.pi := by linarith
    linarith
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hz_pos : (0 : ℝ) < (z : ℝ) := pos_of_mul_pos_left hlo h2pi.le
  have hz_lt : (z : ℝ) < 1 := lt_of_mul_lt_mul_right hhi h2pi.le
  have hz_gt_int : (0 : ℤ) < z := by exact_mod_cast hz_pos
  have hz_lt_int : z < 1 := by exact_mod_cast hz_lt
  omega

end HarmonicRegressor

/-! ### Sections 5.1–5.2: Missing Input Data and Rank Deficiency -/

section MissingDataRank

/-- Matrix obtained by zeroing out all columns `j ∈ S`. -/
def zeroCols {l n R : Type*} [Zero R] [DecidableEq n] (A : Matrix l n R) (S : Finset n) :
    Matrix l n R :=
  Matrix.of fun i j ↦ if j ∈ S then 0 else A i j

/-- Definitional expansion of `Matrix.zeroCols`. -/
theorem zeroCols_def {l n R : Type*} [Zero R] [DecidableEq n] (A : Matrix l n R) (S : Finset n) :
    zeroCols A S = Matrix.of fun i j ↦ if j ∈ S then 0 else A i j :=
  rfl

/-- Entrywise evaluation of `Matrix.zeroCols`. -/
@[simp, grind =]
theorem zeroCols_apply {l n R : Type*} [Zero R] [DecidableEq n] (A : Matrix l n R) (S : Finset n)
    (i : l) (j : n) : zeroCols A S i j = if j ∈ S then 0 else A i j :=
  rfl

/-- Zeroing the empty set of columns leaves `A` unchanged. -/
@[simp, grind =]
theorem zeroCols_empty {l n R : Type*} [Zero R] [DecidableEq n] (A : Matrix l n R) :
    zeroCols A ∅ = A := by
  ext i j; simp

/-- Zeroing columns of the zero matrix gives `0`. -/
@[simp, grind =]
theorem zeroCols_zero {l n R : Type*} [Zero R] [DecidableEq n] (S : Finset n) :
    zeroCols (0 : Matrix l n R) S = 0 := by
  ext i j; simp

/-- Factorization of `Matrix.zeroCols A S` as `A * diagonal (fun j ↦ if j ∈ S then 0 else 1)`. -/
theorem zeroCols_eq_mul_diagonal {l n R : Type*} [Fintype n] [DecidableEq n] [Semiring R]
    (A : Matrix l n R) (S : Finset n) :
    zeroCols A S = A * diagonal (fun j ↦ if j ∈ S then (0 : R) else 1) := by
  ext i j
  by_cases hj : j ∈ S <;> simp [hj]

/-- Vector obtained by zeroing out all coordinates `i ∈ S`. -/
def zeroVecEntries {n R : Type*} [Zero R] [DecidableEq n] (b : n → R) (S : Finset n) :
    n → R :=
  fun i ↦ if i ∈ S then 0 else b i

/-- Definitional expansion of `Matrix.zeroVecEntries`. -/
theorem zeroVecEntries_def {n R : Type*} [Zero R] [DecidableEq n] (b : n → R) (S : Finset n) :
    zeroVecEntries b S = fun i ↦ if i ∈ S then 0 else b i :=
  rfl

/-- Entrywise evaluation of `Matrix.zeroVecEntries`. -/
@[simp, grind =]
theorem zeroVecEntries_apply {n R : Type*} [Zero R] [DecidableEq n] (b : n → R) (S : Finset n)
    (i : n) : zeroVecEntries b S i = if i ∈ S then 0 else b i :=
  rfl

/-- Zeroing the empty set of entries leaves `b` unchanged. -/
@[simp, grind =]
theorem zeroVecEntries_empty {n R : Type*} [Zero R] [DecidableEq n] (b : n → R) :
    zeroVecEntries b ∅ = b := by
  ext i; simp

/-- Zeroing entries of the zero vector gives `0`. -/
@[simp, grind =]
theorem zeroVecEntries_zero {n R : Type*} [Zero R] [DecidableEq n] (S : Finset n) :
    zeroVecEntries (0 : n → R) S = 0 := by
  ext i; simp

/-- **Rank upper bound under zeroed columns**: zeroing columns in `S` yields
`(zeroCols A S).rank ≤ Fintype.card n - S.card`. -/
theorem rank_zeroCols_le {l n : Type*} [Finite l] [Fintype n] [DecidableEq n]
    (A : Matrix l n ℝ) (S : Finset n) :
    (zeroCols A S).rank ≤ Fintype.card n - S.card := by
  have _ := Fintype.ofFinite l
  rw [← Matrix.rank_transpose]
  refine (Matrix.rank_le_card_of_support_subset (zeroCols A S)ᵀ (Finset.univ \ S) ?_).trans ?_
  · intro j hj
    rw [Function.mem_support] at hj
    rw [Finset.mem_coe, Finset.mem_sdiff]
    refine ⟨Finset.mem_univ j, fun hjS ↦ hj ?_⟩
    ext i
    simp [hjS]
  · rw [Finset.card_sdiff]
    simp

/-- **Exact rank drop for invertible matrices**: if `IsUnit A`, zeroing columns in `S` yields
`(zeroCols A S).rank = Fintype.card n - S.card`. -/
theorem rank_zeroCols_eq_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : IsUnit A) (S : Finset n) :
    (zeroCols A S).rank = Fintype.card n - S.card := by
  rw [zeroCols_eq_mul_diagonal,
    rank_mul_eq_right_of_isUnit_det A _ (A.isUnit_iff_isUnit_det.mp hA), rank_diagonal]
  have hcard : Fintype.card {j : n // (if j ∈ S then (0 : ℝ) else 1) ≠ 0} =
      Fintype.card {j : n // j ∉ S} := by
    refine Fintype.card_congr ?_
    exact Equiv.subtypeEquivRight fun j ↦ by by_cases hj : j ∈ S <;> simp [hj]
  rw [hcard, Fintype.card_subtype_compl, Fintype.card_coe]

/-- Exact rank drop for positive definite matrices under zeroed columns. -/
theorem rank_zeroCols_eq_of_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) (S : Finset n) :
    (zeroCols A S).rank = Fintype.card n - S.card :=
  rank_zeroCols_eq_of_isUnit hA.isUnit S

/-- **Zeroed-column rank bound and drop on `Fin 10`**: zeroing any `3` columns of
`A : Matrix (Fin 10) (Fin 10) ℝ` produces rank `≤ 7`, and exact rank `7` whenever `IsUnit A` (in
particular for columns `{2, 3, 4}`, corresponding to 1-based columns 3, 4, and 5). -/
theorem rank_zeroCols_fin_ten_three (A : Matrix (Fin 10) (Fin 10) ℝ)
    {S : Finset (Fin 10)} (hS : S.card = 3) :
    (zeroCols A S).rank ≤ 7 ∧ (IsUnit A → (zeroCols A S).rank = 7) := by
  refine ⟨?_, fun hA ↦ ?_⟩
  · have h := rank_zeroCols_le A S
    rw [Fintype.card_fin, hS] at h
    exact h
  · have h := rank_zeroCols_eq_of_isUnit hA S
    rw [Fintype.card_fin, hS] at h
    exact h

/-- Concrete three-column fault pattern on `Fin 10`: zeroing columns `{2, 3, 4}` (1-based
columns 3, 4, and 5) of an invertible (e.g. SPD) `10 × 10` matrix yields rank `7` and zeros
components `{2, 3, 4}` of `zeroVecEntries b {2, 3, 4}`. -/
theorem rank_zeroCols_fin_ten_cols_three_four_five (A : Matrix (Fin 10) (Fin 10) ℝ)
    (b : Fin 10 → ℝ) :
    let S : Finset (Fin 10) := {2, 3, 4}
    (zeroCols A S).rank ≤ 7 ∧ (A.PosDef → (zeroCols A S).rank = 7) ∧
      ∀ i ∈ S, zeroVecEntries b S i = 0 := by
  dsimp only
  have hcard : ({2, 3, 4} : Finset (Fin 10)).card = 3 := by decide
  have h := rank_zeroCols_fin_ten_three A hcard
  exact ⟨h.1, fun hpd ↦ h.2 hpd.isUnit, fun i hi ↦ by simp [hi]⟩

end MissingDataRank

end Papers.arxiv_2208_04068
