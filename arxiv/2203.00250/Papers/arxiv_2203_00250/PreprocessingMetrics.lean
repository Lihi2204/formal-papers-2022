module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yizhuang Song, Yanying Wang, Dong Liu, "A
   nonlinear weighted anisotropic total variation regularization for electrical impedance
   tomography", arXiv:2203.00250 (v1), https://arxiv.org/abs/2203.00250. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import PaperLib.Statistics.HighDimensional.SparseRegression
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Boundary Pre-Processing and Quantitative Reconstruction Accuracy Metrics

This module formalizes the algorithmic boundary data pre-processing and interior subdomain blocking
of Section IV-A together with the quantitative reconstruction accuracy indicators (`RE`, `MSE`,
`PSNR`, `\widetilde{RE}`, `\widetilde{PSNR}`) of Section V-A from Yizhuang Song, Yanying Wang, and
Dong Liu, *"A nonlinear weighted anisotropic total variation regularization for electrical impedance
tomography"*, `arXiv:2203.00250v1`, under standard Lean axioms:

1. **Boundary Tikhonov voltage pre-processing and interior characteristic blocking (Section IV-A)**:
   column restriction `Papers.«arxiv-2203.00250».boundarySubmatrix`, damped boundary-artifact filter
   `Papers.«arxiv-2203.00250».preprocessedVoltage`, positive definiteness and nonsingularity of
   `S_bdyᵀ * S_bdy + λ_b • 1` (`0 < λ_b`), unique variational optimality, dual push-through
   resolvent identity, energy dissipation and Euclidean norm contraction, zero-damping limit to
   `(1 - S_bdy * S_bdy.pinv) *ᵥ δV`, and interior characteristic blocking
   `Papers.«arxiv-2203.00250».interiorBlock` with idempotence, dot-product symmetry, and Pythagorean
   `ℓ₂` decomposition.
2. **Quantitative reconstruction metrics and statement discrepancy notes (Section V-A)**:
   `Papers.«arxiv-2203.00250».relativeError`, repaired `Papers.«arxiv-2203.00250».meanSquareError`,
   `Papers.«arxiv-2203.00250».peakSq`, `Papers.«arxiv-2203.00250».psnr` (positive scale invariance
   and strict monotonicity), TV-reference metrics `Papers.«arxiv-2203.00250».tvRelativeError` and
   `Papers.«arxiv-2203.00250».tvPsnr`, and `Fin 256 × Fin 256` witnesses for the `MSE(n)` exponent.

## Main declarations

- `Papers.«arxiv-2203.00250».boundarySubmatrix`, `Papers.«arxiv-2203.00250».preprocessedVoltage`,
  `Papers.«arxiv-2203.00250».posDef_transpose_mul_self_add_smul_one`,
  `Papers.«arxiv-2203.00250».preprocessedVoltage_variational_unique`,
  `Papers.«arxiv-2203.00250».preprocessedVoltage_eq_smul_dual_resolvent`,
  `Papers.«arxiv-2203.00250».vecL2NormSq_sub_preprocessedVoltage`,
  `Papers.«arxiv-2203.00250».vecL2NormSq_preprocessedVoltage_lt_iff`,
  `Papers.«arxiv-2203.00250».tendsto_preprocessedVoltage_nhdsWithin_zero`,
  `Papers.«arxiv-2203.00250».interiorBlock`,
  `Papers.«arxiv-2203.00250».vecL2NormSq_eq_interiorBlock_add_sub`.
- `Papers.«arxiv-2203.00250».relativeError`, `Papers.«arxiv-2203.00250».meanSquareError`,
  `Papers.«arxiv-2203.00250».peakSq`, `Papers.«arxiv-2203.00250».psnr`,
  `Papers.«arxiv-2203.00250».psnr_smul`, `Papers.«arxiv-2203.00250».tvRelativeError`,
  `Papers.«arxiv-2203.00250».tvPsnr`, `Papers.«arxiv-2203.00250».literalRootError`,
  `Papers.«arxiv-2203.00250».literalPsnr`,
  `Papers.«arxiv-2203.00250».not_exists_sq_eq_sub_phantom_fin256`,
  `Papers.«arxiv-2203.00250».literalPsnr_smul_hundred_fin256`.

## Source correspondence

- Section IV-A, pre-processed voltage display (lines 297–300) and `\label{modify_result}`
  (lines 306–309): `Papers.«arxiv-2203.00250».boundarySubmatrix`,
  `Papers.«arxiv-2203.00250».preprocessedVoltage`,
  `Papers.«arxiv-2203.00250».preprocessedVoltage_variational_unique`,
  `Papers.«arxiv-2203.00250».preprocessedVoltage_eq_smul_dual_resolvent`,
  `Papers.«arxiv-2203.00250».tendsto_preprocessedVoltage_nhdsWithin_zero`,
  `Papers.«arxiv-2203.00250».interiorBlock`,
  `Papers.«arxiv-2203.00250».vecL2NormSq_eq_interiorBlock_add_sub`.
- Section V-A, `\label{RE}`, `\label{psnr}`, and TV-reference indicators (lines 338–351):
  `Papers.«arxiv-2203.00250».relativeError`, `Papers.«arxiv-2203.00250».meanSquareError`,
  `Papers.«arxiv-2203.00250».peakSq`, `Papers.«arxiv-2203.00250».psnr`,
  `Papers.«arxiv-2203.00250».psnr_lt_psnr_of_meanSquareError_lt`,
  `Papers.«arxiv-2203.00250».psnr_smul`, `Papers.«arxiv-2203.00250».tvRelativeError`,
  `Papers.«arxiv-2203.00250».tvPsnr`.

## Formalization notes

- **Section V-A (line 347, `arXiv:2203.00250v1`)**: Following `\label{psnr}`, the inline formula
  for the mean square error prints exponent `1/2` rather than `2`, reading
  `MSE(n) = (1 / N^2) ∑_{i=1}^{N^2} [σ_n(i) - σ^*(i)]^{1/2}`. On `Fin 256 × Fin 256` with positive
  conductivities `σ_n ≡ 1.0` and `σ^* ≡ 1.1` S/m from Section V-B, every difference
  `σ_n(i) - σ^*(i) = -0.1` is negative
  (`Papers.«arxiv-2203.00250».not_exists_sq_eq_sub_phantom_fin256`), and even on positive
  differences `σ_n ≡ 2`, `σ^* ≡ 1`, rescaling by `c = 100` shifts the literal ratio by `+30` dB
  (`Papers.«arxiv-2203.00250».literalPsnr_smul_hundred_fin256`), whereas repaired
  `Papers.«arxiv-2203.00250».psnr` is scale invariant (`Papers.«arxiv-2203.00250».psnr_smul`).
-/

public section

open Filter PaperLib
open scoped Matrix InnerProductSpace Topology

namespace Papers.arxiv_2203_00250

/-! ### Section IV-A: Boundary Tikhonov Data Pre-Processing -/

section BoundarySubmatrix

variable {m ι : Type*}

/-- Column submatrix `S_bdy` of a sensitivity matrix `S : Matrix m ι ℝ` restricted to the subtype
of mesh elements belonging to a boundary index set `B : Set ι`. -/
def boundarySubmatrix (S : Matrix m ι ℝ) (B : Set ι) : Matrix m B ℝ :=
  fun p q ↦ S p q.1

/-- Definitional formula for `Papers.«arxiv-2203.00250».boundarySubmatrix`. -/
theorem boundarySubmatrix_def (S : Matrix m ι ℝ) (B : Set ι) :
    boundarySubmatrix S B = fun p q ↦ S p q.1 := by rfl

@[simp, grind =]
theorem boundarySubmatrix_apply (S : Matrix m ι ℝ) (B : Set ι) (p : m) (q : B) :
    boundarySubmatrix S B p q = S p q.1 := by rfl

@[simp, grind =]
theorem boundarySubmatrix_zero (B : Set ι) :
    boundarySubmatrix (0 : Matrix m ι ℝ) B = 0 := by rfl

/-- `boundarySubmatrix S B` coincides with `S.submatrix id Subtype.val`. -/
theorem boundarySubmatrix_eq_submatrix (S : Matrix m ι ℝ) (B : Set ι) :
    boundarySubmatrix S B = S.submatrix id Subtype.val := by rfl

end BoundarySubmatrix

/-- For `0 < lamB`, the boundary damped Gram matrix `Sbdyᵀ * Sbdy + lamB • 1` is symmetric positive
definite. -/
theorem posDef_transpose_mul_self_add_smul_one {m κ : Type*} [Fintype m] [Finite κ]
    [DecidableEq κ] (Sbdy : Matrix m κ ℝ) {lamB : ℝ} (hlam : 0 < lamB) :
    (Sbdyᵀ * Sbdy + lamB • (1 : Matrix κ κ ℝ)).PosDef := by
  have hpsd : (Sbdyᵀ * Sbdy).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self Sbdy
  exact Matrix.PosDef.posSemidef_add hpsd (Matrix.PosDef.one.smul hlam)

section PreprocessedVoltage

variable {m κ : Type*} [Fintype m] [Fintype κ] [DecidableEq κ]

/-- Pre-processed boundary voltage vector
`δV^⋄ = δV - S_bdy (S_bdyᵀ S_bdy + λ_b I)⁻¹ S_bdyᵀ δV` suppressing boundary and electrode movement
artifacts with damping parameter `lamB`. -/
noncomputable def preprocessedVoltage (Sbdy : Matrix m κ ℝ) (lamB : ℝ) (δV : m → ℝ) : m → ℝ :=
  δV - Sbdy *ᵥ ((Sbdyᵀ * Sbdy + lamB • (1 : Matrix κ κ ℝ))⁻¹ *ᵥ (Sbdyᵀ *ᵥ δV))

/-- Definitional formula for `Papers.«arxiv-2203.00250».preprocessedVoltage`. -/
theorem preprocessedVoltage_def (Sbdy : Matrix m κ ℝ) (lamB : ℝ) (δV : m → ℝ) :
    preprocessedVoltage Sbdy lamB δV =
      δV - Sbdy *ᵥ ((Sbdyᵀ * Sbdy + lamB • (1 : Matrix κ κ ℝ))⁻¹ *ᵥ (Sbdyᵀ *ᵥ δV)) := by rfl

@[simp, grind =]
theorem preprocessedVoltage_zero_right (Sbdy : Matrix m κ ℝ) (lamB : ℝ) :
    preprocessedVoltage Sbdy lamB 0 = 0 := by
  simp [preprocessedVoltage]

@[simp, grind =]
theorem preprocessedVoltage_zero_matrix (lamB : ℝ) (δV : m → ℝ) :
    preprocessedVoltage (0 : Matrix m κ ℝ) lamB δV = δV := by
  simp [preprocessedVoltage]

/-- Linearity of `preprocessedVoltage` in the measured voltage vector (addition). -/
theorem preprocessedVoltage_add (Sbdy : Matrix m κ ℝ) (lamB : ℝ) (u v : m → ℝ) :
    preprocessedVoltage Sbdy lamB (u + v) =
      preprocessedVoltage Sbdy lamB u + preprocessedVoltage Sbdy lamB v := by
  simp only [preprocessedVoltage, Matrix.mulVec_add]
  abel

/-- Linearity of `preprocessedVoltage` in the measured voltage vector (scalar multiplication). -/
theorem preprocessedVoltage_smul (Sbdy : Matrix m κ ℝ) (lamB c : ℝ) (δV : m → ℝ) :
    preprocessedVoltage Sbdy lamB (c • δV) = c • preprocessedVoltage Sbdy lamB δV := by
  simp only [preprocessedVoltage, Matrix.mulVec_smul, smul_sub]

/-- Specialization of `preprocessedVoltage` to `boundarySubmatrix S B` for a sensitivity matrix `S`
and finite boundary index set `B`. -/
theorem preprocessedVoltage_boundarySubmatrix {ι : Type*} (S : Matrix m ι ℝ) (B : Set ι)
    [Fintype B] [DecidableEq B] (lamB : ℝ) (δV : m → ℝ) :
    preprocessedVoltage (boundarySubmatrix S B) lamB δV =
      δV - (S.submatrix id Subtype.val) *ᵥ
        (((S.submatrix id Subtype.val)ᵀ * (S.submatrix id Subtype.val) +
          lamB • (1 : Matrix B B ℝ))⁻¹ *ᵥ ((S.submatrix id Subtype.val)ᵀ *ᵥ δV)) := by rfl

/-- For `0 < lamB`, the boundary damped Gram matrix `Sbdyᵀ * Sbdy + lamB • 1` is nonsingular
(`IsUnit`). -/
theorem isUnit_transpose_mul_self_add_smul_one (Sbdy : Matrix m κ ℝ) {lamB : ℝ}
    (hlam : 0 < lamB) :
    IsUnit (Sbdyᵀ * Sbdy + lamB • (1 : Matrix κ κ ℝ)) :=
  (posDef_transpose_mul_self_add_smul_one Sbdy hlam).isUnit

/-- Bridge to `Matrix.tikhonovMatrix`: the pre-processed voltage vector equals
`(1 - Sbdy * Sbdy.tikhonovMatrix lamB) *ᵥ δV`. -/
theorem preprocessedVoltage_eq_one_sub_mul_tikhonovMatrix [DecidableEq m] (Sbdy : Matrix m κ ℝ)
    (lamB : ℝ) (δV : m → ℝ) :
    preprocessedVoltage Sbdy lamB δV =
      ((1 : Matrix m m ℝ) - Sbdy * Sbdy.tikhonovMatrix lamB) *ᵥ δV := by
  rw [preprocessedVoltage_def, Matrix.tikhonovMatrix_def,
    Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, id_eq,
    Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]

private lemma norm_sq_toLp_eq_vecL2NormSq {J : Type*} [Fintype J] (v : J → ℝ) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℝ J)‖ ^ 2 = Matrix.vecL2NormSq v := by
  rw [EuclideanSpace.norm_sq_eq, Matrix.vecL2NormSq_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]

private lemma tikhonovObjective_toLp_eq (Sbdy : Matrix m κ ℝ) (δV : m → ℝ) (lamB : ℝ)
    (w : κ → ℝ) :
    Sbdy.tikhonovObjective (WithLp.toLp 2 δV) lamB (WithLp.toLp 2 w) =
      Matrix.vecL2NormSq (Sbdy *ᵥ w - δV) + lamB * Matrix.vecL2NormSq w := by
  rw [Matrix.tikhonovObjective_def, ← norm_sq_toLp_eq_vecL2NormSq w,
    ← norm_sq_toLp_eq_vecL2NormSq (Sbdy *ᵥ w - δV)]
  rfl

private lemma toEuclideanLin_tikhonovMatrix_toLp [DecidableEq m] (Sbdy : Matrix m κ ℝ) (lamB : ℝ)
    (δV : m → ℝ) :
    (Sbdy.tikhonovMatrix lamB).toEuclideanLin (WithLp.toLp 2 δV) =
      WithLp.toLp 2 ((Sbdyᵀ * Sbdy + lamB • (1 : Matrix κ κ ℝ))⁻¹ *ᵥ (Sbdyᵀ *ᵥ δV)) := by
  apply (WithLp.ofLp_injective 2)
  change Sbdy.tikhonovMatrix lamB *ᵥ δV =
    (Sbdyᵀ * Sbdy + lamB • (1 : Matrix κ κ ℝ))⁻¹ *ᵥ (Sbdyᵀ *ᵥ δV)
  rw [Matrix.tikhonovMatrix_def, Matrix.conjTranspose_eq_transpose_of_trivial,
    RCLike.ofReal_real_eq_id, id_eq, ← Matrix.mulVec_mulVec]

/-- Exact quadratic excess identity for the boundary Tikhonov subproblem over `κ → ℝ` when
`0 < lamB`. -/
theorem boundary_tikhonovObjective_sub_min (Sbdy : Matrix m κ ℝ) (δV : m → ℝ) {lamB : ℝ}
    (hlam : 0 < lamB) (w : κ → ℝ) :
    let wStar := (Sbdyᵀ * Sbdy + lamB • (1 : Matrix κ κ ℝ))⁻¹ *ᵥ (Sbdyᵀ *ᵥ δV)
    (Matrix.vecL2NormSq (Sbdy *ᵥ w - δV) + lamB * Matrix.vecL2NormSq w) -
        (Matrix.vecL2NormSq (Sbdy *ᵥ wStar - δV) + lamB * Matrix.vecL2NormSq wStar) =
      Matrix.vecL2NormSq (Sbdy *ᵥ (w - wStar)) + lamB * Matrix.vecL2NormSq (w - wStar) := by
  classical
  intro wStar
  have hid := Matrix.tikhonovObjective_sub_tikhonovMatrix Sbdy (WithLp.toLp 2 δV) hlam
    (WithLp.toLp 2 w)
  dsimp only at hid
  rw [toEuclideanLin_tikhonovMatrix_toLp, tikhonovObjective_toLp_eq, tikhonovObjective_toLp_eq]
    at hid
  have hdiff : WithLp.toLp 2 w - WithLp.toLp 2 wStar = WithLp.toLp 2 (w - wStar) := rfl
  have hmul : Sbdy.toEuclideanLin (WithLp.toLp 2 (w - wStar)) =
      WithLp.toLp 2 (Sbdy *ᵥ (w - wStar)) := rfl
  rw [hdiff, hmul, norm_sq_toLp_eq_vecL2NormSq, norm_sq_toLp_eq_vecL2NormSq] at hid
  exact hid

/-- **Variational characterization of boundary pre-processing.** For `0 < lamB`, the boundary
coefficient vector `wStar := (Sbdyᵀ * Sbdy + lamB • 1)⁻¹ *ᵥ (Sbdyᵀ *ᵥ δV)` is the unique global
minimizer of `w ↦ ‖Sbdy *ᵥ w - δV‖₂² + lamB * ‖w‖₂²`, and `preprocessedVoltage Sbdy lamB δV` is the
corresponding boundary-artifact residual `δV - Sbdy *ᵥ wStar`. -/
theorem preprocessedVoltage_variational_unique (Sbdy : Matrix m κ ℝ) (δV : m → ℝ) {lamB : ℝ}
    (hlam : 0 < lamB) :
    let wStar := (Sbdyᵀ * Sbdy + lamB • (1 : Matrix κ κ ℝ))⁻¹ *ᵥ (Sbdyᵀ *ᵥ δV)
    preprocessedVoltage Sbdy lamB δV = δV - Sbdy *ᵥ wStar ∧
      (∀ w : κ → ℝ,
        Matrix.vecL2NormSq (Sbdy *ᵥ wStar - δV) + lamB * Matrix.vecL2NormSq wStar ≤
          Matrix.vecL2NormSq (Sbdy *ᵥ w - δV) + lamB * Matrix.vecL2NormSq w) ∧
      ∀ w : κ → ℝ,
        Matrix.vecL2NormSq (Sbdy *ᵥ w - δV) + lamB * Matrix.vecL2NormSq w =
          Matrix.vecL2NormSq (Sbdy *ᵥ wStar - δV) + lamB * Matrix.vecL2NormSq wStar ↔
          w = wStar := by
  intro wStar
  refine ⟨rfl, fun w ↦ ?_, fun w ↦ ?_⟩
  · have hid := boundary_tikhonovObjective_sub_min Sbdy δV hlam w
    dsimp only at hid
    have h1 : 0 ≤ Matrix.vecL2NormSq (Sbdy *ᵥ (w - wStar)) := Matrix.vecL2NormSq_nonneg _
    have h2 : 0 ≤ lamB * Matrix.vecL2NormSq (w - wStar) :=
      mul_nonneg hlam.le (Matrix.vecL2NormSq_nonneg _)
    linarith
  · refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
    have hid := boundary_tikhonovObjective_sub_min Sbdy δV hlam w
    dsimp only at hid
    rw [heq, sub_self] at hid
    have h1 : 0 ≤ Matrix.vecL2NormSq (Sbdy *ᵥ (w - wStar)) := Matrix.vecL2NormSq_nonneg _
    have h2 : 0 ≤ Matrix.vecL2NormSq (w - wStar) := Matrix.vecL2NormSq_nonneg _
    have hw0 : Matrix.vecL2NormSq (w - wStar) = 0 := by nlinarith
    exact sub_eq_zero.mp (Matrix.vecL2NormSq_eq_zero_iff.mp hw0)

/-- **Push-through dual resolvent formula.** For `0 < lamB`, the pre-processed voltage vector admits
the dual measurement-space resolvent representation
`preprocessedVoltage Sbdy lamB δV = lamB • ((Sbdy * Sbdyᵀ + lamB • 1)⁻¹ *ᵥ δV)`. -/
theorem preprocessedVoltage_eq_smul_dual_resolvent [DecidableEq m] (Sbdy : Matrix m κ ℝ)
    {lamB : ℝ} (hlam : 0 < lamB) (δV : m → ℝ) :
    preprocessedVoltage Sbdy lamB δV =
      lamB • ((Sbdy * Sbdyᵀ + lamB • (1 : Matrix m m ℝ))⁻¹ *ᵥ δV) := by
  let Q : Matrix m m ℝ := Sbdy * Sbdyᵀ + lamB • (1 : Matrix m m ℝ)
  have hQunit : IsUnit Q := by
    simpa only [Q, Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id,
      id_eq] using Matrix.isUnit_self_mul_conjTranspose_add_smul_one Sbdy hlam
  have hdetQ : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQunit
  have hpush : Sbdy.tikhonovMatrix lamB = Sbdyᵀ * Q⁻¹ := by
    simpa only [Q, Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id,
      id_eq] using Matrix.tikhonovMatrix_eq_conjTranspose_mul_inv Sbdy hlam
  have hres : (1 : Matrix m m ℝ) - Sbdy * (Sbdyᵀ * Q⁻¹) = lamB • Q⁻¹ := by
    have hinv : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q hdetQ
    have hexp : Q * Q⁻¹ = Sbdy * (Sbdyᵀ * Q⁻¹) + lamB • Q⁻¹ := by
      dsimp only [Q]
      rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.smul_mul, Matrix.one_mul]
    rw [← hinv, hexp, add_sub_cancel_left]
  rw [preprocessedVoltage_eq_one_sub_mul_tikhonovMatrix, hpush, hres, Matrix.smul_mulVec]

/-- **Exact energy-dissipation identity for boundary pre-processing.** For `0 < lamB`, letting
`wStar := (Sbdyᵀ * Sbdy + lamB • 1)⁻¹ *ᵥ (Sbdyᵀ *ᵥ δV)`, we have
`‖δV‖₂² - ‖preprocessedVoltage Sbdy lamB δV‖₂² = ‖Sbdy *ᵥ wStar‖₂² + 2 * lamB * ‖wStar‖₂²`. -/
theorem vecL2NormSq_sub_preprocessedVoltage (Sbdy : Matrix m κ ℝ) {lamB : ℝ} (hlam : 0 < lamB)
    (δV : m → ℝ) :
    let wStar := (Sbdyᵀ * Sbdy + lamB • (1 : Matrix κ κ ℝ))⁻¹ *ᵥ (Sbdyᵀ *ᵥ δV)
    Matrix.vecL2NormSq δV - Matrix.vecL2NormSq (preprocessedVoltage Sbdy lamB δV) =
      Matrix.vecL2NormSq (Sbdy *ᵥ wStar) + 2 * lamB * Matrix.vecL2NormSq wStar := by
  intro wStar
  have hid := boundary_tikhonovObjective_sub_min Sbdy δV hlam 0
  dsimp only at hid
  have h0 : Matrix.vecL2NormSq (Sbdy *ᵥ (0 : κ → ℝ) - δV) +
      lamB * Matrix.vecL2NormSq (0 : κ → ℝ) = Matrix.vecL2NormSq δV := by
    rw [Matrix.mulVec_zero, zero_sub, Matrix.vecL2NormSq_neg, Matrix.vecL2NormSq_zero, mul_zero,
      add_zero]
  have hsub : Matrix.vecL2NormSq (Sbdy *ᵥ wStar - δV) =
      Matrix.vecL2NormSq (preprocessedVoltage Sbdy lamB δV) := by
    rw [preprocessedVoltage_def, ← neg_sub, Matrix.vecL2NormSq_neg]
  have hw : Matrix.vecL2NormSq (Sbdy *ᵥ ((0 : κ → ℝ) - wStar)) =
      Matrix.vecL2NormSq (Sbdy *ᵥ wStar) := by
    rw [zero_sub, Matrix.mulVec_neg, Matrix.vecL2NormSq_neg]
  have hw2 : Matrix.vecL2NormSq ((0 : κ → ℝ) - wStar) = Matrix.vecL2NormSq wStar := by
    rw [zero_sub, Matrix.vecL2NormSq_neg]
  rw [h0, hsub, hw, hw2] at hid
  linarith

/-- **Euclidean norm contraction of boundary pre-processing.** For `0 < lamB`, the pre-processed
voltage never amplifies the squared Euclidean norm of the measured voltage data:
`Matrix.vecL2NormSq (preprocessedVoltage Sbdy lamB δV) ≤ Matrix.vecL2NormSq δV`. -/
theorem vecL2NormSq_preprocessedVoltage_le (Sbdy : Matrix m κ ℝ) {lamB : ℝ} (hlam : 0 < lamB)
    (δV : m → ℝ) :
    Matrix.vecL2NormSq (preprocessedVoltage Sbdy lamB δV) ≤ Matrix.vecL2NormSq δV := by
  have hid := vecL2NormSq_sub_preprocessedVoltage Sbdy hlam δV
  dsimp only at hid
  set wStar := (Sbdyᵀ * Sbdy + lamB • (1 : Matrix κ κ ℝ))⁻¹ *ᵥ (Sbdyᵀ *ᵥ δV)
  have h1 : 0 ≤ Matrix.vecL2NormSq (Sbdy *ᵥ wStar) := Matrix.vecL2NormSq_nonneg _
  have h2 : 0 ≤ 2 * lamB * Matrix.vecL2NormSq wStar := by
    positivity [hlam.le, Matrix.vecL2NormSq_nonneg wStar]
  linarith

/-- **Strict contraction criterion.** For `0 < lamB`, boundary pre-processing strictly reduces the
squared Euclidean norm of `δV` if and only if `Sbdyᵀ *ᵥ δV ≠ 0`. -/
theorem vecL2NormSq_preprocessedVoltage_lt_iff (Sbdy : Matrix m κ ℝ) {lamB : ℝ} (hlam : 0 < lamB)
    (δV : m → ℝ) :
    Matrix.vecL2NormSq (preprocessedVoltage Sbdy lamB δV) < Matrix.vecL2NormSq δV ↔
      Sbdyᵀ *ᵥ δV ≠ 0 := by
  let P : Matrix κ κ ℝ := Sbdyᵀ * Sbdy + lamB • (1 : Matrix κ κ ℝ)
  let wStar : κ → ℝ := P⁻¹ *ᵥ (Sbdyᵀ *ᵥ δV)
  have hdetP : IsUnit P.det :=
    (Matrix.isUnit_iff_isUnit_det P).mp (isUnit_transpose_mul_self_add_smul_one Sbdy hlam)
  have hw_zero_iff : wStar = 0 ↔ Sbdyᵀ *ᵥ δV = 0 := by
    refine ⟨fun hw ↦ ?_, fun hv ↦ by dsimp only [wStar]; rw [hv, Matrix.mulVec_zero]⟩
    calc Sbdyᵀ *ᵥ δV
        = (P * P⁻¹) *ᵥ (Sbdyᵀ *ᵥ δV) := by rw [Matrix.mul_nonsing_inv P hdetP, Matrix.one_mulVec]
      _ = P *ᵥ wStar := by dsimp only [wStar]; rw [← Matrix.mulVec_mulVec]
      _ = 0 := by rw [hw, Matrix.mulVec_zero]
  have hid := vecL2NormSq_sub_preprocessedVoltage Sbdy hlam δV
  dsimp only at hid
  change Matrix.vecL2NormSq δV - Matrix.vecL2NormSq (preprocessedVoltage Sbdy lamB δV) =
    Matrix.vecL2NormSq (Sbdy *ᵥ wStar) + 2 * lamB * Matrix.vecL2NormSq wStar at hid
  refine ⟨fun hlt hzero ↦ ?_, fun hne ↦ ?_⟩
  · have hw0 : wStar = 0 := hw_zero_iff.mpr hzero
    simp only [hw0, Matrix.mulVec_zero, Matrix.vecL2NormSq_zero, mul_zero, add_zero] at hid
    linarith
  · have hw_ne : wStar ≠ 0 := mt hw_zero_iff.mp hne
    have hw_pos : 0 < Matrix.vecL2NormSq wStar :=
      lt_of_le_of_ne (Matrix.vecL2NormSq_nonneg wStar)
        (Ne.symm (mt Matrix.vecL2NormSq_eq_zero_iff.mp hw_ne))
    have h1 : 0 ≤ Matrix.vecL2NormSq (Sbdy *ᵥ wStar) := Matrix.vecL2NormSq_nonneg _
    have h2 : 0 < 2 * lamB * Matrix.vecL2NormSq wStar := by positivity
    linarith

private lemma tendsto_sum_finset {α β : Type*} {l : Filter β} (s : Finset α) {f : α → β → ℝ}
    {g : α → ℝ} (hf : ∀ a ∈ s, Tendsto (f a) l (𝓝 (g a))) :
    Tendsto (fun b ↦ ∑ a ∈ s, f a b) l (𝓝 (∑ a ∈ s, g a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun a' ha' ↦ hf a' (Finset.mem_insert_of_mem ha'))

/-- **Zero-damping limit of boundary pre-processing.** As `lamB → 0⁺`, `preprocessedVoltage`
converges to the orthogonal-complement residual `(1 - Sbdy * Sbdy.pinv) *ᵥ δV`. -/
theorem tendsto_preprocessedVoltage_nhdsWithin_zero [DecidableEq m] (Sbdy : Matrix m κ ℝ)
    (δV : m → ℝ) :
    Tendsto (fun lamB : ℝ ↦ preprocessedVoltage Sbdy lamB δV) (𝓝[>] 0)
      (𝓝 (((1 : Matrix m m ℝ) - Sbdy * Sbdy.pinv) *ᵥ δV)) := by
  simp_rw [preprocessedVoltage_eq_one_sub_mul_tikhonovMatrix]
  have ht := Matrix.tendsto_tikhonovMatrix_nhdsWithin_zero Sbdy
  refine tendsto_pi_nhds.mpr fun i ↦ ?_
  simp only [Matrix.mulVec, dotProduct]
  refine tendsto_sum_finset Finset.univ fun j _ ↦ Tendsto.mul ?_ tendsto_const_nhds
  simp only [Matrix.sub_apply, Matrix.mul_apply]
  refine tendsto_const_nhds.sub (tendsto_sum_finset Finset.univ fun l _ ↦ ?_)
  have hc : Continuous fun M : Matrix κ m ℝ ↦ M l j :=
    (continuous_apply j).comp (continuous_apply l)
  exact tendsto_const_nhds.mul ((hc.tendsto Sbdy.pinv).comp ht)

end PreprocessedVoltage

/-! ### Section IV-A: Interior Subdomain Characteristic Blocking -/

section InteriorBlocking

variable {ι : Type*}

/-- Interior conductivity perturbation blocking operator `δσ ↦ δσ χ_M` restricting an iterate to an
interior region of interest `M : Set ι`. -/
noncomputable def interiorBlock (M : Set ι) (δσ : ι → ℝ) : ι → ℝ :=
  Set.indicator M δσ

/-- Definitional formula for `Papers.«arxiv-2203.00250».interiorBlock`. -/
theorem interiorBlock_def (M : Set ι) (δσ : ι → ℝ) :
    interiorBlock M δσ = Set.indicator M δσ := by rfl

@[simp, grind =]
theorem interiorBlock_of_mem {M : Set ι} {q : ι} (hq : q ∈ M) (δσ : ι → ℝ) :
    interiorBlock M δσ q = δσ q :=
  Set.indicator_of_mem hq δσ

@[simp, grind =]
theorem interiorBlock_of_notMem {M : Set ι} {q : ι} (hq : q ∉ M) (δσ : ι → ℝ) :
    interiorBlock M δσ q = 0 :=
  Set.indicator_of_notMem hq δσ

@[simp, grind =]
theorem interiorBlock_zero (M : Set ι) :
    interiorBlock M (0 : ι → ℝ) = 0 := by
  simp [interiorBlock]

@[simp, grind =]
theorem interiorBlock_empty (δσ : ι → ℝ) :
    interiorBlock (∅ : Set ι) δσ = 0 :=
  Set.indicator_empty δσ

@[simp, grind =]
theorem interiorBlock_univ (δσ : ι → ℝ) :
    interiorBlock Set.univ δσ = δσ :=
  Set.indicator_univ δσ

/-- Pointwise characteristic-function product representation
`(interiorBlock M δσ) q = δσ q * χ_M(q)`. -/
theorem interiorBlock_apply_eq_mul_indicator (M : Set ι) (δσ : ι → ℝ) (q : ι) :
    interiorBlock M δσ q = δσ q * Set.indicator M (1 : ι → ℝ) q := by
  by_cases hq : q ∈ M <;> simp [hq]

/-- Idempotence of interior subdomain blocking: `interiorBlock M (interiorBlock M δσ) =
interiorBlock M δσ`. -/
@[simp, grind =]
theorem interiorBlock_idem (M : Set ι) (δσ : ι → ℝ) :
    interiorBlock M (interiorBlock M δσ) = interiorBlock M δσ := by
  ext q
  by_cases hq : q ∈ M <;> simp [hq]

/-- Self-adjointness of `interiorBlock M` with respect to the Euclidean dot product. -/
theorem dotProduct_interiorBlock_left [Fintype ι] (M : Set ι) (u v : ι → ℝ) :
    dotProduct (interiorBlock M u) v = dotProduct u (interiorBlock M v) := by
  simp only [dotProduct]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  by_cases hq : q ∈ M <;> simp [hq]

/-- **Pythagorean decomposition for interior characteristic blocking.** Every perturbation `δσ`
splits orthogonally into its interior restriction `interiorBlock M δσ` and exterior complement
`δσ - interiorBlock M δσ` in squared `ℓ₂` norm. -/
theorem vecL2NormSq_eq_interiorBlock_add_sub [Fintype ι] (M : Set ι) (δσ : ι → ℝ) :
    Matrix.vecL2NormSq δσ =
      Matrix.vecL2NormSq (interiorBlock M δσ) +
        Matrix.vecL2NormSq (δσ - interiorBlock M δσ) := by
  rw [Matrix.vecL2NormSq_def, Matrix.vecL2NormSq_def, Matrix.vecL2NormSq_def,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  by_cases hq : q ∈ M <;> simp [hq]

/-- **Norm contraction of interior characteristic blocking.** Restricting an iterate to `M` never
increases its squared Euclidean norm: `Matrix.vecL2NormSq (interiorBlock M δσ) ≤
Matrix.vecL2NormSq δσ`. -/
theorem vecL2NormSq_interiorBlock_le [Fintype ι] (M : Set ι) (δσ : ι → ℝ) :
    Matrix.vecL2NormSq (interiorBlock M δσ) ≤ Matrix.vecL2NormSq δσ := by
  rw [vecL2NormSq_eq_interiorBlock_add_sub M δσ]
  linarith [Matrix.vecL2NormSq_nonneg (δσ - interiorBlock M δσ)]

end InteriorBlocking

/-! ### Section V-A: Reconstruction Accuracy Metrics (`RE`, `MSE`, `PSNR`) -/

section AccuracyMetrics

variable {P : Type*} [Fintype P]

private lemma norm_toLp_eq_sqrt_vecL2NormSq (u : P → ℝ) :
    ‖(WithLp.toLp 2 u : EuclideanSpace ℝ P)‖ = Real.sqrt (Matrix.vecL2NormSq u) := by
  rw [← Real.sqrt_sq (norm_nonneg (WithLp.toLp 2 u)), norm_sq_toLp_eq_vecL2NormSq]

private lemma sqrt_vecL2NormSq_add_le (u v : P → ℝ) :
    Real.sqrt (Matrix.vecL2NormSq (u + v)) ≤
      Real.sqrt (Matrix.vecL2NormSq u) + Real.sqrt (Matrix.vecL2NormSq v) := by
  rw [← norm_toLp_eq_sqrt_vecL2NormSq, ← norm_toLp_eq_sqrt_vecL2NormSq,
    ← norm_toLp_eq_sqrt_vecL2NormSq]
  exact norm_add_le (WithLp.toLp 2 u) (WithLp.toLp 2 v)

/-- Relative `ℓ₂` reconstruction error `RE(n) = ‖σ_n - σ^*‖₂ / ‖σ^*‖₂`. -/
noncomputable def relativeError (σn σStar : P → ℝ) : ℝ :=
  Real.sqrt (Matrix.vecL2NormSq (σn - σStar)) / Real.sqrt (Matrix.vecL2NormSq σStar)

/-- Definitional formula for `Papers.«arxiv-2203.00250».relativeError`. -/
theorem relativeError_def (σn σStar : P → ℝ) :
    relativeError σn σStar =
      Real.sqrt (Matrix.vecL2NormSq (σn - σStar)) / Real.sqrt (Matrix.vecL2NormSq σStar) := by rfl

@[simp, grind =]
theorem relativeError_self (σStar : P → ℝ) :
    relativeError σStar σStar = 0 := by
  simp [relativeError]

/-- For nonzero ground truth `σStar ≠ 0`, `relativeError σn σStar` is nonnegative (with strictly
positive denominator `0 < √(vecL2NormSq σStar)`). -/
theorem relativeError_nonneg (σn : P → ℝ) {σStar : P → ℝ} (hσ : σStar ≠ 0) :
    0 ≤ relativeError σn σStar := by
  have hpos : 0 < Real.sqrt (Matrix.vecL2NormSq σStar) :=
    Real.sqrt_pos.mpr (lt_of_le_of_ne (Matrix.vecL2NormSq_nonneg σStar)
      (Ne.symm (mt Matrix.vecL2NormSq_eq_zero_iff.mp hσ)))
  exact div_nonneg (Real.sqrt_nonneg _) hpos.le

/-- For nonzero ground truth `σStar ≠ 0`, `relativeError σn σStar = 0` holds if and only if
`σn = σStar`. -/
theorem relativeError_eq_zero_iff {σn σStar : P → ℝ} (hσ : σStar ≠ 0) :
    relativeError σn σStar = 0 ↔ σn = σStar := by
  have hpos : 0 < Real.sqrt (Matrix.vecL2NormSq σStar) :=
    Real.sqrt_pos.mpr (lt_of_le_of_ne (Matrix.vecL2NormSq_nonneg σStar)
      (Ne.symm (mt Matrix.vecL2NormSq_eq_zero_iff.mp hσ)))
  rw [relativeError_def, div_eq_zero_iff, or_iff_left hpos.ne',
    Real.sqrt_eq_zero (Matrix.vecL2NormSq_nonneg _), Matrix.vecL2NormSq_eq_zero_iff, sub_eq_zero]

/-- Triangle inequality for `relativeError` with respect to a nonzero reference `σStar ≠ 0`. -/
theorem relativeError_triangle (σ₁ σ₂ : P → ℝ) {σStar : P → ℝ} (hσ : σStar ≠ 0) :
    relativeError σ₁ σStar ≤
      Real.sqrt (Matrix.vecL2NormSq (σ₁ - σ₂)) / Real.sqrt (Matrix.vecL2NormSq σStar) +
        relativeError σ₂ σStar := by
  have hpos : 0 < Real.sqrt (Matrix.vecL2NormSq σStar) :=
    Real.sqrt_pos.mpr (lt_of_le_of_ne (Matrix.vecL2NormSq_nonneg σStar)
      (Ne.symm (mt Matrix.vecL2NormSq_eq_zero_iff.mp hσ)))
  rw [relativeError_def, relativeError_def, ← add_div]
  refine div_le_div_of_nonneg_right ?_ hpos.le
  have hsplit : σ₁ - σStar = (σ₁ - σ₂) + (σ₂ - σStar) := by abel
  rw [hsplit]
  exact sqrt_vecL2NormSq_add_le (σ₁ - σ₂) (σ₂ - σStar)

/-- Positive scale invariance of `relativeError`: for `0 < c` and `σStar ≠ 0`,
`relativeError (c • σn) (c • σStar) = relativeError σn σStar`. -/
theorem relativeError_smul (σn : P → ℝ) {σStar : P → ℝ} (hσ : σStar ≠ 0) {c : ℝ} (hc : 0 < c) :
    relativeError (c • σn) (c • σStar) = relativeError σn σStar := by
  have hden : Real.sqrt (Matrix.vecL2NormSq σStar) ≠ 0 :=
    (Real.sqrt_pos.mpr (lt_of_le_of_ne (Matrix.vecL2NormSq_nonneg σStar)
      (Ne.symm (mt Matrix.vecL2NormSq_eq_zero_iff.mp hσ)))).ne'
  rw [relativeError_def, relativeError_def, ← smul_sub, Matrix.vecL2NormSq_smul,
    Matrix.vecL2NormSq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq hc.le, div_eq_div_iff (mul_ne_zero hc.ne' hden) hden]
  ring

/-- Repaired mean square error `MSE(n) = |P|⁻¹ * ∑ i, (σ_n(i) - σ^*(i)) ^ 2`. -/
noncomputable def meanSquareError (σn σStar : P → ℝ) : ℝ :=
  (Fintype.card P : ℝ)⁻¹ * ∑ i : P, (σn i - σStar i) ^ 2

/-- Definitional formula for `Papers.«arxiv-2203.00250».meanSquareError`. -/
theorem meanSquareError_def (σn σStar : P → ℝ) :
    meanSquareError σn σStar = (Fintype.card P : ℝ)⁻¹ * ∑ i : P, (σn i - σStar i) ^ 2 := by rfl

/-- Bridge expressing `meanSquareError` in terms of `Matrix.vecL2NormSq`. -/
theorem meanSquareError_eq_inv_card_mul_vecL2NormSq (σn σStar : P → ℝ) :
    meanSquareError σn σStar = (Fintype.card P : ℝ)⁻¹ * Matrix.vecL2NormSq (σn - σStar) := by
  rw [meanSquareError_def, Matrix.vecL2NormSq_def]
  rfl

@[simp, grind =]
theorem meanSquareError_self (σStar : P → ℝ) :
    meanSquareError σStar σStar = 0 := by
  simp [meanSquareError]

/-- Symmetry of `meanSquareError`. -/
theorem meanSquareError_comm (σn σStar : P → ℝ) :
    meanSquareError σn σStar = meanSquareError σStar σn := by
  rw [meanSquareError_eq_inv_card_mul_vecL2NormSq, meanSquareError_eq_inv_card_mul_vecL2NormSq,
    ← neg_sub σStar σn, Matrix.vecL2NormSq_neg]

/-- Quadratic homogeneity of `meanSquareError` under scalar multiplication. -/
theorem meanSquareError_smul (c : ℝ) (σn σStar : P → ℝ) :
    meanSquareError (c • σn) (c • σStar) = c ^ 2 * meanSquareError σn σStar := by
  rw [meanSquareError_eq_inv_card_mul_vecL2NormSq, meanSquareError_eq_inv_card_mul_vecL2NormSq,
    ← smul_sub, Matrix.vecL2NormSq_smul]
  ring

/-- Nonnegativity of `meanSquareError`. -/
theorem meanSquareError_nonneg (σn σStar : P → ℝ) :
    0 ≤ meanSquareError σn σStar := by
  rw [meanSquareError_eq_inv_card_mul_vecL2NormSq]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Matrix.vecL2NormSq_nonneg _)

/-- Human-experiment TV-reference relative error `\widetilde{RE}(n) = RE(σ_n, σ_{TV})`. -/
noncomputable def tvRelativeError (σn σTV : P → ℝ) : ℝ :=
  relativeError σn σTV

/-- Definitional formula for `Papers.«arxiv-2203.00250».tvRelativeError`. -/
theorem tvRelativeError_def (σn σTV : P → ℝ) :
    tvRelativeError σn σTV = relativeError σn σTV := by rfl

@[simp, grind =]
theorem tvRelativeError_self (σTV : P → ℝ) :
    tvRelativeError σTV σTV = 0 :=
  relativeError_self σTV

/-- For `σTV ≠ 0`, `tvRelativeError σn σTV = 0` holds if and only if `σn = σTV`. -/
theorem tvRelativeError_eq_zero_iff {σn σTV : P → ℝ} (hσ : σTV ≠ 0) :
    tvRelativeError σn σTV = 0 ↔ σn = σTV :=
  relativeError_eq_zero_iff hσ

end AccuracyMetrics

section NonemptyAccuracyMetrics

variable {P : Type*} [Fintype P] [Nonempty P]

/-- On a nonempty pixel or element set `P`, `meanSquareError σn σStar = 0` if and only if
`σn = σStar`. -/
@[simp, grind =]
theorem meanSquareError_eq_zero_iff {σn σStar : P → ℝ} :
    meanSquareError σn σStar = 0 ↔ σn = σStar := by
  have hcard : (Fintype.card P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [meanSquareError_eq_inv_card_mul_vecL2NormSq, mul_eq_zero, inv_eq_zero,
    or_iff_right hcard, Matrix.vecL2NormSq_eq_zero_iff, sub_eq_zero]

/-- On a nonempty pixel or element set `P`, distinct conductivities `σn ≠ σStar` have strictly
positive `meanSquareError`. -/
theorem meanSquareError_pos_of_ne {σn σStar : P → ℝ} (hne : σn ≠ σStar) :
    0 < meanSquareError σn σStar :=
  lt_of_le_of_ne (meanSquareError_nonneg σn σStar) (Ne.symm (mt meanSquareError_eq_zero_iff.mp hne))

/-- Peak squared conductivity amplitude `max(σ_n ⊙ σ_n) = sup'_{i ∈ univ} (σ_n i)^2` on a nonempty
finite grid `P`. -/
noncomputable def peakSq (σn : P → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ (σn i) ^ 2

/-- Definitional formula for `Papers.«arxiv-2203.00250».peakSq`. -/
theorem peakSq_def (σn : P → ℝ) :
    peakSq σn = Finset.univ.sup' Finset.univ_nonempty fun i ↦ (σn i) ^ 2 := by rfl

/-- `peakSq σn` coincides with the maximum of the Hadamard product `σn * σn`. -/
theorem peakSq_eq_sup'_hadamard_self (σn : P → ℝ) :
    peakSq σn = Finset.univ.sup' Finset.univ_nonempty (σn * σn) := by
  rw [peakSq_def]
  exact Finset.sup'_congr Finset.univ_nonempty rfl fun i _ ↦ sq (σn i)

/-- Every pixel square `(σn i) ^ 2` is bounded above by `peakSq σn`. -/
theorem sq_le_peakSq (σn : P → ℝ) (i : P) :
    (σn i) ^ 2 ≤ peakSq σn :=
  Finset.le_sup' (fun j ↦ (σn j) ^ 2) (Finset.mem_univ i)

/-- `peakSq σn` is nonnegative. -/
theorem peakSq_nonneg (σn : P → ℝ) :
    0 ≤ peakSq σn :=
  let ⟨i⟩ := ‹Nonempty P›
  (sq_nonneg (σn i)).trans (sq_le_peakSq σn i)

@[simp, grind =]
theorem peakSq_zero :
    peakSq (0 : P → ℝ) = 0 := by
  apply le_antisymm
  · exact Finset.sup'_le Finset.univ_nonempty _ fun _ _ ↦ by simp
  · exact peakSq_nonneg 0

@[simp, grind =]
theorem peakSq_neg (σn : P → ℝ) :
    peakSq (-σn) = peakSq σn := by
  rw [peakSq_def, peakSq_def]
  exact Finset.sup'_congr Finset.univ_nonempty rfl fun i _ ↦ neg_sq (σn i)

@[simp, grind =]
theorem peakSq_eq_zero_iff {σn : P → ℝ} :
    peakSq σn = 0 ↔ σn = 0 := by
  refine ⟨fun h ↦ funext fun i ↦ sq_eq_zero_iff.mp ?_, fun h ↦ h ▸ peakSq_zero⟩
  exact le_antisymm ((sq_le_peakSq σn i).trans h.le) (sq_nonneg (σn i))

/-- For any nonzero conductivity vector `σn ≠ 0`, `0 < peakSq σn`. -/
theorem peakSq_pos_of_ne_zero {σn : P → ℝ} (hσn : σn ≠ 0) :
    0 < peakSq σn :=
  lt_of_le_of_ne (peakSq_nonneg σn) (Ne.symm (mt peakSq_eq_zero_iff.mp hσn))

/-- Quadratic homogeneity of `peakSq` under scalar multiplication. -/
theorem peakSq_smul (c : ℝ) (σn : P → ℝ) :
    peakSq (c • σn) = c ^ 2 * peakSq σn := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
    apply le_antisymm
    · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
      simpa only [Pi.smul_apply, smul_eq_mul, mul_pow] using
        mul_le_mul_of_nonneg_left (sq_le_peakSq σn i) hc2.le
    · rw [← le_div_iff₀' hc2]
      refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
      rw [le_div_iff₀' hc2]
      simpa only [Pi.smul_apply, smul_eq_mul, mul_pow] using sq_le_peakSq (c • σn) i

/-- Peak signal-to-noise ratio `PSNR(n) = 10 log_{10} (max(σ_n ⊙ σ_n) / MSE(n))`. -/
noncomputable def psnr (σn σStar : P → ℝ) : ℝ :=
  10 * Real.logb 10 (peakSq σn / meanSquareError σn σStar)

/-- Definitional formula for `Papers.«arxiv-2203.00250».psnr`. -/
theorem psnr_def (σn σStar : P → ℝ) :
    psnr σn σStar = 10 * Real.logb 10 (peakSq σn / meanSquareError σn σStar) := by rfl

/-- **Strict monotonicity of `psnr` as `meanSquareError` decreases.** For non-degenerate
reconstructions `σ₁ ≠ 0`, `σ₂ ≠ σStar` with `peakSq σ₁ ≤ peakSq σ₂` and
`meanSquareError σ₂ σStar < meanSquareError σ₁ σStar`, we have `psnr σ₁ σStar < psnr σ₂ σStar`. -/
theorem psnr_lt_psnr_of_meanSquareError_lt {σ₁ σ₂ σStar : P → ℝ} (hσ₁ : σ₁ ≠ 0)
    (hne₂ : σ₂ ≠ σStar) (hpeak : peakSq σ₁ ≤ peakSq σ₂)
    (hmse : meanSquareError σ₂ σStar < meanSquareError σ₁ σStar) :
    psnr σ₁ σStar < psnr σ₂ σStar := by
  have hp₁ : 0 < peakSq σ₁ := peakSq_pos_of_ne_zero hσ₁
  have hm₂ : 0 < meanSquareError σ₂ σStar := meanSquareError_pos_of_ne hne₂
  have hm₁ : 0 < meanSquareError σ₁ σStar := hm₂.trans hmse
  have hquot_pos : 0 < peakSq σ₁ / meanSquareError σ₁ σStar := div_pos hp₁ hm₁
  have hquot_lt : peakSq σ₁ / meanSquareError σ₁ σStar < peakSq σ₂ / meanSquareError σ₂ σStar :=
    (div_lt_div_of_pos_left hp₁ hm₂ hmse).trans_le (div_le_div_of_nonneg_right hpeak hm₂.le)
  rw [psnr_def, psnr_def]
  exact mul_lt_mul_of_pos_left (Real.logb_lt_logb (by norm_num) hquot_pos hquot_lt) (by norm_num)

/-- **Exact decibel scale invariance of `psnr`.** For any nonzero conductivity `σn ≠ 0`,
`σn ≠ σStar`, and positive unit rescaling `0 < c`, `psnr (c • σn) (c • σStar) = psnr σn σStar`. -/
theorem psnr_smul {σn σStar : P → ℝ} (hσn : σn ≠ 0) (hne : σn ≠ σStar) {c : ℝ} (hc : 0 < c) :
    psnr (c • σn) (c • σStar) = psnr σn σStar := by
  have hp : 0 < peakSq σn := peakSq_pos_of_ne_zero hσn
  have hm : 0 < meanSquareError σn σStar := meanSquareError_pos_of_ne hne
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc.ne'
  have hp_c : peakSq (c • σn) ≠ 0 := by rw [peakSq_smul]; exact mul_ne_zero hc2 hp.ne'
  have hm_c : meanSquareError (c • σn) (c • σStar) ≠ 0 := by
    rw [meanSquareError_smul]; exact mul_ne_zero hc2 hm.ne'
  rw [psnr_def, psnr_def, Real.logb_div hp_c hm_c, Real.logb_div hp.ne' hm.ne',
    peakSq_smul, meanSquareError_smul, Real.logb_mul hc2 hp.ne', Real.logb_mul hc2 hm.ne']
  ring

/-- Human-experiment TV-reference peak signal-to-noise ratio
`\widetilde{PSNR}(n) = PSNR(σ_n, σ_{TV})`. -/
noncomputable def tvPsnr (σn σTV : P → ℝ) : ℝ :=
  psnr σn σTV

/-- Definitional formula for `Papers.«arxiv-2203.00250».tvPsnr`. -/
theorem tvPsnr_def (σn σTV : P → ℝ) :
    tvPsnr σn σTV = psnr σn σTV := by rfl

/-- Positive decibel scale invariance of `tvPsnr` when `σn ≠ 0` and `σn ≠ σTV`. -/
theorem tvPsnr_smul {σn σTV : P → ℝ} (hσn : σn ≠ 0) (hne : σn ≠ σTV) {c : ℝ} (hc : 0 < c) :
    tvPsnr (c • σn) (c • σTV) = tvPsnr σn σTV :=
  psnr_smul hσn hne hc

end NonemptyAccuracyMetrics

/-! ### Section V-A: Statement Discrepancy Witnesses on `Fin 256 × Fin 256` -/

section DiscrepancyWitnesses

/-- Literal `1/2`-exponent average `|P|⁻¹ * ∑ i, √(σ_n(i) - σ^*(i))` formed with the `1/2` power of
pixel differences in place of squared differences. -/
noncomputable def literalRootError {P : Type*} [Fintype P] (σn σStar : P → ℝ) : ℝ :=
  (Fintype.card P : ℝ)⁻¹ * ∑ i : P, Real.sqrt (σn i - σStar i)

/-- Definitional formula for `Papers.«arxiv-2203.00250».literalRootError`. -/
theorem literalRootError_def {P : Type*} [Fintype P] (σn σStar : P → ℝ) :
    literalRootError σn σStar =
      (Fintype.card P : ℝ)⁻¹ * ∑ i : P, Real.sqrt (σn i - σStar i) := by rfl

/-- Literal `PSNR` expression formed with `literalRootError` in place of `meanSquareError`. -/
noncomputable def literalPsnr {P : Type*} [Fintype P] [Nonempty P] (σn σStar : P → ℝ) : ℝ :=
  10 * Real.logb 10 (peakSq σn / literalRootError σn σStar)

/-- Definitional formula for `Papers.«arxiv-2203.00250».literalPsnr`. -/
theorem literalPsnr_def {P : Type*} [Fintype P] [Nonempty P] (σn σStar : P → ℝ) :
    literalPsnr σn σStar = 10 * Real.logb 10 (peakSq σn / literalRootError σn σStar) := by rfl

/-- **First `256 × 256` discrepancy witness (no real square root on physical conductivities).**
For the positive background and inclusion conductivities `1.0` S/m and `1.1` S/m on
`Fin 256 × Fin 256`, every pixel difference `σ_n(i) - σ^*(i) = -1/10 < 0` has no real square
root. -/
theorem not_exists_sq_eq_sub_phantom_fin256 :
    let σn : Fin 256 × Fin 256 → ℝ := fun _ ↦ 1
    let σStar : Fin 256 × Fin 256 → ℝ := fun _ ↦ 11 / 10
    (∀ i, 0 < σn i ∧ 0 < σStar i) ∧
      ∀ i : Fin 256 × Fin 256, σn i - σStar i < 0 ∧ ¬ ∃ r : ℝ, r ^ 2 = σn i - σStar i := by
  refine ⟨fun _ ↦ ⟨by norm_num, by norm_num⟩, fun _ ↦ ⟨by norm_num, ?_⟩⟩
  rintro ⟨r, hr⟩
  nlinarith [sq_nonneg r]

private lemma peakSq_const {P : Type*} [Fintype P] [Nonempty P] (a : ℝ) :
    peakSq (fun _ : P ↦ a) = a ^ 2 := by
  apply le_antisymm
  · exact Finset.sup'_le Finset.univ_nonempty _ fun _ _ ↦ le_rfl
  · let ⟨i⟩ := ‹Nonempty P›
    exact sq_le_peakSq (fun _ : P ↦ a) i

private lemma literalRootError_const {P : Type*} [Fintype P] [Nonempty P] {a b : ℝ} :
    literalRootError (fun _ : P ↦ a) (fun _ : P ↦ b) = Real.sqrt (a - b) := by
  have hcard : (Fintype.card P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [literalRootError_def, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    inv_mul_cancel_left₀ hcard]

/-- **Second `256 × 256` discrepancy witness (failure of decibel scale invariance).**
Even when `σ_n(i) - σ^*(i) > 0` at every pixel of `Fin 256 × Fin 256` (`σ_n ≡ 2`, `σ^* ≡ 1`, so
`(σ_n(i) - σ^*(i))^{1/2} = 1 > 0` with zero square-root totalization), rescaling conductivity units
by `c = 100 > 0` shifts `literalPsnr` by `+30` dB (`literalPsnr (100 • σ_n) (100 • σ^*) =
literalPsnr σ_n σ^* + 30 ≠ literalPsnr σ_n σ^*`), whereas repaired `psnr` is invariant. -/
theorem literalPsnr_smul_hundred_fin256 :
    let σn : Fin 256 × Fin 256 → ℝ := fun _ ↦ 2
    let σStar : Fin 256 × Fin 256 → ℝ := fun _ ↦ 1
    (∀ i, 0 < σn i - σStar i) ∧
      literalPsnr ((100 : ℝ) • σn) ((100 : ℝ) • σStar) = literalPsnr σn σStar + 30 ∧
      literalPsnr ((100 : ℝ) • σn) ((100 : ℝ) • σStar) ≠ literalPsnr σn σStar ∧
      psnr ((100 : ℝ) • σn) ((100 : ℝ) • σStar) = psnr σn σStar := by
  intro σn σStar
  have hsmul_n : ((100 : ℝ) • σn) = fun _ : Fin 256 × Fin 256 ↦ (200 : ℝ) := by
    ext _; norm_num [σn]
  have hsmul_s : ((100 : ℝ) • σStar) = fun _ : Fin 256 × Fin 256 ↦ (100 : ℝ) := by
    ext _; norm_num [σStar]
  have hbase : literalPsnr σn σStar = 10 * Real.logb 10 4 := by
    rw [literalPsnr_def, peakSq_const 2, literalRootError_const]
    have h1 : Real.sqrt ((2 : ℝ) - 1) = 1 := by norm_num
    rw [h1]
    norm_num
  have hscaled : literalPsnr ((100 : ℝ) • σn) ((100 : ℝ) • σStar) =
      10 * Real.logb 10 4 + 30 := by
    rw [hsmul_n, hsmul_s, literalPsnr_def, peakSq_const 200, literalRootError_const]
    have h100 : Real.sqrt ((200 : ℝ) - 100) = 10 := by
      have hsq : (200 : ℝ) - 100 = 10 ^ 2 := by norm_num
      rw [hsq, Real.sqrt_sq (by norm_num)]
    have hdiv : (200 : ℝ) ^ 2 / 10 = 4 * (10 : ℝ) ^ 3 := by norm_num
    rw [h100, hdiv, Real.logb_mul (by norm_num) (by norm_num), Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]
    ring
  have hσn_ne : σn ≠ 0 := fun h ↦ by
    have h0 : σn (0, 0) = 0 := congrFun h (0, 0)
    norm_num [σn] at h0
  have hne : σn ≠ σStar := fun h ↦ by
    have h0 : σn (0, 0) = σStar (0, 0) := congrFun h (0, 0)
    norm_num [σn, σStar] at h0
  refine ⟨fun _ ↦ by norm_num [σn, σStar], hscaled.trans (by rw [hbase]), ?_,
    psnr_smul hσn_ne hne (by norm_num)⟩
  rw [hscaled, hbase]
  linarith

end DiscrepancyWitnesses

end Papers.arxiv_2203_00250
