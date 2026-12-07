module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization)
from: Youssef Diouane, Selime Gürol, Alexandre Scotto Di Perrotolo, Xavier Vasseur,
"A general error analysis for randomized low-rank approximation methods",
arXiv:2206.08793 (2022-06-17 source), https://arxiv.org/abs/2206.08793v2.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.NumericalAnalysis.LinearAlgebra.LowRankPreconditioning
public import TauCeti.Analysis.Matrix.Sqrt

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Definitions, SVD Partitions, Covariance Blocks, and Norm APIs for Low-Rank Error Analysis

Foundational definitions and structural lemmas for the deterministic and non-standard Gaussian
low-rank approximation error analysis of Diouane, Gürol, Scotto di Perrotolo, and Vasseur
(`arXiv:2206.08793v2`).

## Main declarations

* `Papers.arxiv_2206_08793.frobNorm`: unbundled Frobenius norm matching Mathlib's
  `Matrix.Norms.Frobenius`, with trace/entry formulas, submultiplicativity, Loewner monotonicity,
  and measurability alongside `Matrix.spectralNorm`.
* `Papers.arxiv_2206_08793.phi`: the concave bounded scalar map `x ↦ x / √(1 + x ^ 2)` relating
  singular values of the tangent and sine matrices, with tangent-line concavity inequalities.
* `Papers.arxiv_2206_08793.svdLeftTop`, `svdLeftBot`, `svdRightTop`, `svdRightBot`,
  `svdSigmaTop`, `svdSigmaBot`, `svdSigmaHat`, `svdTrunc`, `svdResidual`: partitioned full SVD
  blocks `U_k`, `U_⊥`, `V_k`, `V_⊥`, `Σ_k`, `Σ_⊥`, `Σ̂_k`, `A_k`, `A_⊥`, with orthogonality,
  completeness, Gram, and norm identities.
* `Papers.arxiv_2206_08793.tangentMatrix`, `sineMatrix`, `projCovTop`, `projCovCross`,
  `projCovBot`, `condCov`, `cDepSp`, `cDepF`, `cSp`, `cF`, `cTotSp`, `cTotF`,
  `covMinNonzeroEig`: tangent/sine matrices, projected covariance blocks `Cov_k`, `Cov_{⊥,k}`,
  `Cov̄_k`, conditional covariance `Cov(Ω_⊥ | Ω_k)`, expectation constants, and smallest nonzero
  covariance eigenvalue `λ_r`.

## Source correspondence

* `main.tex`, Section `\label{sec:1}` and Section `\label{sec:2}`:
  Eqs. `\label{eq:partitioning_svd}`,
  `\label{eq:expectation_norm_omega_k:2}`–`\label{eq:expectation_norm_omega_k:CF}`.

## Formalization Notes

None in definitions (see `README.md#formalization-notes` for theorem-level discrepancies).
-/

@[expose] public section

noncomputable section

open Matrix Real
open scoped BigOperators MatrixOrder

namespace Papers.arxiv_2206_08793

/-! ### 1. Frobenius and Spectral Norm Calculus -/

section Norms

variable {m n p q : Type*} [Fintype m] [Fintype n] [Fintype p] [Fintype q]

/-- The Frobenius norm of a real matrix `M : Matrix m n ℝ`, coinciding with Mathlib's scoped
`Matrix.Norms.Frobenius` norm `√(∑ i, ∑ j, M i j ^ 2)`. -/
def frobNorm (M : Matrix m n ℝ) : ℝ :=
  @Norm.norm (Matrix m n ℝ) Matrix.frobeniusSeminormedAddCommGroup.toNorm M

/-- Definitional expansion of `Papers.arxiv_2206_08793.frobNorm`. -/
theorem frobNorm_def (M : Matrix m n ℝ) :
    frobNorm M = @Norm.norm (Matrix m n ℝ) Matrix.frobeniusSeminormedAddCommGroup.toNorm M := rfl

/-- The Frobenius norm is nonnegative. -/
theorem frobNorm_nonneg (M : Matrix m n ℝ) : 0 ≤ frobNorm M := by
  open scoped Matrix.Norms.Frobenius in
  exact norm_nonneg M

/-- The Frobenius norm of the zero matrix is `0`. -/
@[simp, grind =]
theorem frobNorm_zero : frobNorm (0 : Matrix m n ℝ) = 0 := by
  open scoped Matrix.Norms.Frobenius in
  exact norm_zero

/-- Negation preserves `frobNorm`. -/
@[simp, grind =]
theorem frobNorm_neg (M : Matrix m n ℝ) : frobNorm (-M) = frobNorm M := by
  open scoped Matrix.Norms.Frobenius in
  exact norm_neg M

/-- Transposition preserves `frobNorm`. -/
@[simp, grind =]
theorem frobNorm_transpose (M : Matrix m n ℝ) : frobNorm Mᵀ = frobNorm M := by
  open scoped Matrix.Norms.Frobenius in
  exact Matrix.frobenius_norm_transpose M

/-- Scalar homogeneity of `frobNorm`. -/
@[simp, grind =]
theorem frobNorm_smul (c : ℝ) (M : Matrix m n ℝ) : frobNorm (c • M) = |c| * frobNorm M := by
  open scoped Matrix.Norms.Frobenius in
  exact norm_smul c M

/-- Triangle inequality for `frobNorm`. -/
theorem frobNorm_add_le (M N : Matrix m n ℝ) : frobNorm (M + N) ≤ frobNorm M + frobNorm N := by
  open scoped Matrix.Norms.Frobenius in
  exact norm_add_le M N

/-- Subtraction triangle inequality for `frobNorm`. -/
theorem frobNorm_sub_le (M N : Matrix m n ℝ) : frobNorm (M - N) ≤ frobNorm M + frobNorm N := by
  open scoped Matrix.Norms.Frobenius in
  exact norm_sub_le M N

/-- Entrywise sum-of-squares formula for `frobNorm M ^ 2`. -/
theorem frobNorm_sq_eq_sum_sq (M : Matrix m n ℝ) :
    frobNorm M ^ 2 = ∑ i : m, ∑ j : n, M i j ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  rw [frobNorm_def, ← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq (M i j)).symm

/-- Trace formula `frobNorm M ^ 2 = (Mᵀ * M).trace`. -/
theorem frobNorm_sq_eq_trace_transpose_mul (M : Matrix m n ℝ) :
    frobNorm M ^ 2 = (Mᵀ * M).trace := by
  rw [frobNorm_sq_eq_sum_sq, Finset.sum_comm]
  simp [Matrix.trace, Matrix.mul_apply, sq]

/-- Trace formula `frobNorm M ^ 2 = (M * Mᵀ).trace`. -/
theorem frobNorm_sq_eq_trace_mul_transpose (M : Matrix m n ℝ) :
    frobNorm M ^ 2 = (M * Mᵀ).trace := by
  rw [← frobNorm_transpose, frobNorm_sq_eq_trace_transpose_mul, Matrix.transpose_transpose]

/-- Square-root trace formula `frobNorm M = √((Mᵀ * M).trace)`. -/
theorem frobNorm_eq_sqrt_trace_transpose_mul (M : Matrix m n ℝ) :
    frobNorm M = Real.sqrt (Mᵀ * M).trace := by
  rw [← frobNorm_sq_eq_trace_transpose_mul, Real.sqrt_sq (frobNorm_nonneg M)]

/-- The Frobenius norm of the identity matrix is `√|n|`. -/
@[simp, grind =]
theorem frobNorm_one [DecidableEq n] :
    frobNorm (1 : Matrix n n ℝ) = Real.sqrt (Fintype.card n : ℝ) := by
  open scoped Matrix.Norms.Frobenius in
  exact Matrix.frobenius_norm_one

/-- `frobNorm M` is `0` if and only if `M = 0`. -/
@[simp, grind =]
theorem frobNorm_eq_zero_iff (M : Matrix m n ℝ) : frobNorm M = 0 ↔ M = 0 := by
  open scoped Matrix.Norms.Frobenius in
  exact norm_eq_zero

/-- The spectral norm never exceeds the Frobenius norm. -/
theorem spectralNorm_le_frobNorm [DecidableEq n] (M : Matrix m n ℝ) :
    Matrix.spectralNorm M ≤ frobNorm M := by
  open scoped Matrix.Norms.Frobenius in
  exact Matrix.spectralNorm_le_frobenius_norm M

/-- Left spectral–Frobenius strong submultiplicativity: `‖M * N‖_F ≤ ‖M‖_2 * ‖N‖_F`. -/
theorem frobNorm_mul_le_spectralNorm_mul [DecidableEq n] (M : Matrix m n ℝ) (N : Matrix n p ℝ) :
    frobNorm (M * N) ≤ Matrix.spectralNorm M * frobNorm N := by
  open scoped Matrix.Norms.Frobenius in
  exact Matrix.frobenius_norm_mul_le_spectralNorm_mul M N

/-- Right Frobenius–spectral strong submultiplicativity: `‖M * N‖_F ≤ ‖M‖_F * ‖N‖_2`. -/
theorem frobNorm_mul_le_mul_spectralNorm [DecidableEq p] (M : Matrix m n ℝ) (N : Matrix n p ℝ) :
    frobNorm (M * N) ≤ frobNorm M * Matrix.spectralNorm N := by
  open scoped Matrix.Norms.Frobenius in
  exact Matrix.frobenius_norm_mul_le_mul_spectralNorm M N

/-- Two-sided strong submultiplicativity in Frobenius norm:
`‖M * N * Q‖_F ≤ ‖M‖_2 * ‖N‖_F * ‖Q‖_2`. -/
theorem frobNorm_mul_mul_le [DecidableEq n] [DecidableEq q] (M : Matrix m n ℝ) (N : Matrix n p ℝ)
    (Q : Matrix p q ℝ) :
    frobNorm (M * N * Q) ≤ Matrix.spectralNorm M * frobNorm N * Matrix.spectralNorm Q := by
  calc
    frobNorm (M * N * Q) ≤ frobNorm (M * N) * Matrix.spectralNorm Q :=
      frobNorm_mul_le_mul_spectralNorm _ _
    _ ≤ (Matrix.spectralNorm M * frobNorm N) * Matrix.spectralNorm Q :=
      mul_le_mul_of_nonneg_right (frobNorm_mul_le_spectralNorm_mul M N)
        (Matrix.spectralNorm_nonneg Q)

/-- Two-sided strong submultiplicativity in spectral norm:
`‖M * N * Q‖_2 ≤ ‖M‖_2 * ‖N‖_2 * ‖Q‖_2`. -/
theorem spectralNorm_mul_mul_le [DecidableEq n] [DecidableEq p] [DecidableEq q]
    (M : Matrix m n ℝ) (N : Matrix n p ℝ) (Q : Matrix p q ℝ) :
    Matrix.spectralNorm (M * N * Q) ≤
      Matrix.spectralNorm M * Matrix.spectralNorm N * Matrix.spectralNorm Q :=
  (Matrix.spectralNorm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right (Matrix.spectralNorm_mul_le _ _) (Matrix.spectralNorm_nonneg Q))

/-- Loewner monotonicity of `frobNorm` via right Gram matrices:
`Mᵀ * M ≤ Nᵀ * N → ‖M‖_F ≤ ‖N‖_F`. -/
theorem frobNorm_le_of_transpose_mul_self_le {r : Type*} [Fintype r]
    {M : Matrix m n ℝ} {N : Matrix r n ℝ} (h : Mᵀ * M ≤ Nᵀ * N) :
    frobNorm M ≤ frobNorm N := by
  have htr : (Nᵀ * N - Mᵀ * M).PosSemidef := Matrix.le_iff.mp h
  have htr_nn : 0 ≤ (Nᵀ * N - Mᵀ * M).trace :=
    Finset.sum_nonneg fun i _ ↦ htr.diag_nonneg
  rw [Matrix.trace_sub, sub_nonneg, ← frobNorm_sq_eq_trace_transpose_mul,
    ← frobNorm_sq_eq_trace_transpose_mul] at htr_nn
  exact (sq_le_sq₀ (frobNorm_nonneg M) (frobNorm_nonneg N)).mp htr_nn

/-- Loewner monotonicity of `frobNorm` via left Gram matrices:
`M * Mᵀ ≤ N * Nᵀ → ‖M‖_F ≤ ‖N‖_F`. -/
theorem frobNorm_le_of_mul_transpose_self_le {r : Type*} [Fintype r]
    {M : Matrix m n ℝ} {N : Matrix m r ℝ} (h : M * Mᵀ ≤ N * Nᵀ) :
    frobNorm M ≤ frobNorm N := by
  rw [← frobNorm_transpose M, ← frobNorm_transpose N]
  exact frobNorm_le_of_transpose_mul_self_le (by simpa only [Matrix.transpose_transpose] using h)

/-- Loewner monotonicity of `Matrix.spectralNorm` via right Gram matrices:
`Mᵀ * M ≤ Nᵀ * N → ‖M‖_2 ≤ ‖N‖_2`. -/
theorem spectralNorm_le_of_transpose_mul_self_le {r : Type*} [Fintype r] [DecidableEq n]
    {M : Matrix m n ℝ} {N : Matrix r n ℝ} (h : Mᵀ * M ≤ Nᵀ * N) :
    Matrix.spectralNorm M ≤ Matrix.spectralNorm N := by
  have hM : (Mᵀ * M).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self M
  have hN : (Nᵀ * N).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self N
  have hmax : hM.isHermitian.isSymm.maxEigenvalue ≤ hN.isHermitian.isSymm.maxEigenvalue :=
    Matrix.IsSymm.maxEigenvalue_le_of_le _ _ h
  rw [hM.maxEigenvalue_eq_l2_opNorm, hN.maxEigenvalue_eq_l2_opNorm,
    ← Matrix.spectralNorm_def, ← Matrix.spectralNorm_def,
    Matrix.spectralNorm_transpose_mul_self, Matrix.spectralNorm_transpose_mul_self] at hmax
  exact (sq_le_sq₀ (Matrix.spectralNorm_nonneg M) (Matrix.spectralNorm_nonneg N)).mp hmax

/-- Loewner monotonicity of `Matrix.spectralNorm` via left Gram matrices:
`M * Mᵀ ≤ N * Nᵀ → ‖M‖_2 ≤ ‖N‖_2`. -/
theorem spectralNorm_le_of_mul_transpose_self_le {r : Type*} [Fintype r]
    [DecidableEq n] [DecidableEq r]
    {M : Matrix m n ℝ} {N : Matrix m r ℝ} (h : M * Mᵀ ≤ N * Nᵀ) :
    Matrix.spectralNorm M ≤ Matrix.spectralNorm N := by
  classical
  rw [← Matrix.spectralNorm_transpose M, ← Matrix.spectralNorm_transpose N]
  exact spectralNorm_le_of_transpose_mul_self_le
    (by simpa only [Matrix.transpose_transpose] using h)

/-- Left multiplication by an orthonormal-column matrix preserves `frobNorm`. -/
theorem isOrthonormalCols_frobNorm_mul_left [DecidableEq n] {U : Matrix m n ℝ}
    (hU : U.IsOrthonormalCols) (M : Matrix n p ℝ) : frobNorm (U * M) = frobNorm M := by
  open scoped Matrix.Norms.Frobenius in
  exact hU.frobenius_norm_mul_left_eq M

/-- Right multiplication by the transpose of an orthonormal-column matrix preserves `frobNorm`. -/
theorem isOrthonormalCols_frobNorm_mul_transpose_right [DecidableEq p] {V : Matrix n p ℝ}
    (hV : V.IsOrthonormalCols) (M : Matrix m p ℝ) : frobNorm (M * Vᵀ) = frobNorm M := by
  open scoped Matrix.Norms.Frobenius in
  exact hV.frobenius_norm_mul_transpose_right M

/-- For any real matrix `Z`, its complementary range projector satisfies `‖I - π(Z)‖_2 ≤ 1`. -/
theorem spectralNorm_complRangeProjector_le_one [DecidableEq m] (Z : Matrix m n ℝ) :
    Matrix.spectralNorm Z.complRangeProjector ≤ 1 := by
  have h1 : Z.complRangeProjectorᵀ * Z.complRangeProjector ≤ (1 : Matrix m m ℝ)ᵀ * 1 := by
    rw [Matrix.transpose_complRangeProjector, Matrix.complRangeProjector_mul_self,
      Matrix.transpose_one, Matrix.mul_one]
    exact Matrix.complRangeProjector_le_one Z
  have hle := spectralNorm_le_of_transpose_mul_self_le h1
  by_cases hne : Nonempty m
  · open scoped Matrix.Norms.L2Operator in
    have hnorm1 : Matrix.spectralNorm (1 : Matrix m m ℝ) = 1 := by
      rw [Matrix.spectralNorm_eq_l2OpNorm]
      exact Matrix.l2_opNorm_one
    rwa [hnorm1] at hle
  · have : IsEmpty m := not_nonempty_iff.mp hne
    have h0 : Z.complRangeProjector = 0 := Subsingleton.elim _ _
    rw [h0, Matrix.spectralNorm_zero]
    exact zero_le_one

/-- For any real matrix `Z`, its range projector satisfies `‖π(Z)‖_2 ≤ 1`. -/
theorem spectralNorm_rangeProjector_le_one [DecidableEq m] (Z : Matrix m n ℝ) :
    Matrix.spectralNorm Z.rangeProjector ≤ 1 := by
  have h1 : Z.rangeProjectorᵀ * Z.rangeProjector ≤ (1 : Matrix m m ℝ)ᵀ * 1 := by
    rw [Matrix.transpose_rangeProjector, Matrix.rangeProjector_mul_self,
      Matrix.transpose_one, Matrix.mul_one]
    exact Matrix.rangeProjector_le_one Z
  have hle := spectralNorm_le_of_transpose_mul_self_le h1
  by_cases hne : Nonempty m
  · open scoped Matrix.Norms.L2Operator in
    have hnorm1 : Matrix.spectralNorm (1 : Matrix m m ℝ) = 1 := by
      rw [Matrix.spectralNorm_eq_l2OpNorm]
      exact Matrix.l2_opNorm_one
    rwa [hnorm1] at hle
  · have : IsEmpty m := not_nonempty_iff.mp hne
    have h0 : Z.rangeProjector = 0 := Subsingleton.elim _ _
    rw [h0, Matrix.spectralNorm_zero]
    exact zero_le_one

/-- `‖(I - π(Z)) * M‖_F ≤ ‖M‖_F` for every matrix `Z` and `M`. -/
theorem frobNorm_complRangeProjector_mul_le [DecidableEq m] (Z : Matrix m n ℝ)
    (M : Matrix m p ℝ) : frobNorm (Z.complRangeProjector * M) ≤ frobNorm M :=
  (frobNorm_mul_le_spectralNorm_mul _ _).trans
    (mul_le_of_le_one_left (frobNorm_nonneg _) (spectralNorm_complRangeProjector_le_one Z))

/-- `‖(I - π(Z)) * M‖_2 ≤ ‖M‖_2` for every matrix `Z` and `M`. -/
theorem spectralNorm_complRangeProjector_mul_le [DecidableEq m] [DecidableEq p]
    (Z : Matrix m n ℝ) (M : Matrix m p ℝ) :
    Matrix.spectralNorm (Z.complRangeProjector * M) ≤ Matrix.spectralNorm M :=
  (Matrix.spectralNorm_mul_le _ _).trans
    (mul_le_of_le_one_left (Matrix.spectralNorm_nonneg _)
      (spectralNorm_complRangeProjector_le_one Z))

/-- Continuity of `frobNorm`. -/
@[scoped fun_prop]
theorem continuous_frobNorm : Continuous (frobNorm : Matrix m n ℝ → ℝ) := by
  open scoped Matrix.Norms.Frobenius in
  exact continuous_norm

/-- Measurability of `frobNorm`. -/
@[scoped fun_prop]
theorem measurable_frobNorm : Measurable (frobNorm : Matrix m n ℝ → ℝ) :=
  continuous_frobNorm.measurable

/-- Continuity of `Matrix.spectralNorm`. -/
@[scoped fun_prop]
theorem continuous_spectralNorm [DecidableEq n] :
    Continuous (Matrix.spectralNorm : Matrix m n ℝ → ℝ) := by
  let φ : Matrix m n ℝ →ₗ[ℝ]
      (EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m) :=
    (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap).toLinearMap
  exact continuous_norm.comp (LinearMap.continuous_of_finiteDimensional φ)

/-- Measurability of `Matrix.spectralNorm`. -/
@[scoped fun_prop]
theorem measurable_spectralNorm [DecidableEq n] :
    Measurable (Matrix.spectralNorm : Matrix m n ℝ → ℝ) :=
  continuous_spectralNorm.measurable

end Norms

/-! ### 2. Scalar Map `φ(x) = x / √(1 + x²)` and Concavity Bounds -/

section Phi

/-- The bounded increasing concave map `φ(x) = x / √(1 + x²)` for `x ≥ 0`. -/
def phi (x : ℝ) : ℝ := x / Real.sqrt (1 + x ^ 2)

/-- Definitional expansion of `phi`. -/
theorem phi_def (x : ℝ) : phi x = x / Real.sqrt (1 + x ^ 2) := rfl

@[simp, grind =]
theorem phi_zero : phi 0 = 0 := by
  simp [phi_def]

/-- `phi x` is nonnegative whenever `0 ≤ x`. -/
theorem phi_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ phi x :=
  div_nonneg hx (Real.sqrt_nonneg _)

/-- `phi x < 1` for all `x : ℝ`. -/
theorem phi_lt_one (x : ℝ) : phi x < 1 := by
  rw [phi_def]
  have hden : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [div_lt_one hden]
  exact Real.lt_sqrt_of_sq_lt (by linarith)

/-- `phi x ≤ 1` for all `x : ℝ`. -/
theorem phi_le_one (x : ℝ) : phi x ≤ 1 := (phi_lt_one x).le

/-- Monotonicity of `phi`: `0 ≤ x ≤ y → phi x ≤ phi y`. -/
theorem phi_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : phi x ≤ phi y := by
  have hy : 0 ≤ y := hx.trans hxy
  rw [phi_def, phi_def]
  have hxden : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hyden : 0 < Real.sqrt (1 + y ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [div_le_div_iff₀ hxden hyden]
  refine (sq_le_sq₀ (mul_nonneg hx hyden.le) (mul_nonneg hy hxden.le)).mp ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  have hsq : x ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hx hxy 2
  nlinarith [sq_nonneg x, sq_nonneg y]

/-- Squared value `(phi (√t)) ^ 2 = t / (1 + t)` for `0 ≤ t`. -/
theorem phi_sqrt_sq {t : ℝ} (ht : 0 ≤ t) : phi (Real.sqrt t) ^ 2 = t / (1 + t) := by
  rw [phi_def, div_pow, Real.sq_sqrt ht, Real.sq_sqrt (by linarith)]

/-- Squared identity `phi x ^ 2 = x ^ 2 / (1 + x ^ 2)`. -/
theorem phi_sq (x : ℝ) : phi x ^ 2 = x ^ 2 / (1 + x ^ 2) := by
  rw [phi_def, div_pow, Real.sq_sqrt (by positivity)]

/-- Tangent-line concavity inequality for `phi` on `[0, ∞)`:
`phi x ≤ phi μ + (x - μ) / ((1 + μ ^ 2) * √(1 + μ ^ 2))`. -/
theorem phi_le_tangent {x μ : ℝ} (hx : 0 ≤ x) (hμ : 0 ≤ μ) :
    phi x ≤ phi μ + (x - μ) / ((1 + μ ^ 2) * Real.sqrt (1 + μ ^ 2)) := by
  rw [phi_def, phi_def]
  have h1μ : 0 < 1 + μ ^ 2 := by positivity
  have hsμ : 0 < Real.sqrt (1 + μ ^ 2) := Real.sqrt_pos.mpr h1μ
  have hsx : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hpoly : x ^ 2 * (1 + μ ^ 2) ^ 3 ≤ (μ ^ 3 + x) ^ 2 * (1 + x ^ 2) := by
    have hdiff : (μ ^ 3 + x) ^ 2 * (1 + x ^ 2) - x ^ 2 * (1 + μ ^ 2) ^ 3 =
        (x - μ) ^ 2 * (x ^ 2 + 2 * (μ + μ ^ 3) * x + μ ^ 4) := by ring
    have hnn : 0 ≤ (x - μ) ^ 2 * (x ^ 2 + 2 * (μ + μ ^ 3) * x + μ ^ 4) := by positivity
    linarith
  have hsq : (x * ((1 + μ ^ 2) * Real.sqrt (1 + μ ^ 2))) ^ 2 ≤
      ((μ ^ 3 + x) * Real.sqrt (1 + x ^ 2)) ^ 2 := by
    calc (x * ((1 + μ ^ 2) * Real.sqrt (1 + μ ^ 2))) ^ 2
        = x ^ 2 * (1 + μ ^ 2) ^ 2 * Real.sqrt (1 + μ ^ 2) ^ 2 := by ring
      _ = x ^ 2 * (1 + μ ^ 2) ^ 3 := by rw [Real.sq_sqrt h1μ.le]; ring
      _ ≤ (μ ^ 3 + x) ^ 2 * (1 + x ^ 2) := hpoly
      _ = (μ ^ 3 + x) ^ 2 * Real.sqrt (1 + x ^ 2) ^ 2 := by rw [Real.sq_sqrt (by positivity)]
      _ = ((μ ^ 3 + x) * Real.sqrt (1 + x ^ 2)) ^ 2 := by ring
  have hle : x * ((1 + μ ^ 2) * Real.sqrt (1 + μ ^ 2)) ≤ (μ ^ 3 + x) * Real.sqrt (1 + x ^ 2) :=
    (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
  have hsum : μ / Real.sqrt (1 + μ ^ 2) + (x - μ) / ((1 + μ ^ 2) * Real.sqrt (1 + μ ^ 2)) =
      (μ ^ 3 + x) / ((1 + μ ^ 2) * Real.sqrt (1 + μ ^ 2)) := by
    field_simp [hsμ.ne', h1μ.ne']; ring
  rw [hsum, div_le_div_iff₀ hsx (mul_pos h1μ hsμ)]
  exact hle

/-- Tangent-line concavity inequality for `t ↦ t / (1 + t)` on `[0, ∞)`. -/
theorem div_one_add_le_tangent {t μ : ℝ} (ht : 0 ≤ t) (hμ : 0 ≤ μ) :
    t / (1 + t) ≤ μ / (1 + μ) + (t - μ) / (1 + μ) ^ 2 := by
  have h1t : 0 < 1 + t := by linarith
  have h1μ : 0 < 1 + μ := by linarith
  have hsum : μ / (1 + μ) + (t - μ) / (1 + μ) ^ 2 = (μ ^ 2 + t) / (1 + μ) ^ 2 := by
    field_simp [h1μ.ne']; ring
  rw [hsum, div_le_div_iff₀ h1t (sq_pos_of_pos h1μ)]
  have hdiff : (μ ^ 2 + t) * (1 + t) - t * (1 + μ) ^ 2 = (t - μ) ^ 2 := by ring
  nlinarith [sq_nonneg (t - μ)]

end Phi

/-! ### 3. Partitioned SVD Blocks (`U_k`, `U_⊥`, `V_k`, `V_⊥`, `Σ_k`, `Σ_⊥`, `Σ̂_k`) -/

section PartitionedSVD

variable {n m k : ℕ}

/-- Leading `k` left singular vectors `U_k : Matrix (Fin n) (Fin k) ℝ` from a full SVD `D`. -/
def svdLeftTop (D : FullSVD n m) (k : ℕ) (hkn : k ≤ n) : Matrix (Fin n) (Fin k) ℝ :=
  D.U.submatrix id (Fin.castLE hkn)

theorem svdLeftTop_def (D : FullSVD n m) (k : ℕ) (hkn : k ≤ n) :
    svdLeftTop D k hkn = D.U.submatrix id (Fin.castLE hkn) := rfl

@[simp, grind =]
theorem svdLeftTop_apply (D : FullSVD n m) (k : ℕ) (hkn : k ≤ n) (i : Fin n) (j : Fin k) :
    svdLeftTop D k hkn i j = D.U i (Fin.castLE hkn j) := rfl

/-- Complementary `n - k` left singular vectors `U_⊥ : Matrix (Fin n) (Fin (n - k)) ℝ`. -/
def svdLeftBot (D : FullSVD n m) (k : ℕ) (hkn : k ≤ n) : Matrix (Fin n) (Fin (n - k)) ℝ :=
  D.U.submatrix id (fun j : Fin (n - k) ↦ ⟨k + j.1, by omega⟩)

theorem svdLeftBot_def (D : FullSVD n m) (k : ℕ) (hkn : k ≤ n) :
    svdLeftBot D k hkn = D.U.submatrix id (fun j : Fin (n - k) ↦ ⟨k + j.1, by omega⟩) := rfl

@[simp, grind =]
theorem svdLeftBot_apply (D : FullSVD n m) (k : ℕ) (hkn : k ≤ n) (i : Fin n)
    (j : Fin (n - k)) : svdLeftBot D k hkn i j = D.U i ⟨k + j.1, by omega⟩ := rfl

/-- Leading `k` right singular vectors `V_k : Matrix (Fin m) (Fin k) ℝ` from a full SVD `D`. -/
def svdRightTop (D : FullSVD n m) (k : ℕ) (hkm : k ≤ m) : Matrix (Fin m) (Fin k) ℝ :=
  D.V.submatrix id (Fin.castLE hkm)

theorem svdRightTop_def (D : FullSVD n m) (k : ℕ) (hkm : k ≤ m) :
    svdRightTop D k hkm = D.V.submatrix id (Fin.castLE hkm) := rfl

@[simp, grind =]
theorem svdRightTop_apply (D : FullSVD n m) (k : ℕ) (hkm : k ≤ m) (i : Fin m) (j : Fin k) :
    svdRightTop D k hkm i j = D.V i (Fin.castLE hkm j) := rfl

/-- Complementary `m - k` right singular vectors `V_⊥ : Matrix (Fin m) (Fin (m - k)) ℝ`. -/
def svdRightBot (D : FullSVD n m) (k : ℕ) (hkm : k ≤ m) : Matrix (Fin m) (Fin (m - k)) ℝ :=
  D.V.submatrix id (fun j : Fin (m - k) ↦ ⟨k + j.1, by omega⟩)

theorem svdRightBot_def (D : FullSVD n m) (k : ℕ) (hkm : k ≤ m) :
    svdRightBot D k hkm = D.V.submatrix id (fun j : Fin (m - k) ↦ ⟨k + j.1, by omega⟩) := rfl

@[simp, grind =]
theorem svdRightBot_apply (D : FullSVD n m) (k : ℕ) (hkm : k ≤ m) (i : Fin m)
    (j : Fin (m - k)) : svdRightBot D k hkm i j = D.V i ⟨k + j.1, by omega⟩ := rfl

/-- Top `k × k` singular value diagonal matrix `Σ_k`. -/
def svdSigmaTop (D : FullSVD n m) (k : ℕ) (hk : k ≤ min n m) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.diagonal fun i : Fin k ↦ D.s (Fin.castLE hk i)

theorem svdSigmaTop_def (D : FullSVD n m) (k : ℕ) (hk : k ≤ min n m) :
    svdSigmaTop D k hk = Matrix.diagonal fun i : Fin k ↦ D.s (Fin.castLE hk i) := rfl

@[simp, grind =]
theorem svdSigmaTop_apply (D : FullSVD n m) (k : ℕ) (hk : k ≤ min n m) (i j : Fin k) :
    svdSigmaTop D k hk i j = if i = j then D.s (Fin.castLE hk i) else 0 := by
  simp [svdSigmaTop_def, Matrix.diagonal_apply]

/-- Bottom `(n - k) × (m - k)` singular value submatrix `Σ_⊥`. -/
def svdSigmaBot (D : FullSVD n m) (k : ℕ) (hkn : k ≤ n) (hkm : k ≤ m) :
    Matrix (Fin (n - k)) (Fin (m - k)) ℝ :=
  D.sigmaMatrix.submatrix (fun i : Fin (n - k) ↦ ⟨k + i.1, by omega⟩)
    (fun j : Fin (m - k) ↦ ⟨k + j.1, by omega⟩)

theorem svdSigmaBot_def (D : FullSVD n m) (k : ℕ) (hkn : k ≤ n) (hkm : k ≤ m) :
    svdSigmaBot D k hkn hkm =
      D.sigmaMatrix.submatrix (fun i : Fin (n - k) ↦ ⟨k + i.1, by omega⟩)
        (fun j : Fin (m - k) ↦ ⟨k + j.1, by omega⟩) := rfl

@[simp, grind =]
theorem svdSigmaBot_apply (D : FullSVD n m) (k : ℕ) (hkn : k ≤ n) (hkm : k ≤ m)
    (i : Fin (n - k)) (j : Fin (m - k)) :
    svdSigmaBot D k hkn hkm i j =
      if h : i.1 = j.1 then D.s ⟨k + i.1, Nat.lt_min.2 ⟨by omega, by omega⟩⟩ else 0 := by
  simp only [svdSigmaBot_def, Matrix.submatrix_apply, FullSVD.sigmaMatrix_apply]
  split_ifs with h1 h2 h2
  · congr 1
  · omega
  · omega
  · rfl

/-- Shifted singular value diagonal matrix `Σ̂_k = (Σ_k² - σ_{k+1}² I_k)^{1/2}`. -/
def svdSigmaHat (D : FullSVD n m) (k : ℕ) (hk : k ≤ min n m) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.diagonal fun i : Fin k ↦
    Real.sqrt (D.s (Fin.castLE hk i) ^ 2 - (if hlt : k < min n m then D.s ⟨k, hlt⟩ else 0) ^ 2)

theorem svdSigmaHat_def (D : FullSVD n m) (k : ℕ) (hk : k ≤ min n m) :
    svdSigmaHat D k hk =
      Matrix.diagonal fun i : Fin k ↦
        Real.sqrt (D.s (Fin.castLE hk i) ^ 2 -
          (if hlt : k < min n m then D.s ⟨k, hlt⟩ else 0) ^ 2) := rfl

@[simp, grind =]
theorem svdSigmaHat_apply (D : FullSVD n m) (k : ℕ) (hk : k ≤ min n m) (i j : Fin k) :
    svdSigmaHat D k hk i j =
      if i = j then
        Real.sqrt (D.s (Fin.castLE hk i) ^ 2 -
          (if hlt : k < min n m then D.s ⟨k, hlt⟩ else 0) ^ 2)
      else 0 := by
  simp [svdSigmaHat_def, Matrix.diagonal_apply]

/-- Rank-`k` truncated SVD matrix `A_k = U_k * Σ_k * V_kᵀ`. -/
def svdTrunc (D : FullSVD n m) (k : ℕ) (hkm : k ≤ m) (hnm : m ≤ n) : Matrix (Fin n) (Fin m) ℝ :=
  svdLeftTop D k (hkm.trans hnm) * svdSigmaTop D k (le_min (hkm.trans hnm) hkm) *
    (svdRightTop D k hkm)ᵀ

theorem svdTrunc_def (D : FullSVD n m) (k : ℕ) (hkm : k ≤ m) (hnm : m ≤ n) :
    svdTrunc D k hkm hnm =
      svdLeftTop D k (hkm.trans hnm) * svdSigmaTop D k (le_min (hkm.trans hnm) hkm) *
        (svdRightTop D k hkm)ᵀ := rfl

/-- Tail SVD matrix `A_⊥ = U_⊥ * Σ_⊥ * V_⊥ᵀ`. -/
def svdResidual (D : FullSVD n m) (k : ℕ) (hkm : k ≤ m) (hnm : m ≤ n) :
    Matrix (Fin n) (Fin m) ℝ :=
  svdLeftBot D k (hkm.trans hnm) * svdSigmaBot D k (hkm.trans hnm) hkm *
    (svdRightBot D k hkm)ᵀ

theorem svdResidual_def (D : FullSVD n m) (k : ℕ) (hkm : k ≤ m) (hnm : m ≤ n) :
    svdResidual D k hkm hnm =
      svdLeftBot D k (hkm.trans hnm) * svdSigmaBot D k (hkm.trans hnm) hkm *
        (svdRightBot D k hkm)ᵀ := rfl

private lemma orthogonalGroup_gram {p : ℕ} {Q : Matrix (Fin p) (Fin p) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin p) ℝ) : Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 :=
  ⟨(Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mp hQ,
    (Matrix.mem_orthogonalGroup_iff (Fin p) ℝ).mp hQ⟩

private lemma isOrthonormalCols_submatrix_of_inj {p q : ℕ} {Q : Matrix (Fin p) (Fin p) ℝ}
    (hQ : Qᵀ * Q = 1) (f : Fin q → Fin p) (hf : Function.Injective f) :
    (Q.submatrix id f).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]
  ext i j
  have hij := congrFun (congrFun hQ (f i)) (f j)
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
    Matrix.one_apply, hf.eq_iff] using hij

section SVDProperties

variable {A : Matrix (Fin n) (Fin m) ℝ} {D : FullSVD n m}

theorem isOrthonormalCols_svdLeftTop (hD : D.IsFullSVD A) (hkn : k ≤ n) :
    (svdLeftTop D k hkn).IsOrthonormalCols :=
  isOrthonormalCols_submatrix_of_inj (orthogonalGroup_gram hD.1).1 _ (Fin.castLE_injective hkn)

theorem isOrthonormalCols_svdLeftBot (hD : D.IsFullSVD A) (hkn : k ≤ n) :
    (svdLeftBot D k hkn).IsOrthonormalCols :=
  isOrthonormalCols_submatrix_of_inj (orthogonalGroup_gram hD.1).1 _
    fun a b hab ↦ Fin.ext (by have := congrArg Fin.val hab; dsimp at this; omega)

theorem isOrthonormalCols_svdRightTop (hD : D.IsFullSVD A) (hkm : k ≤ m) :
    (svdRightTop D k hkm).IsOrthonormalCols :=
  isOrthonormalCols_submatrix_of_inj (orthogonalGroup_gram hD.2.1).1 _ (Fin.castLE_injective hkm)

theorem isOrthonormalCols_svdRightBot (hD : D.IsFullSVD A) (hkm : k ≤ m) :
    (svdRightBot D k hkm).IsOrthonormalCols :=
  isOrthonormalCols_submatrix_of_inj (orthogonalGroup_gram hD.2.1).1 _
    fun a b hab ↦ Fin.ext (by have := congrArg Fin.val hab; dsimp at this; omega)

/-- Left top and bottom SVD blocks are mutually orthogonal: `U_kᵀ * U_⊥ = 0`. -/
theorem svdLeftTop_transpose_mul_svdLeftBot (hD : D.IsFullSVD A) (hkn : k ≤ n) :
    (svdLeftTop D k hkn)ᵀ * svdLeftBot D k hkn = 0 := by
  ext i j
  have hQ := (orthogonalGroup_gram hD.1).1
  have hij := congrFun (congrFun hQ (Fin.castLE hkn i)) ⟨k + j.1, by omega⟩
  have hne : (Fin.castLE hkn i : Fin n) ≠ ⟨k + j.1, by omega⟩ := by
    intro h
    have := congrArg Fin.val h
    dsimp at this
    omega
  simpa [svdLeftTop_def, svdLeftBot_def, Matrix.mul_apply, Matrix.one_apply, hne] using hij

/-- `U_⊥ᵀ * U_k = 0`. -/
theorem svdLeftBot_transpose_mul_svdLeftTop (hD : D.IsFullSVD A) (hkn : k ≤ n) :
    (svdLeftBot D k hkn)ᵀ * svdLeftTop D k hkn = 0 := by
  have h := congrArg Matrix.transpose (svdLeftTop_transpose_mul_svdLeftBot hD hkn)
  simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using h

/-- Right top and bottom SVD blocks are mutually orthogonal: `V_kᵀ * V_⊥ = 0`. -/
theorem svdRightTop_transpose_mul_svdRightBot (hD : D.IsFullSVD A) (hkm : k ≤ m) :
    (svdRightTop D k hkm)ᵀ * svdRightBot D k hkm = 0 := by
  ext i j
  have hQ := (orthogonalGroup_gram hD.2.1).1
  have hij := congrFun (congrFun hQ (Fin.castLE hkm i)) ⟨k + j.1, by omega⟩
  have hne : (Fin.castLE hkm i : Fin m) ≠ ⟨k + j.1, by omega⟩ := by
    intro h
    have := congrArg Fin.val h
    dsimp at this
    omega
  simpa [svdRightTop_def, svdRightBot_def, Matrix.mul_apply, Matrix.one_apply, hne] using hij

/-- Resolution of the identity for left singular vectors: `U_k * U_kᵀ + U_⊥ * U_⊥ᵀ = 1`. -/
theorem svdLeftTop_mul_transpose_add_svdLeftBot_mul_transpose (hD : D.IsFullSVD A) (hkn : k ≤ n) :
    svdLeftTop D k hkn * (svdLeftTop D k hkn)ᵀ + svdLeftBot D k hkn * (svdLeftBot D k hkn)ᵀ =
      1 := by
  ext i j
  have hQ := (orthogonalGroup_gram hD.1).2
  have hij := congrFun (congrFun hQ i) j
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, svdLeftTop_apply,
    svdLeftBot_apply]
  have hsplit : (∑ r : Fin n, D.U i r * D.U j r) =
      (∑ r : Fin k, D.U i (Fin.castLE hkn r) * D.U j (Fin.castLE hkn r)) +
        (∑ r : Fin (n - k), D.U i ⟨k + r.1, by omega⟩ * D.U j ⟨k + r.1, by omega⟩) := by
    have hsplit0 := Fin.sum_univ_add (fun r : Fin (k + (n - k)) ↦
      D.U i ⟨r.1, by omega⟩ * D.U j ⟨r.1, by omega⟩)
    have heq : (∑ r : Fin n, D.U i r * D.U j r) =
        ∑ r : Fin (k + (n - k)), D.U i ⟨r.1, by omega⟩ * D.U j ⟨r.1, by omega⟩ :=
      Fintype.sum_equiv (finCongr (Nat.add_sub_of_le hkn).symm) _ _ fun r ↦ by
        simp [finCongr]
    rw [heq, hsplit0]
    congr 1
  rw [← hsplit]
  simpa only [Matrix.mul_apply, Matrix.transpose_apply] using hij

/-- Spectral norm of `U_k` equals `1` when `1 ≤ k`. -/
theorem spectralNorm_svdLeftTop_eq_one (hD : D.IsFullSVD A) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    Matrix.spectralNorm (svdLeftTop D k hkn) = 1 := by
  have hk_ne : Nonempty (Fin k) := ⟨⟨0, hk1⟩⟩
  have hU := isOrthonormalCols_svdLeftTop hD hkn
  have hsq : Matrix.spectralNorm (svdLeftTop D k hkn) ^ 2 = 1 := by
    rw [← Matrix.spectralNorm_transpose_mul_self, Matrix.isOrthonormalCols_iff.mp hU]
    open scoped Matrix.Norms.L2Operator in
    rw [Matrix.spectralNorm_eq_l2OpNorm, Matrix.l2_opNorm_one]
  nlinarith [Matrix.spectralNorm_nonneg (svdLeftTop D k hkn)]

/-- Exact decomposition `A_k + A_⊥ = A`. -/
theorem svdTrunc_add_svdResidual_eq (hD : D.IsFullSVD A) (hkm : k ≤ m) (hnm : m ≤ n) :
    svdTrunc D k hkm hnm + svdResidual D k hkm hnm = A := by
  have hAe := hD.2.2.2.2
  rw [hAe, FullSVD.eval_def]
  ext i j
  simp only [Matrix.add_apply, svdTrunc_def, svdResidual_def]
  have hmul : ∀ {p q : ℕ} (L : Matrix (Fin n) (Fin p) ℝ) (S : Matrix (Fin p) (Fin q) ℝ)
      (R : Matrix (Fin m) (Fin q) ℝ),
      (L * S * Rᵀ) i j = ∑ a : Fin p, ∑ b : Fin q, L i a * S a b * R j b := by
    intro p q L S R
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun a _ ↦
      Finset.sum_congr rfl fun b _ ↦ by ring)
  rw [hmul, hmul, hmul]
  have hsum_full : (∑ a : Fin n, ∑ b : Fin m, D.U i a * D.sigmaMatrix a b * D.V j b) =
      ∑ r : Fin m, D.U i (Fin.castLE hnm r) * D.s ⟨r.1, Nat.lt_min.2 ⟨r.2.trans_le hnm, r.2⟩⟩ *
        D.V j r := by
    have hinner : ∀ a : Fin n,
        (∑ b : Fin m, D.U i a * D.sigmaMatrix a b * D.V j b) =
          if ha : a.1 < m then
            D.U i a * D.s ⟨a.1, Nat.lt_min.2 ⟨a.2, ha⟩⟩ * D.V j ⟨a.1, ha⟩
          else 0 := fun a ↦ by
      split_ifs with ha
      · rw [Finset.sum_eq_single ⟨a.1, ha⟩]
        · simp [FullSVD.sigmaMatrix_apply]
        · intro b _ hb
          have hne : a.1 ≠ b.1 := fun h ↦ hb (Fin.ext h.symm)
          simp [FullSVD.sigmaMatrix_apply, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · refine Finset.sum_eq_zero fun b _ ↦ ?_
        have hne : a.1 ≠ b.1 := fun h ↦ ha (h ▸ b.2)
        simp [FullSVD.sigmaMatrix_apply, hne]
    simp_rw [hinner]
    rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun a : Fin n ↦ a.1 < m)
      (Finset.subset_univ _)]
    · refine Finset.sum_bij (fun a ha ↦ ⟨a.1, (Finset.mem_filter.mp ha).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun a₁ _ a₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        (fun r _ ↦ ⟨Fin.castLE hnm r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩,
          Fin.ext rfl⟩)
        (fun a ha ↦ ?_)
      have ham : a.1 < m := (Finset.mem_filter.mp ha).2
      simp [ham]
    · intro a _ ha
      have : ¬ a.1 < m := by simpa using ha
      simp [this]
  have h1 : (∑ a : Fin k, ∑ b : Fin k,
      svdLeftTop D k (hkm.trans hnm) i a *
        svdSigmaTop D k (le_min (hkm.trans hnm) hkm) a b *
        svdRightTop D k hkm j b) =
      ∑ r : Fin k, D.U i (Fin.castLE (hkm.trans hnm) r) *
        D.s ⟨r.1, Nat.lt_min.2 ⟨r.2.trans_le (hkm.trans hnm), r.2.trans_le hkm⟩⟩ *
        D.V j (Fin.castLE hkm r) := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single a]
    · simp only [svdLeftTop_apply, svdSigmaTop_apply, ↓reduceIte, svdRightTop_apply]
      congr 2
    · intro b _ hb; simp [hb.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h2 : (∑ a : Fin (n - k), ∑ b : Fin (m - k),
      svdLeftBot D k (hkm.trans hnm) i a *
        svdSigmaBot D k (hkm.trans hnm) hkm a b *
        svdRightBot D k hkm j b) =
      ∑ r : Fin (m - k), D.U i ⟨k + r.1, by omega⟩ *
        D.s ⟨k + r.1, Nat.lt_min.2 ⟨by omega, by omega⟩⟩ * D.V j ⟨k + r.1, by omega⟩ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_eq_single ⟨b.1, by omega⟩]
    · simp
    · intro a _ ha
      have hne : a.1 ≠ b.1 := fun h ↦ ha (Fin.ext h)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1, h2, hsum_full]
  have hpart : (∑ r : Fin m, D.U i (Fin.castLE hnm r) *
        D.s ⟨r.1, Nat.lt_min.2 ⟨r.2.trans_le hnm, r.2⟩⟩ * D.V j r) =
      (∑ r : Fin k, D.U i (Fin.castLE (hkm.trans hnm) r) *
        D.s ⟨r.1, Nat.lt_min.2 ⟨r.2.trans_le (hkm.trans hnm), r.2.trans_le hkm⟩⟩ *
        D.V j (Fin.castLE hkm r)) +
      (∑ r : Fin (m - k), D.U i ⟨k + r.1, by omega⟩ *
        D.s ⟨k + r.1, Nat.lt_min.2 ⟨by omega, by omega⟩⟩ * D.V j ⟨k + r.1, by omega⟩) := by
    have hsplit := Fin.sum_univ_add (fun r : Fin (k + (m - k)) ↦
      D.U i ⟨r.1, by omega⟩ * D.s ⟨r.1, Nat.lt_min.2 ⟨by omega, by omega⟩⟩ *
        D.V j ⟨r.1, by omega⟩)
    have heq : (∑ r : Fin m, D.U i (Fin.castLE hnm r) *
          D.s ⟨r.1, Nat.lt_min.2 ⟨r.2.trans_le hnm, r.2⟩⟩ * D.V j r) =
        ∑ r : Fin (k + (m - k)), D.U i ⟨r.1, by omega⟩ *
          D.s ⟨r.1, Nat.lt_min.2 ⟨by omega, by omega⟩⟩ * D.V j ⟨r.1, by omega⟩ :=
      Fintype.sum_equiv (finCongr (Nat.add_sub_of_le hkm).symm) _ _ fun r ↦ by
        exact rfl
    rw [heq, hsplit]
    congr 1
  exact hpart.symm

/-- `A_k * A_⊥ᵀ = 0`. -/
theorem svdTrunc_mul_svdResidual_transpose (hD : D.IsFullSVD A) (hkm : k ≤ m) (hnm : m ≤ n) :
    svdTrunc D k hkm hnm * (svdResidual D k hkm hnm)ᵀ = 0 := by
  have horth : (svdRightTop D k hkm)ᵀ * svdRightBot D k hkm = 0 :=
    svdRightTop_transpose_mul_svdRightBot hD hkm
  rw [svdTrunc_def, svdResidual_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose]
  calc (svdLeftTop D k (hkm.trans hnm) * svdSigmaTop D k (le_min (hkm.trans hnm) hkm) *
          (svdRightTop D k hkm)ᵀ) *
        (svdRightBot D k hkm * ((svdSigmaBot D k (hkm.trans hnm) hkm)ᵀ *
          (svdLeftBot D k (hkm.trans hnm))ᵀ))
      = svdLeftTop D k (hkm.trans hnm) * svdSigmaTop D k (le_min (hkm.trans hnm) hkm) *
          ((svdRightTop D k hkm)ᵀ * svdRightBot D k hkm) *
          (svdSigmaBot D k (hkm.trans hnm) hkm)ᵀ * (svdLeftBot D k (hkm.trans hnm))ᵀ := by
          simp only [Matrix.mul_assoc]
    _ = 0 := by rw [horth]; simp

/-- `A_⊥ * A_kᵀ = 0`. -/
theorem svdResidual_mul_svdTrunc_transpose (hD : D.IsFullSVD A) (hkm : k ≤ m) (hnm : m ≤ n) :
    svdResidual D k hkm hnm * (svdTrunc D k hkm hnm)ᵀ = 0 := by
  have h := congrArg Matrix.transpose (svdTrunc_mul_svdResidual_transpose hD hkm hnm)
  simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using h

/-- `A * Aᵀ = A_k * A_kᵀ + A_⊥ * A_⊥ᵀ`. -/
theorem mul_transpose_eq_svdTrunc_add_svdResidual (hD : D.IsFullSVD A)
    (hkm : k ≤ m) (hnm : m ≤ n) :
    A * Aᵀ = svdTrunc D k hkm hnm * (svdTrunc D k hkm hnm)ᵀ +
      svdResidual D k hkm hnm * (svdResidual D k hkm hnm)ᵀ := by
  have hsum := svdTrunc_add_svdResidual_eq hD hkm hnm
  calc A * Aᵀ
      = (svdTrunc D k hkm hnm + svdResidual D k hkm hnm) *
          (svdTrunc D k hkm hnm + svdResidual D k hkm hnm)ᵀ := by rw [hsum]
    _ = svdTrunc D k hkm hnm * (svdTrunc D k hkm hnm)ᵀ +
          svdTrunc D k hkm hnm * (svdResidual D k hkm hnm)ᵀ +
          (svdResidual D k hkm hnm * (svdTrunc D k hkm hnm)ᵀ +
            svdResidual D k hkm hnm * (svdResidual D k hkm hnm)ᵀ) := by
          rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    _ = _ := by
          rw [svdTrunc_mul_svdResidual_transpose hD hkm hnm,
            svdResidual_mul_svdTrunc_transpose hD hkm hnm]
          simp

/-- `A_k = U_k * U_kᵀ * A`. -/
theorem svdTrunc_eq_proj_mul (hD : D.IsFullSVD A) (hkm : k ≤ m) (hnm : m ≤ n) :
    svdTrunc D k hkm hnm =
      svdLeftTop D k (hkm.trans hnm) * (svdLeftTop D k (hkm.trans hnm))ᵀ * A := by
  rw [← svdTrunc_add_svdResidual_eq hD hkm hnm, Matrix.mul_add]
  have hU1 : (svdLeftTop D k (hkm.trans hnm))ᵀ * svdLeftTop D k (hkm.trans hnm) = 1 :=
    Matrix.isOrthonormalCols_iff.mp (isOrthonormalCols_svdLeftTop hD (hkm.trans hnm))
  have hU2 : (svdLeftTop D k (hkm.trans hnm))ᵀ * svdLeftBot D k (hkm.trans hnm) = 0 :=
    svdLeftTop_transpose_mul_svdLeftBot hD (hkm.trans hnm)
  have h1 : svdLeftTop D k (hkm.trans hnm) * (svdLeftTop D k (hkm.trans hnm))ᵀ *
      svdTrunc D k hkm hnm = svdTrunc D k hkm hnm := by
    rw [svdTrunc_def]
    calc svdLeftTop D k (hkm.trans hnm) * (svdLeftTop D k (hkm.trans hnm))ᵀ *
          (svdLeftTop D k (hkm.trans hnm) * svdSigmaTop D k _ * (svdRightTop D k hkm)ᵀ)
        = svdLeftTop D k (hkm.trans hnm) *
            ((svdLeftTop D k (hkm.trans hnm))ᵀ * svdLeftTop D k (hkm.trans hnm)) *
            svdSigmaTop D k _ * (svdRightTop D k hkm)ᵀ := by simp only [Matrix.mul_assoc]
      _ = svdLeftTop D k (hkm.trans hnm) * svdSigmaTop D k _ * (svdRightTop D k hkm)ᵀ := by
            rw [hU1, Matrix.mul_one]
  have h2 : svdLeftTop D k (hkm.trans hnm) * (svdLeftTop D k (hkm.trans hnm))ᵀ *
      svdResidual D k hkm hnm = 0 := by
    rw [svdResidual_def]
    calc svdLeftTop D k (hkm.trans hnm) * (svdLeftTop D k (hkm.trans hnm))ᵀ *
          (svdLeftBot D k (hkm.trans hnm) * svdSigmaBot D k (hkm.trans hnm) hkm *
            (svdRightBot D k hkm)ᵀ)
        = svdLeftTop D k (hkm.trans hnm) *
            ((svdLeftTop D k (hkm.trans hnm))ᵀ * svdLeftBot D k (hkm.trans hnm)) *
            svdSigmaBot D k (hkm.trans hnm) hkm * (svdRightBot D k hkm)ᵀ := by
            simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hU2]; simp
  rw [h1, h2, add_zero]

/-- `‖A_k‖_2 = ‖Σ_k‖_2`. -/
theorem spectralNorm_svdTrunc (hD : D.IsFullSVD A) (hkm : k ≤ m) (hnm : m ≤ n) :
    Matrix.spectralNorm (svdTrunc D k hkm hnm) =
      Matrix.spectralNorm (svdSigmaTop D k (le_min (hkm.trans hnm) hkm)) := by
  rw [svdTrunc_def, (isOrthonormalCols_svdRightTop hD hkm).spectralNorm_mul_transpose_right,
    (isOrthonormalCols_svdLeftTop hD (hkm.trans hnm)).spectralNorm_mul_left]

/-- `‖A_k‖_F = ‖Σ_k‖_F`. -/
theorem frobNorm_svdTrunc (hD : D.IsFullSVD A) (hkm : k ≤ m) (hnm : m ≤ n) :
    frobNorm (svdTrunc D k hkm hnm) =
      frobNorm (svdSigmaTop D k (le_min (hkm.trans hnm) hkm)) := by
  rw [svdTrunc_def,
    isOrthonormalCols_frobNorm_mul_transpose_right (isOrthonormalCols_svdRightTop hD hkm),
    isOrthonormalCols_frobNorm_mul_left (isOrthonormalCols_svdLeftTop hD (hkm.trans hnm))]

/-- For `m ≤ n`, if `k < min n m` then `D.s ⟨k, _⟩ = A.singularValue k`,
otherwise `A.singularValue k = 0`. -/
theorem singularValue_eq_svdNext (hD : D.IsFullSVD A) (hnm : m ≤ n) :
    (if hlt : k < min n m then D.s ⟨k, hlt⟩ else 0) = A.singularValue k := by
  by_cases hlt : k < min n m
  · rw [dite_eq_left hlt, hD.singularValues_eq ⟨k, hlt⟩, Matrix.singularValue_def]
  · rw [dite_eq_right hlt]
    have hm : A.rank ≤ m := by simpa using A.rank_le_card_width
    have hrk : A.rank ≤ k := hm.trans (by omega)
    exact (Matrix.singularValue_eq_zero_of_rank_le hrk).symm

/-- `‖A_⊥‖_2 = σ_{k+1}` (i.e. `A.singularValue k`), including when `k = m`. -/
theorem spectralNorm_svdResidual (hD : D.IsFullSVD A) (hkm : k ≤ m) (hnm : m ≤ n) :
    Matrix.spectralNorm (svdResidual D k hkm hnm) = A.singularValue k := by
  rw [svdResidual_def, (isOrthonormalCols_svdRightBot hD hkm).spectralNorm_mul_transpose_right,
    (isOrthonormalCols_svdLeftBot hD (hkm.trans hnm)).spectralNorm_mul_left]
  by_cases hlt : k < m
  · have hmin : k < min n m := by omega
    have hD_k : D.s ⟨k, hmin⟩ = A.singularValue k := by
      rw [hD.singularValues_eq ⟨k, hmin⟩, Matrix.singularValue_def]
    rw [← hD_k]
    refine le_antisymm ?_ ?_
    · refine (Matrix.spectralNorm_le_iff (hD.2.2.1 ⟨k, hmin⟩)).mpr fun x ↦ ?_
      refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (hD.2.2.1 _) (norm_nonneg _))).mp ?_
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      calc (∑ i : Fin (n - k), ‖((svdSigmaBot D k (hkm.trans hnm) hkm).toEuclideanLin x) i‖ ^ 2)
          = ∑ i : Fin (n - k),
              (if h : i.1 < m - k then
                (D.s ⟨k + i.1, by omega⟩ * x.ofLp ⟨i.1, h⟩) ^ 2
              else 0) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have happ : ((svdSigmaBot D k (hkm.trans hnm) hkm).toEuclideanLin x).ofLp i =
                if h : i.1 < m - k then D.s ⟨k + i.1, by omega⟩ * x.ofLp ⟨i.1, h⟩ else 0 := by
              change ((svdSigmaBot D k (hkm.trans hnm) hkm) *ᵥ x.ofLp) i = _
              rw [Matrix.mulVec]
              split_ifs with h
              · rw [dotProduct, Finset.sum_eq_single ⟨i.1, h⟩]
                · simp
                · intro j _ hj
                  have hne : i.1 ≠ j.1 := fun heq ↦ hj (Fin.ext heq.symm)
                  simp [hne]
                · intro hmem; exact absurd (Finset.mem_univ _) hmem
              · rw [dotProduct]
                refine Finset.sum_eq_zero fun j _ ↦ ?_
                have hne : i.1 ≠ j.1 := fun heq ↦ h (heq ▸ j.2)
                simp [hne]
            change ‖((svdSigmaBot D k (hkm.trans hnm) hkm).toEuclideanLin x).ofLp i‖ ^ 2 = _
            rw [happ]
            split_ifs with hi
            · rw [Real.norm_eq_abs, sq_abs]
            · simp
        _ ≤ ∑ i : Fin (m - k), (D.s ⟨k + i.1, by omega⟩ * x.ofLp i) ^ 2 := by
            let f : Fin (n - k) → ℝ := fun i ↦
              if h : i.1 < m - k then (D.s ⟨k + i.1, by omega⟩ * x.ofLp ⟨i.1, h⟩) ^ 2 else 0
            have hle_sum : (∑ i : Fin (n - k), f i) =
                ∑ i ∈ Finset.univ.filter (fun i : Fin (n - k) ↦ i.1 < m - k), f i := by
              rw [← Finset.sum_subset (Finset.subset_univ _)]
              intro i _ hi
              have hnot : ¬ i.1 < m - k := by simpa using hi
              simp [f, hnot]
            rw [show (∑ i : Fin (n - k), if h : i.1 < m - k then
                (D.s ⟨k + i.1, by omega⟩ * x.ofLp ⟨i.1, h⟩) ^ 2 else 0) =
                ∑ i : Fin (n - k), f i from rfl, hle_sum]
            refine le_of_eq (Finset.sum_bij (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
              (fun _ _ ↦ Finset.mem_univ _)
              (fun a _ b _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
              (fun j _ ↦ ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
              (fun i hi ↦ by simp [f, (Finset.mem_filter.mp hi).2]))
        _ ≤ ∑ i : Fin (m - k), D.s ⟨k, hmin⟩ ^ 2 * ‖x i‖ ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [mul_pow, Real.norm_eq_abs, sq_abs]
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            exact pow_le_pow_left₀ (hD.2.2.1 _) (hD.2.2.2.1 (by simp [Fin.le_def])) 2
        _ = D.s ⟨k, hmin⟩ ^ 2 * ∑ j : Fin (m - k), ‖x j‖ ^ 2 := by
            rw [← Finset.mul_sum]
    · let e0 : EuclideanSpace ℝ (Fin (m - k)) :=
        EuclideanSpace.single ⟨0, Nat.sub_pos_of_lt hlt⟩ 1
      have he0 : ‖e0‖ = 1 := by simp [e0]
      have hnorm := Matrix.norm_toEuclideanLin_le_spectralNorm
        (svdSigmaBot D k (hkm.trans hnm) hkm) e0
      rw [he0, mul_one] at hnorm
      have happ0 :
          ((svdSigmaBot D k (hkm.trans hnm) hkm).toEuclideanLin e0).ofLp ⟨0, by omega⟩ =
            D.s ⟨k, hmin⟩ := by
        change ((svdSigmaBot D k (hkm.trans hnm) hkm) *ᵥ e0.ofLp) ⟨0, by omega⟩ = _
        rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ⟨0, by omega⟩]
        · simp [e0]
        · intro j _ hj
          have hne : (0 : ℕ) ≠ j.1 := fun h ↦ hj (Fin.ext h.symm)
          simp [hne]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      have hge := PiLp.norm_apply_le ((svdSigmaBot D k (hkm.trans hnm) hkm).toEuclideanLin e0)
        ⟨0, by omega⟩
      change |((svdSigmaBot D k (hkm.trans hnm) hkm).toEuclideanLin e0).ofLp ⟨0, by omega⟩| ≤
        _ at hge
      rw [happ0, abs_of_nonneg (hD.2.2.1 ⟨k, hmin⟩)] at hge
      exact hge.trans hnorm
  · have hzero : svdSigmaBot D k (hkm.trans hnm) hkm = 0 := by
      ext i j; exact absurd (by omega : j.1 < m - k) (by omega)
    have hm : A.rank ≤ m := by simpa using A.rank_le_card_width
    have hrk : A.rank ≤ k := hm.trans (by omega)
    rw [hzero, Matrix.spectralNorm_zero, Matrix.singularValue_eq_zero_of_rank_le hrk]

/-- `A_⊥ * A_⊥ᵀ ≤ σ_{k+1}² • 1`. -/
theorem svdResidual_mul_transpose_le (hD : D.IsFullSVD A) (hkm : k ≤ m) (hnm : m ≤ n) :
    svdResidual D k hkm hnm * (svdResidual D k hkm hnm)ᵀ ≤
      A.singularValue k ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  have hnorm : Matrix.spectralNorm (svdResidual D k hkm hnm * (svdResidual D k hkm hnm)ᵀ) =
      A.singularValue k ^ 2 := by
    rw [Matrix.spectralNorm_mul_transpose_self, spectralNorm_svdResidual hD hkm hnm]
  have hsymm : (svdResidual D k hkm hnm * (svdResidual D k hkm hnm)ᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose (svdResidual D k hkm hnm)
  rw [Matrix.le_iff]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (((Matrix.PosSemidef.one.smul (sq_nonneg (A.singularValue k))).isHermitian).sub
      hsymm.isHermitian) fun x ↦ ?_
  have hle := hsymm.isHermitian.isSymm.dotProduct_mulVec_le_maxEigenvalue_mul x
  rw [hsymm.maxEigenvalue_eq_l2_opNorm, ← Matrix.spectralNorm_def, hnorm] at hle
  rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg]
  exact hle

/-- Exact squaring identity `Σ̂_k * Σ̂_k = Σ_k * Σ_k - σ_{k+1}² • 1`. -/
theorem svdSigmaHat_mul_self (hD : D.IsFullSVD A) (hkm : k ≤ m) (hnm : m ≤ n) :
    let hk := le_min (hkm.trans hnm) hkm
    svdSigmaHat D k hk * svdSigmaHat D k hk =
      svdSigmaTop D k hk * svdSigmaTop D k hk -
        A.singularValue k ^ 2 • (1 : Matrix (Fin k) (Fin k) ℝ) := by
  intro hk
  rw [svdSigmaHat_def, svdSigmaTop_def, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
    Matrix.smul_one_eq_diagonal, Matrix.diagonal_sub, singularValue_eq_svdNext hD hnm]
  have hsnext : ∀ i : Fin k, A.singularValue k ^ 2 ≤ D.s (Fin.castLE hk i) ^ 2 := by
    intro i
    rw [← singularValue_eq_svdNext hD hnm]
    by_cases hlt : k < min n m
    · rw [dite_eq_left hlt]
      exact pow_le_pow_left₀ (hD.2.2.1 _) (hD.2.2.2.1 (Fin.isLt i).le) 2
    · rw [dite_eq_right hlt, zero_pow two_ne_zero]
      exact sq_nonneg _
  congr 1
  funext i
  rw [Real.mul_self_sqrt (sub_nonneg.mpr (hsnext i))]
  simp [sq]

/-- `Σ̂_k` is symmetric (`(Σ̂_k)ᵀ = Σ̂_k`). -/
theorem svdSigmaHat_transpose (k : ℕ) (hk : k ≤ min n m) :
    (svdSigmaHat D k hk)ᵀ = svdSigmaHat D k hk := by
  rw [svdSigmaHat_def, Matrix.diagonal_transpose]

/-- `‖Σ̂_k‖_2 ≤ ‖Σ_k‖_2`. -/
theorem spectralNorm_svdSigmaHat_le (hD : D.IsFullSVD A) (hkm : k ≤ m) (hnm : m ≤ n) :
    let hk := le_min (hkm.trans hnm) hkm
    Matrix.spectralNorm (svdSigmaHat D k hk) ≤ Matrix.spectralNorm (svdSigmaTop D k hk) := by
  intro hk
  refine spectralNorm_le_of_transpose_mul_self_le ?_
  rw [svdSigmaHat_transpose, svdSigmaHat_mul_self hD hkm hnm]
  have h1 : (svdSigmaTop D k hk)ᵀ * svdSigmaTop D k hk =
      svdSigmaTop D k hk * svdSigmaTop D k hk := by
    rw [svdSigmaTop_def, Matrix.diagonal_transpose]
  rw [h1, Matrix.le_iff, sub_sub_cancel]
  exact Matrix.PosSemidef.one.smul (sq_nonneg _)

/-- `‖Σ_k‖_2 = A.singularValue 0` when `1 ≤ k`, which equals `‖A_k‖_2`. -/
theorem spectralNorm_svdSigmaTop (hD : D.IsFullSVD A) (hk1 : 1 ≤ k) (hkm : k ≤ m) (hnm : m ≤ n) :
    Matrix.spectralNorm (svdSigmaTop D k (le_min (hkm.trans hnm) hkm)) = A.singularValue 0 := by
  have hkmin : k ≤ min n m := le_min (hkm.trans hnm) hkm
  have h0min : 0 < min n m := Nat.lt_of_lt_of_le hk1 hkmin
  have h0_eq : D.s ⟨0, h0min⟩ = A.singularValue 0 := by
    rw [hD.singularValues_eq ⟨0, h0min⟩, Matrix.singularValue_def]
  rw [← h0_eq]
  refine le_antisymm ?_ ?_
  · refine (Matrix.spectralNorm_le_iff (hD.2.2.1 ⟨0, h0min⟩)).mpr fun x ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (hD.2.2.1 _) (norm_nonneg _))).mp ?_
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have happ : ((svdSigmaTop D k hkmin).toEuclideanLin x).ofLp i =
        D.s (Fin.castLE hkmin i) * x.ofLp i := by
      change ((svdSigmaTop D k hkmin) *ᵥ x.ofLp) i = _
      rw [svdSigmaTop_def, Matrix.mulVec_diagonal]
    change ‖((svdSigmaTop D k hkmin).toEuclideanLin x).ofLp i‖ ^ 2 ≤
      D.s ⟨0, h0min⟩ ^ 2 * ‖x.ofLp i‖ ^ 2
    rw [happ, Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact pow_le_pow_left₀ (hD.2.2.1 _)
      (hD.2.2.2.1 (show (⟨0, h0min⟩ : Fin (min n m)) ≤ Fin.castLE hkmin i from Nat.zero_le _)) 2
  · let e0 : EuclideanSpace ℝ (Fin k) := EuclideanSpace.single ⟨0, hk1⟩ 1
    have he0 : ‖e0‖ = 1 := by simp [e0]
    have hnorm := Matrix.norm_toEuclideanLin_le_spectralNorm (svdSigmaTop D k hkmin) e0
    rw [he0, mul_one] at hnorm
    have happ : ((svdSigmaTop D k hkmin).toEuclideanLin e0).ofLp ⟨0, hk1⟩ = D.s ⟨0, h0min⟩ := by
      change ((svdSigmaTop D k hkmin) *ᵥ e0.ofLp) ⟨0, hk1⟩ = _
      rw [svdSigmaTop_def, Matrix.mulVec_diagonal]
      simp [e0]
    have hge := PiLp.norm_apply_le ((svdSigmaTop D k hkmin).toEuclideanLin e0) ⟨0, hk1⟩
    change |((svdSigmaTop D k hkmin).toEuclideanLin e0).ofLp ⟨0, hk1⟩| ≤ _ at hge
    rw [happ, abs_of_nonneg (hD.2.2.1 _)] at hge
    exact hge.trans hnorm

end SVDProperties

end PartitionedSVD

/-! ### 4. Tangent/Sine Matrices, Projected Covariances, and Expectation Constants -/

section CovarianceAndConstants

/-- Tangent matrix `T_k = Ω_⊥ * Ω_k†`. -/
def tangentMatrix {n k p : ℕ} (Ω_k : Matrix (Fin k) (Fin p) ℝ)
    (Ω_perp : Matrix (Fin (n - k)) (Fin p) ℝ) : Matrix (Fin (n - k)) (Fin k) ℝ :=
  Ω_perp * Ω_k.pinv

theorem tangentMatrix_def {n k p : ℕ} (Ω_k : Matrix (Fin k) (Fin p) ℝ)
    (Ω_perp : Matrix (Fin (n - k)) (Fin p) ℝ) :
    tangentMatrix Ω_k Ω_perp = Ω_perp * Ω_k.pinv := rfl

/-- Sine matrix `S_k = (I_{n-k} + T_k * T_kᵀ)^{-1/2} * T_k`. -/
def sineMatrix {r k : ℕ} (T : Matrix (Fin r) (Fin k) ℝ) : Matrix (Fin r) (Fin k) ℝ :=
  CFC.sqrt (1 + T * Tᵀ)⁻¹ * T

theorem sineMatrix_def {r k : ℕ} (T : Matrix (Fin r) (Fin k) ℝ) :
    sineMatrix T = CFC.sqrt (1 + T * Tᵀ)⁻¹ * T := rfl

/-- Top-left projected covariance block `Cov_k(Z) = U_kᵀ * Cov(Z) * U_k`. -/
def projCovTop {n m : ℕ} (D : FullSVD n m) (k : ℕ) (hkn : k ≤ n)
    (CovZ : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  (svdLeftTop D k hkn)ᵀ * CovZ * svdLeftTop D k hkn

theorem projCovTop_def {n m : ℕ} (D : FullSVD n m) (k : ℕ) (hkn : k ≤ n)
    (CovZ : Matrix (Fin n) (Fin n) ℝ) :
    projCovTop D k hkn CovZ = (svdLeftTop D k hkn)ᵀ * CovZ * svdLeftTop D k hkn := rfl

/-- Off-diagonal projected covariance block `Cov_{⊥,k}(Z) = U_⊥ᵀ * Cov(Z) * U_k`. -/
def projCovCross {n m : ℕ} (D : FullSVD n m) (k : ℕ) (hkn : k ≤ n)
    (CovZ : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin (n - k)) (Fin k) ℝ :=
  (svdLeftBot D k hkn)ᵀ * CovZ * svdLeftTop D k hkn

theorem projCovCross_def {n m : ℕ} (D : FullSVD n m) (k : ℕ) (hkn : k ≤ n)
    (CovZ : Matrix (Fin n) (Fin n) ℝ) :
    projCovCross D k hkn CovZ = (svdLeftBot D k hkn)ᵀ * CovZ * svdLeftTop D k hkn := rfl

/-- Bottom-right projected covariance block `Cov̄_k(Z) = U_⊥ᵀ * Cov(Z) * U_⊥`. -/
def projCovBot {n m : ℕ} (D : FullSVD n m) (k : ℕ) (hkn : k ≤ n)
    (CovZ : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin (n - k)) (Fin (n - k)) ℝ :=
  (svdLeftBot D k hkn)ᵀ * CovZ * svdLeftBot D k hkn

theorem projCovBot_def {n m : ℕ} (D : FullSVD n m) (k : ℕ) (hkn : k ≤ n)
    (CovZ : Matrix (Fin n) (Fin n) ℝ) :
    projCovBot D k hkn CovZ = (svdLeftBot D k hkn)ᵀ * CovZ * svdLeftBot D k hkn := rfl

/-- Conditional covariance Schur complement
`Cov(Ω_⊥ | Ω_k) = Cov̄_k - Cov_{⊥,k} * Cov_k⁻¹ * Cov_{⊥,k}ᵀ`. -/
def condCov {n m : ℕ} (D : FullSVD n m) (k : ℕ) (hkn : k ≤ n)
    (CovZ : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin (n - k)) (Fin (n - k)) ℝ :=
  projCovBot D k hkn CovZ -
    projCovCross D k hkn CovZ * (projCovTop D k hkn CovZ)⁻¹ * (projCovCross D k hkn CovZ)ᵀ

theorem condCov_def {n m : ℕ} (D : FullSVD n m) (k : ℕ) (hkn : k ≤ n)
    (CovZ : Matrix (Fin n) (Fin n) ℝ) :
    condCov D k hkn CovZ =
      projCovBot D k hkn CovZ -
        projCovCross D k hkn CovZ * (projCovTop D k hkn CovZ)⁻¹ *
          (projCovCross D k hkn CovZ)ᵀ := rfl

/-- If `CovZ` is positive semidefinite, then `projCovTop` is positive semidefinite. -/
theorem posSemidef_projCovTop {n m : ℕ} (D : FullSVD n m) (k : ℕ) (hkn : k ≤ n)
    {CovZ : Matrix (Fin n) (Fin n) ℝ} (hCov : CovZ.PosSemidef) :
    (projCovTop D k hkn CovZ).PosSemidef := by
  rw [projCovTop_def]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hCov.conjTranspose_mul_mul_same (svdLeftTop D k hkn)

/-- If `CovZ` is positive semidefinite and `projCovTop` is invertible, `projCovTop` is positive
definite. -/
theorem posDef_projCovTop {n m : ℕ} (D : FullSVD n m) (k : ℕ) (hkn : k ≤ n)
    {CovZ : Matrix (Fin n) (Fin n) ℝ} (hCov : CovZ.PosSemidef)
    (hunit : IsUnit (projCovTop D k hkn CovZ)) :
    (projCovTop D k hkn CovZ).PosDef :=
  (posSemidef_projCovTop D k hkn hCov).posDef_iff_isUnit.mpr hunit

/-- If `CovZ` is positive semidefinite and `projCovTop` is invertible, then the conditional
covariance `condCov` is positive semidefinite. -/
theorem posSemidef_condCov {n m : ℕ} (D : FullSVD n m) (k : ℕ) (hkn : k ≤ n)
    {CovZ : Matrix (Fin n) (Fin n) ℝ} (hCov : CovZ.PosSemidef)
    (hunit : IsUnit (projCovTop D k hkn CovZ)) :
    (condCov D k hkn CovZ).PosSemidef := by
  have hpd := posDef_projCovTop D k hkn hCov hunit
  let _ : Invertible (projCovTop D k hkn CovZ) := hpd.isUnit.invertible
  let M : Matrix (Fin n) (Fin (n - k) ⊕ Fin k) ℝ :=
    Matrix.fromCols (svdLeftBot D k hkn) (svdLeftTop D k hkn)
  have hM_psd : (Mᵀ * CovZ * M).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hCov.conjTranspose_mul_mul_same M
  have hblocks :
      Mᵀ * CovZ * M =
        Matrix.fromBlocks (projCovBot D k hkn CovZ) (projCovCross D k hkn CovZ)
          (projCovCross D k hkn CovZ)ᵀ (projCovTop D k hkn CovZ) := by
    have htr : ((svdLeftBot D k hkn)ᵀ * CovZ * svdLeftTop D k hkn)ᵀ =
        (svdLeftTop D k hkn)ᵀ * CovZ * svdLeftBot D k hkn := by
      simp [Matrix.transpose_mul, hCov.isHermitian.isSymm.eq, Matrix.mul_assoc]
    ext (i | i) (j | j)
    · simp [M, projCovBot_def, Matrix.mul_apply]
    · simp [M, projCovCross_def, Matrix.mul_apply]
    · rw [Matrix.fromBlocks_apply₂₁, projCovCross_def, htr]
      simp [M, Matrix.mul_apply]
    · simp [M, projCovTop_def, Matrix.mul_apply]
  rw [hblocks] at hM_psd
  have hschur := (Matrix.PosDef.fromBlocks₂₂ (projCovBot D k hkn CovZ)
    (projCovCross D k hkn CovZ) hpd).mp (by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hM_psd)
  simpa only [condCov_def, Matrix.conjTranspose_eq_transpose_of_trivial] using hschur

/-- Dependence constant `c_2^{dep}(CovZ, N) = ‖Cov_{⊥,k} * Cov_k⁻¹ * N‖_2`. -/
def cDepSp {n m k : ℕ} (D : FullSVD n m) (hkn : k ≤ n) (CovZ : Matrix (Fin n) (Fin n) ℝ)
    (N : Matrix (Fin k) (Fin k) ℝ) : ℝ :=
  Matrix.spectralNorm (projCovCross D k hkn CovZ * (projCovTop D k hkn CovZ)⁻¹ * N)

theorem cDepSp_def {n m k : ℕ} (D : FullSVD n m) (hkn : k ≤ n)
    (CovZ : Matrix (Fin n) (Fin n) ℝ) (N : Matrix (Fin k) (Fin k) ℝ) :
    cDepSp D hkn CovZ N =
      Matrix.spectralNorm (projCovCross D k hkn CovZ * (projCovTop D k hkn CovZ)⁻¹ * N) := rfl

/-- Dependence constant `c_F^{dep}(CovZ, N) = ‖Cov_{⊥,k} * Cov_k⁻¹ * N‖_F`. -/
def cDepF {n m k : ℕ} (D : FullSVD n m) (hkn : k ≤ n) (CovZ : Matrix (Fin n) (Fin n) ℝ)
    (N : Matrix (Fin k) (Fin k) ℝ) : ℝ :=
  frobNorm (projCovCross D k hkn CovZ * (projCovTop D k hkn CovZ)⁻¹ * N)

theorem cDepF_def {n m k : ℕ} (D : FullSVD n m) (hkn : k ≤ n)
    (CovZ : Matrix (Fin n) (Fin n) ℝ) (N : Matrix (Fin k) (Fin k) ℝ) :
    cDepF D hkn CovZ N =
      frobNorm (projCovCross D k hkn CovZ * (projCovTop D k hkn CovZ)⁻¹ * N) := rfl

/-- Spectral fluctuation constant `c_2(CovZ, N)`. -/
def cSp {n m k : ℕ} (D : FullSVD n m) (hkn : k ≤ n) (p : ℕ)
    (CovZ : Matrix (Fin n) (Fin n) ℝ) (N : Matrix (Fin k) (Fin k) ℝ) : ℝ :=
  Matrix.spectralNorm (CFC.sqrt (condCov D k hkn CovZ)) *
      frobNorm (CFC.sqrt (Nᵀ * (projCovTop D k hkn CovZ)⁻¹ * N)) / Real.sqrt ((p : ℝ) - k - 1) +
    (Real.exp 1 * Real.sqrt p / ((p : ℝ) - k)) *
      frobNorm (CFC.sqrt (condCov D k hkn CovZ)) *
      Matrix.spectralNorm (CFC.sqrt (Nᵀ * (projCovTop D k hkn CovZ)⁻¹ * N))

theorem cSp_def {n m k : ℕ} (D : FullSVD n m) (hkn : k ≤ n) (p : ℕ)
    (CovZ : Matrix (Fin n) (Fin n) ℝ) (N : Matrix (Fin k) (Fin k) ℝ) :
    cSp D hkn p CovZ N =
      Matrix.spectralNorm (CFC.sqrt (condCov D k hkn CovZ)) *
          frobNorm (CFC.sqrt (Nᵀ * (projCovTop D k hkn CovZ)⁻¹ * N)) /
          Real.sqrt ((p : ℝ) - k - 1) +
        (Real.exp 1 * Real.sqrt p / ((p : ℝ) - k)) *
          frobNorm (CFC.sqrt (condCov D k hkn CovZ)) *
          Matrix.spectralNorm (CFC.sqrt (Nᵀ * (projCovTop D k hkn CovZ)⁻¹ * N)) := rfl

/-- Frobenius fluctuation constant `c_F(CovZ, N)`. -/
def cF {n m k : ℕ} (D : FullSVD n m) (hkn : k ≤ n) (p : ℕ)
    (CovZ : Matrix (Fin n) (Fin n) ℝ) (N : Matrix (Fin k) (Fin k) ℝ) : ℝ :=
  frobNorm (CFC.sqrt (condCov D k hkn CovZ)) *
    frobNorm (CFC.sqrt (Nᵀ * (projCovTop D k hkn CovZ)⁻¹ * N)) / Real.sqrt ((p : ℝ) - k - 1)

theorem cF_def {n m k : ℕ} (D : FullSVD n m) (hkn : k ≤ n) (p : ℕ)
    (CovZ : Matrix (Fin n) (Fin n) ℝ) (N : Matrix (Fin k) (Fin k) ℝ) :
    cF D hkn p CovZ N =
      frobNorm (CFC.sqrt (condCov D k hkn CovZ)) *
        frobNorm (CFC.sqrt (Nᵀ * (projCovTop D k hkn CovZ)⁻¹ * N)) /
        Real.sqrt ((p : ℝ) - k - 1) := rfl

/-- Total spectral constant `c_2^{tot}(CovZ, N) = c_2^{dep}(CovZ, N) + c_2(CovZ, N)`. -/
def cTotSp {n m k : ℕ} (D : FullSVD n m) (hkn : k ≤ n) (p : ℕ)
    (CovZ : Matrix (Fin n) (Fin n) ℝ) (N : Matrix (Fin k) (Fin k) ℝ) : ℝ :=
  cDepSp D hkn CovZ N + cSp D hkn p CovZ N

theorem cTotSp_def {n m k : ℕ} (D : FullSVD n m) (hkn : k ≤ n) (p : ℕ)
    (CovZ : Matrix (Fin n) (Fin n) ℝ) (N : Matrix (Fin k) (Fin k) ℝ) :
    cTotSp D hkn p CovZ N = cDepSp D hkn CovZ N + cSp D hkn p CovZ N := rfl

/-- Total squared Frobenius constant `c_F^{tot}(CovZ, N) = c_F^{dep}(CovZ, N)² + c_F(CovZ, N)²`. -/
def cTotF {n m k : ℕ} (D : FullSVD n m) (hkn : k ≤ n) (p : ℕ)
    (CovZ : Matrix (Fin n) (Fin n) ℝ) (N : Matrix (Fin k) (Fin k) ℝ) : ℝ :=
  cDepF D hkn CovZ N ^ 2 + cF D hkn p CovZ N ^ 2

theorem cTotF_def {n m k : ℕ} (D : FullSVD n m) (hkn : k ≤ n) (p : ℕ)
    (CovZ : Matrix (Fin n) (Fin n) ℝ) (N : Matrix (Fin k) (Fin k) ℝ) :
    cTotF D hkn p CovZ N = cDepF D hkn CovZ N ^ 2 + cF D hkn p CovZ N ^ 2 := rfl

/-- All constants `cDepSp`, `cDepF`, `cSp`, `cF`, `cTotSp`, `cTotF` are nonnegative. -/
theorem cDepSp_nonneg {n m k : ℕ} (D : FullSVD n m) (hkn : k ≤ n)
    (CovZ : Matrix (Fin n) (Fin n) ℝ) (N : Matrix (Fin k) (Fin k) ℝ) :
    0 ≤ cDepSp D hkn CovZ N :=
  Matrix.spectralNorm_nonneg _

theorem cDepF_nonneg {n m k : ℕ} (D : FullSVD n m) (hkn : k ≤ n)
    (CovZ : Matrix (Fin n) (Fin n) ℝ) (N : Matrix (Fin k) (Fin k) ℝ) :
    0 ≤ cDepF D hkn CovZ N :=
  frobNorm_nonneg _

theorem cSp_nonneg {n m k : ℕ} (D : FullSVD n m) (hkn : k ≤ n) (p : ℕ)
    (hkp : k ≤ p) (CovZ : Matrix (Fin n) (Fin n) ℝ) (N : Matrix (Fin k) (Fin k) ℝ) :
    0 ≤ cSp D hkn p CovZ N := by
  rw [cSp_def]
  have hp_k : (0 : ℝ) ≤ (p : ℝ) - k := by
    have : (k : ℝ) ≤ p := by exact_mod_cast hkp
    linarith
  exact add_nonneg
    (div_nonneg (mul_nonneg (Matrix.spectralNorm_nonneg _) (frobNorm_nonneg _))
      (Real.sqrt_nonneg _))
    (mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (Real.exp_pos 1).le (Real.sqrt_nonneg _)) hp_k)
      (frobNorm_nonneg _)) (Matrix.spectralNorm_nonneg _))

theorem cF_nonneg {n m k : ℕ} (D : FullSVD n m) (hkn : k ≤ n) (p : ℕ)
    (CovZ : Matrix (Fin n) (Fin n) ℝ) (N : Matrix (Fin k) (Fin k) ℝ) :
    0 ≤ cF D hkn p CovZ N :=
  div_nonneg (mul_nonneg (frobNorm_nonneg _) (frobNorm_nonneg _)) (Real.sqrt_nonneg _)

theorem cTotSp_nonneg {n m k : ℕ} (D : FullSVD n m) (hkn : k ≤ n) (p : ℕ)
    (hkp : k ≤ p) (CovZ : Matrix (Fin n) (Fin n) ℝ) (N : Matrix (Fin k) (Fin k) ℝ) :
    0 ≤ cTotSp D hkn p CovZ N :=
  add_nonneg (cDepSp_nonneg D hkn CovZ N) (cSp_nonneg D hkn p hkp CovZ N)

theorem cTotF_nonneg {n m k : ℕ} (D : FullSVD n m) (hkn : k ≤ n) (p : ℕ)
    (CovZ : Matrix (Fin n) (Fin n) ℝ) (N : Matrix (Fin k) (Fin k) ℝ) :
    0 ≤ cTotF D hkn p CovZ N :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Smallest nonzero eigenvalue `λ_r` of a positive semidefinite matrix `CovZ`
(`0` if `CovZ = 0`). -/
def covMinNonzeroEig {n : ℕ} (CovZ : Matrix (Fin n) (Fin n) ℝ) (hCov : CovZ.PosSemidef) : ℝ :=
  if h : 0 < CovZ.rank then
    hCov.isHermitian.eigenvalues₀
      ⟨CovZ.rank - 1, Nat.lt_of_lt_of_le (Nat.sub_lt h zero_lt_one) CovZ.rank_le_card_height⟩
  else 0

theorem covMinNonzeroEig_def {n : ℕ} (CovZ : Matrix (Fin n) (Fin n) ℝ) (hCov : CovZ.PosSemidef) :
    covMinNonzeroEig CovZ hCov =
      if h : 0 < CovZ.rank then
        hCov.isHermitian.eigenvalues₀
          ⟨CovZ.rank - 1, Nat.lt_of_lt_of_le (Nat.sub_lt h zero_lt_one) CovZ.rank_le_card_height⟩
      else 0 := rfl

/-- `covMinNonzeroEig` is strictly positive whenever `0 < CovZ.rank`. -/
theorem covMinNonzeroEig_pos {n : ℕ} {CovZ : Matrix (Fin n) (Fin n) ℝ} (hCov : CovZ.PosSemidef)
    (hr : 0 < CovZ.rank) : 0 < covMinNonzeroEig CovZ hCov := by
  rw [covMinNonzeroEig_def, dite_eq_left hr]
  set idx : Fin (Fintype.card (Fin n)) :=
    ⟨CovZ.rank - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hr zero_lt_one) CovZ.rank_le_card_height⟩
  have hnn : 0 ≤ hCov.isHermitian.eigenvalues₀ idx := hCov.eigenvalues₀_nonneg idx
  refine lt_of_le_of_ne hnn (Ne.symm fun heq ↦ ?_)
  have hall : ∀ j : Fin (Fintype.card (Fin n)), CovZ.rank - 1 ≤ (j : ℕ) →
      hCov.isHermitian.eigenvalues₀ j = 0 := fun j hj ↦
    le_antisymm (heq ▸ hCov.isHermitian.eigenvalues₀_antitone hj) (hCov.eigenvalues₀_nonneg j)
  have hle := (hCov.rank_le_iff_eigenvalues₀_eq_zero (CovZ.rank - 1)).mpr hall
  omega

/-- Thin eigendecomposition of a positive semidefinite matrix `CovZ` of rank `r`:
there exist `Q_r : Matrix (Fin n) (Fin r) ℝ` with orthonormal columns and diagonal entries
`Λ_r j ≥ covMinNonzeroEig CovZ hCov` such that `CovZ = Q_r * diagonal Λ_r * Q_rᵀ`. -/
theorem exists_thin_eig_posSemidef {n : ℕ} {CovZ : Matrix (Fin n) (Fin n) ℝ}
    (hCov : CovZ.PosSemidef) :
    ∃ (Q_r : Matrix (Fin n) (Fin CovZ.rank) ℝ) (Λ_r : Fin CovZ.rank → ℝ),
      Q_r.IsOrthonormalCols ∧
      (∀ j, covMinNonzeroEig CovZ hCov ≤ Λ_r j) ∧
      CovZ = Q_r * Matrix.diagonal Λ_r * Q_rᵀ := by
  classical
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  let U0 : Matrix (Fin n) (Fin n) ℝ := hCov.isHermitian.eigenvectorUnitary
  have hU0_mem := Unitary.mem_iff.mp hCov.isHermitian.eigenvectorUnitary.2
  have hU0_left : U0ᵀ * U0 = 1 := by
    simpa only [U0, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hU0_mem.1
  have hr_le : CovZ.rank ≤ Fintype.card (Fin n) := CovZ.rank_le_card_height
  let f : Fin CovZ.rank → Fin n := fun j ↦ e ⟨j.1, j.2.trans_le hr_le⟩
  have hf : Function.Injective f := fun a b hab ↦
    Fin.ext (by simpa using congrArg Fin.val (e.injective hab))
  let Q_r : Matrix (Fin n) (Fin CovZ.rank) ℝ := U0.submatrix id f
  let Λ_r : Fin CovZ.rank → ℝ := fun j ↦
    hCov.isHermitian.eigenvalues₀ ⟨j.1, j.2.trans_le hr_le⟩
  refine ⟨Q_r, Λ_r, isOrthonormalCols_submatrix_of_inj hU0_left f hf, fun j ↦ ?_, ?_⟩
  · by_cases hr : 0 < CovZ.rank
    · rw [covMinNonzeroEig_def, dite_eq_left hr]
      exact hCov.isHermitian.eigenvalues₀_antitone (by simp [Fin.le_def]; omega)
    · exact absurd j.2 (by omega)
  · have hspec : CovZ = U0 * Matrix.diagonal hCov.isHermitian.eigenvalues * U0ᵀ := by
      simpa only [U0, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id,
        Function.id_comp, Matrix.mul_assoc] using hCov.isHermitian.spectral_theorem
    ext i j
    conv_lhs => rw [hspec]
    have hL : (U0 * Matrix.diagonal hCov.isHermitian.eigenvalues * U0ᵀ) i j =
        ∑ l : Fin n, U0 i l * hCov.isHermitian.eigenvalues l * U0 j l := by
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
        Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.sum_eq_single l]
      · simp
      · intro a _ ha; simp [ha.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hR : (Q_r * Matrix.diagonal Λ_r * Q_rᵀ) i j =
        ∑ l : Fin CovZ.rank, U0 i (f l) * Λ_r l * U0 j (f l) := by
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
        Finset.sum_mul, Q_r, Matrix.submatrix_apply, id_eq]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.sum_eq_single l]
      · simp
      · intro a _ ha; simp [ha.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hL, hR]
    have hsum1 : (∑ l : Fin n, U0 i l * hCov.isHermitian.eigenvalues l * U0 j l) =
        ∑ l : Fin (Fintype.card (Fin n)),
          U0 i (e l) * hCov.isHermitian.eigenvalues₀ l * U0 j (e l) :=
      Fintype.sum_equiv e.symm _ _ fun l ↦ by
        have hev : hCov.isHermitian.eigenvalues₀ (e.symm l) = hCov.isHermitian.eigenvalues l := by
          rw [← hCov.isHermitian.eigenvalues_apply_equivOfCardEq (e.symm l), e.apply_symm_apply l]
        rw [hev, e.apply_symm_apply l]
    have hsum2 : (∑ l : Fin (Fintype.card (Fin n)),
          U0 i (e l) * hCov.isHermitian.eigenvalues₀ l * U0 j (e l)) =
        ∑ l ∈ Finset.univ.filter (fun l : Fin (Fintype.card (Fin n)) ↦ (l : ℕ) < CovZ.rank),
          U0 i (e l) * hCov.isHermitian.eigenvalues₀ l * U0 j (e l) := by
      rw [← Finset.sum_subset (Finset.subset_univ _)]
      intro l _ hl
      have hge : CovZ.rank ≤ (l : ℕ) := by simpa using hl
      rw [hCov.eigenvalues₀_eq_zero_of_rank_le le_rfl l hge, mul_zero, zero_mul]
    rw [hsum1, hsum2]
    refine Finset.sum_bij (fun l hl ↦ ⟨l.1, (Finset.mem_filter.mp hl).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ b _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun r _ ↦ ⟨⟨r.1, r.2.trans_le hr_le⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩, rfl⟩)
      (fun l _ ↦ rfl)

end CovarianceAndConstants

end Papers.arxiv_2206_08793
