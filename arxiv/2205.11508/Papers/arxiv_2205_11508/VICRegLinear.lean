module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Randall Balestriero, Yann LeCun,
   "Contrastive and Non-Contrastive Self-Supervised Learning Recover Global and Local Spectral
   Embedding Methods", arXiv:2205.11508 (v1), https://arxiv.org/abs/2205.11508. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_11508.VICRegLaplacianEigenmaps
public import TauCeti.Analysis.Matrix.Frobenius
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.HoffmanWielandt
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Linear VICReg Optimal Parameters (`eq:Wstar_vicreg`, `proof:linear_vicreg`)

This module formalizes Section 3.3 (`\label{sec:vicreg_linear}`, `\label{eq:Wstar_vicreg}`) and
`\label{proof:linear_vicreg}` from Randall Balestriero and Yann LeCun, *Contrastive and
Non-Contrastive Self-Supervised Learning Recover Global and Local Spectral Embedding Methods*
(`arXiv:2205.11508v1`), under standard Lean axioms. For LPP and LDA equivalence, see
`Papers/arxiv-2205.11508/VICRegLPP.lean` and `Papers/arxiv-2205.11508/VICRegLDA.lean`.

## Main declarations

* `Papers.«arxiv-2205.11508».linearVicregTargetMatrix`,
  `Papers.«arxiv-2205.11508».linearVicregWhitenedMatrix`,
  `Papers.«arxiv-2205.11508».vicregQuadLoss_linear_eq_frobenius_completion`,
  `Papers.«arxiv-2205.11508».vicregQuadLoss_linear_hasDerivAt_zero`,
  `Papers.«arxiv-2205.11508».vicregQuadLoss_linear_deriv_eq_zero_iff`:
  Frobenius completion of the square and directional-derivative first-order stationarity
  conditions for linear VICReg.
* `Papers.«arxiv-2205.11508».linearVicregPaperWFull`,
  `Papers.«arxiv-2205.11508».isGlobalMin_linearVicregPaperWFull`,
  `Papers.«arxiv-2205.11508».linearVicregOptimalW`,
  `Papers.«arxiv-2205.11508».isGlobalMin_linearVicregOptimalW`:
  closed-form full-dimensional solution `A⁻¹ √B` (`K = D`), general `K ≤ D` whitened top-`K`
  global minimizer with `max 0` clamping, and Hoffman–Wielandt lower bound.
* `Papers.«arxiv-2205.11508».linearVicregPaperW_k_lt_d_counterexample`,
  `Papers.«arxiv-2205.11508».linearVicregTargetMatrix_not_posSemidef_counterexample`,
  `Papers.«arxiv-2205.11508».linearVicregPaperW_noncommuting_not_stationary_counterexample`:
  genuine-carrier witnesses showing non-minimality of arbitrary `K`-column subsets for `K < D`,
  indefiniteness of `B` outside the small-`γ` regime, and failure of stationarity for
  `(A⁻¹ √B)_{:, 0..0}` when `A` and `B` do not commute.

## Source correspondence

* `content/vicreg.tex` (`\label{sec:vicreg_linear}`, `\label{eq:Wstar_vicreg}`).
* `content/proof.tex` (`\label{proof:linear_vicreg}`).

## Formalization notes

See `Papers/arxiv-2205.11508/README.md` (`## Formalization Notes`) for documented notes on
`(A⁻¹ √B)_{:, 1:K}` when `K < D`, non-commuting `(A, B)`, and non-PSD `B`.
-/

public section

namespace Papers.arxiv_2205_11508

open Matrix BigOperators
open scoped Matrix.Norms.Frobenius InnerProductSpace MatrixOrder

/-! ### Internal Frobenius, Square-Root, and Inverse Helpers -/

private theorem frobenius_norm_sq_eq_trace_transpose_mul {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ‖A‖ ^ 2 = (Aᵀ * A).trace := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]

private theorem frobenius_sub_symm_sq {n : Type*} [Fintype n] {S A : Matrix n n ℝ}
    (hS : S.IsSymm) (hA : A.IsSymm) :
    ‖S - A‖ ^ 2 - ‖A‖ ^ 2 = (S * S).trace - 2 * (A * S).trace := by
  rw [frobenius_norm_sq_eq_trace_transpose_mul, frobenius_norm_sq_eq_trace_transpose_mul,
    Matrix.transpose_sub, hS.eq, hA.eq, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
    Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_mul_comm S A]
  ring

private theorem isSymmetric_eigenvalues_cast {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric)
    {n₁ n₂ : ℕ} (hn₁ : Module.finrank ℝ E = n₁) (hn₂ : Module.finrank ℝ E = n₂) (i : Fin n₁) :
    hT.eigenvalues hn₁ i = hT.eigenvalues hn₂ (Fin.cast (hn₁.symm.trans hn₂) i) := by
  subst hn₁; subst hn₂; rfl

private theorem cfcSqrt_transpose_eq_self {D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ) :
    (CFC.sqrt A)ᵀ = CFC.sqrt A := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg A)).isHermitian.eq]

private theorem isSymm_inv_of_isSymm {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) : A⁻¹.IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hA.eq]

private theorem isUnit_det_of_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) : IsUnit A.det :=
  hA.det_pos.ne'.isUnit

private theorem isUnit_det_cfcSqrt {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) : IsUnit (CFC.sqrt A).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (hA.isStrictlyPositive.isUnit_cfcSqrt A)

private theorem cfcSqrt_mul_inv {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) : CFC.sqrt A * (CFC.sqrt A)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_det_cfcSqrt hA)

private theorem inv_cfcSqrt_mul {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) : (CFC.sqrt A)⁻¹ * CFC.sqrt A = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_det_cfcSqrt hA)

private theorem inv_cfcSqrt_mul_inv_cfcSqrt {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) : (CFC.sqrt A)⁻¹ * (CFC.sqrt A)⁻¹ = A⁻¹ := by
  rw [hA.posSemidef.inv_sqrt, CFC.sqrt_mul_sqrt_self A⁻¹ hA.inv.posSemidef.nonneg]

private theorem empiricalCov_mul_right {N D K : ℕ} (X : Matrix (Fin N) (Fin D) ℝ)
    (W : Matrix (Fin D) (Fin K) ℝ) :
    empiricalCov (X * W) = Wᵀ * empiricalCov X * W := by
  simp only [empiricalCov_def, Matrix.transpose_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_assoc]

private theorem trace_symm_mul_add_transpose {D K : ℕ} {H : Matrix (Fin D) (Fin D) ℝ}
    (hH : H.IsSymm) (W Δ : Matrix (Fin D) (Fin K) ℝ) :
    (H * (W * Δᵀ + Δ * Wᵀ)).trace = 2 * ⟪H * W, Δ⟫_ℝ := by
  have h1 : (H * (W * Δᵀ)).trace = ⟪H * W, Δ⟫_ℝ := by
    calc (H * (W * Δᵀ)).trace
        = ((H * W) * Δᵀ).trace := by rw [← Matrix.mul_assoc]
      _ = (Δᵀ * (H * W)).trace := Matrix.trace_mul_comm _ _
      _ = ((Δᵀ * (H * W))ᵀ).trace := (Matrix.trace_transpose _).symm
      _ = ((H * W)ᵀ * Δ).trace := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = ⟪H * W, Δ⟫_ℝ := by
        rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
          Matrix.conjTranspose_eq_transpose_of_trivial]
  have h2 : (H * (Δ * Wᵀ)).trace = ⟪H * W, Δ⟫_ℝ := by
    calc (H * (Δ * Wᵀ)).trace
        = ((H * (Δ * Wᵀ))ᵀ).trace := (Matrix.trace_transpose _).symm
      _ = ((W * Δᵀ) * H).trace := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hH.eq]
      _ = (H * (W * Δᵀ)).trace := Matrix.trace_mul_comm _ _
      _ = ⟪H * W, Δ⟫_ℝ := h1
  rw [Matrix.mul_add, Matrix.trace_add, h1, h2]
  ring

private theorem posSemidef_vecMulVec_real {n : Type*} [Finite n] (v : n → ℝ) :
    (Matrix.vecMulVec v v).PosSemidef := by
  simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star v

/-! ### 1. Linear VICReg Optimal Parameters (`eq:Wstar_vicreg`, `proof:linear_vicreg`) -/

/-- Target covariance matrix
$B = \mathrm{Cov}(X) - \frac{\gamma}{\alpha N} X^T L X$ appearing in `eq:Wstar_vicreg`. -/
noncomputable def linearVicregTargetMatrix {N D : ℕ} (α γ : ℝ)
    (G : Matrix (Fin N) (Fin N) ℝ) (X : Matrix (Fin N) (Fin D) ℝ) :
    Matrix (Fin D) (Fin D) ℝ :=
  empiricalCov X - (γ / (α * (N : ℝ))) • (Xᵀ * graphLaplacian G * X)

theorem linearVicregTargetMatrix_def {N D : ℕ} (α γ : ℝ)
    (G : Matrix (Fin N) (Fin N) ℝ) (X : Matrix (Fin N) (Fin D) ℝ) :
    linearVicregTargetMatrix α γ G X =
      empiricalCov X - (γ / (α * (N : ℝ))) • (Xᵀ * graphLaplacian G * X) := by rfl

/-- `linearVicregTargetMatrix α γ G X` equals `N⁻¹ • (Xᵀ * vicregSpectralMatrix α γ G * X)`. -/
theorem linearVicregTargetMatrix_eq_spectralMatrix {N D : ℕ} (α γ : ℝ)
    (G : Matrix (Fin N) (Fin N) ℝ) (X : Matrix (Fin N) (Fin D) ℝ) :
    linearVicregTargetMatrix α γ G X = (N : ℝ)⁻¹ • (Xᵀ * vicregSpectralMatrix α γ G * X) := by
  rw [linearVicregTargetMatrix_def, empiricalCov_def, vicregSpectralMatrix_def, Matrix.mul_sub,
    Matrix.sub_mul, smul_sub, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    show γ / (α * (N : ℝ)) = (N : ℝ)⁻¹ * (γ / α) by ring]

/-- When `G` is symmetric, `linearVicregTargetMatrix α γ G X` is symmetric. -/
theorem linearVicregTargetMatrix_isSymm {N D : ℕ} (α γ : ℝ)
    {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm) (X : Matrix (Fin N) (Fin D) ℝ) :
    (linearVicregTargetMatrix α γ G X).IsSymm := by
  rw [Matrix.IsSymm, linearVicregTargetMatrix_def, Matrix.transpose_sub, empiricalCov_transpose,
    Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    (graphLaplacian_isSymm hG).eq, Matrix.mul_assoc]

/-- Whitened linear VICReg target matrix $C = A^{-1/2} B A^{-1/2}$ where $A = \mathrm{Cov}(X)$
and $B = \mathrm{Cov}(X) - \frac{\gamma}{\alpha N} X^T L X$. -/
noncomputable def linearVicregWhitenedMatrix {N D : ℕ} (α γ : ℝ)
    (G : Matrix (Fin N) (Fin N) ℝ) (X : Matrix (Fin N) (Fin D) ℝ) :
    Matrix (Fin D) (Fin D) ℝ :=
  (CFC.sqrt (empiricalCov X))⁻¹ * linearVicregTargetMatrix α γ G X * (CFC.sqrt (empiricalCov X))⁻¹

theorem linearVicregWhitenedMatrix_def {N D : ℕ} (α γ : ℝ)
    (G : Matrix (Fin N) (Fin N) ℝ) (X : Matrix (Fin N) (Fin D) ℝ) :
    linearVicregWhitenedMatrix α γ G X =
      (CFC.sqrt (empiricalCov X))⁻¹ * linearVicregTargetMatrix α γ G X *
        (CFC.sqrt (empiricalCov X))⁻¹ := by rfl

/-- When `G` is symmetric, `linearVicregWhitenedMatrix α γ G X` is symmetric. -/
theorem linearVicregWhitenedMatrix_isSymm {N D : ℕ} (α γ : ℝ)
    {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm) (X : Matrix (Fin N) (Fin D) ℝ) :
    (linearVicregWhitenedMatrix α γ G X).IsSymm := by
  rw [Matrix.IsSymm, linearVicregWhitenedMatrix_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_nonsing_inv, cfcSqrt_transpose_eq_self,
    (linearVicregTargetMatrix_isSymm α γ hG X).eq, Matrix.mul_assoc]

/-- Exact Frobenius-norm completion of the square for linear VICReg at `α = β`:
with `Wtilde = CFC.sqrt (empiricalCov X) * W`, `S = Wtilde * Wtildeᵀ`, and
`C = linearVicregWhitenedMatrix α γ G X`, we have
`vicregQuadLoss α α γ G (X * W) = α * (‖S - C‖ ^ 2 - ‖C‖ ^ 2 + K)`. -/
theorem vicregQuadLoss_linear_eq_frobenius_completion {N D K : ℕ} (hN : 0 < N) {α : ℝ}
    (hα : α ≠ 0) (γ : ℝ) {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm)
    {X : Matrix (Fin N) (Fin D) ℝ} (hA : (empiricalCov X).PosDef)
    (W : Matrix (Fin D) (Fin K) ℝ) :
    let Wtilde : Matrix (Fin D) (Fin K) ℝ := CFC.sqrt (empiricalCov X) * W
    let S : Matrix (Fin D) (Fin D) ℝ := Wtilde * Wtildeᵀ
    let C : Matrix (Fin D) (Fin D) ℝ := linearVicregWhitenedMatrix α γ G X
    vicregQuadLoss α α γ G (X * W) = α * (‖S - C‖ ^ 2 - ‖C‖ ^ 2 + (K : ℝ)) := by
  intro Wtilde S C
  let A := empiricalCov X; let B := linearVicregTargetMatrix α γ G X
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hAsq : CFC.sqrt A * CFC.sqrt A = A :=
    CFC.sqrt_mul_sqrt_self (empiricalCov X) hA.posSemidef.nonneg
  have hS_eq : S = CFC.sqrt A * (W * Wᵀ) * CFC.sqrt A := by
    simp only [S, Wtilde, A, Matrix.transpose_mul, cfcSqrt_transpose_eq_self, Matrix.mul_assoc]
  have hWtW : Wtildeᵀ * Wtilde = empiricalCov (X * W) := by
    rw [empiricalCov_mul_right]; simp only [Wtilde, Matrix.transpose_mul, cfcSqrt_transpose_eq_self]
    rw [Matrix.mul_assoc Wᵀ, ← Matrix.mul_assoc (CFC.sqrt A), hAsq, Matrix.mul_assoc]
  have hnorm1 : ‖empiricalCov (X * W) - 1‖ ^ 2 = (S * S).trace - 2 * S.trace + (K : ℝ) := by
    have hZsym : (Wtildeᵀ * Wtilde).IsSymm := by simp [Matrix.IsSymm, Matrix.transpose_mul]
    have hsub := frobenius_sub_symm_sq hZsym (Matrix.transpose_one : (1 : Matrix _ _ ℝ).IsSymm)
    have h1sq : ‖(1 : Matrix (Fin K) (Fin K) ℝ)‖ ^ 2 = (K : ℝ) := by
      rw [frobenius_norm_sq_eq_trace_transpose_mul]; simp [Matrix.trace_one]
    have htr2 : ((Wtildeᵀ * Wtilde) * (Wtildeᵀ * Wtilde)).trace = (S * S).trace := by
      calc ((Wtildeᵀ * Wtilde) * (Wtildeᵀ * Wtilde)).trace
          = (Wtildeᵀ * (Wtilde * (Wtildeᵀ * Wtilde))).trace := by simp only [Matrix.mul_assoc]
        _ = ((Wtilde * (Wtildeᵀ * Wtilde)) * Wtildeᵀ).trace := Matrix.trace_mul_comm _ _
        _ = (S * S).trace := by simp only [S, Matrix.mul_assoc]
    have htr3 : (1 * (Wtildeᵀ * Wtilde)).trace = S.trace := by
      rw [Matrix.one_mul]; exact Matrix.trace_mul_comm _ _
    rw [← hWtW]; linarith
  have htrS : S.trace = (A * (W * Wᵀ)).trace := by
    rw [hS_eq, Matrix.trace_mul_cycle, hAsq, Matrix.trace_mul_comm]
  have htrCS : (C * S).trace = (B * (W * Wᵀ)).trace := by
    have hCS : C * S = (CFC.sqrt A)⁻¹ * B * (W * Wᵀ) * CFC.sqrt A := by
      simp only [C, linearVicregWhitenedMatrix_def, hS_eq, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (CFC.sqrt A)⁻¹ (CFC.sqrt A), inv_cfcSqrt_mul hA, Matrix.one_mul]
    rw [hCS, Matrix.trace_mul_cycle, ← Matrix.mul_assoc (CFC.sqrt A), cfcSqrt_mul_inv hA,
      Matrix.one_mul]
  have hinv : γ * vicregInvLoss G (X * W) = 2 * α * (S.trace - (C * S).trace) := by
    rw [vicregInvLoss_eq_two_div_mul_trace_graphLaplacian hG, htrS, htrCS]
    have htr : ((X * W)ᵀ * graphLaplacian G * (X * W)).trace =
        ((Xᵀ * graphLaplacian G * X) * (W * Wᵀ)).trace := by
      rw [Matrix.transpose_mul]
      calc (Wᵀ * Xᵀ * graphLaplacian G * (X * W)).trace
          = (Wᵀ * ((Xᵀ * graphLaplacian G * X) * W)).trace := by simp only [Matrix.mul_assoc]
        _ = ((Xᵀ * graphLaplacian G * X) * (W * Wᵀ)).trace := by
          rw [Matrix.trace_mul_comm Wᵀ, Matrix.mul_assoc]
    have hAB : A - B = (γ / (α * (N : ℝ))) • (Xᵀ * graphLaplacian G * X) := by
      simp [A, B, linearVicregTargetMatrix_def]
    rw [htr, ← Matrix.trace_sub, ← Matrix.sub_mul, hAB, Matrix.smul_mul, Matrix.trace_smul,
      smul_eq_mul]
    field_simp [hNr, hα]
  rw [vicregQuadLoss_eq_frobenius_add_invLoss, hnorm1, hinv]
  change _ = α * (‖S - C‖ ^ 2 - ‖C‖ ^ 2 + (K : ℝ))
  have hSsym : S.IsSymm := by simp [Matrix.IsSymm, S, Matrix.transpose_mul]
  rw [frobenius_sub_symm_sq hSsym (linearVicregWhitenedMatrix_isSymm α γ hG X)]; ring

private theorem vicregQuadLoss_linear_eq_trace {N D K : ℕ} {α : ℝ} (hα : α ≠ 0) (γ : ℝ)
    {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm) (X : Matrix (Fin N) (Fin D) ℝ)
    (W : Matrix (Fin D) (Fin K) ℝ) :
    let A := empiricalCov X; let B := linearVicregTargetMatrix α γ G X
    vicregQuadLoss α α γ G (X * W) =
      α * ((A * (W * Wᵀ) * A * (W * Wᵀ)).trace - 2 * (B * (W * Wᵀ)).trace + (K : ℝ)) := by
  intro A B
  have hcov : empiricalCov (X * W) = Wᵀ * A * W := empiricalCov_mul_right X W
  have hZsym : (Wᵀ * A * W).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      (empiricalCov_isSymm X).eq, Matrix.mul_assoc]
  have hsub := frobenius_sub_symm_sq hZsym (Matrix.transpose_one : (1 : Matrix _ _ ℝ).IsSymm)
  have h1sq : ‖(1 : Matrix (Fin K) (Fin K) ℝ)‖ ^ 2 = (K : ℝ) := by
    rw [frobenius_norm_sq_eq_trace_transpose_mul]; simp [Matrix.trace_one]
  have htr1 : ((Wᵀ * A * W) * (Wᵀ * A * W)).trace = (A * (W * Wᵀ) * A * (W * Wᵀ)).trace := by
    rw [show (Wᵀ * A * W) * (Wᵀ * A * W) = Wᵀ * (A * (W * Wᵀ) * A * W) by
      simp only [Matrix.mul_assoc], Matrix.trace_mul_comm Wᵀ]
    simp only [Matrix.mul_assoc]
  have htr2 : (1 * (Wᵀ * A * W)).trace = (A * (W * Wᵀ)).trace := by
    rw [Matrix.one_mul, Matrix.mul_assoc Wᵀ, Matrix.trace_mul_comm Wᵀ, Matrix.mul_assoc]
  have hnorm1 : ‖empiricalCov (X * W) - 1‖ ^ 2 =
      (A * (W * Wᵀ) * A * (W * Wᵀ)).trace - 2 * (A * (W * Wᵀ)).trace + (K : ℝ) := by
    rw [hcov]; linarith
  have hinv : γ * vicregInvLoss G (X * W) = 2 * α * ((A - B) * (W * Wᵀ)).trace := by
    rw [vicregInvLoss_eq_two_div_mul_trace_graphLaplacian hG]
    have htr : ((X * W)ᵀ * graphLaplacian G * (X * W)).trace =
        ((Xᵀ * graphLaplacian G * X) * (W * Wᵀ)).trace := by
      rw [Matrix.transpose_mul, show Wᵀ * Xᵀ * graphLaplacian G * (X * W) =
        Wᵀ * ((Xᵀ * graphLaplacian G * X) * W) by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm Wᵀ, Matrix.mul_assoc]
    have hAB : A - B = (γ / (α * (N : ℝ))) • (Xᵀ * graphLaplacian G * X) := by
      simp [A, B, linearVicregTargetMatrix_def]
    rw [htr, hAB, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    rcases eq_or_ne (N : ℝ) 0 with hN0 | hN0
    · simp [hN0]
    · field_simp [hN0, hα]
  rw [vicregQuadLoss_eq_frobenius_add_invLoss, hnorm1, hinv, Matrix.sub_mul, Matrix.trace_sub]
  ring

/-- Directional derivative of linear VICReg loss along `Δ` at `t = 0`. -/
theorem vicregQuadLoss_linear_hasDerivAt_zero {N D K : ℕ} {α : ℝ} (hα : α ≠ 0) (γ : ℝ)
    {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm) (X : Matrix (Fin N) (Fin D) ℝ)
    (W Δ : Matrix (Fin D) (Fin K) ℝ) :
    HasDerivAt (fun t : ℝ ↦ vicregQuadLoss α α γ G (X * (W + t • Δ)))
      (4 * α * ⟪empiricalCov X * W * Wᵀ * empiricalCov X * W -
        linearVicregTargetMatrix α γ G X * W, Δ⟫_ℝ) 0 := by
  let A := empiricalCov X; let B := linearVicregTargetMatrix α γ G X
  let M0 := W * Wᵀ; let M1 := W * Δᵀ + Δ * Wᵀ; let M2 := Δ * Δᵀ
  have hM0s : M0.IsSymm := by simp [M0, Matrix.IsSymm, Matrix.transpose_mul]
  have hAMA : (A * M0 * A).IsSymm := by
    have hAt : Aᵀ = A := empiricalCov_isSymm X
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hAt, hM0s.eq]
    simp only [M0, Matrix.mul_assoc]
  have hc1 : α * ((A * M0 * A * M1).trace + (A * M1 * A * M0).trace - 2 * (B * M1).trace) =
      4 * α * ⟪A * W * Wᵀ * A * W - B * W, Δ⟫_ℝ := by
    have hcyc : (A * M1 * A * M0).trace = (A * M0 * A * M1).trace := by
      rw [show A * M1 * A * M0 = (A * M1) * (A * M0) by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm, show A * M0 * (A * M1) = A * M0 * A * M1 by
        simp only [Matrix.mul_assoc]]
    rw [hcyc, trace_symm_mul_add_transpose hAMA W Δ,
      trace_symm_mul_add_transpose (linearVicregTargetMatrix_isSymm α γ hG X) W Δ,
      inner_sub_left]
    simp only [M0, Matrix.mul_assoc]; ring
  let c0 := α * ((A * M0 * A * M0).trace - 2 * (B * M0).trace + (K : ℝ))
  let c1 := 4 * α * ⟪A * W * Wᵀ * A * W - B * W, Δ⟫_ℝ
  let c2 := α * ((A * M0 * A * M2).trace + (A * M1 * A * M1).trace +
    (A * M2 * A * M0).trace - 2 * (B * M2).trace)
  let c3 := α * ((A * M1 * A * M2).trace + (A * M2 * A * M1).trace)
  let c4 := α * (A * M2 * A * M2).trace
  have hfn : (fun t : ℝ ↦ vicregQuadLoss α α γ G (X * (W + t • Δ))) =
      fun t ↦ c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3 + c4 * t ^ 4 := by
    ext t; rw [vicregQuadLoss_linear_eq_trace hα γ hG]
    have hMt : (W + t • Δ) * (W + t • Δ)ᵀ = M0 + t • M1 + t ^ 2 • M2 := by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.transpose_add, Matrix.transpose_smul,
        Matrix.smul_mul, Matrix.mul_smul, M0, M1, M2]
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hMt]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, c0, c2, c3, c4]
    dsimp only [A, B] at hc1
    linear_combination t * hc1
  rw [hfn]
  have hd : HasDerivAt (fun t : ℝ ↦ c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3 + c4 * t ^ 4)
      (0 + c1 * 1 + c2 * (2 * (0 : ℝ) ^ 1) + c3 * (3 * (0 : ℝ) ^ 2) +
        c4 * (4 * (0 : ℝ) ^ 3)) 0 :=
    ((((hasDerivAt_const 0 c0).add ((hasDerivAt_id (0 : ℝ)).const_mul c1)).add
      ((hasDerivAt_pow 2 (0 : ℝ)).const_mul c2)).add
      ((hasDerivAt_pow 3 (0 : ℝ)).const_mul c3)).add
      ((hasDerivAt_pow 4 (0 : ℝ)).const_mul c4)
  convert hd using 1; ring

/-- First-order stationarity characterization for linear VICReg (`proof:linear_vicreg`). -/
theorem vicregQuadLoss_linear_deriv_eq_zero_iff {N D K : ℕ} {α : ℝ} (hα : α ≠ 0) (γ : ℝ)
    {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm) (X : Matrix (Fin N) (Fin D) ℝ)
    (W : Matrix (Fin D) (Fin K) ℝ) :
    (∀ Δ : Matrix (Fin D) (Fin K) ℝ,
        deriv (fun t : ℝ ↦ vicregQuadLoss α α γ G (X * (W + t • Δ))) 0 = 0) ↔
      empiricalCov X * W * Wᵀ * empiricalCov X * W = linearVicregTargetMatrix α γ G X * W := by
  let R := empiricalCov X * W * Wᵀ * empiricalCov X * W - linearVicregTargetMatrix α γ G X * W
  have hdrv : ∀ Δ, deriv (fun t : ℝ ↦ vicregQuadLoss α α γ G (X * (W + t • Δ))) 0 =
      4 * α * ⟪R, Δ⟫_ℝ := fun Δ ↦ (vicregQuadLoss_linear_hasDerivAt_zero hα γ hG X W Δ).deriv
  have h4α : (4 : ℝ) * α ≠ 0 := mul_ne_zero (by norm_num) hα
  simp_rw [hdrv]
  refine ⟨fun h ↦ sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp ?_)), fun h Δ ↦ ?_⟩
  · rw [← real_inner_self_eq_norm_sq]
    exact (mul_eq_zero.mp (h R)).resolve_left h4α
  · rw [show R = 0 from sub_eq_zero.mpr h, inner_zero_left, mul_zero]

/-- Under positive-definite `A = empiricalCov X`, first-order stationarity of `W` is equivalent
to `W * Wᵀ * A * W = A⁻¹ * B * W`. -/
theorem vicregQuadLoss_linear_deriv_eq_zero_iff_posDef {N D K : ℕ} {α : ℝ} (hα : α ≠ 0) (γ : ℝ)
    {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm) {X : Matrix (Fin N) (Fin D) ℝ}
    (hA : (empiricalCov X).PosDef) (W : Matrix (Fin D) (Fin K) ℝ) :
    (∀ Δ : Matrix (Fin D) (Fin K) ℝ,
        deriv (fun t : ℝ ↦ vicregQuadLoss α α γ G (X * (W + t • Δ))) 0 = 0) ↔
      W * Wᵀ * empiricalCov X * W = (empiricalCov X)⁻¹ * linearVicregTargetMatrix α γ G X * W := by
  rw [vicregQuadLoss_linear_deriv_eq_zero_iff hα γ hG]
  have hunit := isUnit_det_of_posDef hA
  constructor
  · intro h
    calc W * Wᵀ * empiricalCov X * W
        = ((empiricalCov X)⁻¹ * empiricalCov X) * (W * Wᵀ * empiricalCov X * W) := by
          rw [Matrix.nonsing_inv_mul _ hunit, Matrix.one_mul]
      _ = (empiricalCov X)⁻¹ * (empiricalCov X * W * Wᵀ * empiricalCov X * W) := by
          simp only [Matrix.mul_assoc]
      _ = (empiricalCov X)⁻¹ * linearVicregTargetMatrix α γ G X * W := by
          rw [h, Matrix.mul_assoc]
  · intro h
    calc empiricalCov X * W * Wᵀ * empiricalCov X * W
        = empiricalCov X * (W * Wᵀ * empiricalCov X * W) := by simp only [Matrix.mul_assoc]
      _ = (empiricalCov X * (empiricalCov X)⁻¹) *
            (linearVicregTargetMatrix α γ G X * W) := by
          rw [h]; simp only [Matrix.mul_assoc]
      _ = linearVicregTargetMatrix α γ G X * W := by
          rw [Matrix.mul_nonsing_inv _ hunit, Matrix.one_mul]

/-- Full `D × D` closed-form linear VICReg parameter $W^* = A^{-1} B^{1/2}$ from
`eq:Wstar_vicreg`. -/
noncomputable def linearVicregPaperWFull {N D : ℕ} (α γ : ℝ)
    (G : Matrix (Fin N) (Fin N) ℝ) (X : Matrix (Fin N) (Fin D) ℝ) :
    Matrix (Fin D) (Fin D) ℝ :=
  (empiricalCov X)⁻¹ * CFC.sqrt (linearVicregTargetMatrix α γ G X)

theorem linearVicregPaperWFull_def {N D : ℕ} (α γ : ℝ)
    (G : Matrix (Fin N) (Fin N) ℝ) (X : Matrix (Fin N) (Fin D) ℝ) :
    linearVicregPaperWFull α γ G X =
      (empiricalCov X)⁻¹ * CFC.sqrt (linearVicregTargetMatrix α γ G X) := by rfl

/-- When `A = empiricalCov X` is `PosDef` and `B = linearVicregTargetMatrix α γ G X` is
`PosSemidef`, `linearVicregPaperWFull` satisfies `W * Wᵀ * A * W = A⁻¹ * B * W`. -/
theorem linearVicregPaperWFull_stationary {N D : ℕ} (α γ : ℝ)
    (G : Matrix (Fin N) (Fin N) ℝ) {X : Matrix (Fin N) (Fin D) ℝ}
    (hA : (empiricalCov X).PosDef) (hB : (linearVicregTargetMatrix α γ G X).PosSemidef) :
    let W := linearVicregPaperWFull α γ G X
    W * Wᵀ * empiricalCov X * W = (empiricalCov X)⁻¹ * linearVicregTargetMatrix α γ G X * W := by
  intro W
  let A := empiricalCov X; let B := linearVicregTargetMatrix α γ G X
  have hAs := isSymm_inv_of_isSymm (empiricalCov_isSymm X)
  have hunit := isUnit_det_of_posDef hA
  have hWWt : W * Wᵀ = A⁻¹ * B * A⁻¹ := by
    simp only [W, linearVicregPaperWFull_def, Matrix.transpose_mul, cfcSqrt_transpose_eq_self,
      hAs.eq, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (CFC.sqrt B),
      CFC.sqrt_mul_sqrt_self (linearVicregTargetMatrix α γ G X) hB.nonneg]
  rw [hWWt]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc A⁻¹ A W, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mul,
    ← Matrix.mul_assoc]

/-- When `A.PosDef` and `B.PosSemidef` (`G.IsSymm`, `α ≠ 0`), `linearVicregPaperWFull` has zero
directional derivative along every `Δ`. -/
theorem linearVicregPaperWFull_deriv_zero {N D : ℕ} {α : ℝ} (hα : α ≠ 0) (γ : ℝ)
    {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm) {X : Matrix (Fin N) (Fin D) ℝ}
    (hA : (empiricalCov X).PosDef) (hB : (linearVicregTargetMatrix α γ G X).PosSemidef)
    (Δ : Matrix (Fin D) (Fin D) ℝ) :
    deriv (fun t : ℝ ↦
      vicregQuadLoss α α γ G (X * (linearVicregPaperWFull α γ G X + t • Δ))) 0 = 0 :=
  (vicregQuadLoss_linear_deriv_eq_zero_iff_posDef hα γ hG hA _).mpr
    (linearVicregPaperWFull_stationary α γ G hA hB) Δ

/-- The whitened Gram matrix of `linearVicregPaperWFull` equals `linearVicregWhitenedMatrix`
when `A.PosDef` and `B.PosSemidef`. -/
theorem linearVicregPaperWFull_whitened_gram {N D : ℕ} (α γ : ℝ)
    (G : Matrix (Fin N) (Fin N) ℝ) {X : Matrix (Fin N) (Fin D) ℝ}
    (hA : (empiricalCov X).PosDef) (hB : (linearVicregTargetMatrix α γ G X).PosSemidef) :
    let W := linearVicregPaperWFull α γ G X
    CFC.sqrt (empiricalCov X) * W * Wᵀ * CFC.sqrt (empiricalCov X) =
      linearVicregWhitenedMatrix α γ G X := by
  intro W
  let A := empiricalCov X; let B := linearVicregTargetMatrix α γ G X
  have hAs := isSymm_inv_of_isSymm (empiricalCov_isSymm X)
  have hWWt : W * Wᵀ = A⁻¹ * B * A⁻¹ := by
    simp only [W, linearVicregPaperWFull_def, Matrix.transpose_mul, cfcSqrt_transpose_eq_self,
      hAs.eq, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (CFC.sqrt B),
      CFC.sqrt_mul_sqrt_self (linearVicregTargetMatrix α γ G X) hB.nonneg]
  rw [Matrix.mul_assoc _ W, hWWt, ← inv_cfcSqrt_mul_inv_cfcSqrt hA]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (CFC.sqrt A), cfcSqrt_mul_inv hA, Matrix.one_mul,
    inv_cfcSqrt_mul hA, Matrix.mul_one, ← Matrix.mul_assoc, linearVicregWhitenedMatrix_def]

/-- Exact linear VICReg loss attained by `linearVicregPaperWFull` when `K = D`, `A.PosDef`,
and `B.PosSemidef`. -/
theorem vicregQuadLoss_linearVicregPaperWFull {N D : ℕ} (hN : 0 < N) {α : ℝ} (hα : α ≠ 0) (γ : ℝ)
    {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm) {X : Matrix (Fin N) (Fin D) ℝ}
    (hA : (empiricalCov X).PosDef) (hB : (linearVicregTargetMatrix α γ G X).PosSemidef) :
    vicregQuadLoss α α γ G (X * linearVicregPaperWFull α γ G X) =
      α * ((D : ℝ) - ‖linearVicregWhitenedMatrix α γ G X‖ ^ 2) := by
  have hcomp := vicregQuadLoss_linear_eq_frobenius_completion hN hα γ hG hA
    (linearVicregPaperWFull α γ G X)
  dsimp only at hcomp; rw [hcomp]
  have hS : (CFC.sqrt (empiricalCov X) * linearVicregPaperWFull α γ G X) *
      (CFC.sqrt (empiricalCov X) * linearVicregPaperWFull α γ G X)ᵀ =
      linearVicregWhitenedMatrix α γ G X := by
    rw [Matrix.transpose_mul, cfcSqrt_transpose_eq_self]
    simpa only [Matrix.mul_assoc] using linearVicregPaperWFull_whitened_gram α γ G hA hB
  rw [hS, sub_self, norm_zero]; ring

/-- When `K = D`, `0 < α`, `A.PosDef`, and `B.PosSemidef`, `linearVicregPaperWFull` is a global
minimizer of linear VICReg over all `D × D` weight matrices `W'`. -/
theorem isGlobalMin_linearVicregPaperWFull {N D : ℕ} (hN : 0 < N) {α : ℝ} (hα : 0 < α) (γ : ℝ)
    {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm) {X : Matrix (Fin N) (Fin D) ℝ}
    (hA : (empiricalCov X).PosDef) (hB : (linearVicregTargetMatrix α γ G X).PosSemidef)
    (W' : Matrix (Fin D) (Fin D) ℝ) :
    vicregQuadLoss α α γ G (X * linearVicregPaperWFull α γ G X) ≤
      vicregQuadLoss α α γ G (X * W') := by
  rw [vicregQuadLoss_linearVicregPaperWFull hN hα.ne' γ hG hA hB]
  have hcomp := vicregQuadLoss_linear_eq_frobenius_completion hN hα.ne' γ hG hA W'
  dsimp only at hcomp; rw [hcomp]
  refine mul_le_mul_of_nonneg_left ?_ hα.le
  linarith [sq_nonneg ‖(CFC.sqrt (empiricalCov X) * W') * (CFC.sqrt (empiricalCov X) * W')ᵀ -
    linearVicregWhitenedMatrix α γ G X‖]

/-- Descending eigenvalues `λ_0 ≥ … ≥ λ_{D-1}` of `linearVicregWhitenedMatrix α γ G X`. -/
noncomputable def linearVicregWhitenedEigenvalues {N D : ℕ} (α γ : ℝ)
    {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm) (X : Matrix (Fin N) (Fin D) ℝ) :
    Fin D → ℝ :=
  LinearMap.IsSymmetric.eigenvalues
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (Matrix.isHermitian_iff_isSymm.mpr (linearVicregWhitenedMatrix_isSymm α γ hG X)))
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := D))

theorem linearVicregWhitenedEigenvalues_def {N D : ℕ} (α γ : ℝ)
    {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm) (X : Matrix (Fin N) (Fin D) ℝ) :
    linearVicregWhitenedEigenvalues α γ hG X = LinearMap.IsSymmetric.eigenvalues
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr
        (Matrix.isHermitian_iff_isSymm.mpr (linearVicregWhitenedMatrix_isSymm α γ hG X)))
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := D)) := by rfl

/-- `linearVicregWhitenedEigenvalues` agrees with `IsHermitian.eigenvalues₀`. -/
theorem linearVicregWhitenedEigenvalues_eq_eigenvalues₀ {N D : ℕ} (α γ : ℝ)
    {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm) (X : Matrix (Fin N) (Fin D) ℝ) (i : Fin D) :
    linearVicregWhitenedEigenvalues α γ hG X i =
      (Matrix.isHermitian_iff_isSymm.mpr
        (linearVicregWhitenedMatrix_isSymm α γ hG X)).eigenvalues₀
        (Fin.cast (Fintype.card_fin D).symm i) := isSymmetric_eigenvalues_cast _ _ _ i

/-- `linearVicregWhitenedEigenvalues` is sorted in descending (`Antitone`) order. -/
theorem linearVicregWhitenedEigenvalues_antitone {N D : ℕ} (α γ : ℝ)
    {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm) (X : Matrix (Fin N) (Fin D) ℝ) :
    Antitone (linearVicregWhitenedEigenvalues α γ hG X) := by
  rw [linearVicregWhitenedEigenvalues_def]; exact LinearMap.IsSymmetric.eigenvalues_antitone _ _

/-- Orthonormal basis of eigenvectors of `linearVicregWhitenedMatrix α γ G X`. -/
noncomputable def linearVicregWhitenedEigenvectorBasis {N D : ℕ} (α γ : ℝ)
    {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm) (X : Matrix (Fin N) (Fin D) ℝ) :
    OrthonormalBasis (Fin D) ℝ (EuclideanSpace ℝ (Fin D)) :=
  LinearMap.IsSymmetric.eigenvectorBasis
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (Matrix.isHermitian_iff_isSymm.mpr (linearVicregWhitenedMatrix_isSymm α γ hG X)))
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := D))

theorem linearVicregWhitenedEigenvectorBasis_def {N D : ℕ} (α γ : ℝ)
    {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm) (X : Matrix (Fin N) (Fin D) ℝ) :
    linearVicregWhitenedEigenvectorBasis α γ hG X = LinearMap.IsSymmetric.eigenvectorBasis
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr
        (Matrix.isHermitian_iff_isSymm.mpr (linearVicregWhitenedMatrix_isSymm α γ hG X)))
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := D)) := by rfl

/-- Eigenvector equation for `linearVicregWhitenedEigenvectorBasis`. -/
theorem linearVicregWhitenedMatrix_mulVec_eigenvectorBasis {N D : ℕ} (α γ : ℝ)
    {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm) (X : Matrix (Fin N) (Fin D) ℝ) (i : Fin D) :
    linearVicregWhitenedMatrix α γ G X *ᵥ
        (linearVicregWhitenedEigenvectorBasis α γ hG X i).ofLp =
      linearVicregWhitenedEigenvalues α γ hG X i •
        (linearVicregWhitenedEigenvectorBasis α γ hG X i).ofLp :=
  congrArg WithLp.ofLp ((Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (Matrix.isHermitian_iff_isSymm.mpr
      (linearVicregWhitenedMatrix_isSymm α γ hG X))).apply_eigenvectorBasis
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := D)) i)

private theorem linearVicregWhitenedEigenvectorBasis_dotProduct {N D : ℕ} (α γ : ℝ)
    {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm) (X : Matrix (Fin N) (Fin D) ℝ) (i j : Fin D) :
    dotProduct (linearVicregWhitenedEigenvectorBasis α γ hG X i).ofLp
      (linearVicregWhitenedEigenvectorBasis α γ hG X j).ofLp = if i = j then 1 else 0 := by
  have h := orthonormal_iff_ite.mp
    (linearVicregWhitenedEigenvectorBasis α γ hG X).orthonormal i j
  rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at h

/-- Linear VICReg `D × K` weight matrix built from a `K`-subset `emb` of whitened eigenpairs
of `C = linearVicregWhitenedMatrix α γ G X` with `max 0` clamping, left-multiplied by
`A^{-1/2}`. -/
noncomputable def linearVicregSubspaceW {N D K : ℕ} (α γ : ℝ)
    {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm) (X : Matrix (Fin N) (Fin D) ℝ)
    (emb : Fin K ↪ Fin D) : Matrix (Fin D) (Fin K) ℝ :=
  (CFC.sqrt (empiricalCov X))⁻¹ *
    Matrix.of fun i k ↦ Real.sqrt (max 0 (linearVicregWhitenedEigenvalues α γ hG X (emb k))) *
      (linearVicregWhitenedEigenvectorBasis α γ hG X (emb k)).ofLp i

theorem linearVicregSubspaceW_def {N D K : ℕ} (α γ : ℝ)
    {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm) (X : Matrix (Fin N) (Fin D) ℝ)
    (emb : Fin K ↪ Fin D) :
    linearVicregSubspaceW α γ hG X emb = (CFC.sqrt (empiricalCov X))⁻¹ *
      Matrix.of fun i k ↦ Real.sqrt (max 0 (linearVicregWhitenedEigenvalues α γ hG X (emb k))) *
        (linearVicregWhitenedEigenvectorBasis α γ hG X (emb k)).ofLp i := by rfl

/-- Closed-form global optimal `D × K` linear VICReg weights (`K ≤ D`) formed from the top `K`
eigenpairs of `linearVicregWhitenedMatrix α γ G X` with positive-part clamping. -/
noncomputable def linearVicregOptimalW {N D K : ℕ} (α γ : ℝ)
    {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm) (X : Matrix (Fin N) (Fin D) ℝ)
    (hK : K ≤ D) : Matrix (Fin D) (Fin K) ℝ :=
  linearVicregSubspaceW α γ hG X (Fin.castLEEmb hK)

theorem linearVicregOptimalW_def {N D K : ℕ} (α γ : ℝ)
    {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm) (X : Matrix (Fin N) (Fin D) ℝ)
    (hK : K ≤ D) :
    linearVicregOptimalW α γ hG X hK =
      linearVicregSubspaceW α γ hG X (Fin.castLEEmb hK) := by rfl

private theorem cfcSqrt_mul_linearVicregSubspaceW {N D K : ℕ} (α γ : ℝ)
    {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm) {X : Matrix (Fin N) (Fin D) ℝ}
    (hA : (empiricalCov X).PosDef) (emb : Fin K ↪ Fin D) :
    CFC.sqrt (empiricalCov X) * linearVicregSubspaceW α γ hG X emb =
      Matrix.of fun i k ↦
        Real.sqrt (max 0 (linearVicregWhitenedEigenvalues α γ hG X (emb k))) *
          (linearVicregWhitenedEigenvectorBasis α γ hG X (emb k)).ofLp i := by
  simp only [linearVicregSubspaceW_def, ← Matrix.mul_assoc, cfcSqrt_mul_inv hA, Matrix.one_mul]

private theorem whitened_subspace_gram {N D K : ℕ} (α γ : ℝ) {G : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.IsSymm) {X : Matrix (Fin N) (Fin D) ℝ} (hA : (empiricalCov X).PosDef)
    (emb : Fin K ↪ Fin D) :
    let V := CFC.sqrt (empiricalCov X) * linearVicregSubspaceW α γ hG X emb
    Vᵀ * V = Matrix.diagonal fun k ↦ max 0 (linearVicregWhitenedEigenvalues α γ hG X (emb k)) := by
  intro V
  rw [show V = _ from cfcSqrt_mul_linearVicregSubspaceW α γ hG hA emb]
  ext j k
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.diagonal_apply]
  have hsum : ∑ i : Fin D,
      Real.sqrt (max 0 (linearVicregWhitenedEigenvalues α γ hG X (emb j))) *
        (linearVicregWhitenedEigenvectorBasis α γ hG X (emb j)).ofLp i *
        (Real.sqrt (max 0 (linearVicregWhitenedEigenvalues α γ hG X (emb k))) *
          (linearVicregWhitenedEigenvectorBasis α γ hG X (emb k)).ofLp i) =
      Real.sqrt (max 0 (linearVicregWhitenedEigenvalues α γ hG X (emb j))) *
        Real.sqrt (max 0 (linearVicregWhitenedEigenvalues α γ hG X (emb k))) *
        dotProduct (linearVicregWhitenedEigenvectorBasis α γ hG X (emb j)).ofLp
          (linearVicregWhitenedEigenvectorBasis α γ hG X (emb k)).ofLp := by
    simp only [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum, linearVicregWhitenedEigenvectorBasis_dotProduct]; simp only [emb.injective.eq_iff]
  split_ifs with hjk
  · subst hjk; rw [mul_one, Real.mul_self_sqrt (le_max_left _ _)]
  · ring

private theorem whitened_mul_subspace {N D K : ℕ} (α γ : ℝ) {G : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.IsSymm) {X : Matrix (Fin N) (Fin D) ℝ} (hA : (empiricalCov X).PosDef)
    (emb : Fin K ↪ Fin D) :
    let V := CFC.sqrt (empiricalCov X) * linearVicregSubspaceW α γ hG X emb
    linearVicregWhitenedMatrix α γ G X * V =
      V * Matrix.diagonal (fun k ↦ linearVicregWhitenedEigenvalues α γ hG X (emb k)) := by
  intro V
  rw [show V = _ from cfcSqrt_mul_linearVicregSubspaceW α γ hG hA emb]
  ext i k; rw [Matrix.mul_diagonal]
  have hcol := congrFun (linearVicregWhitenedMatrix_mulVec_eigenvectorBasis α γ hG X (emb k)) i
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hcol
  simp only [Matrix.mul_apply, Matrix.of_apply]
  calc ∑ j : Fin D, linearVicregWhitenedMatrix α γ G X i j *
        (Real.sqrt (max 0 (linearVicregWhitenedEigenvalues α γ hG X (emb k))) *
          (linearVicregWhitenedEigenvectorBasis α γ hG X (emb k)).ofLp j)
      = Real.sqrt (max 0 (linearVicregWhitenedEigenvalues α γ hG X (emb k))) *
          ∑ j : Fin D, linearVicregWhitenedMatrix α γ G X i j *
            (linearVicregWhitenedEigenvectorBasis α γ hG X (emb k)).ofLp j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = _ := by rw [hcol]; ring

/-- Exact linear VICReg loss achieved by any `K`-subset `linearVicregSubspaceW`. -/
theorem vicregQuadLoss_linearVicregSubspaceW {N D K : ℕ} (hN : 0 < N) {α : ℝ} (hα : α ≠ 0)
    (γ : ℝ) {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm) {X : Matrix (Fin N) (Fin D) ℝ}
    (hA : (empiricalCov X).PosDef) (emb : Fin K ↪ Fin D) :
    vicregQuadLoss α α γ G (X * linearVicregSubspaceW α γ hG X emb) =
      α * ((K : ℝ) -
        ∑ k : Fin K, max 0 (linearVicregWhitenedEigenvalues α γ hG X (emb k)) ^ 2) := by
  let V := CFC.sqrt (empiricalCov X) * linearVicregSubspaceW α γ hG X emb
  let S := V * Vᵀ; let C := linearVicregWhitenedMatrix α γ G X
  have hVtV := whitened_subspace_gram α γ hG hA emb
  dsimp only at hVtV
  have hSS : (S * S).trace =
      ∑ k : Fin K, max 0 (linearVicregWhitenedEigenvalues α γ hG X (emb k)) ^ 2 := by
    have htr : (S * S).trace = ((Vᵀ * V) * (Vᵀ * V)).trace := by
      calc (S * S).trace = ((V * Vᵀ) * (V * Vᵀ)).trace := rfl
        _ = (V * (Vᵀ * (V * Vᵀ))).trace := by rw [Matrix.mul_assoc]
        _ = ((Vᵀ * (V * Vᵀ)) * V).trace := Matrix.trace_mul_comm V _
        _ = ((Vᵀ * V) * (Vᵀ * V)).trace := by simp only [Matrix.mul_assoc]
    rw [htr, hVtV, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hCS : (C * S).trace =
      ∑ k : Fin K, max 0 (linearVicregWhitenedEigenvalues α γ hG X (emb k)) ^ 2 := by
    have hCV : C * V = V * Matrix.diagonal
        (fun k ↦ linearVicregWhitenedEigenvalues α γ hG X (emb k)) :=
      whitened_mul_subspace α γ hG hA emb
    have htr : (C * S).trace = ((Vᵀ * V) * Matrix.diagonal
        (fun k ↦ linearVicregWhitenedEigenvalues α γ hG X (emb k))).trace := by
      calc (C * S).trace = ((C * V) * Vᵀ).trace := by rw [← Matrix.mul_assoc]
        _ = (Vᵀ * (C * V)).trace := Matrix.trace_mul_comm _ _
        _ = (Vᵀ * (V * Matrix.diagonal
              (fun k ↦ linearVicregWhitenedEigenvalues α γ hG X (emb k)))).trace := by rw [hCV]
        _ = ((Vᵀ * V) * Matrix.diagonal
              (fun k ↦ linearVicregWhitenedEigenvalues α γ hG X (emb k))).trace := by
            rw [← Matrix.mul_assoc Vᵀ V]
    rw [htr, hVtV, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rcases le_total (linearVicregWhitenedEigenvalues α γ hG X (emb k)) 0 with hle | hge
    · simp [max_eq_left hle]
    · simp [max_eq_right hge, sq]
  have hcomp := vicregQuadLoss_linear_eq_frobenius_completion hN hα γ hG hA
    (linearVicregSubspaceW α γ hG X emb)
  dsimp only at hcomp; rw [hcomp]
  change α * (‖S - C‖ ^ 2 - ‖C‖ ^ 2 + (K : ℝ)) = _
  have hSt : S.IsSymm := by simp [S, Matrix.IsSymm, Matrix.transpose_mul]
  rw [frobenius_sub_symm_sq hSt (linearVicregWhitenedMatrix_isSymm α γ hG X), hSS, hCS]; ring

/-- Every `K`-subset weight `linearVicregSubspaceW` solves the linear VICReg stationarity
equation when `A.PosDef`. -/
theorem linearVicregSubspaceW_stationary {N D K : ℕ} (α γ : ℝ) {G : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.IsSymm) {X : Matrix (Fin N) (Fin D) ℝ} (hA : (empiricalCov X).PosDef)
    (emb : Fin K ↪ Fin D) :
    let W := linearVicregSubspaceW α γ hG X emb
    W * Wᵀ * empiricalCov X * W = (empiricalCov X)⁻¹ * linearVicregTargetMatrix α γ G X * W := by
  intro W
  let A := empiricalCov X; let B := linearVicregTargetMatrix α γ G X
  let V := CFC.sqrt A * W; let C := linearVicregWhitenedMatrix α γ G X
  have hAsq : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hV_eq : V * (Vᵀ * V) = C * V := by
    have hGram : Vᵀ * V =
        Matrix.diagonal fun k ↦ max 0 (linearVicregWhitenedEigenvalues α γ hG X (emb k)) :=
      whitened_subspace_gram α γ hG hA emb
    have hCV : C * V = V * Matrix.diagonal
        (fun k ↦ linearVicregWhitenedEigenvalues α γ hG X (emb k)) :=
      whitened_mul_subspace α γ hG hA emb
    have hV : V = Matrix.of fun i k ↦
        Real.sqrt (max 0 (linearVicregWhitenedEigenvalues α γ hG X (emb k))) *
          (linearVicregWhitenedEigenvectorBasis α γ hG X (emb k)).ofLp i :=
      cfcSqrt_mul_linearVicregSubspaceW α γ hG hA emb
    rw [hGram, hCV, hV]
    ext i k; rw [Matrix.mul_diagonal, Matrix.mul_diagonal]
    simp only [Matrix.of_apply]
    rcases le_total (linearVicregWhitenedEigenvalues α γ hG X (emb k)) 0 with hle | hge
    · simp [max_eq_left hle]
    · simp [max_eq_right hge]
  have hL : (CFC.sqrt A)⁻¹ * (V * (Vᵀ * V)) = W * Wᵀ * A * W := by
    simp only [V, Matrix.transpose_mul, cfcSqrt_transpose_eq_self, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (CFC.sqrt A)⁻¹ (CFC.sqrt A), inv_cfcSqrt_mul hA, Matrix.one_mul,
      ← Matrix.mul_assoc (CFC.sqrt A) (CFC.sqrt A), hAsq]
  have hR : (CFC.sqrt A)⁻¹ * (C * V) = A⁻¹ * B * W := by
    simp only [V, C, linearVicregWhitenedMatrix_def, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (CFC.sqrt A)⁻¹ (CFC.sqrt A), inv_cfcSqrt_mul hA, Matrix.one_mul,
      ← Matrix.mul_assoc (CFC.sqrt A)⁻¹ (CFC.sqrt A)⁻¹, inv_cfcSqrt_mul_inv_cfcSqrt hA]
  rw [← hL, ← hR, hV_eq]

/-- Global Hoffman–Wielandt lower bound on linear VICReg loss over all
`W' : Matrix (Fin D) (Fin K) ℝ` for `K ≤ D` and `(empiricalCov X).PosDef`. -/
theorem vicregQuadLoss_linear_ge_optimal_value {N D K : ℕ} (hN : 0 < N) {α : ℝ} (hα : 0 < α)
    (γ : ℝ) {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm) {X : Matrix (Fin N) (Fin D) ℝ}
    (hA : (empiricalCov X).PosDef) (hK : K ≤ D) (W' : Matrix (Fin D) (Fin K) ℝ) :
    α * ((K : ℝ) - ∑ k : Fin K,
      max 0 (linearVicregWhitenedEigenvalues α γ hG X (Fin.castLE hK k)) ^ 2) ≤
      vicregQuadLoss α α γ G (X * W') := by
  let V : Matrix (Fin D) (Fin K) ℝ := CFC.sqrt (empiricalCov X) * W'
  let S : Matrix (Fin D) (Fin D) ℝ := V * Vᵀ
  let C : Matrix (Fin D) (Fin D) ℝ := linearVicregWhitenedMatrix α γ G X
  have hS : S.PosSemidef := by
    have hct : Vᵀᴴ = V := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
    simpa only [S, hct] using Matrix.posSemidef_conjTranspose_mul_self Vᵀ
  have hC : C.IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (linearVicregWhitenedMatrix_isSymm α γ hG X)
  have hHW := hS.isHermitian.sum_sq_eigenvalues₀_sub_le_frobenius_norm_sub_sq hC
  let e : Fin D ≃ Fin (Fintype.card (Fin D)) :=
    (Fin.castOrderIso (Fintype.card_fin D).symm).toEquiv
  have hHW' : ∑ i : Fin D,
      (hS.isHermitian.eigenvalues₀ (e i) - linearVicregWhitenedEigenvalues α γ hG X i) ^ 2 ≤
      ‖S - C‖ ^ 2 := by
    have hsum : ∑ i : Fin D,
        (hS.isHermitian.eigenvalues₀ (e i) - linearVicregWhitenedEigenvalues α γ hG X i) ^ 2 =
        ∑ j : Fin (Fintype.card (Fin D)),
          (hS.isHermitian.eigenvalues₀ j - hC.eigenvalues₀ j) ^ 2 := by
      simp_rw [linearVicregWhitenedEigenvalues_eq_eigenvalues₀]
      exact Equiv.sum_comp e fun j ↦ (hS.isHermitian.eigenvalues₀ j - hC.eigenvalues₀ j) ^ 2
    rwa [hsum]
  have hnormC : ‖C‖ ^ 2 = ∑ i : Fin D, linearVicregWhitenedEigenvalues α γ hG X i ^ 2 := by
    have hCt : Cᵀ = C := linearVicregWhitenedMatrix_isSymm α γ hG X
    rw [frobenius_norm_sq_eq_trace_transpose_mul, hCt, ← sq]
    have htr := hC.trace_pow_eq_sum_eigenvalues_pow 2
    simp only [RCLike.ofReal_real_eq_id, id_eq] at htr; rw [htr]
    let f : Fin (Fintype.card (Fin D)) ≃ Fin D := Fintype.equivOfCardEq (Fintype.card_fin _)
    rw [show ∑ j : Fin D, hC.eigenvalues j ^ 2 =
      ∑ j : Fin (Fintype.card (Fin D)), hC.eigenvalues₀ j ^ 2 from
      Equiv.sum_comp f.symm fun j ↦ hC.eigenvalues₀ j ^ 2]
    simp_rw [linearVicregWhitenedEigenvalues_eq_eigenvalues₀]
    exact (Equiv.sum_comp e fun j ↦ hC.eigenvalues₀ j ^ 2).symm
  have hrankS : S.rank ≤ K := by
    calc S.rank ≤ V.rank := Matrix.rank_mul_le_left V Vᵀ
      _ ≤ Fintype.card (Fin K) := Matrix.rank_le_card_width V
      _ = K := Fintype.card_fin K
  have hterm : ∀ i : Fin D,
      (if i.1 < K then -(max 0 (linearVicregWhitenedEigenvalues α γ hG X i) ^ 2) else 0) ≤
        (hS.isHermitian.eigenvalues₀ (e i) - linearVicregWhitenedEigenvalues α γ hG X i) ^ 2 -
          linearVicregWhitenedEigenvalues α γ hG X i ^ 2 := by
    intro i; split_ifs with hi
    · have hμnn : 0 ≤ hS.isHermitian.eigenvalues₀ (e i) := hS.eigenvalues₀_nonneg (e i)
      rcases le_total (linearVicregWhitenedEigenvalues α γ hG X i) 0 with hle | hge
      · rw [max_eq_left hle]; nlinarith
      · rw [max_eq_right hge]
        nlinarith [sq_nonneg
          (hS.isHermitian.eigenvalues₀ (e i) - linearVicregWhitenedEigenvalues α γ hG X i)]
    · rw [hS.eigenvalues₀_eq_zero_of_rank_le hrankS (e i) (Nat.le_of_not_lt hi)]
      ring_nf; exact le_rfl
  have hsum_term :
      -∑ k : Fin K, max 0 (linearVicregWhitenedEigenvalues α γ hG X (Fin.castLE hK k)) ^ 2 =
        ∑ i : Fin D, (if i.1 < K then
          -(max 0 (linearVicregWhitenedEigenvalues α γ hG X i) ^ 2) else 0) := by
    rw [← Finset.sum_neg_distrib, ← sum_filter_lt_eq_sum_castLE hK
      (fun i ↦ -(max 0 (linearVicregWhitenedEigenvalues α γ hG X i) ^ 2))]
    symm; rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin D ↦ i.1 < K)]
    have hz : ∑ i ∈ Finset.univ.filter (fun i : Fin D ↦ ¬ i.1 < K),
        (if i.1 < K then -(max 0 (linearVicregWhitenedEigenvalues α γ hG X i) ^ 2) else 0) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
    rw [hz, add_zero]
    exact Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
  have hcomp := vicregQuadLoss_linear_eq_frobenius_completion hN hα.ne' γ hG hA W'
  dsimp only at hcomp; rw [hcomp]
  change _ ≤ α * (‖S - C‖ ^ 2 - ‖C‖ ^ 2 + (K : ℝ))
  refine mul_le_mul_of_nonneg_left ?_ hα.le
  have hbound := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
  rw [← hsum_term, Finset.sum_sub_distrib] at hbound
  linarith [hHW', hnormC]

/-- Exact linear VICReg loss attained at `linearVicregOptimalW`. -/
theorem vicregQuadLoss_linearVicregOptimalW {N D K : ℕ} (hN : 0 < N) {α : ℝ} (hα : α ≠ 0)
    (γ : ℝ) {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm) {X : Matrix (Fin N) (Fin D) ℝ}
    (hA : (empiricalCov X).PosDef) (hK : K ≤ D) :
    vicregQuadLoss α α γ G (X * linearVicregOptimalW α γ hG X hK) =
      α * ((K : ℝ) - ∑ k : Fin K,
        max 0 (linearVicregWhitenedEigenvalues α γ hG X (Fin.castLE hK k)) ^ 2) :=
  vicregQuadLoss_linearVicregSubspaceW hN hα γ hG hA (Fin.castLEEmb hK)

/-- `linearVicregOptimalW` is a global minimizer of linear VICReg over all `D × K` weight
matrices `W'` when `K ≤ D`, `0 < α`, and `(empiricalCov X).PosDef`. -/
theorem isGlobalMin_linearVicregOptimalW {N D K : ℕ} (hN : 0 < N) {α : ℝ} (hα : 0 < α) (γ : ℝ)
    {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm) {X : Matrix (Fin N) (Fin D) ℝ}
    (hA : (empiricalCov X).PosDef) (hK : K ≤ D) (W' : Matrix (Fin D) (Fin K) ℝ) :
    vicregQuadLoss α α γ G (X * linearVicregOptimalW α γ hG X hK) ≤
      vicregQuadLoss α α γ G (X * W') := by
  rw [vicregQuadLoss_linearVicregOptimalW hN hα.ne' γ hG hA hK]
  exact vicregQuadLoss_linear_ge_optimal_value hN hα γ hG hA hK W'

/-! ### 1b. Genuine-Carrier Counterexamples for `proof:linear_vicreg` -/

/-- Genuine-carrier counterexample (`N = 4, D = 2, K = 1`): `A = empiricalCov X = 1` (`PosDef`)
and `B = diag(1/4, 1)` (`PosSemidef`). Selecting the first column of `A⁻¹ √B` is stationary
(`deriv = 0` everywhere) yet yields strictly higher loss `15 / 16 > 0` than the second column. -/
theorem linearVicregPaperW_k_lt_d_counterexample :
    let X : Matrix (Fin 4) (Fin 2) ℝ := !![1, 1; 1, -1; -1, 1; -1, -1]
    let G : Matrix (Fin 4) (Fin 4) ℝ := !![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0]
    let W0 : Matrix (Fin 2) (Fin 1) ℝ :=
      Matrix.of fun i (_ : Fin 1) ↦ linearVicregPaperWFull 1 (3 / 8) G X i 0
    let W1 : Matrix (Fin 2) (Fin 1) ℝ :=
      Matrix.of fun i (_ : Fin 1) ↦ linearVicregPaperWFull 1 (3 / 8) G X i 1
    G.IsSymm ∧ (∀ i j : Fin 4, G i j = 0 ∨ G i j = 1) ∧ (∀ i : Fin 4, G i i = 0) ∧
      IsColumnCentered X ∧ (empiricalCov X).PosDef ∧
      (linearVicregTargetMatrix 1 (3 / 8) G X).PosSemidef ∧
      (∀ Δ : Matrix (Fin 2) (Fin 1) ℝ,
        deriv (fun t : ℝ ↦ vicregQuadLoss 1 1 (3 / 8) G (X * (W0 + t • Δ))) 0 = 0) ∧
      vicregQuadLoss 1 1 (3 / 8) G (X * W0) = 15 / 16 ∧
      vicregQuadLoss 1 1 (3 / 8) G (X * W1) = 0 ∧
      vicregQuadLoss 1 1 (3 / 8) G (X * W1) < vicregQuadLoss 1 1 (3 / 8) G (X * W0) := by
  intro X G W0 W1
  have hG : G.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hcent : IsColumnCentered X := by
    rw [isColumnCentered_iff]; intro k; fin_cases k <;> simp [X, Fin.sum_univ_four]
  have hA_eq : empiricalCov X = 1 := by
    rw [empiricalCov_def, Matrix.mul_assoc, centeringMatrix_mul_eq_self_of_isColumnCentered hcent]
    ext i j; fin_cases i <;> fin_cases j <;> simp [X, Matrix.mul_apply, Fin.sum_univ_four] <;>
      norm_num
  have hA : (empiricalCov X).PosDef := by rw [hA_eq]; exact Matrix.PosDef.one
  have hB_eq : linearVicregTargetMatrix 1 (3 / 8) G X = !![1 / 4, 0; 0, 1] := by
    rw [linearVicregTargetMatrix_def, hA_eq]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [X, G, graphLaplacian_def, degreeMatrix_def, degreeVec_apply, Matrix.mul_apply,
        Fin.sum_univ_four]; norm_num
  let R : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 0; 0, 1]
  have hR_psd : R.PosSemidef := by
    have h1 : (!![(1 / 2 : ℝ), 0; 0, 1]).PosSemidef := by
      rw [show !![(1 / 2 : ℝ), 0; 0, 1] = Matrix.diagonal ![1 / 2, 1] by
        ext i j; fin_cases i <;> fin_cases j <;> simp]
      exact Matrix.PosSemidef.diagonal (fun i ↦ by fin_cases i <;> norm_num)
    exact h1
  have hB : (linearVicregTargetMatrix 1 (3 / 8) G X).PosSemidef := by
    rw [hB_eq, show !![(1 / 4 : ℝ), 0; 0, 1] = Matrix.diagonal ![1 / 4, 1] by
      ext i j; fin_cases i <;> fin_cases j <;> simp]
    exact Matrix.PosSemidef.diagonal (fun i ↦ by fin_cases i <;> norm_num)
  have hsqrtB : CFC.sqrt (linearVicregTargetMatrix 1 (3 / 8) G X) = R := by
    rw [CFC.sqrt_eq_iff _ _ hB.nonneg hR_psd.nonneg, hB_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [R, Matrix.of_apply]; norm_num
  have hWfull : linearVicregPaperWFull 1 (3 / 8) G X = R := by
    rw [linearVicregPaperWFull_def, hA_eq, inv_one, Matrix.one_mul, hsqrtB]
  have hW0_eq : W0 = !![1 / 2; 0] := by
    ext i k; fin_cases i <;> fin_cases k <;> simp [W0, hWfull, R]
  have hW1_eq : W1 = !![0; 1] := by
    ext i k; fin_cases i <;> fin_cases k <;> simp [W1, hWfull, R]
  have hW0sq : W0 * W0ᵀ = !![1 / 4, 0; 0, 0] := by
    rw [hW0_eq]; ext i j; rw [Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;> simp; norm_num
  have hW1sq : W1 * W1ᵀ = !![0, 0; 0, 1] := by
    rw [hW1_eq]; ext i j; rw [Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;> simp
  have hloss0 : vicregQuadLoss 1 1 (3 / 8) G (X * W0) = 15 / 16 := by
    rw [vicregQuadLoss_linear_eq_trace one_ne_zero (3 / 8) hG, hA_eq, hB_eq, hW0sq,
      Matrix.one_mul, Matrix.mul_one]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hloss1 : vicregQuadLoss 1 1 (3 / 8) G (X * W1) = 0 := by
    rw [vicregQuadLoss_linear_eq_trace one_ne_zero (3 / 8) hG, hA_eq, hB_eq, hW1sq,
      Matrix.one_mul, Matrix.mul_one]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  refine ⟨hG, fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [G],
    fun i ↦ by fin_cases i <;> simp [G], hcent, hA, hB, ?_, hloss0, hloss1, by linarith⟩
  rw [vicregQuadLoss_linear_deriv_eq_zero_iff one_ne_zero (3 / 8) hG, hA_eq, hB_eq,
    Matrix.one_mul, Matrix.mul_one, hW0sq, hW0_eq]
  ext i k; rw [Matrix.mul_apply, Matrix.mul_apply]
  fin_cases i <;> fin_cases k <;> simp

/-- Genuine-carrier counterexample (`N = 4, D = 2, K = 2`, `α = 1, γ = 1`): `B` has eigenvalue `-1`,
so no real square root `Mᵀ * M = B` exists and `linearVicregPaperWFull` collapses to `0` with
strictly suboptimal loss `2 > 1`. -/
theorem linearVicregTargetMatrix_not_posSemidef_counterexample :
    let X : Matrix (Fin 4) (Fin 2) ℝ := !![1, 1; 1, -1; -1, 1; -1, -1]
    let G : Matrix (Fin 4) (Fin 4) ℝ := !![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0]
    let B := linearVicregTargetMatrix 1 1 G X
    let W_opt : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 0, 1]
    G.IsSymm ∧ (∀ i j : Fin 4, G i j = 0 ∨ G i j = 1) ∧ (∀ i : Fin 4, G i i = 0) ∧
      IsColumnCentered X ∧ (empiricalCov X).PosDef ∧ ¬ B.PosSemidef ∧
      (¬ ∃ M : Matrix (Fin 2) (Fin 2) ℝ, Mᵀ * M = B) ∧
      linearVicregPaperWFull 1 1 G X = 0 ∧
      vicregQuadLoss 1 1 1 G (X * W_opt) <
        vicregQuadLoss 1 1 1 G (X * linearVicregPaperWFull 1 1 G X) := by
  intro X G B W_opt
  have hG : G.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hcent : IsColumnCentered X := by
    rw [isColumnCentered_iff]; intro k; fin_cases k <;> simp [X, Fin.sum_univ_four]
  have hA_eq : empiricalCov X = 1 := by
    rw [empiricalCov_def, Matrix.mul_assoc, centeringMatrix_mul_eq_self_of_isColumnCentered hcent]
    ext i j; fin_cases i <;> fin_cases j <;> simp [X, Matrix.mul_apply, Fin.sum_univ_four] <;>
      norm_num
  have hA : (empiricalCov X).PosDef := by rw [hA_eq]; exact Matrix.PosDef.one
  have hB_eq : B = !![-1, 0; 0, 1] := by
    rw [show B = linearVicregTargetMatrix 1 1 G X from rfl, linearVicregTargetMatrix_def, hA_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [X, G, graphLaplacian_def, degreeMatrix_def, degreeVec_apply, Matrix.mul_apply,
        Fin.sum_univ_four]; norm_num
  have hnot_psd : ¬ B.PosSemidef := fun h ↦ by
    have h0 := h.dotProduct_mulVec_nonneg ![1, 0]
    rw [hB_eq] at h0; simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two] at h0; linarith
  have hnot_sq : ¬ ∃ M : Matrix (Fin 2) (Fin 2) ℝ, Mᵀ * M = B := by
    rintro ⟨M, hM⟩
    have h00 := congrFun (congrFun hM 0) 0
    rw [hB_eq] at h00
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero] at h00
    nlinarith [sq_nonneg (M 0 0), sq_nonneg (M 1 0)]
  have hW0 : linearVicregPaperWFull 1 1 G X = 0 := by
    rw [linearVicregPaperWFull_def, CFC.sqrt_of_not_nonneg (fun h ↦ hnot_psd h.posSemidef),
      Matrix.mul_zero]
  have hWopt_sq : W_opt * W_optᵀ = !![0, 0; 0, 1] := by
    ext i j; rw [Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;> simp [W_opt]
  have hloss_opt : vicregQuadLoss 1 1 1 G (X * W_opt) = 1 := by
    rw [vicregQuadLoss_linear_eq_trace one_ne_zero 1 hG, hA_eq]
    rw [show linearVicregTargetMatrix 1 1 G X = B from rfl, hB_eq, hWopt_sq,
      Matrix.one_mul, Matrix.mul_one]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hloss_zero : vicregQuadLoss 1 1 1 G (X * linearVicregPaperWFull 1 1 G X) = 2 := by
    rw [hW0, vicregQuadLoss_linear_eq_trace one_ne_zero 1 hG, hA_eq]
    simp [Matrix.trace]
  exact ⟨hG, fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [G],
    fun i ↦ by fin_cases i <;> simp [G], hcent, hA, hnot_psd, hnot_sq, hW0,
    by rw [hloss_opt, hloss_zero]; norm_num⟩

/-- Genuine-carrier counterexample (`N = 4, D = 2, K = 1`, `α = 1, γ = 1 / 2`) with non-commuting
`(A, B)`: `A = diag(1, 49)` is `PosDef`, `B = !![1/2, -7/2; -7/2, 49/2]` is `PosSemidef`,
`A * B ≠ B * A`, and the first column of `A⁻¹ √B` is NOT even stationary. -/
theorem linearVicregPaperW_noncommuting_not_stationary_counterexample :
    let X : Matrix (Fin 4) (Fin 2) ℝ := !![1, 7; 1, -7; -1, 7; -1, -7]
    let G : Matrix (Fin 4) (Fin 4) ℝ := !![0, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0; 1, 0, 0, 0]
    let A := empiricalCov X; let B := linearVicregTargetMatrix 1 (1 / 2) G X
    let W0 : Matrix (Fin 2) (Fin 1) ℝ :=
      Matrix.of fun i (_ : Fin 1) ↦ linearVicregPaperWFull 1 (1 / 2) G X i 0
    G.IsSymm ∧ (∀ i j : Fin 4, G i j = 0 ∨ G i j = 1) ∧ (∀ i : Fin 4, G i i = 0) ∧
      IsColumnCentered X ∧ A.PosDef ∧ B.PosSemidef ∧ A * B ≠ B * A ∧
      W0 * W0ᵀ * A * W0 ≠ A⁻¹ * B * W0 ∧
      ∃ Δ : Matrix (Fin 2) (Fin 1) ℝ,
        deriv (fun t : ℝ ↦ vicregQuadLoss 1 1 (1 / 2) G (X * (W0 + t • Δ))) 0 ≠ 0 := by
  intro X G A B W0
  have hG : G.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hcent : IsColumnCentered X := by
    rw [isColumnCentered_iff]; intro k; fin_cases k <;> simp [X, Fin.sum_univ_four]
  have hA_eq : A = Matrix.diagonal ![1, 49] := by
    change empiricalCov X = _
    rw [empiricalCov_def, Matrix.mul_assoc, centeringMatrix_mul_eq_self_of_isColumnCentered hcent]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [X, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  have hA : A.PosDef := by
    rw [hA_eq]; exact Matrix.PosDef.diagonal (fun i ↦ by fin_cases i <;> norm_num)
  have hB_eq : B = !![1 / 2, -7 / 2; -7 / 2, 49 / 2] := by
    change linearVicregTargetMatrix 1 (1 / 2) G X = _
    rw [linearVicregTargetMatrix_def, show empiricalCov X = A from rfl, hA_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [X, G, graphLaplacian_def, degreeMatrix_def, degreeVec_apply, Matrix.mul_apply,
        Fin.sum_univ_four] <;> norm_num
  let R : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 10, -7 / 10; -7 / 10, 49 / 10]
  have hR_psd : R.PosSemidef := by
    have hvec : R = (1 / 10 : ℝ) • Matrix.vecMulVec ![1, -7] ![1, -7] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [R, Matrix.vecMulVec] <;> norm_num
    rw [hvec]; exact (posSemidef_vecMulVec_real ![1, -7]).smul (by norm_num)
  have hB : B.PosSemidef := by
    have hvec : B = (1 / 2 : ℝ) • Matrix.vecMulVec ![1, -7] ![1, -7] := by
      rw [hB_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.vecMulVec] <;> norm_num
    rw [hvec]; exact (posSemidef_vecMulVec_real ![1, -7]).smul (by norm_num)
  have hsqrtB : CFC.sqrt B = R := by
    rw [CFC.sqrt_eq_iff _ _ hB.nonneg hR_psd.nonneg, hB_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [R, Matrix.of_apply] <;> norm_num
  have hAinv : A⁻¹ = Matrix.diagonal ![1, 1 / 49] := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hA_eq]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hW0_eq : W0 = !![1 / 10; -1 / 70] := by
    ext i k; fin_cases i <;> fin_cases k
    · simp only [W0, Matrix.of_apply, linearVicregPaperWFull_def, show empiricalCov X = A from rfl,
        show linearVicregTargetMatrix 1 (1 / 2) G X = B from rfl, hAinv, hsqrtB, Matrix.mul_apply,
        Fin.sum_univ_two, R]; norm_num
    · simp only [W0, Matrix.of_apply, linearVicregPaperWFull_def, show empiricalCov X = A from rfl,
        show linearVicregTargetMatrix 1 (1 / 2) G X = B from rfl, hAinv, hsqrtB, Matrix.mul_apply,
        Fin.sum_univ_two, R]; norm_num
  have hcomm : A * B ≠ B * A := fun h ↦ by
    have h01 := congrFun (congrFun h 0) 1
    rw [hA_eq, hB_eq] at h01
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h01
  have hW0sq : W0 * W0ᵀ = !![1 / 100, -1 / 700; -1 / 700, 1 / 4900] := by
    rw [hW0_eq]; ext i j; rw [Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hneq : W0 * W0ᵀ * A * W0 ≠ A⁻¹ * B * W0 := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0
    rw [hW0sq, hAinv, hA_eq, hB_eq, hW0_eq] at h00
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h00
    norm_num at h00
  have hderiv : ∃ Δ : Matrix (Fin 2) (Fin 1) ℝ,
      deriv (fun t : ℝ ↦ vicregQuadLoss 1 1 (1 / 2) G (X * (W0 + t • Δ))) 0 ≠ 0 := by
    by_contra hall; push Not at hall
    exact hneq ((vicregQuadLoss_linear_deriv_eq_zero_iff_posDef one_ne_zero (1 / 2) hG hA W0).mp
      hall)
  exact ⟨hG, fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [G],
    fun i ↦ by fin_cases i <;> simp [G], hcent, hA, hB, hcomm, hneq, hderiv⟩

end Papers.arxiv_2205_11508
