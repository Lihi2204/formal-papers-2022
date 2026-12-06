/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiru Li, Yong Xia, Zi Xu, "Simultaneous
   perturbation stochastic approximation: towards one-measurement per iteration",
   arXiv:2203.03075, https://arxiv.org/abs/2203.03075. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_03075.Algorithm
public import PaperLib.Probability.StochasticApproximation.FabianArray
public import PaperLib.Probability.StochasticApproximation.AsymptoticNormality
public import PaperLib.Optimization.NonlinearProgramming.SecondOrder
public import TauCeti.Probability.Distributions.Gaussian.Affine
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Concrete Counterexamples for Proposition 2 Orientation and Hessian Discrepancies

Concrete two-dimensional witnesses for Discrepancies 1 and 3 in Proposition 2
of Shiru Li, Yong Xia, and Zi Xu, *Simultaneous perturbation stochastic approximation: towards
one-measurement per iteration* (`arXiv:2203.03075v1`) (see
`Papers/arxiv_2203_03075/ErrataAssump2Counterexample.lean` for Discrepancy 2):

1. **Covariance transpose orientation (`asymptotic_covariance_orthogonal_inversion`,
   `asymptotic_covariance_transpose_counterexample`,
   `prop2_isotropic_covariance_transpose_counterexample`)**: under `P * H(x*) * Pᵀ =`
   `a⁻¹ • diag(λ₁, …, λₙ)` (`P * Pᵀ = 1`, `Pᵀ * P = 1`), `Z_k = P (x̂_k - x*)` has rotated
   covariance `M = cauchyWeightedMatrix (P Q Pᵀ) λ`, and `x̂_k - x* = Pᵀ Z_k` pushes `𝒩(0, M)`
   to `𝒩(0, Pᵀ M P)` rather than `𝒩(0, P M Pᵀ)`.
2. **Asymptotic stability without strict Hessian positivity
   (`quarticPotential_zero_hessian_eigenvalue`,
   `quarticPotential_scaled_diagonalization_zero_eigenvalues`)**: for `f(x) = (1/4) ‖x‖⁴` on
   `EuclideanSpace ℝ (Fin 2)`, `x* = 0` is globally asymptotically stable for `ẋ = -∇f(x)`
   (`⟪-∇f(x), x⟫ = -‖x‖⁴ < 0` for `x ≠ 0`), yet `hessianMatrix f 0 = 0`, so every `λ_i = 0`
   fails `2 λ_i > β_+ = 0` when `α < 1`.

## Main declarations

* `Papers.arxiv_2203_03075.asymptotic_covariance_orthogonal_inversion`,
  `Papers.arxiv_2203_03075.asymptotic_covariance_transpose_counterexample`,
  `Papers.arxiv_2203_03075.prop2_isotropic_covariance_transpose_counterexample`
* `Papers.arxiv_2203_03075.errataRotMatrix`, `Papers.arxiv_2203_03075.errataEigenvalues`,
  `Papers.arxiv_2203_03075.errataNoiseCov`, `Papers.arxiv_2203_03075.errataCauchyMatrix`
* `Papers.arxiv_2203_03075.quarticGradientSemiflow`,
  `Papers.arxiv_2203_03075.quarticPotential_zero_hessian_eigenvalue`,
  `Papers.arxiv_2203_03075.quarticPotential_scaled_diagonalization_zero_eigenvalues`

## Source correspondence

*  (L345–363, L646–724) and  (L320–322) in
  `SPSA1-A-arxiv.tex` (`arXiv:2203.03075v1`).

## Formalization Notes

* Concrete witnesses for Proposition 2 orientation and Hessian discrepancies in
  `arXiv:2203.03075v1`: (1) `Pᵀ M P` vs. `P M Pᵀ` covariance conjugation (L351), and
  (3) implicit strict Hessian positivity `λ_i > 0` when `α < 1` (`β_+ = 0`, L352). For the
  inverted  vs.  reference (L346), see
  `Papers/arxiv_2203_03075/ErrataAssump2Counterexample.lean`.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace MatrixOrder NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2203_03075

/-! ### 1. Discrepancy 1: Asymptotic Covariance Transpose Orientation (`Pᵀ M P` vs. `P M Pᵀ`) -/

private lemma posSemidef_conj_transpose_real {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) (A : Matrix (Fin n) (Fin n) ℝ) : (A * S * Aᵀ).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.mul_mul_conjTranspose_same A

private lemma ne_multivariateGaussian_of_ne {n : ℕ} {S₁ S₂ : Matrix (Fin n) (Fin n) ℝ}
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef) (hne : S₁ ≠ S₂) :
    multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S₁ ≠
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S₂ := fun heq ↦ hne <| by
  ext i j
  have hcov := congrArg (fun μ ↦ covarianceBilin μ
    (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))) heq
  rw [covarianceBilin_multivariateGaussian hS₁, covarianceBilin_multivariateGaussian hS₂] at hcov
  simpa [Pi.single_apply, Matrix.mulVec, dotProduct] using hcov

/-- **Orthogonal coordinate-inversion formula for Fabian's asymptotic covariance**: if
`Pᵀ * P = 1`, `Q` is positive semidefinite, and `∀ i, 0 < lam i`, then
`M = cauchyWeightedMatrix (P * Q * Pᵀ) lam` is positive semidefinite, `Pᵀ` inverts `P`, and
`(𝒩(0, M)).map Pᵀ = 𝒩(0, Pᵀ * M * P)`. -/
theorem asymptotic_covariance_orthogonal_inversion {n : ℕ}
    {P Q : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ}
    (hPtP : Pᵀ * P = 1) (hQ : Q.PosSemidef) (hlam : ∀ i, 0 < lam i) :
    let M := ProbabilityTheory.cauchyWeightedMatrix (P * Q * Pᵀ) lam
    M.PosSemidef ∧
      (∀ y : EuclideanSpace ℝ (Fin n), Pᵀ.toEuclideanLin (P.toEuclideanLin y) = y) ∧
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) M).map Pᵀ.toEuclideanLin =
        multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (Pᵀ * M * P) := by
  intro M
  have hM := ProbabilityTheory.posSemidef_cauchyWeightedMatrix
    (posSemidef_conj_transpose_real hQ P) hlam
  refine ⟨hM, fun y ↦ ?_, ?_⟩
  · ext i
    have hmul : Pᵀ *ᵥ (P *ᵥ y.ofLp) = y.ofLp := by
      rw [Matrix.mulVec_mulVec, hPtP, Matrix.one_mulVec]
    simpa [Matrix.toLpLin_apply] using congrFun hmul i
  · simpa only [add_zero, map_zero, Matrix.transpose_transpose] using
      TauCeti.Probability.map_affine_multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) hM Pᵀ 0

/-- Explicit `2 × 2` planar rotation matrix by `π / 4`:
`P = ![![1 / √2, -(1 / √2)], ![1 / √2, 1 / √2]]`. -/
@[expose] noncomputable def errataRotMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1 / Real.sqrt 2, -(1 / Real.sqrt 2)], ![1 / Real.sqrt 2, 1 / Real.sqrt 2]]

/-- Explicit anisotropic positive damping eigenvalues `lam = ![1, 2]`. -/
@[expose] def errataEigenvalues : Fin 2 → ℝ := ![1, 2]

/-- Explicit rank-one positive semidefinite noise covariance `Q = Matrix.diagonal ![1, 0]`. -/
@[expose] def errataNoiseCov : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]

/-- Rotated Cauchy-weighted covariance `M = cauchyWeightedMatrix (P * Q * Pᵀ) lam`. -/
@[expose] noncomputable def errataCauchyMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  ProbabilityTheory.cauchyWeightedMatrix
    (errataRotMatrix * errataNoiseCov * errataRotMatrixᵀ) errataEigenvalues

private lemma sq_inv_sqrt_two :
    (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) ∧
      (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := by positivity
  constructor <;> (field_simp [hne]; linarith)

private lemma errataRotMatrix_orth :
    errataRotMatrix * errataRotMatrixᵀ = 1 ∧ errataRotMatrixᵀ * errataRotMatrix = 1 := by
  obtain ⟨hs, _⟩ := sq_inv_sqrt_two
  constructor <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [errataRotMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith)

private lemma errataRotMatrix_conj_entries (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (errataRotMatrixᵀ * A * errataRotMatrix) 0 0 = (A 0 0 + A 0 1 + A 1 0 + A 1 1) / 2 ∧
      (errataRotMatrix * A * errataRotMatrixᵀ) 0 0 = (A 0 0 - A 0 1 - A 1 0 + A 1 1) / 2 ∧
      (errataRotMatrixᵀ * A * errataRotMatrix) 0 1 = (-A 0 0 + A 0 1 - A 1 0 + A 1 1) / 2 ∧
      (errataRotMatrix * A * errataRotMatrixᵀ) 0 1 = (A 0 0 + A 0 1 - A 1 0 - A 1 1) / 2 := by
  obtain ⟨_, hs⟩ := sq_inv_sqrt_two
  refine ⟨?_, ?_, ?_, ?_⟩
  · trans (1 / Real.sqrt 2) ^ 2 * (A 0 0 + A 0 1 + A 1 0 + A 1 1)
    · simp only [errataRotMatrix, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
        Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    · rw [hs]; ring
  · trans (1 / Real.sqrt 2) ^ 2 * (A 0 0 - A 0 1 - A 1 0 + A 1 1)
    · simp only [errataRotMatrix, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
        Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    · rw [hs]; ring
  · trans (1 / Real.sqrt 2) ^ 2 * (-A 0 0 + A 0 1 - A 1 0 + A 1 1)
    · simp only [errataRotMatrix, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
        Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    · rw [hs]; ring
  · trans (1 / Real.sqrt 2) ^ 2 * (A 0 0 + A 0 1 - A 1 0 - A 1 1)
    · simp only [errataRotMatrix, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
        Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    · rw [hs]; ring

private lemma errataCauchyMatrix_entries :
    errataCauchyMatrix 0 0 = 1 / 4 ∧ errataCauchyMatrix 0 1 = 1 / 6 ∧
      errataCauchyMatrix 1 0 = 1 / 6 ∧ errataCauchyMatrix 1 1 = 1 / 8 := by
  have hconj : ∀ i j : Fin 2,
      (errataRotMatrix * errataNoiseCov * errataRotMatrixᵀ) i j = 1 / 2 := fun i j ↦ by
    obtain ⟨hs, _⟩ := sq_inv_sqrt_two
    fin_cases i <;> fin_cases j <;>
      simp [errataRotMatrix, errataNoiseCov, Matrix.mul_apply, Matrix.vecMul, dotProduct,
        Fin.sum_univ_two] <;> linarith
  simp only [errataCauchyMatrix, ProbabilityTheory.cauchyWeightedMatrix_apply, hconj,
    errataEigenvalues, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num

/-- **Counterexample to the `P M Pᵀ` covariance formula in Proposition 2**: for `2 × 2` orthogonal
`P = errataRotMatrix`, `lam = ![1, 2]`, and `Q = Matrix.diagonal ![1, 0]`, the matrix
`M = cauchyWeightedMatrix (P * Q * Pᵀ) lam` satisfies `(Pᵀ * M * P) 0 0 = 17 / 48 ≠ 1 / 48 =`
`(P * M * Pᵀ) 0 0` and `(Pᵀ * M * P) 0 1 = -1 / 16 ≠ 1 / 16 = (P * M * Pᵀ) 0 1`, so
`Pᵀ * M * P ≠ P * M * Pᵀ` and `𝒩(0, Pᵀ * M * P) ≠ 𝒩(0, P * M * Pᵀ)`. -/
theorem asymptotic_covariance_transpose_counterexample :
    (errataRotMatrix * errataRotMatrixᵀ = 1 ∧ errataRotMatrixᵀ * errataRotMatrix = 1) ∧
      (errataNoiseCov.PosSemidef ∧ errataCauchyMatrix.PosSemidef) ∧
      ((errataRotMatrixᵀ * errataCauchyMatrix * errataRotMatrix) 0 0 = 17 / 48 ∧
        (errataRotMatrix * errataCauchyMatrix * errataRotMatrixᵀ) 0 0 = 1 / 48) ∧
      ((errataRotMatrixᵀ * errataCauchyMatrix * errataRotMatrix) 0 1 = -(1 / 16) ∧
        (errataRotMatrix * errataCauchyMatrix * errataRotMatrixᵀ) 0 1 = 1 / 16) ∧
      errataRotMatrixᵀ * errataCauchyMatrix * errataRotMatrix ≠
        errataRotMatrix * errataCauchyMatrix * errataRotMatrixᵀ ∧
      ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) errataCauchyMatrix).map
          errataRotMatrixᵀ.toEuclideanLin =
        multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
          (errataRotMatrixᵀ * errataCauchyMatrix * errataRotMatrix) ∧
        multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
          (errataRotMatrixᵀ * errataCauchyMatrix * errataRotMatrix) ≠
        multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
          (errataRotMatrix * errataCauchyMatrix * errataRotMatrixᵀ)) := by
  have horth := errataRotMatrix_orth
  have hQ_psd : errataNoiseCov.PosSemidef :=
    Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> simp
  have hlam_pos : ∀ i : Fin 2, 0 < errataEigenvalues i := fun i ↦ by
    fin_cases i <;> simp [errataEigenvalues]
  obtain ⟨hM_psd, _, hmap⟩ := asymptotic_covariance_orthogonal_inversion horth.2 hQ_psd hlam_pos
  change errataCauchyMatrix.PosSemidef at hM_psd
  change (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) errataCauchyMatrix).map
    errataRotMatrixᵀ.toEuclideanLin = multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
      (errataRotMatrixᵀ * errataCauchyMatrix * errataRotMatrix) at hmap
  obtain ⟨hm00, hm01, hm10, hm11⟩ := errataCauchyMatrix_entries
  obtain ⟨hc00_t, hc00_p, hc01_t, hc01_p⟩ := errataRotMatrix_conj_entries errataCauchyMatrix
  have h00_true : (errataRotMatrixᵀ * errataCauchyMatrix * errataRotMatrix) 0 0 = 17 / 48 := by
    rw [hc00_t, hm00, hm01, hm10, hm11]; norm_num
  have h00_paper : (errataRotMatrix * errataCauchyMatrix * errataRotMatrixᵀ) 0 0 = 1 / 48 := by
    rw [hc00_p, hm00, hm01, hm10, hm11]; norm_num
  have h01_true : (errataRotMatrixᵀ * errataCauchyMatrix * errataRotMatrix) 0 1 = -(1 / 16) := by
    rw [hc01_t, hm00, hm01, hm10, hm11]; norm_num
  have h01_paper : (errataRotMatrix * errataCauchyMatrix * errataRotMatrixᵀ) 0 1 = 1 / 16 := by
    rw [hc01_p, hm00, hm01, hm10, hm11]; norm_num
  have hne : errataRotMatrixᵀ * errataCauchyMatrix * errataRotMatrix ≠
      errataRotMatrix * errataCauchyMatrix * errataRotMatrixᵀ := fun heq ↦ by
    have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A 0 1) heq
    linarith [h01_true, h01_paper]
  have hPtMP_psd : (errataRotMatrixᵀ * errataCauchyMatrix * errataRotMatrix).PosSemidef := by
    have h := posSemidef_conj_transpose_real hM_psd errataRotMatrixᵀ
    rwa [Matrix.transpose_transpose] at h
  have hPMPt_psd := posSemidef_conj_transpose_real hM_psd errataRotMatrix
  exact ⟨horth, ⟨hQ_psd, hM_psd⟩, ⟨h00_true, h00_paper⟩, ⟨h01_true, h01_paper⟩, hne,
    ⟨hmap, ne_multivariateGaussian_of_ne hPtMP_psd hPMPt_psd hne⟩⟩

/-- **Isotropic specialization (`Q = 1`)**: even when `M = Matrix.diagonal ![1 / 2, 1 / 4]` is
diagonal and `H* = Pᵀ * Matrix.diagonal ![1, 2] * P` satisfies `P * H* * Pᵀ = diag(1, 2)`,
`(Pᵀ * M * P) 0 1 = -1 / 8` whereas `(P * M * Pᵀ) 0 1 = 1 / 8`. -/
theorem prop2_isotropic_covariance_transpose_counterexample :
    let P := errataRotMatrix
    let lam := errataEigenvalues
    let HStar := Pᵀ * Matrix.diagonal lam * P
    let M := ProbabilityTheory.cauchyWeightedMatrix (P * (1 : Matrix (Fin 2) (Fin 2) ℝ) * Pᵀ) lam
    P * HStar * Pᵀ = Matrix.diagonal lam ∧ M = Matrix.diagonal ![1 / 2, 1 / 4] ∧
      (Pᵀ * M * P) 0 1 = -(1 / 8) ∧ (P * M * Pᵀ) 0 1 = 1 / 8 ∧ Pᵀ * M * P ≠ P * M * Pᵀ := by
  intro P lam HStar M
  obtain ⟨hPPt, _⟩ := errataRotMatrix_orth
  have hPHPt : P * HStar * Pᵀ = Matrix.diagonal lam := by
    calc P * (Pᵀ * Matrix.diagonal lam * P) * Pᵀ
        = (P * Pᵀ) * Matrix.diagonal lam * (P * Pᵀ) := by simp [Matrix.mul_assoc]
      _ = Matrix.diagonal lam := by rw [hPPt, Matrix.one_mul, Matrix.mul_one]
  have hM_diag : M = Matrix.diagonal ![1 / 2, 1 / 4] := by
    have hP1Pt : P * (1 : Matrix (Fin 2) (Fin 2) ℝ) * Pᵀ = 1 := by rw [Matrix.mul_one, hPPt]
    ext i j; dsimp only [M]; rw [hP1Pt, ProbabilityTheory.cauchyWeightedMatrix_apply]
    fin_cases i <;> fin_cases j <;> simp [lam, errataEigenvalues] <;> norm_num
  obtain ⟨_, _, hc01_t, hc01_p⟩ :=
    errataRotMatrix_conj_entries (Matrix.diagonal ![(1 / 2 : ℝ), 1 / 4])
  have h01_true : (Pᵀ * M * P) 0 1 = -(1 / 8) := by
    rw [hM_diag]; dsimp only [P]; rw [hc01_t]; simp; norm_num
  have h01_paper : (P * M * Pᵀ) 0 1 = 1 / 8 := by
    rw [hM_diag]; dsimp only [P]; rw [hc01_p]; simp; norm_num
  refine ⟨hPHPt, hM_diag, h01_true, h01_paper, fun heq ↦ ?_⟩
  have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A 0 1) heq
  linarith [h01_true, h01_paper]

/-! ### 2. Discrepancy 3: Quartic Potential with Asymptotically Stable Origin and Zero Hessian -/

/-- Exact forward gradient-descent semiflow `S(t, y) = (√(1 + 2 t ‖y‖²))⁻¹ • y` solving
`∂_t S(t, y) = -∇ quarticPotential (S(t, y))` for `t ≥ 0` on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def quarticGradientSemiflow (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (Real.sqrt (1 + 2 * t * ‖y‖ ^ 2))⁻¹ • y

private lemma gradient_quarticPotential_eq (x : EuclideanSpace ℝ (Fin 2)) :
    gradient ProbabilityTheory.quarticPotential x = ‖x‖ ^ 2 • x :=
  (ProbabilityTheory.hasGradientAt_quarticPotential x).gradient

private lemma hasDerivAt_quarticGradientSemiflow (y : EuclideanSpace ℝ (Fin 2)) {t : ℝ}
    (ht : 0 ≤ t) :
    HasDerivAt (fun τ ↦ quarticGradientSemiflow τ y)
      (-gradient ProbabilityTheory.quarticPotential (quarticGradientSemiflow t y)) t := by
  have hu_pos : 0 < 1 + 2 * t * ‖y‖ ^ 2 := by positivity
  have hsqrt_pos : 0 < Real.sqrt (1 + 2 * t * ‖y‖ ^ 2) := Real.sqrt_pos.mpr hu_pos
  have hu_deriv : HasDerivAt (fun τ : ℝ ↦ 1 + 2 * τ * ‖y‖ ^ 2) (2 * ‖y‖ ^ 2) t := by
    simpa only [mul_one, zero_add] using
      (((hasDerivAt_id' t).const_mul (2 : ℝ)).mul_const (‖y‖ ^ 2)).const_add (1 : ℝ)
  have hinv_deriv : HasDerivAt (fun τ : ℝ ↦ (Real.sqrt (1 + 2 * τ * ‖y‖ ^ 2))⁻¹)
      (-((2 * ‖y‖ ^ 2) / (2 * Real.sqrt (1 + 2 * t * ‖y‖ ^ 2))) /
        Real.sqrt (1 + 2 * t * ‖y‖ ^ 2) ^ 2) t :=
    (hu_deriv.sqrt hu_pos.ne').inv hsqrt_pos.ne'
  have hnorm_sq : ‖quarticGradientSemiflow t y‖ ^ 2 =
      ‖y‖ ^ 2 / Real.sqrt (1 + 2 * t * ‖y‖ ^ 2) ^ 2 := by
    rw [quarticGradientSemiflow, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsqrt_pos.le),
      mul_pow, inv_pow, div_eq_inv_mul]
  have hscalar : -((2 * ‖y‖ ^ 2) / (2 * Real.sqrt (1 + 2 * t * ‖y‖ ^ 2))) /
      Real.sqrt (1 + 2 * t * ‖y‖ ^ 2) ^ 2 =
      -(‖quarticGradientSemiflow t y‖ ^ 2 * (Real.sqrt (1 + 2 * t * ‖y‖ ^ 2))⁻¹) := by
    rw [hnorm_sq]; have hne := hsqrt_pos.ne'; field_simp [hne]
  have hsmul := hinv_deriv.smul_const y
  rw [hscalar, neg_smul, mul_smul] at hsmul
  simpa only [gradient_quarticPotential_eq, quarticGradientSemiflow] using hsmul

private lemma hessianMatrix_quarticPotential_zero :
    Optimization.hessianMatrix ProbabilityTheory.quarticPotential
      (0 : EuclideanSpace ℝ (Fin 2)) = 0 := by
  let E := EuclideanSpace ℝ (Fin 2)
  have hfderiv1 : fderiv ℝ (ProbabilityTheory.quarticPotential : E → ℝ) =
      fun x : E ↦ InnerProductSpace.toDual ℝ E (‖x‖ ^ 2 • x) := by
    ext x v
    exact congrArg (fun L : StrongDual ℝ E ↦ L v)
      (ProbabilityTheory.hasGradientAt_quarticPotential x).hasFDerivAt.fderiv
  have hfderiv2 : HasFDerivAt (fun x : E ↦ InnerProductSpace.toDual ℝ E (‖x‖ ^ 2 • x))
      (0 : E →L[ℝ] StrongDual ℝ E) 0 := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
    filter_upwards [Metric.ball_mem_nhds (0 : E) (Real.sqrt_pos.mpr hc)] with h hh
    rw [Metric.mem_ball, dist_zero_right] at hh
    have hh_sq : ‖h‖ ^ 2 ≤ c := by
      have hle := pow_le_pow_left₀ (norm_nonneg h) hh.le 2
      rwa [Real.sq_sqrt hc.le] at hle
    simp only [zero_add, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_smul, map_zero, sub_zero, zero_apply, LinearIsometryEquiv.norm_map, norm_smul,
      Real.norm_of_nonneg (sq_nonneg ‖h‖)]
    exact mul_le_mul_of_nonneg_right hh_sq (norm_nonneg h)
  ext j k; rw [Optimization.hessianMatrix_apply, hfderiv1, hfderiv2.fderiv]; simp

/-- **Counterexample to ODE asymptotic stability without strict Hessian positivity**:
for `ProbabilityTheory.quarticPotential` (`f(x) = (1/4) ‖x‖⁴`) on `EuclideanSpace ℝ (Fin 2)`:
1. `⟪-∇f(x), x⟫ = -‖x‖⁴ < 0` for all `x ≠ 0`, and `quarticGradientSemiflow` makes `x* = 0`
   Lyapunov stable and globally attractive (`S(t, y) → 0` as `t → ∞`), satisfying .
2. Yet `Optimization.hessianMatrix f 0 = 0`, so every Hermitian eigenvalue `λ_i` of `H(0)` equals
   `0` and fails `2 λ_i > β_+ = 0` (`α < 1`). -/
theorem quarticPotential_zero_hessian_eigenvalue :
    (∀ x : EuclideanSpace ℝ (Fin 2),
      ⟪-gradient ProbabilityTheory.quarticPotential x, x⟫_ℝ = -‖x‖ ^ 4) ∧
    (∀ x : EuclideanSpace ℝ (Fin 2), x ≠ 0 →
      ⟪-gradient ProbabilityTheory.quarticPotential x, x⟫_ℝ < 0) ∧
    (∀ y : EuclideanSpace ℝ (Fin 2), ∀ t ≥ 0,
      HasDerivAt (fun τ ↦ quarticGradientSemiflow τ y)
        (-gradient ProbabilityTheory.quarticPotential (quarticGradientSemiflow t y)) t) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ y : EuclideanSpace ℝ (Fin 2), dist y 0 < δ → ∀ t ≥ 0,
      dist (quarticGradientSemiflow t y) 0 < ε) ∧
    (∀ y : EuclideanSpace ℝ (Fin 2),
      Tendsto (fun t ↦ quarticGradientSemiflow t y) atTop (𝓝 0)) ∧
    Optimization.hessianMatrix ProbabilityTheory.quarticPotential
      (0 : EuclideanSpace ℝ (Fin 2)) = 0 ∧
    ∀ (hH : (Optimization.hessianMatrix ProbabilityTheory.quarticPotential
        (0 : EuclideanSpace ℝ (Fin 2))).IsHermitian) (i : Fin 2),
      hH.eigenvalues i = 0 ∧ ¬ (0 < 2 * hH.eigenvalues i) := by
  have hinner : ∀ x : EuclideanSpace ℝ (Fin 2),
      ⟪-gradient ProbabilityTheory.quarticPotential x, x⟫_ℝ = -‖x‖ ^ 4 := fun x ↦ by
    rw [gradient_quarticPotential_eq, inner_neg_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq]; ring
  have hinner_neg : ∀ x : EuclideanSpace ℝ (Fin 2), x ≠ 0 →
      ⟪-gradient ProbabilityTheory.quarticPotential x, x⟫_ℝ < 0 := fun x hx ↦ by
    rw [hinner]; linarith [pow_pos (norm_pos_iff.mpr hx) 4]
  have hlyap : ∀ ε > 0, ∃ δ > 0, ∀ y : EuclideanSpace ℝ (Fin 2), dist y 0 < δ → ∀ t ≥ 0,
      dist (quarticGradientSemiflow t y) 0 < ε := fun ε hε ↦ by
    refine ⟨ε, hε, fun y hy t ht ↦ ?_⟩
    rw [dist_zero_right] at hy ⊢
    have hinv_le : (Real.sqrt (1 + 2 * t * ‖y‖ ^ 2))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (le_add_of_nonneg_right (by positivity)))
    rw [quarticGradientSemiflow, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    exact (mul_le_of_le_one_left (norm_nonneg y) hinv_le).trans_lt hy
  have hattr : ∀ y : EuclideanSpace ℝ (Fin 2),
      Tendsto (fun t ↦ quarticGradientSemiflow t y) atTop (𝓝 0) := fun y ↦ by
    by_cases hy : y = 0
    · subst hy
      simpa only [quarticGradientSemiflow, smul_zero] using
        (tendsto_const_nhds (x := (0 : EuclideanSpace ℝ (Fin 2))))
    · have hc_pos : 0 < 2 * ‖y‖ ^ 2 := mul_pos two_pos (sq_pos_of_pos (norm_pos_iff.mpr hy))
      have hlin : Tendsto (fun t : ℝ ↦ 1 + 2 * t * ‖y‖ ^ 2) atTop atTop :=
        (tendsto_atTop_add_const_left atTop 1 (tendsto_id.const_mul_atTop hc_pos)).congr
          fun t ↦ by dsimp only [id_eq]; ring
      have hinv : Tendsto (fun t : ℝ ↦ (Real.sqrt (1 + 2 * t * ‖y‖ ^ 2))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hlin)
      have hsmul : Tendsto (fun t : ℝ ↦ (Real.sqrt (1 + 2 * t * ‖y‖ ^ 2))⁻¹ • y) atTop (𝓝 0) := by
        simpa only [zero_smul] using hinv.smul_const y
      exact hsmul.congr fun t ↦ rfl
  have hH0 := hessianMatrix_quarticPotential_zero
  refine ⟨hinner, hinner_neg, fun y t ht ↦ hasDerivAt_quarticGradientSemiflow y ht,
    hlyap, hattr, hH0, fun hH i ↦ ?_⟩
  have heig : hH.eigenvalues i = 0 := congrFun (hH.eigenvalues_eq_zero_iff.mpr hH0) i
  exact ⟨heig, by rw [heig]; norm_num⟩

/-- Under Proposition 2's scaled diagonalization relation
`P * hessianMatrix quarticPotential 0 * Pᵀ = a⁻¹ • Matrix.diagonal lam` (`0 < a`), every diagonal
entry `lam i` vanishes and fails `0 < 2 * lam i`. -/
theorem quarticPotential_scaled_diagonalization_zero_eigenvalues {a : ℝ} (ha : 0 < a)
    {P : Matrix (Fin 2) (Fin 2) ℝ} {lam : Fin 2 → ℝ}
    (hdiag : P * Optimization.hessianMatrix ProbabilityTheory.quarticPotential
      (0 : EuclideanSpace ℝ (Fin 2)) * Pᵀ = a⁻¹ • Matrix.diagonal lam) (i : Fin 2) :
    lam i = 0 ∧ ¬ (0 < 2 * lam i) := by
  rw [hessianMatrix_quarticPotential_zero, Matrix.mul_zero, Matrix.zero_mul] at hdiag
  have hlam_i : a⁻¹ * lam i = 0 := by
    simpa [Matrix.diagonal_apply_eq] using
      (congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M i i) hdiag).symm
  have h0 : lam i = 0 := (mul_eq_zero.mp hlam_i).resolve_left (inv_ne_zero ha.ne')
  exact ⟨h0, by rw [h0]; norm_num⟩

end Papers.arxiv_2203_03075
