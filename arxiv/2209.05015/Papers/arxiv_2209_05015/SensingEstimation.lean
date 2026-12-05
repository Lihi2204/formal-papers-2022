module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weijie Yuan, Zhiqiang Wei, Shuangyang Li,
   Robert Schober, Giuseppe Caire, "Orthogonal Time Frequency Space Modulation -- Part III: ISAC
   and Potential Applications", arXiv:2209.05015 (v1), https://arxiv.org/abs/2209.05015.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FisherInformation.Multivariate.CramerRao
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2209_05015.SteeringAndChannels
public import Papers.arxiv_2209_05015.Transforms

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Sensing Parameter Estimation, Cramér–Rao Optimality, LMMSE, and Peak-Picking

Formalization of matched filtering, maximum-likelihood (ML) / ordinary least-squares (OLS)
estimation, Fisher information and Cramér–Rao bound (CRB) optimality, linear minimum mean-square
error (LMMSE) estimation, delay-Doppler (DD) grid resolution, and peak-picking target index
recovery from Section III-A of Weijie Yuan, Zhiqiang Wei, Shuangyang Li, Robert Schober, and
Giuseppe Caire, *Orthogonal Time Frequency Space Modulation -- Part III: ISAC and Potential
Applications* (`arXiv:2209.05015v1`).

## Main declarations

* `matchedFilterVec`, `matchedFilterVec_eq`, `conjTranspose_mul_ddConvMatrix_of_const_norm`,
  `matchedFilterVec_ddConvMatrix_of_const_norm`: matched filter linear model (Eq. 13) and exact
  zero-sidelobe autocorrelation of `ddConvMatrix X_DD` under constant-modulus 2D unitary DFT.
* `mlChannelEst`, `mlChannelEst_noiseless`, `mlChannelEst_eq_normalEquations`,
  `mlChannelEst_ddConvMatrix_of_const_norm`: complex ML estimator, normal-equations equivalence, and
  reduction to scaled matched filtering under CAZAC-like TF grids.
* `linearGaussianModel`, `olsEstimator`, `integral_olsEstimator_apply`, `integral_olsEstimator`,
  `integral_olsEstimator_sub_mul_sub`, `variance_dotProduct_olsEstimator`: real linear Gaussian
  model $Y = A\theta + w$, unbiasedness, and exact estimator covariance of OLS.
* `gaussianLogLikScore`, `gaussianScoreOp`, `fisherMatrixGaussian`, `posDef_fisherMatrixGaussian`,
  `fisherMatrix_gaussianScoreOp`, `cramerRao_linearGaussianModel`, `olsEstimator_attains_cramerRao`:
  Gaussian log-likelihood score, Fisher information matrix, multivariate Cramér–Rao inequality for
  unbiased $L^2$ estimators, and exact CRB attainment by OLS.
* `lmmseMatrix`, `posDef_lmmseObsCov`, `linearEstimatorMSE`, `lmmse_orthogonality`,
  `linearEstimatorMSE_sub_lmmse`, `lmmse_mse_le`, `lmmse_mse_eq_iff`: LMMSE estimator, positive
  definiteness of the observation covariance, orthogonality principle, and strict global MSE
  minimality.
* `ddDelayResolution`, `ddDopplerResolution`, `peakPicking_unique_max`: DD delay and Doppler
  resolutions, single-target unique peak-picking theorem, and `[Nontrivial]` `2 × 2` witnesses.

## Source correspondence

`OTFS_tutorial.tex` (`arXiv:2209.05015v1`):
* Section III-A, Eq. (13): `matchedFilterVec`, `matchedFilterVec_eq`,
  `conjTranspose_mul_ddConvMatrix_of_const_norm`.
* Section III-A (ML / OLS, Fisher information & CRB): `mlChannelEst`,
  `mlChannelEst_eq_normalEquations`, `linearGaussianModel`, `olsEstimator`,
  `integral_olsEstimator`, `integral_olsEstimator_sub_mul_sub`, `gaussianLogLikScore`,
  `gaussianScoreOp`, `fisherMatrixGaussian`, `cramerRao_linearGaussianModel`,
  `olsEstimator_attains_cramerRao`.
* Section III-A (LMMSE estimator): `lmmseMatrix`, `posDef_lmmseObsCov`, `linearEstimatorMSE`,
  `lmmse_orthogonality`, `lmmse_mse_le`, `lmmse_mse_eq_iff`.
* Section III-A (peak-picking & DD grid resolutions): `ddDelayResolution`, `ddDopplerResolution`,
  `peakPicking_unique_max`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix NNReal Real
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2209_05015

/-! ### Matched Filter Linear Model (Eq. 13) -/

section MatchedFilter

/-- Matched filter output vector $\tilde{\mathbf{r}} = \mathbf{X}^{\mathrm{H}} \mathbf{r}$ for
a complex sensing matrix `X` and received vector `r`. -/
def matchedFilterVec {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ) (r : Fin m → ℂ) : Fin n → ℂ :=
  Xᴴ *ᵥ r

theorem matchedFilterVec_def {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ) (r : Fin m → ℂ) :
    matchedFilterVec X r = Xᴴ *ᵥ r := by rfl

@[simp, grind =]
theorem matchedFilterVec_apply {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ) (r : Fin m → ℂ)
    (i : Fin n) :
    matchedFilterVec X r i = (Xᴴ *ᵥ r) i := by rfl

/-- Matched filter linear model: applying `matchedFilterVec X` to `G_a • (X *ᵥ h) + w` yields
$G_a \mathbf{X}^{\mathrm{H}} \mathbf{X} \mathbf{h} + \mathbf{X}^{\mathrm{H}} \mathbf{w}$. -/
theorem matchedFilterVec_eq {m n : ℕ} (G_a : ℂ) (X : Matrix (Fin m) (Fin n) ℂ)
    (h : Fin n → ℂ) (w : Fin m → ℂ) :
    matchedFilterVec X (G_a • (X *ᵥ h) + w) = G_a • ((Xᴴ * X) *ᵥ h) + Xᴴ *ᵥ w := by
  rw [matchedFilterVec_def, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec]

/-- When all 2D unitary DFT entries of `X_DD` have constant modulus `c`, the Gram matrix
`(ddConvMatrix X_DD)ᴴ * ddConvMatrix X_DD` is a scalar multiple of the identity, giving perfect
matched-filter autocorrelation with zero sidelobes. -/
theorem conjTranspose_mul_ddConvMatrix_of_const_norm {M N : ℕ} [NeZero M] [NeZero N]
    (X_DD : Fin M × Fin N → ℂ) (c : ℝ)
    (hc : ∀ ξ : Fin M × Fin N, ‖(Matrix.unitaryDFT2D M N *ᵥ X_DD) ξ‖ = c) :
    (ddConvMatrix X_DD)ᴴ * ddConvMatrix X_DD = ((M * N : ℝ) * c ^ 2 : ℂ) • 1 := by
  let U : Matrix (Fin (M * N)) (Fin (M * N)) ℂ := colMajorDFT2D M N
  let lam : Fin (M * N) → ℂ := fun idx ↦
    Real.sqrt ((M * N : ℕ) : ℝ) •
      (Matrix.unitaryDFT2D M N *ᵥ X_DD) ((colMajorEquiv M N).symm idx)
  have hdiag : ddConvMatrix X_DD = Uᴴ * Matrix.diagonal lam * U :=
    ddConvMatrix_eq_conjTranspose_mul_diagonal_colMajorDFT2D X_DD
  have hU1 : U * Uᴴ = 1 := colMajorDFT2D_mul_conjTranspose M N
  have hU2 : Uᴴ * U = 1 := conjTranspose_mul_colMajorDFT2D M N
  have hlam_sq : ∀ idx : Fin (M * N),
      star (lam idx) * lam idx = ((M * N : ℝ) * c ^ 2 : ℂ) := fun idx ↦ by
    have hnorm : ‖lam idx‖ = Real.sqrt ((M * N : ℕ) : ℝ) * c := by
      dsimp only [lam]
      rw [Complex.real_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), hc ((colMajorEquiv M N).symm idx)]
    rw [Complex.star_def, mul_comm, Complex.mul_conj', hnorm]
    norm_cast
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hD : (Matrix.diagonal lam)ᴴ * Matrix.diagonal lam =
      ((M * N : ℝ) * c ^ 2 : ℂ) • 1 := by
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simpa [Matrix.one_apply] using hlam_sq i
    · simp [hij]
  calc (ddConvMatrix X_DD)ᴴ * ddConvMatrix X_DD
      = (Uᴴ * Matrix.diagonal lam * U)ᴴ * (Uᴴ * Matrix.diagonal lam * U) := by rw [hdiag]
    _ = Uᴴ * (Matrix.diagonal lam)ᴴ * (U * Uᴴ) * Matrix.diagonal lam * U := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = Uᴴ * ((Matrix.diagonal lam)ᴴ * Matrix.diagonal lam) * U := by
        rw [hU1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = Uᴴ * (((M * N : ℝ) * c ^ 2 : ℂ) • (1 : Matrix (Fin (M * N)) (Fin (M * N)) ℂ)) * U := by
        rw [hD]
    _ = ((M * N : ℝ) * c ^ 2 : ℂ) • (Uᴴ * U) := by
        simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one]
    _ = ((M * N : ℝ) * c ^ 2 : ℂ) • 1 := by rw [hU2]

/-- Matched-filter output for the DD sensing convolution matrix `ddConvMatrix X_DD` when all 2D
unitary DFT entries of `X_DD` have constant modulus `c`. -/
theorem matchedFilterVec_ddConvMatrix_of_const_norm {M N : ℕ} [NeZero M] [NeZero N]
    (G_a : ℂ) (X_DD : Fin M × Fin N → ℂ) (c : ℝ)
    (hc : ∀ ξ : Fin M × Fin N, ‖(Matrix.unitaryDFT2D M N *ᵥ X_DD) ξ‖ = c)
    (h w : Fin (M * N) → ℂ) :
    matchedFilterVec (ddConvMatrix X_DD) (G_a • (ddConvMatrix X_DD *ᵥ h) + w) =
      (G_a * ((M * N : ℝ) * c ^ 2 : ℂ)) • h + (ddConvMatrix X_DD)ᴴ *ᵥ w := by
  rw [matchedFilterVec_eq, conjTranspose_mul_ddConvMatrix_of_const_norm X_DD c hc,
    Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul]

/-- A constant-modulus 2D unitary DFT grid with positive modulus `c > 0` yields an invertible DD
convolution matrix `ddConvMatrix X_DD`. -/
theorem isUnit_ddConvMatrix_of_const_norm_pos {M N : ℕ} [NeZero M] [NeZero N]
    (X_DD : Fin M × Fin N → ℂ) {c : ℝ} (hc_pos : 0 < c)
    (hc : ∀ ξ : Fin M × Fin N, ‖(Matrix.unitaryDFT2D M N *ᵥ X_DD) ξ‖ = c) :
    IsUnit (ddConvMatrix X_DD) := by
  rw [isUnit_ddConvMatrix_iff]
  intro ξ h0
  have := hc ξ
  rw [h0, norm_zero] at this
  linarith

end MatchedFilter

/-! ### Complex ML Channel Estimator and Normal Equations -/

section ComplexML

/-- Maximum-likelihood / least-squares channel estimator $(G_a \mathbf{X})^{-1} \mathbf{r}$ for
the square linear sensing model $\mathbf{r} = G_a \mathbf{X} \mathbf{h} + \mathbf{w}$. -/
noncomputable def mlChannelEst {n : ℕ} (G_a : ℂ) (X : Matrix (Fin n) (Fin n) ℂ)
    (r : Fin n → ℂ) : Fin n → ℂ :=
  (G_a • X)⁻¹ *ᵥ r

theorem mlChannelEst_def {n : ℕ} (G_a : ℂ) (X : Matrix (Fin n) (Fin n) ℂ) (r : Fin n → ℂ) :
    mlChannelEst G_a X r = (G_a • X)⁻¹ *ᵥ r := by rfl

@[simp, grind =]
theorem mlChannelEst_apply {n : ℕ} (G_a : ℂ) (X : Matrix (Fin n) (Fin n) ℂ)
    (r : Fin n → ℂ) (i : Fin n) :
    mlChannelEst G_a X r i = ((G_a • X)⁻¹ *ᵥ r) i := by rfl

private lemma isUnit_smul_matrix {n : ℕ} {G_a : ℂ} (hGa : G_a ≠ 0)
    {X : Matrix (Fin n) (Fin n) ℂ} (hX : IsUnit X) : IsUnit (G_a • X) := by
  have hdet : IsUnit (G_a • X).det := by
    rw [Matrix.det_smul, Fintype.card_fin]
    exact (IsUnit.pow _ (Ne.isUnit hGa)).mul ((Matrix.isUnit_iff_isUnit_det X).mp hX)
  exact (Matrix.isUnit_iff_isUnit_det _).mpr hdet

private lemma isUnit_conjTranspose_mul_self {n : ℕ} {X : Matrix (Fin n) (Fin n) ℂ}
    (hX : IsUnit X) : IsUnit (Xᴴ * X) := by
  have hXH : IsUnit Xᴴ := by
    rcases hX with ⟨u, hu⟩
    refine ⟨⟨Xᴴ, (u⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ)ᴴ, ?_, ?_⟩, rfl⟩
    · rw [← Matrix.conjTranspose_mul, ← hu, Units.inv_mul, Matrix.conjTranspose_one]
    · rw [← Matrix.conjTranspose_mul, ← hu, Units.mul_inv, Matrix.conjTranspose_one]
  exact hXH.mul hX

/-- Exact noiseless recovery by `mlChannelEst` when `G_a ≠ 0` and `IsUnit X`. -/
theorem mlChannelEst_noiseless {n : ℕ} {G_a : ℂ} (hGa : G_a ≠ 0)
    {X : Matrix (Fin n) (Fin n) ℂ} (hX : IsUnit X) (h : Fin n → ℂ) :
    mlChannelEst G_a X (G_a • (X *ᵥ h)) = h := by
  have hGX : IsUnit (G_a • X).det := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_smul_matrix hGa hX)
  rw [mlChannelEst_def, ← Matrix.smul_mulVec, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ hGX, Matrix.one_mulVec]

/-- Normal-equations equivalence: for invertible `X` and `G_a ≠ 0`, `mlChannelEst G_a X r` equals
$(\overline{G_a} G_a)^{-1} (\mathbf{X}^{\mathrm{H}} \mathbf{X})^{-1} (\overline{G_a}
\mathbf{X}^{\mathrm{H}} \mathbf{r})$. -/
theorem mlChannelEst_eq_normalEquations {n : ℕ} {G_a : ℂ} (hGa : G_a ≠ 0)
    {X : Matrix (Fin n) (Fin n) ℂ} (hX : IsUnit X) (r : Fin n → ℂ) :
    mlChannelEst G_a X r =
      (star G_a * G_a)⁻¹ • ((Xᴴ * X)⁻¹ *ᵥ (star G_a • (Xᴴ *ᵥ r))) := by
  have hGX_det : IsUnit (G_a • X).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_smul_matrix hGa hX)
  have hXX_det : IsUnit (Xᴴ * X).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_conjTranspose_mul_self hX)
  have hGG : star G_a * G_a ≠ 0 := mul_ne_zero (star_ne_zero.mpr hGa) hGa
  have hmul : (Xᴴ * X) *ᵥ ((star G_a * G_a) • mlChannelEst G_a X r) =
      star G_a • (Xᴴ *ᵥ r) := by
    calc (Xᴴ * X) *ᵥ ((star G_a * G_a) • ((G_a • X)⁻¹ *ᵥ r))
        = (star G_a * G_a) • ((Xᴴ * X) *ᵥ ((G_a • X)⁻¹ *ᵥ r)) := by
          rw [Matrix.mulVec_smul]
      _ = star G_a • ((Xᴴ * (G_a • X)) *ᵥ ((G_a • X)⁻¹ *ᵥ r)) := by
          simp only [Matrix.mul_smul, Matrix.smul_mulVec, smul_smul]
      _ = star G_a • (Xᴴ *ᵥ (((G_a • X) * (G_a • X)⁻¹) *ᵥ r)) := by
          rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mulVec_mulVec]
      _ = star G_a • (Xᴴ *ᵥ r) := by
          rw [Matrix.mul_nonsing_inv _ hGX_det, Matrix.one_mulVec]
  have hinv := congrArg (fun v ↦ (Xᴴ * X)⁻¹ *ᵥ v) hmul
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hXX_det, Matrix.one_mulVec] at hinv
  have hsc := congrArg (fun v ↦ (star G_a * G_a)⁻¹ • v) hinv
  simpa only [smul_smul, inv_mul_cancel₀ hGG, one_smul] using hsc

/-- For a DD convolution matrix `ddConvMatrix X_DD` whose 2D unitary DFT has constant positive
modulus `c > 0`, the ML estimator reduces directly to scaled matched filtering. -/
theorem mlChannelEst_ddConvMatrix_of_const_norm {M N : ℕ} [NeZero M] [NeZero N]
    {G_a : ℂ} (hGa : G_a ≠ 0) (X_DD : Fin M × Fin N → ℂ) {c : ℝ} (hc_pos : 0 < c)
    (hc : ∀ ξ : Fin M × Fin N, ‖(Matrix.unitaryDFT2D M N *ᵥ X_DD) ξ‖ = c)
    (r : Fin (M * N) → ℂ) :
    mlChannelEst G_a (ddConvMatrix X_DD) r =
      (G_a * ((M * N : ℝ) * c ^ 2 : ℂ))⁻¹ • matchedFilterVec (ddConvMatrix X_DD) r := by
  have hX : IsUnit (ddConvMatrix X_DD) := isUnit_ddConvMatrix_of_const_norm_pos X_DD hc_pos hc
  have hgram := conjTranspose_mul_ddConvMatrix_of_const_norm X_DD c hc
  have hMN_ne : ((M * N : ℝ) * c ^ 2 : ℂ) ≠ 0 := by
    have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
    have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (mul_pos hM hN).ne')
      (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hc_pos.ne'))
  have hinv : ((ddConvMatrix X_DD)ᴴ * ddConvMatrix X_DD)⁻¹ =
      (((M * N : ℝ) * c ^ 2 : ℂ)⁻¹) • (1 : Matrix (Fin (M * N)) (Fin (M * N)) ℂ) := by
    rw [hgram]
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hMN_ne,
      one_smul]
  rw [mlChannelEst_eq_normalEquations hGa hX r, hinv, Matrix.smul_mulVec,
    Matrix.one_mulVec, ← matchedFilterVec_def, smul_smul, smul_smul]
  congr 1
  have hstar : star G_a ≠ 0 := star_ne_zero.mpr hGa
  field_simp [hGa, hstar, hMN_ne]

end ComplexML

/-! ### Real Linear Gaussian Model, OLS, Fisher Information, and Cramér–Rao Optimality -/

section RealGaussianCRB

private noncomputable def sigmaVar (σ : ℝ) : ℝ≥0 :=
  ⟨σ ^ 2, sq_nonneg σ⟩

@[simp]
private lemma coe_sigmaVar (σ : ℝ) : (sigmaVar σ : ℝ) = σ ^ 2 := rfl

private lemma sigmaVar_ne_zero {σ : ℝ} (hσ : 0 < σ) : sigmaVar σ ≠ 0 := by
  rw [← NNReal.coe_ne_zero, coe_sigmaVar]
  exact (sq_pos_of_pos hσ).ne'

private noncomputable def stdGaussVec (m : ℕ) (σ : ℝ) : Measure (Fin m → ℝ) :=
  Measure.pi fun _ : Fin m ↦ ProbabilityTheory.gaussianReal 0 (sigmaVar σ)

private instance instIsProbabilityMeasureStdGaussVec (m : ℕ) (σ : ℝ) :
    IsProbabilityMeasure (stdGaussVec m σ) := by
  dsimp [stdGaussVec]; infer_instance

/-- Real linear Gaussian observation model $Y = A\theta + w$ where
$w \sim \mathcal{N}(0, \sigma^2 I_m)$ as an independent product of `gaussianReal 0 ⟨σ^2, ...⟩`. -/
noncomputable def linearGaussianModel {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (σ : ℝ)
    (θ : Fin n → ℝ) : Measure (Fin m → ℝ) :=
  (Measure.pi fun _ : Fin m ↦ ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).map
    fun w ↦ A *ᵥ θ + w

theorem linearGaussianModel_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (σ : ℝ)
    (θ : Fin n → ℝ) :
    linearGaussianModel A σ θ =
      (Measure.pi fun _ : Fin m ↦
        ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).map
        fun w ↦ A *ᵥ θ + w := by rfl

private lemma linearGaussianModel_eq_stdGaussVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (σ : ℝ) (θ : Fin n → ℝ) :
    linearGaussianModel A σ θ = (stdGaussVec m σ).map fun w ↦ A *ᵥ θ + w :=
  rfl

/-- `linearGaussianModel A σ θ` is a probability measure on `Fin m → ℝ`. -/
instance instIsProbabilityMeasureLinearGaussianModel {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (σ : ℝ) (θ : Fin n → ℝ) :
    IsProbabilityMeasure (linearGaussianModel A σ θ) :=
  ⟨by rw [linearGaussianModel_eq_stdGaussVec, Measure.map_apply (by fun_prop) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

/-- Ordinary least-squares (OLS) estimator $(A^\top A)^{-1} A^\top y$. -/
noncomputable def olsEstimator {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) :
    Fin n → ℝ :=
  (Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ y)

theorem olsEstimator_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) :
    olsEstimator A y = (Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ y) := by rfl

@[simp, grind =]
theorem olsEstimator_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) (i : Fin n) :
    olsEstimator A y i = ((Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ y)) i := by rfl

private lemma continuous_mulVec {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    Continuous (fun y : Fin n → ℝ ↦ M *ᵥ y) := by
  refine continuous_pi fun i ↦ ?_
  change Continuous fun y : Fin n → ℝ ↦ ∑ j : Fin n, M i j * y j
  fun_prop

private lemma continuous_olsEstimator {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Continuous (olsEstimator A) := by
  rw [show olsEstimator A = fun y ↦ (Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ y) from rfl]
  exact (continuous_mulVec _).comp (continuous_mulVec _)

private lemma posDef_transpose_mul_self_of_injective {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : Function.Injective A.mulVec) : (Aᵀ * A).PosDef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.PosDef.conjTranspose_mul_self A hA

private lemma isUnit_transpose_mul_self_of_injective {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : Function.Injective A.mulVec) : IsUnit (Aᵀ * A) :=
  (posDef_transpose_mul_self_of_injective hA).isUnit

private lemma memLp_coord_stdGaussVec (m : ℕ) (σ : ℝ) (k : Fin m) :
    MemLp (fun w : Fin m → ℝ ↦ w k) 2 (stdGaussVec m σ) := by
  have hmp : MeasurePreserving (Function.eval k) (stdGaussVec m σ)
      (ProbabilityTheory.gaussianReal 0 (sigmaVar σ)) :=
    measurePreserving_eval _ k
  exact (memLp_id_gaussianReal (μ := 0) (v := sigmaVar σ) 2).comp_measurePreserving hmp

private lemma memLp_dotProduct_stdGaussVec {m : ℕ} (σ : ℝ) (u : Fin m → ℝ) :
    MemLp (fun w : Fin m → ℝ ↦ u ⬝ᵥ w) 2 (stdGaussVec m σ) := by
  have hsum : ∀ s : Finset (Fin m),
      MemLp (fun w : Fin m → ℝ ↦ ∑ k ∈ s, u k * w k) 2 (stdGaussVec m σ) := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert k s hk ih =>
        simp_rw [Finset.sum_insert hk]
        exact ((memLp_coord_stdGaussVec m σ k).const_mul (u k)).add ih
  exact hsum Finset.univ

private lemma integral_coord_stdGaussVec (m : ℕ) (σ : ℝ) (k : Fin m) :
    ∫ w : Fin m → ℝ, w k ∂(stdGaussVec m σ) = 0 := by
  rw [stdGaussVec, integral_eval]
  exact integral_id_gaussianReal

private lemma integral_coord_mul_stdGaussVec (m : ℕ) (σ : ℝ) (k l : Fin m) :
    ∫ w : Fin m → ℝ, w k * w l ∂(stdGaussVec m σ) = if k = l then σ ^ 2 else 0 := by
  by_cases hkl : k = l
  · subst hkl
    simp only [ite_true]
    have heq : (fun w : Fin m → ℝ ↦ w k * w k) = fun w ↦ (fun x : ℝ ↦ x ^ 2) (w k) := by
      ext w; ring
    have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ x ^ 2)
        (ProbabilityTheory.gaussianReal 0 (sigmaVar σ)) := by fun_prop
    rw [heq, stdGaussVec, integral_comp_eval (μ := fun _ : Fin m ↦
      ProbabilityTheory.gaussianReal 0 (sigmaVar σ)) hmeas]
    have hvar := variance_eq_sub
      (memLp_id_gaussianReal' (μ := 0) (v := sigmaVar σ) 2 ENNReal.ofNat_ne_top)
    rw [variance_id_gaussianReal] at hvar
    simp only [id_eq, Pi.pow_apply, integral_id_gaussianReal, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, sub_zero, coe_sigmaVar] at hvar
    exact hvar.symm
  · simp only [hkl, ite_false]
    let f : Fin m → ℝ → ℝ := fun r x ↦ if r = k then x else if r = l then x else 1
    have hprod : (fun w : Fin m → ℝ ↦ w k * w l) = fun w ↦ ∏ r : Fin m, f r (w r) := by
      ext w
      have h1 : ∏ r : Fin m, f r (w r) =
          w k * ∏ r ∈ Finset.univ.erase k, f r (w r) := by
        rw [← Finset.mul_prod_erase Finset.univ (fun r ↦ f r (w r)) (Finset.mem_univ k)]
        simp [f]
      have hl_mem : l ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨Ne.symm hkl, Finset.mem_univ l⟩
      have h2 : ∏ r ∈ Finset.univ.erase k, f r (w r) =
          w l * ∏ r ∈ (Finset.univ.erase k).erase l, f r (w r) := by
        rw [← Finset.mul_prod_erase (Finset.univ.erase k) (fun r ↦ f r (w r)) hl_mem]
        simp [f, Ne.symm hkl]
      have h3 : ∏ r ∈ (Finset.univ.erase k).erase l, f r (w r) = 1 := by
        refine Finset.prod_eq_one fun r hr ↦ ?_
        have hr1 : r ≠ l := (Finset.mem_erase.mp hr).1
        have hr2 : r ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
        simp [f, hr1, hr2]
      rw [h1, h2, h3, mul_one]
    rw [hprod, stdGaussVec, integral_fintype_prod_eq_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
    simp [f, integral_id_gaussianReal]

private lemma integral_dotProduct_mul_dotProduct_stdGaussVec {m : ℕ} (σ : ℝ) (u v : Fin m → ℝ) :
    ∫ w : Fin m → ℝ, (u ⬝ᵥ w) * (v ⬝ᵥ w) ∂(stdGaussVec m σ) = σ ^ 2 * (u ⬝ᵥ v) := by
  have hint : ∀ k l : Fin m,
      Integrable (fun w : Fin m → ℝ ↦ (u k * v l) * (w k * w l)) (stdGaussVec m σ) := fun k l ↦
    ((memLp_coord_stdGaussVec m σ k).integrable_mul (memLp_coord_stdGaussVec m σ l)).const_mul _
  have hsum : (fun w : Fin m → ℝ ↦ (u ⬝ᵥ w) * (v ⬝ᵥ w)) =
      fun w ↦ ∑ k : Fin m, ∑ l : Fin m, (u k * v l) * (w k * w l) := by
    ext w
    rw [dotProduct, dotProduct, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hsum, integral_finsetSum _ fun k _ ↦
      integrable_finsetSum _ fun l _ ↦ hint k l]
  simp_rw [integral_finsetSum _ fun l _ ↦ hint _ l, integral_const_mul,
    integral_coord_mul_stdGaussVec, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Square-integrability of every coordinate of `olsEstimator A` under `linearGaussianModel`. -/
theorem olsEstimator_memLp {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (σ : ℝ)
    (θ : Fin n → ℝ) (i : Fin n) :
    MemLp (fun y ↦ olsEstimator A y i) 2 (linearGaussianModel A σ θ) := by
  rw [linearGaussianModel_eq_stdGaussVec]
  have hcont : Continuous (fun y ↦ olsEstimator A y i) :=
    (continuous_apply i).comp (continuous_olsEstimator A)
  rw [memLp_map_measure_iff hcont.aestronglyMeasurable (by fun_prop)]
  let row : Fin m → ℝ := fun j ↦ ((Aᵀ * A)⁻¹ * Aᵀ) i j
  have hcomp : ((fun y ↦ olsEstimator A y i) ∘ fun w ↦ A *ᵥ θ + w) =
      fun w ↦ olsEstimator A (A *ᵥ θ) i + row ⬝ᵥ w := by
    ext w
    simp only [Function.comp_apply, olsEstimator_apply, Matrix.mulVec_add, Pi.add_apply]
    congr 1
    rw [Matrix.mulVec_mulVec]
    rfl
  rw [hcomp]
  exact (memLp_const _).add (memLp_dotProduct_stdGaussVec σ row)

/-- Coordinatewise unbiasedness of `olsEstimator` when `A.mulVec` is injective. -/
theorem integral_olsEstimator_apply {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : Function.Injective A.mulVec) (σ : ℝ) (θ : Fin n → ℝ) (i : Fin n) :
    ∫ y, olsEstimator A y i ∂(linearGaussianModel A σ θ) = θ i := by
  have hunit : IsUnit (Aᵀ * A).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_transpose_mul_self_of_injective hA)
  rw [linearGaussianModel_eq_stdGaussVec]
  have hcont : Continuous (fun y ↦ olsEstimator A y i) :=
    (continuous_apply i).comp (continuous_olsEstimator A)
  rw [integral_map (by fun_prop) hcont.aestronglyMeasurable]
  let K : Matrix (Fin n) (Fin m) ℝ := (Aᵀ * A)⁻¹ * Aᵀ
  have hlin : (fun w : Fin m → ℝ ↦ olsEstimator A (A *ᵥ θ + w) i) =
      fun w ↦ θ i + ∑ j : Fin m, K i j * w j := by
    ext w
    have hleft : (Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ (A *ᵥ θ)) = θ := by
      rw [Matrix.mulVec_mulVec θ Aᵀ A, Matrix.mulVec_mulVec θ (Aᵀ * A)⁻¹ (Aᵀ * A),
        Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
    simp only [olsEstimator_apply, Matrix.mulVec_add, hleft, Pi.add_apply]
    congr 1
    rw [Matrix.mulVec_mulVec]
    rfl
  rw [hlin, integral_add (integrable_const _) (integrable_finsetSum _ fun j _ ↦
      ((memLp_coord_stdGaussVec m σ j).integrable one_le_two).const_mul (K i j)),
    integral_const, probReal_univ, smul_eq_mul, one_mul,
    integral_finsetSum _ fun j _ ↦
      ((memLp_coord_stdGaussVec m σ j).integrable one_le_two).const_mul (K i j)]
  simp only [integral_const_mul, integral_coord_stdGaussVec, mul_zero, Finset.sum_const_zero,
    add_zero]

/-- Vector-valued unbiasedness of `olsEstimator` under `linearGaussianModel` when `A.mulVec` is
injective. -/
theorem integral_olsEstimator {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : Function.Injective A.mulVec) (σ : ℝ) (θ : Fin n → ℝ) :
    ∫ y, olsEstimator A y ∂(linearGaussianModel A σ θ) = θ := by
  have hint : Integrable (olsEstimator A) (linearGaussianModel A σ θ) := by
    rw [integrable_pi_iff]
    intro i
    exact (olsEstimator_memLp A σ θ i).integrable one_le_two
  ext i
  have heval := ContinuousLinearMap.integral_comp_comm (ContinuousLinearMap.proj (R := ℝ) i) hint
  simpa [ContinuousLinearMap.proj_apply] using
    heval.symm.trans (integral_olsEstimator_apply hA σ θ i)

/-- Exact covariance matrix of `olsEstimator A` under `linearGaussianModel`:
$\mathbb{E}[(\hat{\theta}_{\mathrm{OLS}, i} - \theta_i)(\hat{\theta}_{\mathrm{OLS}, j} - \theta_j)]
= \sigma^2 ((A^\top A)^{-1})_{i, j}$. -/
theorem integral_olsEstimator_sub_mul_sub {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : Function.Injective A.mulVec) (σ : ℝ) (θ : Fin n → ℝ) (i j : Fin n) :
    ∫ y, (olsEstimator A y i - θ i) * (olsEstimator A y j - θ j)
        ∂(linearGaussianModel A σ θ) = σ ^ 2 * (Aᵀ * A)⁻¹ i j := by
  have hunit : IsUnit (Aᵀ * A).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_transpose_mul_self_of_injective hA)
  let K : Matrix (Fin n) (Fin m) ℝ := (Aᵀ * A)⁻¹ * Aᵀ
  have hKKT : K * Kᵀ = (Aᵀ * A)⁻¹ := by
    have hsym : ((Aᵀ * A)⁻¹)ᵀ = (Aᵀ * A)⁻¹ :=
      ((posDef_transpose_mul_self_of_injective hA).isHermitian.isSymm).inv
    calc K * Kᵀ = ((Aᵀ * A)⁻¹ * Aᵀ) * (A * ((Aᵀ * A)⁻¹)ᵀ) := by
          simp only [K, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = (Aᵀ * A)⁻¹ * (Aᵀ * A) * (Aᵀ * A)⁻¹ := by
          rw [hsym]; simp only [Matrix.mul_assoc]
      _ = (Aᵀ * A)⁻¹ := by
          rw [Matrix.nonsing_inv_mul _ hunit, Matrix.one_mul]
  rw [linearGaussianModel_eq_stdGaussVec]
  have hcont : Continuous (fun y ↦ (olsEstimator A y i - θ i) * (olsEstimator A y j - θ j)) :=
    (((continuous_apply i).comp (continuous_olsEstimator A)).sub continuous_const).mul
      (((continuous_apply j).comp (continuous_olsEstimator A)).sub continuous_const)
  rw [integral_map (by fun_prop) hcont.aestronglyMeasurable]
  have hlin : (fun w : Fin m → ℝ ↦
      (olsEstimator A (A *ᵥ θ + w) i - θ i) * (olsEstimator A (A *ᵥ θ + w) j - θ j)) =
      fun w ↦ ((fun k ↦ K i k) ⬝ᵥ w) * ((fun k ↦ K j k) ⬝ᵥ w) := by
    ext w
    have hleft : (Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ (A *ᵥ θ)) = θ := by
      rw [Matrix.mulVec_mulVec θ Aᵀ A, Matrix.mulVec_mulVec θ (Aᵀ * A)⁻¹ (Aᵀ * A),
        Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
    simp only [olsEstimator_apply, Matrix.mulVec_add, hleft, Pi.add_apply, add_sub_cancel_left]
    rw [Matrix.mulVec_mulVec]
    rfl
  rw [hlin, integral_dotProduct_mul_dotProduct_stdGaussVec]
  congr 1
  rw [← hKKT, Matrix.mul_apply]
  rfl

/-- Exact variance of any linear functional `v ⬝ᵥ olsEstimator A y` under `linearGaussianModel`. -/
theorem variance_dotProduct_olsEstimator {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : Function.Injective A.mulVec) (σ : ℝ) (θ v : Fin n → ℝ) :
    ProbabilityTheory.variance (fun y ↦ v ⬝ᵥ olsEstimator A y)
        (linearGaussianModel A σ θ) =
      v ⬝ᵥ ((σ ^ 2 • (Aᵀ * A)⁻¹) *ᵥ v) := by
  let P := linearGaussianModel A σ θ
  have hmem : ∀ i : Fin n, MemLp (fun y ↦ olsEstimator A y i) 2 P :=
    olsEstimator_memLp A σ θ
  have hdot_mem : MemLp (fun y ↦ v ⬝ᵥ olsEstimator A y) 2 P := by
    have hsum : ∀ s : Finset (Fin n), MemLp (fun y ↦ ∑ i ∈ s, v i * olsEstimator A y i) 2 P := by
      intro s; classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih =>
          simp_rw [Finset.sum_insert hi]
          exact ((hmem i).const_mul (v i)).add ih
    exact hsum Finset.univ
  have hmean : ∫ y, v ⬝ᵥ olsEstimator A y ∂P = v ⬝ᵥ θ := by
    simp_rw [dotProduct]
    rw [integral_finsetSum _ fun i _ ↦
        ((hmem i).integrable one_le_two).const_mul (v i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_const_mul, integral_olsEstimator_apply hA σ θ i]
  rw [ProbabilityTheory.variance_eq_integral hdot_mem.aemeasurable, hmean]
  have hexp : (fun y : Fin m → ℝ ↦ (v ⬝ᵥ olsEstimator A y - v ⬝ᵥ θ) ^ 2) =
      fun y ↦ ∑ i : Fin n, ∑ j : Fin n,
        (v i * v j) * ((olsEstimator A y i - θ i) * (olsEstimator A y j - θ j)) := by
    ext y
    have hsub : v ⬝ᵥ olsEstimator A y - v ⬝ᵥ θ = ∑ i : Fin n, v i * (olsEstimator A y i - θ i) := by
      simp only [dotProduct, ← Finset.sum_sub_distrib, mul_sub]
    rw [hsub, sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hint_prod : ∀ i j : Fin n,
      Integrable (fun y ↦ (v i * v j) * ((olsEstimator A y i - θ i) * (olsEstimator A y j - θ j)))
        P := fun i j ↦
    (((hmem i).sub (memLp_const _)).integrable_mul ((hmem j).sub (memLp_const _))).const_mul _
  rw [hexp, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_prod i j]
  simp_rw [integral_finsetSum _ fun j _ ↦ hint_prod _ j, integral_const_mul]
  dsimp only [P]
  simp_rw [integral_olsEstimator_sub_mul_sub hA σ θ]
  simp only [dotProduct, Matrix.mulVec, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Explicit Gaussian log-likelihood score vector
$\nabla_\theta \ln p(y \mid \theta) = \sigma^{-2} A^\top (y - A\theta)$. -/
noncomputable def gaussianLogLikScore {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (σ : ℝ)
    (θ : Fin n → ℝ) (y : Fin m → ℝ) : Fin n → ℝ :=
  (σ ^ 2)⁻¹ • (Aᵀ *ᵥ (y - A *ᵥ θ))

theorem gaussianLogLikScore_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (σ : ℝ)
    (θ : Fin n → ℝ) (y : Fin m → ℝ) :
    gaussianLogLikScore A σ θ y = (σ ^ 2)⁻¹ • (Aᵀ *ᵥ (y - A *ᵥ θ)) := by rfl

@[simp, grind =]
theorem gaussianLogLikScore_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (σ : ℝ)
    (θ : Fin n → ℝ) (y : Fin m → ℝ) (i : Fin n) :
    gaussianLogLikScore A σ θ y i = (σ ^ 2)⁻¹ * (Aᵀ *ᵥ (y - A *ᵥ θ)) i := by rfl

private lemma continuous_gaussianLogLikScore {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (σ : ℝ)
    (θ : Fin n → ℝ) : Continuous (gaussianLogLikScore A σ θ) := by
  have h1 : Continuous fun y : Fin m → ℝ ↦ Aᵀ *ᵥ (y - A *ᵥ θ) :=
    (continuous_mulVec Aᵀ).comp (continuous_id.sub continuous_const)
  change Continuous fun y : Fin m → ℝ ↦ (σ ^ 2)⁻¹ • (Aᵀ *ᵥ (y - A *ᵥ θ))
  exact (continuous_const : Continuous fun _ : Fin m → ℝ ↦ (σ ^ 2)⁻¹).smul h1

private lemma continuous_dot_gaussianLogLikScore {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (σ : ℝ) (θ v : Fin n → ℝ) : Continuous (fun y ↦ v ⬝ᵥ gaussianLogLikScore A σ θ y) := by
  have := continuous_gaussianLogLikScore A σ θ
  simp only [dotProduct]
  fun_prop

/-- Explicit Gaussian Fisher information matrix $I(\theta) = \sigma^{-2} A^\top A$. -/
noncomputable def fisherMatrixGaussian {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (σ : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (σ ^ 2)⁻¹ • (Aᵀ * A)

theorem fisherMatrixGaussian_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (σ : ℝ) :
    fisherMatrixGaussian A σ = (σ ^ 2)⁻¹ • (Aᵀ * A) := by rfl

@[simp, grind =]
theorem fisherMatrixGaussian_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (σ : ℝ)
    (i j : Fin n) :
    fisherMatrixGaussian A σ i j = (σ ^ 2)⁻¹ * (Aᵀ * A) i j := by rfl

/-- `fisherMatrixGaussian A σ` is positive definite whenever `A.mulVec` is injective and `σ > 0`. -/
theorem posDef_fisherMatrixGaussian {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : Function.Injective A.mulVec) {σ : ℝ} (hσ : 0 < σ) :
    (fisherMatrixGaussian A σ).PosDef := by
  rw [fisherMatrixGaussian_def]
  exact (posDef_transpose_mul_self_of_injective hA).smul (inv_pos.mpr (sq_pos_of_pos hσ))

/-- Inverse of `fisherMatrixGaussian A σ` equals $\sigma^2 (A^\top A)^{-1}$. -/
theorem fisherMatrixGaussian_inv {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : Function.Injective A.mulVec) {σ : ℝ} (hσ : 0 < σ) :
    (fisherMatrixGaussian A σ)⁻¹ = σ ^ 2 • (Aᵀ * A)⁻¹ := by
  have hunit : IsUnit (Aᵀ * A).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_transpose_mul_self_of_injective hA)
  have hσ2 : σ ^ 2 ≠ 0 := (sq_pos_of_pos hσ).ne'
  rw [fisherMatrixGaussian_def]
  apply Matrix.inv_eq_right_inv
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hσ2, one_smul,
    Matrix.mul_nonsing_inv _ hunit]

private lemma memLp_gaussianLogLikScore_dot {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (σ : ℝ) (θ v : Fin n → ℝ) :
    MemLp (fun y ↦ v ⬝ᵥ gaussianLogLikScore A σ θ y) 2 (linearGaussianModel A σ θ) := by
  rw [linearGaussianModel_eq_stdGaussVec]
  rw [memLp_map_measure_iff (continuous_dot_gaussianLogLikScore A σ θ v).aestronglyMeasurable
    (by fun_prop)]
  have hcomp : ((fun y ↦ v ⬝ᵥ gaussianLogLikScore A σ θ y) ∘ fun w ↦ A *ᵥ θ + w) =
      fun w ↦ ((σ ^ 2)⁻¹ • (A *ᵥ v)) ⬝ᵥ w := by
    ext w
    simp only [Function.comp_apply, gaussianLogLikScore_def, add_sub_cancel_left,
      dotProduct_smul, smul_eq_mul, Matrix.dotProduct_mulVec]
    rw [← Matrix.mulVec_transpose, Matrix.transpose_transpose]
    simp only [smul_dotProduct, smul_eq_mul]
  rw [hcomp]
  exact memLp_dotProduct_stdGaussVec σ ((σ ^ 2)⁻¹ • (A *ᵥ v))

/-- Continuous linear score operator `v ↦ v ⬝ᵥ gaussianLogLikScore A σ θ` in
`Lp ℝ 2 (linearGaussianModel A σ θ)`. -/
noncomputable def gaussianScoreOp {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (σ : ℝ)
    (θ : Fin n → ℝ) :
    (Fin n → ℝ) →L[ℝ] Lp ℝ 2 (linearGaussianModel A σ θ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦
        (memLp_gaussianLogLikScore_dot A σ θ v).toLp (fun y ↦ v ⬝ᵥ gaussianLogLikScore A σ θ y)
      map_add' := fun u v ↦ by
        rw [Lp.ext_iff]
        filter_upwards [(memLp_gaussianLogLikScore_dot A σ θ (u + v)).coeFn_toLp,
          Lp.coeFn_add
            ((memLp_gaussianLogLikScore_dot A σ θ u).toLp
              (fun y ↦ u ⬝ᵥ gaussianLogLikScore A σ θ y))
            ((memLp_gaussianLogLikScore_dot A σ θ v).toLp
              (fun y ↦ v ⬝ᵥ gaussianLogLikScore A σ θ y)),
          (memLp_gaussianLogLikScore_dot A σ θ u).coeFn_toLp,
          (memLp_gaussianLogLikScore_dot A σ θ v).coeFn_toLp] with y hy1 hyadd hyu hyv
        rw [hy1, hyadd, Pi.add_apply, hyu, hyv, add_dotProduct]
      map_smul' := fun c v ↦ by
        rw [RingHom.id_apply, Lp.ext_iff]
        filter_upwards [(memLp_gaussianLogLikScore_dot A σ θ (c • v)).coeFn_toLp,
          Lp.coeFn_smul c
            ((memLp_gaussianLogLikScore_dot A σ θ v).toLp
              (fun y ↦ v ⬝ᵥ gaussianLogLikScore A σ θ y)),
          (memLp_gaussianLogLikScore_dot A σ θ v).coeFn_toLp] with y hy1 hysmul hyv
        rw [hy1, hysmul, Pi.smul_apply, hyv, smul_eq_mul, smul_dotProduct, smul_eq_mul] }

/-- Definitional unfolding of `gaussianScoreOp A σ θ v` into `MemLp.toLp`. -/
theorem gaussianScoreOp_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (σ : ℝ)
    (θ v : Fin n → ℝ)
    (h : MemLp (fun y ↦ v ⬝ᵥ gaussianLogLikScore A σ θ y) 2 (linearGaussianModel A σ θ)) :
    gaussianScoreOp A σ θ v = h.toLp (fun y ↦ v ⬝ᵥ gaussianLogLikScore A σ θ y) := by rfl

/-- Almost-everywhere equality between `gaussianScoreOp A σ θ v` and the pointwise score inner
product `v ⬝ᵥ gaussianLogLikScore A σ θ`. -/
theorem gaussianScoreOp_ae_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (σ : ℝ)
    (θ v : Fin n → ℝ) :
    (gaussianScoreOp A σ θ v : (Fin m → ℝ) → ℝ) =ᵐ[linearGaussianModel A σ θ]
      fun y ↦ v ⬝ᵥ gaussianLogLikScore A σ θ y :=
  (memLp_gaussianLogLikScore_dot A σ θ v).coeFn_toLp

/-- The coordinate Fisher information matrix of `gaussianScoreOp A σ θ` equals
`fisherMatrixGaussian A σ = (σ ^ 2)⁻¹ • (Aᵀ * A)`. -/
theorem fisherMatrix_gaussianScoreOp {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (σ : ℝ)
    (hσ : 0 < σ) (θ : Fin n → ℝ) :
    InformationTheory.fisherMatrix (gaussianScoreOp A σ θ) = fisherMatrixGaussian A σ := by
  ext i j
  rw [InformationTheory.fisherMatrix_apply_eq_integral]
  have hcongr : ∫ y, (gaussianScoreOp A σ θ (Pi.single i 1)) y *
        (gaussianScoreOp A σ θ (Pi.single j 1)) y ∂(linearGaussianModel A σ θ) =
      ∫ y, ((Pi.single i (1 : ℝ)) ⬝ᵥ gaussianLogLikScore A σ θ y) *
        ((Pi.single j (1 : ℝ)) ⬝ᵥ gaussianLogLikScore A σ θ y)
          ∂(linearGaussianModel A σ θ) := by
    refine integral_congr_ae ?_
    filter_upwards [gaussianScoreOp_ae_eq A σ θ (Pi.single i 1),
      gaussianScoreOp_ae_eq A σ θ (Pi.single j 1)] with y hyi hyj
    rw [hyi, hyj]
  rw [hcongr, linearGaussianModel_eq_stdGaussVec]
  have hcont : Continuous (fun y ↦ ((Pi.single i (1 : ℝ)) ⬝ᵥ gaussianLogLikScore A σ θ y) *
      ((Pi.single j (1 : ℝ)) ⬝ᵥ gaussianLogLikScore A σ θ y)) :=
    (continuous_dot_gaussianLogLikScore A σ θ _).mul (continuous_dot_gaussianLogLikScore A σ θ _)
  rw [integral_map (by fun_prop) hcont.aestronglyMeasurable]
  have hsub : (fun w : Fin m → ℝ ↦
      ((Pi.single i (1 : ℝ)) ⬝ᵥ gaussianLogLikScore A σ θ (A *ᵥ θ + w)) *
        ((Pi.single j (1 : ℝ)) ⬝ᵥ gaussianLogLikScore A σ θ (A *ᵥ θ + w))) =
      fun w ↦ (σ ^ 2)⁻¹ ^ 2 *
        ((((A *ᵥ Pi.single i 1) ⬝ᵥ w) * ((A *ᵥ Pi.single j 1) ⬝ᵥ w))) := by
    ext w
    have hdot : ∀ e : Fin n → ℝ, e ⬝ᵥ gaussianLogLikScore A σ θ (A *ᵥ θ + w) =
        (σ ^ 2)⁻¹ * ((A *ᵥ e) ⬝ᵥ w) := fun e ↦ by
      simp only [gaussianLogLikScore_def, add_sub_cancel_left, dotProduct_smul, smul_eq_mul,
        Matrix.dotProduct_mulVec]
      rw [← Matrix.mulVec_transpose, Matrix.transpose_transpose]
    rw [hdot (Pi.single i 1), hdot (Pi.single j 1)]
    ring
  rw [hsub, integral_const_mul, integral_dotProduct_mul_dotProduct_stdGaussVec]
  have hAi : (A *ᵥ Pi.single i (1 : ℝ)) ⬝ᵥ (A *ᵥ Pi.single j (1 : ℝ)) = (Aᵀ * A) i j := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec]
    simp [dotProduct, Matrix.mulVec, Pi.single_apply, Matrix.mul_apply, mul_comm]
  rw [hAi, fisherMatrixGaussian_apply]
  have hσ2 : σ ^ 2 ≠ 0 := (sq_pos_of_pos hσ).ne'
  field_simp [hσ2]

private lemma stdGaussVec_map_add_eq_withDensity {m : ℕ} (σ : ℝ) (hσ : 0 < σ) (u : Fin m → ℝ) :
    (stdGaussVec m σ).map (fun w ↦ w + u) =
      (stdGaussVec m σ).withDensity fun w ↦
        ENNReal.ofReal (Real.exp ((σ ^ 2)⁻¹ * (u ⬝ᵥ w) - 2⁻¹ * (σ ^ 2)⁻¹ * (u ⬝ᵥ u))) := by
  let v₀ : ℝ≥0 := sigmaVar σ
  have hv₀ : v₀ ≠ 0 := sigmaVar_ne_zero hσ
  let r : Fin m → ℝ → ℝ := fun i x ↦
    Real.exp ((σ ^ 2)⁻¹ * (u i * x) - 2⁻¹ * (σ ^ 2)⁻¹ * (u i) ^ 2)
  have hr_pos : ∀ i x, 0 ≤ r i x := fun i x ↦ (Real.exp_pos _).le
  have hr_eq : ∀ i x, gaussianPDFReal 0 v₀ x * r i x = gaussianPDFReal (u i) v₀ x := fun i x ↦ by
    simp only [gaussianPDFReal, sub_zero, r, v₀, coe_sigmaVar]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    have hσ2 : σ ^ 2 ≠ 0 := (sq_pos_of_pos hσ).ne'
    field_simp [hσ2]
    ring
  have hr_int : ∀ i : Fin m, Integrable (r i) (gaussianReal 0 v₀) := fun i ↦ by
    rw [gaussianReal_of_var_ne_zero 0 hv₀,
      integrable_withDensity_iff (measurable_gaussianPDF 0 v₀)
        (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)]
    refine (integrable_gaussianPDFReal (u i) v₀).congr (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [toReal_gaussianPDF, mul_comm, hr_eq i x]
  have hr_prod : (fun w : Fin m → ℝ ↦
      Real.exp ((σ ^ 2)⁻¹ * (u ⬝ᵥ w) - 2⁻¹ * (σ ^ 2)⁻¹ * (u ⬝ᵥ u))) =
      fun w ↦ ∏ i : Fin m, r i (w i) := by
    ext w
    rw [← Real.exp_sum]
    congr 1
    simp only [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  let ν : Measure (Fin m → ℝ) := Measure.pi fun i : Fin m ↦ gaussianReal (u i) v₀
  have h1 : ν = (stdGaussVec m σ).map (fun w ↦ w + u) := by
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [Measure.map_apply (by fun_prop) (MeasurableSet.univ_pi hs)]
    have hpre : (fun w : Fin m → ℝ ↦ w + u) ⁻¹' (Set.univ.pi s) =
        Set.univ.pi fun i ↦ (fun x ↦ x + u i) ⁻¹' s i := by
      ext w; simp
    rw [hpre]
    dsimp only [stdGaussVec, v₀]
    rw [Measure.pi_pi]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Measure.map_apply (by fun_prop) (hs i), gaussianReal_map_add_const, zero_add]
  have h2 : ν = (stdGaussVec m σ).withDensity fun w ↦
      ENNReal.ofReal (Real.exp ((σ ^ 2)⁻¹ * (u ⬝ᵥ w) - 2⁻¹ * (σ ^ 2)⁻¹ * (u ⬝ᵥ u))) := by
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
    have hind : ∫⁻ w in Set.univ.pi s,
          ENNReal.ofReal (Real.exp ((σ ^ 2)⁻¹ * (u ⬝ᵥ w) - 2⁻¹ * (σ ^ 2)⁻¹ * (u ⬝ᵥ u)))
          ∂(stdGaussVec m σ) =
        ∫⁻ w, ENNReal.ofReal (∏ i : Fin m, (s i).indicator (r i) (w i)) ∂(stdGaussVec m σ) := by
      rw [← lintegral_indicator (MeasurableSet.univ_pi hs)]
      refine lintegral_congr_ae (ae_of_all _ fun w ↦ ?_)
      by_cases hw : w ∈ Set.univ.pi s
      · have hw' : ∀ i, w i ∈ s i := fun i ↦ hw i (Set.mem_univ i)
        rw [Set.indicator_of_mem hw, congrFun hr_prod w]
        congr 1
        exact Finset.prod_congr rfl fun i _ ↦ (Set.indicator_of_mem (hw' i) (r i)).symm
      · simp only [Set.mem_univ_pi, not_forall] at hw
        rcases hw with ⟨i, hi⟩
        have hnot : w ∉ Set.univ.pi s := by simpa using ⟨i, hi⟩
        have hzero : ∏ j : Fin m, (s j).indicator (r j) (w j) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Set.indicator_of_notMem hi])
        simp [hnot, hzero]
    have hf_int : ∀ i : Fin m, Integrable ((s i).indicator (r i)) (gaussianReal 0 v₀) := fun i ↦
      (hr_int i).indicator (hs i)
    rw [hind]
    dsimp only [stdGaussVec, v₀]
    rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod hf_int)
        (ae_of_all _ fun w ↦ Finset.prod_nonneg fun i _ ↦
          Set.indicator_nonneg (fun x _ ↦ hr_pos i x) _),
      integral_fintype_prod_eq_prod]
    have hprod_pos : ∀ i : Fin m, 0 ≤ ∫ x, (s i).indicator (r i) x ∂gaussianReal 0 v₀ := fun i ↦
      integral_nonneg fun x ↦ Set.indicator_nonneg (fun _ _ ↦ hr_pos i _) _
    rw [ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ hprod_pos i)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hind_eq : (fun x ↦ ENNReal.ofReal ((s i).indicator (r i) x)) =
        (s i).indicator (fun x ↦ ENNReal.ofReal (r i x)) := by
      ext x; by_cases hx : x ∈ s i <;> simp [hx]
    have hm_r : Measurable (fun x ↦ ENNReal.ofReal (r i x)) :=
      (by fun_prop : Continuous (fun x ↦ r i x)).measurable.ennreal_ofReal
    rw [ofReal_integral_eq_lintegral_ofReal (hf_int i)
        (ae_of_all _ fun x ↦ Set.indicator_nonneg (fun _ _ ↦ hr_pos i _) _),
      hind_eq, lintegral_indicator (hs i),
      gaussianReal_apply (u i) hv₀ (s i),
      gaussianReal_of_var_ne_zero 0 hv₀,
      setLIntegral_withDensity_eq_setLIntegral_mul _ (measurable_gaussianPDF 0 v₀) hm_r (hs i)]
    refine setLIntegral_congr_fun (hs i) (fun x _ ↦ ?_)
    rw [Pi.mul_apply, gaussianPDF_def, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
      hr_eq i x]
    rfl
  exact h1.symm.trans h2

private lemma integrable_exp_dotProduct_stdGaussVec {m : ℕ} (σ : ℝ) (c : Fin m → ℝ) :
    Integrable (fun w : Fin m → ℝ ↦ Real.exp (c ⬝ᵥ w)) (stdGaussVec m σ) := by
  have heq : (fun w : Fin m → ℝ ↦ Real.exp (c ⬝ᵥ w)) =
      fun w ↦ ∏ i : Fin m, Real.exp (c i * w i) := by
    ext w; simp [dotProduct, Real.exp_sum]
  rw [heq, stdGaussVec]
  exact Integrable.fintype_prod fun i ↦ integrable_exp_mul_gaussianReal (c i)

private lemma memLp_two_exp_dotProduct_stdGaussVec {m : ℕ} (σ : ℝ) (c : Fin m → ℝ) :
    MemLp (fun w : Fin m → ℝ ↦ Real.exp (c ⬝ᵥ w)) 2 (stdGaussVec m σ) := by
  rw [memLp_two_iff_integrable_sq (by fun_prop)]
  have hsq : (fun w : Fin m → ℝ ↦ Real.exp (c ⬝ᵥ w) ^ 2) =
      fun w ↦ Real.exp ((2 • c) ⬝ᵥ w) := by
    ext w
    rw [← Real.exp_nat_mul]
    congr 1
    simp [dotProduct, Finset.mul_sum, mul_assoc]
  rw [hsq]
  exact integrable_exp_dotProduct_stdGaussVec σ (2 • c)

private lemma memLp_two_abs_add_mul_exp_stdGaussVec {m : ℕ} (σ : ℝ) (q : Fin m → ℝ) {c : ℝ}
    (hc_nn : 0 ≤ c) :
    MemLp (fun w : Fin m → ℝ ↦
      (|q ⬝ᵥ w| + 2 * c) * (Real.exp (q ⬝ᵥ w) + Real.exp (-(q ⬝ᵥ w))))
      2 (stdGaussVec m σ) := by
  have hq_cont : Continuous (fun w : Fin m → ℝ ↦ q ⬝ᵥ w) := by
    simp only [dotProduct]; fun_prop
  have hexp_int : ∀ k : ℝ,
      Integrable (fun w : Fin m → ℝ ↦ Real.exp (k * (q ⬝ᵥ w))) (stdGaussVec m σ) := fun k ↦ by
    have heq : (fun w : Fin m → ℝ ↦ Real.exp (k * (q ⬝ᵥ w))) =
        fun w ↦ Real.exp ((k • q) ⬝ᵥ w) := by
      ext w; simp [smul_dotProduct, smul_eq_mul]
    rw [heq]
    exact integrable_exp_dotProduct_stdGaussVec σ (k • q)
  have hdom : Integrable (fun w : Fin m → ℝ ↦
      16 * (Real.exp (4 * (q ⬝ᵥ w)) + Real.exp ((-4) * (q ⬝ᵥ w))) +
        16 * c ^ 2 * (Real.exp (2 * (q ⬝ᵥ w)) + Real.exp ((-2) * (q ⬝ᵥ w))))
      (stdGaussVec m σ) :=
    (((hexp_int 4).add (hexp_int (-4))).const_mul 16).add
      (((hexp_int 2).add (hexp_int (-2))).const_mul (16 * c ^ 2))
  rw [memLp_two_iff_integrable_sq (by fun_prop)]
  refine hdom.mono' (by fun_prop) (ae_of_all _ fun w ↦ ?_)
  set x := Real.exp (q ⬝ᵥ w)
  set y := Real.exp (-(q ⬝ᵥ w))
  have hx_pos : 0 < x := Real.exp_pos _
  have hy_pos : 0 < y := Real.exp_pos _
  have habs_exp : |q ⬝ᵥ w| ≤ x + y := by
    have h1' : q ⬝ᵥ w + 1 ≤ x := Real.add_one_le_exp (q ⬝ᵥ w)
    have h2' : -(q ⬝ᵥ w) + 1 ≤ y := Real.add_one_le_exp (-(q ⬝ᵥ w))
    rw [abs_le]; constructor <;> linarith
  have hsq1 : ((|q ⬝ᵥ w| + 2 * c) * (x + y)) ^ 2 ≤ ((x + y + 2 * c) * (x + y)) ^ 2 := by
    gcongr
  have hsq2 : ((x + y + 2 * c) * (x + y)) ^ 2 ≤ 2 * (x + y) ^ 4 + 8 * c ^ 2 * (x + y) ^ 2 := by
    have h1' : (x + y + 2 * c) * (x + y) = (x + y) ^ 2 + 2 * c * (x + y) := by ring
    rw [h1']
    nlinarith [sq_nonneg ((x + y) ^ 2 - 2 * c * (x + y))]
  have hsq3 : (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by nlinarith [sq_nonneg (x - y)]
  have hsq4 : (x + y) ^ 4 ≤ 8 * (x ^ 4 + y ^ 4) := by
    have h2' : ((x + y) ^ 2) ^ 2 ≤ (2 * (x ^ 2 + y ^ 2)) ^ 2 := by
      gcongr
    have h4' : (2 * (x ^ 2 + y ^ 2)) ^ 2 ≤ 8 * (x ^ 4 + y ^ 4) := by
      nlinarith [sq_nonneg (x ^ 2 - y ^ 2)]
    linarith [show (x + y) ^ 4 = ((x + y) ^ 2) ^ 2 by ring]
  have hx2 : x ^ 2 = Real.exp (2 * (q ⬝ᵥ w)) := by rw [← Real.exp_nat_mul]; simp
  have hy2 : y ^ 2 = Real.exp ((-2) * (q ⬝ᵥ w)) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hx4 : x ^ 4 = Real.exp (4 * (q ⬝ᵥ w)) := by rw [← Real.exp_nat_mul]; simp
  have hy4 : y ^ 4 = Real.exp ((-4) * (q ⬝ᵥ w)) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [Real.norm_of_nonneg (sq_nonneg _), ← hx2, ← hy2, ← hx4, ← hy4]
  nlinarith

private lemma hasCovWithGaussianScore_of_unbiased {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {σ : ℝ} (hσ : 0 < σ) {θ : Fin n → ℝ} {T : (Fin m → ℝ) → (Fin n → ℝ)}
    (hT_mem : ∀ a : Fin n, MemLp (fun y ↦ T y a) 2 (linearGaussianModel A σ θ))
    (hT_unbiased : ∀ (θ' : Fin n → ℝ) (a : Fin n),
      ∫ y, T y a ∂(linearGaussianModel A σ θ') = θ' a) :
    ∀ (v w : Fin n → ℝ),
      w ⬝ᵥ v =
        ∫ y, (w ⬝ᵥ (T y - fun a ↦ ∫ z, T z a ∂(linearGaussianModel A σ θ))) *
          (gaussianScoreOp A σ θ v) y ∂(linearGaussianModel A σ θ) := by
  let P := linearGaussianModel A σ θ
  have hmean : (fun a : Fin n ↦ ∫ z, T z a ∂P) = θ := funext (hT_unbiased θ)
  rw [hmean]
  have hcoord : ∀ (v : Fin n → ℝ) (a : Fin n),
      v a = ∫ y, (T y a - θ a) * (v ⬝ᵥ gaussianLogLikScore A σ θ y) ∂P := by
    intro v a
    let u : Fin m → ℝ := A *ᵥ v
    let q : Fin m → ℝ := (σ ^ 2)⁻¹ • u
    let s : (Fin m → ℝ) → ℝ := fun w ↦ q ⬝ᵥ w
    let c : ℝ := 2⁻¹ * (σ ^ 2)⁻¹ * (u ⬝ᵥ u)
    have hc_nn : 0 ≤ c := by
      have : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (u i)
      dsimp only [c]; positivity
    have hs_eq : ∀ w, (σ ^ 2)⁻¹ * (u ⬝ᵥ w) = s w := fun w ↦ by
      simp [s, q, smul_dotProduct, smul_eq_mul]
    let g : (Fin m → ℝ) → ℝ := fun w ↦ T (A *ᵥ θ + w) a - θ a
    have hg_mem : MemLp g 2 (stdGaussVec m σ) := by
      have hsub : MemLp (fun y ↦ T y a - θ a) 2 P := (hT_mem a).sub (memLp_const _)
      dsimp only [P] at hsub
      rw [linearGaussianModel_eq_stdGaussVec] at hsub
      exact (memLp_map_measure_iff hsub.aestronglyMeasurable (by fun_prop)).mp hsub
    let F : ℝ → (Fin m → ℝ) → ℝ := fun t w ↦ g w * Real.exp (t * s w - t ^ 2 * c)
    let F' : ℝ → (Fin m → ℝ) → ℝ := fun t w ↦ g w * ((s w - 2 * t * c) *
      Real.exp (t * s w - t ^ 2 * c))
    let bound : (Fin m → ℝ) → ℝ := fun w ↦
      |g w| * ((|s w| + 2 * c) * (Real.exp (s w) + Real.exp (-s w)))
    have hbound_int : Integrable bound (stdGaussVec m σ) :=
      hg_mem.norm.integrable_mul (memLp_two_abs_add_mul_exp_stdGaussVec σ q hc_nn)
    have hq_cont : Continuous s := by
      dsimp only [s]; simp only [dotProduct]; fun_prop
    have hF_meas : ∀ t : ℝ, AEStronglyMeasurable (F t) (stdGaussVec m σ) := fun t ↦
      hg_mem.aestronglyMeasurable.mul
        ((by fun_prop : Continuous fun w : Fin m → ℝ ↦
            Real.exp (t * s w - t ^ 2 * c)).aestronglyMeasurable)
    have hF'_meas : AEStronglyMeasurable (F' 0) (stdGaussVec m σ) :=
      hg_mem.aestronglyMeasurable.mul
        ((by fun_prop : Continuous fun w : Fin m → ℝ ↦
            (s w - 2 * 0 * c) * Real.exp (0 * s w - 0 ^ 2 * c)).aestronglyMeasurable)
    have hF_int : Integrable (F 0) (stdGaussVec m σ) := by
      simpa [F] using hg_mem.integrable one_le_two
    have hderiv_le : ∀ᵐ w ∂(stdGaussVec m σ), ∀ t ∈ Metric.ball (0 : ℝ) 1, ‖F' t w‖ ≤ bound w :=
      ae_of_all _ fun w t ht ↦ by
        have ht_abs : |t| < 1 := by simpa [Real.dist_eq] using ht
        have hexp_le : Real.exp (t * s w - t ^ 2 * c) ≤ Real.exp (s w) + Real.exp (-s w) := by
          have hts : t * s w ≤ |s w| := by
            calc t * s w ≤ |t * s w| := le_abs_self _
              _ = |t| * |s w| := abs_mul _ _
              _ ≤ 1 * |s w| := mul_le_mul_of_nonneg_right ht_abs.le (abs_nonneg _)
              _ = |s w| := one_mul _
          have h1' : t * s w - t ^ 2 * c ≤ |s w| := by nlinarith [sq_nonneg t]
          have h2' : Real.exp |s w| ≤ Real.exp (s w) + Real.exp (-s w) := by
            rcases abs_cases (s w) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;>
              linarith [Real.exp_pos (s w), Real.exp_pos (-s w)]
          exact (Real.exp_le_exp.mpr h1').trans h2'
        have hlin_le : |s w - 2 * (t * c)| ≤ |s w| + 2 * c := by
          calc |s w - 2 * (t * c)| ≤ |s w| + |2 * (t * c)| := abs_sub _ _
            _ = |s w| + 2 * (|t| * c) := by
                rw [abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2), abs_of_nonneg hc_nn]
            _ ≤ |s w| + 2 * (1 * c) := by gcongr
            _ = |s w| + 2 * c := by ring
        dsimp only [F', bound]
        rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (Real.exp_pos _), mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul hlin_le hexp_le (Real.exp_pos _).le
            (add_nonneg (abs_nonneg _) (by positivity)))
          (abs_nonneg _)
    have hderiv_pt : ∀ᵐ w ∂(stdGaussVec m σ), ∀ t ∈ Metric.ball (0 : ℝ) 1,
        HasDerivAt (fun t' ↦ F t' w) (F' t w) t := ae_of_all _ fun w t _ ↦ by
      have harg : HasDerivAt (fun t' : ℝ ↦ t' * s w - t' ^ 2 * c) (s w - 2 * t * c) t := by
        have h1' := (hasDerivAt_id t).mul_const (s w)
        have h2' := (hasDerivAt_pow 2 t).mul_const c
        have hsub := h1'.sub h2'
        refine hsub.congr_deriv ?_
        simp
      exact ((harg.exp).const_mul (g w)).congr_deriv (by ring)
    have hleib := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds 0 zero_lt_one) (Filter.Eventually.of_forall hF_meas)
      hF_int hF'_meas hderiv_le hbound_int hderiv_pt
    have hval : ∀ t : ℝ, ∫ w, F t w ∂(stdGaussVec m σ) = t * v a := fun t ↦ by
      have hdens := stdGaussVec_map_add_eq_withDensity σ hσ (t • u)
      have hrhs_eq : (fun w : Fin m → ℝ ↦
          ENNReal.ofReal (Real.exp ((σ ^ 2)⁻¹ * ((t • u) ⬝ᵥ w) -
            2⁻¹ * (σ ^ 2)⁻¹ * ((t • u) ⬝ᵥ (t • u))))) =
          fun w ↦ ENNReal.ofReal (Real.exp (t * s w - t ^ 2 * c)) := by
        ext w; congr 2
        simp only [s, q, c, smul_dotProduct, dotProduct_smul, smul_eq_mul]
        ring
      have hmap_int : Integrable (fun w ↦ g w) ((stdGaussVec m σ).map fun w ↦ w + t • u) := by
        rw [hdens, hrhs_eq]
        rw [integrable_withDensity_iff (by fun_prop)
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
        have hF_lp : Integrable (F t) (stdGaussVec m σ) := by
          have hexp_mem : MemLp (fun w ↦ Real.exp (t * s w - t ^ 2 * c)) 2 (stdGaussVec m σ) := by
            have heq : (fun w ↦ Real.exp (t * s w - t ^ 2 * c)) =
                fun w ↦ Real.exp (-t ^ 2 * c) * Real.exp ((t • q) ⬝ᵥ w) := by
              ext w
              rw [← Real.exp_add]
              congr 1
              simp [s, smul_dotProduct, smul_eq_mul]; ring
            rw [heq]
            exact (memLp_two_exp_dotProduct_stdGaussVec σ _).const_mul _
          exact hg_mem.integrable_mul hexp_mem
        refine hF_lp.congr (ae_of_all _ fun w ↦ ?_)
        dsimp only [F]
        rw [ENNReal.toReal_ofReal (Real.exp_pos _).le]
      have hpush : ∫ w, F t w ∂(stdGaussVec m σ) =
          ∫ w, g (w + t • u) ∂(stdGaussVec m σ) := by
        calc ∫ w, F t w ∂(stdGaussVec m σ)
            = ∫ w, (ENNReal.ofReal (Real.exp (t * s w - t ^ 2 * c))).toReal • g w
                ∂(stdGaussVec m σ) := by
              refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
              dsimp only [F]
              rw [smul_eq_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, mul_comm]
          _ = ∫ w, g w ∂((stdGaussVec m σ).withDensity fun w ↦
                ENNReal.ofReal (Real.exp (t * s w - t ^ 2 * c))) := by
              rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
                (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
          _ = ∫ w, g w ∂((stdGaussVec m σ).map fun w ↦ w + t • u) := by
              rw [← hrhs_eq, ← hdens]
          _ = ∫ w, g (w + t • u) ∂(stdGaussVec m σ) := by
              rw [integral_map (by fun_prop) hmap_int.aestronglyMeasurable]
      have hg_shift : (fun w : Fin m → ℝ ↦ g (w + t • u)) =
          fun w ↦ T (A *ᵥ (θ + t • v) + w) a - θ a := by
        ext w
        dsimp only [g, u]
        rw [Matrix.mulVec_add, Matrix.mulVec_smul]
        congr 2
        abel
      have hg_shift_int : Integrable (fun w ↦ g (w + t • u)) (stdGaussVec m σ) := by
        have hm : AEMeasurable (fun w : Fin m → ℝ ↦ w + t • u) (stdGaussVec m σ) := by fun_prop
        exact (integrable_map_measure hmap_int.aestronglyMeasurable hm).mp hmap_int
      have hTa_int : Integrable (fun w ↦ T (A *ᵥ (θ + t • v) + w) a) (stdGaussVec m σ) := by
        have h1 : (fun w : Fin m → ℝ ↦ T (A *ᵥ (θ + t • v) + w) a) =
            fun w ↦ g (w + t • u) + θ a := funext fun w ↦ by
          rw [congrFun hg_shift w]; ring
        rw [h1]
        exact hg_shift_int.add (integrable_const _)
      have htheta : ∫ w, T (A *ᵥ (θ + t • v) + w) a ∂(stdGaussVec m σ) = (θ + t • v) a := by
        have h := hT_unbiased (θ + t • v) a
        rw [linearGaussianModel_eq_stdGaussVec] at h
        let e : (Fin m → ℝ) ≃ₜ (Fin m → ℝ) := Homeomorph.addLeft (A *ᵥ (θ + t • v))
        have he_eq : (fun w : Fin m → ℝ ↦ A *ᵥ (θ + t • v) + w) = e := rfl
        rw [he_eq] at h
        have hmp_symm : MeasurePreserving e.symm ((stdGaussVec m σ).map e) (stdGaussVec m σ) :=
          ⟨e.symm.continuous.measurable, by
            rw [Measure.map_map e.symm.continuous.measurable e.continuous.measurable]
            have hcomp : (e.symm ∘ e) = id := funext fun w ↦ e.symm_apply_apply w
            rw [hcomp, Measure.map_id]⟩
        have hmeas_shift : AEStronglyMeasurable (fun y ↦ T y a) ((stdGaussVec m σ).map e) := by
          have hcomp := hTa_int.aestronglyMeasurable.comp_measurePreserving hmp_symm
          refine hcomp.congr (ae_of_all _ fun y ↦ ?_)
          change T (A *ᵥ (θ + t • v) + e.symm y) a = T y a
          have he_id : A *ᵥ (θ + t • v) + e.symm y = e (e.symm y) := rfl
          rw [he_id, e.apply_symm_apply]
        rw [integral_map (by fun_prop) hmeas_shift] at h
        exact h
      rw [hpush, hg_shift, integral_sub hTa_int (integrable_const _), htheta, integral_const,
        probReal_univ, smul_eq_mul, one_mul]
      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hderiv_lhs : HasDerivAt (fun t : ℝ ↦ ∫ w, F t w ∂(stdGaussVec m σ)) (v a) 0 := by
      simp_rw [hval]
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const (v a)
    have heq_deriv : ∫ w, F' 0 w ∂(stdGaussVec m σ) = v a :=
      hleib.2.unique hderiv_lhs
    have hF'0 : (fun w : Fin m → ℝ ↦ F' 0 w) = fun w ↦ g w * s w := by
      ext w; simp [F']
    rw [hF'0] at heq_deriv
    rw [← heq_deriv]
    dsimp only [P]
    rw [linearGaussianModel_eq_stdGaussVec]
    have hm_integrand : AEStronglyMeasurable
        (fun y ↦ (T y a - θ a) * (v ⬝ᵥ gaussianLogLikScore A σ θ y))
        ((stdGaussVec m σ).map fun w ↦ A *ᵥ θ + w) :=
      ((hT_mem a).sub (memLp_const _)).aestronglyMeasurable.mul
        (continuous_dot_gaussianLogLikScore A σ θ v).aestronglyMeasurable
    change _ = ∫ y, (fun y ↦ (T y a - θ a) * (v ⬝ᵥ gaussianLogLikScore A σ θ y)) y
        ∂((stdGaussVec m σ).map fun w ↦ A *ᵥ θ + w)
    rw [integral_map (by fun_prop) hm_integrand]
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    dsimp only [g]
    rw [← hs_eq w]
    simp only [gaussianLogLikScore_def, add_sub_cancel_left, dotProduct_smul, smul_eq_mul,
      Matrix.dotProduct_mulVec]
    rw [← Matrix.mulVec_transpose, Matrix.transpose_transpose]
  intro v w
  have hint_prod : ∀ a : Fin n,
      Integrable (fun y ↦ w a * ((T y a - θ a) * (gaussianScoreOp A σ θ v) y)) P := fun a ↦
    (((hT_mem a).sub (memLp_const _)).integrable_mul (Lp.memLp _)).const_mul _
  have hsum_eq : (fun y : Fin m → ℝ ↦ (w ⬝ᵥ (T y - θ)) * (gaussianScoreOp A σ θ v) y) =
      fun y ↦ ∑ a : Fin n, w a * ((T y a - θ a) * (gaussianScoreOp A σ θ v) y) := by
    ext y
    simp only [dotProduct, Pi.sub_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ by ring
  rw [hsum_eq, integral_finsetSum _ fun a _ ↦ hint_prod a]
  simp only [dotProduct]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_const_mul, hcoord v a]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [gaussianScoreOp_ae_eq A σ θ v] with y hy
  rw [hy]

/-- **Multivariate Cramér–Rao bound for the real linear Gaussian model**:
for any unbiased estimator `T ∈ L²` of `θ` under `linearGaussianModel A σ θ` (`σ > 0`),
$v^\top (\sigma^2 (A^\top A)^{-1}) v \le \mathrm{Var}(v^\top T(Y))$. -/
theorem cramerRao_linearGaussianModel {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : Function.Injective A.mulVec) {σ : ℝ} (hσ : 0 < σ) (θ : Fin n → ℝ)
    {T : (Fin m → ℝ) → (Fin n → ℝ)}
    (hT_mem : ∀ a : Fin n, MemLp (fun y ↦ T y a) 2 (linearGaussianModel A σ θ))
    (hT_unbiased : ∀ (θ' : Fin n → ℝ) (a : Fin n),
      ∫ y, T y a ∂(linearGaussianModel A σ θ') = θ' a)
    (v : Fin n → ℝ) :
    v ⬝ᵥ ((σ ^ 2 • (Aᵀ * A)⁻¹) *ᵥ v) ≤
      ProbabilityTheory.variance (fun y ↦ v ⬝ᵥ T y) (linearGaussianModel A σ θ) := by
  let P := linearGaussianModel A σ θ
  let S := gaussianScoreOp A σ θ
  have hS_mat : InformationTheory.fisherMatrix S = fisherMatrixGaussian A σ :=
    fisherMatrix_gaussianScoreOp A σ hσ θ
  have hS_pos : (InformationTheory.fisherMatrix S).PosDef := by
    rw [hS_mat]; exact posDef_fisherMatrixGaussian hA hσ
  have hcov : ∀ (u w : Fin n → ℝ),
      w ⬝ᵥ ((1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ u) =
        ∫ y, (w ⬝ᵥ (T y - fun a ↦ ∫ z, T z a ∂P)) * (S u) y ∂P := fun u w ↦ by
    rw [Matrix.one_mulVec]
    exact hasCovWithGaussianScore_of_unbiased hσ hT_mem hT_unbiased u w
  have hcr := InformationTheory.dotProduct_mulVec_fisherMatrix_inv_le_integral
    hS_pos hT_mem hcov v
  simp only [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one, hS_mat,
    fisherMatrixGaussian_inv hA hσ] at hcr
  have hdot_mem : MemLp (fun y ↦ v ⬝ᵥ T y) 2 P := by
    have hsum : ∀ s : Finset (Fin n), MemLp (fun y ↦ ∑ i ∈ s, v i * T y i) 2 P := by
      intro s; classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih =>
          simp_rw [Finset.sum_insert hi]
          exact ((hT_mem i).const_mul (v i)).add ih
    exact hsum Finset.univ
  have hmean : ∫ y, v ⬝ᵥ T y ∂P = v ⬝ᵥ θ := by
    simp_rw [dotProduct]
    rw [integral_finsetSum _ fun i _ ↦ ((hT_mem i).integrable one_le_two).const_mul (v i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_const_mul, hT_unbiased θ i]
  have hmean_eq : (fun a ↦ ∫ z, T z a ∂P) = θ := funext (hT_unbiased θ)
  rw [hmean_eq] at hcr
  rw [ProbabilityTheory.variance_eq_integral hdot_mem.aemeasurable, hmean]
  refine hcr.trans_eq (integral_congr_ae (ae_of_all _ fun y ↦ ?_))
  dsimp only
  have hsub : v ⬝ᵥ (T y - θ) = v ⬝ᵥ T y - v ⬝ᵥ θ := by
    simp only [dotProduct, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  rw [hsub]

/-- Exact Cramér–Rao bound attainment by the OLS estimator `olsEstimator A`. -/
theorem olsEstimator_attains_cramerRao {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : Function.Injective A.mulVec) (σ : ℝ) (θ v : Fin n → ℝ) :
    ProbabilityTheory.variance (fun y ↦ v ⬝ᵥ olsEstimator A y)
        (linearGaussianModel A σ θ) =
      v ⬝ᵥ ((σ ^ 2 • (Aᵀ * A)⁻¹) *ᵥ v) :=
  variance_dotProduct_olsEstimator hA σ θ v

end RealGaussianCRB

/-! ### LMMSE Estimator for the Bayesian Gaussian Linear Model -/

section LMMSE

/-- Linear minimum mean-square error (LMMSE) estimator matrix
$\mathbf{K}_{\mathrm{LMMSE}} = \mathbf{C}_h \mathbf{A}^\top
(\mathbf{A} \mathbf{C}_h \mathbf{A}^\top + \sigma^2 \mathbf{I}_n)^{-1}$. -/
noncomputable def lmmseMatrix {n : ℕ} (A C_h : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  C_h * Aᵀ * (A * C_h * Aᵀ + (σ ^ 2) • 1)⁻¹

theorem lmmseMatrix_def {n : ℕ} (A C_h : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ) :
    lmmseMatrix A C_h σ = C_h * Aᵀ * (A * C_h * Aᵀ + (σ ^ 2) • 1)⁻¹ := by rfl

@[simp, grind =]
theorem lmmseMatrix_apply {n : ℕ} (A C_h : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ) (i j : Fin n) :
    lmmseMatrix A C_h σ i j = (C_h * Aᵀ * (A * C_h * Aᵀ + (σ ^ 2) • 1)⁻¹) i j := by rfl

/-- Observation covariance $\mathbf{R}_y = \mathbf{A} \mathbf{C}_h \mathbf{A}^\top + \sigma^2
\mathbf{I}_n$ is positive definite (hence invertible) whenever `C_h.PosSemidef` and `σ ≠ 0`. -/
theorem posDef_lmmseObsCov {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {C_h : Matrix (Fin n) (Fin n) ℝ} (hCh : C_h.PosSemidef) {σ : ℝ} (hσ : σ ≠ 0) :
    (A * C_h * Aᵀ + (σ ^ 2) • 1).PosDef := by
  have h1 : (A * C_h * Aᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hCh.mul_mul_conjTranspose_same A
  have h2 : ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (sq_pos_of_ne_zero hσ)
  exact h2.posSemidef_add h1

/-- Invertibility of the LMMSE observation covariance matrix. -/
theorem isUnit_lmmseObsCov {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {C_h : Matrix (Fin n) (Fin n) ℝ} (hCh : C_h.PosSemidef) {σ : ℝ} (hσ : σ ≠ 0) :
    IsUnit (A * C_h * Aᵀ + (σ ^ 2) • 1) :=
  (posDef_lmmseObsCov A hCh hσ).isUnit

/-- Mean-square error trace
$\mathrm{Tr}\!\left((\mathbf{K}\mathbf{A} - \mathbf{I})\mathbf{C}_h
(\mathbf{K}\mathbf{A} - \mathbf{I})^\top + \sigma^2 \mathbf{K}\mathbf{K}^\top\right)$
of a linear estimator `K` under prior covariance `C_h` and noise variance `σ²`. -/
def linearEstimatorMSE {n : ℕ} (A C_h K : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ) : ℝ :=
  Matrix.trace ((K * A - 1) * C_h * (K * A - 1)ᵀ + (σ ^ 2) • (K * Kᵀ))

theorem linearEstimatorMSE_def {n : ℕ} (A C_h K : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ) :
    linearEstimatorMSE A C_h K σ =
      Matrix.trace ((K * A - 1) * C_h * (K * A - 1)ᵀ + (σ ^ 2) • (K * Kᵀ)) := by
  rfl

/-- **LMMSE orthogonality principle**: the error `K₀ (A h + w) - h` is uncorrelated with the
observation `A h + w`, i.e., `(K₀ * A - 1) * C_h * Aᵀ + σ² • K₀ = 0`. -/
theorem lmmse_orthogonality {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {C_h : Matrix (Fin n) (Fin n) ℝ} (hCh : C_h.PosSemidef) {σ : ℝ} (hσ : σ ≠ 0) :
    (lmmseMatrix A C_h σ * A - 1) * C_h * Aᵀ + (σ ^ 2) • lmmseMatrix A C_h σ = 0 := by
  let R_y := A * C_h * Aᵀ + (σ ^ 2) • 1
  have hunit : IsUnit R_y.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_lmmseObsCov A hCh hσ)
  have hK : lmmseMatrix A C_h σ * R_y = C_h * Aᵀ := by
    rw [lmmseMatrix_def]
    change C_h * Aᵀ * R_y⁻¹ * R_y = C_h * Aᵀ
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hunit, Matrix.mul_one]
  calc (lmmseMatrix A C_h σ * A - 1) * C_h * Aᵀ + (σ ^ 2) • lmmseMatrix A C_h σ
      = lmmseMatrix A C_h σ * (A * C_h * Aᵀ + (σ ^ 2) • 1) - C_h * Aᵀ := by
        simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_smul,
          Matrix.mul_one, Matrix.mul_assoc]
        abel
    _ = C_h * Aᵀ - C_h * Aᵀ := by rw [hK]
    _ = 0 := sub_self _

private lemma errorCov_eq_quad_add {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {C_h : Matrix (Fin n) (Fin n) ℝ} (hCh : C_h.PosSemidef) {σ : ℝ} (hσ : σ ≠ 0)
    (K : Matrix (Fin n) (Fin n) ℝ) :
    let R_y := A * C_h * Aᵀ + (σ ^ 2) • 1
    let K₀ := lmmseMatrix A C_h σ
    (K * A - 1) * C_h * (K * A - 1)ᵀ + (σ ^ 2) • (K * Kᵀ) =
      (K - K₀) * R_y * (K - K₀)ᵀ + (C_h - K₀ * R_y * K₀ᵀ) := by
  intro R_y K₀
  have hCh_sym : C_hᵀ = C_h := hCh.isHermitian
  have hRy_sym : R_yᵀ = R_y := (posDef_lmmseObsCov A hCh hσ).isHermitian
  have hunit : IsUnit R_y.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_lmmseObsCov A hCh hσ)
  have hK₀ : K₀ * R_y = C_h * Aᵀ := by
    dsimp only [K₀, lmmseMatrix, R_y]
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hunit, Matrix.mul_one]
  have hK₀T : R_y * K₀ᵀ = A * C_h := by
    calc R_y * K₀ᵀ = R_yᵀ * K₀ᵀ := by rw [hRy_sym]
      _ = (K₀ * R_y)ᵀ := (Matrix.transpose_mul K₀ R_y).symm
      _ = (C_h * Aᵀ)ᵀ := by rw [hK₀]
      _ = A * C_hᵀ := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = A * C_h := by rw [hCh_sym]
  have hL : (K * A - 1) * C_h * (K * A - 1)ᵀ + (σ ^ 2) • (K * Kᵀ) =
      K * R_y * Kᵀ - K * (A * C_h) - (C_h * Aᵀ) * Kᵀ + C_h := by
    have h1 : (K * A - 1)ᵀ = Aᵀ * Kᵀ - 1 := by
      rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_one]
    rw [h1]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.add_mul,
      Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, R_y]
    abel
  have hR : (K - K₀) * R_y * (K - K₀)ᵀ + (C_h - K₀ * R_y * K₀ᵀ) =
      K * R_y * Kᵀ - K * (R_y * K₀ᵀ) - (K₀ * R_y) * Kᵀ + C_h := by
    rw [Matrix.transpose_sub]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    abel
  rw [hL, hR, hK₀, hK₀T]

/-- Exact excess MSE identity: for any linear estimator matrix `K`, the MSE excess over `K₀`
equals `trace ((K - K₀) * R_y * (K - K₀)ᵀ)`. -/
theorem linearEstimatorMSE_sub_lmmse {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {C_h : Matrix (Fin n) (Fin n) ℝ} (hCh : C_h.PosSemidef) {σ : ℝ} (hσ : σ ≠ 0)
    (K : Matrix (Fin n) (Fin n) ℝ) :
    linearEstimatorMSE A C_h K σ - linearEstimatorMSE A C_h (lmmseMatrix A C_h σ) σ =
      Matrix.trace ((K - lmmseMatrix A C_h σ) * (A * C_h * Aᵀ + (σ ^ 2) • 1) *
        (K - lmmseMatrix A C_h σ)ᵀ) := by
  let R_y := A * C_h * Aᵀ + (σ ^ 2) • 1
  let K₀ := lmmseMatrix A C_h σ
  have hK := errorCov_eq_quad_add A hCh hσ K
  have hK₀ := errorCov_eq_quad_add A hCh hσ K₀
  dsimp only at hK hK₀
  rw [sub_self, Matrix.zero_mul, Matrix.zero_mul, zero_add] at hK₀
  rw [linearEstimatorMSE_def, linearEstimatorMSE_def, hK, hK₀, Matrix.trace_add]
  ring

/-- **LMMSE MSE optimality**: `lmmseMatrix A C_h σ` minimizes `linearEstimatorMSE A C_h K σ`
over all linear estimator matrices `K`. -/
theorem lmmse_mse_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {C_h : Matrix (Fin n) (Fin n) ℝ} (hCh : C_h.PosSemidef) {σ : ℝ} (hσ : σ ≠ 0)
    (K : Matrix (Fin n) (Fin n) ℝ) :
    linearEstimatorMSE A C_h (lmmseMatrix A C_h σ) σ ≤ linearEstimatorMSE A C_h K σ := by
  have hdiff := linearEstimatorMSE_sub_lmmse A hCh hσ K
  have hpsd : ((K - lmmseMatrix A C_h σ) * (A * C_h * Aᵀ + (σ ^ 2) • 1) *
      (K - lmmseMatrix A C_h σ)ᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (posDef_lmmseObsCov A hCh hσ).posSemidef.mul_mul_conjTranspose_same _
  linarith [hpsd.trace_nonneg]

/-- **Unique minimizer characterization for LMMSE**: `K` achieves the minimum MSE trace if and only
if `K = lmmseMatrix A C_h σ`. -/
theorem lmmse_mse_eq_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {C_h : Matrix (Fin n) (Fin n) ℝ} (hCh : C_h.PosSemidef) {σ : ℝ} (hσ : σ ≠ 0)
    (K : Matrix (Fin n) (Fin n) ℝ) :
    linearEstimatorMSE A C_h K σ = linearEstimatorMSE A C_h (lmmseMatrix A C_h σ) σ ↔
      K = lmmseMatrix A C_h σ := by
  constructor
  · intro heq
    let R_y := A * C_h * Aᵀ + (σ ^ 2) • 1
    let Δ := K - lmmseMatrix A C_h σ
    have hRy : R_y.PosDef := posDef_lmmseObsCov A hCh hσ
    have hpsd : (Δ * R_y * Δᵀ).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hRy.posSemidef.mul_mul_conjTranspose_same Δ
    have htr0 : Matrix.trace (Δ * R_y * Δᵀ) = 0 := by
      rw [← linearEstimatorMSE_sub_lmmse A hCh hσ K, heq, sub_self]
    have hmat0 : Δ * R_y * Δᵀ = 0 := hpsd.trace_eq_zero_iff.mp htr0
    have hΔT : Δᵀ = 0 := by
      ext i j
      by_contra hij
      have hv_ne : Δᵀ *ᵥ (Pi.single j (1 : ℝ)) ≠ 0 := fun hv0 ↦ by
        have h0 := congrFun hv0 i
        simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true, Pi.zero_apply] at h0
        exact hij h0
      have hpos := hRy.dotProduct_mulVec_pos hv_ne
      have hzero : (Pi.single j (1 : ℝ)) ⬝ᵥ ((Δ * R_y * Δᵀ) *ᵥ Pi.single j (1 : ℝ)) = 0 := by
        rw [hmat0, Matrix.zero_mulVec, dotProduct_zero]
      have hquad : star (Δᵀ *ᵥ Pi.single j (1 : ℝ)) ⬝ᵥ (R_y *ᵥ (Δᵀ *ᵥ Pi.single j (1 : ℝ))) =
          (Pi.single j (1 : ℝ)) ⬝ᵥ ((Δ * R_y * Δᵀ) *ᵥ Pi.single j (1 : ℝ)) := by
        have h1 : star (Δᵀ *ᵥ Pi.single j (1 : ℝ)) = (Pi.single j (1 : ℝ)) ᵥ* Δ := by
          rw [star_trivial, Matrix.mulVec_transpose]
        have h2 : (Δ * R_y * Δᵀ) *ᵥ Pi.single j (1 : ℝ) =
            Δ *ᵥ (R_y *ᵥ (Δᵀ *ᵥ Pi.single j (1 : ℝ))) := by
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        rw [h1, h2, ← Matrix.dotProduct_mulVec]
      linarith [hquad]
    have hΔ : Δ = 0 := by
      rw [← Matrix.transpose_transpose Δ, hΔT, Matrix.transpose_zero]
    exact sub_eq_zero.mp hΔ
  · rintro rfl; rfl

end LMMSE

/-! ### Delay-Doppler Grid Resolutions, Peak-Picking Recovery, and 2×2 Witnesses -/

section PeakPickingAndWitnesses

/-- Delay grid resolution $\Delta\tau = (M \Delta f)^{-1}$ of an $M \times N$ OTFS frame. -/
noncomputable def ddDelayResolution (M : ℕ) (Δf : ℝ) : ℝ := (M * Δf)⁻¹

theorem ddDelayResolution_def (M : ℕ) (Δf : ℝ) : ddDelayResolution M Δf = (M * Δf)⁻¹ := by rfl

/-- Doppler grid resolution $\Delta\nu = (N T)^{-1}$ of an $M \times N$ OTFS frame. -/
noncomputable def ddDopplerResolution (N : ℕ) (T : ℝ) : ℝ := (N * T)⁻¹

theorem ddDopplerResolution_def (N : ℕ) (T : ℝ) : ddDopplerResolution N T = (N * T)⁻¹ := by rfl

/-- Under the OTFS symbol-orthogonality condition `T * Δf = 1`, delay resolution equals `T / M`. -/
theorem ddDelayResolution_eq_div_of_mul_eq_one (M : ℕ) {T Δf : ℝ} (hTΔf : T * Δf = 1) :
    ddDelayResolution M Δf = T / M := by
  have hinv : Δf⁻¹ = T := inv_eq_of_mul_eq_one_left hTΔf
  rw [ddDelayResolution_def, mul_inv, mul_comm, hinv, div_eq_mul_inv]

/-- Under the OTFS symbol-orthogonality condition `T * Δf = 1`, Doppler resolution equals
`Δf / N`. -/
theorem ddDopplerResolution_eq_div_of_mul_eq_one (N : ℕ) {T Δf : ℝ} (hTΔf : T * Δf = 1) :
    ddDopplerResolution N T = Δf / N := by
  have hinv : T⁻¹ = Δf := inv_eq_of_mul_eq_one_right hTΔf
  rw [ddDopplerResolution_def, mul_inv, mul_comm, hinv, div_eq_mul_inv]

/-- **Single-target peak-picking delay-Doppler index recovery**: for a single-target DD channel
$H_{\mathrm{true}}[l, k] = \gamma \mathbf{1}_{(l,k)=(l_0,k_0)}$, if an estimate $\hat{H}$
satisfies $|\hat{H}[p] - H_{\mathrm{true}}[p]| < |\gamma| / 2$ uniformly over the grid, then
$(l_0, k_0)$ is the unique strict maximizer of $p \mapsto |\hat{H}[p]|$. -/
theorem peakPicking_unique_max {M N : ℕ} (l₀ : Fin M) (k₀ : Fin N) (γ : ℂ)
    (H_hat : Fin M × Fin N → ℂ)
    (h_err : ∀ p : Fin M × Fin N,
      ‖H_hat p - (if p = (l₀, k₀) then γ else 0)‖ < ‖γ‖ / 2) :
    ∀ p : Fin M × Fin N, p ≠ (l₀, k₀) → ‖H_hat p‖ < ‖H_hat (l₀, k₀)‖ := by
  intro p hp
  have h_off : ‖H_hat p‖ < ‖γ‖ / 2 := by
    have h1 := h_err p
    split_ifs at h1 with h
    · exact (hp h).elim
    · simpa using h1
  have h_on_err : ‖H_hat (l₀, k₀) - γ‖ < ‖γ‖ / 2 := by
    have h1 := h_err (l₀, k₀)
    simpa using h1
  have h_on : ‖γ‖ / 2 < ‖H_hat (l₀, k₀)‖ := by
    have htri := norm_sub_norm_le γ (H_hat (l₀, k₀))
    rw [norm_sub_rev] at htri
    linarith
  exact h_off.trans h_on

/-- Genuine `[Nontrivial]` `2 × 2` DD grid CAZAC witness: `ddImpulse 2 2 0 0` has constant
unitary-DFT modulus `2⁻¹`, yielding an identity Gram matrix `(ddConvMatrix X_DD)ᴴ * ddConvMatrix
X_DD = 1` and exact matched-filter / ML recovery. -/
theorem witness_ddConvMatrix_2x2_cazac :
    let X_DD := ddImpulse 2 2 0 0
    (∀ ξ : Fin 2 × Fin 2, ‖(Matrix.unitaryDFT2D 2 2 *ᵥ X_DD) ξ‖ = (2 : ℝ)⁻¹) ∧
      (ddConvMatrix X_DD)ᴴ * ddConvMatrix X_DD = 1 ∧ IsUnit (ddConvMatrix X_DD) := by
  intro X_DD
  have hc : ∀ ξ : Fin 2 × Fin 2, ‖(Matrix.unitaryDFT2D 2 2 *ᵥ X_DD) ξ‖ = (2 : ℝ)⁻¹ := by
    rintro ⟨m, n⟩
    have hisfft := isfft_eq_unitaryDFT2D_mulVec X_DD m (-n)
    rw [neg_neg] at hisfft
    rw [← hisfft, norm_isfft_ddImpulse]
    norm_num
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  refine ⟨hc, ?_, isUnit_ddConvMatrix_of_const_norm_pos X_DD (by norm_num) hc⟩
  have hgram := conjTranspose_mul_ddConvMatrix_of_const_norm X_DD (2 : ℝ)⁻¹ hc
  rw [hgram]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.smul_apply, Matrix.one_apply, ite_true, smul_eq_mul, mul_one]
    norm_num
  · simp [hij]

/-- Genuine `[Nontrivial]` `2 × 2` real sensing matrix witness verifying full-rank Fisher
information positivity, strict LMMSE optimality over the identity estimator, and exact CRB
attainment by OLS. -/
theorem witness_2x2_real_linearGaussian :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]
    let C_h : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]
    let θ : Fin 2 → ℝ := ![3, -1]
    let v : Fin 2 → ℝ := ![1, 2]
    Function.Injective A.mulVec ∧
      (fisherMatrixGaussian A 1).PosDef ∧
      linearEstimatorMSE A C_h (lmmseMatrix A C_h 1) 1 <
        linearEstimatorMSE A C_h (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 ∧
      ProbabilityTheory.variance (fun y ↦ v ⬝ᵥ olsEstimator A y)
          (linearGaussianModel A 1 θ) =
        v ⬝ᵥ (((1 : ℝ) ^ 2 • (Aᵀ * A)⁻¹) *ᵥ v) := by
  intro A C_h θ v
  have hA_inj : Function.Injective A.mulVec := by
    intro x y hxy
    have h0 := congrFun hxy 0
    have h1 := congrFun hxy 1
    simp only [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
    have hx0 : x 0 = y 0 := by linarith
    have hx1 : x 1 = y 1 := by linarith
    ext i; fin_cases i <;> assumption
  have hCh_psd : C_h.PosSemidef := by
    have hsym : C_h.IsHermitian := by
      rw [Matrix.isHermitian_iff_isSymm]
      ext i j; fin_cases i <;> fin_cases j <;> simp [C_h]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsym fun x ↦ ?_
    simp only [C_h, star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0), sq_nonneg (x 1)]
  have hne : (1 : Matrix (Fin 2) (Fin 2) ℝ) ≠ lmmseMatrix A C_h 1 := by
    intro heq
    have horth := lmmse_orthogonality A hCh_psd one_ne_zero
    rw [← heq, Matrix.one_mul, one_pow, one_smul] at horth
    have h00 := congrFun (congrFun horth 0) 0
    simp [A, C_h, Matrix.mul_apply, Fin.sum_univ_two] at h00
    norm_num at h00
  have hlt : linearEstimatorMSE A C_h (lmmseMatrix A C_h 1) 1 <
      linearEstimatorMSE A C_h (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 :=
    lt_of_le_of_ne (lmmse_mse_le A hCh_psd one_ne_zero 1)
      (fun h ↦ hne ((lmmse_mse_eq_iff A hCh_psd one_ne_zero 1).mp h.symm))
  exact ⟨hA_inj, posDef_fisherMatrixGaussian hA_inj zero_lt_one, hlt,
    olsEstimator_attains_cramerRao hA_inj 1 θ v⟩

end PeakPickingAndWitnesses

end Papers.arxiv_2209_05015
