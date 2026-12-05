module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Augusto Fasano, Giovanni Rebaudo, Niccolò
   Anceschi, "Bayesian Inference for the Multinomial Probit Model under Gaussian Prior
   Distribution", arXiv:2206.00720 (v1), https://arxiv.org/abs/2206.00720. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Papers.arxiv_2206_00720.Defs
public import TauCeti.MeasureTheory.Constructions.Pi
public import TauCeti.MeasureTheory.Integral.Pi
public import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Section 2: Unified Skew-Normal Posterior & MNP Likelihood (`arXiv:2206.00720v1`)

This module formalizes the first part of Section 2 of Fasano, Rebaudo, and Anceschi
(`arXiv:2206.00720v1`), "Posterior inference via Monte Carlo samples" (`main.tex:253–302`):
1. Scale and correlation matrix decomposition (`diagScaleMatrix_posDef`,
   `diagScaleMatrix_mul_corrMatrix_mul_diagScaleMatrix`, `corrMatrix_posDef`,
   `corrMatrix_apply_self`, `mnpMarginalCov_posDef`, `postScaleMatrix_posDef`,
   `postGammaMatrix_posDef`).
2. Strict positivity of $\Phi_h(\mathbf{u}; \mathbf{W})$ and truncated normal probability measure
   normalization (`integrable_multivariateGaussianPDFReal`, `mvNormalZeroCDF_pos`,
   `setIntegral_orthantAbove_multivariateGaussianPDFReal`,
   `isProbabilityMeasure_truncatedNormalMeasure_orthantAbove`,
   `isProbabilityMeasure_truncatedNormalMeasure_nonnegOrthant`).
3. Proposition 1 (`mnpChoiceProb_eq_mvNormalZeroCDF`, `mvNormalZeroCDF_stackedCovMatrix_eq_prod`,
   `proposition_1_mnpLikelihood`).
4. Theorem 1 (`mvNormalZeroCDF_diagonal_inv_mul`, `postDeltaMatrix_transpose_mul_inv`,
   `postGammaMatrix_sub_postDeltaMatrix_quadratic`, `theorem_1_sunPosteriorPDFReal`).
-/

public section

namespace Papers.arxiv_2206_00720

open MeasureTheory ProbabilityTheory Matrix TauCeti.Probability
open scoped Matrix Kronecker ENNReal RealInnerProductSpace

/-! ### 1. Scale and Correlation Matrix Decomposition (`main.tex:266`) -/

/-- Inverse of the diagonal scale matrix $\boldsymbol{\omega}$ of a positive definite matrix
$\boldsymbol{\Omega}$ (`main.tex:266`). -/
theorem diagScaleMatrix_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Matrix ι ι ℝ} (hΩ : Ω.PosDef) :
    (diagScaleMatrix Ω)⁻¹ = Matrix.diagonal fun i ↦ (Real.sqrt (Ω i i))⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [diagScaleMatrix_def, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one using 2; ext i
  exact mul_inv_cancel₀ (Real.sqrt_pos.mpr hΩ.diag_pos).ne'

@[simp]
theorem diagScaleMatrix_transpose {ι : Type*} [DecidableEq ι] (Ω : Matrix ι ι ℝ) :
    (diagScaleMatrix Ω)ᵀ = diagScaleMatrix Ω := by
  rw [diagScaleMatrix_def, Matrix.diagonal_transpose]

@[simp]
theorem diagScaleMatrix_inv_transpose {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Ω : Matrix ι ι ℝ) : ((diagScaleMatrix Ω)⁻¹)ᵀ = (diagScaleMatrix Ω)⁻¹ := by
  rw [diagScaleMatrix_def, Matrix.inv_diagonal, Matrix.diagonal_transpose]

/-- Positive definiteness of $\boldsymbol{\omega} = (\boldsymbol{\Omega} \odot \mathbf{I}_q)^{1/2}$
(`main.tex:266`). -/
theorem diagScaleMatrix_posDef {ι : Type*} [DecidableEq ι]
    {Ω : Matrix ι ι ℝ} (hΩ : Ω.PosDef) : (diagScaleMatrix Ω).PosDef := by
  rw [diagScaleMatrix_def, Matrix.posDef_diagonal_iff]
  exact fun _ ↦ Real.sqrt_pos.mpr hΩ.diag_pos

theorem diagScaleMatrix_mul_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Matrix ι ι ℝ} (hΩ : Ω.PosDef) : diagScaleMatrix Ω * (diagScaleMatrix Ω)⁻¹ = 1 := by
  rw [diagScaleMatrix_inv hΩ, diagScaleMatrix_def, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one using 2; ext i
  exact mul_inv_cancel₀ (Real.sqrt_pos.mpr hΩ.diag_pos).ne'

theorem diagScaleMatrix_inv_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Matrix ι ι ℝ} (hΩ : Ω.PosDef) : (diagScaleMatrix Ω)⁻¹ * diagScaleMatrix Ω = 1 := by
  rw [diagScaleMatrix_inv hΩ, diagScaleMatrix_def, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one using 2; ext i
  exact inv_mul_cancel₀ (Real.sqrt_pos.mpr hΩ.diag_pos).ne'

/-- Scale-correlation decomposition $\boldsymbol{\Omega} = \boldsymbol{\omega}
\bar{\boldsymbol{\Omega}} \boldsymbol{\omega}$ (`main.tex:266`). -/
theorem diagScaleMatrix_mul_corrMatrix_mul_diagScaleMatrix
    {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : Matrix ι ι ℝ} (hΩ : Ω.PosDef) :
    diagScaleMatrix Ω * corrMatrix Ω * diagScaleMatrix Ω = Ω := by
  rw [corrMatrix_def]
  calc
    diagScaleMatrix Ω * ((diagScaleMatrix Ω)⁻¹ * Ω * (diagScaleMatrix Ω)⁻¹) * diagScaleMatrix Ω
      = (diagScaleMatrix Ω * (diagScaleMatrix Ω)⁻¹) * Ω *
          ((diagScaleMatrix Ω)⁻¹ * diagScaleMatrix Ω) := by simp only [Matrix.mul_assoc]
    _ = Ω := by
        rw [diagScaleMatrix_mul_inv hΩ, diagScaleMatrix_inv_mul hΩ, Matrix.one_mul, Matrix.mul_one]

/-- Positive definiteness of the correlation matrix $\bar{\boldsymbol{\Omega}}$ (`main.tex:266`). -/
theorem corrMatrix_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Matrix ι ι ℝ} (hΩ : Ω.PosDef) : (corrMatrix Ω).PosDef := by
  rw [corrMatrix_def]
  have hsymm : ((diagScaleMatrix Ω)⁻¹)ᴴ = (diagScaleMatrix Ω)⁻¹ := diagScaleMatrix_inv_transpose Ω
  nth_rw 2 [← hsymm]
  refine hΩ.mul_mul_conjTranspose_same fun u v huv ↦ ?_
  change u ᵥ* (diagScaleMatrix Ω)⁻¹ = v ᵥ* (diagScaleMatrix Ω)⁻¹ at huv
  have hmul := congrArg (· ᵥ* diagScaleMatrix Ω) huv
  simpa only [Matrix.vecMul_vecMul, diagScaleMatrix_inv_mul hΩ, Matrix.vecMul_one] using hmul

/-- Unit diagonal of the correlation matrix $\bar{\boldsymbol{\Omega}}$ (`main.tex:266`). -/
theorem corrMatrix_apply_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Matrix ι ι ℝ} (hΩ : Ω.PosDef) (i : ι) : corrMatrix Ω i i = 1 := by
  have hpos : 0 < Ω i i := hΩ.diag_pos
  rw [corrMatrix_def, diagScaleMatrix_inv hΩ, Matrix.mul_diagonal, Matrix.diagonal_mul]
  calc
    (Real.sqrt (Ω i i))⁻¹ * Ω i i * (Real.sqrt (Ω i i))⁻¹
      = ((Real.sqrt (Ω i i))⁻¹ * (Real.sqrt (Ω i i))⁻¹) * Ω i i := by ring
    _ = (Real.sqrt (Ω i i) * Real.sqrt (Ω i i))⁻¹ * Ω i i := by rw [← mul_inv]
    _ = 1 := by rw [Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

/-- Diagonal scale matrix of $\nu^2 \mathbf{I}_{p(L-1)}$ for $\nu > 0$ (`main.tex:244, 300`). -/
theorem diagScaleMatrix_mnpPriorCov {m p : ℕ} {ν : ℝ} (hν : 0 < ν) :
    diagScaleMatrix (mnpPriorCov m p ν) =
      ν • (1 : Matrix (Fin m × Fin p) (Fin m × Fin p) ℝ) := by
  rw [diagScaleMatrix_def, mnpPriorCov_def]; ext i j
  by_cases hij : i = j
  · subst hij; simp [Real.sqrt_sq hν.le]
  · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]

/-- Correlation matrix of $\nu^2 \mathbf{I}_{p(L-1)}$ for $\nu > 0$ (`main.tex:244, 300`). -/
theorem corrMatrix_mnpPriorCov {m p : ℕ} {ν : ℝ} (hν : 0 < ν) :
    corrMatrix (mnpPriorCov m p ν) = (1 : Matrix (Fin m × Fin p) (Fin m × Fin p) ℝ) := by
  have hΩ : (mnpPriorCov m p ν).PosDef := mnpPriorCov_posDef hν.ne'
  have hscale := diagScaleMatrix_mul_corrMatrix_mul_diagScaleMatrix hΩ
  rw [diagScaleMatrix_mnpPriorCov hν] at hscale
  have hsmul : (ν ^ 2) • corrMatrix (mnpPriorCov m p ν) = (ν ^ 2) • 1 := by
    calc
      (ν ^ 2) • corrMatrix (mnpPriorCov m p ν)
        = (ν • 1) * corrMatrix (mnpPriorCov m p ν) * (ν • 1) := by simp [sq, smul_smul]
      _ = (ν ^ 2) • 1 := by rw [hscale, mnpPriorCov_def]
  exact smul_right_injective _ (sq_pos_of_pos hν).ne' hsmul

/-- Positive definiteness of $\nu^2 \bar{\mathbf{X}} \bar{\mathbf{X}}^\intercal +
\boldsymbol{\Lambda}$ (`main.tex:300`). -/
theorem mnpMarginalCov_posDef {n m p : ℕ} (ν : ℝ)
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1)) :
    (mnpMarginalCov ν S X y).PosDef := by
  rw [mnpMarginalCov_def]
  have hpsd : ((ν ^ 2) • (stackedDesignMatrix X y * (stackedDesignMatrix X y)ᵀ)).PosSemidef :=
    (Matrix.posSemidef_self_mul_conjTranspose (stackedDesignMatrix X y)).smul (sq_nonneg ν)
  exact (stackedCovMatrix_posDef hS y).posSemidef_add hpsd

/-- Positive definiteness of the posterior diagonal scale matrix $\mathbf{s}$ (`main.tex:300`). -/
theorem postScaleMatrix_posDef {n m p : ℕ} (ν : ℝ)
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1)) :
    (postScaleMatrix ν S X y).PosDef := by
  rw [postScaleMatrix_def]; exact diagScaleMatrix_posDef (mnpMarginalCov_posDef ν hS X y)

theorem postGammaMatrix_eq_corrMatrix {n m p : ℕ} (ν : ℝ)
    (S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1)) :
    postGammaMatrix ν S X y = corrMatrix (mnpMarginalCov ν S X y) := by
  rw [postGammaMatrix_def, postScaleMatrix_def, corrMatrix_def]

/-- Positive definiteness of the posterior correlation matrix $\boldsymbol{\Gamma}_{\mathrm{pst}}$
(`main.tex:300`). -/
theorem postGammaMatrix_posDef {n m p : ℕ} (ν : ℝ)
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1)) :
    (postGammaMatrix ν S X y).PosDef := by
  rw [postGammaMatrix_eq_corrMatrix]; exact corrMatrix_posDef (mnpMarginalCov_posDef ν hS X y)

theorem postGammaMatrix_apply_self {n m p : ℕ} (ν : ℝ)
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1)) (ri : Fin m × Fin n) :
    postGammaMatrix ν S X y ri ri = 1 := by
  rw [postGammaMatrix_eq_corrMatrix]
  exact corrMatrix_apply_self (mnpMarginalCov_posDef ν hS X y) ri

/-! ### 2. Orthants, Strict Positivity of $\Phi_h$ & Truncated Normal Normalization -/

theorem measurableSet_orthantIic {ι : Type*} [Finite ι] (u : EuclideanSpace ℝ ι) :
    MeasurableSet (orthantIic u) := by
  cases nonempty_fintype ι
  have h : orthantIic u = ⋂ j : ι, {z : EuclideanSpace ℝ ι | z j ≤ u j} := by
    ext z; simp [orthantIic_def]
  rw [h]; exact (isClosed_iInter fun j ↦
    isClosed_le (PiLp.continuous_apply 2 _ j) continuous_const).measurableSet

theorem isOpen_orthantIio {ι : Type*} [Finite ι] (u : EuclideanSpace ℝ ι) :
    IsOpen (orthantIio u) := by
  cases nonempty_fintype ι
  have h : orthantIio u = ⋂ j : ι, {z : EuclideanSpace ℝ ι | z j < u j} := by
    ext z; simp [orthantIio_def]
  rw [h]; exact isOpen_iInter_of_finite fun j ↦
    isOpen_lt (PiLp.continuous_apply 2 _ j) continuous_const

theorem measurableSet_orthantIio {ι : Type*} [Finite ι] (u : EuclideanSpace ℝ ι) :
    MeasurableSet (orthantIio u) :=
  (isOpen_orthantIio u).measurableSet

theorem measurableSet_orthantAbove {κ : Type*} [Finite κ] (γ : EuclideanSpace ℝ κ) :
    MeasurableSet (orthantAbove γ) := by
  cases nonempty_fintype κ
  have h : orthantAbove γ = ⋂ j : κ, {a : EuclideanSpace ℝ κ | -γ j ≤ a j} := by
    ext a; simp [orthantAbove_def]
  rw [h]; exact (isClosed_iInter fun j ↦
    isClosed_le continuous_const (PiLp.continuous_apply 2 _ j)).measurableSet

private theorem volume_coordHyperplane_eq_zero {ι : Type*} [Fintype ι]
    (j : ι) (u : EuclideanSpace ℝ ι) : volume {z : EuclideanSpace ℝ ι | z j = u j} = 0 := by
  classical
  let L : EuclideanSpace ℝ ι →ₗ[ℝ] ℝ :=
    (EuclideanSpace.proj j : EuclideanSpace ℝ ι →L[ℝ] ℝ).toLinearMap
  let A : AffineSubspace ℝ (EuclideanSpace ℝ ι) := AffineSubspace.mk' u (LinearMap.ker L)
  have hAtop : A ≠ ⊤ := by
    intro htop
    have hmem : u + EuclideanSpace.single j (1 : ℝ) ∈ (A : Set (EuclideanSpace ℝ ι)) := by
      rw [htop]; trivial
    change u + EuclideanSpace.single j (1 : ℝ) ∈ AffineSubspace.mk' u (LinearMap.ker L) at hmem
    rw [AffineSubspace.mem_mk', vsub_eq_sub, add_sub_cancel_left, LinearMap.mem_ker] at hmem
    change (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ ι) j = 0 at hmem
    simp at hmem
  have hsub : {z : EuclideanSpace ℝ ι | z j = u j} ⊆ (A : Set (EuclideanSpace ℝ ι)) := by
    intro z hz; change z j = u j at hz
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_ker]
    change z j - u j = 0; linarith
  exact measure_mono_null hsub (Measure.addHaar_affineSubspace volume A hAtop)

/-- The open and closed lower orthants differ by a set of Lebesgue measure zero. -/
theorem orthantIio_ae_eq_orthantIic {ι : Type*} [Fintype ι]
    (u : EuclideanSpace ℝ ι) :
    (orthantIio u : Set (EuclideanSpace ℝ ι)) =ᵐ[volume] orthantIic u := by
  have hsub : orthantIio u ⊆ orthantIic u := by
    intro z hz; rw [mem_orthantIio_iff] at hz; rw [mem_orthantIic_iff]; exact fun j ↦ (hz j).le
  have hdiff1 : orthantIio u \ orthantIic u ⊆ ∅ := fun z ⟨h1, h2⟩ ↦ h2 (hsub h1)
  have hdiff2 : orthantIic u \ orthantIio u ⊆ ⋃ j : ι, {z : EuclideanSpace ℝ ι | z j = u j} := by
    intro z ⟨hle, hnotlt⟩
    rw [mem_orthantIic_iff] at hle; rw [mem_orthantIio_iff] at hnotlt; push Not at hnotlt
    obtain ⟨j, hj⟩ := hnotlt
    exact Set.mem_iUnion.mpr ⟨j, le_antisymm (hle j) hj⟩
  rw [MeasureTheory.ae_eq_set]
  refine ⟨measure_mono_null hdiff1 measure_empty, measure_mono_null hdiff2 ?_⟩
  exact measure_iUnion_null fun j ↦ volume_coordHyperplane_eq_zero j u

/-- For positive definite $\mathbf{W}$, `multivariateGaussianPDFReal m W` is Lebesgue integrable. -/
theorem integrable_multivariateGaussianPDFReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) {W : Matrix ι ι ℝ} (hW : W.PosDef) :
    Integrable (multivariateGaussianPDFReal m W) volume := by
  have hlint : ∫⁻ x, ENNReal.ofReal (multivariateGaussianPDFReal m W x) ∂volume = 1 := by
    have hmeas := multivariateGaussian_eq_withDensity hW m
    have huniv : (multivariateGaussian m W) Set.univ = 1 := measure_univ
    rw [hmeas, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      multivariateGaussianPDF_def] at huniv
    exact huniv
  refine ⟨(measurable_multivariateGaussianPDFReal m W).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal
    (Filter.Eventually.of_forall fun x ↦ multivariateGaussianPDFReal_nonneg m W x), hlint]
  exact ENNReal.one_lt_top

/-- For positive definite $\mathbf{W}$, `multivariateGaussianPDFReal m W` integrates to $1$. -/
theorem integral_multivariateGaussianPDFReal_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) {W : Matrix ι ι ℝ} (hW : W.PosDef) :
    ∫ x, multivariateGaussianPDFReal m W x = 1 := by
  have huniv : (multivariateGaussian m W).real Set.univ = 1 := by simp [Measure.real_def]
  rw [multivariateGaussian_eq_withDensity hW m, Measure.real_def,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    multivariateGaussianPDF_def] at huniv
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun x ↦ multivariateGaussianPDFReal_nonneg m W x)
    (measurable_multivariateGaussianPDFReal m W).aestronglyMeasurable]
  exact huniv

/-- Gaussian measure of a measurable set as an integral of `multivariateGaussianPDFReal 0 W`. -/
theorem measureReal_multivariateGaussian_zero_eq_setIntegral {ι : Type*} [Fintype ι]
    [DecidableEq ι] {W : Matrix ι ι ℝ} (hW : W.PosDef)
    {s : Set (EuclideanSpace ℝ ι)} (hs : MeasurableSet s) :
    (multivariateGaussian 0 W).real s = ∫ z in s, multivariateGaussianPDFReal 0 W z := by
  rw [multivariateGaussian_eq_withDensity hW 0, Measure.real_def, withDensity_apply _ hs,
    integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun z ↦ multivariateGaussianPDFReal_nonneg 0 W z)
      (measurable_multivariateGaussianPDFReal 0 W).aestronglyMeasurable,
    multivariateGaussianPDF_def]

theorem measureReal_multivariateGaussian_orthantIic {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℝ} (hW : W.PosDef) (u : EuclideanSpace ℝ ι) :
    (multivariateGaussian 0 W).real (orthantIic u) = mvNormalZeroCDF W u := by
  rw [measureReal_multivariateGaussian_zero_eq_setIntegral hW (measurableSet_orthantIic u),
    mvNormalZeroCDF_def]

theorem measureReal_multivariateGaussian_orthantIio {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℝ} (hW : W.PosDef) (u : EuclideanSpace ℝ ι) :
    (multivariateGaussian 0 W).real (orthantIio u) = mvNormalZeroCDF W u := by
  rw [measureReal_multivariateGaussian_zero_eq_setIntegral hW (measurableSet_orthantIio u),
    mvNormalZeroCDF_def]
  exact setIntegral_congr_set (orthantIio_ae_eq_orthantIic u)

/-- Strict positivity of the centered multivariate normal CDF $\Phi_h(\mathbf{u}; \mathbf{W}) > 0$
for any positive definite $\mathbf{W}$ (`main.tex:263, 267`). -/
theorem mvNormalZeroCDF_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℝ} (hW : W.PosDef) (u : EuclideanSpace ℝ ι) :
    0 < mvNormalZeroCDF W u := by
  rw [mvNormalZeroCDF_def,
    setIntegral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun z ↦ multivariateGaussianPDFReal_nonneg 0 W z)
      (integrable_multivariateGaussianPDFReal 0 hW).integrableOn]
  have hsupp : Function.support (multivariateGaussianPDFReal 0 W) = Set.univ := by
    ext z; simp [(multivariateGaussianPDFReal_pos hW.det_pos 0 z).ne']
  rw [hsupp, Set.univ_inter]
  have hsub : orthantIio u ⊆ orthantIic u := by
    intro z hz; rw [mem_orthantIio_iff] at hz; rw [mem_orthantIic_iff]; exact fun j ↦ (hz j).le
  have hne : (orthantIio u).Nonempty :=
    ⟨WithLp.toLp 2 fun j ↦ u j - 1, (mem_orthantIio_iff _ _).mpr fun j ↦ by simp⟩
  exact lt_of_lt_of_le ((isOpen_orthantIio u).measure_pos volume hne) (measure_mono hsub)

/-- Integrating `multivariateGaussianPDFReal w M` over $A_{-\boldsymbol{\gamma}}$ yields
$\Phi_h(\boldsymbol{\gamma} + \mathbf{w}; \mathbf{M})$ (`main.tex:263, 270–273`). -/
theorem setIntegral_orthantAbove_multivariateGaussianPDFReal
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (w γ : EuclideanSpace ℝ κ) (M : Matrix κ κ ℝ) :
    (∫ v₁ in orthantAbove γ, multivariateGaussianPDFReal w M v₁) =
      mvNormalZeroCDF M (γ + w) := by
  let e : EuclideanSpace ℝ κ ≃ᵐ EuclideanSpace ℝ κ :=
    (MeasurableEquiv.neg (EuclideanSpace ℝ κ)).trans (MeasurableEquiv.addRight w)
  have hmp : MeasurePreserving e volume volume :=
    (Measure.measurePreserving_neg (volume : Measure (EuclideanSpace ℝ κ))).trans
      (measurePreserving_add_right volume w)
  have hpoint : ∀ v₁ : EuclideanSpace ℝ κ,
      (orthantAbove γ).indicator (multivariateGaussianPDFReal w M) v₁ =
        (orthantIic (γ + w)).indicator (multivariateGaussianPDFReal 0 M) (e v₁) := by
    intro v₁
    have hmem : v₁ ∈ orthantAbove γ ↔ e v₁ ∈ orthantIic (γ + w) := by
      rw [mem_orthantAbove_iff, mem_orthantIic_iff]
      refine forall_congr' fun j ↦ ?_
      change -γ j ≤ v₁ j ↔ -v₁ j + w j ≤ γ j + w j
      constructor <;> intro h <;> linarith
    have hpdf : multivariateGaussianPDFReal w M v₁ =
        multivariateGaussianPDFReal 0 M (e v₁) := by
      simp only [multivariateGaussianPDFReal_def, sub_zero]; congr 3
      have hneg : -v₁ + w = -(v₁ - w) := by abel
      change -⟪v₁ - w, M⁻¹.toEuclideanLin (v₁ - w)⟫ =
        -⟪-v₁ + w, M⁻¹.toEuclideanLin (-v₁ + w)⟫
      rw [hneg, map_neg, inner_neg_left, inner_neg_right, neg_neg]
    by_cases hv : v₁ ∈ orthantAbove γ
    · rw [Set.indicator_of_mem hv, Set.indicator_of_mem (hmem.mp hv), hpdf]
    · rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem (mt hmem.mpr hv)]
  rw [mvNormalZeroCDF_def, ← integral_indicator (measurableSet_orthantAbove γ),
    ← integral_indicator (measurableSet_orthantIic (γ + w))]
  simp_rw [hpoint]
  exact hmp.integral_comp e.measurableEmbedding
    ((orthantIic (γ + w)).indicator (multivariateGaussianPDFReal 0 M))

/-- Strict positivity of the Gaussian mass on the upper orthant $A_{-\boldsymbol{\gamma}}$
(`main.tex:270–273`). -/
theorem setIntegral_orthantAbove_multivariateGaussianPDFReal_pos
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (m γ : EuclideanSpace ℝ κ) {W : Matrix κ κ ℝ} (hW : W.PosDef) :
    0 < ∫ z in orthantAbove γ, multivariateGaussianPDFReal m W z := by
  rw [setIntegral_orthantAbove_multivariateGaussianPDFReal]
  exact mvNormalZeroCDF_pos hW (γ + m)

/-- Strict positivity of the Gaussian mass on the non-negative orthant $[0, \infty)^\kappa$. -/
theorem setIntegral_nonnegOrthant_multivariateGaussianPDFReal_pos
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (m : EuclideanSpace ℝ κ) {W : Matrix κ κ ℝ} (hW : W.PosDef) :
    0 < ∫ z in nonnegOrthant κ, multivariateGaussianPDFReal m W z := by
  rw [← orthantAbove_zero]
  exact setIntegral_orthantAbove_multivariateGaussianPDFReal_pos m 0 hW

/-- For positive definite $\mathbf{W}$, the truncated normal distribution
$\mathrm{TN}_h(\mathbf{m}, \mathbf{W}; A_{-\boldsymbol{\gamma}})$ is a probability measure
(`main.tex:270–273`). -/
theorem isProbabilityMeasure_truncatedNormalMeasure_orthantAbove
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (m γ : EuclideanSpace ℝ κ) {W : Matrix κ κ ℝ} (hW : W.PosDef) :
    IsProbabilityMeasure (truncatedNormalMeasure m W (orthantAbove γ)) := by
  constructor
  rw [truncatedNormalMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  set Z := ∫ y in orthantAbove γ, multivariateGaussianPDFReal m W y
  have hZ : 0 < Z := setIntegral_orthantAbove_multivariateGaussianPDFReal_pos m γ hW
  have hint : Integrable (truncatedNormalPDFReal m W (orthantAbove γ)) volume := by
    have hfun : truncatedNormalPDFReal m W (orthantAbove γ) =
        (orthantAbove γ).indicator (fun x ↦ multivariateGaussianPDFReal m W x / Z) :=
      funext fun z ↦ truncatedNormalPDFReal_def m W (orthantAbove γ) z
    rw [hfun]
    exact ((integrable_multivariateGaussianPDFReal m hW).div_const Z).indicator
      (measurableSet_orthantAbove γ)
  have hnonneg : ∀ z, 0 ≤ truncatedNormalPDFReal m W (orthantAbove γ) z := fun z ↦ by
    rw [truncatedNormalPDFReal_def]
    exact Set.indicator_nonneg
      (fun x _ ↦ div_nonneg (multivariateGaussianPDFReal_nonneg m W x) hZ.le) z
  have htot : ∫ z, truncatedNormalPDFReal m W (orthantAbove γ) z = 1 := by
    simp_rw [truncatedNormalPDFReal_def]
    rw [integral_indicator (measurableSet_orthantAbove γ), integral_div, div_self hZ.ne']
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnonneg), htot,
    ENNReal.ofReal_one]

/-- For positive definite $\mathbf{W}$, $\mathrm{TN}_h(\mathbf{m}, \mathbf{W}; [0, \infty)^h)$
is a probability measure (`main.tex:310, 375, 390`). -/
theorem isProbabilityMeasure_truncatedNormalMeasure_nonnegOrthant
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (m : EuclideanSpace ℝ κ) {W : Matrix κ κ ℝ} (hW : W.PosDef) :
    IsProbabilityMeasure (truncatedNormalMeasure m W (nonnegOrthant κ)) := by
  rw [← orthantAbove_zero]
  exact isProbabilityMeasure_truncatedNormalMeasure_orthantAbove m 0 hW

/-- The truncated normal density over $A_{-\boldsymbol{\gamma}}$ integrates to $1$. -/
theorem integral_truncatedNormalPDFReal_orthantAbove_eq_one
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (m γ : EuclideanSpace ℝ κ) {W : Matrix κ κ ℝ} (hW : W.PosDef) :
    ∫ z, truncatedNormalPDFReal m W (orthantAbove γ) z = 1 := by
  have hZ : 0 < ∫ y in orthantAbove γ, multivariateGaussianPDFReal m W y :=
    setIntegral_orthantAbove_multivariateGaussianPDFReal_pos m γ hW
  simp_rw [truncatedNormalPDFReal_def]
  rw [integral_indicator (measurableSet_orthantAbove γ), integral_div, div_self hZ.ne']

/-- The truncated normal density over $[0, \infty)^\kappa$ integrates to $1$. -/
theorem integral_truncatedNormalPDFReal_nonnegOrthant_eq_one
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (m : EuclideanSpace ℝ κ) {W : Matrix κ κ ℝ} (hW : W.PosDef) :
    ∫ z, truncatedNormalPDFReal m W (nonnegOrthant κ) z = 1 := by
  rw [← orthantAbove_zero]
  exact integral_truncatedNormalPDFReal_orthantAbove_eq_one m 0 hW

/-! ### 3. Proposition 1: MNP Likelihood as Centered Multivariate Normal CDF (`main.tex:278–290`) -/

theorem choiceEvent_eq_preimage_orthantIio {m p : ℕ}
    (x : EuclideanSpace ℝ (Fin p)) (β : EuclideanSpace ℝ (Fin m × Fin p)) (ℓ : Fin (m + 1)) :
    choiceEvent x β ℓ = (contrastMatrix ℓ).toEuclideanLin ⁻¹'
      orthantIio (WithLp.toLp 2 (obsDesignBlock x ℓ *ᵥ β.ofLp)) := by
  ext ε
  rw [mem_choiceEvent_iff_contrastMatrix_mulVec_lt, Set.mem_preimage, mem_orthantIio_iff]
  simp [Matrix.toLpLin_apply]

theorem map_contrastMatrix_multivariateGaussian {m : ℕ}
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosSemidef) (ℓ : Fin (m + 1)) :
    (multivariateGaussian 0 S).map (contrastMatrix ℓ).toEuclideanLin =
      multivariateGaussian 0 (obsBlockCov S ℓ) := by
  simpa [obsBlockCov_def] using
    TauCeti.Probability.map_affine_multivariateGaussian 0 hS (contrastMatrix ℓ) 0

/-- Single-observation probit likelihood identity (`main.tex:285`). -/
theorem mnpChoiceProb_eq_mvNormalZeroCDF {m p : ℕ}
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (x : EuclideanSpace ℝ (Fin p)) (β : EuclideanSpace ℝ (Fin m × Fin p)) (ℓ : Fin (m + 1)) :
    mnpChoiceProb S x β ℓ =
      mvNormalZeroCDF (obsBlockCov S ℓ) (WithLp.toLp 2 (obsDesignBlock x ℓ *ᵥ β.ofLp)) := by
  rw [mnpChoiceProb_def, choiceEvent_eq_preimage_orthantIio]
  have hmeas : Measurable (contrastMatrix ℓ).toEuclideanLin :=
    ((contrastMatrix ℓ).toEuclideanLin.toContinuousLinearMap).measurable
  have hmap := map_contrastMatrix_multivariateGaussian hS.posSemidef ℓ
  rw [← measureReal_multivariateGaussian_orthantIio (obsBlockCov_posDef hS ℓ), ← hmap,
    Measure.real_def, Measure.real_def, Measure.map_apply hmeas (measurableSet_orthantIio _)]

theorem stackedCovMatrix_det {n m : ℕ}
    (S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (y : Fin n → Fin (m + 1)) :
    (stackedCovMatrix S y).det = ∏ i : Fin n, (obsBlockCov S (y i)).det := by
  rw [stackedCovMatrix_def, Matrix.det_blockDiagonal]

theorem stackedCovMatrix_inv {n m : ℕ}
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef) (y : Fin n → Fin (m + 1)) :
    (stackedCovMatrix S y)⁻¹ = Matrix.blockDiagonal fun i ↦ (obsBlockCov S (y i))⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [stackedCovMatrix_def, ← Matrix.blockDiagonal_mul,
    ← Matrix.blockDiagonal_one (m := Fin m) (o := Fin n) (α := ℝ)]
  congr 1; ext i : 1
  exact Matrix.mul_nonsing_inv _ (obsBlockCov_posDef hS (y i)).det_pos.ne'.isUnit

theorem stackedCovMatrix_inv_quadratic {n m : ℕ}
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (y : Fin n → Fin (m + 1)) (z : EuclideanSpace ℝ (Fin m × Fin n)) :
    ⟪z, (stackedCovMatrix S y)⁻¹.toEuclideanLin z⟫ =
      ∑ i : Fin n, ⟪WithLp.toLp 2 (fun r ↦ z (r, i)),
        (obsBlockCov S (y i))⁻¹.toEuclideanLin (WithLp.toLp 2 (fun r ↦ z (r, i)))⟫ := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply, stackedCovMatrix_inv hS y]
  congr 1
  change (∑ sj : Fin m × Fin n,
      Matrix.blockDiagonal (fun k ↦ (obsBlockCov S (y k))⁻¹) (r, i) sj * z sj) =
    ∑ s : Fin m, (obsBlockCov S (y i))⁻¹ r s * z (s, i)
  rw [Fintype.sum_prod_type_right, Finset.sum_eq_single i]
  · simp [Matrix.blockDiagonal_apply_eq]
  · intro j _ hji; simp [Matrix.blockDiagonal_apply_ne _ _ _ (Ne.symm hji)]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- The centered Gaussian density with block-diagonal covariance $\boldsymbol{\Lambda}$ factors into
the product of the $n$ observation block Gaussian densities (`main.tex:285–288`). -/
theorem multivariateGaussianPDFReal_stackedCovMatrix_eq_prod {n m : ℕ}
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (y : Fin n → Fin (m + 1)) (z : EuclideanSpace ℝ (Fin m × Fin n)) :
    multivariateGaussianPDFReal 0 (stackedCovMatrix S y) z =
      ∏ i : Fin n, multivariateGaussianPDFReal 0 (obsBlockCov S (y i))
        (WithLp.toLp 2 fun r ↦ z (r, i)) := by
  simp only [multivariateGaussianPDFReal_def, sub_zero]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  have h1 : (2 * Real.pi) ^ (-(Fintype.card (Fin m × Fin n) : ℝ) / 2) =
      ∏ _i : Fin n, (2 * Real.pi) ^ (-(Fintype.card (Fin m) : ℝ) / 2) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_prod, Nat.cast_mul,
      ← Real.rpow_mul_natCast (by positivity)]
    congr 1; ring
  have h2 : (stackedCovMatrix S y).det ^ (-(1 : ℝ) / 2) =
      ∏ i : Fin n, (obsBlockCov S (y i)).det ^ (-(1 : ℝ) / 2) := by
    rw [stackedCovMatrix_det,
      ← Real.finsetProd_rpow _ _ (fun i _ ↦ (obsBlockCov_posDef hS (y i)).det_pos.le)]
  have h3 : Real.exp (-⟪z, (stackedCovMatrix S y)⁻¹.toEuclideanLin z⟫ / 2) =
      ∏ i : Fin n, Real.exp (-⟪WithLp.toLp 2 fun r ↦ z (r, i),
        (obsBlockCov S (y i))⁻¹.toEuclideanLin (WithLp.toLp 2 fun r ↦ z (r, i))⟫ / 2) := by
    rw [← Real.exp_sum, stackedCovMatrix_inv_quadratic hS y z,
      ← Finset.sum_neg_distrib, ← Finset.sum_div]
  rw [h1, h2, h3]

/-- Volume-preserving measurable equivalence partitioning $\mathbb{R}^{(L-1) \times n}$ into $n$
observation blocks of dimension $L-1$. -/
noncomputable def stackedBlockMeasurableEquiv (n m : ℕ) :
    EuclideanSpace ℝ (Fin m × Fin n) ≃ᵐ (Fin n → EuclideanSpace ℝ (Fin m)) :=
  ((MeasurableEquiv.toLp 2 (Fin m × Fin n → ℝ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Σ _ : Fin n, Fin m ↦ ℝ)
      ((Equiv.prodComm (Fin m) (Fin n)).trans
        (Equiv.sigmaEquivProd (Fin n) (Fin m)).symm))).trans
    ((MeasurableEquiv.piCurry (fun (_ : Fin n) (_ : Fin m) ↦ ℝ)).trans
      (MeasurableEquiv.piCongrRight fun _ : Fin n ↦ MeasurableEquiv.toLp 2 (Fin m → ℝ)))

theorem stackedBlockMeasurableEquiv_apply {n m : ℕ}
    (z : EuclideanSpace ℝ (Fin m × Fin n)) (i : Fin n) :
    stackedBlockMeasurableEquiv n m z i = WithLp.toLp 2 fun r ↦ z (r, i) := by ext r; rfl

theorem stackedBlockMeasurableEquiv_symm_apply {n m : ℕ}
    (w : Fin n → EuclideanSpace ℝ (Fin m)) (r : Fin m) (i : Fin n) :
    (stackedBlockMeasurableEquiv n m).symm w (r, i) = w i r := by rfl

theorem measurePreserving_stackedBlockMeasurableEquiv (n m : ℕ) :
    MeasurePreserving (stackedBlockMeasurableEquiv n m) volume volume := by
  have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin m × Fin n → ℝ)).symm volume volume :=
    PiLp.volume_preserving_ofLp (Fin m × Fin n)
  have h2 : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Σ _ : Fin n, Fin m ↦ ℝ)
        ((Equiv.prodComm (Fin m) (Fin n)).trans
          (Equiv.sigmaEquivProd (Fin n) (Fin m)).symm)) volume volume :=
    measurePreserving_piCongrLeft (fun _ : Σ _ : Fin n, Fin m ↦ (volume : Measure ℝ)) _
  have h3 : MeasurePreserving
      (MeasurableEquiv.piCurry (fun (_ : Fin n) (_ : Fin m) ↦ ℝ)) volume volume :=
    TauCeti.measurePreserving_piCurry (fun (_ : Fin n) (_ : Fin m) ↦ (volume : Measure ℝ))
  have h4 : MeasurePreserving
      (MeasurableEquiv.piCongrRight fun _ : Fin n ↦ MeasurableEquiv.toLp 2 (Fin m → ℝ))
      volume volume := volume_preserving_pi fun _ : Fin n ↦ PiLp.volume_preserving_toLp (Fin m)
  exact (h1.trans h2).trans (h3.trans h4)

/-- Block-diagonal Gaussian CDF product formula (`main.tex:285`). -/
theorem mvNormalZeroCDF_stackedCovMatrix_eq_prod {n m : ℕ}
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (y : Fin n → Fin (m + 1)) (u : EuclideanSpace ℝ (Fin m × Fin n)) :
    mvNormalZeroCDF (stackedCovMatrix S y) u =
      ∏ i : Fin n, mvNormalZeroCDF (obsBlockCov S (y i)) (WithLp.toLp 2 fun r ↦ u (r, i)) := by
  rw [mvNormalZeroCDF_def, ← integral_indicator (measurableSet_orthantIic u)]
  let g : Fin n → EuclideanSpace ℝ (Fin m) → ℝ := fun i ↦
    (orthantIic (WithLp.toLp 2 fun r ↦ u (r, i))).indicator
      (multivariateGaussianPDFReal 0 (obsBlockCov S (y i)))
  have hpoint : ∀ z : EuclideanSpace ℝ (Fin m × Fin n),
      (orthantIic u).indicator (multivariateGaussianPDFReal 0 (stackedCovMatrix S y)) z =
        ∏ i : Fin n, g i (stackedBlockMeasurableEquiv n m z i) := by
    intro z
    by_cases hz : z ∈ orthantIic u
    · rw [Set.indicator_of_mem hz, multivariateGaussianPDFReal_stackedCovMatrix_eq_prod hS y z]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hzi : stackedBlockMeasurableEquiv n m z i ∈
          orthantIic (WithLp.toLp 2 fun r ↦ u (r, i)) := by
        rw [mem_orthantIic_iff] at hz ⊢
        intro r; rw [stackedBlockMeasurableEquiv_apply]; exact hz (r, i)
      dsimp only [g]; rw [Set.indicator_of_mem hzi, stackedBlockMeasurableEquiv_apply]
    · rw [Set.indicator_of_notMem hz]; rw [mem_orthantIic_iff] at hz; push Not at hz
      obtain ⟨⟨r₀, i₀⟩, hri₀⟩ := hz
      have hzi₀ : stackedBlockMeasurableEquiv n m z i₀ ∉
          orthantIic (WithLp.toLp 2 fun r ↦ u (r, i₀)) := by
        rw [mem_orthantIic_iff]; push Not
        exact ⟨r₀, by simpa [stackedBlockMeasurableEquiv_apply] using hri₀⟩
      refine (Finset.prod_eq_zero (Finset.mem_univ i₀) ?_).symm
      dsimp only [g]; exact Set.indicator_of_notMem hzi₀ _
  simp_rw [hpoint]
  have hcomp := (measurePreserving_stackedBlockMeasurableEquiv n m).integral_comp
    (stackedBlockMeasurableEquiv n m).measurableEmbedding
    (fun w : Fin n → EuclideanSpace ℝ (Fin m) ↦ ∏ i : Fin n, g i (w i))
  rw [hcomp, MeasureTheory.integral_fintype_prod_volume_eq_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [show g i = (orthantIic (WithLp.toLp 2 fun r ↦ u (r, i))).indicator
      (multivariateGaussianPDFReal 0 (obsBlockCov S (y i))) from rfl,
    integral_indicator (measurableSet_orthantIic _), mvNormalZeroCDF_def]

/-- **Proposition 1** (`\label{prop2}`, Equation `(4)`, `main.tex:278–290`). -/
theorem proposition_1_mnpLikelihood {n m p : ℕ}
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))
    (β : EuclideanSpace ℝ (Fin m × Fin p)) :
    mnpLikelihood S X y β =
        ∏ i : Fin n, mvNormalZeroCDF (obsBlockCov S (y i))
          (WithLp.toLp 2 (obsDesignBlock (X i) (y i) *ᵥ β.ofLp)) ∧
      (∏ i : Fin n, mvNormalZeroCDF (obsBlockCov S (y i))
          (WithLp.toLp 2 (obsDesignBlock (X i) (y i) *ᵥ β.ofLp))) =
        mvNormalZeroCDF (stackedCovMatrix S y) (mnpJointMean X y β) := by
  refine ⟨?_, ?_⟩
  · rw [mnpLikelihood_def]
    exact Finset.prod_congr rfl fun i _ ↦ mnpChoiceProb_eq_mvNormalZeroCDF hS (X i) β (y i)
  · rw [mvNormalZeroCDF_stackedCovMatrix_eq_prod hS y (mnpJointMean X y β)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    congr 1; ext r; simp [mnpJointMean_apply]

theorem mnpLikelihood_eq_mvNormalZeroCDF {n m p : ℕ}
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))
    (β : EuclideanSpace ℝ (Fin m × Fin p)) :
    mnpLikelihood S X y β = mvNormalZeroCDF (stackedCovMatrix S y) (mnpJointMean X y β) :=
  (proposition_1_mnpLikelihood hS X y β).1.trans (proposition_1_mnpLikelihood hS X y β).2

/-! ### 4. Theorem 1: Unified Skew-Normal Posterior Distribution (`main.tex:294–302`) -/

/-- Diagonal-scaling invariance of $\Phi_h$ (`main.tex:263, 297–300`). -/
theorem mvNormalZeroCDF_diagonal_inv_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → ℝ} (hd : ∀ k, 0 < d k) {W : Matrix ι ι ℝ} (hW : W.PosDef)
    (u : EuclideanSpace ℝ ι) :
    mvNormalZeroCDF ((Matrix.diagonal d)⁻¹ * W * (Matrix.diagonal d)⁻¹)
      (WithLp.toLp 2 ((Matrix.diagonal d)⁻¹ *ᵥ u.ofLp)) = mvNormalZeroCDF W u := by
  have hdinv : (Matrix.diagonal d)⁻¹ = Matrix.diagonal fun k ↦ (d k)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext k; exact mul_inv_cancel₀ (hd k).ne'
  have hdinvmul : (Matrix.diagonal d)⁻¹ * Matrix.diagonal d = 1 := by
    rw [hdinv, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext k; exact inv_mul_cancel₀ (hd k).ne'
  have hdsymm : ((Matrix.diagonal d)⁻¹)ᵀ = (Matrix.diagonal d)⁻¹ := by
    rw [hdinv, Matrix.diagonal_transpose]
  have hW' : ((Matrix.diagonal d)⁻¹ * W * (Matrix.diagonal d)⁻¹).PosDef := by
    have hsymm : ((Matrix.diagonal d)⁻¹)ᴴ = (Matrix.diagonal d)⁻¹ := hdsymm
    nth_rw 2 [← hsymm]
    refine hW.mul_mul_conjTranspose_same fun x y hxy ↦ ?_
    change x ᵥ* (Matrix.diagonal d)⁻¹ = y ᵥ* (Matrix.diagonal d)⁻¹ at hxy
    have hmul := congrArg (· ᵥ* Matrix.diagonal d) hxy
    simpa only [Matrix.vecMul_vecMul, hdinvmul, Matrix.vecMul_one] using hmul
  let L := ((Matrix.diagonal d)⁻¹).toEuclideanLin
  have hL : Measurable ⇑L := L.toContinuousLinearMap.measurable
  have hmap : (multivariateGaussian 0 W).map L =
      multivariateGaussian 0 ((Matrix.diagonal d)⁻¹ * W * (Matrix.diagonal d)⁻¹) := by
    simpa [L, hdsymm] using
      TauCeti.Probability.map_affine_multivariateGaussian 0 hW.posSemidef (Matrix.diagonal d)⁻¹ 0
  have hpre : L ⁻¹' orthantIic (WithLp.toLp 2 ((Matrix.diagonal d)⁻¹ *ᵥ u.ofLp)) =
      orthantIic u := by
    ext z
    rw [Set.mem_preimage, mem_orthantIic_iff, mem_orthantIic_iff]
    refine forall_congr' fun k ↦ ?_
    simp only [L, Matrix.toLpLin_apply, hdinv, Matrix.mulVec_diagonal]
    exact mul_le_mul_iff_right₀ (inv_pos.mpr (hd k))
  rw [← measureReal_multivariateGaussian_orthantIic hW',
    ← measureReal_multivariateGaussian_orthantIic hW, ← hmap,
    Measure.real_def, Measure.real_def,
    Measure.map_apply hL (measurableSet_orthantIic _), hpre]

theorem mvNormalZeroCDF_corrMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) (u : EuclideanSpace ℝ ι) :
    mvNormalZeroCDF (corrMatrix M) (WithLp.toLp 2 ((diagScaleMatrix M)⁻¹ *ᵥ u.ofLp)) =
      mvNormalZeroCDF M u := by
  rw [corrMatrix_def, diagScaleMatrix_def]
  exact mvNormalZeroCDF_diagonal_inv_mul (fun k ↦ Real.sqrt_pos.mpr hM.diag_pos) hM u

theorem mvNormalZeroCDF_postGammaMatrix_zero {n m p : ℕ} (ν : ℝ)
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1)) :
    mvNormalZeroCDF (postGammaMatrix ν S X y) 0 = mvNormalZeroCDF (mnpMarginalCov ν S X y) 0 := by
  rw [postGammaMatrix_eq_corrMatrix]
  simpa using mvNormalZeroCDF_corrMatrix (mnpMarginalCov_posDef ν hS X y) 0

/-- First posterior parameter identity for Theorem 1 (`main.tex:297–300`). -/
theorem postDeltaMatrix_transpose_mul_inv {n m p : ℕ} {ν : ℝ} (hν : 0 < ν)
    (S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1)) :
    (postDeltaMatrix ν S X y)ᵀ * (corrMatrix (mnpPriorCov m p ν))⁻¹ *
        (diagScaleMatrix (mnpPriorCov m p ν))⁻¹ =
      (postScaleMatrix ν S X y)⁻¹ * stackedDesignMatrix X y := by
  have hωinv : (diagScaleMatrix (mnpPriorCov m p ν))⁻¹ =
      ν⁻¹ • (1 : Matrix (Fin m × Fin p) (Fin m × Fin p) ℝ) := by
    rw [diagScaleMatrix_mnpPriorCov hν]
    refine Matrix.inv_eq_right_inv ?_; simp [smul_smul, inv_mul_cancel₀ hν.ne']
  rw [corrMatrix_mnpPriorCov hν, inv_one, Matrix.mul_one, hωinv,
    postDeltaMatrix_def, Matrix.transpose_smul, Matrix.transpose_mul,
    Matrix.transpose_transpose, postScaleMatrix_def, diagScaleMatrix_inv_transpose,
    Matrix.mul_smul, Matrix.mul_one, smul_smul, inv_mul_cancel₀ hν.ne', one_smul]

/-- Second posterior parameter identity for Theorem 1 (`main.tex:297–300`). -/
theorem postGammaMatrix_sub_postDeltaMatrix_quadratic {n m p : ℕ} {ν : ℝ} (hν : 0 < ν)
    (S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1)) :
    postGammaMatrix ν S X y -
        (postDeltaMatrix ν S X y)ᵀ * (corrMatrix (mnpPriorCov m p ν))⁻¹ *
          postDeltaMatrix ν S X y =
      (postScaleMatrix ν S X y)⁻¹ * stackedCovMatrix S y * (postScaleMatrix ν S X y)⁻¹ := by
  rw [corrMatrix_mnpPriorCov hν, inv_one, Matrix.mul_one,
    postGammaMatrix_def, mnpMarginalCov_def, postDeltaMatrix_def,
    Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hsymm : ((postScaleMatrix ν S X y)⁻¹)ᵀ = (postScaleMatrix ν S X y)⁻¹ := by
    rw [postScaleMatrix_def, diagScaleMatrix_inv_transpose]
  rw [hsymm, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  simp only [Matrix.mul_assoc, add_sub_cancel_left]

/-- **Theorem 1** (`\label{teo1}`, Equation `(5)`, `main.tex:294–302`). -/
theorem theorem_1_sunPosteriorPDFReal {n m p : ℕ} {ν : ℝ} (hν : 0 < ν)
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))
    (β : EuclideanSpace ℝ (Fin m × Fin p)) :
    sunPDFReal 0 (mnpPriorCov m p ν) (postDeltaMatrix ν S X y) 0 (postGammaMatrix ν S X y) β =
      mnpPriorPDFReal m p ν β * mnpLikelihood S X y β /
        mvNormalZeroCDF (mnpMarginalCov ν S X y) 0 := by
  rw [sunPDFReal_def, ← mnpPriorPDFReal_apply,
    postGammaMatrix_sub_postDeltaMatrix_quadratic hν S X y,
    postDeltaMatrix_transpose_mul_inv hν S X y,
    mvNormalZeroCDF_postGammaMatrix_zero ν hS X y, zero_add, sub_zero]
  have hvec : ((postScaleMatrix ν S X y)⁻¹ * stackedDesignMatrix X y) *ᵥ β.ofLp =
      (postScaleMatrix ν S X y)⁻¹ *ᵥ (mnpJointMean X y β).ofLp := by
    rw [mnpJointMean_def, Matrix.mulVec_mulVec]
  rw [hvec]
  have hcdf : mvNormalZeroCDF
      ((postScaleMatrix ν S X y)⁻¹ * stackedCovMatrix S y * (postScaleMatrix ν S X y)⁻¹)
      (WithLp.toLp 2 ((postScaleMatrix ν S X y)⁻¹ *ᵥ (mnpJointMean X y β).ofLp)) =
        mnpLikelihood S X y β := by
    rw [postScaleMatrix_def, diagScaleMatrix_def,
      mvNormalZeroCDF_diagonal_inv_mul
        (fun k ↦ Real.sqrt_pos.mpr (mnpMarginalCov_posDef ν hS X y).diag_pos)
        (stackedCovMatrix_posDef hS y) (mnpJointMean X y β),
      mnpLikelihood_eq_mvNormalZeroCDF hS X y β]
  rw [hcdf, mul_div_assoc]

end Papers.arxiv_2206_00720
