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

public import Papers.arxiv_2206_00720.CaviAlgorithm
public import Papers.arxiv_2206_00720.SunAdditive
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Section 3 (Part 3): Approximate Posterior Moments, Block-Diagonal Covariance & Non-Vacuity

This module formalizes the concluding moment identities, truncated-normal integrability,
block-diagonal sampling structure, and measure-level Equation `(6b)` conditional independence of
Section 3 (`main.tex:326, 375, 407–413`) of Fasano, Rebaudo, and Anceschi (`arXiv:2206.00720v1`),
together with an explicit non-degenerate witness for the full paper pipeline:
1. **Conditional Gaussian weight matrix & moment maps** (`main.tex:407–412`):
   `condBetaWeightMatrix`, `approxPostBetaMean`, `approxPostBetaCov`,
   `integral_condBeta_eq_condBetaMean`, `covMatrix_condBeta_eq_condBetaCov`, and
   `covMatrix_map_toEuclideanLin`.
2. **Marginal variational distribution $q^*(\boldsymbol{\beta})$ & Laws of Total Expectation /
   Total Variance** (`main.tex:407–412`): `pfmbJointMeasure`, `pfmbMarginalBetaMeasure`,
   `pfmbMarginalBetaMeasure_eq_map_prod`, `integral_pfmbMarginalBetaMeasure`,
   `covMatrix_pfmbMarginalBetaMeasure`, `integral_condBetaMean_eq`, and `totalCov_condBeta_eq`.
3. **Truncated multivariate normal $L^2$/integrability, unconditional Algorithm 2 moments &
   block-diagonal covariance** (`main.tex:375, 407–413`):
   `truncatedNormalMeasure_eq_smul_restrict`, `memLp_two_id_truncatedNormalMeasure`,
   `integrable_id_truncatedNormalMeasure`, `memLp_two_id_truncatedNormalMeasure_nonnegOrthant`,
   `integrable_id_truncatedNormalMeasure_nonnegOrthant`, `memLp_two_id_caviOptimalFactorMeasure`,
   `integrable_id_caviOptimalFactorMeasure`, `factorizedUnitMeasure`,
   `memLp_two_id_factorizedUnitMeasure`, `integrable_id_factorizedUnitMeasure`,
   `integral_factorizedUnitMeasure_apply`, `covMatrix_factorizedUnitMeasure_diag`,
   `covMatrix_factorizedUnitMeasure_offDiag`, `algo2MarginalZMeasure`,
   `memLp_two_id_algo2MarginalZMeasure`, `integrable_id_algo2MarginalZMeasure`,
   `integral_algo2MarginalZMeasure_apply`, `covMatrix_algo2MarginalZMeasure_blockDiagonal`,
   `integral_pfmbMarginalBetaMeasure_algo2`, and `covMatrix_pfmbMarginalBetaMeasure_algo2`.
4. **Measure-level conditional independence of Equation `(6b)`** (`main.tex:326`):
   `dualLatentCondMeasure_eq_factorizedUnitMeasure`.
5. **Full non-vacuity witness**: `exists_mnp_sun_cavi_witness` on a non-degenerate
   $(n = 2, L = 3, p = 2)$ multinomial probit model.
-/

public section

namespace Papers.arxiv_2206_00720

open MeasureTheory ProbabilityTheory Matrix TauCeti TauCeti.Probability
open scoped Matrix Kronecker ENNReal RealInnerProductSpace

variable {n m p : ℕ}

/-! ### 1. Conditional Gaussian Weight Matrix & Approximate Posterior Moment Maps -/

section MomentDefs

variable (ν : ℝ) (S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
  (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))

/-- The linear weight matrix
$\mathbf{W} = \mathbf{V}\bar{\mathbf{X}}^\top \boldsymbol{\Lambda}^{-1}$ mapping
$\bar{\mathbf{z}}$ to $\mathbb{E}_{q^*}[\boldsymbol{\beta} \mid \bar{\mathbf{z}}]$
(`main.tex:383, 410–411`). -/
noncomputable def condBetaWeightMatrix :
    Matrix (Fin m × Fin p) (Fin m × Fin n) ℝ :=
  condBetaCov ν S X y * (stackedDesignMatrix X y)ᵀ * (stackedCovMatrix S y)⁻¹

theorem condBetaWeightMatrix_def :
    condBetaWeightMatrix ν S X y =
      condBetaCov ν S X y * (stackedDesignMatrix X y)ᵀ * (stackedCovMatrix S y)⁻¹ := by rfl

/-- `condBetaMean` is the continuous linear map induced by `condBetaWeightMatrix`. -/
theorem condBetaMean_eq_toEuclideanLin (z : EuclideanSpace ℝ (Fin m × Fin n)) :
    condBetaMean ν S X y z = (condBetaWeightMatrix ν S X y).toEuclideanLin z := by
  rw [condBetaMean_def, condBetaWeightMatrix_def]; rfl

/-- Approximate variational posterior mean
$\mathbb{E}_{q^*(\boldsymbol{\beta})}(\boldsymbol{\beta}) =
\mathbf{V}\bar{\mathbf{X}}^\top \boldsymbol{\Lambda}^{-1}
\mathbb{E}_{q^*(\bar{\mathbf{z}})}[\bar{\mathbf{z}}]$ (`main.tex:410`). -/
noncomputable def approxPostBetaMean (mZ : EuclideanSpace ℝ (Fin m × Fin n)) :
    EuclideanSpace ℝ (Fin m × Fin p) :=
  WithLp.toLp 2 (condBetaWeightMatrix ν S X y *ᵥ mZ.ofLp)

theorem approxPostBetaMean_def (mZ : EuclideanSpace ℝ (Fin m × Fin n)) :
    approxPostBetaMean ν S X y mZ =
      WithLp.toLp 2 (condBetaWeightMatrix ν S X y *ᵥ mZ.ofLp) := by rfl

/-- Approximate variational posterior covariance
$\mathrm{var}_{q^*(\boldsymbol{\beta})}(\boldsymbol{\beta}) =
\mathbf{V} + \mathbf{V}\bar{\mathbf{X}}^\top \boldsymbol{\Lambda}^{-1}
\mathrm{var}_{q^*(\bar{\mathbf{z}})}(\bar{\mathbf{z}})
\boldsymbol{\Lambda}^{-1} \bar{\mathbf{X}}\mathbf{V}$ (`main.tex:411`). -/
noncomputable def approxPostBetaCov
    (VZ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) :
    Matrix (Fin m × Fin p) (Fin m × Fin p) ℝ :=
  condBetaCov ν S X y +
    condBetaWeightMatrix ν S X y * VZ *
      ((stackedCovMatrix S y)⁻¹ * stackedDesignMatrix X y * condBetaCov ν S X y)

theorem approxPostBetaCov_def (VZ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) :
    approxPostBetaCov ν S X y VZ =
      condBetaCov ν S X y +
        condBetaWeightMatrix ν S X y * VZ *
          ((stackedCovMatrix S y)⁻¹ * stackedDesignMatrix X y * condBetaCov ν S X y) := by rfl

end MomentDefs

/-- Transpose identity $(\mathbf{V}\bar{\mathbf{X}}^\top \boldsymbol{\Lambda}^{-1})^\top =
\boldsymbol{\Lambda}^{-1}\bar{\mathbf{X}}\mathbf{V}$. -/
theorem condBetaWeightMatrix_transpose {ν : ℝ} (hν : ν ≠ 0)
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1)) :
    (condBetaWeightMatrix ν S X y)ᵀ =
      (stackedCovMatrix S y)⁻¹ * stackedDesignMatrix X y * condBetaCov ν S X y := by
  have hV : (condBetaCov ν S X y)ᵀ = condBetaCov ν S X y :=
    (condBetaCov_posDef hν hS X y).isHermitian.eq
  have hΛ : ((stackedCovMatrix S y)⁻¹)ᵀ = (stackedCovMatrix S y)⁻¹ :=
    (stackedCovMatrix_posDef hS y).inv.isHermitian.eq
  rw [condBetaWeightMatrix_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hV, hΛ, Matrix.mul_assoc]

/-- `approxPostBetaCov` written in conjugate form $\mathbf{V} + \mathbf{W} \mathbf{V}_z
\mathbf{W}^\top$. -/
theorem approxPostBetaCov_eq_conj {ν : ℝ} (hν : ν ≠ 0)
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))
    (VZ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) :
    approxPostBetaCov ν S X y VZ =
      condBetaCov ν S X y +
        condBetaWeightMatrix ν S X y * VZ * (condBetaWeightMatrix ν S X y)ᵀ := by
  rw [approxPostBetaCov_def, condBetaWeightMatrix_transpose hν hS X y]

/-- Conditional expectation $\mathbb{E}_{q^*}[\boldsymbol{\beta} \mid \bar{\mathbf{z}}] =
\mathbf{V}\bar{\mathbf{X}}^\top \boldsymbol{\Lambda}^{-1} \bar{\mathbf{z}}$ (`main.tex:383`). -/
theorem integral_condBeta_eq_condBetaMean (ν : ℝ)
    (S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))
    (z : EuclideanSpace ℝ (Fin m × Fin n)) :
    ∫ β, β ∂(optimalCondBetaMeasure ν S X y z) = condBetaMean ν S X y z := by
  rw [optimalCondBetaMeasure_def]
  exact integral_of_hasLaw_multivariateGaussian
    ⟨aemeasurable_id, Measure.map_id⟩

/-- Conditional covariance $\mathrm{var}_{q^*}(\boldsymbol{\beta} \mid \bar{\mathbf{z}}) =
\mathbf{V}$ (`main.tex:383`). -/
theorem covMatrix_condBeta_eq_condBetaCov {ν : ℝ} (hν : ν ≠ 0)
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))
    (z : EuclideanSpace ℝ (Fin m × Fin n)) :
    covMatrix (optimalCondBetaMeasure ν S X y z) = condBetaCov ν S X y := by
  rw [optimalCondBetaMeasure_def]
  exact covMatrix_multivariateGaussian _ (condBetaCov_posDef hν hS X y).posSemidef

/-- Covariance transformation under a linear map $\mathbf{W}$:
$\mathrm{cov}(\mathbf{W}_* \mu) = \mathbf{W}\,\mathrm{cov}(\mu)\,\mathbf{W}^\top$. -/
theorem covMatrix_map_toEuclideanLin {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Finite κ]
    (W : Matrix κ ι ℝ) (μ : Measure (EuclideanSpace ℝ ι))
    [IsFiniteMeasure μ] (hμ : MemLp id 2 μ) :
    covMatrix (μ.map W.toEuclideanLin) = W * covMatrix μ * Wᵀ := by
  have : Fintype κ := Fintype.ofFinite κ
  have hW_cont : Continuous W.toEuclideanLin :=
    W.toEuclideanLin.toContinuousLinearMap.continuous
  ext a b
  rw [covMatrix_apply]
  have heval : ∀ k : κ, Continuous (fun y : EuclideanSpace ℝ κ ↦ y k) :=
    fun k ↦ (EuclideanSpace.proj k).continuous
  rw [covariance_map (heval a).aestronglyMeasurable (heval b).aestronglyMeasurable
    hW_cont.measurable.aemeasurable]
  let wa : EuclideanSpace ℝ ι := WithLp.toLp 2 (W a)
  let wb : EuclideanSpace ℝ ι := WithLp.toLp 2 (W b)
  have hrow : ∀ (k : κ) (x : EuclideanSpace ℝ ι),
      (W.toEuclideanLin x) k = ⟪WithLp.toLp 2 (W k), x⟫ := fun k x ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    change (W *ᵥ x.ofLp) k = (W k) ⬝ᵥ x.ofLp
    rfl
  have hca : ((fun y : EuclideanSpace ℝ κ ↦ y a) ∘ W.toEuclideanLin) =
      fun x ↦ ⟪wa, x⟫ := by ext x; exact hrow a x
  have hcb : ((fun y : EuclideanSpace ℝ κ ↦ y b) ∘ W.toEuclideanLin) =
      fun x ↦ ⟪wb, x⟫ := by ext x; exact hrow b x
  rw [hca, hcb, ← covarianceBilin_apply_eq_cov hμ, covarianceBilin_eq_covMatrix μ hμ]
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  change (W a) ⬝ᵥ ((covMatrix μ) *ᵥ (W b)) = (W * covMatrix μ * Wᵀ) a b
  simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-! ### 2. Marginal Variational Measure $q^*(\boldsymbol{\beta})$ & Total Moment Identities -/

section MarginalVariational

variable (ν : ℝ) (S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
  (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))

/-- The joint variational measure $q^*(\bar{\mathbf{z}}, \boldsymbol{\beta}) =
q^*(\bar{\mathbf{z}}) \otimes_{\mathrm{compProd}} q^*(\boldsymbol{\beta} \mid \bar{\mathbf{z}})$
(`main.tex:386, 407`). -/
noncomputable def pfmbJointMeasure
    (qz : Measure (EuclideanSpace ℝ (Fin m × Fin n))) :
    Measure (EuclideanSpace ℝ (Fin m × Fin n) × EuclideanSpace ℝ (Fin m × Fin p)) :=
  qz.compProd (optimalCondBetaKernel ν S X y)

theorem pfmbJointMeasure_def (qz : Measure (EuclideanSpace ℝ (Fin m × Fin n))) :
    pfmbJointMeasure ν S X y qz = qz.compProd (optimalCondBetaKernel ν S X y) := by rfl

/-- The marginal variational posterior measure $q^*(\boldsymbol{\beta}) =
\int q^*(\boldsymbol{\beta} \mid \bar{\mathbf{z}})\, dq^*(\bar{\mathbf{z}})$
(`main.tex:407–412`). -/
noncomputable def pfmbMarginalBetaMeasure
    (qz : Measure (EuclideanSpace ℝ (Fin m × Fin n))) :
    Measure (EuclideanSpace ℝ (Fin m × Fin p)) :=
  (pfmbJointMeasure ν S X y qz).snd

theorem pfmbMarginalBetaMeasure_def (qz : Measure (EuclideanSpace ℝ (Fin m × Fin n))) :
    pfmbMarginalBetaMeasure ν S X y qz = (pfmbJointMeasure ν S X y qz).snd := by rfl

theorem pfmbMarginalBetaMeasure_eq_bind
    (qz : Measure (EuclideanSpace ℝ (Fin m × Fin n))) [SFinite qz] :
    pfmbMarginalBetaMeasure ν S X y qz = qz.bind (optimalCondBetaKernel ν S X y) := by
  have : IsMarkovKernel (optimalCondBetaKernel ν S X y) :=
    isMarkovKernel_optimalCondBetaKernel ν S X y
  rw [pfmbMarginalBetaMeasure_def, pfmbJointMeasure_def, Measure.snd_compProd]

theorem isProbabilityMeasure_pfmbJointMeasure
    (qz : Measure (EuclideanSpace ℝ (Fin m × Fin n))) [IsProbabilityMeasure qz] :
    IsProbabilityMeasure (pfmbJointMeasure ν S X y qz) := by
  have : IsMarkovKernel (optimalCondBetaKernel ν S X y) :=
    isMarkovKernel_optimalCondBetaKernel ν S X y
  rw [pfmbJointMeasure_def]; infer_instance

theorem isProbabilityMeasure_pfmbMarginalBetaMeasure
    (qz : Measure (EuclideanSpace ℝ (Fin m × Fin n))) [IsProbabilityMeasure qz] :
    IsProbabilityMeasure (pfmbMarginalBetaMeasure ν S X y qz) := by
  have : IsProbabilityMeasure (pfmbJointMeasure ν S X y qz) :=
    isProbabilityMeasure_pfmbJointMeasure ν S X y qz
  rw [pfmbMarginalBetaMeasure_def, Measure.snd]
  exact ⟨by rw [Measure.map_apply measurable_snd .univ, Set.preimage_univ, measure_univ]⟩

end MarginalVariational

/-- Additive representation of the marginal variational measure:
$q^*(\boldsymbol{\beta}) = \mathrm{Law}(\mathbf{W}\bar{\mathbf{z}} + \boldsymbol{\varepsilon})$
for independent $\bar{\mathbf{z}} \sim q^*(\bar{\mathbf{z}})$ and
$\boldsymbol{\varepsilon} \sim \mathcal{N}(\mathbf{0}, \mathbf{V})$. -/
theorem pfmbMarginalBetaMeasure_eq_map_prod {ν : ℝ} (hν : ν ≠ 0)
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))
    (qz : Measure (EuclideanSpace ℝ (Fin m × Fin n))) [IsProbabilityMeasure qz] :
    pfmbMarginalBetaMeasure ν S X y qz =
      (qz.prod (multivariateGaussian 0 (condBetaCov ν S X y))).map
        (fun pr ↦ (condBetaWeightMatrix ν S X y).toEuclideanLin pr.1 + pr.2) := by
  have hV_psd : (condBetaCov ν S X y).PosSemidef := (condBetaCov_posDef hν hS X y).posSemidef
  let W := condBetaWeightMatrix ν S X y
  let f : EuclideanSpace ℝ (Fin m × Fin n) × EuclideanSpace ℝ (Fin m × Fin p) →
      EuclideanSpace ℝ (Fin m × Fin p) := fun pr ↦ W.toEuclideanLin pr.1 + pr.2
  have hf_meas : Measurable f :=
    (W.toEuclideanLin.toContinuousLinearMap.continuous.comp continuous_fst).add continuous_snd
      |>.measurable
  ext s hs
  rw [pfmbMarginalBetaMeasure_eq_bind,
    Measure.bind_apply hs (optimalCondBetaKernel ν S X y).measurable.aemeasurable,
    Measure.map_apply hf_meas hs, Measure.prod_apply (hf_meas hs)]
  refine lintegral_congr fun z ↦ ?_
  rw [optimalCondBetaKernel_apply, optimalCondBetaMeasure_def, condBetaMean_eq_toEuclideanLin]
  have hshift := map_add_smul_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin m × Fin p)) hV_psd (W.toEuclideanLin z) (1 : ℝ)
  simp only [one_smul, smul_zero, add_zero, one_pow] at hshift
  rw [← hshift, Measure.map_apply (continuous_const_add (W.toEuclideanLin z)).measurable hs]
  rfl

/-- **Approximate Posterior Mean (`main.tex:410`)** for the genuine marginal variational
measure $q^*(\boldsymbol{\beta})$:
$\mathbb{E}_{q^*(\boldsymbol{\beta})}[\boldsymbol{\beta}] =
\mathbf{V}\bar{\mathbf{X}}^\top \boldsymbol{\Lambda}^{-1}
\mathbb{E}_{q^*(\bar{\mathbf{z}})}[\bar{\mathbf{z}}]$. -/
theorem integral_pfmbMarginalBetaMeasure {ν : ℝ} (hν : ν ≠ 0)
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))
    (qz : Measure (EuclideanSpace ℝ (Fin m × Fin n))) [IsProbabilityMeasure qz]
    (hqz : Integrable id qz) :
    ∫ β, β ∂(pfmbMarginalBetaMeasure ν S X y qz) =
      approxPostBetaMean ν S X y (∫ z, z ∂qz) := by
  let W := condBetaWeightMatrix ν S X y
  let Wclm := W.toEuclideanLin.toContinuousLinearMap
  let γ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin m × Fin p)) (condBetaCov ν S X y)
  have hγ_int : Integrable id γ := IsGaussian.integrable_id
  have hγ_mean : ∫ ε, ε ∂γ = 0 :=
    integral_of_hasLaw_multivariateGaussian ⟨aemeasurable_id, Measure.map_id⟩
  have hf_meas : Measurable (fun pr : EuclideanSpace ℝ (Fin m × Fin n) ×
      EuclideanSpace ℝ (Fin m × Fin p) ↦ Wclm pr.1 + pr.2) :=
    (Wclm.continuous.comp continuous_fst).add continuous_snd |>.measurable
  rw [pfmbMarginalBetaMeasure_eq_map_prod hν hS X y qz]
  change ∫ β, id β ∂((qz.prod γ).map fun pr ↦ Wclm pr.1 + pr.2) = _
  rw [integral_map hf_meas.aemeasurable aestronglyMeasurable_id]
  have h1_int : Integrable (fun pr : EuclideanSpace ℝ (Fin m × Fin n) ×
      EuclideanSpace ℝ (Fin m × Fin p) ↦ Wclm pr.1) (qz.prod γ) :=
    (Wclm.integrable_comp hqz).comp_fst γ
  have h2_int : Integrable (fun pr : EuclideanSpace ℝ (Fin m × Fin n) ×
      EuclideanSpace ℝ (Fin m × Fin p) ↦ pr.2) (qz.prod γ) :=
    hγ_int.comp_snd qz
  change ∫ pr, (Wclm pr.1 + pr.2) ∂(qz.prod γ) = _
  rw [integral_add h1_int h2_int]
  have h1_eq : ∫ pr, Wclm pr.1 ∂(qz.prod γ) = Wclm (∫ z, z ∂qz) := by
    have hmp : (qz.prod γ).map Prod.fst = qz := by simp [Measure.map_fst_prod]
    have hmap := integral_map (μ := qz.prod γ) measurable_fst.aemeasurable
      Wclm.continuous.aestronglyMeasurable
    rw [hmp] at hmap
    rw [← hmap]
    exact Wclm.integral_comp_id_comm hqz
  have h2_eq : ∫ pr, pr.2 ∂(qz.prod γ) = 0 := by
    have hmp : (qz.prod γ).map Prod.snd = γ := by simp [Measure.map_snd_prod]
    have hmap := integral_map (μ := qz.prod γ) measurable_snd.aemeasurable
      (aestronglyMeasurable_id (μ := (qz.prod γ).map Prod.snd))
    rw [hmp] at hmap
    change ∫ pr, id (Prod.snd pr) ∂(qz.prod γ) = 0
    rw [← hmap]
    exact hγ_mean
  rw [h1_eq, h2_eq, add_zero, approxPostBetaMean_def]
  rfl

/-- **Approximate Posterior Covariance (`main.tex:411`)** for the genuine marginal variational
measure $q^*(\boldsymbol{\beta})$:
$\mathrm{var}_{q^*(\boldsymbol{\beta})}(\boldsymbol{\beta}) =
\mathbf{V} + \mathbf{V}\bar{\mathbf{X}}^\top \boldsymbol{\Lambda}^{-1}
\mathrm{var}_{q^*(\bar{\mathbf{z}})}(\bar{\mathbf{z}})
\boldsymbol{\Lambda}^{-1}\bar{\mathbf{X}}\mathbf{V}$. -/
theorem covMatrix_pfmbMarginalBetaMeasure {ν : ℝ} (hν : ν ≠ 0)
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))
    (qz : Measure (EuclideanSpace ℝ (Fin m × Fin n))) [IsProbabilityMeasure qz]
    (hqz : MemLp id 2 qz) :
    covMatrix (pfmbMarginalBetaMeasure ν S X y qz) =
      approxPostBetaCov ν S X y (covMatrix qz) := by
  let W := condBetaWeightMatrix ν S X y
  let Wclm := W.toEuclideanLin.toContinuousLinearMap
  let γ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin m × Fin p)) (condBetaCov ν S X y)
  have hV_psd : (condBetaCov ν S X y).PosSemidef := (condBetaCov_posDef hν hS X y).posSemidef
  have hγ_L2 : MemLp id 2 γ := IsGaussian.memLp_two_id
  have hf_meas : Measurable (fun pr : EuclideanSpace ℝ (Fin m × Fin n) ×
      EuclideanSpace ℝ (Fin m × Fin p) ↦ W.toEuclideanLin pr.1 + pr.2) :=
    (Wclm.continuous.comp continuous_fst).add continuous_snd |>.measurable
  rw [approxPostBetaCov_eq_conj hν hS X y, pfmbMarginalBetaMeasure_eq_map_prod hν hS X y qz]
  ext a b
  rw [covMatrix_apply, Matrix.add_apply]
  have heval_cont : ∀ k : Fin m × Fin p,
      Continuous (fun β : EuclideanSpace ℝ (Fin m × Fin p) ↦ β k) :=
    fun k ↦ (EuclideanSpace.proj k).continuous
  rw [covariance_map (heval_cont a).aestronglyMeasurable (heval_cont b).aestronglyMeasurable
    hf_meas.aemeasurable]
  let f1 : Fin m × Fin p →
      EuclideanSpace ℝ (Fin m × Fin n) × EuclideanSpace ℝ (Fin m × Fin p) → ℝ :=
    fun k pr ↦ (Wclm pr.1) k
  let f2 : Fin m × Fin p →
      EuclideanSpace ℝ (Fin m × Fin n) × EuclideanSpace ℝ (Fin m × Fin p) → ℝ :=
    fun k pr ↦ pr.2 k
  have hf1_L2 : ∀ k, MemLp (f1 k) 2 (qz.prod γ) := fun k ↦ by
    have hL2z : MemLp (fun z ↦ (Wclm z) k) 2 qz :=
      ((EuclideanSpace.proj (𝕜 := ℝ) k).comp Wclm).comp_memLp' hqz
    exact hL2z.comp_fst γ
  have hf2_L2 : ∀ k, MemLp (f2 k) 2 (qz.prod γ) := fun k ↦ by
    have hL2e : MemLp (fun ε : EuclideanSpace ℝ (Fin m × Fin p) ↦ ε k) 2 γ :=
      (EuclideanSpace.proj (𝕜 := ℝ) k).comp_memLp' hγ_L2
    exact hL2e.comp_snd qz
  have hcomp_eq : ∀ k,
      ((fun β : EuclideanSpace ℝ (Fin m × Fin p) ↦ β k) ∘
        fun pr ↦ W.toEuclideanLin pr.1 + pr.2) = f1 k + f2 k := fun k ↦ by
    ext pr; rfl
  rw [hcomp_eq a, hcomp_eq b,
    covariance_add_left (hf1_L2 a) (hf2_L2 a) ((hf1_L2 b).add (hf2_L2 b)),
    covariance_add_right (hf1_L2 a) (hf1_L2 b) (hf2_L2 b),
    covariance_add_right (hf2_L2 a) (hf1_L2 b) (hf2_L2 b)]
  have hindep_ab : IndepFun (f1 a) (f2 b) (qz.prod γ) :=
    indepFun_prod ((EuclideanSpace.proj a).comp Wclm).continuous.measurable
      (EuclideanSpace.proj b).continuous.measurable
  have hindep_ba : IndepFun (f2 a) (f1 b) (qz.prod γ) :=
    (indepFun_prod ((EuclideanSpace.proj b).comp Wclm).continuous.measurable
      (EuclideanSpace.proj a).continuous.measurable).symm
  rw [hindep_ab.covariance_eq_zero (hf1_L2 a) (hf2_L2 b),
    hindep_ba.covariance_eq_zero (hf2_L2 a) (hf1_L2 b), add_zero, zero_add]
  have hcov1 : cov[f1 a, f1 b; qz.prod γ] = (W * covMatrix qz * Wᵀ) a b := by
    have hfst : Measure.map Prod.fst (qz.prod γ) = qz := by simp [Measure.map_fst_prod]
    have h1 : cov[f1 a, f1 b; qz.prod γ] =
        cov[fun z ↦ (Wclm z) a, fun z ↦ (Wclm z) b; qz] := by
      have hm := covariance_map (μ := qz.prod γ) (Z := Prod.fst)
        (X := fun z ↦ (Wclm z) a) (Y := fun z ↦ (Wclm z) b)
        ((EuclideanSpace.proj a).comp Wclm).continuous.aestronglyMeasurable
        ((EuclideanSpace.proj b).comp Wclm).continuous.aestronglyMeasurable
        measurable_fst.aemeasurable
      rw [hfst] at hm
      exact hm.symm
    have h2 : cov[fun z ↦ (Wclm z) a, fun z ↦ (Wclm z) b; qz] =
        covMatrix (qz.map W.toEuclideanLin) a b := by
      rw [covMatrix_apply, covariance_map (heval_cont a).aestronglyMeasurable
        (heval_cont b).aestronglyMeasurable
        (show Continuous W.toEuclideanLin from Wclm.continuous).measurable.aemeasurable]
      rfl
    rw [h1, h2, covMatrix_map_toEuclideanLin W qz hqz]
  have hcov2 : cov[f2 a, f2 b; qz.prod γ] = condBetaCov ν S X y a b := by
    have hsnd : Measure.map Prod.snd (qz.prod γ) = γ := by simp [Measure.map_snd_prod]
    have h1 : cov[f2 a, f2 b; qz.prod γ] = covMatrix γ a b := by
      have hm := covariance_map (μ := qz.prod γ) (Z := Prod.snd)
        (X := fun ε : EuclideanSpace ℝ (Fin m × Fin p) ↦ ε a)
        (Y := fun ε : EuclideanSpace ℝ (Fin m × Fin p) ↦ ε b)
        (heval_cont a).aestronglyMeasurable (heval_cont b).aestronglyMeasurable
        measurable_snd.aemeasurable
      rw [hsnd] at hm
      rw [covMatrix_apply]
      exact hm.symm
    rw [h1, covMatrix_multivariateGaussian 0 hV_psd]
  rw [hcov1, hcov2, add_comm]

/-- **Law of Total Expectation (iterated form, `main.tex:410`)**:
$\mathbb{E}_{q^*(\bar{\mathbf{z}})}[\mathbb{E}_{q^*}[\boldsymbol{\beta} \mid \bar{\mathbf{z}}]] =
\mathbf{V}\bar{\mathbf{X}}^\top \boldsymbol{\Lambda}^{-1}
\mathbb{E}_{q^*(\bar{\mathbf{z}})}[\bar{\mathbf{z}}]$. -/
theorem integral_condBetaMean_eq (ν : ℝ)
    (S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))
    (qz : Measure (EuclideanSpace ℝ (Fin m × Fin n)))
    (hqz : Integrable id qz) :
    ∫ z, (∫ β, β ∂(optimalCondBetaMeasure ν S X y z)) ∂qz =
      approxPostBetaMean ν S X y (∫ z, z ∂qz) := by
  simp_rw [integral_condBeta_eq_condBetaMean, condBetaMean_eq_toEuclideanLin]
  exact (condBetaWeightMatrix ν S X y).toEuclideanLin.toContinuousLinearMap.integral_comp_id_comm
    hqz

/-- **Law of Total Variance (iterated form, `main.tex:411`)**: entrywise,
$\mathbb{E}_{q^*(\bar{\mathbf{z}})}[\mathrm{var}_{q^*}(\boldsymbol{\beta} \mid \bar{\mathbf{z}})]
+ \mathrm{var}_{q^*(\bar{\mathbf{z}})}(\mathbb{E}_{q^*}[\boldsymbol{\beta} \mid \bar{\mathbf{z}}])
= \mathbf{V} + \mathbf{V}\bar{\mathbf{X}}^\top \boldsymbol{\Lambda}^{-1}
\mathrm{var}_{q^*(\bar{\mathbf{z}})}(\bar{\mathbf{z}})
\boldsymbol{\Lambda}^{-1}\bar{\mathbf{X}}\mathbf{V}$. -/
theorem totalCov_condBeta_eq {ν : ℝ} (hν : ν ≠ 0)
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))
    (qz : Measure (EuclideanSpace ℝ (Fin m × Fin n))) [IsProbabilityMeasure qz]
    (hqz : MemLp id 2 qz) (a b : Fin m × Fin p) :
    (∫ z, covMatrix (optimalCondBetaMeasure ν S X y z) a b ∂qz) +
        covMatrix (qz.map (condBetaMean ν S X y)) a b =
      approxPostBetaCov ν S X y (covMatrix qz) a b := by
  have hconst : ∫ z, covMatrix (optimalCondBetaMeasure ν S X y z) a b ∂qz =
      condBetaCov ν S X y a b := by
    simp_rw [covMatrix_condBeta_eq_condBetaCov hν hS X y]
    simp [integral_const, probReal_univ]
  have hfun : condBetaMean ν S X y = (condBetaWeightMatrix ν S X y).toEuclideanLin :=
    funext fun z ↦ condBetaMean_eq_toEuclideanLin ν S X y z
  rw [hconst, hfun, covMatrix_map_toEuclideanLin _ qz hqz, approxPostBetaCov_eq_conj hν hS X y]
  rfl

/-! ### 3. Truncated Normal $L^2$/Integrability, Algorithm 2 Moments & Block Covariance -/

/-- A truncated multivariate normal measure on a measurable region $A$ of positive Gaussian mass
equals the normalized restriction of the ambient multivariate Gaussian measure (`main.tex:375`). -/
theorem truncatedNormalMeasure_eq_smul_restrict {κ : Type*} [Fintype κ] [DecidableEq κ]
    (μ : EuclideanSpace ℝ κ) {W : Matrix κ κ ℝ} (hW : W.PosDef)
    {A : Set (EuclideanSpace ℝ κ)} (hA : MeasurableSet A)
    (hZ : 0 < ∫ y in A, multivariateGaussianPDFReal μ W y) :
    truncatedNormalMeasure μ W A =
      ENNReal.ofReal (∫ y in A, multivariateGaussianPDFReal μ W y)⁻¹ •
        (multivariateGaussian μ W).restrict A := by
  set Z := ∫ y in A, multivariateGaussianPDFReal μ W y
  have hZinv_nn : 0 ≤ Z⁻¹ := inv_nonneg.mpr hZ.le
  ext s hs
  rw [truncatedNormalMeasure_def, withDensity_apply _ hs, smul_apply,
    Measure.restrict_apply hs, multivariateGaussian_eq_withDensity hW μ,
    withDensity_apply _ (hs.inter hA), multivariateGaussianPDF_def]
  have hind : ∀ z : EuclideanSpace ℝ κ,
      ENNReal.ofReal (truncatedNormalPDFReal μ W A z) =
        A.indicator
          (fun x ↦ ENNReal.ofReal Z⁻¹ * ENNReal.ofReal (multivariateGaussianPDFReal μ W x)) z := by
    intro z
    rw [truncatedNormalPDFReal_def]
    by_cases hz : z ∈ A
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, div_eq_inv_mul,
        ENNReal.ofReal_mul hZinv_nn]
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, ENNReal.ofReal_zero]
  simp_rw [hind]
  rw [setLIntegral_indicator hA, Set.inter_comm A s,
    lintegral_const_mul _ (measurable_multivariateGaussianPDFReal μ W).ennreal_ofReal]
  rfl

/-- Every truncated multivariate normal measure with positive normalizing mass has finite second
moments (`MemLp id 2`, `main.tex:375, 407–413`). -/
theorem memLp_two_id_truncatedNormalMeasure {κ : Type*} [Fintype κ] [DecidableEq κ]
    (μ : EuclideanSpace ℝ κ) {W : Matrix κ κ ℝ} (hW : W.PosDef)
    {A : Set (EuclideanSpace ℝ κ)} (hA : MeasurableSet A)
    (hZ : 0 < ∫ y in A, multivariateGaussianPDFReal μ W y) :
    MemLp id 2 (truncatedNormalMeasure μ W A) := by
  rw [truncatedNormalMeasure_eq_smul_restrict μ hW hA hZ]
  exact ((IsGaussian.memLp_two_id (μ := multivariateGaussian μ W)).restrict A).smul_measure
    ENNReal.ofReal_ne_top

/-- Every truncated multivariate normal measure with positive normalizing mass has finite first
moment (`Integrable id`, `main.tex:375, 407–413`). -/
theorem integrable_id_truncatedNormalMeasure {κ : Type*} [Fintype κ] [DecidableEq κ]
    (μ : EuclideanSpace ℝ κ) {W : Matrix κ κ ℝ} (hW : W.PosDef)
    {A : Set (EuclideanSpace ℝ κ)} (hA : MeasurableSet A)
    (hZ : 0 < ∫ y in A, multivariateGaussianPDFReal μ W y) :
    Integrable id (truncatedNormalMeasure μ W A) := by
  rw [truncatedNormalMeasure_eq_smul_restrict μ hW hA hZ]
  exact ((IsGaussian.integrable_id (μ := multivariateGaussian μ W)).restrict).smul_measure
    ENNReal.ofReal_ne_top

/-- Unconditional $L^2$-integrability of the identity under $\mathrm{TN}_h(\boldsymbol{\mu},
\mathbf{W}; [0, \infty)^h)$ for any positive definite $\mathbf{W}$ (`main.tex:375, 407–413`). -/
theorem memLp_two_id_truncatedNormalMeasure_nonnegOrthant {κ : Type*} [Fintype κ] [DecidableEq κ]
    (μ : EuclideanSpace ℝ κ) {W : Matrix κ κ ℝ} (hW : W.PosDef) :
    MemLp id 2 (truncatedNormalMeasure μ W (nonnegOrthant κ)) :=
  memLp_two_id_truncatedNormalMeasure μ hW measurableSet_nonnegOrthant
    (setIntegral_nonnegOrthant_multivariateGaussianPDFReal_pos μ hW)

/-- Unconditional integrability of the identity under $\mathrm{TN}_h(\boldsymbol{\mu},
\mathbf{W}; [0, \infty)^h)$ for any positive definite $\mathbf{W}$ (`main.tex:375, 407–413`). -/
theorem integrable_id_truncatedNormalMeasure_nonnegOrthant {κ : Type*} [Fintype κ] [DecidableEq κ]
    (μ : EuclideanSpace ℝ κ) {W : Matrix κ κ ℝ} (hW : W.PosDef) :
    Integrable id (truncatedNormalMeasure μ W (nonnegOrthant κ)) :=
  integrable_id_truncatedNormalMeasure μ hW measurableSet_nonnegOrthant
    (setIntegral_nonnegOrthant_multivariateGaussianPDFReal_pos μ hW)

/-- Unconditional $L^2$-integrability of the identity under each CAVI optimal factor measure
$q^*(\bar{\mathbf{z}}_i)$ (`main.tex:375, 407–413`). -/
theorem memLp_two_id_caviOptimalFactorMeasure {ν : ℝ} (hν : ν ≠ 0)
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))
    (i : Fin n) (mVec : Fin n → EuclideanSpace ℝ (Fin m)) :
    MemLp id 2 (caviOptimalFactorMeasure ν S X y i mVec) := by
  rw [caviOptimalFactorMeasure_def]
  exact memLp_two_id_truncatedNormalMeasure_nonnegOrthant _ (caviBlockCov_posDef hν hS X y i)

/-- Unconditional integrability of the identity under each CAVI optimal factor measure
$q^*(\bar{\mathbf{z}}_i)$ (`main.tex:375, 407–413`). -/
theorem integrable_id_caviOptimalFactorMeasure {ν : ℝ} (hν : ν ≠ 0)
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))
    (i : Fin n) (mVec : Fin n → EuclideanSpace ℝ (Fin m)) :
    Integrable id (caviOptimalFactorMeasure ν S X y i mVec) := by
  rw [caviOptimalFactorMeasure_def]
  exact integrable_id_truncatedNormalMeasure_nonnegOrthant _ (caviBlockCov_posDef hν hS X y i)

/-- Stacked factorized variational measure on $\mathbb{R}^{n(L-1)}$ induced by unit-level
measures $q_1, \ldots, q_n$ on $\mathbb{R}^{L-1}$ (`main.tex:336, 413`). -/
noncomputable def factorizedUnitMeasure
    (qUnit : Fin n → Measure (EuclideanSpace ℝ (Fin m))) :
    Measure (EuclideanSpace ℝ (Fin m × Fin n)) :=
  (Measure.pi qUnit).map (stackedBlockMeasurableEquiv n m).symm

theorem factorizedUnitMeasure_def
    (qUnit : Fin n → Measure (EuclideanSpace ℝ (Fin m))) :
    factorizedUnitMeasure qUnit =
      (Measure.pi qUnit).map (stackedBlockMeasurableEquiv n m).symm := by rfl

theorem isProbabilityMeasure_factorizedUnitMeasure
    (qUnit : Fin n → Measure (EuclideanSpace ℝ (Fin m)))
    [∀ i, IsProbabilityMeasure (qUnit i)] :
    IsProbabilityMeasure (factorizedUnitMeasure qUnit) := by
  rw [factorizedUnitMeasure_def]
  exact ⟨by
    rw [Measure.map_apply (stackedBlockMeasurableEquiv n m).symm.measurable .univ,
      Set.preimage_univ, measure_univ]⟩

private theorem stackedBlockMeasurableEquiv_symm_eq_sum
    (w : Fin n → EuclideanSpace ℝ (Fin m)) :
    (stackedBlockMeasurableEquiv n m).symm w =
      ∑ ri : Fin m × Fin n, ((w ri.2) ri.1) • EuclideanSpace.single ri (1 : ℝ) := by
  ext ⟨r, i⟩
  rw [stackedBlockMeasurableEquiv_symm_apply]
  classical
  change w i r = (∑ ri : Fin m × Fin n, ((w ri.2) ri.1) • EuclideanSpace.single ri (1 : ℝ)).ofLp
    (r, i)
  rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single (r, i)]
  · simp [EuclideanSpace.single]
  · intro ab _ hab
    simp [EuclideanSpace.single, hab.symm]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- $L^2$-integrability of the identity under a factorized product measure `factorizedUnitMeasure`
when each unit-level probability factor is $L^2$-integrable (`main.tex:407–413`). -/
theorem memLp_two_id_factorizedUnitMeasure
    (qUnit : Fin n → Measure (EuclideanSpace ℝ (Fin m)))
    [∀ k, IsProbabilityMeasure (qUnit k)]
    (hq : ∀ k, MemLp id 2 (qUnit k)) :
    MemLp id 2 (factorizedUnitMeasure qUnit) := by
  rw [factorizedUnitMeasure_def,
    memLp_map_measure_iff aestronglyMeasurable_id
      (stackedBlockMeasurableEquiv n m).symm.measurable.aemeasurable]
  have hfun : (id ∘ (stackedBlockMeasurableEquiv n m).symm) =
      fun w ↦ ∑ ri : Fin m × Fin n, ((w ri.2) ri.1) • EuclideanSpace.single ri (1 : ℝ) :=
    funext fun w ↦ stackedBlockMeasurableEquiv_symm_eq_sum w
  rw [hfun]
  have hterm : ∀ ri : Fin m × Fin n,
      MemLp (fun w : Fin n → EuclideanSpace ℝ (Fin m) ↦
        ((w ri.2) ri.1) • EuclideanSpace.single ri (1 : ℝ)) 2 (Measure.pi qUnit) := fun ri ↦ by
    have hcoord : MemLp (fun w : Fin n → EuclideanSpace ℝ (Fin m) ↦ (w ri.2) ri.1) 2
        (Measure.pi qUnit) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) ri.1).comp_memLp' (hq ri.2)).comp_measurePreserving
        (measurePreserving_eval qUnit ri.2)
    exact (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single ri (1 : ℝ))).comp_memLp'
      hcoord
  classical
  have hsum : ∀ s : Finset (Fin m × Fin n),
      MemLp (fun w : Fin n → EuclideanSpace ℝ (Fin m) ↦
        ∑ ri ∈ s, ((w ri.2) ri.1) • EuclideanSpace.single ri (1 : ℝ)) 2 (Measure.pi qUnit) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have heq : (fun w : Fin n → EuclideanSpace ℝ (Fin m) ↦
            ∑ ri ∈ insert a s, ((w ri.2) ri.1) • EuclideanSpace.single ri (1 : ℝ)) =
          (fun w ↦ ((w a.2) a.1) • EuclideanSpace.single a (1 : ℝ)) +
            (fun w ↦ ∑ ri ∈ s, ((w ri.2) ri.1) • EuclideanSpace.single ri (1 : ℝ)) :=
        funext fun w ↦ Finset.sum_insert ha
      rw [heq]
      exact (hterm a).add ih
  exact hsum Finset.univ

/-- Integrability of the identity under a factorized product measure `factorizedUnitMeasure` when
each unit-level probability factor is integrable (`main.tex:407–413`). -/
theorem integrable_id_factorizedUnitMeasure
    (qUnit : Fin n → Measure (EuclideanSpace ℝ (Fin m)))
    [∀ k, IsProbabilityMeasure (qUnit k)]
    (hq : ∀ k, Integrable id (qUnit k)) :
    Integrable id (factorizedUnitMeasure qUnit) := by
  rw [factorizedUnitMeasure_def,
    integrable_map_measure aestronglyMeasurable_id
      (stackedBlockMeasurableEquiv n m).symm.measurable.aemeasurable]
  have hfun : (id ∘ (stackedBlockMeasurableEquiv n m).symm) =
      fun w ↦ ∑ ri : Fin m × Fin n, ((w ri.2) ri.1) • EuclideanSpace.single ri (1 : ℝ) :=
    funext fun w ↦ stackedBlockMeasurableEquiv_symm_eq_sum w
  rw [hfun]
  have hterm : ∀ ri : Fin m × Fin n,
      Integrable (fun w : Fin n → EuclideanSpace ℝ (Fin m) ↦
        ((w ri.2) ri.1) • EuclideanSpace.single ri (1 : ℝ)) (Measure.pi qUnit) := fun ri ↦ by
    have hcoord : Integrable (fun w : Fin n → EuclideanSpace ℝ (Fin m) ↦ (w ri.2) ri.1)
        (Measure.pi qUnit) :=
      (measurePreserving_eval qUnit ri.2).integrable_comp_of_integrable
        ((EuclideanSpace.proj (𝕜 := ℝ) ri.1).integrable_comp (hq ri.2))
    exact hcoord.smul_const (EuclideanSpace.single ri (1 : ℝ))
  classical
  have hsum : ∀ s : Finset (Fin m × Fin n),
      Integrable (fun w : Fin n → EuclideanSpace ℝ (Fin m) ↦
        ∑ ri ∈ s, ((w ri.2) ri.1) • EuclideanSpace.single ri (1 : ℝ)) (Measure.pi qUnit) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have heq : (fun w : Fin n → EuclideanSpace ℝ (Fin m) ↦
            ∑ ri ∈ insert a s, ((w ri.2) ri.1) • EuclideanSpace.single ri (1 : ℝ)) =
          (fun w ↦ ((w a.2) a.1) • EuclideanSpace.single a (1 : ℝ)) +
            (fun w ↦ ∑ ri ∈ s, ((w ri.2) ri.1) • EuclideanSpace.single ri (1 : ℝ)) :=
        funext fun w ↦ Finset.sum_insert ha
      rw [heq]
      exact (hterm a).add ih
  exact hsum Finset.univ

/-- Coordinatewise expectation of a factorized unit measure `factorizedUnitMeasure qUnit` equals
the corresponding coordinate expectation under `qUnit i` (`main.tex:407–413`). -/
theorem integral_factorizedUnitMeasure_apply
    (qUnit : Fin n → Measure (EuclideanSpace ℝ (Fin m)))
    [∀ k, IsProbabilityMeasure (qUnit k)]
    (hq : ∀ k, Integrable id (qUnit k)) (r : Fin m) (i : Fin n) :
    (∫ z, z ∂(factorizedUnitMeasure qUnit)) (r, i) = (∫ x, x ∂(qUnit i)) r := by
  have hint := integrable_id_factorizedUnitMeasure qUnit hq
  have hlhs : (∫ z, z ∂(factorizedUnitMeasure qUnit)) (r, i) =
      ∫ z, z (r, i) ∂(factorizedUnitMeasure qUnit) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (r, i)).integral_comp_id_comm hint).symm
  have hrhs : (∫ x, x ∂(qUnit i)) r = ∫ x, x r ∂(qUnit i) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) r).integral_comp_id_comm (hq i)).symm
  rw [hlhs, hrhs, factorizedUnitMeasure_def]
  have hmap1 := integral_map (μ := Measure.pi qUnit)
    (stackedBlockMeasurableEquiv n m).symm.measurable.aemeasurable
    (f := fun z : EuclideanSpace ℝ (Fin m × Fin n) ↦ z (r, i))
    (EuclideanSpace.proj (𝕜 := ℝ) (r, i)).continuous.aestronglyMeasurable
  rw [hmap1]
  have hcomp : (fun w : Fin n → EuclideanSpace ℝ (Fin m) ↦
        (stackedBlockMeasurableEquiv n m).symm w (r, i)) =
      (fun x : EuclideanSpace ℝ (Fin m) ↦ x r) ∘ Function.eval i := by
    ext w; exact stackedBlockMeasurableEquiv_symm_apply w r i
  rw [hcomp]
  have hmap2 := integral_map (μ := Measure.pi qUnit) (measurable_pi_apply i).aemeasurable
    (f := fun x : EuclideanSpace ℝ (Fin m) ↦ x r)
    (EuclideanSpace.proj (𝕜 := ℝ) r).continuous.aestronglyMeasurable
  rw [(measurePreserving_eval qUnit i).map_eq] at hmap2
  exact hmap2.symm

/-- Diagonal $(i, i)$-block of the covariance matrix of a factorized variational measure equals
$\mathrm{cov}(q_i)$ (`main.tex:413`). -/
theorem covMatrix_factorizedUnitMeasure_diag
    (qUnit : Fin n → Measure (EuclideanSpace ℝ (Fin m)))
    [∀ i, IsProbabilityMeasure (qUnit i)] (i : Fin n) :
    unitBlock (covMatrix (factorizedUnitMeasure qUnit)) i i = covMatrix (qUnit i) := by
  ext r s
  rw [unitBlock_apply, covMatrix_apply, covMatrix_apply, factorizedUnitMeasure_def]
  have heval_cont : ∀ k : Fin m × Fin n,
      Continuous (fun z : EuclideanSpace ℝ (Fin m × Fin n) ↦ z k) :=
    fun k ↦ (EuclideanSpace.proj k).continuous
  rw [covariance_map (heval_cont (r, i)).aestronglyMeasurable
    (heval_cont (s, i)).aestronglyMeasurable
    (stackedBlockMeasurableEquiv n m).symm.measurable.aemeasurable]
  have hmp := measurePreserving_eval qUnit i
  have hcomp : ∀ t : Fin m,
      ((fun z : EuclideanSpace ℝ (Fin m × Fin n) ↦ z (t, i)) ∘
        (stackedBlockMeasurableEquiv n m).symm) =
      (fun x : EuclideanSpace ℝ (Fin m) ↦ x t) ∘ Function.eval i := fun t ↦ by
    ext w; exact stackedBlockMeasurableEquiv_symm_apply w t i
  have heval_m : ∀ t : Fin m, Continuous (fun x : EuclideanSpace ℝ (Fin m) ↦ x t) :=
    fun t ↦ (EuclideanSpace.proj t).continuous
  rw [hcomp r, hcomp s, ← covariance_map
    (heval_m r).aestronglyMeasurable (heval_m s).aestronglyMeasurable
    (measurable_pi_apply i).aemeasurable, hmp.map_eq]

/-- Off-diagonal $(i, j)$-block ($i \neq j$) of the covariance matrix of a factorized variational
measure vanishes identically (`main.tex:413`). -/
theorem covMatrix_factorizedUnitMeasure_offDiag
    (qUnit : Fin n → Measure (EuclideanSpace ℝ (Fin m)))
    [∀ k, IsProbabilityMeasure (qUnit k)]
    (hq_L2 : ∀ k, MemLp id 2 (qUnit k))
    {i j : Fin n} (hij : i ≠ j) :
    unitBlock (covMatrix (factorizedUnitMeasure qUnit)) i j = 0 := by
  ext r s
  rw [unitBlock_apply, Matrix.zero_apply, covMatrix_apply, factorizedUnitMeasure_def]
  have heval_cont : ∀ k : Fin m × Fin n,
      Continuous (fun z : EuclideanSpace ℝ (Fin m × Fin n) ↦ z k) :=
    fun k ↦ (EuclideanSpace.proj k).continuous
  rw [covariance_map (heval_cont (r, i)).aestronglyMeasurable
    (heval_cont (s, j)).aestronglyMeasurable
    (stackedBlockMeasurableEquiv n m).symm.measurable.aemeasurable]
  have hcomp_i :
      ((fun z : EuclideanSpace ℝ (Fin m × Fin n) ↦ z (r, i)) ∘
        (stackedBlockMeasurableEquiv n m).symm) =
      fun w ↦ (w i) r := by
    ext w; exact stackedBlockMeasurableEquiv_symm_apply w r i
  have hcomp_j :
      ((fun z : EuclideanSpace ℝ (Fin m × Fin n) ↦ z (s, j)) ∘
        (stackedBlockMeasurableEquiv n m).symm) =
      fun w ↦ (w j) s := by
    ext w; exact stackedBlockMeasurableEquiv_symm_apply w s j
  rw [hcomp_i, hcomp_j]
  have hindep_pi : iIndepFun (fun k (w : Fin n → EuclideanSpace ℝ (Fin m)) ↦ w k)
      (Measure.pi qUnit) :=
    iIndepFun_pi (fun k ↦ aemeasurable_id)
  have hindep : IndepFun (fun w : Fin n → EuclideanSpace ℝ (Fin m) ↦ (w i) r)
      (fun w : Fin n → EuclideanSpace ℝ (Fin m) ↦ (w j) s) (Measure.pi qUnit) :=
    (hindep_pi.indepFun hij).comp
      (EuclideanSpace.proj r).continuous.measurable
      (EuclideanSpace.proj s).continuous.measurable
  have hL2_i :
      MemLp (fun w : Fin n → EuclideanSpace ℝ (Fin m) ↦ (w i) r) 2 (Measure.pi qUnit) := by
    have hproj : MemLp (fun x : EuclideanSpace ℝ (Fin m) ↦ x r) 2 (qUnit i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) r).comp_memLp' (hq_L2 i)
    exact hproj.comp_measurePreserving (measurePreserving_eval qUnit i)
  have hL2_j :
      MemLp (fun w : Fin n → EuclideanSpace ℝ (Fin m) ↦ (w j) s) 2 (Measure.pi qUnit) := by
    have hproj : MemLp (fun x : EuclideanSpace ℝ (Fin m) ↦ x s) 2 (qUnit j) :=
      (EuclideanSpace.proj (𝕜 := ℝ) s).comp_memLp' (hq_L2 j)
    exact hproj.comp_measurePreserving (measurePreserving_eval qUnit j)
  exact hindep.covariance_eq_zero hL2_i hL2_j

/-- The Algorithm 2 factorized latent variational measure $q^*(\bar{\mathbf{z}}) =
\bigotimes_{i=1}^n \mathrm{TN}_{L-1}(\boldsymbol{\mu}_i^*, \boldsymbol{\Sigma}_i^*;
[0, \infty)^{L-1})$ on $\mathbb{R}^{n(L-1)}$ (`main.tex:386, 413`). -/
noncomputable def algo2MarginalZMeasure (ν : ℝ)
    (S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))
    (mStar : Fin n → EuclideanSpace ℝ (Fin m)) :
    Measure (EuclideanSpace ℝ (Fin m × Fin n)) :=
  factorizedUnitMeasure fun i ↦ caviOptimalFactorMeasure ν S X y i mStar

theorem algo2MarginalZMeasure_def (ν : ℝ)
    (S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))
    (mStar : Fin n → EuclideanSpace ℝ (Fin m)) :
    algo2MarginalZMeasure ν S X y mStar =
      factorizedUnitMeasure fun i ↦ caviOptimalFactorMeasure ν S X y i mStar := by rfl

theorem isProbabilityMeasure_algo2MarginalZMeasure {ν : ℝ} (hν : ν ≠ 0)
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))
    (mStar : Fin n → EuclideanSpace ℝ (Fin m)) :
    IsProbabilityMeasure (algo2MarginalZMeasure ν S X y mStar) := by
  have : ∀ i, IsProbabilityMeasure (caviOptimalFactorMeasure ν S X y i mStar) :=
    fun i ↦ isProbabilityMeasure_caviOptimalFactorMeasure hν hS X y i mStar
  rw [algo2MarginalZMeasure_def]
  exact isProbabilityMeasure_factorizedUnitMeasure _

/-- Unconditional $L^2$-integrability of the identity under Algorithm 2's factorized latent
measure $q^*(\bar{\mathbf{z}})$ (`main.tex:407–413`). -/
theorem memLp_two_id_algo2MarginalZMeasure {ν : ℝ} (hν : ν ≠ 0)
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))
    (mStar : Fin n → EuclideanSpace ℝ (Fin m)) :
    MemLp id 2 (algo2MarginalZMeasure ν S X y mStar) := by
  have : ∀ i, IsProbabilityMeasure (caviOptimalFactorMeasure ν S X y i mStar) :=
    fun i ↦ isProbabilityMeasure_caviOptimalFactorMeasure hν hS X y i mStar
  rw [algo2MarginalZMeasure_def]
  exact memLp_two_id_factorizedUnitMeasure _
    fun i ↦ memLp_two_id_caviOptimalFactorMeasure hν hS X y i mStar

/-- Unconditional integrability of the identity under Algorithm 2's factorized latent measure
$q^*(\bar{\mathbf{z}})$ (`main.tex:407–413`). -/
theorem integrable_id_algo2MarginalZMeasure {ν : ℝ} (hν : ν ≠ 0)
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))
    (mStar : Fin n → EuclideanSpace ℝ (Fin m)) :
    Integrable id (algo2MarginalZMeasure ν S X y mStar) := by
  have : ∀ i, IsProbabilityMeasure (caviOptimalFactorMeasure ν S X y i mStar) :=
    fun i ↦ isProbabilityMeasure_caviOptimalFactorMeasure hν hS X y i mStar
  rw [algo2MarginalZMeasure_def]
  exact integrable_id_factorizedUnitMeasure _
    fun i ↦ integrable_id_caviOptimalFactorMeasure hν hS X y i mStar

/-- Unconditional coordinatewise mean of Algorithm 2's factorized latent measure
$q^*(\bar{\mathbf{z}})$ (`main.tex:407–413`). -/
theorem integral_algo2MarginalZMeasure_apply {ν : ℝ} (hν : ν ≠ 0)
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))
    (mStar : Fin n → EuclideanSpace ℝ (Fin m)) (r : Fin m) (i : Fin n) :
    (∫ z, z ∂(algo2MarginalZMeasure ν S X y mStar)) (r, i) =
      truncatedNormalMean (caviBlockMean ν S X y i mStar) (caviBlockCov ν S X y i) r := by
  have : ∀ k, IsProbabilityMeasure (caviOptimalFactorMeasure ν S X y k mStar) :=
    fun k ↦ isProbabilityMeasure_caviOptimalFactorMeasure hν hS X y k mStar
  rw [algo2MarginalZMeasure_def,
    integral_factorizedUnitMeasure_apply _
      (fun k ↦ integrable_id_caviOptimalFactorMeasure hν hS X y k mStar) r i,
    caviOptimalFactorMeasure_def, truncatedNormalMean_def]

/-- **Unconditional block-diagonal covariance structure of Algorithm 2's $q^*(\bar{\mathbf{z}})$**
(`main.tex:413`): the $(i, i)$ block equals $\mathrm{cov}(q_i^*)$ and every off-diagonal
$(i, j)$ block ($i \neq j$) is zero, confirming that i.i.d. sampling from $q^*(\bar{\mathbf{z}})$
decouples into independent $(L - 1)$-dimensional truncated normals. -/
theorem covMatrix_algo2MarginalZMeasure_blockDiagonal {ν : ℝ} (hν : ν ≠ 0)
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))
    (mStar : Fin n → EuclideanSpace ℝ (Fin m)) :
    (∀ i : Fin n, unitBlock (covMatrix (algo2MarginalZMeasure ν S X y mStar)) i i =
      covMatrix (caviOptimalFactorMeasure ν S X y i mStar)) ∧
    (∀ i j : Fin n, i ≠ j →
      unitBlock (covMatrix (algo2MarginalZMeasure ν S X y mStar)) i j = 0) := by
  have : ∀ i, IsProbabilityMeasure (caviOptimalFactorMeasure ν S X y i mStar) :=
    fun i ↦ isProbabilityMeasure_caviOptimalFactorMeasure hν hS X y i mStar
  rw [algo2MarginalZMeasure_def]
  exact ⟨fun i ↦ covMatrix_factorizedUnitMeasure_diag _ i,
    fun _ _ hij ↦ covMatrix_factorizedUnitMeasure_offDiag _
      (fun i ↦ memLp_two_id_caviOptimalFactorMeasure hν hS X y i mStar) hij⟩

/-- **Unconditional Algorithm 2 approximate posterior mean (`main.tex:410`)**:
$\mathbb{E}_{q^*(\boldsymbol{\beta})}[\boldsymbol{\beta}] =
\mathbf{V}\bar{\mathbf{X}}^\top \boldsymbol{\Lambda}^{-1}
\mathbb{E}_{q^*(\bar{\mathbf{z}})}[\bar{\mathbf{z}}]$ with no external integrability
assumptions. -/
theorem integral_pfmbMarginalBetaMeasure_algo2 {ν : ℝ} (hν : ν ≠ 0)
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))
    (mStar : Fin n → EuclideanSpace ℝ (Fin m)) :
    ∫ β, β ∂(pfmbMarginalBetaMeasure ν S X y (algo2MarginalZMeasure ν S X y mStar)) =
      approxPostBetaMean ν S X y (∫ z, z ∂(algo2MarginalZMeasure ν S X y mStar)) := by
  have : IsProbabilityMeasure (algo2MarginalZMeasure ν S X y mStar) :=
    isProbabilityMeasure_algo2MarginalZMeasure hν hS X y mStar
  exact integral_pfmbMarginalBetaMeasure hν hS X y _
    (integrable_id_algo2MarginalZMeasure hν hS X y mStar)

/-- **Unconditional Algorithm 2 approximate posterior covariance (`main.tex:411`)**:
$\mathrm{var}_{q^*(\boldsymbol{\beta})}(\boldsymbol{\beta}) =
\mathbf{V} + \mathbf{V}\bar{\mathbf{X}}^\top \boldsymbol{\Lambda}^{-1}
\mathrm{var}_{q^*(\bar{\mathbf{z}})}(\bar{\mathbf{z}})
\boldsymbol{\Lambda}^{-1}\bar{\mathbf{X}}\mathbf{V}$ with no external $L^2$ assumptions. -/
theorem covMatrix_pfmbMarginalBetaMeasure_algo2 {ν : ℝ} (hν : ν ≠ 0)
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))
    (mStar : Fin n → EuclideanSpace ℝ (Fin m)) :
    covMatrix (pfmbMarginalBetaMeasure ν S X y (algo2MarginalZMeasure ν S X y mStar)) =
      approxPostBetaCov ν S X y (covMatrix (algo2MarginalZMeasure ν S X y mStar)) := by
  have : IsProbabilityMeasure (algo2MarginalZMeasure ν S X y mStar) :=
    isProbabilityMeasure_algo2MarginalZMeasure hν hS X y mStar
  exact covMatrix_pfmbMarginalBetaMeasure hν hS X y _
    (memLp_two_id_algo2MarginalZMeasure hν hS X y mStar)

/-! ### 4. Measure-Level Conditional Independence of Equation `(6b)` -/

/-- **Measure-level conditional independence of Equation `(6b)` (`main.tex:326`)**:
given $\boldsymbol{\beta}$, the joint conditional latent Gaussian measure
$\mathrm{N}_{n(L-1)}(\bar{\mathbf{X}}\boldsymbol{\beta}, \boldsymbol{\Lambda})$ equals the
product measure of the $n$ independent unit-level Gaussian distributions
$\mathrm{N}_{L-1}(\bar{\mathbf{X}}_{[i]}\boldsymbol{\beta}, \boldsymbol{\Lambda}_{[ii]})$. -/
theorem dualLatentCondMeasure_eq_factorizedUnitMeasure
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))
    (β : EuclideanSpace ℝ (Fin m × Fin p)) :
    dualLatentCondMeasure S X y β =
      factorizedUnitMeasure (dualUnitLatentCondMeasure S X y β) := by
  let e := stackedBlockMeasurableEquiv n m
  have hpi_unit : ∀ i : Fin n, IsProbabilityMeasure (dualUnitLatentCondMeasure S X y β i) :=
    fun i ↦ by rw [dualUnitLatentCondMeasure_def]; infer_instance
  have hpi : Measure.pi (dualUnitLatentCondMeasure S X y β) =
      (dualLatentCondMeasure S X y β).map e := by
    refine Measure.pi_eq fun s hs ↦ ?_
    have hrect : MeasurableSet (Set.univ.pi s) :=
      MeasurableSet.univ_pi hs
    rw [Measure.map_apply e.measurable hrect, dualLatentCondMeasure_def,
      multivariateGaussian_eq_withDensity (stackedCovMatrix_posDef hS y) (mnpJointMean X y β),
      withDensity_apply _ (e.measurable hrect), multivariateGaussianPDF_def,
      ← lintegral_indicator (e.measurable hrect)]
    have hint_lhs : Integrable
        ((e ⁻¹' Set.univ.pi s).indicator (dualLatentCondPDFReal S X y β)) volume := by
      rw [dualLatentCondPDFReal_def]
      exact (integrable_multivariateGaussianPDFReal (mnpJointMean X y β)
        (stackedCovMatrix_posDef hS y)).indicator (e.measurable hrect)
    have hnn_lhs : ∀ z, 0 ≤ (e ⁻¹' Set.univ.pi s).indicator (dualLatentCondPDFReal S X y β) z :=
      fun z ↦ Set.indicator_nonneg (fun z' _ ↦ dualLatentCondPDFReal_nonneg S X y β z') z
    have hlhs_eq :
        ∫⁻ z, (e ⁻¹' Set.univ.pi s).indicator
            (fun x ↦ ENNReal.ofReal (multivariateGaussianPDFReal (mnpJointMean X y β)
              (stackedCovMatrix S y) x)) z ∂volume =
          ENNReal.ofReal (∫ z, (e ⁻¹' Set.univ.pi s).indicator
            (dualLatentCondPDFReal S X y β) z) := by
      have hind : ∀ z,
          (e ⁻¹' Set.univ.pi s).indicator
            (fun x ↦ ENNReal.ofReal (multivariateGaussianPDFReal (mnpJointMean X y β)
              (stackedCovMatrix S y) x)) z =
          ENNReal.ofReal ((e ⁻¹' Set.univ.pi s).indicator (dualLatentCondPDFReal S X y β) z) := by
        intro z
        by_cases hz : z ∈ e ⁻¹' Set.univ.pi s
        · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, dualLatentCondPDFReal_apply]
        · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, ENNReal.ofReal_zero]
      simp_rw [hind]
      exact (ofReal_integral_eq_lintegral_ofReal hint_lhs
        (Filter.Eventually.of_forall hnn_lhs)).symm
    rw [hlhs_eq]
    let g : Fin n → EuclideanSpace ℝ (Fin m) → ℝ :=
      fun i ↦ (s i).indicator (dualUnitLatentCondPDFReal S X y β i)
    have hpoint : ∀ z : EuclideanSpace ℝ (Fin m × Fin n),
        (e ⁻¹' Set.univ.pi s).indicator (dualLatentCondPDFReal S X y β) z =
          ∏ i : Fin n, g i (e z i) := by
      intro z
      by_cases hz : z ∈ e ⁻¹' Set.univ.pi s
      · rw [Set.indicator_of_mem hz, dualLatentCondPDFReal_eq_prod hS X y β z]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hzi : e z i ∈ s i := hz i (Set.mem_univ i)
        dsimp only [g]
        rw [Set.indicator_of_mem hzi, stackedBlockMeasurableEquiv_apply]
      · rw [Set.indicator_of_notMem hz]
        have hnot : ∃ i : Fin n, e z i ∉ s i := by
          by_contra hall
          push Not at hall
          exact hz fun i _ ↦ hall i
        obtain ⟨i₀, hi₀⟩ := hnot
        refine (Finset.prod_eq_zero (Finset.mem_univ i₀) ?_).symm
        dsimp only [g]
        exact Set.indicator_of_notMem hi₀ _
    simp_rw [hpoint]
    have hcomp := (measurePreserving_stackedBlockMeasurableEquiv n m).integral_comp
      e.measurableEmbedding
      (fun w : Fin n → EuclideanSpace ℝ (Fin m) ↦ ∏ i : Fin n, g i (w i))
    rw [hcomp, MeasureTheory.integral_fintype_prod_volume_eq_prod,
      ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ integral_nonneg fun x ↦
        Set.indicator_nonneg (fun x' _ ↦ dualUnitLatentCondPDFReal_nonneg S X y β i x') x)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [dualUnitLatentCondMeasure_def,
      multivariateGaussian_eq_withDensity (obsBlockCov_posDef hS (y i)) _,
      withDensity_apply _ (hs i), multivariateGaussianPDF_def, ← lintegral_indicator (hs i)]
    have hint_i : Integrable (g i) volume := by
      dsimp only [g]
      rw [dualUnitLatentCondPDFReal_def]
      exact (integrable_multivariateGaussianPDFReal _ (obsBlockCov_posDef hS (y i))).indicator
        (hs i)
    have hnn_i : ∀ x, 0 ≤ g i x := fun x ↦
      Set.indicator_nonneg (fun x' _ ↦ dualUnitLatentCondPDFReal_nonneg S X y β i x') x
    rw [ofReal_integral_eq_lintegral_ofReal hint_i (Filter.Eventually.of_forall hnn_i)]
    refine lintegral_congr fun x ↦ ?_
    dsimp only [g]
    by_cases hx : x ∈ s i
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, dualUnitLatentCondPDFReal_apply]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, ENNReal.ofReal_zero]
  rw [factorizedUnitMeasure_def, hpi, Measure.map_map e.symm.measurable e.measurable]
  have hcomp_id : (e.symm ∘ e : EuclideanSpace ℝ (Fin m × Fin n) →
      EuclideanSpace ℝ (Fin m × Fin n)) = id := funext fun z ↦ e.symm_apply_apply z
  rw [hcomp_id, Measure.map_id]

/-! ### 5. Full Non-Vacuity Witness -/

/-- **Full non-vacuity witness** on a non-degenerate multinomial probit model with
$n = 2$ observations, $L = 3$ categories ($m = 2$), $p = 2$ covariates, $\nu = 1$,
$\boldsymbol{\Sigma} = \mathbf{I}_3$, distinct covariates, and distinct observed categories:
all standing hypotheses, positive-definiteness conditions, positivity of the MNP likelihood,
SUN posterior probability normalization, and Algorithm 2 variational probability measures
hold simultaneously. -/
theorem exists_mnp_sun_cavi_witness :
    ∃ (ν : ℝ) (S : Matrix (Fin 3) (Fin 3) ℝ)
      (X : Fin 2 → EuclideanSpace ℝ (Fin 2)) (y : Fin 2 → Fin 3)
      (m₀ : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      ν ≠ 0 ∧ S.PosDef ∧
      (∀ β : EuclideanSpace ℝ (Fin 2 × Fin 2), 0 < mnpLikelihood S X y β) ∧
      (postGammaMatrix ν S X y).PosDef ∧
      (condBetaCov ν S X y).PosDef ∧
      (mnpMarginalCov ν S X y).PosDef ∧
      (∀ i : Fin 2, (caviBlockCov ν S X y i).PosDef) ∧
      IsProbabilityMeasure
        (sunMeasure 0 (mnpPriorCov 2 2 ν) (postDeltaMatrix ν S X y) 0
          (postGammaMatrix ν S X y)) ∧
      IsProbabilityMeasure (algo2MarginalZMeasure ν S X y m₀) ∧
      IsProbabilityMeasure
        (pfmbMarginalBetaMeasure ν S X y (algo2MarginalZMeasure ν S X y m₀)) := by
  let X₀ : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    fun i ↦ if i = 0 then WithLp.toLp 2 ![1, 0] else WithLp.toLp 2 ![0, 1]
  let y₀ : Fin 2 → Fin 3 := fun i ↦ if i = 0 then (0 : Fin 3) else (1 : Fin 3)
  refine ⟨1, 1, X₀, y₀, fun _ ↦ 0,
    one_ne_zero, Matrix.PosDef.one, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro β
    rw [mnpLikelihood_eq_mvNormalZeroCDF Matrix.PosDef.one X₀ y₀ β]
    exact mvNormalZeroCDF_pos (stackedCovMatrix_posDef Matrix.PosDef.one y₀) _
  · exact postGammaMatrix_posDef (1 : ℝ) Matrix.PosDef.one X₀ y₀
  · exact condBetaCov_posDef one_ne_zero Matrix.PosDef.one X₀ y₀
  · exact mnpMarginalCov_posDef (1 : ℝ) Matrix.PosDef.one X₀ y₀
  · intro i; exact caviBlockCov_posDef one_ne_zero Matrix.PosDef.one X₀ y₀ i
  · exact isProbabilityMeasure_sunPosteriorMeasure one_pos Matrix.PosDef.one X₀ y₀
  · exact isProbabilityMeasure_algo2MarginalZMeasure one_ne_zero Matrix.PosDef.one X₀ y₀ _
  · have : IsProbabilityMeasure (algo2MarginalZMeasure (1 : ℝ) (1 : Matrix (Fin 3) (Fin 3) ℝ)
        X₀ y₀ (fun _ ↦ 0)) :=
      isProbabilityMeasure_algo2MarginalZMeasure one_ne_zero Matrix.PosDef.one X₀ y₀ _
    exact isProbabilityMeasure_pfmbMarginalBetaMeasure (1 : ℝ) (1 : Matrix (Fin 3) (Fin 3) ℝ)
      X₀ y₀ _

end Papers.arxiv_2206_00720
