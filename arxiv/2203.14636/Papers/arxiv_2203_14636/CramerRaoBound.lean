module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaoshen Cui, Haifan Yin, Li Tan, Marco Di
   Renzo, "A 3D Positioning-based Channel Estimation Method for RIS-aided mmWave
   Communications", arXiv:2203.14636 (v3), https://arxiv.org/abs/2203.14636v3. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FisherInformation.Multivariate.CramerRao
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2203_14636.ChannelModel
public import Papers.arxiv_2203_14636.CoplanarLocalization
public import Papers.arxiv_2203_14636.DistanceEstimation

import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic

/-!
# Multivariate Cramér–Rao Lower Bounds, Gaussian Model Witness, and Algorithm 1 Pipeline

This module bridges the 3D coplanar localization Fisher Information Matrix (`localizationFim`) and
Cramér–Rao Lower Bound matrix (`crlbMatrix`) from `Papers.arxiv_2203_14636.CoplanarLocalization`
to the canonical multivariate Fisher information and Cramér–Rao Loewner framework in
`PaperLib.InformationTheory.FisherInformation.Multivariate.CramerRao` and Mathlib's Gaussian
probability distributions (`ProbabilityTheory.gaussianReal`, `ProbabilityTheory.gaussianPDFReal`),
and verifies the end-to-end noiseless channel reconstruction pipeline of Algorithm 1 from
`arXiv:2203.14636v3`, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2203_14636.estDistancePdf_eq_prod_gaussianPDFReal`: exact identification of the
  conditional distance density `estDistancePdf` with the product of Mathlib Gaussian densities
  `ProbabilityTheory.gaussianPDFReal`.
* `Papers.arxiv_2203_14636.localizationScoreOp` and
  `Papers.arxiv_2203_14636.fisherMatrix_localizationScoreOp_eq_localizationFim`: continuous linear
  score operator $S : (\mathrm{Fin}\,3 \to \mathbb{R}) \to_L L^2(\mu)$ induced by
  `firstPartialLogLikelihood` and proof that its canonical `InformationTheory.fisherMatrix` agrees
  with `localizationFim` (Bartlett's second identity).
* `Papers.arxiv_2203_14636.localization_crlb_quadratic_le`,
  `Papers.arxiv_2203_14636.localization_crlb_coord_le`,
  `Papers.arxiv_2203_14636.localization_totalCrlb_le_sumCoordMse`, and
  `Papers.arxiv_2203_14636.coplanar_totalCrlb_le_sumCoordMse`: Cramér–Rao lower bound inequalities
  for quadratic forms, coordinate MSEs ($C_{ii} \le \mathcal{M}_i$), and total 3D localization MSE
  ($\tilde{\mathcal{C}} \le \tilde{\mathcal{M}}$) via `InformationTheory`.
* `Papers.arxiv_2203_14636.gaussianDistanceMeasure` and
  `Papers.arxiv_2203_14636.benchmark_gaussian_fim_and_crlb_witness`: genuine intended-domain
  product Gaussian probability space witness on the Table I benchmark geometry confirming joint
  consistency of both Fisher information identities and positive-definite CRLB inversion.
* `Papers.arxiv_2203_14636.algorithm1_noiseless_channel_recovery`: end-to-end noiseless recovery
  composing delay estimation, CML 3D positioning, UE-RIS channel reconstruction, and optimal
  radiation-pattern-independent RIS phase alignment.

## Source correspondence

* Section III-C: `estDistancePdf_eq_prod_gaussianPDFReal`.
* Section III-C & Appendix A: `localizationScoreOp`,
  `fisherMatrix_localizationScoreOp_eq_localizationFim`,
  `localization_crlb_quadratic_le`, `localization_crlb_coord_le`.
* Section IV:
  `localization_totalCrlb_le_sumCoordMse`, `coplanar_totalCrlb_le_sumCoordMse`,
  `gaussianDistanceMeasure`, `benchmark_gaussian_fim_and_crlb_witness`.
* Section III-C: `algorithm1_noiseless_channel_recovery`.

## Formalization Notes

None (all compiled-source discrepancies are documented in `README.md#formalization-notes` and
verified in `Papers/arxiv_2203_14636/SourceErrata.lean`).
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators Matrix NNReal

namespace Papers.arxiv_2203_14636

/-! ### 1. Bridge to Mathlib's Canonical Gaussian Density -/

/-- The conditional distance density `estDistancePdf` coincides with the $M$-fold product of
Mathlib's canonical real Gaussian densities `ProbabilityTheory.gaussianPDFReal` with means
$d_m = \|\bm{p} - \bm{p}_m\|$ and variance $\sigma_d^2$. -/
theorem estDistancePdf_eq_prod_gaussianPDFReal {M : ℕ} {σ_d : ℝ} (hσ : 0 < σ_d)
    (p : Fin 3 → ℝ) (p_m : Fin M → (Fin 3 → ℝ)) (d_hat : Fin M → ℝ) :
    estDistancePdf σ_d p p_m d_hat =
      ∏ m : Fin M, gaussianPDFReal (euclidDist3 p (p_m m)) (σ_d ^ 2).toNNReal (d_hat m) := by
  rw [estDistancePdf_def, mlObjective_def]
  have hcoe : ((σ_d ^ 2).toNNReal : ℝ) = σ_d ^ 2 := Real.coe_toNNReal _ (sq_nonneg σ_d)
  have hterm : ∀ m : Fin M,
      gaussianPDFReal (euclidDist3 p (p_m m)) (σ_d ^ 2).toNNReal (d_hat m) =
        (Real.sqrt (2 * Real.pi * σ_d ^ 2))⁻¹ *
          Real.exp (-(d_hat m - euclidDist3 p (p_m m)) ^ 2 / (2 * σ_d ^ 2)) := by
    intro m
    rw [gaussianPDFReal_def, hcoe]
  simp only [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← Real.exp_sum]
  have hbase : 0 < 2 * Real.pi * σ_d ^ 2 := by positivity [Real.pi_pos]
  have hpref :
      (2 * Real.pi * σ_d ^ 2) ^ (-(M : ℝ) / 2) = (Real.sqrt (2 * Real.pi * σ_d ^ 2))⁻¹ ^ M := by
    rw [Real.sqrt_eq_rpow, inv_pow,
      ← Real.rpow_natCast ((2 * Real.pi * σ_d ^ 2) ^ (1 / 2 : ℝ)) M,
      ← Real.rpow_mul hbase.le, ← Real.rpow_neg hbase.le]
    congr 1
    ring
  have hexp :
      -(∑ m : Fin M, (euclidDist3 p (p_m m) - d_hat m) ^ 2) / (2 * σ_d ^ 2) =
        ∑ m : Fin M, -((d_hat m - euclidDist3 p (p_m m)) ^ 2) / (2 * σ_d ^ 2) := by
    rw [← Finset.sum_div, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hpref, hexp]

/-! ### 2. Canonical Score Operator and Bartlett's Identity via `InformationTheory.fisherMatrix` -/

/-- Square-integrability (`MemLp _ 2 μ`) of each coordinate `firstPartialLogLikelihood` of the
log-likelihood gradient whenever each distance residual $\hat{d}_m - d_m$ lies in $L^2(\mu)$. -/
theorem memLp_firstPartialLogLikelihood {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {M : ℕ} (σ_d : ℝ) (p : Fin 3 → ℝ) (p_m : Fin M → (Fin 3 → ℝ))
    (d_hat : Ω → Fin M → ℝ)
    (hmem : ∀ m : Fin M, MemLp (fun ω ↦ d_hat ω m - euclidDist3 p (p_m m)) 2 μ)
    (i : Fin 3) :
    MemLp (fun ω ↦ firstPartialLogLikelihood σ_d p p_m (d_hat ω) i) 2 μ := by
  have hrewrite :
      (fun ω ↦ firstPartialLogLikelihood σ_d p p_m (d_hat ω) i) =
        fun ω ↦ ∑ m : Fin M,
          ((p i - p_m m i) / (σ_d ^ 2 * euclidDist3 p (p_m m))) *
            (d_hat ω m - euclidDist3 p (p_m m)) := by
    ext ω
    rw [firstPartialLogLikelihood_def]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hrewrite]
  have hsum : ∀ s : Finset (Fin M),
      MemLp (fun ω ↦ ∑ m ∈ s,
        ((p i - p_m m i) / (σ_d ^ 2 * euclidDist3 p (p_m m))) *
          (d_hat ω m - euclidDist3 p (p_m m))) 2 μ := by
    intro s
    classical
    refine Finset.induction_on s (by simp) fun m s hm hs ↦ ?_
    simp_rw [Finset.sum_insert hm]
    exact ((hmem m).const_mul _).add hs
  exact hsum Finset.univ

/-- Continuous linear score operator $S : (\mathrm{Fin}\,3 \to \mathbb{R}) \to_L L^2(\mu)$
mapping a direction $\bm{v} \in \mathbb{R}^3$ to the directional log-likelihood score
$\sum_{i=0}^2 v_i \frac{\partial \ln P(\hat{\bm{d}} \mid \bm{p})}{\partial \bm{p}(i)}$. -/
noncomputable def localizationScoreOp {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {M : ℕ} (σ_d : ℝ) (p : Fin 3 → ℝ) (p_m : Fin M → (Fin 3 → ℝ))
    (d_hat : Ω → Fin M → ℝ)
    (hmem : ∀ m : Fin M, MemLp (fun ω ↦ d_hat ω m - euclidDist3 p (p_m m)) 2 μ) :
    (Fin 3 → ℝ) →L[ℝ] Lp ℝ 2 μ :=
  ∑ i : Fin 3,
    (ContinuousLinearMap.proj (R := ℝ) i).smulRight
      ((memLp_firstPartialLogLikelihood σ_d p p_m d_hat hmem i).toLp _)

/-- Almost-everywhere evaluation of `localizationScoreOp` along the $i$-th standard basis vector
recovers `firstPartialLogLikelihood` along coordinate $i$. -/
theorem ae_eq_localizationScoreOp_single {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {M : ℕ} (σ_d : ℝ) (p : Fin 3 → ℝ) (p_m : Fin M → (Fin 3 → ℝ))
    (d_hat : Ω → Fin M → ℝ)
    (hmem : ∀ m : Fin M, MemLp (fun ω ↦ d_hat ω m - euclidDist3 p (p_m m)) 2 μ)
    (i : Fin 3) :
    ∀ᵐ ω ∂μ,
      (localizationScoreOp μ σ_d p p_m d_hat hmem (Pi.single i 1)) ω =
        firstPartialLogLikelihood σ_d p p_m (d_hat ω) i := by
  have hsingle :
      localizationScoreOp μ σ_d p p_m d_hat hmem (Pi.single i 1) =
        (memLp_firstPartialLogLikelihood σ_d p p_m d_hat hmem i).toLp _ := by
    unfold localizationScoreOp
    simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply, Pi.single_apply, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hsingle]
  exact (memLp_firstPartialLogLikelihood σ_d p p_m d_hat hmem i).coeFn_toLp

/-- Bartlett's second identity bridging `InformationTheory.fisherMatrix` (score-covariance FIM) and
`localizationFim` (negative expected Hessian FIM): when the distance errors
$e_m = \hat{d}_m - d_m$ are uncorrelated with variance $\sigma_d^2$, the canonical score-operator
Fisher information matrix equals `localizationFim`. -/
theorem fisherMatrix_localizationScoreOp_eq_localizationFim
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {M : ℕ} {σ_d : ℝ} (hσ : σ_d ≠ 0) (p : Fin 3 → ℝ) (p_m : Fin M → (Fin 3 → ℝ))
    (d_hat : Ω → Fin M → ℝ)
    (hd : ∀ m : Fin M, euclidDist3 p (p_m m) ≠ 0)
    (hmem : ∀ m : Fin M, MemLp (fun ω ↦ d_hat ω m - euclidDist3 p (p_m m)) 2 μ)
    (hcov : ∀ m m' : Fin M,
      ∫ ω, (d_hat ω m - euclidDist3 p (p_m m)) * (d_hat ω m' - euclidDist3 p (p_m m')) ∂μ =
        if m = m' then σ_d ^ 2 else 0) :
    InformationTheory.fisherMatrix (localizationScoreOp μ σ_d p p_m d_hat hmem) =
      localizationFim σ_d p p_m := by
  ext i j
  rw [InformationTheory.fisherMatrix_apply_eq_integral, localizationFim_apply]
  have hcongr :
      ∫ ω,
        (localizationScoreOp μ σ_d p p_m d_hat hmem (Pi.single i 1)) ω *
          (localizationScoreOp μ σ_d p p_m d_hat hmem (Pi.single j 1)) ω ∂μ =
      ∫ ω,
        firstPartialLogLikelihood σ_d p p_m (d_hat ω) i *
          firstPartialLogLikelihood σ_d p p_m (d_hat ω) j ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [ae_eq_localizationScoreOp_single μ σ_d p p_m d_hat hmem i,
      ae_eq_localizationScoreOp_single μ σ_d p p_m d_hat hmem j] with ω hi hj
    rw [hi, hj]
  rw [hcongr]
  set c : Fin 3 → Fin M → ℝ :=
    fun k m ↦ (p k - p_m m k) / (σ_d ^ 2 * euclidDist3 p (p_m m))
  set e : Ω → Fin M → ℝ := fun ω m ↦ d_hat ω m - euclidDist3 p (p_m m)
  have hexpand :
      (fun ω ↦ firstPartialLogLikelihood σ_d p p_m (d_hat ω) i *
          firstPartialLogLikelihood σ_d p p_m (d_hat ω) j) =
        fun ω ↦ ∑ m : Fin M, ∑ m' : Fin M, (c i m * c j m') * (e ω m * e ω m') := by
    ext ω
    rw [firstPartialLogLikelihood_def, firstPartialLogLikelihood_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m' _ ↦ ?_
    dsimp [c, e]
    ring
  rw [hexpand]
  have hint_prod : ∀ m m' : Fin M, Integrable (fun ω ↦ (c i m * c j m') * (e ω m * e ω m')) μ :=
    fun m m' ↦ ((hmem m).integrable_mul (hmem m')).const_mul _
  have hint_inner : ∀ m : Fin M,
      Integrable (fun ω ↦ ∑ m' : Fin M, (c i m * c j m') * (e ω m * e ω m')) μ :=
    fun m ↦ integrable_finsetSum Finset.univ fun m' _ ↦ hint_prod m m'
  rw [integral_finsetSum Finset.univ fun m _ ↦ hint_inner m]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun m' _ ↦ hint_prod m m']
  have hinner :
      ∑ m' : Fin M, ∫ ω, (c i m * c j m') * (e ω m * e ω m') ∂μ =
        (c i m * c j m) * σ_d ^ 2 := by
    have hterm : ∀ m' : Fin M,
        ∫ ω, (c i m * c j m') * (e ω m * e ω m') ∂μ =
          if m = m' then (c i m * c j m') * σ_d ^ 2 else 0 := by
      intro m'
      rw [integral_const_mul, hcov m m']
      split_ifs <;> ring
    simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hinner]
  dsimp [c]
  have hdm : euclidDist3 p (p_m m) ≠ 0 := hd m
  field_simp [hσ, hdm]

/-! ### 3. Multivariate and Total Cramér–Rao Lower Bound Inequalities -/

/-- Multivariate Cramér–Rao Loewner inequality for 3D localization: for any unbiased 3D estimator
$T : \Omega \to (\mathrm{Fin}\,3 \to \mathbb{R})$ satisfying the score-covariance unbiasedness
identity and any direction $\bm{w} \in \mathbb{R}^3$,
$\bm{w}^T \bm{C} \bm{w} \le \mathbb{E}[(\bm{w} \cdot (T - \bm{p}))^2]$. -/
theorem localization_crlb_quadratic_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {M : ℕ} {σ_d : ℝ} (hσ : σ_d ≠ 0) (p : Fin 3 → ℝ) (p_m : Fin M → (Fin 3 → ℝ))
    (d_hat : Ω → Fin M → ℝ)
    (hd : ∀ m : Fin M, euclidDist3 p (p_m m) ≠ 0)
    (hmem : ∀ m : Fin M, MemLp (fun ω ↦ d_hat ω m - euclidDist3 p (p_m m)) 2 μ)
    (hcov_err : ∀ m m' : Fin M,
      ∫ ω, (d_hat ω m - euclidDist3 p (p_m m)) * (d_hat ω m' - euclidDist3 p (p_m m')) ∂μ =
        if m = m' then σ_d ^ 2 else 0)
    (hPD : (localizationFim σ_d p p_m).PosDef)
    {T : Ω → Fin 3 → ℝ} (hT : ∀ i : Fin 3, MemLp (fun ω ↦ T ω i) 2 μ)
    (hunbiased : ∀ i : Fin 3, ∫ ω, T ω i ∂μ = p i)
    (hscore : ∀ v w : Fin 3 → ℝ,
      w ⬝ᵥ v =
        ∫ ω, (w ⬝ᵥ (T ω - p)) * (localizationScoreOp μ σ_d p p_m d_hat hmem v) ω ∂μ)
    (w : Fin 3 → ℝ) :
    w ⬝ᵥ (crlbMatrix σ_d p p_m *ᵥ w) ≤ ∫ ω, (w ⬝ᵥ (T ω - p)) ^ 2 ∂μ := by
  have hfim := fisherMatrix_localizationScoreOp_eq_localizationFim μ hσ p p_m d_hat hd hmem hcov_err
  have hS : (InformationTheory.fisherMatrix (localizationScoreOp μ σ_d p p_m d_hat hmem)).PosDef :=
    hfim ▸ hPD
  have hmean : (fun i : Fin 3 ↦ ∫ ω, T ω i ∂μ) = p := funext hunbiased
  have hcov : ∀ v w : Fin 3 → ℝ,
      w ⬝ᵥ ((1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v) =
        ∫ ω, (w ⬝ᵥ (T ω - fun i ↦ ∫ y, T y i ∂μ)) *
          (localizationScoreOp μ σ_d p p_m d_hat hmem v) ω ∂μ := by
    intro v w
    rw [Matrix.one_mulVec, hmean]
    exact hscore v w
  have hcr := InformationTheory.dotProduct_mulVec_fisherMatrix_inv_le_integral hS hT hcov w
  rw [hfim, hmean, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one, ← crlbMatrix_def] at hcr
  exact hcr

/-- Coordinate-wise Cramér–Rao Lower Bound: for each coordinate $i \in \{0, 1, 2\}$
(representing $x, y, z$), the diagonal entry $C_{ii}$ of `crlbMatrix` lower-bounds the coordinate
mean squared error $\mathcal{M}_i = \mathbb{E}[(T_i - p_i)^2]$. -/
theorem localization_crlb_coord_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {M : ℕ} {σ_d : ℝ} (hσ : σ_d ≠ 0) (p : Fin 3 → ℝ) (p_m : Fin M → (Fin 3 → ℝ))
    (d_hat : Ω → Fin M → ℝ)
    (hd : ∀ m : Fin M, euclidDist3 p (p_m m) ≠ 0)
    (hmem : ∀ m : Fin M, MemLp (fun ω ↦ d_hat ω m - euclidDist3 p (p_m m)) 2 μ)
    (hcov_err : ∀ m m' : Fin M,
      ∫ ω, (d_hat ω m - euclidDist3 p (p_m m)) * (d_hat ω m' - euclidDist3 p (p_m m')) ∂μ =
        if m = m' then σ_d ^ 2 else 0)
    (hPD : (localizationFim σ_d p p_m).PosDef)
    {T : Ω → Fin 3 → ℝ} (hT : ∀ k : Fin 3, MemLp (fun ω ↦ T ω k) 2 μ)
    (hunbiased : ∀ k : Fin 3, ∫ ω, T ω k ∂μ = p k)
    (hscore : ∀ v w : Fin 3 → ℝ,
      w ⬝ᵥ v =
        ∫ ω, (w ⬝ᵥ (T ω - p)) * (localizationScoreOp μ σ_d p p_m d_hat hmem v) ω ∂μ)
    (i : Fin 3) :
    crlbMatrix σ_d p p_m i i ≤ ∫ ω, (T ω i - p i) ^ 2 ∂μ := by
  have hq := localization_crlb_quadratic_le μ hσ p p_m d_hat hd hmem hcov_err hPD
    hT hunbiased hscore (Pi.single i 1)
  have hlhs :
      (Pi.single i (1 : ℝ) : Fin 3 → ℝ) ⬝ᵥ (crlbMatrix σ_d p p_m *ᵥ Pi.single i 1) =
        crlbMatrix σ_d p p_m i i := by
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  have hrhs :
      (fun ω ↦ ((Pi.single i (1 : ℝ) : Fin 3 → ℝ) ⬝ᵥ (T ω - p)) ^ 2) =
        fun ω ↦ (T ω i - p i) ^ 2 := by
    ext ω
    simp [dotProduct, Pi.single_apply]
  rw [hlhs, hrhs] at hq
  exact hq

/-- Total Cramér–Rao Lower Bound inequality $\tilde{\mathcal{C}} = C_{11} + C_{22} + C_{33} \le
\mathcal{M}(x) + \mathcal{M}(y) + \mathcal{M}(z) = \tilde{\mathcal{M}}$ for any unbiased 3D
localization estimator. -/
theorem localization_totalCrlb_le_sumCoordMse
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {M : ℕ} {σ_d : ℝ} (hσ : σ_d ≠ 0) (p : Fin 3 → ℝ) (p_m : Fin M → (Fin 3 → ℝ))
    (d_hat : Ω → Fin M → ℝ)
    (hd : ∀ m : Fin M, euclidDist3 p (p_m m) ≠ 0)
    (hmem : ∀ m : Fin M, MemLp (fun ω ↦ d_hat ω m - euclidDist3 p (p_m m)) 2 μ)
    (hcov_err : ∀ m m' : Fin M,
      ∫ ω, (d_hat ω m - euclidDist3 p (p_m m)) * (d_hat ω m' - euclidDist3 p (p_m m')) ∂μ =
        if m = m' then σ_d ^ 2 else 0)
    (hPD : (localizationFim σ_d p p_m).PosDef)
    {T : Ω → Fin 3 → ℝ} (hT : ∀ k : Fin 3, MemLp (fun ω ↦ T ω k) 2 μ)
    (hunbiased : ∀ k : Fin 3, ∫ ω, T ω k ∂μ = p k)
    (hscore : ∀ v w : Fin 3 → ℝ,
      w ⬝ᵥ v =
        ∫ ω, (w ⬝ᵥ (T ω - p)) * (localizationScoreOp μ σ_d p p_m d_hat hmem v) ω ∂μ) :
    totalCrlb σ_d p p_m ≤
      sumCoordMse (∫ ω, (T ω 0 - p 0) ^ 2 ∂μ) (∫ ω, (T ω 1 - p 1) ^ 2 ∂μ)
        (∫ ω, (T ω 2 - p 2) ^ 2 ∂μ) := by
  rw [totalCrlb_eq_add_diag, sumCoordMse_def]
  have h0 := localization_crlb_coord_le μ hσ p p_m d_hat hd hmem hcov_err hPD hT hunbiased hscore 0
  have h1 := localization_crlb_coord_le μ hσ p p_m d_hat hd hmem hcov_err hPD hT hunbiased hscore 1
  have h2 := localization_crlb_coord_le μ hσ p p_m d_hat hd hmem hcov_err hPD hT hunbiased hscore 2
  linarith

/-- Specialization of the total Cramér–Rao Lower Bound inequality to the four coplanar rectangular
RUS anchors (`coplanarAnchor a b`): whenever $\sigma_d \ne 0$, $a \ne 0$, $b \ne 0$, and the UE
lies out of the RIS plane ($x \ne 0$), the FIM is automatically positive definite and
$\tilde{\mathcal{C}} \le \tilde{\mathcal{M}}$. -/
theorem coplanar_totalCrlb_le_sumCoordMse
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {σ_d a b x y z : ℝ} (hσ : σ_d ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hx : x ≠ 0)
    (d_hat : Ω → Fin 4 → ℝ)
    (hmem : ∀ m : Fin 4,
      MemLp (fun ω ↦ d_hat ω m - euclidDist3 ![x, y, z] (coplanarAnchor a b m)) 2 μ)
    (hcov_err : ∀ m m' : Fin 4,
      ∫ ω, (d_hat ω m - euclidDist3 ![x, y, z] (coplanarAnchor a b m)) *
          (d_hat ω m' - euclidDist3 ![x, y, z] (coplanarAnchor a b m')) ∂μ =
        if m = m' then σ_d ^ 2 else 0)
    {T : Ω → Fin 3 → ℝ} (hT : ∀ k : Fin 3, MemLp (fun ω ↦ T ω k) 2 μ)
    (hunbiased : ∀ k : Fin 3, ∫ ω, T ω k ∂μ = ![x, y, z] k)
    (hscore : ∀ v w : Fin 3 → ℝ,
      w ⬝ᵥ v =
        ∫ ω, (w ⬝ᵥ (T ω - ![x, y, z])) *
          (localizationScoreOp μ σ_d ![x, y, z] (coplanarAnchor a b) d_hat hmem v) ω ∂μ) :
    totalCrlb σ_d ![x, y, z] (coplanarAnchor a b) ≤
      sumCoordMse (∫ ω, (T ω 0 - x) ^ 2 ∂μ) (∫ ω, (T ω 1 - y) ^ 2 ∂μ)
        (∫ ω, (T ω 2 - z) ^ 2 ∂μ) := by
  have hd : ∀ m : Fin 4, euclidDist3 ![x, y, z] (coplanarAnchor a b m) ≠ 0 := fun m ↦
    (euclidDist3_pos_of_coord_ne (i := 0) (by simpa using hx)).ne'
  have hPD := posDef_localizationFim_coplanar (y := y) (z := z) hσ ha hb hx
  simpa using localization_totalCrlb_le_sumCoordMse μ hσ ![x, y, z] (coplanarAnchor a b) d_hat
    hd hmem hcov_err hPD hT hunbiased hscore

/-! ### 4. Intended-Domain Product Gaussian Probability Space Witness -/

/-- Joint product Gaussian probability measure $\bigotimes_{m=1}^M \mathcal{N}(d_m, \sigma_d^2)$ on
$\mathbb{R}^M$ modeling independent noisy anchor-distance observations
$\hat{d}_m \sim \mathcal{N}(d_m, \sigma_d^2)$. -/
noncomputable def gaussianDistanceMeasure {M : ℕ} (σ_d : ℝ) (p : Fin 3 → ℝ)
    (p_m : Fin M → (Fin 3 → ℝ)) : Measure (Fin M → ℝ) :=
  Measure.pi fun m : Fin M ↦ gaussianReal (euclidDist3 p (p_m m)) (σ_d ^ 2).toNNReal

theorem gaussianDistanceMeasure_def {M : ℕ} (σ_d : ℝ) (p : Fin 3 → ℝ)
    (p_m : Fin M → (Fin 3 → ℝ)) :
    gaussianDistanceMeasure σ_d p p_m =
      Measure.pi fun m : Fin M ↦ gaussianReal (euclidDist3 p (p_m m)) (σ_d ^ 2).toNNReal := by rfl

theorem isProbabilityMeasure_gaussianDistanceMeasure {M : ℕ} (σ_d : ℝ) (p : Fin 3 → ℝ)
    (p_m : Fin M → (Fin 3 → ℝ)) :
    IsProbabilityMeasure (gaussianDistanceMeasure σ_d p p_m) := by
  rw [gaussianDistanceMeasure_def]
  have : ∀ m : Fin M,
      IsProbabilityMeasure (gaussianReal (euclidDist3 p (p_m m)) (σ_d ^ 2).toNNReal) :=
    fun m ↦ instIsProbabilityMeasureGaussianReal _ _
  infer_instance

theorem memLp_gaussianDistanceError {M : ℕ} (σ_d : ℝ) (p : Fin 3 → ℝ)
    (p_m : Fin M → (Fin 3 → ℝ)) (m : Fin M) :
    MemLp (fun ω : Fin M → ℝ ↦ ω m - euclidDist3 p (p_m m)) 2
      (gaussianDistanceMeasure σ_d p p_m) := by
  have : ∀ k : Fin M,
      IsProbabilityMeasure (gaussianReal (euclidDist3 p (p_m k)) (σ_d ^ 2).toNNReal) :=
    fun k ↦ instIsProbabilityMeasureGaussianReal _ _
  have : IsProbabilityMeasure (gaussianDistanceMeasure σ_d p p_m) :=
    isProbabilityMeasure_gaussianDistanceMeasure σ_d p p_m
  have hmp := measurePreserving_eval
    (fun k : Fin M ↦ gaussianReal (euclidDist3 p (p_m k)) (σ_d ^ 2).toNNReal) m
  have hcoord : MemLp (fun ω : Fin M → ℝ ↦ ω m) 2 (gaussianDistanceMeasure σ_d p p_m) :=
    (memLp_id_gaussianReal (2 : ℝ≥0)).comp_measurePreserving hmp
  exact hcoord.sub (memLp_const _)

theorem integral_gaussianDistanceError {M : ℕ} (σ_d : ℝ) (p : Fin 3 → ℝ)
    (p_m : Fin M → (Fin 3 → ℝ)) (m : Fin M) :
    ∫ ω : Fin M → ℝ, (ω m - euclidDist3 p (p_m m)) ∂(gaussianDistanceMeasure σ_d p p_m) = 0 := by
  have : ∀ k : Fin M,
      IsProbabilityMeasure (gaussianReal (euclidDist3 p (p_m k)) (σ_d ^ 2).toNNReal) :=
    fun k ↦ instIsProbabilityMeasureGaussianReal _ _
  have hmp := measurePreserving_eval
    (fun k : Fin M ↦ gaussianReal (euclidDist3 p (p_m k)) (σ_d ^ 2).toNNReal) m
  have hcomp :
      ∫ ω : Fin M → ℝ, (ω m - euclidDist3 p (p_m m)) ∂(gaussianDistanceMeasure σ_d p p_m) =
        ∫ x : ℝ, (x - euclidDist3 p (p_m m)) ∂
          (gaussianReal (euclidDist3 p (p_m m)) (σ_d ^ 2).toNNReal) := by
    have hae : AEStronglyMeasurable (fun x : ℝ ↦ x - euclidDist3 p (p_m m))
        (Measure.map (Function.eval m)
          (Measure.pi fun k : Fin M ↦
            gaussianReal (euclidDist3 p (p_m k)) (σ_d ^ 2).toNNReal)) :=
      (continuous_id.sub continuous_const).aestronglyMeasurable
    rw [gaussianDistanceMeasure_def, ← hmp.map_eq,
      integral_map hmp.measurable.aemeasurable hae]
  have hid : Integrable (fun x : ℝ ↦ x)
      (gaussianReal (euclidDist3 p (p_m m)) (σ_d ^ 2).toNNReal) :=
    (memLp_id_gaussianReal (1 : ℝ≥0)).integrable le_rfl
  rw [hcomp, integral_sub hid (integrable_const _),
    integral_id_gaussianReal, integral_const, probReal_univ, one_smul, sub_self]

theorem integral_mul_gaussianDistanceError {M : ℕ} (σ_d : ℝ) (p : Fin 3 → ℝ)
    (p_m : Fin M → (Fin 3 → ℝ)) (m m' : Fin M) :
    ∫ ω : Fin M → ℝ,
      (ω m - euclidDist3 p (p_m m)) * (ω m' - euclidDist3 p (p_m m'))
        ∂(gaussianDistanceMeasure σ_d p p_m) =
      if m = m' then σ_d ^ 2 else 0 := by
  have : ∀ k : Fin M,
      IsProbabilityMeasure (gaussianReal (euclidDist3 p (p_m k)) (σ_d ^ 2).toNNReal) :=
    fun k ↦ instIsProbabilityMeasureGaussianReal _ _
  by_cases hmm' : m = m'
  · subst hmm'
    simp only [↓reduceIte]
    have hmp := measurePreserving_eval
      (fun k : Fin M ↦ gaussianReal (euclidDist3 p (p_m k)) (σ_d ^ 2).toNNReal) m
    have hcomp :
        ∫ ω : Fin M → ℝ, (ω m - euclidDist3 p (p_m m)) * (ω m - euclidDist3 p (p_m m))
            ∂(gaussianDistanceMeasure σ_d p p_m) =
          ∫ x : ℝ, (x - euclidDist3 p (p_m m)) ^ 2 ∂
            (gaussianReal (euclidDist3 p (p_m m)) (σ_d ^ 2).toNNReal) := by
      have hae : AEStronglyMeasurable (fun x : ℝ ↦ (x - euclidDist3 p (p_m m)) ^ 2)
          (Measure.map (Function.eval m)
            (Measure.pi fun k : Fin M ↦
              gaussianReal (euclidDist3 p (p_m k)) (σ_d ^ 2).toNNReal)) :=
        ((continuous_id.sub continuous_const).pow 2).aestronglyMeasurable
      rw [gaussianDistanceMeasure_def, ← hmp.map_eq,
        integral_map hmp.measurable.aemeasurable hae]
      congr 1; ext ω; ring
    rw [hcomp]
    have hvar := variance_id_gaussianReal
      (μ := euclidDist3 p (p_m m)) (v := (σ_d ^ 2).toNNReal)
    rw [variance_eq_integral aemeasurable_id] at hvar
    simp only [id_eq] at hvar
    rw [integral_id_gaussianReal, Real.coe_toNNReal _ (sq_nonneg σ_d)] at hvar
    exact hvar
  · simp only [hmm', ↓reduceIte]
    have hindep :
        iIndepFun (fun k (ω : Fin M → ℝ) ↦ ω k - euclidDist3 p (p_m k))
          (gaussianDistanceMeasure σ_d p p_m) := by
      have hmeas : ∀ k : Fin M,
          AEMeasurable (fun x : ℝ ↦ x - euclidDist3 p (p_m k))
            (gaussianReal (euclidDist3 p (p_m k)) (σ_d ^ 2).toNNReal) :=
        fun k ↦ (measurable_id.sub_const _).aemeasurable
      exact iIndepFun_pi hmeas
    have hpair := hindep.indepFun hmm'
    have h1 : AEStronglyMeasurable (fun ω : Fin M → ℝ ↦ ω m - euclidDist3 p (p_m m))
        (gaussianDistanceMeasure σ_d p p_m) :=
      (memLp_gaussianDistanceError σ_d p p_m m).aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun ω : Fin M → ℝ ↦ ω m' - euclidDist3 p (p_m m'))
        (gaussianDistanceMeasure σ_d p p_m) :=
      (memLp_gaussianDistanceError σ_d p p_m m').aestronglyMeasurable
    have hmul :
        ∫ ω : Fin M → ℝ,
            ((fun ω : Fin M → ℝ ↦ ω m - euclidDist3 p (p_m m)) *
              fun ω : Fin M → ℝ ↦ ω m' - euclidDist3 p (p_m m')) ω
            ∂(gaussianDistanceMeasure σ_d p p_m) =
          (∫ ω : Fin M → ℝ, (ω m - euclidDist3 p (p_m m))
              ∂(gaussianDistanceMeasure σ_d p p_m)) *
            (∫ ω : Fin M → ℝ, (ω m' - euclidDist3 p (p_m m'))
              ∂(gaussianDistanceMeasure σ_d p p_m)) :=
      hpair.integral_mul_eq_mul_integral h1 h2
    rw [integral_gaussianDistanceError σ_d p p_m m, zero_mul] at hmul
    exact hmul

/-- Intended-domain joint non-vacuity witness on the benchmark geometry
($a = 0.64\text{ m}$, $b = 0.32\text{ m}$, $\bm{p} = (5, 0.32, 0.16)\text{ m}$) with genuine
i.i.d. Gaussian distance measurements $\hat{d}_m \sim \mathcal{N}(d_m, \sigma_d^2)$: both
Fisher information identities (negative expected Hessian and `InformationTheory.fisherMatrix`
score covariance), strict positive definiteness of $\bm{\Psi}$, exact matrix inversion
$\bm{\Psi}\bm{C} = \bm{I}$, and strict positivity of $\tilde{\mathcal{C}}$ hold jointly. -/
theorem benchmark_gaussian_fim_and_crlb_witness {σ_d : ℝ} (hσ : 0 < σ_d) :
    let a : ℝ := 0.64
    let b : ℝ := 0.32
    let μ := gaussianDistanceMeasure σ_d benchmarkUePos (coplanarAnchor a b)
    let hmem := memLp_gaussianDistanceError σ_d benchmarkUePos (coplanarAnchor a b)
    IsProbabilityMeasure μ ∧
      (∀ i j : Fin 3,
        -∫ ω, secondPartialLogLikelihood σ_d benchmarkUePos (coplanarAnchor a b) ω i j ∂μ =
          localizationFim σ_d benchmarkUePos (coplanarAnchor a b) i j) ∧
      InformationTheory.fisherMatrix
          (localizationScoreOp μ σ_d benchmarkUePos (coplanarAnchor a b) id hmem) =
        localizationFim σ_d benchmarkUePos (coplanarAnchor a b) ∧
      (localizationFim σ_d benchmarkUePos (coplanarAnchor a b)).PosDef ∧
      localizationFim σ_d benchmarkUePos (coplanarAnchor a b) *
        crlbMatrix σ_d benchmarkUePos (coplanarAnchor a b) = 1 ∧
      0 < totalCrlb σ_d benchmarkUePos (coplanarAnchor a b) := by
  dsimp only
  have hprob : IsProbabilityMeasure
      (gaussianDistanceMeasure σ_d benchmarkUePos (coplanarAnchor 0.64 0.32)) :=
    isProbabilityMeasure_gaussianDistanceMeasure σ_d benchmarkUePos (coplanarAnchor 0.64 0.32)
  have hd : ∀ m : Fin 4, euclidDist3 benchmarkUePos (coplanarAnchor 0.64 0.32 m) ≠ 0 := by
    intro m
    rw [benchmarkUePos_def]
    exact (euclidDist3_pos_of_coord_ne (i := 0) (by norm_num)).ne'
  have hmem := memLp_gaussianDistanceError σ_d benchmarkUePos (coplanarAnchor 0.64 0.32)
  have hint : ∀ m : Fin 4,
      Integrable (fun ω : Fin 4 → ℝ ↦
        ω m - euclidDist3 benchmarkUePos (coplanarAnchor 0.64 0.32 m))
        (gaussianDistanceMeasure σ_d benchmarkUePos (coplanarAnchor 0.64 0.32)) :=
    fun m ↦ (hmem m).integrable one_le_two
  have hmean := integral_gaussianDistanceError σ_d benchmarkUePos (coplanarAnchor 0.64 0.32)
  have hcov := integral_mul_gaussianDistanceError σ_d benchmarkUePos (coplanarAnchor 0.64 0.32)
  have hbench := benchmark_cml_and_crlb_verification hσ.ne'
  refine ⟨hprob, fun i j ↦ ?_, ?_, hbench.2.2.2.2.1, hbench.2.2.2.2.2.1, hbench.2.2.2.2.2.2⟩
  · exact fisherInfoMatrix_eq_neg_expected_secondPartial
      (gaussianDistanceMeasure σ_d benchmarkUePos (coplanarAnchor 0.64 0.32))
      σ_d benchmarkUePos (coplanarAnchor 0.64 0.32) id i j hint hmean
  · exact fisherMatrix_localizationScoreOp_eq_localizationFim
      (gaussianDistanceMeasure σ_d benchmarkUePos (coplanarAnchor 0.64 0.32))
      hσ.ne' benchmarkUePos (coplanarAnchor 0.64 0.32) id hd hmem hcov

/-! ### 5. End-to-End Noiseless Channel Reconstruction Pipeline -/

/-- End-to-end noiseless correctness of the 3D positioning-based channel estimation pipeline: from
the four coplanar anchor propagation delays $t_m = t_{bs,m} + d_m / c$, the wideband delay
objective is maximized at each true delay $t_m$, `rusUeDistance` recovers $d_m$, coplanar ML
localization (`mlDist1Plus`, `cmlCoordY`, `cmlCoordZ`, `cmlCoordX`) recovers the exact 3D UE
position $(x, y, z)$, the reconstructed UE-RIS channel vector $\hat{\bm{g}}$ matches $\bm{g}$
identically, and `optReflectionCoeff` achieves phase-only optimal beamforming power independent of
radiation patterns. -/
theorem algorithm1_noiseless_channel_recovery {K N : ℕ}
    {a b x y z c lam A_r A_u G_r G_u G_t : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hx : 0 < x) (hc : 0 < c)
    (hAr : 0 < A_r) (hAu : 0 < A_u) (hGr : 0 ≤ G_r) (hGu : 0 ≤ G_u)
    (f : Fin K → ℝ) (γ : Fin 4 → ℂ) (t_bs : Fin 4 → ℝ)
    (risPos : Fin N → Fin 3 → ℝ)
    (F_tx F_t F_rx F_r d_t : Fin N → ℝ)
    (hFtx : ∀ n, 0 < F_tx n) (hFt : ∀ n, 0 < F_t n)
    (hFrx : ∀ n, 0 < F_rx n) (hFr : ∀ n, 0 < F_r n)
    (hdt : ∀ n, 0 < d_t n) (hdr : ∀ n, 0 < euclidDist3 ![x, y, z] (risPos n)) :
    let d_true : Fin 4 → ℝ := fun m ↦ euclidDist3 ![x, y, z] (coplanarAnchor a b m)
    let t_true : Fin 4 → ℝ := fun m ↦ t_bs m + d_true m / c
    let d_est : Fin 4 → ℝ := fun m ↦ rusUeDistance c (t_true m) (t_bs m)
    let d1_ml := mlDist1Plus (d_est 0) (d_est 1) (d_est 2) (d_est 3)
    let d2_ml := mlDist2 (d_est 0) (d_est 1) d1_ml
    let d3_ml := mlDist3 (d_est 0) (d_est 2) d1_ml
    let d4_ml := mlDist4 (d_est 0) (d_est 3) d1_ml
    let y_hat := cmlCoordY a d1_ml d2_ml d3_ml d4_ml
    let z_hat := cmlCoordZ b d1_ml d2_ml d3_ml d4_ml
    let x_hat := cmlCoordX d1_ml y_hat z_hat (coplanarAnchor a b 0 1) (coplanarAnchor a b 0 2)
    let p_hat : Fin 3 → ℝ := ![x_hat, y_hat, z_hat]
    let g_hat := ueRisChannel A_r lam F_rx F_r (fun n ↦ euclidDist3 p_hat (risPos n))
    let g_true := ueRisChannel A_r lam F_rx F_r (fun n ↦ euclidDist3 ![x, y, z] (risPos n))
    let h_bs := bsRisChannel A_u lam F_tx F_t d_t
    (∀ (m : Fin 4) (t : ℝ),
      delayObjective
          (fun k ↦ γ m * Complex.exp (-Complex.I * (2 * Real.pi * f k * t_true m : ℝ))) f t ≤
        delayObjective
          (fun k ↦ γ m * Complex.exp (-Complex.I * (2 * Real.pi * f k * t_true m : ℝ)))
          f (t_true m)) ∧
    p_hat = ![x, y, z] ∧
    g_hat = g_true ∧
    (∀ n : Fin N,
      optReflectionCoeff g_hat h_bs n =
        Complex.exp
          (Complex.I *
            ((2 * Real.pi * (d_t n + euclidDist3 ![x, y, z] (risPos n)) / lam : ℝ) : ℂ))) ∧
    (∀ θ : Fin N → ℂ, (∀ n, ‖θ n‖ ≤ 1) →
      ‖cascadedChannel G_r G_u G_t g_true h_bs θ‖ ^ 2 ≤
        ‖cascadedChannel G_r G_u G_t g_true h_bs (optReflectionCoeff g_hat h_bs)‖ ^ 2) := by
  intro d_true t_true d_est d1_ml d2_ml d3_ml d4_ml y_hat z_hat x_hat p_hat g_hat g_true h_bs
  have hd_est : ∀ m : Fin 4, d_est m = d_true m := by
    intro m
    dsimp only [d_est, t_true]
    rw [rusUeDistance_def]
    field_simp [hc.ne']
    ring
  have hrec := cml_coordinate_recovery (y := y) (z := z) ha hb hx.le
  have hml := hrec.2.2.2 hx
  have hd0 : d_est 0 = coplanarDist1 x y z := by
    rw [hd_est 0]; exact euclidDist3_coplanarAnchor_zero a b x y z
  have hd1 : d_est 1 = coplanarDist2 a x y z := by
    rw [hd_est 1]; exact euclidDist3_coplanarAnchor_one a b x y z
  have hd2 : d_est 2 = coplanarDist3 a b x y z := by
    rw [hd_est 2]; exact euclidDist3_coplanarAnchor_two a b x y z
  have hd3 : d_est 3 = coplanarDist4 b x y z := by
    rw [hd_est 3]; exact euclidDist3_coplanarAnchor_three a b x y z
  have hd1_ml : d1_ml = coplanarDist1 x y z := by
    dsimp only [d1_ml]; rw [hd0, hd1, hd2, hd3, hml.1]
  have hd2_ml : d2_ml = coplanarDist2 a x y z := by
    dsimp only [d2_ml]; rw [hd0, hd1, hd1_ml, hml.2.1]
  have hd3_ml : d3_ml = coplanarDist3 a b x y z := by
    dsimp only [d3_ml]; rw [hd0, hd2, hd1_ml, hml.2.2.1]
  have hd4_ml : d4_ml = coplanarDist4 b x y z := by
    dsimp only [d4_ml]; rw [hd0, hd3, hd1_ml, hml.2.2.2]
  have hy_eq : y_hat = y := by
    dsimp only [y_hat]; rw [hd1_ml, hd2_ml, hd3_ml, hd4_ml, hrec.1]
  have hz_eq : z_hat = z := by
    dsimp only [z_hat]; rw [hd1_ml, hd2_ml, hd3_ml, hd4_ml, hrec.2.1]
  have hx_eq : x_hat = x := by
    dsimp only [x_hat]
    rw [hd1_ml, hy_eq, hz_eq]
    have hx0 := hrec.2.2.1 0
    rwa [euclidDist3_coplanarAnchor_zero] at hx0
  have hp_eq : p_hat = ![x, y, z] := by
    dsimp only [p_hat]; rw [hx_eq, hy_eq, hz_eq]
  refine ⟨fun m t ↦ delayObjective_le_at_true_delay (γ m) f _ t, hp_eq, ?_, ?_, ?_⟩
  · dsimp only [g_hat, g_true]; rw [hp_eq]
  · intro n
    dsimp only [g_hat, h_bs]
    rw [hp_eq]
    exact optReflectionCoeff_los_eq_exp_phase lam n hAr hAu (hFtx n) (hFt n) (hFrx n) (hFr n)
      (hdt n) (hdr n)
  · intro θ hθ
    dsimp only [g_hat, g_true, h_bs]
    rw [hp_eq]
    exact norm_sq_cascadedChannel_le_optReflectionCoeff hGr hGu _ _ hθ

end Papers.arxiv_2203_14636

end
