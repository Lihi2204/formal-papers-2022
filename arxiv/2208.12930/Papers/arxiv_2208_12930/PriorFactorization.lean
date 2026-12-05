module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingyang Cai, Stef van Buuren, Gerko Vink,
   "Joint distribution properties of Fully Conditional Specification under the normal linear
   model with normal inverse-gamma priors", arXiv:2208.12930 (v1),
   https://arxiv.org/abs/2208.12930, DOI: https://doi.org/10.1038/s41598-023-27786-y. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Bayesian.NormalInverseWishartExt
public import Papers.arxiv_2208_12930.Factorization

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Congruence
import TauCeti.Probability.Distributions.InverseGamma.Basic

/-!
# Normal--Inverse-Wishart Prior Factorization and Non-Informative Margins

Formalizes Equations (5)–(7) (Section 3, lines 123–141) of Cai, van Buuren, and Vink
(`arXiv:2208.12930v1`): under the conjugate Normal--Inverse-Wishart prior
$\pi(\mu, \Sigma) = \mathrm{NIW}_{q+1}(\mu_0, \tau, m, \Lambda)$, pushing forward by the block
regression reparameterization $\phi_j(\mu, \Sigma) = (\theta_j, \theta_{-j})$ yields exact
independence $\pi(\theta_j, \theta_{-j}) = \pi(\theta_j)\,\pi(\theta_{-j})$ where
$\theta_{-j} = (\mu_{-j}, \Sigma_{-j}) \sim \mathrm{NIW}_q(\mu_{0,-j}, \tau, m - 1, \Lambda_{-j})$
and $\theta_j = (\alpha_j, \beta_j, \sigma_j)$ has the conditional hierarchy
$\sigma_j \sim W^{-1}(m, \lambda_j) = \mathrm{InvGamma}(m/2, \lambda_j/2)$,
$\beta_j \mid \sigma_j \sim \mathcal{N}(\Lambda_{-j}^{-1}\psi_j, \sigma_j \Lambda_{-j}^{-1})$,
$\alpha_j \mid (\beta_j, \sigma_j) \sim \mathcal{N}(\mu_{0j} - \langle \beta_j, \mu_{0,-j}\rangle,
\tau^{-1}\sigma_j)$. Consequently, the Normal--Inverse-Wishart prior satisfies the Hughes et al.
(2014) non-informative margins condition (`HasNonInformativeMargins`) for every variable $j$.

## Main declarations

* `Papers.«arxiv-2208.12930».conditionalRegressionPriorMeasure`: induced prior $\pi(\theta_j)$
  on $(\alpha_j, \beta_j, \sigma_j)$.
* `Papers.«arxiv-2208.12930».marginalNIWPriorMeasure`: induced marginal prior
  $\pi(\theta_{-j}) = \mathrm{NIW}_q(\mu_{0,-j}, \tau, m - 1, \Lambda_{-j})$ on
  $(\mu_{-j}, \Sigma_{-j})$.
* `Papers.«arxiv-2208.12930».niw_pdf_block_factorization`: exact pointwise density factorization
  $p_{\mathrm{NIW}}(\phi_j^{-1}(\theta_j, \theta_{-j}))\,|\Sigma_{-j}| =
  p(\theta_j)\,p(\theta_{-j})$.
* `Papers.«arxiv-2208.12930».map_blockReparam_normalInverseWishartMeasure`: exact pushforward
  factorization $(\mathrm{NIW}_{q+1}(\mu_0, \tau, m, \Lambda)).\mathrm{map}\;(\phi_j) =
  \pi(\theta_j) \otimes \pi(\theta_{-j})$.
* `Papers.«arxiv-2208.12930».hasNonInformativeMargins_normalInverseWishart`: proof that every
  Normal--Inverse-Wishart prior satisfies `HasNonInformativeMargins` for every variable $j$.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_12930

open MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Matrix MatrixOrder RealInnerProductSpace

section PriorDefinitions

/-- One-dimensional Gaussian measure $\mathcal{N}(m, v)$ on `ℝ` obtained as the coordinate
projection of the $1$-dimensional `multivariateGaussian`. -/
def scalarGaussian (m v : ℝ) : Measure ℝ :=
  (multivariateGaussian
    (WithLp.toLp 2 (fun _ : Fin 1 ↦ m))
    (Matrix.of fun _ _ : Fin 1 ↦ v)).map (fun x ↦ x 0)

theorem scalarGaussian_def (m v : ℝ) :
    scalarGaussian m v =
      (multivariateGaussian
        (WithLp.toLp 2 (fun _ : Fin 1 ↦ m))
        (Matrix.of fun _ _ : Fin 1 ↦ v)).map (fun x ↦ x 0) := by
  unfold scalarGaussian; rfl

/-- Real-valued density of `scalarGaussian m v` against Lebesgue measure on `ℝ`. -/
def scalarGaussianPDFReal (m v α : ℝ) : ℝ :=
  if 0 < v then
    (2 * Real.pi * v) ^ (-(1 / 2 : ℝ)) * Real.exp (-(α - m) ^ 2 / (2 * v))
  else 0

theorem scalarGaussianPDFReal_def (m v α : ℝ) :
    scalarGaussianPDFReal m v α =
      if 0 < v then
        (2 * Real.pi * v) ^ (-(1 / 2 : ℝ)) * Real.exp (-(α - m) ^ 2 / (2 * v))
      else 0 := by
  unfold scalarGaussianPDFReal; rfl

@[simp]
theorem scalarGaussianPDFReal_of_pos {m v : ℝ} (hv : 0 < v) (α : ℝ) :
    scalarGaussianPDFReal m v α =
      (2 * Real.pi * v) ^ (-(1 / 2 : ℝ)) * Real.exp (-(α - m) ^ 2 / (2 * v)) := by
  rw [scalarGaussianPDFReal_def, ite_eq_left hv]

@[simp]
theorem scalarGaussianPDFReal_of_nonpos {m v : ℝ} (hv : v ≤ 0) (α : ℝ) :
    scalarGaussianPDFReal m v α = 0 := by
  rw [scalarGaussianPDFReal_def, ite_eq_right (not_lt.mpr hv)]

theorem measurable_scalarGaussian : Measurable (Function.uncurry scalarGaussian) := by
  have h1 : Measurable fun p : ℝ × ℝ ↦
      ((WithLp.toLp 2 (fun _ : Fin 1 ↦ p.1) : EuclideanSpace ℝ (Fin 1)),
        (Matrix.of fun _ _ : Fin 1 ↦ p.2 : Matrix (Fin 1) (Fin 1) ℝ)) := by
    refine Measurable.prodMk ?_ ?_
    · exact (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun _ ↦ measurable_fst)
    · exact measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦ measurable_snd
  have hproj : Measurable (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) := by fun_prop
  exact (Measure.measurable_map _ hproj).comp (measurable_multivariateGaussian.comp h1)

instance instIsProbabilityMeasureScalarGaussian (m v : ℝ) :
    IsProbabilityMeasure (scalarGaussian m v) := by
  have hproj : Measurable (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) := by fun_prop
  exact ⟨by rw [scalarGaussian, Measure.map_apply hproj MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

/-- Induced marginal prior on the variance $\sigma_j \sim W^{-1}(m, \lambda_j) =
\mathrm{InvGamma}(m/2, \lambda_j/2)$ (Section 3, Eq. 6 & 8, L134–143). -/
def conditionalRegressionSigmaMeasure {q : ℕ} (j : Fin (q + 1)) (m : ℝ)
    (Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) : Measure ℝ :=
  inverseGammaMeasure (m / 2) (schurScalar j Λ / 2)

theorem conditionalRegressionSigmaMeasure_def {q : ℕ} (j : Fin (q + 1)) (m : ℝ)
    (Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) :
    conditionalRegressionSigmaMeasure j m Λ =
      inverseGammaMeasure (m / 2) (schurScalar j Λ / 2) := by
  unfold conditionalRegressionSigmaMeasure; rfl

/-- Conditional Markov kernel $\sigma_j \mapsto \mathcal{N}_q(\Lambda_{-j}^{-1}\psi_j,
\sigma_j \Lambda_{-j}^{-1})$ for the regression slopes $\beta_j$ given $\sigma_j$
(Section 3, Eq. 6 & 8, L134–144). -/
def conditionalRegressionBetaKernel {q : ℕ} (j : Fin (q + 1))
    (Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) :
    Kernel ℝ (EuclideanSpace ℝ (Fin q)) where
  toFun σ := multivariateGaussian (regressionSlope j Λ) (σ • (blockSubmatrix j Λ)⁻¹)
  measurable' :=
    measurable_multivariateGaussian.comp
      (measurable_const.prodMk (measurable_id.smul_const (blockSubmatrix j Λ)⁻¹))

@[simp]
theorem conditionalRegressionBetaKernel_apply {q : ℕ} (j : Fin (q + 1))
    (Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) (σ : ℝ) :
    conditionalRegressionBetaKernel j Λ σ =
      multivariateGaussian (regressionSlope j Λ) (σ • (blockSubmatrix j Λ)⁻¹) := by
  unfold conditionalRegressionBetaKernel; rfl

instance instIsMarkovKernelConditionalRegressionBetaKernel {q : ℕ} (j : Fin (q + 1))
    (Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) :
    IsMarkovKernel (conditionalRegressionBetaKernel j Λ) where
  isProbabilityMeasure σ := by
    change IsProbabilityMeasure (multivariateGaussian _ _)
    infer_instance

/-- Conditional Markov kernel $(\sigma_j, \beta_j) \mapsto
\mathcal{N}(\mu_{0j} - \langle \beta_j, \mu_{0,-j}\rangle, \tau^{-1}\sigma_j)$ for the
regression intercept $\alpha_j$ given $(\sigma_j, \beta_j)$ (Section 3, Eq. 6, L134–135). -/
def conditionalRegressionAlphaKernel {q : ℕ} (j : Fin (q + 1))
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) (τ : ℝ) :
    Kernel (ℝ × EuclideanSpace ℝ (Fin q)) ℝ where
  toFun p := scalarGaussian (coordJ j μ₀ - ⟪p.2, coordsNegJ j μ₀⟫) (τ⁻¹ * p.1)
  measurable' := by
    have hm : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin q) ↦
        coordJ j μ₀ - ⟪p.2, coordsNegJ j μ₀⟫ := by fun_prop
    have hv : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin q) ↦ τ⁻¹ * p.1 :=
      measurable_const.mul measurable_fst
    exact measurable_scalarGaussian.comp (hm.prodMk hv)

@[simp]
theorem conditionalRegressionAlphaKernel_apply {q : ℕ} (j : Fin (q + 1))
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) (τ : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin q)) :
    conditionalRegressionAlphaKernel j μ₀ τ p =
      scalarGaussian (coordJ j μ₀ - ⟪p.2, coordsNegJ j μ₀⟫) (τ⁻¹ * p.1) := by
  unfold conditionalRegressionAlphaKernel; rfl

instance instIsMarkovKernelConditionalRegressionAlphaKernel {q : ℕ} (j : Fin (q + 1))
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) (τ : ℝ) :
    IsMarkovKernel (conditionalRegressionAlphaKernel j μ₀ τ) where
  isProbabilityMeasure p := by
    change IsProbabilityMeasure (scalarGaussian _ _)
    infer_instance

/-- Induced prior measure $\pi(\theta_j)$ on the conditional regression parameters
$\theta_j = (\alpha_j, \beta_j, \sigma_j)$ (Section 3, Eq. 6, L134–135). Outside the valid
hyperparameter domain `0 < τ`, `(q : ℝ) < m`, and `Λ.PosDef`, it vanishes. -/
def conditionalRegressionPriorMeasure {q : ℕ} (j : Fin (q + 1))
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) (τ m : ℝ)
    (Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) : Measure (RegressionParam q) :=
  by
    classical
    exact if 0 < τ ∧ (q : ℝ) < m ∧ Λ.PosDef then
      ((conditionalRegressionSigmaMeasure j m Λ ⊗ₘ conditionalRegressionBetaKernel j Λ) ⊗ₘ
        conditionalRegressionAlphaKernel j μ₀ τ).map (fun ((σ, β), α) ↦ (α, (β, σ)))
    else 0

theorem conditionalRegressionPriorMeasure_def {q : ℕ} (j : Fin (q + 1))
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) (τ m : ℝ)
    (Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) :
    conditionalRegressionPriorMeasure j μ₀ τ m Λ =
      by
        classical
        exact if 0 < τ ∧ (q : ℝ) < m ∧ Λ.PosDef then
          ((conditionalRegressionSigmaMeasure j m Λ ⊗ₘ conditionalRegressionBetaKernel j Λ) ⊗ₘ
            conditionalRegressionAlphaKernel j μ₀ τ).map (fun ((σ, β), α) ↦ (α, (β, σ)))
        else 0 := by
  unfold conditionalRegressionPriorMeasure; rfl

theorem conditionalRegressionPriorMeasure_eq_map {q : ℕ} (j : Fin (q + 1))
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) {τ m : ℝ} (hτ : 0 < τ) (hm : (q : ℝ) < m)
    {Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hΛ : Λ.PosDef) :
    conditionalRegressionPriorMeasure j μ₀ τ m Λ =
      ((conditionalRegressionSigmaMeasure j m Λ ⊗ₘ conditionalRegressionBetaKernel j Λ) ⊗ₘ
        conditionalRegressionAlphaKernel j μ₀ τ).map (fun ((σ, β), α) ↦ (α, (β, σ))) := by
  classical
  rw [conditionalRegressionPriorMeasure_def, ite_eq_left ⟨hτ, hm, hΛ⟩]

/-- Real-valued density of `conditionalRegressionPriorMeasure j μ₀ τ m Λ` against the product
Lebesgue measure `volume.prod (volume.prod volume)` on `RegressionParam q`. -/
def conditionalRegressionPriorPDFReal {q : ℕ} (j : Fin (q + 1))
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) (τ m : ℝ)
    (Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) (θ : RegressionParam q) : ℝ :=
  by
    classical
    exact if 0 < τ ∧ (q : ℝ) < m ∧ Λ.PosDef ∧ 0 < θ.2.2 then
      inverseGammaPDFReal (m / 2) (schurScalar j Λ / 2) θ.2.2 *
        multivariateGaussianPDFReal (regressionSlope j Λ) (θ.2.2 • (blockSubmatrix j Λ)⁻¹) θ.2.1 *
        scalarGaussianPDFReal (coordJ j μ₀ - ⟪θ.2.1, coordsNegJ j μ₀⟫) (τ⁻¹ * θ.2.2) θ.1
    else 0

theorem conditionalRegressionPriorPDFReal_def {q : ℕ} (j : Fin (q + 1))
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) (τ m : ℝ)
    (Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) (θ : RegressionParam q) :
    conditionalRegressionPriorPDFReal j μ₀ τ m Λ θ =
      by
        classical
        exact if 0 < τ ∧ (q : ℝ) < m ∧ Λ.PosDef ∧ 0 < θ.2.2 then
          inverseGammaPDFReal (m / 2) (schurScalar j Λ / 2) θ.2.2 *
            multivariateGaussianPDFReal (regressionSlope j Λ)
              (θ.2.2 • (blockSubmatrix j Λ)⁻¹) θ.2.1 *
            scalarGaussianPDFReal (coordJ j μ₀ - ⟪θ.2.1, coordsNegJ j μ₀⟫) (τ⁻¹ * θ.2.2) θ.1
        else 0 := by
  unfold conditionalRegressionPriorPDFReal; rfl

/-- Induced marginal prior measure $\pi(\theta_{-j}) = \mathrm{NIW}_q(\mu_{0,-j}, \tau,
m - 1, \Lambda_{-j})$ on $\theta_{-j} = (\mu_{-j}, \Sigma_{-j})$ (Section 3, Eq. 7, L136–140). -/
def marginalNIWPriorMeasure {q : ℕ} (j : Fin (q + 1))
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) (τ m : ℝ)
    (Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) : Measure (MarginalParam q) :=
  by
    classical
    exact if 0 < τ ∧ (q : ℝ) < m ∧ Λ.PosDef then
      normalInverseWishartMeasure (coordsNegJ j μ₀) τ (m - 1) (blockSubmatrix j Λ)
    else 0

theorem marginalNIWPriorMeasure_def {q : ℕ} (j : Fin (q + 1))
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) (τ m : ℝ)
    (Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) :
    marginalNIWPriorMeasure j μ₀ τ m Λ =
      by
        classical
        exact if 0 < τ ∧ (q : ℝ) < m ∧ Λ.PosDef then
          normalInverseWishartMeasure (coordsNegJ j μ₀) τ (m - 1) (blockSubmatrix j Λ)
        else 0 := by
  unfold marginalNIWPriorMeasure; rfl

theorem marginalNIWPriorMeasure_eq {q : ℕ} (j : Fin (q + 1))
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) {τ m : ℝ} (hτ : 0 < τ) (hm : (q : ℝ) < m)
    {Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hΛ : Λ.PosDef) :
    marginalNIWPriorMeasure j μ₀ τ m Λ =
      normalInverseWishartMeasure (coordsNegJ j μ₀) τ (m - 1) (blockSubmatrix j Λ) := by
  classical
  rw [marginalNIWPriorMeasure_def, ite_eq_left ⟨hτ, hm, hΛ⟩]

/-- Real-valued density of `marginalNIWPriorMeasure j μ₀ τ m Λ` against
`volume.prod (symmetricLebesgue q)` on `MarginalParam q`. -/
def marginalNIWPriorPDFReal {q : ℕ} (j : Fin (q + 1))
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) (τ m : ℝ)
    (Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) (θ : MarginalParam q) : ℝ :=
  by
    classical
    exact if 0 < τ ∧ (q : ℝ) < m ∧ Λ.PosDef ∧
        (θ.2 : Matrix (Fin q) (Fin q) ℝ).PosDef then
      normalInverseWishartPDFReal (coordsNegJ j μ₀) τ (m - 1) (blockSubmatrix j Λ) θ
    else 0

theorem marginalNIWPriorPDFReal_def {q : ℕ} (j : Fin (q + 1))
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) (τ m : ℝ)
    (Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) (θ : MarginalParam q) :
    marginalNIWPriorPDFReal j μ₀ τ m Λ θ =
      by
        classical
        exact if 0 < τ ∧ (q : ℝ) < m ∧ Λ.PosDef ∧
            (θ.2 : Matrix (Fin q) (Fin q) ℝ).PosDef then
          normalInverseWishartPDFReal (coordsNegJ j μ₀) τ (m - 1) (blockSubmatrix j Λ) θ
        else 0 := by
  unfold marginalNIWPriorPDFReal; rfl

theorem isProbabilityMeasure_conditionalRegressionPriorMeasure {q : ℕ} (j : Fin (q + 1))
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) {τ m : ℝ} (hτ : 0 < τ) (hm : (q : ℝ) < m)
    {Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hΛ : Λ.PosDef) :
    IsProbabilityMeasure (conditionalRegressionPriorMeasure j μ₀ τ m Λ) := by
  classical
  rw [conditionalRegressionPriorMeasure, ite_eq_left ⟨hτ, hm, hΛ⟩]
  have hm_pos : 0 < m / 2 := by linarith
  have hlam_pos : 0 < schurScalar j Λ / 2 := by
    have hlam : 0 < schurScalar j Λ :=
      ((posDef_iff_blockSubmatrix_and_schurScalar_pos j ⟨Λ, hΛ.isHermitian⟩).mp hΛ).2
    linarith
  have : IsProbabilityMeasure (conditionalRegressionSigmaMeasure j m Λ) :=
    isProbabilityMeasure_inverseGammaMeasure hm_pos hlam_pos
  have hmeas : Measurable (fun p : (ℝ × EuclideanSpace ℝ (Fin q)) × ℝ ↦
      (p.2, (p.1.2, p.1.1))) :=
    measurable_snd.prodMk (measurable_fst.snd.prodMk measurable_fst.fst)
  exact ⟨by rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

theorem isProbabilityMeasure_marginalNIWPriorMeasure {q : ℕ} (j : Fin (q + 1))
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) {τ m : ℝ} (hτ : 0 < τ) (hm : (q : ℝ) < m)
    {Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hΛ : Λ.PosDef) :
    IsProbabilityMeasure (marginalNIWPriorMeasure j μ₀ τ m Λ) := by
  classical
  rw [marginalNIWPriorMeasure, ite_eq_left ⟨hτ, hm, hΛ⟩]
  have hm1 : (q : ℝ) - 1 < m - 1 := by linarith
  let Λ_sym : selfAdjoint.submodule ℝ (Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) :=
    ⟨Λ, hΛ.isHermitian⟩
  have hΛ_neg : (blockSubmatrix j Λ).PosDef :=
    posDef_blockSubmatrix j (S := Λ_sym) hΛ
  exact isProbabilityMeasure_normalInverseWishartMeasure (coordsNegJ j μ₀) hτ hm1 hΛ_neg

end PriorDefinitions

section DensityIdentities

private lemma scalarGaussianPDFReal_eq_multivariate (m v α : ℝ) :
    scalarGaussianPDFReal m v α =
      if 0 < v then
        multivariateGaussianPDFReal
          (WithLp.toLp 2 (fun _ : Fin 1 ↦ m))
          (Matrix.of fun _ _ : Fin 1 ↦ v)
          (WithLp.toLp 2 (fun _ : Fin 1 ↦ α))
      else 0 := by
  rw [scalarGaussianPDFReal]
  split_ifs with hv
  · rw [multivariateGaussianPDFReal_def]
    dsimp only
    have hdet : (Matrix.of fun _ _ : Fin 1 ↦ v).det = v := by
      rw [Matrix.det_fin_one, Matrix.of_apply]
    have hinv : (Matrix.of fun _ _ : Fin 1 ↦ v)⁻¹ = Matrix.of fun _ _ : Fin 1 ↦ v⁻¹ := by
      ext i j
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      simp [Ring.inverse_eq_inv']
    have hquad :
        ⟪(WithLp.toLp 2 (fun _ : Fin 1 ↦ α) : EuclideanSpace ℝ (Fin 1)) -
            WithLp.toLp 2 (fun _ : Fin 1 ↦ m),
          ((Matrix.of fun _ _ : Fin 1 ↦ v)⁻¹).toEuclideanLin
            ((WithLp.toLp 2 (fun _ : Fin 1 ↦ α) : EuclideanSpace ℝ (Fin 1)) -
              WithLp.toLp 2 (fun _ : Fin 1 ↦ m))⟫ =
          (α - m) ^ 2 / v := by
      rw [hinv, EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, Matrix.toLpLin_apply, Matrix.mulVec, div_eq_mul_inv]
      ring
    rw [hdet, hquad]
    simp only [Fintype.card_fin, Nat.cast_one, neg_div]
    congr 1
    · rw [← Real.mul_rpow (by positivity) hv.le]
    · congr 1
      ring
  · rfl

theorem scalarGaussian_eq_withDensity (m : ℝ) {v : ℝ} (hv : 0 < v) :
    scalarGaussian m v =
      volume.withDensity (fun α ↦ ENNReal.ofReal (scalarGaussianPDFReal m v α)) := by
  let V₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ v
  have hV₁ : V₁.PosDef := by
    have hV_eq : V₁ = v • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j
      simp [V₁, Fin.eq_zero i, Fin.eq_zero j]
    rw [hV_eq]
    exact Matrix.PosDef.one.smul hv
  let e : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have h_toLp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)) volume volume :=
    PiLp.volume_preserving_toLp (Fin 1)
  have he_mp : MeasurePreserving e volume volume :=
    (volume_preserving_funUnique (Fin 1) ℝ).comp h_toLp.symm
  have he_symm : ∀ α : ℝ, e.symm α = WithLp.toLp 2 (fun _ : Fin 1 ↦ α) := fun _ ↦ rfl
  have hproj : Measurable (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
    (measurable_pi_apply 0).comp (WithLp.measurable_ofLp 2 _)
  rw [scalarGaussian, multivariateGaussian_eq_withDensity hV₁]
  ext s hs
  rw [Measure.map_apply hproj hs, withDensity_apply _ (hproj hs),
    withDensity_apply _ hs, ← lintegral_indicator (hproj hs), ← lintegral_indicator hs,
    ← he_mp.symm.lintegral_comp_emb e.symm.measurableEmbedding]
  refine lintegral_congr fun α ↦ ?_
  by_cases hα : α ∈ s
  · have hmem' : e.symm α ∈ (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) ⁻¹' s := hα
    rw [indicator_of_mem hmem', indicator_of_mem hα,
      multivariateGaussianPDF_def, he_symm]
    dsimp only [V₁]
    rw [scalarGaussianPDFReal_eq_multivariate, ite_eq_left hv]
  · have hmem' : e.symm α ∉ (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) ⁻¹' s := hα
    rw [indicator_of_notMem hmem', indicator_of_notMem hα]

theorem scalarGaussianPDFReal_nonneg (m v α : ℝ) : 0 ≤ scalarGaussianPDFReal m v α := by
  rw [scalarGaussianPDFReal]
  split_ifs with hv
  · exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le
  · exact le_rfl

theorem measurable_scalarGaussianPDFReal (m v : ℝ) : Measurable (scalarGaussianPDFReal m v) := by
  unfold scalarGaussianPDFReal
  split_ifs with hv
  · fun_prop
  · exact measurable_const

private lemma smul_matrix_inv {n : ℕ} {r : ℝ} (hr : r ≠ 0) (M : Matrix (Fin n) (Fin n) ℝ) :
    (r • M)⁻¹ = r⁻¹ • M⁻¹ := by
  by_cases hM : IsUnit M.det
  · apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hr, one_smul,
      Matrix.mul_nonsing_inv M hM]
  · have hdet : ¬ IsUnit (r • M).det := by
      rw [Matrix.det_smul, Fintype.card_fin]
      exact fun hu ↦ hM (isUnit_of_mul_isUnit_right hu)
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hdet,
      Matrix.nonsing_inv_apply_not_isUnit _ hM, smul_zero]

private lemma smul_toEuclideanLin {n : ℕ} (r : ℝ) (M : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    (r • M).toEuclideanLin v = r • M.toEuclideanLin v := by
  ext i
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]

/-- **Pointwise density factorization** (Section 3, Eq. 5–7, L123–141):
for every regression parameter $\theta_j = (\alpha_j, \beta_j, \sigma_j)$ and marginal
parameter $\theta_{-j} = (\mu_{-j}, \Sigma_{-j})$,
$$p_{\mathrm{NIW}}(\phi_j^{-1}(\theta_j, \theta_{-j}))\,|\Sigma_{-j}|
= p(\theta_j)\,p(\theta_{-j}).$$ -/
theorem niw_pdf_block_factorization {q : ℕ} (j : Fin (q + 1))
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) (τ m : ℝ)
    (Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)
    (θ_j : RegressionParam q) (θ_neg : MarginalParam q) :
    normalInverseWishartPDFReal μ₀ τ m Λ (blockReparamInv j (θ_j, θ_neg)) *
        |(θ_neg.2 : Matrix (Fin q) (Fin q) ℝ).det| =
      conditionalRegressionPriorPDFReal j μ₀ τ m Λ θ_j *
        marginalNIWPriorPDFReal j μ₀ τ m Λ θ_neg := by
  classical
  let α := θ_j.1
  let β := θ_j.2.1
  let σ := θ_j.2.2
  let μ_neg := θ_neg.1
  let S_neg := θ_neg.2
  let S_neg_mat : Matrix (Fin q) (Fin q) ℝ := S_neg
  let θ := blockReparamInv j (θ_j, θ_neg)
  by_cases hcond : 0 < τ ∧ (q : ℝ) < m ∧ Λ.PosDef ∧ 0 < σ ∧ S_neg_mat.PosDef
  · obtain ⟨hτ, hm, hΛ, hσ, hS_neg⟩ := hcond
    have hm_q1 : ((q + 1 : ℕ) : ℝ) - 1 < m := by push_cast; linarith
    have hm_q : (q : ℝ) - 1 < m - 1 := by linarith
    have hm_half : 0 < m / 2 := by linarith
    let Λ_sym : selfAdjoint.submodule ℝ (Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) :=
      ⟨Λ, hΛ.isHermitian⟩
    obtain ⟨hΛ_neg, hlam⟩ :=
      (posDef_iff_blockSubmatrix_and_schurScalar_pos j Λ_sym).mp hΛ
    have hlam_half : 0 < schurScalar j Λ / 2 := by linarith
    have hS_pos : (θ.2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ).PosDef :=
      posDef_blockReparamInv j (θ_j, θ_neg) hσ hS_neg
    have hreparam : blockReparam j θ = (θ_j, θ_neg) :=
      blockReparam_blockReparamInv j (θ_j, θ_neg) hS_neg
    have hα_eq : regressionIntercept j θ.1 (θ.2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) = α := by
      have h1 := congr_arg (fun p ↦ p.1.1) hreparam
      simpa [blockReparam_def, thetaJ_def] using h1
    have hβ_eq : regressionSlope j (θ.2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) = β := by
      have h1 := congr_arg (fun p ↦ p.1.2.1) hreparam
      simpa [blockReparam_def, thetaJ_def] using h1
    have hσ_eq : schurScalar j (θ.2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) = σ := by
      have h1 := congr_arg (fun p ↦ p.1.2.2) hreparam
      simpa [blockReparam_def, thetaJ_def] using h1
    have hμ_neg_eq : coordsNegJ j θ.1 = μ_neg := by
      have h1 := congr_arg (fun p ↦ p.2.1) hreparam
      simpa [blockReparam_def, thetaNegJ_def] using h1
    have hS_neg_eq : blockSubmatrix j (θ.2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) = S_neg_mat := by
      have h1 := congr_arg (fun p ↦ (p.2.2 : Matrix (Fin q) (Fin q) ℝ)) hreparam
      simpa [blockReparam_def, thetaNegJ_def, coe_blockSymmSubmatrix] using h1
    have hS_det_pos : 0 < (θ.2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ).det := hS_pos.det_pos
    have hS_neg_det_pos : 0 < S_neg_mat.det := hS_neg.det_pos
    have hΛ_det_pos : 0 < Λ.det := hΛ.det_pos
    have hΛ_neg_det_pos : 0 < (blockSubmatrix j Λ).det := hΛ_neg.det_pos
    have hS_det : (θ.2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ).det = σ * S_neg_mat.det := by
      rw [det_eq_schurScalar_mul_det_blockSubmatrix j hS_pos, hσ_eq, hS_neg_eq]
    have hΛ_det : Λ.det = schurScalar j Λ * (blockSubmatrix j Λ).det :=
      det_eq_schurScalar_mul_det_blockSubmatrix j (S := Λ_sym) hΛ
    have hmvg_lhs : (τ⁻¹ • (θ.2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)).PosDef :=
      hS_pos.smul (inv_pos.mpr hτ)
    have hmvg_neg : (τ⁻¹ • S_neg_mat).PosDef := hS_neg.smul (inv_pos.mpr hτ)
    have hmvg_β : (σ • (blockSubmatrix j Λ)⁻¹).PosDef := hΛ_neg.inv.smul hσ
    rw [normalInverseWishartPDFReal_of_posDef μ₀ hτ hm_q1 hΛ hS_pos,
      inverseWishartPDFReal_of_posDef m Λ hS_pos,
      multivariateGaussianPDFReal_def,
      abs_of_pos hS_neg_det_pos,
      conditionalRegressionPriorPDFReal,
      ite_eq_left ⟨hτ, hm, hΛ, hσ⟩,
      marginalNIWPriorPDFReal,
      ite_eq_left ⟨hτ, hm, hΛ, hS_neg⟩,
      normalInverseWishartPDFReal_of_posDef (coordsNegJ j μ₀) hτ hm_q hΛ_neg hS_neg,
      inverseGammaPDFReal_of_pos hm_half hlam_half hσ,
      multivariateGaussianPDFReal_def,
      scalarGaussianPDFReal, ite_eq_left (mul_pos (inv_pos.mpr hτ) hσ),
      inverseWishartPDFReal_of_posDef (m - 1) (blockSubmatrix j Λ) hS_neg,
      multivariateGaussianPDFReal_def]
    have htr_decomp :
        Matrix.trace (Λ * (θ.2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)⁻¹) =
          Matrix.trace (blockSubmatrix j Λ * S_neg_mat⁻¹) +
            schurScalar j Λ * σ⁻¹ +
            σ⁻¹ * ⟪β - regressionSlope j Λ,
              (blockSubmatrix j Λ).toEuclideanLin (β - regressionSlope j Λ)⟫ := by
      have htr := trace_mul_inv_block_decomp j hS_pos Λ_sym hΛ_neg
      dsimp only at htr
      rw [hβ_eq, hσ_eq, hS_neg_eq] at htr
      exact htr
    have hquad_decomp :
        ⟪θ.1 - μ₀, (θ.2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)⁻¹.toEuclideanLin (θ.1 - μ₀)⟫ =
          ⟪μ_neg - coordsNegJ j μ₀, S_neg_mat⁻¹.toEuclideanLin (μ_neg - coordsNegJ j μ₀)⟫ +
            σ⁻¹ * (α + ⟪β, coordsNegJ j μ₀⟫ - coordJ j μ₀) ^ 2 := by
      have hq := gaussianQuadForm_block_decomp j θ.1 μ₀ hS_pos
      dsimp only at hq
      rw [hα_eq, hβ_eq, hσ_eq, hμ_neg_eq, hS_neg_eq] at hq
      exact hq
    have hexp_lhs :
        Real.exp (-Matrix.trace (Λ * (θ.2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)⁻¹) / 2) *
          Real.exp (-⟪θ.1 - μ₀,
            (τ⁻¹ • (θ.2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ))⁻¹.toEuclideanLin
              (θ.1 - μ₀)⟫ / 2) =
        Real.exp (-(schurScalar j Λ / 2) / σ) *
          Real.exp (-⟪β - regressionSlope j Λ,
            (σ • (blockSubmatrix j Λ)⁻¹)⁻¹.toEuclideanLin (β - regressionSlope j Λ)⟫ / 2) *
          Real.exp (-(α - (coordJ j μ₀ - ⟪β, coordsNegJ j μ₀⟫)) ^ 2 / (2 * (τ⁻¹ * σ))) *
          (Real.exp (-Matrix.trace (blockSubmatrix j Λ * S_neg_mat⁻¹) / 2) *
            Real.exp (-⟪μ_neg - coordsNegJ j μ₀,
              (τ⁻¹ • S_neg_mat)⁻¹.toEuclideanLin (μ_neg - coordsNegJ j μ₀)⟫ / 2)) := by
      simp_rw [← Real.exp_add]
      congr 1
      have hinv_smul1 :
          (τ⁻¹ • (θ.2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ))⁻¹ =
            τ • (θ.2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)⁻¹ := by
        rw [smul_matrix_inv (inv_ne_zero hτ.ne'), inv_inv]
      have hinv_smul2 : (τ⁻¹ • S_neg_mat)⁻¹ = τ • S_neg_mat⁻¹ := by
        rw [smul_matrix_inv (inv_ne_zero hτ.ne'), inv_inv]
      have hinv_smul3 : (σ • (blockSubmatrix j Λ)⁻¹)⁻¹ = σ⁻¹ • blockSubmatrix j Λ := by
        rw [smul_matrix_inv hσ.ne',
          Matrix.nonsing_inv_nonsing_inv _ hΛ_neg_det_pos.ne'.isUnit]
      rw [hinv_smul1, hinv_smul2, hinv_smul3]
      simp only [smul_toEuclideanLin, real_inner_smul_right]
      rw [htr_decomp, hquad_decomp]
      field_simp [hσ.ne', hτ.ne']
      ring
    have hgamma :
        multivariateGamma (q + 1) (m / 2) =
          Real.pi ^ ((q : ℝ) / 2) * Real.Gamma (m / 2) * multivariateGamma q ((m - 1) / 2) := by
      have h1q : q + 1 = 1 + q := Nat.add_comm q 1
      rw [h1q, multivariateGamma_add 1 q (m / 2), multivariateGamma_one]
      simp only [Nat.cast_one, one_mul]
      congr 2
      ring
    have hgamma_pos : 0 < multivariateGamma q ((m - 1) / 2) := by
      apply multivariateGamma_pos
      linarith
    have hG_pos : 0 < Real.Gamma (m / 2) := Real.Gamma_pos_of_pos hm_half
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hdet_lhs1 :
        (τ⁻¹ • (θ.2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)).det =
          (τ⁻¹) ^ (q + 1) * (σ * S_neg_mat.det) := by
      rw [Matrix.det_smul, Fintype.card_fin, hS_det]
    have hdet_rhs1 :
        (σ • (blockSubmatrix j Λ)⁻¹).det = σ ^ q * (blockSubmatrix j Λ).det⁻¹ := by
      rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    have hdet_rhs2 :
        (τ⁻¹ • S_neg_mat).det = (τ⁻¹) ^ q * S_neg_mat.det := by
      rw [Matrix.det_smul, Fintype.card_fin]
    rw [hS_det, hΛ_det, hdet_lhs1, hdet_rhs1, hdet_rhs2, hgamma]
    have hscalar_eq :
        ((schurScalar j Λ * (blockSubmatrix j Λ).det) ^ (m / 2) *
            (σ * S_neg_mat.det) ^ (-((m + ↑(q + 1) + 1) / 2)) /
          ((2 : ℝ) ^ (m * ↑(q + 1) / 2) *
            (Real.pi ^ ((q : ℝ) / 2) * Real.Gamma (m / 2) * multivariateGamma q ((m - 1) / 2))) *
          ((2 * Real.pi) ^ (-((q + 1 : ℕ) : ℝ) / 2) *
            ((τ⁻¹) ^ (q + 1) * (σ * S_neg_mat.det)) ^ (-(1 : ℝ) / 2))) *
          S_neg_mat.det =
        (schurScalar j Λ / 2) ^ (m / 2) / Real.Gamma (m / 2) * σ ^ (-m / 2 - 1) *
          ((2 * Real.pi) ^ (-(q : ℝ) / 2) * (σ ^ q * (blockSubmatrix j Λ).det⁻¹) ^ (-(1 : ℝ) / 2)) *
          ((2 * Real.pi * (τ⁻¹ * σ)) ^ (-(1 / 2 : ℝ))) *
          ((blockSubmatrix j Λ).det ^ ((m - 1) / 2) *
              S_neg_mat.det ^ (-((m - 1 + (q : ℝ) + 1) / 2)) /
            ((2 : ℝ) ^ ((m - 1) * (q : ℝ) / 2) * multivariateGamma q ((m - 1) / 2)) *
            ((2 * Real.pi) ^ (-(q : ℝ) / 2) * ((τ⁻¹) ^ q * S_neg_mat.det) ^ (-(1 : ℝ) / 2))) := by
      have hp1 : (schurScalar j Λ * (blockSubmatrix j Λ).det) ^ (m / 2) =
          schurScalar j Λ ^ (m / 2) * (blockSubmatrix j Λ).det ^ (m / 2) :=
        Real.mul_rpow hlam.le hΛ_neg_det_pos.le
      have hp2 : (σ * S_neg_mat.det) ^ (-((m + ↑(q + 1) + 1) / 2)) =
          σ ^ (-((m + ↑(q + 1) + 1) / 2)) * S_neg_mat.det ^ (-((m + ↑(q + 1) + 1) / 2)) :=
        Real.mul_rpow hσ.le hS_neg_det_pos.le
      have hp3 : ((τ⁻¹) ^ (q + 1) * (σ * S_neg_mat.det)) ^ (-(1 : ℝ) / 2) =
          ((τ⁻¹) ^ (q + 1)) ^ (-(1 : ℝ) / 2) *
            (σ ^ (-(1 : ℝ) / 2) * S_neg_mat.det ^ (-(1 : ℝ) / 2)) := by
        rw [Real.mul_rpow (pow_nonneg (a := τ⁻¹) (inv_nonneg.mpr hτ.le) (q + 1))
            (mul_pos hσ hS_neg_det_pos).le,
          Real.mul_rpow hσ.le hS_neg_det_pos.le]
      have hp4 : (schurScalar j Λ / 2) ^ (m / 2) =
          schurScalar j Λ ^ (m / 2) / (2 : ℝ) ^ (m / 2) :=
        Real.div_rpow (x := schurScalar j Λ) (y := 2) (z := m / 2) hlam.le (by norm_num)
      have hp5 : (σ ^ q * (blockSubmatrix j Λ).det⁻¹) ^ (-(1 : ℝ) / 2) =
          (σ ^ q) ^ (-(1 : ℝ) / 2) * ((blockSubmatrix j Λ).det⁻¹) ^ (-(1 : ℝ) / 2) :=
        Real.mul_rpow (pow_nonneg hσ.le q) (inv_nonneg.mpr hΛ_neg_det_pos.le)
      have hp6 : (2 * Real.pi * (τ⁻¹ * σ)) ^ (-(1 / 2 : ℝ)) =
          (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * ((τ⁻¹) ^ (-(1 / 2 : ℝ)) * σ ^ (-(1 / 2 : ℝ))) := by
        rw [Real.mul_rpow (by positivity) (mul_pos (inv_pos.mpr hτ) hσ).le,
          Real.mul_rpow (inv_nonneg.mpr hτ.le) hσ.le]
      have hp7 : ((τ⁻¹) ^ q * S_neg_mat.det) ^ (-(1 : ℝ) / 2) =
          ((τ⁻¹) ^ q) ^ (-(1 : ℝ) / 2) * S_neg_mat.det ^ (-(1 : ℝ) / 2) :=
        Real.mul_rpow (pow_nonneg (a := τ⁻¹) (inv_nonneg.mpr hτ.le) q) hS_neg_det_pos.le
      rw [hp1, hp2, hp3, hp4, hp5, hp6, hp7]
      have hσ_pow1 :
          σ ^ (-((m + ↑(q + 1) + 1) / 2)) * σ ^ (-(1 : ℝ) / 2) =
            σ ^ (-m / 2 - 1) * (σ ^ q) ^ (-(1 : ℝ) / 2) * σ ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_natCast σ q, ← Real.rpow_mul hσ.le,
          ← Real.rpow_add hσ, ← Real.rpow_add hσ, ← Real.rpow_add hσ]
        congr 1; push_cast; ring
      have hS_pow1 :
          S_neg_mat.det ^ (-((m + ↑(q + 1) + 1) / 2)) * S_neg_mat.det ^ (-(1 : ℝ) / 2) *
              S_neg_mat.det =
            S_neg_mat.det ^ (-((m - 1 + (q : ℝ) + 1) / 2)) * S_neg_mat.det ^ (-(1 : ℝ) / 2) := by
        have hS1 : S_neg_mat.det = S_neg_mat.det ^ (1 : ℝ) := (Real.rpow_one _).symm
        conv_lhs =>
          rw [← Real.rpow_add hS_neg_det_pos]
          rhs
          rw [hS1]
        rw [← Real.rpow_add hS_neg_det_pos, ← Real.rpow_add hS_neg_det_pos]
        congr 1; push_cast; ring
      have hΛ_pow1 :
          (blockSubmatrix j Λ).det ^ (m / 2) =
            ((blockSubmatrix j Λ).det⁻¹) ^ (-(1 : ℝ) / 2) *
              (blockSubmatrix j Λ).det ^ ((m - 1) / 2) := by
        rw [Real.inv_rpow hΛ_neg_det_pos.le, ← Real.rpow_neg hΛ_neg_det_pos.le,
          ← Real.rpow_add hΛ_neg_det_pos]
        congr 1; ring
      have hτ_pow1 :
          ((τ⁻¹) ^ (q + 1)) ^ (-(1 : ℝ) / 2) =
            (τ⁻¹) ^ (-(1 / 2 : ℝ)) * ((τ⁻¹) ^ q) ^ (-(1 : ℝ) / 2) := by
        have hτi : 0 < τ⁻¹ := inv_pos.mpr hτ
        rw [← Real.rpow_natCast τ⁻¹ (q + 1), ← Real.rpow_natCast τ⁻¹ q,
          ← Real.rpow_mul hτi.le, ← Real.rpow_mul hτi.le, ← Real.rpow_add hτi]
        congr 1; push_cast; ring
      have h2pi_pow :
          (2 * Real.pi) ^ (-((q + 1 : ℕ) : ℝ) / 2) /
              ((2 : ℝ) ^ (m * ↑(q + 1) / 2) * Real.pi ^ ((q : ℝ) / 2)) =
            ((2 : ℝ) ^ (m / 2))⁻¹ * (2 * Real.pi) ^ (-(q : ℝ) / 2) *
              (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * ((2 : ℝ) ^ ((m - 1) * (q : ℝ) / 2))⁻¹ *
              (2 * Real.pi) ^ (-(q : ℝ) / 2) := by
        rw [Real.mul_rpow (by norm_num) hpi_pos.le,
          Real.mul_rpow (by norm_num) hpi_pos.le,
          Real.mul_rpow (by norm_num) hpi_pos.le]
        have h2s :
            (2 : ℝ) ^ (-((q + 1 : ℕ) : ℝ) / 2) / (2 : ℝ) ^ (m * ↑(q + 1) / 2) =
              ((2 : ℝ) ^ (m / 2))⁻¹ * (2 : ℝ) ^ (-(q : ℝ) / 2) *
                (2 : ℝ) ^ (-(1 / 2 : ℝ)) * ((2 : ℝ) ^ ((m - 1) * (q : ℝ) / 2))⁻¹ *
                (2 : ℝ) ^ (-(q : ℝ) / 2) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg (by norm_num), ← Real.rpow_neg (by norm_num),
            ← Real.rpow_neg (by norm_num), ← Real.rpow_add (by norm_num),
            ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num),
            ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
          congr 1; push_cast; ring
        have hpis :
            Real.pi ^ (-((q + 1 : ℕ) : ℝ) / 2) / Real.pi ^ ((q : ℝ) / 2) =
              Real.pi ^ (-(q : ℝ) / 2) * Real.pi ^ (-(1 / 2 : ℝ)) *
                Real.pi ^ (-(q : ℝ) / 2) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg hpi_pos.le, ← Real.rpow_add hpi_pos,
            ← Real.rpow_add hpi_pos, ← Real.rpow_add hpi_pos]
          congr 1; push_cast; ring
        calc (2 : ℝ) ^ (-((q + 1 : ℕ) : ℝ) / 2) * Real.pi ^ (-((q + 1 : ℕ) : ℝ) / 2) /
              ((2 : ℝ) ^ (m * ↑(q + 1) / 2) * Real.pi ^ ((q : ℝ) / 2))
            = ((2 : ℝ) ^ (-((q + 1 : ℕ) : ℝ) / 2) / (2 : ℝ) ^ (m * ↑(q + 1) / 2)) *
                (Real.pi ^ (-((q + 1 : ℕ) : ℝ) / 2) / Real.pi ^ ((q : ℝ) / 2)) := by ring
          _ = _ := by rw [h2s, hpis]; ring
      calc schurScalar j Λ ^ (m / 2) * (blockSubmatrix j Λ).det ^ (m / 2) *
            (σ ^ (-((m + ↑(q + 1) + 1) / 2)) * S_neg_mat.det ^ (-((m + ↑(q + 1) + 1) / 2))) /
          ((2 : ℝ) ^ (m * ↑(q + 1) / 2) *
            (Real.pi ^ ((q : ℝ) / 2) * Real.Gamma (m / 2) * multivariateGamma q ((m - 1) / 2))) *
          ((2 * Real.pi) ^ (-((q + 1 : ℕ) : ℝ) / 2) *
            (((τ⁻¹) ^ (q + 1)) ^ (-(1 : ℝ) / 2) *
              (σ ^ (-(1 : ℝ) / 2) * S_neg_mat.det ^ (-(1 : ℝ) / 2)))) * S_neg_mat.det
          = schurScalar j Λ ^ (m / 2) *
              (Real.Gamma (m / 2))⁻¹ * (multivariateGamma q ((m - 1) / 2))⁻¹ *
              ((2 * Real.pi) ^ (-((q + 1 : ℕ) : ℝ) / 2) /
                ((2 : ℝ) ^ (m * ↑(q + 1) / 2) * Real.pi ^ ((q : ℝ) / 2))) *
              (blockSubmatrix j Λ).det ^ (m / 2) *
              (σ ^ (-((m + ↑(q + 1) + 1) / 2)) * σ ^ (-(1 : ℝ) / 2)) *
              (S_neg_mat.det ^ (-((m + ↑(q + 1) + 1) / 2)) * S_neg_mat.det ^ (-(1 : ℝ) / 2) *
                S_neg_mat.det) *
              ((τ⁻¹) ^ (q + 1)) ^ (-(1 : ℝ) / 2) := by ring
        _ = _ := by
            rw [h2pi_pow, hΛ_pow1, hσ_pow1, hS_pow1, hτ_pow1]
            ring
    simp only [Fintype.card_fin]
    calc (schurScalar j Λ * (blockSubmatrix j Λ).det) ^ (m / 2) *
            (σ * S_neg_mat.det) ^ (-((m + ↑(q + 1) + 1) / 2)) *
            Real.exp (-Matrix.trace (Λ * (θ.2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)⁻¹) / 2) /
          ((2 : ℝ) ^ (m * ↑(q + 1) / 2) *
            (Real.pi ^ ((q : ℝ) / 2) * Real.Gamma (m / 2) * multivariateGamma q ((m - 1) / 2))) *
          ((2 * Real.pi) ^ (-((q + 1 : ℕ) : ℝ) / 2) *
            ((τ⁻¹) ^ (q + 1) * (σ * S_neg_mat.det)) ^ (-(1 : ℝ) / 2) *
            Real.exp (-⟪θ.1 - μ₀,
              (τ⁻¹ • (θ.2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ))⁻¹.toEuclideanLin
                (θ.1 - μ₀)⟫ / 2)) * S_neg_mat.det
        = (((schurScalar j Λ * (blockSubmatrix j Λ).det) ^ (m / 2) *
              (σ * S_neg_mat.det) ^ (-((m + ↑(q + 1) + 1) / 2)) /
            ((2 : ℝ) ^ (m * ↑(q + 1) / 2) *
              (Real.pi ^ ((q : ℝ) / 2) * Real.Gamma (m / 2) *
                multivariateGamma q ((m - 1) / 2))) *
            ((2 * Real.pi) ^ (-((q + 1 : ℕ) : ℝ) / 2) *
              ((τ⁻¹) ^ (q + 1) * (σ * S_neg_mat.det)) ^ (-(1 : ℝ) / 2))) * S_neg_mat.det) *
          (Real.exp (-Matrix.trace (Λ * (θ.2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)⁻¹) / 2) *
            Real.exp (-⟪θ.1 - μ₀,
              (τ⁻¹ • (θ.2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ))⁻¹.toEuclideanLin
                (θ.1 - μ₀)⟫ / 2)) := by ring
      _ = _ := by
          rw [hscalar_eq, hexp_lhs]
          dsimp only [α, β, σ, μ_neg, S_neg, S_neg_mat]
          ring
  · by_cases hS_neg : S_neg_mat.PosDef
    · have hreparam := blockReparam_blockReparamInv j (θ_j, θ_neg) hS_neg
      have hσ_eq : schurScalar j (θ.2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) = σ := by
        have h1 := congr_arg (fun p ↦ p.1.2.2) hreparam
        simpa [blockReparam_def, thetaJ_def] using h1
      by_cases hS_pos : (θ.2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ).PosDef
      · have hsplit := (posDef_iff_blockSubmatrix_and_schurScalar_pos j θ.2).mp hS_pos
        rw [hσ_eq] at hsplit
        have hbad : ¬ (0 < τ ∧ (q : ℝ) < m ∧ Λ.PosDef) :=
          fun h ↦ hcond ⟨h.1, h.2.1, h.2.2, hsplit.2, hS_neg⟩
        have h_niw_zero : normalInverseWishartPDFReal μ₀ τ m Λ θ = 0 := by
          rw [normalInverseWishartPDFReal_def,
            ite_eq_right (fun h ↦ hbad ⟨h.1, by push_cast at h; linarith, h.2.2.1⟩)]
        have h_reg_zero : conditionalRegressionPriorPDFReal j μ₀ τ m Λ θ_j = 0 := by
          rw [conditionalRegressionPriorPDFReal, ite_eq_right (fun h ↦ hbad ⟨h.1, h.2.1, h.2.2.1⟩)]
        rw [h_niw_zero, zero_mul, h_reg_zero, zero_mul]
      · rw [normalInverseWishartPDFReal_of_not_posDef μ₀ τ m Λ hS_pos, zero_mul]
        have hσ_nonpos : ¬ 0 < σ :=
          fun hσp ↦ hS_pos (posDef_blockReparamInv j (θ_j, θ_neg) hσp hS_neg)
        have hfalse : ¬ (0 < τ ∧ (q : ℝ) < m ∧ Λ.PosDef ∧ 0 < σ) := fun h ↦ hσ_nonpos h.2.2.2
        rw [conditionalRegressionPriorPDFReal, ite_eq_right hfalse, zero_mul]
    · have hfalse_m : ¬ (0 < τ ∧ (q : ℝ) < m ∧ Λ.PosDef ∧ S_neg_mat.PosDef) :=
        fun h ↦ hS_neg h.2.2.2
      rw [marginalNIWPriorPDFReal, ite_eq_right hfalse_m, mul_zero]
      have hS_not_pos : ¬ (θ.2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ).PosDef := by
        intro hS_pos
        have hsub_pos := ((posDef_iff_blockSubmatrix_and_schurScalar_pos j θ.2).mp hS_pos).1
        have hsub_eq :
            blockSubmatrix j (θ.2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) = S_neg_mat := by
          dsimp only [θ]
          rw [blockReparamInv_def, ← coe_blockSymmSubmatrix, blockSymmSubmatrix_assembleSymmMatrix]
        rw [hsub_eq] at hsub_pos
        exact hS_neg hsub_pos
      rw [normalInverseWishartPDFReal_of_not_posDef μ₀ τ m Λ hS_not_pos, zero_mul]

theorem conditionalRegressionPriorPDFReal_nonneg {q : ℕ} (j : Fin (q + 1))
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) (τ m : ℝ)
    (Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) (θ_j : RegressionParam q) :
    0 ≤ conditionalRegressionPriorPDFReal j μ₀ τ m Λ θ_j := by
  classical
  rw [conditionalRegressionPriorPDFReal]
  split_ifs with h
  · exact mul_nonneg
      (mul_nonneg (inverseGammaPDFReal_nonneg (m / 2) (schurScalar j Λ / 2) θ_j.2.2)
        (multivariateGaussianPDFReal_nonneg _ _ _))
      (scalarGaussianPDFReal_nonneg _ _ _)
  · exact le_rfl

theorem marginalNIWPriorPDFReal_nonneg {q : ℕ} (j : Fin (q + 1))
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) (τ m : ℝ)
    (Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) (θ_neg : MarginalParam q) :
    0 ≤ marginalNIWPriorPDFReal j μ₀ τ m Λ θ_neg := by
  classical
  rw [marginalNIWPriorPDFReal]
  split_ifs with h
  · exact normalInverseWishartPDFReal_nonneg _ _ _ _ _
  · exact le_rfl

theorem measurable_conditionalRegressionPriorPDFReal {q : ℕ} (j : Fin (q + 1))
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) (τ m : ℝ)
    (Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) :
    Measurable (conditionalRegressionPriorPDFReal j μ₀ τ m Λ) := by
  classical
  by_cases hp : 0 < τ ∧ (q : ℝ) < m ∧ Λ.PosDef
  · have hfun : conditionalRegressionPriorPDFReal j μ₀ τ m Λ = fun θ_j ↦
        if 0 < θ_j.2.2 then
          inverseGammaPDFReal (m / 2) (schurScalar j Λ / 2) θ_j.2.2 *
            multivariateGaussianPDFReal (regressionSlope j Λ)
              (θ_j.2.2 • (blockSubmatrix j Λ)⁻¹) θ_j.2.1 *
            scalarGaussianPDFReal (coordJ j μ₀ - ⟪θ_j.2.1, coordsNegJ j μ₀⟫)
              (τ⁻¹ * θ_j.2.2) θ_j.1
        else 0 := by
      funext θ_j; simp [conditionalRegressionPriorPDFReal, hp]
    rw [hfun]
    refine Measurable.ite (measurableSet_Ioi.preimage (measurable_snd.comp measurable_snd)) ?_
      measurable_const
    have hσ_m : Measurable fun θ_j : RegressionParam q ↦ θ_j.2.2 :=
      measurable_snd.comp measurable_snd
    have hβ_m : Measurable fun θ_j : RegressionParam q ↦ θ_j.2.1 :=
      measurable_fst.comp measurable_snd
    have hα_m : Measurable fun θ_j : RegressionParam q ↦ θ_j.1 := measurable_fst
    let ΛnegInv := (blockSubmatrix j Λ)⁻¹
    have hcov_c : Continuous fun θ_j : RegressionParam q ↦ θ_j.2.2 • ΛnegInv :=
      (continuous_snd.comp continuous_snd).smul continuous_const
    have hinv_m : Measurable fun θ_j : RegressionParam q ↦ (θ_j.2.2 • ΛnegInv)⁻¹ := by
      have heq : (fun θ_j : RegressionParam q ↦ (θ_j.2.2 • ΛnegInv)⁻¹) =
          fun θ_j ↦ (θ_j.2.2 • ΛnegInv).det⁻¹ • (θ_j.2.2 • ΛnegInv).adjugate :=
        funext fun θ_j ↦ by rw [Matrix.inv_def, Ring.inverse_eq_inv']
      rw [heq]
      exact (hcov_c.matrix_det.measurable.inv).smul hcov_c.matrix_adjugate.measurable
    have hdet_m : Measurable fun θ_j : RegressionParam q ↦ (θ_j.2.2 • ΛnegInv).det :=
      hcov_c.matrix_det.measurable
    have hquad_m : Measurable fun θ_j : RegressionParam q ↦
        ⟪θ_j.2.1 - regressionSlope j Λ,
          (θ_j.2.2 • (blockSubmatrix j Λ)⁻¹)⁻¹.toEuclideanLin
            (θ_j.2.1 - regressionSlope j Λ)⟫ := by
      have hdiff : Measurable fun θ_j : RegressionParam q ↦ θ_j.2.1 - regressionSlope j Λ :=
        hβ_m.sub measurable_const
      have hlin : Measurable fun θ_j : RegressionParam q ↦
          (θ_j.2.2 • (blockSubmatrix j Λ)⁻¹)⁻¹.toEuclideanLin (θ_j.2.1 - regressionSlope j Λ) := by
        refine (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun i ↦ ?_)
        change Measurable fun θ_j : RegressionParam q ↦
            ∑ k : Fin q,
              (θ_j.2.2 • (blockSubmatrix j Λ)⁻¹)⁻¹ i k * (θ_j.2.1 - regressionSlope j Λ).ofLp k
        refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
        exact ((measurable_pi_apply k).comp ((measurable_pi_apply i).comp hinv_m)).mul
          ((measurable_pi_apply k).comp ((WithLp.measurable_ofLp 2 _).comp hdiff))
      exact continuous_inner.measurable.comp (hdiff.prodMk hlin)
    have hmvg_m : Measurable fun θ_j : RegressionParam q ↦
        multivariateGaussianPDFReal (regressionSlope j Λ)
          (θ_j.2.2 • (blockSubmatrix j Λ)⁻¹) θ_j.2.1 := by
      simp only [multivariateGaussianPDFReal_def]
      exact (measurable_const.mul (hdet_m.pow_const (-(1 : ℝ) / 2))).mul
        (Real.measurable_exp.comp (hquad_m.neg.div_const 2))
    have hmean_m : Measurable fun θ_j : RegressionParam q ↦
        coordJ j μ₀ - ⟪θ_j.2.1, coordsNegJ j μ₀⟫ := by
      exact measurable_const.sub (continuous_inner.measurable.comp (hβ_m.prodMk measurable_const))
    have hvar_m : Measurable fun θ_j : RegressionParam q ↦ τ⁻¹ * θ_j.2.2 :=
      measurable_const.mul hσ_m
    have hsg_m : Measurable fun θ_j : RegressionParam q ↦
        scalarGaussianPDFReal (coordJ j μ₀ - ⟪θ_j.2.1, coordsNegJ j μ₀⟫)
          (τ⁻¹ * θ_j.2.2) θ_j.1 := by
      unfold scalarGaussianPDFReal
      refine Measurable.ite (measurableSet_Ioi.preimage hvar_m) ?_ measurable_const
      exact ((measurable_const.mul hvar_m).pow_const (-(1 / 2 : ℝ))).mul
        (Real.measurable_exp.comp
          (((hα_m.sub hmean_m).pow_const 2).neg.div (measurable_const.mul hvar_m)))
    exact (((measurable_inverseGammaPDFReal (m / 2) (schurScalar j Λ / 2)).comp hσ_m).mul
      hmvg_m).mul hsg_m
  · have hfun : conditionalRegressionPriorPDFReal j μ₀ τ m Λ = 0 := by
      funext θ_j
      rw [conditionalRegressionPriorPDFReal, ite_eq_right (fun h ↦ hp ⟨h.1, h.2.1, h.2.2.1⟩)]
      rfl
    rw [hfun]; exact measurable_const

theorem measurable_marginalNIWPriorPDFReal {q : ℕ} (j : Fin (q + 1))
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) (τ m : ℝ)
    (Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) :
    Measurable (marginalNIWPriorPDFReal j μ₀ τ m Λ) := by
  classical
  by_cases hp : 0 < τ ∧ (q : ℝ) < m ∧ Λ.PosDef
  · have hfun : marginalNIWPriorPDFReal j μ₀ τ m Λ = fun θ_neg ↦
        if (θ_neg.2 : Matrix (Fin q) (Fin q) ℝ).PosDef then
          normalInverseWishartPDFReal (coordsNegJ j μ₀) τ (m - 1) (blockSubmatrix j Λ) θ_neg
        else 0 := by
      funext θ_neg; simp [marginalNIWPriorPDFReal, hp]
    rw [hfun]
    exact Measurable.ite ((measurableSet_posDefMatrix q).preimage measurable_snd)
      (measurable_normalInverseWishartPDFReal _ _ _ _) measurable_const
  · have hfun : marginalNIWPriorPDFReal j μ₀ τ m Λ = 0 := by
      funext θ_neg
      rw [marginalNIWPriorPDFReal, ite_eq_right (fun h ↦ hp ⟨h.1, h.2.1, h.2.2.1⟩)]
      rfl
    rw [hfun]; exact measurable_const

/-- Density presentation of `conditionalRegressionPriorMeasure` against product Lebesgue measure on
`RegressionParam q`. -/
theorem conditionalRegressionPriorMeasure_eq_withDensity {q : ℕ} (j : Fin (q + 1))
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) {τ m : ℝ} (hτ : 0 < τ) (hm : (q : ℝ) < m)
    {Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hΛ : Λ.PosDef) :
    conditionalRegressionPriorMeasure j μ₀ τ m Λ =
      (volume.prod (volume.prod volume)).withDensity
        (fun θ_j ↦ ENNReal.ofReal (conditionalRegressionPriorPDFReal j μ₀ τ m Λ θ_j)) := by
  classical
  let Λ_sym : selfAdjoint.submodule ℝ (Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) :=
    ⟨Λ, hΛ.isHermitian⟩
  obtain ⟨hΛ_neg, hlam⟩ :=
    (posDef_iff_blockSubmatrix_and_schurScalar_pos j Λ_sym).mp hΛ
  have hm_half : 0 < m / 2 := by linarith
  have hlam_half : 0 < schurScalar j Λ / 2 := by linarith
  have : IsProbabilityMeasure (conditionalRegressionSigmaMeasure j m Λ) :=
    isProbabilityMeasure_inverseGammaMeasure hm_half hlam_half
  rw [conditionalRegressionPriorMeasure, ite_eq_left ⟨hτ, hm, hΛ⟩]
  let swapFn : (ℝ × EuclideanSpace ℝ (Fin q)) × ℝ → RegressionParam q :=
    fun ((σ, β), α) ↦ (α, (β, σ))
  have hswap_meas : Measurable swapFn :=
    measurable_snd.prodMk (measurable_fst.snd.prodMk measurable_fst.fst)
  ext A hA
  rw [Measure.map_apply hswap_meas hA,
    Measure.compProd_apply (hswap_meas hA),
    withDensity_apply _ hA, ← lintegral_indicator hA]
  have hσ_pos : ∀ᵐ σ ∂conditionalRegressionSigmaMeasure j m Λ, 0 < σ :=
    ae_pos_inverseGammaMeasure (m / 2) (schurScalar j Λ / 2)
  have hp_pos :
      ∀ᵐ p : ℝ × EuclideanSpace ℝ (Fin q)
        ∂(conditionalRegressionSigmaMeasure j m Λ ⊗ₘ conditionalRegressionBetaKernel j Λ),
        0 < p.1 := by
    rw [ae_iff]
    have hset : {p : ℝ × EuclideanSpace ℝ (Fin q) | ¬ 0 < p.1} =
        Set.Iic (0 : ℝ) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin q))) := by
      ext p; simp [not_lt]
    have hmeas : MeasurableSet
        (Set.Iic (0 : ℝ) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin q)))) :=
      measurableSet_Iic.prod MeasurableSet.univ
    rw [hset, Measure.compProd_apply hmeas]
    have hzero : ∀ᵐ σ ∂conditionalRegressionSigmaMeasure j m Λ,
        conditionalRegressionBetaKernel j Λ σ
          (Prod.mk σ ⁻¹' (Set.Iic (0 : ℝ) ×ˢ Set.univ)) = 0 := by
      filter_upwards [hσ_pos] with σ hσ
      have hpre :
          Prod.mk σ ⁻¹' (Set.Iic (0 : ℝ) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin q)))) = ∅ := by
        ext β; simp [not_le.mpr hσ]
      rw [hpre, measure_empty]
    rw [lintegral_congr_ae hzero, lintegral_zero]
  let pdfα : (ℝ × EuclideanSpace ℝ (Fin q)) × ℝ → ℝ≥0∞ := fun q ↦
    ENNReal.ofReal (scalarGaussianPDFReal (coordJ j μ₀ - ⟪q.1.2, coordsNegJ j μ₀⟫)
      (τ⁻¹ * q.1.1) q.2)
  have hpdfα_meas : Measurable pdfα := by
    have hσ_m : Measurable fun x : (ℝ × EuclideanSpace ℝ (Fin q)) × ℝ ↦ x.1.1 :=
      measurable_fst.comp measurable_fst
    have hβ_m : Measurable fun x : (ℝ × EuclideanSpace ℝ (Fin q)) × ℝ ↦ x.1.2 :=
      measurable_snd.comp measurable_fst
    have hα_m : Measurable fun x : (ℝ × EuclideanSpace ℝ (Fin q)) × ℝ ↦ x.2 :=
      measurable_snd
    have hm_m : Measurable fun x : (ℝ × EuclideanSpace ℝ (Fin q)) × ℝ ↦
        coordJ j μ₀ - ⟪x.1.2, coordsNegJ j μ₀⟫ :=
      measurable_const.sub (continuous_inner.measurable.comp (hβ_m.prodMk measurable_const))
    have hv_m : Measurable fun x : (ℝ × EuclideanSpace ℝ (Fin q)) × ℝ ↦ τ⁻¹ * x.1.1 :=
      measurable_const.mul hσ_m
    have hreal : Measurable fun x : (ℝ × EuclideanSpace ℝ (Fin q)) × ℝ ↦
        scalarGaussianPDFReal (coordJ j μ₀ - ⟪x.1.2, coordsNegJ j μ₀⟫) (τ⁻¹ * x.1.1) x.2 := by
      unfold scalarGaussianPDFReal
      refine Measurable.ite (measurableSet_Ioi.preimage hv_m) ?_ measurable_const
      exact ((measurable_const.mul hv_m).pow_const (-(1 / 2 : ℝ))).mul
        (Real.measurable_exp.comp
          (((hα_m.sub hm_m).pow_const 2).neg.div (measurable_const.mul hv_m)))
    exact hreal.ennreal_ofReal
  let G : ℝ × EuclideanSpace ℝ (Fin q) → ℝ≥0∞ := fun p ↦
    ∫⁻ α, pdfα (p, α) * A.indicator 1 (α, (p.2, p.1)) ∂volume
  have hG_meas : Measurable G := by
    have hunc : Measurable fun x : (ℝ × EuclideanSpace ℝ (Fin q)) × ℝ ↦
        pdfα x * (swapFn ⁻¹' A).indicator 1 x :=
      hpdfα_meas.mul (measurable_const.indicator (hswap_meas hA))
    have heq : G = fun p ↦ ∫⁻ α, pdfα (p, α) * (swapFn ⁻¹' A).indicator 1 (p, α) ∂volume := by
      funext p
      refine lintegral_congr fun α ↦ ?_
      by_cases hmem : (α, (p.2, p.1)) ∈ A
      · have hmem' : (p, α) ∈ swapFn ⁻¹' A := hmem
        simp [indicator_of_mem hmem, indicator_of_mem hmem', swapFn]
      · have hmem' : (p, α) ∉ swapFn ⁻¹' A := hmem
        simp [indicator_of_notMem hmem, indicator_of_notMem hmem', swapFn]
    rw [heq]
    exact hunc.lintegral_prod_right'
  have hinner_α :
      ∀ᵐ p ∂(conditionalRegressionSigmaMeasure j m Λ ⊗ₘ conditionalRegressionBetaKernel j Λ),
        conditionalRegressionAlphaKernel j μ₀ τ p (Prod.mk p ⁻¹' (swapFn ⁻¹' A)) = G p := by
    filter_upwards [hp_pos] with p hp
    have hv : 0 < τ⁻¹ * p.1 := mul_pos (inv_pos.mpr hτ) hp
    change scalarGaussian _ _ _ = _
    rw [scalarGaussian_eq_withDensity _ hv,
      withDensity_apply _ (measurable_prodMk_left (hswap_meas hA)),
      ← lintegral_indicator (measurable_prodMk_left (hswap_meas hA))]
    refine lintegral_congr fun α ↦ ?_
    by_cases hmem : (α, (p.2, p.1)) ∈ A
    · have hmem' : α ∈ Prod.mk p ⁻¹' (swapFn ⁻¹' A) := hmem
      simp [pdfα, indicator_of_mem hmem, indicator_of_mem hmem', mul_comm]
    · have hmem' : α ∉ Prod.mk p ⁻¹' (swapFn ⁻¹' A) := hmem
      simp [indicator_of_notMem hmem, indicator_of_notMem hmem']
  rw [lintegral_congr_ae hinner_α, Measure.lintegral_compProd hG_meas]
  have hinner_β : ∀ᵐ σ ∂conditionalRegressionSigmaMeasure j m Λ,
      (∫⁻ β, G (σ, β) ∂conditionalRegressionBetaKernel j Λ σ) =
        ∫⁻ β, multivariateGaussianPDF (regressionSlope j Λ)
          (σ • (blockSubmatrix j Λ)⁻¹) β * G (σ, β) ∂volume := by
    filter_upwards [hσ_pos] with σ hσ
    change ∫⁻ β, G (σ, β)
        ∂multivariateGaussian (regressionSlope j Λ) (σ • (blockSubmatrix j Λ)⁻¹) = _
    have hcov_pos : (σ • (blockSubmatrix j Λ)⁻¹).PosDef := by
      dsimp only [Λ_sym] at hΛ_neg
      exact hΛ_neg.inv.smul hσ
    rw [multivariateGaussian_eq_withDensity hcov_pos (regressionSlope j Λ)]
    change ∫⁻ β, (G ∘ Prod.mk σ) β ∂(volume.withDensity _) = _
    rw [lintegral_withDensity_eq_lintegral_mul₀
        (measurable_multivariateGaussianPDF _ _).aemeasurable
        (hG_meas.comp measurable_prodMk_left).aemeasurable]
    rfl
  rw [lintegral_congr_ae hinner_β]
  change ∫⁻ σ, (∫⁻ β, multivariateGaussianPDF (regressionSlope j Λ)
        (σ • (blockSubmatrix j Λ)⁻¹) β * G (σ, β) ∂volume)
      ∂inverseGammaMeasure (m / 2) (schurScalar j Λ / 2) = _
  have hβ_meas : Measurable fun σ : ℝ ↦
      ∫⁻ β, multivariateGaussianPDF (regressionSlope j Λ)
        (σ • (blockSubmatrix j Λ)⁻¹) β * G (σ, β) ∂volume := by
    let ΛnegInv := (blockSubmatrix j Λ)⁻¹
    have hcov_c : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin q) ↦ p.1 • ΛnegInv :=
      continuous_fst.smul continuous_const
    have hinv_m : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin q) ↦ (p.1 • ΛnegInv)⁻¹ := by
      have heq : (fun p : ℝ × EuclideanSpace ℝ (Fin q) ↦ (p.1 • ΛnegInv)⁻¹) =
          fun p ↦ (p.1 • ΛnegInv).det⁻¹ • (p.1 • ΛnegInv).adjugate :=
        funext fun p ↦ by rw [Matrix.inv_def, Ring.inverse_eq_inv']
      rw [heq]
      exact (hcov_c.matrix_det.measurable.inv).smul hcov_c.matrix_adjugate.measurable
    have hdet_m : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin q) ↦ (p.1 • ΛnegInv).det :=
      hcov_c.matrix_det.measurable
    have hquad_m : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin q) ↦
        ⟪p.2 - regressionSlope j Λ,
          (p.1 • (blockSubmatrix j Λ)⁻¹)⁻¹.toEuclideanLin (p.2 - regressionSlope j Λ)⟫ := by
      have hdiff : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin q) ↦
          p.2 - regressionSlope j Λ := measurable_snd.sub measurable_const
      have hlin : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin q) ↦
          (p.1 • (blockSubmatrix j Λ)⁻¹)⁻¹.toEuclideanLin (p.2 - regressionSlope j Λ) := by
        refine (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun i ↦ ?_)
        change Measurable fun p : ℝ × EuclideanSpace ℝ (Fin q) ↦
            ∑ k : Fin q,
              (p.1 • (blockSubmatrix j Λ)⁻¹)⁻¹ i k * (p.2 - regressionSlope j Λ).ofLp k
        refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
        exact ((measurable_pi_apply k).comp ((measurable_pi_apply i).comp hinv_m)).mul
          ((measurable_pi_apply k).comp ((WithLp.measurable_ofLp 2 _).comp hdiff))
      exact continuous_inner.measurable.comp (hdiff.prodMk hlin)
    have hmvg_real : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin q) ↦
        multivariateGaussianPDFReal (regressionSlope j Λ)
          (p.1 • (blockSubmatrix j Λ)⁻¹) p.2 := by
      simp only [multivariateGaussianPDFReal_def]
      exact (measurable_const.mul (hdet_m.pow_const (-(1 : ℝ) / 2))).mul
        (Real.measurable_exp.comp (hquad_m.neg.div_const 2))
    have hmvg_enn : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin q) ↦
        multivariateGaussianPDF (regressionSlope j Λ)
          (p.1 • (blockSubmatrix j Λ)⁻¹) p.2 := by
      have heq : (fun p : ℝ × EuclideanSpace ℝ (Fin q) ↦
            multivariateGaussianPDF (regressionSlope j Λ)
              (p.1 • (blockSubmatrix j Λ)⁻¹) p.2) =
          fun p ↦ ENNReal.ofReal (multivariateGaussianPDFReal (regressionSlope j Λ)
            (p.1 • (blockSubmatrix j Λ)⁻¹) p.2) :=
        funext fun p ↦ congr_fun (multivariateGaussianPDF_def _ _) p.2
      rw [heq]
      exact hmvg_real.ennreal_ofReal
    exact (hmvg_enn.mul hG_meas).lintegral_prod_right'
  rw [inverseGammaMeasure_eq_withDensity,
    lintegral_withDensity_eq_lintegral_mul₀ (measurable_inverseGammaPDF _ _).aemeasurable
      hβ_meas.aemeasurable]
  simp only [Pi.mul_apply]
  let F : RegressionParam q → ℝ≥0∞ := fun θ_j ↦
    A.indicator (fun θ_j ↦ ENNReal.ofReal (conditionalRegressionPriorPDFReal j μ₀ τ m Λ θ_j)) θ_j
  have hF_meas : Measurable F :=
    (measurable_conditionalRegressionPriorPDFReal j μ₀ τ m Λ).ennreal_ofReal.indicator hA
  have houter_eq : ∀ σ : ℝ,
      inverseGammaPDF (m / 2) (schurScalar j Λ / 2) σ *
          ∫⁻ β, multivariateGaussianPDF (regressionSlope j Λ)
            (σ • (blockSubmatrix j Λ)⁻¹) β * G (σ, β) ∂volume =
        ∫⁻ β, ∫⁻ α, F (α, (β, σ)) ∂volume ∂volume := fun σ ↦ by
    by_cases hσ : 0 < σ
    · have hmg_meas : Measurable fun β : EuclideanSpace ℝ (Fin q) ↦
          multivariateGaussianPDF (regressionSlope j Λ) (σ • (blockSubmatrix j Λ)⁻¹) β *
            G (σ, β) :=
        (measurable_multivariateGaussianPDF _ _).mul (hG_meas.comp measurable_prodMk_left)
      rw [← lintegral_const_mul _ hmg_meas]
      refine lintegral_congr fun β ↦ ?_
      have hα_meas : Measurable fun α : ℝ ↦
          pdfα ((σ, β), α) * A.indicator 1 (α, (β, σ)) :=
        (hpdfα_meas.comp measurable_prodMk_left).mul
          (measurable_const.indicator
            ((measurable_id.prodMk (measurable_const.prodMk measurable_const)) hA))
      rw [← mul_assoc, ← lintegral_const_mul _ hα_meas]
      refine lintegral_congr fun α ↦ ?_
      rw [inverseGammaPDF_eq_ofReal, multivariateGaussianPDF_def]
      dsimp only [F, pdfα]
      rw [← mul_assoc,
        ← ENNReal.ofReal_mul (inverseGammaPDFReal_nonneg (m / 2) (schurScalar j Λ / 2) σ),
        ← ENNReal.ofReal_mul
          (mul_nonneg (inverseGammaPDFReal_nonneg (m / 2) (schurScalar j Λ / 2) σ)
            (multivariateGaussianPDFReal_nonneg _ _ _))]
      by_cases hmem : (α, (β, σ)) ∈ A
      · simp only [indicator_of_mem hmem, conditionalRegressionPriorPDFReal, hτ, hm, hΛ, hσ,
          and_self, ↓reduceIte, Pi.one_apply, mul_one]
      · simp [indicator_of_notMem hmem]
    · have hσ_le : σ ≤ 0 := not_lt.mp hσ
      rw [inverseGammaPDF_of_nonpos hσ_le, zero_mul]
      have hzero_F : ∀ (β : EuclideanSpace ℝ (Fin q)) (α : ℝ), F (α, (β, σ)) = 0 := fun β α ↦ by
        dsimp only [F]
        by_cases hmem : (α, (β, σ)) ∈ A
        · rw [indicator_of_mem hmem, conditionalRegressionPriorPDFReal,
            ite_eq_right (fun h ↦ hσ h.2.2.2), ENNReal.ofReal_zero]
        · rw [indicator_of_notMem hmem]
      simp_rw [hzero_F, lintegral_zero]
  simp_rw [houter_eq]
  have hprod_1 : ∀ σ : ℝ,
      (∫⁻ β, ∫⁻ α, F (α, (β, σ)) ∂volume ∂volume) =
        ∫⁻ α, ∫⁻ β, F (α, (β, σ)) ∂volume ∂volume := fun σ ↦ by
    have hF_σ : Measurable fun p : EuclideanSpace ℝ (Fin q) × ℝ ↦ F (p.2, (p.1, σ)) :=
      hF_meas.comp (measurable_snd.prodMk (measurable_fst.prodMk measurable_const))
    exact lintegral_lintegral_swap hF_σ.aemeasurable
  simp_rw [hprod_1]
  have hF_α_meas : Measurable fun p : ℝ × ℝ ↦
      ∫⁻ β : EuclideanSpace ℝ (Fin q), F (p.2, (β, p.1)) ∂volume := by
    have hunc : Measurable fun q : (ℝ × ℝ) × EuclideanSpace ℝ (Fin q) ↦
        F (q.1.2, (q.2, q.1.1)) :=
      hF_meas.comp
        ((measurable_snd.comp measurable_fst).prodMk
          (measurable_snd.prodMk (measurable_fst.comp measurable_fst)))
    exact hunc.lintegral_prod_right'
  have hprod_2 :
      (∫⁻ σ, ∫⁻ α, (∫⁻ β, F (α, (β, σ)) ∂volume) ∂volume) =
        ∫⁻ α, ∫⁻ σ, (∫⁻ β, F (α, (β, σ)) ∂volume) ∂volume := by
    have hunc : Measurable fun q : ℝ × ℝ ↦ ∫⁻ β, F (q.2, (β, q.1)) ∂volume := hF_α_meas
    exact lintegral_lintegral_swap hunc.aemeasurable
  rw [hprod_2]
  have hprod_3 :
      (∫⁻ α, ∫⁻ σ, (∫⁻ β, F (α, (β, σ)) ∂volume) ∂volume) =
        ∫⁻ α, ∫⁻ β, ∫⁻ σ, F (α, (β, σ)) ∂volume ∂volume := by
    refine lintegral_congr fun α ↦ ?_
    have hunc : Measurable fun q : ℝ × EuclideanSpace ℝ (Fin q) ↦ F (α, (q.2, q.1)) :=
      hF_meas.comp (measurable_const.prodMk (measurable_snd.prodMk measurable_fst))
    exact lintegral_lintegral_swap hunc.aemeasurable
  rw [hprod_3]
  have hinner_eq : ∀ α : ℝ,
      (∫⁻ β : EuclideanSpace ℝ (Fin q), ∫⁻ σ : ℝ, F (α, (β, σ)) ∂volume ∂volume) =
        ∫⁻ p : EuclideanSpace ℝ (Fin q) × ℝ, F (α, p) ∂(volume.prod volume) := fun α ↦ by
    have hF_p : Measurable fun p : EuclideanSpace ℝ (Fin q) × ℝ ↦ F (α, p) :=
      hF_meas.comp measurable_prodMk_left
    exact (lintegral_prod _ hF_p.aemeasurable).symm
  simp_rw [hinner_eq]
  exact (lintegral_prod F hF_meas.aemeasurable).symm

/-- Density presentation of `marginalNIWPriorMeasure` against `volume.prod (symmetricLebesgue q)`
on `MarginalParam q`. -/
theorem marginalNIWPriorMeasure_eq_withDensity {q : ℕ} (j : Fin (q + 1))
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) {τ m : ℝ} (hτ : 0 < τ) (hm : (q : ℝ) < m)
    {Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hΛ : Λ.PosDef) :
    marginalNIWPriorMeasure j μ₀ τ m Λ =
      (volume.prod (symmetricLebesgue q)).withDensity
        (fun θ_neg ↦ ENNReal.ofReal (marginalNIWPriorPDFReal j μ₀ τ m Λ θ_neg)) := by
  classical
  rw [marginalNIWPriorMeasure, ite_eq_left ⟨hτ, hm, hΛ⟩]
  have hm1 : (q : ℝ) - 1 < m - 1 := by linarith
  let Λ_sym : selfAdjoint.submodule ℝ (Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) :=
    ⟨Λ, hΛ.isHermitian⟩
  have hΛ_neg : (blockSubmatrix j Λ).PosDef :=
    posDef_blockSubmatrix j (S := Λ_sym) hΛ
  rw [normalInverseWishartMeasure_eq_withDensity (coordsNegJ j μ₀) hτ hm1 hΛ_neg]
  congr 1
  funext θ_neg
  by_cases hS : (θ_neg.2 : Matrix (Fin q) (Fin q) ℝ).PosDef
  · rw [normalInverseWishartPDF_def, marginalNIWPriorPDFReal, ite_eq_left ⟨hτ, hm, hΛ, hS⟩]
  · rw [normalInverseWishartPDF_def, normalInverseWishartPDFReal_of_not_posDef _ _ _ _ hS,
      marginalNIWPriorPDFReal, ite_eq_right (fun h ↦ hS h.2.2.2)]

end DensityIdentities

end Papers.arxiv_2208_12930
