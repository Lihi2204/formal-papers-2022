module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Edinburgh, Ari Ercole, Stephen J.
   Eglen, "Bayesian model selection for multilevel models using integrated likelihoods",
   arXiv:2207.02144 (v3), https://arxiv.org/abs/2207.02144. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Pi
public import Papers.arxiv_2207_02144.LinearModel

/-!
# General Multilevel Linear Model Integrated Likelihood

Formalizes Section 2.1 (`eq:mm2`) and Section 2.5 (`eq:mm2_sol`) of Edinburgh, Ercole, and
Eglen (`arXiv:2207.02144v3`): the general multilevel Gaussian linear model with group-varying
covariates $z_{ij}$ and random effects $\eta_j \sim \mathcal{N}(0, \Sigma_\eta(\nu))$, the
two-stage matrix completion of squares (first integrating out $\eta_j$ per group, then
integrating out population coefficients $\beta$ via the Schur-complement posterior precision
$\hat{\Sigma}^{-1}$), and the closed-form log integrated likelihood (`eq:mm2_sol`).

## Main declarations

* `Papers.arxiv_2207_02144.genMMLikelihood`,
  `Papers.arxiv_2207_02144.genMMIntegratedLikelihood`: observation likelihood and doubly
  marginalized integrated likelihood for the general multilevel linear model (`eq:mm2`).
* `Papers.arxiv_2207_02144.genMMGroupPostPrecision`,
  `Papers.arxiv_2207_02144.genMMGroupPostCov`,
  `Papers.arxiv_2207_02144.genMMGroupPostMean`,
  `Papers.arxiv_2207_02144.genMMPostPrecision`,
  `Papers.arxiv_2207_02144.genMMPostCov`,
  `Papers.arxiv_2207_02144.genMMPostMean`: group-level and population-level posterior precision,
  covariance, and mean parameters (Section 2.5, lines 222–225).
* `Papers.arxiv_2207_02144.posDef_genMMGroupPostPrecision`,
  `Papers.arxiv_2207_02144.genMM_group_quad_complete`,
  `Papers.arxiv_2207_02144.genMM_group_integral`: Stage 1 group-level matrix completion of
  squares and multivariate Gaussian marginalization over $\eta_j$.
* `Papers.arxiv_2207_02144.posDef_genMMPostPrecision`,
  `Papers.arxiv_2207_02144.genMM_beta_quad_complete`: Stage 2 Schur-complement positive
  definiteness and population completion of squares in $\beta$.
* `Papers.arxiv_2207_02144.genMMClosedFormIntegratedLikelihood`,
  `Papers.arxiv_2207_02144.genMMClosedFormLogIntegratedLikelihood`,
  `Papers.arxiv_2207_02144.genMMIntegratedLikelihood_eq_closedForm`,
  `Papers.arxiv_2207_02144.log_genMMIntegratedLikelihood_eq_closedForm`: closed-form integrated
  likelihood and log integrated likelihood (`eq:mm2_sol`).

## Source correspondence

* `main.tex` (`arXiv:2207.02144v3`): Section 2.1 (,
  lines 82–88) and Section 2.5 (, lines 184–233).

## Formalization Notes

None for Section 2.1 (`eq:mm2`) and Section 2.5.
-/

public section

open MeasureTheory ProbabilityTheory Real TauCeti.Probability
open scoped RealInnerProductSpace

namespace Papers.arxiv_2207_02144

section GeneralMultilevelDefs

/-- **General Multilevel Linear Model Likelihood** (`eq:mm2`, line 84):
$p(\mathcal{D} \mid \mathcal{M}, \beta, \eta, \sigma^2_y) =
\prod_{i \in \Omega} (2\pi\sigma^2_y)^{-1/2}
\exp(-(y_i - \langle \beta, x_i\rangle - \langle \eta_{g(i)}, z_i\rangle)^2 / (2\sigma^2_y))$. -/
noncomputable def genMMLikelihood {Ω γ κ ι : Type*} [Fintype Ω] [Fintype κ] [Fintype ι]
    (x : Ω → EuclideanSpace ℝ κ) (y : Ω → ℝ) (z : Ω → EuclideanSpace ℝ ι)
    (g : Ω → γ) (β : EuclideanSpace ℝ κ) (η : γ → EuclideanSpace ℝ ι) (σ2_y : ℝ) : ℝ :=
  ∏ i : Ω, (Real.sqrt (2 * Real.pi * σ2_y))⁻¹ *
    Real.exp (-(y i - ⟪β, x i⟫ - ⟪η (g i), z i⟫) ^ 2 / (2 * σ2_y))

/-- Definitional equation for `genMMLikelihood`. -/
theorem genMMLikelihood_def {Ω γ κ ι : Type*} [Fintype Ω] [Fintype κ] [Fintype ι]
    (x : Ω → EuclideanSpace ℝ κ) (y : Ω → ℝ) (z : Ω → EuclideanSpace ℝ ι)
    (g : Ω → γ) (β : EuclideanSpace ℝ κ) (η : γ → EuclideanSpace ℝ ι) (σ2_y : ℝ) :
    genMMLikelihood x y z g β η σ2_y =
      ∏ i : Ω, (Real.sqrt (2 * Real.pi * σ2_y))⁻¹ *
        Real.exp (-(y i - ⟪β, x i⟫ - ⟪η (g i), z i⟫) ^ 2 / (2 * σ2_y)) := by rfl

/-- Product-factorized form of `genMMLikelihood` for `0 < σ2_y` (Section 2.5, line 194). -/
theorem genMMLikelihood_eq_rpow_mul_exp {Ω γ κ ι : Type*} [Fintype Ω] [Fintype κ] [Fintype ι]
    (x : Ω → EuclideanSpace ℝ κ) (y : Ω → ℝ) (z : Ω → EuclideanSpace ℝ ι)
    (g : Ω → γ) (β : EuclideanSpace ℝ κ) (η : γ → EuclideanSpace ℝ ι)
    {σ2_y : ℝ} (hσ2 : 0 < σ2_y) :
    genMMLikelihood x y z g β η σ2_y =
      (2 * Real.pi * σ2_y) ^ (-(Fintype.card Ω : ℝ) / 2) *
        Real.exp (-((∑ i : Ω, (y i - ⟪β, x i⟫ - ⟪η (g i), z i⟫) ^ 2) / (2 * σ2_y))) := by
  rw [genMMLikelihood_def, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    ← Real.exp_sum]
  have h1 : ((Real.sqrt (2 * Real.pi * σ2_y))⁻¹) ^ Fintype.card Ω =
      (2 * Real.pi * σ2_y) ^ (-(Fintype.card Ω : ℝ) / 2) := by
    rw [inv_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity), ← Real.rpow_neg (by positivity)]
    congr 1; ring
  have h2 : (∑ i : Ω, -(y i - ⟪β, x i⟫ - ⟪η (g i), z i⟫) ^ 2 / (2 * σ2_y)) =
      -((∑ i : Ω, (y i - ⟪β, x i⟫ - ⟪η (g i), z i⟫) ^ 2) / (2 * σ2_y)) := by
    simp only [neg_div, Finset.sum_neg_distrib, ← Finset.sum_div]
  rw [h1, h2]

/-- **Integrated Likelihood for the General Multilevel Linear Model** (Section 2.5, line 189):
integrating $p(\mathcal{D} \mid \mathcal{M}, \beta, \eta, \sigma^2_y)$ over
$\eta_j \sim \mathcal{N}(0, \Sigma_\eta)$ and $\beta \sim \mathcal{N}(\mu, \Sigma)$. -/
noncomputable def genMMIntegratedLikelihood {Ω γ κ ι : Type*}
    [Fintype Ω] [Fintype γ] [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (x : Ω → EuclideanSpace ℝ κ) (y : Ω → ℝ) (z : Ω → EuclideanSpace ℝ ι)
    (g : Ω → γ) (μ : EuclideanSpace ℝ κ) (cov : Matrix κ κ ℝ)
    (cov_η : Matrix ι ι ℝ) (σ2_y : ℝ) : ℝ :=
  ∫ β : EuclideanSpace ℝ κ,
    (∫ η : γ → EuclideanSpace ℝ ι,
      genMMLikelihood x y z g β η σ2_y *
        ∏ j : γ, multivariateGaussianPDFReal 0 cov_η (η j)) *
      multivariateGaussianPDFReal μ cov β

/-- Definitional equation for `genMMIntegratedLikelihood`. -/
theorem genMMIntegratedLikelihood_def {Ω γ κ ι : Type*}
    [Fintype Ω] [Fintype γ] [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (x : Ω → EuclideanSpace ℝ κ) (y : Ω → ℝ) (z : Ω → EuclideanSpace ℝ ι)
    (g : Ω → γ) (μ : EuclideanSpace ℝ κ) (cov : Matrix κ κ ℝ)
    (cov_η : Matrix ι ι ℝ) (σ2_y : ℝ) :
    genMMIntegratedLikelihood x y z g μ cov cov_η σ2_y =
      ∫ β : EuclideanSpace ℝ κ,
        (∫ η : γ → EuclideanSpace ℝ ι,
          genMMLikelihood x y z g β η σ2_y *
            ∏ j : γ, multivariateGaussianPDFReal 0 cov_η (η j)) *
          multivariateGaussianPDFReal μ cov β := by rfl

/-- **Group-Level Posterior Precision Matrix** $\hat{\Sigma}^{-1}_{\eta,j}(\sigma^2_y, \nu) =
\Sigma_\eta^{-1} + (\sigma^2_y)^{-1} \sum_{i : g(i)=j} z_i z_i^T$ (Section 2.5, line 222). -/
noncomputable def genMMGroupPostPrecision {Ω γ ι : Type*}
    [Fintype Ω] [DecidableEq γ] [Fintype ι] [DecidableEq ι]
    (z : Ω → EuclideanSpace ℝ ι) (g : Ω → γ)
    (cov_η : Matrix ι ι ℝ) (σ2_y : ℝ) (j : γ) : Matrix ι ι ℝ :=
  cov_η⁻¹ + σ2_y⁻¹ • ∑ i ∈ Finset.univ.filter (fun i ↦ g i = j),
    Matrix.vecMulVec (z i).ofLp (z i).ofLp

/-- Definitional equation for `genMMGroupPostPrecision`. -/
theorem genMMGroupPostPrecision_def {Ω γ ι : Type*}
    [Fintype Ω] [DecidableEq γ] [Fintype ι] [DecidableEq ι]
    (z : Ω → EuclideanSpace ℝ ι) (g : Ω → γ)
    (cov_η : Matrix ι ι ℝ) (σ2_y : ℝ) (j : γ) :
    genMMGroupPostPrecision z g cov_η σ2_y j =
      cov_η⁻¹ + σ2_y⁻¹ • ∑ i ∈ Finset.univ.filter (fun i ↦ g i = j),
        Matrix.vecMulVec (z i).ofLp (z i).ofLp := by rfl

/-- **Group-Level Posterior Covariance Matrix** $\hat{\Sigma}_{\eta,j} =
(\hat{\Sigma}^{-1}_{\eta,j})^{-1}$ (Section 2.5, line 222). -/
noncomputable def genMMGroupPostCov {Ω γ ι : Type*}
    [Fintype Ω] [DecidableEq γ] [Fintype ι] [DecidableEq ι]
    (z : Ω → EuclideanSpace ℝ ι) (g : Ω → γ)
    (cov_η : Matrix ι ι ℝ) (σ2_y : ℝ) (j : γ) : Matrix ι ι ℝ :=
  (genMMGroupPostPrecision z g cov_η σ2_y j)⁻¹

/-- Definitional equation for `genMMGroupPostCov`. -/
theorem genMMGroupPostCov_def {Ω γ ι : Type*}
    [Fintype Ω] [DecidableEq γ] [Fintype ι] [DecidableEq ι]
    (z : Ω → EuclideanSpace ℝ ι) (g : Ω → γ)
    (cov_η : Matrix ι ι ℝ) (σ2_y : ℝ) (j : γ) :
    genMMGroupPostCov z g cov_η σ2_y j =
      (genMMGroupPostPrecision z g cov_η σ2_y j)⁻¹ := by rfl

/-- **Group-Level Posterior Mean** $\hat{\mu}_{\eta,j}(\beta) =
\hat{\Sigma}_{\eta,j}\left((\sigma^2_y)^{-1} \sum_{i : g(i)=j} (y_i - \langle \beta, x_i\rangle)
z_i\right)$ (Section 2.5, line 222). -/
noncomputable def genMMGroupPostMean {Ω γ κ ι : Type*}
    [Fintype Ω] [DecidableEq γ] [Fintype κ] [Fintype ι] [DecidableEq ι]
    (x : Ω → EuclideanSpace ℝ κ) (y : Ω → ℝ) (z : Ω → EuclideanSpace ℝ ι)
    (g : Ω → γ) (cov_η : Matrix ι ι ℝ) (σ2_y : ℝ)
    (β : EuclideanSpace ℝ κ) (j : γ) : EuclideanSpace ℝ ι :=
  (genMMGroupPostCov z g cov_η σ2_y j).toEuclideanLin
    (σ2_y⁻¹ • ∑ i ∈ Finset.univ.filter (fun i ↦ g i = j), (y i - ⟪β, x i⟫) • z i)

/-- Definitional equation for `genMMGroupPostMean`. -/
theorem genMMGroupPostMean_def {Ω γ κ ι : Type*}
    [Fintype Ω] [DecidableEq γ] [Fintype κ] [Fintype ι] [DecidableEq ι]
    (x : Ω → EuclideanSpace ℝ κ) (y : Ω → ℝ) (z : Ω → EuclideanSpace ℝ ι)
    (g : Ω → γ) (cov_η : Matrix ι ι ℝ) (σ2_y : ℝ)
    (β : EuclideanSpace ℝ κ) (j : γ) :
    genMMGroupPostMean x y z g cov_η σ2_y β j =
      (genMMGroupPostCov z g cov_η σ2_y j).toEuclideanLin
        (σ2_y⁻¹ • ∑ i ∈ Finset.univ.filter (fun i ↦ g i = j),
          (y i - ⟪β, x i⟫) • z i) := by rfl

/-- **Population Posterior Precision Matrix** $\hat{\Sigma}^{-1}(\sigma^2_y, \nu) =
\Sigma^{-1} + (\sigma^2_y)^{-1}\sum_{i \in \Omega} x_i x_i^T -
(\sigma^2_y)^{-2}\sum_{j \in \gamma} (\sum_{i : g(i)=j} x_i z_i^T)\hat{\Sigma}_{\eta,j}
(\sum_{k : g(k)=j} z_k x_k^T)$ (Section 2.5, line 223). -/
noncomputable def genMMPostPrecision {Ω γ κ ι : Type*}
    [Fintype Ω] [Fintype γ] [DecidableEq γ] [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι]
    (x : Ω → EuclideanSpace ℝ κ) (z : Ω → EuclideanSpace ℝ ι)
    (g : Ω → γ) (cov : Matrix κ κ ℝ) (cov_η : Matrix ι ι ℝ) (σ2_y : ℝ) : Matrix κ κ ℝ :=
  cov⁻¹ + σ2_y⁻¹ • ∑ i : Ω, Matrix.vecMulVec (x i).ofLp (x i).ofLp -
    (σ2_y ^ 2)⁻¹ • ∑ j : γ,
      (∑ i ∈ Finset.univ.filter (fun i ↦ g i = j), Matrix.vecMulVec (x i).ofLp (z i).ofLp) *
      genMMGroupPostCov z g cov_η σ2_y j *
      (∑ k ∈ Finset.univ.filter (fun k ↦ g k = j), Matrix.vecMulVec (z k).ofLp (x k).ofLp)

/-- Definitional equation for `genMMPostPrecision`. -/
theorem genMMPostPrecision_def {Ω γ κ ι : Type*}
    [Fintype Ω] [Fintype γ] [DecidableEq γ] [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι]
    (x : Ω → EuclideanSpace ℝ κ) (z : Ω → EuclideanSpace ℝ ι)
    (g : Ω → γ) (cov : Matrix κ κ ℝ) (cov_η : Matrix ι ι ℝ) (σ2_y : ℝ) :
    genMMPostPrecision x z g cov cov_η σ2_y =
      cov⁻¹ + σ2_y⁻¹ • ∑ i : Ω, Matrix.vecMulVec (x i).ofLp (x i).ofLp -
        (σ2_y ^ 2)⁻¹ • ∑ j : γ,
          (∑ i ∈ Finset.univ.filter (fun i ↦ g i = j),
            Matrix.vecMulVec (x i).ofLp (z i).ofLp) *
          genMMGroupPostCov z g cov_η σ2_y j *
          (∑ k ∈ Finset.univ.filter (fun k ↦ g k = j),
            Matrix.vecMulVec (z k).ofLp (x k).ofLp) := by rfl

/-- **Population Posterior Covariance Matrix** $\hat{\Sigma}(\sigma^2_y, \nu) =
(\hat{\Sigma}^{-1}(\sigma^2_y, \nu))^{-1}$ (Section 2.5, line 224). -/
noncomputable def genMMPostCov {Ω γ κ ι : Type*}
    [Fintype Ω] [Fintype γ] [DecidableEq γ] [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι]
    (x : Ω → EuclideanSpace ℝ κ) (z : Ω → EuclideanSpace ℝ ι)
    (g : Ω → γ) (cov : Matrix κ κ ℝ) (cov_η : Matrix ι ι ℝ) (σ2_y : ℝ) : Matrix κ κ ℝ :=
  (genMMPostPrecision x z g cov cov_η σ2_y)⁻¹

/-- Definitional equation for `genMMPostCov`. -/
theorem genMMPostCov_def {Ω γ κ ι : Type*}
    [Fintype Ω] [Fintype γ] [DecidableEq γ] [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι]
    (x : Ω → EuclideanSpace ℝ κ) (z : Ω → EuclideanSpace ℝ ι)
    (g : Ω → γ) (cov : Matrix κ κ ℝ) (cov_η : Matrix ι ι ℝ) (σ2_y : ℝ) :
    genMMPostCov x z g cov cov_η σ2_y =
      (genMMPostPrecision x z g cov cov_η σ2_y)⁻¹ := by rfl

/-- **Population Posterior Mean Vector** $\hat{\mu}(\sigma^2_y, \nu)$ (Section 2.5, line 224). -/
noncomputable def genMMPostMean {Ω γ κ ι : Type*}
    [Fintype Ω] [Fintype γ] [DecidableEq γ] [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι]
    (x : Ω → EuclideanSpace ℝ κ) (y : Ω → ℝ) (z : Ω → EuclideanSpace ℝ ι)
    (g : Ω → γ) (μ : EuclideanSpace ℝ κ) (cov : Matrix κ κ ℝ)
    (cov_η : Matrix ι ι ℝ) (σ2_y : ℝ) : EuclideanSpace ℝ κ :=
  (genMMPostCov x z g cov cov_η σ2_y).toEuclideanLin
    (cov⁻¹.toEuclideanLin μ + σ2_y⁻¹ • ∑ i : Ω, y i • x i -
      (σ2_y ^ 2)⁻¹ • ∑ j : γ,
        (∑ i ∈ Finset.univ.filter (fun i ↦ g i = j),
          Matrix.vecMulVec (x i).ofLp (z i).ofLp).toEuclideanLin
            ((genMMGroupPostCov z g cov_η σ2_y j).toEuclideanLin
              (∑ k ∈ Finset.univ.filter (fun k ↦ g k = j), y k • z k)))

/-- Definitional equation for `genMMPostMean`. -/
theorem genMMPostMean_def {Ω γ κ ι : Type*}
    [Fintype Ω] [Fintype γ] [DecidableEq γ] [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι]
    (x : Ω → EuclideanSpace ℝ κ) (y : Ω → ℝ) (z : Ω → EuclideanSpace ℝ ι)
    (g : Ω → γ) (μ : EuclideanSpace ℝ κ) (cov : Matrix κ κ ℝ)
    (cov_η : Matrix ι ι ℝ) (σ2_y : ℝ) :
    genMMPostMean x y z g μ cov cov_η σ2_y =
      (genMMPostCov x z g cov cov_η σ2_y).toEuclideanLin
        (cov⁻¹.toEuclideanLin μ + σ2_y⁻¹ • ∑ i : Ω, y i • x i -
          (σ2_y ^ 2)⁻¹ • ∑ j : γ,
            (∑ i ∈ Finset.univ.filter (fun i ↦ g i = j),
              Matrix.vecMulVec (x i).ofLp (z i).ofLp).toEuclideanLin
                ((genMMGroupPostCov z g cov_η σ2_y j).toEuclideanLin
                  (∑ k ∈ Finset.univ.filter (fun k ↦ g k = j), y k • z k))) := by rfl

/-- **Closed-Form Integrated Likelihood** (Section 2.5, exponentiated `eq:mm2_sol`). -/
noncomputable def genMMClosedFormIntegratedLikelihood {Ω γ κ ι : Type*}
    [Fintype Ω] [Fintype γ] [DecidableEq γ] [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι]
    (x : Ω → EuclideanSpace ℝ κ) (y : Ω → ℝ) (z : Ω → EuclideanSpace ℝ ι)
    (g : Ω → γ) (μ : EuclideanSpace ℝ κ) (cov : Matrix κ κ ℝ)
    (cov_η : Matrix ι ι ℝ) (σ2_y : ℝ) : ℝ :=
  let S_hat := genMMPostCov x z g cov cov_η σ2_y;
  let S_hat_inv := genMMPostPrecision x z g cov cov_η σ2_y;
  let μ_hat := genMMPostMean x y z g μ cov cov_η σ2_y;
  (S_hat.det ^ ((1 : ℝ) / 2) /
      ((2 * Real.pi * σ2_y) ^ ((Fintype.card Ω : ℝ) / 2) *
        cov.det ^ ((1 : ℝ) / 2) * cov_η.det ^ ((Fintype.card γ : ℝ) / 2) *
        ∏ j : γ, (genMMGroupPostPrecision z g cov_η σ2_y j).det ^ ((1 : ℝ) / 2))) *
    Real.exp (-(1 / 2 : ℝ) *
      (⟪μ, cov⁻¹.toEuclideanLin μ⟫ + σ2_y⁻¹ * (∑ i : Ω, y i ^ 2) -
        (σ2_y ^ 2)⁻¹ * ∑ j : γ,
          ⟪∑ i ∈ Finset.univ.filter (fun i ↦ g i = j), y i • z i,
            (genMMGroupPostCov z g cov_η σ2_y j).toEuclideanLin
              (∑ k ∈ Finset.univ.filter (fun k ↦ g k = j), y k • z k)⟫ -
        ⟪μ_hat, S_hat_inv.toEuclideanLin μ_hat⟫))

/-- Definitional equation for `genMMClosedFormIntegratedLikelihood`. -/
theorem genMMClosedFormIntegratedLikelihood_def {Ω γ κ ι : Type*}
    [Fintype Ω] [Fintype γ] [DecidableEq γ] [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι]
    (x : Ω → EuclideanSpace ℝ κ) (y : Ω → ℝ) (z : Ω → EuclideanSpace ℝ ι)
    (g : Ω → γ) (μ : EuclideanSpace ℝ κ) (cov : Matrix κ κ ℝ)
    (cov_η : Matrix ι ι ℝ) (σ2_y : ℝ) :
    genMMClosedFormIntegratedLikelihood x y z g μ cov cov_η σ2_y =
      ((genMMPostCov x z g cov cov_η σ2_y).det ^ ((1 : ℝ) / 2) /
          ((2 * Real.pi * σ2_y) ^ ((Fintype.card Ω : ℝ) / 2) *
            cov.det ^ ((1 : ℝ) / 2) * cov_η.det ^ ((Fintype.card γ : ℝ) / 2) *
            ∏ j : γ, (genMMGroupPostPrecision z g cov_η σ2_y j).det ^ ((1 : ℝ) / 2))) *
        Real.exp (-(1 / 2 : ℝ) *
          (⟪μ, cov⁻¹.toEuclideanLin μ⟫ + σ2_y⁻¹ * (∑ i : Ω, y i ^ 2) -
            (σ2_y ^ 2)⁻¹ * ∑ j : γ,
              ⟪∑ i ∈ Finset.univ.filter (fun i ↦ g i = j), y i • z i,
                (genMMGroupPostCov z g cov_η σ2_y j).toEuclideanLin
                  (∑ k ∈ Finset.univ.filter (fun k ↦ g k = j), y k • z k)⟫ -
            ⟪genMMPostMean x y z g μ cov cov_η σ2_y,
              (genMMPostPrecision x z g cov cov_η σ2_y).toEuclideanLin
                (genMMPostMean x y z g μ cov cov_η σ2_y)⟫)) := by rfl

/-- **Closed-Form Log Integrated Likelihood** (`eq:mm2_sol`, lines 230–231). -/
noncomputable def genMMClosedFormLogIntegratedLikelihood {Ω γ κ ι : Type*}
    [Fintype Ω] [Fintype γ] [DecidableEq γ] [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι]
    (x : Ω → EuclideanSpace ℝ κ) (y : Ω → ℝ) (z : Ω → EuclideanSpace ℝ ι)
    (g : Ω → γ) (μ : EuclideanSpace ℝ κ) (cov : Matrix κ κ ℝ)
    (cov_η : Matrix ι ι ℝ) (σ2_y : ℝ) : ℝ :=
  let S_hat_inv := genMMPostPrecision x z g cov cov_η σ2_y;
  let μ_hat := genMMPostMean x y z g μ cov cov_η σ2_y;
  -(1 / 2 : ℝ) *
    (Real.log S_hat_inv.det + Real.log cov.det +
      (Fintype.card Ω : ℝ) * Real.log (2 * Real.pi * σ2_y) +
      (Fintype.card γ : ℝ) * Real.log cov_η.det +
      (∑ j : γ, Real.log (genMMGroupPostPrecision z g cov_η σ2_y j).det) +
      ⟪μ, cov⁻¹.toEuclideanLin μ⟫ + σ2_y⁻¹ * (∑ i : Ω, y i ^ 2) -
      (σ2_y ^ 2)⁻¹ * ∑ j : γ,
        ⟪∑ i ∈ Finset.univ.filter (fun i ↦ g i = j), y i • z i,
          (genMMGroupPostCov z g cov_η σ2_y j).toEuclideanLin
            (∑ k ∈ Finset.univ.filter (fun k ↦ g k = j), y k • z k)⟫ -
      ⟪μ_hat, S_hat_inv.toEuclideanLin μ_hat⟫)

/-- Definitional equation for `genMMClosedFormLogIntegratedLikelihood`. -/
theorem genMMClosedFormLogIntegratedLikelihood_def {Ω γ κ ι : Type*}
    [Fintype Ω] [Fintype γ] [DecidableEq γ] [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι]
    (x : Ω → EuclideanSpace ℝ κ) (y : Ω → ℝ) (z : Ω → EuclideanSpace ℝ ι)
    (g : Ω → γ) (μ : EuclideanSpace ℝ κ) (cov : Matrix κ κ ℝ)
    (cov_η : Matrix ι ι ℝ) (σ2_y : ℝ) :
    genMMClosedFormLogIntegratedLikelihood x y z g μ cov cov_η σ2_y =
      -(1 / 2 : ℝ) *
        (Real.log (genMMPostPrecision x z g cov cov_η σ2_y).det + Real.log cov.det +
          (Fintype.card Ω : ℝ) * Real.log (2 * Real.pi * σ2_y) +
          (Fintype.card γ : ℝ) * Real.log cov_η.det +
          (∑ j : γ, Real.log (genMMGroupPostPrecision z g cov_η σ2_y j).det) +
          ⟪μ, cov⁻¹.toEuclideanLin μ⟫ + σ2_y⁻¹ * (∑ i : Ω, y i ^ 2) -
          (σ2_y ^ 2)⁻¹ * ∑ j : γ,
            ⟪∑ i ∈ Finset.univ.filter (fun i ↦ g i = j), y i • z i,
              (genMMGroupPostCov z g cov_η σ2_y j).toEuclideanLin
                (∑ k ∈ Finset.univ.filter (fun k ↦ g k = j), y k • z k)⟫ -
          ⟪genMMPostMean x y z g μ cov cov_η σ2_y,
            (genMMPostPrecision x z g cov cov_η σ2_y).toEuclideanLin
              (genMMPostMean x y z g μ cov cov_η σ2_y)⟫) := by rfl

end GeneralMultilevelDefs

section GeneralMultilevelHelpers

private lemma sum_fiberwise_univ {Ω γ : Type*} [Fintype Ω] [Fintype γ] [DecidableEq γ]
    (g : Ω → γ) (f : Ω → ℝ) :
    ∑ j : γ, ∑ i ∈ Finset.univ.filter (fun i ↦ g i = j), f i = ∑ i : Ω, f i :=
  Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) f

private lemma toEuclideanLin_rect_mul_apply {α β' γ' : Type*}
    [Fintype β'] [DecidableEq β'] [Fintype γ'] [DecidableEq γ']
    (A : Matrix α β' ℝ) (B : Matrix β' γ' ℝ) (v : EuclideanSpace ℝ γ') :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  ext i; simp [Matrix.toEuclideanLin, Matrix.mulVec_mulVec]

private lemma cross_sum_vecMulVec_apply_right {Ω κ ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset Ω) (x : Ω → EuclideanSpace ℝ κ) (z : Ω → EuclideanSpace ℝ ι)
    (v : EuclideanSpace ℝ ι) :
    (∑ i ∈ s, Matrix.vecMulVec (x i).ofLp (z i).ofLp).toEuclideanLin v =
      ∑ i ∈ s, ⟪z i, v⟫ • x i := by
  ext a
  simp only [Matrix.toEuclideanLin, Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec,
    dotProduct, Matrix.sum_apply, Matrix.vecMulVec_apply, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Finset.sum_congr rfl fun b _ ↦ by ring

private lemma cross_sum_vecMulVec_apply_left {Ω κ ι : Type*} [Fintype κ] [DecidableEq κ]
    (s : Finset Ω) (x : Ω → EuclideanSpace ℝ κ) (z : Ω → EuclideanSpace ℝ ι)
    (β : EuclideanSpace ℝ κ) :
    (∑ k ∈ s, Matrix.vecMulVec (z k).ofLp (x k).ofLp).toEuclideanLin β =
      ∑ k ∈ s, ⟪β, x k⟫ • z k := by
  ext b
  simp only [Matrix.toEuclideanLin, Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec,
    dotProduct, Matrix.sum_apply, Matrix.vecMulVec_apply, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  refine Finset.sum_congr rfl fun a _ ↦ by ring

private lemma inner_cross_schur_quad {Ω κ ι : Type*}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (s : Finset Ω) (x : Ω → EuclideanSpace ℝ κ) (z : Ω → EuclideanSpace ℝ ι)
    (C : Matrix ι ι ℝ) (β : EuclideanSpace ℝ κ) :
    ⟪β, ((∑ i ∈ s, Matrix.vecMulVec (x i).ofLp (z i).ofLp) * C *
        (∑ k ∈ s, Matrix.vecMulVec (z k).ofLp (x k).ofLp)).toEuclideanLin β⟫ =
      ⟪∑ i ∈ s, ⟪β, x i⟫ • z i, C.toEuclideanLin (∑ k ∈ s, ⟪β, x k⟫ • z k)⟫ := by
  set B_β := ∑ k ∈ s, ⟪β, x k⟫ • z k
  have hB : (∑ i ∈ s, ⟪x i, β⟫ • z i) = B_β :=
    Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm]
  rw [toEuclideanLin_rect_mul_apply, toEuclideanLin_rect_mul_apply,
    cross_sum_vecMulVec_apply_left, cross_sum_vecMulVec_apply_right, inner_sum, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_smul_right, inner_smul_left, RCLike.conj_to_real, hB,
    real_inner_comm (C.toEuclideanLin B_β) (z i), mul_comm]

private lemma inner_cross_schur_linear {Ω κ ι : Type*}
    [Fintype κ] [Fintype ι] [DecidableEq ι]
    (s : Finset Ω) (x : Ω → EuclideanSpace ℝ κ) (z : Ω → EuclideanSpace ℝ ι)
    {C : Matrix ι ι ℝ} (hC : C.IsHermitian) (w : EuclideanSpace ℝ ι)
    (β : EuclideanSpace ℝ κ) :
    ⟪(∑ i ∈ s, Matrix.vecMulVec (x i).ofLp (z i).ofLp).toEuclideanLin (C.toEuclideanLin w), β⟫ =
      ⟪w, C.toEuclideanLin (∑ k ∈ s, ⟪β, x k⟫ • z k)⟫ := by
  rw [cross_sum_vecMulVec_apply_right, sum_inner]
  have h1 : (∑ i ∈ s, ⟪⟪z i, C.toEuclideanLin w⟫ • x i, β⟫) =
      ⟪∑ i ∈ s, ⟪β, x i⟫ • z i, C.toEuclideanLin w⟫ := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real,
      real_inner_comm (x i) β]
    ring
  rw [h1, inner_toEuclideanLin_symm hC]

private lemma cross_schur_isHermitian {Ω κ ι : Type*} [Fintype ι]
    (s : Finset Ω) (x : Ω → EuclideanSpace ℝ κ) (z : Ω → EuclideanSpace ℝ ι)
    {C : Matrix ι ι ℝ} (hC : C.IsHermitian) :
    ((∑ i ∈ s, Matrix.vecMulVec (x i).ofLp (z i).ofLp) * C *
      (∑ k ∈ s, Matrix.vecMulVec (z k).ofLp (x k).ofLp)).IsHermitian := by
  set A := ∑ i ∈ s, Matrix.vecMulVec (x i).ofLp (z i).ofLp
  set B := ∑ k ∈ s, Matrix.vecMulVec (z k).ofLp (x k).ofLp
  have hBA : B.conjTranspose = A := by
    ext a b
    simp [A, B, Matrix.conjTranspose_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, mul_comm]
  have hAB : A.conjTranspose = B := by rw [← hBA, Matrix.conjTranspose_conjTranspose]
  change (A * C * B).IsHermitian
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hBA, hAB, hC.eq,
    Matrix.mul_assoc]

private lemma finsupp_quad_eq_inner {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix κ κ ℝ) (v : κ →₀ ℝ) :
    (v.sum fun a va ↦ v.sum fun b vb ↦ star va * M a b * vb) =
      ⟪WithLp.toLp 2 (⇑v), M.toEuclideanLin (WithLp.toLp 2 (⇑v))⟫ := by
  rw [inner_toEuclideanLin_eq_sum, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  refine Finset.sum_congr rfl fun b _ ↦ by simp

private lemma inner_toEuclideanLin_sum_smul {γ κ : Type*} [Fintype κ] [DecidableEq κ]
    (s : Finset γ) (c : ℝ) (M : γ → Matrix κ κ ℝ) (w : EuclideanSpace ℝ κ) :
    ⟪w, (c • ∑ j ∈ s, M j).toEuclideanLin w⟫ =
      c * ∑ j ∈ s, ⟪w, (M j).toEuclideanLin w⟫ := by
  rw [map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply,
    inner_smul_right, inner_sum]

private lemma rpow_neg_half_eq_inv {a : ℝ} (ha : 0 ≤ a) :
    a ^ (-(1 : ℝ) / 2) = (a ^ ((1 : ℝ) / 2))⁻¹ := by
  rw [← Real.rpow_neg ha]; congr 1; ring

end GeneralMultilevelHelpers

section StageOneGroupMarginalization

/-- **Group-Level Posterior Precision Positive Definiteness**. -/
theorem posDef_genMMGroupPostPrecision {Ω γ ι : Type*}
    [Fintype Ω] [DecidableEq γ] [Fintype ι] [DecidableEq ι]
    (z : Ω → EuclideanSpace ℝ ι) (g : Ω → γ)
    {cov_η : Matrix ι ι ℝ} (hcov_η : cov_η.PosDef) {σ2_y : ℝ} (hσ2 : 0 < σ2_y)
    (j : γ) :
    (genMMGroupPostPrecision z g cov_η σ2_y j).PosDef := by
  have hsum : (∑ i ∈ Finset.univ.filter (fun i ↦ g i = j),
      Matrix.vecMulVec (z i).ofLp (z i).ofLp).PosSemidef :=
    Matrix.posSemidef_sum _ fun i _ ↦ posSemidef_vecMulVec_self (z i).ofLp
  exact posDef_add_posSemidef hcov_η.inv (hsum.smul (inv_nonneg.mpr hσ2.le))

/-- **Group-Level Posterior Covariance Positive Definiteness**. -/
theorem posDef_genMMGroupPostCov {Ω γ ι : Type*}
    [Fintype Ω] [DecidableEq γ] [Fintype ι] [DecidableEq ι]
    (z : Ω → EuclideanSpace ℝ ι) (g : Ω → γ)
    {cov_η : Matrix ι ι ℝ} (hcov_η : cov_η.PosDef) {σ2_y : ℝ} (hσ2 : 0 < σ2_y)
    (j : γ) :
    (genMMGroupPostCov z g cov_η σ2_y j).PosDef :=
  (posDef_genMMGroupPostPrecision z g hcov_η hσ2 j).inv

/-- **Stage 1 Quadratic Expansion in $\eta_j$** (Section 2.5, lines 205–206). -/
theorem genMM_group_quad_expand {Ω γ κ ι : Type*}
    [Fintype Ω] [DecidableEq γ] [Fintype κ] [Fintype ι] [DecidableEq ι]
    (x : Ω → EuclideanSpace ℝ κ) (y : Ω → ℝ) (z : Ω → EuclideanSpace ℝ ι)
    (g : Ω → γ) (cov_η : Matrix ι ι ℝ) (σ2_y : ℝ)
    (β : EuclideanSpace ℝ κ) (η_j : EuclideanSpace ℝ ι) (j : γ) :
    ⟪η_j, cov_η⁻¹.toEuclideanLin η_j⟫ +
        σ2_y⁻¹ * ∑ i ∈ Finset.univ.filter (fun i ↦ g i = j),
          (y i - ⟪β, x i⟫ - ⟪η_j, z i⟫) ^ 2 =
      ⟪η_j, (genMMGroupPostPrecision z g cov_η σ2_y j).toEuclideanLin η_j⟫ -
        2 * ⟪σ2_y⁻¹ • ∑ i ∈ Finset.univ.filter (fun i ↦ g i = j),
          (y i - ⟪β, x i⟫) • z i, η_j⟫ +
        σ2_y⁻¹ * ∑ i ∈ Finset.univ.filter (fun i ↦ g i = j), (y i - ⟪β, x i⟫) ^ 2 := by
  set s := Finset.univ.filter (fun i ↦ g i = j)
  have h1 : ∑ i ∈ s, (y i - ⟪β, x i⟫ - ⟪η_j, z i⟫) ^ 2 =
      (∑ i ∈ s, ⟪η_j, z i⟫ ^ 2) - 2 * ⟪∑ i ∈ s, (y i - ⟪β, x i⟫) • z i, η_j⟫ +
        ∑ i ∈ s, (y i - ⟪β, x i⟫) ^ 2 := by
    simp_rw [sub_sq]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_inner]
    simp_rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm _ η_j, mul_assoc,
      ← Finset.mul_sum]
    ring
  have h2 : ⟪η_j, (genMMGroupPostPrecision z g cov_η σ2_y j).toEuclideanLin η_j⟫ =
      ⟪η_j, cov_η⁻¹.toEuclideanLin η_j⟫ + σ2_y⁻¹ * ∑ i ∈ s, ⟪η_j, z i⟫ ^ 2 := by
    simp only [genMMGroupPostPrecision, s, map_add, LinearMap.add_apply, inner_add_right,
      inner_toEuclideanLin_sum_smul, inner_vecMulVec_toEuclideanLin]
  rw [h1, h2, inner_smul_left, RCLike.conj_to_real]
  ring

/-- **Stage 1 Group-Level Completion of Squares in $\eta_j$** (Section 2.5, lines 208–209). -/
theorem genMM_group_quad_complete {Ω γ κ ι : Type*}
    [Fintype Ω] [DecidableEq γ] [Fintype κ] [Fintype ι] [DecidableEq ι]
    (x : Ω → EuclideanSpace ℝ κ) (y : Ω → ℝ) (z : Ω → EuclideanSpace ℝ ι)
    (g : Ω → γ) {cov_η : Matrix ι ι ℝ} (hcov_η : cov_η.PosDef) {σ2_y : ℝ} (hσ2 : 0 < σ2_y)
    (β : EuclideanSpace ℝ κ) (η_j : EuclideanSpace ℝ ι) (j : γ) :
    ⟪η_j, cov_η⁻¹.toEuclideanLin η_j⟫ +
        σ2_y⁻¹ * ∑ i ∈ Finset.univ.filter (fun i ↦ g i = j),
          (y i - ⟪β, x i⟫ - ⟪η_j, z i⟫) ^ 2 =
      ⟪η_j - genMMGroupPostMean x y z g cov_η σ2_y β j,
        (genMMGroupPostPrecision z g cov_η σ2_y j).toEuclideanLin
          (η_j - genMMGroupPostMean x y z g cov_η σ2_y β j)⟫ +
        σ2_y⁻¹ * ∑ i ∈ Finset.univ.filter (fun i ↦ g i = j), (y i - ⟪β, x i⟫) ^ 2 -
        ⟪genMMGroupPostMean x y z g cov_η σ2_y β j,
          (genMMGroupPostPrecision z g cov_η σ2_y j).toEuclideanLin
            (genMMGroupPostMean x y z g cov_η σ2_y β j)⟫ := by
  have hP := posDef_genMMGroupPostPrecision z g hcov_η hσ2 j
  have hPμ : (genMMGroupPostPrecision z g cov_η σ2_y j).toEuclideanLin
      (genMMGroupPostMean x y z g cov_η σ2_y β j) =
      σ2_y⁻¹ • ∑ i ∈ Finset.univ.filter (fun i ↦ g i = j), (y i - ⟪β, x i⟫) • z i :=
    toEuclideanLin_inv_right hP _
  have hcomp := ProbabilityTheory.gaussian_completion_of_square_sub
    (A := genMMGroupPostPrecision z g cov_η σ2_y j) hP.isHermitian (x := η_j)
    (b := σ2_y⁻¹ • ∑ i ∈ Finset.univ.filter (fun i ↦ g i = j), (y i - ⟪β, x i⟫) • z i)
    (μ := genMMGroupPostMean x y z g cov_η σ2_y β j) hPμ
  linarith [genMM_group_quad_expand x y z g cov_η σ2_y β η_j j, hcomp]

/-- **Stage 1 Group-Level Gaussian Marginalization over $\eta_j$** (Section 2.5). -/
theorem genMM_group_integral {Ω γ κ ι : Type*}
    [Fintype Ω] [DecidableEq γ] [Fintype κ] [Fintype ι] [DecidableEq ι]
    (x : Ω → EuclideanSpace ℝ κ) (y : Ω → ℝ) (z : Ω → EuclideanSpace ℝ ι)
    (g : Ω → γ) {cov_η : Matrix ι ι ℝ} (hcov_η : cov_η.PosDef) {σ2_y : ℝ} (hσ2 : 0 < σ2_y)
    (β : EuclideanSpace ℝ κ) (j : γ) :
    ∫ η_j : EuclideanSpace ℝ ι,
        multivariateGaussianPDFReal 0 cov_η η_j *
          Real.exp (-((∑ i ∈ Finset.univ.filter (fun i ↦ g i = j),
            (y i - ⟪β, x i⟫ - ⟪η_j, z i⟫) ^ 2) / (2 * σ2_y))) =
      cov_η.det ^ (-(1 : ℝ) / 2) *
        (genMMGroupPostPrecision z g cov_η σ2_y j).det ^ (-(1 : ℝ) / 2) *
        Real.exp (-(1 / 2 : ℝ) *
          (σ2_y⁻¹ * ∑ i ∈ Finset.univ.filter (fun i ↦ g i = j), (y i - ⟪β, x i⟫) ^ 2 -
            ⟪genMMGroupPostMean x y z g cov_η σ2_y β j,
              (genMMGroupPostPrecision z g cov_η σ2_y j).toEuclideanLin
                (genMMGroupPostMean x y z g cov_η σ2_y β j)⟫)) := by
  have hP := posDef_genMMGroupPostPrecision z g hcov_η hσ2 j
  set P := genMMGroupPostPrecision z g cov_η σ2_y j
  set b : EuclideanSpace ℝ ι :=
    σ2_y⁻¹ • ∑ i ∈ Finset.univ.filter (fun i ↦ g i = j), (y i - ⟪β, x i⟫) • z i
  have hquad_b : ⟪b, P⁻¹.toEuclideanLin b⟫ =
      ⟪genMMGroupPostMean x y z g cov_η σ2_y β j,
        P.toEuclideanLin (genMMGroupPostMean x y z g cov_η σ2_y β j)⟫ := by
    change ⟪b, P⁻¹.toEuclideanLin b⟫ =
      ⟪P⁻¹.toEuclideanLin b, P.toEuclideanLin (P⁻¹.toEuclideanLin b)⟫
    rw [toEuclideanLin_inv_right hP b, real_inner_comm]
  have hinteg : ∀ η_j : EuclideanSpace ℝ ι,
      multivariateGaussianPDFReal 0 cov_η η_j *
        Real.exp (-((∑ i ∈ Finset.univ.filter (fun i ↦ g i = j),
          (y i - ⟪β, x i⟫ - ⟪η_j, z i⟫) ^ 2) / (2 * σ2_y))) =
      ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * cov_η.det ^ (-(1 : ℝ) / 2) *
        Real.exp (-(1 / 2 : ℝ) *
          (σ2_y⁻¹ * ∑ i ∈ Finset.univ.filter (fun i ↦ g i = j), (y i - ⟪β, x i⟫) ^ 2))) *
        Real.exp (-⟪η_j, P.toEuclideanLin η_j⟫ / 2 + ⟪b, η_j⟫) := by
    intro η_j
    rw [multivariateGaussianPDFReal_def]; dsimp only; rw [sub_zero]
    have hq := genMM_group_quad_expand x y z g cov_η σ2_y β η_j j
    have hexp : Real.exp (-⟪η_j, cov_η⁻¹.toEuclideanLin η_j⟫ / 2) *
        Real.exp (-((∑ i ∈ Finset.univ.filter (fun i ↦ g i = j),
          (y i - ⟪β, x i⟫ - ⟪η_j, z i⟫) ^ 2) / (2 * σ2_y))) =
        Real.exp (-(1 / 2 : ℝ) *
          (σ2_y⁻¹ * ∑ i ∈ Finset.univ.filter (fun i ↦ g i = j), (y i - ⟪β, x i⟫) ^ 2)) *
          Real.exp (-⟪η_j, P.toEuclideanLin η_j⟫ / 2 + ⟪b, η_j⟫) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1
      have hdiv : (∑ i ∈ Finset.univ.filter (fun i ↦ g i = j),
          (y i - ⟪β, x i⟫ - ⟪η_j, z i⟫) ^ 2) / (2 * σ2_y) =
          (1 / 2 : ℝ) * (σ2_y⁻¹ * ∑ i ∈ Finset.univ.filter (fun i ↦ g i = j),
            (y i - ⟪β, x i⟫ - ⟪η_j, z i⟫) ^ 2) := by ring
      linarith [hq, hdiv]
    calc _ = ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * cov_η.det ^ (-(1 : ℝ) / 2)) *
          (Real.exp (-⟪η_j, cov_η⁻¹.toEuclideanLin η_j⟫ / 2) *
            Real.exp (-((∑ i ∈ Finset.univ.filter (fun i ↦ g i = j),
              (y i - ⟪β, x i⟫ - ⟪η_j, z i⟫) ^ 2) / (2 * σ2_y)))) := by ring
      _ = _ := by rw [hexp]; ring
  simp_rw [hinteg]
  rw [integral_const_mul, integral_exp_neg_quad_add_inner hP b, hquad_b]
  have hπ : (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
      (2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add (by positivity),
      show -(Fintype.card ι : ℝ) / 2 + (Fintype.card ι : ℝ) / 2 = 0 by ring, Real.rpow_zero]
  have h1 : Real.exp (-(1 / 2 : ℝ) *
      (σ2_y⁻¹ * ∑ i ∈ Finset.univ.filter (fun i ↦ g i = j), (y i - ⟪β, x i⟫) ^ 2)) *
      Real.exp (⟪genMMGroupPostMean x y z g cov_η σ2_y β j,
        P.toEuclideanLin (genMMGroupPostMean x y z g cov_η σ2_y β j)⟫ / 2) =
      Real.exp (-(1 / 2 : ℝ) *
        (σ2_y⁻¹ * ∑ i ∈ Finset.univ.filter (fun i ↦ g i = j), (y i - ⟪β, x i⟫) ^ 2 -
          ⟪genMMGroupPostMean x y z g cov_η σ2_y β j,
            P.toEuclideanLin (genMMGroupPostMean x y z g cov_η σ2_y β j)⟫)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc _ = ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
          (2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2)) *
        (cov_η.det ^ (-(1 : ℝ) / 2) * P.det ^ (-(1 : ℝ) / 2)) *
        (Real.exp (-(1 / 2 : ℝ) *
            (σ2_y⁻¹ * ∑ i ∈ Finset.univ.filter (fun i ↦ g i = j), (y i - ⟪β, x i⟫) ^ 2)) *
          Real.exp (⟪genMMGroupPostMean x y z g cov_η σ2_y β j,
            P.toEuclideanLin (genMMGroupPostMean x y z g cov_η σ2_y β j)⟫ / 2)) := by ring
    _ = _ := by rw [hπ, h1]; ring

end StageOneGroupMarginalization

section StageTwoPopulationMarginalization

private lemma group_postQuad_expand {Ω γ κ ι : Type*}
    [Fintype Ω] [DecidableEq γ] [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (x : Ω → EuclideanSpace ℝ κ) (y : Ω → ℝ) (z : Ω → EuclideanSpace ℝ ι)
    (g : Ω → γ) {cov_η : Matrix ι ι ℝ} (hcov_η : cov_η.PosDef) {σ2_y : ℝ} (hσ2 : 0 < σ2_y)
    (β : EuclideanSpace ℝ κ) (j : γ) :
    ⟪genMMGroupPostMean x y z g cov_η σ2_y β j,
        (genMMGroupPostPrecision z g cov_η σ2_y j).toEuclideanLin
          (genMMGroupPostMean x y z g cov_η σ2_y β j)⟫ =
      (σ2_y ^ 2)⁻¹ *
        (⟪∑ i ∈ Finset.univ.filter (fun i ↦ g i = j), y i • z i,
            (genMMGroupPostCov z g cov_η σ2_y j).toEuclideanLin
              (∑ k ∈ Finset.univ.filter (fun k ↦ g k = j), y k • z k)⟫ -
          2 * ⟪(∑ i ∈ Finset.univ.filter (fun i ↦ g i = j),
              Matrix.vecMulVec (x i).ofLp (z i).ofLp).toEuclideanLin
                ((genMMGroupPostCov z g cov_η σ2_y j).toEuclideanLin
                  (∑ k ∈ Finset.univ.filter (fun k ↦ g k = j), y k • z k)), β⟫ +
          ⟪β, ((∑ i ∈ Finset.univ.filter (fun i ↦ g i = j),
              Matrix.vecMulVec (x i).ofLp (z i).ofLp) *
            genMMGroupPostCov z g cov_η σ2_y j *
            (∑ k ∈ Finset.univ.filter (fun k ↦ g k = j),
              Matrix.vecMulVec (z k).ofLp (x k).ofLp)).toEuclideanLin β⟫) := by
  set s := Finset.univ.filter (fun i ↦ g i = j)
  set C := genMMGroupPostCov z g cov_η σ2_y j
  have hC : C.IsHermitian := (posDef_genMMGroupPostCov z g hcov_η hσ2 j).isHermitian
  have hP := posDef_genMMGroupPostPrecision z g hcov_η hσ2 j
  set w := ∑ i ∈ s, y i • z i
  set u := ∑ i ∈ s, ⟪β, x i⟫ • z i
  have hvec : (∑ i ∈ s, (y i - ⟪β, x i⟫) • z i) = w - u := by
    simp only [w, u, sub_smul, Finset.sum_sub_distrib]
  have hPμ : (genMMGroupPostPrecision z g cov_η σ2_y j).toEuclideanLin
      (genMMGroupPostMean x y z g cov_η σ2_y β j) = σ2_y⁻¹ • (w - u) := by
    rw [← hvec]; exact toEuclideanLin_inv_right hP _
  rw [hPμ, genMMGroupPostMean, hvec, map_smul, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real]
  have hbilin : ⟪C.toEuclideanLin (w - u), w - u⟫ =
      ⟪w, C.toEuclideanLin w⟫ - 2 * ⟪w, C.toEuclideanLin u⟫ + ⟪u, C.toEuclideanLin u⟫ := by
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right]
    have hww : ⟪C.toEuclideanLin w, w⟫ = ⟪w, C.toEuclideanLin w⟫ := real_inner_comm _ _
    have huu : ⟪C.toEuclideanLin u, u⟫ = ⟪u, C.toEuclideanLin u⟫ := real_inner_comm _ _
    have hwu : ⟪C.toEuclideanLin w, u⟫ = ⟪w, C.toEuclideanLin u⟫ := by
      rw [real_inner_comm, inner_toEuclideanLin_symm hC]
    have huw : ⟪C.toEuclideanLin u, w⟫ = ⟪w, C.toEuclideanLin u⟫ := real_inner_comm _ _
    rw [hww, huu, hwu, huw]
    ring
  rw [hbilin, inner_cross_schur_linear s x z hC w β, inner_cross_schur_quad s x z C β]
  have hsq : σ2_y⁻¹ * σ2_y⁻¹ = (σ2_y ^ 2)⁻¹ := by field_simp
  calc _ = (σ2_y⁻¹ * σ2_y⁻¹) * (⟪w, C.toEuclideanLin w⟫ - 2 * ⟪w, C.toEuclideanLin u⟫ +
          ⟪u, C.toEuclideanLin u⟫) := by ring
    _ = _ := by rw [hsq]

private lemma group_schur_nonneg {Ω γ κ ι : Type*}
    [Fintype Ω] [DecidableEq γ] [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (x : Ω → EuclideanSpace ℝ κ) (z : Ω → EuclideanSpace ℝ ι)
    (g : Ω → γ) {cov_η : Matrix ι ι ℝ} (hcov_η : cov_η.PosDef) {σ2_y : ℝ} (hσ2 : 0 < σ2_y)
    (w : EuclideanSpace ℝ κ) (j : γ) :
    0 ≤ σ2_y⁻¹ * ∑ i ∈ Finset.univ.filter (fun i ↦ g i = j), ⟪w, x i⟫ ^ 2 -
      (σ2_y ^ 2)⁻¹ * ⟪w, ((∑ i ∈ Finset.univ.filter (fun i ↦ g i = j),
        Matrix.vecMulVec (x i).ofLp (z i).ofLp) *
        genMMGroupPostCov z g cov_η σ2_y j *
        (∑ k ∈ Finset.univ.filter (fun k ↦ g k = j),
          Matrix.vecMulVec (z k).ofLp (x k).ofLp)).toEuclideanLin w⟫ := by
  set y0 : Ω → ℝ := fun _ ↦ 0
  set η_j := genMMGroupPostMean x y0 z g cov_η σ2_y (-w) j
  have hcomp := genMM_group_quad_complete x y0 z g hcov_η hσ2 (-w) η_j j
  have hquad := group_postQuad_expand x y0 z g hcov_η hσ2 (-w) j
  simp only [y0, zero_smul, Finset.sum_const_zero, inner_zero_left, map_zero,
    inner_zero_right, inner_neg_left, map_neg, inner_neg_right, neg_neg] at hquad
  have hdiff : η_j - genMMGroupPostMean x y0 z g cov_η σ2_y (-w) j = 0 := sub_self _
  rw [hdiff] at hcomp
  simp only [y0, zero_sub, inner_neg_left, neg_neg, inner_zero_left, zero_add] at hcomp
  have hη_nonneg : 0 ≤ ⟪η_j, cov_η⁻¹.toEuclideanLin η_j⟫ := by
    by_cases hη0 : η_j = 0
    · simp [hη0]
    · have hv : (Finsupp.equivFunOnFinite.symm η_j.ofLp) ≠ 0 := by
        intro h0; apply hη0; ext a
        exact congr_fun (congr_arg DFunLike.coe h0) a
      have hpos := hcov_η.inv.2 hv
      rw [finsupp_quad_eq_inner] at hpos; exact hpos.le
  have hsum_nonneg : 0 ≤ σ2_y⁻¹ * ∑ i ∈ Finset.univ.filter (fun i ↦ g i = j),
      (⟪w, x i⟫ - ⟪η_j, z i⟫) ^ 2 :=
    mul_nonneg (inv_nonneg.mpr hσ2.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith [hcomp, hquad, hη_nonneg, hsum_nonneg]

/-- **Stage 2 Schur-Complement Positive Definiteness**: `genMMPostPrecision` is symmetric
positive definite whenever `cov.PosDef`, `cov_η.PosDef`, and `0 < σ2_y`. -/
theorem posDef_genMMPostPrecision {Ω γ κ ι : Type*}
    [Fintype Ω] [Fintype γ] [DecidableEq γ] [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι]
    (x : Ω → EuclideanSpace ℝ κ) (z : Ω → EuclideanSpace ℝ ι)
    (g : Ω → γ) {cov : Matrix κ κ ℝ} (hcov : cov.PosDef)
    {cov_η : Matrix ι ι ℝ} (hcov_η : cov_η.PosDef) {σ2_y : ℝ} (hσ2 : 0 < σ2_y) :
    (genMMPostPrecision x z g cov cov_η σ2_y).PosDef := by
  refine ⟨?_, fun v hv ↦ ?_⟩
  · have h1 : (cov⁻¹ + σ2_y⁻¹ • ∑ i : Ω, Matrix.vecMulVec (x i).ofLp (x i).ofLp).IsHermitian := by
      rw [← linearPostPrecision_def]
      exact (posDef_linearPostPrecision x hcov hσ2).isHermitian
    have h2 : ((σ2_y ^ 2)⁻¹ • ∑ j : γ,
        (∑ i ∈ Finset.univ.filter (fun i ↦ g i = j), Matrix.vecMulVec (x i).ofLp (z i).ofLp) *
        genMMGroupPostCov z g cov_η σ2_y j *
        (∑ k ∈ Finset.univ.filter (fun k ↦ g k = j),
          Matrix.vecMulVec (z k).ofLp (x k).ofLp)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      exact (cross_schur_isHermitian _ x z
        (posDef_genMMGroupPostCov z g hcov_η hσ2 j).isHermitian).eq
    exact h1.sub h2
  · rw [finsupp_quad_eq_inner]
    set w : EuclideanSpace ℝ κ := WithLp.toLp 2 (⇑v)
    have hcov_pos : 0 < ⟪w, cov⁻¹.toEuclideanLin w⟫ := by
      have h1 := hcov.inv.2 hv; rwa [finsupp_quad_eq_inner] at h1
    have hlin_part : ⟪w, (cov⁻¹ + σ2_y⁻¹ • ∑ i : Ω,
        Matrix.vecMulVec (x i).ofLp (x i).ofLp).toEuclideanLin w⟫ =
        ⟪w, cov⁻¹.toEuclideanLin w⟫ + σ2_y⁻¹ * ∑ i : Ω, ⟪w, x i⟫ ^ 2 := by
      have h1 := linear_quad_form_expand x (fun _ ↦ 0) 0 hcov w σ2_y
      simp only [sub_zero, map_zero, inner_zero_right, zero_add,
        Finset.sum_const_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, mul_zero] at h1
      simpa [linearPostPrecision_def] using h1.symm
    have hsub : ⟪w, (genMMPostPrecision x z g cov cov_η σ2_y).toEuclideanLin w⟫ =
        ⟪w, (cov⁻¹ + σ2_y⁻¹ • ∑ i : Ω, Matrix.vecMulVec (x i).ofLp (x i).ofLp).toEuclideanLin w⟫ -
        ⟪w, ((σ2_y ^ 2)⁻¹ • ∑ j : γ,
          (∑ i ∈ Finset.univ.filter (fun i ↦ g i = j), Matrix.vecMulVec (x i).ofLp (z i).ofLp) *
          genMMGroupPostCov z g cov_η σ2_y j *
          (∑ k ∈ Finset.univ.filter (fun k ↦ g k = j),
            Matrix.vecMulVec (z k).ofLp (x k).ofLp)).toEuclideanLin w⟫ := by
      simp [genMMPostPrecision, map_sub, inner_sub_right]
    rw [hsub, hlin_part, inner_toEuclideanLin_sum_smul,
      ← sum_fiberwise_univ g (fun i ↦ ⟪w, x i⟫ ^ 2), Finset.mul_sum, Finset.mul_sum,
      add_sub_assoc, ← Finset.sum_sub_distrib]
    have hsum_nonneg : 0 ≤ ∑ j : γ,
        (σ2_y⁻¹ * ∑ i ∈ Finset.univ.filter (fun i ↦ g i = j), ⟪w, x i⟫ ^ 2 -
          (σ2_y ^ 2)⁻¹ * ⟪w, ((∑ i ∈ Finset.univ.filter (fun i ↦ g i = j),
            Matrix.vecMulVec (x i).ofLp (z i).ofLp) *
            genMMGroupPostCov z g cov_η σ2_y j *
            (∑ k ∈ Finset.univ.filter (fun k ↦ g k = j),
              Matrix.vecMulVec (z k).ofLp (x k).ofLp)).toEuclideanLin w⟫) :=
      Finset.sum_nonneg fun j _ ↦ group_schur_nonneg x z g hcov_η hσ2 w j
    linarith

/-- **Stage 2 Population Posterior Covariance Positive Definiteness**. -/
theorem posDef_genMMPostCov {Ω γ κ ι : Type*}
    [Fintype Ω] [Fintype γ] [DecidableEq γ] [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι]
    (x : Ω → EuclideanSpace ℝ κ) (z : Ω → EuclideanSpace ℝ ι)
    (g : Ω → γ) {cov : Matrix κ κ ℝ} (hcov : cov.PosDef)
    {cov_η : Matrix ι ι ℝ} (hcov_η : cov_η.PosDef) {σ2_y : ℝ} (hσ2 : 0 < σ2_y) :
    (genMMPostCov x z g cov cov_η σ2_y).PosDef :=
  (posDef_genMMPostPrecision x z g hcov hcov_η hσ2).inv

/-- **Stage 2 Population Quadratic Expansion in $\beta$** (Section 2.5, lines 212–216). -/
theorem genMM_beta_quad_expand {Ω γ κ ι : Type*}
    [Fintype Ω] [Fintype γ] [DecidableEq γ] [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι]
    (x : Ω → EuclideanSpace ℝ κ) (y : Ω → ℝ) (z : Ω → EuclideanSpace ℝ ι)
    (g : Ω → γ) (μ : EuclideanSpace ℝ κ) {cov : Matrix κ κ ℝ} (hcov : cov.PosDef)
    {cov_η : Matrix ι ι ℝ} (hcov_η : cov_η.PosDef) {σ2_y : ℝ} (hσ2 : 0 < σ2_y)
    (β : EuclideanSpace ℝ κ) :
    ⟪β - μ, cov⁻¹.toEuclideanLin (β - μ)⟫ +
        σ2_y⁻¹ * ∑ i : Ω, (y i - ⟪β, x i⟫) ^ 2 -
        ∑ j : γ, ⟪genMMGroupPostMean x y z g cov_η σ2_y β j,
          (genMMGroupPostPrecision z g cov_η σ2_y j).toEuclideanLin
            (genMMGroupPostMean x y z g cov_η σ2_y β j)⟫ =
      ⟪β, (genMMPostPrecision x z g cov cov_η σ2_y).toEuclideanLin β⟫ -
        2 * ⟪cov⁻¹.toEuclideanLin μ + σ2_y⁻¹ • ∑ i : Ω, y i • x i -
          (σ2_y ^ 2)⁻¹ • ∑ j : γ,
            (∑ i ∈ Finset.univ.filter (fun i ↦ g i = j),
              Matrix.vecMulVec (x i).ofLp (z i).ofLp).toEuclideanLin
                ((genMMGroupPostCov z g cov_η σ2_y j).toEuclideanLin
                  (∑ k ∈ Finset.univ.filter (fun k ↦ g k = j), y k • z k)), β⟫ +
        (⟪μ, cov⁻¹.toEuclideanLin μ⟫ + σ2_y⁻¹ * (∑ i : Ω, y i ^ 2) -
          (σ2_y ^ 2)⁻¹ * ∑ j : γ,
            ⟪∑ i ∈ Finset.univ.filter (fun i ↦ g i = j), y i • z i,
              (genMMGroupPostCov z g cov_η σ2_y j).toEuclideanLin
                (∑ k ∈ Finset.univ.filter (fun k ↦ g k = j), y k • z k)⟫) := by
  have hlin := linear_quad_form_expand x y μ hcov β σ2_y
  simp_rw [group_postQuad_expand x y z g hcov_η hσ2 β]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    mul_add, mul_sub, inner_sub_left _ ((σ2_y ^ 2)⁻¹ • _), inner_smul_left,
    RCLike.conj_to_real, sum_inner]
  have hprec : ⟪β, (genMMPostPrecision x z g cov cov_η σ2_y).toEuclideanLin β⟫ =
      ⟪β, (linearPostPrecision x cov σ2_y).toEuclideanLin β⟫ -
        (σ2_y ^ 2)⁻¹ * ∑ j : γ,
          ⟪β, ((∑ i ∈ Finset.univ.filter (fun i ↦ g i = j),
              Matrix.vecMulVec (x i).ofLp (z i).ofLp) *
            genMMGroupPostCov z g cov_η σ2_y j *
            (∑ k ∈ Finset.univ.filter (fun k ↦ g k = j),
              Matrix.vecMulVec (z k).ofLp (x k).ofLp)).toEuclideanLin β⟫ := by
    rw [genMMPostPrecision, ← linearPostPrecision_def, map_sub, LinearMap.sub_apply,
      inner_sub_right, inner_toEuclideanLin_sum_smul]
  rw [hprec]
  have h2sum : (∑ j : γ, 2 * ⟪(∑ i ∈ Finset.univ.filter (fun i ↦ g i = j),
      Matrix.vecMulVec (x i).ofLp (z i).ofLp).toEuclideanLin
        ((genMMGroupPostCov z g cov_η σ2_y j).toEuclideanLin
          (∑ k ∈ Finset.univ.filter (fun k ↦ g k = j), y k • z k)), β⟫) =
      2 * ∑ j : γ, ⟪(∑ i ∈ Finset.univ.filter (fun i ↦ g i = j),
        Matrix.vecMulVec (x i).ofLp (z i).ofLp).toEuclideanLin
          ((genMMGroupPostCov z g cov_η σ2_y j).toEuclideanLin
            (∑ k ∈ Finset.univ.filter (fun k ↦ g k = j), y k • z k)), β⟫ :=
    (Finset.mul_sum _ _ _).symm
  rw [h2sum]
  linarith

/-- **Stage 2 Population Completion of Squares in $\beta$** (Section 2.5, lines 212–216). -/
theorem genMM_beta_quad_complete {Ω γ κ ι : Type*}
    [Fintype Ω] [Fintype γ] [DecidableEq γ] [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι]
    (x : Ω → EuclideanSpace ℝ κ) (y : Ω → ℝ) (z : Ω → EuclideanSpace ℝ ι)
    (g : Ω → γ) (μ : EuclideanSpace ℝ κ) {cov : Matrix κ κ ℝ} (hcov : cov.PosDef)
    {cov_η : Matrix ι ι ℝ} (hcov_η : cov_η.PosDef) {σ2_y : ℝ} (hσ2 : 0 < σ2_y)
    (β : EuclideanSpace ℝ κ) :
    ⟪β - μ, cov⁻¹.toEuclideanLin (β - μ)⟫ +
        σ2_y⁻¹ * ∑ i : Ω, (y i - ⟪β, x i⟫) ^ 2 -
        ∑ j : γ, ⟪genMMGroupPostMean x y z g cov_η σ2_y β j,
          (genMMGroupPostPrecision z g cov_η σ2_y j).toEuclideanLin
            (genMMGroupPostMean x y z g cov_η σ2_y β j)⟫ =
      ⟪β - genMMPostMean x y z g μ cov cov_η σ2_y,
        (genMMPostPrecision x z g cov cov_η σ2_y).toEuclideanLin
          (β - genMMPostMean x y z g μ cov cov_η σ2_y)⟫ +
        ⟪μ, cov⁻¹.toEuclideanLin μ⟫ + σ2_y⁻¹ * (∑ i : Ω, y i ^ 2) -
        (σ2_y ^ 2)⁻¹ * ∑ j : γ,
          ⟪∑ i ∈ Finset.univ.filter (fun i ↦ g i = j), y i • z i,
            (genMMGroupPostCov z g cov_η σ2_y j).toEuclideanLin
              (∑ k ∈ Finset.univ.filter (fun k ↦ g k = j), y k • z k)⟫ -
        ⟪genMMPostMean x y z g μ cov cov_η σ2_y,
          (genMMPostPrecision x z g cov cov_η σ2_y).toEuclideanLin
            (genMMPostMean x y z g μ cov cov_η σ2_y)⟫ := by
  have hP := posDef_genMMPostPrecision x z g hcov hcov_η hσ2
  set b := cov⁻¹.toEuclideanLin μ + σ2_y⁻¹ • ∑ i : Ω, y i • x i -
    (σ2_y ^ 2)⁻¹ • ∑ j : γ,
      (∑ i ∈ Finset.univ.filter (fun i ↦ g i = j),
        Matrix.vecMulVec (x i).ofLp (z i).ofLp).toEuclideanLin
          ((genMMGroupPostCov z g cov_η σ2_y j).toEuclideanLin
            (∑ k ∈ Finset.univ.filter (fun k ↦ g k = j), y k • z k))
  have hPμ : (genMMPostPrecision x z g cov cov_η σ2_y).toEuclideanLin
      (genMMPostMean x y z g μ cov cov_η σ2_y) = b :=
    toEuclideanLin_inv_right hP _
  have hcomp := ProbabilityTheory.gaussian_completion_of_square_sub
    (A := genMMPostPrecision x z g cov cov_η σ2_y) hP.isHermitian (x := β)
    (b := b) (μ := genMMPostMean x y z g μ cov cov_η σ2_y) hPμ
  linarith [genMM_beta_quad_expand x y z g μ hcov hcov_η hσ2 β, hcomp]

end StageTwoPopulationMarginalization

section ClosedFormIntegration

private lemma genMM_inner_eta_integral {Ω γ κ ι : Type*}
    [Fintype Ω] [Fintype γ] [DecidableEq γ] [Fintype κ] [Fintype ι] [DecidableEq ι]
    (x : Ω → EuclideanSpace ℝ κ) (y : Ω → ℝ) (z : Ω → EuclideanSpace ℝ ι)
    (g : Ω → γ) {cov_η : Matrix ι ι ℝ} (hcov_η : cov_η.PosDef) {σ2_y : ℝ} (hσ2 : 0 < σ2_y)
    (β : EuclideanSpace ℝ κ) :
    (∫ η : γ → EuclideanSpace ℝ ι,
      genMMLikelihood x y z g β η σ2_y *
        ∏ j : γ, multivariateGaussianPDFReal 0 cov_η (η j)) =
      (2 * Real.pi * σ2_y) ^ (-(Fintype.card Ω : ℝ) / 2) *
        cov_η.det ^ (-(Fintype.card γ : ℝ) / 2) *
        (∏ j : γ, (genMMGroupPostPrecision z g cov_η σ2_y j).det ^ (-(1 : ℝ) / 2)) *
        Real.exp (-(1 / 2 : ℝ) *
          (σ2_y⁻¹ * ∑ i : Ω, (y i - ⟪β, x i⟫) ^ 2 -
            ∑ j : γ, ⟪genMMGroupPostMean x y z g cov_η σ2_y β j,
              (genMMGroupPostPrecision z g cov_η σ2_y j).toEuclideanLin
                (genMMGroupPostMean x y z g cov_η σ2_y β j)⟫)) := by
  have hinteg : ∀ η : γ → EuclideanSpace ℝ ι,
      genMMLikelihood x y z g β η σ2_y *
        ∏ j : γ, multivariateGaussianPDFReal 0 cov_η (η j) =
      (2 * Real.pi * σ2_y) ^ (-(Fintype.card Ω : ℝ) / 2) *
        ∏ j : γ, (multivariateGaussianPDFReal 0 cov_η (η j) *
          Real.exp (-((∑ i ∈ Finset.univ.filter (fun i ↦ g i = j),
            (y i - ⟪β, x i⟫ - ⟪η j, z i⟫) ^ 2) / (2 * σ2_y)))) := by
    intro η
    rw [genMMLikelihood_eq_rpow_mul_exp x y z g β η hσ2]
    have hfib : (∑ i : Ω, (y i - ⟪β, x i⟫ - ⟪η (g i), z i⟫) ^ 2) =
        ∑ j : γ, ∑ i ∈ Finset.univ.filter (fun i ↦ g i = j),
          (y i - ⟪β, x i⟫ - ⟪η j, z i⟫) ^ 2 := by
      rw [← sum_fiberwise_univ g (fun i ↦ (y i - ⟪β, x i⟫ - ⟪η (g i), z i⟫) ^ 2)]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i hi ↦ ?_
      rw [(Finset.mem_filter.mp hi).2]
    rw [hfib, Finset.sum_div, ← Finset.sum_neg_distrib, Real.exp_sum, mul_assoc,
      ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ mul_comm _ _
  simp_rw [hinteg]
  rw [integral_const_mul,
    MeasureTheory.integral_fintype_prod_volume_eq_prod
      (fun j (η_j : EuclideanSpace ℝ ι) ↦
        multivariateGaussianPDFReal 0 cov_η η_j *
          Real.exp (-((∑ i ∈ Finset.univ.filter (fun i ↦ g i = j),
            (y i - ⟪β, x i⟫ - ⟪η_j, z i⟫) ^ 2) / (2 * σ2_y))))]
  simp_rw [genMM_group_integral x y z g hcov_η hσ2 β]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    ← Real.rpow_natCast, ← Real.rpow_mul hcov_η.det_pos.le, ← Real.exp_sum]
  have hcov_exp : -(1 : ℝ) / 2 * (Fintype.card γ : ℝ) = -(Fintype.card γ : ℝ) / 2 := by ring
  have hsum_exp : (∑ j : γ, -(1 / 2 : ℝ) *
      (σ2_y⁻¹ * ∑ i ∈ Finset.univ.filter (fun i ↦ g i = j), (y i - ⟪β, x i⟫) ^ 2 -
        ⟪genMMGroupPostMean x y z g cov_η σ2_y β j,
          (genMMGroupPostPrecision z g cov_η σ2_y j).toEuclideanLin
            (genMMGroupPostMean x y z g cov_η σ2_y β j)⟫)) =
      -(1 / 2 : ℝ) * (σ2_y⁻¹ * ∑ i : Ω, (y i - ⟪β, x i⟫) ^ 2 -
        ∑ j : γ, ⟪genMMGroupPostMean x y z g cov_η σ2_y β j,
          (genMMGroupPostPrecision z g cov_η σ2_y j).toEuclideanLin
            (genMMGroupPostMean x y z g cov_η σ2_y β j)⟫) := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_fiberwise_univ g (fun i ↦ (y i - ⟪β, x i⟫) ^ 2)]
  rw [hcov_exp, hsum_exp]
  ring

/-- **Closed-Form Integrated Likelihood for the General Multilevel Linear Model**
(Section 2.5, `eq:mm2_sol`): integrating out $\eta_j \sim \mathcal{N}(0, \Sigma_\eta)$ and
$\beta \sim \mathcal{N}(\mu, \Sigma)$ yields `genMMClosedFormIntegratedLikelihood`. -/
theorem genMMIntegratedLikelihood_eq_closedForm {Ω γ κ ι : Type*}
    [Fintype Ω] [Fintype γ] [DecidableEq γ] [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι]
    (x : Ω → EuclideanSpace ℝ κ) (y : Ω → ℝ) (z : Ω → EuclideanSpace ℝ ι)
    (g : Ω → γ) (μ : EuclideanSpace ℝ κ) {cov : Matrix κ κ ℝ} (hcov : cov.PosDef)
    {cov_η : Matrix ι ι ℝ} (hcov_η : cov_η.PosDef) {σ2_y : ℝ} (hσ2 : 0 < σ2_y) :
    genMMIntegratedLikelihood x y z g μ cov cov_η σ2_y =
      genMMClosedFormIntegratedLikelihood x y z g μ cov cov_η σ2_y := by
  have hP := posDef_genMMPostPrecision x z g hcov hcov_η hσ2
  set P := genMMPostPrecision x z g cov cov_η σ2_y
  set b := cov⁻¹.toEuclideanLin μ + σ2_y⁻¹ • ∑ i : Ω, y i • x i -
    (σ2_y ^ 2)⁻¹ • ∑ j : γ,
      (∑ i ∈ Finset.univ.filter (fun i ↦ g i = j),
        Matrix.vecMulVec (x i).ofLp (z i).ofLp).toEuclideanLin
          ((genMMGroupPostCov z g cov_η σ2_y j).toEuclideanLin
            (∑ k ∈ Finset.univ.filter (fun k ↦ g k = j), y k • z k))
  set C0 := ⟪μ, cov⁻¹.toEuclideanLin μ⟫ + σ2_y⁻¹ * (∑ i : Ω, y i ^ 2) -
    (σ2_y ^ 2)⁻¹ * ∑ j : γ,
      ⟪∑ i ∈ Finset.univ.filter (fun i ↦ g i = j), y i • z i,
        (genMMGroupPostCov z g cov_η σ2_y j).toEuclideanLin
          (∑ k ∈ Finset.univ.filter (fun k ↦ g k = j), y k • z k)⟫
  have hquad_b : ⟪b, P⁻¹.toEuclideanLin b⟫ =
      ⟪genMMPostMean x y z g μ cov cov_η σ2_y,
        P.toEuclideanLin (genMMPostMean x y z g μ cov cov_η σ2_y)⟫ := by
    change ⟪b, P⁻¹.toEuclideanLin b⟫ =
      ⟪P⁻¹.toEuclideanLin b, P.toEuclideanLin (P⁻¹.toEuclideanLin b)⟫
    rw [toEuclideanLin_inv_right hP b, real_inner_comm]
  have hinteg : ∀ β : EuclideanSpace ℝ κ,
      (∫ η : γ → EuclideanSpace ℝ ι,
        genMMLikelihood x y z g β η σ2_y *
          ∏ j : γ, multivariateGaussianPDFReal 0 cov_η (η j)) *
        multivariateGaussianPDFReal μ cov β =
      ((2 * Real.pi * σ2_y) ^ (-(Fintype.card Ω : ℝ) / 2) *
        cov_η.det ^ (-(Fintype.card γ : ℝ) / 2) *
        (∏ j : γ, (genMMGroupPostPrecision z g cov_η σ2_y j).det ^ (-(1 : ℝ) / 2)) *
        (2 * Real.pi) ^ (-(Fintype.card κ : ℝ) / 2) * cov.det ^ (-(1 : ℝ) / 2) *
        Real.exp (-(1 / 2 : ℝ) * C0)) *
        Real.exp (-⟪β, P.toEuclideanLin β⟫ / 2 + ⟪b, β⟫) := by
    intro β
    rw [genMM_inner_eta_integral x y z g hcov_η hσ2 β, multivariateGaussianPDFReal_def]
    dsimp only
    have hq := genMM_beta_quad_expand x y z g μ hcov hcov_η hσ2 β
    have hexp : Real.exp (-(1 / 2 : ℝ) *
        (σ2_y⁻¹ * ∑ i : Ω, (y i - ⟪β, x i⟫) ^ 2 -
          ∑ j : γ, ⟪genMMGroupPostMean x y z g cov_η σ2_y β j,
            (genMMGroupPostPrecision z g cov_η σ2_y j).toEuclideanLin
              (genMMGroupPostMean x y z g cov_η σ2_y β j)⟫)) *
        Real.exp (-⟪β - μ, cov⁻¹.toEuclideanLin (β - μ)⟫ / 2) =
        Real.exp (-(1 / 2 : ℝ) * C0) * Real.exp (-⟪β, P.toEuclideanLin β⟫ / 2 + ⟪b, β⟫) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; linarith [hq]
    calc _ = ((2 * Real.pi * σ2_y) ^ (-(Fintype.card Ω : ℝ) / 2) *
            cov_η.det ^ (-(Fintype.card γ : ℝ) / 2) *
            (∏ j : γ, (genMMGroupPostPrecision z g cov_η σ2_y j).det ^ (-(1 : ℝ) / 2)) *
            (2 * Real.pi) ^ (-(Fintype.card κ : ℝ) / 2) * cov.det ^ (-(1 : ℝ) / 2)) *
          (Real.exp (-(1 / 2 : ℝ) *
              (σ2_y⁻¹ * ∑ i : Ω, (y i - ⟪β, x i⟫) ^ 2 -
                ∑ j : γ, ⟪genMMGroupPostMean x y z g cov_η σ2_y β j,
                  (genMMGroupPostPrecision z g cov_η σ2_y j).toEuclideanLin
                    (genMMGroupPostMean x y z g cov_η σ2_y β j)⟫)) *
            Real.exp (-⟪β - μ, cov⁻¹.toEuclideanLin (β - μ)⟫ / 2)) := by ring
      _ = _ := by rw [hexp]; ring
  rw [genMMIntegratedLikelihood_def]
  simp_rw [hinteg]
  rw [integral_const_mul, integral_exp_neg_quad_add_inner hP b, hquad_b]
  simp only [genMMClosedFormIntegratedLikelihood, P]
  have hdet_cov : (genMMPostCov x z g cov cov_η σ2_y).det ^ ((1 : ℝ) / 2) =
      (genMMPostPrecision x z g cov cov_η σ2_y).det ^ (-(1 : ℝ) / 2) := by
    rw [show genMMPostCov x z g cov cov_η σ2_y = (genMMPostPrecision x z g cov cov_η σ2_y)⁻¹
        from rfl,
      Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
      Real.inv_rpow hP.det_pos.le, rpow_neg_half_eq_inv hP.det_pos.le]
  have hπκ : (2 * Real.pi) ^ (-(Fintype.card κ : ℝ) / 2) *
      (2 * Real.pi) ^ ((Fintype.card κ : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add (by positivity),
      show -(Fintype.card κ : ℝ) / 2 + (Fintype.card κ : ℝ) / 2 = 0 by ring, Real.rpow_zero]
  have hσ_rpow : (2 * Real.pi * σ2_y) ^ (-(Fintype.card Ω : ℝ) / 2) =
      ((2 * Real.pi * σ2_y) ^ ((Fintype.card Ω : ℝ) / 2))⁻¹ := by
    rw [← Real.rpow_neg (by positivity)]; congr 1; ring
  have hcovη_rpow : cov_η.det ^ (-(Fintype.card γ : ℝ) / 2) =
      (cov_η.det ^ ((Fintype.card γ : ℝ) / 2))⁻¹ := by
    rw [← Real.rpow_neg hcov_η.det_pos.le]; congr 1; ring
  have hgrp_rpow : (∏ j : γ, (genMMGroupPostPrecision z g cov_η σ2_y j).det ^ (-(1 : ℝ) / 2)) =
      (∏ j : γ, (genMMGroupPostPrecision z g cov_η σ2_y j).det ^ ((1 : ℝ) / 2))⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun j _ ↦
      rpow_neg_half_eq_inv (posDef_genMMGroupPostPrecision z g hcov_η hσ2 j).det_pos.le
  have hexp_comb : Real.exp (-(1 / 2 : ℝ) * C0) *
      Real.exp (⟪genMMPostMean x y z g μ cov cov_η σ2_y,
        (genMMPostPrecision x z g cov cov_η σ2_y).toEuclideanLin
          (genMMPostMean x y z g μ cov cov_η σ2_y)⟫ / 2) =
      Real.exp (-(1 / 2 : ℝ) *
        (C0 - ⟪genMMPostMean x y z g μ cov cov_η σ2_y,
          (genMMPostPrecision x z g cov cov_η σ2_y).toEuclideanLin
            (genMMPostMean x y z g μ cov cov_η σ2_y)⟫)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hdet_cov, hσ_rpow, rpow_neg_half_eq_inv hcov.det_pos.le, hcovη_rpow, hgrp_rpow,
    div_eq_mul_inv ((genMMPostPrecision x z g cov cov_η σ2_y).det ^ (-(1 : ℝ) / 2)),
    mul_inv, mul_inv, mul_inv]
  calc _ = ((2 * Real.pi) ^ (-(Fintype.card κ : ℝ) / 2) *
          (2 * Real.pi) ^ ((Fintype.card κ : ℝ) / 2)) *
        ((genMMPostPrecision x z g cov cov_η σ2_y).det ^ (-(1 : ℝ) / 2) *
          (((2 * Real.pi * σ2_y) ^ ((Fintype.card Ω : ℝ) / 2))⁻¹ *
            (cov.det ^ ((1 : ℝ) / 2))⁻¹ * (cov_η.det ^ ((Fintype.card γ : ℝ) / 2))⁻¹ *
            (∏ j : γ, (genMMGroupPostPrecision z g cov_η σ2_y j).det ^ ((1 : ℝ) / 2))⁻¹)) *
        (Real.exp (-(1 / 2 : ℝ) * C0) *
          Real.exp (⟪genMMPostMean x y z g μ cov cov_η σ2_y,
            (genMMPostPrecision x z g cov cov_η σ2_y).toEuclideanLin
              (genMMPostMean x y z g μ cov cov_η σ2_y)⟫ / 2)) := by ring
    _ = _ := by rw [hπκ, hexp_comb]; ring

/-- **Closed-Form Log Integrated Likelihood (`eq:mm2_sol`, lines 230–231)**:
taking `Real.log` of `genMMIntegratedLikelihood` yields `genMMClosedFormLogIntegratedLikelihood`. -/
theorem log_genMMIntegratedLikelihood_eq_closedForm {Ω γ κ ι : Type*}
    [Fintype Ω] [Fintype γ] [DecidableEq γ] [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι]
    (x : Ω → EuclideanSpace ℝ κ) (y : Ω → ℝ) (z : Ω → EuclideanSpace ℝ ι)
    (g : Ω → γ) (μ : EuclideanSpace ℝ κ) {cov : Matrix κ κ ℝ} (hcov : cov.PosDef)
    {cov_η : Matrix ι ι ℝ} (hcov_η : cov_η.PosDef) {σ2_y : ℝ} (hσ2 : 0 < σ2_y) :
    Real.log (genMMIntegratedLikelihood x y z g μ cov cov_η σ2_y) =
      genMMClosedFormLogIntegratedLikelihood x y z g μ cov cov_η σ2_y := by
  have hC := posDef_genMMPostCov x z g hcov hcov_η hσ2
  rw [genMMIntegratedLikelihood_eq_closedForm x y z g μ hcov hcov_η hσ2]
  simp only [genMMClosedFormIntegratedLikelihood, genMMClosedFormLogIntegratedLikelihood]
  have hnum_pos : 0 < (genMMPostCov x z g cov cov_η σ2_y).det ^ ((1 : ℝ) / 2) :=
    Real.rpow_pos_of_pos hC.det_pos _
  have h1_pos : 0 < (2 * Real.pi * σ2_y) ^ ((Fintype.card Ω : ℝ) / 2) :=
    Real.rpow_pos_of_pos (by positivity) _
  have h2_pos : 0 < cov.det ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hcov.det_pos _
  have h3_pos : 0 < cov_η.det ^ ((Fintype.card γ : ℝ) / 2) :=
    Real.rpow_pos_of_pos hcov_η.det_pos _
  have h4_pos : 0 < ∏ j : γ, (genMMGroupPostPrecision z g cov_η σ2_y j).det ^ ((1 : ℝ) / 2) :=
    Finset.prod_pos fun j _ ↦
      Real.rpow_pos_of_pos (posDef_genMMGroupPostPrecision z g hcov_η hσ2 j).det_pos _
  have hden_pos : 0 < (2 * Real.pi * σ2_y) ^ ((Fintype.card Ω : ℝ) / 2) *
      cov.det ^ ((1 : ℝ) / 2) * cov_η.det ^ ((Fintype.card γ : ℝ) / 2) *
      ∏ j : γ, (genMMGroupPostPrecision z g cov_η σ2_y j).det ^ ((1 : ℝ) / 2) :=
    mul_pos (mul_pos (mul_pos h1_pos h2_pos) h3_pos) h4_pos
  rw [Real.log_mul (div_pos hnum_pos hden_pos).ne' (Real.exp_ne_zero _),
    Real.log_div hnum_pos.ne' hden_pos.ne',
    Real.log_mul (mul_pos (mul_pos h1_pos h2_pos) h3_pos).ne' h4_pos.ne',
    Real.log_mul (mul_pos h1_pos h2_pos).ne' h3_pos.ne',
    Real.log_mul h1_pos.ne' h2_pos.ne',
    Real.log_prod (fun j _ ↦
      (Real.rpow_pos_of_pos (posDef_genMMGroupPostPrecision z g hcov_η hσ2 j).det_pos _).ne'),
    Real.log_exp,
    Real.log_rpow hC.det_pos, Real.log_rpow (by positivity), Real.log_rpow hcov.det_pos,
    Real.log_rpow hcov_η.det_pos]
  simp_rw [fun j ↦ Real.log_rpow (posDef_genMMGroupPostPrecision z g hcov_η hσ2 j).det_pos]
  have hdet_inv : Real.log (genMMPostCov x z g cov cov_η σ2_y).det =
      -Real.log (genMMPostPrecision x z g cov cov_η σ2_y).det := by
    rw [show genMMPostCov x z g cov cov_η σ2_y = (genMMPostPrecision x z g cov cov_η σ2_y)⁻¹
        from rfl,
      Matrix.det_nonsing_inv, Ring.inverse_eq_inv', Real.log_inv]
  rw [hdet_inv, ← Finset.mul_sum]
  ring

end ClosedFormIntegration

end Papers.arxiv_2207_02144
