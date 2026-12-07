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

public import PaperLib.Probability.Kernel.DensityFilter
public import PaperLib.Probability.GraphicalModel.Gaussian
public import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Bayesian Linear Model Integrated Likelihood and Model Selection Criteria

Formalizes Sections 2.1 and 2.2 of Edinburgh, Ercole, and Eglen (`arXiv:2207.02144v3`):
the Gaussian observation likelihood, integrated likelihood over regression coefficients with a
multivariate normal prior, model evidence (marginal likelihood), Akaike information criterion
(AIC), Bayes factor, and the closed-form integrated likelihood (`eq:mu_tilde`, `eq:mm0_sol`)
derived via quadratic-form completion of squares and multivariate Gaussian integration.

## Main declarations

* `Papers.arxiv_2207_02144.integral_exp_neg_quad_add_inner`: exact multivariate Gaussian
  quadratic integral $\int \exp(-\tfrac{1}{2}\langle x, A x\rangle + \langle b, x\rangle)\,dx$
  for symmetric positive-definite $A$.
* `Papers.arxiv_2207_02144.linearLikelihood`,
  `Papers.arxiv_2207_02144.linearIntegratedLikelihood`,
  `Papers.arxiv_2207_02144.linearModelEvidence`,
  `Papers.arxiv_2207_02144.akaikeIC`,
  `Papers.arxiv_2207_02144.bayesFactor`,
  `Papers.arxiv_2207_02144.logBayesFactor`: Bayesian linear model definitions from Section 2.1.
* `Papers.arxiv_2207_02144.linearPostPrecision`,
  `Papers.arxiv_2207_02144.linearPostCov`,
  `Papers.arxiv_2207_02144.linearPostMean`,
  `Papers.arxiv_2207_02144.linearClosedFormIntegratedLikelihood`,
  `Papers.arxiv_2207_02144.linearClosedFormLogIntegratedLikelihood`: posterior parameters and
  closed-form integrated likelihood expressions (`eq:mu_tilde`, `eq:mm0_sol`).
* `Papers.arxiv_2207_02144.linearIntegratedLikelihood_eq_closedForm`,
  `Papers.arxiv_2207_02144.log_linearIntegratedLikelihood_eq_closedForm`,
  `Papers.arxiv_2207_02144.continuousBayesPosterior_linearLikelihood`: exact agreement of the
  marginalized Gaussian integral with the closed-form formulas of Section 2.2 and conjugate
  posterior Gaussian density.
* `Papers.arxiv_2207_02144.linearIntegratedLikelihood_sub_mean_translate`,
  `Papers.arxiv_2207_02144.erratum_priorMeanTranslation`: prior-mean elimination by
  $-\langle \mu, x_i\rangle$ observation shift and counterexample to the printed $+\mu^T x_{ij}$
  formula.

## Source correspondence

* `main.tex` (`arXiv:2207.02144v3`): Section 2.1 (,
  AIC, model evidence, Bayes factor, line 54 mean translation) and Section 2.2.

## Formalization Notes

* Section 2.1 (line 54): eliminating a prior mean $\mu$ maps $y_i \mapsto y_i - \mu^T x_i$, whereas
  the printed $y_{ij}' = y_{ij} + \mu^T x_{ij}$ alters the integrated likelihood (formalized in
  `linearIntegratedLikelihood_sub_mean_translate` and `erratum_priorMeanTranslation`).
-/

public section

open MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Real TauCeti.Probability
open scoped RealInnerProductSpace

namespace Papers.arxiv_2207_02144

section GaussianQuadraticIntegral

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Coordinate expansion of `⟪u, A.toEuclideanLin v⟫` on `EuclideanSpace ℝ κ`. -/
lemma inner_toEuclideanLin_eq_sum (A : Matrix κ κ ℝ) (u v : EuclideanSpace ℝ κ) :
    ⟪u, A.toEuclideanLin v⟫ = ∑ i : κ, ∑ j : κ, u.ofLp i * A i j * v.ofLp j := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Matrix.toEuclideanLin, Matrix.ofLp_toLpLin,
    Matrix.toLin'_apply, Matrix.mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Helper identity applying a matrix product via `Matrix.toEuclideanLin`. -/
lemma toEuclideanLin_mul_apply (A B : Matrix κ κ ℝ) (x : EuclideanSpace ℝ κ) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i
  simp [Matrix.toEuclideanLin, Matrix.mulVec_mulVec]

/-- Symmetry of `⟪u, A.toEuclideanLin v⟫` for a real Hermitian (symmetric) matrix `A`. -/
lemma inner_toEuclideanLin_symm {A : Matrix κ κ ℝ} (hA : A.IsHermitian)
    (u v : EuclideanSpace ℝ κ) :
    ⟪u, A.toEuclideanLin v⟫ = ⟪v, A.toEuclideanLin u⟫ := by
  rw [inner_toEuclideanLin_eq_sum, inner_toEuclideanLin_eq_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hji : A j i = A i j := by simpa using hA.apply i j
  rw [hji]; ring

/-- Cancellation `A.toEuclideanLin (A⁻¹.toEuclideanLin b) = b` for positive-definite `A`. -/
lemma toEuclideanLin_inv_right {A : Matrix κ κ ℝ} (hA : A.PosDef)
    (b : EuclideanSpace ℝ κ) :
    A.toEuclideanLin (A⁻¹.toEuclideanLin b) = b := by
  rw [← toEuclideanLin_mul_apply, Matrix.mul_nonsing_inv A hA.det_pos.ne'.isUnit]
  ext i
  simp [Matrix.toEuclideanLin]

/-- Cancellation `A⁻¹.toEuclideanLin (A.toEuclideanLin b) = b` for positive-definite `A`. -/
lemma toEuclideanLin_inv_left {A : Matrix κ κ ℝ} (hA : A.PosDef)
    (b : EuclideanSpace ℝ κ) :
    A⁻¹.toEuclideanLin (A.toEuclideanLin b) = b := by
  rw [← toEuclideanLin_mul_apply, Matrix.nonsing_inv_mul A hA.det_pos.ne'.isUnit]
  ext i
  simp [Matrix.toEuclideanLin]

/-- **Master Multivariate Gaussian Quadratic Integral**: for any symmetric positive-definite
precision matrix `A : Matrix κ κ ℝ` and linear shift `b : EuclideanSpace ℝ κ`, integrating
$\exp(-\tfrac{1}{2}\langle x, A x\rangle + \langle b, x\rangle)$ over `EuclideanSpace ℝ κ` yields
$(2\pi)^{|\kappa|/2} (\det A)^{-1/2} \exp(\tfrac{1}{2}\langle b, A^{-1} b\rangle)$. -/
theorem integral_exp_neg_quad_add_inner {A : Matrix κ κ ℝ} (hA : A.PosDef)
    (b : EuclideanSpace ℝ κ) :
    ∫ x : EuclideanSpace ℝ κ, Real.exp (-⟪x, A.toEuclideanLin x⟫ / 2 + ⟪b, x⟫) =
      (2 * Real.pi) ^ ((Fintype.card κ : ℝ) / 2) * A.det ^ (-(1 : ℝ) / 2) *
        Real.exp (⟪b, A⁻¹.toEuclideanLin b⟫ / 2) := by
  set S : Matrix κ κ ℝ := A⁻¹
  have hS : S.PosDef := hA.inv
  set μ : EuclideanSpace ℝ κ := S.toEuclideanLin b
  have hAμ : A.toEuclideanLin μ = b := toEuclideanLin_inv_right hA b
  have hSinv : S⁻¹ = A := Matrix.nonsing_inv_nonsing_inv A hA.det_pos.ne'.isUnit
  have hSdet : S.det ^ (-(1 : ℝ) / 2) = A.det ^ ((1 : ℝ) / 2) := by
    rw [show S = A⁻¹ from rfl, Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
      Real.inv_rpow hA.det_pos.le, ← Real.rpow_neg hA.det_pos.le]
    congr 1; ring
  have hquad_μ : ⟪μ, A.toEuclideanLin μ⟫ = ⟪b, S.toEuclideanLin b⟫ := by
    rw [hAμ, real_inner_comm]
  have hpoint : ∀ x : EuclideanSpace ℝ κ,
      Real.exp (-⟪x, A.toEuclideanLin x⟫ / 2 + ⟪b, x⟫) =
        ((2 * Real.pi) ^ ((Fintype.card κ : ℝ) / 2) * A.det ^ (-(1 : ℝ) / 2) *
          Real.exp (⟪b, S.toEuclideanLin b⟫ / 2)) *
          multivariateGaussianPDFReal μ S x := by
    intro x
    have hcomp := ProbabilityTheory.gaussian_completion_of_square_sub
      (A := A) hA.isHermitian (x := x) (b := b) (μ := μ) hAμ
    rw [multivariateGaussianPDFReal_def, hSinv, hSdet]
    have hπ : (2 * Real.pi) ^ ((Fintype.card κ : ℝ) / 2) *
        (2 * Real.pi) ^ (-(Fintype.card κ : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add (by positivity),
        show (Fintype.card κ : ℝ) / 2 + -(Fintype.card κ : ℝ) / 2 = 0 by ring, Real.rpow_zero]
    have hdet : A.det ^ (-(1 : ℝ) / 2) * A.det ^ ((1 : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add hA.det_pos, show -(1 : ℝ) / 2 + 1 / 2 = 0 by ring, Real.rpow_zero]
    calc Real.exp (-⟪x, A.toEuclideanLin x⟫ / 2 + ⟪b, x⟫)
        = Real.exp (⟪b, S.toEuclideanLin b⟫ / 2) *
            Real.exp (-⟪x - μ, A.toEuclideanLin (x - μ)⟫ / 2) := by
          rw [← Real.exp_add]; congr 1; linarith [hcomp, hquad_μ]
      _ = 1 * 1 * Real.exp (⟪b, S.toEuclideanLin b⟫ / 2) *
            Real.exp (-⟪x - μ, A.toEuclideanLin (x - μ)⟫ / 2) := by ring
      _ = ((2 * Real.pi) ^ ((Fintype.card κ : ℝ) / 2) *
            (2 * Real.pi) ^ (-(Fintype.card κ : ℝ) / 2)) *
          (A.det ^ (-(1 : ℝ) / 2) * A.det ^ ((1 : ℝ) / 2)) *
          Real.exp (⟪b, S.toEuclideanLin b⟫ / 2) *
          Real.exp (-⟪x - μ, A.toEuclideanLin (x - μ)⟫ / 2) := by rw [hπ, hdet]
      _ = _ := by ring
  simp_rw [hpoint]
  rw [integral_const_mul,
    PaperLib.ProbabilityTheory.integral_multivariateGaussianPDFReal_eq_one μ hS, mul_one]

/-- Integrability of $\exp(-\tfrac{1}{2}\langle x, A x\rangle + \langle b, x\rangle)$ for
symmetric positive-definite `A`. -/
theorem integrable_exp_neg_quad_add_inner {A : Matrix κ κ ℝ} (hA : A.PosDef)
    (b : EuclideanSpace ℝ κ) :
    Integrable (fun x : EuclideanSpace ℝ κ ↦ Real.exp (-⟪x, A.toEuclideanLin x⟫ / 2 + ⟪b, x⟫)) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_exp_neg_quad_add_inner hA b]
  have hdet : 0 < A.det := hA.det_pos
  positivity

end GaussianQuadraticIntegral

section LinearModelDefs

/-- **Gaussian Linear Model Likelihood** (`eq:lm`): for observations `(y i, x i)` ($i \in \Omega$),
regression coefficient vector `β : EuclideanSpace ℝ κ`, and noise variance `σ2 > 0`,
$$p(\mathcal{D} \mid \mathcal{M}, \beta, \sigma^2) =
  \prod_{i \in \Omega} \frac{1}{\sqrt{2\pi\sigma^2}}
  \exp\left(-\frac{(y_i - \langle \beta, x_i\rangle)^2}{2\sigma^2}\right).$$ -/
noncomputable def linearLikelihood {Ω κ : Type*} [Fintype Ω] [Fintype κ]
    (x : Ω → EuclideanSpace ℝ κ) (y : Ω → ℝ) (β : EuclideanSpace ℝ κ) (σ2 : ℝ) : ℝ :=
  ∏ i : Ω, (Real.sqrt (2 * Real.pi * σ2))⁻¹ *
    Real.exp (-(y i - ⟪β, x i⟫) ^ 2 / (2 * σ2))

/-- Definitional equation for `linearLikelihood`. -/
theorem linearLikelihood_def {Ω κ : Type*} [Fintype Ω] [Fintype κ]
    (x : Ω → EuclideanSpace ℝ κ) (y : Ω → ℝ) (β : EuclideanSpace ℝ κ) (σ2 : ℝ) :
    linearLikelihood x y β σ2 =
      ∏ i : Ω, (Real.sqrt (2 * Real.pi * σ2))⁻¹ *
        Real.exp (-(y i - ⟪β, x i⟫) ^ 2 / (2 * σ2)) := by rfl

/-- Product-factorized form of `linearLikelihood` for `0 < σ2` (Section 2.2, line 98). -/
theorem linearLikelihood_eq_rpow_mul_exp {Ω κ : Type*} [Fintype Ω] [Fintype κ]
    (x : Ω → EuclideanSpace ℝ κ) (y : Ω → ℝ) (β : EuclideanSpace ℝ κ) {σ2 : ℝ} (hσ2 : 0 < σ2) :
    linearLikelihood x y β σ2 =
      (2 * Real.pi * σ2) ^ (-(Fintype.card Ω : ℝ) / 2) *
        Real.exp (-((∑ i : Ω, (y i - ⟪β, x i⟫) ^ 2) / (2 * σ2))) := by
  rw [linearLikelihood_def, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    ← Real.exp_sum]
  have h1 : ((Real.sqrt (2 * Real.pi * σ2))⁻¹) ^ Fintype.card Ω =
      (2 * Real.pi * σ2) ^ (-(Fintype.card Ω : ℝ) / 2) := by
    rw [inv_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity), ← Real.rpow_neg (by positivity)]
    congr 1; ring
  have h2 : (∑ i : Ω, -(y i - ⟪β, x i⟫) ^ 2 / (2 * σ2)) =
      -((∑ i : Ω, (y i - ⟪β, x i⟫) ^ 2) / (2 * σ2)) := by
    simp only [neg_div, Finset.sum_neg_distrib, ← Finset.sum_div]
  rw [h1, h2]

/-- **Integrated Likelihood for the Bayesian Linear Model** (Section 2.1, line 59):
$$p(\mathcal{D} \mid \mathcal{M}, \sigma^2) =
  \int_{\mathbb{R}^d} p(\mathcal{D} \mid \mathcal{M}, \beta, \sigma^2)\,
  p(\beta \mid \mathcal{M})\, d\beta$$
under Gaussian prior $\beta \sim \mathcal{N}(\mu, \Sigma)$. -/
noncomputable def linearIntegratedLikelihood {Ω κ : Type*} [Fintype Ω] [Fintype κ] [DecidableEq κ]
    (x : Ω → EuclideanSpace ℝ κ) (y : Ω → ℝ) (μ : EuclideanSpace ℝ κ)
    (cov : Matrix κ κ ℝ) (σ2 : ℝ) : ℝ :=
  ∫ β : EuclideanSpace ℝ κ, linearLikelihood x y β σ2 *
    multivariateGaussianPDFReal μ cov β

/-- Definitional equation for `linearIntegratedLikelihood`. -/
theorem linearIntegratedLikelihood_def {Ω κ : Type*} [Fintype Ω] [Fintype κ] [DecidableEq κ]
    (x : Ω → EuclideanSpace ℝ κ) (y : Ω → ℝ) (μ : EuclideanSpace ℝ κ)
    (cov : Matrix κ κ ℝ) (σ2 : ℝ) :
    linearIntegratedLikelihood x y μ cov σ2 =
      ∫ β : EuclideanSpace ℝ κ, linearLikelihood x y β σ2 *
        multivariateGaussianPDFReal μ cov β := by rfl

/-- **Model Evidence (Marginal Likelihood)** (Section 2.1, line 60): integrating the integrated
likelihood against a prior density `pVar` on the variance parameter $\sigma^2$. -/
noncomputable def linearModelEvidence {Ω κ : Type*} [Fintype Ω] [Fintype κ] [DecidableEq κ]
    (x : Ω → EuclideanSpace ℝ κ) (y : Ω → ℝ) (μ : EuclideanSpace ℝ κ)
    (cov : Matrix κ κ ℝ) (pVar : ℝ → ℝ) : ℝ :=
  ∫ σ2 : ℝ, linearIntegratedLikelihood x y μ cov σ2 * pVar σ2

/-- Definitional equation for `linearModelEvidence`. -/
theorem linearModelEvidence_def {Ω κ : Type*} [Fintype Ω] [Fintype κ] [DecidableEq κ]
    (x : Ω → EuclideanSpace ℝ κ) (y : Ω → ℝ) (μ : EuclideanSpace ℝ κ)
    (cov : Matrix κ κ ℝ) (pVar : ℝ → ℝ) :
    linearModelEvidence x y μ cov pVar =
      ∫ σ2 : ℝ, linearIntegratedLikelihood x y μ cov σ2 * pVar σ2 := by rfl

/-- **Akaike Information Criterion (AIC)** (Section 2.1, line 61):
$\mathrm{AIC} = 2k - 2\max_{\theta \in \Theta} \log p(\mathcal{D} \mid \mathcal{M}, \theta)$,
parameterized by the unconstrained parameter count `k` and maximized log-likelihood `maxLogLik`. -/
def akaikeIC (k : ℕ) (maxLogLik : ℝ) : ℝ :=
  2 * (k : ℝ) - 2 * maxLogLik

/-- Definitional equation for `akaikeIC`. -/
theorem akaikeIC_def (k : ℕ) (maxLogLik : ℝ) :
    akaikeIC k maxLogLik = 2 * (k : ℝ) - 2 * maxLogLik := by rfl

/-- **Bayes Factor** comparing model evidence `ev₁` against `ev₂` (Section 2.1, line 91):
$\mathrm{BF}_{12} = p(\mathcal{D} \mid \mathcal{M}_1) / p(\mathcal{D} \mid \mathcal{M}_2)$. -/
noncomputable def bayesFactor (ev₁ ev₂ : ℝ) : ℝ :=
  ev₁ / ev₂

/-- Definitional equation for `bayesFactor`. -/
theorem bayesFactor_def (ev₁ ev₂ : ℝ) : bayesFactor ev₁ ev₂ = ev₁ / ev₂ := by rfl

/-- **Log Bayes Factor** $\log \mathrm{BF}_{12} = \log p(\mathcal{D} \mid \mathcal{M}_1) -
\log p(\mathcal{D} \mid \mathcal{M}_2)$. -/
noncomputable def logBayesFactor (ev₁ ev₂ : ℝ) : ℝ :=
  Real.log ev₁ - Real.log ev₂

/-- Definitional equation for `logBayesFactor`. -/
theorem logBayesFactor_def (ev₁ ev₂ : ℝ) :
    logBayesFactor ev₁ ev₂ = Real.log ev₁ - Real.log ev₂ := by rfl

/-- Log Bayes factor equals `Real.log (bayesFactor ev₁ ev₂)` for positive model evidences. -/
theorem log_bayesFactor_eq {ev₁ ev₂ : ℝ} (h₁ : 0 < ev₁) (h₂ : 0 < ev₂) :
    Real.log (bayesFactor ev₁ ev₂) = logBayesFactor ev₁ ev₂ :=
  Real.log_div h₁.ne' h₂.ne'

/-- **Posterior Precision Matrix** $\tilde{\Sigma}^{-1}(\sigma^2) =
\Sigma^{-1} + \frac{1}{\sigma^2}\sum_i x_i x_i^T$ (`eq:mu_tilde`). -/
noncomputable def linearPostPrecision {Ω κ : Type*} [Fintype Ω] [Fintype κ] [DecidableEq κ]
    (x : Ω → EuclideanSpace ℝ κ) (cov : Matrix κ κ ℝ) (σ2 : ℝ) : Matrix κ κ ℝ :=
  cov⁻¹ + σ2⁻¹ • ∑ i : Ω, Matrix.vecMulVec (x i).ofLp (x i).ofLp

/-- Definitional equation for `linearPostPrecision`. -/
theorem linearPostPrecision_def {Ω κ : Type*} [Fintype Ω] [Fintype κ] [DecidableEq κ]
    (x : Ω → EuclideanSpace ℝ κ) (cov : Matrix κ κ ℝ) (σ2 : ℝ) :
    linearPostPrecision x cov σ2 =
      cov⁻¹ + σ2⁻¹ • ∑ i : Ω, Matrix.vecMulVec (x i).ofLp (x i).ofLp := by rfl

/-- **Posterior Covariance Matrix** $\tilde{\Sigma}(\sigma^2) = (\tilde{\Sigma}^{-1})^{-1}$. -/
noncomputable def linearPostCov {Ω κ : Type*} [Fintype Ω] [Fintype κ] [DecidableEq κ]
    (x : Ω → EuclideanSpace ℝ κ) (cov : Matrix κ κ ℝ) (σ2 : ℝ) : Matrix κ κ ℝ :=
  (linearPostPrecision x cov σ2)⁻¹

/-- Definitional equation for `linearPostCov`. -/
theorem linearPostCov_def {Ω κ : Type*} [Fintype Ω] [Fintype κ] [DecidableEq κ]
    (x : Ω → EuclideanSpace ℝ κ) (cov : Matrix κ κ ℝ) (σ2 : ℝ) :
    linearPostCov x cov σ2 = (linearPostPrecision x cov σ2)⁻¹ := by rfl

/-- **Posterior Mean Vector** $\tilde{\mu}(\sigma^2) =
\tilde{\Sigma}(\Sigma^{-1}\mu + \frac{1}{\sigma^2}\sum_i y_i x_i)$ (`eq:mu_tilde`). -/
noncomputable def linearPostMean {Ω κ : Type*} [Fintype Ω] [Fintype κ] [DecidableEq κ]
    (x : Ω → EuclideanSpace ℝ κ) (y : Ω → ℝ) (μ : EuclideanSpace ℝ κ)
    (cov : Matrix κ κ ℝ) (σ2 : ℝ) : EuclideanSpace ℝ κ :=
  (linearPostCov x cov σ2).toEuclideanLin
    (cov⁻¹.toEuclideanLin μ + σ2⁻¹ • ∑ i : Ω, y i • x i)

/-- Definitional equation for `linearPostMean`. -/
theorem linearPostMean_def {Ω κ : Type*} [Fintype Ω] [Fintype κ] [DecidableEq κ]
    (x : Ω → EuclideanSpace ℝ κ) (y : Ω → ℝ) (μ : EuclideanSpace ℝ κ)
    (cov : Matrix κ κ ℝ) (σ2 : ℝ) :
    linearPostMean x y μ cov σ2 =
      (linearPostCov x cov σ2).toEuclideanLin
        (cov⁻¹.toEuclideanLin μ + σ2⁻¹ • ∑ i : Ω, y i • x i) := by rfl

/-- **Closed-Form Integrated Likelihood** for the linear model (Section 2.2, line 102):
$$\frac{|\tilde{\Sigma}|^{1/2}}{(2\pi\sigma^2)^{n/2} |\Sigma|^{1/2}}
  \exp\left(-\frac{1}{2}\left(\mu^T \Sigma^{-1}\mu + \frac{1}{\sigma^2}\sum_i y_i^2 -
  \tilde{\mu}^T \tilde{\Sigma}^{-1}\tilde{\mu}\right)\right).$$ -/
noncomputable def linearClosedFormIntegratedLikelihood {Ω κ : Type*}
    [Fintype Ω] [Fintype κ] [DecidableEq κ]
    (x : Ω → EuclideanSpace ℝ κ) (y : Ω → ℝ) (μ : EuclideanSpace ℝ κ)
    (cov : Matrix κ κ ℝ) (σ2 : ℝ) : ℝ :=
  let S_tilde := linearPostCov x cov σ2
  let S_tilde_inv := linearPostPrecision x cov σ2
  let μ_tilde := linearPostMean x y μ cov σ2
  (S_tilde.det ^ ((1 : ℝ) / 2) /
      ((2 * Real.pi * σ2) ^ ((Fintype.card Ω : ℝ) / 2) * cov.det ^ ((1 : ℝ) / 2))) *
    Real.exp (-(1 / 2 : ℝ) *
      (⟪μ, cov⁻¹.toEuclideanLin μ⟫ + σ2⁻¹ * (∑ i : Ω, y i ^ 2) -
        ⟪μ_tilde, S_tilde_inv.toEuclideanLin μ_tilde⟫))

/-- Definitional equation for `linearClosedFormIntegratedLikelihood`. -/
theorem linearClosedFormIntegratedLikelihood_def {Ω κ : Type*}
    [Fintype Ω] [Fintype κ] [DecidableEq κ]
    (x : Ω → EuclideanSpace ℝ κ) (y : Ω → ℝ) (μ : EuclideanSpace ℝ κ)
    (cov : Matrix κ κ ℝ) (σ2 : ℝ) :
    linearClosedFormIntegratedLikelihood x y μ cov σ2 =
      ((linearPostCov x cov σ2).det ^ ((1 : ℝ) / 2) /
          ((2 * Real.pi * σ2) ^ ((Fintype.card Ω : ℝ) / 2) * cov.det ^ ((1 : ℝ) / 2))) *
        Real.exp (-(1 / 2 : ℝ) *
          (⟪μ, cov⁻¹.toEuclideanLin μ⟫ + σ2⁻¹ * (∑ i : Ω, y i ^ 2) -
            ⟪linearPostMean x y μ cov σ2,
              (linearPostPrecision x cov σ2).toEuclideanLin
                (linearPostMean x y μ cov σ2)⟫)) := by rfl

/-- **Closed-Form Log Integrated Likelihood** for the linear model (`eq:mm0_sol`, line 110):
$$-\frac{1}{2}\left(\log |\tilde{\Sigma}^{-1}| + \log |\Sigma| + n\log(2\pi\sigma^2) +
  \mu^T \Sigma^{-1}\mu + \frac{1}{\sigma^2}\sum_i y_i^2 -
  \tilde{\mu}^T \tilde{\Sigma}^{-1}\tilde{\mu}\right).$$ -/
noncomputable def linearClosedFormLogIntegratedLikelihood {Ω κ : Type*}
    [Fintype Ω] [Fintype κ] [DecidableEq κ]
    (x : Ω → EuclideanSpace ℝ κ) (y : Ω → ℝ) (μ : EuclideanSpace ℝ κ)
    (cov : Matrix κ κ ℝ) (σ2 : ℝ) : ℝ :=
  let S_tilde_inv := linearPostPrecision x cov σ2;
  let μ_tilde := linearPostMean x y μ cov σ2;
  -(1 / 2 : ℝ) *
    (Real.log S_tilde_inv.det + Real.log cov.det +
      (Fintype.card Ω : ℝ) * Real.log (2 * Real.pi * σ2) +
      ⟪μ, cov⁻¹.toEuclideanLin μ⟫ + σ2⁻¹ * (∑ i : Ω, y i ^ 2) -
      ⟪μ_tilde, S_tilde_inv.toEuclideanLin μ_tilde⟫)

/-- Definitional equation for `linearClosedFormLogIntegratedLikelihood`. -/
theorem linearClosedFormLogIntegratedLikelihood_def {Ω κ : Type*}
    [Fintype Ω] [Fintype κ] [DecidableEq κ]
    (x : Ω → EuclideanSpace ℝ κ) (y : Ω → ℝ) (μ : EuclideanSpace ℝ κ)
    (cov : Matrix κ κ ℝ) (σ2 : ℝ) :
    linearClosedFormLogIntegratedLikelihood x y μ cov σ2 =
      -(1 / 2 : ℝ) *
        (Real.log (linearPostPrecision x cov σ2).det + Real.log cov.det +
          (Fintype.card Ω : ℝ) * Real.log (2 * Real.pi * σ2) +
          ⟪μ, cov⁻¹.toEuclideanLin μ⟫ + σ2⁻¹ * (∑ i : Ω, y i ^ 2) -
          ⟪linearPostMean x y μ cov σ2,
            (linearPostPrecision x cov σ2).toEuclideanLin
              (linearPostMean x y μ cov σ2)⟫) := by rfl

end LinearModelDefs

section LinearModelTheorems

/-- Sum of a positive-definite matrix and a positive-semidefinite matrix is positive definite. -/
lemma posDef_add_posSemidef {κ : Type*} {A B : Matrix κ κ ℝ}
    (hA : A.PosDef) (hB : B.PosSemidef) : (A + B).PosDef := by
  refine ⟨hA.1.add hB.1, fun x hx ↦ ?_⟩
  have h1 := hA.2 hx
  have h2 := hB.2 x
  simp only [Finsupp.sum, star_trivial, Matrix.add_apply, mul_add, add_mul,
    Finset.sum_add_distrib] at h1 h2 ⊢
  linarith

/-- Rank-one outer product `vecMulVec v v` is positive semidefinite for any `v : κ → ℝ`. -/
lemma posSemidef_vecMulVec_self {κ : Type*} (v : κ → ℝ) :
    (Matrix.vecMulVec v v).PosSemidef := by
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j; simp [Matrix.vecMulVec_apply, mul_comm]
  · simp only [Finsupp.sum, star_trivial, Matrix.vecMulVec_apply]
    have hrew : (∑ j ∈ x.support, ∑ i ∈ x.support, x j * (v j * v i) * x i) =
        (∑ i ∈ x.support, x i * v i) ^ 2 := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hrew]
    exact sq_nonneg _

/-- Quadratic form of `vecMulVec v v` equals `⟪x, v⟫ ^ 2`. -/
lemma inner_vecMulVec_toEuclideanLin {κ : Type*} [Fintype κ] [DecidableEq κ]
    (v x : EuclideanSpace ℝ κ) :
    ⟪x, (Matrix.vecMulVec v.ofLp v.ofLp).toEuclideanLin x⟫ = ⟪x, v⟫ ^ 2 := by
  rw [inner_toEuclideanLin_eq_sum, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Matrix.vecMulVec_apply]
  rw [sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- The posterior precision matrix `linearPostPrecision` is symmetric positive definite whenever
`cov.PosDef` and `0 < σ2`. -/
theorem posDef_linearPostPrecision {Ω κ : Type*} [Fintype Ω] [Fintype κ] [DecidableEq κ]
    (x : Ω → EuclideanSpace ℝ κ) {cov : Matrix κ κ ℝ} (hcov : cov.PosDef)
    {σ2 : ℝ} (hσ2 : 0 < σ2) :
    (linearPostPrecision x cov σ2).PosDef := by
  have hsum : (∑ i : Ω, Matrix.vecMulVec (x i).ofLp (x i).ofLp).PosSemidef :=
    Matrix.posSemidef_sum Finset.univ fun i _ ↦ posSemidef_vecMulVec_self (x i).ofLp
  exact posDef_add_posSemidef hcov.inv (hsum.smul (inv_nonneg.mpr hσ2.le))

/-- The posterior covariance matrix `linearPostCov` is symmetric positive definite whenever
`cov.PosDef` and `0 < σ2`. -/
theorem posDef_linearPostCov {Ω κ : Type*} [Fintype Ω] [Fintype κ] [DecidableEq κ]
    (x : Ω → EuclideanSpace ℝ κ) {cov : Matrix κ κ ℝ} (hcov : cov.PosDef)
    {σ2 : ℝ} (hσ2 : 0 < σ2) :
    (linearPostCov x cov σ2).PosDef :=
  (posDef_linearPostPrecision x hcov hσ2).inv

/-- **Quadratic-Form Expansion & Completion of Squares** for the single-level Bayesian linear
model (Section 2.2, lines 98–102):
$$(\beta - \mu)^T \Sigma^{-1}(\beta - \mu) + \frac{1}{\sigma^2}\sum_i (y_i - \beta^T x_i)^2
  = \langle \beta, \tilde{\Sigma}^{-1} \beta\rangle -
    2\langle \Sigma^{-1}\mu + \sigma^{-2}\sum_i y_i x_i, \beta\rangle +
    \mu^T \Sigma^{-1}\mu + \frac{1}{\sigma^2}\sum_i y_i^2.$$ -/
theorem linear_quad_form_expand {Ω κ : Type*} [Fintype Ω] [Fintype κ] [DecidableEq κ]
    (x : Ω → EuclideanSpace ℝ κ) (y : Ω → ℝ) (μ : EuclideanSpace ℝ κ)
    {cov : Matrix κ κ ℝ} (hcov : cov.PosDef) (β : EuclideanSpace ℝ κ) (σ2 : ℝ) :
    ⟪β - μ, cov⁻¹.toEuclideanLin (β - μ)⟫ +
        σ2⁻¹ * ∑ i : Ω, (y i - ⟪β, x i⟫) ^ 2 =
      ⟪β, (linearPostPrecision x cov σ2).toEuclideanLin β⟫ -
        2 * ⟪cov⁻¹.toEuclideanLin μ + σ2⁻¹ • ∑ i : Ω, y i • x i, β⟫ +
        ⟪μ, cov⁻¹.toEuclideanLin μ⟫ + σ2⁻¹ * ∑ i : Ω, y i ^ 2 := by
  have hsym := inner_toEuclideanLin_symm hcov.inv.isHermitian β μ
  have h1 : ⟪β - μ, cov⁻¹.toEuclideanLin (β - μ)⟫ =
      ⟪β, cov⁻¹.toEuclideanLin β⟫ - 2 * ⟪cov⁻¹.toEuclideanLin μ, β⟫ +
        ⟪μ, cov⁻¹.toEuclideanLin μ⟫ := by
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, ← hsym,
      real_inner_comm β (cov⁻¹.toEuclideanLin μ)]
    ring
  have h2 : ∑ i : Ω, (y i - ⟪β, x i⟫) ^ 2 =
      (∑ i : Ω, ⟪β, x i⟫ ^ 2) - 2 * ⟪∑ i : Ω, y i • x i, β⟫ + ∑ i : Ω, y i ^ 2 := by
    simp_rw [sub_sq]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_inner]
    simp_rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm _ β, mul_assoc,
      ← Finset.mul_sum]
    ring
  have h3 : ⟪β, (linearPostPrecision x cov σ2).toEuclideanLin β⟫ =
      ⟪β, cov⁻¹.toEuclideanLin β⟫ + σ2⁻¹ * ∑ i : Ω, ⟪β, x i⟫ ^ 2 := by
    rw [inner_toEuclideanLin_eq_sum]
    have hmat : ∀ i j : κ, linearPostPrecision x cov σ2 i j =
        cov⁻¹ i j + σ2⁻¹ * ∑ k : Ω, Matrix.vecMulVec (x k).ofLp (x k).ofLp i j :=
      fun i j ↦ by simp [linearPostPrecision, Matrix.sum_apply]
    simp_rw [hmat]
    have hsplit : ∑ i : κ, ∑ j : κ,
        β.ofLp i * (cov⁻¹ i j + σ2⁻¹ * ∑ k : Ω, Matrix.vecMulVec (x k).ofLp (x k).ofLp i j) *
          β.ofLp j =
        (∑ i : κ, ∑ j : κ, β.ofLp i * cov⁻¹ i j * β.ofLp j) +
          σ2⁻¹ * ∑ k : Ω, ∑ i : κ, ∑ j : κ,
            β.ofLp i * Matrix.vecMulVec (x k).ofLp (x k).ofLp i j * β.ofLp j := by
      have hterm : ∀ i j : κ,
          β.ofLp i * (cov⁻¹ i j + σ2⁻¹ * ∑ k : Ω, Matrix.vecMulVec (x k).ofLp (x k).ofLp i j) *
            β.ofLp j =
          β.ofLp i * cov⁻¹ i j * β.ofLp j +
            ∑ k : Ω, σ2⁻¹ * (β.ofLp i * Matrix.vecMulVec (x k).ofLp (x k).ofLp i j *
              β.ofLp j) := by
        intro i j
        rw [Finset.mul_sum, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
        have h1 : ∀ k : Ω,
            β.ofLp i * (σ2⁻¹ * Matrix.vecMulVec (x k).ofLp (x k).ofLp i j) * β.ofLp j =
            σ2⁻¹ * (β.ofLp i * Matrix.vecMulVec (x k).ofLp (x k).ofLp i j * β.ofLp j) :=
          fun k ↦ by ring
        simp_rw [h1]
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      congr 1
      calc ∑ i : κ, ∑ j : κ, ∑ k : Ω,
              β.ofLp i * Matrix.vecMulVec (x k).ofLp (x k).ofLp i j * β.ofLp j
          = ∑ j : κ, ∑ i : κ, ∑ k : Ω,
              β.ofLp i * Matrix.vecMulVec (x k).ofLp (x k).ofLp i j * β.ofLp j :=
            Finset.sum_comm
        _ = ∑ j : κ, ∑ k : Ω, ∑ i : κ,
              β.ofLp i * Matrix.vecMulVec (x k).ofLp (x k).ofLp i j * β.ofLp j :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ k : Ω, ∑ j : κ, ∑ i : κ,
              β.ofLp i * Matrix.vecMulVec (x k).ofLp (x k).ofLp i j * β.ofLp j :=
            Finset.sum_comm
        _ = ∑ k : Ω, ∑ i : κ, ∑ j : κ,
              β.ofLp i * Matrix.vecMulVec (x k).ofLp (x k).ofLp i j * β.ofLp j :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hsplit, ← inner_toEuclideanLin_eq_sum]
    congr 2
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← inner_toEuclideanLin_eq_sum, inner_vecMulVec_toEuclideanLin]
  rw [h1, h2, h3, inner_add_left, inner_smul_left, RCLike.conj_to_real]
  ring

/-- **Completed-Square Form** (Section 2.2, line 102):
$$(\beta - \mu)^T \Sigma^{-1}(\beta - \mu) + \frac{1}{\sigma^2}\sum_i (y_i - \beta^T x_i)^2
  = (\beta - \tilde{\mu})^T \tilde{\Sigma}^{-1} (\beta - \tilde{\mu}) +
    \mu^T \Sigma^{-1}\mu + \frac{1}{\sigma^2}\sum_i y_i^2 -
    \tilde{\mu}^T \tilde{\Sigma}^{-1}\tilde{\mu}.$$ -/
theorem linear_quad_form_completed {Ω κ : Type*} [Fintype Ω] [Fintype κ] [DecidableEq κ]
    (x : Ω → EuclideanSpace ℝ κ) (y : Ω → ℝ) (μ : EuclideanSpace ℝ κ)
    {cov : Matrix κ κ ℝ} (hcov : cov.PosDef) (β : EuclideanSpace ℝ κ)
    {σ2 : ℝ} (hσ2 : 0 < σ2) :
    ⟪β - μ, cov⁻¹.toEuclideanLin (β - μ)⟫ +
        σ2⁻¹ * ∑ i : Ω, (y i - ⟪β, x i⟫) ^ 2 =
      ⟪β - linearPostMean x y μ cov σ2,
        (linearPostPrecision x cov σ2).toEuclideanLin (β - linearPostMean x y μ cov σ2)⟫ +
        ⟪μ, cov⁻¹.toEuclideanLin μ⟫ + σ2⁻¹ * ∑ i : Ω, y i ^ 2 -
        ⟪linearPostMean x y μ cov σ2,
          (linearPostPrecision x cov σ2).toEuclideanLin (linearPostMean x y μ cov σ2)⟫ := by
  have hP := posDef_linearPostPrecision x hcov hσ2
  have hPμ : (linearPostPrecision x cov σ2).toEuclideanLin (linearPostMean x y μ cov σ2) =
      cov⁻¹.toEuclideanLin μ + σ2⁻¹ • ∑ i : Ω, y i • x i :=
    toEuclideanLin_inv_right hP _
  have hcomp := ProbabilityTheory.gaussian_completion_of_square_sub
    (A := linearPostPrecision x cov σ2) hP.isHermitian (x := β)
    (b := cov⁻¹.toEuclideanLin μ + σ2⁻¹ • ∑ i : Ω, y i • x i)
    (μ := linearPostMean x y μ cov σ2) hPμ
  linarith [linear_quad_form_expand x y μ hcov β σ2, hcomp]

/-- **Closed-Form Integrated Likelihood for the Bayesian Linear Model** (Section 2.2, line 102):
integrating out $\beta \in \mathbb{R}^d$ against $\mathcal{N}(\mu, \Sigma)$ yields
`linearClosedFormIntegratedLikelihood`. -/
theorem linearIntegratedLikelihood_eq_closedForm {Ω κ : Type*}
    [Fintype Ω] [Fintype κ] [DecidableEq κ]
    (x : Ω → EuclideanSpace ℝ κ) (y : Ω → ℝ) (μ : EuclideanSpace ℝ κ)
    {cov : Matrix κ κ ℝ} (hcov : cov.PosDef) {σ2 : ℝ} (hσ2 : 0 < σ2) :
    linearIntegratedLikelihood x y μ cov σ2 =
      linearClosedFormIntegratedLikelihood x y μ cov σ2 := by
  have hP := posDef_linearPostPrecision x hcov hσ2
  set P := linearPostPrecision x cov σ2
  set b : EuclideanSpace ℝ κ := cov⁻¹.toEuclideanLin μ + σ2⁻¹ • ∑ i : Ω, y i • x i
  have hμ_tilde : linearPostMean x y μ cov σ2 = P⁻¹.toEuclideanLin b := rfl
  have hdet_cov : (linearPostCov x cov σ2).det ^ ((1 : ℝ) / 2) = P.det ^ (-(1 : ℝ) / 2) := by
    rw [show linearPostCov x cov σ2 = P⁻¹ from rfl, Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
      Real.inv_rpow hP.det_pos.le, ← Real.rpow_neg hP.det_pos.le]
    congr 1; ring
  have hquad_b : ⟪b, P⁻¹.toEuclideanLin b⟫ =
      ⟪linearPostMean x y μ cov σ2, P.toEuclideanLin (linearPostMean x y μ cov σ2)⟫ := by
    rw [hμ_tilde, toEuclideanLin_inv_right hP b, real_inner_comm]
  have hσ_rpow : (2 * Real.pi * σ2) ^ (-(Fintype.card Ω : ℝ) / 2) =
      ((2 * Real.pi * σ2) ^ ((Fintype.card Ω : ℝ) / 2))⁻¹ := by
    rw [← Real.rpow_neg (by positivity)]
    congr 1; ring
  have hinteg : ∀ β : EuclideanSpace ℝ κ,
      linearLikelihood x y β σ2 * multivariateGaussianPDFReal μ cov β =
        ((2 * Real.pi * σ2) ^ (-(Fintype.card Ω : ℝ) / 2) *
          (2 * Real.pi) ^ (-(Fintype.card κ : ℝ) / 2) *
          cov.det ^ (-(1 : ℝ) / 2) *
          Real.exp (-(1 / 2 : ℝ) *
            (⟪μ, cov⁻¹.toEuclideanLin μ⟫ + σ2⁻¹ * ∑ i : Ω, y i ^ 2))) *
          Real.exp (-⟪β, P.toEuclideanLin β⟫ / 2 + ⟪b, β⟫) := by
    intro β
    rw [linearLikelihood_eq_rpow_mul_exp x y β hσ2, multivariateGaussianPDFReal_def]
    have hq := linear_quad_form_expand x y μ hcov β σ2
    have hexp : Real.exp (-((∑ i : Ω, (y i - ⟪β, x i⟫) ^ 2) / (2 * σ2))) *
        Real.exp (-⟪β - μ, cov⁻¹.toEuclideanLin (β - μ)⟫ / 2) =
        Real.exp (-(1 / 2 : ℝ) *
          (⟪μ, cov⁻¹.toEuclideanLin μ⟫ + σ2⁻¹ * ∑ i : Ω, y i ^ 2)) *
          Real.exp (-⟪β, P.toEuclideanLin β⟫ / 2 + ⟪b, β⟫) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      have hdiv : (∑ i : Ω, (y i - ⟪β, x i⟫) ^ 2) / (2 * σ2) =
          (1 / 2 : ℝ) * (σ2⁻¹ * ∑ i : Ω, (y i - ⟪β, x i⟫) ^ 2) := by ring
      linarith [hq, hdiv]
    calc ((2 * Real.pi * σ2) ^ (-(Fintype.card Ω : ℝ) / 2) *
            Real.exp (-((∑ i : Ω, (y i - ⟪β, x i⟫) ^ 2) / (2 * σ2)))) *
          ((2 * Real.pi) ^ (-(Fintype.card κ : ℝ) / 2) * cov.det ^ (-(1 : ℝ) / 2) *
            Real.exp (-⟪β - μ, cov⁻¹.toEuclideanLin (β - μ)⟫ / 2))
        = ((2 * Real.pi * σ2) ^ (-(Fintype.card Ω : ℝ) / 2) *
            (2 * Real.pi) ^ (-(Fintype.card κ : ℝ) / 2) * cov.det ^ (-(1 : ℝ) / 2)) *
          (Real.exp (-((∑ i : Ω, (y i - ⟪β, x i⟫) ^ 2) / (2 * σ2))) *
            Real.exp (-⟪β - μ, cov⁻¹.toEuclideanLin (β - μ)⟫ / 2)) := by ring
      _ = _ := by rw [hexp]; ring
  rw [linearIntegratedLikelihood_def]
  simp_rw [hinteg]
  rw [integral_const_mul, integral_exp_neg_quad_add_inner hP b]
  simp only [linearClosedFormIntegratedLikelihood, P]
  rw [hdet_cov, hquad_b, hσ_rpow,
    div_eq_mul_inv ((linearPostPrecision x cov σ2).det ^ (-(1 : ℝ) / 2)),
    mul_inv]
  have h1 : Real.exp (-(1 / 2 : ℝ) *
      (⟪μ, cov⁻¹.toEuclideanLin μ⟫ + σ2⁻¹ * ∑ i : Ω, y i ^ 2)) *
      Real.exp (⟪linearPostMean x y μ cov σ2,
        (linearPostPrecision x cov σ2).toEuclideanLin (linearPostMean x y μ cov σ2)⟫ / 2) =
      Real.exp (-(1 / 2 : ℝ) *
        (⟪μ, cov⁻¹.toEuclideanLin μ⟫ + σ2⁻¹ * ∑ i : Ω, y i ^ 2 -
          ⟪linearPostMean x y μ cov σ2,
            (linearPostPrecision x cov σ2).toEuclideanLin (linearPostMean x y μ cov σ2)⟫)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hπκ : (2 * Real.pi) ^ (-(Fintype.card κ : ℝ) / 2) *
      (2 * Real.pi) ^ ((Fintype.card κ : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add (by positivity),
      show -(Fintype.card κ : ℝ) / 2 + (Fintype.card κ : ℝ) / 2 = 0 by ring, Real.rpow_zero]
  have hcov_rpow : cov.det ^ (-(1 : ℝ) / 2) = (cov.det ^ ((1 : ℝ) / 2))⁻¹ := by
    rw [← Real.rpow_neg hcov.det_pos.le]; congr 1; ring
  calc (((2 * Real.pi * σ2) ^ ((Fintype.card Ω : ℝ) / 2))⁻¹ *
          (2 * Real.pi) ^ (-(Fintype.card κ : ℝ) / 2) * cov.det ^ (-(1 : ℝ) / 2) *
          Real.exp (-(1 / 2 : ℝ) *
            (⟪μ, cov⁻¹.toEuclideanLin μ⟫ + σ2⁻¹ * ∑ i : Ω, y i ^ 2))) *
        ((2 * Real.pi) ^ ((Fintype.card κ : ℝ) / 2) *
          (linearPostPrecision x cov σ2).det ^ (-(1 : ℝ) / 2) *
          Real.exp (⟪linearPostMean x y μ cov σ2,
            (linearPostPrecision x cov σ2).toEuclideanLin (linearPostMean x y μ cov σ2)⟫ / 2))
      = ((2 * Real.pi) ^ (-(Fintype.card κ : ℝ) / 2) *
          (2 * Real.pi) ^ ((Fintype.card κ : ℝ) / 2)) *
        ((linearPostPrecision x cov σ2).det ^ (-(1 : ℝ) / 2) *
          (((2 * Real.pi * σ2) ^ ((Fintype.card Ω : ℝ) / 2))⁻¹ *
            (cov.det ^ ((1 : ℝ) / 2))⁻¹)) *
        (Real.exp (-(1 / 2 : ℝ) *
            (⟪μ, cov⁻¹.toEuclideanLin μ⟫ + σ2⁻¹ * ∑ i : Ω, y i ^ 2)) *
          Real.exp (⟪linearPostMean x y μ cov σ2,
            (linearPostPrecision x cov σ2).toEuclideanLin
              (linearPostMean x y μ cov σ2)⟫ / 2)) := by
        rw [hcov_rpow]; ring
    _ = _ := by rw [hπκ, h1]; ring

/-- **Closed-Form Log Integrated Likelihood (`eq:mm0_sol`, line 110)**:
taking `Real.log` of `linearIntegratedLikelihood` yields
`linearClosedFormLogIntegratedLikelihood`. -/
theorem log_linearIntegratedLikelihood_eq_closedForm {Ω κ : Type*}
    [Fintype Ω] [Fintype κ] [DecidableEq κ]
    (x : Ω → EuclideanSpace ℝ κ) (y : Ω → ℝ) (μ : EuclideanSpace ℝ κ)
    {cov : Matrix κ κ ℝ} (hcov : cov.PosDef) {σ2 : ℝ} (hσ2 : 0 < σ2) :
    Real.log (linearIntegratedLikelihood x y μ cov σ2) =
      linearClosedFormLogIntegratedLikelihood x y μ cov σ2 := by
  have hP := posDef_linearPostPrecision x hcov hσ2
  have hC := posDef_linearPostCov x hcov hσ2
  rw [linearIntegratedLikelihood_eq_closedForm x y μ hcov hσ2]
  simp only [linearClosedFormIntegratedLikelihood, linearClosedFormLogIntegratedLikelihood]
  have hnum_pos : 0 < (linearPostCov x cov σ2).det ^ ((1 : ℝ) / 2) :=
    Real.rpow_pos_of_pos hC.det_pos _
  have hden_pos : 0 < (2 * Real.pi * σ2) ^ ((Fintype.card Ω : ℝ) / 2) *
      cov.det ^ ((1 : ℝ) / 2) :=
    mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos hcov.det_pos _)
  rw [Real.log_mul (div_pos hnum_pos hden_pos).ne' (Real.exp_ne_zero _),
    Real.log_div hnum_pos.ne' hden_pos.ne',
    Real.log_mul (Real.rpow_pos_of_pos (by positivity) _).ne'
      (Real.rpow_pos_of_pos hcov.det_pos _).ne',
    Real.log_exp,
    Real.log_rpow hC.det_pos, Real.log_rpow (by positivity), Real.log_rpow hcov.det_pos]
  have hdet_inv : Real.log (linearPostCov x cov σ2).det =
      -Real.log (linearPostPrecision x cov σ2).det := by
    rw [show linearPostCov x cov σ2 = (linearPostPrecision x cov σ2)⁻¹ from rfl,
      Matrix.det_nonsing_inv, Ring.inverse_eq_inv', Real.log_inv]
  rw [hdet_inv]
  ring

/-- `linearIntegratedLikelihood` is an instance of `ProbabilityTheory.continuousBayesEvidence`
with Gaussian prior density `multivariateGaussianPDFReal μ cov`. -/
theorem linearIntegratedLikelihood_eq_continuousBayesEvidence {Ω κ : Type*}
    [Fintype Ω] [Fintype κ] [DecidableEq κ]
    (x : Ω → EuclideanSpace ℝ κ) (y : Ω → ℝ) (μ : EuclideanSpace ℝ κ)
    (cov : Matrix κ κ ℝ) (σ2 : ℝ) :
    linearIntegratedLikelihood x y μ cov σ2 =
      continuousBayesEvidence (multivariateGaussianPDFReal μ cov)
        (fun β ↦ linearLikelihood x y β σ2) := by
  rw [linearIntegratedLikelihood_def, continuousBayesEvidence_def]

/-- `linearModelEvidence` is an instance of `ProbabilityTheory.continuousBayesEvidence`
integrating the integrated likelihood against the variance prior `pVar`. -/
theorem linearModelEvidence_eq_continuousBayesEvidence {Ω κ : Type*}
    [Fintype Ω] [Fintype κ] [DecidableEq κ]
    (x : Ω → EuclideanSpace ℝ κ) (y : Ω → ℝ) (μ : EuclideanSpace ℝ κ)
    (cov : Matrix κ κ ℝ) (pVar : ℝ → ℝ) :
    linearModelEvidence x y μ cov pVar =
      continuousBayesEvidence pVar (linearIntegratedLikelihood x y μ cov) := by
  rw [linearModelEvidence_def, continuousBayesEvidence_def]

/-- **Conjugate Gaussian Posterior Density Given $\sigma^2$** (Section 2.2):
the continuous Bayes posterior density over $\beta$ given $\sigma^2 > 0$ and `cov.PosDef`
is the multivariate normal density $\mathcal{N}(\tilde{\mu}(\sigma^2), \tilde{\Sigma}(\sigma^2))$.
-/
theorem continuousBayesPosterior_linearLikelihood {Ω κ : Type*}
    [Fintype Ω] [Fintype κ] [DecidableEq κ]
    (x : Ω → EuclideanSpace ℝ κ) (y : Ω → ℝ) (μ : EuclideanSpace ℝ κ)
    {cov : Matrix κ κ ℝ} (hcov : cov.PosDef) {σ2 : ℝ} (hσ2 : 0 < σ2)
    (β : EuclideanSpace ℝ κ) :
    continuousBayesPosterior (multivariateGaussianPDFReal μ cov)
        (fun β' ↦ linearLikelihood x y β' σ2) β =
      multivariateGaussianPDFReal (linearPostMean x y μ cov σ2)
        (linearPostCov x cov σ2) β := by
  have hP := posDef_linearPostPrecision x hcov hσ2
  have hC := posDef_linearPostCov x hcov hσ2
  set S_tilde := linearPostCov x cov σ2
  set S_tilde_inv := linearPostPrecision x cov σ2
  set μ_tilde := linearPostMean x y μ cov σ2
  have hSinv : S_tilde⁻¹ = S_tilde_inv :=
    Matrix.nonsing_inv_nonsing_inv _ hP.det_pos.ne'.isUnit
  have hev_pos : 0 < linearIntegratedLikelihood x y μ cov σ2 := by
    rw [linearIntegratedLikelihood_eq_closedForm x y μ hcov hσ2,
      linearClosedFormIntegratedLikelihood_def]
    have h1 := hC.det_pos
    have h2 := hcov.det_pos
    positivity
  have hprod : linearLikelihood x y β σ2 * multivariateGaussianPDFReal μ cov β =
      linearIntegratedLikelihood x y μ cov σ2 *
        multivariateGaussianPDFReal μ_tilde S_tilde β := by
    rw [linearLikelihood_eq_rpow_mul_exp x y β hσ2, multivariateGaussianPDFReal_def,
      multivariateGaussianPDFReal_def,
      linearIntegratedLikelihood_eq_closedForm x y μ hcov hσ2,
      linearClosedFormIntegratedLikelihood_def]
    dsimp only
    have hq := linear_quad_form_completed x y μ hcov β hσ2
    have hexp : Real.exp (-((∑ i : Ω, (y i - ⟪β, x i⟫) ^ 2) / (2 * σ2))) *
        Real.exp (-⟪β - μ, cov⁻¹.toEuclideanLin (β - μ)⟫ / 2) =
        Real.exp (-(1 / 2 : ℝ) *
          (⟪μ, cov⁻¹.toEuclideanLin μ⟫ + σ2⁻¹ * (∑ i : Ω, y i ^ 2) -
            ⟪μ_tilde, S_tilde_inv.toEuclideanLin μ_tilde⟫)) *
          Real.exp (-⟪β - μ_tilde, S_tilde⁻¹.toEuclideanLin (β - μ_tilde)⟫ / 2) := by
      rw [← Real.exp_add, ← Real.exp_add, hSinv]
      congr 1
      have hdiv : (∑ i : Ω, (y i - ⟪β, x i⟫) ^ 2) / (2 * σ2) =
          (1 / 2 : ℝ) * (σ2⁻¹ * ∑ i : Ω, (y i - ⟪β, x i⟫) ^ 2) := by ring
      linarith [hq, hdiv]
    have hdet : cov.det ^ (-(1 : ℝ) / 2) =
        (S_tilde.det ^ ((1 : ℝ) / 2) / cov.det ^ ((1 : ℝ) / 2)) *
          S_tilde.det ^ (-(1 : ℝ) / 2) := by
      have h1 : S_tilde.det ^ ((1 : ℝ) / 2) * S_tilde.det ^ (-(1 : ℝ) / 2) = 1 := by
        rw [← Real.rpow_add hC.det_pos,
          show (1 : ℝ) / 2 + -(1 : ℝ) / 2 = 0 by ring, Real.rpow_zero]
      have h2 : cov.det ^ (-(1 : ℝ) / 2) = (cov.det ^ ((1 : ℝ) / 2))⁻¹ := by
        rw [← Real.rpow_neg hcov.det_pos.le]; congr 1; ring
      rw [h2, div_eq_mul_inv (S_tilde.det ^ ((1 : ℝ) / 2)), mul_right_comm, h1, one_mul]
    have hσ_rpow : (2 * Real.pi * σ2) ^ (-(Fintype.card Ω : ℝ) / 2) =
        ((2 * Real.pi * σ2) ^ ((Fintype.card Ω : ℝ) / 2))⁻¹ := by
      rw [← Real.rpow_neg (by positivity)]; congr 1; ring
    have hdiv_lhs : (S_tilde.det ^ ((1 : ℝ) / 2) / cov.det ^ ((1 : ℝ) / 2)) *
        ((2 * Real.pi * σ2) ^ ((Fintype.card Ω : ℝ) / 2))⁻¹ =
        S_tilde.det ^ ((1 : ℝ) / 2) /
          ((2 * Real.pi * σ2) ^ ((Fintype.card Ω : ℝ) / 2) * cov.det ^ ((1 : ℝ) / 2)) := by
      rw [div_eq_mul_inv (S_tilde.det ^ ((1 : ℝ) / 2)) (cov.det ^ ((1 : ℝ) / 2)),
        div_eq_mul_inv (S_tilde.det ^ ((1 : ℝ) / 2))
          ((2 * Real.pi * σ2) ^ ((Fintype.card Ω : ℝ) / 2) * cov.det ^ ((1 : ℝ) / 2)),
        mul_inv]
      ring
    calc ((2 * Real.pi * σ2) ^ (-(Fintype.card Ω : ℝ) / 2) *
            Real.exp (-((∑ i : Ω, (y i - ⟪β, x i⟫) ^ 2) / (2 * σ2)))) *
          ((2 * Real.pi) ^ (-(Fintype.card κ : ℝ) / 2) * cov.det ^ (-(1 : ℝ) / 2) *
            Real.exp (-⟪β - μ, cov⁻¹.toEuclideanLin (β - μ)⟫ / 2))
        = (2 * Real.pi * σ2) ^ (-(Fintype.card Ω : ℝ) / 2) *
            (2 * Real.pi) ^ (-(Fintype.card κ : ℝ) / 2) * cov.det ^ (-(1 : ℝ) / 2) *
            (Real.exp (-((∑ i : Ω, (y i - ⟪β, x i⟫) ^ 2) / (2 * σ2))) *
              Real.exp (-⟪β - μ, cov⁻¹.toEuclideanLin (β - μ)⟫ / 2)) := by ring
      _ = ((S_tilde.det ^ ((1 : ℝ) / 2) / cov.det ^ ((1 : ℝ) / 2)) *
              ((2 * Real.pi * σ2) ^ ((Fintype.card Ω : ℝ) / 2))⁻¹ *
            Real.exp (-(1 / 2 : ℝ) *
              (⟪μ, cov⁻¹.toEuclideanLin μ⟫ + σ2⁻¹ * (∑ i : Ω, y i ^ 2) -
                ⟪μ_tilde, S_tilde_inv.toEuclideanLin μ_tilde⟫))) *
          ((2 * Real.pi) ^ (-(Fintype.card κ : ℝ) / 2) * S_tilde.det ^ (-(1 : ℝ) / 2) *
            Real.exp (-⟪β - μ_tilde, S_tilde⁻¹.toEuclideanLin (β - μ_tilde)⟫ / 2)) := by
          rw [hexp, hdet, hσ_rpow]; ring
      _ = _ := by rw [hdiv_lhs]
  simp only [continuousBayesPosterior_def]
  rw [← linearIntegratedLikelihood_eq_continuousBayesEvidence,
    hprod, mul_div_cancel_left₀ _ hev_pos.ne']

/-- Shifting observations by $-\langle \mu, x_i\rangle$ and regression vector by $-\mu$ preserves
the linear likelihood pointwise (Section 2.1, line 54 repair). -/
theorem linearLikelihood_sub_mean_translate {Ω κ : Type*} [Fintype Ω] [Fintype κ]
    (x : Ω → EuclideanSpace ℝ κ) (y : Ω → ℝ) (μ β : EuclideanSpace ℝ κ) (σ2 : ℝ) :
    linearLikelihood x (fun i ↦ y i - ⟪μ, x i⟫) (β - μ) σ2 =
      linearLikelihood x y β σ2 := by
  simp only [linearLikelihood_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hsub : y i - ⟪μ, x i⟫ - ⟪β - μ, x i⟫ = y i - ⟪β, x i⟫ := by
    rw [inner_sub_left]; ring
  rw [hsub]

/-- **Prior Mean Elimination by Observation Translation** (Section 2.1, line 54 repair):
translating observations via $y_i \mapsto y_i - \langle \mu, x_i\rangle$ reduces prior
$\beta \sim \mathcal{N}(\mu, \Sigma)$ to zero-mean prior $\mathcal{N}(0, \Sigma)$ with identical
integrated likelihood. -/
theorem linearIntegratedLikelihood_sub_mean_translate {Ω κ : Type*}
    [Fintype Ω] [Fintype κ] [DecidableEq κ]
    (x : Ω → EuclideanSpace ℝ κ) (y : Ω → ℝ) (μ : EuclideanSpace ℝ κ)
    (cov : Matrix κ κ ℝ) (σ2 : ℝ) :
    linearIntegratedLikelihood x (fun i ↦ y i - ⟪μ, x i⟫) 0 cov σ2 =
      linearIntegratedLikelihood x y μ cov σ2 := by
  rw [linearIntegratedLikelihood_def, linearIntegratedLikelihood_def,
    ← integral_sub_right_eq_self
      (fun β : EuclideanSpace ℝ κ ↦
        linearLikelihood x (fun i ↦ y i - ⟪μ, x i⟫) β σ2 *
          multivariateGaussianPDFReal 0 cov β) μ]
  refine integral_congr_ae (.of_forall fun β ↦ ?_)
  dsimp only
  rw [linearLikelihood_sub_mean_translate]
  congr 1
  simp only [multivariateGaussianPDFReal_def, sub_zero]

/-- **Counterexample to Section 2.1 (line 54) Positive-Sign Mean Translation**:
translating observations via $y_i \mapsto y_i + \langle \mu, x_i\rangle$ does not in general
preserve the integrated likelihood when passing to a zero-mean prior $\mathcal{N}(0, \Sigma)$.
Concrete witness on `Fin 1` with `x _ = ![1]`, `y _ = 1`, `μ = ![1]`, `cov = 1`, `σ2 = 1`. -/
theorem erratum_priorMeanTranslation :
    let x : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![1];
    let y : Fin 1 → ℝ := fun _ ↦ 1;
    let μ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1];
    let cov : Matrix (Fin 1) (Fin 1) ℝ := 1;
    let σ2 : ℝ := 1;
    cov.PosDef ∧ 0 < σ2 ∧
      linearIntegratedLikelihood x (fun i ↦ y i + ⟪μ, x i⟫) 0 cov σ2 ≠
        linearIntegratedLikelihood x y μ cov σ2 := by
  intro x y μ cov σ2
  have hcov : cov.PosDef := Matrix.PosDef.one
  have hσ2 : 0 < σ2 := zero_lt_one
  refine ⟨hcov, hσ2, ?_⟩
  rw [linearIntegratedLikelihood_eq_closedForm _ _ _ hcov hσ2,
    linearIntegratedLikelihood_eq_closedForm _ _ _ hcov hσ2,
    linearClosedFormIntegratedLikelihood_def, linearClosedFormIntegratedLikelihood_def]
  have hinner_μx : ⟪μ, x 0⟫ = 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [μ, x]
  have hprec : linearPostPrecision x cov σ2 = Matrix.of (fun _ _ ↦ (2 : ℝ)) := by
    ext i j
    fin_cases i; fin_cases j
    simp [linearPostPrecision_def, cov, σ2, x]
    norm_num
  have hcov_post : linearPostCov x cov σ2 = Matrix.of (fun _ _ ↦ (1 / 2 : ℝ)) := by
    rw [linearPostCov_def, hprec]
    have hmul : Matrix.of (fun _ _ : Fin 1 ↦ (2 : ℝ)) *
        Matrix.of (fun _ _ : Fin 1 ↦ (1 / 2 : ℝ)) = 1 := by
      ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
    exact Matrix.inv_eq_right_inv hmul
  have hmean₁ : linearPostMean x (fun i ↦ y i + ⟪μ, x i⟫) 0 cov σ2 =
      WithLp.toLp 2 ![1] := by
    rw [linearPostMean_def, hcov_post]
    simp only [Fin.sum_univ_one, Fin.isValue, σ2, map_zero, zero_add, inv_one, one_smul,
      hinner_μx]
    ext i; fin_cases i
    simp [Matrix.toEuclideanLin, y, x]
    norm_num
  have hmean₂ : linearPostMean x y μ cov σ2 = WithLp.toLp 2 ![1] := by
    rw [linearPostMean_def, hcov_post]
    simp only [Fin.sum_univ_one, Fin.isValue, cov, σ2, inv_one, one_smul]
    ext i; fin_cases i
    simp [Matrix.toEuclideanLin, y, x, μ]
    norm_num
  have hquad₁ : ⟪(0 : EuclideanSpace ℝ (Fin 1)), cov⁻¹.toEuclideanLin 0⟫ +
      σ2⁻¹ * (∑ i : Fin 1, (y i + ⟪μ, x i⟫) ^ 2) -
      ⟪linearPostMean x (fun i ↦ y i + ⟪μ, x i⟫) 0 cov σ2,
        (linearPostPrecision x cov σ2).toEuclideanLin
          (linearPostMean x (fun i ↦ y i + ⟪μ, x i⟫) 0 cov σ2)⟫ = 2 := by
    rw [hmean₁, hprec]
    simp only [inner_zero_left, zero_add, σ2, inv_one, one_mul, Fin.sum_univ_one, Fin.isValue,
      hinner_μx, y]
    rw [inner_toEuclideanLin_eq_sum]
    simp
    norm_num
  have hquad₂ : ⟪μ, cov⁻¹.toEuclideanLin μ⟫ + σ2⁻¹ * (∑ i : Fin 1, y i ^ 2) -
      ⟪linearPostMean x y μ cov σ2,
        (linearPostPrecision x cov σ2).toEuclideanLin (linearPostMean x y μ cov σ2)⟫ = 0 := by
    rw [hmean₂, hprec]
    simp only [cov, σ2, inv_one, one_mul, Fin.sum_univ_one, y]
    rw [inner_toEuclideanLin_eq_sum, inner_toEuclideanLin_eq_sum]
    simp [μ]
    norm_num
  rw [hquad₁, hquad₂]
  have hpref_pos : 0 < (linearPostCov x cov σ2).det ^ ((1 : ℝ) / 2) /
      ((2 * Real.pi * σ2) ^ ((Fintype.card (Fin 1) : ℝ) / 2) * cov.det ^ ((1 : ℝ) / 2)) := by
    have h1 := (posDef_linearPostCov x hcov hσ2).det_pos
    have h2 := hcov.det_pos
    positivity
  intro heq
  have hexp_eq : Real.exp (-(1 / 2 : ℝ) * 2) = Real.exp (-(1 / 2 : ℝ) * 0) :=
    mul_left_cancel₀ hpref_pos.ne' heq
  rw [show -(1 / 2 : ℝ) * 2 = -1 by ring, show -(1 / 2 : ℝ) * 0 = 0 by ring, Real.exp_zero,
    Real.exp_eq_one_iff] at hexp_eq
  norm_num at hexp_eq

end LinearModelTheorems

end Papers.arxiv_2207_02144
