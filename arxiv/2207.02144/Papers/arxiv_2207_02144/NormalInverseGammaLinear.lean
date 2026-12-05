module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Edinburgh, Ari Ercole, Stephen J.
   Eglen, "Bayesian model selection for multilevel models using integrated likelihoods",
   arXiv:2207.02144 (v1), https://arxiv.org/abs/2207.02144. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Bayesian.NormalInverseGamma
public import Papers.arxiv_2207_02144.LinearModel
public import TauCeti.Probability.Distributions.InverseGamma.Basic

/-!
# Bayesian Linear Model with Conjugate Normal-Inverse-Gamma Prior

Formalizes Section 2.3 of Edinburgh, Ercole, and Eglen (`arXiv:2207.02144v1`): the conjugate
normal-inverse-gamma prior $\mathcal{NIG}(a, b, \mu, \Sigma)$ (with $\beta \mid \sigma^2 \sim
\mathcal{N}(\mu, \sigma^2 \Sigma)$ and $\sigma^2 \sim \mathcal{IG}(a, b)$, specializing to
$\mu = 0$), posterior hyperparameters $(\hat{\Sigma}^{-1}, \hat{\Sigma}, \hat{\mu}, b')$,
conditional log integrated likelihood $\log p(\mathcal{D} \mid \mathcal{M}, \sigma^2)$, joint
normal-inverse-gamma conjugacy, and closed-form marginal likelihood (model evidence)
$p(\mathcal{D} \mid \mathcal{M})$ and $\log p(\mathcal{D} \mid \mathcal{M})$.

## Main declarations

* `Papers.arxiv_2207_02144.nigPostPrecision`, `Papers.arxiv_2207_02144.nigPostCov`,
  `Papers.arxiv_2207_02144.nigPostMean`, `Papers.arxiv_2207_02144.nigPostMeanZero`,
  `Papers.arxiv_2207_02144.nigPostScale`, `Papers.arxiv_2207_02144.nigPostScaleZero`:
  posterior precision, covariance, mean, and inverse-gamma scale under $\mathcal{NIG}$.
* `Papers.arxiv_2207_02144.posDef_nigPostPrecision`,
  `Papers.arxiv_2207_02144.posDef_nigPostCov`,
  `Papers.arxiv_2207_02144.nigPostScale_ge`, `Papers.arxiv_2207_02144.nigPostScale_pos`:
  positive definiteness and nonnegativity of the residual increment $b' - b \ge 0$.
* `Papers.arxiv_2207_02144.log_linearIntegratedLikelihood_nig_cond`: conditional log integrated
  likelihood $\log p(\mathcal{D} \mid \mathcal{M}, \sigma^2)$ under $\beta \mid \sigma^2 \sim
  \mathcal{N}(\mu, \sigma^2 \Sigma)$.
* `Papers.arxiv_2207_02144.nigClosedFormEvidence`,
  `Papers.arxiv_2207_02144.nigClosedFormLogEvidence`,
  `Papers.arxiv_2207_02144.nig_integratedLikelihood_mul_inverseGammaPDFReal`,
  `Papers.arxiv_2207_02144.nig_joint_conjugacy_density`,
  `Papers.arxiv_2207_02144.nig_marginalLikelihood_eq_closedForm`,
  `Papers.arxiv_2207_02144.log_nig_marginalLikelihood_eq_closedForm`,
  `Papers.arxiv_2207_02144.log_nig_marginalLikelihood_zero_mean_eq_closedForm`: exact
  conjugacy factorization and closed-form model evidence.

## Source correspondence

* `main.tex` (`arXiv:2207.02144v1`): Section 2.3 (lines 113–127).

## Formalization Notes

None for Section 2.3.
-/

public section

open MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Real TauCeti.Probability
open scoped RealInnerProductSpace

namespace Papers.arxiv_2207_02144

section NIGDefs

/-- **Posterior Precision Matrix** $\hat{\Sigma}^{-1} = \Sigma^{-1} + \sum_{i \in \Omega} x_i x_i^T$
under the conjugate normal-inverse-gamma prior (Section 2.3, line 117). -/
noncomputable def nigPostPrecision {Ω κ : Type*} [Fintype Ω] [Fintype κ] [DecidableEq κ]
    (x : Ω → EuclideanSpace ℝ κ) (cov : Matrix κ κ ℝ) : Matrix κ κ ℝ :=
  cov⁻¹ + ∑ i : Ω, Matrix.vecMulVec (x i).ofLp (x i).ofLp

/-- Definitional equation for `nigPostPrecision`. -/
theorem nigPostPrecision_def {Ω κ : Type*} [Fintype Ω] [Fintype κ] [DecidableEq κ]
    (x : Ω → EuclideanSpace ℝ κ) (cov : Matrix κ κ ℝ) :
    nigPostPrecision x cov =
      cov⁻¹ + ∑ i : Ω, Matrix.vecMulVec (x i).ofLp (x i).ofLp := by rfl

/-- **Posterior Covariance Matrix** $\hat{\Sigma} = (\hat{\Sigma}^{-1})^{-1}$ under the conjugate
normal-inverse-gamma prior. -/
noncomputable def nigPostCov {Ω κ : Type*} [Fintype Ω] [Fintype κ] [DecidableEq κ]
    (x : Ω → EuclideanSpace ℝ κ) (cov : Matrix κ κ ℝ) : Matrix κ κ ℝ :=
  (nigPostPrecision x cov)⁻¹

/-- Definitional equation for `nigPostCov`. -/
theorem nigPostCov_def {Ω κ : Type*} [Fintype Ω] [Fintype κ] [DecidableEq κ]
    (x : Ω → EuclideanSpace ℝ κ) (cov : Matrix κ κ ℝ) :
    nigPostCov x cov = (nigPostPrecision x cov)⁻¹ := by rfl

/-- **Posterior Mean Vector**
$\hat{\mu} = \hat{\Sigma}(\Sigma^{-1}\mu + \sum_{i \in \Omega} y_i x_i)$
under the conjugate normal-inverse-gamma prior $\mathcal{NIG}(a, b, \mu, \Sigma)$. -/
noncomputable def nigPostMean {Ω κ : Type*} [Fintype Ω] [Fintype κ] [DecidableEq κ]
    (x : Ω → EuclideanSpace ℝ κ) (y : Ω → ℝ) (μ : EuclideanSpace ℝ κ)
    (cov : Matrix κ κ ℝ) : EuclideanSpace ℝ κ :=
  (nigPostCov x cov).toEuclideanLin (cov⁻¹.toEuclideanLin μ + ∑ i : Ω, y i • x i)

/-- Definitional equation for `nigPostMean`. -/
theorem nigPostMean_def {Ω κ : Type*} [Fintype Ω] [Fintype κ] [DecidableEq κ]
    (x : Ω → EuclideanSpace ℝ κ) (y : Ω → ℝ) (μ : EuclideanSpace ℝ κ)
    (cov : Matrix κ κ ℝ) :
    nigPostMean x y μ cov =
      (nigPostCov x cov).toEuclideanLin
        (cov⁻¹.toEuclideanLin μ + ∑ i : Ω, y i • x i) := by rfl

/-- **Zero-Mean Posterior Mean Vector**
$\hat{\mu} = (\Sigma^{-1} + \sum_i x_i x_i^T)^{-1} \sum_i y_i x_i$ for $\mu = 0$
(Section 2.3, line 117). -/
noncomputable def nigPostMeanZero {Ω κ : Type*} [Fintype Ω] [Fintype κ] [DecidableEq κ]
    (x : Ω → EuclideanSpace ℝ κ) (y : Ω → ℝ) (cov : Matrix κ κ ℝ) : EuclideanSpace ℝ κ :=
  (nigPostCov x cov).toEuclideanLin (∑ i : Ω, y i • x i)

/-- Definitional equation for `nigPostMeanZero`. -/
theorem nigPostMeanZero_def {Ω κ : Type*} [Fintype Ω] [Fintype κ] [DecidableEq κ]
    (x : Ω → EuclideanSpace ℝ κ) (y : Ω → ℝ) (cov : Matrix κ κ ℝ) :
    nigPostMeanZero x y cov =
      (nigPostCov x cov).toEuclideanLin (∑ i : Ω, y i • x i) := by rfl

/-- **Posterior Inverse-Gamma Scale Parameter**
$$b' = b + \frac{1}{2}\left(\langle \mu, \Sigma^{-1}\mu\rangle + \sum_{i \in \Omega} y_i^2 -
  \langle \hat{\mu}, \hat{\Sigma}^{-1}\hat{\mu}\rangle\right)$$
under the conjugate normal-inverse-gamma prior $\mathcal{NIG}(a, b, \mu, \Sigma)$. -/
noncomputable def nigPostScale {Ω κ : Type*} [Fintype Ω] [Fintype κ] [DecidableEq κ]
    (x : Ω → EuclideanSpace ℝ κ) (y : Ω → ℝ) (μ : EuclideanSpace ℝ κ)
    (cov : Matrix κ κ ℝ) (b : ℝ) : ℝ :=
  let S_hat_inv := nigPostPrecision x cov
  let μ_hat := nigPostMean x y μ cov
  b + (1 / 2 : ℝ) *
    (⟪μ, cov⁻¹.toEuclideanLin μ⟫ + (∑ i : Ω, y i ^ 2) -
      ⟪μ_hat, S_hat_inv.toEuclideanLin μ_hat⟫)

/-- Definitional equation for `nigPostScale`. -/
theorem nigPostScale_def {Ω κ : Type*} [Fintype Ω] [Fintype κ] [DecidableEq κ]
    (x : Ω → EuclideanSpace ℝ κ) (y : Ω → ℝ) (μ : EuclideanSpace ℝ κ)
    (cov : Matrix κ κ ℝ) (b : ℝ) :
    nigPostScale x y μ cov b =
      b + (1 / 2 : ℝ) *
        (⟪μ, cov⁻¹.toEuclideanLin μ⟫ + (∑ i : Ω, y i ^ 2) -
          ⟪nigPostMean x y μ cov,
            (nigPostPrecision x cov).toEuclideanLin (nigPostMean x y μ cov)⟫) := by rfl

/-- **Zero-Mean Posterior Inverse-Gamma Scale Parameter**
$$b' = b + \frac{1}{2}\left(\sum_i y_i^2 -
  \Bigl\langle \sum_i y_i x_i, \hat{\Sigma} \sum_i y_i x_i \Bigr\rangle\right)$$
for $\mu = 0$ (Section 2.3, line 118). -/
noncomputable def nigPostScaleZero {Ω κ : Type*} [Fintype Ω] [Fintype κ] [DecidableEq κ]
    (x : Ω → EuclideanSpace ℝ κ) (y : Ω → ℝ) (cov : Matrix κ κ ℝ) (b : ℝ) : ℝ :=
  let sxy : EuclideanSpace ℝ κ := ∑ i : Ω, y i • x i
  b + (1 / 2 : ℝ) * ((∑ i : Ω, y i ^ 2) - ⟪sxy, (nigPostCov x cov).toEuclideanLin sxy⟫)

/-- Definitional equation for `nigPostScaleZero`. -/
theorem nigPostScaleZero_def {Ω κ : Type*} [Fintype Ω] [Fintype κ] [DecidableEq κ]
    (x : Ω → EuclideanSpace ℝ κ) (y : Ω → ℝ) (cov : Matrix κ κ ℝ) (b : ℝ) :
    nigPostScaleZero x y cov b =
      b + (1 / 2 : ℝ) *
        ((∑ i : Ω, y i ^ 2) -
          ⟪∑ i : Ω, y i • x i,
            (nigPostCov x cov).toEuclideanLin (∑ i : Ω, y i • x i)⟫) := by rfl

/-- **Closed-Form Model Evidence (Marginal Likelihood)** under the conjugate
normal-inverse-gamma prior $\mathcal{NIG}(a, b, \mu, \Sigma)$:
$$p(\mathcal{D} \mid \mathcal{M}) =
  \frac{b^a \Gamma(n/2 + a)}{(2\pi)^{n/2} |\hat{\Sigma}^{-1}|^{1/2} |\Sigma|^{1/2}
    \Gamma(a) (b')^{a + n/2}}.$$ -/
noncomputable def nigClosedFormEvidence {Ω κ : Type*} [Fintype Ω] [Fintype κ] [DecidableEq κ]
    (x : Ω → EuclideanSpace ℝ κ) (y : Ω → ℝ) (μ : EuclideanSpace ℝ κ)
    (cov : Matrix κ κ ℝ) (a b : ℝ) : ℝ :=
  let S_hat_inv := nigPostPrecision x cov
  let b' := nigPostScale x y μ cov b
  let n : ℝ := Fintype.card Ω
  (b ^ a * Real.Gamma (n / 2 + a)) /
    ((2 * Real.pi) ^ (n / 2) * S_hat_inv.det ^ ((1 : ℝ) / 2) * cov.det ^ ((1 : ℝ) / 2) *
      Real.Gamma a * b' ^ (a + n / 2))

/-- Definitional equation for `nigClosedFormEvidence`. -/
theorem nigClosedFormEvidence_def {Ω κ : Type*} [Fintype Ω] [Fintype κ] [DecidableEq κ]
    (x : Ω → EuclideanSpace ℝ κ) (y : Ω → ℝ) (μ : EuclideanSpace ℝ κ)
    (cov : Matrix κ κ ℝ) (a b : ℝ) :
    nigClosedFormEvidence x y μ cov a b =
      (b ^ a * Real.Gamma ((Fintype.card Ω : ℝ) / 2 + a)) /
        ((2 * Real.pi) ^ ((Fintype.card Ω : ℝ) / 2) *
          (nigPostPrecision x cov).det ^ ((1 : ℝ) / 2) * cov.det ^ ((1 : ℝ) / 2) *
          Real.Gamma a * (nigPostScale x y μ cov b) ^ (a + (Fintype.card Ω : ℝ) / 2)) := by
  rfl

/-- **Closed-Form Log Model Evidence** under the conjugate normal-inverse-gamma prior
(Section 2.3, lines 124–125):
$$-\frac{1}{2}\left(\log |\hat{\Sigma}^{-1}| + \log |\Sigma| + n\log(2\pi) - 2a\log b +
  (2a + n)\log b' - 2\log \Gamma(n/2 + a) + 2\log \Gamma(a)\right).$$ -/
noncomputable def nigClosedFormLogEvidence {Ω κ : Type*}
    [Fintype Ω] [Fintype κ] [DecidableEq κ]
    (x : Ω → EuclideanSpace ℝ κ) (y : Ω → ℝ) (μ : EuclideanSpace ℝ κ)
    (cov : Matrix κ κ ℝ) (a b : ℝ) : ℝ :=
  let S_hat_inv := nigPostPrecision x cov;
  let b' := nigPostScale x y μ cov b;
  let n : ℝ := Fintype.card Ω;
  -(1 / 2 : ℝ) *
    (Real.log S_hat_inv.det + Real.log cov.det + n * Real.log (2 * Real.pi) -
      2 * a * Real.log b + (2 * a + n) * Real.log b' -
      2 * Real.log (Real.Gamma (n / 2 + a)) + 2 * Real.log (Real.Gamma a))

/-- Definitional equation for `nigClosedFormLogEvidence`. -/
theorem nigClosedFormLogEvidence_def {Ω κ : Type*}
    [Fintype Ω] [Fintype κ] [DecidableEq κ]
    (x : Ω → EuclideanSpace ℝ κ) (y : Ω → ℝ) (μ : EuclideanSpace ℝ κ)
    (cov : Matrix κ κ ℝ) (a b : ℝ) :
    nigClosedFormLogEvidence x y μ cov a b =
      -(1 / 2 : ℝ) *
        (Real.log (nigPostPrecision x cov).det + Real.log cov.det +
          (Fintype.card Ω : ℝ) * Real.log (2 * Real.pi) -
          2 * a * Real.log b + (2 * a + (Fintype.card Ω : ℝ)) *
            Real.log (nigPostScale x y μ cov b) -
          2 * Real.log (Real.Gamma ((Fintype.card Ω : ℝ) / 2 + a)) +
          2 * Real.log (Real.Gamma a)) := by rfl

end NIGDefs

section NIGTheorems

/-- `nigPostPrecision x cov` coincides with `linearPostPrecision x cov 1`. -/
theorem nigPostPrecision_eq_linearPostPrecision_one {Ω κ : Type*}
    [Fintype Ω] [Fintype κ] [DecidableEq κ]
    (x : Ω → EuclideanSpace ℝ κ) (cov : Matrix κ κ ℝ) :
    nigPostPrecision x cov = linearPostPrecision x cov 1 := by
  rw [linearPostPrecision_def, nigPostPrecision_def]; simp

/-- `nigPostCov x cov` coincides with `linearPostCov x cov 1`. -/
theorem nigPostCov_eq_linearPostCov_one {Ω κ : Type*}
    [Fintype Ω] [Fintype κ] [DecidableEq κ]
    (x : Ω → EuclideanSpace ℝ κ) (cov : Matrix κ κ ℝ) :
    nigPostCov x cov = linearPostCov x cov 1 := by
  rw [linearPostCov_def, nigPostCov_def, ← nigPostPrecision_eq_linearPostPrecision_one]

/-- `nigPostMean x y μ cov` coincides with `linearPostMean x y μ cov 1`. -/
theorem nigPostMean_eq_linearPostMean_one {Ω κ : Type*}
    [Fintype Ω] [Fintype κ] [DecidableEq κ]
    (x : Ω → EuclideanSpace ℝ κ) (y : Ω → ℝ) (μ : EuclideanSpace ℝ κ)
    (cov : Matrix κ κ ℝ) :
    nigPostMean x y μ cov = linearPostMean x y μ cov 1 := by
  rw [linearPostMean_def, nigPostMean_def, ← nigPostCov_eq_linearPostCov_one]; simp

/-- Specialization of `nigPostMean` at prior mean `μ = 0` (Section 2.3, line 117). -/
theorem nigPostMean_zero_eq {Ω κ : Type*} [Fintype Ω] [Fintype κ] [DecidableEq κ]
    (x : Ω → EuclideanSpace ℝ κ) (y : Ω → ℝ) (cov : Matrix κ κ ℝ) :
    nigPostMean x y 0 cov = nigPostMeanZero x y cov := by
  rw [nigPostMean_def, nigPostMeanZero_def]; simp

/-- The NIG posterior precision matrix $\hat{\Sigma}^{-1}$ is symmetric positive definite
whenever `cov.PosDef`. -/
theorem posDef_nigPostPrecision {Ω κ : Type*} [Fintype Ω] [Fintype κ] [DecidableEq κ]
    (x : Ω → EuclideanSpace ℝ κ) {cov : Matrix κ κ ℝ} (hcov : cov.PosDef) :
    (nigPostPrecision x cov).PosDef := by
  rw [nigPostPrecision_eq_linearPostPrecision_one]
  exact posDef_linearPostPrecision x hcov zero_lt_one

/-- The NIG posterior covariance matrix $\hat{\Sigma}$ is symmetric positive definite whenever
`cov.PosDef`. -/
theorem posDef_nigPostCov {Ω κ : Type*} [Fintype Ω] [Fintype κ] [DecidableEq κ]
    (x : Ω → EuclideanSpace ℝ κ) {cov : Matrix κ κ ℝ} (hcov : cov.PosDef) :
    (nigPostCov x cov).PosDef :=
  (posDef_nigPostPrecision x hcov).inv

/-- Specialization of `nigPostScale` at prior mean `μ = 0` (Section 2.3, line 118). -/
theorem nigPostScale_zero_eq {Ω κ : Type*} [Fintype Ω] [Fintype κ] [DecidableEq κ]
    (x : Ω → EuclideanSpace ℝ κ) (y : Ω → ℝ) {cov : Matrix κ κ ℝ} (hcov : cov.PosDef) (b : ℝ) :
    nigPostScale x y 0 cov b = nigPostScaleZero x y cov b := by
  have hP := posDef_nigPostPrecision x hcov
  set sxy : EuclideanSpace ℝ κ := ∑ i : Ω, y i • x i
  have hμ : nigPostMean x y 0 cov = (nigPostCov x cov).toEuclideanLin sxy := by
    rw [nigPostMean_def]; simp [sxy]
  have hPμ : (nigPostPrecision x cov).toEuclideanLin (nigPostMean x y 0 cov) = sxy := by
    rw [hμ]; exact toEuclideanLin_inv_right hP sxy
  have hquad : ⟪nigPostMean x y 0 cov,
      (nigPostPrecision x cov).toEuclideanLin (nigPostMean x y 0 cov)⟫ =
      ⟪sxy, (nigPostCov x cov).toEuclideanLin sxy⟫ := by
    rw [hPμ, hμ, real_inner_comm]
  rw [nigPostScale_def, nigPostScaleZero_def]
  simp only [map_zero, inner_zero_left, zero_add, hquad, sxy]

/-- **Completed-Square Residual Identity at $\sigma^2 = 1$**:
$$\langle \hat{\mu} - \mu, \Sigma^{-1}(\hat{\mu} - \mu)\rangle +
  \sum_{i \in \Omega} (y_i - \langle \hat{\mu}, x_i\rangle)^2 =
  \langle \mu, \Sigma^{-1}\mu\rangle + \sum_{i \in \Omega} y_i^2 -
  \langle \hat{\mu}, \hat{\Sigma}^{-1}\hat{\mu}\rangle.$$ -/
theorem nig_quad_residual_eq {Ω κ : Type*} [Fintype Ω] [Fintype κ] [DecidableEq κ]
    (x : Ω → EuclideanSpace ℝ κ) (y : Ω → ℝ) (μ : EuclideanSpace ℝ κ)
    {cov : Matrix κ κ ℝ} (hcov : cov.PosDef) :
    ⟪nigPostMean x y μ cov - μ, cov⁻¹.toEuclideanLin (nigPostMean x y μ cov - μ)⟫ +
        ∑ i : Ω, (y i - ⟪nigPostMean x y μ cov, x i⟫) ^ 2 =
      ⟪μ, cov⁻¹.toEuclideanLin μ⟫ + (∑ i : Ω, y i ^ 2) -
        ⟪nigPostMean x y μ cov,
          (nigPostPrecision x cov).toEuclideanLin (nigPostMean x y μ cov)⟫ := by
  have hcomp := linear_quad_form_completed x y μ hcov (nigPostMean x y μ cov) zero_lt_one
  rw [← nigPostPrecision_eq_linearPostPrecision_one, ← nigPostMean_eq_linearPostMean_one] at hcomp
  simpa only [inv_one, one_mul, sub_self, map_zero, inner_zero_left, zero_add] using hcomp

/-- Nonnegativity of the quadratic residual increment
$\langle \mu, \Sigma^{-1}\mu\rangle + \sum_i y_i^2 -
\langle \hat{\mu}, \hat{\Sigma}^{-1}\hat{\mu}\rangle \ge 0$. -/
theorem nig_quad_residual_nonneg {Ω κ : Type*} [Fintype Ω] [Fintype κ] [DecidableEq κ]
    (x : Ω → EuclideanSpace ℝ κ) (y : Ω → ℝ) (μ : EuclideanSpace ℝ κ)
    {cov : Matrix κ κ ℝ} (hcov : cov.PosDef) :
    0 ≤ ⟪μ, cov⁻¹.toEuclideanLin μ⟫ + (∑ i : Ω, y i ^ 2) -
      ⟪nigPostMean x y μ cov, (nigPostPrecision x cov).toEuclideanLin (nigPostMean x y μ cov)⟫ := by
  rw [← nig_quad_residual_eq x y μ hcov]
  exact add_nonneg
    ((Matrix.isPositive_toEuclideanLin_iff.mpr hcov.inv.posSemidef).inner_nonneg_right _)
    (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)

/-- Monotonicity of the inverse-gamma scale parameter: `b ≤ nigPostScale x y μ cov b`. -/
theorem nigPostScale_ge {Ω κ : Type*} [Fintype Ω] [Fintype κ] [DecidableEq κ]
    (x : Ω → EuclideanSpace ℝ κ) (y : Ω → ℝ) (μ : EuclideanSpace ℝ κ)
    {cov : Matrix κ κ ℝ} (hcov : cov.PosDef) (b : ℝ) :
    b ≤ nigPostScale x y μ cov b := by
  rw [nigPostScale_def]; linarith [nig_quad_residual_nonneg x y μ hcov]

/-- Positivity of `nigPostScale` whenever `cov.PosDef` and `0 < b`. -/
theorem nigPostScale_pos {Ω κ : Type*} [Fintype Ω] [Fintype κ] [DecidableEq κ]
    (x : Ω → EuclideanSpace ℝ κ) (y : Ω → ℝ) (μ : EuclideanSpace ℝ κ)
    {cov : Matrix κ κ ℝ} (hcov : cov.PosDef) {b : ℝ} (hb : 0 < b) :
    0 < nigPostScale x y μ cov b :=
  lt_of_lt_of_le hb (nigPostScale_ge x y μ hcov b)

private lemma inv_smul_posDef {κ : Type*} [Fintype κ] [DecidableEq κ]
    {A : Matrix κ κ ℝ} (hA : A.PosDef) {c : ℝ} (hc : 0 < c) :
    (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  simpa [Units.smul_def] using Matrix.inv_smul' A (Units.mk0 c hc.ne') hA.det_pos.ne'.isUnit

/-- **Precision Scaling Identity** under conditional prior $\beta \mid \sigma^2 \sim
\mathcal{N}(\mu, \sigma^2 \Sigma)$:
$\tilde{\Sigma}^{-1}(\sigma^2 \Sigma, \sigma^2) = \sigma^{-2} \hat{\Sigma}^{-1}$. -/
theorem linearPostPrecision_smul_self {Ω κ : Type*} [Fintype Ω] [Fintype κ] [DecidableEq κ]
    (x : Ω → EuclideanSpace ℝ κ) {cov : Matrix κ κ ℝ} (hcov : cov.PosDef)
    {σ2 : ℝ} (hσ2 : 0 < σ2) :
    linearPostPrecision x (σ2 • cov) σ2 = σ2⁻¹ • nigPostPrecision x cov := by
  rw [linearPostPrecision_def, nigPostPrecision_def, inv_smul_posDef hcov hσ2, smul_add]

/-- **Covariance Scaling Identity** under conditional prior $\beta \mid \sigma^2 \sim
\mathcal{N}(\mu, \sigma^2 \Sigma)$:
$\tilde{\Sigma}(\sigma^2 \Sigma, \sigma^2) = \sigma^2 \hat{\Sigma}$. -/
theorem linearPostCov_smul_self {Ω κ : Type*} [Fintype Ω] [Fintype κ] [DecidableEq κ]
    (x : Ω → EuclideanSpace ℝ κ) {cov : Matrix κ κ ℝ} (hcov : cov.PosDef)
    {σ2 : ℝ} (hσ2 : 0 < σ2) :
    linearPostCov x (σ2 • cov) σ2 = σ2 • nigPostCov x cov := by
  have hP := posDef_nigPostPrecision x hcov
  rw [linearPostCov_def, linearPostPrecision_smul_self x hcov hσ2,
    inv_smul_posDef hP (inv_pos.mpr hσ2), inv_inv, nigPostCov_def]

/-- **Posterior Mean Invariance** under conditional prior $\beta \mid \sigma^2 \sim
\mathcal{N}(\mu, \sigma^2 \Sigma)$:
$\tilde{\mu}(\sigma^2 \Sigma, \sigma^2) = \hat{\mu}$. -/
theorem linearPostMean_smul_self {Ω κ : Type*} [Fintype Ω] [Fintype κ] [DecidableEq κ]
    (x : Ω → EuclideanSpace ℝ κ) (y : Ω → ℝ) (μ : EuclideanSpace ℝ κ)
    {cov : Matrix κ κ ℝ} (hcov : cov.PosDef) {σ2 : ℝ} (hσ2 : 0 < σ2) :
    linearPostMean x y μ (σ2 • cov) σ2 = nigPostMean x y μ cov := by
  rw [linearPostMean_def, linearPostCov_smul_self x hcov hσ2, inv_smul_posDef hcov hσ2,
    nigPostMean_def]
  simp only [map_smul, LinearMap.smul_apply, ← smul_add, smul_smul,
    inv_mul_cancel₀ hσ2.ne', one_smul]

/-- **Conditional Log Integrated Likelihood** under $\beta \mid \sigma^2 \sim
\mathcal{N}(\mu, \sigma^2 \Sigma)$ (Section 2.3, line 123):
$$\log p(\mathcal{D} \mid \mathcal{M}, \sigma^2) = -\frac{1}{2}\left(
  \log |\hat{\Sigma}^{-1}| + \log |\Sigma| + n\log(2\pi\sigma^2) +
  \sigma^{-2}\langle \mu, \Sigma^{-1}\mu\rangle + \sigma^{-2}\sum_i y_i^2 -
  \sigma^{-2}\langle \hat{\mu}, \hat{\Sigma}^{-1}\hat{\mu}\rangle\right).$$ -/
theorem log_linearIntegratedLikelihood_nig_cond {Ω κ : Type*}
    [Fintype Ω] [Fintype κ] [DecidableEq κ]
    (x : Ω → EuclideanSpace ℝ κ) (y : Ω → ℝ) (μ : EuclideanSpace ℝ κ)
    {cov : Matrix κ κ ℝ} (hcov : cov.PosDef) {σ2 : ℝ} (hσ2 : 0 < σ2) :
    Real.log (linearIntegratedLikelihood x y μ (σ2 • cov) σ2) =
      let S_hat_inv := nigPostPrecision x cov;
      let μ_hat := nigPostMean x y μ cov;
      -(1 / 2 : ℝ) *
        (Real.log S_hat_inv.det + Real.log cov.det +
          (Fintype.card Ω : ℝ) * Real.log (2 * Real.pi * σ2) +
          σ2⁻¹ * ⟪μ, cov⁻¹.toEuclideanLin μ⟫ + σ2⁻¹ * (∑ i : Ω, y i ^ 2) -
          σ2⁻¹ * ⟪μ_hat, S_hat_inv.toEuclideanLin μ_hat⟫) := by
  have hP := posDef_nigPostPrecision x hcov
  rw [log_linearIntegratedLikelihood_eq_closedForm x y μ (hcov.smul hσ2) hσ2,
    linearClosedFormLogIntegratedLikelihood_def]
  simp only [linearPostPrecision_smul_self x hcov hσ2, linearPostMean_smul_self x y μ hcov hσ2,
    inv_smul_posDef hcov hσ2, Matrix.det_smul, map_smul, LinearMap.smul_apply, inner_smul_right]
  rw [Real.log_mul (pow_ne_zero _ (inv_ne_zero hσ2.ne')) hP.det_pos.ne',
    Real.log_mul (pow_ne_zero _ hσ2.ne') hcov.det_pos.ne',
    Real.log_pow, Real.log_pow, Real.log_inv]
  ring

/-- Simplified product form of `linearIntegratedLikelihood x y μ (σ2 • cov) σ2` for `0 < σ2`,
isolating the $\sigma^2$-dependence $(\sigma^2)^{-n/2} \exp(-(b' - b) / \sigma^2)$. -/
theorem linearIntegratedLikelihood_nig_cond_eq {Ω κ : Type*}
    [Fintype Ω] [Fintype κ] [DecidableEq κ]
    (x : Ω → EuclideanSpace ℝ κ) (y : Ω → ℝ) (μ : EuclideanSpace ℝ κ)
    {cov : Matrix κ κ ℝ} (hcov : cov.PosDef) (b : ℝ) {σ2 : ℝ} (hσ2 : 0 < σ2) :
    linearIntegratedLikelihood x y μ (σ2 • cov) σ2 =
      ((2 * Real.pi) ^ ((Fintype.card Ω : ℝ) / 2) *
          (nigPostPrecision x cov).det ^ ((1 : ℝ) / 2) *
          cov.det ^ ((1 : ℝ) / 2))⁻¹ *
        σ2 ^ (-(Fintype.card Ω : ℝ) / 2) *
        Real.exp (-(nigPostScale x y μ cov b - b) / σ2) := by
  have hP := posDef_nigPostPrecision x hcov
  have hlik_pos : 0 < linearIntegratedLikelihood x y μ (σ2 • cov) σ2 := by
    rw [linearIntegratedLikelihood_eq_closedForm x y μ (hcov.smul hσ2) hσ2,
      linearClosedFormIntegratedLikelihood_def]
    have hC := posDef_linearPostCov x (hcov.smul hσ2) hσ2
    have h1 := hC.det_pos; have h2 := (hcov.smul hσ2).det_pos; positivity
  have hrhs_pos : 0 < ((2 * Real.pi) ^ ((Fintype.card Ω : ℝ) / 2) *
      (nigPostPrecision x cov).det ^ ((1 : ℝ) / 2) *
      cov.det ^ ((1 : ℝ) / 2))⁻¹ *
      σ2 ^ (-(Fintype.card Ω : ℝ) / 2) *
      Real.exp (-(nigPostScale x y μ cov b - b) / σ2) := by
    have h1 := hP.det_pos; have h2 := hcov.det_pos; positivity
  apply Real.log_injOn_pos hlik_pos hrhs_pos
  rw [log_linearIntegratedLikelihood_nig_cond x y μ hcov hσ2]
  have hdetP : 0 < (nigPostPrecision x cov).det ^ ((1 : ℝ) / 2) :=
    Real.rpow_pos_of_pos hP.det_pos _
  have hdetC : 0 < cov.det ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hcov.det_pos _
  have hpi : 0 < (2 * Real.pi) ^ ((Fintype.card Ω : ℝ) / 2) :=
    Real.rpow_pos_of_pos (by positivity) _
  rw [Real.log_mul (by positivity) (Real.exp_ne_zero _),
    Real.log_mul (inv_ne_zero (by positivity)) (Real.rpow_pos_of_pos hσ2 _).ne',
    Real.log_inv, Real.log_mul (mul_pos hpi hdetP).ne' hdetC.ne',
    Real.log_mul hpi.ne' hdetP.ne', Real.log_rpow (by positivity),
    Real.log_rpow hP.det_pos, Real.log_rpow hcov.det_pos, Real.log_rpow hσ2,
    Real.log_exp, Real.log_mul (by positivity) hσ2.ne', nigPostScale_def]
  field_simp [hσ2.ne']; ring

/-- **Pointwise NIG Marginal-Likelihood Factorization**: for all `0 < a`, `0 < b`, and `σ2 : ℝ`,
$$p(\mathcal{D} \mid \mathcal{M}, \sigma^2)\, \mathcal{IG}(\sigma^2; a, b) =
  p(\mathcal{D} \mid \mathcal{M})\, \mathcal{IG}(\sigma^2; a + n/2, b').$$ -/
theorem nig_integratedLikelihood_mul_inverseGammaPDFReal {Ω κ : Type*}
    [Fintype Ω] [Fintype κ] [DecidableEq κ]
    (x : Ω → EuclideanSpace ℝ κ) (y : Ω → ℝ) (μ : EuclideanSpace ℝ κ)
    {cov : Matrix κ κ ℝ} (hcov : cov.PosDef) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (σ2 : ℝ) :
    linearIntegratedLikelihood x y μ (σ2 • cov) σ2 * inverseGammaPDFReal a b σ2 =
      nigClosedFormEvidence x y μ cov a b *
        inverseGammaPDFReal (a + (Fintype.card Ω : ℝ) / 2) (nigPostScale x y μ cov b) σ2 := by
  rcases le_or_gt σ2 0 with hσ2 | hσ2
  · rw [inverseGammaPDFReal_of_nonpos hσ2, inverseGammaPDFReal_of_nonpos hσ2, mul_zero, mul_zero]
  have hP := posDef_nigPostPrecision x hcov
  have hb' : 0 < nigPostScale x y μ cov b := nigPostScale_pos x y μ hcov hb
  have ha' : 0 < a + (Fintype.card Ω : ℝ) / 2 := by positivity
  rw [linearIntegratedLikelihood_nig_cond_eq x y μ hcov b hσ2,
    inverseGammaPDFReal_of_pos ha hb hσ2, inverseGammaPDFReal_of_pos ha' hb' hσ2,
    nigClosedFormEvidence_def]
  set n : ℝ := (Fintype.card Ω : ℝ)
  set b' : ℝ := nigPostScale x y μ cov b
  have hσ_pow : σ2 ^ (-n / 2) * σ2 ^ (-a - 1) = σ2 ^ (-(a + n / 2) - 1) := by
    rw [← Real.rpow_add hσ2]; congr 1; ring
  have hexp : Real.exp (-(b' - b) / σ2) * Real.exp (-b / σ2) = Real.exp (-b' / σ2) := by
    rw [← Real.exp_add]; congr 1; ring
  calc (((2 * Real.pi) ^ (n / 2) * (nigPostPrecision x cov).det ^ ((1 : ℝ) / 2) *
          cov.det ^ ((1 : ℝ) / 2))⁻¹ * σ2 ^ (-n / 2) * Real.exp (-(b' - b) / σ2)) *
        (b ^ a / Real.Gamma a * σ2 ^ (-a - 1) * Real.exp (-b / σ2))
      = (b ^ a * Real.Gamma (n / 2 + a)) /
          ((2 * Real.pi) ^ (n / 2) * (nigPostPrecision x cov).det ^ ((1 : ℝ) / 2) *
            cov.det ^ ((1 : ℝ) / 2) * Real.Gamma a * b' ^ (a + n / 2)) *
        (b' ^ (a + n / 2) / Real.Gamma (a + n / 2) *
          (σ2 ^ (-n / 2) * σ2 ^ (-a - 1)) *
          (Real.exp (-(b' - b) / σ2) * Real.exp (-b / σ2))) := by
        have hb'_ne : b' ^ (a + n / 2) ≠ 0 := (Real.rpow_pos_of_pos hb' _).ne'
        have hΓ_ne : Real.Gamma (a + n / 2) ≠ 0 := (Real.Gamma_pos_of_pos ha').ne'
        rw [add_comm (n / 2) a]
        set g := Real.Gamma (a + n / 2)
        have hg : g ≠ 0 := hΓ_ne
        field_simp [hb'_ne, hg]
    _ = _ := by rw [hσ_pow, hexp]

/-- **Full Joint Normal-Inverse-Gamma Conjugacy** (Section 2.3, line 121):
$p(\mathcal{D} \mid \mathcal{M}, \beta, \sigma^2)\,p(\beta \mid \sigma^2)\,p(\sigma^2) =
p(\mathcal{D} \mid \mathcal{M})\,\mathcal{N}(\beta; \hat{\mu}, \sigma^2\hat{\Sigma})\,
\mathcal{IG}(\sigma^2; a + n/2, b')$. -/
theorem nig_joint_conjugacy_density {Ω κ : Type*} [Fintype Ω] [Fintype κ] [DecidableEq κ]
    (x : Ω → EuclideanSpace ℝ κ) (y : Ω → ℝ) (μ : EuclideanSpace ℝ κ)
    {cov : Matrix κ κ ℝ} (hcov : cov.PosDef) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (β : EuclideanSpace ℝ κ) (σ2 : ℝ) :
    linearLikelihood x y β σ2 * multivariateGaussianPDFReal μ (σ2 • cov) β *
        inverseGammaPDFReal a b σ2 =
      nigClosedFormEvidence x y μ cov a b *
        (multivariateGaussianPDFReal (nigPostMean x y μ cov) (σ2 • nigPostCov x cov) β *
          inverseGammaPDFReal (a + (Fintype.card Ω : ℝ) / 2) (nigPostScale x y μ cov b) σ2) := by
  rcases le_or_gt σ2 0 with hσ2 | hσ2
  · rw [inverseGammaPDFReal_of_nonpos hσ2, inverseGammaPDFReal_of_nonpos hσ2]; ring
  have hP := posDef_nigPostPrecision x hcov
  have hC := posDef_nigPostCov x hcov
  have hlik_gauss : linearLikelihood x y β σ2 * multivariateGaussianPDFReal μ (σ2 • cov) β =
      linearIntegratedLikelihood x y μ (σ2 • cov) σ2 *
        multivariateGaussianPDFReal (nigPostMean x y μ cov) (σ2 • nigPostCov x cov) β := by
    rw [linearLikelihood_eq_rpow_mul_exp x y β hσ2, multivariateGaussianPDFReal_def,
      multivariateGaussianPDFReal_def,
      linearIntegratedLikelihood_eq_closedForm x y μ (hcov.smul hσ2) hσ2,
      linearClosedFormIntegratedLikelihood_def,
      linearPostPrecision_smul_self x hcov hσ2, linearPostCov_smul_self x hcov hσ2,
      linearPostMean_smul_self x y μ hcov hσ2]
    dsimp only
    have hq := linear_quad_form_completed x y μ (hcov.smul hσ2) β hσ2
    rw [linearPostPrecision_smul_self x hcov hσ2, linearPostMean_smul_self x y μ hcov hσ2,
      inv_smul_posDef hcov hσ2] at hq
    simp only [map_smul, LinearMap.smul_apply, inner_smul_right] at hq
    have hexp : Real.exp (-((∑ i : Ω, (y i - ⟪β, x i⟫) ^ 2) / (2 * σ2))) *
        Real.exp (-⟪β - μ, (σ2 • cov)⁻¹.toEuclideanLin (β - μ)⟫ / 2) =
        Real.exp (-(1 / 2 : ℝ) *
          (⟪μ, (σ2 • cov)⁻¹.toEuclideanLin μ⟫ + σ2⁻¹ * ∑ i : Ω, y i ^ 2 -
            ⟪nigPostMean x y μ cov,
              (σ2⁻¹ • nigPostPrecision x cov).toEuclideanLin (nigPostMean x y μ cov)⟫)) *
          Real.exp (-⟪β - nigPostMean x y μ cov,
            (σ2 • nigPostCov x cov)⁻¹.toEuclideanLin (β - nigPostMean x y μ cov)⟫ / 2) := by
      rw [← Real.exp_add, ← Real.exp_add, inv_smul_posDef hcov hσ2, inv_smul_posDef hC hσ2,
        show (nigPostCov x cov)⁻¹ = nigPostPrecision x cov from
          Matrix.nonsing_inv_nonsing_inv _ hP.det_pos.ne'.isUnit]
      simp only [map_smul, LinearMap.smul_apply, inner_smul_right]
      congr 1
      have hdiv : (∑ i : Ω, (y i - ⟪β, x i⟫) ^ 2) / (2 * σ2) =
          (1 / 2 : ℝ) * (σ2⁻¹ * ∑ i : Ω, (y i - ⟪β, x i⟫) ^ 2) := by ring
      linarith [hq, hdiv]
    have hdet : (σ2 • cov).det ^ (-(1 : ℝ) / 2) =
        ((σ2 • nigPostCov x cov).det ^ ((1 : ℝ) / 2) / (σ2 • cov).det ^ ((1 : ℝ) / 2)) *
          (σ2 • nigPostCov x cov).det ^ (-(1 : ℝ) / 2) := by
      have h1 : (σ2 • nigPostCov x cov).det ^ ((1 : ℝ) / 2) *
          (σ2 • nigPostCov x cov).det ^ (-(1 : ℝ) / 2) = 1 := by
        rw [← Real.rpow_add (hC.smul hσ2).det_pos,
          show (1 : ℝ) / 2 + -(1 : ℝ) / 2 = 0 by ring, Real.rpow_zero]
      have h2 : (σ2 • cov).det ^ (-(1 : ℝ) / 2) = ((σ2 • cov).det ^ ((1 : ℝ) / 2))⁻¹ := by
        rw [← Real.rpow_neg (hcov.smul hσ2).det_pos.le]; congr 1; ring
      rw [h2, div_eq_mul_inv ((σ2 • nigPostCov x cov).det ^ ((1 : ℝ) / 2)),
        mul_right_comm, h1, one_mul]
    calc ((2 * Real.pi * σ2) ^ (-(Fintype.card Ω : ℝ) / 2) *
            Real.exp (-((∑ i : Ω, (y i - ⟪β, x i⟫) ^ 2) / (2 * σ2)))) *
          ((2 * Real.pi) ^ (-(Fintype.card κ : ℝ) / 2) *
            (σ2 • cov).det ^ (-(1 : ℝ) / 2) *
            Real.exp (-⟪β - μ, (σ2 • cov)⁻¹.toEuclideanLin (β - μ)⟫ / 2))
        = (2 * Real.pi * σ2) ^ (-(Fintype.card Ω : ℝ) / 2) *
            (2 * Real.pi) ^ (-(Fintype.card κ : ℝ) / 2) *
            (σ2 • cov).det ^ (-(1 : ℝ) / 2) *
            (Real.exp (-((∑ i : Ω, (y i - ⟪β, x i⟫) ^ 2) / (2 * σ2))) *
              Real.exp (-⟪β - μ, (σ2 • cov)⁻¹.toEuclideanLin (β - μ)⟫ / 2)) := by ring
      _ = _ := by
        rw [hexp, hdet, show -(Fintype.card Ω : ℝ) / 2 = -((Fintype.card Ω : ℝ) / 2) by ring,
          Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2 * Real.pi * σ2),
          div_eq_mul_inv ((σ2 • nigPostCov x cov).det ^ ((1 : ℝ) / 2)),
          div_eq_mul_inv ((σ2 • nigPostCov x cov).det ^ ((1 : ℝ) / 2)), mul_inv]
        ring
  rw [hlik_gauss, mul_right_comm,
    nig_integratedLikelihood_mul_inverseGammaPDFReal x y μ hcov ha hb σ2]
  ring

/-- The conjugate normal-inverse-gamma marginal likelihood equals
`ProbabilityTheory.continuousBayesEvidence` with prior `inverseGammaPDFReal a b`. -/
theorem nig_marginalLikelihood_eq_continuousBayesEvidence {Ω κ : Type*}
    [Fintype Ω] [Fintype κ] [DecidableEq κ]
    (x : Ω → EuclideanSpace ℝ κ) (y : Ω → ℝ) (μ : EuclideanSpace ℝ κ)
    (cov : Matrix κ κ ℝ) (a b : ℝ) :
    (∫ σ2 : ℝ, linearIntegratedLikelihood x y μ (σ2 • cov) σ2 *
      inverseGammaPDFReal a b σ2) =
      continuousBayesEvidence (inverseGammaPDFReal a b)
        (fun σ2 ↦ linearIntegratedLikelihood x y μ (σ2 • cov) σ2) := by
  rw [continuousBayesEvidence_def]

/-- **Closed-Form Model Evidence (Marginal Likelihood)** under the conjugate
normal-inverse-gamma prior $\mathcal{NIG}(a, b, \mu, \Sigma)$:
$$\int_{-\infty}^{\infty} p(\mathcal{D} \mid \mathcal{M}, \sigma^2)\,
  \mathcal{IG}(\sigma^2; a, b)\, d\sigma^2 = p(\mathcal{D} \mid \mathcal{M}).$$ -/
theorem nig_marginalLikelihood_eq_closedForm {Ω κ : Type*}
    [Fintype Ω] [Fintype κ] [DecidableEq κ]
    (x : Ω → EuclideanSpace ℝ κ) (y : Ω → ℝ) (μ : EuclideanSpace ℝ κ)
    {cov : Matrix κ κ ℝ} (hcov : cov.PosDef) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ σ2 : ℝ, linearIntegratedLikelihood x y μ (σ2 • cov) σ2 * inverseGammaPDFReal a b σ2 =
      nigClosedFormEvidence x y μ cov a b := by
  have hb' := nigPostScale_pos x y μ hcov hb
  simp_rw [nig_integratedLikelihood_mul_inverseGammaPDFReal x y μ hcov ha hb]
  rw [integral_const_mul,
    ProbabilityTheory.integral_inverseGammaPDFReal_eq_one (by positivity) hb', mul_one]

/-- **Closed-Form Log Model Evidence** under the conjugate normal-inverse-gamma prior
$\mathcal{NIG}(a, b, \mu, \Sigma)$ (Section 2.3, lines 124–125):
$$\log \int_{-\infty}^{\infty} p(\mathcal{D} \mid \mathcal{M}, \sigma^2)\,
  \mathcal{IG}(\sigma^2; a, b)\, d\sigma^2 =
  -\frac{1}{2}\Bigl(\log |\hat{\Sigma}^{-1}| + \log |\Sigma| + n\log(2\pi) - 2a\log b +
    (2a + n)\log b' - 2\log \Gamma(n/2 + a) + 2\log \Gamma(a)\Bigr).$$ -/
theorem log_nig_marginalLikelihood_eq_closedForm {Ω κ : Type*}
    [Fintype Ω] [Fintype κ] [DecidableEq κ]
    (x : Ω → EuclideanSpace ℝ κ) (y : Ω → ℝ) (μ : EuclideanSpace ℝ κ)
    {cov : Matrix κ κ ℝ} (hcov : cov.PosDef) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.log (∫ σ2 : ℝ, linearIntegratedLikelihood x y μ (σ2 • cov) σ2 *
        inverseGammaPDFReal a b σ2) =
      nigClosedFormLogEvidence x y μ cov a b := by
  have hP := posDef_nigPostPrecision x hcov
  have hb' := nigPostScale_pos x y μ hcov hb
  have ha' : 0 < (Fintype.card Ω : ℝ) / 2 + a := by positivity
  rw [nig_marginalLikelihood_eq_closedForm x y μ hcov ha hb,
    nigClosedFormEvidence_def, nigClosedFormLogEvidence_def]
  set n : ℝ := (Fintype.card Ω : ℝ)
  set b' : ℝ := nigPostScale x y μ cov b
  have h1 : 0 < b ^ a := Real.rpow_pos_of_pos hb a
  have h2 : 0 < Real.Gamma (n / 2 + a) := Real.Gamma_pos_of_pos ha'
  have h3 : 0 < (2 * Real.pi) ^ (n / 2) := Real.rpow_pos_of_pos (by positivity) _
  have h4 : 0 < (nigPostPrecision x cov).det ^ ((1 : ℝ) / 2) :=
    Real.rpow_pos_of_pos hP.det_pos _
  have h5 : 0 < cov.det ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hcov.det_pos _
  have h6 : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
  have h7 : 0 < b' ^ (a + n / 2) := Real.rpow_pos_of_pos hb' _
  rw [Real.log_div (mul_pos h1 h2).ne'
      (mul_pos (mul_pos (mul_pos (mul_pos h3 h4) h5) h6) h7).ne',
    Real.log_mul h1.ne' h2.ne',
    Real.log_mul (mul_pos (mul_pos (mul_pos h3 h4) h5) h6).ne' h7.ne',
    Real.log_mul (mul_pos (mul_pos h3 h4) h5).ne' h6.ne',
    Real.log_mul (mul_pos h3 h4).ne' h5.ne',
    Real.log_mul h3.ne' h4.ne',
    Real.log_rpow hb, Real.log_rpow (by positivity), Real.log_rpow hP.det_pos,
    Real.log_rpow hcov.det_pos, Real.log_rpow hb']
  ring

/-- **Zero-Mean Closed-Form Log Model Evidence** under $\mathcal{NIG}(a, b, 0, \Sigma)$,
matching Section 2.3 (lines 117–125) verbatim. -/
theorem log_nig_marginalLikelihood_zero_mean_eq_closedForm {Ω κ : Type*}
    [Fintype Ω] [Fintype κ] [DecidableEq κ]
    (x : Ω → EuclideanSpace ℝ κ) (y : Ω → ℝ)
    {cov : Matrix κ κ ℝ} (hcov : cov.PosDef) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.log (∫ σ2 : ℝ, linearIntegratedLikelihood x y 0 (σ2 • cov) σ2 *
        inverseGammaPDFReal a b σ2) =
      let S_hat_inv := nigPostPrecision x cov;
      let b' := nigPostScaleZero x y cov b;
      let n : ℝ := Fintype.card Ω;
      -(1 / 2 : ℝ) *
        (Real.log S_hat_inv.det + Real.log cov.det + n * Real.log (2 * Real.pi) -
          2 * a * Real.log b + (2 * a + n) * Real.log b' -
          2 * Real.log (Real.Gamma (n / 2 + a)) + 2 * Real.log (Real.Gamma a)) := by
  rw [log_nig_marginalLikelihood_eq_closedForm x y 0 hcov ha hb,
    nigClosedFormLogEvidence_def, nigPostScale_zero_eq x y hcov b]

end NIGTheorems

end Papers.arxiv_2207_02144
