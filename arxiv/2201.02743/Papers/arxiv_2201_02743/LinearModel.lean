module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Maullin-Sapey, Armin Schwartzman,
   Thomas E. Nichols, "Spatial Confidence Regions for Combinations of Excursion Sets in Image
   Analysis", arXiv:2201.02743 (v1), https://arxiv.org/abs/2201.02743. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.EmpiricalBernstein
public import PaperLib.Statistics.LinearModel.GeneralizedLeastSquares
public import PaperLib.Statistics.Whitening.Basic
public import Papers.arxiv_2201_02743.Corollaries
public import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Spatial Conjunction Inference for the Linear Model and Wild $t$-Bootstrap

This module formalizes Section 3 and the Section 4.1 simulation model of Thomas Maullin-Sapey,
Armin Schwartzman, and Thomas E. Nichols,
*"Spatial Confidence Regions for Combinations of Excursion Sets in Image Analysis"*
(`arXiv:2201.02743v1`), built directly on canonical `PaperLib` and `TauCeti` carriers for
Generalized Least Squares (`ProbabilityTheory.glsGramMatrix`,
`ProbabilityTheory.glsDispersionMatrix`, `ProbabilityTheory.glsEstimator`), positive-definite
matrix inverse square roots (`Matrix.posDefInvSqrt`), sample standard deviations
(`ProbabilityTheory.unbiasedSampleStdDev`), and the Rademacher law
(`TauCeti.Probability.rademacherMeasure`):

1. **Section 3.1 Model Specification**:
   * the spatially-varying Linear Model $Y^i(s) = X^i \beta^i(s) + \epsilon^i(s)$ with error
     covariance matrix $\Sigma^i(s)$ (`SpatialLinearModel`, `SpatialLinearModel.response`) and
     plug-in covariance replacement $\Sigma^i(s) \mapsto \hat{\Sigma}^i(s)$
     (`SpatialLinearModel.withCov`),
   * the Generalized Least Squares (GLS) information matrix $X^{i'} \Sigma^i(s)^{-1} X^i$
     (`SpatialLinearModel.glsInfo`), dispersion matrix
     $(X^{i'} \Sigma^i(s)^{-1} X^i)^{-1}$ (`SpatialLinearModel.glsDispersion`), and parameter
     estimator $\hat{\beta}^i(s) = (X^{i'} \Sigma^i(s)^{-1} X^i)^{-1} X^{i'} \Sigma^i(s)^{-1}
     Y^i(s)$ (`SpatialLinearModel.glsBetaHat`),
   * the contrast target $\mu^i(s) = {L^i}' \beta^i(s)$ (`SpatialLinearModel.targetField`),
     contrast estimator $\hat{\mu}_n^i(s) = {L^i}' \hat{\beta}^i(s)$
     (`SpatialLinearModel.contrastEst`), contrast variance
     ${L^i}' (X^{i'} \Sigma^i(s)^{-1} X^i)^{-1} L^i$ (`SpatialLinearModel.contrastVariance`),
     and contrast standard error $\tau_n \sigma^i(s)$ (`SpatialLinearModel.contrastStdError`;
     `JASA-template.tex` lines 293–295 and 301 print $\tau_n^{-1} \sigma^i(s)$ by a typographical
     exponent flip relative to Assumption 2.2.1 where $\tau_n \to 0$),
   * positive definiteness of the GLS information/dispersion matrices (`posDef_glsInfo`,
     `posDef_glsDispersion`), non-negativity and strict positivity of `contrastVariance`
     (`contrastVariance_nonneg`, `contrastVariance_pos`, `contrastStdError_sq`),
   * exact Gauss–Markov linear decomposition (`glsBetaHat_response_eq_add`,
     `contrastEst_response_sub_targetField`), finite-sample unbiasedness (`integral_glsBetaHat`,
     `integral_contrastEst`), and exact variance (`cov_glsBetaHat`, `variance_contrastEst`),
   * the shared-model multi-contrast specialization (`SpatialLinearModel.shared`,
     `glsBetaHat_shared_eq`) of Section 3.1 paragraph 2, and
   * the Section 4.1 location-noise simulation model $Y^i(s) = \mu^i(s) + \epsilon^i(s)$ with
     $\Sigma^i(s) = \sigma^i(s) I_n$ (, `SpatialLinearModel.locationModel`),
     proving that `contrastEst` is the sample mean, `contrastStdError` is
     $\sqrt{\sigma^i(s) / n}$, and for $\sigma^i(s) = 1$ equals $\sqrt{n^{-1}} = n^{-1/2}$
     (`contrastStdError_locationModel_unit`).
2. **Section 3.2 The Wild $t$-Bootstrap**:
   * the whitened residual vector
     $R^i(s) = [\hat{\Sigma}^i(s)]^{-1/2} (Y^i(s) - X^i \hat{\beta}^i(s))$
     (`SpatialLinearModel.whitenedResidual`, using canonical `Matrix.posDefInvSqrt`) and its
     invariance under shifts of $\beta^i(s)$ (`whitenedResidual_response_eq`),
   * the Rademacher bootstrap sample $\{r_l R_l^i(s)\}_{l=1}^n$ (`wildBootstrapSample`), its
     sample standard deviation $\hat{\sigma}^{*, i}(s)$ (`wildBootstrapStd`, using canonical
     `ProbabilityTheory.unbiasedSampleStdDev`, with strict positivity totalization guard
     `wildBootstrapStd_pos_of_exists_ne`), the wild $t$-bootstrap field
     $\tilde{G}^i(s) = n^{-1/2} \sum_{l=1}^n \frac{r_l R_l^i(s)}{\hat{\sigma}^{*, i}(s)}$
     (`wildBootstrapField`, continuous packaging `wildBootstrapCtsField`), and its sign symmetry
     under $r \mapsto -r$ (`wildBootstrapStd_neg`, `wildBootstrapField_neg`),
   * the plug-in wild $t$-bootstrap maximum statistic
     $$\tilde{H} = \max_{\alpha \in \mathcal{P}^+(\mathcal{M})}
       \left(\sup_{s \in \partial^\alpha \hat{\mathcal{F}}_c}
         \left|\min_{i \in \alpha} (\tilde{G}^i(s))\right|\right)$$
     (, `wildBootstrapMaxStat`), wired directly to `wildBootstrapField`, and
   * the stochastic i.i.d. Rademacher multiplier measure (`rademacherSeqMeasure`), almost-sure
     $\{-1, 1\}^n$ support (`ae_rademacherSeqMeasure_eq_one_or_neg_one`), negation invariance
     (`rademacherSeqMeasure_map_neg`), distributional symmetry of $\tilde{G}$
     (`wildBootstrapField_neg_symmetric_measure`), and exact conditional mean zero and variance
     of the unnormalized wild bootstrap field (`unnormalizedWildBootstrap`,
     `integral_unnormalizedWildBootstrap_rademacher`,
     `variance_unnormalizedWildBootstrap_rademacher`).

## Main declarations

* `Papers.arxiv_2201_02743.SpatialLinearModel`,
  `Papers.arxiv_2201_02743.SpatialLinearModel.withCov`: Section 3.1 spatially-varying Linear
  Model and plug-in covariance replacement.
* `Papers.arxiv_2201_02743.SpatialLinearModel.glsInfo`,
  `Papers.arxiv_2201_02743.SpatialLinearModel.glsDispersion`,
  `Papers.arxiv_2201_02743.SpatialLinearModel.glsBetaHat`,
  `Papers.arxiv_2201_02743.SpatialLinearModel.targetField`,
  `Papers.arxiv_2201_02743.SpatialLinearModel.contrastEst`,
  `Papers.arxiv_2201_02743.SpatialLinearModel.contrastVariance`,
  `Papers.arxiv_2201_02743.SpatialLinearModel.contrastStdError`: GLS and contrast quantities.
* `Papers.arxiv_2201_02743.SpatialLinearModel.contrastVariance_nonneg`,
  `Papers.arxiv_2201_02743.SpatialLinearModel.integral_contrastEst`,
  `Papers.arxiv_2201_02743.SpatialLinearModel.variance_contrastEst`: positivity, unbiasedness,
  and exact variance of the GLS contrast estimator.
* `Papers.arxiv_2201_02743.SpatialLinearModel.locationModel`,
  `Papers.arxiv_2201_02743.SpatialLinearModel.contrastEst_locationModel`,
  `Papers.arxiv_2201_02743.SpatialLinearModel.contrastStdError_locationModel`,
  `Papers.arxiv_2201_02743.SpatialLinearModel.contrastStdError_locationModel_unit`: Section 4.1
  location-noise model identities.
* `Papers.arxiv_2201_02743.SpatialLinearModel.whitenedResidual`,
  `Papers.arxiv_2201_02743.wildBootstrapSample`,
  `Papers.arxiv_2201_02743.wildBootstrapStd`,
  `Papers.arxiv_2201_02743.wildBootstrapStd_pos_of_exists_ne`,
  `Papers.arxiv_2201_02743.wildBootstrapField`,
  `Papers.arxiv_2201_02743.wildBootstrapCtsField`,
  `Papers.arxiv_2201_02743.wildBootstrapMaxStat`: Section 3.2 wild $t$-bootstrap carriers.
* `Papers.arxiv_2201_02743.rademacherSeqMeasure`,
  `Papers.arxiv_2201_02743.ae_rademacherSeqMeasure_eq_one_or_neg_one`,
  `Papers.arxiv_2201_02743.rademacherSeqMeasure_map_neg`,
  `Papers.arxiv_2201_02743.wildBootstrapField_neg_symmetric_measure`,
  `Papers.arxiv_2201_02743.unnormalizedWildBootstrap`,
  `Papers.arxiv_2201_02743.integral_unnormalizedWildBootstrap_rademacher`,
  `Papers.arxiv_2201_02743.variance_unnormalizedWildBootstrap_rademacher`: stochastic Rademacher
  wild $t$-bootstrap symmetry and moments.

## Source correspondence

* Section 3.1 (, , lines 285–301 of `JASA-template.tex`):
  `SpatialLinearModel`, `withCov`, `response`, `glsInfo`, `glsDispersion`, `glsBetaHat`,
  `targetField`, `contrastEst`, `contrastVariance`, `contrastStdError`, `integral_contrastEst`,
  `variance_contrastEst`, `shared`, `glsBetaHat_shared_eq`.
* Section 3.2 (, , lines 310–326 of `JASA-template.tex`):
  `whitenedResidual`, `whitenedResidual_response_eq`, `wildBootstrapSample`, `wildBootstrapStd`,
  `wildBootstrapStd_pos_of_exists_ne`, `wildBootstrapField`, `wildBootstrapField_neg`,
  `wildBootstrapCtsField`, `wildBootstrapMaxStat`, `rademacherSeqMeasure`,
  `wildBootstrapField_neg_symmetric_measure`, `integral_unnormalizedWildBootstrap_rademacher`,
  `variance_unnormalizedWildBootstrap_rademacher`.
* Section 4.1 (, lines 338–353 of `JASA-template.tex`):
  `locationModel`, `targetField_locationModel`, `contrastEst_locationModel`,
  `contrastVariance_locationModel`, `contrastStdError_locationModel`,
  `contrastStdError_locationModel_unit`.
-/

public section

open Filter Function MeasureTheory Matrix ProbabilityTheory Set Topology
open scoped ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2201_02743

/-! ### Section 3.1 Spatially-varying Linear Model -/

section LinearModelSpecification

variable {ι S : Type*} {n p : ℕ}

/-- **Section 3.1 Spatially-Varying Linear Model (, lines 286–295).**
For each study condition $i \in \mathcal{M}$ and spatial location $s \in S$:
* `X i` is the $n \times p$ design matrix $X^i$,
* `β i s` is the $p \times 1$ regression parameter vector $\beta^i(s)$,
* `Sigma i s` is the $n \times n$ random error covariance matrix $\Sigma^i(s)$, and
* `L i` is the $p \times 1$ contrast vector $L^i$. -/
structure SpatialLinearModel (ι S : Type*) (n p : ℕ) where
  /-- The $n \times p$ design matrix $X^i$ for study condition $i \in \mathcal{M}$. -/
  X : ι → Matrix (Fin n) (Fin p) ℝ
  /-- The $p \times 1$ regression coefficient vector $\beta^i(s)$ at location $s \in S$. -/
  β : ι → S → Fin p → ℝ
  /-- The $n \times n$ error covariance matrix $\Sigma^i(s)$ at location $s \in S$. -/
  Sigma : ι → S → Matrix (Fin n) (Fin n) ℝ
  /-- The $p \times 1$ contrast vector $L^i$ for study condition $i \in \mathcal{M}$. -/
  L : ι → Fin p → ℝ

namespace SpatialLinearModel

/-- The spatially-varying Linear Model response vector
$Y^i(s) = X^i \beta^i(s) + \epsilon^i(s)$ (, line 287). -/
def response (M : SpatialLinearModel ι S n p) (ε : ι → S → Fin n → ℝ) (i : ι) (s : S) :
    Fin n → ℝ :=
  M.X i *ᵥ M.β i s + ε i s

/-- Definitional unfolding of `SpatialLinearModel.response`. -/
theorem response_def (M : SpatialLinearModel ι S n p) (ε : ι → S → Fin n → ℝ) (i : ι) (s : S) :
    M.response ε i s = M.X i *ᵥ M.β i s + ε i s := by rfl

/-- The $p \times p$ Generalized Least Squares (GLS) information matrix
$X^{i'} \Sigma^i(s)^{-1} X^i$, defined via canonical `ProbabilityTheory.glsGramMatrix`. -/
noncomputable def glsInfo (M : SpatialLinearModel ι S n p) (i : ι) (s : S) :
    Matrix (Fin p) (Fin p) ℝ :=
  ProbabilityTheory.glsGramMatrix (M.Sigma i s) (M.X i)

/-- Definitional unfolding of `SpatialLinearModel.glsInfo`. -/
theorem glsInfo_def (M : SpatialLinearModel ι S n p) (i : ι) (s : S) :
    M.glsInfo i s = (M.X i)ᵀ * (M.Sigma i s)⁻¹ * M.X i := by
  rfl

/-- The $p \times p$ GLS dispersion matrix $(X^{i'} \Sigma^i(s)^{-1} X^i)^{-1}$, defined via
canonical `ProbabilityTheory.glsDispersionMatrix`. -/
noncomputable def glsDispersion (M : SpatialLinearModel ι S n p) (i : ι) (s : S) :
    Matrix (Fin p) (Fin p) ℝ :=
  ProbabilityTheory.glsDispersionMatrix (M.Sigma i s) (M.X i)

/-- Definitional unfolding of `SpatialLinearModel.glsDispersion`. -/
theorem glsDispersion_def (M : SpatialLinearModel ι S n p) (i : ι) (s : S) :
    M.glsDispersion i s = (M.glsInfo i s)⁻¹ := by
  rfl

/-- The $p \times n$ GLS projection matrix
$(X^{i'} \Sigma^i(s)^{-1} X^i)^{-1} X^{i'} \Sigma^i(s)^{-1}$. -/
noncomputable def glsProj (M : SpatialLinearModel ι S n p) (i : ι) (s : S) :
    Matrix (Fin p) (Fin n) ℝ :=
  M.glsDispersion i s * (M.X i)ᵀ * (M.Sigma i s)⁻¹

/-- Definitional unfolding of `SpatialLinearModel.glsProj`. -/
theorem glsProj_def (M : SpatialLinearModel ι S n p) (i : ι) (s : S) :
    M.glsProj i s = M.glsDispersion i s * (M.X i)ᵀ * (M.Sigma i s)⁻¹ := by rfl

/-- When $\Sigma^i(s)$ is positive definite and $X^i$ has full column rank, the GLS information
matrix $X^{i'} \Sigma^i(s)^{-1} X^i$ is positive definite. -/
theorem posDef_glsInfo (M : SpatialLinearModel ι S n p) {i : ι} {s : S}
    (hSigma : (M.Sigma i s).PosDef) (hX : Function.Injective (M.X i).mulVec) :
    (M.glsInfo i s).PosDef :=
  ProbabilityTheory.posDef_glsGramMatrix hSigma hX

/-- When $\Sigma^i(s)$ is positive definite and $X^i$ has full column rank, the GLS dispersion
matrix $(X^{i'} \Sigma^i(s)^{-1} X^i)^{-1}$ is positive definite. -/
theorem posDef_glsDispersion (M : SpatialLinearModel ι S n p) {i : ι} {s : S}
    (hSigma : (M.Sigma i s).PosDef) (hX : Function.Injective (M.X i).mulVec) :
    (M.glsDispersion i s).PosDef :=
  ProbabilityTheory.posDef_glsDispersionMatrix hSigma hX

/-- When $\Sigma^i(s)$ is positive definite and $X^i$ has full column rank, the GLS projection
matrix satisfies $((X^{i'} \Sigma^i(s)^{-1} X^i)^{-1} X^{i'} \Sigma^i(s)^{-1}) X^i = I_p$. -/
theorem glsProj_mul_X (M : SpatialLinearModel ι S n p) {i : ι} {s : S}
    (hSigma : (M.Sigma i s).PosDef) (hX : Function.Injective (M.X i).mulVec) :
    M.glsProj i s * M.X i = 1 := by
  rw [glsProj_def, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (M.X i)ᵀ]
  exact ProbabilityTheory.glsDispersionMatrix_mul_glsGramMatrix hSigma hX

/-- The Generalized Least Squares (GLS) parameter estimator (line 291), defined via canonical
`ProbabilityTheory.glsEstimator`:
$$\hat{\beta}^i(s) = (X^{i'} \Sigma^i(s)^{-1} X^i)^{-1} X^{i'} \Sigma^i(s)^{-1} Y^i(s).$$ -/
noncomputable def glsBetaHat (M : SpatialLinearModel ι S n p) (Y : ι → S → Fin n → ℝ) (i : ι)
    (s : S) : Fin p → ℝ :=
  ProbabilityTheory.glsEstimator (M.Sigma i s) (M.X i) (Y i s)

/-- Definitional unfolding of `SpatialLinearModel.glsBetaHat` in matrix-vector form. -/
theorem glsBetaHat_eq_glsProj_mulVec (M : SpatialLinearModel ι S n p) (Y : ι → S → Fin n → ℝ)
    (i : ι) (s : S) :
    M.glsBetaHat Y i s = M.glsProj i s *ᵥ Y i s := by
  rw [glsBetaHat, ProbabilityTheory.glsEstimator_def, glsProj_def, glsDispersion,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-- The target contrast function $\mu^i(s) = {L^i}' \beta^i(s)$ (line 293). -/
def targetField (M : SpatialLinearModel ι S n p) (i : ι) (s : S) : ℝ :=
  M.L i ⬝ᵥ M.β i s

/-- Definitional unfolding of `SpatialLinearModel.targetField`. -/
theorem targetField_def (M : SpatialLinearModel ι S n p) (i : ι) (s : S) :
    M.targetField i s = M.L i ⬝ᵥ M.β i s := by rfl

/-- The contrast estimator function $\hat{\mu}_n^i(s) = {L^i}' \hat{\beta}^i(s)$ (line 293). -/
noncomputable def contrastEst (M : SpatialLinearModel ι S n p) (Y : ι → S → Fin n → ℝ) (i : ι)
    (s : S) : ℝ :=
  M.L i ⬝ᵥ M.glsBetaHat Y i s

/-- Definitional unfolding of `SpatialLinearModel.contrastEst`. -/
theorem contrastEst_def (M : SpatialLinearModel ι S n p) (Y : ι → S → Fin n → ℝ) (i : ι) (s : S) :
    M.contrastEst Y i s = M.L i ⬝ᵥ M.glsBetaHat Y i s := by rfl

/-- The contrast variance ${L^i}' (X^{i'} \Sigma^i(s)^{-1} X^i)^{-1} L^i$ (line 294). -/
noncomputable def contrastVariance (M : SpatialLinearModel ι S n p) (i : ι) (s : S) : ℝ :=
  M.L i ⬝ᵥ (M.glsDispersion i s *ᵥ M.L i)

/-- Definitional unfolding of `SpatialLinearModel.contrastVariance`. -/
theorem contrastVariance_def (M : SpatialLinearModel ι S n p) (i : ι) (s : S) :
    M.contrastVariance i s = M.L i ⬝ᵥ (M.glsDispersion i s *ᵥ M.L i) := by rfl

/-- The contrast standard error (Section 3.1, line 294):
$$\tau_n \sigma^i(s) =
  \left[{L^i}' (X^{i'} \Sigma^i(s)^{-1} X^i)^{-1} L^i\right]^{1/2}.$$
Note that `JASA-template.tex` lines 293–295 and 301 print $\tau_n^{-1} \sigma^i(s)$ by a
typographical exponent flip relative to Assumption 2.2.1 ($\tau_n \to 0$). -/
noncomputable def contrastStdError (M : SpatialLinearModel ι S n p) (i : ι) (s : S) : ℝ :=
  Real.sqrt (M.contrastVariance i s)

/-- Definitional unfolding of `SpatialLinearModel.contrastStdError`. -/
theorem contrastStdError_def (M : SpatialLinearModel ι S n p) (i : ι) (s : S) :
    M.contrastStdError i s = Real.sqrt (M.contrastVariance i s) := by rfl

/-- Totalization guard for `contrastStdError`: when $\Sigma^i(s)$ is positive definite and $X^i$
has full column rank, the contrast variance ${L^i}' (X^{i'} \Sigma^i(s)^{-1} X^i)^{-1} L^i$ is
non-negative. -/
theorem contrastVariance_nonneg (M : SpatialLinearModel ι S n p) {i : ι} {s : S}
    (hSigma : (M.Sigma i s).PosDef) (hX : Function.Injective (M.X i).mulVec) :
    0 ≤ M.contrastVariance i s := by
  have hpd := (Matrix.posDef_iff_dotProduct_mulVec.1 (M.posDef_glsDispersion hSigma hX)).2
  rw [contrastVariance_def]
  by_cases hL : M.L i = 0
  · simp [hL]
  · exact (hpd hL).le

/-- When $\Sigma^i(s)$ is positive definite, $X^i$ has full column rank, and $L^i \neq 0$, the
contrast variance and contrast standard error are strictly positive. -/
theorem contrastVariance_pos (M : SpatialLinearModel ι S n p) {i : ι} {s : S}
    (hSigma : (M.Sigma i s).PosDef) (hX : Function.Injective (M.X i).mulVec) (hL : M.L i ≠ 0) :
    0 < M.contrastVariance i s := by
  have hpd := (Matrix.posDef_iff_dotProduct_mulVec.1 (M.posDef_glsDispersion hSigma hX)).2
  rw [contrastVariance_def]
  exact hpd hL

/-- Squaring `contrastStdError` recovers `contrastVariance` under positive definiteness and full
column rank. -/
theorem contrastStdError_sq (M : SpatialLinearModel ι S n p) {i : ι} {s : S}
    (hSigma : (M.Sigma i s).PosDef) (hX : Function.Injective (M.X i).mulVec) :
    (M.contrastStdError i s) ^ 2 = M.contrastVariance i s :=
  Real.sq_sqrt (M.contrastVariance_nonneg hSigma hX)

/-- Strict positivity of `contrastStdError` for any non-zero contrast $L^i \neq 0$. -/
theorem contrastStdError_pos (M : SpatialLinearModel ι S n p) {i : ι} {s : S}
    (hSigma : (M.Sigma i s).PosDef) (hX : Function.Injective (M.X i).mulVec) (hL : M.L i ≠ 0) :
    0 < M.contrastStdError i s :=
  Real.sqrt_pos.2 (M.contrastVariance_pos hSigma hX hL)

/-- Exact Gauss–Markov linear decomposition of $\hat{\beta}^i(s)$ on
$Y^i(s) = X^i \beta^i(s) + \epsilon^i(s)$:
$\hat{\beta}^i(s) = \beta^i(s) + (X^{i'} \Sigma^i(s)^{-1} X^i)^{-1} X^{i'} \Sigma^i(s)^{-1}
\epsilon^i(s)$. -/
theorem glsBetaHat_response_eq_add (M : SpatialLinearModel ι S n p) (ε : ι → S → Fin n → ℝ)
    {i : ι} {s : S} (hSigma : (M.Sigma i s).PosDef) (hX : Function.Injective (M.X i).mulVec) :
    M.glsBetaHat (M.response ε) i s = M.β i s + M.glsProj i s *ᵥ ε i s := by
  rw [M.glsBetaHat_eq_glsProj_mulVec, response_def, Matrix.mulVec_add, Matrix.mulVec_mulVec,
    M.glsProj_mul_X hSigma hX, Matrix.one_mulVec]

/-- In the noiseless limit $\epsilon^i(s) = 0$, the GLS parameter estimator recovers $\beta^i(s)$
exactly. -/
theorem glsBetaHat_response_zero (M : SpatialLinearModel ι S n p) {i : ι} {s : S}
    (hSigma : (M.Sigma i s).PosDef) (hX : Function.Injective (M.X i).mulVec) :
    M.glsBetaHat (M.response 0) i s = M.β i s := by
  rw [M.glsBetaHat_response_eq_add 0 hSigma hX]
  simp

/-- Exact linear decomposition of the contrast estimation error:
$\hat{\mu}_n^i(s) - \mu^i(s) = {L^i}' (X^{i'} \Sigma^i(s)^{-1} X^i)^{-1} X^{i'} \Sigma^i(s)^{-1}
\epsilon^i(s)$. -/
theorem contrastEst_response_sub_targetField (M : SpatialLinearModel ι S n p)
    (ε : ι → S → Fin n → ℝ) {i : ι} {s : S}
    (hSigma : (M.Sigma i s).PosDef) (hX : Function.Injective (M.X i).mulVec) :
    M.contrastEst (M.response ε) i s - M.targetField i s =
      M.L i ⬝ᵥ (M.glsProj i s *ᵥ ε i s) := by
  rw [contrastEst_def, M.glsBetaHat_response_eq_add ε hSigma hX, dotProduct_add, targetField_def,
    add_sub_cancel_left]

/-- **Finite-sample unbiasedness of the GLS parameter estimator** $\hat{\beta}^i(s)$ under
zero-mean errors $\mathbb{E}[\epsilon^i(s)] = 0$ (Section 3.1). -/
theorem integral_glsBetaHat {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (M : SpatialLinearModel ι S n p)
    (Y ε : Ω → ι → S → Fin n → ℝ) {i : ι} {s : S}
    (hY : ∀ ω, Y ω i s = M.response (ε ω) i s)
    (hε_int : ∀ l : Fin n, Integrable (fun ω ↦ ε ω i s l) P)
    (hε_mean : ∀ l : Fin n, ∫ ω, ε ω i s l ∂P = 0)
    (hSigma : (M.Sigma i s).PosDef) (hX : Function.Injective (M.X i).mulVec) (j : Fin p) :
    ∫ ω, M.glsBetaHat (Y ω) i s j ∂P = M.β i s j :=
  ProbabilityTheory.integral_glsEstimator (M.Sigma i s) (M.X i) (M.β i s)
    (fun ω ↦ Y ω i s) (fun ω ↦ ε ω i s)
    (fun ω l ↦ congrFun (hY ω) l) hε_int hε_mean hSigma hX j

/-- **Finite-sample unbiasedness of the contrast estimator** $\hat{\mu}_n^i(s) = {L^i}'
\hat{\beta}^i(s)$ under zero-mean errors $\mathbb{E}[\epsilon^i(s)] = 0$. -/
theorem integral_contrastEst {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (M : SpatialLinearModel ι S n p)
    (Y ε : Ω → ι → S → Fin n → ℝ) {i : ι} {s : S}
    (hY : ∀ ω, Y ω i s = M.response (ε ω) i s)
    (hε_int : ∀ l : Fin n, Integrable (fun ω ↦ ε ω i s l) P)
    (hε_mean : ∀ l : Fin n, ∫ ω, ε ω i s l ∂P = 0)
    (hSigma : (M.Sigma i s).PosDef) (hX : Function.Injective (M.X i).mulVec) :
    ∫ ω, M.contrastEst (Y ω) i s ∂P = M.targetField i s := by
  have hβ_int : ∀ j : Fin p, Integrable (fun ω ↦ M.glsBetaHat (Y ω) i s j) P := fun j ↦ by
    have heq : (fun ω ↦ M.glsBetaHat (Y ω) i s j) =
        fun ω ↦ M.β i s j + ∑ l : Fin n, M.glsProj i s j l * ε ω i s l := by
      funext ω
      have h1 : M.glsBetaHat (Y ω) i s = M.β i s + M.glsProj i s *ᵥ ε ω i s := by
        rw [M.glsBetaHat_eq_glsProj_mulVec, hY ω, ← M.glsBetaHat_eq_glsProj_mulVec]
        exact M.glsBetaHat_response_eq_add (ε ω) hSigma hX
      simpa [Matrix.mulVec, dotProduct] using congrFun h1 j
    rw [heq]
    exact (integrable_const _).add
      (integrable_finsetSum _ fun l _ ↦ (hε_int l).const_mul _)
  have hsum : (fun ω ↦ M.contrastEst (Y ω) i s) =
      fun ω ↦ ∑ j : Fin p, M.L i j * M.glsBetaHat (Y ω) i s j := by
    funext ω; simp [contrastEst_def, dotProduct]
  rw [hsum, integral_finsetSum _ fun j _ ↦ (hβ_int j).const_mul _]
  simp_rw [integral_const_mul, M.integral_glsBetaHat Y ε hY hε_int hε_mean hSigma hX]
  rfl

/-- **Exact covariance matrix of the GLS parameter estimator** $\hat{\beta}^i(s)$:
$\mathrm{Cov}(\hat{\beta}_j^i(s), \hat{\beta}_k^i(s)) =
((X^{i'} \Sigma^i(s)^{-1} X^i)^{-1})_{j, k}$. -/
theorem cov_glsBetaHat {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (M : SpatialLinearModel ι S n p)
    (Y ε : Ω → ι → S → Fin n → ℝ) {i : ι} {s : S}
    (hY : ∀ ω, Y ω i s = M.response (ε ω) i s)
    (hε_mem : ∀ l : Fin n, MemLp (fun ω ↦ ε ω i s l) 2 P)
    (hε_cov : ∀ l l' : Fin n, cov[fun ω ↦ ε ω i s l, fun ω ↦ ε ω i s l'; P] = M.Sigma i s l l')
    (hSigma : (M.Sigma i s).PosDef) (hX : Function.Injective (M.X i).mulVec) (j k : Fin p) :
    cov[fun ω ↦ M.glsBetaHat (Y ω) i s j, fun ω ↦ M.glsBetaHat (Y ω) i s k; P] =
      M.glsDispersion i s j k :=
  ProbabilityTheory.cov_glsEstimator (M.Sigma i s) (M.X i) (M.β i s)
    (fun ω ↦ Y ω i s) (fun ω ↦ ε ω i s)
    (fun ω l ↦ congrFun (hY ω) l) hε_mem hε_cov hSigma hX j k

/-- **Exact variance of the contrast estimator** $\hat{\mu}_n^i(s)$ (justifying line 294):
$\mathrm{Var}(\hat{\mu}_n^i(s)) = {L^i}' (X^{i'} \Sigma^i(s)^{-1} X^i)^{-1} L^i$. -/
theorem variance_contrastEst {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (M : SpatialLinearModel ι S n p)
    (Y ε : Ω → ι → S → Fin n → ℝ) {i : ι} {s : S}
    (hY : ∀ ω, Y ω i s = M.response (ε ω) i s)
    (hε_mem : ∀ l : Fin n, MemLp (fun ω ↦ ε ω i s l) 2 P)
    (hε_cov : ∀ l l' : Fin n, cov[fun ω ↦ ε ω i s l, fun ω ↦ ε ω i s l'; P] = M.Sigma i s l l')
    (hSigma : (M.Sigma i s).PosDef) (hX : Function.Injective (M.X i).mulVec) :
    Var[fun ω ↦ M.contrastEst (Y ω) i s; P] = M.contrastVariance i s := by
  have hβ_mem : ∀ j : Fin p, MemLp (fun ω ↦ M.glsBetaHat (Y ω) i s j) 2 P := fun j ↦ by
    have heq : (fun ω ↦ M.glsBetaHat (Y ω) i s j) =
        fun ω ↦ M.β i s j + ∑ l : Fin n, M.glsProj i s j l * ε ω i s l := by
      funext ω
      have h1 : M.glsBetaHat (Y ω) i s = M.β i s + M.glsProj i s *ᵥ ε ω i s := by
        rw [M.glsBetaHat_eq_glsProj_mulVec, hY ω, ← M.glsBetaHat_eq_glsProj_mulVec]
        exact M.glsBetaHat_response_eq_add (ε ω) hSigma hX
      simpa [Matrix.mulVec, dotProduct] using congrFun h1 j
    rw [heq]
    exact (memLp_const _).add (memLp_finsetSum _ fun l _ ↦ (hε_mem l).const_mul _)
  rw [← covariance_self (by
    have hsum : (fun ω ↦ M.contrastEst (Y ω) i s) =
        fun ω ↦ ∑ j : Fin p, M.L i j * M.glsBetaHat (Y ω) i s j := by
      funext ω; simp [contrastEst_def, dotProduct]
    rw [hsum]
    exact (memLp_finsetSum _ fun j _ ↦ (hβ_mem j).const_mul _).aemeasurable)]
  have hsum : (fun ω ↦ M.contrastEst (Y ω) i s) =
      fun ω ↦ ∑ j : Fin p, M.L i j * M.glsBetaHat (Y ω) i s j := by
    funext ω; simp [contrastEst_def, dotProduct]
  rw [hsum, covariance_fun_sum_fun_sum (fun j ↦ (hβ_mem j).const_mul _)
    (fun k ↦ (hβ_mem k).const_mul _)]
  have hterm (j k : Fin p) :
      cov[fun ω ↦ M.L i j * M.glsBetaHat (Y ω) i s j,
        fun ω ↦ M.L i k * M.glsBetaHat (Y ω) i s k; P] =
      M.L i j * (M.glsDispersion i s j k * M.L i k) := by
    rw [covariance_const_mul_left, covariance_const_mul_right,
      M.cov_glsBetaHat Y ε hY hε_mem hε_cov hSigma hX j k]
    ring
  simp_rw [hterm]
  rw [contrastVariance_def, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mulVec, dotProduct, Finset.mul_sum]

/-- **Shared-Model Multi-Contrast Specialization (Section 3.1 paragraph 2, line 297).**
All $M$ study conditions share a single design matrix $X$, parameter vector $\beta(s)$, and
covariance matrix $\Sigma(s)$, differing only through the contrast vector $L^i$. -/
def shared (X : Matrix (Fin n) (Fin p) ℝ) (β : S → Fin p → ℝ)
    (Sigma : S → Matrix (Fin n) (Fin n) ℝ) (L : ι → Fin p → ℝ) :
    SpatialLinearModel ι S n p where
  X _ := X
  β _ := β
  Sigma _ := Sigma
  L := L

/-- In the shared-model specialization (`SpatialLinearModel.shared`), the GLS parameter estimator
$\hat{\beta}^i(s)$ applied to a shared response vector $Y(s)$ is identical across all study
conditions $i, j \in \mathcal{M}$. -/
theorem glsBetaHat_shared_eq (X : Matrix (Fin n) (Fin p) ℝ) (β : S → Fin p → ℝ)
    (Sigma : S → Matrix (Fin n) (Fin n) ℝ) (L : ι → Fin p → ℝ) (Y : S → Fin n → ℝ)
    (i j : ι) (s : S) :
    (shared X β Sigma L).glsBetaHat (fun _ ↦ Y) i s =
      (shared X β Sigma L).glsBetaHat (fun _ ↦ Y) j s := by rfl

/-- **Section 4.1 Simple Location-Noise Simulation Model (, line 340).**
In the simulation model $Y^i(s) = \mu^i(s) + \epsilon^i(s)$ with
$\epsilon^i(s) \sim N(0, \sigma^i(s) I_n)$ (where $\sigma^i(s)$ denotes the per-observation error
variance in line 340), $p = 1$, $X^i = \mathbf{1}_{n \times 1}$, $L^i = (1)$, and isotropic
covariance $\Sigma^i(s) = \sigma^i(s) I_n$. -/
def locationModel (μ σ : ι → S → ℝ) (n : ℕ) : SpatialLinearModel ι S n 1 where
  X _ := Matrix.of fun _ _ ↦ 1
  β i s _ := μ i s
  Sigma i s := (σ i s) • (1 : Matrix (Fin n) (Fin n) ℝ)
  L _ _ := 1

/-- In `SpatialLinearModel.locationModel`, the contrast target `targetField` equals $\mu^i(s)$. -/
@[simp]
theorem targetField_locationModel (μ σ : ι → S → ℝ) (n : ℕ) (i : ι) (s : S) :
    (locationModel μ σ n).targetField i s = μ i s := by
  simp [targetField, locationModel, dotProduct]

private lemma gramMatrix_ones_one (n : ℕ) :
    ProbabilityTheory.gramMatrix (Matrix.of fun (_ : Fin n) (_ : Fin 1) ↦ (1 : ℝ)) =
      Matrix.of fun _ _ ↦ (n : ℝ) := by
  ext a b
  fin_cases a; fin_cases b
  simp

private lemma isUnit_det_gramMatrix_ones {n : ℕ} (hn : 0 < n) :
    IsUnit (ProbabilityTheory.gramMatrix
      (Matrix.of fun (_ : Fin n) (_ : Fin 1) ↦ (1 : ℝ))).det := by
  rw [gramMatrix_ones_one, Matrix.det_fin_one]
  exact isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 hn.ne')

/-- In `SpatialLinearModel.locationModel`, for $n > 0$ and $\sigma^i(s) \neq 0$, the GLS contrast
estimator equals the sample mean $\frac{1}{n} \sum_{l=1}^n Y_l^i(s)$. -/
theorem contrastEst_locationModel (μ σ : ι → S → ℝ) {n : ℕ} (hn : 0 < n)
    (Y : ι → S → Fin n → ℝ) {i : ι} {s : S} (hσ : σ i s ≠ 0) :
    (locationModel μ σ n).contrastEst Y i s = (n : ℝ)⁻¹ * ∑ l : Fin n, Y i s l := by
  have hdet := isUnit_det_gramMatrix_ones hn
  rw [contrastEst_def, glsBetaHat, locationModel]
  dsimp only
  rw [ProbabilityTheory.glsEstimator_smul_one hσ hdet,
    ProbabilityTheory.multipleOlsEstimate_def, gramMatrix_ones_one]
  have hinv : (Matrix.of fun (_ _ : Fin 1) ↦ (n : ℝ))⁻¹ =
      Matrix.of fun _ _ ↦ (n : ℝ)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    ext a b
    fin_cases a; fin_cases b
    simp [Matrix.mul_apply, mul_inv_cancel₀ ((Nat.cast_ne_zero (R := ℝ)).2 hn.ne')]
  rw [hinv]
  simp [dotProduct, Matrix.mulVec]

/-- In `SpatialLinearModel.locationModel`, for $n > 0$ and $\sigma^i(s) \neq 0$, the contrast
variance equals $\sigma^i(s) / n$. -/
theorem contrastVariance_locationModel (μ σ : ι → S → ℝ) {n : ℕ} (hn : 0 < n)
    {i : ι} {s : S} (hσ : σ i s ≠ 0) :
    (locationModel μ σ n).contrastVariance i s = σ i s / (n : ℝ) := by
  have hdet := isUnit_det_gramMatrix_ones hn
  rw [contrastVariance_def, glsDispersion, locationModel]
  dsimp only
  rw [ProbabilityTheory.glsDispersionMatrix_smul_one hσ hdet, gramMatrix_ones_one]
  have hinv : (Matrix.of fun (_ _ : Fin 1) ↦ (n : ℝ))⁻¹ =
      Matrix.of fun _ _ ↦ (n : ℝ)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    ext a b
    fin_cases a; fin_cases b
    simp [Matrix.mul_apply, mul_inv_cancel₀ ((Nat.cast_ne_zero (R := ℝ)).2 hn.ne')]
  rw [hinv]
  simp [dotProduct, Matrix.mulVec, div_eq_mul_inv]

/-- In `SpatialLinearModel.locationModel`, for $n > 0$ and $\sigma^i(s) > 0$, the contrast
standard error equals $\sqrt{\sigma^i(s) / n}$. -/
theorem contrastStdError_locationModel (μ σ : ι → S → ℝ) {n : ℕ} (hn : 0 < n)
    {i : ι} {s : S} (hσ : 0 < σ i s) :
    (locationModel μ σ n).contrastStdError i s = Real.sqrt (σ i s / (n : ℝ)) := by
  rw [contrastStdError_def, contrastVariance_locationModel μ σ hn hσ.ne']

/-- **Plug-in covariance replacement (Section 3.1).**
Replaces the error covariance matrix $\Sigma^i(s)$ by an estimator $\hat{\Sigma}^i(s)$, leaving
the design matrices $X^i$, regression parameters $\beta^i(s)$, and contrast vectors $L^i$
unchanged. -/
def withCov (M : SpatialLinearModel ι S n p)
    (SigmaHat : ι → S → Matrix (Fin n) (Fin n) ℝ) : SpatialLinearModel ι S n p :=
  { M with Sigma := SigmaHat }

/-- Definitional unfolding of `SpatialLinearModel.withCov`. -/
theorem withCov_def (M : SpatialLinearModel ι S n p)
    (SigmaHat : ι → S → Matrix (Fin n) (Fin n) ℝ) :
    M.withCov SigmaHat = { M with Sigma := SigmaHat } := by rfl

/-- Plug-in covariance replacement leaves the target contrast field $\mu^i(s)$ unchanged. -/
@[simp]
theorem targetField_withCov (M : SpatialLinearModel ι S n p)
    (SigmaHat : ι → S → Matrix (Fin n) (Fin n) ℝ) (i : ι) (s : S) :
    (M.withCov SigmaHat).targetField i s = M.targetField i s := by rfl

/-- In `SpatialLinearModel.locationModel` with unit per-observation variance $\sigma^i(s) = 1$,
for $n > 0$ the contrast standard error equals $\sqrt{n^{-1}}$. -/
theorem contrastStdError_locationModel_unit_eq_sqrt (μ : ι → S → ℝ) {n : ℕ} (hn : 0 < n)
    (i : ι) (s : S) :
    (locationModel μ (fun _ _ ↦ 1) n).contrastStdError i s = Real.sqrt ((n : ℝ)⁻¹) := by
  rw [contrastStdError_locationModel μ (fun _ _ ↦ 1) hn (by norm_num : (0 : ℝ) < 1), one_div]

/-- In `SpatialLinearModel.locationModel` with unit per-observation variance $\sigma^i(s) = 1$,
for $n > 0$ the contrast standard error equals $n^{-1/2}$. -/
theorem contrastStdError_locationModel_unit (μ : ι → S → ℝ) {n : ℕ} (hn : 0 < n)
    (i : ι) (s : S) :
    (locationModel μ (fun _ _ ↦ 1) n).contrastStdError i s = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  rw [contrastStdError_locationModel_unit_eq_sqrt μ hn i s,
    Real.sqrt_eq_rpow, Real.inv_rpow (Nat.cast_nonneg n), ← Real.rpow_neg (Nat.cast_nonneg n)]

/-- Standing-hypothesis disproof of the printed exponent $\tau_n^{-1}\sigma^i(s)$ in
`JASA-template.tex` lines 293–295 and 301: for the Section 4.1 unit-variance location model
with $\tau_n = n^{-1/2}$ and $\sigma^i(s) = 1$, for every $n \ge 2$ the contrast standard error
$n^{-1/2}$ strictly differs from $\tau_n^{-1}\sigma^i(s) = n^{1/2}$. -/
theorem contrastStdError_locationModel_unit_ne_inv_tau (μ : ι → S → ℝ) {n : ℕ} (hn : 2 ≤ n)
    (i : ι) (s : S) :
    (locationModel μ (fun _ _ ↦ 1) n).contrastStdError i s ≠
      ((n : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ * 1 := by
  have hn0 : 0 < n := by omega
  rw [contrastStdError_locationModel_unit_eq_sqrt μ hn0 i s, mul_one,
    Real.rpow_neg (Nat.cast_nonneg n), inv_inv, ← Real.sqrt_eq_rpow]
  have h1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hsqrt_gt : 1 < Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one h1
  have hsqrt_inv_lt : Real.sqrt ((n : ℝ)⁻¹) < 1 := by
    rw [Real.sqrt_inv]
    exact inv_lt_one_of_one_lt₀ hsqrt_gt
  exact ne_of_lt (hsqrt_inv_lt.trans hsqrt_gt)

end SpatialLinearModel

end LinearModelSpecification

/-! ### Section 3.2 The Wild $t$-Bootstrap -/

section WildBootstrap

variable {ι S : Type*} {n p : ℕ}

namespace SpatialLinearModel

/-- **Whitened Residual Vector (Section 3.2, line 312).**
Given a covariance estimator $\hat{\Sigma}^i(s)$, the whitened residual vector uses the canonical
symmetric inverse square root `Matrix.posDefInvSqrt` from `PaperLib.Statistics.Whitening.Basic`:
$$R^i(s) = [\hat{\Sigma}^i(s)]^{-1/2} (Y^i(s) - X^i \hat{\beta}^i(s)).$$ -/
noncomputable def whitenedResidual (M : SpatialLinearModel ι S n p)
    (SigmaHat : ι → S → Matrix (Fin n) (Fin n) ℝ) (Y : ι → S → Fin n → ℝ)
    (i : ι) (s : S) : Fin n → ℝ :=
  Matrix.posDefInvSqrt (SigmaHat i s) *ᵥ (Y i s - M.X i *ᵥ M.glsBetaHat Y i s)

/-- Definitional unfolding of `SpatialLinearModel.whitenedResidual`. -/
theorem whitenedResidual_def (M : SpatialLinearModel ι S n p)
    (SigmaHat : ι → S → Matrix (Fin n) (Fin n) ℝ) (Y : ι → S → Fin n → ℝ)
    (i : ι) (s : S) :
    M.whitenedResidual SigmaHat Y i s =
      Matrix.posDefInvSqrt (SigmaHat i s) *ᵥ (Y i s - M.X i *ᵥ M.glsBetaHat Y i s) := by rfl

/-- **Parameter-shift invariance of the whitened residuals.**
When $\Sigma^i(s)$ is positive definite and $X^i$ has full column rank, the whitened residual
vector $R^i(s)$ of $Y^i(s) = X^i \beta^i(s) + \epsilon^i(s)$ depends only on the noise vector
$\epsilon^i(s)$ and is invariant to the true parameter $\beta^i(s)$:
$$R^i(s) = [\hat{\Sigma}^i(s)]^{-1/2} (I_n - X^i (X^{i'} \Sigma^i(s)^{-1} X^i)^{-1}
  X^{i'} \Sigma^i(s)^{-1}) \epsilon^i(s).$$ -/
theorem whitenedResidual_response_eq (M : SpatialLinearModel ι S n p)
    (SigmaHat : ι → S → Matrix (Fin n) (Fin n) ℝ) (ε : ι → S → Fin n → ℝ)
    {i : ι} {s : S} (hSigma : (M.Sigma i s).PosDef) (hX : Function.Injective (M.X i).mulVec) :
    M.whitenedResidual SigmaHat (M.response ε) i s =
      Matrix.posDefInvSqrt (SigmaHat i s) *ᵥ (ε i s - M.X i *ᵥ (M.glsProj i s *ᵥ ε i s)) := by
  rw [whitenedResidual_def, M.glsBetaHat_response_eq_add ε hSigma hX, response_def,
    Matrix.mulVec_add, add_sub_add_left_eq_sub]

end SpatialLinearModel

/-- **Wild $t$-Bootstrap Sample (Section 3.2, line 314).**
For study condition $i \in \mathcal{M}$ and spatial location $s \in S$, multiplying the whitened
residual vector $R^i(s) \in \mathbb{R}^n$ entrywise by Rademacher multipliers $r \in \{-1, 1\}^n$
yields the bootstrap sample $\{r_1 R_1^i(s), \dots, r_n R_n^i(s)\}$. -/
def wildBootstrapSample (R : ι → S → Fin n → ℝ) (r : Fin n → ℝ) (i : ι) (s : S) : Fin n → ℝ :=
  fun l ↦ r l * R i s l

/-- Definitional unfolding of `wildBootstrapSample`. -/
theorem wildBootstrapSample_def (R : ι → S → Fin n → ℝ) (r : Fin n → ℝ) (i : ι) (s : S)
    (l : Fin n) :
    wildBootstrapSample R r i s l = r l * R i s l := by rfl

/-- Negating the Rademacher multipliers negates the bootstrap sample. -/
theorem wildBootstrapSample_neg (R : ι → S → Fin n → ℝ) (r : Fin n → ℝ) (i : ι) (s : S) :
    wildBootstrapSample R (-r) i s = -wildBootstrapSample R r i s := by
  ext l
  simp [wildBootstrapSample]

/-- **Wild $t$-Bootstrap Sample Standard Deviation $\hat{\sigma}^{*, i}(s)$ (Section 3.2,
line 314).** Computed directly as the canonical unbiased sample standard deviation
`ProbabilityTheory.unbiasedSampleStdDev` of the bootstrap sample $\{r_l R_l^i(s)\}_{l=1}^n$. -/
noncomputable def wildBootstrapStd (R : ι → S → Fin n → ℝ) (r : Fin n → ℝ) (i : ι) (s : S) : ℝ :=
  ProbabilityTheory.unbiasedSampleStdDev (wildBootstrapSample R r i s)

/-- Definitional unfolding of `wildBootstrapStd`. -/
theorem wildBootstrapStd_def (R : ι → S → Fin n → ℝ) (r : Fin n → ℝ) (i : ι) (s : S) :
    wildBootstrapStd R r i s =
      ProbabilityTheory.unbiasedSampleStdDev (wildBootstrapSample R r i s) := by rfl

/-- Non-negativity of the wild $t$-bootstrap sample standard deviation $\hat{\sigma}^{*, i}(s)$. -/
theorem wildBootstrapStd_nonneg (R : ι → S → Fin n → ℝ) (r : Fin n → ℝ) (i : ι) (s : S) :
    0 ≤ wildBootstrapStd R r i s :=
  ProbabilityTheory.unbiasedSampleStdDev_nonneg _

/-- Negating the Rademacher multipliers leaves the bootstrap sample standard deviation
$\hat{\sigma}^{*, i}(s)$ unchanged. -/
@[simp]
theorem wildBootstrapStd_neg (R : ι → S → Fin n → ℝ) (r : Fin n → ℝ) (i : ι) (s : S) :
    wildBootstrapStd R (-r) i s = wildBootstrapStd R r i s := by
  rw [wildBootstrapStd_def, wildBootstrapSample_neg,
    ProbabilityTheory.unbiasedSampleStdDev_neg, ← wildBootstrapStd_def]

/-- Totalization guard for `wildBootstrapStd`: for $n \ge 2$, whenever the bootstrap sample
$\{r_l R_l^i(s)\}_{l=1}^n$ takes at least two distinct values, its unbiased sample standard
deviation $\hat{\sigma}^{*, i}(s)$ is strictly positive. -/
theorem wildBootstrapStd_pos_of_exists_ne (R : ι → S → Fin n → ℝ) (r : Fin n → ℝ)
    (i : ι) (s : S) (hn : 2 ≤ n)
    (hne : ∃ l₁ l₂ : Fin n, wildBootstrapSample R r i s l₁ ≠ wildBootstrapSample R r i s l₂) :
    0 < wildBootstrapStd R r i s := by
  rw [wildBootstrapStd_def, ProbabilityTheory.unbiasedSampleStdDev_def, Real.sqrt_pos]
  have hnonneg : 0 ≤ ProbabilityTheory.unbiasedSampleVariance (wildBootstrapSample R r i s) :=
    ProbabilityTheory.unbiasedSampleVariance_nonneg _
  have hne0 : ProbabilityTheory.unbiasedSampleVariance (wildBootstrapSample R r i s) ≠ 0 := by
    rw [ne_eq, ProbabilityTheory.unbiasedSampleVariance_eq_zero_iff (by simpa using hn)]
    push Not
    exact hne
  exact lt_of_le_of_ne hnonneg hne0.symm

/-- **Wild $t$-Bootstrap Field (Section 3.2, line 316).**
Given the residual vector $R^i(s) \in \mathbb{R}^n$ and Rademacher multipliers $r \in \{-1, 1\}^n$,
$$\tilde{G}^i(s) = n^{-1/2} \sum_{l=1}^n \frac{r_l R_l^i(s)}{\hat{\sigma}^{*, i}(s)},$$
where $\hat{\sigma}^{*, i}(s)$ is `wildBootstrapStd R r i s`. -/
noncomputable def wildBootstrapField (R : ι → S → Fin n → ℝ) (r : Fin n → ℝ) (i : ι) (s : S) : ℝ :=
  ((n : ℝ) ^ (-(1 / 2 : ℝ))) *
    ∑ l : Fin n, wildBootstrapSample R r i s l / wildBootstrapStd R r i s

/-- Definitional unfolding of `wildBootstrapField`. -/
theorem wildBootstrapField_def (R : ι → S → Fin n → ℝ) (r : Fin n → ℝ) (i : ι) (s : S) :
    wildBootstrapField R r i s =
      ((n : ℝ) ^ (-(1 / 2 : ℝ))) *
        ∑ l : Fin n, (r l * R i s l) / wildBootstrapStd R r i s := by rfl

/-- **Sign symmetry of the wild $t$-bootstrap field (Section 3.2, line 326).**
Negating the Rademacher multiplier vector $r \mapsto -r$ negates the bootstrap field
$\tilde{G}^i(s)$ (since $\hat{\sigma}^{*, i}(s)$ is invariant under $r \mapsto -r$). -/
@[simp]
theorem wildBootstrapField_neg (R : ι → S → Fin n → ℝ) (r : Fin n → ℝ) (i : ι) (s : S) :
    wildBootstrapField R (-r) i s = -wildBootstrapField R r i s := by
  simp only [wildBootstrapField_def, Pi.neg_apply, wildBootstrapStd_neg, neg_mul, neg_div,
    Finset.sum_neg_distrib, mul_neg]

/-- Continuous-map packaging of the wild $t$-bootstrap field $\tilde{G}$ in $C(S, \mathcal{M} \to
\mathbb{R})$, given spatial continuity of each coordinate field $s \mapsto \tilde{G}^i(s)$. -/
noncomputable def wildBootstrapCtsField [TopologicalSpace S] (R : ι → S → Fin n → ℝ)
    (r : Fin n → ℝ) (hcont : ∀ i : ι, Continuous (fun s ↦ wildBootstrapField R r i s)) :
    C(S, ι → ℝ) :=
  ⟨fun s i ↦ wildBootstrapField R r i s, continuous_pi hcont⟩

/-- Pointwise evaluation of `wildBootstrapCtsField`. -/
@[simp]
theorem wildBootstrapCtsField_apply [TopologicalSpace S] (R : ι → S → Fin n → ℝ)
    (r : Fin n → ℝ) (hcont : ∀ i : ι, Continuous (fun s ↦ wildBootstrapField R r i s))
    (s : S) (i : ι) :
    wildBootstrapCtsField R r hcont s i = wildBootstrapField R r i s := by rfl

/-- **Wild $t$-Bootstrap Maximum Statistic.**
$$\tilde{H} = \max_{\alpha \in \mathcal{P}^+(\mathcal{M})}
  \left(\sup_{s \in \partial^\alpha \hat{\mathcal{F}}_c}
    \left|\min_{i \in \alpha} (\tilde{G}^i(s))\right|\right),$$
wired directly to the wild $t$-bootstrap field $\tilde{G}^i(s)$ (`wildBootstrapField`). -/
noncomputable def wildBootstrapMaxStat [Fintype ι] [Nonempty ι]
    (μHat : ι → S → ℝ) (c : ℝ) (R : ι → S → Fin n → ℝ) (r : Fin n → ℝ) : ℝ :=
  boundaryMaxStat μHat c (fun s i ↦ wildBootstrapField R r i s)

/-- Definitional unfolding of `wildBootstrapMaxStat`. -/
theorem wildBootstrapMaxStat_def [Fintype ι] [Nonempty ι]
    (μHat : ι → S → ℝ) (c : ℝ) (R : ι → S → Fin n → ℝ) (r : Fin n → ℝ) :
    wildBootstrapMaxStat μHat c R r =
      boundaryMaxStat μHat c (fun s i ↦ wildBootstrapField R r i s) := by rfl

/-- Equivalence between `wildBootstrapMaxStat` and `boundaryMaxStat` evaluated on the continuous
wild $t$-bootstrap field `wildBootstrapCtsField`. -/
theorem wildBootstrapMaxStat_eq_boundaryMaxStat_cts [TopologicalSpace S] [Fintype ι] [Nonempty ι]
    (μHat : ι → S → ℝ) (c : ℝ) (R : ι → S → Fin n → ℝ) (r : Fin n → ℝ)
    (hcont : ∀ i : ι, Continuous (fun s ↦ wildBootstrapField R r i s)) :
    wildBootstrapMaxStat μHat c R r =
      boundaryMaxStat μHat c (wildBootstrapCtsField R r hcont) := by rfl

/-- Non-negativity of the wild $t$-bootstrap maximum statistic $\tilde{H}$ on a compact domain
$S$ whenever each bootstrap coordinate field $s \mapsto \tilde{G}^i(s)$ is continuous. -/
theorem wildBootstrapMaxStat_nonneg [TopologicalSpace S] [CompactSpace S] [Fintype ι] [Nonempty ι]
    (μHat : ι → S → ℝ) (c : ℝ) (R : ι → S → Fin n → ℝ) (r : Fin n → ℝ)
    (hcont : ∀ i : ι, Continuous (fun s ↦ wildBootstrapField R r i s)) :
    0 ≤ wildBootstrapMaxStat μHat c R r := by
  rw [wildBootstrapMaxStat_eq_boundaryMaxStat_cts μHat c R r hcont]
  exact boundaryMaxStat_nonneg μHat c (wildBootstrapCtsField R r hcont)

/-- The product probability law of $n$ i.i.d. Rademacher multipliers $r = (r_1, \dots, r_n)$ on
$\mathbb{R}^n$, constructed from `TauCeti.Probability.rademacherMeasure`. -/
noncomputable def rademacherSeqMeasure (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure)

/-- Definitional unfolding of `rademacherSeqMeasure`. -/
theorem rademacherSeqMeasure_def (n : ℕ) :
    rademacherSeqMeasure n =
      Measure.pi (fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) := by rfl

/-- The $n$-fold product Rademacher measure is a probability measure. -/
instance instIsProbabilityMeasureRademacherSeqMeasure (n : ℕ) :
    IsProbabilityMeasure (rademacherSeqMeasure n) := by
  rw [rademacherSeqMeasure_def]
  infer_instance

/-- Almost surely under `rademacherSeqMeasure n`, every coordinate $r_l$ takes values in
$\{-1, 1\}$. -/
theorem ae_rademacherSeqMeasure_eq_one_or_neg_one (n : ℕ) :
    ∀ᵐ r ∂(rademacherSeqMeasure n), ∀ l : Fin n, r l = 1 ∨ r l = -1 := by
  rw [ae_all_iff]
  intro l
  have hmap : (rademacherSeqMeasure n).map (fun r : Fin n → ℝ ↦ r l) =
      TauCeti.Probability.rademacherMeasure :=
    (MeasureTheory.measurePreserving_eval
      (fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) l).map_eq
  exact TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure hmap

/-- The $n$-fold product Rademacher measure is invariant under negation $r \mapsto -r$. -/
theorem rademacherSeqMeasure_map_neg (n : ℕ) :
    (rademacherSeqMeasure n).map Neg.neg = rademacherSeqMeasure n := by
  have h1 : MeasurePreserving (fun x : ℝ ↦ -x)
      TauCeti.Probability.rademacherMeasure TauCeti.Probability.rademacherMeasure :=
    ⟨measurable_neg, TauCeti.Probability.rademacherMeasure_map_neg⟩
  have hpi := MeasureTheory.measurePreserving_pi
    (fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure)
    (fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure)
    (fun _ : Fin n ↦ h1)
  exact hpi.map_eq

private lemma measurable_wildBootstrapField_coord (R : ι → S → Fin n → ℝ) (i : ι) (s : S) :
    Measurable (fun r : Fin n → ℝ ↦ wildBootstrapField R r i s) := by
  have hsample : Measurable (fun r : Fin n → ℝ ↦ wildBootstrapSample R r i s) := by
    refine measurable_pi_iff.2 fun l ↦ ?_
    have hl : Measurable (fun r : Fin n → ℝ ↦ r l) := measurable_pi_apply l
    simpa [wildBootstrapSample_def] using hl.mul_const (R i s l)
  have hstd : Measurable (fun r : Fin n → ℝ ↦ wildBootstrapStd R r i s) :=
    ProbabilityTheory.measurable_unbiasedSampleStdDev.comp hsample
  refine measurable_const.mul (Finset.measurable_sum Finset.univ fun l _ ↦ ?_)
  have hl : Measurable (fun r : Fin n → ℝ ↦ r l) := measurable_pi_apply l
  exact (hl.mul_const (R i s l)).div hstd

/-- **Distributional symmetry of the wild $t$-bootstrap field.**
Under the i.i.d. Rademacher multiplier law `rademacherSeqMeasure n`, the negated bootstrap
field $-\tilde{G}$ has the exact same law as $\tilde{G}$. -/
theorem wildBootstrapField_neg_symmetric_measure (R : ι → S → Fin n → ℝ) :
    (rademacherSeqMeasure n).map (fun r s i ↦ -wildBootstrapField R r i s) =
      (rademacherSeqMeasure n).map (fun r s i ↦ wildBootstrapField R r i s) := by
  have hf : Measurable (fun (r : Fin n → ℝ) (s : S) (i : ι) ↦ wildBootstrapField R r i s) :=
    measurable_pi_iff.2 fun s ↦ measurable_pi_iff.2 fun i ↦
      measurable_wildBootstrapField_coord R i s
  have hcomp : (fun (r : Fin n → ℝ) (s : S) (i : ι) ↦ -wildBootstrapField R r i s) =
      (fun (r : Fin n → ℝ) (s : S) (i : ι) ↦ wildBootstrapField R r i s) ∘ Neg.neg := by
    funext r s i
    simp [wildBootstrapField_neg]
  rw [hcomp, ← Measure.map_map hf measurable_neg, rademacherSeqMeasure_map_neg]

/-- **Unnormalized wild bootstrap field** $n^{-1/2} \sum_{l=1}^n r_l R_l^i(s)$, obtained from
`wildBootstrapField` prior to studentization by $\hat{\sigma}^{*, i}(s)$. -/
noncomputable def unnormalizedWildBootstrap (R : ι → S → Fin n → ℝ) (r : Fin n → ℝ)
    (i : ι) (s : S) : ℝ :=
  ((n : ℝ) ^ (-(1 / 2 : ℝ))) * ∑ l : Fin n, wildBootstrapSample R r i s l

/-- Definitional unfolding of `unnormalizedWildBootstrap`. -/
theorem unnormalizedWildBootstrap_def (R : ι → S → Fin n → ℝ) (r : Fin n → ℝ)
    (i : ι) (s : S) :
    unnormalizedWildBootstrap R r i s =
      ((n : ℝ) ^ (-(1 / 2 : ℝ))) * ∑ l : Fin n, r l * R i s l := by rfl

/-- Conditional on the residual field $R$, the unnormalized wild bootstrap field has mean zero
under the i.i.d. Rademacher multiplier measure `rademacherSeqMeasure n`. -/
theorem integral_unnormalizedWildBootstrap_rademacher (R : ι → S → Fin n → ℝ) (i : ι) (s : S) :
    ∫ r, unnormalizedWildBootstrap R r i s ∂(rademacherSeqMeasure n) = 0 := by
  simp_rw [unnormalizedWildBootstrap_def]
  rw [integral_const_mul]
  have hint (l : Fin n) :
      Integrable (fun r : Fin n → ℝ ↦ r l * R i s l) (rademacherSeqMeasure n) := by
    have hmp := MeasureTheory.measurePreserving_eval
      (fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) l
    have h1 : Integrable (fun x : ℝ ↦ x * R i s l) TauCeti.Probability.rademacherMeasure :=
      TauCeti.Probability.integrable_rademacherMeasure _
    exact hmp.integrable_comp_of_integrable h1
  rw [integral_finsetSum _ fun l _ ↦ hint l]
  have hzero (l : Fin n) : ∫ r, r l * R i s l ∂(rademacherSeqMeasure n) = 0 := by
    have hmp := MeasureTheory.measurePreserving_eval
      (fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) l
    have hmap : (rademacherSeqMeasure n).map (fun r : Fin n → ℝ ↦ r l) =
        TauCeti.Probability.rademacherMeasure := hmp.map_eq
    have hl : Measurable (fun r : Fin n → ℝ ↦ r l) := measurable_pi_apply l
    rw [integral_mul_const]
    have heval : ∫ r, r l ∂(rademacherSeqMeasure n) =
        ∫ x : ℝ, x ∂TauCeti.Probability.rademacherMeasure := by
      rw [← hmap]
      exact (integral_map hl.aemeasurable (f := id) aestronglyMeasurable_id).symm
    rw [heval, TauCeti.Probability.integral_id_rademacherMeasure, zero_mul]
  simp [hzero]

/-- Conditional on the residual field $R$, for $n > 0$ the unnormalized wild bootstrap field has
exact variance $\frac{1}{n} \sum_{l=1}^n (R_l^i(s))^2$ under `rademacherSeqMeasure n`. -/
theorem variance_unnormalizedWildBootstrap_rademacher (R : ι → S → Fin n → ℝ) (i : ι) (s : S)
    (hn : 0 < n) :
    ProbabilityTheory.variance (fun r ↦ unnormalizedWildBootstrap R r i s)
        (rademacherSeqMeasure n) =
      (n : ℝ)⁻¹ * ∑ l : Fin n, (R i s l) ^ 2 := by
  simp_rw [unnormalizedWildBootstrap_def]
  rw [ProbabilityTheory.variance_const_mul]
  have hmem (l : Fin n) :
      MemLp (fun x : ℝ ↦ x * R i s l) 2 TauCeti.Probability.rademacherMeasure := by
    refine (MeasureTheory.memLp_two_iff_integrable_sq ?_).2
      (TauCeti.Probability.integrable_rademacherMeasure _)
    exact (measurable_id.mul_const (R i s l)).aestronglyMeasurable
  have hsum_fn : (fun r : Fin n → ℝ ↦ ∑ l : Fin n, r l * R i s l) =
      ∑ l : Fin n, fun r : Fin n → ℝ ↦ r l * R i s l := by
    funext r
    simp
  rw [rademacherSeqMeasure_def, hsum_fn, ProbabilityTheory.variance_sum_pi hmem]
  have hterm (l : Fin n) :
      ProbabilityTheory.variance (fun x : ℝ ↦ x * R i s l)
          TauCeti.Probability.rademacherMeasure = (R i s l) ^ 2 := by
    change ProbabilityTheory.variance (fun x : ℝ ↦ id x * R i s l)
        TauCeti.Probability.rademacherMeasure = (R i s l) ^ 2
    rw [ProbabilityTheory.variance_mul_const,
      TauCeti.Probability.variance_id_rademacherMeasure, one_mul]
  simp_rw [hterm]
  congr 1
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := (Nat.cast_pos.2 hn).le
  rw [Real.rpow_neg hn0, inv_pow, ← Real.sqrt_eq_rpow, Real.sq_sqrt hn0]

end WildBootstrap

end Papers.arxiv_2201_02743
