module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bo Luan, Yoonkyung Lee, Yunzhang Zhu, "On Measuring Model Complexity in Heteroscedastic Linear
Regression", arXiv:2204.07021 (v1), https://arxiv.org/abs/2204.07021. Original paper copyright (c)
2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2204_07021.WlsBasic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Topology.UniformSpace.Matrix
import Papers.arxiv_2204_07021.BiasVariance
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Effect of Weight Schemes and Gradient of Predictive Degrees of Freedom

Formalizes Section 4.2 (`\label{subsec: effect_of_weight}`) and Appendix A.6
(`\label{pf: differential_dfR_wls_general}`) of Luan, Lee, and Zhu (`arXiv:2204.07021v1`):
- **Optimality of inverse-variance fitting weights $q = 1/\tau$** (Section 4.2, lines 455–456):
  under common optimal evaluation weights $w_i = 1/\tau_i$ ($\tau_i > 0$), the WLS model with
  $q_i = 1/\tau_i$ minimizes the weighted training error $\mathrm{wErrT}_{X, y}(q)$ pointwise for
  every response vector $y$, minimizes the expected weighted training error
  $\mathbb{E}[\mathrm{wErrT}_{X, y}(q)]$, and — because $\mathrm{df}_{\mathrm{F}}(q) = \zeta_\tau p$
  is invariant across fitting weights $q$ — minimizes the expected weighted in-sample prediction
  error $\mathbb{E}[\mathrm{wErrF}_{X, y}(q)]$ over all WLS fitting weight schemes $q$.
- **Matrix projection operator $\Pi(Q)$ and matrix objective** (Appendix A.6, lines 919–926):
  $\Pi(Q) = (X^{\mathsf{T}} Q X)^{-1} X^{\mathsf{T}} Q$ and
  $f(Q) = \zeta_\tau p + \frac{n}{2} \mathrm{tr}(\Pi(Q) T \Pi(Q)^{\mathsf{T}} R)$, recovering
  $\mathrm{df}_{\mathrm{R}}(q)$ at $Q = \mathrm{diag}(q)$ and
  $R = \Sigma - \frac{\zeta_\tau}{n} X^{\mathsf{T}} T^{-1} X$.
- **Fréchet derivative with respect to $Q$ and gradient with respect to $q$**
  (`\label{eq: differential_dfR_wls_general}` and Appendix A.6):
  genuine Mathlib calculus (`HasFDerivAt`, `fderiv`, `HasDerivAt`, `deriv`, `HasGradientAt`,
  `gradient`) for $Q \mapsto (X^{\mathsf{T}} Q X)^{-1}$, $Q \mapsto \Pi(Q)$, the general matrix
  objective $Q \mapsto \mathrm{dfRMatObjective}(Q)$ (both for arbitrary $R$ via
  $(R + R^{\mathsf{T}})/2$ and for symmetric $R$), and the vector objective
  $q \mapsto \mathrm{df}_{\mathrm{R}}(q)$:
  $$\frac{\partial \mathrm{df}_{\mathrm{R}}}{\partial q} =
    n\,\mathrm{diag}\!\left((I_n - H) T Q X (X^{\mathsf{T}} Q X)^{-1} R
      (X^{\mathsf{T}} Q X)^{-1} X^{\mathsf{T}}\right).$$
- **Stationary-point property at optimal weights $q = c/\tau$** (Section 4.2, line 466):
  $(I_n - H) T Q X = 0$ when $q_i = c / \tau_i$, so
  $\partial \mathrm{df}_{\mathrm{R}} / \partial q$ vanishes identically at $q = c/\tau$ (in
  particular at $q = 1/\tau$), and the directional derivative along the interpolation path
  $q(\alpha; x) = (\alpha + (1 - \alpha)\tau(x))^{-1}$ (Equation (4.6)) vanishes at $\alpha = 0$.
- **Intended-domain non-vacuity witness**: concrete $n = 3$, $p = 2$ full-column-rank design $X$
  with non-constant positive heteroscedastic variances $\tau = (1/2, 1, 3/2)$ ($\bar{\tau} = 1$)
  and positive definite symmetric $\Sigma$, showing simultaneously that the gradient vanishes at
  optimal weights $q_{\mathrm{opt}} = 1/\tau$ and is nonzero at equal weights
  $q_{\mathrm{ols}} = 1$.

## Main declarations

- `Papers.«arxiv-2204.07021».wErrT_optimal_eval_le`,
  `Papers.«arxiv-2204.07021».expectation_wErrT_optimal_eval_le`,
  `Papers.«arxiv-2204.07021».expectation_wErrF_optimal_eval_le`: pointwise and
  expected training / in-sample prediction error optimality of $q = 1/\tau$.
- `Papers.«arxiv-2204.07021».wlsPiMat`,
  `Papers.«arxiv-2204.07021».dfRMatObjective`,
  `Papers.«arxiv-2204.07021».dfRMatMatrixGrad`,
  `Papers.«arxiv-2204.07021».dfRWlsWeightGrad`,
  `Papers.«arxiv-2204.07021».dotProductCLM`: matrix projection operator
  $\Pi(Q)$, matrix $\mathrm{df}_{\mathrm{R}}$ objective, matrix gradient, weight-vector gradient,
  and dot-product continuous linear functional.
- `Papers.«arxiv-2204.07021».hasFDerivAt_gram_inv`,
  `Papers.«arxiv-2204.07021».hasFDerivAt_wlsPiMat`,
  `Papers.«arxiv-2204.07021».hasFDerivAt_dfRMatObjective_of_isSymm`: Appendix A.6
  Fréchet derivatives with respect to $Q \in \mathbb{R}^{n \times n}$.
- `Papers.«arxiv-2204.07021».hasFDerivAt_dfRWls_optimal_eval`,
  `Papers.«arxiv-2204.07021».deriv_dfRWls_optimal_eval_coord`,
  `Papers.«arxiv-2204.07021».gradient_dfRWls_optimal_eval`: Fréchet derivative,
  coordinate partial derivatives, and Euclidean gradient of $\mathrm{df}_{\mathrm{R}}(q)$
  (`\label{eq: differential_dfR_wls_general}`).
- `Papers.«arxiv-2204.07021».dfRWlsWeightGrad_optimal_eq_zero`,
  `Papers.«arxiv-2204.07021».fderiv_dfRWls_optimal_eval_at_optimal`,
  `Papers.«arxiv-2204.07021».deriv_dfRWls_wlsWeightPath_zero`: vanishing gradient
  and flatness of $\mathrm{df}_{\mathrm{R}}$ around optimal weights $q = 1/\tau$.
- `Papers.«arxiv-2204.07021».weightGradient_nonvacuity_witness`: concrete
  $n = 3, p = 2$ heteroscedastic dataset with zero gradient at $q = 1/\tau$ and nonzero gradient at
  $q = 1$.

## Source correspondence

From `predictive_df_wls_arxiv.tex` (`arXiv:2204.07021v1`):
- Section 4.2 (`\label{subsec: effect_of_weight}`, lines 455–456): `wErrT_optimal_eval_le`,
  `expectation_wErrT_optimal_eval_le`, `expectation_wErrF_optimal_eval_le`.
- Section 4.2 (`\label{eq: differential_dfR_wls_general}`, lines 457–464) and Appendix A.6
  (`\label{pf: differential_dfR_wls_general}`, lines 917–965): `wlsPiMat`, `dfRMatObjective`,
  `dfRMatObjective_diagonal_eq_dfRWls`, `hasFDerivAt_gram_inv`, `hasFDerivAt_wlsPiMat`,
  `hasFDerivAt_dfRMatObjective`, `hasFDerivAt_dfRMatObjective_of_isSymm`, `dfRWlsWeightGrad`,
  `hasFDerivAt_dfRMatObjective_diagonal_of_isSymm`, `hasDerivAt_dfRMatObjective_diagonal_coord`,
  `deriv_dfRMatObjective_diagonal_coord`, `hasFDerivAt_dfRWls_optimal_eval`,
  `fderiv_dfRWls_optimal_eval_apply`, `hasDerivAt_dfRWls_optimal_eval_coord`,
  `deriv_dfRWls_optimal_eval_coord`, `hasGradientAt_dfRWls_optimal_eval`,
  `gradient_dfRWls_optimal_eval`.
- Section 4.2 (lines 466–472, `\label{eq: q_alpha}`):
  `one_sub_wlsHatMatrix_mul_optimal_smul_eq_zero`, `one_sub_wlsHatMatrix_mul_optimal_eq_zero`,
  `dfRWlsWeightGrad_optimal_smul_eq_zero`, `dfRWlsWeightGrad_optimal_eq_zero`,
  `fderiv_dfRWls_optimal_eval_at_optimal`, `hasDerivAt_dfRWls_wlsWeightPath_zero`,
  `deriv_dfRWls_wlsWeightPath_zero`.

See `README.md#formalization-notes` for the $\bar{w}^{-1} = \zeta_\tau$ factor in Equation (4.7)
and the symmetrization $\frac{1}{2}(R + R^{\mathsf{T}})$ for arbitrary non-symmetric $R$ in
`hasFDerivAt_dfRMatObjective`.
-/

@[expose] public section

noncomputable section

open scoped Matrix Gradient
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2204_07021

/-! ### Optimality of $q = 1/\tau$ for Weighted Training and In-Sample Prediction Errors -/

section IntegrableLinearTraining

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]

private lemma integrable_wErrT_linear {P : Measure Ω} [IsProbabilityMeasure P]
    {ε : ι → Ω → ℝ} {μ : ι → ℝ} (w : ι → ℝ)
    (hL2 : ∀ i, MemLp (ε i) 2 P) (H : Matrix ι ι ℝ) :
    Integrable (fun ω ↦
      wErrT w (fun i ↦ μ i + ε i ω) (H *ᵥ (fun i ↦ μ i + ε i ω))) P := by
  have hL2_y : ∀ i, MemLp (fun ω ↦ μ i + ε i ω) 2 P :=
    fun i ↦ (memLp_const (μ i)).add (hL2 i)
  have hL2_H : ∀ i, MemLp (fun ω ↦ (H *ᵥ (fun k ↦ μ k + ε k ω)) i) 2 P := by
    intro i
    have heq : (fun ω ↦ (H *ᵥ (fun k ↦ μ k + ε k ω)) i) =
        fun ω ↦ ∑ k : ι, H i k * (μ k + ε k ω) := by
      ext ω
      simp [Matrix.mulVec, dotProduct]
    rw [heq]
    exact memLp_finsetSum Finset.univ fun k _ ↦ (hL2_y k).const_mul (H i k)
  simp_rw [wErrT_def]
  refine (integrable_finsetSum Finset.univ fun i _ ↦ ?_).div_const _
  have hdiff : MemLp (fun ω ↦ (μ i + ε i ω) - (H *ᵥ (fun k ↦ μ k + ε k ω)) i) 2 P :=
    (hL2_y i).sub (hL2_H i)
  exact hdiff.integrable_sq.const_mul (w i)

end IntegrableLinearTraining

section OptimalTrainingAndInSampleError

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- **Pointwise training-error optimality of $q = 1/\tau$** (Section 4.2, line 456):
under common optimal evaluation weights $w_i = 1/\tau_i$ ($\tau_i > 0$) and invertible optimal
weighted Gram matrix $X^{\mathsf{T}} T^{-1} X$, the WLS fitted vector
$\hat{\mu}(1/\tau) = H(1/\tau) y$ minimizes $\mathrm{wErrT}_{X, y}(q) =
\frac{1}{n} \|y - \hat{\mu}(q)\|_{T^{-1}}^2$ across every fitting weight scheme $q$ and every
response vector $y$. -/
theorem wErrT_optimal_eval_le {X : Matrix ι κ ℝ} {τ : ι → ℝ} (hτ : ∀ i, 0 < τ i)
    (hG_opt : IsUnit (wlsGram X (fun i ↦ (τ i)⁻¹)).det) (q y : ι → ℝ) :
    let wOpt : ι → ℝ := fun i ↦ (τ i)⁻¹
    wErrT wOpt y (wlsHatMatrix X wOpt *ᵥ y) ≤ wErrT wOpt y (wlsHatMatrix X q *ᵥ y) := by
  intro wOpt
  rw [wErrT_eq_weightedNormSq, wErrT_eq_weightedNormSq, wlsHatMatrix_mulVec, wlsHatMatrix_mulVec]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [← wlsObjective_def, ← wlsObjective_def, wlsObjective_eq_add hG_opt y (wlsEstimate X q y)]
  have hnn : 0 ≤ weightedNormSq (Matrix.diagonal wOpt)
      (X *ᵥ (wlsEstimate X q y - wlsEstimate X wOpt y)) :=
    weightedNormSq_diagonal_nonneg (fun i ↦ inv_nonneg.mpr (hτ i).le) _
  linarith

/-- **Expected training-error optimality of $q = 1/\tau$** (Section 4.2, line 455):
under $y = \mu + \varepsilon$ with $\varepsilon_i \in L^2(P)$, $\tau_i > 0$, and invertible
$X^{\mathsf{T}} T^{-1} X$, the optimal weight scheme $q = 1/\tau$ minimizes the expected weighted
training error $\mathrm{wErrT}_X(q) = \mathbb{E}[\mathrm{wErrT}_{X, y}(q)]$ over all fitting weight
schemes $q$. -/
theorem expectation_wErrT_optimal_eval_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Matrix ι κ ℝ} {τ μ : ι → ℝ} {ε : ι → Ω → ℝ}
    (hτ : ∀ i, 0 < τ i) (hL2 : ∀ i, MemLp (ε i) 2 P)
    (hG_opt : IsUnit (wlsGram X (fun i ↦ (τ i)⁻¹)).det) (q : ι → ℝ) :
    let wOpt : ι → ℝ := fun i ↦ (τ i)⁻¹
    (∫ ω, wErrT wOpt (fun i ↦ μ i + ε i ω)
        (wlsHatMatrix X wOpt *ᵥ (fun i ↦ μ i + ε i ω)) ∂P) ≤
      ∫ ω, wErrT wOpt (fun i ↦ μ i + ε i ω)
        (wlsHatMatrix X q *ᵥ (fun i ↦ μ i + ε i ω)) ∂P := by
  intro wOpt
  refine integral_mono
    (integrable_wErrT_linear wOpt hL2 (wlsHatMatrix X wOpt))
    (integrable_wErrT_linear wOpt hL2 (wlsHatMatrix X q))
    fun ω ↦ wErrT_optimal_eval_le hτ hG_opt q (fun i ↦ μ i + ε i ω)

/-- **Expected in-sample prediction-error optimality of $q = 1/\tau$** (Section 4.2, lines 455–456):
because $\mathrm{df}_{\mathrm{F}}(q) = \zeta_\tau p$ is constant across all fitting weight schemes
$q$ with invertible $X^{\mathsf{T}} Q X$ under common evaluation weights $w = 1/\tau$, the optimal
weight scheme $q = 1/\tau$ minimizes the expected weighted in-sample prediction error
$\mathrm{wErrF}_X(q) = \mathbb{E}[\mathrm{wErrF}_{X, y}(q)]$. -/
theorem expectation_wErrF_optimal_eval_le [Nonempty ι] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Matrix ι κ ℝ} {τ μ : ι → ℝ} {σSq : ℝ}
    {ε : ι → Ω → ℝ} {yTilde : Ω → ι → ℝ}
    (hτ : ∀ i, 0 < τ i)
    (hL2 : ∀ i, MemLp (ε i) 2 P)
    (hmean : ∀ i, ∫ ω, ε i ω ∂P = 0)
    (hvar : ∀ i, ∫ ω, (ε i ω) ^ 2 ∂P = σSq * τ i)
    (huncorr : ∀ i j, i ≠ j → ∫ ω, ε i ω * ε j ω ∂P = 0)
    (hyTilde_L2 : ∀ i, MemLp (fun ω ↦ yTilde ω i) 2 P)
    (hyTilde_mean : ∀ i, ∫ ω, yTilde ω i ∂P = ∫ ω, (μ i + ε i ω) ∂P)
    (hyTilde_sq : ∀ i, ∫ ω, (yTilde ω i) ^ 2 ∂P = ∫ ω, (μ i + ε i ω) ^ 2 ∂P)
    (hG_opt : IsUnit (wlsGram X (fun i ↦ (τ i)⁻¹)).det)
    {q : ι → ℝ} (hGq : IsUnit (wlsGram X q).det) :
    let wOpt : ι → ℝ := fun i ↦ (τ i)⁻¹
    (∫ ω, wErrF P wOpt yTilde
        (fun i ↦ (wlsHatMatrix X wOpt *ᵥ (fun k ↦ μ k + ε k ω)) i) ∂P) ≤
      ∫ ω, wErrF P wOpt yTilde
        (fun i ↦ (wlsHatMatrix X q *ᵥ (fun k ↦ μ k + ε k ω)) i) ∂P := by
  intro wOpt
  have hy : ∀ i, MemLp (fun ω ↦ μ i + ε i ω) 2 P := fun i ↦ (memLp_const (μ i)).add (hL2 i)
  have hμ_lin : ∀ H : Matrix ι ι ℝ, ∀ i,
      MemLp (fun ω ↦ (H *ᵥ (fun k ↦ μ k + ε k ω)) i) 2 P := by
    intro H i
    have heq : (fun ω ↦ (H *ᵥ (fun k ↦ μ k + ε k ω)) i) =
        fun ω ↦ ∑ k : ι, H i k * (μ k + ε k ω) := by
      ext ω
      simp [Matrix.mulVec, dotProduct]
    rw [heq]
    exact memLp_finsetSum Finset.univ fun k _ ↦ (hy k).const_mul (H i k)
  have hopt_eq : ∀ H : Matrix ι ι ℝ,
      ∫ ω, wErrF P wOpt yTilde (fun i ↦ (H *ᵥ (fun k ↦ μ k + ε k ω)) i) ∂P =
        (∫ ω, wErrT wOpt (fun i ↦ μ i + ε i ω) (H *ᵥ (fun k ↦ μ k + ε k ω)) ∂P) +
          (2 / (Fintype.card ι : ℝ)) * meanVal wOpt * σSq * dfFLinear H τ wOpt := by
    intro H
    have hdiff := wOptF_eq_two_div_card_sum_cov hy (hμ_lin H) hyTilde_L2 hyTilde_mean hyTilde_sq
      (w := wOpt)
    have hwOpt : wOptF P wOpt (fun i ω ↦ μ i + ε i ω)
        (fun i ω ↦ (H *ᵥ (fun k ↦ μ k + ε k ω)) i) =
        (2 / (Fintype.card ι : ℝ)) * meanVal wOpt * σSq * dfFLinear H τ wOpt := by
      by_cases hσ : σSq = 0
      · subst hσ
        rw [wOptF_def]
        simp only [mul_zero, zero_mul]
        have hcov0 : ∀ i : ι,
            cov[fun ω ↦ μ i + ε i ω, fun ω ↦ (H *ᵥ (fun k ↦ μ k + ε k ω)) i; P] = 0 := by
          intro i
          rw [cov_linear_entry hL2 hmean hvar huncorr H i i]
          ring
        simp [hcov0]
      · have hwbar : meanVal wOpt ≠ 0 := (meanVal_pos fun i ↦ inv_pos.mpr (hτ i)).ne'
        rw [wOptF_eq_dfFCov hσ hwbar, dfFCov_linear_eq_dfFLinear hσ hL2 hmean hvar huncorr H]
    have hT_eta : (∫ ω, wErrT wOpt (fun i ↦ μ i + ε i ω)
        (fun i ↦ (H *ᵥ (fun k ↦ μ k + ε k ω)) i) ∂P) =
        ∫ ω, wErrT wOpt (fun i ↦ μ i + ε i ω) (H *ᵥ (fun k ↦ μ k + ε k ω)) ∂P := rfl
    linarith [hdiff, hwOpt, hT_eta]
  rw [hopt_eq (wlsHatMatrix X wOpt), hopt_eq (wlsHatMatrix X q),
    dfFLinear_wlsHatMatrix, dfFLinear_wlsHatMatrix,
    dfFWls_optimal_eval hG_opt hτ, dfFWls_optimal_eval hGq hτ]
  linarith [expectation_wErrT_optimal_eval_le hτ hL2 hG_opt q (μ := μ)]

end OptimalTrainingAndInSampleError

/-! ### Matrix Projection Operator $\Pi(Q)$ and Matrix $\mathrm{df}_{\mathrm{R}}$ Objective -/

section MatrixObjective

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Matrix projection operator $\Pi(Q) = (X^{\mathsf{T}} Q X)^{-1} X^{\mathsf{T}} Q$ for an
arbitrary $n \times n$ matrix $Q$ (Appendix A.6, line 921). -/
def wlsPiMat (X : Matrix ι κ ℝ) (Q : Matrix ι ι ℝ) : Matrix κ ι ℝ :=
  (Xᵀ * Q * X)⁻¹ * Xᵀ * Q

/-- Definitional equation for `wlsPiMat`. -/
lemma wlsPiMat_def (X : Matrix ι κ ℝ) (Q : Matrix ι ι ℝ) :
    wlsPiMat X Q = (Xᵀ * Q * X)⁻¹ * Xᵀ * Q := rfl

/-- At a diagonal matrix $Q = \mathrm{diag}(q)$, $X \Pi(Q)$ coincides with the WLS hat matrix
$H = X(X^{\mathsf{T}} Q X)^{-1} X^{\mathsf{T}} Q$. -/
lemma mul_wlsPiMat_diagonal [DecidableEq ι] (X : Matrix ι κ ℝ) (q : ι → ℝ) :
    X * wlsPiMat X (Matrix.diagonal q) = wlsHatMatrix X q := by
  simp only [wlsPiMat_def, wlsHatMatrix_def, wlsGram_def, Matrix.mul_assoc]

/-- Right inverse identity $\Pi(Q) X = I_\kappa$ whenever $X^{\mathsf{T}} Q X$ is invertible. -/
lemma wlsPiMat_mul_design {X : Matrix ι κ ℝ} {Q : Matrix ι ι ℝ}
    (hQ : IsUnit (Xᵀ * Q * X).det) :
    wlsPiMat X Q * X = 1 := by
  calc wlsPiMat X Q * X
      = (Xᵀ * Q * X)⁻¹ * (Xᵀ * Q * X) := by
        simp only [wlsPiMat_def, Matrix.mul_assoc]
    _ = 1 := Matrix.nonsing_inv_mul _ hQ

/-- Matrix-level predictive degrees-of-freedom objective (Appendix A.6, line 925):
$f(Q) = \zeta_\tau p + \frac{n}{2} \mathrm{tr}\!\left(\Pi(Q) T \Pi(Q)^{\mathsf{T}} R\right)$. -/
def dfRMatObjective [DecidableEq ι] (X : Matrix ι κ ℝ) (τ : ι → ℝ) (R : Matrix κ κ ℝ)
    (Q : Matrix ι ι ℝ) : ℝ :=
  harmonicMean τ * (Fintype.card κ : ℝ) +
    ((Fintype.card ι : ℝ) / 2) * (wlsPiMat X Q * Matrix.diagonal τ * (wlsPiMat X Q)ᵀ * R).trace

/-- Definitional equation for `dfRMatObjective`. -/
lemma dfRMatObjective_def [DecidableEq ι] (X : Matrix ι κ ℝ) (τ : ι → ℝ) (R : Matrix κ κ ℝ)
    (Q : Matrix ι ι ℝ) :
    dfRMatObjective X τ R Q =
      harmonicMean τ * (Fintype.card κ : ℝ) +
        ((Fintype.card ι : ℝ) / 2) *
          (wlsPiMat X Q * Matrix.diagonal τ * (wlsPiMat X Q)ᵀ * R).trace := rfl

/-- At $Q = \mathrm{diag}(q)$, $\Pi(Q) T \Pi(Q)^{\mathsf{T}}$ equals
$(X^{\mathsf{T}} Q X)^{-1} X^{\mathsf{T}} Q T Q X (X^{\mathsf{T}} Q X)^{-1}$. -/
lemma wlsPiMat_diagonal_mul_transpose [DecidableEq ι] (X : Matrix ι κ ℝ) (q τ : ι → ℝ) :
    wlsPiMat X (Matrix.diagonal q) * Matrix.diagonal τ * (wlsPiMat X (Matrix.diagonal q))ᵀ =
      (wlsGram X q)⁻¹ * Xᵀ * Matrix.diagonal q * Matrix.diagonal τ * Matrix.diagonal q * X *
        (wlsGram X q)⁻¹ := by
  have hGinv_t : (wlsGram X q)⁻¹ᵀ = (wlsGram X q)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, (wlsGram_isSymm X q).eq]
  have hPi_t : (wlsPiMat X (Matrix.diagonal q))ᵀ =
      Matrix.diagonal q * X * (wlsGram X q)⁻¹ := by
    rw [wlsPiMat_def, ← wlsGram_def, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, (Matrix.isSymm_diagonal q).eq, hGinv_t]
    simp only [Matrix.mul_assoc]
  rw [hPi_t, wlsPiMat_def, ← wlsGram_def]
  simp only [Matrix.mul_assoc]

/-- **Equivalence between `dfRMatObjective` and `dfRWls`** (Equation (4.5) and Appendix A.6,
line 925): at $Q = \mathrm{diag}(q)$ and
$R = \Sigma - \frac{\zeta_\tau}{n} X^{\mathsf{T}} T^{-1} X$,
`dfRMatObjective X τ R (Matrix.diagonal q) = dfRWls X q τ (fun i ↦ (τ i)⁻¹) SigmaMat` whenever
$X^{\mathsf{T}} Q X$ is invertible and $\tau_i > 0$. -/
theorem dfRMatObjective_diagonal_eq_dfRWls [DecidableEq ι] {X : Matrix ι κ ℝ} {q : ι → ℝ}
    (hG : IsUnit (wlsGram X q).det) {τ : ι → ℝ} (hτ : ∀ i, 0 < τ i) (SigmaMat : Matrix κ κ ℝ) :
    let R : Matrix κ κ ℝ :=
      SigmaMat - (harmonicMean τ / (Fintype.card ι : ℝ)) •
        (Xᵀ * Matrix.diagonal (fun i ↦ (τ i)⁻¹) * X)
    dfRMatObjective X τ R (Matrix.diagonal q) =
      dfRWls X q τ (fun i ↦ (τ i)⁻¹) SigmaMat := by
  intro R
  rw [dfRMatObjective_def, wlsPiMat_diagonal_mul_transpose, dfRWls_optimal_eval hG hτ SigmaMat]

/-- Matrix gradient of `dfRMatObjective` with respect to $Q \in \mathbb{R}^{n \times n}$
(Appendix A.6, line 957):
$n (I_n - X \Pi(Q)) T Q^{\mathsf{T}} X (X^{\mathsf{T}} Q^{\mathsf{T}} X)^{-1}
\frac{R + R^{\mathsf{T}}}{2} (X^{\mathsf{T}} Q X)^{-1} X^{\mathsf{T}}$, simplified in the paper's
symmetric $R$ and symmetric $Q$ setting to
$n (I_n - X \Pi(Q)) T Q X (X^{\mathsf{T}} Q X)^{-1} R (X^{\mathsf{T}} Q X)^{-1} X^{\mathsf{T}}$. -/
def dfRMatMatrixGrad [DecidableEq ι] (X : Matrix ι κ ℝ) (τ : ι → ℝ) (R : Matrix κ κ ℝ)
    (Q : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (Fintype.card ι : ℝ) •
    ((1 - X * wlsPiMat X Q) * Matrix.diagonal τ * (wlsPiMat X Q)ᵀ *
      ((2 : ℝ)⁻¹ • (R + Rᵀ)) * (Xᵀ * Q * X)⁻¹ * Xᵀ)

/-- Definitional equation for `dfRMatMatrixGrad`. -/
lemma dfRMatMatrixGrad_def [DecidableEq ι] (X : Matrix ι κ ℝ) (τ : ι → ℝ) (R : Matrix κ κ ℝ)
    (Q : Matrix ι ι ℝ) :
    dfRMatMatrixGrad X τ R Q =
      (Fintype.card ι : ℝ) •
        ((1 - X * wlsPiMat X Q) * Matrix.diagonal τ * (wlsPiMat X Q)ᵀ *
          ((2 : ℝ)⁻¹ • (R + Rᵀ)) * (Xᵀ * Q * X)⁻¹ * Xᵀ) := rfl

/-- When $R$ is symmetric ($R^{\mathsf{T}} = R$), the symmetrization
$\frac{1}{2}(R + R^{\mathsf{T}})$
in `dfRMatMatrixGrad` simplifies directly to $R$. -/
lemma dfRMatMatrixGrad_of_isSymm [DecidableEq ι] (X : Matrix ι κ ℝ) (τ : ι → ℝ)
    {R : Matrix κ κ ℝ} (hR : R.IsSymm) (Q : Matrix ι ι ℝ) :
    dfRMatMatrixGrad X τ R Q =
      (Fintype.card ι : ℝ) •
        ((1 - X * wlsPiMat X Q) * Matrix.diagonal τ * (wlsPiMat X Q)ᵀ * R *
          (Xᵀ * Q * X)⁻¹ * Xᵀ) := by
  have hsym : (2 : ℝ)⁻¹ • (R + Rᵀ) = R := by
    rw [hR.eq, ← two_smul ℝ R, smul_smul]
    norm_num
  rw [dfRMatMatrixGrad_def, hsym]

/-- Weight-vector gradient of $\mathrm{df}_{\mathrm{R}}$ with respect to $q = \mathrm{diag}(Q)$
(Section 4.2, `\label{eq: differential_dfR_wls_general}`, line 461):
$\frac{\partial \mathrm{df}_{\mathrm{R}}}{\partial q} = n\,\mathrm{diag}\!\left((I_n - H) T Q X
(X^{\mathsf{T}} Q X)^{-1} R (X^{\mathsf{T}} Q X)^{-1} X^{\mathsf{T}}\right)$. -/
def dfRWlsWeightGrad [DecidableEq ι] (X : Matrix ι κ ℝ) (q τ : ι → ℝ)
    (R : Matrix κ κ ℝ) : ι → ℝ :=
  Matrix.diag ((Fintype.card ι : ℝ) •
    ((1 - wlsHatMatrix X q) * Matrix.diagonal τ * Matrix.diagonal q * X *
      (wlsGram X q)⁻¹ * R * (wlsGram X q)⁻¹ * Xᵀ))

/-- Definitional equation for `dfRWlsWeightGrad`. -/
lemma dfRWlsWeightGrad_def [DecidableEq ι] (X : Matrix ι κ ℝ) (q τ : ι → ℝ)
    (R : Matrix κ κ ℝ) :
    dfRWlsWeightGrad X q τ R =
      Matrix.diag ((Fintype.card ι : ℝ) •
        ((1 - wlsHatMatrix X q) * Matrix.diagonal τ * Matrix.diagonal q * X *
          (wlsGram X q)⁻¹ * R * (wlsGram X q)⁻¹ * Xᵀ)) := rfl

/-- Coordinate evaluation of `dfRWlsWeightGrad` at observation $i \in \iota$. -/
@[simp, grind =]
lemma dfRWlsWeightGrad_apply [DecidableEq ι] (X : Matrix ι κ ℝ) (q τ : ι → ℝ)
    (R : Matrix κ κ ℝ) (i : ι) :
    dfRWlsWeightGrad X q τ R i =
      (Fintype.card ι : ℝ) *
        (((1 - wlsHatMatrix X q) * Matrix.diagonal τ * Matrix.diagonal q * X *
          (wlsGram X q)⁻¹ * R * (wlsGram X q)⁻¹ * Xᵀ : Matrix ι ι ℝ) i i) := by
  rw [dfRWlsWeightGrad_def, Matrix.diag_apply, Matrix.smul_apply, smul_eq_mul]

/-- At $Q = \mathrm{diag}(q)$ and symmetric $R$, the diagonal of `dfRMatMatrixGrad` equals
`dfRWlsWeightGrad`. -/
lemma diag_dfRMatMatrixGrad_diagonal_of_isSymm [DecidableEq ι] (X : Matrix ι κ ℝ) (q τ : ι → ℝ)
    {R : Matrix κ κ ℝ} (hR : R.IsSymm) :
    Matrix.diag (dfRMatMatrixGrad X τ R (Matrix.diagonal q)) =
      dfRWlsWeightGrad X q τ R := by
  have hGinv_t : (wlsGram X q)⁻¹ᵀ = (wlsGram X q)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, (wlsGram_isSymm X q).eq]
  have hPi_t : (wlsPiMat X (Matrix.diagonal q))ᵀ =
      Matrix.diagonal q * X * (wlsGram X q)⁻¹ := by
    rw [wlsPiMat_def, ← wlsGram_def, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, (Matrix.isSymm_diagonal q).eq, hGinv_t]
    simp only [Matrix.mul_assoc]
  rw [dfRMatMatrixGrad_of_isSymm X τ hR, mul_wlsPiMat_diagonal, hPi_t, ← wlsGram_def,
    dfRWlsWeightGrad_def]
  simp only [Matrix.mul_assoc]

end MatrixObjective

/-! ### Fréchet Derivatives with Respect to $Q$ and Gradient with Respect to $q$ -/

section MatrixCalculus

open scoped Matrix.Norms.Frobenius

private def matLeftRightCLM {m n p q : Type*} [Fintype n] [Fintype p]
    (A : Matrix m n ℝ) (B : Matrix p q ℝ) : Matrix n p ℝ →L[ℝ] Matrix m q ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ A * M * B
      map_add' := fun M₁ M₂ ↦ by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c M ↦ by simp [Matrix.mul_smul, Matrix.smul_mul] }

@[simp]
private lemma matLeftRightCLM_apply {m n p q : Type*} [Fintype n] [Fintype p]
    (A : Matrix m n ℝ) (B : Matrix p q ℝ) (M : Matrix n p ℝ) :
    matLeftRightCLM A B M = A * M * B := rfl

private def matTransposeCLM {m n : Type*} [Fintype m] [Fintype n] :
    Matrix m n ℝ →L[ℝ] Matrix n m ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.transpose
      map_add' := Matrix.transpose_add
      map_smul' := Matrix.transpose_smul }

@[simp]
private lemma matTransposeCLM_apply {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    matTransposeCLM M = Mᵀ := rfl

private lemma isBoundedBilinearMap_matMul {m n p : Type*} [Fintype m] [Fintype n] [Fintype p] :
    IsBoundedBilinearMap ℝ (fun P : Matrix m n ℝ × Matrix n p ℝ ↦ P.1 * P.2) where
  add_left A₁ A₂ B := Matrix.add_mul A₁ A₂ B
  smul_left c A B := Matrix.smul_mul c A B
  add_right A B₁ B₂ := Matrix.mul_add A B₁ B₂
  smul_right c A B := Matrix.mul_smul A c B
  bound := ⟨1, zero_lt_one, fun A B ↦ by simpa only [one_mul] using Matrix.frobenius_norm_mul A B⟩

private lemma hasFDerivAt_matMul {E m n p : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype m] [Fintype n] [Fintype p] {f : E → Matrix m n ℝ} {g : E → Matrix n p ℝ}
    {f' : E →L[ℝ] Matrix m n ℝ} {g' : E →L[ℝ] Matrix n p ℝ} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun y ↦ f y * g y)
      ((isBoundedBilinearMap_matMul.deriv (f x, g x)).comp (f'.prod g')) x := by
  have hB : HasFDerivAt (fun P : Matrix m n ℝ × Matrix n p ℝ ↦ P.1 * P.2)
      (isBoundedBilinearMap_matMul.deriv (f x, g x)) (f x, g x) :=
    isBoundedBilinearMap_matMul.hasFDerivAt (f x, g x)
  exact hB.comp x (hf.prodMk hg)

private def matTraceCLM {n : Type*} [Fintype n] : Matrix n n ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (Matrix.traceLinearMap n ℝ ℝ)

@[simp]
private lemma matTraceCLM_apply {n : Type*} [Fintype n] (M : Matrix n n ℝ) :
    matTraceCLM M = M.trace := rfl

private def matDiagonalCLM {n : Type*} [Fintype n] [DecidableEq n] :
    (n → ℝ) →L[ℝ] Matrix n n ℝ :=
  LinearMap.toContinuousLinearMap (Matrix.diagonalLinearMap n ℝ ℝ)

@[simp]
private lemma matDiagonalCLM_apply {n : Type*} [Fintype n] [DecidableEq n] (v : n → ℝ) :
    matDiagonalCLM v = Matrix.diagonal v := rfl

/-- Continuous linear functional `v ↦ g ⬝ᵥ v` on `n → ℝ`. -/
def dotProductCLM {n : Type*} [Fintype n] (g : n → ℝ) : (n → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ g ⬝ᵥ v
      map_add' := fun u v ↦ dotProduct_add g u v
      map_smul' := fun (c : ℝ) v ↦ by
        simp only [RingHom.id_apply, dotProduct_smul, smul_eq_mul] }

/-- Definitional equation for `dotProductCLM` evaluation. -/
@[simp, grind =]
lemma dotProductCLM_apply {n : Type*} [Fintype n] (g v : n → ℝ) :
    dotProductCLM g v = g ⬝ᵥ v := rfl

section MatrixDerivs

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- **Fréchet derivative of $Q \mapsto (X^{\mathsf{T}} Q X)^{-1}$** (Appendix A.6, line 931):
at any $Q \in \mathbb{R}^{\iota \times \iota}$ with invertible $X^{\mathsf{T}} Q X$, the Fréchet
derivative in direction $\Delta Q$ is
$-(X^{\mathsf{T}} Q X)^{-1} X^{\mathsf{T}} (\Delta Q) X (X^{\mathsf{T}} Q X)^{-1}$. -/
theorem hasFDerivAt_gram_inv (X : Matrix ι κ ℝ) {Q : Matrix ι ι ℝ}
    (hQ : IsUnit (Xᵀ * Q * X).det) :
    HasFDerivAt (fun Q' : Matrix ι ι ℝ ↦ (Xᵀ * Q' * X)⁻¹)
      (LinearMap.toContinuousLinearMap
        { toFun := fun dQ ↦ -((Xᵀ * Q * X)⁻¹ * Xᵀ * dQ * X * (Xᵀ * Q * X)⁻¹)
          map_add' := fun A B ↦ by
            simp only [Matrix.mul_add, Matrix.add_mul, neg_add_rev]
            abel
          map_smul' := fun (c : ℝ) A ↦ by
            simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul, smul_neg] }) Q := by
  obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det (Xᵀ * Q * X)).mpr hQ
  have hu_inv : ((u⁻¹ : (Matrix κ κ ℝ)ˣ) : Matrix κ κ ℝ) = (Xᵀ * Q * X)⁻¹ := by
    rw [Matrix.coe_units_inv, hu]
  have hinv : HasFDerivAt (fun M : Matrix κ κ ℝ ↦ M⁻¹)
      (-ContinuousLinearMap.mulLeftRight ℝ (Matrix κ κ ℝ) (Xᵀ * Q * X)⁻¹ (Xᵀ * Q * X)⁻¹)
      (Xᵀ * Q * X) := by
    have hring := hasFDerivAt_ringInverse (𝕜 := ℝ) u
    rw [hu_inv, hu] at hring
    exact hring.congr_of_eventuallyEq (Filter.Eventually.of_forall fun M ↦
      Matrix.nonsing_inv_eq_ringInverse (A := M))
  have hlin : HasFDerivAt (fun Q' : Matrix ι ι ℝ ↦ Xᵀ * Q' * X) (matLeftRightCLM Xᵀ X) Q :=
    (matLeftRightCLM Xᵀ X).hasFDerivAt
  have hcomp := hinv.comp Q hlin
  refine hcomp.congr_fderiv ?_
  ext dQ i j
  change (-(ContinuousLinearMap.mulLeftRight ℝ (Matrix κ κ ℝ) (Xᵀ * Q * X)⁻¹ (Xᵀ * Q * X)⁻¹
    (Xᵀ * dQ * X))) i j = (-((Xᵀ * Q * X)⁻¹ * Xᵀ * dQ * X * (Xᵀ * Q * X)⁻¹)) i j
  simp only [ContinuousLinearMap.mulLeftRight_apply, Matrix.mul_assoc]

/-- **Fréchet derivative of $\Pi(Q) = (X^{\mathsf{T}} Q X)^{-1} X^{\mathsf{T}} Q$**
(Appendix A.6, lines 930–933):
at any $Q \in \mathbb{R}^{\iota \times \iota}$ with invertible $X^{\mathsf{T}} Q X$,
$D\Pi(Q)[\Delta Q] = (X^{\mathsf{T}} Q X)^{-1} X^{\mathsf{T}} (\Delta Q) (I_\iota - X \Pi(Q))$. -/
theorem hasFDerivAt_wlsPiMat [DecidableEq ι] (X : Matrix ι κ ℝ) {Q : Matrix ι ι ℝ}
    (hQ : IsUnit (Xᵀ * Q * X).det) :
    HasFDerivAt (wlsPiMat X)
      (LinearMap.toContinuousLinearMap
        { toFun := fun dQ ↦ (Xᵀ * Q * X)⁻¹ * Xᵀ * dQ * (1 - X * wlsPiMat X Q)
          map_add' := fun A B ↦ by simp [Matrix.mul_add, Matrix.add_mul]
          map_smul' := fun (c : ℝ) A ↦ by
            simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul] }) Q := by
  have h1 := hasFDerivAt_gram_inv X hQ
  have h2 : HasFDerivAt (fun Q' : Matrix ι ι ℝ ↦ Xᵀ * Q')
      (matLeftRightCLM Xᵀ (1 : Matrix ι ι ℝ)) Q := by
    have hL : HasFDerivAt (matLeftRightCLM Xᵀ (1 : Matrix ι ι ℝ))
        (matLeftRightCLM Xᵀ (1 : Matrix ι ι ℝ)) Q :=
      (matLeftRightCLM Xᵀ (1 : Matrix ι ι ℝ)).hasFDerivAt
    exact hL.congr_of_eventuallyEq (Filter.Eventually.of_forall fun Q' ↦ by
      simp [matLeftRightCLM_apply])
  have hprod := hasFDerivAt_matMul h1 h2
  have hfun : (fun Q' : Matrix ι ι ℝ ↦ (Xᵀ * Q' * X)⁻¹ * (Xᵀ * Q')) = wlsPiMat X := by
    ext Q' i j
    simp only [wlsPiMat_def, Matrix.mul_assoc]
  rw [hfun] at hprod
  refine hprod.congr_fderiv ?_
  ext dQ i j
  have halg : (Xᵀ * Q * X)⁻¹ * (Xᵀ * dQ * (1 : Matrix ι ι ℝ)) +
      -((Xᵀ * Q * X)⁻¹ * Xᵀ * dQ * X * (Xᵀ * Q * X)⁻¹) * (Xᵀ * Q) =
      (Xᵀ * Q * X)⁻¹ * Xᵀ * dQ * (1 - X * wlsPiMat X Q) := by
    rw [Matrix.mul_one, Matrix.mul_sub, Matrix.mul_one, wlsPiMat_def]
    simp only [Matrix.neg_mul, Matrix.mul_assoc]
    abel
  change (((Xᵀ * Q * X)⁻¹ * (Xᵀ * dQ * (1 : Matrix ι ι ℝ)) +
      -((Xᵀ * Q * X)⁻¹ * Xᵀ * dQ * X * (Xᵀ * Q * X)⁻¹) * (Xᵀ * Q) : Matrix κ ι ℝ) i j) =
      (((Xᵀ * Q * X)⁻¹ * Xᵀ * dQ * (1 - X * wlsPiMat X Q) : Matrix κ ι ℝ) i j)
  exact congr_arg (fun M : Matrix κ ι ℝ ↦ M i j) halg

/-- **Fréchet derivative of `dfRMatObjective` for arbitrary $R$**
(Appendix A.6, lines 938–957):
at any $Q \in \mathbb{R}^{\iota \times \iota}$ with invertible $X^{\mathsf{T}} Q X$,
$D(\mathrm{dfRMatObjective})(Q)[\Delta Q] =
\mathrm{tr}(\mathrm{dfRMatMatrixGrad}(Q) \cdot \Delta Q)$. -/
theorem hasFDerivAt_dfRMatObjective [DecidableEq ι] (X : Matrix ι κ ℝ) (τ : ι → ℝ)
    (R : Matrix κ κ ℝ) {Q : Matrix ι ι ℝ} (hQ : IsUnit (Xᵀ * Q * X).det) :
    HasFDerivAt (dfRMatObjective X τ R)
      (LinearMap.toContinuousLinearMap
        { toFun := fun dQ ↦ (dfRMatMatrixGrad X τ R Q * dQ).trace
          map_add' := fun A B ↦ by rw [Matrix.mul_add, Matrix.trace_add]
          map_smul' := fun (c : ℝ) A ↦ by
            simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.trace_smul] }) Q := by
  let dPiCLM : Matrix ι ι ℝ →L[ℝ] Matrix κ ι ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun dQ ↦ (Xᵀ * Q * X)⁻¹ * Xᵀ * dQ * (1 - X * wlsPiMat X Q)
        map_add' := fun A B ↦ by simp [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun (c : ℝ) A ↦ by
          simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul] }
  have hPi : HasFDerivAt (wlsPiMat X) dPiCLM Q := hasFDerivAt_wlsPiMat X hQ
  have hPiT : HasFDerivAt (fun Q' : Matrix ι ι ℝ ↦ (wlsPiMat X Q')ᵀ)
      (matTransposeCLM.comp dPiCLM) Q :=
    (matTransposeCLM (m := κ) (n := ι)).hasFDerivAt.comp Q hPi
  have hPi_T : HasFDerivAt (fun Q' : Matrix ι ι ℝ ↦ wlsPiMat X Q' * Matrix.diagonal τ)
      ((matLeftRightCLM (1 : Matrix κ κ ℝ) (Matrix.diagonal τ)).comp dPiCLM) Q := by
    have hL := (matLeftRightCLM (1 : Matrix κ κ ℝ) (Matrix.diagonal τ)).hasFDerivAt.comp Q hPi
    exact hL.congr_of_eventuallyEq (Filter.Eventually.of_forall fun Q' ↦ by
      simp [matLeftRightCLM_apply])
  have hquad := hasFDerivAt_matMul hPi_T hPiT
  have hquadR : HasFDerivAt
      (fun Q' : Matrix ι ι ℝ ↦ wlsPiMat X Q' * Matrix.diagonal τ * (wlsPiMat X Q')ᵀ * R)
      ((matLeftRightCLM (1 : Matrix κ κ ℝ) R).comp
        ((isBoundedBilinearMap_matMul.deriv
          (wlsPiMat X Q * Matrix.diagonal τ, (wlsPiMat X Q)ᵀ)).comp
          (((matLeftRightCLM (1 : Matrix κ κ ℝ) (Matrix.diagonal τ)).comp dPiCLM).prod
            (matTransposeCLM.comp dPiCLM)))) Q := by
    have hL := (matLeftRightCLM (1 : Matrix κ κ ℝ) R).hasFDerivAt.comp Q hquad
    exact hL.congr_of_eventuallyEq (Filter.Eventually.of_forall fun Q' ↦ by
      simp [matLeftRightCLM_apply])
  have htr := (matTraceCLM (n := κ)).hasFDerivAt.comp Q hquadR
  have hscale := htr.const_mul ((Fintype.card ι : ℝ) / 2)
  have hconst := (hasFDerivAt_const (harmonicMean τ * (Fintype.card κ : ℝ)) Q).add hscale
  have hev : dfRMatObjective X τ R =ᶠ[nhds Q]
      ((fun _ : Matrix ι ι ℝ ↦ harmonicMean τ * (Fintype.card κ : ℝ)) +
        fun y : Matrix ι ι ℝ ↦ ((Fintype.card ι : ℝ) / 2) *
          (matTraceCLM ∘ fun Q' ↦ wlsPiMat X Q' * Matrix.diagonal τ * (wlsPiMat X Q')ᵀ * R) y) :=
    Filter.Eventually.of_forall fun y ↦ by
      simp [dfRMatObjective_def, Pi.add_apply]
  refine (hconst.congr_of_eventuallyEq hev).congr_fderiv ?_
  ext dQ
  set dPi : Matrix κ ι ℝ := (Xᵀ * Q * X)⁻¹ * Xᵀ * dQ * (1 - X * wlsPiMat X Q)
  change (0 : ℝ) + ((Fintype.card ι : ℝ) / 2) *
      ((1 : Matrix κ κ ℝ) *
        (wlsPiMat X Q * Matrix.diagonal τ * dPiᵀ +
          ((1 : Matrix κ κ ℝ) * dPi * Matrix.diagonal τ) * (wlsPiMat X Q)ᵀ) * R).trace =
      (dfRMatMatrixGrad X τ R Q * dQ).trace
  rw [zero_add, Matrix.one_mul, Matrix.one_mul]
  have htr1 : (dPi * Matrix.diagonal τ * (wlsPiMat X Q)ᵀ * R).trace =
      ((1 - X * wlsPiMat X Q) * Matrix.diagonal τ * (wlsPiMat X Q)ᵀ * R *
        (Xᵀ * Q * X)⁻¹ * Xᵀ * dQ).trace := by
    have hmul1 : dPi * Matrix.diagonal τ * (wlsPiMat X Q)ᵀ * R =
        ((Xᵀ * Q * X)⁻¹ * Xᵀ * dQ) *
          ((1 - X * wlsPiMat X Q) * Matrix.diagonal τ * (wlsPiMat X Q)ᵀ * R) := by
      simp only [dPi, Matrix.mul_assoc]
    have hmul2 : (1 - X * wlsPiMat X Q) * Matrix.diagonal τ * (wlsPiMat X Q)ᵀ * R *
        ((Xᵀ * Q * X)⁻¹ * Xᵀ * dQ) =
        (1 - X * wlsPiMat X Q) * Matrix.diagonal τ * (wlsPiMat X Q)ᵀ * R *
          (Xᵀ * Q * X)⁻¹ * Xᵀ * dQ := by
      simp only [Matrix.mul_assoc]
    rw [hmul1, Matrix.trace_mul_comm, hmul2]
  have htr2 : (wlsPiMat X Q * Matrix.diagonal τ * dPiᵀ * R).trace =
      ((1 - X * wlsPiMat X Q) * Matrix.diagonal τ * (wlsPiMat X Q)ᵀ * Rᵀ *
        (Xᵀ * Q * X)⁻¹ * Xᵀ * dQ).trace := by
    have htrans : (wlsPiMat X Q * Matrix.diagonal τ * dPiᵀ * R).trace =
        ((wlsPiMat X Q * Matrix.diagonal τ * dPiᵀ * R)ᵀ).trace :=
      (Matrix.trace_transpose _).symm
    have hexp : (wlsPiMat X Q * Matrix.diagonal τ * dPiᵀ * R)ᵀ =
        (Rᵀ * (Xᵀ * Q * X)⁻¹ * Xᵀ * dQ) *
          ((1 - X * wlsPiMat X Q) * Matrix.diagonal τ * (wlsPiMat X Q)ᵀ) := by
      simp only [dPi, Matrix.transpose_mul, Matrix.transpose_transpose,
        (Matrix.isSymm_diagonal τ).eq, Matrix.mul_assoc]
    have hmul2 : (1 - X * wlsPiMat X Q) * Matrix.diagonal τ * (wlsPiMat X Q)ᵀ *
        (Rᵀ * (Xᵀ * Q * X)⁻¹ * Xᵀ * dQ) =
        (1 - X * wlsPiMat X Q) * Matrix.diagonal τ * (wlsPiMat X Q)ᵀ * Rᵀ *
          (Xᵀ * Q * X)⁻¹ * Xᵀ * dQ := by
      simp only [Matrix.mul_assoc]
    rw [htrans, hexp, Matrix.trace_mul_comm, hmul2]
  rw [Matrix.add_mul, Matrix.trace_add, htr2, htr1, dfRMatMatrixGrad_def]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.trace_smul, Matrix.trace_add, smul_eq_mul]
  ring

/-- **Fréchet derivative of `dfRMatObjective` for symmetric $R$** (Appendix A.6, lines 952–958):
when $R^{\mathsf{T}} = R$ and $X^{\mathsf{T}} Q X$ is invertible,
$D(\mathrm{dfRMatObjective})(Q)[\Delta Q] =
n\,\mathrm{tr}\!\left((I_\iota - X \Pi(Q)) T \Pi(Q)^{\mathsf{T}}
R (X^{\mathsf{T}} Q X)^{-1} X^{\mathsf{T}} \Delta Q\right)$, and the Frobenius gradient is
`dfRMatMatrixGrad X τ R Q` transposed. -/
theorem hasFDerivAt_dfRMatObjective_of_isSymm [DecidableEq ι] (X : Matrix ι κ ℝ) (τ : ι → ℝ)
    {R : Matrix κ κ ℝ} (hR : R.IsSymm) {Q : Matrix ι ι ℝ} (hQ : IsUnit (Xᵀ * Q * X).det) :
    HasFDerivAt (dfRMatObjective X τ R)
      (LinearMap.toContinuousLinearMap
        { toFun := fun dQ ↦
            (Fintype.card ι : ℝ) *
              (((1 - X * wlsPiMat X Q) * Matrix.diagonal τ * (wlsPiMat X Q)ᵀ * R *
                (Xᵀ * Q * X)⁻¹ * Xᵀ) * dQ).trace
          map_add' := fun A B ↦ by rw [Matrix.mul_add, Matrix.trace_add, mul_add]
          map_smul' := fun (c : ℝ) A ↦ by
            simp only [Matrix.mul_smul, Matrix.trace_smul, RingHom.id_apply, smul_eq_mul]
            ring }) Q := by
  refine (hasFDerivAt_dfRMatObjective X τ R hQ).congr_fderiv ?_
  ext dQ
  simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    dfRMatMatrixGrad_of_isSymm X τ hR, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

/-- **Fréchet derivative of $q \mapsto \mathrm{dfRMatObjective}(X, \tau, R, \mathrm{diag}(q))$**
(Appendix A.6, lines 959–963): for any symmetric $R$ and any $q : \iota \to \mathbb{R}$ with
invertible $X^{\mathsf{T}} Q X$, the directional derivative in direction $\mathrm{d}q$ is
`dfRWlsWeightGrad X q τ R ⬝ᵥ dq`. -/
theorem hasFDerivAt_dfRMatObjective_diagonal_of_isSymm [DecidableEq ι] (X : Matrix ι κ ℝ)
    (τ : ι → ℝ) {R : Matrix κ κ ℝ} (hR : R.IsSymm) {q : ι → ℝ}
    (hG : IsUnit (wlsGram X q).det) :
    HasFDerivAt (fun q' : ι → ℝ ↦ dfRMatObjective X τ R (Matrix.diagonal q'))
      (dotProductCLM (dfRWlsWeightGrad X q τ R)) q := by
  have hQ : IsUnit (Xᵀ * Matrix.diagonal q * X).det := by rwa [← wlsGram_def]
  have hcomp := ((hasFDerivAt_dfRMatObjective X τ R hQ).comp q
    (matDiagonalCLM (n := ι)).hasFDerivAt).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun q' ↦ rfl)
  refine hcomp.congr_fderiv ?_
  ext dq
  change (dfRMatMatrixGrad X τ R (Matrix.diagonal q) * Matrix.diagonal dq).trace =
    dfRWlsWeightGrad X q τ R ⬝ᵥ dq
  rw [← diag_dfRMatMatrixGrad_diagonal_of_isSymm X q τ hR]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, dotProduct]

/-- **Coordinate partial derivative (`HasDerivAt`) of
$q \mapsto \mathrm{dfRMatObjective}(X, \tau, R, \mathrm{diag}(q))$** for any symmetric $R$
(`\label{eq: differential_dfR_wls_general}`, Appendix A.6, lines 959–963). -/
theorem hasDerivAt_dfRMatObjective_diagonal_coord [DecidableEq ι] (X : Matrix ι κ ℝ)
    (τ : ι → ℝ) {R : Matrix κ κ ℝ} (hR : R.IsSymm) {q : ι → ℝ}
    (hG : IsUnit (wlsGram X q).det) (i : ι) :
    HasDerivAt (fun t : ℝ ↦ dfRMatObjective X τ R (Matrix.diagonal (Function.update q i t)))
      (dfRWlsWeightGrad X q τ R i) (q i) := by
  have hupd : HasDerivAt (Function.update q i) (Pi.single i (1 : ℝ)) (q i) :=
    hasDerivAt_update q i (q i)
  have hfd_at : HasFDerivAt (fun q' : ι → ℝ ↦ dfRMatObjective X τ R (Matrix.diagonal q'))
      (dotProductCLM (dfRWlsWeightGrad X q τ R)) (Function.update q i (q i)) := by
    rw [Function.update_eq_self]
    exact hasFDerivAt_dfRMatObjective_diagonal_of_isSymm X τ hR hG
  refine (hfd_at.comp_hasDerivAt (q i) hupd).congr_deriv ?_
  simp [dotProductCLM_apply]

/-- `deriv` form of `hasDerivAt_dfRMatObjective_diagonal_coord` for any symmetric $R$. -/
theorem deriv_dfRMatObjective_diagonal_coord [DecidableEq ι] (X : Matrix ι κ ℝ)
    (τ : ι → ℝ) {R : Matrix κ κ ℝ} (hR : R.IsSymm) {q : ι → ℝ}
    (hG : IsUnit (wlsGram X q).det) (i : ι) :
    deriv (fun t : ℝ ↦ dfRMatObjective X τ R (Matrix.diagonal (Function.update q i t))) (q i) =
      dfRWlsWeightGrad X q τ R i :=
  (hasDerivAt_dfRMatObjective_diagonal_coord X τ hR hG i).deriv

/-- **Gradient of Predictive Degrees of Freedom with Respect to Fitting Weights**
(Section 4.2, `\label{eq: differential_dfR_wls_general}`, lines 458–464):
for any design matrix $X$, positive error-variance factors $\tau_i > 0$, symmetric out-of-sample
second-moment matrix $\Sigma$, and fitting weights $q$ with invertible $X^{\mathsf{T}} Q X$,
the Fréchet derivative of $q' \mapsto \mathrm{df}_{\mathrm{R}}(q') =
\mathrm{dfRWls}(X, q', \tau, 1/\tau, \Sigma)$ at $q$ is the inner product with
`dfRWlsWeightGrad X q τ R`, where $R = \Sigma - \frac{\zeta_\tau}{n} X^{\mathsf{T}} T^{-1} X$. -/
theorem hasFDerivAt_dfRWls_optimal_eval [DecidableEq ι] (X : Matrix ι κ ℝ)
    {q : ι → ℝ} (hG : IsUnit (wlsGram X q).det) {τ : ι → ℝ} (hτ : ∀ i, 0 < τ i)
    {SigmaMat : Matrix κ κ ℝ} (hSigma : SigmaMat.IsSymm) :
    let R : Matrix κ κ ℝ :=
      SigmaMat - (harmonicMean τ / (Fintype.card ι : ℝ)) •
        (Xᵀ * Matrix.diagonal (fun i ↦ (τ i)⁻¹) * X)
    HasFDerivAt (fun q' : ι → ℝ ↦ dfRWls X q' τ (fun i ↦ (τ i)⁻¹) SigmaMat)
      (dotProductCLM (dfRWlsWeightGrad X q τ R)) q := by
  intro R
  have hR : R.IsSymm := by
    have hgram_sym : (Xᵀ * Matrix.diagonal (fun i ↦ (τ i)⁻¹) * X).IsSymm := by
      rw [ ← wlsGram_def]
      exact wlsGram_isSymm X _
    rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul, hSigma.eq, hgram_sym.eq]
  have hmat := hasFDerivAt_dfRMatObjective_diagonal_of_isSymm X τ hR hG
  have hopen : IsOpen {q' : ι → ℝ | IsUnit (wlsGram X q').det} := by
    have hcont : Continuous (fun q' : ι → ℝ ↦ (wlsGram X q').det) := by
      have hgram_cont : Continuous (fun q' : ι → ℝ ↦ wlsGram X q') := by
        simp_rw [wlsGram_def]
        exact (matLeftRightCLM Xᵀ X).continuous.comp matDiagonalCLM.continuous
      exact hgram_cont.matrix_det
    have hset : {q' : ι → ℝ | IsUnit (wlsGram X q').det} =
        (fun q' : ι → ℝ ↦ (wlsGram X q').det) ⁻¹' {(0 : ℝ)}ᶜ := by
      ext q'
      exact isUnit_iff_ne_zero
    rw [hset]
    exact isClosed_singleton.isOpen_compl.preimage hcont
  have hev : (fun q' : ι → ℝ ↦ dfRMatObjective X τ R (Matrix.diagonal q')) =ᶠ[nhds q]
      (fun q' : ι → ℝ ↦ dfRWls X q' τ (fun i ↦ (τ i)⁻¹) SigmaMat) := by
    filter_upwards [hopen.mem_nhds hG] with q' hGq'
    exact dfRMatObjective_diagonal_eq_dfRWls hGq' hτ SigmaMat
  exact hmat.congr_of_eventuallyEq hev.symm

/-- Explicit evaluation of `fderiv` for $q' \mapsto \mathrm{df}_{\mathrm{R}}(q')$ in direction
$\mathrm{d}q$. -/
theorem fderiv_dfRWls_optimal_eval_apply [DecidableEq ι] (X : Matrix ι κ ℝ)
    {q : ι → ℝ} (hG : IsUnit (wlsGram X q).det) {τ : ι → ℝ} (hτ : ∀ i, 0 < τ i)
    {SigmaMat : Matrix κ κ ℝ} (hSigma : SigmaMat.IsSymm) (dq : ι → ℝ) :
    let R : Matrix κ κ ℝ :=
      SigmaMat - (harmonicMean τ / (Fintype.card ι : ℝ)) •
        (Xᵀ * Matrix.diagonal (fun i ↦ (τ i)⁻¹) * X)
    fderiv ℝ (fun q' : ι → ℝ ↦ dfRWls X q' τ (fun i ↦ (τ i)⁻¹) SigmaMat) q dq =
      dfRWlsWeightGrad X q τ R ⬝ᵥ dq := by
  intro R
  rw [(hasFDerivAt_dfRWls_optimal_eval X hG hτ hSigma).fderiv]
  rfl

/-- **Coordinate partial derivative (`HasDerivAt`) of $\mathrm{df}_{\mathrm{R}}(q)$** with respect
to $q_i$ (`\label{eq: differential_dfR_wls_general}`). -/
theorem hasDerivAt_dfRWls_optimal_eval_coord [DecidableEq ι] (X : Matrix ι κ ℝ)
    {q : ι → ℝ} (hG : IsUnit (wlsGram X q).det) {τ : ι → ℝ} (hτ : ∀ i, 0 < τ i)
    {SigmaMat : Matrix κ κ ℝ} (hSigma : SigmaMat.IsSymm) (i : ι) :
    let R : Matrix κ κ ℝ :=
      SigmaMat - (harmonicMean τ / (Fintype.card ι : ℝ)) •
        (Xᵀ * Matrix.diagonal (fun k ↦ (τ k)⁻¹) * X)
    HasDerivAt (fun t : ℝ ↦ dfRWls X (Function.update q i t) τ (fun k ↦ (τ k)⁻¹) SigmaMat)
      (dfRWlsWeightGrad X q τ R i) (q i) := by
  intro R
  have hfd := hasFDerivAt_dfRWls_optimal_eval X hG hτ hSigma
  have hupd : HasDerivAt (Function.update q i) (Pi.single i (1 : ℝ)) (q i) :=
    hasDerivAt_update q i (q i)
  have hfd_at : HasFDerivAt (fun q' : ι → ℝ ↦ dfRWls X q' τ (fun k ↦ (τ k)⁻¹) SigmaMat)
      (dotProductCLM (dfRWlsWeightGrad X q τ R)) (Function.update q i (q i)) := by
    rwa [Function.update_eq_self]
  have hcomp := hfd_at.comp_hasDerivAt (q i) hupd
  refine hcomp.congr_deriv ?_
  simp [dotProductCLM_apply]

/-- **Coordinate partial derivative (`deriv`) of $\mathrm{df}_{\mathrm{R}}(q)$** with respect to
$q_i$ (`\label{eq: differential_dfR_wls_general}`). -/
theorem deriv_dfRWls_optimal_eval_coord [DecidableEq ι] (X : Matrix ι κ ℝ)
    {q : ι → ℝ} (hG : IsUnit (wlsGram X q).det) {τ : ι → ℝ} (hτ : ∀ i, 0 < τ i)
    {SigmaMat : Matrix κ κ ℝ} (hSigma : SigmaMat.IsSymm) (i : ι) :
    let R : Matrix κ κ ℝ :=
      SigmaMat - (harmonicMean τ / (Fintype.card ι : ℝ)) •
        (Xᵀ * Matrix.diagonal (fun k ↦ (τ k)⁻¹) * X)
    deriv (fun t : ℝ ↦ dfRWls X (Function.update q i t) τ (fun k ↦ (τ k)⁻¹) SigmaMat) (q i) =
      dfRWlsWeightGrad X q τ R i :=
  (hasDerivAt_dfRWls_optimal_eval_coord X hG hτ hSigma i).deriv

/-- **Euclidean gradient (`HasGradientAt`) of $\mathrm{df}_{\mathrm{R}}$ on
`EuclideanSpace ℝ ι`** (`\label{eq: differential_dfR_wls_general}`). -/
theorem hasGradientAt_dfRWls_optimal_eval [DecidableEq ι] (X : Matrix ι κ ℝ)
    {q : EuclideanSpace ℝ ι} (hG : IsUnit (wlsGram X q.ofLp).det)
    {τ : ι → ℝ} (hτ : ∀ i, 0 < τ i) {SigmaMat : Matrix κ κ ℝ} (hSigma : SigmaMat.IsSymm) :
    let R : Matrix κ κ ℝ :=
      SigmaMat - (harmonicMean τ / (Fintype.card ι : ℝ)) •
        (Xᵀ * Matrix.diagonal (fun i ↦ (τ i)⁻¹) * X)
    HasGradientAt
      (fun q' : EuclideanSpace ℝ ι ↦ dfRWls X q'.ofLp τ (fun i ↦ (τ i)⁻¹) SigmaMat)
      (WithLp.toLp 2 (dfRWlsWeightGrad X q.ofLp τ R)) q := by
  intro R
  rw [hasGradientAt_iff_hasFDerivAt]
  have hfd := (hasFDerivAt_dfRWls_optimal_eval X hG hτ hSigma).comp q
    (EuclideanSpace.equiv ι ℝ).toContinuousLinearMap.hasFDerivAt
  refine hfd.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    EuclideanSpace.equiv, PiLp.continuousLinearEquiv_apply, dotProductCLM_apply,
    InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- **Euclidean `gradient` ($\nabla$) of $\mathrm{df}_{\mathrm{R}}$ on `EuclideanSpace ℝ ι`**
(`\label{eq: differential_dfR_wls_general}`). -/
theorem gradient_dfRWls_optimal_eval [DecidableEq ι] (X : Matrix ι κ ℝ)
    {q : EuclideanSpace ℝ ι} (hG : IsUnit (wlsGram X q.ofLp).det)
    {τ : ι → ℝ} (hτ : ∀ i, 0 < τ i) {SigmaMat : Matrix κ κ ℝ} (hSigma : SigmaMat.IsSymm) :
    let R : Matrix κ κ ℝ :=
      SigmaMat - (harmonicMean τ / (Fintype.card ι : ℝ)) •
        (Xᵀ * Matrix.diagonal (fun i ↦ (τ i)⁻¹) * X)
    gradient
      (fun q' : EuclideanSpace ℝ ι ↦ dfRWls X q'.ofLp τ (fun i ↦ (τ i)⁻¹) SigmaMat) q =
      WithLp.toLp 2 (dfRWlsWeightGrad X q.ofLp τ R) :=
  (hasGradientAt_dfRWls_optimal_eval X hG hτ hSigma).gradient

end MatrixDerivs

end MatrixCalculus

/-! ### Stationary Point at Optimal Weights $q = c/\tau$ and Weight-Path Flatness -/

section StationaryOptimalWeights

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- **Residual-design annihilation at optimal weights** (Section 4.2, line 466):
when $q_i = c / \tau_i$ ($\tau_i > 0$) and $X^{\mathsf{T}} Q X$ is invertible,
$(I_n - H) T Q X = c (I_n - H) X = 0$. -/
theorem one_sub_wlsHatMatrix_mul_optimal_smul_eq_zero {X : Matrix ι κ ℝ} {τ : ι → ℝ}
    (hτ : ∀ i, 0 < τ i) (c : ℝ)
    (hG : IsUnit (wlsGram X (fun i ↦ c * (τ i)⁻¹)).det) :
    let q : ι → ℝ := fun i ↦ c * (τ i)⁻¹
    (1 - wlsHatMatrix X q) * Matrix.diagonal τ * Matrix.diagonal q * X = 0 := by
  intro q
  have hTQ : Matrix.diagonal τ * Matrix.diagonal q = c • (1 : Matrix ι ι ℝ) := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst h
      simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, q]
      have hti : τ i * (τ i)⁻¹ = 1 := mul_inv_cancel₀ (hτ i).ne'
      calc τ i * (c * (τ i)⁻¹) = c * (τ i * (τ i)⁻¹) := by ring
        _ = c * 1 := by rw [hti]
    · simp [h]
  calc (1 - wlsHatMatrix X q) * Matrix.diagonal τ * Matrix.diagonal q * X
      = (1 - wlsHatMatrix X q) * (Matrix.diagonal τ * Matrix.diagonal q) * X := by
        simp only [Matrix.mul_assoc]
    _ = c • ((1 - wlsHatMatrix X q) * X) := by
        rw [hTQ]
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    _ = c • (X - wlsHatMatrix X q * X) := by rw [Matrix.sub_mul, Matrix.one_mul]
    _ = 0 := by rw [wlsHatMatrix_mul_design hG, sub_self, smul_zero]

/-- Specialization of `one_sub_wlsHatMatrix_mul_optimal_smul_eq_zero` to $q = 1/\tau$:
$(I_n - H) T Q X = (I_n - H) X = 0$ (Section 4.2, line 466). -/
theorem one_sub_wlsHatMatrix_mul_optimal_eq_zero {X : Matrix ι κ ℝ} {τ : ι → ℝ}
    (hτ : ∀ i, 0 < τ i) (hG : IsUnit (wlsGram X (fun i ↦ (τ i)⁻¹)).det) :
    let q : ι → ℝ := fun i ↦ (τ i)⁻¹
    (1 - wlsHatMatrix X q) * Matrix.diagonal τ * Matrix.diagonal q * X = 0 := by
  have h1 : (fun i ↦ (τ i)⁻¹) = fun i ↦ 1 * (τ i)⁻¹ := by ext; ring
  rw [h1] at hG ⊢
  exact one_sub_wlsHatMatrix_mul_optimal_smul_eq_zero hτ 1 hG

/-- For any rescaled optimal weight vector $q_i = c / \tau_i$ and any matrix $R$,
`dfRWlsWeightGrad X q τ R = 0`. -/
theorem dfRWlsWeightGrad_optimal_smul_eq_zero {X : Matrix ι κ ℝ} {τ : ι → ℝ}
    (hτ : ∀ i, 0 < τ i) (c : ℝ)
    (hG : IsUnit (wlsGram X (fun i ↦ c * (τ i)⁻¹)).det) (R : Matrix κ κ ℝ) :
    dfRWlsWeightGrad X (fun i ↦ c * (τ i)⁻¹) τ R = 0 := by
  rw [dfRWlsWeightGrad_def, one_sub_wlsHatMatrix_mul_optimal_smul_eq_zero hτ c hG]
  simp

/-- **Vanishing gradient at optimal weights $q = 1/\tau$** (Section 4.2, line 466):
$(\partial \mathrm{df}_{\mathrm{R}} / \partial q)\big|_{q = 1/\tau} = 0$. -/
theorem dfRWlsWeightGrad_optimal_eq_zero {X : Matrix ι κ ℝ} {τ : ι → ℝ}
    (hτ : ∀ i, 0 < τ i) (hG : IsUnit (wlsGram X (fun i ↦ (τ i)⁻¹)).det) (R : Matrix κ κ ℝ) :
    dfRWlsWeightGrad X (fun i ↦ (τ i)⁻¹) τ R = 0 := by
  have h1 : (fun i ↦ (τ i)⁻¹) = fun i ↦ 1 * (τ i)⁻¹ := by ext; ring
  rw [h1] at hG ⊢
  exact dfRWlsWeightGrad_optimal_smul_eq_zero hτ 1 hG R

/-- **Stationary Fréchet derivative at optimal weights $q = 1/\tau$** (Section 4.2, line 466):
the Fréchet derivative of $q \mapsto \mathrm{df}_{\mathrm{R}}(q)$ at $q = 1/\tau$ is identically
zero. -/
theorem fderiv_dfRWls_optimal_eval_at_optimal (X : Matrix ι κ ℝ) {τ : ι → ℝ}
    (hτ : ∀ i, 0 < τ i) (hG : IsUnit (wlsGram X (fun i ↦ (τ i)⁻¹)).det)
    {SigmaMat : Matrix κ κ ℝ} (hSigma : SigmaMat.IsSymm) :
    fderiv ℝ (fun q' : ι → ℝ ↦ dfRWls X q' τ (fun i ↦ (τ i)⁻¹) SigmaMat)
      (fun i ↦ (τ i)⁻¹) = 0 := by
  ext dq
  rw [fderiv_dfRWls_optimal_eval_apply X hG hτ hSigma dq,
    dfRWlsWeightGrad_optimal_eq_zero hτ hG]
  simp

/-- **Flatness along the interpolation path $q(\alpha; \tau)$ at $\alpha = 0$**
(Section 4.2, Equation (4.6) / `\label{eq: q_alpha}`):
along $q_i(\alpha) = (\alpha + (1 - \alpha) \tau_i)^{-1}$, the derivative of
$\alpha \mapsto \mathrm{df}_{\mathrm{R}}(q(\alpha))$ at $\alpha = 0$ equals $0$. -/
theorem hasDerivAt_dfRWls_wlsWeightPath_zero (X : Matrix ι κ ℝ) {τ : ι → ℝ}
    (hτ : ∀ i, 0 < τ i) (hG : IsUnit (wlsGram X (fun i ↦ (τ i)⁻¹)).det)
    {SigmaMat : Matrix κ κ ℝ} (hSigma : SigmaMat.IsSymm) :
    HasDerivAt
      (fun α : ℝ ↦ dfRWls X (fun i ↦ wlsWeightPath α (τ i)) τ (fun i ↦ (τ i)⁻¹) SigmaMat)
      0 0 := by
  have hpath_coord : ∀ i : ι,
      HasDerivAt (fun α : ℝ ↦ wlsWeightPath α (τ i)) (-(1 - τ i) / (τ i) ^ 2) 0 := by
    intro i
    simp_rw [wlsWeightPath_def]
    have hinner : HasDerivAt (fun α : ℝ ↦ α + (1 - α) * τ i) (1 - τ i) 0 := by
      have h1 : HasDerivAt (fun α : ℝ ↦ 1 - α) (0 - 1) 0 :=
        (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (0 : ℝ))
      have h2 : HasDerivAt (fun α : ℝ ↦ α + (1 - α) * τ i) (1 + (0 - 1) * τ i) 0 :=
        (hasDerivAt_id (0 : ℝ)).add (h1.mul_const (τ i))
      exact h2.congr_deriv (by ring)
    have hval : (0 : ℝ) + (1 - 0) * τ i ≠ 0 := by simp [(hτ i).ne']
    exact (hinner.inv hval).congr_deriv (by simp)
  have hpath : HasDerivAt (fun α : ℝ ↦ fun i ↦ wlsWeightPath α (τ i))
      (fun i ↦ -(1 - τ i) / (τ i) ^ 2) 0 :=
    hasDerivAt_pi.mpr hpath_coord
  have hpath0 : (fun i : ι ↦ wlsWeightPath 0 (τ i)) = fun i ↦ (τ i)⁻¹ := by
    ext i
    exact wlsWeightPath_zero (τ i)
  have hfd : HasFDerivAt
      (fun q' : ι → ℝ ↦ dfRWls X q' τ (fun i ↦ (τ i)⁻¹) SigmaMat)
      (dotProductCLM (dfRWlsWeightGrad X (fun i ↦ wlsWeightPath 0 (τ i)) τ
        (SigmaMat - (harmonicMean τ / (Fintype.card ι : ℝ)) •
          (Xᵀ * Matrix.diagonal (fun i ↦ (τ i)⁻¹) * X))))
      (fun i ↦ wlsWeightPath 0 (τ i)) := by
    rw [hpath0]
    exact hasFDerivAt_dfRWls_optimal_eval X hG hτ hSigma
  have hcomp := hfd.comp_hasDerivAt 0 hpath
  refine (hcomp.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun α ↦ rfl)
  rw [hpath0]
  simp [dfRWlsWeightGrad_optimal_eq_zero hτ hG]

/-- `deriv` form of `hasDerivAt_dfRWls_wlsWeightPath_zero`:
$\frac{\mathrm{d}}{\mathrm{d}\alpha} \mathrm{df}_{\mathrm{R}}(q(\alpha))\big|_{\alpha = 0} = 0$. -/
theorem deriv_dfRWls_wlsWeightPath_zero (X : Matrix ι κ ℝ) {τ : ι → ℝ}
    (hτ : ∀ i, 0 < τ i) (hG : IsUnit (wlsGram X (fun i ↦ (τ i)⁻¹)).det)
    {SigmaMat : Matrix κ κ ℝ} (hSigma : SigmaMat.IsSymm) :
    deriv (fun α : ℝ ↦ dfRWls X (fun i ↦ wlsWeightPath α (τ i)) τ (fun i ↦ (τ i)⁻¹) SigmaMat)
      0 = 0 :=
  (hasDerivAt_dfRWls_wlsWeightPath_zero X hτ hG hSigma).deriv

end StationaryOptimalWeights

/-! ### Concrete Intended-Domain Non-Vacuity Witness ($n = 3, p = 2$) -/

section NonVacuityWitness

/-- **Intended-domain non-vacuity witness for Section 4.2**:
On a concrete heteroscedastic regression design with $n = 3$ observations and $p = 2$ predictors,
$$X = \begin{pmatrix} 1 & 0 \\ 0 & 1 \\ 1 & 1 \end{pmatrix}, \qquad
  \tau = \left(\frac{1}{2},\, 1,\, \frac{3}{2}\right), \qquad
  \Sigma = I_2,$$
we have simultaneously:
1. $X$ has full column rank (`Function.Injective X.mulVec`);
2. $\tau_i > 0$ is strictly heteroscedastic with normalization $\bar{\tau} = 1$;
3. both the optimal-weight Gram matrix $X^{\mathsf{T}} T^{-1} X$ ($q_{\mathrm{opt}} = 1/\tau$) and
   the equal-weight OLS Gram matrix $X^{\mathsf{T}} X$ ($q_{\mathrm{ols}} = 1$) are invertible;
4. $\Sigma$ is symmetric and positive definite;
5. the gradient `dfRWlsWeightGrad` vanishes identically at $q_{\mathrm{opt}} = 1/\tau$, whereas at
   misspecified equal weights $q_{\mathrm{ols}} = 1$ the gradient is **nonzero**! -/
theorem weightGradient_nonvacuity_witness :
    let X : Matrix (Fin 3) (Fin 2) ℝ :=
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => 1
        | 0, 1 => 0
        | 1, 0 => 0
        | 1, 1 => 1
        | 2, 0 => 1
        | 2, 1 => 1
    let τ : Fin 3 → ℝ := ![1 / 2, 1, 3 / 2]
    let qOpt : Fin 3 → ℝ := fun i ↦ (τ i)⁻¹
    let qOls : Fin 3 → ℝ := fun _ ↦ 1
    let SigmaMat : Matrix (Fin 2) (Fin 2) ℝ := 1
    let R : Matrix (Fin 2) (Fin 2) ℝ :=
      SigmaMat - (harmonicMean τ / (Fintype.card (Fin 3) : ℝ)) •
        (Xᵀ * Matrix.diagonal qOpt * X)
    Function.Injective X.mulVec ∧
      (∀ i, 0 < τ i) ∧
      meanVal τ = 1 ∧
      IsUnit (wlsGram X qOpt).det ∧
      IsUnit (wlsGram X qOls).det ∧
      SigmaMat.IsSymm ∧
      SigmaMat.PosDef ∧
      dfRWlsWeightGrad X qOpt τ R = 0 ∧
      dfRWlsWeightGrad X qOls τ R ≠ 0 := by
  intro X τ qOpt qOls SigmaMat R
  have hX : Function.Injective X.mulVec := by
    intro u v huv
    have h0 := congr_fun huv 0
    have h1 := congr_fun huv 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, X, Matrix.of_apply] at h0 h1
    ext j
    fin_cases j
    · change u 0 = v 0; linarith
    · change u 1 = v 1; linarith
  have hτ : ∀ i : Fin 3, 0 < τ i := by
    intro i
    fin_cases i <;> simp [τ]
  have hmean : meanVal τ = 1 := by
    simp only [meanVal_def, Fin.sum_univ_three, Fintype.card_fin, τ]
    norm_num
  have hqOpt_pos : ∀ i : Fin 3, 0 < qOpt i := fun i ↦ inv_pos.mpr (hτ i)
  have hqOls_pos : ∀ i : Fin 3, 0 < qOls i := fun _ ↦ one_pos
  have hG_opt : IsUnit (wlsGram X qOpt).det := isUnit_det_wlsGram_of_injective hX hqOpt_pos
  have hG_ols : IsUnit (wlsGram X qOls).det := isUnit_det_wlsGram_of_injective hX hqOls_pos
  have hSigma_sym : SigmaMat.IsSymm := Matrix.isSymm_one
  have hSigma_pd : SigmaMat.PosDef := by
    dsimp only [SigmaMat]
    have hp := wlsGram_posDef_of_injective (X := (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (fun u v huv ↦ by simpa using huv) (q := fun _ ↦ (1 : ℝ)) (fun _ ↦ one_pos)
    simpa only [wlsGram_def, Matrix.transpose_one, Matrix.diagonal_one, Matrix.mul_one] using hp
  have hgrad_opt : dfRWlsWeightGrad X qOpt τ R = 0 :=
    dfRWlsWeightGrad_optimal_eq_zero hτ hG_opt R
  have hgrad_ols_ne : dfRWlsWeightGrad X qOls τ R ≠ 0 := by
    have hG_ols_val : wlsGram X qOls =
        Matrix.of (fun i j : Fin 2 ↦ if i = j then (2 : ℝ) else 1) := by
      ext i j
      rw [wlsGram_def]
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three, X, qOls, Function.swap] <;> norm_num
    have hG_ols_inv : (wlsGram X qOls)⁻¹ =
        Matrix.of (fun i j : Fin 2 ↦ if i = j then (2 / 3 : ℝ) else -1 / 3) := by
      apply Matrix.inv_eq_right_inv
      rw [hG_ols_val]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    have hhm : harmonicMean τ = 9 / 11 := by
      rw [harmonicMean_def]
      simp only [Fin.sum_univ_three, Fintype.card_fin, τ]
      norm_num
    have hR_val : R = Matrix.of (fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => (3 / 11 : ℝ)
        | 0, 1 => -2 / 11
        | 1, 0 => -2 / 11
        | 1, 1 => 6 / 11) := by
      ext i j
      dsimp only [R, SigmaMat]
      rw [hhm]
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three, Fintype.card_fin, X, qOpt, τ,
          Function.swap] <;> norm_num
    have hcoord0 : dfRWlsWeightGrad X qOls τ R 0 = -4 / 33 := by
      rw [dfRWlsWeightGrad_apply]
      have hdiag1 : Matrix.diagonal qOls = 1 := Matrix.diagonal_one
      have hXGinv : X * (wlsGram X qOls)⁻¹ =
          Matrix.of (fun (i : Fin 3) (k : Fin 2) ↦
            match i, k with
            | 0, 0 => (2 / 3 : ℝ) | 0, 1 => -1 / 3
            | 1, 0 => -1 / 3 | 1, 1 => 2 / 3
            | 2, 0 => 1 / 3 | 2, 1 => 1 / 3) := by
        rw [hG_ols_inv]
        ext i k
        fin_cases i <;> fin_cases k <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, X] <;> norm_num
      have hH_val : wlsHatMatrix X qOls =
          Matrix.of (fun (i : Fin 3) (j : Fin 3) ↦
            match i, j with
            | 0, 0 => (2 / 3 : ℝ) | 0, 1 => -1 / 3 | 0, 2 => 1 / 3
            | 1, 0 => -1 / 3 | 1, 1 => 2 / 3 | 1, 2 => 1 / 3
            | 2, 0 => 1 / 3 | 2, 1 => 1 / 3 | 2, 2 => 2 / 3) := by
        rw [wlsHatMatrix_def, hXGinv, hdiag1, Matrix.mul_one]
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, X, Function.swap] <;> norm_num
      have hIH_T : (1 - wlsHatMatrix X qOls) * Matrix.diagonal τ =
          Matrix.of (fun (i : Fin 3) (j : Fin 3) ↦
            match i, j with
            | 0, 0 => (1 / 6 : ℝ) | 0, 1 => 1 / 3 | 0, 2 => -1 / 2
            | 1, 0 => 1 / 6 | 1, 1 => 1 / 3 | 1, 2 => -1 / 2
            | 2, 0 => -1 / 6 | 2, 1 => -1 / 3 | 2, 2 => 1 / 2) := by
        rw [hH_val]
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_diagonal, τ] <;> norm_num
      have hL_val : (1 - wlsHatMatrix X qOls) * Matrix.diagonal τ * Matrix.diagonal qOls * X =
          Matrix.of (fun (i : Fin 3) (k : Fin 2) ↦
            match i, k with
            | 0, 0 => (-1 / 3 : ℝ) | 0, 1 => -1 / 6
            | 1, 0 => -1 / 3 | 1, 1 => -1 / 6
            | 2, 0 => 1 / 3 | 2, 1 => 1 / 6) := by
        rw [hIH_T, hdiag1, Matrix.mul_one]
        ext i k
        fin_cases i <;> fin_cases k <;>
          simp [Matrix.mul_apply, Fin.sum_univ_three, X] <;> norm_num
      have hM1 : (wlsGram X qOls)⁻¹ * R =
          Matrix.of (fun (a : Fin 2) (b : Fin 2) ↦
            match a, b with
            | 0, 0 => (8 / 33 : ℝ) | 0, 1 => -10 / 33
            | 1, 0 => -7 / 33 | 1, 1 => 14 / 33) := by
        rw [hG_ols_inv, hR_val]
        ext a b
        fin_cases a <;> fin_cases b <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
      have hM_val : (wlsGram X qOls)⁻¹ * R * (wlsGram X qOls)⁻¹ =
          Matrix.of (fun (a : Fin 2) (b : Fin 2) ↦
            match a, b with
            | 0, 0 => (26 / 99 : ℝ) | 0, 1 => -28 / 99
            | 1, 0 => -28 / 99 | 1, 1 => 35 / 99) := by
        rw [hM1, hG_ols_inv]
        ext a b
        fin_cases a <;> fin_cases b <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
      have hassoc : (1 - wlsHatMatrix X qOls) * Matrix.diagonal τ * Matrix.diagonal qOls * X *
          (wlsGram X qOls)⁻¹ * R * (wlsGram X qOls)⁻¹ * Xᵀ =
          ((1 - wlsHatMatrix X qOls) * Matrix.diagonal τ * Matrix.diagonal qOls * X) *
            ((wlsGram X qOls)⁻¹ * R * (wlsGram X qOls)⁻¹) * Xᵀ := by
        simp only [Matrix.mul_assoc]
      rw [hassoc, hL_val, hM_val]
      simp [Matrix.mul_apply, Fin.sum_univ_two, Fintype.card_fin, X, Function.swap]
      norm_num
    intro hzero
    have h0 := congr_fun hzero 0
    simp only [Pi.zero_apply] at h0
    linarith [hcoord0, h0]
  exact ⟨hX, hτ, hmean, hG_opt, hG_ols, hSigma_sym, hSigma_pd, hgrad_opt, hgrad_ols_ne⟩

end NonVacuityWitness

end Papers.arxiv_2204_07021
