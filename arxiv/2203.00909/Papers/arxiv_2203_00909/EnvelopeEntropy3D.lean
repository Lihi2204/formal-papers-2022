module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanyan Wang, Wanchun Liu, Xiangyun Zhou,
   "Splitting Receiver with Joint Envelope and Coherent Detection", arXiv:2203.00909 (v1),
   https://arxiv.org/abs/2203.00909. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2203_00909.SignalModel

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Uniform 3D Conditional Differential Entropy Limit for the Splitting Receiver

This module proves the uniform high-SNR conditional differential entropy limit for the joint
3D output $(\tilde{Y}_1, Y_2)$ given $\tilde{X} = x$ as the signal radius
$r = \sqrt{P}\|\tilde{h}\|\|\tilde{x}\| \to \infty$, uniformly over the power-splitting ratio
$\rho \in [0, 1]$, together with the exact closed-form limiting Gaussian differential entropy and
a uniform lower bound used in the asymptotic mutual information analysis of Yanyan Wang, Wanchun
Liu, and Xiangyun Zhou, *"Splitting Receiver with Joint Envelope and Coherent Detection"*
(`arXiv:2203.00909v1`).

All proofs in this module depend only on standard Lean axioms.

## Main declarations

- `Papers.arxiv_2203_00909.jointCondDensity3D`,
  `Papers.arxiv_2203_00909.jointCondEntropy3D`,
  `Papers.arxiv_2203_00909.limJointCondDensity3D`,
  `Papers.arxiv_2203_00909.limCondEntropy3D`,
  `Papers.arxiv_2203_00909.bivariateGaussian13`
- `Papers.arxiv_2203_00909.jointCondDensity3D_pos`,
  `Papers.arxiv_2203_00909.jointCondDensity3D_le`,
  `Papers.arxiv_2203_00909.integral_jointCondDensity3D_eq_one`
- `Papers.arxiv_2203_00909.exists_jointCondDensity3D_le_exp`,
  `Papers.arxiv_2203_00909.exists_abs_log_jointCondDensity3D_le`
- `Papers.arxiv_2203_00909.integrable_jointCondDensity3D_mul_log`,
  `Papers.arxiv_2203_00909.exists_abs_jointCondEntropy3D_le`,
  `Papers.arxiv_2203_00909.log_le_jointCondEntropy3D`
- `Papers.arxiv_2203_00909.limJointCondDensity3D_eq_mul_bivariateGaussian13`,
  `Papers.arxiv_2203_00909.neg_integral_limJointCondDensity3D_mul_log`
- `Papers.arxiv_2203_00909.uniform_tendsto_jointCondEntropy3D`
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2203_00909

/-! ### 1. Public Definitions -/

/-- Exact 3D conditional output density $f_{\tilde{Y}_1, Y_2 \mid \tilde{X}}(u_1, u_2, u_3)$ in
shifted coordinates where the transmitted signal has radius $r \ge 0$, antenna noise has total
complex variance $v_A$, coherent-detection noise has total complex variance $v_c$, and rectifier
noise has real variance $v_r$. -/
noncomputable def jointCondDensity3D (ρ v_A v_c v_r r : ℝ) (u : ℝ × ℝ × ℝ) : ℝ :=
  ∫ w : ℝ × ℝ,
    gaussianPDFReal 0 (v_A / 2).toNNReal w.1 * gaussianPDFReal 0 (v_A / 2).toNNReal w.2 *
      (gaussianPDFReal (Real.sqrt ρ * w.1) (v_c / 2).toNNReal u.1 *
        gaussianPDFReal (Real.sqrt ρ * w.2) (v_c / 2).toNNReal u.2.1 *
        gaussianPDFReal
          (Real.sqrt (1 - ρ) * (Real.sqrt ((r + w.1) ^ 2 + w.2 ^ 2) - r))
          v_r.toNNReal u.2.2)

/-- Definitional unfolding of `jointCondDensity3D`. -/
theorem jointCondDensity3D_def (ρ v_A v_c v_r r : ℝ) (u : ℝ × ℝ × ℝ) :
    jointCondDensity3D ρ v_A v_c v_r r u =
      ∫ w : ℝ × ℝ,
        gaussianPDFReal 0 (v_A / 2).toNNReal w.1 * gaussianPDFReal 0 (v_A / 2).toNNReal w.2 *
          (gaussianPDFReal (Real.sqrt ρ * w.1) (v_c / 2).toNNReal u.1 *
            gaussianPDFReal (Real.sqrt ρ * w.2) (v_c / 2).toNNReal u.2.1 *
            gaussianPDFReal
              (Real.sqrt (1 - ρ) * (Real.sqrt ((r + w.1) ^ 2 + w.2 ^ 2) - r))
              v_r.toNNReal u.2.2) := by rfl

/-- Exact 3D conditional differential entropy (in nats)
$-\int_{\mathbb{R}^3} q_r(u) \log q_r(u)\,\mathrm{d}u$ for `jointCondDensity3D`. -/
noncomputable def jointCondEntropy3D (ρ v_A v_c v_r r : ℝ) : ℝ :=
  -∫ u : ℝ × ℝ × ℝ,
    jointCondDensity3D ρ v_A v_c v_r r u * Real.log (jointCondDensity3D ρ v_A v_c v_r r u)

/-- Definitional unfolding of `jointCondEntropy3D`. -/
theorem jointCondEntropy3D_def (ρ v_A v_c v_r r : ℝ) :
    jointCondEntropy3D ρ v_A v_c v_r r =
      -∫ u : ℝ × ℝ × ℝ,
        jointCondDensity3D ρ v_A v_c v_r r u *
          Real.log (jointCondDensity3D ρ v_A v_c v_r r u) := by rfl

/-- Limiting high-SNR 3D conditional output density obtained by linearizing
$\sqrt{(r + w_1)^2 + w_2^2} - r \to w_1$ as $r \to \infty$. -/
noncomputable def limJointCondDensity3D (ρ v_A v_c v_r : ℝ) (u : ℝ × ℝ × ℝ) : ℝ :=
  ∫ w : ℝ × ℝ,
    gaussianPDFReal 0 (v_A / 2).toNNReal w.1 * gaussianPDFReal 0 (v_A / 2).toNNReal w.2 *
      (gaussianPDFReal (Real.sqrt ρ * w.1) (v_c / 2).toNNReal u.1 *
        gaussianPDFReal (Real.sqrt ρ * w.2) (v_c / 2).toNNReal u.2.1 *
        gaussianPDFReal (Real.sqrt (1 - ρ) * w.1) v_r.toNNReal u.2.2)

/-- Definitional unfolding of `limJointCondDensity3D`. -/
theorem limJointCondDensity3D_def (ρ v_A v_c v_r : ℝ) (u : ℝ × ℝ × ℝ) :
    limJointCondDensity3D ρ v_A v_c v_r u =
      ∫ w : ℝ × ℝ,
        gaussianPDFReal 0 (v_A / 2).toNNReal w.1 * gaussianPDFReal 0 (v_A / 2).toNNReal w.2 *
          (gaussianPDFReal (Real.sqrt ρ * w.1) (v_c / 2).toNNReal u.1 *
            gaussianPDFReal (Real.sqrt ρ * w.2) (v_c / 2).toNNReal u.2.1 *
            gaussianPDFReal (Real.sqrt (1 - ρ) * w.1) v_r.toNNReal u.2.2) := by rfl

/-- Closed-form limiting 3D conditional differential entropy (in nats):
$\frac{1}{2}\log\bigl(\pi^3 e^3 (\rho v_A + v_c)
(2\rho v_A v_r + (1 - \rho) v_c v_A + 2 v_c v_r)\bigr)$. -/
noncomputable def limCondEntropy3D (ρ v_A v_c v_r : ℝ) : ℝ :=
  2⁻¹ * Real.log (Real.pi ^ 3 * Real.exp 3 * (ρ * v_A + v_c) *
    (2 * ρ * v_A * v_r + (1 - ρ) * v_c * v_A + 2 * v_c * v_r))

/-- Definitional unfolding of `limCondEntropy3D`. -/
theorem limCondEntropy3D_def (ρ v_A v_c v_r : ℝ) :
    limCondEntropy3D ρ v_A v_c v_r =
      2⁻¹ * Real.log (Real.pi ^ 3 * Real.exp 3 * (ρ * v_A + v_c) *
        (2 * ρ * v_A * v_r + (1 - ρ) * v_c * v_A + 2 * v_c * v_r)) := by rfl

/-- Closed-form bivariate Gaussian density on $(u_1, u_3)$ with covariance matrix
$\Sigma_{13} = \begin{pmatrix} (\rho v_A + v_c)/2 & \sqrt{\rho(1-\rho)}\,v_A/2 \\
\sqrt{\rho(1-\rho)}\,v_A/2 & (1-\rho)v_A/2 + v_r \end{pmatrix}$
and determinant $\Delta / 4$, where $\Delta = 2\rho v_A v_r + (1 - \rho) v_c v_A + 2 v_c v_r$. -/
noncomputable def bivariateGaussian13 (ρ v_A v_c v_r u₁ u₃ : ℝ) : ℝ :=
  let Δ := 2 * ρ * v_A * v_r + (1 - ρ) * v_c * v_A + 2 * v_c * v_r
  (Real.pi * Real.sqrt Δ)⁻¹ *
    Real.exp (-(((1 - ρ) * v_A + 2 * v_r) * u₁ ^ 2 -
      2 * Real.sqrt (ρ * (1 - ρ)) * v_A * u₁ * u₃ + (ρ * v_A + v_c) * u₃ ^ 2) / Δ)

/-- Definitional unfolding of `bivariateGaussian13`. -/
theorem bivariateGaussian13_def (ρ v_A v_c v_r u₁ u₃ : ℝ) :
    bivariateGaussian13 ρ v_A v_c v_r u₁ u₃ =
      let Δ := 2 * ρ * v_A * v_r + (1 - ρ) * v_c * v_A + 2 * v_c * v_r
      (Real.pi * Real.sqrt Δ)⁻¹ *
        Real.exp (-(((1 - ρ) * v_A + 2 * v_r) * u₁ ^ 2 -
          2 * Real.sqrt (ρ * (1 - ρ)) * v_A * u₁ * u₃ + (ρ * v_A + v_c) * u₃ ^ 2) / Δ) := by rfl

/-! ### 2. Private Gaussian & Smoothed-Density Helpers -/

private lemma toNNReal_half_ne_zero {v : ℝ} (hv : 0 < v) : (v / 2).toNNReal ≠ 0 :=
  (Real.toNNReal_pos.mpr (half_pos hv)).ne'

private lemma toNNReal_ne_zero {v : ℝ} (hv : 0 < v) : v.toNNReal ≠ 0 :=
  (Real.toNNReal_pos.mpr hv).ne'

private lemma gaussianPDFReal_apply (μ : ℝ) {v : ℝ} (hv : 0 < v) (x : ℝ) :
    gaussianPDFReal μ v.toNNReal x =
      (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(x - μ) ^ 2 / (2 * v)) := by
  rw [gaussianPDFReal_def, Real.coe_toNNReal v hv.le]

private lemma integrable_gaussianPDFReal' (μ : ℝ) {v : ℝ} (hv : 0 < v) :
    Integrable (gaussianPDFReal μ v.toNNReal) := by
  have h1 : Integrable (fun x : ℝ ↦ Real.exp (-(2 * v)⁻¹ * x ^ 2)) :=
    integrable_exp_neg_mul_sq (inv_pos.mpr (by positivity))
  refine ((h1.comp_sub_right μ).const_mul (Real.sqrt (2 * Real.pi * v))⁻¹).congr
    (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [gaussianPDFReal_apply μ hv x]
  congr 2; ring

private lemma gaussianPDFReal_le_inv_sqrt (μ : ℝ) {v : ℝ} (hv : 0 < v) (x : ℝ) :
    gaussianPDFReal μ v.toNNReal x ≤ (Real.sqrt (2 * Real.pi * v))⁻¹ := by
  rw [gaussianPDFReal_apply μ hv x]
  have hle : Real.exp (-(x - μ) ^ 2 / (2 * v)) ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  nlinarith [inv_nonneg.mpr (Real.sqrt_nonneg (2 * Real.pi * v))]

private lemma gaussianPDFReal_half_mul_le (μ₁ μ₂ : ℝ) {v_c : ℝ} (hc : 0 < v_c) (u₁ u₂ : ℝ) :
    gaussianPDFReal μ₁ (v_c / 2).toNNReal u₁ * gaussianPDFReal μ₂ (v_c / 2).toNNReal u₂ ≤
      (Real.pi * v_c)⁻¹ := by
  have hmul := mul_le_mul (gaussianPDFReal_le_inv_sqrt μ₁ (half_pos hc) u₁)
    (gaussianPDFReal_le_inv_sqrt μ₂ (half_pos hc) u₂) (gaussianPDFReal_nonneg _ _ _)
    (inv_nonneg.mpr (Real.sqrt_nonneg _))
  refine hmul.trans_eq ?_
  rw [show 2 * Real.pi * (v_c / 2) = Real.pi * v_c by ring, ← mul_inv,
    Real.mul_self_sqrt (mul_pos Real.pi_pos hc).le]

private lemma gaussianPDFReal_triple_le (μ₁ μ₂ μ₃ : ℝ) {v_c v_r : ℝ}
    (hc : 0 < v_c) (hr : 0 < v_r) (u : ℝ × ℝ × ℝ) :
    gaussianPDFReal μ₁ (v_c / 2).toNNReal u.1 * gaussianPDFReal μ₂ (v_c / 2).toNNReal u.2.1 *
      gaussianPDFReal μ₃ v_r.toNNReal u.2.2 ≤
      (Real.pi * v_c * Real.sqrt (2 * Real.pi * v_r))⁻¹ := by
  have hmul := mul_le_mul (gaussianPDFReal_half_mul_le μ₁ μ₂ hc u.1 u.2.1)
    (gaussianPDFReal_le_inv_sqrt μ₃ hr u.2.2) (gaussianPDFReal_nonneg _ _ _)
    (inv_nonneg.mpr (mul_pos Real.pi_pos hc).le)
  exact hmul.trans_eq (mul_inv _ _).symm

private lemma gaussianPDFReal_prod_eq {v : ℝ} (hv : 0 < v) (w : ℝ × ℝ) :
    gaussianPDFReal 0 (v / 2).toNNReal w.1 * gaussianPDFReal 0 (v / 2).toNNReal w.2 =
      (Real.pi * v)⁻¹ * Real.exp (-(w.1 ^ 2 + w.2 ^ 2) / v) := by
  rw [gaussianPDFReal_apply 0 (half_pos hv) w.1, gaussianPDFReal_apply 0 (half_pos hv) w.2,
    show 2 * Real.pi * (v / 2) = Real.pi * v by ring, show 2 * (v / 2) = v by ring]
  have hsq : (Real.sqrt (Real.pi * v))⁻¹ * (Real.sqrt (Real.pi * v))⁻¹ = (Real.pi * v)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (mul_pos Real.pi_pos hv).le]
  rw [show -(w.1 ^ 2 + w.2 ^ 2) / v = -(w.1 - 0) ^ 2 / v + -(w.2 - 0) ^ 2 / v by ring,
    Real.exp_add, ← hsq]; ring

private lemma gaussianPDFReal_triple_eq (μ₁ μ₂ μ₃ : ℝ) {v_c v_r : ℝ}
    (hc : 0 < v_c) (hr : 0 < v_r) (u : ℝ × ℝ × ℝ) :
    gaussianPDFReal μ₁ (v_c / 2).toNNReal u.1 * gaussianPDFReal μ₂ (v_c / 2).toNNReal u.2.1 *
      gaussianPDFReal μ₃ v_r.toNNReal u.2.2 =
      (Real.pi * v_c * Real.sqrt (2 * Real.pi * v_r))⁻¹ *
        Real.exp (-((u.1 - μ₁) ^ 2 / v_c + (u.2.1 - μ₂) ^ 2 / v_c +
          (u.2.2 - μ₃) ^ 2 / (2 * v_r))) := by
  rw [gaussianPDFReal_apply μ₁ (half_pos hc) u.1, gaussianPDFReal_apply μ₂ (half_pos hc) u.2.1,
    gaussianPDFReal_apply μ₃ hr u.2.2,
    show 2 * Real.pi * (v_c / 2) = Real.pi * v_c by ring, show 2 * (v_c / 2) = v_c by ring]
  have hsq : (Real.sqrt (Real.pi * v_c))⁻¹ * (Real.sqrt (Real.pi * v_c))⁻¹ = (Real.pi * v_c)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (mul_pos Real.pi_pos hc).le]
  rw [show -((u.1 - μ₁) ^ 2 / v_c + (u.2.1 - μ₂) ^ 2 / v_c + (u.2.2 - μ₃) ^ 2 / (2 * v_r)) =
      -(u.1 - μ₁) ^ 2 / v_c + -(u.2.1 - μ₂) ^ 2 / v_c + -(u.2.2 - μ₃) ^ 2 / (2 * v_r) by ring,
    Real.exp_add, Real.exp_add, mul_inv, ← hsq]; ring

private lemma integral_gaussianPDFReal_prod_eq_one {v : ℝ} (hv : 0 < v) :
    ∫ w : ℝ × ℝ,
      gaussianPDFReal 0 (v / 2).toNNReal w.1 * gaussianPDFReal 0 (v / 2).toNNReal w.2 = 1 := by
  rw [Measure.volume_eq_prod, integral_prod_mul,
    integral_gaussianPDFReal_eq_one 0 (toNNReal_half_ne_zero hv), mul_one]

private lemma integrable_gaussianPDFReal_prod {v : ℝ} (hv : 0 < v) :
    Integrable (fun w : ℝ × ℝ ↦
      gaussianPDFReal 0 (v / 2).toNNReal w.1 * gaussianPDFReal 0 (v / 2).toNNReal w.2) := by
  rw [Measure.volume_eq_prod]
  exact (integrable_gaussianPDFReal' 0 (half_pos hv)).mul_prod
    (integrable_gaussianPDFReal' 0 (half_pos hv))

private lemma continuous_gaussianPDFReal_comp {X : Type*} [TopologicalSpace X] {v : ℝ}
    (hv : 0 < v) {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ gaussianPDFReal (f x) v.toNNReal (g x)) := by
  have h : (fun x ↦ gaussianPDFReal (f x) v.toNNReal (g x)) =
      fun x ↦ (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(g x - f x) ^ 2 / (2 * v)) := by
    ext x; exact gaussianPDFReal_apply (f x) hv (g x)
  rw [h]; fun_prop

private noncomputable abbrev gauss2D (v : ℝ) (w : ℝ × ℝ) : ℝ :=
  gaussianPDFReal 0 (v / 2).toNNReal w.1 * gaussianPDFReal 0 (v / 2).toNNReal w.2

private noncomputable abbrev gauss3D (v_c v_r : ℝ) (m u : ℝ × ℝ × ℝ) : ℝ :=
  gaussianPDFReal m.1 (v_c / 2).toNNReal u.1 * gaussianPDFReal m.2.1 (v_c / 2).toNNReal u.2.1 *
    gaussianPDFReal m.2.2 v_r.toNNReal u.2.2

private noncomputable def smoothedDensity3D (v_A v_c v_r : ℝ)
    (s : ℝ × ℝ → ℝ × ℝ × ℝ) (u : ℝ × ℝ × ℝ) : ℝ :=
  ∫ w : ℝ × ℝ, gauss2D v_A w * gauss3D v_c v_r (s w) u

private noncomputable def exactSig (ρ r : ℝ) (w : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (Real.sqrt ρ * w.1, Real.sqrt ρ * w.2,
    Real.sqrt (1 - ρ) * (Real.sqrt ((r + w.1) ^ 2 + w.2 ^ 2) - r))

private noncomputable def limSig (ρ : ℝ) (w : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (Real.sqrt ρ * w.1, Real.sqrt ρ * w.2, Real.sqrt (1 - ρ) * w.1)

private lemma jointCondDensity3D_eq_smoothed (ρ v_A v_c v_r r : ℝ) (u : ℝ × ℝ × ℝ) :
    jointCondDensity3D ρ v_A v_c v_r r u = smoothedDensity3D v_A v_c v_r (exactSig ρ r) u := rfl

private lemma limJointCondDensity3D_eq_smoothed (ρ v_A v_c v_r : ℝ) (u : ℝ × ℝ × ℝ) :
    limJointCondDensity3D ρ v_A v_c v_r u = smoothedDensity3D v_A v_c v_r (limSig ρ) u := rfl

private lemma exactSig_continuous (ρ r : ℝ) : Continuous (exactSig ρ r) := by
  unfold exactSig; fun_prop

private lemma limSig_continuous (ρ : ℝ) : Continuous (limSig ρ) := by
  unfold limSig; fun_prop

private lemma gauss2D_nonneg (v : ℝ) (w : ℝ × ℝ) : 0 ≤ gauss2D v w :=
  mul_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _)

private lemma gauss3D_nonneg (v_c v_r : ℝ) (m u : ℝ × ℝ × ℝ) : 0 ≤ gauss3D v_c v_r m u :=
  mul_nonneg (mul_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _))
    (gaussianPDFReal_nonneg _ _ _)

private lemma integrable_smoothedDensity3D_integrand {v_A v_c v_r : ℝ}
    (hA : 0 < v_A) (hc : 0 < v_c) (hr : 0 < v_r)
    {s : ℝ × ℝ → ℝ × ℝ × ℝ} (hs : Continuous s) (u : ℝ × ℝ × ℝ) :
    Integrable (fun w : ℝ × ℝ ↦ gauss2D v_A w * gauss3D v_c v_r (s w) u) := by
  have hcont : Continuous (fun w : ℝ × ℝ ↦ gauss2D v_A w * gauss3D v_c v_r (s w) u) :=
    ((continuous_gaussianPDFReal_comp (half_pos hA) continuous_const continuous_fst).mul
      (continuous_gaussianPDFReal_comp (half_pos hA) continuous_const continuous_snd)).mul
    (((continuous_gaussianPDFReal_comp (half_pos hc) (continuous_fst.comp hs) continuous_const).mul
      (continuous_gaussianPDFReal_comp (half_pos hc) (continuous_fst.comp (continuous_snd.comp hs))
        continuous_const)).mul
      (continuous_gaussianPDFReal_comp hr (continuous_snd.comp (continuous_snd.comp hs))
        continuous_const))
  refine ((integrable_gaussianPDFReal_prod hA).const_mul
    (Real.pi * v_c * Real.sqrt (2 * Real.pi * v_r))⁻¹).mono' hcont.aestronglyMeasurable
    (ae_of_all _ fun w ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (gauss2D_nonneg v_A w) (gauss3D_nonneg v_c v_r (s w) u))]
  have hpA := gauss2D_nonneg v_A w
  nlinarith [gaussianPDFReal_triple_le (s w).1 (s w).2.1 (s w).2.2 hc hr u]

private lemma smoothedDensity3D_pos {v_A v_c v_r : ℝ}
    (hA : 0 < v_A) (hc : 0 < v_c) (hr : 0 < v_r)
    {s : ℝ × ℝ → ℝ × ℝ × ℝ} (hs : Continuous s) (u : ℝ × ℝ × ℝ) :
    0 < smoothedDensity3D v_A v_c v_r s u := by
  rw [smoothedDensity3D, integral_pos_iff_support_of_nonneg]
  · have hsupp : Function.support (fun w : ℝ × ℝ ↦
        gauss2D v_A w * gauss3D v_c v_r (s w) u) = Set.univ := by
      ext w
      simp only [Function.mem_support, Set.mem_univ, iff_true]
      exact (mul_pos
        (mul_pos (gaussianPDFReal_pos _ _ _ (toNNReal_half_ne_zero hA))
          (gaussianPDFReal_pos _ _ _ (toNNReal_half_ne_zero hA)))
        (mul_pos (mul_pos (gaussianPDFReal_pos _ _ _ (toNNReal_half_ne_zero hc))
            (gaussianPDFReal_pos _ _ _ (toNNReal_half_ne_zero hc)))
          (gaussianPDFReal_pos _ _ _ (toNNReal_ne_zero hr)))).ne'
    rw [hsupp]
    exact isOpen_univ.measure_pos volume Set.univ_nonempty
  · exact fun w ↦ mul_nonneg (gauss2D_nonneg v_A w) (gauss3D_nonneg v_c v_r (s w) u)
  · exact integrable_smoothedDensity3D_integrand hA hc hr hs u

private lemma smoothedDensity3D_le {v_A v_c v_r : ℝ}
    (hA : 0 < v_A) (hc : 0 < v_c) (hr : 0 < v_r)
    {s : ℝ × ℝ → ℝ × ℝ × ℝ} (hs : Continuous s) (u : ℝ × ℝ × ℝ) :
    smoothedDensity3D v_A v_c v_r s u ≤ (Real.pi * v_c * Real.sqrt (2 * Real.pi * v_r))⁻¹ := by
  rw [smoothedDensity3D]
  calc
    _ ≤ ∫ w : ℝ × ℝ, (Real.pi * v_c * Real.sqrt (2 * Real.pi * v_r))⁻¹ * gauss2D v_A w := by
      refine integral_mono (integrable_smoothedDensity3D_integrand hA hc hr hs u)
        ((integrable_gaussianPDFReal_prod hA).const_mul _) (fun w ↦ ?_)
      have hpA := gauss2D_nonneg v_A w
      nlinarith [gaussianPDFReal_triple_le (s w).1 (s w).2.1 (s w).2.2 hc hr u]
    _ = (Real.pi * v_c * Real.sqrt (2 * Real.pi * v_r))⁻¹ := by
      rw [integral_const_mul, integral_gaussianPDFReal_prod_eq_one hA, mul_one]

private lemma integrable_and_integral_smoothedDensity3D {v_A v_c v_r : ℝ}
    (hA : 0 < v_A) (hc : 0 < v_c) (hr : 0 < v_r)
    {s : ℝ × ℝ → ℝ × ℝ × ℝ} (hs : Continuous s) :
    Integrable (smoothedDensity3D v_A v_c v_r s) ∧
      ∫ u : ℝ × ℝ × ℝ, smoothedDensity3D v_A v_c v_r s u = 1 := by
  let F : (ℝ × ℝ) × (ℝ × ℝ × ℝ) → ℝ := fun p ↦ gauss2D v_A p.1 * gauss3D v_c v_r (s p.1) p.2
  have hF_cont : Continuous F :=
    ((continuous_gaussianPDFReal_comp (half_pos hA) continuous_const
        (continuous_fst.comp continuous_fst)).mul
      (continuous_gaussianPDFReal_comp (half_pos hA) continuous_const
        (continuous_snd.comp continuous_fst))).mul
    (((continuous_gaussianPDFReal_comp (half_pos hc)
        (continuous_fst.comp (hs.comp continuous_fst)) (continuous_fst.comp continuous_snd)).mul
      (continuous_gaussianPDFReal_comp (half_pos hc)
        (continuous_fst.comp (continuous_snd.comp (hs.comp continuous_fst)))
        (continuous_fst.comp (continuous_snd.comp continuous_snd)))).mul
      (continuous_gaussianPDFReal_comp hr
        (continuous_snd.comp (continuous_snd.comp (hs.comp continuous_fst)))
        (continuous_snd.comp (continuous_snd.comp continuous_snd))))
  have hinner_int : ∀ w : ℝ × ℝ, Integrable (fun u : ℝ × ℝ × ℝ ↦ F (w, u)) := fun w ↦ by
    have h23 : Integrable (fun v : ℝ × ℝ ↦
        gaussianPDFReal (s w).2.1 (v_c / 2).toNNReal v.1 *
          gaussianPDFReal (s w).2.2 v_r.toNNReal v.2) := by
      rw [Measure.volume_eq_prod]
      exact (integrable_gaussianPDFReal' _ (half_pos hc)).mul_prod
        (integrable_gaussianPDFReal' _ hr)
    have h123 : Integrable (fun u : ℝ × ℝ × ℝ ↦
        gaussianPDFReal (s w).1 (v_c / 2).toNNReal u.1 *
          (gaussianPDFReal (s w).2.1 (v_c / 2).toNNReal u.2.1 *
            gaussianPDFReal (s w).2.2 v_r.toNNReal u.2.2)) := by
      rw [Measure.volume_eq_prod]
      exact (integrable_gaussianPDFReal' _ (half_pos hc)).mul_prod h23
    exact (h123.const_mul (gauss2D v_A w)).congr (ae_of_all _ fun u ↦ by dsimp [F]; ring)
  have hinner_val : ∀ w : ℝ × ℝ, ∫ u : ℝ × ℝ × ℝ, F (w, u) = gauss2D v_A w := fun w ↦ by
    have hrew : (fun u : ℝ × ℝ × ℝ ↦ F (w, u)) = fun u ↦ gauss2D v_A w *
        (gaussianPDFReal (s w).1 (v_c / 2).toNNReal u.1 *
          (gaussianPDFReal (s w).2.1 (v_c / 2).toNNReal u.2.1 *
            gaussianPDFReal (s w).2.2 v_r.toNNReal u.2.2)) := by ext u; dsimp [F]; ring
    rw [hrew, integral_const_mul, Measure.volume_eq_prod,
      integral_prod_mul (f := gaussianPDFReal (s w).1 (v_c / 2).toNNReal)
        (g := fun v : ℝ × ℝ ↦ gaussianPDFReal (s w).2.1 (v_c / 2).toNNReal v.1 *
          gaussianPDFReal (s w).2.2 v_r.toNNReal v.2),
      Measure.volume_eq_prod, integral_prod_mul,
      integral_gaussianPDFReal_eq_one _ (toNNReal_half_ne_zero hc),
      integral_gaussianPDFReal_eq_one _ (toNNReal_half_ne_zero hc),
      integral_gaussianPDFReal_eq_one _ (toNNReal_ne_zero hr)]
    ring
  have hF_int : Integrable F (volume.prod volume) := by
    rw [integrable_prod_iff hF_cont.aestronglyMeasurable]
    refine ⟨ae_of_all _ hinner_int, ?_⟩
    have hnorm : (fun w : ℝ × ℝ ↦ ∫ u : ℝ × ℝ × ℝ, ‖F (w, u)‖) = gauss2D v_A := by
      ext w
      dsimp only [F]
      simp_rw [Real.norm_of_nonneg (mul_nonneg (gauss2D_nonneg v_A w) (gauss3D_nonneg v_c v_r _ _))]
      exact hinner_val w
    rw [hnorm]
    exact integrable_gaussianPDFReal_prod hA
  refine ⟨hF_int.integral_prod_right, ?_⟩
  change ∫ u : ℝ × ℝ × ℝ, (∫ w : ℝ × ℝ, F (w, u)) = 1
  rw [← integral_integral_swap hF_int]
  simp_rw [hinner_val]
  exact integral_gaussianPDFReal_prod_eq_one hA

private lemma young_sq_sub {t : ℝ} (ht : 0 < t) (a b : ℝ) :
    t / (1 + t) * a ^ 2 - t * b ^ 2 ≤ (a - b) ^ 2 := by
  have h1 : 0 < 1 + t := by linarith
  have h0 : 0 ≤ (a - (1 + t) * b) ^ 2 / (1 + t) := div_nonneg (sq_nonneg _) h1.le
  have heq : (a - b) ^ 2 - (t / (1 + t) * a ^ 2 - t * b ^ 2) =
      (a - (1 + t) * b) ^ 2 / (1 + t) := by field_simp; ring
  linarith

private lemma smoothedDensity3D_le_exp {v_A v_c v_r : ℝ}
    (hA : 0 < v_A) (hc : 0 < v_c) (hr : 0 < v_r)
    {s : ℝ × ℝ → ℝ × ℝ × ℝ} (hs : Continuous s)
    (hs_bd : ∀ w : ℝ × ℝ, (s w).1 ^ 2 + (s w).2.1 ^ 2 + (s w).2.2 ^ 2 ≤ w.1 ^ 2 + w.2 ^ 2)
    (u : ℝ × ℝ × ℝ) :
    smoothedDensity3D v_A v_c v_r s u ≤
      2 * (Real.pi * v_c * Real.sqrt (2 * Real.pi * v_r))⁻¹ *
        Real.exp (-(2 * (v_A + max (v_c / 2) v_r))⁻¹ * (u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2)) := by
  set vmax := max (v_c / 2) v_r
  have hvmax : 0 < vmax := lt_of_lt_of_le hr (le_max_right _ _)
  set C₀ := (Real.pi * v_c * Real.sqrt (2 * Real.pi * v_r))⁻¹
  have hC₀ : 0 < C₀ := inv_pos.mpr (by positivity)
  set c₁ := (2 * (v_A + vmax))⁻¹
  rw [smoothedDensity3D]
  have hpt : ∀ w : ℝ × ℝ, gauss2D v_A w * gauss3D v_c v_r (s w) u ≤
      (2 * C₀ * Real.exp (-c₁ * (u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2))) * gauss2D (2 * v_A) w := by
    intro w
    dsimp only [gauss2D, gauss3D]
    rw [gaussianPDFReal_prod_eq hA, gaussianPDFReal_triple_eq _ _ _ hc hr,
      gaussianPDFReal_prod_eq (by positivity : 0 < 2 * v_A)]
    have hdiv1 := div_le_div_of_nonneg_left (sq_nonneg (u.1 - (s w).1)) hc
      (by linarith [le_max_left (v_c / 2) v_r] : v_c ≤ 2 * vmax)
    have hdiv2 := div_le_div_of_nonneg_left (sq_nonneg (u.2.1 - (s w).2.1)) hc
      (by linarith [le_max_left (v_c / 2) v_r] : v_c ≤ 2 * vmax)
    have hdiv3 := div_le_div_of_nonneg_left (sq_nonneg (u.2.2 - (s w).2.2)) (by positivity)
      (by linarith [le_max_right (v_c / 2) v_r] : 2 * v_r ≤ 2 * vmax)
    have ht : 0 < vmax / v_A := div_pos hvmax hA
    have hsum : (vmax / v_A) / (1 + vmax / v_A) * (u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2) -
          (vmax / v_A) * (w.1 ^ 2 + w.2 ^ 2) ≤
        (u.1 - (s w).1) ^ 2 + (u.2.1 - (s w).2.1) ^ 2 + (u.2.2 - (s w).2.2) ^ 2 := by
      linarith [young_sq_sub ht u.1 (s w).1, young_sq_sub ht u.2.1 (s w).2.1,
        young_sq_sub ht u.2.2 (s w).2.2, mul_le_mul_of_nonneg_left (hs_bd w) ht.le]
    have halg : ((vmax / v_A) / (1 + vmax / v_A) * (u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2) -
          (vmax / v_A) * (w.1 ^ 2 + w.2 ^ 2)) / (2 * vmax) =
        c₁ * (u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2) - (w.1 ^ 2 + w.2 ^ 2) / (2 * v_A) := by
      have hAv : v_A + vmax ≠ 0 := by positivity
      dsimp only [c₁]; field_simp
    have hdiv_sum :
        ((u.1 - (s w).1) ^ 2 + (u.2.1 - (s w).2.1) ^ 2 + (u.2.2 - (s w).2.2) ^ 2) / (2 * vmax) ≤
        (u.1 - (s w).1) ^ 2 / v_c + (u.2.1 - (s w).2.1) ^ 2 / v_c +
          (u.2.2 - (s w).2.2) ^ 2 / (2 * v_r) := by rw [add_div, add_div]; linarith
    have hexp_le : -(w.1 ^ 2 + w.2 ^ 2) / v_A +
          -((u.1 - (s w).1) ^ 2 / v_c + (u.2.1 - (s w).2.1) ^ 2 / v_c +
            (u.2.2 - (s w).2.2) ^ 2 / (2 * v_r)) ≤
        -c₁ * (u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2) + -(w.1 ^ 2 + w.2 ^ 2) / (2 * v_A) := by
      have hstep := div_le_div_of_nonneg_right hsum (by positivity : (0 : ℝ) ≤ 2 * vmax)
      rw [halg] at hstep
      have hhalf : (w.1 ^ 2 + w.2 ^ 2) / v_A - (w.1 ^ 2 + w.2 ^ 2) / (2 * v_A) =
          (w.1 ^ 2 + w.2 ^ 2) / (2 * v_A) := by ring
      simp only [neg_div]; linarith
    have hcoeff : (Real.pi * v_A)⁻¹ * C₀ = 2 * C₀ * (Real.pi * (2 * v_A))⁻¹ := by field_simp
    calc
      (Real.pi * v_A)⁻¹ * _ * (C₀ * _) = (Real.pi * v_A)⁻¹ * C₀ *
          Real.exp (-(w.1 ^ 2 + w.2 ^ 2) / v_A +
            -((u.1 - (s w).1) ^ 2 / v_c + (u.2.1 - (s w).2.1) ^ 2 / v_c +
              (u.2.2 - (s w).2.2) ^ 2 / (2 * v_r))) := by rw [Real.exp_add]; ring
      _ ≤ (Real.pi * v_A)⁻¹ * C₀ * Real.exp (-c₁ * (u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2) +
            -(w.1 ^ 2 + w.2 ^ 2) / (2 * v_A)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity)
      _ = _ := by rw [Real.exp_add, hcoeff]; ring
  calc
    _ ≤ ∫ w : ℝ × ℝ, (2 * C₀ * Real.exp (-c₁ * (u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2))) *
          gauss2D (2 * v_A) w :=
        integral_mono (integrable_smoothedDensity3D_integrand hA hc hr hs u)
          ((integrable_gaussianPDFReal_prod (by positivity : 0 < 2 * v_A)).const_mul _) hpt
    _ = 2 * C₀ * Real.exp (-c₁ * (u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2)) := by
        rw [integral_const_mul, integral_gaussianPDFReal_prod_eq_one (by positivity), mul_one]

private lemma exp_le_smoothedDensity3D {v_A v_c v_r : ℝ}
    (hA : 0 < v_A) (hc : 0 < v_c) (hr : 0 < v_r)
    {s : ℝ × ℝ → ℝ × ℝ × ℝ} (hs : Continuous s)
    (hs_bd : ∀ w : ℝ × ℝ, (s w).1 ^ 2 + (s w).2.1 ^ 2 + (s w).2.2 ^ 2 ≤ w.1 ^ 2 + w.2 ^ 2)
    (u : ℝ × ℝ × ℝ) :
    let vmin := min (v_c / 2) v_r
    (Real.pi * v_c * Real.sqrt (2 * Real.pi * v_r))⁻¹ * (vmin / (v_A + vmin)) *
      Real.exp (-vmin⁻¹ * (u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2)) ≤
      smoothedDensity3D v_A v_c v_r s u := by
  intro vmin
  have hvmin : 0 < vmin := lt_min (half_pos hc) hr
  set C₀ := (Real.pi * v_c * Real.sqrt (2 * Real.pi * v_r))⁻¹
  have hC₀ : 0 < C₀ := inv_pos.mpr (by positivity)
  set veff := v_A * vmin / (v_A + vmin)
  have hveff : 0 < veff := by positivity
  rw [smoothedDensity3D]
  have hpt : ∀ w : ℝ × ℝ,
      (C₀ * (vmin / (v_A + vmin)) * Real.exp (-vmin⁻¹ * (u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2))) *
        gauss2D veff w ≤ gauss2D v_A w * gauss3D v_c v_r (s w) u := by
    intro w
    dsimp only [gauss2D, gauss3D]
    rw [gaussianPDFReal_prod_eq hveff, gaussianPDFReal_prod_eq hA,
      gaussianPDFReal_triple_eq _ _ _ hc hr]
    have hdiv1 := div_le_div_of_nonneg_left (sq_nonneg (u.1 - (s w).1)) (by positivity)
      (by linarith [min_le_left (v_c / 2) v_r] : 2 * vmin ≤ v_c)
    have hdiv2 := div_le_div_of_nonneg_left (sq_nonneg (u.2.1 - (s w).2.1)) (by positivity)
      (by linarith [min_le_left (v_c / 2) v_r] : 2 * vmin ≤ v_c)
    have hdiv3 := div_le_div_of_nonneg_left (sq_nonneg (u.2.2 - (s w).2.2)) (by positivity)
      (by linarith [min_le_right (v_c / 2) v_r] : 2 * vmin ≤ 2 * v_r)
    have hsq_sum : (u.1 - (s w).1) ^ 2 + (u.2.1 - (s w).2.1) ^ 2 + (u.2.2 - (s w).2.2) ^ 2 ≤
        2 * (u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2) + 2 * (w.1 ^ 2 + w.2 ^ 2) := by
      nlinarith [sq_nonneg (u.1 + (s w).1), sq_nonneg (u.2.1 + (s w).2.1),
        sq_nonneg (u.2.2 + (s w).2.2), hs_bd w]
    have hveff_inv : (w.1 ^ 2 + w.2 ^ 2) / veff =
        (w.1 ^ 2 + w.2 ^ 2) / v_A + (w.1 ^ 2 + w.2 ^ 2) / vmin := by
      have hAv : v_A + vmin ≠ 0 := by positivity
      dsimp only [veff]; field_simp; ring
    have hdiv_sum : (u.1 - (s w).1) ^ 2 / v_c + (u.2.1 - (s w).2.1) ^ 2 / v_c +
          (u.2.2 - (s w).2.2) ^ 2 / (2 * v_r) ≤
        ((u.1 - (s w).1) ^ 2 + (u.2.1 - (s w).2.1) ^ 2 + (u.2.2 - (s w).2.2) ^ 2) /
          (2 * vmin) := by rw [add_div, add_div]; linarith
    have hexp_le : -vmin⁻¹ * (u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2) + -(w.1 ^ 2 + w.2 ^ 2) / veff ≤
        -(w.1 ^ 2 + w.2 ^ 2) / v_A + -((u.1 - (s w).1) ^ 2 / v_c + (u.2.1 - (s w).2.1) ^ 2 / v_c +
            (u.2.2 - (s w).2.2) ^ 2 / (2 * v_r)) := by
      have hstep := div_le_div_of_nonneg_right hsq_sum (by positivity : (0 : ℝ) ≤ 2 * vmin)
      rw [show (2 * (u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2) + 2 * (w.1 ^ 2 + w.2 ^ 2)) / (2 * vmin) =
          vmin⁻¹ * (u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2) + (w.1 ^ 2 + w.2 ^ 2) / vmin by
            field_simp] at hstep
      simp only [neg_div]; linarith
    have hcoeff : C₀ * (vmin / (v_A + vmin)) * (Real.pi * veff)⁻¹ = (Real.pi * v_A)⁻¹ * C₀ := by
      have hAv : v_A + vmin ≠ 0 := by positivity
      dsimp only [veff]; field_simp
    calc
      C₀ * (vmin / (v_A + vmin)) * _ * ((Real.pi * veff)⁻¹ * _)
        = (Real.pi * v_A)⁻¹ * C₀ * Real.exp (-vmin⁻¹ * (u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2) +
            -(w.1 ^ 2 + w.2 ^ 2) / veff) := by rw [Real.exp_add, ← hcoeff]; ring
      _ ≤ (Real.pi * v_A)⁻¹ * C₀ * Real.exp (-(w.1 ^ 2 + w.2 ^ 2) / v_A +
            -((u.1 - (s w).1) ^ 2 / v_c + (u.2.1 - (s w).2.1) ^ 2 / v_c +
              (u.2.2 - (s w).2.2) ^ 2 / (2 * v_r))) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity)
      _ = _ := by rw [Real.exp_add]; ring
  calc
    C₀ * (vmin / (v_A + vmin)) * Real.exp (-vmin⁻¹ * (u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2))
      = ∫ w : ℝ × ℝ, (C₀ * (vmin / (v_A + vmin)) *
          Real.exp (-vmin⁻¹ * (u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2))) * gauss2D veff w := by
        rw [integral_const_mul, integral_gaussianPDFReal_prod_eq_one hveff, mul_one]
    _ ≤ _ := integral_mono ((integrable_gaussianPDFReal_prod hveff).const_mul _)
        (integrable_smoothedDensity3D_integrand hA hc hr hs u) hpt

private lemma abs_log_smoothedDensity3D_le {v_A v_c v_r : ℝ}
    (hA : 0 < v_A) (hc : 0 < v_c) (hr : 0 < v_r)
    {s : ℝ × ℝ → ℝ × ℝ × ℝ} (hs : Continuous s)
    (hs_bd : ∀ w : ℝ × ℝ, (s w).1 ^ 2 + (s w).2.1 ^ 2 + (s w).2.2 ^ 2 ≤ w.1 ^ 2 + w.2 ^ 2)
    (u : ℝ × ℝ × ℝ) :
    let C₀ := (Real.pi * v_c * Real.sqrt (2 * Real.pi * v_r))⁻¹
    let vmin := min (v_c / 2) v_r
    |Real.log (smoothedDensity3D v_A v_c v_r s u)| ≤
      (|Real.log (C₀ * (vmin / (v_A + vmin)))| + |Real.log C₀| + vmin⁻¹ + 1) *
        (1 + u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2) := by
  intro C₀ vmin
  have hvmin : 0 < vmin := lt_min (half_pos hc) hr
  have hC₀ : 0 < C₀ := inv_pos.mpr (by positivity)
  set R2 := u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2
  have hR2 : 0 ≤ R2 := by positivity
  have hlog_ub : Real.log (smoothedDensity3D v_A v_c v_r s u) ≤ Real.log C₀ :=
    Real.log_le_log (smoothedDensity3D_pos hA hc hr hs u) (smoothedDensity3D_le hA hc hr hs u)
  have hlog_lb : Real.log (C₀ * (vmin / (v_A + vmin))) - vmin⁻¹ * R2 ≤
      Real.log (smoothedDensity3D v_A v_c v_r s u) := by
    have h1 := Real.log_le_log (by positivity) (exp_le_smoothedDensity3D hA hc hr hs hs_bd u)
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h1
    linarith
  have h1R2 : 1 + u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2 = 1 + R2 := by dsimp only [R2]; ring
  rw [h1R2, abs_le]
  set A := |Real.log (C₀ * (vmin / (v_A + vmin)))|
  set B := |Real.log C₀|
  have hA0 : 0 ≤ A := abs_nonneg _
  have hB0 : 0 ≤ B := abs_nonneg _
  have hv0 : 0 ≤ vmin⁻¹ := inv_nonneg.mpr hvmin.le
  constructor
  · nlinarith [neg_abs_le (Real.log (C₀ * (vmin / (v_A + vmin))))]
  · nlinarith [le_abs_self (Real.log C₀)]

private lemma integrable_poly_mul_exp_3d {c : ℝ} (hc : 0 < c) :
    Integrable (fun u : ℝ × ℝ × ℝ ↦
      (1 + u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2) *
        Real.exp (-c * (u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2))) := by
  have he : Integrable (fun x : ℝ ↦ Real.exp (-c * x ^ 2)) := integrable_exp_neg_mul_sq hc
  have hsq : Integrable (fun x : ℝ ↦ x ^ 2 * Real.exp (-c * x ^ 2)) := by
    refine (integrable_rpow_mul_exp_neg_mul_sq hc (s := 2) (by norm_num)).congr
      (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [Real.rpow_two]
  have hprod : ∀ (f g h : ℝ → ℝ), Integrable f → Integrable g → Integrable h →
      Integrable (fun u : ℝ × ℝ × ℝ ↦ f u.1 * (g u.2.1 * h u.2.2)) := fun f g h hf hg hh ↦ by
    have h23 : Integrable (fun v : ℝ × ℝ ↦ g v.1 * h v.2) := by
      rw [Measure.volume_eq_prod]; exact hg.mul_prod hh
    rw [Measure.volume_eq_prod]; exact hf.mul_prod h23
  refine (((hprod _ _ _ he he he).add (hprod _ _ _ hsq he he)).add
    (hprod _ _ _ he hsq he)).add (hprod _ _ _ he he hsq) |>.congr (ae_of_all _ fun u ↦ ?_)
  dsimp only [Pi.add_apply]
  have hexp : Real.exp (-c * (u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2)) =
      Real.exp (-c * u.1 ^ 2) * (Real.exp (-c * u.2.1 ^ 2) * Real.exp (-c * u.2.2 ^ 2)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [hexp]; ring

private lemma integrable_smoothedDensity3D_mul_log {v_A v_c v_r : ℝ}
    (hA : 0 < v_A) (hc : 0 < v_c) (hr : 0 < v_r)
    {s : ℝ × ℝ → ℝ × ℝ × ℝ} (hs : Continuous s)
    (hs_bd : ∀ w : ℝ × ℝ, (s w).1 ^ 2 + (s w).2.1 ^ 2 + (s w).2.2 ^ 2 ≤ w.1 ^ 2 + w.2 ^ 2) :
    Integrable (fun u : ℝ × ℝ × ℝ ↦
      smoothedDensity3D v_A v_c v_r s u * Real.log (smoothedDensity3D v_A v_c v_r s u)) := by
  set vmax := max (v_c / 2) v_r
  have hvmax : 0 < vmax := lt_of_lt_of_le hr (le_max_right _ _)
  set vmin := min (v_c / 2) v_r
  set C₀ := (Real.pi * v_c * Real.sqrt (2 * Real.pi * v_r))⁻¹
  set c₁ := (2 * (v_A + vmax))⁻¹
  set C₂ := |Real.log (C₀ * (vmin / (v_A + vmin)))| + |Real.log C₀| + vmin⁻¹ + 1
  have hc₁ : 0 < c₁ := inv_pos.mpr (by positivity)
  have hmeas_mul : AEStronglyMeasurable (fun u : ℝ × ℝ × ℝ ↦
      smoothedDensity3D v_A v_c v_r s u * Real.log (smoothedDensity3D v_A v_c v_r s u)) volume :=
    Real.continuous_mul_log.comp_aestronglyMeasurable
      (integrable_and_integral_smoothedDensity3D hA hc hr hs).1.aestronglyMeasurable
  refine ((integrable_poly_mul_exp_3d hc₁).const_mul (2 * C₀ * C₂)).mono' hmeas_mul
    (ae_of_all _ fun u ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (smoothedDensity3D_pos hA hc hr hs u)]
  have hmul := mul_le_mul (smoothedDensity3D_le_exp hA hc hr hs hs_bd u)
    (abs_log_smoothedDensity3D_le hA hc hr hs hs_bd u) (abs_nonneg _) (by positivity)
  exact hmul.trans_eq (by ring)

private lemma envelope_shift_sq_le {r : ℝ} (hr0 : 0 ≤ r) (w : ℝ × ℝ) :
    (Real.sqrt ((r + w.1) ^ 2 + w.2 ^ 2) - r) ^ 2 ≤ w.1 ^ 2 + w.2 ^ 2 := by
  have h1 : r + w.1 ≤ Real.sqrt ((r + w.1) ^ 2 + w.2 ^ 2) :=
    (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.le.trans (Real.sqrt_le_sqrt (by nlinarith)))
  nlinarith [Real.sq_sqrt (by positivity : 0 ≤ (r + w.1) ^ 2 + w.2 ^ 2),
    mul_le_mul_of_nonneg_left h1 hr0]

private lemma exactSig_sq_le {ρ r : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hr0 : 0 ≤ r) (w : ℝ × ℝ) :
    (exactSig ρ r w).1 ^ 2 + (exactSig ρ r w).2.1 ^ 2 + (exactSig ρ r w).2.2 ^ 2 ≤
      w.1 ^ 2 + w.2 ^ 2 := by
  dsimp only [exactSig]
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hρ0, Real.sq_sqrt (by linarith)]
  nlinarith [envelope_shift_sq_le hr0 w]

private lemma limSig_sq_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (w : ℝ × ℝ) :
    (limSig ρ w).1 ^ 2 + (limSig ρ w).2.1 ^ 2 + (limSig ρ w).2.2 ^ 2 ≤ w.1 ^ 2 + w.2 ^ 2 := by
  dsimp only [limSig]
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hρ0, Real.sq_sqrt (by linarith)]
  nlinarith [sq_nonneg w.2]

/-! ### 3. Pointwise, Tail, Integrability & Uniform Bounds on `jointCondDensity3D` -/

/-- For positive noise variances, `jointCondDensity3D` is strictly positive everywhere. -/
theorem jointCondDensity3D_pos {ρ v_A v_c v_r r : ℝ}
    (hA : 0 < v_A) (hc : 0 < v_c) (hr : 0 < v_r) (u : ℝ × ℝ × ℝ) :
    0 < jointCondDensity3D ρ v_A v_c v_r r u :=
  smoothedDensity3D_pos hA hc hr (exactSig_continuous ρ r) u

/-- Uniform pointwise upper bound on `jointCondDensity3D`:
$q_r(u) \le (\pi v_c \sqrt{2\pi v_r})^{-1}$ for all $\rho, r, u$. -/
theorem jointCondDensity3D_le {ρ v_A v_c v_r r : ℝ}
    (hA : 0 < v_A) (hc : 0 < v_c) (hr : 0 < v_r) (u : ℝ × ℝ × ℝ) :
    jointCondDensity3D ρ v_A v_c v_r r u ≤ (Real.pi * v_c * Real.sqrt (2 * Real.pi * v_r))⁻¹ :=
  smoothedDensity3D_le hA hc hr (exactSig_continuous ρ r) u

/-- Normalization of `jointCondDensity3D`: $\int_{\mathbb{R}^3} q_r(u)\,\mathrm{d}u = 1$. -/
theorem integral_jointCondDensity3D_eq_one {ρ v_A v_c v_r r : ℝ}
    (hA : 0 < v_A) (hc : 0 < v_c) (hr : 0 < v_r) :
    ∫ u : ℝ × ℝ × ℝ, jointCondDensity3D ρ v_A v_c v_r r u = 1 :=
  (integrable_and_integral_smoothedDensity3D hA hc hr (exactSig_continuous ρ r)).2

/-- Uniform 3D Gaussian tail upper bound on `jointCondDensity3D` over all $\rho \in [0, 1]$ and
$r \ge 0$. -/
theorem exists_jointCondDensity3D_le_exp {v_A v_c v_r : ℝ}
    (hA : 0 < v_A) (hc : 0 < v_c) (hr : 0 < v_r) :
    ∃ C₁ > 0, ∃ c₁ > 0, ∀ ρ ∈ Set.Icc (0 : ℝ) 1, ∀ r ≥ 0, ∀ u : ℝ × ℝ × ℝ,
      jointCondDensity3D ρ v_A v_c v_r r u ≤
        C₁ * Real.exp (-c₁ * (u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2)) := by
  have hvmax : 0 < max (v_c / 2) v_r := lt_of_lt_of_le hr (le_max_right _ _)
  refine ⟨2 * (Real.pi * v_c * Real.sqrt (2 * Real.pi * v_r))⁻¹, by positivity,
    (2 * (v_A + max (v_c / 2) v_r))⁻¹, inv_pos.mpr (by positivity), ?_⟩
  intro ρ hρ r hr0 u
  exact smoothedDensity3D_le_exp hA hc hr (exactSig_continuous ρ r)
    (exactSig_sq_le hρ.1 hρ.2 hr0) u

/-- Uniform quadratic bound on $|\log q_r(u)|$ over all $\rho \in [0, 1]$ and $r \ge 0$. -/
theorem exists_abs_log_jointCondDensity3D_le {v_A v_c v_r : ℝ}
    (hA : 0 < v_A) (hc : 0 < v_c) (hr : 0 < v_r) :
    ∃ C₂ > 0, ∀ ρ ∈ Set.Icc (0 : ℝ) 1, ∀ r ≥ 0, ∀ u : ℝ × ℝ × ℝ,
      |Real.log (jointCondDensity3D ρ v_A v_c v_r r u)| ≤
        C₂ * (1 + u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2) := by
  set C₀ := (Real.pi * v_c * Real.sqrt (2 * Real.pi * v_r))⁻¹
  set vmin := min (v_c / 2) v_r
  have hvmin : 0 < vmin := lt_min (half_pos hc) hr
  refine ⟨|Real.log (C₀ * (vmin / (v_A + vmin)))| + |Real.log C₀| + vmin⁻¹ + 1,
    by positivity, ?_⟩
  intro ρ hρ r hr0 u
  exact abs_log_smoothedDensity3D_le hA hc hr (exactSig_continuous ρ r)
    (exactSig_sq_le hρ.1 hρ.2 hr0) u

/-- Integrability of $q_r(u) \log q_r(u)$ on $\mathbb{R}^3$ for $\rho \in [0, 1]$ and $r \ge 0$. -/
theorem integrable_jointCondDensity3D_mul_log {ρ v_A v_c v_r r : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hA : 0 < v_A) (hc : 0 < v_c) (hr : 0 < v_r) (hr0 : 0 ≤ r) :
    Integrable (fun u : ℝ × ℝ × ℝ ↦
      jointCondDensity3D ρ v_A v_c v_r r u *
        Real.log (jointCondDensity3D ρ v_A v_c v_r r u)) := by
  simp_rw [jointCondDensity3D_eq_smoothed]
  exact integrable_smoothedDensity3D_mul_log hA hc hr (exactSig_continuous ρ r)
    (exactSig_sq_le hρ0 hρ1 hr0)

/-- Uniform bound on $|h_r(\rho)|$ over all $\rho \in [0, 1]$ and $r \ge 0$. -/
theorem exists_abs_jointCondEntropy3D_le {v_A v_c v_r : ℝ}
    (hA : 0 < v_A) (hc : 0 < v_c) (hr : 0 < v_r) :
    ∃ B > 0, ∀ ρ ∈ Set.Icc (0 : ℝ) 1, ∀ r ≥ 0,
      |jointCondEntropy3D ρ v_A v_c v_r r| ≤ B := by
  obtain ⟨C₁, hC₁, c₁, hc₁, htail⟩ := exists_jointCondDensity3D_le_exp hA hc hr
  obtain ⟨C₂, hC₂, hlog⟩ := exists_abs_log_jointCondDensity3D_le hA hc hr
  let G : ℝ × ℝ × ℝ → ℝ := fun u ↦
    C₁ * C₂ * ((1 + u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2) *
      Real.exp (-c₁ * (u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2)))
  have hG_int : Integrable G := (integrable_poly_mul_exp_3d hc₁).const_mul (C₁ * C₂)
  have hG_nonneg : 0 ≤ ∫ u : ℝ × ℝ × ℝ, G u :=
    integral_nonneg fun u ↦ by dsimp only [G]; positivity
  refine ⟨(∫ u : ℝ × ℝ × ℝ, G u) + 1, by linarith, ?_⟩
  intro ρ hρ r hr0
  rw [jointCondEntropy3D_def, abs_neg, ← Real.norm_eq_abs]
  calc
    ‖∫ u : ℝ × ℝ × ℝ, jointCondDensity3D ρ v_A v_c v_r r u *
        Real.log (jointCondDensity3D ρ v_A v_c v_r r u)‖
      ≤ ∫ u : ℝ × ℝ × ℝ, ‖jointCondDensity3D ρ v_A v_c v_r r u *
          Real.log (jointCondDensity3D ρ v_A v_c v_r r u)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ u : ℝ × ℝ × ℝ, G u := by
        refine integral_mono
          (integrable_jointCondDensity3D_mul_log hρ.1 hρ.2 hA hc hr hr0).norm hG_int (fun u ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (jointCondDensity3D_pos hA hc hr u)]
        exact (mul_le_mul (htail ρ hρ r hr0 u) (hlog ρ hρ r hr0 u)
          (abs_nonneg _) (by positivity)).trans_eq (by dsimp only [G]; ring)
    _ ≤ (∫ u : ℝ × ℝ × ℝ, G u) + 1 := by linarith

/-- Uniform lower bound on `jointCondEntropy3D`:
$\log(\pi v_c \sqrt{2\pi v_r}) \le h_r(\rho)$ for all $\rho \in [0, 1]$ and $r \ge 0$. -/
theorem log_le_jointCondEntropy3D {ρ v_A v_c v_r r : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hA : 0 < v_A) (hc : 0 < v_c) (hr : 0 < v_r) (hr0 : 0 ≤ r) :
    Real.log (Real.pi * v_c * Real.sqrt (2 * Real.pi * v_r)) ≤
      jointCondEntropy3D ρ v_A v_c v_r r := by
  set M := Real.pi * v_c * Real.sqrt (2 * Real.pi * v_r)
  have hq_int : Integrable (jointCondDensity3D ρ v_A v_c v_r r) := by
    have h := (integrable_and_integral_smoothedDensity3D hA hc hr (exactSig_continuous ρ r)).1
    exact h.congr (ae_of_all _ fun u ↦ (jointCondDensity3D_eq_smoothed ρ v_A v_c v_r r u).symm)
  have hlog_int := integrable_jointCondDensity3D_mul_log hρ0 hρ1 hA hc hr hr0
  rw [jointCondEntropy3D_def, ← integral_neg]
  calc
    Real.log M = ∫ u : ℝ × ℝ × ℝ, Real.log M * jointCondDensity3D ρ v_A v_c v_r r u := by
      rw [integral_const_mul, integral_jointCondDensity3D_eq_one hA hc hr, mul_one]
    _ ≤ ∫ u : ℝ × ℝ × ℝ,
          -(jointCondDensity3D ρ v_A v_c v_r r u *
            Real.log (jointCondDensity3D ρ v_A v_c v_r r u)) := by
      refine integral_mono (hq_int.const_mul _) hlog_int.neg (fun u ↦ ?_)
      have hpos := jointCondDensity3D_pos (ρ := ρ) (r := r) hA hc hr u
      have hlog := Real.log_le_log hpos (jointCondDensity3D_le (ρ := ρ) (r := r) hA hc hr u)
      rw [Real.log_inv] at hlog
      nlinarith

/-! ### 4. Exact 3D Limiting Gaussian Entropy Computation -/

private lemma integral_exp_quadratic {a : ℝ} (ha : 0 < a) (b c : ℝ) :
    ∫ x : ℝ, Real.exp (-(a * x ^ 2 - 2 * b * x + c)) =
      Real.sqrt (Real.pi / a) * Real.exp (-(c - b ^ 2 / a)) := by
  have hrew : (fun x : ℝ ↦ Real.exp (-(a * x ^ 2 - 2 * b * x + c))) =
      fun x ↦ Real.exp (-(c - b ^ 2 / a)) * Real.exp (-a * (x - b / a) ^ 2) := by
    ext x; rw [← Real.exp_add]; congr 1; field_simp; ring
  rw [hrew, integral_const_mul, integral_sub_right_eq_self (fun y ↦ Real.exp (-a * y ^ 2)) (b / a),
    integral_gaussian, mul_comm]

private lemma delta3D_pos {ρ v_A v_c v_r : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hA : 0 < v_A) (hc : 0 < v_c) (hr : 0 < v_r) :
    0 < 2 * ρ * v_A * v_r + (1 - ρ) * v_c * v_A + 2 * v_c * v_r := by
  have h1 : 0 ≤ 2 * ρ * v_A * v_r := by positivity
  have h2 : 0 ≤ (1 - ρ) * v_c * v_A := mul_nonneg (mul_nonneg (sub_nonneg.mpr hρ1) hc.le) hA.le
  linarith [mul_pos hc hr]

private lemma bivariateGaussian13_eq_mul_gaussianPDFReal {ρ v_A v_c v_r : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hA : 0 < v_A) (hc : 0 < v_c) (hr : 0 < v_r) (u₁ u₃ : ℝ) :
    let Δ := 2 * ρ * v_A * v_r + (1 - ρ) * v_c * v_A + 2 * v_c * v_r
    bivariateGaussian13 ρ v_A v_c v_r u₁ u₃ =
      gaussianPDFReal 0 ((ρ * v_A + v_c) / 2).toNNReal u₁ *
        gaussianPDFReal
          (Real.sqrt (ρ * (1 - ρ)) * v_A / (ρ * v_A + v_c) * u₁)
          (Δ / (2 * (ρ * v_A + v_c))).toNNReal u₃ := by
  intro Δ
  have hS : 0 < ρ * v_A + v_c := by nlinarith
  have hΔ : 0 < Δ := delta3D_pos hρ0 hρ1 hA hc hr
  have hv1 : 0 < (ρ * v_A + v_c) / 2 := half_pos hS
  have hv3 : 0 < Δ / (2 * (ρ * v_A + v_c)) := by positivity
  rw [bivariateGaussian13_def, gaussianPDFReal_apply 0 hv1 u₁, gaussianPDFReal_apply _ hv3 u₃]
  dsimp only
  have hpref :
      (Real.sqrt (2 * Real.pi * ((ρ * v_A + v_c) / 2)))⁻¹ *
        (Real.sqrt (2 * Real.pi * (Δ / (2 * (ρ * v_A + v_c)))))⁻¹ =
      (Real.pi * Real.sqrt Δ)⁻¹ := by
    rw [← mul_inv, ← Real.sqrt_mul (by positivity)]
    congr 1
    rw [show 2 * Real.pi * ((ρ * v_A + v_c) / 2) * (2 * Real.pi * (Δ / (2 * (ρ * v_A + v_c)))) =
        Real.pi ^ 2 * Δ by field_simp,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq Real.pi_pos.le]
  have hexp :
      -(u₁ - 0) ^ 2 / (2 * ((ρ * v_A + v_c) / 2)) +
        -(u₃ - Real.sqrt (ρ * (1 - ρ)) * v_A / (ρ * v_A + v_c) * u₁) ^ 2 /
          (2 * (Δ / (2 * (ρ * v_A + v_c)))) =
      -(((1 - ρ) * v_A + 2 * v_r) * u₁ ^ 2 -
        2 * Real.sqrt (ρ * (1 - ρ)) * v_A * u₁ * u₃ + (ρ * v_A + v_c) * u₃ ^ 2) / Δ := by
    have hsqρ := Real.sq_sqrt (mul_nonneg hρ0 (sub_nonneg.mpr hρ1))
    field_simp
    ring_nf at hsqρ ⊢
    rw [hsqρ]
    dsimp only [Δ]
    ring
  calc
    (Real.pi * Real.sqrt Δ)⁻¹ * _
      = ((Real.sqrt (2 * Real.pi * ((ρ * v_A + v_c) / 2)))⁻¹ *
          (Real.sqrt (2 * Real.pi * (Δ / (2 * (ρ * v_A + v_c)))))⁻¹) *
        (Real.exp (-(u₁ - 0) ^ 2 / (2 * ((ρ * v_A + v_c) / 2))) *
          Real.exp (-(u₃ - Real.sqrt (ρ * (1 - ρ)) * v_A / (ρ * v_A + v_c) * u₁) ^ 2 /
            (2 * (Δ / (2 * (ρ * v_A + v_c)))))) := by rw [hpref, ← Real.exp_add, hexp]
    _ = _ := by ring

/-- Exact factorization of `limJointCondDensity3D` into the independent marginal Gaussian on
$u_2$ and the closed-form bivariate Gaussian `bivariateGaussian13` on $(u_1, u_3)$. -/
theorem limJointCondDensity3D_eq_mul_bivariateGaussian13 {ρ v_A v_c v_r : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hA : 0 < v_A) (hc : 0 < v_c) (hr : 0 < v_r)
    (u : ℝ × ℝ × ℝ) :
    limJointCondDensity3D ρ v_A v_c v_r u =
      gaussianPDFReal 0 ((ρ * v_A + v_c) / 2).toNNReal u.2.1 *
        bivariateGaussian13 ρ v_A v_c v_r u.1 u.2.2 := by
  have hS : 0 < ρ * v_A + v_c := by nlinarith
  set Δ := 2 * ρ * v_A * v_r + (1 - ρ) * v_c * v_A + 2 * v_c * v_r
  have hΔ : 0 < Δ := delta3D_pos hρ0 hρ1 hA hc hr
  rw [limJointCondDensity3D_def]
  have hsplit :
      (fun w : ℝ × ℝ ↦
        gaussianPDFReal 0 (v_A / 2).toNNReal w.1 * gaussianPDFReal 0 (v_A / 2).toNNReal w.2 *
          (gaussianPDFReal (Real.sqrt ρ * w.1) (v_c / 2).toNNReal u.1 *
            gaussianPDFReal (Real.sqrt ρ * w.2) (v_c / 2).toNNReal u.2.1 *
            gaussianPDFReal (Real.sqrt (1 - ρ) * w.1) v_r.toNNReal u.2.2)) =
      fun w ↦
        (gaussianPDFReal 0 (v_A / 2).toNNReal w.1 *
          gaussianPDFReal (Real.sqrt ρ * w.1) (v_c / 2).toNNReal u.1 *
          gaussianPDFReal (Real.sqrt (1 - ρ) * w.1) v_r.toNNReal u.2.2) *
        (gaussianPDFReal 0 (v_A / 2).toNNReal w.2 *
          gaussianPDFReal (Real.sqrt ρ * w.2) (v_c / 2).toNNReal u.2.1) := by ext w; ring
  rw [hsplit, Measure.volume_eq_prod,
    integral_prod_mul
      (f := fun x ↦ gaussianPDFReal 0 (v_A / 2).toNNReal x *
        gaussianPDFReal (Real.sqrt ρ * x) (v_c / 2).toNNReal u.1 *
        gaussianPDFReal (Real.sqrt (1 - ρ) * x) v_r.toNNReal u.2.2)
      (g := fun x ↦ gaussianPDFReal 0 (v_A / 2).toNNReal x *
        gaussianPDFReal (Real.sqrt ρ * x) (v_c / 2).toNNReal u.2.1),
    mul_comm]
  congr 1
  · set a₂ := (ρ * v_A + v_c) / (v_A * v_c)
    have ha₂ : 0 < a₂ := by positivity
    set b₂ := Real.sqrt ρ * u.2.1 / v_c
    set c₂ := u.2.1 ^ 2 / v_c
    have hrew₂ :
        (fun x : ℝ ↦ gaussianPDFReal 0 (v_A / 2).toNNReal x *
          gaussianPDFReal (Real.sqrt ρ * x) (v_c / 2).toNNReal u.2.1) =
        fun x ↦ ((Real.sqrt (Real.pi * v_A))⁻¹ * (Real.sqrt (Real.pi * v_c))⁻¹) *
          Real.exp (-(a₂ * x ^ 2 - 2 * b₂ * x + c₂)) := by
      ext x
      rw [gaussianPDFReal_apply 0 (half_pos hA) x, gaussianPDFReal_apply _ (half_pos hc) u.2.1,
        show 2 * Real.pi * (v_A / 2) = Real.pi * v_A by ring,
        show 2 * Real.pi * (v_c / 2) = Real.pi * v_c by ring,
        show 2 * (v_A / 2) = v_A by ring, show 2 * (v_c / 2) = v_c by ring]
      have hexp : -(x - 0) ^ 2 / v_A + -(u.2.1 - Real.sqrt ρ * x) ^ 2 / v_c =
          -(a₂ * x ^ 2 - 2 * b₂ * x + c₂) := by
        dsimp only [a₂, b₂, c₂]; have hsq := Real.sq_sqrt hρ0; field_simp; ring_nf; rw [hsq]
      rw [← hexp, Real.exp_add]; ring
    rw [hrew₂, integral_const_mul, integral_exp_quadratic ha₂ b₂ c₂,
      gaussianPDFReal_apply 0 (half_pos hS) u.2.1]
    have hpref :
        (Real.sqrt (Real.pi * v_A))⁻¹ * (Real.sqrt (Real.pi * v_c))⁻¹ *
          Real.sqrt (Real.pi / a₂) = (Real.sqrt (2 * Real.pi * ((ρ * v_A + v_c) / 2)))⁻¹ := by
      rw [show Real.pi / a₂ = Real.pi * v_A * v_c / (ρ * v_A + v_c) by dsimp only [a₂]; field_simp,
        Real.sqrt_div (by positivity), ← mul_inv, ← Real.sqrt_mul (by positivity),
        show Real.pi * v_A * (Real.pi * v_c) = Real.pi * (Real.pi * v_A * v_c) by ring,
        show 2 * Real.pi * ((ρ * v_A + v_c) / 2) = Real.pi * (ρ * v_A + v_c) by ring,
        Real.sqrt_mul Real.pi_pos.le, Real.sqrt_mul Real.pi_pos.le]
      have h1 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      have h2 : Real.sqrt (Real.pi * v_A * v_c) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have h3 : Real.sqrt (ρ * v_A + v_c) ≠ 0 := (Real.sqrt_pos.mpr hS).ne'
      field_simp
    have hexp : -(c₂ - b₂ ^ 2 / a₂) = -(u.2.1 - 0) ^ 2 / (2 * ((ρ * v_A + v_c) / 2)) := by
      dsimp only [a₂, b₂, c₂]; have hsq := Real.sq_sqrt hρ0; field_simp; rw [hsq]; ring
    rw [← mul_assoc, hpref, hexp]
  · set a₁ := Δ / (2 * v_A * v_c * v_r)
    have ha₁ : 0 < a₁ := by positivity
    set b₁ := Real.sqrt ρ * u.1 / v_c + Real.sqrt (1 - ρ) * u.2.2 / (2 * v_r)
    set c₁ := u.1 ^ 2 / v_c + u.2.2 ^ 2 / (2 * v_r)
    have hrew₁ :
        (fun x : ℝ ↦ gaussianPDFReal 0 (v_A / 2).toNNReal x *
          gaussianPDFReal (Real.sqrt ρ * x) (v_c / 2).toNNReal u.1 *
          gaussianPDFReal (Real.sqrt (1 - ρ) * x) v_r.toNNReal u.2.2) =
        fun x ↦ ((Real.sqrt (Real.pi * v_A))⁻¹ * (Real.sqrt (Real.pi * v_c))⁻¹ *
          (Real.sqrt (2 * Real.pi * v_r))⁻¹) * Real.exp (-(a₁ * x ^ 2 - 2 * b₁ * x + c₁)) := by
      ext x
      rw [gaussianPDFReal_apply 0 (half_pos hA) x, gaussianPDFReal_apply _ (half_pos hc) u.1,
        gaussianPDFReal_apply _ hr u.2.2,
        show 2 * Real.pi * (v_A / 2) = Real.pi * v_A by ring,
        show 2 * Real.pi * (v_c / 2) = Real.pi * v_c by ring,
        show 2 * (v_A / 2) = v_A by ring, show 2 * (v_c / 2) = v_c by ring]
      have hexp : -(x - 0) ^ 2 / v_A + -(u.1 - Real.sqrt ρ * x) ^ 2 / v_c +
            -(u.2.2 - Real.sqrt (1 - ρ) * x) ^ 2 / (2 * v_r) =
          -(a₁ * x ^ 2 - 2 * b₁ * x + c₁) := by
        dsimp only [a₁, b₁, c₁, Δ]
        have hsq1 := Real.sq_sqrt hρ0
        have hsq2 := Real.sq_sqrt (sub_nonneg.mpr hρ1)
        field_simp; ring_nf at hsq1 hsq2 ⊢; rw [hsq1, hsq2]; ring
      rw [← hexp, Real.exp_add, Real.exp_add]; ring
    rw [hrew₁, integral_const_mul, integral_exp_quadratic ha₁ b₁ c₁, bivariateGaussian13_def]
    dsimp only
    have hpref :
        (Real.sqrt (Real.pi * v_A))⁻¹ * (Real.sqrt (Real.pi * v_c))⁻¹ *
          (Real.sqrt (2 * Real.pi * v_r))⁻¹ * Real.sqrt (Real.pi / a₁) =
        (Real.pi * Real.sqrt Δ)⁻¹ := by
      rw [show Real.pi / a₁ = 2 * Real.pi * v_A * v_c * v_r / Δ by dsimp only [a₁]; field_simp,
        Real.sqrt_div (by positivity), ← mul_inv, ← mul_inv,
        ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity),
        show Real.pi * v_A * (Real.pi * v_c) * (2 * Real.pi * v_r) =
          Real.pi ^ 2 * (2 * Real.pi * v_A * v_c * v_r) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq Real.pi_pos.le]
      have h1 : Real.sqrt (2 * Real.pi * v_A * v_c * v_r) ≠ 0 :=
        (Real.sqrt_pos.mpr (by positivity)).ne'
      have h2 : Real.sqrt Δ ≠ 0 := (Real.sqrt_pos.mpr hΔ).ne'
      field_simp
    have hexp :
        -(c₁ - b₁ ^ 2 / a₁) =
        -(((1 - ρ) * v_A + 2 * v_r) * u.1 ^ 2 -
          2 * Real.sqrt (ρ * (1 - ρ)) * v_A * u.1 * u.2.2 + (ρ * v_A + v_c) * u.2.2 ^ 2) / Δ := by
      dsimp only [a₁, b₁, c₁, Δ]
      have hsq1 := Real.sq_sqrt hρ0
      have hsq2 := Real.sq_sqrt (sub_nonneg.mpr hρ1)
      rw [Real.sqrt_mul hρ0 _]; field_simp; ring_nf at hsq1 hsq2 ⊢; rw [hsq1, hsq2]; ring
    rw [← mul_assoc, hpref, hexp]

private lemma integrable_gaussianPDFReal_mul_sq (μ : ℝ) {v : ℝ} (hv : 0 < v) :
    Integrable (fun x : ℝ ↦ gaussianPDFReal μ v.toNNReal x * (x - μ) ^ 2) := by
  have hsq : Integrable (fun y : ℝ ↦ y ^ 2 * Real.exp (-(2 * v)⁻¹ * y ^ 2)) := by
    refine (integrable_rpow_mul_exp_neg_mul_sq (inv_pos.mpr (by positivity : 0 < 2 * v))
      (s := 2) (by norm_num)).congr (ae_of_all _ fun y ↦ ?_)
    dsimp only; rw [Real.rpow_two]
  refine ((hsq.comp_sub_right μ).const_mul (Real.sqrt (2 * Real.pi * v))⁻¹).congr
    (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [gaussianPDFReal_apply μ hv x, show -(2 * v)⁻¹ * (x - μ) ^ 2 = -(x - μ) ^ 2 / (2 * v) by ring]
  ring

private lemma integral_gaussianPDFReal_mul_sq (μ : ℝ) {v : ℝ} (hv : 0 < v) :
    ∫ x : ℝ, gaussianPDFReal μ v.toNNReal x * (x - μ) ^ 2 = v := by
  have hne : v.toNNReal ≠ 0 := toNNReal_ne_zero hv
  have hvar := ProbabilityTheory.variance_id_gaussianReal (μ := μ) (v := v.toNNReal)
  rw [ProbabilityTheory.variance_eq_integral
      (ProbabilityTheory.memLp_id_gaussianReal' 2 (by norm_num)).aemeasurable] at hvar
  simp only [id_eq] at hvar
  rw [ProbabilityTheory.integral_id_gaussianReal,
    ProbabilityTheory.integral_gaussianReal_eq_integral_smul hne,
    Real.coe_toNNReal v hv.le] at hvar
  simpa only [smul_eq_mul] using hvar

private lemma gaussianPDFReal_mul_log_eq (μ : ℝ) {v : ℝ} (hv : 0 < v) (x : ℝ) :
    gaussianPDFReal μ v.toNNReal x * Real.log (gaussianPDFReal μ v.toNNReal x) =
      (-2⁻¹ * Real.log (2 * Real.pi * v)) * gaussianPDFReal μ v.toNNReal x +
      (-(2 * v)⁻¹) * (gaussianPDFReal μ v.toNNReal x * (x - μ) ^ 2) := by
  rw [gaussianPDFReal_apply μ hv x,
    Real.log_mul (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))).ne' (Real.exp_pos _).ne',
    Real.log_inv, Real.log_sqrt (by positivity), Real.log_exp]; ring

private lemma integrable_gaussianPDFReal_mul_log (μ : ℝ) {v : ℝ} (hv : 0 < v) :
    Integrable (fun x : ℝ ↦
      gaussianPDFReal μ v.toNNReal x * Real.log (gaussianPDFReal μ v.toNNReal x)) := by
  simp_rw [gaussianPDFReal_mul_log_eq μ hv]
  exact ((integrable_gaussianPDFReal' μ hv).const_mul _).add
    ((integrable_gaussianPDFReal_mul_sq μ hv).const_mul _)

private lemma neg_integral_gaussianPDFReal_mul_log (μ : ℝ) {v : ℝ} (hv : 0 < v) :
    -∫ x : ℝ, gaussianPDFReal μ v.toNNReal x * Real.log (gaussianPDFReal μ v.toNNReal x) =
      2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * v) := by
  simp_rw [gaussianPDFReal_mul_log_eq μ hv]
  rw [integral_add ((integrable_gaussianPDFReal' μ hv).const_mul _)
    ((integrable_gaussianPDFReal_mul_sq μ hv).const_mul _),
    integral_const_mul, integral_const_mul,
    integral_gaussianPDFReal_eq_one μ (toNNReal_ne_zero hv),
    integral_gaussianPDFReal_mul_sq μ hv,
    show 2 * Real.pi * Real.exp 1 * v = (2 * Real.pi * v) * Real.exp 1 by ring,
    Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
  field_simp; ring

/-- Exact differential entropy of `limJointCondDensity3D`, equal to `limCondEntropy3D`. -/
theorem neg_integral_limJointCondDensity3D_mul_log {ρ v_A v_c v_r : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hA : 0 < v_A) (hc : 0 < v_c) (hr : 0 < v_r) :
    -∫ u : ℝ × ℝ × ℝ,
        limJointCondDensity3D ρ v_A v_c v_r u *
          Real.log (limJointCondDensity3D ρ v_A v_c v_r u) =
      limCondEntropy3D ρ v_A v_c v_r := by
  set S := ρ * v_A + v_c
  have hS : 0 < S := by nlinarith
  set Δ := 2 * ρ * v_A * v_r + (1 - ρ) * v_c * v_A + 2 * v_c * v_r
  have hΔ : 0 < Δ := delta3D_pos hρ0 hρ1 hA hc hr
  set v₁ := S / 2
  have hv₁ : 0 < v₁ := half_pos hS
  set v₃ := Δ / (2 * S)
  have hv₃ : 0 < v₃ := by positivity
  set α := Real.sqrt (ρ * (1 - ρ)) * v_A / S
  let g₁ : ℝ → ℝ := gaussianPDFReal 0 v₁.toNNReal
  let g₃ : ℝ → ℝ → ℝ := fun u₁ u₃ ↦ gaussianPDFReal (α * u₁) v₃.toNNReal u₃
  have hfac : ∀ u : ℝ × ℝ × ℝ,
      limJointCondDensity3D ρ v_A v_c v_r u = g₁ u.1 * g₁ u.2.1 * g₃ u.1 u.2.2 := fun u ↦ by
    rw [limJointCondDensity3D_eq_mul_bivariateGaussian13 hρ0 hρ1 hA hc hr u,
      bivariateGaussian13_eq_mul_gaussianPDFReal hρ0 hρ1 hA hc hr u.1 u.2.2]
    dsimp only [g₁, g₃, v₁, v₃, α, S, Δ]; ring
  have hg₁_pos : ∀ x, 0 < g₁ x := fun x ↦ gaussianPDFReal_pos _ _ _ (toNNReal_ne_zero hv₁)
  have hg₃_pos : ∀ u₁ u₃, 0 < g₃ u₁ u₃ := fun u₁ u₃ ↦
    gaussianPDFReal_pos _ _ _ (toNNReal_ne_zero hv₃)
  have hg₁_int : Integrable g₁ := integrable_gaussianPDFReal' 0 hv₁
  have hg₁_one : ∫ x, g₁ x = 1 := integral_gaussianPDFReal_eq_one 0 (toNNReal_ne_zero hv₁)
  have hg₁_log : Integrable (fun x ↦ g₁ x * Real.log (g₁ x)) :=
    integrable_gaussianPDFReal_mul_log 0 hv₁
  have hdecomp :
      (fun u : ℝ × ℝ × ℝ ↦ limJointCondDensity3D ρ v_A v_c v_r u *
        Real.log (limJointCondDensity3D ρ v_A v_c v_r u)) =
      fun u ↦
        (g₁ u.1 * Real.log (g₁ u.1)) * (g₁ u.2.1 * g₃ u.1 u.2.2) +
        g₁ u.1 * ((g₁ u.2.1 * Real.log (g₁ u.2.1)) * g₃ u.1 u.2.2) +
        g₁ u.1 * (g₁ u.2.1 * (g₃ u.1 u.2.2 * Real.log (g₃ u.1 u.2.2))) := by
    ext u
    rw [hfac u, Real.log_mul (mul_pos (hg₁_pos u.1) (hg₁_pos u.2.1)).ne' (hg₃_pos u.1 u.2.2).ne',
      Real.log_mul (hg₁_pos u.1).ne' (hg₁_pos u.2.1).ne']
    ring
  have hprod_int : ∀ (a b : ℝ → ℝ) (c : ℝ → ℝ → ℝ) (M : ℝ),
      Integrable a → Integrable b → Continuous (Function.uncurry c) →
      (∀ u₁, Integrable (c u₁)) → (∀ u₁, ∫ u₃, ‖c u₁ u₃‖ ≤ M) →
      Integrable (fun u : ℝ × ℝ × ℝ ↦ a u.1 * (b u.2.1 * c u.1 u.2.2)) := by
    intro a b c M ha hb hc_cont hc_int hc_bd
    rw [Measure.volume_eq_prod]
    have hmeas : AEStronglyMeasurable
        (fun u : ℝ × ℝ × ℝ ↦ a u.1 * (b u.2.1 * c u.1 u.2.2)) (volume.prod volume) :=
      ha.aestronglyMeasurable.comp_fst.mul
        ((hb.aestronglyMeasurable.comp_fst).comp_snd.mul
          (hc_cont.comp
            (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).aestronglyMeasurable)
    rw [integrable_prod_iff hmeas]
    refine ⟨ae_of_all _ fun u₁ ↦ by
      rw [Measure.volume_eq_prod]; exact (hb.mul_prod (hc_int u₁)).const_mul (a u₁), ?_⟩
    have hrew : (fun u₁ ↦ ∫ v : ℝ × ℝ, ‖a u₁ * (b v.1 * c u₁ v.2)‖) =
        fun u₁ ↦ ‖a u₁‖ * ((∫ y, ‖b y‖) * ∫ u₃, ‖c u₁ u₃‖) := by
      ext u₁
      simp_rw [norm_mul]
      rw [integral_const_mul, Measure.volume_eq_prod,
        integral_prod_mul (f := fun y ↦ ‖b y‖) (g := fun u₃ ↦ ‖c u₁ u₃‖)]
    rw [hrew]
    refine (ha.norm.const_mul (|M| * ∫ y, ‖b y‖)).mono'
      (ha.norm.aestronglyMeasurable.mul
        (aestronglyMeasurable_const.mul hc_cont.norm.aestronglyMeasurable.integral_prod_right'))
      (ae_of_all _ fun u₁ ↦ ?_)
    have hb_nn : 0 ≤ ∫ y, ‖b y‖ := integral_nonneg fun y ↦ norm_nonneg (b y)
    have hc_nn : 0 ≤ ∫ u₃, ‖c u₁ u₃‖ := integral_nonneg fun u₃ ↦ norm_nonneg (c u₁ u₃)
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left ((hc_bd u₁).trans (le_abs_self M)) hb_nn
    have h2 := mul_le_mul_of_nonneg_left h1 (norm_nonneg (a u₁))
    linarith
  have hg₃_cont : Continuous (Function.uncurry g₃) :=
    continuous_gaussianPDFReal_comp hv₃ (continuous_const.mul continuous_fst) continuous_snd
  have hg₃_norm_bd : ∀ u₁, ∫ u₃, ‖g₃ u₁ u₃‖ ≤ 1 := fun u₁ ↦ by
    simp_rw [Real.norm_of_nonneg (hg₃_pos u₁ _).le]
    exact (integral_gaussianPDFReal_eq_one (α * u₁) (toNNReal_ne_zero hv₃)).le
  have hg₃_log_bd : ∀ u₁, ∫ u₃, ‖g₃ u₁ u₃ * Real.log (g₃ u₁ u₃)‖ ≤
      |2⁻¹ * Real.log (2 * Real.pi * v₃)| + 2⁻¹ := fun u₁ ↦ by
    calc
      _ ≤ ∫ u₃, (|2⁻¹ * Real.log (2 * Real.pi * v₃)| * g₃ u₁ u₃ +
            (2 * v₃)⁻¹ * (g₃ u₁ u₃ * (u₃ - α * u₁) ^ 2)) := by
        refine integral_mono (integrable_gaussianPDFReal_mul_log (α * u₁) hv₃).norm
          (((integrable_gaussianPDFReal' (α * u₁) hv₃).const_mul _).add
            ((integrable_gaussianPDFReal_mul_sq (α * u₁) hv₃).const_mul _)) (fun u₃ ↦ ?_)
        rw [Real.norm_eq_abs, gaussianPDFReal_mul_log_eq (α * u₁) hv₃ u₃]
        refine (abs_add_le _ _).trans ?_
        have ha1 : |(-2⁻¹ * Real.log (2 * Real.pi * v₃)) * g₃ u₁ u₃| =
            |2⁻¹ * Real.log (2 * Real.pi * v₃)| * g₃ u₁ u₃ := by
          rw [abs_mul, show -2⁻¹ * Real.log (2 * Real.pi * v₃) =
              -(2⁻¹ * Real.log (2 * Real.pi * v₃)) by ring,
            abs_neg, abs_of_pos (hg₃_pos u₁ u₃)]
        have ha2 : |-(2 * v₃)⁻¹ * (g₃ u₁ u₃ * (u₃ - α * u₁) ^ 2)| =
            (2 * v₃)⁻¹ * (g₃ u₁ u₃ * (u₃ - α * u₁) ^ 2) := by
          rw [abs_mul, abs_neg, abs_of_pos (inv_pos.mpr (by positivity : 0 < 2 * v₃)),
            abs_of_nonneg (mul_nonneg (hg₃_pos u₁ u₃).le (sq_nonneg _))]
        exact (add_le_add ha1.le ha2.le)
      _ = |2⁻¹ * Real.log (2 * Real.pi * v₃)| + 2⁻¹ := by
        rw [integral_add ((integrable_gaussianPDFReal' (α * u₁) hv₃).const_mul _)
          ((integrable_gaussianPDFReal_mul_sq (α * u₁) hv₃).const_mul _),
          integral_const_mul, integral_const_mul,
          integral_gaussianPDFReal_eq_one (α * u₁) (toNNReal_ne_zero hv₃),
          integral_gaussianPDFReal_mul_sq (α * u₁) hv₃]
        field_simp
  have hI1 := hprod_int _ _ g₃ 1 hg₁_log hg₁_int hg₃_cont
    (fun u₁ ↦ integrable_gaussianPDFReal' (α * u₁) hv₃) hg₃_norm_bd
  have hI2 := hprod_int _ _ g₃ 1 hg₁_int hg₁_log hg₃_cont
    (fun u₁ ↦ integrable_gaussianPDFReal' (α * u₁) hv₃) hg₃_norm_bd
  have hI3 := hprod_int _ _ (fun u₁ u₃ ↦ g₃ u₁ u₃ * Real.log (g₃ u₁ u₃))
    (|2⁻¹ * Real.log (2 * Real.pi * v₃)| + 2⁻¹) hg₁_int hg₁_int
    (Real.continuous_mul_log.comp hg₃_cont)
    (fun u₁ ↦ integrable_gaussianPDFReal_mul_log (α * u₁) hv₃) hg₃_log_bd
  have eval1 : -∫ u : ℝ × ℝ × ℝ, (g₁ u.1 * Real.log (g₁ u.1)) * (g₁ u.2.1 * g₃ u.1 u.2.2) =
      2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * v₁) := by
    rw [Measure.volume_eq_prod, integral_prod _ (by rwa [← Measure.volume_eq_prod])]
    have hinner : ∀ u₁ : ℝ, ∫ v : ℝ × ℝ, (g₁ u₁ * Real.log (g₁ u₁)) * (g₁ v.1 * g₃ u₁ v.2) =
        g₁ u₁ * Real.log (g₁ u₁) := fun u₁ ↦ by
      rw [integral_const_mul, Measure.volume_eq_prod, integral_prod_mul (f := g₁) (g := g₃ u₁),
        hg₁_one, integral_gaussianPDFReal_eq_one (α * u₁) (toNNReal_ne_zero hv₃), mul_one, mul_one]
    simp_rw [hinner]
    exact neg_integral_gaussianPDFReal_mul_log 0 hv₁
  have eval2 : -∫ u : ℝ × ℝ × ℝ, g₁ u.1 * ((g₁ u.2.1 * Real.log (g₁ u.2.1)) * g₃ u.1 u.2.2) =
      2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * v₁) := by
    rw [Measure.volume_eq_prod, integral_prod _ (by rwa [← Measure.volume_eq_prod])]
    have hinner : ∀ u₁ : ℝ, ∫ v : ℝ × ℝ, g₁ u₁ * ((g₁ v.1 * Real.log (g₁ v.1)) * g₃ u₁ v.2) =
        g₁ u₁ * (∫ x, g₁ x * Real.log (g₁ x)) := fun u₁ ↦ by
      rw [integral_const_mul, Measure.volume_eq_prod,
        integral_prod_mul (f := fun x ↦ g₁ x * Real.log (g₁ x)) (g := g₃ u₁),
        integral_gaussianPDFReal_eq_one (α * u₁) (toNNReal_ne_zero hv₃), mul_one]
    simp_rw [hinner]
    rw [integral_mul_const, hg₁_one, one_mul]
    exact neg_integral_gaussianPDFReal_mul_log 0 hv₁
  have eval3 : -∫ u : ℝ × ℝ × ℝ, g₁ u.1 * (g₁ u.2.1 * (g₃ u.1 u.2.2 * Real.log (g₃ u.1 u.2.2))) =
      2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * v₃) := by
    rw [Measure.volume_eq_prod, integral_prod _ (by rwa [← Measure.volume_eq_prod])]
    have hinner : ∀ u₁ : ℝ,
        ∫ v : ℝ × ℝ, g₁ u₁ * (g₁ v.1 * (g₃ u₁ v.2 * Real.log (g₃ u₁ v.2))) =
        g₁ u₁ * (-(2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * v₃))) := fun u₁ ↦ by
      rw [integral_const_mul, Measure.volume_eq_prod,
        integral_prod_mul (f := g₁) (g := fun u₃ ↦ g₃ u₁ u₃ * Real.log (g₃ u₁ u₃)),
        hg₁_one, one_mul]
      congr 1
      have hneg : -∫ y, g₃ u₁ y * Real.log (g₃ u₁ y) =
          2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * v₃) :=
        neg_integral_gaussianPDFReal_mul_log (α * u₁) hv₃
      linarith
    simp_rw [hinner]
    rw [integral_mul_const, hg₁_one, one_mul, neg_neg]
  have hI12 : Integrable (fun u : ℝ × ℝ × ℝ ↦
      (g₁ u.1 * Real.log (g₁ u.1)) * (g₁ u.2.1 * g₃ u.1 u.2.2) +
      g₁ u.1 * ((g₁ u.2.1 * Real.log (g₁ u.2.1)) * g₃ u.1 u.2.2)) := hI1.add hI2
  rw [hdecomp, integral_add hI12 hI3, integral_add hI1 hI2,
    show -((∫ u : ℝ × ℝ × ℝ, (g₁ u.1 * Real.log (g₁ u.1)) * (g₁ u.2.1 * g₃ u.1 u.2.2)) +
      (∫ u : ℝ × ℝ × ℝ, g₁ u.1 * ((g₁ u.2.1 * Real.log (g₁ u.2.1)) * g₃ u.1 u.2.2)) +
      (∫ u : ℝ × ℝ × ℝ, g₁ u.1 * (g₁ u.2.1 * (g₃ u.1 u.2.2 * Real.log (g₃ u.1 u.2.2))))) =
      2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * v₁) +
      2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * v₁) +
      2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * v₃) by linarith [eval1, eval2, eval3],
    limCondEntropy3D_def, ← mul_add, ← mul_add,
    ← Real.log_mul (by positivity) (by positivity),
    ← Real.log_mul (by positivity) (by positivity)]
  congr 2
  have hexp3 : Real.exp 1 * Real.exp 1 * Real.exp 1 = Real.exp 3 := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; norm_num
  rw [show 2 * Real.pi * Real.exp 1 * v₁ * (2 * Real.pi * Real.exp 1 * v₁) *
      (2 * Real.pi * Real.exp 1 * v₃) =
      Real.pi ^ 3 * (Real.exp 1 * Real.exp 1 * Real.exp 1) * S * Δ by
    dsimp only [v₁, v₃]; field_simp, hexp3]

/-! ### 5. Uniform High-`r` Convergence over All $\rho \in [0, 1]$ -/

private lemma abs_gaussianPDFReal_sub_le {v : ℝ} (hv : 0 < v) (μ₁ μ₂ x : ℝ) :
    |gaussianPDFReal μ₁ v.toNNReal x - gaussianPDFReal μ₂ v.toNNReal x| ≤
      (Real.sqrt (2 * Real.pi) * v)⁻¹ * |μ₁ - μ₂| := by
  let f : ℝ → ℝ := fun μ ↦ gaussianPDFReal μ v.toNNReal x
  have hderiv : ∀ μ : ℝ, HasDerivAt f
      ((Real.sqrt (2 * Real.pi * v))⁻¹ * ((x - μ) / v) *
        Real.exp (-(x - μ) ^ 2 / (2 * v))) μ := fun μ ↦ by
    have hf : f = fun t ↦ (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(x - t) ^ 2 / (2 * v)) := by
      ext t; exact gaussianPDFReal_apply t hv x
    rw [hf]
    have h1 : HasDerivAt (fun t : ℝ ↦ x - t) (-1) μ := (hasDerivAt_id μ).const_sub x
    have h2 : HasDerivAt (fun t : ℝ ↦ -(x - t) ^ 2 / (2 * v)) ((x - μ) / v) μ := by
      convert ((h1.pow 2).neg).div_const (2 * v) using 1; field_simp; ring
    convert (h2.exp).const_mul (Real.sqrt (2 * Real.pi * v))⁻¹ using 1; ring
  have hbound : ∀ μ : ℝ,
      ‖(Real.sqrt (2 * Real.pi * v))⁻¹ * ((x - μ) / v) * Real.exp (-(x - μ) ^ 2 / (2 * v))‖ ≤
        (Real.sqrt (2 * Real.pi) * v)⁻¹ := fun μ ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))),
      abs_div, abs_of_pos hv, abs_of_pos (Real.exp_pos _)]
    have haux : |x - μ| / Real.sqrt v ≤ Real.exp ((x - μ) ^ 2 / (2 * v)) := by
      have hsq_eq : (|x - μ| / Real.sqrt v) ^ 2 = 2 * ((x - μ) ^ 2 / (2 * v)) := by
        rw [div_pow, sq_abs, Real.sq_sqrt hv.le]; ring
      have hlin : |x - μ| / Real.sqrt v ≤ (x - μ) ^ 2 / (2 * v) + 1 := by
        nlinarith [sq_nonneg (|x - μ| / Real.sqrt v - 1), hsq_eq]
      exact hlin.trans (Real.add_one_le_exp _)
    have hstep : |x - μ| / v * Real.exp (-(x - μ) ^ 2 / (2 * v)) ≤ (Real.sqrt v)⁻¹ := by
      rw [show Real.exp (-(x - μ) ^ 2 / (2 * v)) = (Real.exp ((x - μ) ^ 2 / (2 * v)))⁻¹ by
          rw [← Real.exp_neg, neg_div],
        show |x - μ| / v = (Real.sqrt v)⁻¹ * (|x - μ| / Real.sqrt v) by
          have hne : Real.sqrt v ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
          field_simp; rw [Real.sq_sqrt hv.le],
        mul_assoc]
      have hle1 : |x - μ| / Real.sqrt v * (Real.exp ((x - μ) ^ 2 / (2 * v)))⁻¹ ≤ 1 :=
        (mul_inv_le_iff₀ (Real.exp_pos _)).mpr (by simpa using haux)
      nlinarith [inv_pos.mpr (Real.sqrt_pos.mpr hv)]
    have hcoeff :
        (Real.sqrt (2 * Real.pi * v))⁻¹ * (Real.sqrt v)⁻¹ = (Real.sqrt (2 * Real.pi) * v)⁻¹ := by
      rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi), mul_inv, mul_assoc,
        ← mul_inv, Real.mul_self_sqrt hv.le, ← mul_inv]
    calc
      _ = (Real.sqrt (2 * Real.pi * v))⁻¹ * (|x - μ| / v * Real.exp (-(x - μ) ^ 2 / (2 * v))) := by
          ring
      _ ≤ (Real.sqrt (2 * Real.pi * v))⁻¹ * (Real.sqrt v)⁻¹ :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = (Real.sqrt (2 * Real.pi) * v)⁻¹ := hcoeff
  simpa only [f, Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun μ _ ↦ (hderiv μ).hasDerivWithinAt) (fun μ _ ↦ hbound μ) convex_univ
      (Set.mem_univ μ₂) (Set.mem_univ μ₁)

private lemma abs_envelope_shift_sub_le {r : ℝ} (hr : 0 < r) {w : ℝ × ℝ} (hw : -r / 2 ≤ w.1) :
    |(Real.sqrt ((r + w.1) ^ 2 + w.2 ^ 2) - r) - w.1| ≤ w.2 ^ 2 / r := by
  have hApos : 0 < r + w.1 := by linarith
  have hge : r + w.1 ≤ Real.sqrt ((r + w.1) ^ 2 + w.2 ^ 2) :=
    (Real.sqrt_sq hApos.le).symm.le.trans (Real.sqrt_le_sqrt (by nlinarith))
  rw [show (Real.sqrt ((r + w.1) ^ 2 + w.2 ^ 2) - r) - w.1 =
      Real.sqrt ((r + w.1) ^ 2 + w.2 ^ 2) - (r + w.1) by ring, abs_of_nonneg (by linarith)]
  have hsum_pos : 0 < Real.sqrt ((r + w.1) ^ 2 + w.2 ^ 2) + (r + w.1) := by linarith
  have hdiv : Real.sqrt ((r + w.1) ^ 2 + w.2 ^ 2) - (r + w.1) =
      w.2 ^ 2 / (Real.sqrt ((r + w.1) ^ 2 + w.2 ^ 2) + (r + w.1)) := by
    field_simp
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ (r + w.1) ^ 2 + w.2 ^ 2)]
  rw [hdiv]
  exact div_le_div_of_nonneg_left (sq_nonneg _) hr (by linarith)

private lemma exists_uniform_density_rate {v_A v_c v_r : ℝ}
    (hA : 0 < v_A) (hc : 0 < v_c) (hr : 0 < v_r) :
    ∃ K > 0, ∀ r ≥ 1, ∀ ρ ∈ Set.Icc (0 : ℝ) 1, ∀ u : ℝ × ℝ × ℝ,
      |jointCondDensity3D ρ v_A v_c v_r r u - limJointCondDensity3D ρ v_A v_c v_r u| ≤ K / r := by
  set Lr := (Real.sqrt (2 * Real.pi) * v_r)⁻¹
  set Mr := (Real.sqrt (2 * Real.pi * v_r))⁻¹
  set K := (Real.pi * v_c)⁻¹ * (Lr * (v_A / 2) + 4 * Mr * (v_A / 2))
  refine ⟨K, by positivity, fun r hr1 ρ hρ u ↦ ?_⟩
  have hrpos : 0 < r := by linarith
  have hI1 := integrable_smoothedDensity3D_integrand hA hc hr (exactSig_continuous ρ r) u
  have hI2 := integrable_smoothedDensity3D_integrand hA hc hr (limSig_continuous ρ) u
  set gA : ℝ → ℝ := gaussianPDFReal 0 (v_A / 2).toNNReal
  have ha : Integrable gA := integrable_gaussianPDFReal' 0 (half_pos hA)
  have hsq : Integrable (fun x : ℝ ↦ gA x * x ^ 2) := by
    simpa only [sub_zero] using integrable_gaussianPDFReal_mul_sq 0 (half_pos hA)
  have hsq_val : ∫ x : ℝ, gA x * x ^ 2 = v_A / 2 := by
    simpa only [sub_zero] using integral_gaussianPDFReal_mul_sq 0 (half_pos hA)
  have h1 : Integrable (fun w : ℝ × ℝ ↦ gA w.1 * (gA w.2 * w.2 ^ 2)) := by
    rw [Measure.volume_eq_prod]; exact ha.mul_prod hsq
  have h2 : Integrable (fun w : ℝ × ℝ ↦ (gA w.1 * w.1 ^ 2) * gA w.2) := by
    rw [Measure.volume_eq_prod]; exact hsq.mul_prod ha
  rw [jointCondDensity3D_eq_smoothed, limJointCondDensity3D_eq_smoothed,
    smoothedDensity3D, smoothedDensity3D, ← integral_sub hI1 hI2, ← Real.norm_eq_abs]
  have hpt : ∀ w : ℝ × ℝ,
      ‖gA w.1 * gA w.2 *
          (gaussianPDFReal (exactSig ρ r w).1 (v_c / 2).toNNReal u.1 *
            gaussianPDFReal (exactSig ρ r w).2.1 (v_c / 2).toNNReal u.2.1 *
            gaussianPDFReal (exactSig ρ r w).2.2 v_r.toNNReal u.2.2) -
        gA w.1 * gA w.2 *
          (gaussianPDFReal (limSig ρ w).1 (v_c / 2).toNNReal u.1 *
            gaussianPDFReal (limSig ρ w).2.1 (v_c / 2).toNNReal u.2.1 *
            gaussianPDFReal (limSig ρ w).2.2 v_r.toNNReal u.2.2)‖ ≤
      (Real.pi * v_c)⁻¹ *
        ((Lr / r) * (gA w.1 * (gA w.2 * w.2 ^ 2)) +
        (4 * Mr / r ^ 2) * ((gA w.1 * w.1 ^ 2) * gA w.2)) := by
    intro w
    dsimp only [exactSig, limSig]
    set pA := gA w.1 * gA w.2
    have hpA : 0 ≤ pA := mul_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _)
    set pC := gaussianPDFReal (Real.sqrt ρ * w.1) (v_c / 2).toNNReal u.1 *
      gaussianPDFReal (Real.sqrt ρ * w.2) (v_c / 2).toNNReal u.2.1
    have hpC_nn : 0 ≤ pC := mul_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _)
    have hpC_le : pC ≤ (Real.pi * v_c)⁻¹ := gaussianPDFReal_half_mul_le _ _ hc u.1 u.2.1
    set s1 := Real.sqrt (1 - ρ) * (Real.sqrt ((r + w.1) ^ 2 + w.2 ^ 2) - r)
    set s2 := Real.sqrt (1 - ρ) * w.1
    rw [Real.norm_eq_abs, show pA * (pC * gaussianPDFReal s1 v_r.toNNReal u.2.2) -
        pA * (pC * gaussianPDFReal s2 v_r.toNNReal u.2.2) =
        pA * pC * (gaussianPDFReal s1 v_r.toNNReal u.2.2 -
          gaussianPDFReal s2 v_r.toNNReal u.2.2) by ring,
      abs_mul, abs_of_nonneg (mul_nonneg hpA hpC_nn)]
    have hgr_bd : |gaussianPDFReal s1 v_r.toNNReal u.2.2 - gaussianPDFReal s2 v_r.toNNReal u.2.2| ≤
        (Lr / r) * w.2 ^ 2 + (4 * Mr / r ^ 2) * w.1 ^ 2 := by
      by_cases hw : -r / 2 ≤ w.1
      · have hlip := abs_gaussianPDFReal_sub_le hr s1 s2 u.2.2
        have hsub : |s1 - s2| =
            Real.sqrt (1 - ρ) * |(Real.sqrt ((r + w.1) ^ 2 + w.2 ^ 2) - r) - w.1| := by
          dsimp only [s1, s2]; rw [← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        have hsq1 : Real.sqrt (1 - ρ) ≤ 1 := Real.sqrt_le_one.mpr (by linarith [hρ.1])
        have hshift := abs_envelope_shift_sub_le hrpos hw
        have h1' : Real.sqrt (1 - ρ) * |(Real.sqrt ((r + w.1) ^ 2 + w.2 ^ 2) - r) - w.1| ≤
            w.2 ^ 2 / r := by
          nlinarith [Real.sqrt_nonneg (1 - ρ),
            abs_nonneg ((Real.sqrt ((r + w.1) ^ 2 + w.2 ^ 2) - r) - w.1)]
        have hLr : 0 < Lr := by positivity
        have hnn : 0 ≤ (4 * Mr / r ^ 2) * w.1 ^ 2 := by positivity
        rw [hsub] at hlip
        have : Lr * (w.2 ^ 2 / r) = (Lr / r) * w.2 ^ 2 := by ring
        nlinarith
      · push Not at hw
        have habs_le : |gaussianPDFReal s1 v_r.toNNReal u.2.2 -
            gaussianPDFReal s2 v_r.toNNReal u.2.2| ≤ Mr := by
          rw [abs_le]
          constructor <;> linarith [gaussianPDFReal_le_inv_sqrt s1 hr u.2.2,
            gaussianPDFReal_le_inv_sqrt s2 hr u.2.2,
            gaussianPDFReal_nonneg s1 v_r.toNNReal u.2.2,
            gaussianPDFReal_nonneg s2 v_r.toNNReal u.2.2]
        have hratio : 1 ≤ 4 * w.1 ^ 2 / r ^ 2 := (one_le_div (by positivity)).mpr (by nlinarith)
        have hMr : 0 < Mr := by positivity
        have hnn : 0 ≤ (Lr / r) * w.2 ^ 2 := by positivity
        have : Mr * (4 * w.1 ^ 2 / r ^ 2) = (4 * Mr / r ^ 2) * w.1 ^ 2 := by ring
        nlinarith
    have hmul := (mul_le_mul_of_nonneg_left hgr_bd (mul_nonneg hpA hpC_nn)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpC_le hpA)
        (by positivity : 0 ≤ (Lr / r) * w.2 ^ 2 + (4 * Mr / r ^ 2) * w.1 ^ 2))
    exact hmul.trans_eq (by dsimp only [pA]; ring)
  calc
    ‖∫ w : ℝ × ℝ, _‖ ≤ ∫ w : ℝ × ℝ, ‖_‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ w : ℝ × ℝ, (Real.pi * v_c)⁻¹ *
          ((Lr / r) * (gA w.1 * (gA w.2 * w.2 ^ 2)) +
          (4 * Mr / r ^ 2) * ((gA w.1 * w.1 ^ 2) * gA w.2)) :=
        integral_mono (hI1.sub hI2).norm (((h1.const_mul _).add (h2.const_mul _)).const_mul _) hpt
    _ = (Real.pi * v_c)⁻¹ * (Lr * (v_A / 2) / r + 4 * Mr * (v_A / 2) / r ^ 2) := by
        rw [integral_const_mul, integral_add (h1.const_mul _) (h2.const_mul _),
          integral_const_mul, integral_const_mul, Measure.volume_eq_prod,
          integral_prod_mul (f := gA) (g := fun x ↦ gA x * x ^ 2),
          integral_prod_mul (f := fun x ↦ gA x * x ^ 2) (g := gA),
          integral_gaussianPDFReal_eq_one 0 (toNNReal_half_ne_zero hA), hsq_val]
        ring
    _ ≤ K / r := by
        have hdiv : 4 * Mr * (v_A / 2) / r ^ 2 ≤ 4 * Mr * (v_A / 2) / r :=
          div_le_div_of_nonneg_left (by positivity) hrpos (by nlinarith)
        rw [show K / r = (Real.pi * v_c)⁻¹ * (Lr * (v_A / 2) / r + 4 * Mr * (v_A / 2) / r) by
          dsimp only [K]; ring]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- Uniform convergence of the 3D conditional differential entropy `jointCondEntropy3D` to the
closed-form limiting Gaussian entropy `limCondEntropy3D` as $r \to \infty$, uniformly over all
$\rho \in [0, 1]$. -/
theorem uniform_tendsto_jointCondEntropy3D {v_A v_c v_r : ℝ}
    (hA : 0 < v_A) (hc : 0 < v_c) (hr : 0 < v_r) :
    ∀ ε > 0, ∃ R₀ : ℝ, 0 ≤ R₀ ∧ ∀ r ≥ R₀, ∀ ρ ∈ Set.Icc (0 : ℝ) 1,
      |jointCondEntropy3D ρ v_A v_c v_r r - limCondEntropy3D ρ v_A v_c v_r| < ε := by
  set vmax := max (v_c / 2) v_r
  have hvmax : 0 < vmax := lt_of_lt_of_le hr (le_max_right _ _)
  set vmin := min (v_c / 2) v_r
  have hvmin : 0 < vmin := lt_min (half_pos hc) hr
  set C₀ := (Real.pi * v_c * Real.sqrt (2 * Real.pi * v_r))⁻¹
  have hC₀ : 0 < C₀ := inv_pos.mpr (by positivity)
  set c₁ := (2 * (v_A + vmax))⁻¹
  have hc₁ : 0 < c₁ := inv_pos.mpr (by positivity)
  set C₂ := |Real.log (C₀ * (vmin / (v_A + vmin)))| + |Real.log C₀| + vmin⁻¹ + 1
  let G : ℝ × ℝ × ℝ → ℝ := fun u ↦
    2 * C₀ * C₂ * ((1 + u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2) *
      Real.exp (-c₁ * (u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2)))
  have hG_int : Integrable G := (integrable_poly_mul_exp_3d hc₁).const_mul (2 * C₀ * C₂)
  obtain ⟨K, hK, hrate⟩ := exists_uniform_density_rate hA hc hr
  intro ε hε
  let B : ℕ → Set (ℝ × ℝ × ℝ) := fun n ↦
    Set.Icc (-(n : ℝ)) n ×ˢ (Set.Icc (-(n : ℝ)) n ×ˢ Set.Icc (-(n : ℝ)) n)
  have hB_meas : ∀ n, MeasurableSet (B n) := fun n ↦
    measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)
  have htail_tendsto : Tendsto (fun n : ℕ ↦ ∫ u in (B n)ᶜ, 2 * G u) atTop (𝓝 0) := by
    have hrew : (fun n : ℕ ↦ ∫ u in (B n)ᶜ, 2 * G u) =
        fun n ↦ ∫ u : ℝ × ℝ × ℝ, (B n)ᶜ.indicator (fun x ↦ 2 * G x) u := by
      ext n; exact (integral_indicator (hB_meas n).compl).symm
    rw [hrew, show (0 : ℝ) = ∫ _ : ℝ × ℝ × ℝ, (0 : ℝ) by simp]
    refine tendsto_integral_of_dominated_convergence (fun u ↦ 2 * G u)
      (fun n ↦ (hG_int.const_mul 2).aestronglyMeasurable.indicator (hB_meas n).compl)
      (hG_int.const_mul 2) (fun n ↦ ae_of_all _ fun u ↦ ?_) (ae_of_all _ fun u ↦ ?_)
    · rw [Real.norm_eq_abs]
      by_cases hu : u ∈ (B n)ᶜ
      · rw [Set.indicator_of_mem hu, abs_of_nonneg (by dsimp only [G]; positivity)]
      · rw [Set.indicator_of_notMem hu, abs_zero]; dsimp only [G]; positivity
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop
        (Nat.ceil (max |u.1| (max |u.2.1| |u.2.2|)))] with n hn
      have hmem : u ∈ B n := ⟨
        abs_le.mp ((le_max_left _ _).trans ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn))),
        abs_le.mp (((le_max_left _ _).trans (le_max_right _ _)).trans
          ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn))),
        abs_le.mp (((le_max_right _ _).trans (le_max_right _ _)).trans
          ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn)))⟩
      rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hmem)]
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    (htail_tendsto.eventually (Metric.ball_mem_nhds 0 (half_pos hε)))
  set N := max N₀ 1
  have hN_pos : (0 : ℝ) < (N : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _))
  have htail_lt : ∫ u in (B N)ᶜ, 2 * G u < ε / 2 := by
    have hmem := hN₀ N (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (setIntegral_nonneg (hB_meas N).compl (fun u _ ↦ by dsimp only [G]; positivity))] at hmem
    exact hmem
  have hvol_B : (volume (B N)).toReal = (2 * (N : ℝ)) ^ 3 := by
    have hIcc : (volume (Set.Icc (-(N : ℝ)) (N : ℝ))).toReal = 2 * (N : ℝ) := by
      rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
    rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod,
      ENNReal.toReal_mul, ENNReal.toReal_mul, hIcc]; ring
  have hvol_pos : 0 < (volume (B N)).toReal := by rw [hvol_B]; positivity
  have hvol_ne_top : volume (B N) ≠ ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
      (ENNReal.mul_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
        (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
  have huc : UniformContinuousOn (fun t : ℝ ↦ t * Real.log t) (Set.Icc 0 C₀) :=
    isCompact_Icc.uniformContinuousOn_of_continuous Real.continuous_mul_log.continuousOn
  set η := ε / (4 * (volume (B N)).toReal)
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc η (by positivity)
  refine ⟨max 1 (K / δ + 1), by positivity, ?_⟩
  intro r hrR ρ hρ
  have hr1 : 1 ≤ r := (le_max_left _ _).trans hrR
  have hr0 : 0 ≤ r := by linarith
  have hKr_lt : K / r < δ := by
    have hr_gt : K / δ < r := by linarith [le_max_right (1 : ℝ) (K / δ + 1)]
    rw [div_lt_iff₀ (by linarith : 0 < r)]
    rw [div_lt_iff₀ hδ] at hr_gt
    linarith
  set q := jointCondDensity3D ρ v_A v_c v_r r
  set l := limJointCondDensity3D ρ v_A v_c v_r
  have hq_int : Integrable (fun u : ℝ × ℝ × ℝ ↦ q u * Real.log (q u)) :=
    integrable_jointCondDensity3D_mul_log hρ.1 hρ.2 hA hc hr hr0
  have hl_int : Integrable (fun u : ℝ × ℝ × ℝ ↦ l u * Real.log (l u)) := by
    dsimp only [l]; simp_rw [limJointCondDensity3D_eq_smoothed]
    exact integrable_smoothedDensity3D_mul_log hA hc hr (limSig_continuous ρ)
      (limSig_sq_le hρ.1 hρ.2)
  have hdiff_eq : jointCondEntropy3D ρ v_A v_c v_r r - limCondEntropy3D ρ v_A v_c v_r =
      ∫ u : ℝ × ℝ × ℝ, (l u * Real.log (l u) - q u * Real.log (q u)) := by
    rw [jointCondEntropy3D_def, ← neg_integral_limJointCondDensity3D_mul_log hρ.1 hρ.2 hA hc hr,
      integral_sub hl_int hq_int]; ring
  rw [hdiff_eq, ← Real.norm_eq_abs]
  have hdiff_int := hl_int.sub hq_int
  have hbox : ∫ u in B N, ‖l u * Real.log (l u) - q u * Real.log (q u)‖ ≤
      η * (volume (B N)).toReal := by
    calc
      _ ≤ ∫ _ in B N, η := by
        refine integral_mono hdiff_int.norm.integrableOn (integrableOn_const hvol_ne_top)
          (fun u ↦ ?_)
        have hq_mem : q u ∈ Set.Icc 0 C₀ :=
          ⟨(jointCondDensity3D_pos hA hc hr u).le, jointCondDensity3D_le hA hc hr u⟩
        have hl_mem : l u ∈ Set.Icc 0 C₀ := by
          dsimp only [l]; rw [limJointCondDensity3D_eq_smoothed]
          exact ⟨(smoothedDensity3D_pos hA hc hr (limSig_continuous ρ) u).le,
            smoothedDensity3D_le hA hc hr (limSig_continuous ρ) u⟩
        have hdist : dist (l u) (q u) < δ := by
          rw [Real.dist_eq, abs_sub_comm]; exact (hrate r hr1 ρ hρ u).trans_lt hKr_lt
        rw [Real.norm_eq_abs]
        simpa only [Real.dist_eq] using (hδ_uc _ hl_mem _ hq_mem hdist).le
      _ = η * (volume (B N)).toReal := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
  have hcomp : ∫ u in (B N)ᶜ, ‖l u * Real.log (l u) - q u * Real.log (q u)‖ ≤
      ∫ u in (B N)ᶜ, 2 * G u := by
    refine integral_mono hdiff_int.norm.integrableOn (hG_int.const_mul 2).integrableOn (fun u ↦ ?_)
    have hq_bd : ‖q u * Real.log (q u)‖ ≤ G u := by
      dsimp only [q]
      rw [jointCondDensity3D_eq_smoothed, Real.norm_eq_abs, abs_mul,
        abs_of_pos (smoothedDensity3D_pos hA hc hr (exactSig_continuous ρ r) u)]
      have hsq_e := exactSig_sq_le hρ.1 hρ.2 hr0
      exact (mul_le_mul
        (smoothedDensity3D_le_exp hA hc hr (exactSig_continuous ρ r) hsq_e u)
        (abs_log_smoothedDensity3D_le hA hc hr (exactSig_continuous ρ r) hsq_e u)
        (abs_nonneg _) (by positivity)).trans_eq (by dsimp only [G]; ring)
    have hl_bd : ‖l u * Real.log (l u)‖ ≤ G u := by
      dsimp only [l]
      rw [limJointCondDensity3D_eq_smoothed, Real.norm_eq_abs, abs_mul,
        abs_of_pos (smoothedDensity3D_pos hA hc hr (limSig_continuous ρ) u)]
      have hsq_l := limSig_sq_le hρ.1 hρ.2
      exact (mul_le_mul
        (smoothedDensity3D_le_exp hA hc hr (limSig_continuous ρ) hsq_l u)
        (abs_log_smoothedDensity3D_le hA hc hr (limSig_continuous ρ) hsq_l u)
        (abs_nonneg _) (by positivity)).trans_eq (by dsimp only [G]; ring)
    exact (norm_sub_le _ _).trans (by linarith)
  have hη_mul : η * (volume (B N)).toReal = ε / 4 := by dsimp only [η]; field_simp
  calc
    ‖∫ u : ℝ × ℝ × ℝ, _‖ ≤ ∫ u : ℝ × ℝ × ℝ, ‖_‖ := norm_integral_le_integral_norm _
    _ = (∫ u in B N, ‖_‖) + (∫ u in (B N)ᶜ, ‖_‖) :=
        (integral_add_compl (hB_meas N) hdiff_int.norm).symm
    _ ≤ η * (volume (B N)).toReal + ∫ u in (B N)ᶜ, 2 * G u := add_le_add hbox hcomp
    _ < ε / 4 + ε / 2 := by rw [hη_mul]; linarith
    _ < ε := by linarith

end Papers.arxiv_2203_00909
