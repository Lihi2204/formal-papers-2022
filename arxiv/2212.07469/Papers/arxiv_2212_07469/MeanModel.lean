module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwangjun Ahn, Sébastien Bubeck, Sinho
   Chewi, Yin Tat Lee, Felipe Suarez, Yi Zhang, "Learning threshold neurons via the "edge of
   stability"", arXiv:2212.07469 (v1), https://arxiv.org/abs/2212.07469v1. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Gaussian.SmoothedRelu
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import TauCeti.Analysis.Calculus.Gradient

import PaperLib.Probability.GaussianTail.TaylorBounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Mean Model for Threshold Neuron Learning

This module formalizes the two-layer ReLU threshold network, the symmetrized logistic loss, the
mean model gradient descent dynamics, the conserved quantity of the mean model gradient flow, the
sharp phase transition between the gradient flow regime ($\eta < 8\pi / d^2$) and the edge of
stability regime ($\eta > 8\pi / d^2$), the Hessian spectrum at global minimizers, and concrete
intended-domain non-vacuity witnesses, in Lean with standard axioms.

## Main declarations

- `Papers.arxiv_2212_07469.reluNet`: two-layer ReLU threshold network.
- `Papers.arxiv_2212_07469.symLogisticLoss`: symmetrized logistic loss $\ell_{\mathrm{sym}}$
  and its derivative, smoothness, Lipschitz, quadratic curvature, and third-derivative bounds.
- `Papers.arxiv_2212_07469.smoothedRelu_formula`,
  `Papers.arxiv_2212_07469.deriv_smoothedRelu_eq_cdf`: Gaussian-smoothed ReLU identities.
- `Papers.arxiv_2212_07469.meanModelWeightIter`, `Papers.arxiv_2212_07469.meanModelIter`,
  `Papers.arxiv_2212_07469.meanModelWeightIter_sum_eq`,
  `Papers.arxiv_2212_07469.meanModelB_antitone`: discrete-time mean model recursions and
  monotonicity of the bias iterates.
- `Papers.arxiv_2212_07469.meanModelKappa`, `Papers.arxiv_2212_07469.conserved_mean_model`,
  `Papers.arxiv_2212_07469.gf_mean_model_limit_theta`: conserved quantity and limiting bias for
  the continuous-time mean model gradient flow.
- `Papers.arxiv_2212_07469.meanModel_gf_regime`,
  `Papers.arxiv_2212_07469.meanModelB_converges`,
  `Papers.arxiv_2212_07469.meanModel_eos_regime`,
  `Papers.arxiv_2212_07469.meanModel_eos_regime_ten_pi`: phase transition between the gradient
  flow regime and the edge of stability threshold-learning regime.
- `Papers.arxiv_2212_07469.meanModelFullObj`,
  `Papers.arxiv_2212_07469.eigenvalues_meanModelFullHessian_zero`,
  `Papers.arxiv_2212_07469.eigenvalues_meanModelFullHessian_zero_at_zero`,
  `Papers.arxiv_2212_07469.meanModelFullObj_globalMin_hessian`: gradient vanishing and top
  Hessian eigenvalue $\frac{1}{2} d^2 g(b_\star)^2$ (and $d^2 / (4\pi)$ at $b_\star = 0$) at
  global minimizers.
- `Papers.arxiv_2212_07469.meanModel_gf_regime_witness`,
  `Papers.arxiv_2212_07469.meanModel_eos_regime_witness`: concrete non-vacuity witnesses.

## Source correspondence

`main_neurips.tex` (`arXiv:2212.07469v1`):
- Section 1.1: `reluNet`, `reluNet_def`, `reluNet_apply`.
- Section 4.1–4.3 & Appendix B:
  `symLogisticLoss`, `smoothedRelu_formula`, `deriv_smoothedRelu_eq_cdf`, `meanModelWeightIter`,
  `meanModelIter`, `meanModelWeightIter_sum_eq`, `meanModelB_antitone`, `meanModelKappa`,
  `conserved_mean_model`, `gf_mean_model_limit_theta`.
- Section 4.3 & Appendix D (`\label{thm:GF_MM}`, Hessian Remark):
  `abs_cdf_gaussianReal_le_one`, `abs_deriv_symLogisticLoss_le_half`,
  `le_deriv_symLogisticLoss_div`, `deriv_deriv_symLogisticLoss_zero`,
  `deriv_deriv_deriv_symLogisticLoss`, `abs_deriv_symLogisticLoss_le_quarter_abs`,
  `meanModel_gf_regime`, `meanModelB_converges`, `meanModel_eos_regime`,
  `meanModel_eos_regime_ten_pi`, `meanModelFullObj`, `eigenvalues_meanModelFullHessian_zero`,
  `eigenvalues_meanModelFullHessian_zero_at_zero`, `meanModelFullObj_globalMin_hessian`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory
open scoped ContDiff RealInnerProductSpace Topology NNReal

namespace Papers.arxiv_2212_07469

/-! ### ReLU threshold network -/

/-- Two-layer ReLU network $f(x; a^-, a^+, b) = a^- \sum_{i=1}^d \max(-x_i + b, 0) +
a^+ \sum_{i=1}^d \max(x_i + b, 0)$. -/
def reluNet (d : ℕ) (aMinus aPlus b : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  aMinus * ∑ i, max (-x i + b) 0 + aPlus * ∑ i, max (x i + b) 0

/-- Defining formula for `Papers.arxiv_2212_07469.reluNet`. -/
theorem reluNet_def (d : ℕ) (aMinus aPlus b : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    reluNet d aMinus aPlus b x =
      aMinus * ∑ i, max (-x i + b) 0 + aPlus * ∑ i, max (x i + b) 0 := by rfl

/-- Evaluation lemma for `Papers.arxiv_2212_07469.reluNet`. -/
@[simp] theorem reluNet_apply (d : ℕ) (aMinus aPlus b : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    reluNet d aMinus aPlus b x =
      aMinus * ∑ i, max (-x i + b) 0 + aPlus * ∑ i, max (x i + b) 0 := by rfl

/-! ### Symmetrized logistic loss and analytic bounds -/

/-- Symmetrized logistic loss
$\ell_{\mathrm{sym}}(s) = \frac{1}{2}\log(1 + e^{-s}) + \frac{1}{2}\log(1 + e^s)$. -/
def symLogisticLoss (s : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (1 + Real.exp (-s)) + (1 / 2 : ℝ) * Real.log (1 + Real.exp s)

/-- Defining formula for `Papers.arxiv_2212_07469.symLogisticLoss`. -/
theorem symLogisticLoss_def (s : ℝ) : symLogisticLoss s =
    (1 / 2 : ℝ) * Real.log (1 + Real.exp (-s)) + (1 / 2 : ℝ) * Real.log (1 + Real.exp s) := by rfl

/-- Even symmetry of `Papers.arxiv_2212_07469.symLogisticLoss`. -/
theorem symLogisticLoss_even (s : ℝ) : symLogisticLoss (-s) = symLogisticLoss s := by
  simp only [symLogisticLoss_def, neg_neg]; ring

private lemma one_add_exp_ne_zero (s : ℝ) : 1 + Real.exp s ≠ 0 := by positivity

/-- Derivative of `Papers.arxiv_2212_07469.symLogisticLoss` at every $s \in \mathbb{R}$. -/
theorem hasDerivAt_symLogisticLoss (s : ℝ) :
    HasDerivAt symLogisticLoss ((1 / 2 : ℝ) * (Real.exp s - 1) / (Real.exp s + 1)) s := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp (-t)) (-Real.exp (-s)) s := by
    simpa using ((hasDerivAt_id s).neg.exp).const_add 1
  have h2 : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp t) (Real.exp s) s := by
    simpa using (Real.hasDerivAt_exp s).const_add 1
  refine (((h1.log (one_add_exp_ne_zero (-s))).const_mul (1 / 2 : ℝ)).add
    ((h2.log (one_add_exp_ne_zero s)).const_mul (1 / 2 : ℝ))).congr_deriv ?_
  have hden' := one_add_exp_ne_zero (-s); rw [Real.exp_neg] at hden' ⊢
  field_simp [Real.exp_ne_zero s, (by positivity : Real.exp s + 1 ≠ 0), hden']; ring

/-- Pointwise `deriv` formula for `Papers.arxiv_2212_07469.symLogisticLoss`. -/
theorem deriv_symLogisticLoss (s : ℝ) :
    deriv symLogisticLoss s = (1 / 2 : ℝ) * (Real.exp s - 1) / (Real.exp s + 1) :=
  (hasDerivAt_symLogisticLoss s).deriv

/-- `deriv symLogisticLoss 0 = 0`. -/
@[simp] theorem deriv_symLogisticLoss_zero : deriv symLogisticLoss 0 = 0 := by
  simp [deriv_symLogisticLoss]

/-- Odd symmetry of `deriv symLogisticLoss`. -/
theorem deriv_symLogisticLoss_neg (s : ℝ) :
    deriv symLogisticLoss (-s) = -deriv symLogisticLoss s := by
  rw [deriv_symLogisticLoss, deriv_symLogisticLoss, Real.exp_neg]
  field_simp [Real.exp_ne_zero s, (by positivity : (Real.exp s)⁻¹ + 1 ≠ 0),
    (by positivity : Real.exp s + 1 ≠ 0)]; ring

/-- Smoothness ($C^n$ for all $n$) of `Papers.arxiv_2212_07469.symLogisticLoss`. -/
@[fun_prop] theorem contDiff_symLogisticLoss {n : WithTop ℕ∞} : ContDiff ℝ n symLogisticLoss :=
  (contDiff_const.mul ((contDiff_const.add (Real.contDiff_exp.comp contDiff_neg)).log
    fun t ↦ one_add_exp_ne_zero (-t))).add
    (contDiff_const.mul ((contDiff_const.add Real.contDiff_exp).log one_add_exp_ne_zero))

/-- Second derivative of `Papers.arxiv_2212_07469.symLogisticLoss`. -/
theorem hasDerivAt_deriv_symLogisticLoss (s : ℝ) :
    HasDerivAt (deriv symLogisticLoss) (Real.exp s / (Real.exp s + 1) ^ 2) s := by
  rw [funext deriv_symLogisticLoss]
  have hnum : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * (Real.exp t - 1))
      ((1 / 2 : ℝ) * Real.exp s) s := by
    simpa using ((Real.hasDerivAt_exp s).sub_const 1).const_mul (1 / 2 : ℝ)
  have hden : HasDerivAt (fun t : ℝ ↦ Real.exp t + 1) (Real.exp s) s := by
    simpa using (Real.hasDerivAt_exp s).add_const 1
  refine (hnum.div hden (by positivity)).congr_deriv ?_
  field_simp [(by positivity : Real.exp s + 1 ≠ 0)]; ring

/-- Pointwise second derivative of `Papers.arxiv_2212_07469.symLogisticLoss`. -/
theorem deriv_deriv_symLogisticLoss (s : ℝ) :
    deriv (deriv symLogisticLoss) s = Real.exp s / (Real.exp s + 1) ^ 2 :=
  (hasDerivAt_deriv_symLogisticLoss s).deriv

/-- Property (iii): $\ell_{\mathrm{sym}}''(0) = 1/4$. -/
theorem deriv_deriv_symLogisticLoss_zero : deriv (deriv symLogisticLoss) 0 = 1 / 4 := by
  rw [deriv_deriv_symLogisticLoss, Real.exp_zero]; norm_num

/-- Third derivative `HasDerivAt` for `Papers.arxiv_2212_07469.symLogisticLoss`. -/
theorem hasDerivAt_deriv_deriv_symLogisticLoss (s : ℝ) :
    HasDerivAt (deriv (deriv symLogisticLoss))
      (-(Real.exp s * (Real.exp s - 1)) / (Real.exp s + 1) ^ 3) s := by
  rw [funext deriv_deriv_symLogisticLoss]
  have hden1 : HasDerivAt (fun t : ℝ ↦ Real.exp t + 1) (Real.exp s) s := by
    simpa using (Real.hasDerivAt_exp s).add_const 1
  refine ((Real.hasDerivAt_exp s).div (by simpa [mul_assoc] using hden1.fun_pow 2 :
      HasDerivAt (fun t : ℝ ↦ (Real.exp t + 1) ^ 2) (2 * (Real.exp s + 1) * Real.exp s) s)
    (by positivity)).congr_deriv ?_
  field_simp [(by positivity : (Real.exp s + 1) ^ 2 ≠ 0), (by positivity : Real.exp s + 1 ≠ 0)]
  ring

/-- Property (iv): $\ell_{\mathrm{sym}}'''(s) = -e^s (e^s - 1) / (e^s + 1)^3$. -/
theorem deriv_deriv_deriv_symLogisticLoss (s : ℝ) :
    deriv (deriv (deriv symLogisticLoss)) s =
      -(Real.exp s * (Real.exp s - 1)) / (Real.exp s + 1) ^ 3 :=
  (hasDerivAt_deriv_deriv_symLogisticLoss s).deriv

/-- Property (iv) sign on $(0, \infty)$: $\ell_{\mathrm{sym}}'''(s) < 0$ for $s > 0$. -/
theorem deriv_deriv_deriv_symLogisticLoss_neg_of_pos {s : ℝ} (hs : 0 < s) :
    deriv (deriv (deriv symLogisticLoss)) s < 0 := by
  rw [deriv_deriv_deriv_symLogisticLoss]
  exact div_neg_of_neg_of_pos (by nlinarith [Real.one_lt_exp_iff.mpr hs, Real.exp_pos s])
    (by positivity)

/-- Property (iv) sign on $(-\infty, 0)$: $\ell_{\mathrm{sym}}'''(s) > 0$ for $s < 0$. -/
theorem deriv_deriv_deriv_symLogisticLoss_pos_of_neg {s : ℝ} (hs : s < 0) :
    0 < deriv (deriv (deriv symLogisticLoss)) s := by
  rw [deriv_deriv_deriv_symLogisticLoss]
  exact div_pos (by nlinarith [Real.exp_lt_one_iff.mpr hs, Real.exp_pos s]) (by positivity)

/-- Property (i): $|\Phi(b)| \le 1$ for all $b \in \mathbb{R}$. -/
theorem abs_cdf_gaussianReal_le_one (b : ℝ) : |cdf (gaussianReal 0 1) b| ≤ 1 := by
  rw [abs_of_pos (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero b)]
  exact (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero b).le

/-- Property (i): $0 < g'(b) \le 1$ for all $b \in \mathbb{R}$. -/
theorem deriv_smoothedRelu_pos_le_one (b : ℝ) :
    0 < deriv smoothedRelu b ∧ deriv smoothedRelu b ≤ 1 := by
  rw [deriv_smoothedRelu]
  exact ⟨TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero b,
    (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero b).le⟩

/-- Property (ii): $|\ell_{\mathrm{sym}}'(s)| \le 1/2$ for all $s \in \mathbb{R}$. -/
theorem abs_deriv_symLogisticLoss_le_half (s : ℝ) : |deriv symLogisticLoss s| ≤ 1 / 2 := by
  have hden : 0 < Real.exp s + 1 := by positivity
  have he := Real.exp_pos s
  rw [deriv_symLogisticLoss, abs_div, abs_of_pos hden, div_le_iff₀ hden, abs_le]
  constructor <;> linarith

private lemma le_deriv_symLogisticLoss_div_pos {s : ℝ} (hs : 0 < s) :
    (1 / 8 : ℝ) * (if |s| ≤ 2 then 1 else 2 / |s|) ≤ deriv symLogisticLoss s / s := by
  rw [abs_of_pos hs, deriv_symLogisticLoss]; have hden_pos : 0 < Real.exp s + 1 := by positivity
  split_ifs with hs2
  · let h : ℝ → ℝ := fun u ↦ (4 - u) * Real.exp u - (4 + u)
    let h' : ℝ → ℝ := fun u ↦ (3 - u) * Real.exp u - 1
    have hderiv : ∀ u ∈ Ioo 0 s, HasDerivAt h (h' u) u := fun u _ ↦
      ((((by simpa using (hasDerivAt_id u).const_sub 4 : HasDerivAt (fun t : ℝ ↦ 4 - t) _ u).mul
        (Real.hasDerivAt_exp u)).sub (by simpa using (hasDerivAt_id u).const_add 4 :
          HasDerivAt (fun t : ℝ ↦ 4 + t) _ u)).congr_deriv (by dsimp [h']; ring))
    obtain ⟨c, hc, hslope⟩ :=
      exists_hasDerivAt_eq_slope h h' hs (by fun_prop : Continuous h).continuousOn hderiv
    have h'c : 0 ≤ h' c := by dsimp [h']; nlinarith [Real.one_le_exp hc.1.le, hc.2.le.trans hs2]
    rw [show h 0 = 0 by simp [h], sub_zero, sub_zero] at hslope
    have hhs : 0 ≤ h s := by
      have hmul := mul_nonneg h'c hs.le; rwa [hslope, div_mul_cancel₀ _ hs.ne'] at hmul
    dsimp [h] at hhs; rw [mul_one, le_div_iff₀ hs, le_div_iff₀ hden_pos]; linarith
  · rw [not_le] at hs2
    have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
    have h2 : (4 : ℝ) < Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
    have h3 : (3 : ℝ) ≤ Real.exp s := (h2.trans (Real.exp_lt_exp.mpr hs2)).le.trans' (by norm_num)
    rw [show (1 / 8 : ℝ) * (2 / s) = (1 / 4 : ℝ) / s by ring, div_le_div_iff_of_pos_right hs,
      le_div_iff₀ hden_pos]; linarith

/-- Property (ii): $\ell_{\mathrm{sym}}'(s)/s \ge \frac{1}{8} \min(1, 2/|s|)$ for $s \ne 0$. -/
theorem le_deriv_symLogisticLoss_div {s : ℝ} (hs : s ≠ 0) :
    (1 / 8 : ℝ) * (if |s| ≤ 2 then 1 else 2 / |s|) ≤ deriv symLogisticLoss s / s := by
  rcases lt_or_gt_of_ne hs with hs_neg | hs_pos
  · have heq : deriv symLogisticLoss (-s) / (-s) = deriv symLogisticLoss s / s := by
      rw [deriv_symLogisticLoss_neg, neg_div_neg_eq]
    simpa [abs_neg, heq] using le_deriv_symLogisticLoss_div_pos (neg_pos.mpr hs_neg)
  · exact le_deriv_symLogisticLoss_div_pos hs_pos

/-- Nonnegativity of `deriv symLogisticLoss s` for $s \ge 0$. -/
theorem deriv_symLogisticLoss_nonneg_of_nonneg {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ deriv symLogisticLoss s := by
  rw [deriv_symLogisticLoss]; exact div_nonneg (by linarith [Real.one_le_exp hs]) (by positivity)

/-- Sign-product nonnegativity: $0 \le \ell_{\mathrm{sym}}'(s) \cdot s$ for all
$s \in \mathbb{R}$. -/
theorem deriv_symLogisticLoss_mul_nonneg (s : ℝ) : 0 ≤ deriv symLogisticLoss s * s := by
  rcases le_total 0 s with hs | hs
  · exact mul_nonneg (deriv_symLogisticLoss_nonneg_of_nonneg hs) hs
  · simpa [deriv_symLogisticLoss_neg] using mul_nonneg
      (deriv_symLogisticLoss_nonneg_of_nonneg (neg_nonneg.mpr hs)) (neg_nonneg.mpr hs)

private lemma deriv_symLogisticLoss_le_quarter_of_nonneg {s : ℝ} (hs : 0 ≤ s) :
    deriv symLogisticLoss s ≤ (1 / 4 : ℝ) * s := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simp
  · have hcont : ContinuousOn (deriv symLogisticLoss) (Icc 0 s) := by
      rw [funext deriv_symLogisticLoss]
      exact (Continuous.div (by fun_prop) (by fun_prop) fun t ↦ by positivity).continuousOn
    obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope (deriv symLogisticLoss)
      (fun u ↦ Real.exp u / (Real.exp u + 1) ^ 2) hs_pos hcont
      (fun u _ ↦ hasDerivAt_deriv_symLogisticLoss u)
    have hle : Real.exp c / (Real.exp c + 1) ^ 2 ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [sq_nonneg (Real.exp c - 1)]
    rw [deriv_symLogisticLoss_zero, sub_zero, sub_zero, eq_div_iff hs_pos.ne'] at hslope; nlinarith

/-- Property (iv) bound: $|\ell_{\mathrm{sym}}'(s)| \le \frac{1}{4}|s|$ for all
$s \in \mathbb{R}$. -/
theorem abs_deriv_symLogisticLoss_le_quarter_abs (s : ℝ) :
    |deriv symLogisticLoss s| ≤ (1 / 4 : ℝ) * |s| := by
  rcases le_total 0 s with hs | hs
  · rw [abs_of_nonneg (deriv_symLogisticLoss_nonneg_of_nonneg hs), abs_of_nonneg hs]
    exact deriv_symLogisticLoss_le_quarter_of_nonneg hs
  · rw [← neg_neg s, deriv_symLogisticLoss_neg, abs_neg, abs_neg]
    have ht : 0 ≤ -s := neg_nonneg.mpr hs
    rw [abs_of_nonneg (deriv_symLogisticLoss_nonneg_of_nonneg ht), abs_of_nonneg ht]
    exact deriv_symLogisticLoss_le_quarter_of_nonneg ht

/-- Strict monotonicity of `deriv symLogisticLoss` on $\mathbb{R}$. -/
theorem strictMono_deriv_symLogisticLoss : StrictMono (deriv symLogisticLoss) :=
  strictMono_of_hasDerivAt_pos hasDerivAt_deriv_symLogisticLoss fun _ ↦ by positivity

/-! ### Smoothed ReLU identities -/

/-- Closed form of the Gaussian-smoothed ReLU: $g(b) = \phi(b) + b\,\Phi(b)$. -/
theorem smoothedRelu_formula (b : ℝ) :
    smoothedRelu b = gaussianPDFReal 0 1 b + b * cdf (gaussianReal 0 1) b :=
  smoothedRelu_eq_gaussianPDFReal_add_mul_cdf b

/-- Derivative of the Gaussian-smoothed ReLU: $g'(b) = \Phi(b)$. -/
theorem deriv_smoothedRelu_eq_cdf (b : ℝ) :
    deriv smoothedRelu b = cdf (gaussianReal 0 1) b := deriv_smoothedRelu b

private lemma gaussianPDFReal_zero_one_eq_smul (u : ℝ) :
    gaussianPDFReal 0 1 u = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-u ^ 2 / 2) := by
  rw [TauCeti.Probability.gaussianPDFReal_zero_one, show -(u ^ 2 / 2) = -u ^ 2 / 2 by ring]

private lemma zero_point_zero_eight_lt_smoothedRelu_neg_one :
    (0.08 : ℝ) < smoothedRelu (-1) := by
  have hrepr : smoothedRelu (-1) =
      (Real.sqrt (2 * Real.pi))⁻¹ *
        (Real.exp (-(1 / 2 : ℝ)) + ∫ u in (0 : ℝ)..(1 : ℝ), Real.exp (-u ^ 2 / 2)) - 1 / 2 := by
    rw [smoothedRelu_neg_eq_gaussianPDFReal_sub_mul_gaussianQ, one_mul,
      gaussianPDFReal_zero_one_eq_smul, gaussianQ_eq_half_sub_intervalIntegral]
    norm_num
    ring
  have hexp_lb : Real.expNegTaylorPoly 4 (1 / 2) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    simpa [one_div] using Real.expNegTaylorPoly_even_le_exp_neg 2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hint_lb : Real.gaussianTailTaylorPoly 4 1 ≤
      ∫ u in (0 : ℝ)..(1 : ℝ), Real.exp (-u ^ 2 / 2) := by
    simpa using Real.gaussianTailTaylorPoly_even_le_integral 2 (by norm_num : (0 : ℝ) ≤ 1)
  have hpoly1 : Real.expNegTaylorPoly 4 (1 / 2) = 29 / 48 := by
    norm_num [Real.expNegTaylorPoly_def, Finset.sum_range_succ, Nat.factorial]
  have hpoly2 : Real.gaussianTailTaylorPoly 4 1 = 479 / 560 := by
    norm_num [Real.gaussianTailTaylorPoly_def, Finset.sum_range_succ, Nat.factorial]
  have hsum_lb : (29 / 48 + 479 / 560 : ℝ) ≤
      Real.exp (-(1 / 2 : ℝ)) + ∫ u in (0 : ℝ)..(1 : ℝ), Real.exp (-u ^ 2 / 2) := by
    linarith
  have hsp : (0.3989422804 : ℝ) < (Real.sqrt (2 * Real.pi))⁻¹ := Real.inv_sqrt_two_pi_gt
  rw [hrepr]
  nlinarith

private lemma two_div_sqrt_ten_pi_lt_smoothedRelu_neg_0087 :
    2 / Real.sqrt (10 * Real.pi) < smoothedRelu (-0.087) := by
  set x : ℝ := 87 / 1000
  have hx_val : x = 87 / 1000 := rfl
  have hx_eq : (-0.087 : ℝ) = -x := by norm_num [x]
  have hs2p_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hs5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by positivity)
  have hsqrt10pi : Real.sqrt (10 * Real.pi) = Real.sqrt 5 * Real.sqrt (2 * Real.pi) := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 5)]
    congr 1
    ring
  have hrepr : smoothedRelu (-x) * Real.sqrt (2 * Real.pi) =
      Real.exp (-(x ^ 2 / 2)) + x * (∫ u in (0 : ℝ)..x, Real.exp (-u ^ 2 / 2)) -
        x / 2 * Real.sqrt (2 * Real.pi) := by
    rw [smoothedRelu_neg_eq_gaussianPDFReal_sub_mul_gaussianQ,
      gaussianPDFReal_zero_one_eq_smul, gaussianQ_eq_half_sub_intervalIntegral,
      show -x ^ 2 / 2 = -(x ^ 2 / 2) by ring]
    set s := Real.sqrt (2 * Real.pi)
    set E := Real.exp (-(x ^ 2 / 2))
    set I := ∫ u in (0 : ℝ)..x, Real.exp (-u ^ 2 / 2)
    have hs_inv : s⁻¹ * s = 1 := inv_mul_cancel₀ hs2p_pos.ne'
    calc
      (s⁻¹ * E - x * (1 / 2 - s⁻¹ * I)) * s =
          (s⁻¹ * s) * E + x * ((s⁻¹ * s) * I) - x / 2 * s := by ring
      _ = E + x * I - x / 2 * s := by rw [hs_inv, one_mul, one_mul]
  have hexp_lb : Real.expNegTaylorPoly 2 (x ^ 2 / 2) ≤ Real.exp (-(x ^ 2 / 2)) := by
    simpa using Real.expNegTaylorPoly_even_le_exp_neg 1 (by positivity)
  have hint_lb : Real.gaussianTailTaylorPoly 2 x ≤ ∫ u in (0 : ℝ)..x, Real.exp (-u ^ 2 / 2) := by
    simpa using Real.gaussianTailTaylorPoly_even_le_integral 1 (by norm_num [x])
  have hpoly1 : Real.expNegTaylorPoly 2 (x ^ 2 / 2) = 1 - x ^ 2 / 2 := by
    simp [Real.expNegTaylorPoly_def, Finset.sum_range_succ, Nat.factorial]
    ring
  have hpoly2 : Real.gaussianTailTaylorPoly 2 x = x - x ^ 3 / 6 := by
    simp [Real.gaussianTailTaylorPoly_def, Finset.sum_range_succ, Nat.factorial]
    ring
  have hsp_ub : Real.sqrt (2 * Real.pi) < 2.5066282747 := Real.sqrt_two_pi_lt
  have hnum_eval : (0.8947 : ℝ) < (1 - x ^ 2 / 2) + x * (x - x ^ 3 / 6) - x / 2 * 2.5066282747 := by
    norm_num [hx_val]
  have hlhs_lb : (0.8947 : ℝ) < smoothedRelu (-x) * Real.sqrt (2 * Real.pi) := by
    rw [hpoly1] at hexp_lb
    rw [hpoly2] at hint_lb
    nlinarith [hrepr, hx_val]
  have hrhs_lt : 2 / Real.sqrt 5 < (0.8947 : ℝ) := by
    rw [div_lt_iff₀ hs5_pos]
    have hsq : (2 : ℝ) ^ 2 < (0.8947 * Real.sqrt 5) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith
  have hprod : 2 / Real.sqrt 5 < smoothedRelu (-x) * Real.sqrt (2 * Real.pi) :=
    hrhs_lt.trans hlhs_lb
  rw [hx_eq, hsqrt10pi, div_lt_iff₀ (mul_pos hs5_pos hs2p_pos)]
  calc
    (2 : ℝ) = (2 / Real.sqrt 5) * Real.sqrt 5 := by
      rw [div_mul_cancel₀ _ hs5_pos.ne']
    _ < smoothedRelu (-x) * Real.sqrt (2 * Real.pi) * Real.sqrt 5 :=
      mul_lt_mul_of_pos_right hprod hs5_pos
    _ = smoothedRelu (-x) * (Real.sqrt 5 * Real.sqrt (2 * Real.pi)) := by ring

private lemma smoothedReluInv_two_div_sqrt_ten_pi_lt :
    smoothedReluInv (2 / Real.sqrt (10 * Real.pi)) < -0.087 := by
  have hpos : 0 < 2 / Real.sqrt (10 * Real.pi) := by positivity
  rw [smoothedReluInv_lt_iff hpos]
  exact two_div_sqrt_ten_pi_lt_smoothedRelu_neg_0087

/-! ### Mean model gradient descent dynamics -/

/-- Full-parameter mean model iteration `(a⁻_t, a⁺_t, b_t)`. -/
def meanModelWeightIter (d : ℕ) (η aMinus₀ aPlus₀ b₀ : ℝ) : ℕ → ℝ × ℝ × ℝ
  | 0 => (aMinus₀, aPlus₀, b₀)
  | t + 1 =>
    let (aM, aP, b) := meanModelWeightIter d η aMinus₀ aPlus₀ b₀ t
    let p := deriv symLogisticLoss ((d : ℝ) * (aM + aP) * smoothedRelu b)
    (aM - η * p * (d : ℝ) * smoothedRelu b, aP - η * p * (d : ℝ) * smoothedRelu b,
     b - η * p * (d : ℝ) * (aP + aM) * cdf (gaussianReal 0 1) b)

/-- Second-layer negative weight iterate $a^-_t$ in the mean model. -/
def meanModelAMinus (d : ℕ) (η aMinus₀ aPlus₀ b₀ : ℝ) (t : ℕ) : ℝ :=
  (meanModelWeightIter d η aMinus₀ aPlus₀ b₀ t).1

/-- Second-layer positive weight iterate $a^+_t$ in the mean model. -/
def meanModelAPlus (d : ℕ) (η aMinus₀ aPlus₀ b₀ : ℝ) (t : ℕ) : ℝ :=
  (meanModelWeightIter d η aMinus₀ aPlus₀ b₀ t).2.1

/-- First-layer bias iterate $b_t$ in the full-parameter mean model. -/
def meanModelWeightB (d : ℕ) (η aMinus₀ aPlus₀ b₀ : ℝ) (t : ℕ) : ℝ :=
  (meanModelWeightIter d η aMinus₀ aPlus₀ b₀ t).2.2

/-- Base case for `Papers.arxiv_2212_07469.meanModelAMinus`. -/
@[simp] theorem meanModelAMinus_zero (d : ℕ) (η aMinus₀ aPlus₀ b₀ : ℝ) :
    meanModelAMinus d η aMinus₀ aPlus₀ b₀ 0 = aMinus₀ := by rfl

/-- Base case for `Papers.arxiv_2212_07469.meanModelAPlus`. -/
@[simp] theorem meanModelAPlus_zero (d : ℕ) (η aMinus₀ aPlus₀ b₀ : ℝ) :
    meanModelAPlus d η aMinus₀ aPlus₀ b₀ 0 = aPlus₀ := by rfl

/-- Base case for `Papers.arxiv_2212_07469.meanModelWeightB`. -/
@[simp] theorem meanModelWeightB_zero (d : ℕ) (η aMinus₀ aPlus₀ b₀ : ℝ) :
    meanModelWeightB d η aMinus₀ aPlus₀ b₀ 0 = b₀ := by rfl

/-- Step recurrence for `Papers.arxiv_2212_07469.meanModelAMinus`. -/
@[simp] theorem meanModelAMinus_succ (d : ℕ) (η aMinus₀ aPlus₀ b₀ : ℝ) (t : ℕ) :
    meanModelAMinus d η aMinus₀ aPlus₀ b₀ (t + 1) =
      meanModelAMinus d η aMinus₀ aPlus₀ b₀ t - η * deriv symLogisticLoss ((d : ℝ) *
        (meanModelAMinus d η aMinus₀ aPlus₀ b₀ t + meanModelAPlus d η aMinus₀ aPlus₀ b₀ t) *
        smoothedRelu (meanModelWeightB d η aMinus₀ aPlus₀ b₀ t)) * (d : ℝ) *
        smoothedRelu (meanModelWeightB d η aMinus₀ aPlus₀ b₀ t) := by rfl

/-- Step recurrence for `Papers.arxiv_2212_07469.meanModelAPlus`. -/
@[simp] theorem meanModelAPlus_succ (d : ℕ) (η aMinus₀ aPlus₀ b₀ : ℝ) (t : ℕ) :
    meanModelAPlus d η aMinus₀ aPlus₀ b₀ (t + 1) =
      meanModelAPlus d η aMinus₀ aPlus₀ b₀ t - η * deriv symLogisticLoss ((d : ℝ) *
        (meanModelAMinus d η aMinus₀ aPlus₀ b₀ t + meanModelAPlus d η aMinus₀ aPlus₀ b₀ t) *
        smoothedRelu (meanModelWeightB d η aMinus₀ aPlus₀ b₀ t)) * (d : ℝ) *
        smoothedRelu (meanModelWeightB d η aMinus₀ aPlus₀ b₀ t) := by rfl

/-- Step recurrence for `Papers.arxiv_2212_07469.meanModelWeightB`. -/
@[simp] theorem meanModelWeightB_succ (d : ℕ) (η aMinus₀ aPlus₀ b₀ : ℝ) (t : ℕ) :
    meanModelWeightB d η aMinus₀ aPlus₀ b₀ (t + 1) =
      meanModelWeightB d η aMinus₀ aPlus₀ b₀ t - η * deriv symLogisticLoss ((d : ℝ) *
        (meanModelAMinus d η aMinus₀ aPlus₀ b₀ t + meanModelAPlus d η aMinus₀ aPlus₀ b₀ t) *
        smoothedRelu (meanModelWeightB d η aMinus₀ aPlus₀ b₀ t)) * (d : ℝ) *
        (meanModelAPlus d η aMinus₀ aPlus₀ b₀ t + meanModelAMinus d η aMinus₀ aPlus₀ b₀ t) *
        cdf (gaussianReal 0 1) (meanModelWeightB d η aMinus₀ aPlus₀ b₀ t) := by rfl

/-- Reduced two-variable mean model iteration `(A_t, b_t)` with $A_t = d(a^-_t + a^+_t)$. -/
def meanModelIter (d : ℕ) (η A₀ b₀ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (A₀, b₀)
  | t + 1 =>
    let (A, b) := meanModelIter d η A₀ b₀ t
    let p := deriv symLogisticLoss (A * smoothedRelu b)
    (A - 2 * (d : ℝ) ^ 2 * η * p * smoothedRelu b, b - η * p * A * cdf (gaussianReal 0 1) b)

/-- Scaled weight-sum coordinate $A_t$ of `Papers.arxiv_2212_07469.meanModelIter`. -/
def meanModelA (d : ℕ) (η A₀ b₀ : ℝ) (t : ℕ) : ℝ := (meanModelIter d η A₀ b₀ t).1

/-- Bias coordinate $b_t$ of `Papers.arxiv_2212_07469.meanModelIter`. -/
def meanModelB (d : ℕ) (η A₀ b₀ : ℝ) (t : ℕ) : ℝ := (meanModelIter d η A₀ b₀ t).2

/-- Base case for `Papers.arxiv_2212_07469.meanModelA`. -/
@[simp] theorem meanModelA_zero (d : ℕ) (η A₀ b₀ : ℝ) : meanModelA d η A₀ b₀ 0 = A₀ := by rfl

/-- Base case for `Papers.arxiv_2212_07469.meanModelB`. -/
@[simp] theorem meanModelB_zero (d : ℕ) (η A₀ b₀ : ℝ) : meanModelB d η A₀ b₀ 0 = b₀ := by rfl

/-- Step recurrence for `Papers.arxiv_2212_07469.meanModelA`. -/
@[simp] theorem meanModelA_succ (d : ℕ) (η A₀ b₀ : ℝ) (t : ℕ) :
    meanModelA d η A₀ b₀ (t + 1) = meanModelA d η A₀ b₀ t - 2 * (d : ℝ) ^ 2 * η *
      deriv symLogisticLoss (meanModelA d η A₀ b₀ t * smoothedRelu (meanModelB d η A₀ b₀ t)) *
      smoothedRelu (meanModelB d η A₀ b₀ t) := by rfl

/-- Step recurrence for `Papers.arxiv_2212_07469.meanModelB`. -/
@[simp] theorem meanModelB_succ (d : ℕ) (η A₀ b₀ : ℝ) (t : ℕ) :
    meanModelB d η A₀ b₀ (t + 1) = meanModelB d η A₀ b₀ t - η *
      deriv symLogisticLoss (meanModelA d η A₀ b₀ t * smoothedRelu (meanModelB d η A₀ b₀ t)) *
      meanModelA d η A₀ b₀ t * cdf (gaussianReal 0 1) (meanModelB d η A₀ b₀ t) := by rfl

/-- Equivalence between the 3-parameter weight dynamics and the reduced `(A_t, b_t)` dynamics
under $A_t = d(a^-_t + a^+_t)$. -/
theorem meanModelWeightIter_sum_eq (d : ℕ) (η aMinus₀ aPlus₀ b₀ : ℝ) (t : ℕ) :
    (d : ℝ) * (meanModelAMinus d η aMinus₀ aPlus₀ b₀ t + meanModelAPlus d η aMinus₀ aPlus₀ b₀ t) =
        meanModelA d η ((d : ℝ) * (aMinus₀ + aPlus₀)) b₀ t ∧
      meanModelWeightB d η aMinus₀ aPlus₀ b₀ t =
        meanModelB d η ((d : ℝ) * (aMinus₀ + aPlus₀)) b₀ t := by
  induction t with
  | zero => simp
  | succ k ih =>
    obtain ⟨ihA, ihB⟩ := ih
    rw [meanModelAMinus_succ, meanModelAPlus_succ, meanModelWeightB_succ, meanModelA_succ,
      meanModelB_succ]
    set aM := meanModelAMinus d η aMinus₀ aPlus₀ b₀ k
    set aP := meanModelAPlus d η aMinus₀ aPlus₀ b₀ k
    set bw := meanModelWeightB d η aMinus₀ aPlus₀ b₀ k
    set A := meanModelA d η ((d : ℝ) * (aMinus₀ + aPlus₀)) b₀ k
    set b := meanModelB d η ((d : ℝ) * (aMinus₀ + aPlus₀)) b₀ k
    rw [show (d : ℝ) * (aM + aP) * smoothedRelu bw = A * smoothedRelu b by rw [ihA, ihB], ihB]
    refine ⟨by linear_combination ihA, ?_⟩
    rw [mul_assoc (η * deriv symLogisticLoss (A * smoothedRelu b)) (d : ℝ) (aP + aM),
      show (d : ℝ) * (aP + aM) = A by rw [add_comm, ihA]]

/-- Monotone decrease of the bias iterates $b_t$ for any $\eta \ge 0$. -/
theorem meanModelB_antitone (d : ℕ) {η : ℝ} (hη : 0 ≤ η) (A₀ b₀ : ℝ) :
    Antitone (meanModelB d η A₀ b₀) := by
  refine antitone_nat_of_succ_le fun t ↦ ?_; rw [meanModelB_succ]
  set A := meanModelA d η A₀ b₀ t; set b := meanModelB d η A₀ b₀ t
  have hmul : 0 ≤ deriv symLogisticLoss (A * smoothedRelu b) * A :=
    nonneg_of_mul_nonneg_left (by
      rw [show deriv symLogisticLoss (A * smoothedRelu b) * A * smoothedRelu b =
        deriv symLogisticLoss (A * smoothedRelu b) * (A * smoothedRelu b) by ring]
      exact deriv_symLogisticLoss_mul_nonneg _) (smoothedRelu_pos b)
  linarith [mul_nonneg (mul_nonneg hη hmul)
      (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero b).le,
    show η * deriv symLogisticLoss (A * smoothedRelu b) * A * cdf (gaussianReal 0 1) b =
      η * (deriv symLogisticLoss (A * smoothedRelu b) * A) * cdf (gaussianReal 0 1) b by ring]

private lemma abs_meanModelA_succ (d : ℕ) (η A₀ b₀ : ℝ) (t : ℕ) :
    |meanModelA d η A₀ b₀ (t + 1)| =
      |(|meanModelA d η A₀ b₀ t| - 2 * (d : ℝ) ^ 2 * η *
        deriv symLogisticLoss (|meanModelA d η A₀ b₀ t| *
          smoothedRelu (meanModelB d η A₀ b₀ t)) *
        smoothedRelu (meanModelB d η A₀ b₀ t))| := by
  rw [meanModelA_succ]
  set A := meanModelA d η A₀ b₀ t; set g := smoothedRelu (meanModelB d η A₀ b₀ t)
  rcases le_total 0 A with hA | hA
  · rw [abs_of_nonneg hA]
  · rw [abs_of_nonpos hA, show A * g = -((-A) * g) by ring, deriv_symLogisticLoss_neg, ← abs_neg]
    congr 1; ring

/-! ### Continuous-time gradient flow and conserved quantity -/

/-- Antiderivative $\kappa(b) = \int_0^b \frac{g(u)}{\Phi(u)}\,\mathrm{d}u$ for the conserved
quantity of the mean model gradient flow. -/
def meanModelKappa (b : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..b, smoothedRelu u / cdf (gaussianReal 0 1) u

/-- Defining integral formula for `Papers.arxiv_2212_07469.meanModelKappa`. -/
theorem meanModelKappa_def (b : ℝ) :
    meanModelKappa b = ∫ u in (0 : ℝ)..b, smoothedRelu u / cdf (gaussianReal 0 1) u := by rfl

/-- Evaluation at the origin: $\kappa(0) = 0$. -/
@[simp] theorem meanModelKappa_zero : meanModelKappa 0 = 0 := by simp [meanModelKappa_def]

/-- Derivative of `Papers.arxiv_2212_07469.meanModelKappa`: $\kappa'(b) = g(b) / \Phi(b)$. -/
theorem hasDerivAt_meanModelKappa (b : ℝ) :
    HasDerivAt meanModelKappa (smoothedRelu b / cdf (gaussianReal 0 1) b) b :=
  intervalIntegral.integral_hasDerivAt_right
    (continuous_smoothedRelu_div_cdf.intervalIntegrable 0 b)
    (continuous_smoothedRelu_div_cdf.stronglyMeasurableAtFilter volume (𝓝 b))
    continuous_smoothedRelu_div_cdf.continuousAt

/-- Continuity of `Papers.arxiv_2212_07469.meanModelKappa` on $\mathbb{R}$. -/
@[fun_prop] theorem continuous_meanModelKappa : Continuous meanModelKappa :=
  continuous_iff_continuousAt.mpr fun b ↦ (hasDerivAt_meanModelKappa b).continuousAt

/-- Strict monotonicity of `Papers.arxiv_2212_07469.meanModelKappa` on $\mathbb{R}$. -/
theorem strictMono_meanModelKappa : StrictMono meanModelKappa :=
  strictMono_of_hasDerivAt_pos hasDerivAt_meanModelKappa fun b ↦
    div_pos (smoothedRelu_pos b) (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero b)

/-- Divergence $\lim_{b \to -\infty} \kappa(b) = -\infty$. -/
theorem tendsto_meanModelKappa_atBot : Tendsto meanModelKappa atBot atBot :=
  tendsto_intervalIntegral_smoothedRelu_div_cdf_atBot

/-- Linear two-sided enclosure for `Papers.arxiv_2212_07469.meanModelKappa` on $[-1, 0]$. -/
theorem meanModelKappa_linear_enclosure :
    ∃ c₀ > 0, ∃ c₁ > 0, ∀ b ∈ Icc (-1 : ℝ) 0,
      c₀ * b ≤ meanModelKappa b ∧ meanModelKappa b ≤ c₁ * b := by
  let q : ℝ → ℝ := fun u ↦ smoothedRelu u / cdf (gaussianReal 0 1) u
  refine ⟨q 0, div_pos (smoothedRelu_pos 0)
    (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero 0),
    q (-1), div_pos (smoothedRelu_pos (-1))
      (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero (-1)), fun b hb ↦ ?_⟩
  have hlo : (∫ _u in b..0, q (-1)) ≤ ∫ u in b..0, q u :=
    intervalIntegral.integral_mono_on hb.2 (continuous_const.intervalIntegrable b 0)
      (continuous_smoothedRelu_div_cdf.intervalIntegrable b 0)
      fun u hu ↦ strictMono_smoothedRelu_div_cdf.monotone (hb.1.trans hu.1)
  have hhi : (∫ u in b..0, q u) ≤ ∫ _u in b..0, q 0 :=
    intervalIntegral.integral_mono_on hb.2 (continuous_smoothedRelu_div_cdf.intervalIntegrable b 0)
      (continuous_const.intervalIntegrable b 0)
      fun u hu ↦ strictMono_smoothedRelu_div_cdf.monotone hu.2
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hlo hhi
  rw [meanModelKappa_def, intervalIntegral.integral_symm b 0]; constructor <;> linarith

/-- Conserved quantity along the mean model gradient flow:
$\frac{1}{2} A(t)^2 - 2 d^2 \kappa(b(t)) = \frac{1}{2} A(0)^2 - 2 d^2 \kappa(b(0))$. -/
theorem conserved_mean_model {d : ℕ} (_hd : 0 < d) {A b : ℝ → ℝ}
    (hA : ∀ t, HasDerivAt A (-2 * (d : ℝ) ^ 2 *
      deriv symLogisticLoss (A t * smoothedRelu (b t)) * smoothedRelu (b t)) t)
    (hb : ∀ t, HasDerivAt b (-deriv symLogisticLoss (A t * smoothedRelu (b t)) *
      A t * deriv smoothedRelu (b t)) t) (t : ℝ) :
    (1 / 2 : ℝ) * A t ^ 2 - 2 * (d : ℝ) ^ 2 * meanModelKappa (b t) =
      (1 / 2 : ℝ) * A 0 ^ 2 - 2 * (d : ℝ) ^ 2 * meanModelKappa (b 0) := by
  let E : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * A s ^ 2 - 2 * (d : ℝ) ^ 2 * meanModelKappa (b s)
  have hE : ∀ s, HasDerivAt E 0 s := fun s ↦ by
    refine ((((hA s).fun_pow 2).const_mul (1 / 2 : ℝ)).sub
      (((hasDerivAt_meanModelKappa (b s)).comp s (hb s)).const_mul
        (2 * (d : ℝ) ^ 2))).congr_deriv ?_
    rw [deriv_smoothedRelu]
    field_simp [(TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero (b s)).ne']; ring
  exact is_const_of_deriv_eq_zero (fun s ↦ (hE s).differentiableAt) (fun s ↦ (hE s).deriv) t 0

/-- Limiting bias of the continuous-time mean model gradient flow starting from $(A(0), 0)$
when $A(t) \to 0$, together with the linear enclosure near $0$. -/
theorem gf_mean_model_limit_theta {d : ℕ} (hd : 0 < d) {A b : ℝ → ℝ}
    (hA : ∀ t, HasDerivAt A (-2 * (d : ℝ) ^ 2 *
      deriv symLogisticLoss (A t * smoothedRelu (b t)) * smoothedRelu (b t)) t)
    (hb : ∀ t, HasDerivAt b (-deriv symLogisticLoss (A t * smoothedRelu (b t)) *
      A t * deriv smoothedRelu (b t)) t)
    (hb0 : b 0 = 0) (hA0 : A 0 ≠ 0) (hAtend : Tendsto A atTop (𝓝 0)) :
    ∃ b_gf < 0, Tendsto b atTop (𝓝 b_gf) ∧
      meanModelKappa b_gf = -(A 0) ^ 2 / (4 * (d : ℝ) ^ 2) ∧
      ∃ c₀ > 0, ∃ c₁ > 0,
        ∀ u ∈ Icc (-1 : ℝ) 0, c₀ * u ≤ meanModelKappa u ∧ meanModelKappa u ≤ c₁ * u := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let L : ℝ := -(A 0) ^ 2 / (4 * (d : ℝ) ^ 2)
  have hL_neg : L < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_ne_zero hA0))
    (by positivity)
  have hκ_eq : ∀ t, meanModelKappa (b t) = (A t ^ 2 - A 0 ^ 2) / (4 * (d : ℝ) ^ 2) := fun t ↦ by
    have hcons := conserved_mean_model hd hA hb t
    rw [hb0, meanModelKappa_zero, mul_zero, sub_zero] at hcons
    rw [eq_div_iff (by positivity : 4 * (d : ℝ) ^ 2 ≠ 0)]; linarith
  have hκ_tend : Tendsto (fun t ↦ meanModelKappa (b t)) atTop (𝓝 L) := by
    have hsq := (((hAtend.pow 2).sub_const (A 0 ^ 2)).div_const (4 * (d : ℝ) ^ 2))
    refine (hsq.congr' (.of_forall fun t ↦ (hκ_eq t).symm)).trans ?_; simp [L]
  obtain ⟨b₀, hb₀⟩ := (tendsto_meanModelKappa_atBot.eventually (Iio_mem_atBot L)).exists
  have hb₀_neg : b₀ < 0 := by
    by_contra hge
    have hle := strictMono_meanModelKappa.monotone (not_lt.mp hge)
    rw [meanModelKappa_zero] at hle; linarith [hb₀]
  obtain ⟨b_gf, hb_gf_mem, hb_gf_eq⟩ := intermediate_value_Icc hb₀_neg.le
    continuous_meanModelKappa.continuousOn (by rw [meanModelKappa_zero]; exact ⟨hb₀.le, hL_neg.le⟩)
  have hb_gf_neg : b_gf < 0 := lt_of_le_of_ne hb_gf_mem.2 fun h0 ↦ by
    rw [h0, meanModelKappa_zero] at hb_gf_eq; linarith
  have hb_tend : Tendsto b atTop (𝓝 b_gf) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := ((hκ_tend.eventually (Ioi_mem_nhds (hb_gf_eq ▸ strictMono_meanModelKappa
      (by linarith : b_gf - ε < b_gf)))).and (hκ_tend.eventually (Iio_mem_nhds
      (hb_gf_eq ▸ strictMono_meanModelKappa
        (by linarith : b_gf < b_gf + ε))))).exists_forall_of_atTop
    refine ⟨N, fun t ht ↦ ?_⟩; obtain ⟨h1, h2⟩ := hN t ht
    rw [strictMono_meanModelKappa.lt_iff_lt] at h1 h2; rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨c₀, hc₀, c₁, hc₁, henc⟩ := meanModelKappa_linear_enclosure
  exact ⟨b_gf, hb_gf_neg, hb_tend, hb_gf_eq, c₀, hc₀, c₁, hc₁, henc⟩

/-! ### Gradient flow regime -/

private lemma geom_sum_mul_eq (γ : ℝ) (t : ℕ) :
    γ * ∑ s ∈ Finset.range t, (1 - γ) ^ s = 1 - (1 - γ) ^ t := by
  induction t with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring

/-- Gradient flow regime for the mean model: when $\eta = (8 - \delta)\pi / d^2$ with
$0 < \delta < 8$ and $\eta \le \gamma / |A_0|$, the iterates satisfy
$|A_t| \le |A_0| e^{-\gamma t} \to 0$ and the limiting bias satisfies
$-(\eta / \gamma) |A_0| \le b_\infty \le 0$. -/
theorem meanModel_gf_regime {d : ℕ} (hd : 0 < d) {A₀ δ : ℝ} (hA₀ : A₀ ≠ 0)
    (hδ₀ : 0 < δ) (hδ₈ : δ < 8)
    (hη_le : (8 - δ) * Real.pi / (d : ℝ) ^ 2 ≤
      ((1 / 200 : ℝ) * min δ (min (8 - δ) ((8 - δ) / |A₀|))) / |A₀|) :
    let η := (8 - δ) * Real.pi / (d : ℝ) ^ 2
    let γ := (1 / 200 : ℝ) * min δ (min (8 - δ) ((8 - δ) / |A₀|))
    ∃ b_inf : ℝ, Tendsto (meanModelB d η A₀ 0) atTop (𝓝 b_inf) ∧
      Tendsto (meanModelA d η A₀ 0) atTop (𝓝 0) ∧
      -(η / γ) * |A₀| ≤ b_inf ∧ b_inf ≤ 0 ∧
      ∀ t : ℕ, |meanModelA d η A₀ 0 t| ≤ |A₀| * Real.exp (-γ * t) := by
  intro η γ
  have hA₀_pos := abs_pos.mpr hA₀; have h8δ_pos := sub_pos.mpr hδ₈
  have hγ_pos : 0 < γ := by dsimp [γ]; positivity
  have hγ_le_δ : γ ≤ δ / 200 := by
    dsimp [γ]; linarith [min_le_left δ (min (8 - δ) ((8 - δ) / |A₀|))]
  have hγ_le_8δ : γ ≤ (8 - δ) / 200 := by
    dsimp [γ]; linarith [(min_le_right δ _).trans (min_le_left (8 - δ) ((8 - δ) / |A₀|))]
  have hγ_le_div : γ ≤ (8 - δ) / (200 * |A₀|) := by
    have h1 := (min_le_right δ _).trans (min_le_right (8 - δ) ((8 - δ) / |A₀|))
    dsimp [γ]; linarith [show (1 / 200 : ℝ) * ((8 - δ) / |A₀|) = (8 - δ) / (200 * |A₀|) by ring]
  have h1γ_nonneg : 0 ≤ 1 - γ := sub_nonneg.mpr (by linarith)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hη_pos : 0 < η := by dsimp [η]; positivity
  have hηd : η * (d : ℝ) ^ 2 = (8 - δ) * Real.pi := by dsimp [η]; field_simp [hd_pos.ne']
  have hsum_le : ∀ t : ℕ, ∑ s ∈ Finset.range t, (1 - γ) ^ s ≤ 1 / γ := fun t ↦ by
    rw [le_div_iff₀ hγ_pos, mul_comm, geom_sum_mul_eq]; linarith [pow_nonneg h1γ_nonneg t]
  have hmain : ∀ t : ℕ, |meanModelA d η A₀ 0 t| ≤ |A₀| * (1 - γ) ^ t ∧
      -((1 / 2 : ℝ) * η * |A₀| * ∑ s ∈ Finset.range t, (1 - γ) ^ s) ≤ meanModelB d η A₀ 0 t := by
    intro t; induction t with
    | zero => simp
    | succ k ih =>
      obtain ⟨ihA, ihB⟩ := ih; set A := meanModelA d η A₀ 0 k; set b := meanModelB d η A₀ 0 k
      have hb_ge_neg1 : -1 ≤ b := by
        have hηA : η * |A₀| / γ ≤ 1 := (div_le_one hγ_pos).mpr ((le_div_iff₀ hA₀_pos).mp hη_le)
        have hmul := mul_le_mul_of_nonneg_left (hsum_le k)
          (by positivity : 0 ≤ (1 / 2 : ℝ) * η * |A₀|)
        rw [show (1 / 2 : ℝ) * η * |A₀| * (1 / γ) = (1 / 2 : ℝ) * (η * |A₀| / γ) by ring] at hmul
        linarith
      have hb_step : -((1 / 2 : ℝ) * η * |A₀| * ∑ s ∈ Finset.range (k + 1), (1 - γ) ^ s) ≤
          meanModelB d η A₀ 0 (k + 1) := by
        rw [meanModelB_succ, Finset.sum_range_succ]
        have hp := abs_deriv_symLogisticLoss_le_half (A * smoothedRelu b)
        have hcdf := abs_cdf_gaussianReal_le_one b
        have hstep_abs : |η * deriv symLogisticLoss (A * smoothedRelu b) * A *
            cdf (gaussianReal 0 1) b| ≤ (1 / 2 : ℝ) * η * |A₀| * (1 - γ) ^ k := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos hη_pos]
          calc η * |deriv symLogisticLoss (A * smoothedRelu b)| * |A| * |cdf (gaussianReal 0 1) b|
              ≤ η * (1 / 2 : ℝ) * (|A₀| * (1 - γ) ^ k) * 1 := by gcongr
            _ = (1 / 2 : ℝ) * η * |A₀| * (1 - γ) ^ k := by ring
        linarith [(le_abs_self _).trans hstep_abs]
      refine ⟨?_, hb_step⟩; rw [abs_meanModelA_succ]; set a := |A|; set g := smoothedRelu b
      have ha_nonneg := abs_nonneg A; have hg_pos := smoothedRelu_pos b
      have hg_lb : (0.08 : ℝ) < g := zero_point_zero_eight_lt_smoothedRelu_neg_one.trans_le
        (strictMono_smoothedRelu.monotone hb_ge_neg1)
      have hb_le0 : b ≤ 0 := by simpa [b] using meanModelB_antitone d hη_pos.le A₀ 0 (Nat.zero_le k)
      have hg_sq_ub : g ^ 2 ≤ (2 * Real.pi)⁻¹ := by
        have hg_ub : g ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
          simpa [g, smoothedRelu_zero] using strictMono_smoothedRelu.monotone hb_le0
        exact (pow_le_pow_left₀ hg_pos.le hg_ub 2).trans_eq
          (by rw [inv_pow, Real.sq_sqrt (by positivity)])
      have hlower : -(1 - γ) * a ≤ a - 2 * (d : ℝ) ^ 2 * η * deriv symLogisticLoss (a * g) * g := by
        have hquarter : deriv symLogisticLoss (a * g) ≤ (1 / 4 : ℝ) * (a * g) := by
          have hq := abs_deriv_symLogisticLoss_le_quarter_abs (a * g)
          rwa [abs_of_nonneg (deriv_symLogisticLoss_nonneg_of_nonneg (mul_nonneg ha_nonneg
            hg_pos.le)), abs_of_nonneg (mul_nonneg ha_nonneg hg_pos.le)] at hq
        have hcoeff : (1 / 2 : ℝ) * η * (d : ℝ) ^ 2 * g ^ 2 ≤ 2 - δ / 4 :=
          calc (1 / 2 : ℝ) * η * (d : ℝ) ^ 2 * g ^ 2 = (1 / 2 : ℝ) * (η * (d : ℝ) ^ 2) * g ^ 2 :=
                by ring
            _ ≤ (1 / 2 : ℝ) * ((8 - δ) * Real.pi) * (2 * Real.pi)⁻¹ := by rw [hηd]; gcongr
            _ = 2 - δ / 4 := by field_simp [Real.pi_pos.ne']; ring
        calc -(1 - γ) * a ≤ -(1 - δ / 4) * a := by gcongr; linarith
          _ = (1 - (2 - δ / 4)) * a := by ring
          _ ≤ (1 - (1 / 2 : ℝ) * η * (d : ℝ) ^ 2 * g ^ 2) * a := by gcongr
          _ = a - 2 * (d : ℝ) ^ 2 * η * ((1 / 4 : ℝ) * (a * g)) * g := by ring
          _ ≤ a - 2 * (d : ℝ) ^ 2 * η * deriv symLogisticLoss (a * g) * g := by gcongr
      have hupper : a - 2 * (d : ℝ) ^ 2 * η * deriv symLogisticLoss (a * g) * g ≤ (1 - γ) * a := by
        rcases eq_or_lt_of_le ha_nonneg with ha0 | ha_pos
        · have ha0' : a = 0 := ha0.symm; rw [ha0']; simp
        · have hs_pos' : 0 < a * g := mul_pos ha_pos hg_pos; have ha_pos' : 0 < a := ha_pos
          have hdiv := le_deriv_symLogisticLoss_div hs_pos'.ne'; rw [abs_of_pos hs_pos'] at hdiv
          change (1 / 8 : ℝ) * (if a * g ≤ 2 then 1 else 2 / (a * g)) ≤
            deriv symLogisticLoss (a * g) / (a * g) at hdiv
          have hpi : (3.14 : ℝ) < Real.pi := by linarith [Real.pi_gt_d20]
          by_cases hs2 : a * g ≤ 2
          · simp only [hs2, ↓reduceIte, mul_one] at hdiv; rw [le_div_iff₀ hs_pos'] at hdiv
            have hg2_lb : (0.0064 : ℝ) < g ^ 2 := by nlinarith
            have hc1 : γ ≤ (8 - δ) * Real.pi / 4 * g ^ 2 := by
              calc γ ≤ (8 - δ) * (1 / 200 : ℝ) := by linarith
                _ ≤ (8 - δ) * (Real.pi / 4 * g ^ 2) := by gcongr; nlinarith
                _ = (8 - δ) * Real.pi / 4 * g ^ 2 := by ring
            calc a - 2 * (d : ℝ) ^ 2 * η * deriv symLogisticLoss (a * g) * g
                ≤ a - 2 * (d : ℝ) ^ 2 * η * ((1 / 8 : ℝ) * (a * g)) * g := by gcongr
              _ = (1 - (8 - δ) * Real.pi / 4 * g ^ 2) * a := by rw [← hηd]; ring
              _ ≤ (1 - γ) * a := by gcongr
          · simp only [hs2, ↓reduceIte] at hdiv; rw [le_div_iff₀ hs_pos'] at hdiv
            have hquarter : (1 / 4 : ℝ) ≤ deriv symLogisticLoss (a * g) := by
              linarith [show (1 / 8 : ℝ) * (2 / (a * g)) * (a * g) = 1 / 4 by
                field_simp [hs_pos'.ne']; norm_num]
            have ha_le : a ≤ |A₀| := ihA.trans (mul_le_of_le_one_right hA₀_pos.le
              (pow_le_one₀ h1γ_nonneg (by linarith)))
            have hc2 : γ ≤ (8 - δ) * Real.pi / 2 * (g / a) := by
              have hga : 0.08 / |A₀| ≤ g / a := by rw [div_le_div_iff₀ hA₀_pos ha_pos']; nlinarith
              calc γ ≤ ((8 - δ) / |A₀|) * (1 / 200 : ℝ) := by
                    rw [show ((8 - δ) / |A₀|) * (1 / 200 : ℝ) = (8 - δ) / (200 * |A₀|) by ring]
                    exact hγ_le_div
                _ ≤ ((8 - δ) / |A₀|) * (Real.pi / 2 * (0.08 : ℝ)) := by gcongr; linarith
                _ ≤ (8 - δ) * Real.pi / 2 * (g / a) := by
                    rw [show ((8 - δ) / |A₀|) * (Real.pi / 2 * (0.08 : ℝ)) =
                      (8 - δ) * Real.pi / 2 * (0.08 / |A₀|) by ring]; gcongr
            calc a - 2 * (d : ℝ) ^ 2 * η * deriv symLogisticLoss (a * g) * g
                ≤ a - 2 * (d : ℝ) ^ 2 * η * (1 / 4 : ℝ) * g := by gcongr
              _ = (1 - (8 - δ) * Real.pi / 2 * (g / a)) * a := by
                  rw [← hηd]; field_simp [ha_pos'.ne']; ring
              _ ≤ (1 - γ) * a := by gcongr
      calc |a - 2 * (d : ℝ) ^ 2 * η * deriv symLogisticLoss (a * g) * g|
          ≤ (1 - γ) * a := abs_le.mpr ⟨by linarith, hupper⟩
        _ ≤ (1 - γ) * (|A₀| * (1 - γ) ^ k) := by gcongr
        _ = |A₀| * (1 - γ) ^ (k + 1) := by rw [pow_succ]; ring
  have hB_lb : ∀ t : ℕ, -(η / γ) * |A₀| ≤ meanModelB d η A₀ 0 t := fun t ↦ by
    have hle := mul_le_mul_of_nonneg_left (hsum_le t) (by positivity : 0 ≤ (1 / 2 : ℝ) * η * |A₀|)
    nlinarith [(hmain t).2, show (1 / 2 : ℝ) * η * |A₀| * (1 / γ) ≤ (η / γ) * |A₀| by
      rw [show (η / γ) * |A₀| = 1 * η * |A₀| * (1 / γ) by ring]; gcongr; norm_num]
  have hbdd : BddBelow (range (meanModelB d η A₀ 0)) :=
    ⟨-(η / γ) * |A₀|, forall_mem_range.mpr hB_lb⟩
  have hA_tend : Tendsto (meanModelA d η A₀ 0) atTop (𝓝 0) := by
    have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one h1γ_nonneg (by linarith)).const_mul |A₀|
    rw [mul_zero] at hpow
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hpow (fun _ ↦ norm_nonneg _)
      fun t ↦ by simpa [Real.norm_eq_abs, η, γ] using (hmain t).1)
  have hexp : ∀ t : ℕ, |meanModelA d η A₀ 0 t| ≤ |A₀| * Real.exp (-γ * t) := fun t ↦ by
    have h2 : (1 - γ) ^ t ≤ Real.exp (-γ * t) :=
      calc (1 - γ) ^ t ≤ (Real.exp (-γ)) ^ t :=
            pow_le_pow_left₀ h1γ_nonneg (by linarith [Real.add_one_le_exp (-γ)]) t
        _ = Real.exp (-γ * t) := by rw [← Real.exp_nat_mul]; ring_nf
    exact (hmain t).1.trans (mul_le_mul_of_nonneg_left h2 hA₀_pos.le)
  exact ⟨⨅ t, meanModelB d η A₀ 0 t, tendsto_atTop_ciInf (meanModelB_antitone d hη_pos.le A₀ 0)
    hbdd, hA_tend, le_ciInf hB_lb, (ciInf_le hbdd 0).trans_eq (meanModelB_zero d η A₀ 0), hexp⟩

/-! ### Convergence of mean model bias and edge of stability regime -/

/-- For every dimension $d > 0$, step size $\eta > 0$, and initialization $(A_0, b_0)$, the
decreasing bias sequence $b_t$ is bounded below and converges to a finite limit. -/
theorem meanModelB_converges {d : ℕ} (hd : 0 < d) {η : ℝ} (hη : 0 < η) (A₀ b₀ : ℝ) :
    ∃ b_inf : ℝ, Tendsto (meanModelB d η A₀ b₀) atTop (𝓝 b_inf) := by
  let A := meanModelA d η A₀ b₀; let b := meanModelB d η A₀ b₀
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hanti : Antitone b := meanModelB_antitone d hη.le A₀ b₀
  suffices hbdd : BddBelow (range b) from ⟨⨅ t, b t, tendsto_atTop_ciInf hanti hbdd⟩
  by_cases hhigh : ∀ t : ℕ, 1 / η < (1 / 2 : ℝ) * (d : ℝ) ^ 2 * smoothedRelu (b t) ^ 2
  · let y := Real.sqrt (2 / (η * (d : ℝ) ^ 2))
    have hy_pos : 0 < y := Real.sqrt_pos.mpr (by positivity)
    refine ⟨smoothedReluInv y, forall_mem_range.mpr fun t ↦ ?_⟩; rw [smoothedReluInv_le_iff hy_pos]
    have hgt : y ^ 2 < smoothedRelu (b t) ^ 2 := by
      rw [Real.sq_sqrt (by positivity), div_lt_iff₀ (by positivity)]
      nlinarith [(div_lt_iff₀ hη).mp (hhigh t)]
    have hg_nonneg := smoothedRelu_nonneg (b t); nlinarith [sq_nonneg (y - smoothedRelu (b t))]
  · push Not at hhigh; obtain ⟨T, hT⟩ := hhigh
    have hstep : ∀ t ≥ T, A (t + 1) ^ 2 - A t ^ 2 ≤
        2 * (d : ℝ) ^ 2 * (meanModelKappa (b (t + 1)) - meanModelKappa (b t)) := fun t ht ↦ by
      have hg_pos := smoothedRelu_pos (b t)
      have hg_le := strictMono_smoothedRelu.monotone (hanti ht)
      have hT'' : (d : ℝ) ^ 2 * η * smoothedRelu (b T) ^ 2 ≤ 2 := by
        have := mul_le_mul_of_nonneg_right hT hη.le
        rw [one_div_mul_cancel hη.ne'] at this; linarith
      have hd2ηg : (d : ℝ) ^ 2 * η * smoothedRelu (b t) ^ 2 ≤ 2 :=
        (by gcongr : (d : ℝ) ^ 2 * η * smoothedRelu (b t) ^ 2 ≤
          (d : ℝ) ^ 2 * η * smoothedRelu (b T) ^ 2).trans hT''
      set s := A t * smoothedRelu (b t); set p := deriv symLogisticLoss s
      have hp_sq : p ^ 2 ≤ (1 / 4 : ℝ) * (p * s) := calc p ^ 2 = |p| * |p| := by rw [← sq_abs, sq]
        _ ≤ |p| * ((1 / 4 : ℝ) * |s|) :=
            mul_le_mul_of_nonneg_left (abs_deriv_symLogisticLoss_le_quarter_abs s) (abs_nonneg p)
        _ = (1 / 4 : ℝ) * |p * s| := by rw [abs_mul p s]; ring
        _ = (1 / 4 : ℝ) * (p * s) := by rw [abs_of_nonneg (deriv_symLogisticLoss_mul_nonneg s)]
      have hA_diff :
          A (t + 1) ^ 2 - A t ^ 2 ≤ -2 * (d : ℝ) ^ 2 * η * p * A t * smoothedRelu (b t) := by
        have hsucc : A (t + 1) = A t - 2 * (d : ℝ) ^ 2 * η * p * smoothedRelu (b t) :=
          meanModelA_succ d η A₀ b₀ t
        have hterm : 4 * (d : ℝ) ^ 2 * η * ((d : ℝ) ^ 2 * η * smoothedRelu (b t) ^ 2) * p ^ 2 ≤
            4 * (d : ℝ) ^ 2 * η * 2 * ((1 / 4 : ℝ) * (p * s)) :=
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd2ηg (by positivity))
            (sq_nonneg p)).trans (mul_le_mul_of_nonneg_left hp_sq (by positivity))
        have hquad : A (t + 1) ^ 2 - A t ^ 2 = -4 * (d : ℝ) ^ 2 * η * (p * s) +
            4 * (d : ℝ) ^ 2 * η * ((d : ℝ) ^ 2 * η * smoothedRelu (b t) ^ 2) * p ^ 2 := by
          rw [hsucc]; dsimp [s]; ring
        linarith [show -4 * (d : ℝ) ^ 2 * η * (p * s) +
          4 * (d : ℝ) ^ 2 * η * 2 * ((1 / 4 : ℝ) * (p * s)) =
          -2 * (d : ℝ) ^ 2 * η * p * A t * smoothedRelu (b t) by dsimp [s]; ring]
      have hκ_int : meanModelKappa (b t) - meanModelKappa (b (t + 1)) =
          ∫ u in b (t + 1)..b t, smoothedRelu u / cdf (gaussianReal 0 1) u := by
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          (continuous_smoothedRelu_div_cdf.intervalIntegrable (μ := volume) (0 : ℝ) (b (t + 1)))
          (continuous_smoothedRelu_div_cdf.intervalIntegrable (μ := volume) (b (t + 1)) (b t))
        rw [meanModelKappa_def, meanModelKappa_def]; linarith
      have hκ_ub : meanModelKappa (b t) - meanModelKappa (b (t + 1)) ≤
          (b t - b (t + 1)) * (smoothedRelu (b t) / cdf (gaussianReal 0 1) (b t)) := by
        rw [hκ_int]
        simpa [intervalIntegral.integral_const, smul_eq_mul, mul_div_assoc'] using
          (intervalIntegral.integral_mono_on (hanti (Nat.le_succ t))
            (continuous_smoothedRelu_div_cdf.intervalIntegrable _ _)
            (continuous_const.intervalIntegrable _ _)
            fun u hu ↦ strictMono_smoothedRelu_div_cdf.monotone hu.2 :
            (∫ u in b (t + 1)..b t, smoothedRelu u / cdf (gaussianReal 0 1) u) ≤
              ∫ _u in b (t + 1)..b t, smoothedRelu (b t) / cdf (gaussianReal 0 1) (b t))
      have hb_diff : (b t - b (t + 1)) * (smoothedRelu (b t) / cdf (gaussianReal 0 1) (b t)) =
          η * p * A t * smoothedRelu (b t) := by
        rw [show b (t + 1) = b t - η * p * A t * cdf (gaussianReal 0 1) (b t) from
          meanModelB_succ d η A₀ b₀ t]
        field_simp [(TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero (b t)).ne']; ring
      rw [hb_diff] at hκ_ub
      linarith [mul_le_mul_of_nonneg_left hκ_ub (by positivity : 0 ≤ 2 * (d : ℝ) ^ 2)]
    have htele : ∀ k : ℕ, A (T + k) ^ 2 - A T ^ 2 ≤
        2 * (d : ℝ) ^ 2 * (meanModelKappa (b (T + k)) - meanModelKappa (b T)) := fun k ↦ by
      induction k with | zero => simp | succ m ihm =>
        rw [← Nat.add_assoc]; linarith [hstep (T + m) (Nat.le_add_right T m)]
    have hκ_lb : ∀ t : ℕ, meanModelKappa (b T) - A T ^ 2 / (2 * (d : ℝ) ^ 2) ≤
        meanModelKappa (b t) := fun t ↦ by
      rcases le_total T t with hTt | htT
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hTt
        have hk := htele k; have hsq := sq_nonneg (A (T + k))
        have h2d2 : 0 < 2 * (d : ℝ) ^ 2 := by positivity
        rw [sub_le_iff_le_add']; nlinarith [div_mul_cancel₀ (A T ^ 2) h2d2.ne']
      · linarith [strictMono_meanModelKappa.monotone (hanti htT),
          show 0 ≤ A T ^ 2 / (2 * (d : ℝ) ^ 2) by positivity]
    obtain ⟨B, hB⟩ := (tendsto_atBot.mp tendsto_meanModelKappa_atBot
      (meanModelKappa (b T) - A T ^ 2 / (2 * (d : ℝ) ^ 2) - 1)).exists_forall_of_atBot
    refine ⟨B, forall_mem_range.mpr fun t ↦ ?_⟩; by_contra hlt
    linarith [hB (b t) (not_le.mp hlt).le, hκ_lb t]

/-- Edge of stability regime for the mean model: when $\eta = (8 + \delta)\pi / d^2$ with
$\delta > 0$, assuming $A_t \ne 0$ whenever $t \ge 1$ and $\frac{1}{2} d^2 g(b_t)^2 > 2/\eta$,
the bias converges to $b_\infty \le g^{-1}(2 / \sqrt{(8 + \delta)\pi}) < 0$. -/
theorem meanModel_eos_regime {d : ℕ} (hd : 0 < d) {A₀ δ : ℝ} (hδ : 0 < δ)
    (h_nz : ∀ t ≥ 1,
      (1 / 2 : ℝ) * (d : ℝ) ^ 2 *
        smoothedRelu (meanModelB d ((8 + δ) * Real.pi / (d : ℝ) ^ 2) A₀ 0 t) ^ 2 >
        2 / ((8 + δ) * Real.pi / (d : ℝ) ^ 2) →
      meanModelA d ((8 + δ) * Real.pi / (d : ℝ) ^ 2) A₀ 0 t ≠ 0) :
    let η := (8 + δ) * Real.pi / (d : ℝ) ^ 2
    ∃ b_inf : ℝ, Tendsto (meanModelB d η A₀ 0) atTop (𝓝 b_inf) ∧
      b_inf ≤ smoothedReluInv (2 / Real.sqrt ((8 + δ) * Real.pi)) ∧
      smoothedReluInv (2 / Real.sqrt ((8 + δ) * Real.pi)) < 0 := by
  intro η
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hη_pos : 0 < η := by dsimp [η]; positivity
  let A := meanModelA d η A₀ 0; let b := meanModelB d η A₀ 0
  obtain ⟨b_inf, hb_tend⟩ := meanModelB_converges hd hη_pos A₀ 0
  have hanti : Antitone b := meanModelB_antitone d hη_pos.le A₀ 0
  have hb_inf_le : ∀ t : ℕ, b_inf ≤ b t :=
    fun t ↦ le_of_tendsto hb_tend ((eventually_ge_atTop t).mono fun _ hs ↦ hanti hs)
  let y := 2 / Real.sqrt ((8 + δ) * Real.pi); have hy_pos : 0 < y := by dsimp [y]; positivity
  have hy_lt_g0 : y < (Real.sqrt (2 * Real.pi))⁻¹ := by
    have h8 : 2 * Real.sqrt (2 * Real.pi) < Real.sqrt ((8 + δ) * Real.pi) :=
      calc 2 * Real.sqrt (2 * Real.pi) = Real.sqrt (2 ^ 2) * Real.sqrt (2 * Real.pi) := by
            rw [Real.sqrt_sq (by norm_num)]
        _ = Real.sqrt (8 * Real.pi) := by rw [← Real.sqrt_mul (by norm_num)]; ring_nf
        _ < Real.sqrt ((8 + δ) * Real.pi) := Real.sqrt_lt_sqrt (by positivity)
            (by nlinarith [Real.pi_pos])
    rw [← one_div]; dsimp [y]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
  refine ⟨b_inf, hb_tend, ?_, smoothedReluInv_neg_of_lt_inv_sqrt_two_pi hy_pos hy_lt_g0⟩
  by_contra hnot; rw [not_le, smoothedReluInv_lt_iff hy_pos] at hnot
  have hsharp_inf : 2 / η < (1 / 2 : ℝ) * (d : ℝ) ^ 2 * smoothedRelu b_inf ^ 2 := by
    have h2η : 2 / η = (1 / 2 : ℝ) * (d : ℝ) ^ 2 * y ^ 2 := by
      dsimp [η, y]; rw [div_pow, Real.sq_sqrt (by positivity)]
      field_simp [hd_pos.ne', Real.pi_pos.ne']
    rw [h2η]; exact mul_lt_mul_of_pos_left (by gcongr) (by positivity)
  have hA_ne : ∀ t ≥ 1, A t ≠ 0 := fun t ht ↦ h_nz t ht (by
    have hgle := strictMono_smoothedRelu.monotone (hb_inf_le t)
    have hpos_inf := smoothedRelu_nonneg b_inf
    exact hsharp_inf.trans_le (by gcongr))
  let ε : ℝ := η * ((1 / 2 : ℝ) * (d : ℝ) ^ 2 * smoothedRelu b_inf ^ 2) - 2
  have hε : 0 < ε := by dsimp [ε]; linarith [(div_lt_iff₀ hη_pos).mp hsharp_inf]
  let ε' : ℝ := ε / (2 * (2 + ε))
  have hε'_pos : 0 < ε' := by dsimp [ε']; positivity
  have hε'_lt : ε' < 1 := by dsimp [ε']; rw [div_lt_one (by positivity)]; linarith
  have hslope : Tendsto (fun s : ℝ ↦ deriv symLogisticLoss s / s) (𝓝[≠] 0) (𝓝 (1 / 4 : ℝ)) := by
    have hd0 := (hasDerivAt_deriv_symLogisticLoss 0).tendsto_slope_zero
    norm_num at hd0; refine hd0.congr' (Eventually.of_forall fun s ↦ ?_); simp [div_eq_inv_mul]
  obtain ⟨r₀, hr₀, hr₀_bound⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp hslope ((1 / 4 : ℝ) * ε') (by positivity)
  let α₀ : ℝ := r₀ / (2 * smoothedRelu 0)
  have hα₀ : 0 < α₀ := div_pos hr₀ (mul_pos two_pos (smoothedRelu_pos 0))
  have hgrowth : ∀ t ≥ 1, |A t| ≤ α₀ → (1 + ε / 2) * |A t| ≤ |A (t + 1)| := fun t ht hle ↦ by
    have hAt_ne := hA_ne t ht; have hg_pos := smoothedRelu_pos (b t)
    have hg_le0 := strictMono_smoothedRelu.monotone (by simpa [b] using hanti (Nat.zero_le t))
    set s := |A t| * smoothedRelu (b t); have hs_pos : 0 < s := mul_pos (abs_pos.mpr hAt_ne) hg_pos
    have hr_gt : (1 / 4 : ℝ) * (1 - ε') < deriv symLogisticLoss s / s := by
      have hdist : dist s 0 < r₀ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos]
        calc s = |A t| * smoothedRelu (b t) := rfl
          _ ≤ α₀ * smoothedRelu 0 := by gcongr
          _ = r₀ / 2 := by dsimp [α₀]; field_simp [smoothedRelu_ne_zero 0]
          _ < r₀ := by linarith
      have hbd := hr₀_bound hs_pos.ne' hdist; rw [Real.dist_eq, abs_lt] at hbd; linarith [hbd.1]
    have hηdg : 2 + ε ≤ (1 / 2 : ℝ) * η * (d : ℝ) ^ 2 * smoothedRelu (b t) ^ 2 :=
      calc 2 + ε = η * ((1 / 2 : ℝ) * (d : ℝ) ^ 2 * smoothedRelu b_inf ^ 2) := by dsimp [ε]; ring
        _ ≤ η * ((1 / 2 : ℝ) * (d : ℝ) ^ 2 * smoothedRelu (b t) ^ 2) := by
            gcongr
            · exact smoothedRelu_nonneg b_inf
            · exact strictMono_smoothedRelu.monotone (hb_inf_le t)
        _ = (1 / 2 : ℝ) * η * (d : ℝ) ^ 2 * smoothedRelu (b t) ^ 2 := by ring
    have hprod_gt : 2 + ε / 2 < 4 * (deriv symLogisticLoss s / s) *
        ((1 / 2 : ℝ) * η * (d : ℝ) ^ 2 * smoothedRelu (b t) ^ 2) := by
      have hpe : (2 + ε) * (1 - ε') = 2 + ε / 2 := by
        dsimp [ε']; field_simp [(by positivity : 2 + ε ≠ 0)]; ring
      have h1 : (1 - ε') * (2 + ε) < (4 * (deriv symLogisticLoss s / s)) * (2 + ε) := by
        gcongr; linarith
      have h2 : (4 * (deriv symLogisticLoss s / s)) * (2 + ε) ≤ 4 * (deriv symLogisticLoss s / s) *
          ((1 / 2 : ℝ) * η * (d : ℝ) ^ 2 * smoothedRelu (b t) ^ 2) := by gcongr; linarith
      linarith
    have heq_coef : 2 * (d : ℝ) ^ 2 * η * deriv symLogisticLoss s * smoothedRelu (b t) =
        4 * (deriv symLogisticLoss s / s) *
          ((1 / 2 : ℝ) * η * (d : ℝ) ^ 2 * smoothedRelu (b t) ^ 2) * |A t| := by
      dsimp [s]; field_simp [(abs_pos.mpr hAt_ne).ne', hg_pos.ne']; ring
    rw [abs_meanModelA_succ]
    have hneg : |A t| - 2 * (d : ℝ) ^ 2 * η * deriv symLogisticLoss s * smoothedRelu (b t) ≤
        -(1 + ε / 2) * |A t| := by
      rw [heq_coef]; linarith [mul_le_mul_of_nonneg_right hprod_gt.le (abs_nonneg (A t))]
    exact (by ring : (1 + ε / 2) * |A t| = -(-(1 + ε / 2) * |A t|)).le.trans
      ((neg_le_neg hneg).trans (neg_le_abs _))
  let c₀ : ℝ := η * ((1 / 8 : ℝ) * min ((α₀ * smoothedRelu b_inf) ^ 2)
    (2 * (α₀ * smoothedRelu b_inf))) / smoothedRelu 0 * cdf (gaussianReal 0 1) b_inf
  have hc₀_pos : 0 < c₀ := by
    have hg0 := mul_pos hα₀ (smoothedRelu_pos b_inf)
    have hcdf := TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero b_inf
    have hg_pos0 := smoothedRelu_pos 0; dsimp [c₀]; positivity
  have hb_step_lb : ∀ t : ℕ, α₀ < |A t| → c₀ ≤ b t - b (t + 1) := fun t hAt_gt ↦ by
    have hg_inf := smoothedRelu_pos b_inf
    have hg_le := strictMono_smoothedRelu.monotone (hb_inf_le t)
    have hg_le0 := strictMono_smoothedRelu.monotone (by simpa [b] using hanti (Nat.zero_le t))
    have hcdf_le := (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone
      (hb_inf_le t)
    have hcdf_pos := TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero b_inf
    set s := A t * smoothedRelu (b t)
    have hs_lb : α₀ * smoothedRelu b_inf < |s| := by
      rw [abs_mul, abs_of_pos (smoothedRelu_pos (b t))]
      exact (mul_lt_mul_of_pos_right hAt_gt hg_inf).trans_le (by gcongr)
    have hs_ne : s ≠ 0 := abs_pos.mp ((by positivity : 0 < α₀ * smoothedRelu b_inf).trans hs_lb)
    have hdiv := le_deriv_symLogisticLoss_div hs_ne
    have hps_lb : (1 / 8 : ℝ) * min ((α₀ * smoothedRelu b_inf) ^ 2)
        (2 * (α₀ * smoothedRelu b_inf)) ≤ deriv symLogisticLoss s * s := by
      have hmin_sq : min ((α₀ * smoothedRelu b_inf) ^ 2) (2 * (α₀ * smoothedRelu b_inf)) ≤ s ^ 2 :=
        (min_le_left _ _).trans (by
          rw [← sq_abs s]
          exact sq_le_sq' (by linarith [abs_nonneg s,
            (by positivity : 0 ≤ α₀ * smoothedRelu b_inf)]) hs_lb.le)
      have hmin_abs : min ((α₀ * smoothedRelu b_inf) ^ 2) (2 * (α₀ * smoothedRelu b_inf)) ≤
          2 * |s| := (min_le_right _ _).trans (by linarith)
      rw [show deriv symLogisticLoss s * s = (deriv symLogisticLoss s / s) * s ^ 2 by
        field_simp [hs_ne]]
      split_ifs at hdiv with hs2
      · exact (mul_le_mul_of_nonneg_left hmin_sq (by norm_num)).trans
          (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg s))
      · have h2 : (1 / 8 : ℝ) * (2 * |s|) = (1 / 8 : ℝ) * (2 / |s|) * s ^ 2 := by
          rw [← sq_abs s]; field_simp [(abs_pos.mpr hs_ne).ne']
        exact ((mul_le_mul_of_nonneg_left hmin_abs (by norm_num)).trans_eq h2).trans
          (mul_le_mul_of_nonneg_right hdiv (sq_nonneg s))
    have hb_diff : b t - b (t + 1) =
        η * (deriv symLogisticLoss s * s) / smoothedRelu (b t) * cdf (gaussianReal 0 1) (b t) := by
      rw [show b (t + 1) = b t - η * deriv symLogisticLoss s * A t * cdf (gaussianReal 0 1) (b t)
        from meanModelB_succ d η A₀ 0 t]; dsimp [s]; field_simp [smoothedRelu_ne_zero (b t)]; ring
    rw [hb_diff]
    have hnum_nonneg : 0 ≤ η * (deriv symLogisticLoss s * s) :=
      mul_nonneg hη_pos.le (deriv_symLogisticLoss_mul_nonneg s)
    have hm0 : c₀ ≤ η * (deriv symLogisticLoss s * s) / smoothedRelu 0 *
        cdf (gaussianReal 0 1) b_inf := by dsimp [c₀]; gcongr; exact (smoothedRelu_pos 0).le
    have hm1 := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left hnum_nonneg (smoothedRelu_pos (b t)) hg_le0) hcdf_pos.le
    have hm2 :=
      mul_le_mul_of_nonneg_left hcdf_le (div_nonneg hnum_nonneg (smoothedRelu_pos (b t)).le)
    exact hm0.trans (hm1.trans hm2)
  have hb_diff_tend : Tendsto (fun t ↦ b t - b (t + 1)) atTop (𝓝 0) := by
    change Tendsto (fun t ↦ meanModelB d η A₀ 0 t - meanModelB d η A₀ 0 (t + 1)) atTop (𝓝 0)
    simpa only [Function.comp_apply, sub_self] using
      hb_tend.sub (hb_tend.comp (tendsto_add_atTop_nat 1))
  obtain ⟨N₀, hN₀⟩ := (hb_diff_tend.eventually (Iio_mem_nhds hc₀_pos)).exists_forall_of_atTop
  let T := max N₀ 1
  have hA_le_all : ∀ t ≥ T, |A t| ≤ α₀ := fun t ht ↦ by
    by_contra hgt; linarith [hb_step_lb t (not_le.mp hgt), hN₀ t ((le_max_left N₀ 1).trans ht)]
  have hA_grow : ∀ k : ℕ, (1 + ε / 2) ^ k * |A T| ≤ |A (T + k)| := fun k ↦ by
    induction k with
    | zero => simp
    | succ m ihm =>
      have hm := hgrowth (T + m) ((le_max_right N₀ 1).trans (Nat.le_add_right T m))
        (hA_le_all (T + m) (Nat.le_add_right T m))
      rw [← Nat.add_assoc, pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left ihm (by linarith)).trans hm
  have htend := (tendsto_pow_atTop_atTop_of_one_lt (by linarith : 1 < 1 + ε / 2)).atTop_mul_const
    (abs_pos.mpr (hA_ne T (le_max_right N₀ 1)))
  obtain ⟨k, hk⟩ := (htend.eventually (Ioi_mem_atTop α₀)).exists
  linarith [hA_le_all (T + k) (Nat.le_add_right T k), hA_grow k, hk]

/-- Concrete EoS specialization at $\delta = 2$, i.e. $\eta = 10\pi / d^2$, giving
$b_\infty < -0.087$. -/
theorem meanModel_eos_regime_ten_pi {d : ℕ} (hd : 0 < d) {A₀ : ℝ}
    (h_nz : ∀ t ≥ 1,
      (1 / 2 : ℝ) * (d : ℝ) ^ 2 *
        smoothedRelu (meanModelB d (10 * Real.pi / (d : ℝ) ^ 2) A₀ 0 t) ^ 2 >
        2 / (10 * Real.pi / (d : ℝ) ^ 2) →
      meanModelA d (10 * Real.pi / (d : ℝ) ^ 2) A₀ 0 t ≠ 0) :
    let η := 10 * Real.pi / (d : ℝ) ^ 2
    ∃ b_inf : ℝ, Tendsto (meanModelB d η A₀ 0) atTop (𝓝 b_inf) ∧ b_inf < -0.087 := by
  have h_nz' : ∀ t ≥ 1,
      (1 / 2 : ℝ) * (d : ℝ) ^ 2 *
        smoothedRelu (meanModelB d ((8 + 2) * Real.pi / (d : ℝ) ^ 2) A₀ 0 t) ^ 2 >
        2 / ((8 + 2) * Real.pi / (d : ℝ) ^ 2) →
      meanModelA d ((8 + 2) * Real.pi / (d : ℝ) ^ 2) A₀ 0 t ≠ 0 := by
    simpa [show (8 + 2 : ℝ) = 10 by norm_num] using h_nz
  obtain ⟨b_inf, hb_tend, hb_le, _⟩ :=
    meanModel_eos_regime hd (A₀ := A₀) (δ := 2) zero_lt_two h_nz'
  rw [show (8 + 2 : ℝ) = 10 by norm_num] at hb_tend hb_le
  exact ⟨b_inf, hb_tend, hb_le.trans_lt smoothedReluInv_two_div_sqrt_ten_pi_lt⟩

/-! ### Global-minimizer Hessian remark -/

/-- Full 3-parameter mean model objective
$(a^-, a^+, b) \mapsto \ell_{\mathrm{sym}}(d (a^- + a^+) g(b))$ on $\mathbb{R}^3$. -/
def meanModelFullObj (d : ℕ) (w : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  symLogisticLoss ((d : ℝ) * (w 0 + w 1) * smoothedRelu (w 2))

/-- Defining formula for `Papers.arxiv_2212_07469.meanModelFullObj`. -/
theorem meanModelFullObj_def (d : ℕ) (w : EuclideanSpace ℝ (Fin 3)) :
    meanModelFullObj d w = symLogisticLoss ((d : ℝ) * (w 0 + w 1) * smoothedRelu (w 2)) := by rfl

private def vecE01 : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1

private def vecE2 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1

private lemma inner_vecE01 (w : EuclideanSpace ℝ (Fin 3)) : ⟪vecE01, w⟫ = w 0 + w 1 := by
  dsimp [vecE01]; rw [inner_add_left, EuclideanSpace.inner_single_left,
    EuclideanSpace.inner_single_left]; simp

private lemma inner_vecE2 (w : EuclideanSpace ℝ (Fin 3)) : ⟪vecE2, w⟫ = w 2 := by
  dsimp [vecE2]; rw [EuclideanSpace.inner_single_left]; simp

private lemma vecE01_ne_zero : vecE01 ≠ 0 := fun h ↦ by
  simpa [vecE01, EuclideanSpace.single] using congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) h

private lemma norm_sq_vecE01 : ‖vecE01‖ ^ 2 = 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_vecE01]; simp [vecE01, EuclideanSpace.single]; norm_num

/-- Smoothness ($C^2$) of `Papers.arxiv_2212_07469.meanModelFullObj`. -/
@[fun_prop] theorem meanModelFullObj_contDiff {d : ℕ} : ContDiff ℝ 2 (meanModelFullObj d) := by
  rw [show meanModelFullObj d = fun w : EuclideanSpace ℝ (Fin 3) ↦
      symLogisticLoss ((d : ℝ) * ⟪vecE01, w⟫ * smoothedRelu ⟪vecE2, w⟫) from
    funext fun w ↦ by rw [meanModelFullObj_def, inner_vecE01, inner_vecE2]]
  exact contDiff_symLogisticLoss.comp ((contDiff_const.mul (innerSL ℝ vecE01).contDiff).mul
    ((contDiff_smoothedRelu (n := 2)).comp (innerSL ℝ vecE2).contDiff))

private def meanModelGradPhi (d : ℕ) (w : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  ((d : ℝ) * smoothedRelu (w 2)) • vecE01 +
    ((d : ℝ) * (w 0 + w 1) * cdf (gaussianReal 0 1) (w 2)) • vecE2

private lemma hasFDerivAt_meanModelPhi (d : ℕ) (w : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ (d : ℝ) * (y 0 + y 1) * smoothedRelu (y 2))
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3)) (meanModelGradPhi d w)) w := by
  rw [show (fun y : EuclideanSpace ℝ (Fin 3) ↦ (d : ℝ) * (y 0 + y 1) * smoothedRelu (y 2)) =
      fun y ↦ ((d : ℝ) * ⟪vecE01, y⟫) * smoothedRelu ⟪vecE2, y⟫ from
    funext fun y ↦ by rw [inner_vecE01, inner_vecE2]]
  have h1 := ((innerSL ℝ vecE01).hasFDerivAt (x := w)).const_mul (d : ℝ)
  have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ smoothedRelu ⟪vecE2, y⟫)
      (cdf (gaussianReal 0 1) (w 2) • innerSL ℝ vecE2) w := by
    have hsm := (hasDerivAt_smoothedRelu ⟪vecE2, w⟫).comp_hasFDerivAt w
      (innerSL ℝ vecE2).hasFDerivAt
    rw [inner_vecE2] at hsm; simpa [Function.comp_def, smul_eq_mul] using hsm
  refine (h1.mul h2).congr_fderiv ?_; ext v
  simp only [add_apply, smul_apply, innerSL_apply_apply, InnerProductSpace.toDual_apply_apply,
    meanModelGradPhi, inner_add_left, real_inner_smul_left, inner_vecE01, inner_vecE2,
    smul_eq_mul]; ring

private lemma gradient_meanModelFullObj_eq (d : ℕ) (w : EuclideanSpace ℝ (Fin 3)) :
    gradient (meanModelFullObj d) w =
      deriv symLogisticLoss ((d : ℝ) * (w 0 + w 1) * smoothedRelu (w 2)) •
        meanModelGradPhi d w :=
  (((hasDerivAt_symLogisticLoss _).congr_deriv (deriv_symLogisticLoss _).symm).comp_hasGradientAt
    (by simpa using (hasFDerivAt_meanModelPhi d w).hasGradientAt)).gradient

/-- At any global minimizer $w$ with $w_0 + w_1 = 0$, the gradient of
`Papers.arxiv_2212_07469.meanModelFullObj` vanishes. -/
theorem meanModelFullObj_gradient_eq_zero {d : ℕ} {w : EuclideanSpace ℝ (Fin 3)}
    (hw : w 0 + w 1 = 0) : gradient (meanModelFullObj d) w = 0 := by
  rw [gradient_meanModelFullObj_eq, hw, mul_zero, zero_mul, deriv_symLogisticLoss_zero, zero_smul]

/-- Rank-one Hessian operator of `Papers.arxiv_2212_07469.meanModelFullObj` at a global
minimizer $w$ ($w_0 + w_1 = 0$). -/
def meanModelFullHessian (d : ℕ) (w : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ((1 / 4 : ℝ) * (d : ℝ) ^ 2 * smoothedRelu (w 2) ^ 2) • (innerSL ℝ vecE01).smulRight vecE01

/-- Fréchet derivative of the gradient of `Papers.arxiv_2212_07469.meanModelFullObj` at any
global minimizer $w$ ($w_0 + w_1 = 0$). -/
theorem hasFDerivAt_gradient_meanModelFullObj {d : ℕ} {w : EuclideanSpace ℝ (Fin 3)}
    (hw : w 0 + w 1 = 0) :
    HasFDerivAt (gradient (meanModelFullObj d)) (meanModelFullHessian d w) w := by
  rw [funext (gradient_meanModelFullObj_eq d)]
  have hds : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦
      deriv symLogisticLoss ((d : ℝ) * (y 0 + y 1) * smoothedRelu (y 2)))
      ((1 / 4 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))
        (meanModelGradPhi d w)) w := by
    have hcomp := (hasDerivAt_deriv_symLogisticLoss
      ((d : ℝ) * (w 0 + w 1) * smoothedRelu (w 2))).comp_hasFDerivAt w
      (hasFDerivAt_meanModelPhi d w)
    rw [hw, mul_zero, zero_mul, Real.exp_zero] at hcomp
    change HasFDerivAt (fun y ↦ deriv symLogisticLoss ((d : ℝ) * (y 0 + y 1) * smoothedRelu (y 2)))
      _ w at hcomp
    simpa [show (1 : ℝ) / (1 + 1) ^ 2 = 1 / 4 by norm_num] using hcomp
  have hgrad_diff : DifferentiableAt ℝ (meanModelGradPhi d) w := by
    rw [show meanModelGradPhi d = fun y ↦ ((d : ℝ) * smoothedRelu ⟪vecE2, y⟫) • vecE01 +
        ((d : ℝ) * ⟪vecE01, y⟫ * cdf (gaussianReal 0 1) ⟪vecE2, y⟫) • vecE2 from
      funext fun y ↦ by simp [meanModelGradPhi, inner_vecE01, inner_vecE2]]
    exact ((((differentiable_smoothedRelu ⟪vecE2, w⟫).comp w
      (innerSL ℝ vecE2).differentiableAt).const_mul (d : ℝ)).smul_const vecE01).add
      ((((innerSL ℝ vecE01).differentiableAt.const_mul (d : ℝ)).mul
        ((TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero
          ⟪vecE2, w⟫).differentiableAt.comp w (innerSL ℝ vecE2).differentiableAt)).smul_const
        vecE2)
  refine (hds.smul hgrad_diff.hasFDerivAt).congr_fderiv ?_; ext v
  simp only [smul_apply, ContinuousLinearMap.smulRight_apply, InnerProductSpace.toDual_apply_apply,
    innerSL_apply_apply, meanModelFullHessian, meanModelGradPhi, hw, mul_zero, zero_mul,
    deriv_symLogisticLoss_zero, zero_smul, zero_add, add_zero, real_inner_smul_left, smul_smul]
  dsimp only [PiLp.smul_apply, smul_eq_mul]; ring

/-- Symmetry of `Papers.arxiv_2212_07469.meanModelFullHessian`. -/
theorem isSymmetric_meanModelFullHessian {d : ℕ} (w : EuclideanSpace ℝ (Fin 3)) :
    (meanModelFullHessian d w :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)).IsSymmetric := fun u v ↦ by
  simp only [ContinuousLinearMap.coe_coe, meanModelFullHessian, smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, real_inner_smul_left,
    real_inner_smul_right]
  rw [real_inner_comm v vecE01, real_inner_comm u vecE01]; ring

/-- Top Hessian eigenvalue at a global minimizer $w$:
$\lambda_{\max}(\nabla^2 f(w)) = \frac{1}{2} d^2 g(w_2)^2$. -/
theorem eigenvalues_meanModelFullHessian_zero {d : ℕ} (_hd : 0 < d)
    (w : EuclideanSpace ℝ (Fin 3)) :
    (isSymmetric_meanModelFullHessian (d := d) w).eigenvalues
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)) 0 =
      (1 / 2 : ℝ) * (d : ℝ) ^ 2 * smoothedRelu (w 2) ^ 2 := by
  set H : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (meanModelFullHessian d w : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
  set hSym := isSymmetric_meanModelFullHessian (d := d) w
  set hn := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)
  set μ := (1 / 2 : ℝ) * (d : ℝ) ^ 2 * smoothedRelu (w 2) ^ 2
  have heig : Module.End.HasEigenvector H μ vecE01 := by
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, vecE01_ne_zero⟩
    change meanModelFullHessian d w vecE01 = μ • vecE01
    simp only [meanModelFullHessian, smul_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, real_inner_self_eq_norm_sq, norm_sq_vecE01, smul_smul]
    congr 1; dsimp [μ]; ring
  obtain ⟨i, hi⟩ := hSym.exists_eigenvalues_eq hn (Module.End.hasEigenvalue_of_hasEigenvector heig)
  have hle_eig0 : μ ≤ hSym.eigenvalues hn 0 := hi ▸ hSym.eigenvalues_antitone hn (Fin.zero_le i)
  have heig0_le : hSym.eigenvalues hn 0 ≤ μ := by
    set v₀ := hSym.eigenvectorBasis hn 0
    have hv₀_norm_pos : 0 < ‖v₀‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (hSym.hasEigenvector_eigenvectorBasis hn 0).2)
    have hinner_lhs : ⟪H v₀, v₀⟫ = hSym.eigenvalues hn 0 * ‖v₀‖ ^ 2 := by
      rw [hSym.apply_eigenvectorBasis hn 0, real_inner_smul_left, real_inner_self_eq_norm_sq]; rfl
    have hinner_rhs : ⟪H v₀, v₀⟫ =
        ((1 / 4 : ℝ) * (d : ℝ) ^ 2 * smoothedRelu (w 2) ^ 2) * ⟪vecE01, v₀⟫ ^ 2 := by
      change ⟪meanModelFullHessian d w v₀, v₀⟫ = _
      simp only [meanModelFullHessian, smul_apply, ContinuousLinearMap.smulRight_apply,
        innerSL_apply_apply, real_inner_smul_left, real_inner_comm v₀ vecE01]; ring
    have hcs : ⟪vecE01, v₀⟫ ^ 2 ≤ 2 * ‖v₀‖ ^ 2 := by
      have hab := abs_real_inner_le_norm vecE01 v₀
      rw [← abs_of_nonneg (mul_nonneg (norm_nonneg vecE01) (norm_nonneg v₀))] at hab
      have hsq := sq_le_sq.mpr hab; rwa [mul_pow, norm_sq_vecE01] at hsq
    have hprod : hSym.eigenvalues hn 0 * ‖v₀‖ ^ 2 ≤ μ * ‖v₀‖ ^ 2 :=
      calc hSym.eigenvalues hn 0 * ‖v₀‖ ^ 2 = ⟪H v₀, v₀⟫ := hinner_lhs.symm
        _ = ((1 / 4 : ℝ) * (d : ℝ) ^ 2 * smoothedRelu (w 2) ^ 2) * ⟪vecE01, v₀⟫ ^ 2 := hinner_rhs
        _ ≤ ((1 / 4 : ℝ) * (d : ℝ) ^ 2 * smoothedRelu (w 2) ^ 2) * (2 * ‖v₀‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = μ * ‖v₀‖ ^ 2 := by dsimp [μ]; ring
    exact (mul_le_mul_iff_left₀ hv₀_norm_pos).mp hprod
  exact le_antisymm heig0_le hle_eig0

/-- At a global minimizer with zero bias ($w_2 = 0$), the top Hessian eigenvalue is
$d^2 / (4\pi)$. -/
theorem eigenvalues_meanModelFullHessian_zero_at_zero {d : ℕ} (hd : 0 < d)
    {w : EuclideanSpace ℝ (Fin 3)} (hw2 : w 2 = 0) :
    (isSymmetric_meanModelFullHessian (d := d) w).eigenvalues
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)) 0 = (d : ℝ) ^ 2 / (4 * Real.pi) := by
  rw [eigenvalues_meanModelFullHessian_zero hd w, hw2, smoothedRelu_zero_sq]; ring

/-- Combined Hessian remark at global minimizers of `meanModelFullObj d`: when $d > 0$ and
$w_0 + w_1 = 0$, the gradient vanishes, the objective is $C^2$, the Hessian is symmetric, and its
top eigenvalue equals $\frac{1}{2} d^2 g(w_2)^2$ (and $d^2 / (4\pi)$ when $w_2 = 0$). -/
theorem meanModelFullObj_globalMin_hessian {d : ℕ} (hd : 0 < d) {w : EuclideanSpace ℝ (Fin 3)}
    (hw : w 0 + w 1 = 0) :
    gradient (meanModelFullObj d) w = 0 ∧ ContDiff ℝ 2 (meanModelFullObj d) ∧
      HasFDerivAt (gradient (meanModelFullObj d)) (meanModelFullHessian d w) w ∧
      (meanModelFullHessian d w :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)).IsSymmetric ∧
      (isSymmetric_meanModelFullHessian (d := d) w).eigenvalues
        (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)) 0 =
        (1 / 2 : ℝ) * (d : ℝ) ^ 2 * smoothedRelu (w 2) ^ 2 ∧
      (w 2 = 0 → (isSymmetric_meanModelFullHessian (d := d) w).eigenvalues
        (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)) 0 = (d : ℝ) ^ 2 / (4 * Real.pi)) :=
  ⟨meanModelFullObj_gradient_eq_zero hw, meanModelFullObj_contDiff,
    hasFDerivAt_gradient_meanModelFullObj hw, isSymmetric_meanModelFullHessian (d := d) w,
    eigenvalues_meanModelFullHessian_zero hd w,
    fun hw2 ↦ eigenvalues_meanModelFullHessian_zero_at_zero hd hw2⟩

/-! ### Intended-domain non-vacuity witnesses -/

/-- Non-vacuity witness for `meanModel_gf_regime` at $d = 200$, $A_0 = 1$, $\delta = 4$. -/
theorem meanModel_gf_regime_witness :
    let d : ℕ := 200; let A₀ : ℝ := 1; let δ : ℝ := 4
    let η : ℝ := (8 - δ) * Real.pi / (d : ℝ) ^ 2
    let γ : ℝ := (1 / 200 : ℝ) * min δ (min (8 - δ) ((8 - δ) / |A₀|))
    ∃ b_inf : ℝ, Tendsto (meanModelB d η A₀ 0) atTop (𝓝 b_inf) ∧
      Tendsto (meanModelA d η A₀ 0) atTop (𝓝 0) ∧ -(η / γ) * |A₀| ≤ b_inf ∧ b_inf ≤ 0 := by
  intro d A₀ δ η γ
  have hη_le : (8 - δ) * Real.pi / (d : ℝ) ^ 2 ≤
      ((1 / 200 : ℝ) * min δ (min (8 - δ) ((8 - δ) / |A₀|))) / |A₀| := by
    rw [show (1 / 200 : ℝ) * min δ (min (8 - δ) ((8 - δ) / |A₀|)) = 1 / 50 by
      dsimp [A₀, δ]; norm_num]
    dsimp [d, A₀, δ]; norm_num; linarith [Real.pi_lt_four]
  obtain ⟨b_inf, h1, h2, h3, h4, _⟩ := meanModel_gf_regime (d := d) (by omega)
    (A₀ := A₀) one_ne_zero (δ := δ) (by norm_num) (by norm_num) hη_le
  exact ⟨b_inf, h1, h2, h3, h4⟩

/-- Non-vacuity witness for `meanModel_eos_regime` at $d = 1$, $A_0 = 1$, $\delta = 2$
($\eta = 10\pi$), showing the non-hitting condition holds for all $t \ge 1$ and
$b_\infty < -0.087$. -/
theorem meanModel_eos_regime_witness :
    let d : ℕ := 1; let A₀ : ℝ := 1; let η : ℝ := 10 * Real.pi / (d : ℝ) ^ 2
    (∀ t ≥ 1,
      (1 / 2 : ℝ) * (d : ℝ) ^ 2 * smoothedRelu (meanModelB d η A₀ 0 t) ^ 2 > 2 / η →
        meanModelA d η A₀ 0 t ≠ 0) ∧
      ∃ b_inf : ℝ, Tendsto (meanModelB d η A₀ 0) atTop (𝓝 b_inf) ∧ b_inf < -0.087 := by
  intro d A₀ η
  have hη_eq : η = 10 * Real.pi := by dsimp [η, d]; norm_num
  have hb1 : meanModelB d η A₀ 0 1 ≤ -(5 / 8 : ℝ) := by
    rw [meanModelB_succ, meanModelB_zero, meanModelA_zero, hη_eq]
    have hs0_le2 : |1 * smoothedRelu 0| ≤ 2 := by
      rw [one_mul, abs_of_pos (smoothedRelu_pos 0), smoothedRelu_zero]
      exact (inv_anti₀ zero_lt_one (Real.le_sqrt (by norm_num) (by positivity) |>.mpr
        (by linarith [Real.pi_gt_three]))).trans (by norm_num)
    have hdiv := le_deriv_symLogisticLoss_div (mul_pos one_pos (smoothedRelu_pos 0)).ne'
    simp only [hs0_le2, ↓reduceIte, mul_one, le_div_iff₀ (mul_pos one_pos (smoothedRelu_pos 0))]
      at hdiv
    have hpi_ge : 1 ≤ Real.sqrt (Real.pi / 2) :=
      (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith [Real.pi_gt_three])
    have hsq2 : Real.sqrt (2 * Real.pi) = 2 * Real.sqrt (Real.pi / 2) := by
      rw [show (2 * Real.pi : ℝ) = 2 ^ 2 * (Real.pi / 2) by ring, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    have hprod : (5 / 8 : ℝ) ≤ 10 * Real.pi * deriv symLogisticLoss (1 * smoothedRelu 0) * 1 *
        cdf (gaussianReal 0 1) 0 := by
      rw [TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
      have h1 : (5 / 8 : ℝ) * Real.sqrt (Real.pi / 2) =
          10 * Real.pi * ((1 / 8 : ℝ) * (1 * smoothedRelu 0)) * 1 * (1 / 2) := by
        rw [one_mul, smoothedRelu_zero, hsq2]
        field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < Real.pi / 2)).ne']
        rw [Real.sq_sqrt (by positivity)]; ring
      calc (5 / 8 : ℝ) ≤ (5 / 8 : ℝ) * Real.sqrt (Real.pi / 2) := by nlinarith
        _ = 10 * Real.pi * ((1 / 8 : ℝ) * (1 * smoothedRelu 0)) * 1 * (1 / 2) := h1
        _ ≤ 10 * Real.pi * deriv symLogisticLoss (1 * smoothedRelu 0) * 1 * (1 / 2) := by gcongr
    linarith
  have hg1_lt : smoothedRelu (meanModelB d η A₀ 0 1) < 2 / Real.sqrt (10 * Real.pi) := by
    have hle_pdf :=
      smoothedRelu_le_gaussianPDFReal_of_nonpos (by linarith : meanModelB d η A₀ 0 1 ≤ 0)
    rw [TauCeti.Probability.gaussianPDFReal_zero_one] at hle_pdf
    have hsq_lb : (25 / 64 : ℝ) ≤ meanModelB d η A₀ 0 1 ^ 2 := by nlinarith
    have hexp_lb : (5 / 4 : ℝ) < Real.exp (meanModelB d η A₀ 0 1 ^ 2 / 2) ^ 2 := by
      rw [← Real.exp_nat_mul, show (2 : ℕ) * (meanModelB d η A₀ 0 1 ^ 2 / 2) =
        meanModelB d η A₀ 0 1 ^ 2 by ring]
      linarith [Real.add_one_le_exp (meanModelB d η A₀ 0 1 ^ 2)]
    have hexp_neg_lt : Real.exp (-(meanModelB d η A₀ 0 1 ^ 2 / 2)) < 2 / Real.sqrt 5 := by
      refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
      rw [div_pow, Real.sq_sqrt (by norm_num), Real.exp_neg, inv_pow,
        inv_lt_iff_one_lt_mul₀ (by positivity)]; linarith
    have hsqrt10 : Real.sqrt (10 * Real.pi) = Real.sqrt 5 * Real.sqrt (2 * Real.pi) := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 5)]; congr 1; ring
    exact hle_pdf.trans_lt (by
      rw [hsqrt10, show 2 / (Real.sqrt 5 * Real.sqrt (2 * Real.pi)) =
        (Real.sqrt (2 * Real.pi))⁻¹ * (2 / Real.sqrt 5) by ring]
      exact mul_lt_mul_of_pos_left hexp_neg_lt (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))))
  have h_nz : ∀ t ≥ 1,
      (1 / 2 : ℝ) * (d : ℝ) ^ 2 * smoothedRelu (meanModelB d η A₀ 0 t) ^ 2 > 2 / η →
        meanModelA d η A₀ 0 t ≠ 0 := fun t ht hgt ↦ by
    have hanti := meanModelB_antitone d (η := η) (by rw [hη_eq]; positivity) A₀ 0
    have hlt_y := (strictMono_smoothedRelu.monotone (hanti ht)).trans_lt hg1_lt
    have hpos_t := smoothedRelu_nonneg (meanModelB d η A₀ 0 t)
    have hsq_lt : smoothedRelu (meanModelB d η A₀ 0 t) ^ 2 <
        (2 / Real.sqrt (10 * Real.pi)) ^ 2 := by gcongr
    have hrhs : (1 / 2 : ℝ) * (d : ℝ) ^ 2 * (2 / Real.sqrt (10 * Real.pi)) ^ 2 = 2 / η := by
      dsimp [d]; rw [hη_eq, div_pow, Real.sq_sqrt (by positivity)]; field_simp [Real.pi_pos.ne']
      ring
    linarith [mul_lt_mul_of_pos_left hsq_lt (by dsimp [d]; norm_num : (0 : ℝ) < 1 / 2 * d ^ 2)]
  exact ⟨h_nz, meanModel_eos_regime_ten_pi (d := d) zero_lt_one (A₀ := A₀) h_nz⟩

end Papers.arxiv_2212_07469

end
