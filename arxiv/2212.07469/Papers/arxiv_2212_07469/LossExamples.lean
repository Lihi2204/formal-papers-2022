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

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2212_07469.Losses
public import Papers.arxiv_2212_07469.MeanModel

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Concrete Loss Function Examples and Origin-Rate Bounds

Formalization in Lean with standard axioms of the four concrete loss families from
`arXiv:2212.07469v1`: the logistic and rescaled symmetrized logistic losses ($\beta = 2$),
the square root loss ($\beta = 2$), the Huber loss ($\beta = +\infty$), and the higher-order
loss family $\ell_\beta$ ($\beta > 1$), together with verification of `(A1)`, `(A2)`, `(A2+)`,
`(A3)`, and $1$-Lipschitzness of the derivatives, as well as the global-decay counterexample for
$\ell_\beta$.

## Main declarations

- `logisticLoss`, `logisticLoss_def`, `hasDerivAt_logisticLoss`: standard logistic loss
  $\ell_{\mathrm{logi}}(z) = \log(1 + e^{-z})$ and its derivative.
- `rescaledSymLogisticLoss`, `rescaledSymLogisticLoss_def`,
  `rescaledSymLogisticLoss_eq_symLogisticLoss`, `contDiff_rescaledSymLogisticLoss`,
  `hasDerivAt_rescaledSymLogisticLoss`, `deriv_rescaledSymLogisticLoss`,
  `deriv_rescaledSymLogisticLoss_eq_exp`, `lipschitzWith_deriv_rescaledSymLogisticLoss`,
  `instIsSingleNeuronLossRescaledSymLogisticLoss`, `deriv_rescaledSymLogisticLoss_div_lt_one`,
  `deriv_rescaledSymLogisticLoss_div_le_quarter`, `hasOriginRate_rescaledSymLogisticLoss`,
  `hasLowerOriginRate_rescaledSymLogisticLoss`: rescaled symmetrized logistic loss, smoothness,
  `(A1)`, `(A2)` and `(A3)` with $\beta = 2$, and the explicit quarter-neighborhood decay bound.
- `sqrtLoss`, `sqrtLoss_def`, `contDiff_sqrtLoss`, `hasDerivAt_sqrtLoss`, `deriv_sqrtLoss`,
  `lipschitzWith_deriv_sqrtLoss`, `instIsSingleNeuronLossSqrtLoss`, `deriv_sqrtLoss_div_lt_one`,
  `deriv_sqrtLoss_div_le_two_fifths`, `hasOriginRate_sqrtLoss`, `hasLowerOriginRate_sqrtLoss`:
  square root loss $\sqrt{1 + s^2}$, smoothness, `(A1)`, `(A2)` and `(A3)` with $\beta = 2$, and
  the two-fifths neighborhood decay bound.
- `huberLoss`, `huberLoss_def`, `hasDerivAt_huberLoss`, `deriv_huberLoss`,
  `lipschitzWith_deriv_huberLoss`, `contDiffAt_huberLoss_zero`,
  `instIsSingleNeuronLossHuberLoss`, `hasOriginRate_huberLoss`: Huber loss, $1$-Lipschitz
  derivative, `(A1)`, and `(A2)` with $\beta = \top$.
- `higherOrderConst`, `higherOrderRadius`, `higherOrderDeriv`, `higherOrderLoss`,
  `continuous_higherOrderDeriv`, `hasDerivAt_higherOrderLoss`, `deriv_higherOrderLoss`,
  `lipschitzWith_deriv_higherOrderLoss`, `isSingleNeuronLoss_higherOrderLoss`,
  `deriv_higherOrderLoss_div_lt_one`, `deriv_higherOrderLoss_div_le_on`,
  `hasOriginRate_higherOrderLoss`, `hasLowerOriginRate_higherOrderLoss`: higher-order loss
  family $\ell_\beta$ for $\beta > 1$ with `(A1)`, `(A2)`, `(A3)`, and sharp guarded decay.
- `counterexample_higherOrderLoss_global_decay`: counterexample disproving the unguarded
  global decay bound for $\ell_\beta$ at $\beta = 2$, $s = 10$.

## Source correspondence

`main_neurips.tex` (`arXiv:2212.07469v1`):
- Section 1 (line 132): `logisticLoss`.
- Appendix C (Example 1, lines 832–859):
  - Rescaled and symmetrized logistic loss: `rescaledSymLogisticLoss`,
    `deriv_rescaledSymLogisticLoss_div_le_quarter`, `hasOriginRate_rescaledSymLogisticLoss`,
    `hasLowerOriginRate_rescaledSymLogisticLoss`.
  - Square root loss: `sqrtLoss`, `deriv_sqrtLoss_div_le_two_fifths`, `hasOriginRate_sqrtLoss`,
    `hasLowerOriginRate_sqrtLoss`.
  - Huber loss: `huberLoss`, `hasOriginRate_huberLoss`.
  - Higher-order loss: `higherOrderConst`, `higherOrderRadius`, `higherOrderDeriv`,
    `higherOrderLoss`, `isSingleNeuronLoss_higherOrderLoss`, `deriv_higherOrderLoss_div_le_on`,
    `hasOriginRate_higherOrderLoss`, `hasLowerOriginRate_higherOrderLoss`.

## Formalization Notes

3. `main_neurips.tex` (`arXiv:2212.07469v1`, line 857, higher-order item of Example 1):
   the inequality $\ell_\beta'(s)/s \le 1 - c_\ell |s|^\beta$ with $c_\ell = c_\beta \wedge r_\beta$
   is stated without restricting to $|s| \le r_\beta$ (or truncating via
   $\mathbf{1}\{|s| \le c_\ell\}$). For $\beta = 2$ and $s = 10$,
   $\ell_2'(10)/10 = 1/10 > -373/27 = 1 - c_\ell \cdot 10^2$
   (`counterexample_higherOrderLoss_global_decay`). Adding the guard $|s| \le r_\beta$
   (`deriv_higherOrderLoss_div_le_on`) or the indicator truncation in `(A2)`
   (`hasOriginRate_higherOrderLoss`) yields the valid bound.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped ContDiff NNReal Topology

namespace Papers.arxiv_2212_07469

/-! ### Logistic and Rescaled Symmetrized Logistic Losses -/

section LogisticLoss

/-- Standard logistic loss $\ell_{\mathrm{logi}}(z) = \log(1 + e^{-z})$. -/
def logisticLoss (z : ℝ) : ℝ :=
  Real.log (1 + Real.exp (-z))

/-- Definitional unfolding of `logisticLoss`. -/
theorem logisticLoss_def (z : ℝ) : logisticLoss z = Real.log (1 + Real.exp (-z)) := by
  rfl

/-- Derivative of `logisticLoss`: $\ell_{\mathrm{logi}}'(z) = -1 / (1 + e^z)$. -/
theorem hasDerivAt_logisticLoss (z : ℝ) :
    HasDerivAt logisticLoss (-1 / (1 + Real.exp z)) z := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp (-t)) (-Real.exp (-z)) z := by
    simpa using ((hasDerivAt_id z).neg.exp).const_add 1
  refine (h1.log (by positivity)).congr_deriv ?_
  rw [Real.exp_neg]
  field_simp [Real.exp_ne_zero z, (by positivity : 1 + Real.exp z ≠ 0),
    (by positivity : 1 + (Real.exp z)⁻¹ ≠ 0)]
  ring

/-- Rescaled and symmetrized logistic loss
$\ell_{\mathrm{rsym}}(s) = \frac{1}{2}\ell_{\mathrm{logi}}(-2s) +
\frac{1}{2}\ell_{\mathrm{logi}}(2s)$. -/
def rescaledSymLogisticLoss (s : ℝ) : ℝ :=
  (1 / 2 : ℝ) * logisticLoss (-2 * s) + (1 / 2 : ℝ) * logisticLoss (2 * s)

/-- Definitional unfolding of `rescaledSymLogisticLoss`. -/
theorem rescaledSymLogisticLoss_def (s : ℝ) :
    rescaledSymLogisticLoss s =
      (1 / 2 : ℝ) * logisticLoss (-2 * s) + (1 / 2 : ℝ) * logisticLoss (2 * s) := by
  rfl

/-- Equivalence $\ell_{\mathrm{rsym}}(s) = \ell_{\mathrm{sym}}(2s)$. -/
theorem rescaledSymLogisticLoss_eq_symLogisticLoss (s : ℝ) :
    rescaledSymLogisticLoss s = symLogisticLoss (2 * s) := by
  simp only [rescaledSymLogisticLoss_def, logisticLoss_def, symLogisticLoss_def]
  rw [show -(-2 * s) = 2 * s by ring, show -(2 * s) = -2 * s by ring]
  ring

/-- Smoothness ($C^n$ for all $n$) of `rescaledSymLogisticLoss`. -/
@[fun_prop]
theorem contDiff_rescaledSymLogisticLoss {n : WithTop ℕ∞} :
    ContDiff ℝ n rescaledSymLogisticLoss := by
  have heq : rescaledSymLogisticLoss = fun s ↦ symLogisticLoss (2 * s) :=
    funext rescaledSymLogisticLoss_eq_symLogisticLoss
  rw [heq]
  exact contDiff_symLogisticLoss.comp (contDiff_const.mul contDiff_id)

private lemma tanh_eq_exp_two_sub (s : ℝ) :
    Real.tanh s = (Real.exp (2 * s) - 1) / (Real.exp (2 * s) + 1) := by
  rw [Real.tanh_eq, Real.exp_neg, show (2 : ℝ) * s = s + s by ring, Real.exp_add]
  field_simp [Real.exp_ne_zero s, (by positivity : Real.exp s + (Real.exp s)⁻¹ ≠ 0),
    (by positivity : Real.exp s * Real.exp s + 1 ≠ 0)]

/-- Derivative of `rescaledSymLogisticLoss`: $\ell_{\mathrm{rsym}}'(s) = \tanh(s)$. -/
theorem hasDerivAt_rescaledSymLogisticLoss (s : ℝ) :
    HasDerivAt rescaledSymLogisticLoss (Real.tanh s) s := by
  have heq : rescaledSymLogisticLoss = fun t ↦ symLogisticLoss (2 * t) :=
    funext rescaledSymLogisticLoss_eq_symLogisticLoss
  rw [heq]
  have hmul : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 s := by
    simpa using (hasDerivAt_id s).const_mul (2 : ℝ)
  refine ((hasDerivAt_symLogisticLoss (2 * s)).comp s hmul).congr_deriv ?_
  rw [tanh_eq_exp_two_sub]
  ring

/-- Pointwise derivative `deriv rescaledSymLogisticLoss s = Real.tanh s`. -/
theorem deriv_rescaledSymLogisticLoss (s : ℝ) :
    deriv rescaledSymLogisticLoss s = Real.tanh s :=
  (hasDerivAt_rescaledSymLogisticLoss s).deriv

/-- Exponential form of `deriv rescaledSymLogisticLoss`. -/
theorem deriv_rescaledSymLogisticLoss_eq_exp (s : ℝ) :
    deriv rescaledSymLogisticLoss s = (Real.exp (2 * s) - 1) / (Real.exp (2 * s) + 1) := by
  rw [deriv_rescaledSymLogisticLoss, tanh_eq_exp_two_sub]

private lemma hasDerivAt_tanh (s : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh s ^ 2) s := by
  have heq : Real.tanh = fun t ↦ 2 * deriv symLogisticLoss (2 * t) := by
    ext t
    rw [deriv_symLogisticLoss, tanh_eq_exp_two_sub]
    ring
  rw [heq]
  have hmul : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 s := by
    simpa using (hasDerivAt_id s).const_mul (2 : ℝ)
  have hd : HasDerivAt (fun t ↦ 2 * deriv symLogisticLoss (2 * t))
      (2 * ((Real.exp (2 * s) / (Real.exp (2 * s) + 1) ^ 2) * 2)) s :=
    ((hasDerivAt_deriv_symLogisticLoss (2 * s)).comp s hmul).const_mul 2
  refine hd.congr_deriv ?_
  rw [← heq, tanh_eq_exp_two_sub]
  field_simp [(by positivity : Real.exp (2 * s) + 1 ≠ 0)]
  ring

/-- `deriv rescaledSymLogisticLoss` is $1$-Lipschitz on $\mathbb{R}$. -/
theorem lipschitzWith_deriv_rescaledSymLogisticLoss :
    LipschitzWith 1 (deriv rescaledSymLogisticLoss) := by
  rw [funext deriv_rescaledSymLogisticLoss]
  refine lipschitzWith_of_nnNorm_deriv_le (fun s ↦ (hasDerivAt_tanh s).differentiableAt) fun s ↦ ?_
  rw [← NNReal.coe_le_coe, NNReal.coe_one, coe_nnNorm, Real.norm_eq_abs,
    (hasDerivAt_tanh s).deriv]
  have hsq : Real.tanh s ^ 2 < 1 := Real.tanh_sq_lt_one s
  have hnn : 0 ≤ 1 - Real.tanh s ^ 2 := sub_nonneg.mpr hsq.le
  rw [abs_of_nonneg hnn]
  linarith [sq_nonneg (Real.tanh s)]

/-- `rescaledSymLogisticLoss` satisfies the single-neuron loss assumptions `(A1)`. -/
scoped instance instIsSingleNeuronLossRescaledSymLogisticLoss :
    IsSingleNeuronLoss rescaledSymLogisticLoss where
  convex := by
    refine Monotone.convexOn_univ_of_deriv
      (fun s ↦ (hasDerivAt_rescaledSymLogisticLoss s).differentiableAt) ?_
    rw [funext deriv_rescaledSymLogisticLoss]
    refine monotone_of_deriv_nonneg (fun s ↦ (hasDerivAt_tanh s).differentiableAt) fun s ↦ ?_
    rw [(hasDerivAt_tanh s).deriv]
    exact sub_nonneg.mpr (Real.tanh_sq_lt_one s).le
  even s := by
    simp only [rescaledSymLogisticLoss_eq_symLogisticLoss, mul_neg]
    exact symLogisticLoss_even (2 * s)
  lipschitz := by
    refine lipschitzWith_of_nnNorm_deriv_le
      (fun s ↦ (hasDerivAt_rescaledSymLogisticLoss s).differentiableAt) fun s ↦ ?_
    rw [← NNReal.coe_le_coe, NNReal.coe_one, coe_nnNorm, Real.norm_eq_abs,
      deriv_rescaledSymLogisticLoss]
    exact (Real.abs_tanh_lt_one s).le
  differentiable s := (hasDerivAt_rescaledSymLogisticLoss s).differentiableAt
  contDiffAt_zero := contDiff_rescaledSymLogisticLoss.contDiffAt
  secondDeriv_zero := by
    rw [funext deriv_rescaledSymLogisticLoss, (hasDerivAt_tanh 0).deriv, Real.tanh_zero]
    norm_num

private lemma tanh_pos_of_pos {s : ℝ} (hs : 0 < s) : 0 < Real.tanh s := by
  rw [tanh_eq_exp_two_sub]
  have hgt : 1 < Real.exp (2 * s) := Real.one_lt_exp_iff.mpr (by linarith)
  exact div_pos (by linarith) (by positivity)

private lemma tanh_lt_self {s : ℝ} (hs : 0 < s) : Real.tanh s < s := by
  let f : ℝ → ℝ := fun t ↦ t - Real.tanh t
  have hf : ∀ t, HasDerivAt f (Real.tanh t ^ 2) t := fun t ↦
    ((hasDerivAt_id t).sub (hasDerivAt_tanh t)).congr_deriv (by ring)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (fun t ↦ Real.tanh t ^ 2) hs
    (fun t _ ↦ (hf t).continuousAt.continuousWithinAt) fun t _ ↦ hf t
  rw [show f 0 = 0 by simp [f], sub_zero, sub_zero, eq_div_iff hs.ne'] at hslope
  have hpos : 0 < Real.tanh c ^ 2 * s := mul_pos (sq_pos_of_pos (tanh_pos_of_pos hc.1)) hs
  dsimp [f] at hslope
  linarith

private lemma tanh_le_self {s : ℝ} (hs : 0 ≤ s) : Real.tanh s ≤ s := by
  rcases eq_or_lt_of_le hs with rfl | hpos
  · simp
  · exact (tanh_lt_self hpos).le

/-- Strict secant bound $\ell_{\mathrm{rsym}}'(s)/s < 1$ for all $s \ne 0$. -/
theorem deriv_rescaledSymLogisticLoss_div_lt_one :
    ∀ s ≠ 0, deriv rescaledSymLogisticLoss s / s < 1 := by
  intro s hs
  rw [deriv_rescaledSymLogisticLoss]
  rcases lt_or_gt_of_ne hs with hneg | hpos
  · have ht := tanh_lt_self (neg_pos.mpr hneg)
    have hdiv : Real.tanh s / s = Real.tanh (-s) / (-s) := by
      rw [Real.tanh_neg, neg_div_neg_eq]
    rw [hdiv]
    exact (div_lt_one (neg_pos.mpr hneg)).mpr ht
  · exact (div_lt_one hpos).mpr (tanh_lt_self hpos)

private lemma tanh_div_le_quarter_of_le {s : ℝ} (hs0 : s ≠ 0) (hs : |s| ≤ 1 / 4) :
    Real.tanh s / s ≤ 1 - (1 / 4 : ℝ) * |s| ^ 2 := by
  wlog hpos : 0 < s
  · have hneg : s < 0 := lt_of_le_of_ne (not_lt.mp hpos) hs0
    have hneg_pos : 0 < -s := neg_pos.mpr hneg
    have hmain := this hneg_pos.ne' (by rwa [abs_neg]) hneg_pos
    simpa [Real.tanh_neg, neg_div_neg_eq, abs_neg] using hmain
  rw [abs_of_pos hpos] at hs ⊢
  let h0 : ℝ → ℝ := fun t ↦ Real.tanh t - t + (1 / 4 : ℝ) * t ^ 3
  let h1 : ℝ → ℝ := fun t ↦ (3 / 4 : ℝ) * t ^ 2 - Real.tanh t ^ 2
  let h2 : ℝ → ℝ := fun t ↦ (3 / 2 : ℝ) * t - 2 * Real.tanh t * (1 - Real.tanh t ^ 2)
  let h3 : ℝ → ℝ := fun t ↦ (3 / 2 : ℝ) - 2 * (1 - Real.tanh t ^ 2) * (1 - 3 * Real.tanh t ^ 2)
  have hd0 : ∀ t, HasDerivAt h0 (h1 t) t := fun t ↦ by
    have hp := ((hasDerivAt_tanh t).sub (hasDerivAt_id t)).add
      ((hasDerivAt_pow 3 t).const_mul (1 / 4 : ℝ))
    refine hp.congr_deriv ?_
    dsimp [h1]
    ring
  have hd1 : ∀ t, HasDerivAt h1 (h2 t) t := fun t ↦ by
    have hp := ((hasDerivAt_pow 2 t).const_mul (3 / 4 : ℝ)).sub ((hasDerivAt_tanh t).pow 2)
    refine hp.congr_deriv ?_
    dsimp [h2]
    ring
  have hd2 : ∀ t, HasDerivAt h2 (h3 t) t := fun t ↦ by
    have h1m : HasDerivAt (fun u ↦ 1 - Real.tanh u ^ 2)
        (-2 * Real.tanh t * (1 - Real.tanh t ^ 2)) t := by
      have hp := (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_tanh t).pow 2)
      exact hp.congr_deriv (by ring)
    have hmul := ((hasDerivAt_tanh t).const_mul (2 : ℝ)).mul h1m
    have hlin := ((hasDerivAt_id t).const_mul (3 / 2 : ℝ)).sub hmul
    refine hlin.congr_deriv ?_
    dsimp [h3]
    ring
  have hh3_nonpos : ∀ t ∈ Ioo (0 : ℝ) (1 / 4), h3 t ≤ 0 := fun t ht ↦ by
    have ht_nn : 0 ≤ Real.tanh t := (tanh_pos_of_pos ht.1).le
    have ht_le : Real.tanh t ≤ 1 / 4 := (tanh_le_self ht.1.le).trans ht.2.le
    have hsq : Real.tanh t ^ 2 ≤ 1 / 16 := by nlinarith
    have ha : (15 / 16 : ℝ) ≤ 1 - Real.tanh t ^ 2 := by linarith
    have hb : (13 / 16 : ℝ) ≤ 1 - 3 * Real.tanh t ^ 2 := by linarith
    dsimp [h3]
    nlinarith
  have hh2_nonpos : ∀ x ∈ Ioc (0 : ℝ) (1 / 4), h2 x ≤ 0 := fun x hx ↦ by
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h2 h3 hx.1
      (fun t _ ↦ (hd2 t).continuousAt.continuousWithinAt) fun t _ ↦ hd2 t
    have hc_mem : c ∈ Ioo (0 : ℝ) (1 / 4) := ⟨hc.1, hc.2.trans_le hx.2⟩
    rw [show h2 0 = 0 by simp [h2], sub_zero, sub_zero, eq_div_iff hx.1.ne'] at hslope
    nlinarith [hh3_nonpos c hc_mem, hx.1]
  have hh1_nonpos : ∀ x ∈ Ioc (0 : ℝ) (1 / 4), h1 x ≤ 0 := fun x hx ↦ by
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h1 h2 hx.1
      (fun t _ ↦ (hd1 t).continuousAt.continuousWithinAt) fun t _ ↦ hd1 t
    have hc_mem : c ∈ Ioc (0 : ℝ) (1 / 4) := ⟨hc.1, hc.2.le.trans hx.2⟩
    rw [show h1 0 = 0 by simp [h1], sub_zero, sub_zero, eq_div_iff hx.1.ne'] at hslope
    nlinarith [hh2_nonpos c hc_mem, hx.1]
  have hh0_nonpos : h0 s ≤ 0 := by
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h0 h1 hpos
      (fun t _ ↦ (hd0 t).continuousAt.continuousWithinAt) fun t _ ↦ hd0 t
    have hc_mem : c ∈ Ioc (0 : ℝ) (1 / 4) := ⟨hc.1, hc.2.le.trans hs⟩
    rw [show h0 0 = 0 by simp [h0], sub_zero, sub_zero, eq_div_iff hpos.ne'] at hslope
    nlinarith [hh1_nonpos c hc_mem, hpos]
  dsimp [h0] at hh0_nonpos
  rw [div_le_iff₀ hpos]
  nlinarith

/-- Explicit quadratic origin-rate bound for `rescaledSymLogisticLoss` on $|s| < 1/4$. -/
theorem deriv_rescaledSymLogisticLoss_div_le_quarter :
    ∀ {s : ℝ}, s ≠ 0 → |s| < 1 / 4 →
      deriv rescaledSymLogisticLoss s / s ≤ 1 - (1 / 4 : ℝ) * |s| ^ 2 := by
  intro s hs0 hs
  rw [deriv_rescaledSymLogisticLoss]
  exact tanh_div_le_quarter_of_le hs0 hs.le

/-- `rescaledSymLogisticLoss` satisfies `(A2)` with exponent $\beta = 2$. -/
theorem hasOriginRate_rescaledSymLogisticLoss :
    HasOriginRate rescaledSymLogisticLoss (2 : ℝ) := by
  rw [hasOriginRate_coe_iff]
  refine ⟨by norm_num, 1 / 4, by norm_num, fun s hs ↦ ?_⟩
  split_ifs with hsc
  · have hpow : |s| ^ (2 : ℝ) = |s| ^ 2 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hpow, deriv_rescaledSymLogisticLoss]
    exact tanh_div_le_quarter_of_le hs hsc
  · simpa using (deriv_rescaledSymLogisticLoss_div_lt_one s hs).le

/-- `rescaledSymLogisticLoss` satisfies the lower origin-rate bound `(A3)` with $\beta = 2$. -/
theorem hasLowerOriginRate_rescaledSymLogisticLoss :
    HasLowerOriginRate rescaledSymLogisticLoss 2 := by
  rw [hasLowerOriginRate_iff]
  refine ⟨by norm_num, 1, by norm_num, fun s hs ↦ ?_⟩
  have hpow : |s| ^ (2 : ℝ) = s ^ 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
  rw [one_mul, hpow, deriv_rescaledSymLogisticLoss]
  suffices hpos_bound : ∀ u > 0, 1 - u ^ 2 ≤ Real.tanh u / u by
    rcases lt_or_gt_of_ne hs with hneg | hpos
    · have hu := hpos_bound (-s) (neg_pos.mpr hneg)
      simpa [Real.tanh_neg, neg_div_neg_eq] using hu
    · exact hpos_bound s hpos
  intro u hu
  let k : ℝ → ℝ := fun t ↦ Real.tanh t - t + t ^ 3
  let k' : ℝ → ℝ := fun t ↦ 3 * t ^ 2 - Real.tanh t ^ 2
  have hk : ∀ t, HasDerivAt k (k' t) t := fun t ↦ by
    have hp := ((hasDerivAt_tanh t).sub (hasDerivAt_id t)).add (hasDerivAt_pow 3 t)
    refine hp.congr_deriv ?_
    dsimp [k']
    ring
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope k k' hu
    (fun t _ ↦ (hk t).continuousAt.continuousWithinAt) fun t _ ↦ hk t
  have htc_nn : 0 ≤ Real.tanh c := (tanh_pos_of_pos hc.1).le
  have htc_le : Real.tanh c ≤ c := tanh_le_self hc.1.le
  have hk'c : 0 ≤ k' c := by
    dsimp [k']
    nlinarith
  rw [show k 0 = 0 by simp [k], sub_zero, sub_zero, eq_div_iff hu.ne'] at hslope
  have hku : 0 ≤ k u := by nlinarith
  dsimp [k] at hku
  rw [le_div_iff₀ hu]
  nlinarith

end LogisticLoss

/-! ### Square Root Loss -/

section SqrtLoss

/-- Square root loss $\ell_{\mathrm{sqrt}}(s) = \sqrt{1 + s^2}$. -/
def sqrtLoss (s : ℝ) : ℝ :=
  Real.sqrt (1 + s ^ 2)

/-- Definitional unfolding of `sqrtLoss`. -/
theorem sqrtLoss_def (s : ℝ) : sqrtLoss s = Real.sqrt (1 + s ^ 2) := by
  rfl

/-- Smoothness ($C^n$ for all $n$) of `sqrtLoss`. -/
@[fun_prop]
theorem contDiff_sqrtLoss {n : WithTop ℕ∞} : ContDiff ℝ n sqrtLoss :=
  (contDiff_const.add (contDiff_id.pow 2)).sqrt fun _ ↦ by positivity

/-- Derivative of `sqrtLoss`: $\ell_{\mathrm{sqrt}}'(s) = s / \sqrt{1 + s^2}$. -/
theorem hasDerivAt_sqrtLoss (s : ℝ) :
    HasDerivAt sqrtLoss (s / Real.sqrt (1 + s ^ 2)) s := by
  have hinner : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * s) s := by
    simpa using (hasDerivAt_pow 2 s).const_add 1
  refine (hinner.sqrt (by positivity)).congr_deriv ?_
  have hrt : Real.sqrt (1 + s ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hrt]

/-- Pointwise derivative `deriv sqrtLoss s = s / Real.sqrt (1 + s ^ 2)`. -/
theorem deriv_sqrtLoss (s : ℝ) : deriv sqrtLoss s = s / Real.sqrt (1 + s ^ 2) :=
  (hasDerivAt_sqrtLoss s).deriv

private lemma hasDerivAt_deriv_sqrtLoss (s : ℝ) :
    HasDerivAt (deriv sqrtLoss) (1 / ((1 + s ^ 2) * Real.sqrt (1 + s ^ 2))) s := by
  rw [funext deriv_sqrtLoss]
  have hrt : 0 < Real.sqrt (1 + s ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hrt_d : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 + t ^ 2)) (s / Real.sqrt (1 + s ^ 2)) s :=
    (hasDerivAt_sqrtLoss s).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ (sqrtLoss_def t).symm)
  have hd := (hasDerivAt_id s).div hrt_d hrt.ne'
  refine hd.congr_deriv ?_
  have hsq : Real.sqrt (1 + s ^ 2) ^ 2 = 1 + s ^ 2 := Real.sq_sqrt (by positivity)
  simp only [id_eq]
  field_simp [hrt.ne', (by positivity : 1 + s ^ 2 ≠ 0)]
  rw [hsq]
  ring

/-- `deriv sqrtLoss` is $1$-Lipschitz on $\mathbb{R}$. -/
theorem lipschitzWith_deriv_sqrtLoss : LipschitzWith 1 (deriv sqrtLoss) := by
  refine lipschitzWith_of_nnNorm_deriv_le
    (fun s ↦ (hasDerivAt_deriv_sqrtLoss s).differentiableAt) fun s ↦ ?_
  rw [← NNReal.coe_le_coe, NNReal.coe_one, coe_nnNorm, Real.norm_eq_abs,
    (hasDerivAt_deriv_sqrtLoss s).deriv]
  have h1 : (1 : ℝ) ≤ 1 + s ^ 2 := by linarith [sq_nonneg s]
  have hrt : (1 : ℝ) ≤ Real.sqrt (1 + s ^ 2) :=
    calc
      (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + s ^ 2) := Real.sqrt_le_sqrt h1
  have hden : (1 : ℝ) ≤ (1 + s ^ 2) * Real.sqrt (1 + s ^ 2) := by nlinarith
  rw [abs_of_nonneg (by positivity)]
  exact div_le_one_of_le₀ hden (by positivity)

/-- `sqrtLoss` satisfies the single-neuron loss assumptions `(A1)`. -/
scoped instance instIsSingleNeuronLossSqrtLoss : IsSingleNeuronLoss sqrtLoss where
  convex := by
    refine Monotone.convexOn_univ_of_deriv
      (fun s ↦ (hasDerivAt_sqrtLoss s).differentiableAt) ?_
    refine monotone_of_deriv_nonneg (fun s ↦ (hasDerivAt_deriv_sqrtLoss s).differentiableAt)
      fun s ↦ ?_
    rw [(hasDerivAt_deriv_sqrtLoss s).deriv]
    positivity
  even s := by simp [sqrtLoss_def]
  lipschitz := by
    refine lipschitzWith_of_nnNorm_deriv_le (fun s ↦ (hasDerivAt_sqrtLoss s).differentiableAt)
      fun s ↦ ?_
    rw [← NNReal.coe_le_coe, NNReal.coe_one, coe_nnNorm, Real.norm_eq_abs, deriv_sqrtLoss]
    have hrt : 0 < Real.sqrt (1 + s ^ 2) := Real.sqrt_pos.mpr (by positivity)
    rw [abs_div, abs_of_pos hrt, div_le_one hrt, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith)
  differentiable s := (hasDerivAt_sqrtLoss s).differentiableAt
  contDiffAt_zero := contDiff_sqrtLoss.contDiffAt
  secondDeriv_zero := by
    rw [(hasDerivAt_deriv_sqrtLoss 0).deriv]
    norm_num

/-- Strict secant bound $\ell_{\mathrm{sqrt}}'(s)/s < 1$ for all $s \ne 0$. -/
theorem deriv_sqrtLoss_div_lt_one : ∀ s ≠ 0, deriv sqrtLoss s / s < 1 := by
  intro s hs
  rw [deriv_sqrtLoss]
  have hrt_gt : 1 < Real.sqrt (1 + s ^ 2) :=
    calc
      (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (1 + s ^ 2) :=
        Real.sqrt_lt_sqrt (by norm_num) (by linarith [sq_pos_of_ne_zero hs])
  have heq : s / Real.sqrt (1 + s ^ 2) / s = 1 / Real.sqrt (1 + s ^ 2) := by
    field_simp [hs]
  rw [heq]
  exact div_lt_one (by positivity) |>.mpr hrt_gt

private lemma sqrtLoss_div_le_two_fifths_of_le {s : ℝ} (hs0 : s ≠ 0) (hs : |s| ≤ 2 / 5) :
    deriv sqrtLoss s / s ≤ 1 - (2 / 5 : ℝ) * |s| ^ 2 := by
  rw [deriv_sqrtLoss]
  have heq : s / Real.sqrt (1 + s ^ 2) / s = 1 / Real.sqrt (1 + s ^ 2) := by
    field_simp [hs0]
  rw [heq, sq_abs]
  set u := s ^ 2
  have hu_nn : 0 ≤ u := sq_nonneg s
  have hu_le : u ≤ 4 / 25 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg s) hs 2
    rw [sq_abs] at h1
    linarith
  have hfac_pos : 0 < 1 - (2 / 5 : ℝ) * u := by linarith
  have hrt_pos : 0 < Real.sqrt (1 + u) := Real.sqrt_pos.mpr (by positivity)
  rw [div_le_iff₀ hrt_pos]
  have hpoly : (1 : ℝ) ≤ (1 - (2 / 5 : ℝ) * u) ^ 2 * (1 + u) := by
    have hid : (1 - (2 / 5 : ℝ) * u) ^ 2 * (1 + u) - 1 =
        u * (5 - 16 * u + 4 * u ^ 2) / 25 := by ring
    have hquad : 0 ≤ 5 - 16 * u + 4 * u ^ 2 := by nlinarith [sq_nonneg u]
    nlinarith
  calc
    (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt ((1 - (2 / 5 : ℝ) * u) ^ 2 * (1 + u)) := Real.sqrt_le_sqrt hpoly
    _ = (1 - (2 / 5 : ℝ) * u) * Real.sqrt (1 + u) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hfac_pos.le]

/-- Explicit quadratic origin-rate bound for `sqrtLoss` on $|s| < 2/5$. -/
theorem deriv_sqrtLoss_div_le_two_fifths :
    ∀ {s : ℝ}, s ≠ 0 → |s| < 2 / 5 →
      deriv sqrtLoss s / s ≤ 1 - (2 / 5 : ℝ) * |s| ^ 2 :=
  fun hs0 hs ↦ sqrtLoss_div_le_two_fifths_of_le hs0 hs.le

/-- `sqrtLoss` satisfies `(A2)` with exponent $\beta = 2$. -/
theorem hasOriginRate_sqrtLoss : HasOriginRate sqrtLoss (2 : ℝ) := by
  rw [hasOriginRate_coe_iff]
  refine ⟨by norm_num, 2 / 5, by norm_num, fun s hs ↦ ?_⟩
  split_ifs with hsc
  · have hpow : |s| ^ (2 : ℝ) = |s| ^ 2 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hpow]
    exact sqrtLoss_div_le_two_fifths_of_le hs hsc
  · simpa using (deriv_sqrtLoss_div_lt_one s hs).le

/-- `sqrtLoss` satisfies the lower origin-rate bound `(A3)` with $\beta = 2$. -/
theorem hasLowerOriginRate_sqrtLoss : HasLowerOriginRate sqrtLoss 2 := by
  rw [hasLowerOriginRate_iff]
  refine ⟨by norm_num, 1 / 2, by norm_num, fun s hs ↦ ?_⟩
  have hpow : |s| ^ (2 : ℝ) = s ^ 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
  rw [hpow, deriv_sqrtLoss]
  have heq : s / Real.sqrt (1 + s ^ 2) / s = 1 / Real.sqrt (1 + s ^ 2) := by
    field_simp [hs]
  rw [heq]
  set u := s ^ 2
  have hrt_pos : 0 < Real.sqrt (1 + u) := Real.sqrt_pos.mpr (by positivity)
  rcases le_or_gt 2 u with hu2 | hu2
  · have hle : 1 - (1 / 2 : ℝ) * u ≤ 0 := by linarith
    exact hle.trans (div_nonneg (by norm_num) hrt_pos.le)
  · have hfac_nn : 0 ≤ 1 - (1 / 2 : ℝ) * u := by linarith
    have hpoly : (1 - (1 / 2 : ℝ) * u) ^ 2 * (1 + u) ≤ 1 := by
      have hid : 1 - (1 - (1 / 2 : ℝ) * u) ^ 2 * (1 + u) = u ^ 2 * (3 - u) / 4 := by ring
      have hpos : 0 ≤ u ^ 2 * (3 - u) / 4 := by nlinarith [sq_nonneg u]
      linarith
    have hprod : (1 - (1 / 2 : ℝ) * u) * Real.sqrt (1 + u) ≤ 1 := by
      calc
        (1 - (1 / 2 : ℝ) * u) * Real.sqrt (1 + u)
            = Real.sqrt ((1 - (1 / 2 : ℝ) * u) ^ 2 * (1 + u)) := by
              rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hfac_nn]
        _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hpoly
        _ = 1 := Real.sqrt_one
    exact (le_div_iff₀ hrt_pos).mpr hprod

end SqrtLoss

/-! ### Huber Loss -/

section HuberLoss

/-- Huber loss $\ell_{\mathrm{Hub}}(s) = \frac{s^2}{2}$ for $|s| \le 1$ and $|s| - \frac{1}{2}$
otherwise. -/
def huberLoss (s : ℝ) : ℝ :=
  if |s| ≤ 1 then s ^ 2 / 2 else |s| - 1 / 2

/-- Definitional unfolding of `huberLoss`. -/
theorem huberLoss_def (s : ℝ) :
    huberLoss s = if |s| ≤ 1 then s ^ 2 / 2 else |s| - 1 / 2 := by
  rfl

private lemma huberDeriv_eq_clamp (s : ℝ) :
    (if |s| ≤ 1 then s else if 0 < s then (1 : ℝ) else -1) = max (-1) (min 1 s) := by
  split_ifs with h1 h2
  · obtain ⟨hl, hr⟩ := abs_le.mp h1
    rw [min_eq_right hr, max_eq_right hl]
  · have hgt : 1 < s := by
      rcases abs_cases s with ⟨hs, _⟩ | ⟨hs, hsneg⟩
      · linarith
      · linarith
    rw [min_eq_left hgt.le, max_eq_right (by norm_num)]
  · have hlt : s < -1 := by
      rcases abs_cases s with ⟨hs, hspos⟩ | ⟨hs, _⟩
      · linarith
      · linarith
    rw [min_eq_right (by linarith), max_eq_left hlt.le]

/-- Derivative of `huberLoss` everywhere on $\mathbb{R}$. -/
theorem hasDerivAt_huberLoss (s : ℝ) :
    HasDerivAt huberLoss (if |s| ≤ 1 then s else if 0 < s then 1 else -1) s := by
  rcases lt_trichotomy s (-1) with hs_neg | rfl | hs_gt
  · have hneg : ¬ |s| ≤ 1 := by rw [abs_of_neg (by linarith)]; linarith
    have hnot : ¬ 0 < s := by linarith
    simp only [hneg, ↓reduceIte, hnot]
    have hev : huberLoss =ᶠ[𝓝 s] fun x : ℝ ↦ -x - 1 / 2 := by
      filter_upwards [Iio_mem_nhds hs_neg] with x (hx : x < -1)
      have hx_not : ¬ |x| ≤ 1 := by rw [abs_of_neg (by linarith)]; linarith
      rw [huberLoss_def]
      split_ifs
      rw [abs_of_neg (by linarith)]
    have hd : HasDerivAt (fun x : ℝ ↦ -x - 1 / 2) (-1) s := by
      simpa using ((hasDerivAt_id s).neg.sub_const (1 / 2 : ℝ))
    exact hd.congr_of_eventuallyEq hev
  · simp only [abs_neg, abs_one, le_refl, ↓reduceIte]
    have hleft : HasDerivWithinAt huberLoss (-1) (Iic (-1)) (-1) := by
      have hd : HasDerivWithinAt (fun x : ℝ ↦ -x - 1 / 2) (-1) (Iic (-1)) (-1) := by
        simpa using ((hasDerivAt_id (-1 : ℝ)).neg.sub_const (1 / 2 : ℝ)).hasDerivWithinAt
      refine hd.congr (fun x (hx : x ≤ -1) ↦ ?_) (by norm_num [huberLoss_def])
      rcases eq_or_lt_of_le hx with rfl | hx_lt
      · norm_num [huberLoss_def]
      · have hx_not : ¬ |x| ≤ 1 := by rw [abs_of_neg (by linarith)]; linarith
        rw [huberLoss_def]
        split_ifs
        rw [abs_of_neg (by linarith)]
    have hright : HasDerivWithinAt huberLoss (-1) (Ici (-1)) (-1) := by
      have hd : HasDerivWithinAt (fun x : ℝ ↦ x ^ 2 / 2) (-1) (Ici (-1)) (-1) := by
        have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) (-1) (-1) := by
          simpa using ((hasDerivAt_pow 2 (-1 : ℝ)).div_const 2).congr_deriv (by norm_num)
        exact h1.hasDerivWithinAt
      have hev : (fun x : ℝ ↦ x ^ 2 / 2) =ᶠ[𝓝[Ici (-1)] (-1)] huberLoss := by
        filter_upwards [inter_mem self_mem_nhdsWithin
          (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (-1 : ℝ) < 1)))] with x hx
        have hx_le : |x| ≤ 1 := abs_le.mpr ⟨hx.1, hx.2.le⟩
        simp [huberLoss_def, hx_le]
      exact hd.congr_of_eventuallyEq hev.symm (by norm_num [huberLoss_def])
    simpa [Iic_union_Ici, hasDerivWithinAt_univ] using hleft.union hright
  · rcases lt_trichotomy s 1 with hs_mid | rfl | hs_pos
    · have hs_le : |s| ≤ 1 := abs_le.mpr ⟨hs_gt.le, hs_mid.le⟩
      simp only [hs_le, ↓reduceIte]
      have hev : huberLoss =ᶠ[𝓝 s] fun x : ℝ ↦ x ^ 2 / 2 := by
        filter_upwards [Ioo_mem_nhds hs_gt hs_mid] with x hx
        have hx_le : |x| ≤ 1 := abs_le.mpr ⟨hx.1.le, hx.2.le⟩
        simp [huberLoss_def, hx_le]
      have hd : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) s s :=
        ((hasDerivAt_pow 2 s).div_const 2).congr_deriv (by ring)
      exact hd.congr_of_eventuallyEq hev
    · simp only [abs_one, le_refl, ↓reduceIte]
      have hleft : HasDerivWithinAt huberLoss 1 (Iic 1) 1 := by
        have hd : HasDerivWithinAt (fun x : ℝ ↦ x ^ 2 / 2) 1 (Iic 1) 1 := by
          have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) 1 1 :=
            ((hasDerivAt_pow 2 (1 : ℝ)).div_const 2).congr_deriv (by norm_num)
          exact h1.hasDerivWithinAt
        have hev : (fun x : ℝ ↦ x ^ 2 / 2) =ᶠ[𝓝[Iic 1] 1] huberLoss := by
          filter_upwards [inter_mem self_mem_nhdsWithin
            (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 1)))] with x hx
          have hx_le : |x| ≤ 1 := abs_le.mpr ⟨hx.2.le, hx.1⟩
          simp [huberLoss_def, hx_le]
        exact hd.congr_of_eventuallyEq hev.symm (by norm_num [huberLoss_def])
      have hright : HasDerivWithinAt huberLoss 1 (Ici 1) 1 := by
        have hd : HasDerivWithinAt (fun x : ℝ ↦ x - 1 / 2) 1 (Ici 1) 1 := by
          simpa using ((hasDerivAt_id (1 : ℝ)).sub_const (1 / 2 : ℝ)).hasDerivWithinAt
        refine hd.congr (fun x (hx : 1 ≤ x) ↦ ?_) (by norm_num [huberLoss_def])
        rcases eq_or_lt_of_le hx with rfl | hx_gt
        · norm_num [huberLoss_def]
        · have hx_not : ¬ |x| ≤ 1 := by rw [abs_of_pos (by linarith)]; linarith
          rw [huberLoss_def]
          split_ifs
          rw [abs_of_pos (by linarith)]
      simpa [Iic_union_Ici, hasDerivWithinAt_univ] using hleft.union hright
    · have hnot : ¬ |s| ≤ 1 := by rw [abs_of_pos (by linarith)]; linarith
      have hpos : 0 < s := by linarith
      simp only [hnot, ↓reduceIte, hpos]
      have hev : huberLoss =ᶠ[𝓝 s] fun x : ℝ ↦ x - 1 / 2 := by
        filter_upwards [Ioi_mem_nhds hs_pos] with x (hx : 1 < x)
        have hx_not : ¬ |x| ≤ 1 := by rw [abs_of_pos (by linarith)]; linarith
        rw [huberLoss_def]
        split_ifs
        rw [abs_of_pos (by linarith)]
      have hd : HasDerivAt (fun x : ℝ ↦ x - 1 / 2) 1 s := by
        simpa using (hasDerivAt_id s).sub_const (1 / 2 : ℝ)
      exact hd.congr_of_eventuallyEq hev

/-- Pointwise derivative formula for `huberLoss`. -/
theorem deriv_huberLoss (s : ℝ) :
    deriv huberLoss s = if |s| ≤ 1 then s else if 0 < s then 1 else -1 :=
  (hasDerivAt_huberLoss s).deriv

/-- `deriv huberLoss` is $1$-Lipschitz on $\mathbb{R}$. -/
theorem lipschitzWith_deriv_huberLoss : LipschitzWith 1 (deriv huberLoss) := by
  refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
  rw [deriv_huberLoss, deriv_huberLoss, huberDeriv_eq_clamp, huberDeriv_eq_clamp,
    NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
  have hmin : ∀ x y : ℝ, min (1 : ℝ) x - min 1 y ≤ |x - y| := fun x y ↦ by
    have hadd : min (1 : ℝ) y + |x - y| = min (1 + |x - y|) (y + |x - y|) :=
      (min_add_add_right 1 y |x - y|).symm
    have h1 : min (1 : ℝ) x ≤ 1 + |x - y| :=
      (min_le_left _ _).trans (by linarith [abs_nonneg (x - y)])
    have h2 : min (1 : ℝ) x ≤ y + |x - y| :=
      (min_le_right _ _).trans (by linarith [le_abs_self (x - y)])
    linarith [hadd, le_min h1 h2]
  have hmin_abs : ∀ x y : ℝ, |min (1 : ℝ) x - min 1 y| ≤ |x - y| := fun x y ↦
    abs_le.mpr ⟨by have := hmin y x; rw [abs_sub_comm] at this; linarith, hmin x y⟩
  have hmax : ∀ x y : ℝ, max (-1 : ℝ) x - max (-1) y ≤ |x - y| := fun x y ↦ by
    have hadd : max (-1 : ℝ) y + |x - y| = max (-1 + |x - y|) (y + |x - y|) :=
      (max_add_add_right (-1) y |x - y|).symm
    have h1 : (-1 : ℝ) ≤ max (-1 + |x - y|) (y + |x - y|) :=
      le_max_of_le_left (by linarith [abs_nonneg (x - y)])
    have h2 : x ≤ max (-1 + |x - y|) (y + |x - y|) :=
      le_max_of_le_right (by linarith [le_abs_self (x - y)])
    linarith [hadd, max_le h1 h2]
  have hmax_abs : ∀ x y : ℝ, |max (-1 : ℝ) x - max (-1) y| ≤ |x - y| := fun x y ↦
    abs_le.mpr ⟨by have := hmax y x; rw [abs_sub_comm] at this; linarith, hmax x y⟩
  exact (hmax_abs (min 1 s) (min 1 t)).trans (hmin_abs s t)

/-- `huberLoss` is $C^2$ in a neighborhood of the origin. -/
theorem contDiffAt_huberLoss_zero : ContDiffAt ℝ 2 huberLoss 0 := by
  have hev : huberLoss =ᶠ[𝓝 (0 : ℝ)] fun x : ℝ ↦ x ^ 2 / 2 := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with
      x hx
    have hx_le : |x| ≤ 1 := abs_le.mpr ⟨hx.1.le, hx.2.le⟩
    simp [huberLoss_def, hx_le]
  have hcd : ContDiffAt ℝ 2 (fun x : ℝ ↦ x ^ 2 / 2) 0 := by fun_prop
  exact hcd.congr_of_eventuallyEq hev

/-- `huberLoss` satisfies the single-neuron loss assumptions `(A1)`. -/
scoped instance instIsSingleNeuronLossHuberLoss : IsSingleNeuronLoss huberLoss where
  convex := by
    refine Monotone.convexOn_univ_of_deriv (fun s ↦ (hasDerivAt_huberLoss s).differentiableAt) ?_
    intro s t hst
    rw [deriv_huberLoss, deriv_huberLoss, huberDeriv_eq_clamp, huberDeriv_eq_clamp]
    exact max_le_max le_rfl (min_le_min le_rfl hst)
  even s := by simp [huberLoss_def]
  lipschitz := by
    refine lipschitzWith_of_nnNorm_deriv_le (fun s ↦ (hasDerivAt_huberLoss s).differentiableAt)
      fun s ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, deriv_huberLoss, huberDeriv_eq_clamp,
      abs_le]
    refine ⟨le_max_left _ _, max_le (by norm_num) ((min_le_left _ _).trans le_rfl)⟩
  differentiable s := (hasDerivAt_huberLoss s).differentiableAt
  contDiffAt_zero := contDiffAt_huberLoss_zero
  secondDeriv_zero := by
    have hev : deriv huberLoss =ᶠ[𝓝 (0 : ℝ)] fun x : ℝ ↦ x := by
      filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with
        x hx
      have hx_le : |x| ≤ 1 := abs_le.mpr ⟨hx.1.le, hx.2.le⟩
      simp [deriv_huberLoss, hx_le]
    rw [hev.deriv_eq]
    simp

/-- `huberLoss` satisfies `(A2)` with exponent $\beta = \top$. -/
theorem hasOriginRate_huberLoss : HasOriginRate huberLoss ⊤ := by
  rw [hasOriginRate_top_iff]
  intro s hs
  rw [deriv_huberLoss]
  split_ifs with h1 h2
  · rw [div_self hs]
  · exact div_le_one_of_le₀ (by rcases abs_cases s with ⟨hs', _⟩ | ⟨hs', _⟩ <;> linarith)
      h2.le
  · have hlt : s < -1 := by
      rcases abs_cases s with ⟨hs', _⟩ | ⟨hs', _⟩ <;> linarith
    have heq : (-1 : ℝ) / s = 1 / (-s) := by ring
    rw [heq]
    exact div_le_one_of_le₀ (by linarith) (by linarith)

end HuberLoss

/-! ### Higher-Order Loss Family and Global-Decay Counterexample -/

section HigherOrderLoss

/-- Scaling constant $c_\beta = \frac{1}{\beta + 1} \left(\frac{\beta}{\beta + 1}\right)^\beta$
for the higher-order loss family. -/
def higherOrderConst (β : ℝ) : ℝ :=
  (1 / (β + 1)) * (β / (β + 1)) ^ β

/-- Definitional unfolding of `higherOrderConst`. -/
theorem higherOrderConst_def (β : ℝ) :
    higherOrderConst β = (1 / (β + 1)) * (β / (β + 1)) ^ β := by
  rfl

/-- Cutoff radius $r_\beta = \frac{\beta + 1}{\beta}$ for the higher-order loss family. -/
def higherOrderRadius (β : ℝ) : ℝ :=
  (β + 1) / β

/-- Definitional unfolding of `higherOrderRadius`. -/
theorem higherOrderRadius_def (β : ℝ) : higherOrderRadius β = (β + 1) / β := by
  rfl

/-- Derivative profile defining the higher-order loss $\ell_\beta$ for $\beta > 1$. -/
def higherOrderDeriv (β s : ℝ) : ℝ :=
  if s ^ 2 < higherOrderRadius β ^ 2 then s * (1 - higherOrderConst β * |s| ^ β)
  else if 0 < s then 1 else if s < 0 then -1 else 0

/-- Definitional unfolding of `higherOrderDeriv`. -/
theorem higherOrderDeriv_def (β s : ℝ) :
    higherOrderDeriv β s =
      if s ^ 2 < higherOrderRadius β ^ 2 then s * (1 - higherOrderConst β * |s| ^ β)
      else if 0 < s then 1 else if s < 0 then -1 else 0 := by
  rfl

/-- Higher-order loss $\ell_\beta(s) = \int_0^s \ell_\beta'(t)\,\mathrm{d}t$. -/
def higherOrderLoss (β s : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..s, higherOrderDeriv β t

/-- Definitional unfolding of `higherOrderLoss`. -/
theorem higherOrderLoss_def (β s : ℝ) :
    higherOrderLoss β s = ∫ t in (0 : ℝ)..s, higherOrderDeriv β t := by
  rfl

private lemma higherOrderRadius_gt_one {β : ℝ} (hβ : 1 < β) : 1 < higherOrderRadius β := by
  rw [higherOrderRadius_def, one_lt_div (by linarith)]
  linarith

private lemma higherOrderConst_pos {β : ℝ} (hβ : 1 < β) : 0 < higherOrderConst β := by
  rw [higherOrderConst_def]
  exact mul_pos (by positivity) (Real.rpow_pos_of_pos (by positivity) β)

private lemma higherOrderConst_lt_one {β : ℝ} (hβ : 1 < β) : higherOrderConst β < 1 := by
  rw [higherOrderConst_def]
  have hle : (β / (β + 1)) ^ β ≤ 1 :=
    Real.rpow_le_one (by positivity) ((div_le_one (by positivity)).mpr (by linarith)) (by linarith)
  have hfrac : 1 / (β + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  nlinarith [show (0 : ℝ) < 1 / (β + 1) by positivity]

private lemma higherOrderConst_mul_radius_rpow {β : ℝ} (hβ : 1 < β) :
    higherOrderConst β * higherOrderRadius β ^ β = 1 / (β + 1) := by
  rw [higherOrderConst_def, higherOrderRadius_def, mul_assoc,
    ← Real.mul_rpow (by positivity) (by positivity)]
  have hprod : (β / (β + 1)) * ((β + 1) / β) = 1 := by
    field_simp [(by linarith : β ≠ 0), (by linarith : β + 1 ≠ 0)]
  rw [hprod, Real.one_rpow, mul_one]

private lemma higherOrderConst_mul_succ_mul_radius_rpow {β : ℝ} (hβ : 1 < β) :
    higherOrderConst β * (β + 1) * higherOrderRadius β ^ β = 1 := by
  have h1 := higherOrderConst_mul_radius_rpow hβ
  have h2 : higherOrderConst β * (β + 1) * higherOrderRadius β ^ β =
      (β + 1) * (higherOrderConst β * higherOrderRadius β ^ β) := by ring
  rw [h2, h1]
  field_simp [(by linarith : β + 1 ≠ 0)]

private lemma higherOrderRadius_mul_val {β : ℝ} (hβ : 1 < β) :
    higherOrderRadius β * (1 - higherOrderConst β * higherOrderRadius β ^ β) = 1 := by
  rw [higherOrderConst_mul_radius_rpow hβ, higherOrderRadius_def]
  field_simp [(by linarith : β ≠ 0), (by linarith : β + 1 ≠ 0)]
  ring

private lemma higherOrderDeriv_eq_piecewise {β : ℝ} (hβ : 1 < β) (s : ℝ) :
    higherOrderDeriv β s =
      if s ≤ -higherOrderRadius β then -1
      else if s ≤ higherOrderRadius β then s * (1 - higherOrderConst β * |s| ^ β) else 1 := by
  have hr_pos : 0 < higherOrderRadius β := (zero_lt_one.trans (higherOrderRadius_gt_one hβ))
  have hr_val := higherOrderRadius_mul_val hβ
  rw [higherOrderDeriv_def]
  rcases lt_trichotomy s (-higherOrderRadius β) with h1 | h1 | h1
  · have hsq : ¬ s ^ 2 < higherOrderRadius β ^ 2 := by
      rw [sq_lt_sq, abs_of_pos hr_pos, abs_of_neg (by linarith)]
      linarith
    simp [h1.le, hsq, (by linarith : ¬ 0 < s), (by linarith : s < 0)]
  · subst h1
    simp only [neg_sq, lt_self_iff_false, ↓reduceIte,
      (by linarith : ¬ 0 < -higherOrderRadius β),
      (by linarith : -higherOrderRadius β < 0), le_refl]
  · rcases lt_trichotomy s (higherOrderRadius β) with h2 | h2 | h2
    · have hsq : s ^ 2 < higherOrderRadius β ^ 2 := by
        rw [sq_lt_sq, abs_of_pos hr_pos, abs_lt]
        exact ⟨h1, h2⟩
      simp [not_le.mpr h1, h2.le, hsq]
    · subst h2
      simp only [lt_self_iff_false, ↓reduceIte, hr_pos,
        (by linarith : ¬ higherOrderRadius β ≤ -higherOrderRadius β), le_refl,
        abs_of_pos hr_pos, hr_val]
    · have hsq : ¬ s ^ 2 < higherOrderRadius β ^ 2 := by
        rw [sq_lt_sq, abs_of_pos hr_pos, abs_of_pos (hr_pos.trans h2)]
        exact not_lt.mpr h2.le
      simp only [not_le.mpr h1, not_le.mpr h2, ↓reduceIte, hsq, hr_pos.trans h2]

/-- Continuity of `higherOrderDeriv β` on $\mathbb{R}$ for $\beta > 1$. -/
theorem continuous_higherOrderDeriv {β : ℝ} (hβ : 1 < β) :
    Continuous (higherOrderDeriv β) := by
  rw [funext (higherOrderDeriv_eq_piecewise hβ)]
  have hr_pos : 0 < higherOrderRadius β := zero_lt_one.trans (higherOrderRadius_gt_one hβ)
  have hr_val := higherOrderRadius_mul_val hβ
  have hmid : Continuous fun s : ℝ ↦ s * (1 - higherOrderConst β * |s| ^ β) :=
    continuous_id.mul (continuous_const.sub
      (continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith))))
  have hright : Continuous fun s : ℝ ↦
      if s ≤ higherOrderRadius β then s * (1 - higherOrderConst β * |s| ^ β) else 1 := by
    refine Continuous.if_le hmid continuous_const continuous_id continuous_const fun s hs ↦ ?_
    rw [hs, abs_of_pos hr_pos, hr_val]
  refine Continuous.if_le continuous_const hright continuous_id continuous_const fun s hs ↦ ?_
  subst hs
  simp only [(by linarith : -higherOrderRadius β ≤ higherOrderRadius β), ↓reduceIte,
    abs_neg, abs_of_pos hr_pos]
  linarith [hr_val]

/-- Derivative of `higherOrderLoss β` everywhere on $\mathbb{R}$. -/
theorem hasDerivAt_higherOrderLoss {β : ℝ} (hβ : 1 < β) (s : ℝ) :
    HasDerivAt (higherOrderLoss β) (higherOrderDeriv β s) s :=
  intervalIntegral.integral_hasDerivAt_right
    ((continuous_higherOrderDeriv hβ).intervalIntegrable 0 s)
    ((continuous_higherOrderDeriv hβ).stronglyMeasurableAtFilter _ _)
    (continuous_higherOrderDeriv hβ).continuousAt

/-- Pointwise derivative `deriv (higherOrderLoss β) s = higherOrderDeriv β s`. -/
theorem deriv_higherOrderLoss {β : ℝ} (hβ : 1 < β) (s : ℝ) :
    deriv (higherOrderLoss β) s = higherOrderDeriv β s :=
  (hasDerivAt_higherOrderLoss hβ s).deriv

private lemma hasDerivAt_id_mul_abs_rpow {β : ℝ} (hβ : 1 < β) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t * |t| ^ β) ((β + 1) * |s| ^ β) s := by
  rcases lt_trichotomy s 0 with hneg | rfl | hpos
  · have hev : (fun t : ℝ ↦ t * |t| ^ β) =ᶠ[𝓝 s] fun t : ℝ ↦ -((-t) ^ (β + 1)) := by
      filter_upwards [Iio_mem_nhds hneg] with t (ht : t < 0)
      have hnt : 0 < -t := neg_pos.mpr ht
      rw [abs_of_neg ht, show t * (-t) ^ β = -((-t) * (-t) ^ β) by ring,
        add_comm β 1, Real.rpow_add hnt, Real.rpow_one]
    have hd : HasDerivAt (fun t : ℝ ↦ -((-t) ^ (β + 1))) ((β + 1) * |s| ^ β) s := by
      have h1 := ((Real.hasDerivAt_rpow_const (x := -s) (p := β + 1)
        (Or.inl (neg_pos.mpr hneg).ne')).comp s (hasDerivAt_neg s)).neg
      refine h1.congr_deriv ?_
      rw [abs_of_neg hneg, show β + 1 - 1 = β by ring]
      ring
    exact hd.congr_of_eventuallyEq hev
  · rw [abs_zero, Real.zero_rpow (by linarith), mul_zero, hasDerivAt_iff_tendsto_slope]
    have hlim : Tendsto (fun t : ℝ ↦ |t| ^ β) (𝓝[≠] 0) (𝓝 0) := by
      have hcont : ContinuousAt (fun t : ℝ ↦ |t| ^ β) 0 :=
        (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)).continuousAt
      simpa [Real.zero_rpow (by linarith : β ≠ 0)] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    simp [slope, ht]
  · have hev : (fun t : ℝ ↦ t * |t| ^ β) =ᶠ[𝓝 s] fun t : ℝ ↦ t ^ (β + 1) := by
      filter_upwards [Ioi_mem_nhds hpos] with t (ht : 0 < t)
      rw [abs_of_pos ht, add_comm β 1, Real.rpow_add ht, Real.rpow_one]
    have hd : HasDerivAt (fun t : ℝ ↦ t ^ (β + 1)) ((β + 1) * |s| ^ β) s := by
      have h1 := Real.hasDerivAt_rpow_const (x := s) (p := β + 1) (Or.inl hpos.ne')
      refine h1.congr_deriv ?_
      rw [abs_of_pos hpos, show β + 1 - 1 = β by ring]
    exact hd.congr_of_eventuallyEq hev

private lemma hasDerivAt_higherOrderCore {β : ℝ} (hβ : 1 < β) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t * (1 - higherOrderConst β * |t| ^ β))
      (1 - higherOrderConst β * (β + 1) * |s| ^ β) s := by
  have heq : (fun t : ℝ ↦ t * (1 - higherOrderConst β * |t| ^ β)) =
      fun t : ℝ ↦ t - higherOrderConst β * (t * |t| ^ β) := by
    ext t
    ring
  rw [heq]
  have hd :=
    (hasDerivAt_id s).sub ((hasDerivAt_id_mul_abs_rpow hβ s).const_mul (higherOrderConst β))
  refine hd.congr_deriv ?_
  ring

private lemma higherOrderDeriv_Icc_mono_lip {β : ℝ} (hβ : 1 < β) {a b : ℝ}
    (ha : -higherOrderRadius β ≤ a) (hab : a ≤ b) (hb : b ≤ higherOrderRadius β) :
    0 ≤ higherOrderDeriv β b - higherOrderDeriv β a ∧
      higherOrderDeriv β b - higherOrderDeriv β a ≤ b - a := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · let r := higherOrderRadius β
    have hr_pos : 0 < r := zero_lt_one.trans (higherOrderRadius_gt_one hβ)
    let g : ℝ → ℝ := fun t ↦ t * (1 - higherOrderConst β * |t| ^ β)
    have hfg : ∀ t ∈ Icc (-r) r, higherOrderDeriv β t = g t := fun t ht ↦ by
      rw [higherOrderDeriv_eq_piecewise hβ t]
      rcases eq_or_lt_of_le ht.1 with hleft | hleft
      · rw [← hleft]
        dsimp only [r]
        simp only [le_rfl, ↓reduceIte]
        dsimp [g]
        dsimp only [r] at hr_pos ⊢
        rw [abs_neg, abs_of_pos hr_pos, neg_mul, higherOrderRadius_mul_val hβ]
      · have hle2 : t ≤ r := ht.2
        dsimp only [r] at hleft hle2 ⊢
        simp only [not_le.mpr hleft, hle2, ↓reduceIte, g]
    have hcd : ContinuousOn (higherOrderDeriv β) (Icc a b) :=
      (continuous_higherOrderDeriv hβ).continuousOn
    have hdiff : ∀ t ∈ Ioo a b,
        HasDerivAt (higherOrderDeriv β) (1 - higherOrderConst β * (β + 1) * |t| ^ β) t := by
      intro t ht
      have hev : higherOrderDeriv β =ᶠ[𝓝 t] g := by
        have ht1 : -r < t := ha.trans_lt ht.1
        have ht2 : t < r := ht.2.trans_le hb
        filter_upwards [Ioo_mem_nhds ht1 ht2] with u hu
        exact hfg u ⟨hu.1.le, hu.2.le⟩
      exact (hasDerivAt_higherOrderCore hβ t).congr_of_eventuallyEq hev
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (higherOrderDeriv β)
      (fun t ↦ 1 - higherOrderConst β * (β + 1) * |t| ^ β) hlt hcd hdiff
    have hc_abs : |c| ≤ r := abs_le.mpr ⟨ha.trans hc.1.le, hc.2.le.trans hb⟩
    have hc_rpow : |c| ^ β ≤ r ^ β := Real.rpow_le_rpow (abs_nonneg c) hc_abs (by linarith)
    have hprod_le : higherOrderConst β * (β + 1) * |c| ^ β ≤ 1 := by
      have hmul := mul_le_mul_of_nonneg_left hc_rpow
        (mul_nonneg (higherOrderConst_pos hβ).le (by linarith : 0 ≤ β + 1))
      exact hmul.trans_eq (higherOrderConst_mul_succ_mul_radius_rpow hβ)
    have hprod_nn : 0 ≤ higherOrderConst β * (β + 1) * |c| ^ β :=
      mul_nonneg (mul_nonneg (higherOrderConst_pos hβ).le (by linarith : 0 ≤ β + 1))
        (Real.rpow_nonneg (abs_nonneg c) β)
    rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hslope
    constructor <;> nlinarith [sub_pos.mpr hlt]

private lemma higherOrderDeriv_mono_lip {β : ℝ} (hβ : 1 < β) {x y : ℝ} (hxy : x ≤ y) :
    0 ≤ higherOrderDeriv β y - higherOrderDeriv β x ∧
      higherOrderDeriv β y - higherOrderDeriv β x ≤ y - x := by
  let r := higherOrderRadius β
  have hr_pos : 0 < r := zero_lt_one.trans (higherOrderRadius_gt_one hβ)
  let clamp : ℝ → ℝ := fun u ↦ max (-r) (min r u)
  have hclamp_eq : ∀ u : ℝ, higherOrderDeriv β u = higherOrderDeriv β (clamp u) := fun u ↦ by
    rw [higherOrderDeriv_eq_piecewise hβ u, higherOrderDeriv_eq_piecewise hβ (clamp u)]
    rcases le_or_gt u (-r) with h1 | h1
    · have hc : clamp u = -r := by
        dsimp [clamp]
        rw [min_eq_right (h1.trans (by linarith)), max_eq_left h1]
      rw [hc]
      dsimp only [r] at h1 ⊢
      split_ifs <;> linarith
    · rcases le_or_gt u r with h2 | h2
      · have hc : clamp u = u := by
          dsimp [clamp]
          rw [min_eq_right h2, max_eq_right h1.le]
        rw [hc]
      · have hc : clamp u = r := by
          dsimp [clamp]
          rw [min_eq_left h2.le, max_eq_right (by linarith)]
        rw [hc]
        dsimp only [r] at h1 h2 hr_pos ⊢
        split_ifs <;> try linarith
        rw [abs_of_pos hr_pos, higherOrderRadius_mul_val hβ]
  have hclamp_mem : ∀ u : ℝ, -r ≤ clamp u ∧ clamp u ≤ r := fun u ↦
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hclamp_mono : clamp x ≤ clamp y := max_le_max le_rfl (min_le_min le_rfl hxy)
  have hclamp_diff : clamp y - clamp x ≤ y - x := by
    have hmin : min r y - min r x ≤ y - x := by
      have h1 : min r x + (y - x) = min (r + (y - x)) (x + (y - x)) :=
        (min_add_add_right r x (y - x)).symm
      have h2 : min r y ≤ min (r + (y - x)) (x + (y - x)) :=
        le_min ((min_le_left r y).trans (by linarith)) ((min_le_right r y).trans (by linarith))
      linarith [h1, h2]
    have hmax : max (-r) (min r y) - max (-r) (min r x) ≤ min r y - min r x := by
      have h1 : max (-r) (min r x) + (min r y - min r x) =
          max (-r + (min r y - min r x)) (min r x + (min r y - min r x)) :=
        (max_add_add_right (-r) (min r x) (min r y - min r x)).symm
      have hle : min r x ≤ min r y := min_le_min le_rfl hxy
      have h2 : max (-r) (min r y) ≤
          max (-r + (min r y - min r x)) (min r x + (min r y - min r x)) :=
        max_le (le_max_of_le_left (by linarith [hle]))
          (le_max_of_le_right (by linarith))
      linarith [h1, h2]
    exact hmax.trans hmin
  rw [hclamp_eq x, hclamp_eq y]
  obtain ⟨h0, h1⟩ := higherOrderDeriv_Icc_mono_lip hβ (hclamp_mem x).1 hclamp_mono (hclamp_mem y).2
  exact ⟨h0, h1.trans hclamp_diff⟩

/-- `deriv (higherOrderLoss β)` is $1$-Lipschitz on $\mathbb{R}$ for $\beta > 1$. -/
theorem lipschitzWith_deriv_higherOrderLoss {β : ℝ} (hβ : 1 < β) :
    LipschitzWith 1 (deriv (higherOrderLoss β)) := by
  rw [funext (deriv_higherOrderLoss hβ)]
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
  rcases le_total x y with hxy | hyx
  · obtain ⟨h0, h1⟩ := higherOrderDeriv_mono_lip hβ hxy
    rw [abs_of_nonpos (sub_nonpos.mpr (by linarith)),
      abs_of_nonpos (sub_nonpos.mpr hxy)]
    linarith
  · obtain ⟨h0, h1⟩ := higherOrderDeriv_mono_lip hβ hyx
    rw [abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact h1

/-- `higherOrderLoss β` satisfies the single-neuron loss assumptions `(A1)` for every
$\beta > 1$. -/
theorem isSingleNeuronLoss_higherOrderLoss {β : ℝ} (hβ : 1 < β) :
    IsSingleNeuronLoss (higherOrderLoss β) := by
  have hr_pos : 0 < higherOrderRadius β := zero_lt_one.trans (higherOrderRadius_gt_one hβ)
  have hdiff : Differentiable ℝ (higherOrderLoss β) := fun s ↦
    (hasDerivAt_higherOrderLoss hβ s).differentiableAt
  have hodd : Function.Odd (higherOrderDeriv β) := fun s ↦ by
    rw [higherOrderDeriv_def, higherOrderDeriv_def, neg_sq, abs_neg]
    rcases lt_trichotomy s 0 with hneg | rfl | hpos
    · by_cases hsq : s ^ 2 < higherOrderRadius β ^ 2
      · simp only [hsq, ↓reduceIte]; ring
      · simp only [hsq, ↓reduceIte, neg_pos.mpr hneg, not_lt.mpr hneg.le, hneg]
        norm_num
    · have hsq0 : (0 : ℝ) ^ 2 < higherOrderRadius β ^ 2 := by
        simpa using sq_pos_of_pos hr_pos
      simp only [hsq0, ↓reduceIte]
      ring
    · by_cases hsq : s ^ 2 < higherOrderRadius β ^ 2
      · simp only [hsq, ↓reduceIte]; ring
      · simp only [hsq, ↓reduceIte, not_lt.mpr (by linarith : -s ≤ 0),
          (by linarith : -s < 0), hpos]
  have heven : Function.Even (higherOrderLoss β) := fun s ↦ by
    dsimp [higherOrderLoss]
    have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := s) (higherOrderDeriv β)
    simp only [neg_zero] at hcomp
    rw [intervalIntegral.integral_symm (-s) 0, ← hcomp]
    calc
      -(∫ x in (0 : ℝ)..s, higherOrderDeriv β (-x))
        = -(∫ x in (0 : ℝ)..s, -higherOrderDeriv β x) := by
          congr 1; exact intervalIntegral.integral_congr fun t _ ↦ hodd t
      _ = ∫ t in (0 : ℝ)..s, higherOrderDeriv β t := by rw [intervalIntegral.integral_neg, neg_neg]
  have hmono : Monotone (deriv (higherOrderLoss β)) := fun x y hxy ↦ by
    rw [deriv_higherOrderLoss hβ x, deriv_higherOrderLoss hβ y]
    linarith [(higherOrderDeriv_mono_lip hβ hxy).1]
  have hcvx : ConvexOn ℝ Set.univ (higherOrderLoss β) :=
    hmono.convexOn_univ_of_deriv hdiff
  have hlip : LipschitzWith 1 (higherOrderLoss β) := by
    refine lipschitzWith_of_nnNorm_deriv_le hdiff fun s ↦ ?_
    rw [← NNReal.coe_le_coe, NNReal.coe_one, coe_nnNorm, Real.norm_eq_abs,
      deriv_higherOrderLoss hβ, higherOrderDeriv_eq_piecewise hβ s]
    split_ifs with h1 h2
    · norm_num
    · have hlo := (higherOrderDeriv_mono_lip hβ (by linarith : -higherOrderRadius β ≤ s)).1
      have hhi := (higherOrderDeriv_mono_lip hβ h2).1
      rw [higherOrderDeriv_eq_piecewise hβ (-higherOrderRadius β)] at hlo
      simp only [le_rfl, ↓reduceIte] at hlo
      rw [higherOrderDeriv_eq_piecewise hβ (higherOrderRadius β)] at hhi
      simp only [not_le_of_gt (by linarith : -higherOrderRadius β < higherOrderRadius β),
        le_rfl, ↓reduceIte, abs_of_pos hr_pos, higherOrderRadius_mul_val hβ] at hhi
      rw [higherOrderDeriv_eq_piecewise hβ s] at hlo hhi
      simp only [h1, h2, ↓reduceIte] at hlo hhi
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · norm_num
  let g : ℝ → ℝ := fun t ↦ t * (1 - higherOrderConst β * |t| ^ β)
  let G : ℝ → ℝ := fun s ↦ ∫ t in (0 : ℝ)..s, g t
  have hg_cont : Continuous g :=
    continuous_id.mul (continuous_const.sub
      (continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith))))
  have hg_cd : ContDiff ℝ 1 g := by
    refine contDiff_one_iff_deriv.mpr
      ⟨fun t ↦ (hasDerivAt_higherOrderCore hβ t).differentiableAt, ?_⟩
    have hdg : deriv g = fun t ↦ 1 - higherOrderConst β * (β + 1) * |t| ^ β :=
      funext fun t ↦ (hasDerivAt_higherOrderCore hβ t).deriv
    rw [hdg]
    exact continuous_const.sub
      (continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)))
  have hG_deriv : ∀ s, HasDerivAt G (g s) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 s)
      (hg_cont.stronglyMeasurableAtFilter _ _) hg_cont.continuousAt
  have hG_cd : ContDiff ℝ 2 G := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun s ↦ (hG_deriv s).differentiableAt, by simp, ?_⟩
    simpa [funext fun s ↦ (hG_deriv s).deriv] using hg_cd
  have hev_G : higherOrderLoss β =ᶠ[𝓝 (0 : ℝ)] G := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hr_pos) hr_pos] with s hs
    dsimp [higherOrderLoss, G]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    have ht_mem : t ∈ Ioo (-higherOrderRadius β) (higherOrderRadius β) := by
      have hu := mem_uIcc.mp ht
      rcases hu with ⟨h0t, hts⟩ | ⟨hst, ht0⟩
      · exact ⟨(neg_lt_zero.mpr hr_pos).trans_le h0t, hts.trans_lt hs.2⟩
      · exact ⟨hs.1.trans_le hst, ht0.trans_lt hr_pos⟩
    have hsq : t ^ 2 < higherOrderRadius β ^ 2 := by
      rw [sq_lt_sq, abs_of_pos hr_pos, abs_lt]
      exact ht_mem
    simp [higherOrderDeriv_def, hsq, g]
  have hcd0 : ContDiffAt ℝ 2 (higherOrderLoss β) 0 := hG_cd.contDiffAt.congr_of_eventuallyEq hev_G
  have hd2_0 : deriv (deriv (higherOrderLoss β)) 0 = 1 := by
    have hev_d : deriv (higherOrderLoss β) =ᶠ[𝓝 (0 : ℝ)] g := by
      filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hr_pos) hr_pos] with s hs
      rw [deriv_higherOrderLoss hβ]
      have hsq : s ^ 2 < higherOrderRadius β ^ 2 := by
        rw [sq_lt_sq, abs_of_pos hr_pos, abs_lt]
        exact hs
      simp [higherOrderDeriv_def, hsq, g]
    rw [hev_d.deriv_eq, (hasDerivAt_higherOrderCore hβ 0).deriv, abs_zero,
      Real.zero_rpow (by linarith)]
    ring
  exact ⟨hcvx, heven, hlip, hdiff, hcd0, hd2_0⟩

/-- Strict secant bound $\ell_\beta'(s)/s < 1$ for all $s \ne 0$ and $\beta > 1$. -/
theorem deriv_higherOrderLoss_div_lt_one {β : ℝ} (hβ : 1 < β) {s : ℝ} (hs : s ≠ 0) :
    deriv (higherOrderLoss β) s / s < 1 := by
  rw [deriv_higherOrderLoss hβ, higherOrderDeriv_def]
  have hr_gt := higherOrderRadius_gt_one hβ
  have hr_pos : 0 < higherOrderRadius β := zero_lt_one.trans hr_gt
  split_ifs with hsq hpos hneg
  · have heq : s * (1 - higherOrderConst β * |s| ^ β) / s = 1 - higherOrderConst β * |s| ^ β := by
      field_simp [hs]
    rw [heq]
    have hpos_term : 0 < higherOrderConst β * |s| ^ β :=
      mul_pos (higherOrderConst_pos hβ) (Real.rpow_pos_of_pos (abs_pos.mpr hs) β)
    linarith
  · have hge : higherOrderRadius β ≤ s := by
      rw [sq_lt_sq, abs_of_pos hr_pos, abs_of_pos hpos, not_lt] at hsq
      exact hsq
    exact (div_lt_one hpos).mpr (hr_gt.trans_le hge)
  · have hge : higherOrderRadius β ≤ -s := by
      rw [sq_lt_sq, abs_of_pos hr_pos, abs_of_neg hneg, not_lt] at hsq
      exact hsq
    have heq : (-1 : ℝ) / s = 1 / (-s) := by ring
    rw [heq]
    exact (div_lt_one (neg_pos.mpr hneg)).mpr (hr_gt.trans_le hge)
  · exact absurd (le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)) hs

/-- Guarded origin-rate decay bound for $\ell_\beta$ on $|s| \le r_\beta$. -/
theorem deriv_higherOrderLoss_div_le_on {β : ℝ} (hβ : 1 < β) {s : ℝ} (hs0 : s ≠ 0)
    (hsr : |s| ≤ higherOrderRadius β) :
    deriv (higherOrderLoss β) s / s ≤
      1 - min (higherOrderConst β) (higherOrderRadius β) * |s| ^ β := by
  have hc_le : min (higherOrderConst β) (higherOrderRadius β) ≤ higherOrderConst β :=
    min_le_left _ _
  have hpow_nn : 0 ≤ |s| ^ β := Real.rpow_nonneg (abs_nonneg s) β
  have hstep : 1 - higherOrderConst β * |s| ^ β ≤
      1 - min (higherOrderConst β) (higherOrderRadius β) * |s| ^ β := by
    nlinarith
  refine le_trans ?_ hstep
  rw [deriv_higherOrderLoss hβ, higherOrderDeriv_def]
  have hr_pos : 0 < higherOrderRadius β := zero_lt_one.trans (higherOrderRadius_gt_one hβ)
  rcases lt_or_eq_of_le hsr with hlt | heq
  · have hsq : s ^ 2 < higherOrderRadius β ^ 2 := by
      rw [sq_lt_sq, abs_of_pos hr_pos]
      exact hlt
    simp only [hsq, ↓reduceIte]
    have hmul : s * (1 - higherOrderConst β * |s| ^ β) / s = 1 - higherOrderConst β * |s| ^ β := by
      field_simp [hs0]
    rw [hmul]
  · have hsq : ¬ s ^ 2 < higherOrderRadius β ^ 2 := by
      rw [sq_lt_sq, abs_of_pos hr_pos, heq]
      exact lt_irrefl _
    simp only [hsq, ↓reduceIte]
    have hbd : 1 / higherOrderRadius β = 1 - higherOrderConst β * higherOrderRadius β ^ β := by
      rw [higherOrderConst_mul_radius_rpow hβ, higherOrderRadius_def]
      field_simp [(by linarith : β ≠ 0), (by linarith : β + 1 ≠ 0)]
      ring
    rcases lt_or_gt_of_ne hs0 with hneg | hpos
    · have hs_eq : -s = higherOrderRadius β := by rwa [abs_of_neg hneg] at heq
      simp only [not_lt.mpr hneg.le, ↓reduceIte, hneg]
      have hdiv : (-1 : ℝ) / s = 1 / (-s) := by ring
      rw [hdiv, hs_eq, heq, hbd]
    · have hs_eq : s = higherOrderRadius β := by rwa [abs_of_pos hpos] at heq
      simp only [hpos, ↓reduceIte]
      rw [hs_eq, abs_of_pos hr_pos, hbd]

/-- `higherOrderLoss β` satisfies `(A2)` with exponent $\beta > 1$. -/
theorem hasOriginRate_higherOrderLoss {β : ℝ} (hβ : 1 < β) :
    HasOriginRate (higherOrderLoss β) (β : WithTop ℝ) := by
  rw [hasOriginRate_coe_iff]
  have hc_pos : 0 < min (higherOrderConst β) (higherOrderRadius β) :=
    lt_min (higherOrderConst_pos hβ) (zero_lt_one.trans (higherOrderRadius_gt_one hβ))
  refine ⟨hβ, min (higherOrderConst β) (higherOrderRadius β), hc_pos, fun s hs ↦ ?_⟩
  split_ifs with hsc
  · exact deriv_higherOrderLoss_div_le_on hβ hs (hsc.trans (min_le_right _ _))
  · simpa using (deriv_higherOrderLoss_div_lt_one hβ hs).le

/-- `higherOrderLoss β` satisfies `(A3)` with exponent $\beta > 1$. -/
theorem hasLowerOriginRate_higherOrderLoss {β : ℝ} (hβ : 1 < β) :
    HasLowerOriginRate (higherOrderLoss β) β := by
  rw [hasLowerOriginRate_iff]
  refine ⟨hβ, 1, by norm_num, fun s hs ↦ ?_⟩
  rw [one_mul]
  have hr_gt := higherOrderRadius_gt_one hβ
  have hr_pos : 0 < higherOrderRadius β := zero_lt_one.trans hr_gt
  rw [deriv_higherOrderLoss hβ, higherOrderDeriv_def]
  split_ifs with hsq hpos hneg
  · have hmul : s * (1 - higherOrderConst β * |s| ^ β) / s = 1 - higherOrderConst β * |s| ^ β := by
      field_simp [hs]
    rw [hmul]
    have hc_lt := higherOrderConst_lt_one hβ
    nlinarith [Real.rpow_nonneg (abs_nonneg s) β]
  · have hge : higherOrderRadius β ≤ s := by
      rw [sq_lt_sq, abs_of_pos hr_pos, abs_of_pos hpos, not_lt] at hsq
      exact hsq
    have hpow : 1 ≤ |s| ^ β := by
      rw [abs_of_pos hpos]
      exact Real.one_le_rpow (hr_gt.le.trans hge) (by linarith)
    have hle : 1 - |s| ^ β ≤ 0 := by linarith
    exact hle.trans (div_nonneg (by norm_num) hpos.le)
  · have hge : higherOrderRadius β ≤ -s := by
      rw [sq_lt_sq, abs_of_pos hr_pos, abs_of_neg hneg, not_lt] at hsq
      exact hsq
    have hpow : 1 ≤ |s| ^ β := by
      rw [abs_of_neg hneg]
      exact Real.one_le_rpow (hr_gt.le.trans hge) (by linarith)
    have hle : 1 - |s| ^ β ≤ 0 := by linarith
    have heq : (-1 : ℝ) / s = 1 / (-s) := by ring
    rw [heq]
    exact hle.trans (div_nonneg (by norm_num) (neg_pos.mpr hneg).le)
  · exact absurd (le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)) hs

/-- Counterexample to the unguarded global decay claim for $\ell_\beta$: at $\beta = 2$ and
$s = 10$, $\ell_2'(10)/10 = 1/10 > 1 - (c_2 \wedge r_2) \cdot 10^2 = -373/27$. -/
theorem counterexample_higherOrderLoss_global_decay :
    ¬ (deriv (higherOrderLoss 2) 10 / 10 ≤
      1 - min (higherOrderConst 2) (higherOrderRadius 2) * |(10 : ℝ)| ^ (2 : ℝ)) := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  have hr : higherOrderRadius 2 = 3 / 2 := by norm_num [higherOrderRadius_def]
  have hc : higherOrderConst 2 = 4 / 27 := by
    rw [higherOrderConst_def, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hder : deriv (higherOrderLoss 2) 10 = 1 := by
    rw [deriv_higherOrderLoss h2, higherOrderDeriv_def, hr]
    norm_num
  have hpow : |(10 : ℝ)| ^ (2 : ℝ) = 100 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  rw [hder, hc, hr, hpow]
  norm_num

end HigherOrderLoss

end Papers.arxiv_2212_07469

end
end
