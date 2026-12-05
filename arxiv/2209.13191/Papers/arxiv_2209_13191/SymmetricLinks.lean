module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elvis Han Cui, "D-optimal Approximate
   Design for Binary Regression and Quantal Response in Toxicology Studies", arXiv:2209.13191
   (v1), https://arxiv.org/abs/2209.13191. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_13191.TwoParamWC
public import PaperLib.Statistics.OptimalDesign.CaratheodorySupport
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Basic
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Probability.Distributions.Laplace.Basic
public import TauCeti.Probability.Distributions.Logistic.Basic
public import TauCeti.Probability.Distributions.StudentT.Basic
public import TauCeti.Probability.Distributions.StudentT.Cdf

import PaperLib.Probability.GaussianTail.MillsRatio
import PaperLib.Statistics.HypothesisTesting.StudentT
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Symmetric Link Functions, Carathéodory Bound, and Sea-Urchin Logit Design

Formalizes Sections 1.3 (`L165–188`, `L196–202`), 2.1 (`L315–405`), and the Logit sea-urchin
calculation (`L566–605`) of Elvis Han Cui, *D-optimal Approximate Design for Binary Regression
and Quantal Response in Toxicology Studies* (`arXiv:2209.13191v1`), under standard Lean axioms:
(1) Logit density/CDF, Fisher weight, derivative, symmetric WC root `η* ∈ (1.543, 1.544)`, global
D-optimality, and sea-urchin coordinates; (2) Probit density/CDF, Fisher weight, Mills ratio
bound, and root existence in `(1 / 2, 3 / 2)`; (3) Laplace Fisher weight `1 / (2 exp |η| - 1)`,
`sgn` WC root `η* ∈ (0.767, 0.769)`, positive sensitivity at `-β₀ / β₁` refuting two-point
D-optimality, and Carathéodory `≤ 3` bound; (4) erratic Logit and Student `t` links.

## Formalization Notes

In `OptimalDesign.tex` (`arXiv:2209.13191v1`): L315 prints `w = 1/((1+exp η)(1-exp η))` for
`exp η / (1 + exp η)^2` (L170); L336 prints `\int_{\infty}^{\eta}` for `\int_{-\infty}^{\eta}`;
L199 omits the `η < 0` branch `(1 / 2) * I_{x(η)}(k / 2, 1 / 2)`; L383–384 falsely claims the
nonlinear erratic WC equations boil down to `η(x) = ±1.5434`. Theorems use repaired formulas.
-/

public section
open PaperLib
namespace Papers.arxiv_2209_13191

/-! ### 0. Analytic Helpers -/
section Helpers

private lemma exp_poly5_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24) - x ^ 5 / 100 ≤ Real.exp x ∧
      Real.exp x ≤ (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24) + x ^ 5 / 100 := by
  have h := Real.exp_bound (abs_le.mpr ⟨by linarith, hx1⟩) (n := 5) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    abs_of_nonneg hx0] at h
  norm_num [Nat.factorial] at h
  have ⟨ha, hb⟩ := abs_sub_le_iff.mp h; exact ⟨by linarith, by linarith⟩

private lemma one_add_sq_div_two_le_cosh (u : ℝ) : 1 + u ^ 2 / 2 ≤ Real.cosh u := by
  have hs := u.hasSum_cosh.summable.sum_le_tsum (Finset.range 2) fun n _ ↦ by
    rw [pow_mul]; positivity
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hs
  norm_num [Nat.factorial] at hs; linarith [u.cosh_eq_tsum]

private lemma tanh_half_eq_exp (η : ℝ) :
    Real.tanh (η / 2) = (Real.exp η - 1) / (Real.exp η + 1) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq,
    show Real.exp η = Real.exp (η / 2) * Real.exp (η / 2) by rw [← Real.exp_add]; ring_nf,
    show (1 : ℝ) = Real.exp (η / 2) * Real.exp (-(η / 2)) by rw [← Real.exp_add]; simp]
  field_simp [(add_pos (Real.exp_pos _) (Real.exp_pos _)).ne',
    (add_pos (Real.exp_pos _) one_pos).ne']

private lemma two_mul_sinh_div_two_add_two_mul_cosh (η : ℝ) :
    2 * Real.sinh η / (2 + 2 * Real.cosh η) = Real.tanh (η / 2) := by
  rw [tanh_half_eq_exp, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
  have h1 : 2 + 2 * ((Real.exp η + (Real.exp η)⁻¹) / 2) ≠ 0 := by
    linarith [Real.exp_pos η, inv_pos.mpr (Real.exp_pos η)]
  field_simp [(Real.exp_pos η).ne', h1, (add_pos (Real.exp_pos _) one_pos).ne']; ring

private lemma strictAntiOn_root_mem_Ioo {f : ℝ → ℝ} {a b x : ℝ}
    (hf : StrictAntiOn f (Set.Ioi 0)) (ha0 : 0 < a) (hb0 : 0 < b)
    (hfa : 0 < f a) (hfb : f b < 0) (hx0 : 0 < x) (hfx : f x = 0) : x ∈ Set.Ioo a b :=
  ⟨not_le.mp fun h ↦ absurd (hf.antitoneOn hx0 ha0 h) (by linarith),
   not_le.mp fun h ↦ absurd (hf.antitoneOn hb0 hx0 h) (by linarith)⟩

private lemma strictAntiOn_existsUnique {f : ℝ → ℝ} {a b : ℝ}
    (hf : StrictAntiOn f (Set.Ioi 0)) (hc : ContinuousOn f (Set.Icc a b))
    (ha0 : 0 < a) (hab : a ≤ b) (hfa : 0 < f a) (hfb : f b < 0) :
    ∃! x : ℝ, 0 < x ∧ f x = 0 := by
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Ioo' hab hc ⟨hfb, hfa⟩
  exact ⟨x, ⟨ha0.trans hx.1, hfx⟩, fun y ⟨hy0, hfy⟩ ↦
    hf.injOn hy0 (ha0.trans hx.1) (hfy.trans hfx.symm)⟩

end Helpers

/-! ### 1. Logit Link (`L165–172`, `L315–324`, `L566–605`) -/
section LogitLink

/-- Standard logistic density `f(η) = exp(η) / (1 + exp(η))^2` (`OptimalDesign.tex` L167). -/
noncomputable def logitDensity (η : ℝ) : ℝ := TauCeti.Probability.logisticPDFReal 0 1 η
theorem logitDensity_def :
    logitDensity = fun η ↦ TauCeti.Probability.logisticPDFReal 0 1 η := by rfl
@[simp] theorem logitDensity_apply (η : ℝ) :
    logitDensity η = TauCeti.Probability.logisticPDFReal 0 1 η := by rfl

/-- Standard logistic CDF `F(η) = Real.sigmoid η = exp(η) / (1 + exp(η))` (`L169`). -/
noncomputable def logitCDF (η : ℝ) : ℝ := Real.sigmoid η
theorem logitCDF_def : logitCDF = fun η ↦ Real.sigmoid η := by rfl
@[simp] theorem logitCDF_apply (η : ℝ) : logitCDF η = Real.sigmoid η := by rfl
theorem logitCDF_eq_cdf_logisticMeasure (η : ℝ) :
    logitCDF η = ProbabilityTheory.cdf (TauCeti.Probability.logisticMeasure 0 1) η := by
  rw [logitCDF_apply, TauCeti.Probability.cdf_logisticMeasure_eq one_pos 0 η, sub_zero, div_one]
theorem logitDensity_eq (η : ℝ) : logitDensity η = Real.exp η / (1 + Real.exp η) ^ 2 := by
  rw [logitDensity_apply, TauCeti.Probability.logisticPDFReal_of_pos one_pos 0 η, sub_zero,
    div_one, one_mul, Real.exp_neg]; field_simp [(Real.exp_pos η).ne']; ring
theorem logitDensity_eq_sigmoid (η : ℝ) :
    logitDensity η = Real.sigmoid η * (1 - Real.sigmoid η) := by
  rw [logitDensity_apply, TauCeti.Probability.logisticPDFReal_eq_sigmoid one_pos 0 η, sub_zero,
    div_one, div_one]
theorem logitDensity_pos (η : ℝ) : 0 < logitDensity η :=
  TauCeti.Probability.logisticPDFReal_pos one_pos 0 η
theorem logitDensity_neg (η : ℝ) : logitDensity (-η) = logitDensity η := by
  rw [logitDensity_eq, logitDensity_eq, Real.exp_neg]; field_simp [(Real.exp_pos η).ne']; ring
theorem logitCDF_pos (η : ℝ) : 0 < logitCDF η := Real.sigmoid_pos η
theorem logitCDF_lt_one (η : ℝ) : logitCDF η < 1 := Real.sigmoid_lt_one η
theorem logitCDF_neg (η : ℝ) : logitCDF (-η) = 1 - logitCDF η := Real.sigmoid_neg η
theorem logitCDF_eq (η : ℝ) : logitCDF η = Real.exp η / (1 + Real.exp η) := by
  rw [logitCDF_apply, Real.sigmoid_def, Real.exp_neg, add_comm 1 (Real.exp η)]
  field_simp [(Real.exp_pos η).ne']
theorem log_logitCDF_div (η : ℝ) : Real.log (logitCDF η / (1 - logitCDF η)) = η := by
  have hdiv : logitCDF η / (1 - logitCDF η) = Real.exp η := by
    rw [logitCDF_eq]; field_simp [(add_pos one_pos (Real.exp_pos η)).ne']; ring
  rw [hdiv, Real.log_exp]
theorem hasDerivAt_logitCDF (η : ℝ) : HasDerivAt logitCDF (logitDensity η) η := by
  simpa only [logitCDF_def, logitDensity_def, sub_zero, div_one] using
    TauCeti.Probability.hasDerivAt_sigmoid_logisticPDFReal one_pos 0 η

/-- Fisher weight `exp(η) / (1 + exp(η))^2` for the logit link (`OptimalDesign.tex` L170). -/
theorem logitFisherWeight_eq (η : ℝ) :
    fisherWeight logitDensity logitCDF η = Real.exp η / (1 + Real.exp η) ^ 2 := by
  rw [fisherWeight_apply, logitDensity_eq_sigmoid, logitCDF_apply]
  have hd : Real.sigmoid η * (1 - Real.sigmoid η) ≠ 0 :=
    mul_ne_zero (Real.sigmoid_pos η).ne' (sub_pos.mpr (Real.sigmoid_lt_one η)).ne'
  rw [sq, mul_div_cancel_right₀ _ hd, ← logitDensity_eq_sigmoid, logitDensity_eq]
theorem logitFisherWeight_eq_sigmoid (η : ℝ) :
    fisherWeight logitDensity logitCDF η = Real.sigmoid η * (1 - Real.sigmoid η) := by
  rw [logitFisherWeight_eq, ← logitDensity_eq, logitDensity_eq_sigmoid]
private lemma logitFisherWeight_pos (η : ℝ) : 0 < fisherWeight logitDensity logitCDF η := by
  rw [logitFisherWeight_eq]; positivity

theorem hasDerivAt_logitDensity (η : ℝ) :
    HasDerivAt logitDensity ((1 - Real.exp η) / (1 + Real.exp η) * logitDensity η) η := by
  rw [logitDensity_eq, show logitDensity = fun s ↦ Real.exp s / (1 + Real.exp s) ^ 2 from
    funext logitDensity_eq]
  have he0 : 1 + Real.exp η ≠ 0 := (add_pos one_pos (Real.exp_pos η)).ne'
  have hd : HasDerivAt (fun s ↦ (1 + Real.exp s) ^ 2) (2 * (1 + Real.exp η) * Real.exp η) η :=
    (((Real.hasDerivAt_exp η).const_add 1).fun_pow 2).congr_deriv (by ring)
  exact ((Real.hasDerivAt_exp η).fun_div hd (pow_ne_zero 2 he0)).congr_deriv
    (by field_simp [he0]; ring)

/-- Symmetric WC equation for Logit (`OptimalDesign.tex` L316):
`2 - 4 exp(η) / (1 + exp(η)) + 2 / η = 0`. -/
theorem logit_symmetric_wcEquation_iff {η : ℝ} (hη : η ≠ 0) :
    wcEquation logitDensity (fun s ↦ (1 - Real.exp s) / (1 + Real.exp s) * logitDensity s)
        logitCDF (fun s ↦ 1 - logitCDF s) η (-η) ↔
      2 - 4 * Real.exp η / (1 + Real.exp η) + 2 / η = 0 := by
  rw [symmetric_wcEquation_iff _ _ _ _ hη, wcWeight_apply]
  have hf0 := (logitDensity_pos η).ne'; have hF0 := (Real.sigmoid_pos η).ne'
  have hS0 := (sub_pos.mpr (Real.sigmoid_lt_one η)).ne'
  have he0 : 1 + Real.exp η ≠ 0 := (add_pos one_pos (Real.exp_pos η)).ne'
  have hsig : Real.sigmoid η = Real.exp η / (1 + Real.exp η) := by
    rw [Real.sigmoid_def, Real.exp_neg, add_comm 1 (Real.exp η)]; field_simp [(Real.exp_pos η).ne']
  rw [show 2 * ((1 - Real.exp η) / (1 + Real.exp η) * logitDensity η) / logitDensity η -
      logitDensity η / logitCDF η + logitDensity η / (1 - logitCDF η) + 1 / η =
      (1 / 2 : ℝ) * (2 - 4 * Real.exp η / (1 + Real.exp η) + 2 / η) by
      rw [logitDensity_eq_sigmoid, logitCDF_apply]; field_simp [hf0, hF0, hS0]
      rw [hsig]; field_simp [he0, hη]; ring, mul_eq_zero, or_iff_right (by norm_num)]

private noncomputable def logitWCFn (η : ℝ) : ℝ := 2 - 4 * Real.exp η / (1 + Real.exp η) + 2 / η
private lemma logitWCFn_eq {η : ℝ} (hη : η ≠ 0) :
    logitWCFn η = 2 * ((η + 1) - (η - 1) * Real.exp η) / (η * (1 + Real.exp η)) := by
  rw [logitWCFn]; field_simp [hη, (add_pos one_pos (Real.exp_pos η)).ne']; ring
private lemma logitWCFn_pos_left : 0 < logitWCFn (1543 / 1000) := by
  have hexp_lt : Real.exp (1543 / 1000) < 2543 / 543 := by
    rw [show (1543 / 1000 : ℝ) = 1 + 543 / 1000 by norm_num, Real.exp_add]
    have hpoly := (exp_poly5_bounds (x := 543 / 1000) (by norm_num) (by norm_num)).2
    linarith [mul_le_mul_of_nonneg_left hpoly (Real.exp_pos 1).le,
      mul_lt_mul_of_pos_right Real.exp_one_lt_d9 (lt_of_lt_of_le (Real.exp_pos _) hpoly)]
  rw [logitWCFn_eq (by norm_num)]
  exact div_pos (mul_pos two_pos (by linarith)) (by positivity)
private lemma logitWCFn_neg_right : logitWCFn (1544 / 1000) < 0 := by
  have hexp_gt : (2544 / 544 : ℝ) < Real.exp (1544 / 1000) := by
    rw [show (1544 / 1000 : ℝ) = 1 + 544 / 1000 by norm_num, Real.exp_add]
    have hpoly := (exp_poly5_bounds (x := 544 / 1000) (by norm_num) (by norm_num)).1
    norm_num at hpoly
    linarith [mul_le_mul_of_nonneg_left hpoly (Real.exp_pos 1).le,
      mul_lt_mul_of_pos_right Real.exp_one_gt_d9
        (by norm_num : (0 : ℝ) < 3941281571699 / 2288818359375)]
  rw [logitWCFn_eq (by norm_num)]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg two_pos (by linarith)) (by positivity)
private lemma strictAntiOn_logitWCFn : StrictAntiOn logitWCFn (Set.Ioi 0) := by
  have hd : ∀ η ∈ Set.Ioi (0 : ℝ),
      HasDerivAt logitWCFn (-(4 * Real.exp η / (1 + Real.exp η) ^ 2 + 2 / η ^ 2)) η := by
    intro η hη; have he0 : 1 + Real.exp η ≠ 0 := (add_pos one_pos (Real.exp_pos η)).ne'
    have h1 : HasDerivAt (fun s ↦ 4 * Real.exp s / (1 + Real.exp s))
        (4 * Real.exp η / (1 + Real.exp η) ^ 2) η :=
      (((Real.hasDerivAt_exp η).const_mul 4).fun_div ((Real.hasDerivAt_exp η).const_add 1)
        he0).congr_deriv (by field_simp [he0]; ring)
    have h2 : HasDerivAt (fun s : ℝ ↦ 2 / s) (-2 / η ^ 2) η :=
      ((hasDerivAt_const η (2 : ℝ)).fun_div (hasDerivAt_id η) hη.ne').congr_deriv (by simp)
    exact ((h1.const_sub 2).fun_add h2).congr_deriv (by ring)
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun η hη ↦ (hd η hη).continuousAt.continuousWithinAt) fun η hη ↦ ?_
  rw [interior_Ioi] at hη; rw [(hd η hη).deriv, neg_lt_zero]; positivity

/-- Any positive solution to the Logit symmetric WC equation lies in `(1.543, 1.544)`. -/
theorem logit_wcRoot_mem_Ioo {η_star : ℝ} (hpos : 0 < η_star)
    (hroot : 2 - 4 * Real.exp η_star / (1 + Real.exp η_star) + 2 / η_star = 0) :
    η_star ∈ Set.Ioo (1543 / 1000 : ℝ) (1544 / 1000 : ℝ) :=
  strictAntiOn_root_mem_Ioo strictAntiOn_logitWCFn (by norm_num) (by norm_num)
    logitWCFn_pos_left logitWCFn_neg_right hpos hroot

/-- Existence and uniqueness of the positive Logit WC root (`OptimalDesign.tex` L317). -/
theorem existsUnique_logit_wcRoot :
    ∃! η_star : ℝ,
      0 < η_star ∧ 2 - 4 * Real.exp η_star / (1 + Real.exp η_star) + 2 / η_star = 0 := by
  refine strictAntiOn_existsUnique strictAntiOn_logitWCFn (fun η hη ↦ ?_) (by norm_num)
    (by norm_num) logitWCFn_pos_left logitWCFn_neg_right
  exact (((continuousAt_const.sub ((continuousAt_const.mul Real.continuous_exp.continuousAt).div
    (continuousAt_const.add Real.continuous_exp.continuousAt)
    (add_pos one_pos (Real.exp_pos η)).ne')).add
    (continuousAt_const.div continuousAt_id (by dsimp; linarith [hη.1])))).continuousWithinAt

private lemma two_add_two_mul_cosh_eq_inv_logitWeight (η : ℝ) :
    2 + 2 * Real.cosh η = 1 / fisherWeight logitDensity logitCDF η := by
  rw [logitFisherWeight_eq, Real.cosh_eq, Real.exp_neg]; field_simp [(Real.exp_pos η).ne']; ring

private lemma logit_global_weight_ineq_nonneg {η_star : ℝ} (hpos : 0 < η_star)
    (hη_lt2 : η_star < 2)
    (hroot : 2 - 4 * Real.exp η_star / (1 + Real.exp η_star) + 2 / η_star = 0)
    {x : ℝ} (hx : 0 ≤ x) :
    fisherWeight logitDensity logitCDF x * (1 + (x / η_star) ^ 2) ≤
      2 * fisherWeight logitDensity logitCDF η_star := by
  let φ : ℝ → ℝ := fun s ↦ Real.log (2 + 2 * Real.cosh s) - Real.log (1 + (s / η_star) ^ 2)
  let q : ℝ → ℝ := fun s ↦ Real.tanh (s / 2) * (η_star ^ 2 + s ^ 2) - 2 * s
  let q₁ : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * (1 - Real.tanh (s / 2) ^ 2) * (η_star ^ 2 + s ^ 2) +
    2 * s * Real.tanh (s / 2) - 2
  let q₂ : ℝ → ℝ := fun s ↦ Real.tanh (s / 2) *
      (2 - (1 - Real.tanh (s / 2) ^ 2) * (η_star ^ 2 + s ^ 2) / 2) +
    2 * s * (1 - Real.tanh (s / 2) ^ 2)
  have hcosh_pos (s : ℝ) : 0 < 2 + 2 * Real.cosh s := by linarith [Real.one_le_cosh s]
  have hquad_pos (s : ℝ) : 0 < 1 + (s / η_star) ^ 2 := by positivity
  have hsum_pos (s : ℝ) : 0 < η_star ^ 2 + s ^ 2 := by positivity
  have hφ_deriv (s : ℝ) : HasDerivAt φ (q s / (η_star ^ 2 + s ^ 2)) s := by
    have ha : HasDerivAt (fun t ↦ Real.log (2 + 2 * Real.cosh t)) (Real.tanh (s / 2)) s := by
      rw [← two_mul_sinh_div_two_add_two_mul_cosh]
      exact (((Real.hasDerivAt_cosh s).const_mul 2).const_add 2).log (hcosh_pos s).ne'
    have hb : HasDerivAt (fun t ↦ Real.log (1 + (t / η_star) ^ 2))
        (2 * s / (η_star ^ 2 + s ^ 2)) s :=
      (((((hasDerivAt_id s).div_const η_star).fun_pow 2).const_add 1).log
        (hquad_pos s).ne').congr_deriv (by simp; field_simp [hpos.ne', (hsum_pos s).ne'])
    refine (ha.fun_sub hb).congr_deriv ?_; dsimp only [q]; field_simp [(hsum_pos s).ne']
  have htanh_half (s : ℝ) :
      HasDerivAt (fun t ↦ Real.tanh (t / 2)) ((1 - Real.tanh (s / 2) ^ 2) / 2) s := by
    rw [Real.one_sub_tanh_sq]
    exact (((Real.hasDerivAt_tanh (s / 2)).comp s ((hasDerivAt_id s).div_const 2)).congr_deriv
      (by ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hq_deriv (s : ℝ) : HasDerivAt q (q₁ s) s :=
    (((htanh_half s).fun_mul ((hasDerivAt_pow 2 s).const_add (η_star ^ 2))).fun_sub
      ((hasDerivAt_id s).const_mul 2)).congr_deriv (by dsimp only [q₁]; ring)
  have hq₁_deriv (s : ℝ) : HasDerivAt q₁ (q₂ s) s :=
    (((((htanh_half s).fun_pow 2).const_sub 1).const_mul (1 / 2 : ℝ) |>.fun_mul
      ((hasDerivAt_pow 2 s).const_add (η_star ^ 2))).fun_add
      (((hasDerivAt_id s).const_mul 2).fun_mul (htanh_half s)) |>.sub_const 2).congr_deriv
      (by dsimp only [q₂]; simp only [id_eq]; ring)
  have hq₁_mono : StrictMonoOn q₁ (Set.Ici 0) := strictMonoOn_of_deriv_pos (convex_Ici 0)
    (fun s _ ↦ (hq₁_deriv s).continuousAt.continuousWithinAt) fun s hs ↦ by
      rw [interior_Ici] at hs; rw [(hq₁_deriv s).deriv]
      have ht : 0 < Real.tanh (s / 2) := by
        simpa [Real.tanh_zero] using Real.tanh_lt_tanh_iff.mpr (half_pos hs)
      have hsec : 0 < 1 - Real.tanh (s / 2) ^ 2 := by rw [Real.one_sub_tanh_sq]; positivity
      have hsq := pow_le_pow_left₀ (by positivity) (one_add_sq_div_two_le_cosh (s / 2)) 2
      have hcoeff : (1 - Real.tanh (s / 2) ^ 2) * (η_star ^ 2 + s ^ 2) / 2 < 2 := by
        rw [Real.one_sub_tanh_sq, div_mul_eq_mul_div, one_mul, div_div,
          div_lt_iff₀ (by positivity : 0 < Real.cosh (s / 2) ^ 2 * 2)]
        nlinarith [sq_nonneg ((s / 2) ^ 2), mul_self_lt_mul_self hpos.le hη_lt2]
      exact add_pos (mul_pos ht (sub_pos.mpr hcoeff)) (mul_pos (mul_pos two_pos hs) hsec)
  have hq0 : q 0 = 0 := by simp [q]
  have hq_star : q η_star = 0 := by
    have he1 : 1 + Real.exp η_star ≠ 0 := (add_pos one_pos (Real.exp_pos η_star)).ne'
    have htanh_star : Real.tanh (η_star / 2) = 1 / η_star := by
      rw [tanh_half_eq_exp]; field_simp [he1, hpos.ne']
      have hroot' := hroot; field_simp [he1, hpos.ne'] at hroot'; linarith
    dsimp only [q]; rw [htanh_star]; field_simp [hpos.ne']; ring
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_zero hpos
    (fun s _ ↦ (hq_deriv s).continuousAt.continuousWithinAt) (by rw [hq0, hq_star])
    (fun s _ ↦ hq_deriv s)
  have hq_anti : StrictAntiOn q (Set.Icc 0 c) := strictAntiOn_of_deriv_neg (convex_Icc 0 c)
    (fun t _ ↦ (hq_deriv t).continuousAt.continuousWithinAt) fun t ht ↦ by
      rw [interior_Icc] at ht; rw [(hq_deriv t).deriv, ← hc_eq]
      exact hq₁_mono ht.1.le hc_mem.1.le ht.2
  have hq_mono : StrictMonoOn q (Set.Ici c) := strictMonoOn_of_deriv_pos (convex_Ici c)
    (fun t _ ↦ (hq_deriv t).continuousAt.continuousWithinAt) fun t ht ↦ by
      rw [interior_Ici] at ht; rw [(hq_deriv t).deriv, ← hc_eq]
      exact hq₁_mono hc_mem.1.le (hc_mem.1.le.trans ht.le) ht
  have hφ_anti : StrictAntiOn φ (Set.Icc 0 η_star) := strictAntiOn_of_deriv_neg
    (convex_Icc 0 η_star) (fun s _ ↦ (hφ_deriv s).continuousAt.continuousWithinAt) fun s hs ↦ by
      rw [interior_Icc] at hs; rw [(hφ_deriv s).deriv]
      exact div_neg_of_neg_of_pos ((le_or_gt s c).elim
        (fun hsc ↦ hq0 ▸ hq_anti (Set.left_mem_Icc.mpr hc_mem.1.le) ⟨hs.1.le, hsc⟩ hs.1)
        fun hcs ↦ hq_star ▸ hq_mono hcs.le hc_mem.2.le hs.2) (hsum_pos s)
  have hφ_mono : StrictMonoOn φ (Set.Ici η_star) := strictMonoOn_of_deriv_pos (convex_Ici η_star)
    (fun s _ ↦ (hφ_deriv s).continuousAt.continuousWithinAt) fun s hs ↦ by
      rw [interior_Ici] at hs; rw [(hφ_deriv s).deriv]
      exact div_pos (hq_star ▸ hq_mono hc_mem.2.le (hc_mem.2.le.trans hs.le) hs) (hsum_pos s)
  have hexp_le : (2 + 2 * Real.cosh η_star) / 2 ≤
      (2 + 2 * Real.cosh x) / (1 + (x / η_star) ^ 2) := by
    simpa only [φ, Real.exp_sub, Real.exp_log (hcosh_pos _), Real.exp_log (hquad_pos _),
      div_self hpos.ne', one_pow, one_add_one_eq_two, Real.exp_log two_pos] using
      Real.exp_le_exp.mpr ((le_total x η_star).elim
        (fun hx_le ↦ hφ_anti.antitoneOn ⟨hx, hx_le⟩ ⟨hpos.le, le_rfl⟩ hx_le)
        fun hx_ge ↦ hφ_mono.monotoneOn (Set.mem_Ici.mpr le_rfl) hx_ge hx_ge)
  rw [two_add_two_mul_cosh_eq_inv_logitWeight, two_add_two_mul_cosh_eq_inv_logitWeight,
    div_div, div_div, one_div_le_one_div (mul_pos (logitFisherWeight_pos _) two_pos)
      (mul_pos (logitFisherWeight_pos _) (hquad_pos x))] at hexp_le
  linarith

/-- Global D-optimality of the symmetric two-point Logit design (`OptimalDesign.tex` L317–323). -/
theorem logit_twoPoint_isLocallyDOptimal {β₀ β₁ η_star : ℝ} (hβ₁ : β₁ ≠ 0) (hpos : 0 < η_star)
    (hroot : 2 - 4 * Real.exp η_star / (1 + Real.exp η_star) + 2 / η_star = 0) :
    ProbabilityTheory.IsLocallyDOptimal
      (binaryRegressor (fun x ↦ fisherWeight logitDensity logitCDF (twoParamEta β₀ β₁ x))
        twoParamRegVec)
      (balancedTwoPointDesign ((η_star - β₀) / β₁) ((-η_star - β₀) / β₁)) := by
  have hw_symm (η : ℝ) : fisherWeight logitDensity logitCDF (-η) =
      fisherWeight logitDensity logitCDF η := by
    rw [fisherWeight_apply, fisherWeight_apply, logitDensity_neg, logitCDF_neg]; ring
  have hη_lt2 : η_star < 2 := (logit_wcRoot_mem_Ioo hpos hroot).2.trans (by norm_num)
  refine (isLocallyDOptimal_symmetricTwoPoint_iff (fun η ↦ (logitFisherWeight_pos η).le)
    (logitFisherWeight_pos η_star) (hw_symm η_star) hpos.ne'
    (fun _ ↦ by simp only [twoParamEta_apply]) hβ₁).mpr fun η ↦
    (le_total 0 η).elim (logit_global_weight_ineq_nonneg hpos hη_lt2 hroot) fun hη ↦ ?_
  simpa only [hw_symm η, neg_div, neg_sq] using
    logit_global_weight_ineq_nonneg hpos hη_lt2 hroot (neg_nonneg.mpr hη)

/-- Sea-urchin Logit calculation (`OptimalDesign.tex` L566–605): exact two-point coordinates for
`β₀ = -4.5`, `β₁ = 20`, `η* ≈ ±1.5434`. -/
theorem seaUrchin_logit_design_points :
    twoParamX (-4.5 : ℝ) 20 (-1.5434) = 0.14783 ∧
      twoParamX (-4.5 : ℝ) 20 1.5434 = 0.30217 ∧
      |twoParamX (-4.5 : ℝ) 20 (-1.5434) - 0.1478| < 1e-4 ∧
      |twoParamX (-4.5 : ℝ) 20 1.5434 - 0.3022| < 1e-4 ∧
      |1000 * twoParamX (-4.5 : ℝ) 20 (-1.5434) - 147.8| < 0.05 ∧
      |1000 * twoParamX (-4.5 : ℝ) 20 1.5434 - 302.2| < 0.05 := by
  simp only [twoParamX_apply]; norm_num

/-- Global D-optimality and rounding bounds for the sea-urchin Logit model (`β₀ = -4.5`,
`β₁ = 20`) at the exact Logit WC root `η*`. -/
theorem seaUrchin_logit_isLocallyDOptimal :
    ∃ η_star ∈ Set.Ioo (1543 / 1000 : ℝ) (1544 / 1000 : ℝ),
      ProbabilityTheory.IsLocallyDOptimal
        (binaryRegressor (fun x ↦ fisherWeight logitDensity logitCDF (twoParamEta (-4.5) 20 x))
          twoParamRegVec)
        (balancedTwoPointDesign (twoParamX (-4.5) 20 η_star) (twoParamX (-4.5) 20 (-η_star))) ∧
      |twoParamX (-4.5) 20 (-η_star) - 0.1478| < 1e-4 ∧
      |twoParamX (-4.5) 20 η_star - 0.3022| < 1e-4 ∧
      |1000 * twoParamX (-4.5) 20 (-η_star) - 147.8| < 0.05 ∧
      |1000 * twoParamX (-4.5) 20 η_star - 302.2| < 0.05 := by
  obtain ⟨η_star, ⟨hpos, hroot⟩, _⟩ := existsUnique_logit_wcRoot
  have hmem := logit_wcRoot_mem_Ioo hpos hroot
  refine ⟨η_star, hmem, by simpa [twoParamX_apply] using
    logit_twoPoint_isLocallyDOptimal (β₀ := -4.5) (β₁ := 20) (by norm_num) hpos hroot,
    ?_, ?_, ?_, ?_⟩ <;>
  · simp only [twoParamX_apply]; rw [abs_lt]; constructor <;> linarith [hmem.1, hmem.2]

end LogitLink

/-! ### 2. Probit Link (`L173–180`, `L336–355`) -/
section ProbitLink

/-- Standard Gaussian density `f(η) = exp(-η^2 / 2) / √(2π)` (`OptimalDesign.tex` L175). -/
noncomputable def probitDensity (η : ℝ) : ℝ := ProbabilityTheory.gaussianPDFReal 0 1 η
theorem probitDensity_def :
    probitDensity = fun η ↦ ProbabilityTheory.gaussianPDFReal 0 1 η := by rfl
@[simp] theorem probitDensity_apply (η : ℝ) :
    probitDensity η = ProbabilityTheory.gaussianPDFReal 0 1 η := by rfl

/-- Standard normal CDF `Φ(η)` (`OptimalDesign.tex` L177). -/
noncomputable def probitCDF (η : ℝ) : ℝ :=
  ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) η
theorem probitCDF_def :
    probitCDF = fun η ↦ ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) η := by rfl
@[simp] theorem probitCDF_apply (η : ℝ) :
    probitCDF η = ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) η := by rfl
theorem probitDensity_pos (η : ℝ) : 0 < probitDensity η :=
  ProbabilityTheory.gaussianPDFReal_pos 0 1 η one_ne_zero
theorem probitDensity_neg (η : ℝ) : probitDensity (-η) = probitDensity η := by
  simp [probitDensity_apply, ProbabilityTheory.gaussianPDFReal_def]
theorem probitCDF_pos (η : ℝ) : 0 < probitCDF η :=
  TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero η
theorem probitCDF_lt_one (η : ℝ) : probitCDF η < 1 :=
  TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero η
theorem probitCDF_neg (η : ℝ) : probitCDF (-η) = 1 - probitCDF η :=
  TauCeti.Probability.cdf_gaussianReal_zero_one_neg η
theorem hasDerivAt_probitCDF (η : ℝ) : HasDerivAt probitCDF (probitDensity η) η :=
  TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero η
theorem probitCDF_strictMono : StrictMono probitCDF := by
  intro a b hab
  rw [probitCDF_apply, probitCDF_apply]
  exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero hab

/-- Fisher weight `exp(-η^2) / (2π Φ(-η) Φ(η))` for the probit link (`OptimalDesign.tex` L178). -/
theorem probitFisherWeight_eq (η : ℝ) :
    fisherWeight probitDensity probitCDF η =
      Real.exp (-η ^ 2) / (2 * Real.pi * probitCDF (-η) * probitCDF η) := by
  rw [fisherWeight_apply, ← probitCDF_neg η, probitDensity_apply,
    ProbabilityTheory.gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero, mul_pow, inv_pow,
    Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * Real.pi), ← Real.exp_nat_mul,
    show (2 : ℕ) * (-η ^ 2 / 2) = -η ^ 2 by ring]; ring

theorem hasDerivAt_probitDensity (η : ℝ) : HasDerivAt probitDensity (-η * probitDensity η) η := by
  rw [show probitDensity = fun s ↦ (√(2 * Real.pi))⁻¹ * Real.exp (-s ^ 2 / 2) from funext fun s ↦
    by simp [probitDensity_apply, ProbabilityTheory.gaussianPDFReal_def]]
  have hpow : HasDerivAt (fun s ↦ -s ^ 2 / 2) (-η) η :=
    ((hasDerivAt_pow 2 η).neg.div_const 2).congr_deriv (by ring)
  exact (hpow.exp.const_mul (√(2 * Real.pi))⁻¹).congr_deriv (by ring)

/-- Symmetric WC equation for Probit (`OptimalDesign.tex` L337):
`2 / η - 4 η - 2 f(η) (1 / Φ(η) - 1 / (1 - Φ(η))) = 0`. -/
theorem probit_symmetric_wcEquation_iff {η : ℝ} (hη : η ≠ 0) :
    wcEquation probitDensity (fun s ↦ -s * probitDensity s) probitCDF (fun s ↦ 1 - probitCDF s)
        η (-η) ↔
      2 / η - 4 * η - 2 * probitDensity η * (1 / probitCDF η - 1 / (1 - probitCDF η)) = 0 := by
  rw [symmetric_wcEquation_iff _ _ _ _ hη, wcWeight_apply,
    show 2 * (-η * probitDensity η) / probitDensity η - probitDensity η / probitCDF η +
        probitDensity η / (1 - probitCDF η) + 1 / η =
        (1 / 2 : ℝ) * (2 / η - 4 * η -
          2 * probitDensity η * (1 / probitCDF η - 1 / (1 - probitCDF η))) by
      have hf0 := (probitDensity_pos η).ne'; have hF0 := (probitCDF_pos η).ne'
      have hS0 := (sub_pos.mpr (probitCDF_lt_one η)).ne'
      field_simp [hf0, hF0, hS0, hη]; ring,
    mul_eq_zero, or_iff_right (by norm_num)]

/-- Elementary Mills ratio upper bound `φ(x) / (1 - Φ(x)) ≤ (x^2 + 1) / x` for `x > 0`. -/
theorem probit_millsRatio_le {x : ℝ} (hx : 0 < x) :
    probitDensity x / (1 - probitCDF x) ≤ (x ^ 2 + 1) / x := by
  have hm := ProbabilityTheory.div_add_one_lt_millsRatio x
  rw [ProbabilityTheory.millsRatio_def, ProbabilityTheory.gaussianQ_eq_one_sub_cdf,
    ← probitDensity_apply, ← probitCDF_apply, div_lt_div_iff₀ (by positivity)
      (probitDensity_pos x)] at hm
  rw [div_le_div_iff₀ (sub_pos.mpr (probitCDF_lt_one x)) hx]; linarith

/-- Existence of a Probit symmetric WC root in `(1 / 2, 3 / 2)` (`OptimalDesign.tex` L337–338). -/
theorem exists_probit_wcRoot :
    ∃ η_star ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2 : ℝ),
      2 / η_star - 4 * η_star -
        2 * probitDensity η_star * (1 / probitCDF η_star - 1 / (1 - probitCDF η_star)) = 0 := by
  let g : ℝ → ℝ := fun η ↦
    2 / η - 4 * η - 2 * probitDensity η * (1 / probitCDF η - 1 / (1 - probitCDF η))
  have hcont : ContinuousOn g (Set.Icc (1 / 2) (3 / 2)) := fun η hη ↦
    ((((continuousAt_const.div continuousAt_id (by dsimp; linarith [hη.1])).sub
      (continuousAt_const.mul continuousAt_id)).sub
      ((continuousAt_const.mul (hasDerivAt_probitDensity η).continuousAt).mul
        ((continuousAt_const.div (hasDerivAt_probitCDF η).continuousAt (probitCDF_pos η).ne').sub
          (continuousAt_const.div (continuousAt_const.sub (hasDerivAt_probitCDF η).continuousAt)
            (sub_pos.mpr (probitCDF_lt_one η)).ne'))))).continuousWithinAt
  have hleft : 0 < g (1 / 2) := by
    have hs := TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero
      (by norm_num : (0 : ℝ) < 1 / 2)
    rw [TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero, ← probitCDF_apply] at hs
    have hdn : 1 / probitCDF (1 / 2) - 1 / (1 - probitCDF (1 / 2)) < 0 := sub_neg.mpr
      ((one_div_lt_one_div (probitCDF_pos _) (sub_pos.mpr (probitCDF_lt_one _))).mpr
        (by linarith))
    dsimp only [g]; nlinarith [probitDensity_pos (1 / 2)]
  have hright : g (3 / 2) < 0 := by
    have h1 := probit_millsRatio_le (by norm_num : (0 : ℝ) < 3 / 2)
    have h2 := div_pos (probitDensity_pos (3 / 2)) (probitCDF_pos (3 / 2))
    dsimp only [g]; ring_nf at h1 h2 ⊢; linarith
  exact intermediate_value_Ioo' (by norm_num : (1 / 2 : ℝ) ≤ 3 / 2) hcont ⟨hright, hleft⟩

end ProbitLink

/-! ### 3. Laplace Link (`L181–188`, `L357–377`) and Carathéodory Bound (`L379`) -/
section LaplaceLink

/-- Standard Laplace density `f(η) = exp(-|η|) / 2` (`OptimalDesign.tex` L183). -/
noncomputable def laplaceDensity (η : ℝ) : ℝ := TauCeti.Probability.laplacePDFReal 0 1 η
theorem laplaceDensity_def :
    laplaceDensity = fun η ↦ TauCeti.Probability.laplacePDFReal 0 1 η := by rfl
@[simp] theorem laplaceDensity_apply (η : ℝ) :
    laplaceDensity η = TauCeti.Probability.laplacePDFReal 0 1 η := by rfl

/-- Standard Laplace CDF `F(η)` (`OptimalDesign.tex` L185). -/
noncomputable def laplaceCDF (η : ℝ) : ℝ :=
  ProbabilityTheory.cdf (TauCeti.Probability.laplaceMeasure 0 1) η
theorem laplaceCDF_def :
    laplaceCDF =
      fun η ↦ ProbabilityTheory.cdf (TauCeti.Probability.laplaceMeasure 0 1) η := by rfl
@[simp] theorem laplaceCDF_apply (η : ℝ) :
    laplaceCDF η = ProbabilityTheory.cdf (TauCeti.Probability.laplaceMeasure 0 1) η := by rfl
theorem laplaceDensity_eq (η : ℝ) : laplaceDensity η = Real.exp (-|η|) / 2 := by
  rw [laplaceDensity_apply, TauCeti.Probability.laplacePDFReal_of_pos one_pos 0 η]
  simp only [sub_zero, div_one, mul_one]; ring
theorem laplaceDensity_pos (η : ℝ) : 0 < laplaceDensity η :=
  TauCeti.Probability.laplacePDFReal_pos one_pos 0 η
theorem laplaceDensity_neg (η : ℝ) : laplaceDensity (-η) = laplaceDensity η := by
  rw [laplaceDensity_eq, laplaceDensity_eq, abs_neg]
theorem laplaceCDF_eq (η : ℝ) :
    laplaceCDF η = if η < 0 then Real.exp η / 2 else 1 - Real.exp (-η) / 2 := by
  rw [laplaceCDF_apply, TauCeti.Probability.cdf_laplaceMeasure_eq one_pos 0 η]; simp
theorem laplaceCDF_neg (η : ℝ) : laplaceCDF (-η) = 1 - laplaceCDF η := by
  rw [laplaceCDF_eq, laplaceCDF_eq]
  split_ifs
  · linarith
  · ring
  · rw [neg_neg]
  · obtain rfl : η = 0 := by linarith
    norm_num
theorem laplaceCDF_pos (η : ℝ) : 0 < laplaceCDF η := by
  rw [laplaceCDF_eq]; split_ifs with h
  · positivity
  · linarith [Real.exp_le_one_iff.mpr (by linarith [not_lt.mp h] : -η ≤ 0)]
theorem laplaceCDF_lt_one (η : ℝ) : laplaceCDF η < 1 := by
  rw [laplaceCDF_eq]; split_ifs with h
  · linarith [Real.exp_lt_one_iff.mpr h]
  · linarith [Real.exp_pos (-η)]
theorem laplaceCDF_strictMono : StrictMono laplaceCDF := by
  intro a b hab
  rw [laplaceCDF_eq, laplaceCDF_eq]
  split_ifs with ha hb hb
  · exact div_lt_div_of_pos_right (Real.exp_lt_exp.mpr hab) two_pos
  · have h1 := Real.exp_lt_one_iff.mpr ha
    have h2 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (not_lt.mp hb))
    linarith only [h1, h2]
  · exfalso; linarith only [not_lt.mp ha, hb, hab]
  · have hlt : Real.exp (-b) < Real.exp (-a) := Real.exp_lt_exp.mpr (neg_lt_neg hab)
    linarith only [hlt]

/-- Inverse Laplace CDF `F⁻¹(π)` (`OptimalDesign.tex` L184). -/
noncomputable def laplaceInvCDF (π : ℝ) : ℝ :=
  if π < 1 / 2 then Real.log (2 * π) else -Real.log (2 * (1 - π))
theorem laplaceInvCDF_def :
    laplaceInvCDF = fun π ↦ if π < 1 / 2 then Real.log (2 * π) else -Real.log (2 * (1 - π)) :=
  by rfl
@[simp] theorem laplaceInvCDF_apply (π : ℝ) :
    laplaceInvCDF π =
      if π < 1 / 2 then Real.log (2 * π) else -Real.log (2 * (1 - π)) := by rfl
theorem laplaceCDF_laplaceInvCDF {π : ℝ} (hπ0 : 0 < π) (hπ1 : π < 1) :
    laplaceCDF (laplaceInvCDF π) = π := by
  rw [laplaceCDF_eq, laplaceInvCDF_apply]
  by_cases h1 : π < 1 / 2
  · have hlt : Real.log (2 * π) < 0 :=
      Real.log_neg (by linarith only [hπ0]) (by linarith only [h1])
    simp only [h1, hlt, ↓reduceIte]; rw [Real.exp_log (by linarith only [hπ0])]; ring
  · have hge : 0 ≤ -Real.log (2 * (1 - π)) :=
      neg_nonneg.mpr (Real.log_nonpos (by linarith only [hπ1]) (by linarith only [h1]))
    simp only [h1, not_lt.mpr hge, ↓reduceIte, neg_neg]
    rw [Real.exp_log (by linarith only [hπ1])]; ring
theorem laplaceInvCDF_laplaceCDF (η : ℝ) : laplaceInvCDF (laplaceCDF η) = η :=
  laplaceCDF_strictMono.injective
    (laplaceCDF_laplaceInvCDF (laplaceCDF_pos η) (laplaceCDF_lt_one η))

/-- Fisher weight `1 / (2 exp |η| - 1)` for the Laplace link (`OptimalDesign.tex` L186, L357). -/
theorem laplaceFisherWeight_eq (η : ℝ) :
    fisherWeight laplaceDensity laplaceCDF η = 1 / (2 * Real.exp |η| - 1) := by
  rw [fisherWeight_apply, laplaceDensity_eq, laplaceCDF_eq]
  have hd : 2 * Real.exp |η| - 1 ≠ 0 := by linarith [Real.one_le_exp (abs_nonneg η)]
  split_ifs with h
  · rw [abs_of_neg h, neg_neg, Real.exp_neg]
    field_simp [(Real.exp_pos η).ne',
      (by linarith [Real.exp_lt_one_iff.mpr h] : 2 - Real.exp η ≠ 0), hd]
  · have hle := not_lt.mp h; rw [abs_of_nonneg hle, Real.exp_neg]
    field_simp [(Real.exp_pos η).ne',
      (by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hle)] : 2 - Real.exp (-η) ≠ 0), hd]
    ring
private lemma laplaceFisherWeight_pos (η : ℝ) :
    0 < fisherWeight laplaceDensity laplaceCDF η := by
  rw [laplaceFisherWeight_eq]; exact div_pos one_pos (by linarith [Real.one_le_exp (abs_nonneg η)])
private lemma laplaceFisherWeight_neg (η : ℝ) :
    fisherWeight laplaceDensity laplaceCDF (-η) = fisherWeight laplaceDensity laplaceCDF η := by
  rw [laplaceFisherWeight_eq, laplaceFisherWeight_eq, abs_neg]

theorem hasDerivAt_laplaceDensity {η : ℝ} (hη : η ≠ 0) :
    HasDerivAt laplaceDensity (-(if 0 < η then (1 : ℝ) else -1) * laplaceDensity η) η := by
  rcases lt_or_gt_of_ne hη with h | h
  · refine (((Real.hasDerivAt_exp η).div_const 2).congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Iio_mem_nhds h] with s hs; rw [laplaceDensity_eq, abs_of_neg hs, neg_neg]
    · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' (not_lt.mpr h.le), laplaceDensity_eq,
        abs_of_neg h, neg_neg]; simp
  · have hd : HasDerivAt (fun s ↦ Real.exp (-s) / 2) (-Real.exp (-η) / 2) η :=
      (((hasDerivAt_id η).neg.exp).div_const 2).congr_deriv (by simp)
    refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Ioi_mem_nhds h] with s hs; rw [laplaceDensity_eq, abs_of_nonneg hs.le]
    · rw [ite_eq_left_iff.mpr fun h' ↦ absurd h h', laplaceDensity_eq, abs_of_nonneg h.le]; ring

/-- Symmetric WC equation for Laplace (`OptimalDesign.tex` L358). -/
theorem laplace_symmetric_wcEquation_iff {η : ℝ} (hη : η ≠ 0) :
    wcEquation laplaceDensity (fun s ↦ -(if 0 < s then (1 : ℝ) else -1) * laplaceDensity s)
        laplaceCDF (fun s ↦ 1 - laplaceCDF s) η (-η) ↔
      -4 * (if 0 < η then (1 : ℝ) else -1) -
        2 * Real.exp (-|η|) / (1 + (if 0 < η then (1 : ℝ) else -1) * (1 - Real.exp (-|η|))) +
        2 * Real.exp (-|η|) / (1 - (if 0 < η then (1 : ℝ) else -1) * (1 - Real.exp (-|η|))) +
        2 / η = 0 := by
  rw [symmetric_wcEquation_iff _ _ _ _ hη, wcWeight_apply]
  rcases lt_or_gt_of_ne hη with h | h
  · have h2e : 2 - Real.exp η ≠ 0 := by linarith [Real.exp_lt_one_iff.mpr h]
    have hη' : -|η| = η := by rw [abs_of_neg h, neg_neg]
    rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' (not_lt.mpr h.le), hη',
      show 1 + (-1 : ℝ) * (1 - Real.exp η) = Real.exp η by ring,
      show 1 - (-1 : ℝ) * (1 - Real.exp η) = 2 - Real.exp η by ring,
      show 2 * (-(-1 : ℝ) * laplaceDensity η) / laplaceDensity η -
          laplaceDensity η / laplaceCDF η + laplaceDensity η / (1 - laplaceCDF η) + 1 / η =
        (1 / 2 : ℝ) * (-4 * -1 - 2 * Real.exp η / Real.exp η +
          2 * Real.exp η / (2 - Real.exp η) + 2 / η) by
        rw [laplaceCDF_eq, ite_eq_left_iff.mpr fun h' ↦ absurd h h', laplaceDensity_eq, hη']
        field_simp [(Real.exp_pos η).ne', h2e, hη]; ring,
      mul_eq_zero, or_iff_right (by norm_num)]
  · have h2e : 2 - Real.exp (-η) ≠ 0 := by linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr h)]
    rw [ite_eq_left_iff.mpr fun h' ↦ absurd h h', abs_of_nonneg h.le,
      show 1 + (1 : ℝ) * (1 - Real.exp (-η)) = 2 - Real.exp (-η) by ring,
      show 1 - (1 : ℝ) * (1 - Real.exp (-η)) = Real.exp (-η) by ring,
      show 2 * (-(1 : ℝ) * laplaceDensity η) / laplaceDensity η -
          laplaceDensity η / laplaceCDF η + laplaceDensity η / (1 - laplaceCDF η) + 1 / η =
        (1 / 2 : ℝ) * (-4 * 1 - 2 * Real.exp (-η) / (2 - Real.exp (-η)) +
          2 * Real.exp (-η) / Real.exp (-η) + 2 / η) by
        rw [laplaceCDF_eq, ite_eq_right_iff.mpr fun h' ↦ absurd h' (not_lt.mpr h.le),
          laplaceDensity_eq, abs_of_nonneg h.le]
        field_simp [(Real.exp_pos (-η)).ne', h2e, hη]; ring,
      mul_eq_zero, or_iff_right (by norm_num)]

/-- Simplified symmetric WC equation for Laplace on `η > 0`:
`2 / η - 2 - 2 / (2 * exp(η) - 1) = 0`. -/
theorem laplace_symmetric_wcEquation_pos_iff {η : ℝ} (hη : 0 < η) :
    wcEquation laplaceDensity (fun s ↦ -(if 0 < s then (1 : ℝ) else -1) * laplaceDensity s)
        laplaceCDF (fun s ↦ 1 - laplaceCDF s) η (-η) ↔
      2 / η - 2 - 2 / (2 * Real.exp η - 1) = 0 := by
  rw [symmetric_wcEquation_iff _ _ _ _ hη.ne', wcWeight_apply,
    ite_eq_left_iff.mpr fun h ↦ absurd hη h, laplaceCDF_eq,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hη.le), laplaceDensity_eq,
    abs_of_nonneg hη.le, Real.exp_neg]
  have h2e : 2 * Real.exp η - 1 ≠ 0 := by linarith [Real.one_le_exp hη.le]
  have hden : 2 - (Real.exp η)⁻¹ ≠ 0 := by
    linarith [inv_lt_one_of_one_lt₀ (Real.one_lt_exp_iff.mpr hη)]
  rw [show 2 * (-(1 : ℝ) * ((Real.exp η)⁻¹ / 2)) / ((Real.exp η)⁻¹ / 2) -
      ((Real.exp η)⁻¹ / 2) / (1 - (Real.exp η)⁻¹ / 2) +
      ((Real.exp η)⁻¹ / 2) / (1 - (1 - (Real.exp η)⁻¹ / 2)) + 1 / η =
      (1 / 2 : ℝ) * (2 / η - 2 - 2 / (2 * Real.exp η - 1)) by
      field_simp [(Real.exp_pos η).ne', h2e, hden, hη.ne']; ring,
    mul_eq_zero, or_iff_right (by norm_num)]

private noncomputable def laplaceWCFn (η : ℝ) : ℝ := 2 / η - 2 - 2 / (2 * Real.exp η - 1)
private lemma laplaceWCFn_eq {η : ℝ} (hη : η ≠ 0) (h2e : 2 * Real.exp η - 1 ≠ 0) :
    laplaceWCFn η = 2 * (2 * (1 - η) * Real.exp η - 1) / (η * (2 * Real.exp η - 1)) := by
  rw [laplaceWCFn]; field_simp [hη, h2e]; ring
private lemma laplaceWCFn_pos_left : 0 < laplaceWCFn (767 / 1000) := by
  have hexp := (exp_poly5_bounds (x := 767 / 1000) (by norm_num) (by norm_num)).1
  have h2e : 0 < 2 * Real.exp (767 / 1000) - 1 := by linarith
  rw [laplaceWCFn_eq (by norm_num) h2e.ne']
  exact div_pos (mul_pos two_pos (by linarith)) (mul_pos (by norm_num) h2e)
private lemma laplaceWCFn_neg_right : laplaceWCFn (769 / 1000) < 0 := by
  have hexp := (exp_poly5_bounds (x := 769 / 1000) (by norm_num) (by norm_num)).2
  have h2e : 0 < 2 * Real.exp (769 / 1000) - 1 := by
    linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 769 / 1000)]
  rw [laplaceWCFn_eq (by norm_num) h2e.ne']
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg two_pos (by linarith)) (by positivity)
private lemma strictAntiOn_laplaceWCFn : StrictAntiOn laplaceWCFn (Set.Ioi 0) := by
  have hd : ∀ η ∈ Set.Ioi (0 : ℝ),
      HasDerivAt laplaceWCFn (-2 / η ^ 2 + 4 * Real.exp η / (2 * Real.exp η - 1) ^ 2) η := by
    intro η hη; have h2e : 2 * Real.exp η - 1 ≠ 0 := by linarith [Real.one_le_exp hη.le]
    have h1 : HasDerivAt (fun s : ℝ ↦ 2 / s) (-2 / η ^ 2) η :=
      ((hasDerivAt_const η (2 : ℝ)).fun_div (hasDerivAt_id η) hη.ne').congr_deriv (by simp)
    have h2 : HasDerivAt (fun s ↦ 2 / (2 * Real.exp s - 1))
        (-4 * Real.exp η / (2 * Real.exp η - 1) ^ 2) η :=
      ((hasDerivAt_const η (2 : ℝ)).fun_div (((Real.hasDerivAt_exp η).const_mul 2).sub_const 1)
        h2e).congr_deriv (by ring)
    exact ((h1.sub_const 2).fun_sub h2).congr_deriv (by ring)
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun η hη ↦ (hd η hη).continuousAt.continuousWithinAt) fun η hη ↦ ?_
  rw [interior_Ioi] at hη; have hη0 : 0 < η := hη; rw [(hd η hη0).deriv]
  have h2e : 0 < 2 * Real.exp η - 1 := by linarith [Real.one_le_exp hη0.le]
  have hs := Real.sum_le_exp_of_nonneg hη0.le 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hs
  norm_num [Nat.factorial] at hs
  rw [div_add_div _ _ (sq_pos_of_pos hη0).ne' (sq_pos_of_pos h2e).ne']
  exact div_neg_of_neg_of_pos (by have he0 := Real.exp_pos η; nlinarith) (by positivity)

/-- Any positive solution to the Laplace symmetric WC equation lies in `(0.767, 0.769)`. -/
theorem laplace_wcRoot_mem_Ioo {η_star : ℝ} (hpos : 0 < η_star)
    (hroot : 2 / η_star - 2 - 2 / (2 * Real.exp η_star - 1) = 0) :
    η_star ∈ Set.Ioo (767 / 1000 : ℝ) (769 / 1000 : ℝ) :=
  strictAntiOn_root_mem_Ioo strictAntiOn_laplaceWCFn (by norm_num) (by norm_num)
    laplaceWCFn_pos_left laplaceWCFn_neg_right hpos hroot

/-- Existence and uniqueness of the positive Laplace WC root (`OptimalDesign.tex` L359). -/
theorem existsUnique_laplace_wcRoot :
    ∃! η_star : ℝ, 0 < η_star ∧ 2 / η_star - 2 - 2 / (2 * Real.exp η_star - 1) = 0 := by
  refine strictAntiOn_existsUnique strictAntiOn_laplaceWCFn (fun η hη ↦ ?_) (by norm_num)
    (by norm_num) laplaceWCFn_pos_left laplaceWCFn_neg_right
  exact (((continuousAt_const.div continuousAt_id (by dsimp; linarith [hη.1])).sub
    continuousAt_const).sub (continuousAt_const.div
    ((continuousAt_const.mul Real.continuous_exp.continuousAt).sub continuousAt_const)
    (by dsimp; linarith [Real.one_le_exp (by linarith [hη.1] : 0 ≤ η)]))).continuousWithinAt

private lemma exp_abs_gt_three_halves {η : ℝ} (h : Real.log (3 / 2) < |η|) :
    (3 / 2 : ℝ) < Real.exp |η| := by
  rw [← Real.exp_log (by norm_num : (0 : ℝ) < 3 / 2)]; exact Real.exp_lt_exp.mpr h

/-- Positive sensitivity at `-β₀ / β₁` for the symmetric Laplace two-point design when
`|η*| > log (3 / 2)` (`OptimalDesign.tex` L367, Figure 3 left panel). -/
theorem laplace_twoPoint_sensitivity_zero_pos {β₀ β₁ η_star : ℝ} (hβ₁ : β₁ ≠ 0)
    (hlog : Real.log (3 / 2) < |η_star|) :
    0 < sensitivity (fun x ↦ fisherWeight laplaceDensity laplaceCDF (twoParamEta β₀ β₁ x))
      twoParamRegVec (balancedTwoPointDesign ((η_star - β₀) / β₁) ((-η_star - β₀) / β₁))
      (-β₀ / β₁) := by
  have hη0 : η_star ≠ 0 := abs_pos.mp ((Real.log_pos (by norm_num)).trans hlog)
  rw [sensitivity_balancedTwoPoint_affine (wEta := fisherWeight laplaceDensity laplaceCDF)
      hβ₁ (fun _ ↦ by simp only [twoParamEta_apply]),
    show β₀ + β₁ * (-β₀ / β₁) = 0 by field_simp [hβ₁]; ring,
    sensitivity_symmetricTwoPoint_eq (laplaceFisherWeight_pos η_star)
      (laplaceFisherWeight_neg η_star) hη0,
    laplaceFisherWeight_eq, laplaceFisherWeight_eq, abs_zero, Real.exp_zero, zero_div]
  simp only [one_div, div_inv_eq_mul]; norm_num; linarith [exp_abs_gt_three_halves hlog]

/-- Non-optimality of the symmetric Laplace two-point design when `|η*| > log (3 / 2)`
(`OptimalDesign.tex` L367). -/
theorem laplace_twoPoint_not_isLocallyDOptimal {β₀ β₁ η_star : ℝ} (hβ₁ : β₁ ≠ 0)
    (hlog : Real.log (3 / 2) < |η_star|) :
    ¬ ProbabilityTheory.IsLocallyDOptimal
      (binaryRegressor (fun x ↦ fisherWeight laplaceDensity laplaceCDF (twoParamEta β₀ β₁ x))
        twoParamRegVec)
      (balancedTwoPointDesign ((η_star - β₀) / β₁) ((-η_star - β₀) / β₁)) := by
  intro hopt
  have h_ineq := (isLocallyDOptimal_symmetricTwoPoint_iff (fun η ↦ (laplaceFisherWeight_pos η).le)
    (laplaceFisherWeight_pos η_star) (laplaceFisherWeight_neg η_star)
    (abs_pos.mp ((Real.log_pos (by norm_num)).trans hlog))
    (fun _ ↦ by simp only [twoParamEta_apply]) hβ₁).mp hopt 0
  rw [laplaceFisherWeight_eq, laplaceFisherWeight_eq, abs_zero, Real.exp_zero, zero_div] at h_ineq
  norm_num at h_ineq
  rw [← div_eq_mul_inv,
    le_div_iff₀ (by linarith [Real.one_le_exp (abs_nonneg η_star)])] at h_ineq
  linarith [exp_abs_gt_three_halves hlog]

/-- Non-optimality of the symmetric Laplace two-point design at the positive WC root
`η* ≈ 0.7680` (`OptimalDesign.tex` L359–367). -/
theorem laplace_wcRoot_not_isLocallyDOptimal {β₀ β₁ η_star : ℝ} (hβ₁ : β₁ ≠ 0) (hpos : 0 < η_star)
    (hroot : 2 / η_star - 2 - 2 / (2 * Real.exp η_star - 1) = 0) :
    0 < sensitivity
        (fun x ↦ fisherWeight laplaceDensity laplaceCDF (twoParamEta β₀ β₁ x))
        twoParamRegVec
        (balancedTwoPointDesign ((η_star - β₀) / β₁) ((-η_star - β₀) / β₁)) (-β₀ / β₁) ∧
      ¬ ProbabilityTheory.IsLocallyDOptimal
        (binaryRegressor (fun x ↦ fisherWeight laplaceDensity laplaceCDF (twoParamEta β₀ β₁ x))
          twoParamRegVec)
        (balancedTwoPointDesign ((η_star - β₀) / β₁) ((-η_star - β₀) / β₁)) := by
  have hlog : Real.log (3 / 2) < |η_star| := (Real.log_lt_iff_lt_exp (by norm_num)).mpr (by
    rw [abs_of_pos hpos]; linarith [Real.add_one_lt_exp (by norm_num : (767 / 1000 : ℝ) ≠ 0),
      Real.exp_lt_exp.mpr (laplace_wcRoot_mem_Ioo hpos hroot).1])
  exact ⟨laplace_twoPoint_sensitivity_zero_pos hβ₁ hlog,
    laplace_twoPoint_not_isLocallyDOptimal hβ₁ hlog⟩

/-- **Carathéodory support bound for two-parameter binary regression (`OptimalDesign.tex` L379)**:
every locally D-optimal design admits a locally D-optimal sub-design with at most `3` support
points and the same Fisher information matrix. -/
theorem binaryTwoParam_support_le_three {X : Type*} (w : X → ℝ) (reg : X → Fin 2 → ℝ)
    {ξ_star : ProbabilityTheory.DiscreteDesign X}
    (hopt : ProbabilityTheory.IsLocallyDOptimal (binaryRegressor w reg) ξ_star) :
    ∃ ξ' : ProbabilityTheory.DiscreteDesign X, ξ'.support ⊆ ξ_star.support ∧
      binaryInfoMatrix w reg ξ' = binaryInfoMatrix w reg ξ_star ∧
      ProbabilityTheory.IsLocallyDOptimal (binaryRegressor w reg) ξ' ∧ ξ'.support.card ≤ 3 := by
  simpa only [binaryInfoMatrix_apply] using
    ProbabilityTheory.exists_isLocallyDOptimal_card_le_three (binaryRegressor w reg) hopt

end LaplaceLink

/-! ### 4. Artificial Logit (`L381–394`) and Student `t` (`L196–202`, `L396–405`) -/
section ErraticAndStudentT

/-- Erratic nonlinear predictor `η(x) = β₀ + β₁ x + 1 / (|x| + 1)` (`OptimalDesign.tex` L382). -/
noncomputable def erraticPredictor (β₀ β₁ x : ℝ) : ℝ := β₀ + β₁ * x + 1 / (|x| + 1)
theorem erraticPredictor_def :
    erraticPredictor = fun β₀ β₁ x ↦ β₀ + β₁ * x + 1 / (|x| + 1) := by rfl
@[simp] theorem erraticPredictor_apply (β₀ β₁ x : ℝ) :
    erraticPredictor β₀ β₁ x = β₀ + β₁ * x + 1 / (|x| + 1) := by rfl
theorem erraticLogitFisherWeight_pos (β₀ β₁ x : ℝ) :
    0 < fisherWeight logitDensity logitCDF (erraticPredictor β₀ β₁ x) :=
  fisherWeight_pos (logitDensity_pos _).ne' ⟨logitCDF_pos _, logitCDF_lt_one _⟩

/-- Carathéodory `≤ 3` support bound for any locally D-optimal design under the erratic Logit
model (`OptimalDesign.tex` L384). -/
theorem erraticLogitSupportBound (β₀ β₁ : ℝ)
    {ξ_star : ProbabilityTheory.DiscreteDesign ℝ}
    (hopt : ProbabilityTheory.IsLocallyDOptimal
      (binaryRegressor (fun x ↦ fisherWeight logitDensity logitCDF (erraticPredictor β₀ β₁ x))
        twoParamRegVec) ξ_star) :
    (∀ x : ℝ, 0 < fisherWeight logitDensity logitCDF (erraticPredictor β₀ β₁ x)) ∧
      ∃ ξ' : ProbabilityTheory.DiscreteDesign ℝ, ξ'.support ⊆ ξ_star.support ∧
        binaryInfoMatrix (fun x ↦ fisherWeight logitDensity logitCDF (erraticPredictor β₀ β₁ x))
          twoParamRegVec ξ' =
        binaryInfoMatrix (fun x ↦ fisherWeight logitDensity logitCDF (erraticPredictor β₀ β₁ x))
          twoParamRegVec ξ_star ∧
        ProbabilityTheory.IsLocallyDOptimal
          (binaryRegressor (fun x ↦ fisherWeight logitDensity logitCDF (erraticPredictor β₀ β₁ x))
            twoParamRegVec) ξ' ∧ ξ'.support.card ≤ 3 :=
  ⟨erraticLogitFisherWeight_pos β₀ β₁, binaryTwoParam_support_le_three _ twoParamRegVec hopt⟩

theorem erraticPredictor_hasDerivAt_pos {β₀ β₁ x : ℝ} (hx : 0 < x) :
    HasDerivAt (erraticPredictor β₀ β₁) (β₁ - 1 / (x + 1) ^ 2) x := by
  have hd : HasDerivAt (fun s : ℝ ↦ β₀ + β₁ * s + 1 / (s + 1)) (β₁ - 1 / (x + 1) ^ 2) x := by
    have hlin : HasDerivAt (fun s : ℝ ↦ β₀ + β₁ * s) β₁ x :=
      (((hasDerivAt_id x).const_mul β₁).const_add β₀).congr_deriv (by simp)
    have hinv : HasDerivAt (fun s : ℝ ↦ 1 / (s + 1)) (-(1 : ℝ) / (x + 1) ^ 2) x :=
      ((hasDerivAt_const x (1 : ℝ)).fun_div ((hasDerivAt_id x).add_const 1)
        (by dsimp; linarith only [hx])).congr_deriv (by simp only [id_eq]; ring)
    exact (hlin.fun_add hinv).congr_deriv (by ring)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with s hs
  rw [erraticPredictor_apply, abs_of_pos hs]

theorem erraticPredictor_hasDerivAt_neg {β₀ β₁ x : ℝ} (hx : x < 0) :
    HasDerivAt (erraticPredictor β₀ β₁) (β₁ + 1 / (1 - x) ^ 2) x := by
  have hd : HasDerivAt (fun s : ℝ ↦ β₀ + β₁ * s + 1 / (1 - s)) (β₁ + 1 / (1 - x) ^ 2) x := by
    have hlin : HasDerivAt (fun s : ℝ ↦ β₀ + β₁ * s) β₁ x :=
      (((hasDerivAt_id x).const_mul β₁).const_add β₀).congr_deriv (by simp)
    have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) x :=
      ((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)).congr_deriv (by simp)
    have hinv : HasDerivAt (fun s : ℝ ↦ 1 / (1 - s)) (1 / (1 - x) ^ 2) x :=
      ((hasDerivAt_const x (1 : ℝ)).fun_div hsub (by linarith only [hx])).congr_deriv (by ring)
    exact (hlin.fun_add hinv).congr_deriv rfl
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds hx] with s hs
  rw [erraticPredictor_apply, abs_of_neg hs, show -s + 1 = 1 - s by ring]

/-- Repaired two-point stationarity equations for the erratic Logit model (`L383–384`):
any interior local maximizer `(x₁*, x₂*)` of the two-point determinant satisfies
`W(η(xᵢ*)) η'(xᵢ*) + 2 / (xᵢ* - x_{3-i}*) = 0`, where `η'(x)` varies with `x`. -/
theorem erraticLogit_isLocalMax_implies_nonlinear_wcEquation
    {β₀ β₁ x₁_star x₂_star η'₁ η'₂ : ℝ}
    (hη1 : HasDerivAt (erraticPredictor β₀ β₁) η'₁ x₁_star)
    (hη2 : HasDerivAt (erraticPredictor β₀ β₁) η'₂ x₂_star) (hx : x₁_star ≠ x₂_star)
    (hmax : IsLocalMax (fun p : ℝ × ℝ ↦
      (binaryInfoMatrix
        (fun x ↦ fisherWeight logitDensity logitCDF (erraticPredictor β₀ β₁ x))
        twoParamRegVec (balancedTwoPointDesign p.1 p.2)).det) (x₁_star, x₂_star)) :
    wcWeight logitDensity (fun s ↦ (1 - Real.exp s) / (1 + Real.exp s) * logitDensity s)
        logitCDF (fun s ↦ 1 - logitCDF s) (erraticPredictor β₀ β₁ x₁_star) * η'₁ +
        2 / (x₁_star - x₂_star) = 0 ∧
      wcWeight logitDensity (fun s ↦ (1 - Real.exp s) / (1 + Real.exp s) * logitDensity s)
        logitCDF (fun s ↦ 1 - logitCDF s) (erraticPredictor β₀ β₁ x₂_star) * η'₂ +
        2 / (x₂_star - x₁_star) = 0 :=
  isLocalMax_implies_nonlinear_wcEquation hη1 hη2 (hasDerivAt_logitCDF _)
    (hasDerivAt_logitDensity _) rfl (logitDensity_pos _) (logitCDF_pos _) (logitCDF_lt_one _)
    (hasDerivAt_logitCDF _) (hasDerivAt_logitDensity _) rfl (logitDensity_pos _)
    (logitCDF_pos _) (logitCDF_lt_one _) hx hmax

/-- Student `t` density with `k` degrees of freedom (`OptimalDesign.tex` L198). -/
noncomputable def studentTDensity (k η : ℝ) : ℝ := TauCeti.Probability.studentTPDFReal k η
theorem studentTDensity_def :
    studentTDensity = fun k η ↦ TauCeti.Probability.studentTPDFReal k η := by rfl
@[simp] theorem studentTDensity_apply (k η : ℝ) :
    studentTDensity k η = TauCeti.Probability.studentTPDFReal k η := by rfl

/-- Student `t` CDF with `k` degrees of freedom (`OptimalDesign.tex` L199). -/
noncomputable def studentTCDF (k η : ℝ) : ℝ :=
  ProbabilityTheory.cdf (TauCeti.Probability.studentTMeasure k) η
theorem studentTCDF_def : studentTCDF =
    fun k η ↦ ProbabilityTheory.cdf (TauCeti.Probability.studentTMeasure k) η := by rfl
@[simp] theorem studentTCDF_apply (k η : ℝ) :
    studentTCDF k η = ProbabilityTheory.cdf (TauCeti.Probability.studentTMeasure k) η := by rfl
theorem studentTDensity_eq {k : ℝ} (hk : 0 < k) (η : ℝ) :
    studentTDensity k η = Real.Gamma ((k + 1) / 2) / (√(k * Real.pi) * Real.Gamma (k / 2)) *
      (1 + η ^ 2 / k) ^ (-((k + 1) / 2)) :=
  TauCeti.Probability.studentTPDFReal_of_pos hk η

/-- Piecewise formula for the Student `t` CDF (`OptimalDesign.tex` L199–201, with the `η < 0`
branch repaired). -/
theorem studentTCDF_eq_piecewise {k : ℝ} (hk : 0 < k) (η : ℝ) :
    studentTCDF k η =
      if η < 0 then TauCeti.regularizedIncompleteBeta (k / 2) (1 / 2) (k / (k + η ^ 2)) / 2
      else 1 - TauCeti.regularizedIncompleteBeta (k / 2) (1 / 2) (k / (k + η ^ 2)) / 2 :=
  TauCeti.Probability.cdf_studentTMeasure_eq hk η
theorem studentTCDF_eq_of_nonneg {k η : ℝ} (hk : 0 < k) (hη : 0 ≤ η) :
    studentTCDF k η =
      1 - TauCeti.regularizedIncompleteBeta (k / 2) (1 / 2) (k / (η ^ 2 + k)) / 2 := by
  rw [studentTCDF_eq_piecewise hk, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hη),
    add_comm (η ^ 2) k]
theorem studentTFisherWeight_neg (k η : ℝ) :
    fisherWeight (studentTDensity k) (studentTCDF k) (-η) =
      fisherWeight (studentTDensity k) (studentTCDF k) η := by
  rw [fisherWeight_apply, fisherWeight_apply, studentTDensity_apply, studentTDensity_apply,
    TauCeti.Probability.studentTPDFReal_neg]
  rcases le_or_gt k 0 with hk | hk
  · simp [TauCeti.Probability.studentTPDFReal_of_nonpos hk]
  · rw [studentTCDF_apply, studentTCDF_apply, TauCeti.Probability.cdf_studentTMeasure_neg hk η]
    ring
theorem studentTFisherWeight_pos {k : ℝ} (hk : 0 < k) (η : ℝ) :
    0 < fisherWeight (studentTDensity k) (studentTCDF k) η := by
  have hprob := TauCeti.Probability.isProbabilityMeasure_studentTMeasure hk
  have hmono := TauCeti.Probability.strictMono_cdf_studentTMeasure hk
  exact fisherWeight_pos (TauCeti.Probability.studentTPDFReal_pos hk η).ne'
    ⟨lt_of_le_of_lt (ProbabilityTheory.cdf_nonneg _ _) (hmono (sub_one_lt η)),
     lt_of_lt_of_le (hmono (lt_add_one η)) (ProbabilityTheory.cdf_le_one _ _)⟩

theorem studentTCDF_strictMono {k : ℝ} (hk : 0 < k) : StrictMono (studentTCDF k) := by
  intro a b hab
  rw [studentTCDF_apply, studentTCDF_apply]
  exact TauCeti.Probability.strictMono_cdf_studentTMeasure hk hab

end ErraticAndStudentT

end Papers.arxiv_2209_13191
