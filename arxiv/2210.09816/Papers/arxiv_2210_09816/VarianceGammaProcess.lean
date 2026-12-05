module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Fausto Colantoni,
"Variance Gamma (non-local) equations", arXiv:2210.09816 (v1),
https://arxiv.org/abs/2210.09816. Original paper copyright (c) 2022 Fausto Colantoni,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import PaperLib.Probability.Distributions.VarianceGamma
public import PaperLib.Probability.MarkovProcess.PathLawFamily
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.Probability.Independence.CharacteristicFunction
public import Papers.arxiv_2210_09816.HeatBesselKernel
public import Papers.arxiv_2210_09816.SubordinatorKernel

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Symmetric and Drifted Variance Gamma Processes, Densities, and Subordinator Decompositions

This module formalizes the probabilistic representations, closed-form probability densities,
characteristic functions, and initial Dirac weak limits of the symmetric and drifted Variance
Gamma processes from Fausto Colantoni, *Variance Gamma (non-local) equations*
(`arXiv:2210.09816v1`, Section 2 lines 109–143 and Section 3.1 lines 177–185, 308–316):

1. **Symmetric Variance Gamma density and Bessel-$K$ closed form (`\label{ghVG}`, `\label{gh}`,
   `\label{densityVG}`)**: defines `vgDensity a b t x` as the Gamma-subordinated heat kernel
   integral $\int_0^\infty g(s, x) h(t, s)\,\mathrm{d}s$ for $a, b, t > 0$, proves nonnegativity,
   spatial evenness, $L^1$ normalization, the explicit Bessel-$K$ closed form on
   $\mathbb{R} \setminus \{0\}$, and $C^\infty$ smoothness away from the origin.
2. **Symmetric characteristic function (`\label{charVG}`)**: proves
   $\mathcal{F}_+[p(t, \cdot)](\xi) = \exp(-a t \ln(1 + \xi^2 / b))$ and
   $\mathrm{charFun}(\mathrm{vgLaw}(a, b, t))(\xi) = (1 + \xi^2 / b)^{-at}$.
3. **Subordinated Brownian motion and difference of Gamma subordinators
   (`\label{defVG:difGamma}`)**: proves that time-changing a PDE-scaled Brownian motion
   $B_s = \sqrt{2} W_s$ by an independent rate-$b$ Gamma subordinator $H_t$ yields marginal law
   `vgLaw a b t`, and that the difference $G_t - L_t$ of two independent rate-$\sqrt{b}$ Gamma
   subordinators has the same marginal law.
4. **Drifted Variance Gamma density, Esscher tilt, and drifted Gamma difference**: defines
   `driftedVgDensity a b θ t x` via the drifted heat kernel $g^\theta(s, x)$, proves the
   Esscher-tilt relation to `vgDensity`, computes its characteristic function
   $(1 - i\xi(\theta/b) + \xi^2/b)^{-at}$, identifies `driftedVgLaw` and `vgLaw` with
   `ProbabilityTheory.varianceGammaMeasure`, and proves equality in law with
   $G^\theta_t - L^\theta_t$ for independent Gamma subordinators of rates
   $\sqrt{\theta^2/4 + b} \mp \theta/2$.
5. **Initial Dirac weak convergence**: proves via Lévy continuity that `vgProbMeasure a b (t n)`
   and `driftedVgProbMeasure a b θ (t n)` converge weakly to $\delta_0$ as $t_n \to 0^+$.

## Main declarations

* `vgDensity`, `vgDensity_eq_besselK`, `contDiffAt_vgDensity`, `integrable_vgDensity`,
  `integral_vgDensity`, `vgLaw`, `isProbabilityMeasure_vgLaw`, `vgLaw_eq_varianceGammaMeasure`.
* `angularFourierPos_vgDensity`, `charFun_vgLaw`.
* `subordinatedProcess`, `canonicalPDEBrownian`, `canonicalVGProcess`, `canonicalVGLaw`,
  `map_subordinatedProcess_prod_eq_vgLaw`, `map_subordinatedProcess_eq_vgLaw`,
  `map_canonicalVGProcess_eq_vgLaw`, `map_sub_gammaRateSubordinator_eq_vgLaw`.
* `driftedVgDensity`, `driftedVgDensity_eq_exp_mul_vgDensity`, `integrable_driftedVgDensity`,
  `integral_driftedVgDensity`, `driftedVgLaw`, `isProbabilityMeasure_driftedVgLaw`,
  `angularFourierPos_driftedVgDensity`, `charFun_driftedVgLaw`,
  `driftedVgLaw_eq_varianceGammaMeasure`,
  `map_subordinatedDriftedProcess_prod_eq_driftedVgLaw`,
  `map_sub_driftedGammaRateSubordinator_eq_driftedVgLaw`.
* `vgProbMeasure`, `driftedVgProbMeasure`, `tendsto_vgProbMeasure_dirac`,
  `tendsto_driftedVgProbMeasure_dirac`, `witness_varianceGammaProcess`.
-/

public section

open Filter MeasureTheory Set TopologicalSpace ProbabilityTheory
open scoped ContDiff ENNReal NNReal ProbabilityTheory Real Topology

namespace Papers.arxiv_2210_09816

/-! ### 1. Symmetric Variance Gamma Density and Bessel-$K$ Closed Form -/

section SymmetricVGDensity

/-- Probability density function of the symmetric Variance Gamma process at time $t > 0$ with
Gamma shape rate $a > 0$ and decay rate $b > 0$, defined by subordination
$p(t, x) = \int_0^\infty g(s, x) h(t, s)\,\mathrm{d}s$ for $a, b, t > 0$ and $0$ otherwise. -/
@[expose] noncomputable def vgDensity (a b t x : ℝ) : ℝ :=
  if 0 < a ∧ 0 < b ∧ 0 < t then
    ∫ s in Ioi (0 : ℝ), heatKernelPDE s x * gammaSubordinatorDensity a b t s
  else 0

theorem vgDensity_def (a b t x : ℝ) :
    vgDensity a b t x =
      if 0 < a ∧ 0 < b ∧ 0 < t then
        ∫ s in Ioi (0 : ℝ), heatKernelPDE s x * gammaSubordinatorDensity a b t s
      else 0 := rfl

@[simp, grind =]
theorem vgDensity_of_pos {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (x : ℝ) :
    vgDensity a b t x =
      ∫ s in Ioi (0 : ℝ), heatKernelPDE s x * gammaSubordinatorDensity a b t s :=
  ite_eq_left ⟨ha, hb, ht⟩

@[simp, grind =]
theorem vgDensity_of_not_pos {a b t : ℝ} (h : ¬ (0 < a ∧ 0 < b ∧ 0 < t)) (x : ℝ) :
    vgDensity a b t x = 0 := ite_eq_right h

/-- Nonnegativity of `vgDensity a b t x` for all parameters and spatial points. -/
theorem vgDensity_nonneg (a b t x : ℝ) : 0 ≤ vgDensity a b t x := by
  rw [vgDensity_def]; split_ifs with h
  · exact setIntegral_nonneg measurableSet_Ioi fun s _ ↦
      mul_nonneg (heatKernelPDE_nonneg s x) (gammaSubordinatorDensity_nonneg a b t s)
  · exact le_rfl

/-- Spatial evenness $p(t, -x) = p(t, x)$ of the symmetric Variance Gamma density. -/
@[simp, grind =]
theorem vgDensity_neg_right (a b t x : ℝ) : vgDensity a b t (-x) = vgDensity a b t x := by
  simp only [vgDensity_def, heatKernelPDE_neg_right]

private lemma measurable_uncurry_heatKernel_mul_gammaSubordinatorDensity (a b t : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ heatKernelPDE p.1 p.2 * gammaSubordinatorDensity a b t p.1) :=
  measurable_uncurry_heatKernelPDE.mul
    ((measurable_gammaSubordinatorDensity a b t).comp measurable_fst)

/-- Spatial measurability of `vgDensity a b t` for all parameters `a, b, t : ℝ`. -/
@[fun_prop]
theorem measurable_vgDensity (a b t : ℝ) : Measurable (vgDensity a b t) := by
  by_cases h : 0 < a ∧ 0 < b ∧ 0 < t
  · rw [show vgDensity a b t = fun x : ℝ ↦
        ∫ s in Ioi (0 : ℝ), heatKernelPDE s x * gammaSubordinatorDensity a b t s from
      funext (vgDensity_of_pos h.1 h.2.1 h.2.2)]
    exact StronglyMeasurable.measurable
      ((measurable_uncurry_heatKernel_mul_gammaSubordinatorDensity a b t).stronglyMeasurable
        |>.integral_prod_left)
  · rw [show vgDensity a b t = fun _ : ℝ ↦ 0 from funext (vgDensity_of_not_pos h)]
    exact measurable_const

private lemma lintegral_kernel_mul_gammaSubordinatorDensity {K : ℝ → ℝ → ℝ}
    (hKm : Measurable (Function.uncurry K)) (hK_nn : ∀ s x, 0 ≤ K s x)
    (hK_int : ∀ {s}, 0 < s → Integrable (K s)) (hK_one : ∀ {s}, 0 < s → ∫ x, K s x = 1)
    (hK_meas : ∀ s, Measurable (K s)) {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    ∫⁻ x : ℝ, ∫⁻ s in Ioi (0 : ℝ),
      ENNReal.ofReal (K s x * gammaSubordinatorDensity a b t s) = 1 := by
  let F : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (K p.2 p.1 * gammaSubordinatorDensity a b t p.2)
  have hFm : Measurable F := ENNReal.measurable_ofReal.comp
    ((hKm.comp measurable_swap).mul
      ((measurable_gammaSubordinatorDensity a b t).comp measurable_snd))
  rw [← lintegral_prod F hFm.aemeasurable, lintegral_prod_symm F hFm.aemeasurable]
  have hinner : ∀ s : ℝ, 0 < s →
      ∫⁻ x : ℝ, F (x, s) = ENNReal.ofReal (gammaSubordinatorDensity a b t s) := fun s hs ↦ by
    have hnn : ∀ x : ℝ, F (x, s) =
        ENNReal.ofReal (gammaSubordinatorDensity a b t s) * ENNReal.ofReal (K s x) := fun x ↦ by
      dsimp [F]; rw [mul_comm, ENNReal.ofReal_mul (gammaSubordinatorDensity_nonneg a b t s)]
    simp_rw [hnn]
    rw [lintegral_const_mul _ (f := fun x : ℝ ↦ ENNReal.ofReal (K s x))
        (ENNReal.measurable_ofReal.comp (hK_meas s)),
      ← ofReal_integral_eq_lintegral_ofReal (hK_int hs) (ae_of_all _ (hK_nn s)),
      hK_one hs, ENNReal.ofReal_one, mul_one]
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner]
  have hint_g := integrableOn_exp_neg_mul_gammaSubordinatorDensity ha hb ht le_rfl
  have hval_g := integral_exp_neg_mul_gammaSubordinatorDensity_eq_exp ha hb ht le_rfl
  simp only [neg_zero, zero_mul, Real.exp_zero, one_mul, zero_div, add_zero, Real.log_one,
    mul_zero] at hint_g hval_g
  rw [← ofReal_integral_eq_lintegral_ofReal hint_g
    (ae_of_all _ (gammaSubordinatorDensity_nonneg a b t)), hval_g, ENNReal.ofReal_one]

private lemma integrable_uncurry_kernel_mul_gammaSubordinatorDensity {K : ℝ → ℝ → ℝ}
    (hKm : Measurable (Function.uncurry K)) (hK_nn : ∀ s x, 0 ≤ K s x)
    (hK_int : ∀ {s}, 0 < s → Integrable (K s)) (hK_one : ∀ {s}, 0 < s → ∫ x, K s x = 1)
    (hK_meas : ∀ s, Measurable (K s)) {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    Integrable (fun p : ℝ × ℝ ↦ K p.2 p.1 * gammaSubordinatorDensity a b t p.2)
      (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have hm : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ K p.2 p.1 * gammaSubordinatorDensity a b t p.2)
      (volume.prod (volume.restrict (Ioi (0 : ℝ)))) :=
    ((hKm.comp measurable_swap).mul
      ((measurable_gammaSubordinatorDensity a b t).comp measurable_snd)).aestronglyMeasurable
  refine ⟨hm, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod _ hm.eNorm]
  have heq : ∫⁻ x : ℝ, ∫⁻ s in Ioi (0 : ℝ),
        ‖K s x * gammaSubordinatorDensity a b t s‖ₑ =
      ∫⁻ x : ℝ, ∫⁻ s in Ioi (0 : ℝ),
        ENNReal.ofReal (K s x * gammaSubordinatorDensity a b t s) :=
    lintegral_congr fun x ↦ setLIntegral_congr_fun measurableSet_Ioi fun s _ ↦
      Real.eNorm_eq_ofReal (mul_nonneg (hK_nn s x) (gammaSubordinatorDensity_nonneg a b t s))
  rw [heq, lintegral_kernel_mul_gammaSubordinatorDensity hKm hK_nn hK_int hK_one hK_meas ha hb ht]
  exact ENNReal.one_lt_top

/-- Integrability of `vgDensity a b t` on `ℝ` for `a, b, t > 0`. -/
theorem integrable_vgDensity {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    Integrable (vgDensity a b t) volume := by
  refine ⟨(measurable_vgDensity a b t).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hle : ∫⁻ x : ℝ, ‖vgDensity a b t x‖ₑ ≤
      ∫⁻ x : ℝ, ∫⁻ s in Ioi (0 : ℝ),
        ENNReal.ofReal (heatKernelPDE s x * gammaSubordinatorDensity a b t s) := by
    refine lintegral_mono fun x ↦ ?_
    rw [vgDensity_of_pos ha hb ht x]
    refine (eNorm_integral_le_lintegral_eNorm _).trans_eq ?_
    refine setLIntegral_congr_fun measurableSet_Ioi fun s _ ↦ Real.eNorm_eq_ofReal
      (mul_nonneg (heatKernelPDE_nonneg s x) (gammaSubordinatorDensity_nonneg a b t s))
  exact hle.trans_lt (by rw [lintegral_kernel_mul_gammaSubordinatorDensity
    measurable_uncurry_heatKernelPDE heatKernelPDE_nonneg integrable_heatKernelPDE
    integral_heatKernelPDE measurable_heatKernelPDE ha hb ht]; simp)

/-- Total probability normalization $\int_{-\infty}^\infty p(t, x)\,\mathrm{d}x = 1$ for
`a, b, t > 0`. -/
theorem integral_vgDensity {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    ∫ x : ℝ, vgDensity a b t x = 1 := by
  have hprod := integrable_uncurry_kernel_mul_gammaSubordinatorDensity
    measurable_uncurry_heatKernelPDE heatKernelPDE_nonneg integrable_heatKernelPDE
    integral_heatKernelPDE measurable_heatKernelPDE ha hb ht
  have heq : ∫ x : ℝ, vgDensity a b t x =
      ∫ x : ℝ, ∫ s in Ioi (0 : ℝ), heatKernelPDE s x * gammaSubordinatorDensity a b t s :=
    integral_congr_ae (ae_of_all _ (vgDensity_of_pos ha hb ht))
  rw [heq, ← integral_prod _ hprod, integral_prod_symm _ hprod]
  have hinner : ∫ s in Ioi (0 : ℝ),
      ∫ x : ℝ, heatKernelPDE s x * gammaSubordinatorDensity a b t s =
      ∫ s in Ioi (0 : ℝ), gammaSubordinatorDensity a b t s := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    rw [integral_mul_const, integral_heatKernelPDE hs, one_mul]
  rw [hinner]
  simpa using integral_exp_neg_mul_gammaSubordinatorDensity_eq_exp ha hb ht le_rfl

/-- Probability law on `ℝ` with Lebesgue density `vgDensity a b t`. -/
@[expose] noncomputable def vgLaw (a b t : ℝ) : Measure ℝ :=
  volume.withDensity (fun x : ℝ ↦ ENNReal.ofReal (vgDensity a b t x))

theorem vgLaw_def (a b t : ℝ) :
    vgLaw a b t = volume.withDensity (fun x : ℝ ↦ ENNReal.ofReal (vgDensity a b t x)) := rfl

/-- For `a, b, t > 0`, `vgLaw a b t` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_vgLaw {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    IsProbabilityMeasure (vgLaw a b t) := by
  refine ⟨?_⟩
  rw [vgLaw_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_vgDensity ha hb ht)
      (ae_of_all _ (vgDensity_nonneg a b t)),
    integral_vgDensity ha hb ht, ENNReal.ofReal_one]

private lemma heatKernel_mul_gammaSubordinatorDensity_eq_rpow {a b t s x : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hs : 0 < s) :
    heatKernelPDE s x * gammaSubordinatorDensity a b t s =
      (b ^ (a * t) / (2 * Real.sqrt Real.pi) / Real.Gamma (a * t)) *
        (s ^ ((a * t - 1 / 2) - 1) * Real.exp (-b * s ^ (1 : ℝ) - (x ^ 2 / 4) * s ^ (-1 : ℝ))) := by
  rw [heatKernelPDE_of_pos hs x, gammaSubordinatorDensity_of_pos ha hb ht hs]
  have hsqrt : Real.sqrt (4 * Real.pi * s) = 2 * Real.sqrt Real.pi * s ^ (1 / 2 : ℝ) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two],
      Real.sqrt_eq_rpow s]
  have hspow : (s ^ (1 / 2 : ℝ))⁻¹ * s ^ (a * t - 1) = s ^ ((a * t - 1 / 2) - 1) := by
    rw [← Real.rpow_neg hs.le, ← Real.rpow_add hs]; congr 1; ring
  have hexp : Real.exp (-x ^ 2 / (4 * s)) * Real.exp (-b * s) =
      Real.exp (-b * s ^ (1 : ℝ) - (x ^ 2 / 4) * s ^ (-1 : ℝ)) := by
    rw [← Real.exp_add, Real.rpow_one, Real.rpow_neg_one]; congr 1; field_simp [hs.ne']; ring
  rw [hsqrt]
  calc Real.exp (-x ^ 2 / (4 * s)) / (2 * Real.sqrt Real.pi * s ^ (1 / 2 : ℝ)) *
        (b ^ (a * t) / Real.Gamma (a * t) * s ^ (a * t - 1) * Real.exp (-b * s))
      = (b ^ (a * t) / (2 * Real.sqrt Real.pi) / Real.Gamma (a * t)) *
          ((s ^ (1 / 2 : ℝ))⁻¹ * s ^ (a * t - 1)) *
          (Real.exp (-x ^ 2 / (4 * s)) * Real.exp (-b * s)) := by ring
    _ = _ := by rw [hspow, hexp, mul_assoc]

/-- **Closed-form modified Bessel-$K$ representation of the symmetric Variance Gamma density**:
for `a, b, t > 0` and `x ≠ 0`,
$p(t, x) = \frac{b^{at}}{\sqrt{\pi}\,\Gamma(at)}
  \left(\frac{1}{2\sqrt{b}}\right)^{at - 1/2} |x|^{at - 1/2} K_{at - 1/2}(|x|\sqrt{b})$. -/
theorem vgDensity_eq_besselK {a b t x : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hx : x ≠ 0) :
    vgDensity a b t x =
      b ^ (a * t) / Real.sqrt Real.pi / Real.Gamma (a * t) *
        (1 / (2 * Real.sqrt b)) ^ (a * t - 1 / 2) *
        scaledAbsBesselK (a * t - 1 / 2) b x := by
  have hx_abs : 0 < |x| := abs_pos.mpr hx
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have hx2 : 0 < x ^ 2 / 4 := div_pos (sq_pos_of_ne_zero hx) (by norm_num)
  rw [vgDensity_of_pos ha hb ht x,
    setIntegral_congr_fun measurableSet_Ioi
      (fun s hs ↦ heatKernel_mul_gammaSubordinatorDensity_eq_rpow ha hb ht hs),
    integral_const_mul,
    integral_rpow_mul_exp_neg_rpow_sub_rpow (a * t - 1 / 2) one_pos hx2 hb,
    scaledAbsBesselK_def]
  have harg : 2 * Real.sqrt (x ^ 2 / 4 * b) = |x| * Real.sqrt b := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_div (sq_nonneg x), Real.sqrt_sq_eq_abs,
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
    ring
  have hsq : x ^ 2 / 4 / b = (|x| / (2 * Real.sqrt b)) ^ 2 := by
    rw [div_pow, sq_abs, mul_pow, Real.sq_sqrt hb.le]; ring
  have hpow : (x ^ 2 / 4 / b) ^ ((a * t - 1 / 2) / (2 * 1)) =
      (1 / (2 * Real.sqrt b)) ^ (a * t - 1 / 2) * |x| ^ (a * t - 1 / 2) := by
    rw [hsq, ← Real.rpow_natCast (|x| / (2 * Real.sqrt b)),
      ← Real.rpow_mul (by positivity),
      show ((2 : ℕ) : ℝ) * ((a * t - 1 / 2) / (2 * 1)) = a * t - 1 / 2 by ring,
      show |x| / (2 * Real.sqrt b) = (1 / (2 * Real.sqrt b)) * |x| by ring,
      Real.mul_rpow (by positivity) hx_abs.le]
  rw [div_one, div_one, harg, hpow]
  ring

/-- Smoothness $C^\infty$ of `vgDensity a b t` away from the origin `x ≠ 0` when `a, b, t > 0`. -/
theorem contDiffAt_vgDensity {a b t x : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (vgDensity a b t) x := by
  let C : ℝ := b ^ (a * t) / Real.sqrt Real.pi / Real.Gamma (a * t) *
    (1 / (2 * Real.sqrt b)) ^ (a * t - 1 / 2)
  have hev : vgDensity a b t =ᶠ[𝓝 x] fun y : ℝ ↦ C * scaledAbsBesselK (a * t - 1 / 2) b y := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact vgDensity_eq_besselK ha hb ht hy
  exact (contDiffAt_const.mul
    (contDiffAt_scaledAbsBesselK (a * t - 1 / 2) hb hx)).congr_of_eventuallyEq hev

end SymmetricVGDensity

/-! ### 2. Characteristic Function of the Symmetric Variance Gamma Process -/

section SymmetricVGCharFun

private lemma charFun_withDensity_eq_angularFourierPos {f : ℝ → ℝ}
    (hf_nn : ∀ x, 0 ≤ f x) (hf_meas : Measurable f) (ξ : ℝ) :
    charFun (volume.withDensity (fun x : ℝ ↦ ENNReal.ofReal (f x))) ξ =
      MeasureTheory.angularFourierPos (fun x : ℝ ↦ (f x : ℂ)) ξ := by
  rw [charFun_apply_real,
    show (fun x : ℝ ↦ ENNReal.ofReal (f x)) = ENNReal.ofReal ∘ f from rfl,
    integral_withDensity_eq_integral_toReal_smul (ENNReal.measurable_ofReal.comp hf_meas)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    MeasureTheory.angularFourierPos_def]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [ENNReal.toReal_ofReal (hf_nn x), Complex.real_smul, mul_comm]
  congr 2; ring

/-- Forward-phase angular Fourier transform of `vgDensity a b t` for `a, b, t > 0`:
$\int_{-\infty}^\infty e^{i\xi x} p(t, x)\,\mathrm{d}x = \exp(-a t \ln(1 + \xi^2 / b))$. -/
theorem angularFourierPos_vgDensity {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (ξ : ℝ) :
    MeasureTheory.angularFourierPos (fun x : ℝ ↦ (vgDensity a b t x : ℂ)) ξ =
      Complex.exp (-(a * t : ℂ) * (Real.log (1 + ξ ^ 2 / b) : ℂ)) := by
  let F : ℝ × ℝ → ℂ := fun p ↦
    Complex.exp (Complex.I * (ξ : ℂ) * (p.1 : ℂ)) *
      ((heatKernelPDE p.2 p.1 * gammaSubordinatorDensity a b t p.2 : ℝ) : ℂ)
  have hF_int : Integrable F (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hdom := integrable_uncurry_kernel_mul_gammaSubordinatorDensity
      measurable_uncurry_heatKernelPDE heatKernelPDE_nonneg integrable_heatKernelPDE
      integral_heatKernelPDE measurable_heatKernelPDE ha hb ht
    refine hdom.norm.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hdom.aestronglyMeasurable))
      (ae_of_all _ fun p ↦ ?_)
    dsimp [F]
    rw [norm_mul, show Complex.I * (ξ : ℂ) * (p.1 : ℂ) = ((ξ * p.1 : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs]
  rw [MeasureTheory.angularFourierPos_def]
  have hlhs : (∫ x : ℝ, Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) * (vgDensity a b t x : ℂ)) =
      ∫ x : ℝ, ∫ s in Ioi (0 : ℝ), F (x, s) :=
    integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp [F]; rw [vgDensity_of_pos ha hb ht x, ← integral_complex_ofReal, ← integral_const_mul])
  rw [hlhs, ← integral_prod F hF_int, integral_prod_symm F hF_int]
  have hrhs : (∫ s in Ioi (0 : ℝ), ∫ x : ℝ, F (x, s)) =
      ∫ s in Ioi (0 : ℝ),
        ((Real.exp (-(ξ ^ 2) * s) * gammaSubordinatorDensity a b t s : ℝ) : ℂ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    have hsplit : (fun x : ℝ ↦ F (x, s)) = fun x : ℝ ↦
        (Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) * (heatKernelPDE s x : ℂ)) *
          (gammaSubordinatorDensity a b t s : ℂ) := by
      ext x; dsimp [F]; rw [Complex.ofReal_mul]; ring
    rw [hsplit, integral_mul_const, ← MeasureTheory.angularFourierPos_def,
      angularFourierPos_heatKernelPDE hs ξ, Complex.ofReal_mul, Complex.ofReal_exp]
    congr 2; push_cast; ring
  rw [hrhs, integral_complex_ofReal,
    integral_exp_neg_mul_gammaSubordinatorDensity_eq_exp ha hb ht (sq_nonneg ξ),
    Complex.ofReal_exp]
  congr 1; push_cast; ring

/-- Characteristic function of the symmetric Variance Gamma distribution `vgLaw a b t` for
`a, b, t > 0`: $\mathrm{charFun}(\mathrm{vgLaw}(a, b, t))(\xi) = (1 + \xi^2 / b)^{-at}$. -/
theorem charFun_vgLaw {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (ξ : ℝ) :
    charFun (vgLaw a b t) ξ = (1 + (ξ : ℂ) ^ 2 / b) ^ (-(a * t : ℂ)) := by
  rw [vgLaw_def, charFun_withDensity_eq_angularFourierPos (vgDensity_nonneg a b t)
      (measurable_vgDensity a b t) ξ,
    angularFourierPos_vgDensity ha hb ht ξ,
    cexp_neg_mul_log_one_add_sq_div_eq_cpow hb a t ξ]

end SymmetricVGCharFun

/-! ### 3. Subordinated Brownian Motion and Difference of Gamma Subordinators -/

section SubordinatedBrownianAndGammaDiff

/-- Time-change (subordination) $X_t(\omega_1, \omega_2) = B_{\max(H_t(\omega_2), 0)}(\omega_1)$
of a continuous-time process $B$ by a nonnegative real-valued clock $H$. -/
@[expose] noncomputable def subordinatedProcess {Ω₁ Ω₂ : Type*}
    (B : ℝ≥0 → Ω₁ → ℝ) (H : ℝ → Ω₂ → ℝ) (t : ℝ) (w : Ω₁ × Ω₂) : ℝ :=
  B (Real.toNNReal (H t w.2)) w.1

theorem subordinatedProcess_def {Ω₁ Ω₂ : Type*}
    (B : ℝ≥0 → Ω₁ → ℝ) (H : ℝ → Ω₂ → ℝ) (t : ℝ) (w : Ω₁ × Ω₂) :
    subordinatedProcess B H t w = B (Real.toNNReal (H t w.2)) w.1 := rfl

@[simp, grind =]
theorem subordinatedProcess_apply {Ω₁ Ω₂ : Type*}
    (B : ℝ≥0 → Ω₁ → ℝ) (H : ℝ → Ω₂ → ℝ) (t : ℝ) (w : Ω₁ × Ω₂) :
    subordinatedProcess B H t w = B (Real.toNNReal (H t w.2)) w.1 := rfl

/-- Canonical PDE-scaled Brownian motion $B_s(\omega) = \sqrt{2}\,\omega(s)$ on Wiener space
$C(\mathbb{R}_{\ge 0}, \mathbb{R})$ (variance $2s$ at time $s$). -/
@[expose] noncomputable def canonicalPDEBrownian (s : ℝ≥0) (w : C(ℝ≥0, ℝ)) : ℝ :=
  Real.sqrt 2 * w s

theorem canonicalPDEBrownian_def (s : ℝ≥0) (w : C(ℝ≥0, ℝ)) :
    canonicalPDEBrownian s w = Real.sqrt 2 * w s := rfl

@[simp, grind =]
theorem canonicalPDEBrownian_apply (s : ℝ≥0) (w : C(ℝ≥0, ℝ)) :
    canonicalPDEBrownian s w = Real.sqrt 2 * w s := rfl

/-- Canonical symmetric Variance Gamma process $X = B \circ H$ on the product Wiener–Gamma
probability space $C(\mathbb{R}_{\ge 0}, \mathbb{R}) \times \mathcal{M}(\mathbb{R}^2)$. -/
@[expose] noncomputable def canonicalVGProcess (a b t : ℝ) (w : C(ℝ≥0, ℝ) × Measure (ℝ × ℝ)) : ℝ :=
  subordinatedProcess canonicalPDEBrownian (gammaRateSubordinator a b) t w

theorem canonicalVGProcess_def (a b t : ℝ) (w : C(ℝ≥0, ℝ) × Measure (ℝ × ℝ)) :
    canonicalVGProcess a b t w =
      subordinatedProcess canonicalPDEBrownian (gammaRateSubordinator a b) t w := rfl

/-- Canonical product probability measure governing `canonicalVGProcess a b`. -/
@[expose] noncomputable def canonicalVGLaw (a b : ℝ) : Measure (C(ℝ≥0, ℝ) × Measure (ℝ × ℝ)) :=
  canonicalWienerMeasure.prod (gammaRateSubordinatorLaw a b)

theorem canonicalVGLaw_def (a b : ℝ) :
    canonicalVGLaw a b = canonicalWienerMeasure.prod (gammaRateSubordinatorLaw a b) := rfl

instance instIsProbabilityMeasureCanonicalVGLaw (a b : ℝ) :
    IsProbabilityMeasure (canonicalVGLaw a b) := by
  rw [canonicalVGLaw_def]; infer_instance

private lemma charFun_gaussianReal_zero_mul_sqrt_two (s : ℝ≥0) (ξ : ℝ) :
    charFun (gaussianReal 0 s) (ξ * Real.sqrt 2) = Complex.exp (-(s : ℂ) * (ξ : ℂ) ^ 2) := by
  rw [charFun_gaussianReal]
  congr 1
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt zero_le_two]; norm_num
  push_cast
  calc (ξ : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) * 0 * Complex.I -
        (s : ℂ) * ((ξ : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 / 2
      = -(s : ℂ) * (ξ : ℂ) ^ 2 * (((Real.sqrt 2 : ℝ) : ℂ) ^ 2 / 2) := by ring
    _ = -(s : ℂ) * (ξ : ℂ) ^ 2 := by rw [hsq]; norm_num

private lemma integral_cexp_neg_toNNReal_mul_sq_eq_charFun_vgLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {H_t : Ω → ℝ} (hH_meas : Measurable H_t)
    {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t)
    (hH : HasLaw H_t (gammaMeasure (a * t) b) P) (ξ : ℝ) :
    ∫ w : Ω, Complex.exp (-((Real.toNNReal (H_t w) : ℝ) : ℂ) * (ξ : ℂ) ^ 2) ∂P =
      charFun (vgLaw a b t) ξ := by
  rw [← integral_map hH_meas.aemeasurable
    (f := fun y : ℝ ↦ Complex.exp (-((Real.toNNReal y : ℝ) : ℂ) * (ξ : ℂ) ^ 2)) (by fun_prop),
    hH.map_eq, TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi (mul_pos ha ht) hb]
  have hcongr : ∫ y in Ioi (0 : ℝ),
      (b ^ (a * t) / Real.Gamma (a * t) * y ^ (a * t - 1) * Real.exp (-(b * y))) •
        Complex.exp (-((Real.toNNReal y : ℝ) : ℂ) * (ξ : ℂ) ^ 2) =
      ∫ y in Ioi (0 : ℝ),
        ((Real.exp (-(ξ ^ 2) * y) * gammaSubordinatorDensity a b t y : ℝ) : ℂ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
    rw [Complex.real_smul, Real.coe_toNNReal y hy.le, ← neg_mul b y,
      ← gammaSubordinatorDensity_of_pos ha hb ht hy, Complex.ofReal_mul, Complex.ofReal_exp,
      mul_comm]
    congr 2; push_cast; ring
  rw [hcongr, integral_complex_ofReal,
    integral_exp_neg_mul_gammaSubordinatorDensity_eq_exp ha hb ht (sq_nonneg ξ),
    charFun_vgLaw ha hb ht ξ, ← cexp_neg_mul_log_one_add_sq_div_eq_cpow hb a t ξ,
    Complex.ofReal_exp]
  congr 1; push_cast; ring

/-- **Subordinated Brownian motion representation on a product space**: for any jointly
measurable standard Brownian motion $W$ (`IsPreBrownianReal W P₁`) and independent Gamma
subordinator $H_t \sim \mathrm{Gamma}(a t, b)$ under $P_2$, the time-changed PDE-scaled Brownian
motion $X_t = \sqrt{2} W_{H_t}$ has marginal law `vgLaw a b t` under $P_1 \otimes P_2$. -/
theorem map_subordinatedProcess_prod_eq_vgLaw {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁] {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    {W : ℝ≥0 → Ω₁ → ℝ} (hW_meas : Measurable (Function.uncurry W)) (hW : IsPreBrownianReal W P₁)
    {H : ℝ → Ω₂ → ℝ} {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t)
    (hH_meas : Measurable (H t)) (hH : HasLaw (H t) (gammaMeasure (a * t) b) P₂) :
    (P₁.prod P₂).map (subordinatedProcess (fun s w₁ ↦ Real.sqrt 2 * W s w₁) H t) =
      vgLaw a b t := by
  have : IsProbabilityMeasure (vgLaw a b t) := isProbabilityMeasure_vgLaw ha hb ht
  refine Measure.ext_of_charFun (funext fun ξ ↦ ?_)
  let X : Ω₁ × Ω₂ → ℝ := fun w ↦ Real.sqrt 2 * W (Real.toNNReal (H t w.2)) w.1
  have hX_meas : Measurable X :=
    measurable_const.mul (hW_meas.comp ((hH_meas.comp measurable_snd).real_toNNReal.prodMk
      measurable_fst))
  let F : Ω₁ × Ω₂ → ℂ := fun w ↦ Complex.exp ((ξ : ℂ) * (X w : ℂ) * Complex.I)
  have hF_int : Integrable F (P₁.prod P₂) :=
    Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop : Measurable F)) 1
      (ae_of_all _ fun w ↦ by
        simpa [F, mul_assoc, mul_comm, mul_left_comm] using
          (Complex.norm_exp_ofReal_mul_I (ξ * X w)).le)
  rw [show subordinatedProcess (fun s w₁ ↦ Real.sqrt 2 * W s w₁) H t = X from rfl,
    charFun_apply_real, integral_map hX_meas.aemeasurable (by fun_prop),
    integral_prod_symm F hF_int]
  have hinner : ∀ w₂ : Ω₂, (∫ w₁ : Ω₁, F (w₁, w₂) ∂P₁) =
      Complex.exp (-((Real.toNNReal (H t w₂) : ℝ) : ℂ) * (ξ : ℂ) ^ 2) := fun w₂ ↦ by
    let s : ℝ≥0 := Real.toNNReal (H t w₂)
    have hWs_meas : Measurable (W s) := hW_meas.comp (measurable_const.prodMk measurable_id)
    have hmap : ∫ w₁ : Ω₁, F (w₁, w₂) ∂P₁ = charFun (P₁.map (W s)) (ξ * Real.sqrt 2) := by
      rw [charFun_apply_real, integral_map hWs_meas.aemeasurable (by fun_prop)]
      refine integral_congr_ae (ae_of_all _ fun w₁ ↦ ?_)
      dsimp [F, X, s]; push_cast; ring
    rw [hmap, (hW.hasLaw_eval s).map_eq, charFun_gaussianReal_zero_mul_sqrt_two s ξ]
  simp_rw [hinner]
  exact integral_cexp_neg_toNNReal_mul_sq_eq_charFun_vgLaw hH_meas ha hb ht hH ξ

/-- **Subordinated Brownian motion representation on a single probability space**: if $W$ is a
jointly measurable, sample-continuous standard Brownian motion and $H_t \sim \mathrm{Gamma}(a t, b)$
is independent of $W$ under $P$, then $X_t = \sqrt{2} W_{H_t}$ has law `vgLaw a b t`. -/
theorem map_subordinatedProcess_eq_vgLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW_meas : Measurable (Function.uncurry W)) (hW : IsPreBrownianReal W P)
    (hW_cont : ∀ w, Continuous (W · w))
    {H_t : Ω → ℝ} {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t)
    (hH_meas : Measurable H_t) (hH : HasLaw H_t (gammaMeasure (a * t) b) P)
    (hindep : IndepFun (fun w (s : ℝ≥0) ↦ W s w) H_t P) :
    P.map (fun w : Ω ↦ Real.sqrt 2 * W (Real.toNNReal (H_t w)) w) = vgLaw a b t := by
  have : IsProbabilityMeasure (vgLaw a b t) := isProbabilityMeasure_vgLaw ha hb ht
  refine Measure.ext_of_charFun (funext fun ξ ↦ ?_)
  let T : Ω → ℝ≥0 := fun w ↦ Real.toNNReal (H_t w)
  have hT_meas : Measurable T := hH_meas.real_toNNReal
  let X : Ω → ℝ := fun w ↦ Real.sqrt 2 * W (T w) w
  have hX_meas : Measurable X :=
    measurable_const.mul (hW_meas.comp (hT_meas.prodMk measurable_id))
  let tnk : ℕ → ℕ → ℝ≥0 := fun n k ↦ ⟨(k : ℝ) / 2 ^ n, by positivity⟩
  let Kn : ℕ → Ω → ℕ := fun n w ↦ ⌊(T w : ℝ) * 2 ^ n⌋₊
  have hKn_meas : ∀ n : ℕ, Measurable (Kn n) := fun n ↦
    (Monotone.measurable fun _ _ h ↦ Nat.floor_mono h).comp
      (hT_meas.coe_nnreal_real.mul measurable_const)
  have htnk_meas : ∀ n : ℕ, Measurable (fun w : Ω ↦ tnk n (Kn n w)) := fun n ↦
    (measurable_from_nat (f := tnk n)).comp (hKn_meas n)
  let Xn : ℕ → Ω → ℝ := fun n w ↦ Real.sqrt 2 * W (tnk n (Kn n w)) w
  have hXn_meas : ∀ n : ℕ, Measurable (Xn n) := fun n ↦
    measurable_const.mul (hW_meas.comp ((htnk_meas n).prodMk measurable_id))
  have hnorm1 : ∀ y : ℝ, ‖Complex.exp ((ξ : ℂ) * (y : ℂ) * Complex.I)‖ = 1 := fun y ↦ by
    rw [show (ξ : ℂ) * (y : ℂ) * Complex.I = ((ξ * y : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hnorm2 : ∀ r : ℝ≥0, ‖Complex.exp (-((r : ℝ) : ℂ) * (ξ : ℂ) ^ 2)‖ ≤ 1 := fun r ↦ by
    rw [Complex.norm_exp]
    have hre : (-((r : ℝ) : ℂ) * (ξ : ℂ) ^ 2).re = -(r : ℝ) * ξ ^ 2 := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hre]; exact Real.exp_le_one_iff.mpr (by nlinarith [r.coe_nonneg, sq_nonneg ξ])
  have htnk_tendsto : ∀ w : Ω, Tendsto (fun n ↦ tnk n (Kn n w)) atTop (𝓝 (T w)) := by
    intro w
    rw [← NNReal.tendsto_coe]
    have h0 : ∀ n : ℕ, 0 ≤ (T w : ℝ) - (tnk n (Kn n w) : ℝ) := fun n ↦
      sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr (Nat.floor_le (by positivity)))
    have h1 : ∀ n : ℕ, (T w : ℝ) - (tnk n (Kn n w) : ℝ) ≤ (1 / 2 : ℝ) ^ n := fun n ↦ by
      have hlt : (T w : ℝ) * 2 ^ n < (⌊(T w : ℝ) * 2 ^ n⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      change (T w : ℝ) - (⌊(T w : ℝ) * 2 ^ n⌋₊ : ℝ) / 2 ^ n ≤ (1 / 2 : ℝ) ^ n
      rw [one_div, inv_pow, sub_le_iff_le_add, ← sub_le_iff_le_add',
        le_div_iff₀ (by positivity), sub_mul, inv_mul_cancel₀ (by positivity)]
      linarith
    have hlim := squeeze_zero h0 h1
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    rw [show (fun n ↦ (tnk n (Kn n w) : ℝ)) =
        fun n ↦ (T w : ℝ) - ((T w : ℝ) - (tnk n (Kn n w) : ℝ)) from by ext n; ring]
    simpa only [sub_zero] using (tendsto_const_nhds (x := (T w : ℝ))).sub hlim
  have hXn_tendsto : ∀ w : Ω, Tendsto (fun n ↦ Xn n w) atTop (𝓝 (X w)) := fun w ↦
    tendsto_const_nhds.mul (((hW_cont w).tendsto (T w)).comp (htnk_tendsto w))
  have hcf_n : ∀ n : ℕ,
      ∫ w : Ω, Complex.exp ((ξ : ℂ) * (Xn n w : ℂ) * Complex.I) ∂P =
        ∫ w : Ω, Complex.exp (-((tnk n (Kn n w) : ℝ) : ℂ) * (ξ : ℂ) ^ 2) ∂P := by
    intro n
    let A : ℕ → Set Ω := fun k ↦ {w : Ω | Kn n w = k}
    have hA_meas : ∀ k : ℕ, MeasurableSet (A k) := fun k ↦ (hKn_meas n) (measurableSet_singleton k)
    have hA_disj : Pairwise fun i j ↦ Disjoint (A i) (A j) := fun i j hij ↦
      Set.disjoint_left.mpr fun w hi hj ↦ hij ((hi : Kn n w = i).symm.trans (hj : Kn n w = j))
    have hA_union : (⋃ k : ℕ, A k) = univ :=
      Set.eq_univ_of_forall fun w ↦ Set.mem_iUnion.mpr ⟨Kn n w, rfl⟩
    let F1 : Ω → ℂ := fun w ↦ Complex.exp ((ξ : ℂ) * (Xn n w : ℂ) * Complex.I)
    let F2 : Ω → ℂ := fun w ↦ Complex.exp (-((tnk n (Kn n w) : ℝ) : ℂ) * (ξ : ℂ) ^ 2)
    have hF1_int : Integrable F1 P :=
      Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop : Measurable F1)) 1
        (ae_of_all _ fun w ↦ by dsimp [F1]; rw [hnorm1])
    have hF2_int : Integrable F2 P := by
      have hm := htnk_meas n
      exact Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop : Measurable F2)) 1
        (ae_of_all _ fun w ↦ by dsimp [F2]; exact hnorm2 _)
    rw [← setIntegral_univ (f := F1), ← setIntegral_univ (f := F2), ← hA_union,
      integral_iUnion hA_meas hA_disj hF1_int.integrableOn,
      integral_iUnion hA_meas hA_disj hF2_int.integrableOn]
    refine tsum_congr fun k ↦ ?_
    let G1 : Ω → ℂ := fun w ↦
      Complex.exp ((ξ : ℂ) * (Real.sqrt 2 * W (tnk n k) w : ℂ) * Complex.I)
    have hcongr1 : ∫ w in A k, F1 w ∂P = ∫ w in A k, G1 w ∂P :=
      setIntegral_congr_fun (hA_meas k) fun w (hw : Kn n w = k) ↦ by
        dsimp [F1, Xn, G1]; rw [hw, Complex.ofReal_mul]
    have hcongr2 : ∫ w in A k, F2 w ∂P =
        ∫ w in A k, Complex.exp (-((tnk n k : ℝ) : ℂ) * (ξ : ℂ) ^ 2) ∂P :=
      setIntegral_congr_fun (hA_meas k) fun w (hw : Kn n w = k) ↦ by dsimp [F2]; rw [hw]
    rw [hcongr1, hcongr2, ← integral_indicator (hA_meas k), ← integral_indicator (hA_meas k)]
    have hWtk : Measurable (W (tnk n k)) := hW_meas.comp (measurable_const.prodMk measurable_id)
    have hG1_meas : Measurable G1 := by fun_prop
    have hindep_k : IndepFun G1 ((A k).indicator (fun _ : Ω ↦ (1 : ℂ))) P := by
      let S : Set ℝ := {y : ℝ | ⌊(Real.toNNReal y : ℝ) * 2 ^ n⌋₊ = k}
      have hS : MeasurableSet S := ((Monotone.measurable fun _ _ h ↦ Nat.floor_mono h).comp
        (measurable_real_toNNReal.coe_nnreal_real.mul measurable_const)) (measurableSet_singleton k)
      rw [show (A k).indicator (fun _ : Ω ↦ (1 : ℂ)) = (S.indicator (fun _ : ℝ ↦ (1 : ℂ))) ∘ H_t
        from by ext w; simp [Set.indicator_apply, A, Kn, T, S]]
      exact (hindep.comp (measurable_pi_apply (tnk n k)) measurable_id).comp
        (by fun_prop : Measurable fun x : ℝ ↦
          Complex.exp ((ξ : ℂ) * (Real.sqrt 2 * x : ℂ) * Complex.I))
        (measurable_const.indicator hS)
    have hG1_int : ∫ w : Ω, G1 w ∂P = Complex.exp (-((tnk n k : ℝ) : ℂ) * (ξ : ℂ) ^ 2) := by
      have hmap : ∫ w : Ω, G1 w ∂P = charFun (P.map (W (tnk n k))) (ξ * Real.sqrt 2) := by
        rw [charFun_apply_real, integral_map hWtk.aemeasurable (by fun_prop)]
        refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
        dsimp [G1]; push_cast; ring
      rw [hmap, (hW.hasLaw_eval (tnk n k)).map_eq, charFun_gaussianReal_zero_mul_sqrt_two _ ξ]
    have hprod_eq :
        (A k).indicator G1 = fun w ↦ G1 w * (A k).indicator (fun _ : Ω ↦ (1 : ℂ)) w := by
      ext w; by_cases hw : w ∈ A k <;> simp [hw]
    rw [hprod_eq, hindep_k.integral_fun_mul_eq_mul_integral hG1_meas.aestronglyMeasurable
      (measurable_const.indicator (hA_meas k)).aestronglyMeasurable, hG1_int,
      integral_indicator_const _ (hA_meas k), integral_indicator_const _ (hA_meas k),
      Complex.real_smul, Complex.real_smul]
    ring
  have hlim1 : Tendsto (fun n : ℕ ↦ ∫ w : Ω, Complex.exp ((ξ : ℂ) * (Xn n w : ℂ) * Complex.I) ∂P)
      atTop (𝓝 (∫ w : Ω, Complex.exp ((ξ : ℂ) * (X w : ℂ) * Complex.I) ∂P)) :=
    tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (Eventually.of_forall fun n ↦ Measurable.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun n ↦ ae_of_all _ fun w ↦ (hnorm1 (Xn n w)).le)
      (integrable_const 1) (ae_of_all _ fun w ↦
        ((Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul
          continuous_const)).tendsto (X w)).comp (hXn_tendsto w))
  have hlim2 :
      Tendsto (fun n : ℕ ↦ ∫ w : Ω, Complex.exp (-((tnk n (Kn n w) : ℝ) : ℂ) * (ξ : ℂ) ^ 2) ∂P)
      atTop (𝓝 (∫ w : Ω, Complex.exp (-((T w : ℝ) : ℂ) * (ξ : ℂ) ^ 2) ∂P)) :=
    tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (Eventually.of_forall fun n ↦ by
        have hm := htnk_meas n
        exact Measurable.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun n ↦ ae_of_all _ fun w ↦ hnorm2 _)
      (integrable_const 1) (ae_of_all _ fun w ↦
        ((by fun_prop : Continuous fun r : ℝ≥0 ↦ Complex.exp (-((r : ℝ) : ℂ) * (ξ : ℂ) ^ 2))
          |>.tendsto (T w)).comp (htnk_tendsto w))
  simp_rw [hcf_n] at hlim1
  rw [charFun_apply_real, integral_map hX_meas.aemeasurable (by fun_prop)]
  change ∫ w : Ω, Complex.exp ((ξ : ℂ) * (X w : ℂ) * Complex.I) ∂P = charFun (vgLaw a b t) ξ
  rw [tendsto_nhds_unique hlim1 hlim2]
  exact integral_cexp_neg_toNNReal_mul_sq_eq_charFun_vgLaw hH_meas ha hb ht hH ξ

private lemma exists_measurable_gammaRateSubordinator {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    ∃ H' : Measure (ℝ × ℝ) → ℝ,
      Measurable H' ∧
      gammaRateSubordinator a b t =ᵐ[gammaRateSubordinatorLaw a b] H' ∧
      HasLaw H' (gammaMeasure (a * t) b) (gammaRateSubordinatorLaw a b) := by
  have h := hasLaw_gammaRateSubordinator ha hb ht
  refine ⟨h.aemeasurable.mk (gammaRateSubordinator a b t), h.aemeasurable.measurable_mk,
    h.aemeasurable.ae_eq_mk, h.aemeasurable.measurable_mk.aemeasurable, ?_⟩
  rw [← Measure.map_congr h.aemeasurable.ae_eq_mk, h.map_eq]

/-- Marginal law of the canonical subordinated Variance Gamma process `canonicalVGProcess a b t`
equals `vgLaw a b t` for `a, b, t > 0`. -/
theorem map_canonicalVGProcess_eq_vgLaw {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    (canonicalVGLaw a b).map (canonicalVGProcess a b t) = vgLaw a b t := by
  rcases exists_measurable_gammaRateSubordinator ha hb ht with ⟨H', hH'_meas, hae_sub, hH'_law⟩
  have hae : (canonicalVGProcess a b t) =ᵐ[canonicalVGLaw a b]
      subordinatedProcess (fun s w₁ ↦ Real.sqrt 2 * w₁ s) (fun _ ↦ H') t := by
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := canonicalWienerMeasure)
      (ν := gammaRateSubordinatorLaw a b)).ae hae_sub] with w hw
    simp only [canonicalVGProcess_def, subordinatedProcess_def, canonicalPDEBrownian_def, hw]
  rw [Measure.map_congr hae]
  exact map_subordinatedProcess_prod_eq_vgLaw
    (by fun_prop : Continuous fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦ p.2 p.1).measurable
    isPreBrownianReal_eval_canonicalWienerMeasure ha hb ht hH'_meas hH'_law

private lemma charFun_map_sub_gammaRateSubordinator {a r₁ r₂ t : ℝ}
    (ha : 0 < a) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (ht : 0 < t) (ξ : ℝ) :
    charFun (((gammaRateSubordinatorLaw a r₁).prod (gammaRateSubordinatorLaw a r₂)).map
      (fun w : Measure (ℝ × ℝ) × Measure (ℝ × ℝ) ↦
        gammaRateSubordinator a r₁ t w.1 - gammaRateSubordinator a r₂ t w.2)) ξ =
      (1 - Complex.I * ξ / r₁) ^ (-(a * t : ℂ)) *
        (1 + Complex.I * ξ / r₂) ^ (-(a * t : ℂ)) := by
  let P₁ := gammaRateSubordinatorLaw a r₁
  let P₂ := gammaRateSubordinatorLaw a r₂
  have hraw₁ := hasLaw_gammaRateSubordinator ha hr₁ ht
  have hraw₂ := hasLaw_gammaRateSubordinator ha hr₂ ht
  let g₁ : Measure (ℝ × ℝ) → ℝ := hraw₁.aemeasurable.mk (gammaRateSubordinator a r₁ t)
  let g₂ : Measure (ℝ × ℝ) → ℝ := hraw₂.aemeasurable.mk (gammaRateSubordinator a r₂ t)
  have hg₁_meas : Measurable g₁ := hraw₁.aemeasurable.measurable_mk
  have hg₂_meas : Measurable g₂ := hraw₂.aemeasurable.measurable_mk
  have hindep := (indepFun_prod₀ (μ := P₁) (ν := P₂)
    hg₁_meas.aemeasurable hg₂_meas.aemeasurable).comp measurable_id measurable_neg
  have hae : (fun w : Measure (ℝ × ℝ) × Measure (ℝ × ℝ) ↦
        gammaRateSubordinator a r₁ t w.1 - gammaRateSubordinator a r₂ t w.2) =ᵐ[P₁.prod P₂]
      fun w ↦ (g₁ ∘ Prod.fst) w + ((-g₂) ∘ Prod.snd) w := by
    filter_upwards
      [(Measure.quasiMeasurePreserving_fst (μ := P₁) (ν := P₂)).ae hraw₁.aemeasurable.ae_eq_mk,
       (Measure.quasiMeasurePreserving_snd (μ := P₁) (ν := P₂)).ae hraw₂.aemeasurable.ae_eq_mk]
      with w hw1 hw2
    change gammaRateSubordinator a r₁ t w.1 - gammaRateSubordinator a r₂ t w.2 = g₁ w.1 + -g₂ w.2
    rw [hw1, hw2, sub_eq_add_neg]
  rw [Measure.map_congr hae, hindep.charFun_map_fun_add_eq_mul
    (hg₁_meas.comp measurable_fst).aemeasurable (hg₂_meas.neg.comp measurable_snd).aemeasurable]
  simp only [Pi.mul_apply]
  have hmapG : (P₁.prod P₂).map (g₁ ∘ Prod.fst) = P₁.map (gammaRateSubordinator a r₁ t) := by
    rw [← Measure.map_map hg₁_meas measurable_fst, Measure.map_fst_prod, measure_univ, one_smul,
      ← Measure.map_congr hraw₁.aemeasurable.ae_eq_mk]
  have hmapL : (P₁.prod P₂).map ((-g₂) ∘ Prod.snd) =
      (P₂.map (gammaRateSubordinator a r₂ t)).map (-·) := by
    rw [show ((-g₂) ∘ Prod.snd) = (-·) ∘ g₂ ∘ Prod.snd from rfl,
      ← Measure.map_map measurable_neg (hg₂_meas.comp measurable_snd),
      ← Measure.map_map hg₂_meas measurable_snd, Measure.map_snd_prod, measure_univ, one_smul,
      ← Measure.map_congr hraw₂.aemeasurable.ae_eq_mk]
  rw [hmapG, hmapL, charFun_map_gammaRateSubordinator ha hr₁ ht ξ]
  have hmul := charFun_map_mul (μ := P₂.map (gammaRateSubordinator a r₂ t)) (-1) ξ
  simp only [neg_one_mul] at hmul
  rw [hmul, charFun_map_gammaRateSubordinator ha hr₂ ht (-ξ)]
  congr 2; push_cast; ring

/-- **Difference-of-Gamma-subordinators representation (`\label{defVG:difGamma}`, Eq. 3.1)**:
for `a, b, t > 0`, the difference $G_t - L_t$ of two independent Gamma subordinators with
parameters $(a, \sqrt{b})$ has characteristic function
$(1 - i\xi/\sqrt{b})^{-at} (1 + i\xi/\sqrt{b})^{-at} = (1 + \xi^2/b)^{-at}$ and marginal law
`vgLaw a b t`. -/
theorem map_sub_gammaRateSubordinator_eq_vgLaw {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    ((gammaRateSubordinatorLaw a (Real.sqrt b)).prod
        (gammaRateSubordinatorLaw a (Real.sqrt b))).map
      (fun w : Measure (ℝ × ℝ) × Measure (ℝ × ℝ) ↦
        gammaRateSubordinator a (Real.sqrt b) t w.1 -
          gammaRateSubordinator a (Real.sqrt b) t w.2) =
      vgLaw a b t := by
  have := isProbabilityMeasure_vgLaw ha hb ht
  refine Measure.ext_of_charFun (funext fun ξ ↦ ?_)
  rw [charFun_map_sub_gammaRateSubordinator ha (Real.sqrt_pos.mpr hb) (Real.sqrt_pos.mpr hb) ht ξ,
    ← cpow_one_add_sq_div_eq_mul_cpow hb a t ξ, charFun_vgLaw ha hb ht ξ]

end SubordinatedBrownianAndGammaDiff

/-! ### 4. Drifted Variance Gamma Density, Esscher Tilt, and Gamma Difference -/

section DriftedVGProcess

/-- Probability density function of the drifted Variance Gamma process $X^\theta = B^\theta \circ H$
at time $t > 0$ with parameters $a, b > 0$ and drift $\theta \in \mathbb{R}$, given by
$p^\theta(t, x) = \int_0^\infty g^\theta(s, x) h(t, s)\,\mathrm{d}s$ for $a, b, t > 0$ and $0$
otherwise. -/
@[expose] noncomputable def driftedVgDensity (a b θ t x : ℝ) : ℝ :=
  if 0 < a ∧ 0 < b ∧ 0 < t then
    ∫ s in Ioi (0 : ℝ), driftedHeatKernelPDE θ s x * gammaSubordinatorDensity a b t s
  else 0

theorem driftedVgDensity_def (a b θ t x : ℝ) :
    driftedVgDensity a b θ t x =
      if 0 < a ∧ 0 < b ∧ 0 < t then
        ∫ s in Ioi (0 : ℝ), driftedHeatKernelPDE θ s x * gammaSubordinatorDensity a b t s
      else 0 := rfl

@[simp, grind =]
theorem driftedVgDensity_of_pos {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (θ x : ℝ) :
    driftedVgDensity a b θ t x =
      ∫ s in Ioi (0 : ℝ), driftedHeatKernelPDE θ s x * gammaSubordinatorDensity a b t s :=
  ite_eq_left ⟨ha, hb, ht⟩

@[simp, grind =]
theorem driftedVgDensity_of_not_pos {a b t : ℝ} (h : ¬ (0 < a ∧ 0 < b ∧ 0 < t)) (θ x : ℝ) :
    driftedVgDensity a b θ t x = 0 := ite_eq_right h

/-- Nonnegativity of `driftedVgDensity a b θ t x` for all parameters and spatial points. -/
theorem driftedVgDensity_nonneg (a b θ t x : ℝ) : 0 ≤ driftedVgDensity a b θ t x := by
  rw [driftedVgDensity_def]; split_ifs with h
  · exact setIntegral_nonneg measurableSet_Ioi fun s _ ↦
      mul_nonneg (driftedHeatKernelPDE_nonneg θ s x) (gammaSubordinatorDensity_nonneg a b t s)
  · exact le_rfl

/-- At zero drift $\theta = 0$, `driftedVgDensity a b 0 t x` coincides with `vgDensity a b t x`. -/
@[simp]
theorem driftedVgDensity_zero_drift (a b t x : ℝ) :
    driftedVgDensity a b 0 t x = vgDensity a b t x := by
  simp [driftedVgDensity_def, vgDensity_def]

/-- **Esscher-tilt relation between drifted and symmetric Variance Gamma densities**: for
`a, b, t > 0` and all $\theta, x \in \mathbb{R}$,
$p^\theta(t, x) = (b / (b + \theta^2/4))^{at} e^{\theta x / 2} p_{a, b + \theta^2/4}(t, x)$. -/
theorem driftedVgDensity_eq_exp_mul_vgDensity {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (θ x : ℝ) :
    driftedVgDensity a b θ t x =
      (b / (b + θ ^ 2 / 4)) ^ (a * t) * Real.exp (θ * x / 2) *
        vgDensity a (b + θ ^ 2 / 4) t x := by
  have hb' : 0 < b + θ ^ 2 / 4 := by positivity
  rw [driftedVgDensity_of_pos ha hb ht θ x, vgDensity_of_pos ha hb' ht x, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
  rw [gammaSubordinatorDensity_of_pos ha hb ht hs, gammaSubordinatorDensity_of_pos ha hb' ht hs,
    Real.div_rpow hb.le hb'.le]
  calc driftedHeatKernelPDE θ s x *
        (b ^ (a * t) / Real.Gamma (a * t) * s ^ (a * t - 1) * Real.exp (-b * s))
      = (driftedHeatKernelPDE θ s x * Real.exp (-b * s)) *
          (b ^ (a * t) / Real.Gamma (a * t) * s ^ (a * t - 1)) := by ring
    _ = (Real.exp (θ * x / 2) * heatKernelPDE s x * Real.exp (-(b + θ ^ 2 / 4) * s)) *
          (b ^ (a * t) / Real.Gamma (a * t) * s ^ (a * t - 1)) := by
        rw [driftedHeatKernelPDE_mul_exp_neg hs θ b x]
    _ = b ^ (a * t) / (b + θ ^ 2 / 4) ^ (a * t) * Real.exp (θ * x / 2) *
          (heatKernelPDE s x * ((b + θ ^ 2 / 4) ^ (a * t) / Real.Gamma (a * t) *
            s ^ (a * t - 1) * Real.exp (-(b + θ ^ 2 / 4) * s))) := by
        field_simp [(Real.rpow_pos_of_pos hb' (a * t)).ne']

/-- Spatial measurability of `driftedVgDensity a b θ t` for all parameters `a, b, θ, t : ℝ`. -/
@[fun_prop]
theorem measurable_driftedVgDensity (a b θ t : ℝ) : Measurable (driftedVgDensity a b θ t) := by
  by_cases h : 0 < a ∧ 0 < b ∧ 0 < t
  · rw [show driftedVgDensity a b θ t = fun x : ℝ ↦
        (b / (b + θ ^ 2 / 4)) ^ (a * t) * Real.exp (θ * x / 2) *
          vgDensity a (b + θ ^ 2 / 4) t x from
      funext (driftedVgDensity_eq_exp_mul_vgDensity h.1 h.2.1 h.2.2 θ)]; fun_prop
  · rw [show driftedVgDensity a b θ t = fun _ : ℝ ↦ 0 from
      funext (driftedVgDensity_of_not_pos h θ)]; exact measurable_const

private lemma measurable_uncurry_driftedHeatKernelPDE (θ : ℝ) :
    Measurable (Function.uncurry (driftedHeatKernelPDE θ)) :=
  measurable_uncurry_heatKernelPDE.comp
    (measurable_fst.prodMk (measurable_snd.sub (measurable_const.mul measurable_fst)))

/-- Integrability of `driftedVgDensity a b θ t` on `ℝ` for `a, b, t > 0`. -/
theorem integrable_driftedVgDensity {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (θ : ℝ) :
    Integrable (driftedVgDensity a b θ t) volume := by
  refine ⟨(measurable_driftedVgDensity a b θ t).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hle : ∫⁻ x : ℝ, ‖driftedVgDensity a b θ t x‖ₑ ≤
      ∫⁻ x : ℝ, ∫⁻ s in Ioi (0 : ℝ),
        ENNReal.ofReal (driftedHeatKernelPDE θ s x * gammaSubordinatorDensity a b t s) := by
    refine lintegral_mono fun x ↦ ?_
    rw [driftedVgDensity_of_pos ha hb ht θ x]
    refine (eNorm_integral_le_lintegral_eNorm _).trans_eq ?_
    refine setLIntegral_congr_fun measurableSet_Ioi fun s _ ↦ Real.eNorm_eq_ofReal
      (mul_nonneg (driftedHeatKernelPDE_nonneg θ s x) (gammaSubordinatorDensity_nonneg a b t s))
  exact hle.trans_lt (by rw [lintegral_kernel_mul_gammaSubordinatorDensity
    (measurable_uncurry_driftedHeatKernelPDE θ) (driftedHeatKernelPDE_nonneg θ)
    (integrable_driftedHeatKernelPDE θ) (integral_driftedHeatKernelPDE θ)
    (measurable_driftedHeatKernelPDE θ) ha hb ht]; simp)

/-- Total probability normalization $\int_{-\infty}^\infty p^\theta(t, x)\,\mathrm{d}x = 1$ for
`a, b, t > 0`. -/
theorem integral_driftedVgDensity {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (θ : ℝ) :
    ∫ x : ℝ, driftedVgDensity a b θ t x = 1 := by
  have hprod := integrable_uncurry_kernel_mul_gammaSubordinatorDensity
    (measurable_uncurry_driftedHeatKernelPDE θ) (driftedHeatKernelPDE_nonneg θ)
    (integrable_driftedHeatKernelPDE θ) (integral_driftedHeatKernelPDE θ)
    (measurable_driftedHeatKernelPDE θ) ha hb ht
  have heq : ∫ x : ℝ, driftedVgDensity a b θ t x =
      ∫ x : ℝ, ∫ s in Ioi (0 : ℝ),
        driftedHeatKernelPDE θ s x * gammaSubordinatorDensity a b t s :=
    integral_congr_ae (ae_of_all _ (driftedVgDensity_of_pos ha hb ht θ))
  rw [heq, ← integral_prod _ hprod, integral_prod_symm _ hprod]
  have hinner : ∫ s in Ioi (0 : ℝ),
      ∫ x : ℝ, driftedHeatKernelPDE θ s x * gammaSubordinatorDensity a b t s =
      ∫ s in Ioi (0 : ℝ), gammaSubordinatorDensity a b t s := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    rw [integral_mul_const, integral_driftedHeatKernelPDE θ hs, one_mul]
  rw [hinner]
  simpa using integral_exp_neg_mul_gammaSubordinatorDensity_eq_exp ha hb ht le_rfl

/-- Probability law on `ℝ` with Lebesgue density `driftedVgDensity a b θ t`. -/
@[expose] noncomputable def driftedVgLaw (a b θ t : ℝ) : Measure ℝ :=
  volume.withDensity (fun x : ℝ ↦ ENNReal.ofReal (driftedVgDensity a b θ t x))

theorem driftedVgLaw_def (a b θ t : ℝ) :
    driftedVgLaw a b θ t =
      volume.withDensity (fun x : ℝ ↦ ENNReal.ofReal (driftedVgDensity a b θ t x)) := rfl

/-- For `a, b, t > 0`, `driftedVgLaw a b θ t` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_driftedVgLaw {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (θ : ℝ) (ht : 0 < t) :
    IsProbabilityMeasure (driftedVgLaw a b θ t) :=
  ⟨by rw [driftedVgLaw_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_driftedVgDensity ha hb ht θ)
      (ae_of_all _ (driftedVgDensity_nonneg a b θ t)),
    integral_driftedVgDensity ha hb ht θ, ENNReal.ofReal_one]⟩

private lemma integrableOn_rpow_mul_exp_neg_mul {β c : ℝ} (hβ : -1 < β) (hc : 0 < c) :
    IntegrableOn (fun x : ℝ ↦ x ^ β * Real.exp (-c * x)) (Ioi 0) := by
  have hα : 0 < β + 1 := by linarith
  have hint := integrableOn_exp_neg_mul_gammaSubordinatorDensity
    (a := β + 1) (b := c) (t := 1) (lam := 0) hα hc zero_lt_one le_rfl
  have hC0 : (c ^ (β + 1) / Real.Gamma (β + 1)) ≠ 0 := by positivity
  refine IntegrableOn.congr_fun (hint.const_mul (c ^ (β + 1) / Real.Gamma (β + 1))⁻¹)
    (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
  simp only [neg_zero, zero_mul, Real.exp_zero, one_mul]
  rw [gammaSubordinatorDensity_of_pos hα hc zero_lt_one hx, mul_one, add_sub_cancel_right,
    mul_assoc, inv_mul_cancel_left₀ hC0]

private lemma integrableOn_rpow_mul_cexp_neg_mul {α : ℝ} (hα : -1 < α) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (α : ℂ) * Complex.exp (-z * x)) (Ioi 0) := by
  refine (integrableOn_rpow_mul_exp_neg_mul (β := α) hα hz).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.ofReal_re, Complex.norm_exp]
  simp [Complex.mul_re]

private lemma integral_rpow_mul_cexp_neg_mul_eq_div {α : ℝ} (hα : 0 < α) {z : ℂ} (hz : 0 < z.re) :
    ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (α : ℂ) * Complex.exp (-z * x) =
      ((α : ℂ) / z) * ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ ((α - 1 : ℝ) : ℂ) * Complex.exp (-z * x) := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hint1 := integrableOn_rpow_mul_cexp_neg_mul (by linarith : -1 < α) hz
  have hint0 := integrableOn_rpow_mul_cexp_neg_mul (by linarith : -1 < α - 1) hz
  let g : ℝ → ℂ := fun x ↦ (x : ℂ) ^ (α : ℂ) * Complex.exp (-z * x)
  let dg : ℝ → ℂ := fun x ↦
    (α : ℂ) * ((x : ℂ) ^ ((α - 1 : ℝ) : ℂ) * Complex.exp (-z * x)) -
      z * ((x : ℂ) ^ (α : ℂ) * Complex.exp (-z * x))
  have hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt g (dg x) x := by
    intro x (hx : 0 < x)
    have hof : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 x := by simpa using (hasDerivAt_id x).ofReal_comp
    have hpow : HasDerivAt (((fun z : ℂ ↦ z ^ (α : ℂ)) ∘ fun u : ℝ ↦ (u : ℂ)))
        ((α : ℂ) * (x : ℂ) ^ ((α - 1 : ℝ) : ℂ)) x := by
      simpa [Complex.ofReal_sub] using ((hasDerivAt_id (x : ℂ)).cpow_const (c := (α : ℂ))
        (Complex.ofReal_mem_slitPlane.mpr hx)).scomp x hof
    have hexp : HasDerivAt (fun u : ℝ ↦ Complex.exp (-z * u)) (Complex.exp (-z * x) * (-z)) x := by
      have hlin : HasDerivAt (fun u : ℝ ↦ -z * (u : ℂ)) (-z) x := by simpa using hof.const_mul (-z)
      exact hlin.cexp
    exact (hpow.mul hexp).congr_deriv (by dsimp [dg]; ring)
  have hnorm_g : ∀ x : ℝ, 0 < x → ‖g x‖ = x ^ α * Real.exp (-z.re * x) := fun x hx ↦ by
    dsimp [g]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.ofReal_re, Complex.norm_exp]
    have hre : (-z * (x : ℂ)).re = -z.re * x := by
      simp [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im]
    rw [hre]
  have hlim_top : Tendsto g atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hreal : Tendsto (fun x : ℝ ↦ x ^ α * Real.exp (-z.re * x)) atTop (𝓝 0) := by
      simpa [neg_mul] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero α z.re hz
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hreal
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx using (hnorm_g x hx).le
  have hlim_zero : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hreal : Tendsto (fun x : ℝ ↦ x ^ α * Real.exp (-z.re * x)) (𝓝[>] 0) (𝓝 0) := by
      have h1 : ContinuousAt (fun x : ℝ ↦ x ^ α * Real.exp (-z.re * x)) 0 :=
        (continuousAt_id.rpow_const (Or.inr hα.le)).mul
          (Real.continuous_exp.continuousAt.comp (continuousAt_const.mul continuousAt_id))
      simpa [Real.zero_rpow hα.ne'] using h1.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hreal
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x) using (hnorm_g x hx).le
  have hint_dg : IntegrableOn dg (Ioi 0) := (hint0.const_mul (α : ℂ)).sub (hint1.const_mul z)
  have hftc_top : Tendsto (fun R : ℝ ↦ ∫ x in (1 : ℝ)..R, dg x) atTop (𝓝 (0 - g 1)) := by
    refine Tendsto.congr' ?_ (hlim_top.sub_const (g 1))
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx ↦ ?_) ?_).symm
    · rw [uIcc_of_le hR] at hx; exact hderiv x (zero_lt_one.trans_le hx.1)
    · have hsub : IntegrableOn dg (uIcc 1 R) :=
        hint_dg.mono_set (by rw [uIcc_of_le hR]; exact fun x hx ↦ zero_lt_one.trans_le hx.1)
      exact hsub.intervalIntegrable
  have hftc_zero : Tendsto (fun ε : ℝ ↦ ∫ x in ε..(1 : ℝ), dg x) (𝓝[>] 0) (𝓝 (g 1 - 0)) := by
    refine Tendsto.congr' ?_ (tendsto_const_nhds.sub hlim_zero)
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx ↦ ?_) ?_).symm
    · rw [uIcc_of_le hε.2.le] at hx; exact hderiv x (hε.1.trans_le hx.1)
    · have hsub : IntegrableOn dg (uIcc ε 1) :=
        hint_dg.mono_set (by rw [uIcc_of_le hε.2.le]; exact fun x hx ↦ hε.1.trans_le hx.1)
      exact hsub.intervalIntegrable
  have hlim_int_top := intervalIntegral_tendsto_integral_Ioi (a := (1 : ℝ))
    (hint_dg.mono_set (Ioi_subset_Ioi zero_le_one)) tendsto_id
  have hlim_int_zero : Tendsto (fun ε : ℝ ↦ ∫ x in ε..(1 : ℝ), dg x) (𝓝[>] 0)
      (𝓝 (∫ x in Ioc (0 : ℝ) 1, dg x)) := by
    have hdom : IntegrableOn dg (Ioc 0 1) := hint_dg.mono_set Ioc_subset_Ioi_self
    have hdom_conv :
        Tendsto (fun ε : ℝ ↦ ∫ x in Ioc (0 : ℝ) 1, (Ioc ε 1).indicator dg x)
          (𝓝[>] 0) (𝓝 (∫ x in Ioc (0 : ℝ) 1, dg x)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖dg x‖)
        (Eventually.of_forall fun _ ↦ hdom.aestronglyMeasurable.indicator measurableSet_Ioc)
        ?_ hdom.norm ?_
      · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε _
        exact ae_of_all _ fun x ↦ norm_indicator_le_norm_self dg x
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x (hx : x ∈ Ioc 0 1)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT hx.1] with ε hε
        exact (Set.indicator_of_mem (s := Ioc ε 1) ⟨hε.2, hx.2⟩ dg).symm
    refine hdom_conv.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    rw [intervalIntegral.integral_of_le hε.2.le, setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.mpr (Ioc_subset_Ioc_left hε.1.le)]
  have htot : ∫ x in Ioi (0 : ℝ), dg x = 0 := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint_dg.mono_set Ioc_subset_Ioi_self)
        (hint_dg.mono_set (Ioi_subset_Ioi zero_le_one))]
    rw [tendsto_nhds_unique hlim_int_zero hftc_zero, tendsto_nhds_unique hlim_int_top hftc_top]
    ring
  rw [integral_sub (hint0.const_mul (α : ℂ)) (hint1.const_mul z),
    integral_const_mul, integral_const_mul, sub_eq_zero] at htot
  exact mul_left_cancel₀ hz0 (htot.symm.trans (by field_simp [hz0]))

private lemma integral_cexp_neg_mul_gammaSubordinatorDensity_eq_cpow {a b t : ℝ} {w : ℂ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hw : 0 ≤ w.re) :
    ∫ x in Ioi (0 : ℝ), Complex.exp (-w * x) * (gammaSubordinatorDensity a b t x : ℂ) =
      (1 + w / b) ^ (-(a * t : ℂ)) := by
  let α : ℝ := a * t
  have hα : 0 < α := mul_pos ha ht
  let C₀ : ℂ := ((b ^ α / Real.Gamma α : ℝ) : ℂ)
  let δ : ℝ := b / (2 * (‖w‖ + 1))
  have hδ : 0 < δ := by positivity
  let U : Set ℝ := Ioo (-δ) 2
  let F : ℝ → ℂ := fun s ↦
    ∫ x in Ioi (0 : ℝ), Complex.exp (-(s : ℂ) * w * x) * (gammaSubordinatorDensity a b t x : ℂ)
  let G : ℝ → ℂ := fun s ↦ (1 + (s : ℂ) * w / b) ^ (α : ℂ)
  have hrate : ∀ s ∈ U, b / 2 < b + s * w.re := by
    intro s hs
    rcases le_or_gt 0 s with hs0 | hsneg
    · linarith [mul_nonneg hs0 hw]
    · have h1 : -s * w.re ≤ (-s) * ‖w‖ :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans (Complex.abs_re_le_norm w)) (by linarith)
      have h2 : (-s) * ‖w‖ < δ * (‖w‖ + 1) := by nlinarith [hs.1, norm_nonneg w]
      have h3 : δ * (‖w‖ + 1) = b / 2 := by
        dsimp [δ]; field_simp [show ‖w‖ + 1 ≠ 0 by positivity]
      linarith
  have hF_deriv : ∀ s ∈ U,
      HasDerivAt F (-((α : ℂ) * w / ((b : ℂ) + s * w)) * F s) s := by
    intro s₀ hs₀
    let z₀ : ℂ := (b : ℂ) + (s₀ : ℂ) * w
    have hz₀_re : 0 < z₀.re := by
      dsimp [z₀]; simp only [Complex.ofReal_re, Complex.mul_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      linarith [hrate s₀ hs₀]
    have hz₀_ne : z₀ ≠ 0 := fun h ↦ by simp [h] at hz₀_re
    have hdom_int : IntegrableOn
        (fun x : ℝ ↦ (‖w‖ * (b ^ α / Real.Gamma α)) * (x ^ α * Real.exp (-(b / 2) * x))) (Ioi 0) :=
      (integrableOn_rpow_mul_exp_neg_mul (by linarith) (by positivity : 0 < b / 2)).const_mul _
    let K : ℝ → ℝ → ℂ := fun s x ↦
      Complex.exp (-(s : ℂ) * w * x) * (gammaSubordinatorDensity a b t x : ℂ)
    let K' : ℝ → ℝ → ℂ := fun s x ↦
      (-w * x) * Complex.exp (-(s : ℂ) * w * x) * (gammaSubordinatorDensity a b t x : ℂ)
    have hK_int : IntegrableOn (K s₀) (Ioi 0) := by
      have h1 := integrableOn_rpow_mul_cexp_neg_mul (by linarith : -1 < α - 1) hz₀_re
      refine IntegrableOn.congr_fun (h1.const_mul C₀) (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
      have hexp : Complex.exp (-((b : ℂ) + (s₀ : ℂ) * w) * (x : ℂ)) =
          Complex.exp (-(s₀ : ℂ) * w * (x : ℂ)) * Complex.exp ((-b * x : ℝ) : ℂ) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      dsimp [K, C₀, z₀]
      rw [gammaSubordinatorDensity_of_pos ha hb ht hx]
      simp only [Complex.ofReal_mul, Complex.ofReal_cpow hx.le, Complex.ofReal_exp]
      rw [hexp]; dsimp [α]; push_cast; ring
    have hd_pt : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), ∀ s ∈ U,
        HasDerivAt (fun u : ℝ ↦ K u x) (K' s x) s := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _ s _
      have hof : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 s := by
        simpa using (hasDerivAt_id s).ofReal_comp
      have hlin : HasDerivAt (fun u : ℝ ↦ -(u : ℂ) * w * x) (-w * x) s := by
        simpa [neg_mul] using (hof.neg.mul_const w).mul_const (x : ℂ)
      refine (hlin.cexp.mul_const (gammaSubordinatorDensity a b t x : ℂ)).congr_deriv ?_
      dsimp [K']; ring
    have hbound : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), ∀ s ∈ U,
        ‖K' s x‖ ≤ (‖w‖ * (b ^ α / Real.Gamma α)) * (x ^ α * Real.exp (-(b / 2) * x)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x) s hs
      dsimp [K']
      rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hx.le,
        Complex.norm_exp, Complex.norm_real,
        Real.norm_of_nonneg (gammaSubordinatorDensity_nonneg a b t x),
        gammaSubordinatorDensity_of_pos ha hb ht hx]
      have hre : (-(s : ℂ) * w * (x : ℂ)).re = -s * w.re * x := by
        simp [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im]
      have hxpow : x * x ^ (α - 1) = x ^ α := by
        conv_rhs => rw [show α = 1 + (α - 1) by ring, Real.rpow_add hx, Real.rpow_one]
      have hexp : Real.exp (-s * w.re * x) * Real.exp (-b * x) ≤ Real.exp (-(b / 2) * x) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith [hrate s hs, hx.le])
      rw [hre]
      calc ‖w‖ * x * Real.exp (-s * w.re * x) *
            (b ^ α / Real.Gamma α * x ^ (α - 1) * Real.exp (-b * x))
          = (‖w‖ * (b ^ α / Real.Gamma α)) *
              ((x * x ^ (α - 1)) * (Real.exp (-s * w.re * x) * Real.exp (-b * x))) := by ring
        _ ≤ (‖w‖ * (b ^ α / Real.Gamma α)) * (x ^ α * Real.exp (-(b / 2) * x)) := by
              rw [hxpow]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg hx.le _)) (by positivity)
    have hd_int := hasDerivAt_integral_of_dominated_loc_of_deriv_le (isOpen_Ioo.mem_nhds hs₀)
      (Eventually.of_forall fun _ ↦ Measurable.aestronglyMeasurable (by fun_prop))
      hK_int (Measurable.aestronglyMeasurable (by fun_prop)) hbound hdom_int hd_pt
    refine hd_int.2.congr_deriv ?_
    have hexp : ∀ x : ℝ, Complex.exp (-z₀ * (x : ℂ)) =
        Complex.exp (-(s₀ : ℂ) * w * (x : ℂ)) * Complex.exp (-(b : ℂ) * (x : ℂ)) := fun x ↦ by
      rw [← Complex.exp_add]; congr 1; dsimp [z₀]; ring
    have hK'_eq : ∫ x in Ioi (0 : ℝ), K' s₀ x =
        (-w * C₀) * ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (α : ℂ) * Complex.exp (-z₀ * x) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
      have hxpow : (x : ℂ) ^ (α : ℂ) = (x : ℂ) * (x : ℂ) ^ ((a * t - 1 : ℝ) : ℂ) := by
        rw [← Complex.ofReal_cpow hx.le, ← Complex.ofReal_cpow hx.le, ← Complex.ofReal_mul]
        congr 1; rw [show α = 1 + (a * t - 1) by dsimp [α]; ring, Real.rpow_add hx, Real.rpow_one]
      dsimp [K', C₀]; rw [gammaSubordinatorDensity_of_pos ha hb ht hx]
      simp only [Complex.ofReal_mul, Complex.ofReal_cpow hx.le, Complex.ofReal_exp,
        Complex.ofReal_neg]
      rw [hexp x, hxpow]; dsimp [α]; ring
    have hF_eq : F s₀ =
        C₀ * ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ ((α - 1 : ℝ) : ℂ) * Complex.exp (-z₀ * x) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
      dsimp [F, C₀]; rw [gammaSubordinatorDensity_of_pos ha hb ht hx]
      simp only [Complex.ofReal_mul, Complex.ofReal_cpow hx.le, Complex.ofReal_exp,
        Complex.ofReal_neg]
      rw [hexp x]; dsimp [α]; ring
    rw [hK'_eq, integral_rpow_mul_cexp_neg_mul_eq_div hα hz₀_re, hF_eq]
    dsimp [z₀]; field_simp [hz₀_ne]
  have hG_deriv : ∀ s ∈ U,
      HasDerivAt G (((α : ℂ) * w / ((b : ℂ) + s * w)) * G s) s := by
    intro s hs
    have hbase_re : 0 < (1 + (s : ℂ) * w / b).re := by
      simp only [Complex.add_re, Complex.one_re, Complex.div_ofReal_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have : 0 < (b + s * w.re) / b := div_pos (by linarith [hrate s hs]) hb
      linarith [show 1 + s * w.re / b = (b + s * w.re) / b by field_simp [hb.ne']]
    have hslit : 1 + (s : ℂ) * w / b ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl hbase_re)
    have hbase_ne : 1 + (s : ℂ) * w / b ≠ 0 := fun h0 ↦ by simp [h0] at hbase_re
    have hb0 : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
    have hz_ne : (b : ℂ) + (s : ℂ) * w ≠ 0 := fun h0 ↦ by
      have hre0 := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        zero_mul, sub_zero, Complex.zero_re] at hre0
      linarith [hrate s hs]
    have hof : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 s := by
      simpa using (hasDerivAt_id s).ofReal_comp
    have hlin : HasDerivAt (fun u : ℝ ↦ 1 + (u : ℂ) * w / b) (w / b) s := by
      simpa using ((hof.mul_const w).div_const (b : ℂ)).const_add 1
    have hcomp :=
      ((hasDerivAt_id (1 + (s : ℂ) * w / b)).cpow_const (c := (α : ℂ)) hslit).scomp s hlin
    refine hcomp.congr_deriv ?_
    dsimp [G]
    have hcpow : (1 + (s : ℂ) * w / b) ^ (α : ℂ) =
        (1 + (s : ℂ) * w / b) ^ ((α : ℂ) - 1) * (1 + (s : ℂ) * w / b) := by
      conv_lhs => rw [show (α : ℂ) = ((α : ℂ) - 1) + 1 by ring]
      rw [Complex.cpow_add _ _ hbase_ne, Complex.cpow_one]
    rw [hcpow]
    field_simp [hb0, hz_ne]
    rw [mul_right_comm _ ((b : ℂ) + w * s),
      mul_div_cancel_right₀ _ (by simpa [mul_comm] using hz_ne)]
  have hprod_deriv : ∀ s ∈ U, HasDerivAt (fun u ↦ F u * G u) 0 s := fun s hs ↦
    ((hF_deriv s hs).mul (hG_deriv s hs)).congr_deriv (by ring)
  have hconst : F 1 * G 1 = F 0 * G 0 :=
    isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo (-δ) 2).isPreconnected
      (fun s hs ↦ (hprod_deriv s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ (hprod_deriv s hs).deriv) ⟨by linarith, by norm_num⟩ ⟨by linarith, by norm_num⟩
  have hF0 : F 0 = 1 := by
    simpa [F, integral_complex_ofReal] using
      congrArg Complex.ofReal (integral_exp_neg_mul_gammaSubordinatorDensity_eq_exp ha hb ht le_rfl)
  rw [hF0, show G 0 = 1 by simp [G], mul_one] at hconst
  have hbase1 : 1 + w / b ≠ 0 := fun h0 ↦ by
    have hre0 := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.one_re, Complex.div_ofReal_re, Complex.zero_re] at hre0
    linarith [show (0 : ℝ) < 1 + w.re / b by positivity]
  have hinv : (1 + w / b) ^ (α : ℂ) * (1 + w / b) ^ (-(α : ℂ)) = 1 := by
    rw [← Complex.cpow_add _ _ hbase1, add_neg_cancel, Complex.cpow_zero]
  dsimp [F, G, α] at hconst
  simp only [neg_one_mul, one_mul] at hconst
  have hmul := congrArg (· * (1 + w / b) ^ (-((a * t : ℝ) : ℂ))) hconst
  rw [mul_assoc, hinv, mul_one, one_mul] at hmul
  simpa using hmul

/-- Forward-phase angular Fourier transform of `driftedVgDensity a b θ t` for `a, b, t > 0`:
$\int_{-\infty}^\infty e^{i\xi x} p^\theta(t, x)\,\mathrm{d}x =
  (1 - i\xi(\theta/b) + \xi^2/b)^{-at}$. -/
theorem angularFourierPos_driftedVgDensity {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (θ ξ : ℝ) :
    MeasureTheory.angularFourierPos (fun x : ℝ ↦ (driftedVgDensity a b θ t x : ℂ)) ξ =
      (1 - Complex.I * ξ * (θ / b) + (ξ : ℂ) ^ 2 / b) ^ (-(a * t : ℂ)) := by
  let F : ℝ × ℝ → ℂ := fun p ↦
    Complex.exp (Complex.I * (ξ : ℂ) * (p.1 : ℂ)) *
      ((driftedHeatKernelPDE θ p.2 p.1 * gammaSubordinatorDensity a b t p.2 : ℝ) : ℂ)
  have hF_int : Integrable F (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hdom := integrable_uncurry_kernel_mul_gammaSubordinatorDensity
      (measurable_uncurry_driftedHeatKernelPDE θ) (driftedHeatKernelPDE_nonneg θ)
      (integrable_driftedHeatKernelPDE θ) (integral_driftedHeatKernelPDE θ)
      (measurable_driftedHeatKernelPDE θ) ha hb ht
    refine hdom.norm.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hdom.aestronglyMeasurable))
      (ae_of_all _ fun p ↦ ?_)
    dsimp [F]
    rw [norm_mul, show Complex.I * (ξ : ℂ) * (p.1 : ℂ) = ((ξ * p.1 : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs]
  rw [MeasureTheory.angularFourierPos_def]
  have hlhs : (∫ x : ℝ,
        Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) * (driftedVgDensity a b θ t x : ℂ)) =
      ∫ x : ℝ, ∫ s in Ioi (0 : ℝ), F (x, s) := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [driftedVgDensity_of_pos ha hb ht θ x, ← integral_complex_ofReal, ← integral_const_mul]
  rw [hlhs, ← integral_prod F hF_int, integral_prod_symm F hF_int]
  let w : ℂ := (ξ : ℂ) ^ 2 - Complex.I * (ξ : ℂ) * (θ : ℂ)
  have hrhs : (∫ s in Ioi (0 : ℝ), ∫ x : ℝ, F (x, s)) =
      ∫ s in Ioi (0 : ℝ), Complex.exp (-w * s) * (gammaSubordinatorDensity a b t s : ℂ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    have hsplit : (fun x : ℝ ↦ F (x, s)) = fun x : ℝ ↦
        (Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) * (driftedHeatKernelPDE θ s x : ℂ)) *
          (gammaSubordinatorDensity a b t s : ℂ) := by
      ext x; dsimp [F]; rw [Complex.ofReal_mul]; ring
    rw [hsplit, integral_mul_const, ← MeasureTheory.angularFourierPos_def,
      angularFourierPos_driftedHeatKernelPDE hs θ ξ]
    congr 2; dsimp [w]; ring
  have hw_re : 0 ≤ w.re := by
    dsimp [w]
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, mul_zero, sub_zero, sub_self]
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
    exact sq_nonneg ξ
  rw [hrhs, integral_cexp_neg_mul_gammaSubordinatorDensity_eq_cpow ha hb ht hw_re]
  congr 1; dsimp [w]; ring

/-- Characteristic function of the drifted Variance Gamma distribution `driftedVgLaw a b θ t` for
`a, b, t > 0`:
$\mathrm{charFun}(\mathrm{driftedVgLaw}(a, b, \theta, t))(\xi) =
  (1 - i\xi(\theta/b) + \xi^2/b)^{-at}$. -/
theorem charFun_driftedVgLaw {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (θ : ℝ) (ht : 0 < t) (ξ : ℝ) :
    charFun (driftedVgLaw a b θ t) ξ =
      (1 - Complex.I * ξ * (θ / b) + (ξ : ℂ) ^ 2 / b) ^ (-(a * t : ℂ)) := by
  rw [driftedVgLaw_def,
    charFun_withDensity_eq_angularFourierPos (driftedVgDensity_nonneg a b θ t)
      (measurable_driftedVgDensity a b θ t) ξ,
    angularFourierPos_driftedVgDensity ha hb ht θ ξ]

private lemma abs_half_lt_sqrt_add {b : ℝ} (hb : 0 < b) (θ : ℝ) :
    |θ / 2| < Real.sqrt (b + θ ^ 2 / 4) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith [show (θ / 2) ^ 2 = θ ^ 2 / 4 by ring])

/-- **Canonical Variance–Gamma measure identification (drifted case)**: for `a, b, t > 0` and
$\theta \in \mathbb{R}$, `driftedVgLaw a b θ t` equals `ProbabilityTheory.varianceGammaMeasure`
with parameters $(\sqrt{b + \theta^2 / 4},\, \theta / 2,\, a t,\, 0)$. -/
theorem driftedVgLaw_eq_varianceGammaMeasure {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (θ : ℝ) (ht : 0 < t) :
    driftedVgLaw a b θ t =
      ProbabilityTheory.varianceGammaMeasure (Real.sqrt (b + θ ^ 2 / 4)) (θ / 2) (a * t) 0 := by
  have hβ : |θ / 2| < Real.sqrt (b + θ ^ 2 / 4) := abs_half_lt_sqrt_add hb θ
  have hlam : 0 < a * t := mul_pos ha ht
  have := isProbabilityMeasure_driftedVgLaw ha hb θ ht
  have := ProbabilityTheory.isProbabilityMeasure_varianceGammaMeasure hβ hlam 0
  refine Measure.ext_of_charFun (funext fun ξ ↦ ?_)
  rw [charFun_driftedVgLaw ha hb θ ht ξ,
    ProbabilityTheory.charFun_varianceGammaMeasure hβ hlam 0 ξ]
  have hsq : ((Real.sqrt (b + θ ^ 2 / 4) : ℝ) : ℂ) ^ 2 - ((θ / 2 : ℝ) : ℂ) ^ 2 = (b : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]; push_cast; ring
  rw [hsq]; simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul]
  congr 1
  · push_cast; ring
  · simp only [Complex.ofReal_mul]

/-- **Canonical Variance–Gamma measure identification (symmetric case)**: for `a, b, t > 0`,
`vgLaw a b t` equals `ProbabilityTheory.varianceGammaMeasure (Real.sqrt b) 0 (a * t) 0`. -/
theorem vgLaw_eq_varianceGammaMeasure {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    vgLaw a b t = ProbabilityTheory.varianceGammaMeasure (Real.sqrt b) 0 (a * t) 0 := by
  simpa [driftedVgLaw_def, driftedVgDensity_zero_drift, ← vgLaw_def] using
    driftedVgLaw_eq_varianceGammaMeasure ha hb 0 ht

/-- Canonical drifted PDE-scaled Brownian motion
$B^\theta_s(\omega) = \sqrt{2}\,\omega(s) + \theta s$ on Wiener space
$C(\mathbb{R}_{\ge 0}, \mathbb{R})$. -/
@[expose] noncomputable def canonicalDriftedPDEBrownian (θ : ℝ) (s : ℝ≥0) (w : C(ℝ≥0, ℝ)) : ℝ :=
  Real.sqrt 2 * w s + θ * s

theorem canonicalDriftedPDEBrownian_def (θ : ℝ) (s : ℝ≥0) (w : C(ℝ≥0, ℝ)) :
    canonicalDriftedPDEBrownian θ s w = Real.sqrt 2 * w s + θ * s := rfl

@[simp, grind =]
theorem canonicalDriftedPDEBrownian_apply (θ : ℝ) (s : ℝ≥0) (w : C(ℝ≥0, ℝ)) :
    canonicalDriftedPDEBrownian θ s w = Real.sqrt 2 * w s + θ * s := rfl

/-- Canonical drifted Variance Gamma process $X^\theta = B^\theta \circ H$ on
$C(\mathbb{R}_{\ge 0}, \mathbb{R}) \times \mathcal{M}(\mathbb{R}^2)$. -/
@[expose] noncomputable def canonicalDriftedVGProcess (a b θ t : ℝ)
    (w : C(ℝ≥0, ℝ) × Measure (ℝ × ℝ)) : ℝ :=
  subordinatedProcess (canonicalDriftedPDEBrownian θ) (gammaRateSubordinator a b) t w

theorem canonicalDriftedVGProcess_def (a b θ t : ℝ) (w : C(ℝ≥0, ℝ) × Measure (ℝ × ℝ)) :
    canonicalDriftedVGProcess a b θ t w =
      subordinatedProcess (canonicalDriftedPDEBrownian θ) (gammaRateSubordinator a b) t w := rfl

private lemma charFun_drifted_gaussianReal_mul_sqrt_two (θ : ℝ) (s : ℝ≥0) (ξ : ℝ) :
    charFun ((gaussianReal 0 s).map (fun x : ℝ ↦ Real.sqrt 2 * x + θ * s)) ξ =
      Complex.exp (-(s : ℂ) * ((ξ : ℂ) ^ 2 - Complex.I * (ξ : ℂ) * (θ : ℂ))) := by
  have h1 := charFun_map_add_const (μ := (gaussianReal 0 s).map (Real.sqrt 2 * ·)) (θ * (s : ℝ)) ξ
  simp only [RCLike.inner_apply, conj_trivial] at h1
  rw [show (gaussianReal 0 s).map (fun x : ℝ ↦ Real.sqrt 2 * x + θ * s) =
      ((gaussianReal 0 s).map (Real.sqrt 2 * ·)).map (fun y : ℝ ↦ y + θ * s) by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]; rfl,
    h1, charFun_map_mul, mul_comm (Real.sqrt 2) ξ,
    charFun_gaussianReal_zero_mul_sqrt_two s ξ, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- **Subordinated drifted Brownian motion representation on a product space**: for any jointly
measurable standard Brownian motion $W$ (`IsPreBrownianReal W P₁`) and independent Gamma
subordinator $H_t \sim \mathrm{Gamma}(a t, b)$ under $P_2$, the time-changed drifted Brownian
motion $X^\theta_t = \sqrt{2} W_{H_t} + \theta H_t$ has marginal law `driftedVgLaw a b θ t`. -/
theorem map_subordinatedDriftedProcess_prod_eq_driftedVgLaw {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁] {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    {W : ℝ≥0 → Ω₁ → ℝ} (hW_meas : Measurable (Function.uncurry W)) (hW : IsPreBrownianReal W P₁)
    {H : ℝ → Ω₂ → ℝ} {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (θ : ℝ) (ht : 0 < t)
    (hH_meas : Measurable (H t)) (hH : HasLaw (H t) (gammaMeasure (a * t) b) P₂) :
    (P₁.prod P₂).map
        (subordinatedProcess (fun s p₁ ↦ Real.sqrt 2 * W s p₁ + θ * s) H t) =
      driftedVgLaw a b θ t := by
  have : IsProbabilityMeasure (driftedVgLaw a b θ t) :=
    isProbabilityMeasure_driftedVgLaw ha hb θ ht
  refine Measure.ext_of_charFun (funext fun ξ ↦ ?_)
  let X : Ω₁ × Ω₂ → ℝ := fun p ↦ Real.sqrt 2 * W (Real.toNNReal (H t p.2)) p.1 +
    θ * (Real.toNNReal (H t p.2) : ℝ)
  have hX_meas : Measurable X :=
    (measurable_const.mul (hW_meas.comp ((hH_meas.comp measurable_snd).real_toNNReal.prodMk
      measurable_fst))).add
      (measurable_const.mul ((hH_meas.comp measurable_snd).real_toNNReal.coe_nnreal_real))
  let F : Ω₁ × Ω₂ → ℂ := fun p ↦ Complex.exp ((ξ : ℂ) * (X p : ℂ) * Complex.I)
  have hF_int : Integrable F (P₁.prod P₂) :=
    Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop : Measurable F)) 1
      (ae_of_all _ fun p ↦ by
        simpa [F, mul_assoc, mul_comm, mul_left_comm] using
          (Complex.norm_exp_ofReal_mul_I (ξ * X p)).le)
  rw [show subordinatedProcess (fun s p₁ ↦ Real.sqrt 2 * W s p₁ + θ * s) H t = X from rfl,
    charFun_apply_real, integral_map hX_meas.aemeasurable (by fun_prop),
    integral_prod_symm F hF_int]
  let w : ℂ := (ξ : ℂ) ^ 2 - Complex.I * (ξ : ℂ) * (θ : ℂ)
  have hinner : ∀ p₂ : Ω₂, (∫ p₁ : Ω₁, F (p₁, p₂) ∂P₁) =
      Complex.exp (-w * ((Real.toNNReal (H t p₂) : ℝ) : ℂ)) := fun p₂ ↦ by
    let s : ℝ≥0 := Real.toNNReal (H t p₂)
    have hWs_meas : Measurable (W s) := hW_meas.comp (measurable_const.prodMk measurable_id)
    have hmap : ∫ p₁ : Ω₁, F (p₁, p₂) ∂P₁ =
        charFun ((P₁.map (W s)).map (fun x : ℝ ↦ Real.sqrt 2 * x + θ * s)) ξ := by
      rw [charFun_apply_real,
        integral_map (by fun_prop : Measurable (fun x : ℝ ↦ Real.sqrt 2 * x + θ * s)).aemeasurable
          (by fun_prop), integral_map hWs_meas.aemeasurable (by fun_prop)]
    rw [hmap, (hW.hasLaw_eval s).map_eq, charFun_drifted_gaussianReal_mul_sqrt_two θ s ξ]
    congr 1; dsimp [w, s, Real.toNNReal]; ring
  simp_rw [hinner]
  rw [← integral_map hH_meas.aemeasurable
    (f := fun y : ℝ ↦ Complex.exp (-w * ((Real.toNNReal y : ℝ) : ℂ))) (by fun_prop),
    hH.map_eq, TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi (mul_pos ha ht) hb]
  have hcongr : ∫ y in Ioi (0 : ℝ),
      (b ^ (a * t) / Real.Gamma (a * t) * y ^ (a * t - 1) * Real.exp (-(b * y))) •
        Complex.exp (-w * ((Real.toNNReal y : ℝ) : ℂ)) =
      ∫ y in Ioi (0 : ℝ), Complex.exp (-w * y) * (gammaSubordinatorDensity a b t y : ℂ) :=
    setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ by
      rw [Complex.real_smul, Real.coe_toNNReal y hy.le, ← neg_mul b y,
        ← gammaSubordinatorDensity_of_pos ha hb ht hy, mul_comm]
  have hw_re : 0 ≤ w.re := by
    dsimp [w]
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, mul_zero, sub_zero, sub_self]
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
    exact sq_nonneg ξ
  rw [hcongr, integral_cexp_neg_mul_gammaSubordinatorDensity_eq_cpow ha hb ht hw_re,
    charFun_driftedVgLaw ha hb θ ht ξ]
  congr 1; dsimp [w]; ring

/-- Marginal law of `canonicalDriftedVGProcess a b θ t` equals `driftedVgLaw a b θ t` for
`a, b, t > 0`. -/
theorem map_canonicalDriftedVGProcess_eq_driftedVgLaw {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (θ : ℝ) (ht : 0 < t) :
    (canonicalVGLaw a b).map (canonicalDriftedVGProcess a b θ t) = driftedVgLaw a b θ t := by
  rcases exists_measurable_gammaRateSubordinator ha hb ht with ⟨H', hH'_meas, hae_sub, hH'_law⟩
  have hae : (canonicalDriftedVGProcess a b θ t) =ᵐ[canonicalVGLaw a b]
      subordinatedProcess (fun s p₁ ↦ Real.sqrt 2 * p₁ s + θ * s) (fun _ ↦ H') t := by
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := canonicalWienerMeasure)
      (ν := gammaRateSubordinatorLaw a b)).ae hae_sub] with w hw
    simp only [canonicalDriftedVGProcess_def, subordinatedProcess_def,
      canonicalDriftedPDEBrownian_def, hw]
  rw [Measure.map_congr hae]
  exact map_subordinatedDriftedProcess_prod_eq_driftedVgLaw
    (by fun_prop : Continuous fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦ p.2 p.1).measurable
    isPreBrownianReal_eval_canonicalWienerMeasure ha hb θ ht hH'_meas hH'_law

/-- **Difference-of-Gamma-subordinators representation of the drifted Variance Gamma process**:
for `a, b, t > 0` and $\theta \in \mathbb{R}$, the difference $G^\theta_t - L^\theta_t$ of two
independent Gamma subordinators with parameters $(a, \sqrt{\theta^2/4 + b} - \theta/2)$ and
$(a, \sqrt{\theta^2/4 + b} + \theta/2)$ has marginal law `driftedVgLaw a b θ t`. -/
theorem map_sub_driftedGammaRateSubordinator_eq_driftedVgLaw {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (θ : ℝ) (ht : 0 < t) :
    ((gammaRateSubordinatorLaw a (driftedGammaRatePos b θ)).prod
        (gammaRateSubordinatorLaw a (driftedGammaRateNeg b θ))).map
      (fun w : Measure (ℝ × ℝ) × Measure (ℝ × ℝ) ↦
        gammaRateSubordinator a (driftedGammaRatePos b θ) t w.1 -
          gammaRateSubordinator a (driftedGammaRateNeg b θ) t w.2) =
      driftedVgLaw a b θ t := by
  have := isProbabilityMeasure_driftedVgLaw ha hb θ ht
  refine Measure.ext_of_charFun (funext fun ξ ↦ ?_)
  rw [charFun_map_sub_gammaRateSubordinator ha (driftedGammaRatePos_pos hb θ)
      (driftedGammaRateNeg_pos hb θ) ht ξ,
    ← cpow_driftedGammaRate hb a t θ ξ, charFun_driftedVgLaw ha hb θ ht ξ]

end DriftedVGProcess

/-! ### 5. Initial Dirac Weak Convergence as $t \to 0^+$ -/

section DiracInitialConvergence

/-- Bundled `ProbabilityMeasure ℝ` corresponding to `vgLaw a b t` for `a, b, t > 0`. -/
@[expose] noncomputable def vgProbMeasure (a b t : ℝ) (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    ProbabilityMeasure ℝ :=
  ⟨vgLaw a b t, isProbabilityMeasure_vgLaw ha hb ht⟩

theorem vgProbMeasure_def (a b t : ℝ) (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    vgProbMeasure a b t ha hb ht = ⟨vgLaw a b t, isProbabilityMeasure_vgLaw ha hb ht⟩ := rfl

/-- Bundled `ProbabilityMeasure ℝ` corresponding to `driftedVgLaw a b θ t` for `a, b, t > 0`. -/
@[expose] noncomputable def driftedVgProbMeasure (a b θ t : ℝ)
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) : ProbabilityMeasure ℝ :=
  ⟨driftedVgLaw a b θ t, isProbabilityMeasure_driftedVgLaw ha hb θ ht⟩

theorem driftedVgProbMeasure_def (a b θ t : ℝ) (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    driftedVgProbMeasure a b θ t ha hb ht =
      ⟨driftedVgLaw a b θ t, isProbabilityMeasure_driftedVgLaw ha hb θ ht⟩ := rfl

private lemma tendsto_probMeasure_dirac_of_charFun {μ : ℕ → ProbabilityMeasure ℝ}
    (a : ℝ) {t : ℕ → ℝ} (ht0 : Tendsto t atTop (𝓝 0))
    (hcf : ∀ ξ : ℝ, ∃ z : ℂ, z ≠ 0 ∧ ∀ n, charFun (μ n : Measure ℝ) ξ =
      z ^ (-((a : ℂ) * (t n : ℂ)))) :
    Tendsto μ atTop (𝓝 ⟨Measure.dirac 0, inferInstance⟩) := by
  refine MeasureTheory.ProbabilityMeasure.tendsto_of_tendsto_charFun fun ξ ↦ ?_
  simp only [ProbabilityMeasure.coe_mk, charFun_dirac, RCLike.inner_apply, conj_trivial,
    mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  rcases hcf ξ with ⟨z, hz, hzn⟩
  have hexp : Tendsto (fun n ↦ -((a : ℂ) * (t n : ℂ))) atTop (𝓝 (0 : ℂ)) :=
    ((Complex.continuous_ofReal.tendsto 0).comp
      (by simpa using (ht0.const_mul a).neg : Tendsto (fun n ↦ -(a * t n)) atTop (𝓝 0))).congr
      fun n ↦ by simp
  have hlim : Tendsto (fun n ↦ z ^ (-((a : ℂ) * (t n : ℂ)))) atTop (𝓝 (z ^ (0 : ℂ))) :=
    ((continuous_id.const_cpow (Or.inl hz)).tendsto 0).comp hexp
  rw [Complex.cpow_zero] at hlim
  exact hlim.congr fun n ↦ (hzn n).symm

/-- **Initial Dirac weak convergence for the drifted Variance Gamma process**: for any positive
time sequence $t_n \to 0^+$, `driftedVgProbMeasure a b θ (t n)` converges weakly to the Dirac
mass $\delta_0$. -/
theorem tendsto_driftedVgProbMeasure_dirac {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (θ : ℝ)
    {t : ℕ → ℝ} (ht : ∀ n, 0 < t n) (ht0 : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun n ↦ driftedVgProbMeasure a b θ (t n) ha hb (ht n)) atTop
      (𝓝 ⟨Measure.dirac 0, inferInstance⟩) := by
  refine tendsto_probMeasure_dirac_of_charFun a ht0 fun ξ ↦
    ⟨1 - Complex.I * ξ * (θ / b) + (ξ : ℂ) ^ 2 / b, ?_, fun n ↦ ?_⟩
  · intro h0
    have hre0 := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.div_ofReal_re,
      Complex.div_ofReal_im, Complex.zero_re, zero_mul, mul_zero, sub_zero, zero_div,
      sub_self] at hre0
    rw [← Complex.ofReal_pow, Complex.ofReal_re] at hre0
    linarith [show (0 : ℝ) < 1 + ξ ^ 2 / b by positivity]
  · rw [driftedVgProbMeasure_def, ProbabilityMeasure.coe_mk, charFun_driftedVgLaw ha hb θ (ht n) ξ]

/-- **Initial Dirac weak convergence for the symmetric Variance Gamma process**: for any positive
time sequence $t_n \to 0^+$, `vgProbMeasure a b (t n)` converges weakly to the Dirac mass
$\delta_0$. -/
theorem tendsto_vgProbMeasure_dirac {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {t : ℕ → ℝ} (ht : ∀ n, 0 < t n) (ht0 : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun n ↦ vgProbMeasure a b (t n) ha hb (ht n)) atTop
      (𝓝 ⟨Measure.dirac 0, inferInstance⟩) := by
  refine tendsto_probMeasure_dirac_of_charFun a ht0 fun ξ ↦ ⟨1 + (ξ : ℂ) ^ 2 / b, ?_, fun n ↦ ?_⟩
  · intro h0
    have hre0 := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.one_re, Complex.div_ofReal_re, Complex.zero_re] at hre0
    rw [← Complex.ofReal_pow, Complex.ofReal_re] at hre0
    linarith [show (0 : ℝ) < 1 + ξ ^ 2 / b by positivity]
  · rw [vgProbMeasure_def, ProbabilityMeasure.coe_mk, charFun_vgLaw ha hb (ht n) ξ]

end DiracInitialConvergence

/-- Joint non-vacuity witness for the symmetric and drifted Variance Gamma laws, canonical
subordinated processes, Gamma-difference decompositions, and `varianceGammaMeasure` bridges. -/
theorem witness_varianceGammaProcess :
    IsProbabilityMeasure (vgLaw 2 1 1) ∧ IsProbabilityMeasure (driftedVgLaw 2 1 1 1) ∧
      vgLaw 2 1 1 = ProbabilityTheory.varianceGammaMeasure 1 0 2 0 ∧
      driftedVgLaw 2 1 1 1 =
        ProbabilityTheory.varianceGammaMeasure (Real.sqrt (5 / 4)) (1 / 2) 2 0 ∧
      (canonicalVGLaw 2 1).map (canonicalVGProcess 2 1 1) = vgLaw 2 1 1 ∧
      (canonicalVGLaw 2 1).map (canonicalDriftedVGProcess 2 1 1 1) = driftedVgLaw 2 1 1 1 := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have h1 : (0 : ℝ) < 1 := by norm_num
  refine ⟨isProbabilityMeasure_vgLaw h2 h1 h1, isProbabilityMeasure_driftedVgLaw h2 h1 1 h1,
    by simpa using vgLaw_eq_varianceGammaMeasure h2 h1 h1, ?_,
    map_canonicalVGProcess_eq_vgLaw h2 h1 h1,
    map_canonicalDriftedVGProcess_eq_driftedVgLaw h2 h1 1 h1⟩
  convert driftedVgLaw_eq_varianceGammaMeasure h2 h1 1 h1 using 2 <;> norm_num

end Papers.arxiv_2210_09816
