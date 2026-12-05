module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arya Akhavan, Evgenii Chzhen, Massimiliano
   Pontil, Alexandre B. Tsybakov, "A gradient estimator via L1-randomization for online
   zero-order optimization with two point feedback", arXiv:2205.13910,
   https://arxiv.org/abs/2205.13910. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2205_13910.Defs
public import Papers.arxiv_2205_13910.L1Geometry
public import TauCeti.Analysis.SpecialFunctions.CantorFunction
public import TauCeti.Probability.Distributions.Laplace.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2205_13910.IntegrationByParts
import Papers.arxiv_2205_13910.L1Distributions
import TauCeti.Analysis.Calculus.BumpFunction.SmoothApprox
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Probability.Concentration.EfronStein
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Moments.Variance

/-!
# Weighted Poincaré Inequalities and Estimator Variance Bounds on $\partial B_1^d$

Formalization of the one-dimensional weighted Poincaré inequality for the centered unit-scale
Laplace law (together with the Cantor-function counterexample to the literal continuous a.e.
differentiable statement), the weighted Poincaré inequality on the unit $\ell_1$-sphere
$\partial B_1^d$, and the resulting second-moment bounds for the two-point gradient estimator
`l1TwoPointEst` under canceling and adversarial noise.

## Main declarations

- `lem_talagrand_counterexample`: counterexample using `TauCeti.cantorFunction` showing that
  continuity and a.e. differentiability do not suffice for the 1D Laplace Poincaré inequality.
- `laplace_poincare_1d_of_intervalIntegral`, `laplace_poincare_1d_of_lipschitz`,
  `laplace_poincare_1d_of_contDiff`: 1D Laplace weighted Poincaré inequalities under interval
  FTC, Lipschitz, and $C^1$ hypotheses.
- `var_uniformL1SphereMeasure_le_contDiff`, `var_uniformL1SphereMeasure_le_lipschitz`,
  `var_uniformL1SphereMeasure_le_twelve`, `var_uniformL1SphereMeasure_le_twelve_of_isLpLipschitz`:
  weighted Poincaré inequalities on $\partial B_1^d$ for $d \ge 3$.
- `integrable_lpNorm_l1TwoPointEst_sq_noNoise`, `integral_lpNorm_l1TwoPointEst_sq_le_noNoise`,
  `integral_lpNorm_l1TwoPointEst_sq_le_canceling`,
  `integral_lpNorm_l1TwoPointEst_sq_le_noisy`: squared $\ell_{p^*}$-norm bounds for
  `l1TwoPointEst` under no noise, canceling noise, and independent bounded-second-moment noise.

## Source correspondence

- `neurips_submission.tex` (`arXiv:2205.13910`):
  Section 4 (, `\eqref{eq:bound_to_use_for_variance}`, )
  and Appendix.

## Formalization Notes

-  states only continuity, a.e. differentiability, integrability of
  $|g|$ and $|g'|$, and boundary decay $\lim_{|w| \to \infty} g(w) e^{-|w|} = 0$, which admits
  `TauCeti.cantorFunction` as a counterexample (`lem_talagrand_counterexample`). The inequality
  holds once the fundamental theorem of calculus holds on compact intervals (in particular for
  Lipschitz or $C^1$ functions).
- In the proof of , the Jacobian transpose in $\nabla(G \circ T)$
  and the radial factor $F(w) = \|w\|_1^{1/2} G(T(w))$ are corrected by applying Efron–Stein
  directly to $F_0(w) = G(T(w))$ and using the exact orthogonal projection identity on
  $\partial B_1^d$.
-/

open MeasureTheory Set Filter ProbabilityTheory
open scoped ContDiff ENNReal NNReal RealInnerProductSpace BigOperators Topology

namespace Papers.arxiv_2205_13910

public section

variable {d : ℕ}

/-! ### Section 1: 1D Laplace Weighted Poincaré Inequality and Counterexample -/

/-- Counterexample showing that continuity, a.e. differentiability, Laplace integrability of
`|g|` and `|deriv g|`, and decay of `g w * Real.exp (-|w|)` at infinity do not suffice for the
1D Laplace Poincaré inequality: `TauCeti.cantorFunction` satisfies all stated hypotheses with
`deriv g = 0` almost everywhere while `0 < variance g (laplaceMeasure 0 1)`. -/
theorem lem_talagrand_counterexample :
    let g : ℝ → ℝ := TauCeti.cantorFunction
    Continuous g ∧
      (∀ᵐ w ∂volume, DifferentiableAt ℝ g w) ∧
      Integrable (fun w ↦ |g w|) (TauCeti.Probability.laplaceMeasure 0 1) ∧
      Integrable (fun w ↦ |deriv g w|) (TauCeti.Probability.laplaceMeasure 0 1) ∧
      Tendsto (fun w ↦ g w * Real.exp (-|w|)) (cocompact ℝ) (𝓝 0) ∧
      4 * ∫ w, (deriv g w) ^ 2 ∂TauCeti.Probability.laplaceMeasure 0 1 <
        ProbabilityTheory.variance g (TauCeti.Probability.laplaceMeasure 0 1) := by
  intro g
  let μ := TauCeti.Probability.laplaceMeasure 0 1
  let _ : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure one_pos 0
  have hac : μ ≪ volume := by
    dsimp [μ]
    rw [TauCeti.Probability.laplaceMeasure_eq_withDensity]
    exact withDensity_absolutelyContinuous _ _
  have hderiv_ae : ∀ᵐ w ∂μ, deriv g w = 0 := by
    filter_upwards [hac TauCeti.ae_hasDerivAt_cantorFunction] with w hw
    exact hw.deriv
  have hg_int : Integrable (fun w ↦ |g w|) μ := by
    refine Integrable.of_bound
      (continuous_abs.comp TauCeti.continuous_cantorFunction).aestronglyMeasurable 1
      (Eventually.of_forall fun w ↦ ?_)
    rw [Real.norm_eq_abs, abs_abs, abs_of_nonneg (TauCeti.cantorFunction_nonneg w)]
    exact TauCeti.cantorFunction_le_one w
  have hderiv_int : Integrable (fun w ↦ |deriv g w|) μ := by
    refine (integrable_zero ℝ ℝ μ).congr ?_
    filter_upwards [hderiv_ae] with w hw
    simp [hw]
  have hderiv_sq_int : ∫ w, (deriv g w) ^ 2 ∂μ = 0 := by
    have h0 : (fun w ↦ (deriv g w) ^ 2) =ᵐ[μ] 0 := by
      filter_upwards [hderiv_ae] with w hw
      simp [hw]
    rw [integral_congr_ae h0]
    simp
  have htend : Tendsto (fun w ↦ g w * Real.exp (-|w|)) (cocompact ℝ) (𝓝 0) := by
    have hnorm : Tendsto (fun w : ℝ ↦ |w|) (cocompact ℝ) atTop :=
      (tendsto_norm_cocompact_atTop (E := ℝ)).congr fun w ↦ Real.norm_eq_abs w
    have hexp : Tendsto (fun w : ℝ ↦ Real.exp (-|w|)) (cocompact ℝ) (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hnorm)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) ?_ hexp)
    intro w
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le,
      abs_of_nonneg (TauCeti.cantorFunction_nonneg w)]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (TauCeti.cantorFunction_le_one w)
  have hvar_pos : 0 < ProbabilityTheory.variance g μ := by
    refine lt_of_le_of_ne (ProbabilityTheory.variance_nonneg g μ) (fun h0 ↦ ?_)
    have hg_lp : MemLp g 2 μ :=
      memLp_of_bounded (Eventually.of_forall fun w ↦
        ⟨TauCeti.cantorFunction_nonneg w, TauCeti.cantorFunction_le_one w⟩)
        TauCeti.continuous_cantorFunction.aestronglyMeasurable 2
    have hae := ProbabilityTheory.ae_eq_integral_of_variance_eq_zero hg_lp h0.symm
    set c : ℝ := ∫ w, g w ∂μ
    have hzero_set : μ {w | g w ≠ c} = 0 := ae_iff.mp hae
    have h_nonneg : ∃ w₁ ∈ Iic (0 : ℝ), g w₁ = c := by
      by_contra hnone
      push Not at hnone
      have hsub : Iic (0 : ℝ) ⊆ {w | g w ≠ c} := fun w hw ↦ hnone w hw
      have hmeas0 : μ (Iic (0 : ℝ)) = 0 := measure_mono_null hsub hzero_set
      have hreal := TauCeti.Probability.measureReal_Iic_laplaceMeasure_of_le
        (μ := 0) (b := 1) one_pos le_rfl
      change μ.real (Iic 0) = _ at hreal
      rw [Measure.real_def, hmeas0] at hreal
      simp at hreal
    have h_ge_one : ∃ w₂ ∈ Ioi (1 : ℝ), g w₂ = c := by
      by_contra hnone
      push Not at hnone
      have hsub : Ioi (1 : ℝ) ⊆ {w | g w ≠ c} := fun w hw ↦ hnone w hw
      have hmeas0 : μ (Ioi (1 : ℝ)) = 0 := measure_mono_null hsub hzero_set
      have hreal := TauCeti.Probability.measureReal_Ioi_laplaceMeasure
        (μ := 0) (b := 1) one_pos (by norm_num : (0 : ℝ) ≤ 1)
      change μ.real (Ioi 1) = _ at hreal
      rw [Measure.real_def, hmeas0] at hreal
      simp at hreal
      have hpos : 0 < Real.exp (-1) / 2 := by positivity
      linarith
    obtain ⟨w₁, hw₁, hc1⟩ := h_nonneg
    obtain ⟨w₂, hw₂, hc2⟩ := h_ge_one
    have h0' : g w₁ = 0 := TauCeti.cantorFunction_of_nonpos hw₁
    have h1' : g w₂ = 1 := TauCeti.cantorFunction_of_one_le hw₂.le
    linarith
  refine ⟨TauCeti.continuous_cantorFunction,
    TauCeti.ae_hasDerivAt_cantorFunction.mono fun _ hw ↦ hw.differentiableAt,
    hg_int, hderiv_int, htend, ?_⟩
  rw [hderiv_sq_int, mul_zero]
  exact hvar_pos

private theorem lintegral_Ioi_laplace_poincare_half {g g' : ℝ → ℝ}
    (hg' : Measurable g')
    (hftc : ∀ a b : ℝ, a ≤ b →
      IntervalIntegrable g' volume a b ∧ g b - g a = ∫ t in a..b, g' t)
    (hint : Integrable (fun w ↦ g' w ^ 2) (TauCeti.Probability.laplaceMeasure 0 1)) :
    ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal ((g x - g 0) ^ 2 * Real.exp (-x)) ≤
      4 * ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (g' t ^ 2 * Real.exp (-t)) := by
  have hint_vol : Integrable (fun t : ℝ ↦ Real.exp (-|t|) * g' t ^ 2) volume := by
    have h1 := ((TauCeti.Probability.integrable_laplaceMeasure_iff 0 1).mp hint).const_mul 2
    refine h1.congr (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [TauCeti.Probability.laplacePDFReal_of_pos one_pos, smul_eq_mul]
    simp only [mul_one, sub_zero, div_one]; ring
  have hpoint : ∀ x ∈ Ioi (0 : ℝ),
      ENNReal.ofReal ((g x - g 0) ^ 2 * Real.exp (-x)) ≤
        ∫⁻ t in Ioi (0 : ℝ),
          (if t ≤ x then ENNReal.ofReal (Real.exp (-x / 2)) else 0) *
            ENNReal.ofReal (2 * Real.exp (-t / 2) * g' t ^ 2) := by
    intro x hx
    have hx_pos : 0 < x := hx
    let μx : Measure ℝ := volume.restrict (Ioc (0 : ℝ) x)
    let u : ℝ → ℝ := fun t ↦ Real.exp (t / 4)
    let v : ℝ → ℝ := fun t ↦ Real.exp (-t / 4) * g' t
    have hu_lp : MemLp u 2 μx := by
      have : IsFiniteMeasure μx := ⟨by
        dsimp [μx]; rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
      refine MemLp.of_bound
        (by fun_prop : Continuous u).aestronglyMeasurable (Real.exp (x / 4))
        (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (by linarith [ht.2])
    have hv_meas : Measurable v :=
      (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-t / 4)).measurable.mul hg'
    have hv_sq_int : Integrable (fun t ↦ v t ^ 2) μx := by
      refine ((hint_vol.const_mul (Real.exp (x / 2))).restrict).mono'
        (hv_meas.pow_const 2).aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hv_eq : v t ^ 2 = Real.exp (t / 2) * (Real.exp (-|t|) * g' t ^ 2) := by
        dsimp [v]; rw [abs_of_pos ht.1, mul_pow, ← Real.exp_nat_mul, ← mul_assoc, ← Real.exp_add]
        congr 2; ring
      rw [hv_eq]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [ht.2]))
        (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
    have hv_lp : MemLp v 2 μx :=
      (memLp_two_iff_integrable_sq hv_meas.aestronglyMeasurable).mpr hv_sq_int
    have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hu_lp hv_lp
    have hdiff : g x - g 0 = ∫ t, u t * v t ∂μx := by
      have h1 := (hftc 0 x hx_pos.le).2
      rw [intervalIntegral.integral_of_le hx_pos.le] at h1
      rw [h1]
      refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
      dsimp [u, v]
      rw [← mul_assoc, ← Real.exp_add, show t / 4 + -t / 4 = 0 by ring, Real.exp_zero, one_mul]
    have hu_sq : ∫ t, u t ^ 2 ∂μx ≤ 2 * Real.exp (x / 2) := by
      have hanti : ∀ t ∈ uIcc (0 : ℝ) x,
          HasDerivAt (fun s : ℝ ↦ 2 * Real.exp (s / 2)) (Real.exp (t / 2)) t := fun t _ ↦ by
        simpa [mul_assoc, mul_comm, mul_left_comm] using
          ((hasDerivAt_id t).div_const 2).exp.const_mul 2
      have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hanti
        ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (t / 2)).intervalIntegrable 0 x)
      rw [intervalIntegral.integral_of_le hx_pos.le] at hi
      have heq : ∫ t, u t ^ 2 ∂μx = ∫ t in Ioc 0 x, Real.exp (t / 2) :=
        setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by
          dsimp [u]; rw [← Real.exp_nat_mul]; congr 1; ring
      rw [heq, hi]; simp only [zero_div, Real.exp_zero]; linarith
    have hprod_bound : (g x - g 0) ^ 2 ≤ (2 * Real.exp (x / 2)) * ∫ t, v t ^ 2 ∂μx := by
      rw [hdiff]
      exact hcs.trans (mul_le_mul_of_nonneg_right hu_sq (integral_nonneg fun _ ↦ sq_nonneg _))
    have hv2 : ∀ t, v t ^ 2 = Real.exp (-t / 2) * g' t ^ 2 := fun t ↦ by
      dsimp [v]; rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
    have hmul_exp : (g x - g 0) ^ 2 * Real.exp (-x) ≤
        ∫ t, 2 * Real.exp (-x / 2) * (Real.exp (-t / 2) * g' t ^ 2) ∂μx := by
      refine (mul_le_mul_of_nonneg_right hprod_bound (Real.exp_pos (-x)).le).trans_eq ?_
      simp_rw [hv2, integral_const_mul]
      rw [show 2 * Real.exp (x / 2) * (∫ t, Real.exp (-t / 2) * g' t ^ 2 ∂μx) * Real.exp (-x) =
          2 * (Real.exp (x / 2) * Real.exp (-x)) * ∫ t, Real.exp (-t / 2) * g' t ^ 2 ∂μx by ring,
        ← Real.exp_add, show x / 2 + -x = -x / 2 by ring]
    have hv_int_exp :
        Integrable (fun t ↦ 2 * Real.exp (-x / 2) * (Real.exp (-t / 2) * g' t ^ 2)) μx := by
      simpa [hv2] using hv_sq_int.const_mul (2 * Real.exp (-x / 2))
    have hμx_eq : μx = (volume.restrict (Ioi (0 : ℝ))).restrict (Iic x) := by
      dsimp [μx]; rw [Measure.restrict_restrict measurableSet_Iic, Set.Iic_inter_Ioi]
    have h_Ioi : ∫ t, 2 * Real.exp (-x / 2) * (Real.exp (-t / 2) * g' t ^ 2) ∂μx =
        ∫ t in Ioi (0 : ℝ), (Iic x).indicator
          (fun t ↦ 2 * Real.exp (-x / 2) * (Real.exp (-t / 2) * g' t ^ 2)) t := by
      rw [hμx_eq]; exact (integral_indicator measurableSet_Iic).symm
    have h_Ioi_int : IntegrableOn ((Iic x).indicator
        (fun t ↦ 2 * Real.exp (-x / 2) * (Real.exp (-t / 2) * g' t ^ 2)))
        (Ioi 0) volume := by
      rw [IntegrableOn, integrable_indicator_iff measurableSet_Iic]
      change Integrable _ ((volume.restrict (Ioi (0 : ℝ))).restrict (Iic x))
      rwa [← hμx_eq]
    have h_ofReal := ENNReal.ofReal_le_ofReal hmul_exp
    rw [h_Ioi, ofReal_integral_eq_lintegral_ofReal h_Ioi_int (Eventually.of_forall fun t ↦ by
      by_cases ht : t ≤ x
      · simp only [Set.indicator_of_mem (mem_Iic.mpr ht)]; positivity
      · simp [Set.indicator_of_notMem (mem_Iic.not.mpr ht)])] at h_ofReal
    refine h_ofReal.trans_eq (setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_)
    by_cases ht : t ≤ x
    · simp only [ht, ↓reduceIte, Set.indicator_of_mem (mem_Iic.mpr ht)]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]; congr 1; ring
    · simp [ht]
  calc
    ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal ((g x - g 0) ^ 2 * Real.exp (-x))
        ≤ ∫⁻ x in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ),
            (if t ≤ x then ENNReal.ofReal (Real.exp (-x / 2)) else 0) *
              ENNReal.ofReal (2 * Real.exp (-t / 2) * g' t ^ 2) :=
          setLIntegral_mono_ae' measurableSet_Ioi (Eventually.of_forall hpoint)
    _ = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x in Ioi (0 : ℝ),
          (if t ≤ x then ENNReal.ofReal (Real.exp (-x / 2)) else 0) *
            ENNReal.ofReal (2 * Real.exp (-t / 2) * g' t ^ 2) := by
          refine lintegral_lintegral_swap ?_
          have hm1 : Measurable fun p : ℝ × ℝ ↦
              if p.2 ≤ p.1 then ENNReal.ofReal (Real.exp (-p.1 / 2)) else 0 :=
            Measurable.ite (measurableSet_le measurable_snd measurable_fst)
              (ENNReal.measurable_ofReal.comp
                (by fun_prop : Continuous fun p : ℝ × ℝ ↦ Real.exp (-p.1 / 2)).measurable)
              measurable_const
          have hm2 : Measurable fun p : ℝ × ℝ ↦
              ENNReal.ofReal (2 * Real.exp (-p.2 / 2) * g' p.2 ^ 2) :=
            ENNReal.measurable_ofReal.comp ((measurable_const.mul
              ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-t / 2)).measurable.comp
                measurable_snd)).mul ((hg'.comp measurable_snd).pow_const 2))
          exact (hm1.mul hm2).aemeasurable
    _ = ∫⁻ t in Ioi (0 : ℝ),
          (∫⁻ x in Ici t, ENNReal.ofReal (Real.exp (-x / 2))) *
            ENNReal.ofReal (2 * Real.exp (-t / 2) * g' t ^ 2) := by
          refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
          have hm_ite : Measurable fun x : ℝ ↦
              if t ≤ x then ENNReal.ofReal (Real.exp (-x / 2)) else 0 :=
            Measurable.ite (measurableSet_le measurable_const measurable_id)
              (ENNReal.measurable_ofReal.comp
                (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-x / 2)).measurable)
              measurable_const
          rw [lintegral_mul_const _ hm_ite]
          congr 1
          have heq_ind : (fun x ↦ if t ≤ x then ENNReal.ofReal (Real.exp (-x / 2)) else 0) =
              (Ici t).indicator fun x ↦ ENNReal.ofReal (Real.exp (-x / 2)) := by
            ext x; by_cases hx : t ≤ x <;> simp [hx]
          rw [heq_ind, lintegral_indicator measurableSet_Ici,
            Measure.restrict_restrict measurableSet_Ici,
            Set.inter_eq_left.mpr (fun x hx ↦ lt_of_lt_of_le (ht : 0 < t) hx)]
    _ = ∫⁻ t in Ioi (0 : ℝ), 4 * ENNReal.ofReal (g' t ^ 2 * Real.exp (-t)) := by
          refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
          have hint_exp :
              IntegrableOn (fun x : ℝ ↦ Real.exp ((-1 / 2 : ℝ) * x)) (Ioi t) volume :=
            integrableOn_exp_mul_Ioi (by norm_num : (-1 / 2 : ℝ) < 0) t
          have hl1 : ∫⁻ x in Ici t, ENNReal.ofReal (Real.exp (-x / 2)) =
              ENNReal.ofReal (2 * Real.exp (-t / 2)) := by
            rw [Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
            have hcongr : ∫⁻ x in Ioi t, ENNReal.ofReal (Real.exp (-x / 2)) =
                ∫⁻ x in Ioi t, ENNReal.ofReal (Real.exp ((-1 / 2 : ℝ) * x)) :=
              setLIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by congr 1; ring_nf
            rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint_exp
              (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le),
              integral_exp_mul_Ioi (by norm_num : (-1 / 2 : ℝ) < 0) t]
            congr 1; ring_nf
          have hexp : Real.exp (-t / 2) * Real.exp (-t / 2) = Real.exp (-t) := by
            rw [← Real.exp_add]; ring_nf
          rw [hl1, ← ENNReal.ofReal_mul (by positivity),
            show (2 * Real.exp (-t / 2)) * (2 * Real.exp (-t / 2) * g' t ^ 2) =
                4 * (g' t ^ 2 * Real.exp (-t)) by
              calc (2 * Real.exp (-t / 2)) * (2 * Real.exp (-t / 2) * g' t ^ 2)
                  = 4 * (g' t ^ 2 * (Real.exp (-t / 2) * Real.exp (-t / 2))) := by ring
                _ = 4 * (g' t ^ 2 * Real.exp (-t)) := by rw [hexp],
            ENNReal.ofReal_mul (by norm_num)]
          norm_num
    _ = 4 * ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (g' t ^ 2 * Real.exp (-t)) :=
          lintegral_const_mul _ (ENNReal.measurable_ofReal.comp ((hg'.pow_const 2).mul
            (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-t)).measurable))

/-- 1D Laplace weighted Poincaré inequality: if `g` and `g'` are
measurable, satisfy the fundamental theorem of calculus on every compact interval `[a, b]`, and
`g' ^ 2` is integrable under `laplaceMeasure 0 1`, then `g ∈ L²(laplaceMeasure 0 1)` and
`variance g (laplaceMeasure 0 1) ≤ 4 * ∫ w, g' w ^ 2 ∂laplaceMeasure 0 1`. -/
theorem laplace_poincare_1d_of_intervalIntegral {g g' : ℝ → ℝ}
    (hg : Measurable g) (hg' : Measurable g')
    (hftc : ∀ a b : ℝ, a ≤ b →
      IntervalIntegrable g' volume a b ∧ g b - g a = ∫ t in a..b, g' t)
    (hint : Integrable (fun w ↦ g' w ^ 2) (TauCeti.Probability.laplaceMeasure 0 1)) :
    MemLp g 2 (TauCeti.Probability.laplaceMeasure 0 1) ∧
      ProbabilityTheory.variance g (TauCeti.Probability.laplaceMeasure 0 1) ≤
        4 * ∫ w, g' w ^ 2 ∂TauCeti.Probability.laplaceMeasure 0 1 := by
  let μ := TauCeti.Probability.laplaceMeasure 0 1
  let _ : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure one_pos 0
  have hpos : ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal ((g x - g 0) ^ 2 * Real.exp (-|x|)) ≤
      4 * ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (g' t ^ 2 * Real.exp (-|t|)) := by
    have h0 := lintegral_Ioi_laplace_poincare_half hg' hftc hint
    refine (setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_).trans_le (h0.trans_eq ?_)
    · rw [abs_of_pos (hx : 0 < x)]
    · congr 1
      exact setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by rw [abs_of_pos (ht : 0 < t)]
  have hneg : ∫⁻ x in Iio (0 : ℝ), ENNReal.ofReal ((g x - g 0) ^ 2 * Real.exp (-|x|)) ≤
      4 * ∫⁻ t in Iio (0 : ℝ), ENNReal.ofReal (g' t ^ 2 * Real.exp (-|t|)) := by
    let h : ℝ → ℝ := fun x ↦ g (-x)
    let h' : ℝ → ℝ := fun x ↦ -g' (-x)
    have hh' : Measurable h' := (hg'.comp measurable_neg).neg
    have hftc_neg : ∀ a b : ℝ, a ≤ b →
        IntervalIntegrable h' volume a b ∧ h b - h a = ∫ t in a..b, h' t := by
      intro a b hab
      have hsub := hftc (-b) (-a) (neg_le_neg hab)
      have hint_neg_int : IntervalIntegrable h' volume a b := by
        have hcomp := hsub.1.comp_mul_left (c := -1)
        simp only [div_neg, div_one, neg_neg, neg_one_mul] at hcomp
        exact hcomp.neg.symm
      refine ⟨hint_neg_int, ?_⟩
      dsimp [h, h']; rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_neg]
      linarith [hsub.2]
    have hint_neg : Integrable (fun w ↦ h' w ^ 2) μ := by
      have h2 := ((TauCeti.Probability.integrable_laplaceMeasure_iff 0 1).mp hint).comp_neg
      rw [TauCeti.Probability.integrable_laplaceMeasure_iff]
      refine h2.congr (Eventually.of_forall fun w ↦ ?_)
      dsimp [h']
      rw [TauCeti.Probability.laplacePDFReal_of_pos one_pos,
        TauCeti.Probability.laplacePDFReal_of_pos one_pos]
      simp [abs_neg]
    have hpos_neg := lintegral_Ioi_laplace_poincare_half hh' hftc_neg hint_neg
    have hmp : MeasurePreserving (fun x : ℝ ↦ -x)
        (volume.restrict (Iio (0 : ℝ))) (volume.restrict (Ioi (0 : ℝ))) := by
      have hpre : (fun x : ℝ ↦ -x) ⁻¹' Ioi (0 : ℝ) = Iio (0 : ℝ) := by ext x; simp
      rw [← hpre]; exact (Measure.measurePreserving_neg volume).restrict_preimage measurableSet_Ioi
    have heq_lhs : ∫⁻ x in Iio (0 : ℝ), ENNReal.ofReal ((g x - g 0) ^ 2 * Real.exp (-|x|)) =
        ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal ((h x - h 0) ^ 2 * Real.exp (-x)) := by
      rw [← hmp.lintegral_comp_emb (MeasurableEquiv.neg ℝ).measurableEmbedding]
      exact setLIntegral_congr_fun measurableSet_Iio fun x hx ↦ by
        dsimp [h]; simp [abs_of_neg (hx : x < 0)]
    have heq_rhs : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (h' t ^ 2 * Real.exp (-t)) =
        ∫⁻ t in Iio (0 : ℝ), ENNReal.ofReal (g' t ^ 2 * Real.exp (-|t|)) := by
      rw [← hmp.lintegral_comp_emb (MeasurableEquiv.neg ℝ).measurableEmbedding]
      exact setLIntegral_congr_fun measurableSet_Iio fun t ht ↦ by
        dsimp [h']; simp [abs_of_neg (ht : t < 0)]
    rwa [heq_lhs, ← heq_rhs]
  have hsplit : (volume : Measure ℝ) = volume.restrict (Iio 0) + volume.restrict (Ioi 0) := by
    have hdisj : Disjoint (Iio (0 : ℝ)) (Ioi 0) :=
      Set.disjoint_left.mpr fun _ (h1 : _ < 0) (h2 : 0 < _) ↦ (h1.trans h2).false
    have hunion : Iio (0 : ℝ) ∪ Ioi 0 =ᵐ[volume] univ := by
      filter_upwards [(volume : Measure ℝ).ae_ne 0] with x hx
      simpa using lt_or_gt_of_ne hx
    calc
      (volume : Measure ℝ) = volume.restrict univ := Measure.restrict_univ.symm
      _ = volume.restrict (Iio 0 ∪ Ioi 0) := Measure.restrict_congr_set hunion.symm
      _ = volume.restrict (Iio 0) + volume.restrict (Ioi 0) :=
        Measure.restrict_union hdisj measurableSet_Ioi
  have htot_vol :
      ∫⁻ x, ENNReal.ofReal ((g x - g 0) ^ 2 * Real.exp (-|x|)) ∂volume ≤
        4 * ∫⁻ t, ENNReal.ofReal (g' t ^ 2 * Real.exp (-|t|)) ∂volume := by
    conv_lhs => rw [hsplit, lintegral_add_measure]
    conv_rhs => rw [hsplit, lintegral_add_measure, mul_add]
    exact add_le_add hneg hpos
  have hpdf : ∀ y : ℝ, TauCeti.Probability.laplacePDF 0 1 y =
      (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-|y|)) := fun y ↦ by
    rw [TauCeti.Probability.laplacePDF_of_pos one_pos, ENNReal.ofReal_mul (by norm_num)]
    congr 1
    · rw [mul_one, one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
    · simp only [sub_zero, div_one]
  have hlin_eq : ∀ {f : ℝ → ℝ}, Measurable f →
      ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ =
        (1 / 2 : ℝ≥0∞) * ∫⁻ x, ENNReal.ofReal (f x ^ 2 * Real.exp (-|x|)) ∂volume := by
    intro f hf; dsimp [μ]
    rw [TauCeti.Probability.laplaceMeasure_eq_withDensity,
      lintegral_withDensity_eq_lintegral_mul _ (TauCeti.Probability.measurable_laplacePDF 0 1)
        (hf.pow_const 2).ennreal_ofReal]
    have hm : Measurable fun x : ℝ ↦ ENNReal.ofReal (f x ^ 2 * Real.exp (-|x|)) :=
      ((hf.pow_const 2).mul
        (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-|x|)).measurable).ennreal_ofReal
    rw [← lintegral_const_mul _ hm]
    refine lintegral_congr fun x ↦ ?_
    rw [Pi.mul_apply, hpdf x, mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      mul_comm (Real.exp (-|x|))]
  have hlin_μ : ∫⁻ x, ENNReal.ofReal ((g x - g 0) ^ 2) ∂μ ≤
      4 * ∫⁻ t, ENNReal.ofReal (g' t ^ 2) ∂μ := by
    rw [hlin_eq (hg.sub_const (g 0)), hlin_eq hg', ← mul_assoc, mul_comm (4 : ℝ≥0∞) (1 / 2),
      mul_assoc]
    exact mul_le_mul_right htot_vol (1 / 2 : ℝ≥0∞)
  have hrhs_eq : 4 * ∫⁻ t, ENNReal.ofReal (g' t ^ 2) ∂μ =
      ENNReal.ofReal (4 * ∫ t, g' t ^ 2 ∂μ) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ sq_nonneg _),
      show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
  have hsub_lp : MemLp (fun x ↦ g x - g 0) 2 μ := by
    rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
      (hg.sub_const (g 0)).aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat]
    have heq : ∫⁻ x, ‖g x - g 0‖ₑ ^ (2 : ℝ) ∂μ =
        ∫⁻ x, ENNReal.ofReal ((g x - g 0) ^ 2) ∂μ := lintegral_congr fun x ↦ by
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    rw [heq]
    exact lt_of_le_of_lt (hlin_μ.trans_eq hrhs_eq) ENNReal.ofReal_lt_top
  have hg_lp : MemLp g 2 μ := by
    have hsum : MemLp (fun x ↦ (g x - g 0) + g 0) 2 μ := hsub_lp.add (memLp_const (g 0))
    simpa [sub_add_cancel] using hsum
  refine ⟨hg_lp, ?_⟩
  have hsub_sq_int : Integrable (fun x ↦ (g x - g 0) ^ 2) μ :=
    (memLp_two_iff_integrable_sq (hg.sub_const (g 0)).aestronglyMeasurable).mp hsub_lp
  have hofReal_le : ENNReal.ofReal (∫ x, (g x - g 0) ^ 2 ∂μ) ≤
      ENNReal.ofReal (4 * ∫ t, g' t ^ 2 ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hsub_sq_int (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact hlin_μ.trans_eq hrhs_eq
  have hint_le : ∫ x, (g x - g 0) ^ 2 ∂μ ≤ 4 * ∫ t, g' t ^ 2 ∂μ :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num)
      (integral_nonneg fun _ ↦ sq_nonneg _))).mp hofReal_le
  rw [← ProbabilityTheory.variance_sub_const hg.aestronglyMeasurable (g 0)]
  exact (ProbabilityTheory.variance_le_expectation_sq
    (hg.sub_const (g 0)).aestronglyMeasurable).trans hint_le

/-- 1D Laplace weighted Poincaré inequality for Lipschitz functions: if `g : ℝ → ℝ` is
`K`-Lipschitz, then `g ∈ L²(laplaceMeasure 0 1)` and
`variance g (laplaceMeasure 0 1) ≤ 4 * ∫ w, (deriv g w) ^ 2 ∂laplaceMeasure 0 1`. -/
theorem laplace_poincare_1d_of_lipschitz {K : ℝ≥0} {g : ℝ → ℝ} (hg : LipschitzWith K g) :
    MemLp g 2 (TauCeti.Probability.laplaceMeasure 0 1) ∧
      ProbabilityTheory.variance g (TauCeti.Probability.laplaceMeasure 0 1) ≤
        4 * ∫ w, (deriv g w) ^ 2 ∂TauCeti.Probability.laplaceMeasure 0 1 := by
  let μ := TauCeti.Probability.laplaceMeasure 0 1
  let _ : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure one_pos 0
  have hderiv_bdd : ∀ w : ℝ, |deriv g w| ≤ K := fun w ↦
    Real.norm_eq_abs (deriv g w) ▸ norm_deriv_le_of_lipschitz hg
  have hftc : ∀ a b : ℝ, a ≤ b →
      IntervalIntegrable (deriv g) volume a b ∧ g b - g a = ∫ t in a..b, deriv g t := by
    intro a b hab
    refine ⟨?_, (lipschitzWith_intervalIntegral_deriv_eq_sub hg a b).symm⟩
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
      (Measure.integrableOn_of_bounded (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
        (measurable_deriv g).aestronglyMeasurable (M := (K : ℝ))
        (Eventually.of_forall fun t ↦ (Real.norm_eq_abs _).symm ▸ hderiv_bdd t))
  have hint : Integrable (fun w ↦ (deriv g w) ^ 2) μ := by
    refine Integrable.of_bound ((measurable_deriv g).pow_const 2).aestronglyMeasurable
      ((K : ℝ) ^ 2) (Eventually.of_forall fun w ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (deriv g w)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hderiv_bdd w) 2
  exact laplace_poincare_1d_of_intervalIntegral hg.continuous.measurable (measurable_deriv g)
    hftc hint

/-- 1D Laplace weighted Poincaré inequality for `C¹` functions with square-integrable
derivative under `laplaceMeasure 0 1`. -/
theorem laplace_poincare_1d_of_contDiff {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hint : Integrable (fun w ↦ (deriv g w) ^ 2) (TauCeti.Probability.laplaceMeasure 0 1)) :
    MemLp g 2 (TauCeti.Probability.laplaceMeasure 0 1) ∧
      ProbabilityTheory.variance g (TauCeti.Probability.laplaceMeasure 0 1) ≤
        4 * ∫ w, (deriv g w) ^ 2 ∂TauCeti.Probability.laplaceMeasure 0 1 := by
  have hftc : ∀ a b : ℝ, a ≤ b →
      IntervalIntegrable (deriv g) volume a b ∧ g b - g a = ∫ t in a..b, deriv g t := by
    intro a b _
    have hcont_d : Continuous (deriv g) := hg.continuous_deriv le_rfl
    refine ⟨hcont_d.intervalIntegrable a b, ?_⟩
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ (hg.differentiable one_ne_zero t).hasDerivAt)
      (hcont_d.intervalIntegrable a b)).symm
  exact laplace_poincare_1d_of_intervalIntegral hg.continuous.measurable (measurable_deriv g)
    hftc hint

/-! ### Section 2: Weighted Poincaré Inequality on $\partial B_1^d$ (`lem:poincare_like_2`) -/

private theorem norm_sub_inner_smul_signVec_sq_le (hd : 0 < d)
    {ζ : EuclideanSpace ℝ (Fin d)} (hζ : ζ ∈ l1Sphere d)
    (v : EuclideanSpace ℝ (Fin d)) :
    ‖v - ⟪ζ, v⟫ • signVec ζ‖ ^ 2 ≤ (d : ℝ) * ‖ζ‖ ^ 2 * ‖v‖ ^ 2 := by
  let s : EuclideanSpace ℝ (Fin d) := signVec ζ
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hs_sq : ‖s‖ ^ 2 = d := by rw [norm_signVec, Real.sq_sqrt hd_pos.le]
  have hs_inner : ⟪s, s⟫ = d := by rw [real_inner_self_eq_norm_sq, hs_sq]
  have hsζ : ⟪s, ζ⟫ = 1 := by dsimp [s]; rw [inner_signVec_self, mem_l1Sphere_iff.mp hζ]
  let p : EuclideanSpace ℝ (Fin d) := v - (⟪s, v⟫ / d) • s
  let u : EuclideanSpace ℝ (Fin d) := ζ - (1 / (d : ℝ)) • s
  have hv_eq : v = p + (⟪s, v⟫ / d) • s := by dsimp [p]; abel
  have hζ_eq : ζ = u + (1 / (d : ℝ)) • s := by dsimp [u]; abel
  have hsp : ⟪s, p⟫ = 0 := by
    simp only [p, inner_sub_right, inner_smul_right, hs_inner]
    field_simp [hd_pos.ne']; ring
  have hsu : ⟪s, u⟫ = 0 := by
    simp only [u, inner_sub_right, inner_smul_right, hs_inner, hsζ]
    field_simp [hd_pos.ne']; ring
  have hps : ⟪p, s⟫ = 0 := real_inner_comm s p ▸ hsp
  have hus : ⟪u, s⟫ = 0 := real_inner_comm s u ▸ hsu
  have hv_sq : ‖p‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    have hnorm : ‖v‖ ^ 2 = ‖p‖ ^ 2 + ‖(⟪s, v⟫ / d) • s‖ ^ 2 := by
      conv_lhs => rw [hv_eq]
      rw [norm_add_sq_real, inner_smul_right, hps, mul_zero, mul_zero, add_zero]
    linarith [sq_nonneg ‖(⟪s, v⟫ / d) • s‖]
  have hu_sq : 1 + (d : ℝ) * ‖u‖ ^ 2 = (d : ℝ) * ‖ζ‖ ^ 2 := by
    have hnorm : ‖ζ‖ ^ 2 = ‖u‖ ^ 2 + (1 / (d : ℝ)) ^ 2 * ‖s‖ ^ 2 := by
      conv_lhs => rw [hζ_eq]
      rw [norm_add_sq_real, inner_smul_right, hus, mul_zero, mul_zero, add_zero,
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [hnorm, hs_sq]; field_simp [hd_pos.ne']; ring
  have h_inner_eq : ⟪ζ, v⟫ = ⟪u, p⟫ + ⟪s, v⟫ / d := by
    calc ⟪ζ, v⟫ = ⟪u + (1 / (d : ℝ)) • s, p + (⟪s, v⟫ / d) • s⟫ := by
          conv_lhs => rw [hζ_eq, hv_eq]
      _ = ⟪u, p⟫ + (⟪s, v⟫ / d) * ⟪u, s⟫ +
            (1 / (d : ℝ)) * (⟪s, p⟫ + (⟪s, v⟫ / d) * ⟪s, s⟫) := by
          simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
            conj_trivial]; ring
      _ = ⟪u, p⟫ + ⟪s, v⟫ / d := by rw [hus, hsp, hs_inner]; field_simp [hd_pos.ne']; ring
  have hvec_eq : v - ⟪ζ, v⟫ • s = p - ⟪u, p⟫ • s := by
    rw [h_inner_eq, add_smul]; dsimp [p]; abel
  have hnorm_eq : ‖p - ⟪u, p⟫ • s‖ ^ 2 = ‖p‖ ^ 2 + (d : ℝ) * ⟪u, p⟫ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, hps, mul_zero, mul_zero, sub_zero,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hs_sq]; ring
  have hcs : ⟪u, p⟫ ^ 2 ≤ ‖u‖ ^ 2 * ‖p‖ ^ 2 := by
    rw [← sq_abs ⟪u, p⟫, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm u p) 2
  calc
    ‖v - ⟪ζ, v⟫ • s‖ ^ 2 = ‖p - ⟪u, p⟫ • s‖ ^ 2 := by rw [hvec_eq]
    _ = ‖p‖ ^ 2 + (d : ℝ) * ⟪u, p⟫ ^ 2 := hnorm_eq
    _ ≤ ‖p‖ ^ 2 + (d : ℝ) * (‖u‖ ^ 2 * ‖p‖ ^ 2) := by gcongr
    _ = (1 + (d : ℝ) * ‖u‖ ^ 2) * ‖p‖ ^ 2 := by ring
    _ = (d : ℝ) * ‖ζ‖ ^ 2 * ‖p‖ ^ 2 := by rw [hu_sq]
    _ ≤ (d : ℝ) * ‖ζ‖ ^ 2 * ‖v‖ ^ 2 := by gcongr

private theorem l1Sphere_pointwise_poincare_le (hd : 3 ≤ d)
    {ζ : EuclideanSpace ℝ (Fin d)} (hζ : ζ ∈ l1Sphere d) :
    (d : ℝ) * ‖ζ‖ ^ 2 / (((d : ℝ) - 1) * ((d : ℝ) - 2)) ≤
      (1 + Real.sqrt d * ‖ζ‖) ^ 2 / ((d : ℝ) * ((d : ℝ) - 2)) := by
  have hd_real : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have h1_le : 1 ≤ Real.sqrt d * ‖ζ‖ := by
    have hinner : (1 : ℝ) = ⟪signVec ζ, ζ⟫ := by
      rw [inner_signVec_self, mem_l1Sphere_iff.mp hζ]
    have hcs := abs_real_inner_le_norm (signVec ζ) ζ
    rwa [← hinner, abs_one, norm_signVec] at hcs
  have hnorm_le : ‖ζ‖ ≤ 1 := by
    rw [← Convex.lpNorm_two_eq]
    exact (Convex.lpNorm_le_of_le le_rfl (by norm_num : (1 : ℝ≥0∞) ≤ 2) ζ).trans
      (mem_l1Sphere_iff.mp hζ).le
  have hsq_le : (d : ℝ) * ‖ζ‖ ^ 2 ≤ d :=
    mul_le_of_le_one_right (by positivity) (pow_le_one₀ (n := 2) (norm_nonneg ζ) hnorm_le)
  have hsqrt_sq : (Real.sqrt d * ‖ζ‖) ^ 2 = (d : ℝ) * ‖ζ‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hexp : ((d : ℝ) - 1) * (1 + Real.sqrt d * ‖ζ‖) ^ 2 =
      ((d : ℝ) - 1) * (1 + 2 * (Real.sqrt d * ‖ζ‖)) +
        (d : ℝ) ^ 2 * ‖ζ‖ ^ 2 - (d : ℝ) * ‖ζ‖ ^ 2 := by
    rw [add_sq, one_pow, mul_one, hsqrt_sq]; ring
  have h2 : (3 : ℝ) * ((d : ℝ) - 1) ≤ ((d : ℝ) - 1) * (1 + 2 * (Real.sqrt d * ‖ζ‖)) := by
    nlinarith
  have hmain : (d : ℝ) ^ 2 * ‖ζ‖ ^ 2 ≤ ((d : ℝ) - 1) * (1 + Real.sqrt d * ‖ζ‖) ^ 2 := by
    linarith
  have hmul := mul_le_mul_of_nonneg_right hmain (by linarith : (0 : ℝ) ≤ (d : ℝ) - 2)
  rw [div_le_div_iff₀ (by nlinarith) (by nlinarith)]
  calc
    (d : ℝ) * ‖ζ‖ ^ 2 * ((d : ℝ) * ((d : ℝ) - 2))
        = (d : ℝ) ^ 2 * ‖ζ‖ ^ 2 * ((d : ℝ) - 2) := by ring
    _ ≤ ((d : ℝ) - 1) * (1 + Real.sqrt d * ‖ζ‖) ^ 2 * ((d : ℝ) - 2) := hmul
    _ = (1 + Real.sqrt d * ‖ζ‖) ^ 2 * (((d : ℝ) - 1) * ((d : ℝ) - 2)) := by ring

private theorem integral_inv_sq_gammaMeasure (hd : 3 ≤ d) :
    ∫ S : ℝ, (S ^ 2)⁻¹ ∂gammaMeasure (d : ℝ) 1 = (((d : ℝ) - 1) * ((d : ℝ) - 2))⁻¹ := by
  have hd_real : (3 : ℝ) ≤ d := by exact_mod_cast hd
  rw [TauCeti.Probability.integral_inv_pow_gammaMeasure one_pos 2 (by norm_num; linarith)]
  have hg1 : Real.Gamma ((d : ℝ) - 1) = ((d : ℝ) - 2) * Real.Gamma ((d : ℝ) - 2) := by
    simpa [show ((d : ℝ) - 2) + 1 = (d : ℝ) - 1 by ring] using
      Real.Gamma_add_one (s := (d : ℝ) - 2) (by linarith)
  have hg2 : Real.Gamma (d : ℝ) = ((d : ℝ) - 1) * Real.Gamma ((d : ℝ) - 1) := by
    simpa [sub_add_cancel] using Real.Gamma_add_one (s := (d : ℝ) - 1) (by linarith)
  have hpos : 0 < Real.Gamma ((d : ℝ) - 2) := Real.Gamma_pos_of_pos (by linarith)
  simp only [one_pow, one_mul, Nat.cast_ofNat]
  rw [hg2, hg1]; field_simp [hpos.ne']

private noncomputable def unitVecL1 (w : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (Convex.lpNorm 1 w)⁻¹ • w

private theorem measurable_unitVecL1 : Measurable (unitVecL1 (d := d)) :=
  continuous_smul.measurable.comp ((measurable_lpNorm 1).inv.prodMk measurable_id)

private theorem lpNorm_one_update_eq (x : Fin d → ℝ) (i : Fin d) (y : ℝ) :
    Convex.lpNorm 1 (WithLp.toLp 2 (Function.update x i y)) =
      |y| + ∑ j ∈ Finset.univ.erase i, |x j| := by
  rw [Convex.lpNorm_one_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  congr 1
  · simp
  · exact Finset.sum_congr rfl fun j hj ↦ by
      simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

private theorem lipschitzWith_slice_unitVecL1 (x : Fin d → ℝ) (i : Fin d)
    (hc : 0 < ∑ j ∈ Finset.univ.erase i, |x j|) :
    let w_fn : ℝ → EuclideanSpace ℝ (Fin d) := fun y ↦ WithLp.toLp 2 (Function.update x i y)
    (∀ y, unitVecL1 (w_fn y) ∈ l1Sphere d) ∧
      LipschitzWith ((2 / ∑ j ∈ Finset.univ.erase i, |x j|).toNNReal)
        (fun y ↦ unitVecL1 (w_fn y)) := by
  intro w_fn
  set c : ℝ := ∑ j ∈ Finset.univ.erase i, |x j|
  have hr_pos : ∀ y : ℝ, 0 < Convex.lpNorm 1 (w_fn y) := fun y ↦ by
    rw [lpNorm_one_update_eq]; linarith [abs_nonneg y]
  refine ⟨fun y ↦ ?_, ?_⟩
  · rw [mem_l1Sphere_iff, unitVecL1, Convex.lpNorm_smul le_rfl,
      abs_of_pos (inv_pos.mpr (hr_pos y)), inv_mul_cancel₀ (hr_pos y).ne']
  · rw [lipschitzWith_iff_dist_le_mul]
    intro y₁ y₂
    set r₁ := Convex.lpNorm 1 (w_fn y₁); set r₂ := Convex.lpNorm 1 (w_fn y₂)
    have hr1_ge : c ≤ r₁ := by dsimp [r₁]; rw [lpNorm_one_update_eq]; linarith [abs_nonneg y₁]
    have hr1_pos : 0 < r₁ := hr_pos y₁
    have hr2_pos : 0 < r₂ := hr_pos y₂
    have hdiff_w : ‖w_fn y₁ - w_fn y₂‖ = |y₁ - y₂| := by
      rw [EuclideanSpace.norm_eq]
      have hrest : ∑ j ∈ Finset.univ.erase i, ‖(w_fn y₁ - w_fn y₂) j‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          simp [w_fn, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      have hsum : ∑ j : Fin d, ‖(w_fn y₁ - w_fn y₂) j‖ ^ 2 = |y₁ - y₂| ^ 2 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hrest, add_zero]
        simp [w_fn, Real.norm_eq_abs]
      rw [hsum, Real.sqrt_sq (abs_nonneg _)]
    have hw2_le : ‖w_fn y₂‖ ≤ r₂ :=
      Convex.lpNorm_two_eq (w_fn y₂) ▸
        Convex.lpNorm_le_of_le le_rfl (by norm_num : (1 : ℝ≥0∞) ≤ 2) (w_fn y₂)
    have hr_sub : |r₂ - r₁| ≤ |y₁ - y₂| := by
      dsimp [r₁, r₂]
      rw [lpNorm_one_update_eq, lpNorm_one_update_eq,
        show |y₂| + c - (|y₁| + c) = |y₂| - |y₁| by ring, abs_sub_comm y₁ y₂]
      exact abs_abs_sub_abs_le_abs_sub y₂ y₁
    have hinv_diff : |r₁⁻¹ - r₂⁻¹| ≤ |y₁ - y₂| / (r₁ * r₂) := by
      rw [inv_sub_inv hr1_pos.ne' hr2_pos.ne', abs_div, abs_of_pos (mul_pos hr1_pos hr2_pos)]
      exact div_le_div_of_nonneg_right hr_sub (mul_nonneg hr1_pos.le hr2_pos.le)
    have hdecomp : unitVecL1 (w_fn y₁) - unitVecL1 (w_fn y₂) =
        r₁⁻¹ • (w_fn y₁ - w_fn y₂) + (r₁⁻¹ - r₂⁻¹) • w_fn y₂ := by
      dsimp [unitVecL1]; rw [smul_sub, sub_smul]; abel
    rw [dist_eq_norm, hdecomp, Real.coe_toNNReal _ (by positivity), Real.dist_eq]
    calc
      ‖r₁⁻¹ • (w_fn y₁ - w_fn y₂) + (r₁⁻¹ - r₂⁻¹) • w_fn y₂‖
          ≤ ‖r₁⁻¹ • (w_fn y₁ - w_fn y₂)‖ + ‖(r₁⁻¹ - r₂⁻¹) • w_fn y₂‖ := norm_add_le _ _
      _ = r₁⁻¹ * |y₁ - y₂| + |r₁⁻¹ - r₂⁻¹| * ‖w_fn y₂‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr1_pos), hdiff_w,
            norm_smul, Real.norm_eq_abs]
      _ ≤ r₁⁻¹ * |y₁ - y₂| + (|y₁ - y₂| / (r₁ * r₂)) * r₂ := by gcongr
      _ = (2 / r₁) * |y₁ - y₂| := by field_simp [hr1_pos.ne', hr2_pos.ne']; ring
      _ ≤ (2 / c) * |y₁ - y₂| := by gcongr

private theorem hasDerivAt_comp_slice_unitVecL1 {G : EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : ContDiff ℝ 1 G) (x : Fin d → ℝ) (i : Fin d)
    (hc : 0 < ∑ j ∈ Finset.univ.erase i, |x j|) {y : ℝ} (hy : y ≠ 0) :
    let w : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ WithLp.toLp 2 (Function.update x i t)
    HasDerivAt (fun t ↦ G (unitVecL1 (w t)))
      ((Convex.lpNorm 1 (w y))⁻¹ *
        (gradient G (unitVecL1 (w y)) i -
          ⟪unitVecL1 (w y), gradient G (unitVecL1 (w y))⟫ *
            signVec (unitVecL1 (w y)) i)) y := by
  intro w
  set c : ℝ := ∑ j ∈ Finset.univ.erase i, |x j|
  have hw_eq : ∀ t : ℝ, w t = w 0 + t • EuclideanSpace.single i (1 : ℝ) := fun t ↦ by
    ext j; by_cases hj : j = i
    · subst hj; simp [w]
    · simp [w, hj]
  have hw_deriv : HasDerivAt w (EuclideanSpace.single i (1 : ℝ)) y :=
    ((((hasDerivAt_id y).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add
      (w 0)).congr_deriv (one_smul _ _)).congr_of_eventuallyEq (Eventually.of_forall hw_eq)
  have habs_deriv : HasDerivAt abs (signReal y) y := by
    rcases lt_or_gt_of_ne hy with hy_neg | hy_pos
    · rw [signReal_of_neg hy_neg]
      exact (hasDerivAt_neg y).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Iio_mem_nhds hy_neg) fun _ ht ↦ abs_of_neg ht)
    · rw [signReal_of_nonneg hy_pos.le]
      exact (hasDerivAt_id y).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioi_mem_nhds hy_pos) fun _ ht ↦ abs_of_pos ht)
  have hr_pos : 0 < Convex.lpNorm 1 (w y) := by
    rw [lpNorm_one_update_eq]; linarith [abs_nonneg y]
  have hr_deriv : HasDerivAt (fun t ↦ Convex.lpNorm 1 (w t)) (signReal y) y :=
    (habs_deriv.add_const c).congr_of_eventuallyEq (Eventually.of_forall fun t ↦
      lpNorm_one_update_eq x i t)
  have hunit_deriv : HasDerivAt (fun t ↦ unitVecL1 (w t))
      ((Convex.lpNorm 1 (w y))⁻¹ •
        (EuclideanSpace.single i (1 : ℝ) - signReal y • unitVecL1 (w y))) y := by
    refine ((hr_deriv.inv hr_pos.ne').smul hw_deriv).congr_deriv ?_
    have hsm_eq : (-signReal y / (Convex.lpNorm 1 (w y)) ^ 2) • w y =
        (Convex.lpNorm 1 (w y))⁻¹ • (-(signReal y • unitVecL1 (w y))) := by
      dsimp [unitVecL1]; rw [neg_div, neg_smul, smul_neg, smul_smul, smul_smul]
      congr 2; field_simp [hr_pos.ne']
    rw [Pi.inv_apply, hsm_eq, ← smul_add, sub_eq_add_neg]
  have hcomp := ((hG.differentiable one_ne_zero (unitVecL1 (w y))).hasFDerivAt).comp_hasDerivAt y
    hunit_deriv
  refine hcomp.congr_deriv ?_
  set ζ := unitVecL1 (w y)
  have hsign_eq : signVec ζ i = signReal y := by
    have hζi : ζ i = (Convex.lpNorm 1 (w y))⁻¹ * y := by simp [ζ, unitVecL1, w]
    rw [signVec_apply, hζi]
    rcases lt_or_gt_of_ne hy with hy_neg | hy_pos
    · rw [signReal_of_neg hy_neg,
        signReal_of_neg (mul_neg_of_pos_of_neg (inv_pos.mpr hr_pos) hy_neg)]
    · rw [signReal_of_nonneg hy_pos.le,
        signReal_of_nonneg (mul_nonneg (inv_pos.mpr hr_pos).le hy_pos.le)]
  rw [map_smul, ← inner_gradient_left, inner_sub_right, inner_smul_right,
    EuclideanSpace.inner_single_right, one_mul, conj_trivial, real_inner_comm (gradient G ζ) ζ,
    hsign_eq, smul_eq_mul]
  ring

/-- Lemma 3 (`lem:poincare_like_2`, Part 1): weighted Poincaré inequality on $\partial B_1^d$
for any `C¹` function $G : \mathbb{R}^d \to \mathbb{R}$ when $d \ge 3$. -/
theorem var_uniformL1SphereMeasure_le_contDiff (hd : 3 ≤ d)
    {G : EuclideanSpace ℝ (Fin d) → ℝ} (hG : ContDiff ℝ 1 G) :
    ProbabilityTheory.variance G (uniformL1SphereMeasure d) ≤
      (4 / ((d : ℝ) * ((d : ℝ) - 2))) *
        ∫ ζ, ‖gradient G ζ‖ ^ 2 * (1 + Real.sqrt d * ‖ζ‖) ^ 2
          ∂uniformL1SphereMeasure d := by
  have hd_pos : 0 < d := lt_of_lt_of_le (by decide) hd
  have hd_real : (3 : ℝ) ≤ d := by exact_mod_cast hd
  let _ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd_pos
  let μLap := TauCeti.Probability.laplaceMeasure 0 1
  let _ : IsProbabilityMeasure μLap :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure one_pos 0
  let μPi := Measure.pi (fun _ : Fin d ↦ μLap)
  let μW := laplaceProductMeasure d
  let _ : IsProbabilityMeasure μW := isProbabilityMeasure_laplaceProductMeasure d
  let _ : IsProbabilityMeasure (uniformL1SphereMeasure d) :=
    isProbabilityMeasure_uniformL1SphereMeasure hd_pos
  let _ : IsProbabilityMeasure (gammaMeasure (d : ℝ) 1) :=
    isProbabilityMeasure_gammaMeasure (Nat.cast_pos.mpr hd_pos) one_pos
  let F₀ : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦ G (unitVecL1 w)
  let fPi : (Fin d → ℝ) → ℝ := fun x ↦ F₀ (WithLp.toLp 2 x)
  have hF₀_meas : Measurable F₀ := hG.continuous.measurable.comp measurable_unitVecL1
  have hfPi_meas : Measurable fPi := hF₀_meas.comp (WithLp.measurable_toLp 2 (Fin d → ℝ))
  obtain ⟨M, hM⟩ := isCompact_l1Sphere.exists_bound_of_continuousOn hG.continuous.continuousOn
  have hae_sph : ∀ᵐ w ∂μW, unitVecL1 w ∈ l1Sphere d := by
    filter_upwards [ae_lpNorm_one_pos_laplaceProductMeasure hd_pos] with w hw
    rw [mem_l1Sphere_iff, unitVecL1, Convex.lpNorm_smul le_rfl, abs_of_pos (inv_pos.mpr hw),
      inv_mul_cancel₀ hw.ne']
  have hF₀_lp : MemLp F₀ 2 μW := by
    refine MemLp.of_bound hF₀_meas.aestronglyMeasurable M ?_
    filter_upwards [hae_sph] with w hw
    simpa [F₀, Real.norm_eq_abs] using hM (unitVecL1 w) hw
  let eToLp : (Fin d → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin d) := MeasurableEquiv.toLp 2 (Fin d → ℝ)
  have hmp_e : MeasurePreserving eToLp μPi μW :=
    ⟨eToLp.measurable, (laplaceProductMeasure_def d).symm⟩
  have hvar_eq : ProbabilityTheory.variance G (uniformL1SphereMeasure d) =
      ProbabilityTheory.variance F₀ μW := by
    rw [← schechtmanZinn_sphere hd_pos]
    exact ProbabilityTheory.variance_map hG.continuous.measurable.aemeasurable
      measurable_unitVecL1.aemeasurable
  have hev_eq : ENNReal.ofReal (ProbabilityTheory.variance G (uniformL1SphereMeasure d)) =
      evariance fPi μPi := by
    rw [hvar_eq, ProbabilityTheory.ofReal_variance hF₀_lp]
    exact (hmp_e.evariance_fun_comp eToLp.measurableEmbedding F₀).symm
  have hES : evariance fPi μPi ≤
      ∑ i : Fin d, ∫⁻ x, evariance (fun y ↦ fPi (Function.update x i y)) μLap ∂μPi :=
    TauCeti.Probability.efronStein (fun _ : Fin d ↦ μLap) hfPi_meas
      (hF₀_lp.comp_measurePreserving hmp_e)
  obtain ⟨KG_r, hKG_r⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).exists_bound_of_continuousOn
      (hG.continuous_fderiv one_ne_zero).continuousOn
  let KG : ℝ≥0 := KG_r.toNNReal
  have hG_lip : LipschitzOnWith KG G (Metric.closedBall 0 1) := by
    refine (convex_closedBall 0 1).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun u _ ↦ hG.differentiable one_ne_zero u) fun u hu ↦ ?_
    rw [← NNReal.coe_le_coe,
      Real.coe_toNNReal _ (le_trans (norm_nonneg _) (hKG_r 0 (by simp)))]
    exact hKG_r u hu
  let H : Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun i w ↦
    (Convex.lpNorm 1 w) ^ (-2 : ℝ) *
      (gradient G (unitVecL1 w) i -
        ⟪unitVecL1 w, gradient G (unitVecL1 w)⟫ * signVec (unitVecL1 w) i) ^ 2
  have hH_meas : ∀ i : Fin d, Measurable (H i) := fun i ↦ by
    have hm_grad : Measurable (fun w ↦ gradient G (unitVecL1 w)) :=
      (TauCeti.measurable_gradient G).comp measurable_unitVecL1
    have hm_i := (PiLp.continuous_apply 2 _ i).measurable.comp hm_grad
    have hm_in : Measurable (fun w ↦ ⟪unitVecL1 w, gradient G (unitVecL1 w)⟫) :=
      continuous_inner.measurable.comp (measurable_unitVecL1.prodMk hm_grad)
    have hm_sgn := (PiLp.continuous_apply 2 _ i).measurable.comp
      (measurable_signVec.comp measurable_unitVecL1)
    exact ((measurable_lpNorm 1).pow_const (-2 : ℝ)).mul ((hm_i.sub (hm_in.mul hm_sgn)).pow_const 2)
  have hH_nonneg : ∀ (i : Fin d) (w : EuclideanSpace ℝ (Fin d)), 0 ≤ H i w := fun i w ↦
    mul_nonneg (Real.rpow_nonneg (Convex.lpNorm_nonneg 1 w) _) (sq_nonneg _)
  have hae_lap0 : ∀ᵐ y ∂μLap, y ≠ 0 := by
    rw [ae_iff, show {a : ℝ | ¬a ≠ 0} = {0} by ext a; simp,
      show μLap = TauCeti.Probability.laplaceMeasure 0 1 from rfl,
      TauCeti.Probability.laplaceMeasure_eq_withDensity,
      withDensity_apply _ (MeasurableSet.singleton 0)]
    simp
  have hae_x_ne0 : ∀ᵐ x ∂μPi, ∀ j : Fin d, x j ≠ 0 :=
    ae_all_iff.mpr fun j ↦
      (measurePreserving_eval (fun _ : Fin d ↦ μLap) j).quasiMeasurePreserving.ae hae_lap0
  have hslice_le : ∀ i : Fin d,
      ∫⁻ x, evariance (fun y ↦ fPi (Function.update x i y)) μLap ∂μPi ≤
        4 * ∫⁻ w, ENNReal.ofReal (H i w) ∂μW := by
    intro i
    have h_ae_le : ∀ᵐ x ∂μPi,
        evariance (fun y ↦ fPi (Function.update x i y)) μLap ≤
          4 * ∫⁻ y, ENNReal.ofReal (H i (WithLp.toLp 2 (Function.update x i y))) ∂μLap := by
      filter_upwards [hae_x_ne0] with x hx
      let c : ℝ := ∑ j ∈ Finset.univ.erase i, |x j|
      have hc_pos : 0 < c := by
        obtain ⟨j, hj⟩ : ∃ j : Fin d, j ≠ i := by
          by_cases hi : i = ⟨0, hd_pos⟩
          · exact ⟨⟨1, by omega⟩, by rw [hi]; simp [Fin.ext_iff]⟩
          · exact ⟨⟨0, hd_pos⟩, Ne.symm hi⟩
        exact Finset.sum_pos' (fun _ _ ↦ abs_nonneg _)
          ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩, abs_pos.mpr (hx j)⟩
      obtain ⟨hsph, hunit_lip⟩ := lipschitzWith_slice_unitVecL1 x i hc_pos
      let g : ℝ → ℝ := fun y ↦ fPi (Function.update x i y)
      have hg_lip : LipschitzWith (KG * (2 / c).toNNReal) g := by
        have hm_ball : ∀ y, unitVecL1 (WithLp.toLp 2 (Function.update x i y)) ∈
            Metric.closedBall 0 1 := fun y ↦ by
          rw [Metric.mem_closedBall, dist_zero_right, ← Convex.lpNorm_two_eq]
          exact (Convex.lpNorm_le_of_le le_rfl (by norm_num : (1 : ℝ≥0∞) ≤ 2) _).trans
            (mem_l1Sphere_iff.mp (hsph y)).le
        rw [lipschitzWith_iff_dist_le_mul]
        intro y₁ y₂
        calc
          dist (g y₁) (g y₂) ≤ KG * dist (unitVecL1 (WithLp.toLp 2 (Function.update x i y₁)))
              (unitVecL1 (WithLp.toLp 2 (Function.update x i y₂))) :=
            hG_lip.dist_le_mul _ (hm_ball y₁) _ (hm_ball y₂)
          _ ≤ KG * ((2 / c).toNNReal * dist y₁ y₂) :=
            mul_le_mul_of_nonneg_left (hunit_lip.dist_le_mul y₁ y₂) KG.coe_nonneg
          _ = ↑(KG * (2 / c).toNNReal) * dist y₁ y₂ := by push_cast; ring
      obtain ⟨hg_lp, hvar_g⟩ := laplace_poincare_1d_of_lipschitz hg_lip
      rw [← ProbabilityTheory.ofReal_variance hg_lp]
      have hderiv_ae : (fun y ↦ (deriv g y) ^ 2) =ᵐ[μLap]
          fun y ↦ H i (WithLp.toLp 2 (Function.update x i y)) := by
        filter_upwards [hae_lap0] with y hy
        rw [(hasDerivAt_comp_slice_unitVecL1 hG x i hc_pos hy).deriv, mul_pow]
        have hw_pos : 0 < Convex.lpNorm 1 (WithLp.toLp 2 (Function.update x i y)) := by
          rw [lpNorm_one_update_eq]; linarith [abs_nonneg y]
        rw [show ((Convex.lpNorm 1 (WithLp.toLp 2 (Function.update x i y)))⁻¹) ^ 2 =
            (Convex.lpNorm 1 (WithLp.toLp 2 (Function.update x i y))) ^ (-2 : ℝ) by
          rw [Real.rpow_neg hw_pos.le, Real.rpow_two, inv_pow]]
      have hint_Hi : Integrable (fun y ↦ H i (WithLp.toLp 2 (Function.update x i y))) μLap := by
        refine (Integrable.of_bound ((measurable_deriv g).pow_const 2).aestronglyMeasurable
          ((↑(KG * (2 / c).toNNReal) : ℝ) ^ 2) (Eventually.of_forall fun y ↦ ?_)).congr
          hderiv_ae
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (deriv g y)]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (Real.norm_eq_abs (deriv g y) ▸ norm_deriv_le_of_lipschitz hg_lip) 2
      calc
        ENNReal.ofReal (ProbabilityTheory.variance g μLap)
            ≤ ENNReal.ofReal (4 * ∫ y, (deriv g y) ^ 2 ∂μLap) := ENNReal.ofReal_le_ofReal hvar_g
        _ = ENNReal.ofReal (4 * ∫ y, H i (WithLp.toLp 2 (Function.update x i y)) ∂μLap) := by
            rw [integral_congr_ae hderiv_ae]
        _ = 4 * ∫⁻ y, ENNReal.ofReal (H i (WithLp.toLp 2 (Function.update x i y))) ∂μLap := by
            rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
              ofReal_integral_eq_lintegral_ofReal hint_Hi
                (Eventually.of_forall fun y ↦ hH_nonneg i _)]
    have hmp_upd := TauCeti.measurePreserving_update_prod_pi (fun _ : Fin d ↦ μLap) i
    have hHi_pi : Measurable (fun x : Fin d → ℝ ↦ ENNReal.ofReal (H i (WithLp.toLp 2 x))) :=
      ((hH_meas i).comp (WithLp.measurable_toLp 2 (Fin d → ℝ))).ennreal_ofReal
    have hHi_prod : Measurable (fun q : (Fin d → ℝ) × ℝ ↦
        ENNReal.ofReal (H i (WithLp.toLp 2 (Function.update q.1 i q.2)))) :=
      hHi_pi.comp measurable_update'
    calc
      ∫⁻ x, evariance (fun y ↦ fPi (Function.update x i y)) μLap ∂μPi
          ≤ ∫⁻ x, 4 * ∫⁻ y, ENNReal.ofReal (H i (WithLp.toLp 2 (Function.update x i y)))
              ∂μLap ∂μPi := lintegral_mono_ae h_ae_le
      _ = 4 * ∫⁻ x, ∫⁻ y, ENNReal.ofReal (H i (WithLp.toLp 2 (Function.update x i y)))
              ∂μLap ∂μPi := lintegral_const_mul _ (Measurable.lintegral_prod_right' hHi_prod)
      _ = 4 * ∫⁻ q, ENNReal.ofReal (H i (WithLp.toLp 2 (Function.update q.1 i q.2)))
              ∂(μPi.prod μLap) := by rw [lintegral_prod _ hHi_prod.aemeasurable]
      _ = 4 * ∫⁻ x, ENNReal.ofReal (H i (WithLp.toLp 2 x)) ∂μPi :=
            congrArg (4 * ·) (hmp_upd.lintegral_comp hHi_pi)
      _ = 4 * ∫⁻ w, ENNReal.ofReal (H i w) ∂μW :=
            congrArg (4 * ·) (hmp_e.lintegral_comp (hH_meas i).ennreal_ofReal)
  let K : EuclideanSpace ℝ (Fin d) → ℝ := fun ζ ↦ (d : ℝ) * ‖ζ‖ ^ 2 * ‖gradient G ζ‖ ^ 2
  have hK_cont : Continuous K :=
    (continuous_const.mul (continuous_norm.pow 2)).mul
      ((hG.continuous_gradient one_ne_zero).norm.pow 2)
  have hK_nonneg : ∀ ζ, 0 ≤ K ζ := fun ζ ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg d) (sq_nonneg _)) (sq_nonneg _)
  have hsum_H_eq : ∀ w : EuclideanSpace ℝ (Fin d), ∑ i : Fin d, H i w =
      (Convex.lpNorm 1 w) ^ (-2 : ℝ) *
        ‖gradient G (unitVecL1 w) -
          ⟪unitVecL1 w, gradient G (unitVecL1 w)⟫ • signVec (unitVecL1 w)‖ ^ 2 := fun w ↦ by
    dsimp [H]; rw [← Finset.mul_sum]; congr 1
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  have hae_K : (fun w ↦ ENNReal.ofReal (∑ i : Fin d, H i w)) ≤ᵐ[μW]
      fun w ↦ ENNReal.ofReal (K (unitVecL1 w) * ((Convex.lpNorm 1 w) ^ 2)⁻¹) := by
    filter_upwards [ae_lpNorm_one_pos_laplaceProductMeasure hd_pos, hae_sph] with w hw hws
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hsum_H_eq w, show (Convex.lpNorm 1 w) ^ (-2 : ℝ) = ((Convex.lpNorm 1 w) ^ 2)⁻¹ by
        rw [Real.rpow_neg hw.le, Real.rpow_two],
      mul_comm (K (unitVecL1 w)) ((Convex.lpNorm 1 w) ^ 2)⁻¹]
    exact mul_le_mul_of_nonneg_left (norm_sub_inner_smul_signVec_sq_le hd_pos hws _)
      (inv_nonneg.mpr (sq_nonneg _))
  let μS := uniformL1SphereMeasure d
  let μGam := gammaMeasure (d : ℝ) 1
  have hφ_meas : Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      ENNReal.ofReal (K p.1 * (p.2 ^ 2)⁻¹)) :=
    ((hK_cont.measurable.comp measurable_fst).mul
      ((measurable_snd.pow_const 2).inv)).ennreal_ofReal
  have hm_fst : Measurable (fun ζ : EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal (K ζ)) :=
    hK_cont.measurable.ennreal_ofReal
  have hm_snd : Measurable (fun S : ℝ ↦ ENNReal.ofReal ((S ^ 2)⁻¹)) :=
    ((measurable_id' : Measurable fun S : ℝ ↦ S).pow_const 2).inv.ennreal_ofReal
  have hjoint_lin : ∫⁻ w, ENNReal.ofReal (K (unitVecL1 w) * ((Convex.lpNorm 1 w) ^ 2)⁻¹) ∂μW =
      (∫⁻ ζ, ENNReal.ofReal (K ζ) ∂μS) * ∫⁻ S, ENNReal.ofReal ((S ^ 2)⁻¹) ∂μGam := by
    calc
      ∫⁻ w, ENNReal.ofReal (K (unitVecL1 w) * ((Convex.lpNorm 1 w) ^ 2)⁻¹) ∂μW
          = ∫⁻ p, ENNReal.ofReal (K p.1 * (p.2 ^ 2)⁻¹) ∂(μS.prod μGam) := by
            rw [← schechtmanZinn_joint hd_pos]
            exact (lintegral_map hφ_meas (measurable_unitVecL1.prodMk (measurable_lpNorm 1))).symm
      _ = ∫⁻ p, ENNReal.ofReal (K p.1) * ENNReal.ofReal ((p.2 ^ 2)⁻¹) ∂(μS.prod μGam) :=
            lintegral_congr fun p ↦ ENNReal.ofReal_mul (hK_nonneg p.1)
      _ = ∫⁻ ζ, ∫⁻ S, ENNReal.ofReal (K ζ) * ENNReal.ofReal ((S ^ 2)⁻¹) ∂μGam ∂μS :=
            lintegral_prod _ ((hm_fst.comp measurable_fst).mul
              (hm_snd.comp measurable_snd)).aemeasurable
      _ = ∫⁻ ζ, ENNReal.ofReal (K ζ) * ∫⁻ S, ENNReal.ofReal ((S ^ 2)⁻¹) ∂μGam ∂μS :=
            lintegral_congr fun ζ ↦ lintegral_const_mul _ hm_snd
      _ = (∫⁻ ζ, ENNReal.ofReal (K ζ) ∂μS) * ∫⁻ S, ENNReal.ofReal ((S ^ 2)⁻¹) ∂μGam :=
            lintegral_mul_const _ hm_fst
  obtain ⟨MK, hMK⟩ := isCompact_l1Sphere.exists_bound_of_continuousOn hK_cont.continuousOn
  have hK_int : Integrable K μS :=
    Integrable.of_bound hK_cont.aestronglyMeasurable MK
      ((ae_mem_l1Sphere_uniformL1SphereMeasure hd_pos).mono fun ζ hζ ↦ hMK ζ hζ)
  have hinv_int : Integrable (fun S : ℝ ↦ (S ^ 2)⁻¹) μGam :=
    (TauCeti.Probability.integrable_inv_pow_gammaMeasure_iff (Nat.cast_pos.mpr hd_pos)
      one_pos 2).mpr (by exact_mod_cast (by omega : 2 < d))
  have hofReal_le : ENNReal.ofReal (ProbabilityTheory.variance G μS) ≤
      ENNReal.ofReal (4 * ((∫ ζ, K ζ ∂μS) * (((d : ℝ) - 1) * ((d : ℝ) - 2))⁻¹)) := by
    calc
      ENNReal.ofReal (ProbabilityTheory.variance G μS) = evariance fPi μPi := hev_eq
      _ ≤ ∑ i : Fin d, ∫⁻ x, evariance (fun y ↦ fPi (Function.update x i y)) μLap ∂μPi := hES
      _ ≤ ∑ i : Fin d, 4 * ∫⁻ w, ENNReal.ofReal (H i w) ∂μW :=
          Finset.sum_le_sum fun i _ ↦ hslice_le i
      _ = 4 * ∑ i : Fin d, ∫⁻ w, ENNReal.ofReal (H i w) ∂μW := by rw [← Finset.mul_sum]
      _ = 4 * ∫⁻ w, (∑ i : Fin d, ENNReal.ofReal (H i w)) ∂μW := by
          rw [lintegral_finsetSum _ fun i _ ↦ (hH_meas i).ennreal_ofReal]
      _ = 4 * ∫⁻ w, ENNReal.ofReal (∑ i : Fin d, H i w) ∂μW := by
          congr 1; exact lintegral_congr fun w ↦
            (ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hH_nonneg i w).symm
      _ ≤ 4 * ∫⁻ w, ENNReal.ofReal (K (unitVecL1 w) * ((Convex.lpNorm 1 w) ^ 2)⁻¹) ∂μW :=
          mul_le_mul_right (lintegral_mono_ae hae_K) 4
      _ = 4 * ((∫⁻ ζ, ENNReal.ofReal (K ζ) ∂μS) * ∫⁻ S, ENNReal.ofReal ((S ^ 2)⁻¹) ∂μGam) :=
          congrArg (4 * ·) hjoint_lin
      _ = ENNReal.ofReal (4 * ((∫ ζ, K ζ ∂μS) * ∫ S, (S ^ 2)⁻¹ ∂μGam)) := by
          rw [← ofReal_integral_eq_lintegral_ofReal hK_int (Eventually.of_forall hK_nonneg),
            ← ofReal_integral_eq_lintegral_ofReal hinv_int
              (Eventually.of_forall fun _ ↦ inv_nonneg.mpr (sq_nonneg _)),
            ← ENNReal.ofReal_mul (integral_nonneg hK_nonneg), ← ENNReal.ofReal_ofNat,
            ← ENNReal.ofReal_mul (by norm_num)]
      _ = ENNReal.ofReal (4 * ((∫ ζ, K ζ ∂μS) * (((d : ℝ) - 1) * ((d : ℝ) - 2))⁻¹)) := by
          rw [integral_inv_sq_gammaMeasure hd]
  have hvar_K : ProbabilityTheory.variance G μS ≤
      4 * ((∫ ζ, K ζ ∂μS) * (((d : ℝ) - 1) * ((d : ℝ) - 2))⁻¹) :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num) (mul_nonneg
      (integral_nonneg hK_nonneg)
      (inv_nonneg.mpr (mul_nonneg (by linarith) (by linarith)))))).mp hofReal_le
  let R : EuclideanSpace ℝ (Fin d) → ℝ := fun ζ ↦ ‖gradient G ζ‖ ^ 2 * (1 + Real.sqrt d * ‖ζ‖) ^ 2
  have hR_cont : Continuous R :=
    ((hG.continuous_gradient one_ne_zero).norm.pow 2).mul
      ((continuous_const.add (continuous_const.mul continuous_norm)).pow 2)
  obtain ⟨MR, hMR⟩ := isCompact_l1Sphere.exists_bound_of_continuousOn hR_cont.continuousOn
  have hR_int : Integrable R μS :=
    Integrable.of_bound hR_cont.aestronglyMeasurable MR
      ((ae_mem_l1Sphere_uniformL1SphereMeasure hd_pos).mono fun ζ hζ ↦ hMR ζ hζ)
  have hfinal_int : 4 * ((∫ ζ, K ζ ∂μS) * (((d : ℝ) - 1) * ((d : ℝ) - 2))⁻¹) ≤
      (4 / ((d : ℝ) * ((d : ℝ) - 2))) * ∫ ζ, R ζ ∂μS := by
    rw [← integral_mul_const, ← integral_const_mul, ← integral_const_mul]
    refine integral_mono_ae ((hK_int.mul_const _).const_mul 4) (hR_int.const_mul _) ?_
    filter_upwards [ae_mem_l1Sphere_uniformL1SphereMeasure hd_pos] with ζ hζ
    have hmul := mul_le_mul_of_nonneg_left (l1Sphere_pointwise_poincare_le hd hζ)
      (sq_nonneg ‖gradient G ζ‖)
    calc
      4 * (K ζ * (((d : ℝ) - 1) * ((d : ℝ) - 2))⁻¹)
          = 4 * (‖gradient G ζ‖ ^ 2 *
              ((d : ℝ) * ‖ζ‖ ^ 2 / (((d : ℝ) - 1) * ((d : ℝ) - 2)))) := by dsimp [K]; ring
      _ ≤ 4 * (‖gradient G ζ‖ ^ 2 *
            ((1 + Real.sqrt d * ‖ζ‖) ^ 2 / ((d : ℝ) * ((d : ℝ) - 2)))) :=
          mul_le_mul_of_nonneg_left hmul (by norm_num)
      _ = (4 / ((d : ℝ) * ((d : ℝ) - 2))) * R ζ := by dsimp [R]; ring
  exact hvar_K.trans hfinal_int

/-- Lemma 3 (`lem:poincare_like_2`, Part 2): weighted Poincaré inequality on $\partial B_1^d$
for any $L$-Lipschitz function $G : \mathbb{R}^d \to \mathbb{R}$ when $d \ge 3$. -/
theorem var_uniformL1SphereMeasure_le_lipschitz (hd : 3 ≤ d) {L : ℝ} (hL : 0 ≤ L)
    {G : EuclideanSpace ℝ (Fin d) → ℝ} (hG : LipschitzWith L.toNNReal G) :
    ProbabilityTheory.variance G (uniformL1SphereMeasure d) ≤
      (4 * L ^ 2 / ((d : ℝ) * ((d : ℝ) - 2))) *
        (1 + Real.sqrt (2 * d / ((d : ℝ) + 1))) ^ 2 := by
  have hd_pos : 0 < d := lt_of_lt_of_le (by decide) hd
  have hd_real : (3 : ℝ) ≤ d := by exact_mod_cast hd
  let μS := uniformL1SphereMeasure d
  let _ : IsProbabilityMeasure μS := isProbabilityMeasure_uniformL1SphereMeasure hd_pos
  have hnorm_mem : MemLp (fun ζ : EuclideanSpace ℝ (Fin d) ↦ ‖ζ‖) 2 μS := by
    refine MemLp.of_bound continuous_norm.aestronglyMeasurable 1 ?_
    filter_upwards [ae_mem_l1Sphere_uniformL1SphereMeasure hd_pos] with ζ hζ
    rw [Real.norm_of_nonneg (norm_nonneg _), ← Convex.lpNorm_two_eq]
    exact (Convex.lpNorm_le_of_le le_rfl (by norm_num : (1 : ℝ≥0∞) ≤ 2) ζ).trans
      (mem_l1Sphere_iff.mp hζ).le
  have hnorm_int := hnorm_mem.integrable one_le_two
  have hnorm_sq_int := integrable_norm_sq_uniformL1SphereMeasure hd_pos
  have hfun : (fun ζ : EuclideanSpace ℝ (Fin d) ↦ (1 + Real.sqrt d * ‖ζ‖) ^ 2) =
      fun ζ ↦ 1 + (2 * Real.sqrt d) * ‖ζ‖ + (d : ℝ) * ‖ζ‖ ^ 2 := by
    ext ζ; rw [add_sq, one_pow, mul_one, mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hint1 : Integrable (fun ζ : EuclideanSpace ℝ (Fin d) ↦ 1 + (2 * Real.sqrt d) * ‖ζ‖) μS :=
    (integrable_const 1).add (hnorm_int.const_mul (2 * Real.sqrt d))
  have hweight_int :
      Integrable (fun ζ : EuclideanSpace ℝ (Fin d) ↦ (1 + Real.sqrt d * ‖ζ‖) ^ 2) μS := by
    rw [hfun]; exact hint1.add (hnorm_sq_int.const_mul (d : ℝ))
  have hweight_le :
      ∫ ζ, (1 + Real.sqrt d * ‖ζ‖) ^ 2 ∂μS ≤ (1 + Real.sqrt (2 * d / ((d : ℝ) + 1))) ^ 2 := by
    have hexp_int :
        ∫ ζ, (1 + Real.sqrt d * ‖ζ‖) ^ 2 ∂μS =
          1 + 2 * Real.sqrt d * (∫ ζ, ‖ζ‖ ∂μS) + (d : ℝ) * ∫ ζ, ‖ζ‖ ^ 2 ∂μS := by
      rw [hfun, integral_add hint1 (hnorm_sq_int.const_mul (d : ℝ)),
        integral_add (integrable_const 1) (hnorm_int.const_mul (2 * Real.sqrt d)),
        integral_const, smul_eq_mul, probReal_univ, one_mul,
        integral_const_mul, integral_const_mul, mul_assoc]
    have hjensen : ∫ ζ, ‖ζ‖ ∂μS ≤ Real.sqrt (2 / ((d : ℝ) + 1)) := by
      have hcs := MeasureTheory.integral_le_sqrt_integral_sq hnorm_mem
      rwa [show μS = uniformL1SphereMeasure d from rfl,
        integral_norm_sq_uniformL1SphereMeasure hd_pos] at hcs
    have hsqrt_mul : Real.sqrt d * (∫ ζ, ‖ζ‖ ∂μS) ≤ Real.sqrt (2 * d / ((d : ℝ) + 1)) :=
      (mul_le_mul_of_nonneg_left hjensen (Real.sqrt_nonneg _)).trans_eq (by
        rw [← Real.sqrt_mul (by positivity)]; congr 1; ring)
    have hsq_term : (d : ℝ) * ∫ ζ, ‖ζ‖ ^ 2 ∂μS = Real.sqrt (2 * d / ((d : ℝ) + 1)) ^ 2 := by
      rw [integral_norm_sq_uniformL1SphereMeasure hd_pos, Real.sq_sqrt (by positivity)]; ring
    rw [hexp_int, hsq_term, add_sq, one_pow, mul_one]; linarith
  have happrox : ∀ n : ℕ, ∃ Gn : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ ∞ Gn ∧ LipschitzWith L.toNNReal Gn ∧
        ∀ ζ, dist (Gn ζ) (G ζ) < ((n : ℝ) + 1)⁻¹ :=
    fun n ↦ hG.exists_contDiff_lipschitzWith_dist_lt (by positivity)
  choose Gn hGn_cd hGn_lip hGn_dist using happrox
  let B : ℝ := (4 * L ^ 2 / ((d : ℝ) * ((d : ℝ) - 2))) *
    (1 + Real.sqrt (2 * d / ((d : ℝ) + 1))) ^ 2
  have hcoeff_nn : 0 ≤ 4 / ((d : ℝ) * ((d : ℝ) - 2)) :=
    div_nonneg (by norm_num) (mul_nonneg (by linarith) (by linarith))
  have hGn_var : ∀ n : ℕ, ProbabilityTheory.variance (Gn n) μS ≤ B := by
    intro n
    have hc1 : ContDiff ℝ 1 (Gn n) := (hGn_cd n).of_le (by simp)
    have hgrad_le : ∀ ζ, ‖gradient (Gn n) ζ‖ ^ 2 ≤ L ^ 2 := fun ζ ↦ by
      have h1 : ‖gradient (Gn n) ζ‖ ≤ L := by
        rw [TauCeti.norm_gradient_eq_norm_fderiv, ← Real.coe_toNNReal L hL]
        exact norm_fderiv_le_of_lipschitz ℝ (hGn_lip n)
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hcont_n :
        Continuous (fun ζ ↦ ‖gradient (Gn n) ζ‖ ^ 2 * (1 + Real.sqrt d * ‖ζ‖) ^ 2) :=
      ((hc1.continuous_gradient one_ne_zero).norm.pow 2).mul
        ((continuous_const.add (continuous_const.mul continuous_norm)).pow 2)
    obtain ⟨Mn, hMn⟩ := isCompact_l1Sphere.exists_bound_of_continuousOn hcont_n.continuousOn
    have hint_n :
        Integrable (fun ζ ↦ ‖gradient (Gn n) ζ‖ ^ 2 * (1 + Real.sqrt d * ‖ζ‖) ^ 2) μS :=
      Integrable.of_bound hcont_n.aestronglyMeasurable Mn
        ((ae_mem_l1Sphere_uniformL1SphereMeasure hd_pos).mono fun ζ hζ ↦ hMn ζ hζ)
    have hint_le :
        ∫ ζ, ‖gradient (Gn n) ζ‖ ^ 2 * (1 + Real.sqrt d * ‖ζ‖) ^ 2 ∂μS ≤
          L ^ 2 * ∫ ζ, (1 + Real.sqrt d * ‖ζ‖) ^ 2 ∂μS := by
      rw [← integral_const_mul]
      exact integral_mono hint_n (hweight_int.const_mul (L ^ 2)) fun ζ ↦
        mul_le_mul_of_nonneg_right (hgrad_le ζ) (sq_nonneg _)
    calc
      ProbabilityTheory.variance (Gn n) μS
          ≤ (4 / ((d : ℝ) * ((d : ℝ) - 2))) *
              ∫ ζ, ‖gradient (Gn n) ζ‖ ^ 2 * (1 + Real.sqrt d * ‖ζ‖) ^ 2 ∂μS :=
            var_uniformL1SphereMeasure_le_contDiff hd hc1
      _ ≤ (4 / ((d : ℝ) * ((d : ℝ) - 2))) * (L ^ 2 * ∫ ζ, (1 + Real.sqrt d * ‖ζ‖) ^ 2 ∂μS) :=
          mul_le_mul_of_nonneg_left hint_le hcoeff_nn
      _ ≤ (4 / ((d : ℝ) * ((d : ℝ) - 2))) * (L ^ 2 * (1 + Real.sqrt (2 * d / ((d : ℝ) + 1))) ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hweight_le (sq_nonneg L)) hcoeff_nn
      _ = B := by dsimp [B]; ring
  have hmem_of_cont : ∀ {F : EuclideanSpace ℝ (Fin d) → ℝ}, Continuous F → MemLp F 2 μS := by
    intro F hF
    obtain ⟨M, hM⟩ := isCompact_l1Sphere.exists_bound_of_continuousOn hF.continuousOn
    exact MemLp.of_bound hF.aestronglyMeasurable M
      ((ae_mem_l1Sphere_uniformL1SphereMeasure hd_pos).mono fun ζ hζ ↦ hM ζ hζ)
  have heLp_tendsto : Tendsto (fun n : ℕ ↦ eLpNorm (Gn n - G) 2 μS) atTop (𝓝 0) := by
    have hle : ∀ n : ℕ, eLpNorm (Gn n - G) 2 μS ≤ ENNReal.ofReal ((n : ℝ) + 1)⁻¹ := fun n ↦ by
      have hm : AEStronglyMeasurable (Gn n - G) μS :=
        ((hGn_lip n).continuous.sub hG.continuous).aestronglyMeasurable
      simpa using eLpNorm_le_of_ae_bound (p := 2) hm (Eventually.of_forall fun ζ ↦ by
        rw [Pi.sub_apply, ← dist_eq_norm]; exact (hGn_dist n ζ).le)
    have ht_real : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have ht_inv : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp ht_real
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht_inv (fun _ ↦ bot_le) hle
  exact le_of_tendsto (ProbabilityTheory.tendsto_variance_of_tendsto_eLpNorm_sub
    (hmem_of_cont hG.continuous) (fun n ↦ hmem_of_cont (hGn_lip n).continuous) heLp_tendsto)
    (Eventually.of_forall hGn_var)

/-- Remark (`eq:bound_to_use_for_variance`): simplified variance bound
$\mathrm{Var}(G(\zeta)) \le 12 (1 + \sqrt{2})^2 (L / d)^2$ for $L$-Lipschitz $G$ when $d \ge 3$. -/
theorem var_uniformL1SphereMeasure_le_twelve (hd : 3 ≤ d) {L : ℝ} (hL : 0 ≤ L)
    {G : EuclideanSpace ℝ (Fin d) → ℝ} (hG : LipschitzWith L.toNNReal G) :
    ProbabilityTheory.variance G (uniformL1SphereMeasure d) ≤
      12 * (1 + Real.sqrt 2) ^ 2 * (L / d) ^ 2 := by
  have hd_real : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : 4 * L ^ 2 / ((d : ℝ) * ((d : ℝ) - 2)) ≤ 12 * (L / d) ^ 2 := by
    have hratio : (d : ℝ) / ((d : ℝ) - 2) ≤ 3 := by rw [div_le_iff₀ (by linarith)]; linarith
    have hmul : 4 * L ^ 2 / ((d : ℝ) * ((d : ℝ) - 2)) =
        4 * ((d : ℝ) / ((d : ℝ) - 2)) * (L / d) ^ 2 := by
      field_simp [show (d : ℝ) ≠ 0 by linarith, show (d : ℝ) - 2 ≠ 0 by linarith]
    rw [hmul]; nlinarith [sq_nonneg (L / d)]
  have h2 : (1 + Real.sqrt (2 * d / ((d : ℝ) + 1))) ^ 2 ≤ (1 + Real.sqrt 2) ^ 2 := by
    have hfrac : 2 * (d : ℝ) / ((d : ℝ) + 1) ≤ 2 := by rw [div_le_iff₀ (by positivity)]; linarith
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.sqrt_le_sqrt hfrac]) 2
  have hprod := mul_le_mul h1 h2 (by positivity) (by positivity)
  exact (var_uniformL1SphereMeasure_le_lipschitz hd hL hG).trans (by linarith [hprod])

/-- Euclidean-Lipschitz specialization of `var_uniformL1SphereMeasure_le_twelve` under
`IsLpLipschitz 2 L G`. -/
theorem var_uniformL1SphereMeasure_le_twelve_of_isLpLipschitz (hd : 3 ≤ d) {L : ℝ} (hL : 0 ≤ L)
    {G : EuclideanSpace ℝ (Fin d) → ℝ} (hG : IsLpLipschitz 2 L G) :
    ProbabilityTheory.variance G (uniformL1SphereMeasure d) ≤
      12 * (1 + Real.sqrt 2) ^ 2 * (L / d) ^ 2 := by
  have hG_lip : LipschitzWith L.toNNReal G := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    simpa [Real.dist_eq, dist_eq_norm, Convex.lpNorm_two_eq, Real.coe_toNNReal L hL] using
      (isLpLipschitz_iff 2 L G).mp hG x y
  exact var_uniformL1SphereMeasure_le_twelve hd hL hG_lip

/-! ### Section 3: Second-Moment Bounds for `l1TwoPointEst` (`Lemma 4`, ) -/

private theorem lpNorm_l1TwoPointEst_sq_eq {p pStar : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ pStar)]
    (hpq : p.HolderConjugate pStar) (hd : 0 < d) (f : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ)
    (x ζ : EuclideanSpace ℝ (Fin d)) (ξ' ξ'' : ℝ) :
    Convex.lpNorm pStar (l1TwoPointEst f h x ζ ξ' ξ'') ^ 2 =
      ((d : ℝ) ^ (4 - 2 * p⁻¹.toReal) / (4 * h ^ 2)) *
        ((f (x + h • ζ) - f (x - h • ζ)) + (ξ' - ξ'')) ^ 2 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [l1TwoPointEst_def, Convex.lpNorm_smul Fact.out, mul_pow, sq_abs, lpNorm_signVec_sq hpq hd,
    mul_pow, div_pow, mul_pow]
  have hpow : (d : ℝ) ^ 2 * (d : ℝ) ^ (2 - 2 * p⁻¹.toReal) = (d : ℝ) ^ (4 - 2 * p⁻¹.toReal) := by
    rw [← Real.rpow_natCast (d : ℝ) 2, ← Real.rpow_add hd_pos]; congr 1; push_cast; ring
  calc
    ((d : ℝ) ^ 2 / (2 ^ 2 * h ^ 2) * ((f (x + h • ζ) + ξ') - (f (x - h • ζ) + ξ'')) ^ 2) *
        (d : ℝ) ^ (2 - 2 * p⁻¹.toReal)
        = (((d : ℝ) ^ 2 * (d : ℝ) ^ (2 - 2 * p⁻¹.toReal)) / (4 * h ^ 2)) *
            ((f (x + h • ζ) - f (x - h • ζ)) + (ξ' - ξ'')) ^ 2 := by ring
    _ = ((d : ℝ) ^ (4 - 2 * p⁻¹.toReal) / (4 * h ^ 2)) *
          ((f (x + h • ζ) - f (x - h • ζ)) + (ξ' - ξ'')) ^ 2 := by rw [hpow]

private theorem lipschitzWith_twoPointDiff {q : ℝ≥0∞} [Fact (1 ≤ q)] {L : ℝ} (hL : 0 ≤ L)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsLpLipschitz q L f) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    LipschitzWith
      ((2 * |h| * L * (d : ℝ) ^ ((min q 2)⁻¹.toReal - (1 / 2 : ℝ))).toNNReal)
      (fun ζ ↦ f (x + h • ζ) - f (x - h • ζ)) := by
  have hf_lip := hf.lipschitzWith_euclidean hL
  set L₂ : ℝ := L * (d : ℝ) ^ ((min q 2)⁻¹.toReal - (1 / 2 : ℝ))
  have hL₂_nn : 0 ≤ L₂ := mul_nonneg hL (Real.rpow_nonneg (Nat.cast_nonneg d) _)
  rw [lipschitzWith_iff_dist_le_mul]
  intro ζ₁ ζ₂
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
  have h1 : |f (x + h • ζ₁) - f (x + h • ζ₂)| ≤ L₂ * (|h| * ‖ζ₁ - ζ₂‖) := by
    have hd1 := hf_lip.dist_le_mul (x + h • ζ₁) (x + h • ζ₂)
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hL₂_nn] at hd1
    have hsub : (x + h • ζ₁) - (x + h • ζ₂) = h • (ζ₁ - ζ₂) := by module
    rwa [hsub, norm_smul, Real.norm_eq_abs] at hd1
  have h2 : |f (x - h • ζ₁) - f (x - h • ζ₂)| ≤ L₂ * (|h| * ‖ζ₁ - ζ₂‖) := by
    have hd2 := hf_lip.dist_le_mul (x - h • ζ₁) (x - h • ζ₂)
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hL₂_nn] at hd2
    have hsub : (x - h • ζ₁) - (x - h • ζ₂) = (-h) • (ζ₁ - ζ₂) := by module
    rwa [hsub, norm_smul, Real.norm_eq_abs, abs_neg] at hd2
  calc
    |(f (x + h • ζ₁) - f (x - h • ζ₁)) - (f (x + h • ζ₂) - f (x - h • ζ₂))|
        = |(f (x + h • ζ₁) - f (x + h • ζ₂)) - (f (x - h • ζ₁) - f (x - h • ζ₂))| := by ring_nf
    _ ≤ |f (x + h • ζ₁) - f (x + h • ζ₂)| + |f (x - h • ζ₁) - f (x - h • ζ₂)| := abs_sub _ _
    _ ≤ L₂ * (|h| * ‖ζ₁ - ζ₂‖) + L₂ * (|h| * ‖ζ₁ - ζ₂‖) := add_le_add h1 h2
    _ = 2 * |h| * L * (d : ℝ) ^ ((min q 2)⁻¹.toReal - (1 / 2 : ℝ)) * ‖ζ₁ - ζ₂‖ := by
          dsimp [L₂]; ring

private theorem integral_twoPointDiff_eq_zero (hd : 0 < d) {q : ℝ≥0∞} [Fact (1 ≤ q)] {L : ℝ}
    (hL : 0 ≤ L) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsLpLipschitz q L f) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ ζ, (f (x + h • ζ) - f (x - h • ζ)) ∂uniformL1SphereMeasure d = 0 := by
  let _ : IsProbabilityMeasure (uniformL1SphereMeasure d) :=
    isProbabilityMeasure_uniformL1SphereMeasure hd
  let G : EuclideanSpace ℝ (Fin d) → ℝ := fun ζ ↦ f (x + h • ζ) - f (x - h • ζ)
  have hG_cont : Continuous G := (lipschitzWith_twoPointDiff hL hf h x).continuous
  have hneg : ∫ ζ, G ζ ∂uniformL1SphereMeasure d = ∫ ζ, G (-ζ) ∂uniformL1SphereMeasure d := by
    conv_lhs => rw [← uniformL1SphereMeasure_map_neg hd]
    exact integral_map measurable_neg.aemeasurable hG_cont.aestronglyMeasurable
  have hodd : ∀ ζ, G (-ζ) = -G ζ := fun ζ ↦ by
    dsimp [G]; rw [smul_neg, ← sub_eq_add_neg, sub_neg_eq_add, neg_sub]
  simp_rw [hodd, integral_neg] at hneg
  linarith

private theorem memLp_twoPointDiff (hd : 0 < d) {q : ℝ≥0∞} [Fact (1 ≤ q)] {L : ℝ} (hL : 0 ≤ L)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsLpLipschitz q L f) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    MemLp (fun ζ ↦ f (x + h • ζ) - f (x - h • ζ)) 2 (uniformL1SphereMeasure d) := by
  let _ : IsProbabilityMeasure (uniformL1SphereMeasure d) :=
    isProbabilityMeasure_uniformL1SphereMeasure hd
  have hG_cont : Continuous (fun ζ ↦ f (x + h • ζ) - f (x - h • ζ)) :=
    (lipschitzWith_twoPointDiff hL hf h x).continuous
  obtain ⟨M, hM⟩ := isCompact_l1Sphere.exists_bound_of_continuousOn hG_cont.continuousOn
  refine MemLp.of_bound hG_cont.aestronglyMeasurable M ?_
  filter_upwards [ae_mem_l1Sphere_uniformL1SphereMeasure hd] with ζ hζ
  exact hM ζ hζ

private theorem scaled_var_twoPointDiff_le (hd : 3 ≤ d) {p q : ℝ≥0∞} [Fact (1 ≤ q)]
    {L : ℝ} (hL : 0 ≤ L) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsLpLipschitz q L f)
    {h : ℝ} (hh : h ≠ 0) (x : EuclideanSpace ℝ (Fin d)) :
    ((d : ℝ) ^ (4 - 2 * p⁻¹.toReal) / (4 * h ^ 2)) *
        ∫ ζ, (f (x + h • ζ) - f (x - h • ζ)) ^ 2 ∂uniformL1SphereMeasure d ≤
      12 * (1 + Real.sqrt 2) ^ 2 * L ^ 2 *
        (d : ℝ) ^ (1 + 2 * (min q 2)⁻¹.toReal - 2 * p⁻¹.toReal) := by
  have hd_pos : 0 < d := lt_of_lt_of_le (by decide) hd
  have hd_rpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  let G : EuclideanSpace ℝ (Fin d) → ℝ := fun ζ ↦ f (x + h • ζ) - f (x - h • ζ)
  have hG_lip := lipschitzWith_twoPointDiff hL hf h x
  have hG_var : ∫ ζ, G ζ ^ 2 ∂uniformL1SphereMeasure d =
      ProbabilityTheory.variance G (uniformL1SphereMeasure d) :=
    (ProbabilityTheory.variance_of_integral_eq_zero
      hG_lip.continuous.measurable.aemeasurable
      (integral_twoPointDiff_eq_zero hd_pos hL hf h x)).symm
  have hvar_le := var_uniformL1SphereMeasure_le_twelve hd (by positivity) hG_lip
  have hpow1 : ((d : ℝ) ^ ((min q 2)⁻¹.toReal - (1 / 2 : ℝ))) ^ 2 =
      (d : ℝ) ^ (2 * (min q 2)⁻¹.toReal - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hd_rpos.le]; congr 1; push_cast; ring
  have hpow2 : (d : ℝ) ^ (4 - 2 * p⁻¹.toReal) * (d : ℝ) ^ (2 * (min q 2)⁻¹.toReal - 1) /
      (d : ℝ) ^ 2 = (d : ℝ) ^ (1 + 2 * (min q 2)⁻¹.toReal - 2 * p⁻¹.toReal) := by
    rw [← Real.rpow_add hd_rpos, ← Real.rpow_natCast (d : ℝ) 2, ← Real.rpow_sub hd_rpos]
    congr 1; push_cast; ring
  have hdiv : (2 * |h| * L * (d : ℝ) ^ ((min q 2)⁻¹.toReal - (1 / 2 : ℝ)) / d) ^ 2 =
      (4 * h ^ 2) * L ^ 2 * ((d : ℝ) ^ (2 * (min q 2)⁻¹.toReal - 1) / (d : ℝ) ^ 2) := by
    rw [div_pow, mul_pow, mul_pow, mul_pow, sq_abs, hpow1]; ring
  calc
    ((d : ℝ) ^ (4 - 2 * p⁻¹.toReal) / (4 * h ^ 2)) *
        ∫ ζ, (f (x + h • ζ) - f (x - h • ζ)) ^ 2 ∂uniformL1SphereMeasure d
        ≤ ((d : ℝ) ^ (4 - 2 * p⁻¹.toReal) / (4 * h ^ 2)) *
            (12 * (1 + Real.sqrt 2) ^ 2 *
              (2 * |h| * L * (d : ℝ) ^ ((min q 2)⁻¹.toReal - (1 / 2 : ℝ)) / d) ^ 2) := by
          rw [hG_var]
          exact mul_le_mul_of_nonneg_left hvar_le
            (div_nonneg (Real.rpow_nonneg hd_rpos.le _) (by positivity))
    _ = 12 * (1 + Real.sqrt 2) ^ 2 * L ^ 2 *
          (((4 * h ^ 2) / (4 * h ^ 2)) *
            ((d : ℝ) ^ (4 - 2 * p⁻¹.toReal) * (d : ℝ) ^ (2 * (min q 2)⁻¹.toReal - 1) /
              (d : ℝ) ^ 2)) := by rw [hdiv]; ring
    _ = 12 * (1 + Real.sqrt 2) ^ 2 * L ^ 2 *
          (d : ℝ) ^ (1 + 2 * (min q 2)⁻¹.toReal - 2 * p⁻¹.toReal) := by
        rw [div_self (mul_ne_zero (by norm_num) (pow_ne_zero 2 hh)), one_mul, hpow2]

/-- Integrability of `ζ ↦ ‖l1TwoPointEst f h x ζ 0 0‖_{p^*}^2` under `uniformL1SphereMeasure d`.
-/
theorem integrable_lpNorm_l1TwoPointEst_sq_noNoise (hd : 0 < d) {p pStar q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ pStar)] [Fact (1 ≤ q)] (hpq : p.HolderConjugate pStar)
    {L : ℝ} (hL : 0 ≤ L) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsLpLipschitz q L f)
    (h : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ζ ↦ Convex.lpNorm pStar (l1TwoPointEst f h x ζ 0 0) ^ 2)
      (uniformL1SphereMeasure d) := by
  have heq : (fun ζ ↦ Convex.lpNorm pStar (l1TwoPointEst f h x ζ 0 0) ^ 2) =
      fun ζ ↦ ((d : ℝ) ^ (4 - 2 * p⁻¹.toReal) / (4 * h ^ 2)) *
        (f (x + h • ζ) - f (x - h • ζ)) ^ 2 := by
    ext ζ; simp [lpNorm_l1TwoPointEst_sq_eq hpq hd f h x ζ 0 0]
  rw [heq]
  exact (memLp_twoPointDiff hd hL hf h x).integrable_sq.const_mul _

/-- Lemma 4 (, noiseless case): for $d \ge 3$ and $\ell_q$-Lipschitz $f$,
$\mathbb{E}[\|\mathbf{g}(\zeta)\|_{p^*}^2] \le
12 (1 + \sqrt{2})^2 L^2 d^{1 + 2/(q \wedge 2) - 2/p}$. -/
theorem integral_lpNorm_l1TwoPointEst_sq_le_noNoise (hd : 3 ≤ d) {p pStar q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ pStar)] [Fact (1 ≤ q)] (hpq : p.HolderConjugate pStar)
    {L : ℝ} (hL : 0 ≤ L) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsLpLipschitz q L f)
    {h : ℝ} (hh : h ≠ 0) (x : EuclideanSpace ℝ (Fin d)) :
    ∫ ζ, Convex.lpNorm pStar (l1TwoPointEst f h x ζ 0 0) ^ 2 ∂uniformL1SphereMeasure d ≤
      12 * (1 + Real.sqrt 2) ^ 2 * L ^ 2 *
        (d : ℝ) ^ (1 + 2 * (min q 2)⁻¹.toReal - 2 * p⁻¹.toReal) := by
  have hd_pos : 0 < d := lt_of_lt_of_le (by decide) hd
  have heq : (fun ζ ↦ Convex.lpNorm pStar (l1TwoPointEst f h x ζ 0 0) ^ 2) =
      fun ζ ↦ ((d : ℝ) ^ (4 - 2 * p⁻¹.toReal) / (4 * h ^ 2)) *
        (f (x + h • ζ) - f (x - h • ζ)) ^ 2 := by
    ext ζ; simp [lpNorm_l1TwoPointEst_sq_eq hpq hd_pos f h x ζ 0 0]
  rw [heq, integral_const_mul]
  exact scaled_var_twoPointDiff_le hd hL hf hh x

/-- Lemma 4 (, canceling-noise case, Assumption `ass:no_noise`): if $\zeta$ has law
`uniformL1SphereMeasure d` and $\xi' = \xi''$ almost surely, then the squared $\ell_{p^*}$-norm
of `l1TwoPointEst` satisfies the same noiseless upper bound. -/
theorem integral_lpNorm_l1TwoPointEst_sq_le_canceling {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (hd : 3 ≤ d) {p pStar q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ pStar)]
    [Fact (1 ≤ q)] (hpq : p.HolderConjugate pStar) {L : ℝ} (hL : 0 ≤ L)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsLpLipschitz q L f) {h : ℝ} (hh : h ≠ 0)
    (x : EuclideanSpace ℝ (Fin d)) {ζ : Ω → EuclideanSpace ℝ (Fin d)}
    (hζ : HasLaw ζ (uniformL1SphereMeasure d) P) {ξ' ξ'' : Ω → ℝ} (hξ_eq : ξ' =ᵐ[P] ξ'') :
    Integrable (fun w ↦ Convex.lpNorm pStar (l1TwoPointEst f h x (ζ w) (ξ' w) (ξ'' w)) ^ 2) P ∧
      ∫ w, Convex.lpNorm pStar (l1TwoPointEst f h x (ζ w) (ξ' w) (ξ'' w)) ^ 2 ∂P ≤
        12 * (1 + Real.sqrt 2) ^ 2 * L ^ 2 *
          (d : ℝ) ^ (1 + 2 * (min q 2)⁻¹.toReal - 2 * p⁻¹.toReal) := by
  have hd_pos : 0 < d := lt_of_lt_of_le (by decide) hd
  let _ : IsProbabilityMeasure (uniformL1SphereMeasure d) :=
    isProbabilityMeasure_uniformL1SphereMeasure hd_pos
  have hae : (fun w ↦ Convex.lpNorm pStar (l1TwoPointEst f h x (ζ w) (ξ' w) (ξ'' w)) ^ 2) =ᵐ[P]
      fun w ↦ Convex.lpNorm pStar (l1TwoPointEst f h x (ζ w) 0 0) ^ 2 := by
    filter_upwards [hξ_eq] with w hw
    rw [l1TwoPointEst_def, l1TwoPointEst_def, hw, add_zero, add_zero,
      show (f (x + h • ζ w) + ξ'' w - (f (x - h • ζ w) + ξ'' w)) =
        f (x + h • ζ w) - f (x - h • ζ w) by ring]
  have hno := integrable_lpNorm_l1TwoPointEst_sq_noNoise hd_pos hpq hL hf h x
  have hint0 : Integrable (fun w ↦ Convex.lpNorm pStar (l1TwoPointEst f h x (ζ w) 0 0) ^ 2) P :=
    hζ.integrable_comp hno
  have hcomp_eq : (fun w ↦ Convex.lpNorm pStar (l1TwoPointEst f h x (ζ w) 0 0) ^ 2) =
      (fun z ↦ Convex.lpNorm pStar (l1TwoPointEst f h x z 0 0) ^ 2) ∘ ζ := rfl
  refine ⟨hint0.congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, hcomp_eq, hζ.integral_comp hno.aestronglyMeasurable]
  exact integral_lpNorm_l1TwoPointEst_sq_le_noNoise hd hpq hL hf hh x

/-- Lemma 4 (, adversarial-noise case, Assumption `ass:noise`): if $\zeta$ has law
`uniformL1SphereMeasure d` independent of $(\xi', \xi'')$ and $\mathbb{E}[(\xi')^2] \le \sigma^2$,
$\mathbb{E}[(\xi'')^2] \le \sigma^2$, then
$\mathbb{E}[\|\mathbf{g}\|_{p^*}^2] \le 12(1+\sqrt{2})^2 L^2 d^{1+2/(q\wedge 2)-2/p} +
d^{4-2/p} \sigma^2 / h^2$. -/
theorem integral_lpNorm_l1TwoPointEst_sq_le_noisy {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (hd : 3 ≤ d) {p pStar q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ pStar)]
    [Fact (1 ≤ q)] (hpq : p.HolderConjugate pStar) {L : ℝ} (hL : 0 ≤ L)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsLpLipschitz q L f) {h : ℝ} (hh : h ≠ 0)
    (x : EuclideanSpace ℝ (Fin d)) {ζ : Ω → EuclideanSpace ℝ (Fin d)}
    (hζ : HasLaw ζ (uniformL1SphereMeasure d) P) {ξ' ξ'' : Ω → ℝ}
    (hξ' : MemLp ξ' 2 P) (hξ'' : MemLp ξ'' 2 P)
    (hind : IndepFun ζ (fun w ↦ (ξ' w, ξ'' w)) P)
    {σ : ℝ} (hσ' : ∫ w, ξ' w ^ 2 ∂P ≤ σ ^ 2) (hσ'' : ∫ w, ξ'' w ^ 2 ∂P ≤ σ ^ 2) :
    Integrable (fun w ↦ Convex.lpNorm pStar (l1TwoPointEst f h x (ζ w) (ξ' w) (ξ'' w)) ^ 2) P ∧
      ∫ w, Convex.lpNorm pStar (l1TwoPointEst f h x (ζ w) (ξ' w) (ξ'' w)) ^ 2 ∂P ≤
        12 * (1 + Real.sqrt 2) ^ 2 * L ^ 2 *
            (d : ℝ) ^ (1 + 2 * (min q 2)⁻¹.toReal - 2 * p⁻¹.toReal) +
          (d : ℝ) ^ (4 - 2 * p⁻¹.toReal) * σ ^ 2 / h ^ 2 := by
  have hd_pos : 0 < d := lt_of_lt_of_le (by decide) hd
  have hd_rpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  let _ : IsProbabilityMeasure (uniformL1SphereMeasure d) :=
    isProbabilityMeasure_uniformL1SphereMeasure hd_pos
  let G : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ f (x + h • z) - f (x - h • z)
  have hG_cont : Continuous G := (lipschitzWith_twoPointDiff hL hf h x).continuous
  have hG_lp : MemLp G 2 (uniformL1SphereMeasure d) := memLp_twoPointDiff hd_pos hL hf h x
  have hGζ_lp : MemLp (fun w ↦ G (ζ w)) 2 P := hζ.memLp_comp hG_lp
  have hΔ_lp : MemLp (fun w ↦ ξ' w - ξ'' w) 2 P := hξ'.sub hξ''
  have hGζ_sq_int : Integrable (fun w ↦ G (ζ w) ^ 2) P := hGζ_lp.integrable_sq
  have hΔ_sq_int : Integrable (fun w ↦ (ξ' w - ξ'' w) ^ 2) P := hΔ_lp.integrable_sq
  have hcross_int : Integrable (fun w ↦ G (ζ w) * (ξ' w - ξ'' w)) P :=
    hGζ_lp.integrable_mul hΔ_lp
  have hind_GΔ : (fun w ↦ G (ζ w)) ⟂ᵢ[P] (fun w ↦ ξ' w - ξ'' w) :=
    hind.comp hG_cont.measurable (measurable_fst.sub measurable_snd)
  have hGζ_int0 : ∫ w, G (ζ w) ∂P = 0 := by
    rw [← Function.comp_def G ζ, hζ.integral_comp hG_cont.aestronglyMeasurable]
    exact integral_twoPointDiff_eq_zero hd_pos hL hf h x
  have hcross0 : ∫ w, G (ζ w) * (ξ' w - ξ'' w) ∂P = 0 := by
    rw [hind_GΔ.integral_fun_mul_eq_mul_integral hGζ_lp.aestronglyMeasurable
      hΔ_lp.aestronglyMeasurable]
    change (∫ w, G (ζ w) ∂P) * (∫ w, (ξ' w - ξ'' w) ∂P) = 0
    rw [hGζ_int0, zero_mul]
  have hGζ_sq_eq : ∫ w, G (ζ w) ^ 2 ∂P = ∫ z, G z ^ 2 ∂uniformL1SphereMeasure d := by
    have hGsq_cont : Continuous fun z ↦ G z ^ 2 := hG_cont.pow 2
    rw [← Function.comp_def (fun z ↦ G z ^ 2) ζ,
      hζ.integral_comp hGsq_cont.aestronglyMeasurable]
  have hΔ_sq_le : ∫ w, (ξ' w - ξ'' w) ^ 2 ∂P ≤ 4 * σ ^ 2 := by
    have hpt : ∀ w, (ξ' w - ξ'' w) ^ 2 ≤ 2 * ξ' w ^ 2 + 2 * ξ'' w ^ 2 := fun w ↦ by
      nlinarith [sq_nonneg (ξ' w + ξ'' w)]
    have hsum_int : Integrable (fun w ↦ 2 * ξ' w ^ 2 + 2 * ξ'' w ^ 2) P :=
      (hξ'.integrable_sq.const_mul 2).add (hξ''.integrable_sq.const_mul 2)
    calc
      ∫ w, (ξ' w - ξ'' w) ^ 2 ∂P ≤ ∫ w, (2 * ξ' w ^ 2 + 2 * ξ'' w ^ 2) ∂P :=
        integral_mono hΔ_sq_int hsum_int hpt
      _ = 2 * ∫ w, ξ' w ^ 2 ∂P + 2 * ∫ w, ξ'' w ^ 2 ∂P := by
        rw [integral_add (hξ'.integrable_sq.const_mul 2) (hξ''.integrable_sq.const_mul 2),
          integral_const_mul, integral_const_mul]
      _ ≤ 2 * σ ^ 2 + 2 * σ ^ 2 := by linarith
      _ = 4 * σ ^ 2 := by ring
  have hsq_exp : (fun w ↦ (G (ζ w) + (ξ' w - ξ'' w)) ^ 2) =
      fun w ↦ G (ζ w) ^ 2 + 2 * (G (ζ w) * (ξ' w - ξ'' w)) + (ξ' w - ξ'' w) ^ 2 := by
    ext w; ring
  have hcross2_int : Integrable (fun w ↦ 2 * (G (ζ w) * (ξ' w - ξ'' w))) P :=
    hcross_int.const_mul 2
  have h12_int : Integrable (fun w ↦ G (ζ w) ^ 2 + 2 * (G (ζ w) * (ξ' w - ξ'' w))) P :=
    hGζ_sq_int.add hcross2_int
  have hsq_int : Integrable (fun w ↦ (G (ζ w) + (ξ' w - ξ'' w)) ^ 2) P := by
    rw [hsq_exp]; exact h12_int.add hΔ_sq_int
  have hsq_val : ∫ w, (G (ζ w) + (ξ' w - ξ'' w)) ^ 2 ∂P =
      ∫ z, G z ^ 2 ∂uniformL1SphereMeasure d + ∫ w, (ξ' w - ξ'' w) ^ 2 ∂P := by
    rw [hsq_exp, integral_add h12_int hΔ_sq_int, integral_add hGζ_sq_int hcross2_int,
      integral_const_mul, hcross0, mul_zero, add_zero, hGζ_sq_eq]
  let c : ℝ := (d : ℝ) ^ (4 - 2 * p⁻¹.toReal) / (4 * h ^ 2)
  have hc_nn : 0 ≤ c := div_nonneg (Real.rpow_nonneg hd_rpos.le _) (by positivity)
  have heq : (fun w ↦ Convex.lpNorm pStar (l1TwoPointEst f h x (ζ w) (ξ' w) (ξ'' w)) ^ 2) =
      fun w ↦ c * (G (ζ w) + (ξ' w - ξ'' w)) ^ 2 := by
    ext w; exact lpNorm_l1TwoPointEst_sq_eq hpq hd_pos f h x (ζ w) (ξ' w) (ξ'' w)
  rw [heq]
  refine ⟨hsq_int.const_mul c, ?_⟩
  rw [integral_const_mul, hsq_val, mul_add]
  have hfirst := scaled_var_twoPointDiff_le hd (p := p) hL hf hh x
  have hsecond : c * ∫ w, (ξ' w - ξ'' w) ^ 2 ∂P ≤
      (d : ℝ) ^ (4 - 2 * p⁻¹.toReal) * σ ^ 2 / h ^ 2 := by
    calc
      c * ∫ w, (ξ' w - ξ'' w) ^ 2 ∂P ≤ c * (4 * σ ^ 2) := mul_le_mul_of_nonneg_left hΔ_sq_le hc_nn
      _ = (d : ℝ) ^ (4 - 2 * p⁻¹.toReal) * σ ^ 2 / h ^ 2 := by
        dsimp [c]; field_simp [hh]
  exact add_le_add hfirst hsecond

end

end Papers.arxiv_2205_13910
