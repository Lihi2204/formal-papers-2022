module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Fausto Colantoni,
"Variance Gamma (non-local) equations", arXiv:2210.09816 (v1),
https://arxiv.org/abs/2210.09816. Original paper copyright (c) 2022 Fausto Colantoni,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2210_09816.BeghinDifferenceEquation
public import Papers.arxiv_2210_09816.VarianceGammaEquations

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.Fourier.Inversion

/-!
# Pointwise Non-Local and Phillips Equations Away from the Origin for All $a, b, t > 0$

Removes the global $1 < a t$ regularity threshold away from the origin ($x \neq 0$) for the
non-local and Phillips evolution equations of Fausto Colantoni, *Variance Gamma (non-local)
equations* (`arXiv:2210.09816v1`), proved under standard Lean axioms:

1. **Off-origin time differentiability (`x ≠ 0`, all `0 < a, 0 < b, 0 < t`)**:
   `hasDerivAt_driftedVgDensity_time_of_ne_zero`,
   `differentiableAt_driftedVgDensity_time_of_ne_zero`,
   `differentiableAt_vgDensity_time_of_ne_zero`.
2. **Non-local evolution equations away from the origin (`x ≠ 0`, all `0 < a, 0 < b, 0 < t`)**:
   Corollary 3.2 (`deriv_driftedVgDensity_time_eq_neg_add_generalizedWeylDeriv_of_ne_zero`),
   Theorem 3.1 (`deriv_vgDensity_time_eq_neg_add_generalizedWeylDeriv_of_ne_zero`), and
   Remark 3.3 (`deriv_driftedVgDensity_time_zero_drift_of_ne_zero`).
3. **Phillips forward equation and Corollary 3.1 (`x ≠ 0`, all `0 < a, 0 < b, 0 < t`)**:
   `deriv_vgDensity_time_eq_phillipsGammaOp_of_ne_zero` and
   `phillipsGammaOp_vgDensity_eq_neg_add_generalizedWeylDeriv_of_ne_zero`.
4. **Joint non-vacuity witnesses**: `witness_pointwiseNonlocalEquations` (`a * t = 1/4 < 1/2`)
   and `witness_varianceGammaEquations` (`3 < 2 * a * t`).
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform NNReal Real Topology

namespace Papers.arxiv_2210_09816

/-! ### 1. Off-Origin Time Derivative and Local Spatial Regularity -/

private noncomputable def driftedVgTimeDeriv (a b θ t y : ℝ) : ℝ :=
  ∫ s in Ioi (0 : ℝ), driftedHeatKernelPDE θ s y * gammaSubordinatorTimeDeriv a b t s

private lemma measurable_driftedHeatKernelPDE_left (θ x : ℝ) :
    Measurable (fun s : ℝ ↦ driftedHeatKernelPDE θ s x) :=
  measurable_uncurry_heatKernelPDE.comp
    (measurable_id.prodMk (measurable_const.sub (measurable_const.mul measurable_id)))

private lemma measurable_deriv_driftedHeatKernelPDE_left (θ z : ℝ) :
    Measurable (fun s : ℝ ↦ deriv (driftedHeatKernelPDE θ s) z) := by
  rw [show (fun s : ℝ ↦ deriv (driftedHeatKernelPDE θ s) z) = fun s : ℝ ↦
      if 0 < s then -((z - θ * s) / (2 * s)) * heatKernelPDE s (z - θ * s) else 0 by
    ext s; rw [deriv_driftedHeatKernelPDE_space_eq]; split_ifs with hs
    · exact deriv_heatKernelPDE_space_eq hs (z - θ * s)
    · rw [show heatKernelPDE s = fun _ ↦ 0 from
        funext fun w ↦ heatKernelPDE_of_nonpos (not_lt.mp hs) w, deriv_const]]
  exact Measurable.ite measurableSet_Ioi
    ((by fun_prop : Measurable fun s : ℝ ↦ -((z - θ * s) / (2 * s))).mul
      (measurable_driftedHeatKernelPDE_left θ z)) measurable_const

/-- Pointwise time derivative of `driftedVgDensity a b θ · x` at `t` away from the origin
(`x ≠ 0`), valid for all `0 < a`, `0 < b`, `0 < t`, and `θ : ℝ`. -/
theorem hasDerivAt_driftedVgDensity_time_of_ne_zero {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (θ : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun τ : ℝ ↦ driftedVgDensity a b θ τ x)
      (∫ s in Ioi (0 : ℝ),
        driftedHeatKernelPDE θ s x * gammaSubordinatorTimeDeriv a b t s) t := by
  have ht₁ : 0 < t / 2 := half_pos ht
  obtain ⟨B, _, _, hB_le, hB_int⟩ :=
    exists_gammaSubordinatorTimeDeriv_dominator_Icc ha hb ht₁ (by linarith : t / 2 < t + 1)
  obtain ⟨C, hC_nn, hC_le⟩ := driftedHeatKernelPDE_le_of_abs_ge θ (abs_pos.mpr hx)
  exact ((hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Ioo (t / 2) (t + 1)) (x₀ := t)
    (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun τ s ↦ driftedHeatKernelPDE θ s x * gammaSubordinatorDensity a b τ s)
    (F' := fun τ s ↦ driftedHeatKernelPDE θ s x * gammaSubordinatorTimeDeriv a b τ s)
    (bound := fun s ↦ C * B s) (isOpen_Ioo.mem_nhds ⟨half_lt_self ht, by linarith⟩)
    (Eventually.of_forall fun τ ↦ ((measurable_driftedHeatKernelPDE_left θ x).mul
      (measurable_gammaSubordinatorDensity a b τ)).aestronglyMeasurable)
    (((integrableOn_gammaSubordinatorDensity ha hb ht).const_mul C).mono'
      ((measurable_driftedHeatKernelPDE_left θ x).mul
        (measurable_gammaSubordinatorDensity a b t)).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono fun s (hs : 0 < s) ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (driftedHeatKernelPDE_nonneg θ s x),
          abs_of_nonneg (gammaSubordinatorDensity_nonneg a b t s)]
        exact mul_le_mul_of_nonneg_right (hC_le hs le_rfl)
          (gammaSubordinatorDensity_nonneg a b t s)))
    (((measurable_driftedHeatKernelPDE_left θ x).mul
      (measurable_gammaSubordinatorTimeDeriv a b t)).aestronglyMeasurable)
    ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun s hs τ hτ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (driftedHeatKernelPDE_nonneg θ s x)]
      exact mul_le_mul (hC_le hs le_rfl) (hB_le τ ⟨hτ.1.le, hτ.2.le⟩ s hs) (abs_nonneg _) hC_nn))
    (hB_int.const_mul C) ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun s hs τ hτ ↦
      (hasDerivAt_gammaSubordinatorDensity_time_at ha hb (ht₁.trans hτ.1) hs).const_mul _))).2
    ).congr_of_eventuallyEq ((eventually_gt_nhds ht).mono fun τ hτ ↦
      driftedVgDensity_of_pos ha hb hτ θ x)

/-- Time differentiability of `τ ↦ driftedVgDensity a b θ τ x` at `t` away from the origin
(`x ≠ 0`) for all `0 < a`, `0 < b`, `0 < t`, and `θ : ℝ`. -/
theorem differentiableAt_driftedVgDensity_time_of_ne_zero {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (θ : ℝ) {x : ℝ} (hx : x ≠ 0) :
    DifferentiableAt ℝ (fun τ : ℝ ↦ driftedVgDensity a b θ τ x) t :=
  (hasDerivAt_driftedVgDensity_time_of_ne_zero ha hb ht θ hx).differentiableAt

/-- Time differentiability of `τ ↦ vgDensity a b τ x` at `t` away from the origin (`x ≠ 0`) for
all `0 < a`, `0 < b`, and `0 < t`. -/
theorem differentiableAt_vgDensity_time_of_ne_zero {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) {x : ℝ} (hx : x ≠ 0) :
    DifferentiableAt ℝ (fun τ : ℝ ↦ vgDensity a b τ x) t := by
  simpa only [← driftedVgDensity_zero_drift] using
    differentiableAt_driftedVgDensity_time_of_ne_zero ha hb ht 0 hx

private lemma continuousAt_driftedVgTimeDeriv {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (θ : ℝ) {x : ℝ} (hx : x ≠ 0) :
    ContinuousAt (driftedVgTimeDeriv a b θ t) x := by
  have hδ : 0 < |x| / 2 := half_pos (abs_pos.mpr hx)
  obtain ⟨C, _, hC_le⟩ := driftedHeatKernelPDE_le_of_abs_ge θ hδ
  exact continuousAt_of_dominated (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun y s ↦ driftedHeatKernelPDE θ s y * gammaSubordinatorTimeDeriv a b t s)
    (bound := fun s ↦ C * |gammaSubordinatorTimeDeriv a b t s|)
    (Eventually.of_forall fun y ↦ ((measurable_driftedHeatKernelPDE_left θ y).mul
      (measurable_gammaSubordinatorTimeDeriv a b t)).aestronglyMeasurable)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds x hδ) fun y hy ↦
      (ae_restrict_mem measurableSet_Ioi).mono fun s (hs : 0 < s) ↦ by
        have hdist : |y - x| < |x| / 2 := by simpa [Real.dist_eq] using hy
        have htri := abs_sub_abs_le_abs_sub x y; rw [abs_sub_comm] at htri
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (driftedHeatKernelPDE_nonneg θ s y)]
        exact mul_le_mul_of_nonneg_right (hC_le hs (by linarith)) (abs_nonneg _))
    (((integrableOn_gammaSubordinatorTimeDeriv ha hb ht).norm).const_mul C)
    ((ae_restrict_mem measurableSet_Ioi).mono fun s _ ↦ (((contDiff_heatKernelPDE s).continuous.comp
      (continuous_id.sub continuous_const)).mul continuous_const).continuousAt)

private lemma integrable_uncurry_driftedHeatKernelPDE_mul_of_integrableOn {g : ℝ → ℝ} (θ : ℝ)
    (hg_meas : Measurable g) (hg_int : IntegrableOn g (Ioi 0)) :
    Integrable (Function.uncurry fun y s : ℝ ↦ driftedHeatKernelPDE θ s y * g s)
      (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have hm : Measurable (Function.uncurry fun y s : ℝ ↦ driftedHeatKernelPDE θ s y * g s) :=
    (measurable_uncurry_heatKernelPDE.comp
      (measurable_snd.prodMk (measurable_fst.sub (measurable_const.mul measurable_snd)))).mul
      (hg_meas.comp measurable_snd)
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod_symm _ hm.eNorm.aemeasurable]; simp only [Function.uncurry]
  have hinner : ∀ s : ℝ, 0 < s →
      (∫⁻ y : ℝ, ‖driftedHeatKernelPDE θ s y * g s‖ₑ) = ENNReal.ofReal |g s| := fun s hs ↦ by
    rw [show (fun y : ℝ ↦ ‖driftedHeatKernelPDE θ s y * g s‖ₑ) = fun y : ℝ ↦
        ENNReal.ofReal |g s| * ENNReal.ofReal (driftedHeatKernelPDE θ s y) by
      ext y; rw [Real.eNorm_eq_ofReal_abs, abs_mul,
        abs_of_nonneg (driftedHeatKernelPDE_nonneg θ s y), mul_comm,
        ENNReal.ofReal_mul (abs_nonneg _)], lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_driftedHeatKernelPDE θ hs)
        (ae_of_all _ (driftedHeatKernelPDE_nonneg θ s)),
      integral_driftedHeatKernelPDE θ hs, ENNReal.ofReal_one, mul_one]
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner,
    ← ofReal_integral_eq_lintegral_ofReal hg_int.abs
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun _ _ ↦ abs_nonneg _))]
  exact ENNReal.ofReal_lt_top

private lemma integrable_driftedVgTimeDeriv {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t)
    (θ : ℝ) : Integrable (driftedVgTimeDeriv a b θ t) volume :=
  (integrable_uncurry_driftedHeatKernelPDE_mul_of_integrableOn θ
    (measurable_gammaSubordinatorTimeDeriv a b t)
    (integrableOn_gammaSubordinatorTimeDeriv ha hb ht)).integral_prod_left

private lemma norm_cexp_I_mul_ofReal_aux (ξ x : ℝ) :
    ‖Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ))‖ = 1 := by
  rw [show Complex.I * (ξ : ℂ) * (x : ℂ) = ((ξ * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma angularFourierPos_integral_driftedHeatKernelPDE_mul_aux {g : ℝ → ℝ} (θ ξ : ℝ)
    (hg_meas : Measurable g) (hg_int : IntegrableOn g (Ioi 0)) :
    MeasureTheory.angularFourierPos (fun y : ℝ ↦ Complex.ofReal
          (∫ s in Ioi (0 : ℝ), driftedHeatKernelPDE θ s y * g s)) ξ =
      ∫ s in Ioi (0 : ℝ),
        Complex.exp (-((ξ : ℂ) ^ 2 - Complex.I * (ξ : ℂ) * (θ : ℂ)) * s) * (g s : ℂ) := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let F : ℝ → ℝ → ℂ := fun y s ↦ Complex.exp (Complex.I * (ξ : ℂ) * (y : ℂ)) *
    ((driftedHeatKernelPDE θ s y * g s : ℝ) : ℂ)
  have hreal_int := integrable_uncurry_driftedHeatKernelPDE_mul_of_integrableOn θ hg_meas hg_int
  have hF_int : Integrable (Function.uncurry F) (volume.prod μ) :=
    hreal_int.norm.mono' ((Continuous.aestronglyMeasurable (by fun_prop : Continuous fun p : ℝ × ℝ ↦
      Complex.exp (Complex.I * (ξ : ℂ) * (p.1 : ℂ)))).mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hreal_int.aestronglyMeasurable))
      (Eventually.of_forall fun p ↦ by
        dsimp [Function.uncurry, F]
        rw [norm_mul, norm_cexp_I_mul_ofReal_aux, one_mul, Complex.norm_real, Real.norm_eq_abs])
  rw [MeasureTheory.angularFourierPos_def,
    show (∫ y : ℝ, Complex.exp (Complex.I * (ξ : ℂ) * (y : ℂ)) * Complex.ofReal
        (∫ s in Ioi (0 : ℝ), driftedHeatKernelPDE θ s y * g s)) = ∫ y : ℝ, ∫ s : ℝ, F y s ∂μ from
      integral_congr_ae (ae_of_all _ fun y ↦ by
        dsimp [F, μ]; rw [← integral_complex_ofReal, ← integral_const_mul]),
    integral_integral_swap hF_int]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
  rw [show (fun y : ℝ ↦ F y s) = fun y : ℝ ↦ (Complex.exp (Complex.I * (ξ : ℂ) * (y : ℂ)) *
      (driftedHeatKernelPDE θ s y : ℂ)) * (g s : ℂ) by
        ext y; dsimp [F]; rw [Complex.ofReal_mul]; ring,
    integral_mul_const, ← MeasureTheory.angularFourierPos_def,
    angularFourierPos_driftedHeatKernelPDE hs θ ξ]
  congr 2; ring

private lemma angularFourierPos_driftedVgTimeDeriv {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (θ ξ : ℝ) :
    MeasureTheory.angularFourierPos (fun y : ℝ ↦ (driftedVgTimeDeriv a b θ t y : ℂ)) ξ =
      -(a : ℂ) * Complex.log (1 - Complex.I * ξ * (θ / b) + (ξ : ℂ) ^ 2 / b) *
        (1 - Complex.I * ξ * (θ / b) + (ξ : ℂ) ^ 2 / b) ^ (-(a * t : ℂ)) := by
  have ht₁ : 0 < t / 2 := half_pos ht
  obtain ⟨B, _, _, hB_le, hB_int⟩ :=
    exists_gammaSubordinatorTimeDeriv_dominator_Icc ha hb ht₁ (by linarith : t / 2 < t + 1)
  rw [show (fun y : ℝ ↦ (driftedVgTimeDeriv a b θ t y : ℂ)) = fun y : ℝ ↦ Complex.ofReal
      (∫ s in Ioi (0 : ℝ), driftedHeatKernelPDE θ s y * gammaSubordinatorTimeDeriv a b t s)
      from rfl, angularFourierPos_integral_driftedHeatKernelPDE_mul_aux θ ξ
      (measurable_gammaSubordinatorTimeDeriv a b t)
        (integrableOn_gammaSubordinatorTimeDeriv ha hb ht)]
  let w : ℂ := (ξ : ℂ) ^ 2 - Complex.I * (ξ : ℂ) * (θ : ℂ)
  have hw_re : 0 ≤ w.re := by
    dsimp [w]; simp only [Complex.mul_re, Complex.I_re, Complex.ofReal_re, zero_mul,
      Complex.I_im, Complex.ofReal_im, sub_zero, mul_zero]
    rw [← Complex.ofReal_pow, Complex.ofReal_re]; exact sq_nonneg ξ
  have hre : ∀ s ≥ (0 : ℝ), (-w * (s : ℂ)).re ≤ 0 := fun s hs ↦ by
    simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
      Complex.ofReal_im, mul_zero, sub_zero]; nlinarith
  let Φ : ℝ → ℂ := fun τ ↦
    ∫ s in Ioi (0 : ℝ), Complex.exp (-w * s) * (gammaSubordinatorDensity a b τ s : ℂ)
  let Ψ : ℝ → ℂ := fun τ ↦ (1 + w / b) ^ (-(a * τ : ℂ))
  have hmeas_c : ∀ g : ℝ → ℝ, Measurable g →
      AEStronglyMeasurable (fun s : ℝ ↦ Complex.exp (-w * s) * (g s : ℂ))
        (volume.restrict (Ioi (0 : ℝ))) := fun g hg ↦
    ((Continuous.measurable (by fun_prop : Continuous fun s : ℝ ↦ Complex.exp (-w * (s : ℂ)))).mul
      (Complex.continuous_ofReal.measurable.comp hg)).aestronglyMeasurable
  have hΦ_deriv : HasDerivAt Φ
      (∫ s in Ioi (0 : ℝ), Complex.exp (-w * s) * (gammaSubordinatorTimeDeriv a b t s : ℂ)) t :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Ioo (t / 2) (t + 1)) (x₀ := t)
      (μ := volume.restrict (Ioi (0 : ℝ)))
      (F := fun τ s ↦ Complex.exp (-w * s) * (gammaSubordinatorDensity a b τ s : ℂ))
      (F' := fun τ s ↦ Complex.exp (-w * s) * (gammaSubordinatorTimeDeriv a b τ s : ℂ))
      (bound := B) (isOpen_Ioo.mem_nhds ⟨half_lt_self ht, by linarith⟩)
      (Eventually.of_forall fun τ ↦ hmeas_c _ (measurable_gammaSubordinatorDensity a b τ))
      ((integrableOn_gammaSubordinatorDensity ha hb ht).mono'
        (hmeas_c _ (measurable_gammaSubordinatorDensity a b t))
        ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun s hs ↦ by
          rw [norm_mul, Complex.norm_exp, Complex.norm_real,
            Real.norm_of_nonneg (gammaSubordinatorDensity_nonneg a b t s)]
          simpa using mul_le_of_le_one_left (gammaSubordinatorDensity_nonneg a b t s)
            (Real.exp_le_one_iff.mpr (hre s hs.le)))))
      (hmeas_c _ (measurable_gammaSubordinatorTimeDeriv a b t))
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun s hs τ hτ ↦ by
        rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_of_le_one_left (abs_nonneg _)
          (Real.exp_le_one_iff.mpr (hre s hs.le))).trans (hB_le τ ⟨hτ.1.le, hτ.2.le⟩ s hs)))
      hB_int ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun s hs τ hτ ↦ by
        simpa using ((hasDerivAt_gammaSubordinatorDensity_time_at ha hb
          (ht₁.trans hτ.1) hs).ofReal_comp).const_mul (Complex.exp (-w * s))))).2
  have hbase_re : 0 < (1 + w / b).re := by
    simp only [Complex.add_re, Complex.one_re, Complex.div_ofReal_re]
    linarith [div_pos (by linarith : 0 < b + w.re) hb,
      show 1 + w.re / b = (b + w.re) / b by field_simp [hb.ne']]
  have hbase_ne : 1 + w / b ≠ 0 := fun h0 ↦ by simp [h0] at hbase_re
  have hΨ_deriv : HasDerivAt Ψ
      (-(a : ℂ) * Complex.log (1 + w / b) * (1 + w / b) ^ (-(a * t : ℂ))) t := by
    rw [show Ψ = fun τ : ℝ ↦ Complex.exp (Complex.log (1 + w / b) * (-(a : ℂ) * (τ : ℂ))) from
      funext fun τ ↦ by dsimp [Ψ]; rw [Complex.cpow_def_of_ne_zero hbase_ne]; congr 1; ring]
    exact (by simpa using (((hasDerivAt_id t).ofReal_comp.const_mul (-(a : ℂ))).const_mul
      (Complex.log (1 + w / b))) : HasDerivAt (fun u : ℝ ↦ Complex.log (1 + w / b) *
      (-(a : ℂ) * (u : ℂ))) (Complex.log (1 + w / b) * (-(a : ℂ))) t).cexp.congr_deriv (by
        rw [← Complex.cpow_def_of_ne_zero hbase_ne]; simp only [neg_mul]; ring)
  have hΦΨ : Φ =ᶠ[𝓝 t] Ψ := (eventually_gt_nhds ht).mono fun τ hτ ↦ by
    have hF := angularFourierPos_integral_driftedHeatKernelPDE_mul_aux θ ξ
      (measurable_gammaSubordinatorDensity a b τ) (integrableOn_gammaSubordinatorDensity ha hb hτ)
    rw [show (fun y : ℝ ↦ Complex.ofReal
          (∫ s in Ioi (0 : ℝ), driftedHeatKernelPDE θ s y * gammaSubordinatorDensity a b τ s)) =
        fun y : ℝ ↦ (driftedVgDensity a b θ τ y : ℂ) from
      funext fun y ↦ congrArg Complex.ofReal (driftedVgDensity_of_pos ha hb hτ θ y).symm,
      angularFourierPos_driftedVgDensity ha hb hτ θ ξ] at hF
    dsimp [Φ, Ψ]; rw [← hF]; congr 1; dsimp [w]; ring
  rw [hΦ_deriv.unique (hΨ_deriv.congr_of_eventuallyEq hΦΨ),
    show 1 + w / b = 1 - Complex.I * ξ * (θ / b) + (ξ : ℂ) ^ 2 / b by dsimp [w]; ring]

private lemma local_c1_driftedVgDensity_of_abs_gt {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (θ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    (∀ z : ℝ, δ < |z| → DifferentiableAt ℝ (driftedVgDensity a b θ t) z) ∧
      (∀ z : ℝ, δ < |z| → ContinuousAt (deriv (driftedVgDensity a b θ t)) z) := by
  obtain ⟨C₀, _, hC₀_le⟩ := driftedHeatKernelPDE_le_of_abs_ge θ hδ
  obtain ⟨C₁, _, hC₁_le⟩ := abs_deriv_driftedHeatKernelPDE_le_of_abs_ge θ hδ
  have hh_int := integrableOn_gammaSubordinatorDensity ha hb ht
  have hball_ge : ∀ {z y : ℝ}, |y - z| < |z| - δ → δ < |y| := fun {z y} hdist ↦ by
    have htri := abs_sub_abs_le_abs_sub z y; rw [abs_sub_comm] at htri; linarith
  have hbd_d : ∀ {z y s : ℝ}, 0 < s → y ∈ Metric.ball z (|z| - δ) →
      ‖deriv (driftedHeatKernelPDE θ s) y * gammaSubordinatorDensity a b t s‖ ≤
        C₁ * gammaSubordinatorDensity a b t s := fun {z y s} hs hy ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gammaSubordinatorDensity_nonneg a b t s)]
    exact mul_le_mul_of_nonneg_right
      (hC₁_le hs (hball_ge (by simpa [Real.dist_eq] using hy)).le)
      (gammaSubordinatorDensity_nonneg a b t s)
  have hhasDeriv : ∀ z : ℝ, δ < |z| → HasDerivAt (driftedVgDensity a b θ t)
      (∫ s in Ioi (0 : ℝ),
        deriv (driftedHeatKernelPDE θ s) z * gammaSubordinatorDensity a b t s) z := fun z hz ↦
    ((hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Metric.ball z (|z| - δ)) (x₀ := z)
      (μ := volume.restrict (Ioi (0 : ℝ)))
      (F := fun y s ↦ driftedHeatKernelPDE θ s y * gammaSubordinatorDensity a b t s)
      (F' := fun y s ↦ deriv (driftedHeatKernelPDE θ s) y * gammaSubordinatorDensity a b t s)
      (bound := fun s ↦ C₁ * gammaSubordinatorDensity a b t s)
      (Metric.ball_mem_nhds z (sub_pos.mpr hz))
      (Eventually.of_forall fun y ↦ ((measurable_driftedHeatKernelPDE_left θ y).mul
        (measurable_gammaSubordinatorDensity a b t)).aestronglyMeasurable)
      ((hh_int.const_mul C₀).mono' ((measurable_driftedHeatKernelPDE_left θ z).mul
        (measurable_gammaSubordinatorDensity a b t)).aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Ioi).mono fun s (hs : 0 < s) ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (driftedHeatKernelPDE_nonneg θ s z),
            abs_of_nonneg (gammaSubordinatorDensity_nonneg a b t s)]
          exact mul_le_mul_of_nonneg_right (hC₀_le hs hz.le)
            (gammaSubordinatorDensity_nonneg a b t s)))
      (((measurable_deriv_driftedHeatKernelPDE_left θ z).mul
        (measurable_gammaSubordinatorDensity a b t)).aestronglyMeasurable)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun s hs y hy ↦ hbd_d hs hy))
      (hh_int.const_mul C₁) ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun s _ y _ ↦
        (((contDiff_heatKernelPDE s).differentiable (by simp) _).comp y
          (differentiableAt_id.sub (differentiableAt_const _))).hasDerivAt.mul_const _))).2
      ).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ driftedVgDensity_of_pos ha hb ht θ y)
  refine ⟨fun z hz ↦ (hhasDeriv z hz).differentiableAt, fun z hz ↦ ?_⟩
  have hev : deriv (driftedVgDensity a b θ t) =ᶠ[𝓝 z] fun y : ℝ ↦
      ∫ s in Ioi (0 : ℝ), deriv (driftedHeatKernelPDE θ s) y * gammaSubordinatorDensity a b t s :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds z (sub_pos.mpr hz)) fun y hy ↦
      (hhasDeriv y (hball_ge (by simpa [Real.dist_eq] using hy))).deriv
  exact (continuousAt_of_dominated (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun y s ↦ deriv (driftedHeatKernelPDE θ s) y * gammaSubordinatorDensity a b t s)
    (bound := fun s ↦ C₁ * gammaSubordinatorDensity a b t s)
    (Eventually.of_forall fun y ↦ ((measurable_deriv_driftedHeatKernelPDE_left θ y).mul
      (measurable_gammaSubordinatorDensity a b t)).aestronglyMeasurable)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds z (sub_pos.mpr hz)) fun y hy ↦
      (ae_restrict_mem measurableSet_Ioi).mono fun s (hs : 0 < s) ↦ hbd_d hs hy)
    (hh_int.const_mul C₁) ((ae_restrict_mem measurableSet_Ioi).mono fun s (hs : 0 < s) ↦ by
      have hc : Continuous fun y : ℝ ↦ deriv (driftedHeatKernelPDE θ s) y := by
        rw [show (fun y : ℝ ↦ deriv (driftedHeatKernelPDE θ s) y) =
            fun y : ℝ ↦ -((y - θ * s) / (2 * s)) * heatKernelPDE s (y - θ * s) from
          funext fun y ↦ by rw [deriv_driftedHeatKernelPDE_space_eq,
            deriv_heatKernelPDE_space_eq hs]]
        exact (by fun_prop : Continuous fun y : ℝ ↦ -((y - θ * s) / (2 * s))).mul
          ((contDiff_heatKernelPDE s).continuous.comp (continuous_id.sub continuous_const))
      exact (hc.mul continuous_const).continuousAt)).congr hev.symm

/-! ### 2. Gaussian Mollification Regularity and Mollified Non-Local Equations -/

private lemma integrable_deriv_heatKernelPDE_mul_of_integrable {ε : ℝ} (hε : 0 < ε)
    {f : ℝ → ℝ} (hf : Integrable f volume) (x : ℝ) :
    Integrable (fun y : ℝ ↦ deriv (heatKernelPDE ε) (x - y) * f y) volume :=
  (hf.abs.const_mul ((4 * Real.pi) ^ (-(1 / 2 : ℝ)) * ε ^ (-1 : ℝ))).mono'
    (((((contDiff_heatKernelPDE ε).continuous_deriv le_top).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable).mul hf.aestronglyMeasurable)
    (Eventually.of_forall fun y ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (abs_deriv_heatKernelPDE_le hε (x - y)) (abs_nonneg _))

private lemma hasDerivAt_heatSemigroupPDE_of_integrable {ε : ℝ} (hε : 0 < ε)
    {f : ℝ → ℝ} (hf : Integrable f volume) (x : ℝ) :
    HasDerivAt (heatSemigroupPDE ε f) (∫ y : ℝ, deriv (heatKernelPDE ε) (x - y) * f y) x :=
  ((hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Metric.ball x 1) (x₀ := x) (μ := volume)
    (F := fun z y ↦ heatKernelPDE ε (z - y) * f y)
    (F' := fun z y ↦ deriv (heatKernelPDE ε) (z - y) * f y)
    (bound := fun y ↦ ((4 * Real.pi) ^ (-(1 / 2 : ℝ)) * ε ^ (-1 : ℝ)) * |f y|)
    (Metric.ball_mem_nhds x zero_lt_one)
    (Eventually.of_forall fun z ↦ (((contDiff_heatKernelPDE ε).continuous.comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable).mul hf.aestronglyMeasurable)
    (integrable_heatKernelPDE_mul_of_integrable hε hf x)
    (integrable_deriv_heatKernelPDE_mul_of_integrable hε hf x).aestronglyMeasurable
    (Eventually.of_forall fun y z _ ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (abs_deriv_heatKernelPDE_le hε (z - y)) (abs_nonneg _))
    (hf.norm.const_mul _) (Eventually.of_forall fun y z _ ↦ by
      have hcomp : HasDerivAt (heatKernelPDE ε ∘ fun w : ℝ ↦ w - y)
          (-((z - y) / (2 * ε)) * heatKernelPDE ε (z - y) * 1) z :=
        (hasDerivAt_heatKernelPDE_space hε (z - y)).comp z ((hasDerivAt_id z).sub_const y)
      exact (hcomp.congr_deriv (by rw [deriv_heatKernelPDE_space_eq hε, mul_one])).mul_const _)).2
    ).congr_of_eventuallyEq (Eventually.of_forall fun z ↦ heatSemigroupPDE_of_pos hε f z)

private lemma differentiable_heatSemigroupPDE_of_integrable {ε : ℝ} (hε : 0 < ε)
    {f : ℝ → ℝ} (hf : Integrable f volume) : Differentiable ℝ (heatSemigroupPDE ε f) :=
  fun x ↦ (hasDerivAt_heatSemigroupPDE_of_integrable hε hf x).differentiableAt

private lemma continuous_deriv_heatSemigroupPDE_of_integrable {ε : ℝ} (hε : 0 < ε)
    {f : ℝ → ℝ} (hf : Integrable f volume) : Continuous (deriv (heatSemigroupPDE ε f)) := by
  rw [show deriv (heatSemigroupPDE ε f) = fun x : ℝ ↦ ∫ y : ℝ, deriv (heatKernelPDE ε) (x - y) * f y
    from funext fun x ↦ (hasDerivAt_heatSemigroupPDE_of_integrable hε hf x).deriv]
  exact continuous_of_dominated
    (bound := fun y ↦ ((4 * Real.pi) ^ (-(1 / 2 : ℝ)) * ε ^ (-1 : ℝ)) * |f y|)
    (fun x ↦ (integrable_deriv_heatKernelPDE_mul_of_integrable hε hf x).aestronglyMeasurable)
    (fun x ↦ Eventually.of_forall fun y ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (abs_deriv_heatKernelPDE_le hε (x - y)) (abs_nonneg _))
    (hf.norm.const_mul _) (Eventually.of_forall fun y ↦
      (((contDiff_heatKernelPDE ε).continuous_deriv le_top).comp
        (continuous_id.sub continuous_const)).mul continuous_const)

private lemma abs_heatSemigroupPDE_le_of_integrable {ε : ℝ} (hε : 0 < ε)
    {f : ℝ → ℝ} (hf : Integrable f volume) (x : ℝ) :
    |heatSemigroupPDE ε f x| ≤ (1 / Real.sqrt (4 * Real.pi * ε)) * ∫ y : ℝ, |f y| := by
  rw [heatSemigroupPDE_of_pos hε f x]
  exact abs_integral_le_integral_abs.trans ((integral_mono
    (integrable_heatKernelPDE_mul_of_integrable hε hf x).abs (hf.abs.const_mul _) fun y ↦ by
      rw [abs_mul, abs_of_nonneg (heatKernelPDE_nonneg ε (x - y))]
      exact mul_le_mul_of_nonneg_right (heatKernelPDE_le_inv_sqrt hε _) (abs_nonneg _)).trans_eq
    (integral_const_mul _ _))

private lemma abs_deriv_heatSemigroupPDE_le_of_integrable {ε : ℝ} (hε : 0 < ε)
    {f : ℝ → ℝ} (hf : Integrable f volume) (x : ℝ) :
    |deriv (heatSemigroupPDE ε f) x| ≤
      ((4 * Real.pi) ^ (-(1 / 2 : ℝ)) * ε ^ (-1 : ℝ)) * ∫ y : ℝ, |f y| := by
  rw [(hasDerivAt_heatSemigroupPDE_of_integrable hε hf x).deriv]
  exact abs_integral_le_integral_abs.trans ((integral_mono
    (integrable_deriv_heatKernelPDE_mul_of_integrable hε hf x).abs (hf.abs.const_mul _) fun y ↦ by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (abs_deriv_heatKernelPDE_le hε _) (abs_nonneg _)).trans_eq
    (integral_const_mul _ _))

private lemma integrable_deriv_heatSemigroupPDE_of_integrable {ε : ℝ} (hε : 0 < ε)
    {f : ℝ → ℝ} (hf : Integrable f volume) : Integrable (deriv (heatSemigroupPDE ε f)) volume := by
  have hm : AEStronglyMeasurable (Function.uncurry fun x y : ℝ ↦
      deriv (heatKernelPDE ε) (x - y) * f y) (volume.prod volume) :=
    ((((contDiff_heatKernelPDE ε).continuous_deriv le_top).comp
      (continuous_fst.sub continuous_snd)).aestronglyMeasurable).mul
      (hf.aestronglyMeasurable.comp_snd)
  have hprod : Integrable (Function.uncurry fun x y : ℝ ↦ deriv (heatKernelPDE ε) (x - y) * f y)
      (volume.prod volume) := by
    refine ⟨hm, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod_symm _ hm.eNorm]; simp only [Function.uncurry]
    have hinner : ∀ y : ℝ, (∫⁻ x : ℝ, ‖deriv (heatKernelPDE ε) (x - y) * f y‖ₑ) =
        ENNReal.ofReal (∫ w : ℝ, |deriv (heatKernelPDE ε) w|) * ENNReal.ofReal |f y| := fun y ↦ by
      rw [show (fun x : ℝ ↦ ‖deriv (heatKernelPDE ε) (x - y) * f y‖ₑ) = fun x : ℝ ↦
            ENNReal.ofReal |deriv (heatKernelPDE ε) (x - y)| * ENNReal.ofReal |f y| by
          ext x; rw [Real.eNorm_eq_ofReal_abs, abs_mul, ENNReal.ofReal_mul (abs_nonneg _)],
        lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
        lintegral_sub_right_eq_self (fun w : ℝ ↦ ENNReal.ofReal |deriv (heatKernelPDE ε) w|) y,
        ← ofReal_integral_eq_lintegral_ofReal (integrable_deriv_heatKernelPDE hε).abs
          (ae_of_all _ fun _ ↦ abs_nonneg _)]
    simp_rw [hinner]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← ofReal_integral_eq_lintegral_ofReal hf.abs (ae_of_all _ fun _ ↦ abs_nonneg _)]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  exact hprod.integral_prod_left.congr (Eventually.of_forall fun x ↦
    (hasDerivAt_heatSemigroupPDE_of_integrable hε hf x).deriv.symm)

private lemma heatSemigroupPDE_driftedVgTimeDeriv_eq_neg_add_generalizedWeylDeriv
    {a b t ε : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hε : 0 < ε) (θ x : ℝ) :
    heatSemigroupPDE ε (driftedVgTimeDeriv a b θ t) x =
      -(generalizedWeylDerivPos a (driftedGammaRatePos b θ)
          (heatSemigroupPDE ε (driftedVgDensity a b θ t)) x +
        generalizedWeylDerivNeg a (driftedGammaRateNeg b θ)
          (heatSemigroupPDE ε (driftedVgDensity a b θ t)) x) := by
  let u := driftedVgDensity a b θ t; let v := driftedVgTimeDeriv a b θ t
  let uε := heatSemigroupPDE ε u; let vε := heatSemigroupPDE ε v
  let r₁ := driftedGammaRatePos b θ; let r₂ := driftedGammaRateNeg b θ
  have hr₁ := driftedGammaRatePos_pos hb θ; have hr₂ := driftedGammaRateNeg_pos hb θ
  have hu_int := integrable_driftedVgDensity ha hb ht θ
  have hv_int := integrable_driftedVgTimeDeriv ha hb ht θ
  have huε_d := differentiable_heatSemigroupPDE_of_integrable hε hu_int
  have huε_c := continuous_deriv_heatSemigroupPDE_of_integrable hε hu_int
  have hM₀ := abs_heatSemigroupPDE_le_of_integrable hε hu_int
  have hM₁ := abs_deriv_heatSemigroupPDE_le_of_integrable hε hu_int
  have huε_i := integrable_heatSemigroupPDE hε hu_int
  have huε'_i := integrable_deriv_heatSemigroupPDE_of_integrable hε hu_int
  have hvε_c := (differentiable_heatSemigroupPDE_of_integrable hε hv_int).continuous
  have hvε_i := integrable_heatSemigroupPDE hε hv_int
  let g₂ := generalizedWeylDerivPos a r₁ uε; let g₃ := generalizedWeylDerivNeg a r₂ uε
  have hc₂ := continuous_generalizedWeylDerivPos ha hr₁ huε_d huε_c hM₀ hM₁
  have hc₃ := continuous_generalizedWeylDerivNeg ha hr₂ huε_d huε_c hM₀ hM₁
  have hi₂ := integrable_generalizedWeylDerivPos ha hr₁ huε_d huε_c hM₀ hM₁ huε'_i
  have hi₃ := integrable_generalizedWeylDerivNeg ha hr₂ huε_d huε_c hM₀ hM₁ huε'_i
  let d : ℝ → ℂ := fun z ↦ (vε z : ℂ) + (g₂ z : ℂ) + (g₃ z : ℂ)
  have hd_c : Continuous d := ((Complex.continuous_ofReal.comp hvε_c).add
    (Complex.continuous_ofReal.comp hc₂)).add (Complex.continuous_ofReal.comp hc₃)
  have hd_i : Integrable d volume := ((Complex.ofRealCLM.integrable_comp hvε_i).add
    (Complex.ofRealCLM.integrable_comp hi₂)).add (Complex.ofRealCLM.integrable_comp hi₃)
  have hfourier_d : 𝓕 d = 0 := by
    ext η; have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    let ξ : ℝ := -(2 * Real.pi * η)
    have hη : -ξ / (2 * Real.pi) = η := by dsimp [ξ]; field_simp [hpi]
    have hcexp : ∀ {f : ℝ → ℝ}, Integrable f volume →
        Integrable (fun z : ℝ ↦ Complex.exp (Complex.I * (ξ : ℂ) * (z : ℂ)) * (f z : ℂ)) volume :=
      fun hf ↦ (Complex.ofRealCLM.integrable_comp hf).norm.mono'
        ((Continuous.aestronglyMeasurable (by fun_prop)).mul
          (Complex.ofRealCLM.integrable_comp hf).aestronglyMeasurable)
        (Eventually.of_forall fun z ↦ by
          rw [norm_mul, norm_cexp_I_mul_ofReal_aux, one_mul]; exact le_rfl)
    have hang_add : MeasureTheory.angularFourierPos d ξ =
        MeasureTheory.angularFourierPos (fun z : ℝ ↦ (vε z : ℂ)) ξ +
          MeasureTheory.angularFourierPos (fun z : ℝ ↦ (g₂ z : ℂ)) ξ +
          MeasureTheory.angularFourierPos (fun z : ℝ ↦ (g₃ z : ℂ)) ξ := by
      simp only [MeasureTheory.angularFourierPos_def, d, mul_add]
      rw [integral_add
            (f := fun z : ℝ ↦ Complex.exp (Complex.I * (ξ : ℂ) * (z : ℂ)) * (vε z : ℂ) +
              Complex.exp (Complex.I * (ξ : ℂ) * (z : ℂ)) * (g₂ z : ℂ))
            ((hcexp hvε_i).add (hcexp hi₂)) (hcexp hi₃),
        integral_add (hcexp hvε_i) (hcexp hi₂)]
    rw [← hη, ← MeasureTheory.angularFourierPos_eq_fourier, hang_add, Pi.zero_apply,
      angularFourierPos_heatSemigroupPDE hε hv_int ξ,
      angularFourierPos_driftedVgTimeDeriv ha hb ht θ ξ,
      angularFourierPos_generalizedWeylDerivPos ha hr₁ huε_d huε_c hM₀ hM₁ huε_i huε'_i ξ,
      angularFourierPos_generalizedWeylDerivNeg ha hr₂ huε_d huε_c hM₀ hM₁ huε_i huε'_i ξ,
      angularFourierPos_heatSemigroupPDE hε hu_int ξ,
      angularFourierPos_driftedVgDensity ha hb ht θ ξ]
    linear_combination (a : ℂ) * Complex.exp (-(ε : ℂ) * (ξ : ℂ) ^ 2) *
      (1 - Complex.I * ξ * (θ / b) + (ξ : ℂ) ^ 2 / b) ^ (-(a * t : ℂ)) *
      clog_driftedGammaRate hb θ ξ
  linarith [Complex.ofReal_eq_zero.mp (by
    simpa [d] using congrFun (hd_c.eq_zero_of_fourier_eq_zero hd_i hfourier_d) x :
      ((vε x + g₂ x + g₃ x : ℝ) : ℂ) = 0)]

private lemma heatSemigroupPDE_vgTimeDeriv_eq_phillipsGammaOp
    {a b t ε : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hε : 0 < ε) (x : ℝ) :
    heatSemigroupPDE ε (driftedVgTimeDeriv a b 0 t) x =
      phillipsGammaOp a b (heatSemigroupPDE ε (vgDensity a b t)) x := by
  have hu_int := integrable_vgDensity ha hb ht
  rw [heatSemigroupPDE_driftedVgTimeDeriv_eq_neg_add_generalizedWeylDeriv ha hb ht hε 0 x,
    driftedGammaRatePos_zero, driftedGammaRateNeg_zero,
    show driftedVgDensity a b 0 t = vgDensity a b t from funext (driftedVgDensity_zero_drift a b t),
    phillipsGammaOp_eq_neg_add_generalizedWeylDeriv ha hb
      (differentiable_heatSemigroupPDE_of_integrable hε hu_int)
      (continuous_deriv_heatSemigroupPDE_of_integrable hε hu_int)
      (abs_heatSemigroupPDE_le_of_integrable hε hu_int)
      (abs_deriv_heatSemigroupPDE_le_of_integrable hε hu_int)
      (integrable_heatSemigroupPDE hε hu_int)
      (integrable_deriv_heatSemigroupPDE_of_integrable hε hu_int) x]

/-! ### 3. Smooth Cutoff Decomposition and Gaussian Approximate Identity -/

private lemma c1_cutoff_decomposition {x r : ℝ} (hr : 0 < r)
    {u : ℝ → ℝ} (hu_meas : Measurable u) (hu_int : Integrable u volume)
    (hu_diff : ∀ y ∈ Ioo (x - 2 * r) (x + 2 * r), DifferentiableAt ℝ u y)
    (hu'_cont : ContinuousOn (deriv u) (Ioo (x - 2 * r) (x + 2 * r))) :
    ∃ u₁ u₂ : ℝ → ℝ, ∃ M₀ M₁ : ℝ, 0 ≤ M₀ ∧ 0 ≤ M₁ ∧
      (∀ y : ℝ, u y = u₁ y + u₂ y) ∧ Differentiable ℝ u₁ ∧ Continuous (deriv u₁) ∧
      Integrable u₁ volume ∧ Integrable (deriv u₁) volume ∧
      (∀ y : ℝ, |u₁ y| ≤ M₀) ∧ (∀ y : ℝ, |deriv u₁ y| ≤ M₁) ∧
      (∀ y ∈ Ioo (x - r) (x + r), u₁ y = u y) ∧
      Measurable u₂ ∧ Integrable u₂ volume ∧ (∀ y ∈ Icc (x - r) (x + r), u₂ y = 0) := by
  let χ : ContDiffBump x := ⟨r, 3 * r / 2, hr, by linarith⟩
  let u₁ : ℝ → ℝ := fun y ↦ χ y * u y; let u₂ : ℝ → ℝ := fun y ↦ (1 - χ y) * u y
  have hu₁_zero : ∀ y ∉ Icc (x - 3 * r / 2) (x + 3 * r / 2), u₁ y = 0 := fun y hy ↦ by
    have hge : χ.rOut ≤ dist y x := by
      rw [Real.dist_eq]; dsimp [χ]
      rcases not_and_or.mp hy with h1 | h2
      · push Not at h1; rw [abs_of_neg (by linarith)]; linarith
      · push Not at h2; rw [abs_of_pos (by linarith)]; linarith
    simp [u₁, χ.zero_of_le_dist hge]
  have hu₁_ev0 : ∀ y ∉ Icc (x - 3 * r / 2) (x + 3 * r / 2), u₁ =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) :=
    fun y hy ↦ Filter.eventually_of_mem (isClosed_Icc.isOpen_compl.mem_nhds hy) hu₁_zero
  have hχ_d : Differentiable ℝ (χ : ℝ → ℝ) := (χ.contDiff (n := 1)).differentiable one_ne_zero
  have hχ_c1 : Continuous (deriv (χ : ℝ → ℝ)) := (χ.contDiff (n := 1)).continuous_deriv le_rfl
  have hu₁_diff : Differentiable ℝ u₁ := fun y ↦ by
    by_cases hy : y ∈ Ioo (x - 2 * r) (x + 2 * r)
    · exact (hχ_d y).mul (hu_diff y hy)
    · exact ((hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq (hu₁_ev0 y fun h ↦
        hy ⟨by linarith [h.1], by linarith [h.2]⟩)).differentiableAt
  have hu₁_cont : Continuous (deriv u₁) := continuous_iff_continuousAt.mpr fun y ↦ by
    by_cases hy : y ∈ Ioo (x - 2 * r) (x + 2 * r)
    · have hev : deriv u₁ =ᶠ[𝓝 y] fun w ↦ deriv (χ : ℝ → ℝ) w * u w + χ w * deriv u w :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hy) fun w hw ↦
          ((hχ_d w).hasDerivAt.mul (hu_diff w hw).hasDerivAt).deriv
      exact ((hχ_c1.continuousAt.mul (hu_diff y hy).continuousAt).add
        (χ.continuous.continuousAt.mul (hu'_cont.continuousAt (isOpen_Ioo.mem_nhds hy)))).congr
        hev.symm
    · have hmem : y ∈ (Icc (x - 3 * r / 2) (x + 3 * r / 2))ᶜ := fun h ↦
        hy ⟨by linarith [h.1], by linarith [h.2]⟩
      have hev : deriv u₁ =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem (isClosed_Icc.isOpen_compl.mem_nhds hmem) fun w hw ↦ by
          rw [(hu₁_ev0 w hw).deriv_eq, deriv_const]
      exact continuousAt_const.congr hev.symm
  have hu₁'_zero : ∀ y ∉ Icc (x - 2 * r) (x + 2 * r), deriv u₁ y = 0 := fun y hy ↦ by
    rw [(hu₁_ev0 y fun h ↦ hy ⟨by linarith [h.1], by linarith [h.2]⟩).deriv_eq, deriv_const]
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hu₁_diff.continuous.continuousOn (s := Icc (x - 2 * r) (x + 2 * r)))
  obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hu₁_cont.continuousOn (s := Icc (x - 2 * r) (x + 2 * r)))
  have hχ_one : ∀ y ∈ Icc (x - r) (x + r), χ y = 1 := fun y hy ↦
    χ.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq]
      exact abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩)
  refine ⟨u₁, u₂, max B₀ 0, max B₁ 0, le_max_right _ _, le_max_right _ _,
    fun y ↦ by dsimp [u₁, u₂]; ring, hu₁_diff, hu₁_cont,
    hu_int.norm.mono' (χ.continuous.aestronglyMeasurable.mul hu_int.aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg χ.nonneg]
        exact mul_le_of_le_one_left (abs_nonneg _) χ.le_one),
    (hu₁_cont.continuousOn.integrableOn_Icc.integrable_indicator measurableSet_Icc).congr
      (Eventually.of_forall fun y ↦ by
        by_cases hy : y ∈ Icc (x - 2 * r) (x + 2 * r)
        · exact indicator_of_mem hy _
        · rw [indicator_of_notMem hy, hu₁'_zero y hy]),
    fun y ↦ by
      by_cases hy : y ∈ Icc (x - 2 * r) (x + 2 * r)
      · exact (by simpa [Real.norm_eq_abs] using hB₀ y hy : |u₁ y| ≤ B₀).trans (le_max_left _ _)
      · rw [hu₁_zero y fun h ↦ hy ⟨by linarith [h.1], by linarith [h.2]⟩, abs_zero]
        exact le_max_right _ _,
    fun y ↦ by
      by_cases hy : y ∈ Icc (x - 2 * r) (x + 2 * r)
      · exact (by simpa [Real.norm_eq_abs] using hB₁ y hy : |deriv u₁ y| ≤ B₁).trans
          (le_max_left _ _)
      · rw [hu₁'_zero y hy, abs_zero]; exact le_max_right _ _,
    fun y hy ↦ by simp [u₁, hχ_one y ⟨hy.1.le, hy.2.le⟩],
    (continuous_const.sub χ.continuous).measurable.mul hu_meas,
    hu_int.norm.mono' ((continuous_const.sub χ.continuous).aestronglyMeasurable.mul
      hu_int.aestronglyMeasurable) (Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr χ.le_one)]
        exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [χ.nonneg' y])),
    fun y hy ↦ by simp [u₂, hχ_one y hy]⟩

private lemma integrable_heatKernelPDE_mul_sub {s : ℝ} (hs : 0 < s)
    {f : ℝ → ℝ} (hf : Integrable f volume) (x : ℝ) :
    Integrable (fun w : ℝ ↦ heatKernelPDE s w * (f (x - w) - f x)) volume := by
  have hf_sub : Integrable (fun w : ℝ ↦ heatKernelPDE s w * f (x - w)) volume := by
    simpa [sub_sub_cancel] using
      (integrable_heatKernelPDE_mul_of_integrable hs hf x).comp_sub_left x
  exact (hf_sub.sub ((integrable_heatKernelPDE hs).mul_const (f x))).congr
    (Eventually.of_forall fun w ↦ by dsimp only [Pi.sub_apply]; ring)

private lemma heatSemigroupPDE_sub_eq_integral {s : ℝ} (hs : 0 < s)
    {f : ℝ → ℝ} (hf : Integrable f volume) (x : ℝ) :
    heatSemigroupPDE s f x - f x = ∫ w : ℝ, heatKernelPDE s w * (f (x - w) - f x) := by
  rw [heatSemigroupPDE_eq_integral_sub hs f x]
  have hf_sub : Integrable (fun w : ℝ ↦ heatKernelPDE s w * f (x - w)) volume := by
    simpa [sub_sub_cancel] using
      (integrable_heatKernelPDE_mul_of_integrable hs hf x).comp_sub_left x
  conv_lhs => rw [show f x = ∫ w : ℝ, heatKernelPDE s w * f x by
    rw [integral_mul_const, integral_heatKernelPDE hs, one_mul]]
  rw [← integral_sub hf_sub ((integrable_heatKernelPDE hs).mul_const (f x))]
  exact integral_congr_ae (Eventually.of_forall fun w ↦ by dsimp only [Pi.sub_apply]; ring)

private lemma abs_integral_compl_heatKernelPDE_mul_sub_le {δ s C : ℝ}
    (hδ : 0 < δ) (hs : 0 < s) (hC : 0 ≤ C)
    (hC_le : ∀ {w : ℝ}, δ ≤ |w| → heatKernelPDE s w ≤ C * Real.sqrt s)
    {f : ℝ → ℝ} (hf : Integrable f volume) (x : ℝ) {S : Set ℝ}
    (hS_meas : MeasurableSet S) (hS_compl : ∀ w ∈ Sᶜ, δ ≤ |w|) :
    |∫ w in Sᶜ, heatKernelPDE s w * (f (x - w) - f x)| ≤
      C * (∫ z : ℝ, |f z|) * Real.sqrt s + (2 / δ ^ 2) * |f x| * s := by
  obtain ⟨hsq_int, hsq_eq⟩ := integral_sq_mul_heatKernelPDE hs
  have hf_shift : Integrable (fun w : ℝ ↦ |f (x - w)|) volume := hf.abs.comp_sub_left x
  have hdom : Integrable (fun w : ℝ ↦
      (C * Real.sqrt s) * |f (x - w)| + ((|f x| / δ ^ 2) * (w ^ 2 * heatKernelPDE s w))) volume :=
    (hf_shift.const_mul _).add (hsq_int.const_mul _)
  calc |∫ w in Sᶜ, heatKernelPDE s w * (f (x - w) - f x)|
      ≤ ∫ w in Sᶜ, |heatKernelPDE s w * (f (x - w) - f x)| := abs_integral_le_integral_abs
    _ ≤ ∫ w in Sᶜ, ((C * Real.sqrt s) * |f (x - w)| +
          ((|f x| / δ ^ 2) * (w ^ 2 * heatKernelPDE s w))) :=
        setIntegral_mono_on (integrable_heatKernelPDE_mul_sub hs hf x).integrableOn.abs
          hdom.integrableOn hS_meas.compl fun w hw ↦ by
            have hw_ge := hS_compl w hw
            rw [abs_mul, abs_of_nonneg (heatKernelPDE_nonneg s w)]
            have h1 := mul_le_mul_of_nonneg_right (hC_le hw_ge) (abs_nonneg (f (x - w)))
            have h2 : heatKernelPDE s w * |f x| ≤
                (|f x| / δ ^ 2) * (w ^ 2 * heatKernelPDE s w) := by
              have hsq : δ ^ 2 ≤ w ^ 2 := by rw [← sq_abs w]; exact pow_le_pow_left₀ hδ.le hw_ge 2
              exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (heatKernelPDE_nonneg s w)
                ((one_le_div (sq_pos_of_pos hδ)).mpr hsq)) (abs_nonneg _)).trans_eq (by ring)
            exact (mul_le_mul_of_nonneg_left (abs_sub _ _) (heatKernelPDE_nonneg s w)).trans
              ((mul_add _ _ _).trans_le (add_le_add h1 h2))
    _ ≤ ∫ w : ℝ, ((C * Real.sqrt s) * |f (x - w)| +
          ((|f x| / δ ^ 2) * (w ^ 2 * heatKernelPDE s w))) :=
        setIntegral_le_integral hdom (ae_of_all _ fun w ↦
          add_nonneg (mul_nonneg (mul_nonneg hC (Real.sqrt_nonneg _)) (abs_nonneg _))
            (mul_nonneg (div_nonneg (abs_nonneg _) (sq_nonneg _))
              (mul_nonneg (sq_nonneg _) (heatKernelPDE_nonneg s w))))
    _ = C * (∫ z : ℝ, |f z|) * Real.sqrt s + (2 / δ ^ 2) * |f x| * s := by
        rw [integral_add (hf_shift.const_mul _) (hsq_int.const_mul _), integral_const_mul,
          integral_const_mul, integral_sub_left_eq_self (fun z : ℝ ↦ |f z|) volume x, hsq_eq]; ring

private lemma tendsto_heatSemigroupPDE_of_continuousAt {f : ℝ → ℝ} (hf : Integrable f volume)
    {x : ℝ} (hfx : ContinuousAt f x) :
    Tendsto (fun ε : ℝ ↦ heatSemigroupPDE ε f x) (𝓝[>] (0 : ℝ)) (𝓝 (f x)) := by
  rw [Metric.tendsto_nhds]; intro η hη
  have hcomp : ContinuousAt (fun z : ℝ ↦ f (x - z)) 0 :=
    (show ContinuousAt f (x - 0) by rwa [sub_zero]).comp (continuousAt_const.sub continuousAt_id)
  obtain ⟨δ, hδ, hδ_ball⟩ := (Metric.continuousAt_iff.mp hcomp) (η / 2) (half_pos hη)
  obtain ⟨C, hC_nn, hC_le⟩ := heatKernelPDE_le_mul_sqrt_of_abs_ge hδ
  have hlim : Tendsto (fun ε : ℝ ↦ C * (∫ z : ℝ, |f z|) * Real.sqrt ε + (2 / δ ^ 2) * |f x| * ε)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h1 : Tendsto (fun ε : ℝ ↦ C * (∫ z : ℝ, |f z|) * Real.sqrt ε + (2 / δ ^ 2) * |f x| * ε)
        (𝓝 (0 : ℝ)) (𝓝 (C * (∫ z : ℝ, |f z|) * Real.sqrt 0 + (2 / δ ^ 2) * |f x| * 0)) :=
      ((continuous_const.mul Real.continuous_sqrt).add
        (continuous_const.mul continuous_id)).continuousAt
    simpa using h1.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hlim.eventually (Iio_mem_nhds (half_pos hη))]
    with ε (hε : 0 < ε) hsmall
  let S : Set ℝ := {z : ℝ | |z| < δ}
  have hS_meas : MeasurableSet S := measurableSet_lt continuous_abs.measurable measurable_const
  rw [Real.dist_eq, heatSemigroupPDE_sub_eq_integral hε hf x,
    ← integral_add_compl hS_meas (integrable_heatKernelPDE_mul_sub hε hf x)]
  have h1 : |∫ z in S, heatKernelPDE ε z * (f (x - z) - f x)| ≤ η / 2 :=
    calc |∫ z in S, heatKernelPDE ε z * (f (x - z) - f x)|
        ≤ ∫ z in S, |heatKernelPDE ε z * (f (x - z) - f x)| := abs_integral_le_integral_abs
      _ ≤ ∫ z in S, heatKernelPDE ε z * (η / 2) :=
          setIntegral_mono_on (integrable_heatKernelPDE_mul_sub hε hf x).integrableOn.abs
            ((integrable_heatKernelPDE hε).mul_const _).integrableOn hS_meas
            fun z (hz : |z| < δ) ↦ by
              rw [abs_mul, abs_of_nonneg (heatKernelPDE_nonneg ε z)]
              have hlt := hδ_ball (by simpa [Real.dist_eq] using hz)
              rw [sub_zero, Real.dist_eq] at hlt
              exact mul_le_mul_of_nonneg_left hlt.le (heatKernelPDE_nonneg ε z)
      _ ≤ ∫ z : ℝ, heatKernelPDE ε z * (η / 2) :=
          setIntegral_le_integral ((integrable_heatKernelPDE hε).mul_const _)
            (ae_of_all _ fun z ↦ mul_nonneg (heatKernelPDE_nonneg ε z) (half_pos hη).le)
      _ = η / 2 := by rw [integral_mul_const, integral_heatKernelPDE hε, one_mul]
  have h2 := abs_integral_compl_heatKernelPDE_mul_sub_le hδ hε hC_nn
    (fun hw ↦ hC_le hε hw) hf x hS_meas (fun _ hw ↦ not_lt.mp hw)
  linarith [abs_add_le (∫ z in S, heatKernelPDE ε z * (f (x - z) - f x))
    (∫ z in Sᶜ, heatKernelPDE ε z * (f (x - z) - f x))]

private lemma abs_deriv_heatKernelPDE_le_mul_sqrt_of_abs_ge {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {s x : ℝ}, 0 < s → δ ≤ |x| → |deriv (heatKernelPDE s) x| ≤ C * Real.sqrt s := by
  obtain ⟨C, hC_nn, hC_le⟩ := heatKernelPDE_le_mul_sqrt_of_abs_ge hδ
  refine ⟨8 * C / δ, by positivity, fun {s x} hs hx ↦ ?_⟩
  have hx_pos : 0 < |x| := lt_of_lt_of_le hδ hx
  rw [deriv_heatKernelPDE_space_eq hs x, abs_mul, abs_neg, abs_div,
    abs_of_pos (by positivity : 0 < 2 * s), abs_of_nonneg (heatKernelPDE_nonneg s x)]
  have hg_split : heatKernelPDE s x =
      Real.sqrt 2 * Real.exp (-(x ^ 2 / (8 * s))) * heatKernelPDE (2 * s) x := by
    rw [heatKernelPDE_of_pos hs, heatKernelPDE_of_pos (by positivity : 0 < 2 * s),
      show 4 * Real.pi * (2 * s) = 2 * (4 * Real.pi * s) by ring, Real.sqrt_mul zero_le_two,
      show -x ^ 2 / (4 * (2 * s)) = -(x ^ 2 / (8 * s)) by ring,
      show -x ^ 2 / (4 * s) = -(x ^ 2 / (8 * s)) + -(x ^ 2 / (8 * s)) by ring, Real.exp_add]
    field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 4 * Real.pi * s)).ne',
      (Real.sqrt_pos.mpr zero_lt_two).ne']
  set u : ℝ := x ^ 2 / (8 * s)
  have hu_le : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have hu_exp : u * Real.exp (-u) ≤ 1 :=
    (mul_le_mul_of_nonneg_right hu_le (Real.exp_nonneg _)).trans_eq
      (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero])
  have h1 : |x| / (2 * s) * (Real.sqrt 2 * Real.exp (-u)) =
      (4 / |x| * Real.sqrt 2) * (u * Real.exp (-u)) := by
    dsimp [u]; rw [← sq_abs x]; field_simp [hs.ne', hx_pos.ne']; ring
  have h2 : heatKernelPDE (2 * s) x ≤ C * Real.sqrt 2 * Real.sqrt s := by
    simpa [Real.sqrt_mul zero_le_two, mul_assoc] using hC_le (by positivity : 0 < 2 * s) hx
  rw [hg_split, ← mul_assoc, h1]
  calc (4 / |x| * Real.sqrt 2) * (u * Real.exp (-u)) * heatKernelPDE (2 * s) x
      ≤ (4 / δ * Real.sqrt 2) * 1 * (C * Real.sqrt 2 * Real.sqrt s) :=
        mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left (by norm_num) hδ hx) (Real.sqrt_nonneg 2)) hu_exp
          (by positivity) (by positivity)) h2 (heatKernelPDE_nonneg _ _) (by positivity)
    _ = (8 * C / δ) * Real.sqrt s := by
        have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
        field_simp [hδ.ne']; nlinarith [hsq2]

private lemma deriv_heatSemigroupPDE_eq_heatSemigroupPDE_deriv {ε M₀ M₁ : ℝ} (hε : 0 < ε)
    {f : ℝ → ℝ} (hf_diff : Differentiable ℝ f) (hf'_cont : Continuous (deriv f))
    (hM₀ : ∀ y : ℝ, |f y| ≤ M₀) (hM₁ : ∀ y : ℝ, |deriv f y| ≤ M₁) (x : ℝ) :
    deriv (heatSemigroupPDE ε f) x = heatSemigroupPDE ε (deriv f) x := by
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Metric.ball x 1) (x₀ := x)
    (μ := volume) (F := fun z w ↦ heatKernelPDE ε w * f (z - w))
    (F' := fun z w ↦ heatKernelPDE ε w * deriv f (z - w)) (bound := fun w ↦ heatKernelPDE ε w * M₁)
    (Metric.ball_mem_nhds x zero_lt_one)
    (Eventually.of_forall fun z ↦ ((contDiff_heatKernelPDE ε).continuous.mul
      (hf_diff.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
    (((integrable_heatKernelPDE hε).mul_const M₀).mono'
      ((contDiff_heatKernelPDE ε).continuous.mul
        (hf_diff.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
      (Eventually.of_forall fun w ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernelPDE_nonneg ε w)]
        exact mul_le_mul_of_nonneg_left (hM₀ _) (heatKernelPDE_nonneg ε w)))
    (((contDiff_heatKernelPDE ε).continuous.mul
      (hf'_cont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
    (Eventually.of_forall fun w z _ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernelPDE_nonneg ε w)]
      exact mul_le_mul_of_nonneg_left (hM₁ _) (heatKernelPDE_nonneg ε w))
    ((integrable_heatKernelPDE hε).mul_const M₁) (Eventually.of_forall fun w z _ ↦ by
      simpa using ((hf_diff (z - w)).hasDerivAt.comp z ((hasDerivAt_id z).sub_const w)).const_mul
        (heatKernelPDE ε w))).2
  rw [heatSemigroupPDE_eq_integral_sub hε (deriv f) x]
  exact (hres.congr_of_eventuallyEq
    (Eventually.of_forall fun z ↦ heatSemigroupPDE_eq_integral_sub hε f z)).deriv

private lemma heatSemigroupPDE_add_fun {ε : ℝ} (hε : 0 < ε) {f₁ f₂ : ℝ → ℝ}
    (hf₁ : Integrable f₁ volume) (hf₂ : Integrable f₂ volume) :
    heatSemigroupPDE ε (fun y ↦ f₁ y + f₂ y) = heatSemigroupPDE ε f₁ + heatSemigroupPDE ε f₂ := by
  ext x; simp only [Pi.add_apply]
  rw [heatSemigroupPDE_of_pos hε, heatSemigroupPDE_of_pos hε, heatSemigroupPDE_of_pos hε,
    ← integral_add (integrable_heatKernelPDE_mul_of_integrable hε hf₁ x)
      (integrable_heatKernelPDE_mul_of_integrable hε hf₂ x)]
  exact integral_congr_ae (Eventually.of_forall fun y ↦ by dsimp only; ring)

private lemma abs_heatSemigroupPDE_le_const {ε M : ℝ} (hε : 0 < ε) {f : ℝ → ℝ}
    (hf_int : Integrable f volume) (hM : ∀ y : ℝ, |f y| ≤ M) (x : ℝ) :
    |heatSemigroupPDE ε f x| ≤ M := by
  rw [heatSemigroupPDE_of_pos hε]
  exact abs_integral_le_integral_abs.trans ((integral_mono
    (integrable_heatKernelPDE_mul_of_integrable hε hf_int x).abs
    (((integrable_heatKernelPDE hε).comp_sub_left x).mul_const M) fun y ↦ by
      rw [abs_mul, abs_of_nonneg (heatKernelPDE_nonneg ε _)]
      exact mul_le_mul_of_nonneg_left (hM y) (heatKernelPDE_nonneg ε _)).trans_eq (by
    rw [integral_mul_const, integral_sub_left_eq_self (heatKernelPDE ε) volume x,
      integral_heatKernelPDE hε, one_mul]))

private lemma abs_deriv_heatSemigroupPDE_of_zero_on {ε r C : ℝ} (hε : 0 < ε)
    {f : ℝ → ℝ} (hf_int : Integrable f volume) (z : ℝ)
    (hf_0 : ∀ y : ℝ, |z - y| < r → f y = 0)
    (hC_le : ∀ {w : ℝ}, r ≤ |w| → |deriv (heatKernelPDE ε) w| ≤ C) :
    |deriv (heatSemigroupPDE ε f) z| ≤ C * ∫ y : ℝ, |f y| := by
  rw [(hasDerivAt_heatSemigroupPDE_of_integrable hε hf_int z).deriv]
  have hmono := integral_mono
    (integrable_deriv_heatKernelPDE_mul_of_integrable hε hf_int z).abs (hf_int.abs.const_mul C)
    fun y ↦ by
      by_cases hy : |z - y| < r
      · simp [hf_0 y hy]
      · rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hC_le (not_lt.mp hy)) (abs_nonneg _)
  exact abs_integral_le_integral_abs.trans (hmono.trans_eq (integral_const_mul _ _))

private lemma tendsto_deriv_heatSemigroupPDE_of_local_c1 {r : ℝ} (hr : 0 < r)
    {F : ℝ → ℝ} (hF_meas : Measurable F) (hF_int : Integrable F volume) (x : ℝ)
    (hF_diff : ∀ y ∈ Ioo (x - 2 * r) (x + 2 * r), DifferentiableAt ℝ F y)
    (hF'_cont : ContinuousOn (deriv F) (Ioo (x - 2 * r) (x + 2 * r))) :
    Tendsto (fun ε : ℝ ↦ deriv (heatSemigroupPDE ε F) x) (𝓝[>] (0 : ℝ)) (𝓝 (deriv F x)) := by
  obtain ⟨F₁, F₂, _, _, _, _, hsum, hF₁_d, hF₁_c, hF₁_i, hF₁'_i, hF₁_b0, hF₁_b1, hF₁_eq, _, hF₂_i,
    hF₂_0⟩ := c1_cutoff_decomposition hr hF_meas hF_int hF_diff hF'_cont
  have hev_F₁ : F₁ =ᶠ[𝓝 x] F := Filter.eventually_of_mem
    (isOpen_Ioo.mem_nhds (show x ∈ Ioo (x - r) (x + r) from ⟨by linarith, by linarith⟩)) hF₁_eq
  have h1 : Tendsto (fun ε : ℝ ↦ deriv (heatSemigroupPDE ε F₁) x) (𝓝[>] (0 : ℝ)) (𝓝 (deriv F x))
      := by
    have hlim := tendsto_heatSemigroupPDE_of_continuousAt hF₁'_i hF₁_c.continuousAt (x := x)
    rw [hev_F₁.deriv_eq] at hlim
    exact hlim.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦
      (deriv_heatSemigroupPDE_eq_heatSemigroupPDE_deriv hε hF₁_d hF₁_c hF₁_b0 hF₁_b1 x).symm)
  obtain ⟨Cd, _, hCd_le⟩ := abs_deriv_heatKernelPDE_le_mul_sqrt_of_abs_ge hr
  have h2 : Tendsto (fun ε : ℝ ↦ deriv (heatSemigroupPDE ε F₂) x) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    squeeze_zero_norm' (a := fun ε : ℝ ↦ (Cd * ∫ y : ℝ, |F₂ y|) * Real.sqrt ε)
      (Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_deriv_heatSemigroupPDE_of_zero_on hε hF₂_i x
          (fun y hy ↦ hF₂_0 y ⟨by linarith [(abs_lt.mp hy).2], by linarith [(abs_lt.mp hy).1]⟩)
          (fun hw ↦ hCd_le hε hw)).trans_eq (by ring))
      (by
        have h0 : Tendsto (fun ε : ℝ ↦ (Cd * ∫ y : ℝ, |F₂ y|) * Real.sqrt ε)
            (𝓝 (0 : ℝ)) (𝓝 ((Cd * ∫ y : ℝ, |F₂ y|) * Real.sqrt 0)) :=
          (continuous_const.mul Real.continuous_sqrt).continuousAt
        simpa using h0.mono_left nhdsWithin_le_nhds)
  have htot := h1.add h2; rw [add_zero] at htot
  refine htot.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ ?_)
  dsimp only
  rw [show F = fun y ↦ F₁ y + F₂ y from funext hsum, heatSemigroupPDE_add_fun hε hF₁_i hF₂_i,
    deriv_add ((differentiable_heatSemigroupPDE_of_integrable hε hF₁_i) x)
      ((differentiable_heatSemigroupPDE_of_integrable hε hF₂_i) x)]

private lemma exists_uniform_bounds_heatSemigroupPDE_of_local_c1 {δ : ℝ} (hδ : 0 < δ)
    {u : ℝ → ℝ} (hu_meas : Measurable u) (hu_int : Integrable u volume) (x : ℝ)
    (hu_diff : ∀ y ∈ Ioo (x - 4 * δ) (x + 4 * δ), DifferentiableAt ℝ u y)
    (hu'_cont : ContinuousOn (deriv u) (Ioo (x - 4 * δ) (x + 4 * δ))) :
    ∃ K₀ K₁ : ℝ, 0 ≤ K₀ ∧ 0 ≤ K₁ ∧ (∀ ε > 0, |heatSemigroupPDE ε u x| ≤ K₀) ∧
      (∀ ε > 0, ∀ z ∈ Icc (x - δ) (x + δ), |deriv (heatSemigroupPDE ε u) z| ≤ K₁) := by
  have h2δ : 0 < 2 * δ := by positivity
  obtain ⟨u₁, u₂, M₀, M₁, hM₀, hM₁, hsum, hu₁_d, hu₁_c, hu₁_i, hu₁'_i, hu₁_b0, hu₁_b1, _, _, hu₂_i,
    hu₂_0⟩ := c1_cutoff_decomposition h2δ hu_meas hu_int
      (by simpa [show 2 * (2 * δ) = 4 * δ by ring] using hu_diff)
      (by simpa [show 2 * (2 * δ) = 4 * δ by ring] using hu'_cont)
  obtain ⟨Cd, hCd_nn, hCd_le⟩ := abs_deriv_heatKernelPDE_le_of_abs_ge hδ
  let I₂ : ℝ := ∫ y : ℝ, |u₂ y|
  have hI₂_nn : 0 ≤ I₂ := integral_nonneg fun _ ↦ abs_nonneg _
  refine ⟨M₀ + (1 / (2 * δ * Real.sqrt Real.pi)) * I₂, M₁ + Cd * I₂,
    by positivity, by positivity, fun ε hε ↦ ?_, fun ε hε z hz ↦ ?_⟩
  · rw [show u = fun y ↦ u₁ y + u₂ y from funext hsum, heatSemigroupPDE_add_fun hε hu₁_i hu₂_i,
      Pi.add_apply]
    have h1 := abs_heatSemigroupPDE_le_const hε hu₁_i hu₁_b0 x
    have h2 : |heatSemigroupPDE ε u₂ x| ≤ (1 / (2 * δ * Real.sqrt Real.pi)) * I₂ := by
      rw [heatSemigroupPDE_of_pos hε]
      exact abs_integral_le_integral_abs.trans ((integral_mono
        (integrable_heatKernelPDE_mul_of_integrable hε hu₂_i x).abs (hu₂_i.abs.const_mul _)
        fun y ↦ by
          by_cases hy : |x - y| < 2 * δ
          · simp [hu₂_0 y ⟨by linarith [(abs_lt.mp hy).2], by linarith [(abs_lt.mp hy).1]⟩]
          · rw [abs_mul, abs_of_nonneg (heatKernelPDE_nonneg ε _)]
            exact mul_le_mul_of_nonneg_right
              (heatKernelPDE_le_of_abs_ge h2δ hε (not_lt.mp hy)) (abs_nonneg _)).trans_eq
        (integral_const_mul _ _))
    linarith [abs_add_le (heatSemigroupPDE ε u₁ x) (heatSemigroupPDE ε u₂ x)]
  · rw [show u = fun y ↦ u₁ y + u₂ y from funext hsum, heatSemigroupPDE_add_fun hε hu₁_i hu₂_i,
      deriv_add ((differentiable_heatSemigroupPDE_of_integrable hε hu₁_i) z)
        ((differentiable_heatSemigroupPDE_of_integrable hε hu₂_i) z)]
    have h1 : |deriv (heatSemigroupPDE ε u₁) z| ≤ M₁ := by
      rw [deriv_heatSemigroupPDE_eq_heatSemigroupPDE_deriv hε hu₁_d hu₁_c hu₁_b0 hu₁_b1 z]
      exact abs_heatSemigroupPDE_le_const hε hu₁'_i hu₁_b1 z
    have h2 := abs_deriv_heatSemigroupPDE_of_zero_on hε hu₂_i z
      (fun y hy ↦ hu₂_0 y ⟨by linarith [(abs_lt.mp hy).2, hz.1],
        by linarith [(abs_lt.mp hy).1, hz.2]⟩) (fun hw ↦ hCd_le hε hw)
    linarith [abs_add_le (deriv (heatSemigroupPDE ε u₁) z) (deriv (heatSemigroupPDE ε u₂) z)]

/-! ### 4. Convergence of Generalized Weyl Derivatives as $\varepsilon \to 0^+$ -/

private noncomputable def weylTailConvPos (a β : ℝ) (u : ℝ → ℝ) (z : ℝ) : ℝ :=
  ∫ s in Iic z, u s * levyMeasureTail (gammaRateLevyMeasure a β) (z - s)

private lemma hasDerivAt_gammaLevyTail {a β r : ℝ} (ha : 0 < a) (hβ : 0 < β) (hr : 0 < r) :
    HasDerivAt (levyMeasureTail (gammaRateLevyMeasure a β)) (-a * Real.exp (-β * r) / r) r := by
  have h1 := ((Real.hasDerivAt_expIntegralE1 (mul_pos hβ hr)).comp r
    ((hasDerivAt_id r).const_mul β)).const_mul a
  exact (h1.congr_of_eventuallyEq ((eventually_gt_nhds hr).mono fun s hs ↦
    levyMeasureTail_gammaRateLevyMeasure_eq_expIntegralE1 ha hβ hs)).congr_deriv
    (by rw [neg_mul]; field_simp [hβ.ne', hr.ne'])

private lemma abs_gammaLevyTail_le {a β r₀ r : ℝ} (ha : 0 < a) (hβ : 0 < β)
    (hr₀ : 0 < r₀) (hle : r₀ ≤ r) :
    |levyMeasureTail (gammaRateLevyMeasure a β) r| ≤ a / (β * r₀) := by
  have hr : 0 < r := hr₀.trans_le hle
  rw [abs_of_nonneg (levyMeasureTail_nonneg _ r),
    levyMeasureTail_gammaRateLevyMeasure_eq_expIntegralE1 ha hβ hr]
  exact ((mul_le_mul_of_nonneg_left (Real.expIntegralE1_le_exp_neg_div (mul_pos hβ hr)) ha.le).trans
    (mul_le_mul_of_nonneg_left (div_le_div₀ zero_le_one (Real.exp_le_one_iff.mpr (by nlinarith))
      (mul_pos hβ hr₀) (mul_le_mul_of_nonneg_left hle hβ.le)) ha.le)).trans_eq (by ring)

private lemma abs_gammaLevyTailDeriv_le {a β r₀ r : ℝ} (ha : 0 < a) (hβ : 0 < β)
    (hr₀ : 0 < r₀) (hle : r₀ ≤ r) : |-a * Real.exp (-β * r) / r| ≤ a / r₀ := by
  have hr : 0 < r := hr₀.trans_le hle
  rw [abs_div, abs_mul, abs_neg, abs_of_pos ha, abs_of_pos (Real.exp_pos _), abs_of_pos hr]
  exact (div_le_div₀ (by positivity)
    (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by nlinarith)) ha.le) hr₀ hle).trans_eq
    (by ring)

private lemma measurable_weylTailConvPos (a β : ℝ) {u : ℝ → ℝ} (hu_meas : Measurable u) :
    Measurable (weylTailConvPos a β u) := by
  rw [show weylTailConvPos a β u = fun z : ℝ ↦
      ∫ r in Ioi (0 : ℝ), u (z - r) * levyMeasureTail (gammaRateLevyMeasure a β) r from
    funext (integral_Iic_mul_levyMeasureTail_eq_Ioi a β u)]
  exact (((hu_meas.comp (measurable_fst.sub measurable_snd)).mul
    ((measurable_levyMeasureTail _).comp measurable_snd)).stronglyMeasurable.integral_prod_right
    ).measurable

private lemma integrable_weylTailConvPos {a β : ℝ} (ha : 0 < a) (hβ : 0 < β)
    {u : ℝ → ℝ} (hu_meas : Measurable u) (hu_int : Integrable u volume) :
    Integrable (weylTailConvPos a β u) volume := by
  let tail := levyMeasureTail (gammaRateLevyMeasure a β)
  have hm : Measurable (Function.uncurry fun z r : ℝ ↦ u (z - r) * tail r) :=
    (hu_meas.comp (measurable_fst.sub measurable_snd)).mul
      ((measurable_levyMeasureTail _).comp measurable_snd)
  have hprod : Integrable (Function.uncurry fun z r : ℝ ↦ u (z - r) * tail r)
      (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral,
      lintegral_prod_symm _ hm.eNorm.aemeasurable]; simp only [Function.uncurry]
    have hinner : ∀ r : ℝ, (∫⁻ z : ℝ, ‖u (z - r) * tail r‖ₑ) =
        ENNReal.ofReal (∫ w : ℝ, |u w|) * ENNReal.ofReal (tail r) := fun r ↦ by
      rw [show (fun z : ℝ ↦ ‖u (z - r) * tail r‖ₑ) = fun z : ℝ ↦
            ENNReal.ofReal |u (z - r)| * ENNReal.ofReal (tail r) by
          ext z; rw [Real.eNorm_eq_ofReal_abs, abs_mul,
            abs_of_nonneg (levyMeasureTail_nonneg _ r), ENNReal.ofReal_mul (abs_nonneg _)],
        lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
        lintegral_sub_right_eq_self (fun w : ℝ ↦ ENNReal.ofReal |u w|) r,
        ← ofReal_integral_eq_lintegral_ofReal hu_int.abs (ae_of_all _ fun _ ↦ abs_nonneg _)]
    simp_rw [hinner]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← ofReal_integral_eq_lintegral_ofReal
        (integrableOn_levyMeasureTail_gammaRateLevyMeasure ha hβ)
        (ae_of_all _ fun r ↦ levyMeasureTail_nonneg _ r)]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  exact hprod.integral_prod_left.congr (Eventually.of_forall fun z ↦
    (integral_Iic_mul_levyMeasureTail_eq_Ioi a β u z).symm)

private lemma weylTailConvPos_heatSemigroupPDE {a β ε : ℝ} (ha : 0 < a) (hβ : 0 < β) (hε : 0 < ε)
    {u : ℝ → ℝ} (hu_meas : Measurable u) (hu_int : Integrable u volume) (z : ℝ) :
    weylTailConvPos a β (heatSemigroupPDE ε u) z =
      heatSemigroupPDE ε (weylTailConvPos a β u) z := by
  let tail := levyMeasureTail (gammaRateLevyMeasure a β)
  let μ := volume.restrict (Ioi (0 : ℝ))
  let F : ℝ → ℝ → ℝ := fun r w ↦ heatKernelPDE ε (z - w) * (u (w - r) * tail r)
  have hm : Measurable (Function.uncurry F) :=
    (((contDiff_heatKernelPDE ε).continuous.comp
      (continuous_const.sub continuous_snd)).measurable).mul
      ((hu_meas.comp (measurable_snd.sub measurable_fst)).mul
        ((measurable_levyMeasureTail _).comp measurable_fst))
  have hF_int : Integrable (Function.uncurry F) (μ.prod volume) := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hm.eNorm.aemeasurable]; simp only [Function.uncurry]
    let C : ℝ := 1 / Real.sqrt (4 * Real.pi * ε)
    have hinner : ∀ r : ℝ, (∫⁻ w : ℝ, ‖F r w‖ₑ) ≤
        ENNReal.ofReal (C * ∫ y : ℝ, |u y|) * ENNReal.ofReal (tail r) := fun r ↦
      calc ∫⁻ w : ℝ, ‖F r w‖ₑ
          ≤ ∫⁻ w : ℝ, ENNReal.ofReal (C * |u (w - r)|) * ENNReal.ofReal (tail r) :=
            lintegral_mono fun w ↦ by
              dsimp [F]
              rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_mul,
                abs_of_nonneg (heatKernelPDE_nonneg ε _),
                abs_of_nonneg (levyMeasureTail_nonneg _ r), ← mul_assoc,
                ← ENNReal.ofReal_mul (by positivity)]
              exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (heatKernelPDE_le_inv_sqrt hε _) (abs_nonneg _))
                (levyMeasureTail_nonneg _ r))
        _ = ENNReal.ofReal (C * ∫ y : ℝ, |u y|) * ENNReal.ofReal (tail r) := by
            rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
              lintegral_sub_right_eq_self (fun y : ℝ ↦ ENNReal.ofReal (C * |u y|)) r,
              ← ofReal_integral_eq_lintegral_ofReal (hu_int.abs.const_mul C)
                (ae_of_all _ fun _ ↦ by positivity), integral_const_mul]
    refine ((lintegral_mono hinner).trans_eq
      (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal
      (integrableOn_levyMeasureTail_gammaRateLevyMeasure ha hβ)
      (ae_of_all _ fun r ↦ levyMeasureTail_nonneg _ r)]
    exact ENNReal.ofReal_lt_top
  rw [weylTailConvPos, integral_Iic_mul_levyMeasureTail_eq_Ioi, heatSemigroupPDE_of_pos hε,
    show (∫ r in Ioi (0 : ℝ), heatSemigroupPDE ε u (z - r) * tail r) =
      ∫ r : ℝ, (∫ w : ℝ, F r w) ∂μ from setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by
        rw [heatSemigroupPDE_of_pos hε u (z - r), ← integral_mul_const,
          ← integral_sub_right_eq_self (fun y : ℝ ↦ heatKernelPDE ε (z - r - y) * u y * tail r) r]
        exact integral_congr_ae (Eventually.of_forall fun w ↦ by
          dsimp [F]; rw [show z - r - (w - r) = z - w by ring]; ring),
    integral_integral_swap hF_int]
  exact integral_congr_ae (Eventually.of_forall fun w ↦ by
    dsimp [F, μ]; rw [integral_const_mul, ← integral_Iic_mul_levyMeasureTail_eq_Ioi]; rfl)

private lemma local_c1_weylTailConvPos {a β δ : ℝ} (ha : 0 < a) (hβ : 0 < β) (hδ : 0 < δ)
    {u : ℝ → ℝ} (hu_meas : Measurable u) (hu_int : Integrable u volume) (x : ℝ)
    (hu_diff : ∀ y ∈ Ioo (x - 2 * δ) (x + 2 * δ), DifferentiableAt ℝ u y)
    (hu'_cont : ContinuousOn (deriv u) (Ioo (x - 2 * δ) (x + 2 * δ))) :
    (∀ z ∈ Ioo (x - δ / 2) (x + δ / 2), DifferentiableAt ℝ (weylTailConvPos a β u) z) ∧
      ContinuousOn (deriv (weylTailConvPos a β u)) (Ioo (x - δ / 2) (x + δ / 2)) := by
  let tail := levyMeasureTail (gammaRateLevyMeasure a β)
  let tail' : ℝ → ℝ := fun r ↦ -a * Real.exp (-β * r) / r
  obtain ⟨u₁, u₂, M₀, _, _, _, hsum, hu₁_d, hu₁_c, _, _, hu₁_b0, hu₁_b1, _, hu₂_m, hu₂_i, hu₂_0⟩ :=
    c1_cutoff_decomposition hδ hu_meas hu_int hu_diff hu'_cont
  have h1_deriv : ∀ z : ℝ, HasDerivAt (weylTailConvPos a β u₁)
      (generalizedWeylDerivPos a β u₁ z) z := fun z ↦ by
    rw [generalizedWeylDerivPos_eq_integral_Ioi ha hβ hu₁_d hu₁_b0 hu₁_b1 z]
    exact hasDerivAt_integral_Iic_mul_levyMeasureTail ha hβ hu₁_d hu₁_b0 hu₁_b1 z
  have hi_Iic : ∀ z ∈ Ioo (x - δ / 2) (x + δ / 2),
      IntegrableOn (fun w : ℝ ↦ u₂ w * tail (z - w)) (Iic (x - δ)) := fun z hz ↦
    (hu₂_i.abs.integrableOn.const_mul (a / (β * (δ / 2)))).mono'
      (hu₂_i.aestronglyMeasurable.restrict.mul ((measurable_levyMeasureTail _).comp
        (measurable_const.sub measurable_id)).aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Iic).mono fun w (hw : w ≤ x - δ) ↦ by
        rw [Real.norm_eq_abs, abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right
          (abs_gammaLevyTail_le ha hβ (half_pos hδ) (by linarith [hz.1])) (abs_nonneg _))
  have h2_eq : ∀ z ∈ Ioo (x - δ / 2) (x + δ / 2),
      weylTailConvPos a β u₂ z = ∫ w in Iic (x - δ), u₂ w * tail (z - w) := fun z hz ↦ by
    change ∫ s in Iic z, u₂ s * tail (z - s) = _
    have hdisj : Disjoint (Iic (x - δ)) (Ioc (x - δ) z) :=
      Set.disjoint_left.mpr fun w (hw1 : w ≤ x - δ) (hw2 : x - δ < w ∧ w ≤ z) ↦
        not_lt_of_ge hw1 hw2.1
    have hIoc_0 : ∀ w ∈ Ioc (x - δ) z, u₂ w * tail (z - w) = 0 := fun w hw ↦ by
      rw [hu₂_0 w ⟨hw.1.le, by linarith [hw.2, hz.2]⟩, zero_mul]
    rw [← Iic_union_Ioc_eq_Iic (by linarith [hz.1] : x - δ ≤ z),
      setIntegral_union hdisj measurableSet_Ioc (hi_Iic z hz)
        (integrableOn_zero.congr_fun (fun w hw ↦ (hIoc_0 w hw).symm) measurableSet_Ioc),
      setIntegral_eq_zero_of_forall_eq_zero hIoc_0, add_zero]
  have hm_tail' : ∀ y : ℝ, AEStronglyMeasurable (fun w : ℝ ↦ u₂ w * tail' (y - w))
      (volume.restrict (Iic (x - δ))) := fun y ↦ hu₂_i.aestronglyMeasurable.restrict.mul
    (by fun_prop : Measurable fun w : ℝ ↦ tail' (y - w)).aestronglyMeasurable
  have hbd_tail' : ∀ {y w : ℝ}, y ∈ Ioo (x - δ / 2) (x + δ / 2) → w ≤ x - δ →
      ‖u₂ w * tail' (y - w)‖ ≤ (a / (δ / 2)) * |u₂ w| := fun {y w} hy hw ↦ by
    rw [Real.norm_eq_abs, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (abs_gammaLevyTailDeriv_le ha hβ (half_pos hδ) (by linarith [hy.1])) (abs_nonneg _)
  have h2_deriv : ∀ z ∈ Ioo (x - δ / 2) (x + δ / 2),
      HasDerivAt (weylTailConvPos a β u₂) (∫ w in Iic (x - δ), u₂ w * tail' (z - w)) z := fun z hz ↦
    ((hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Ioo (x - δ / 2) (x + δ / 2)) (x₀ := z)
      (μ := volume.restrict (Iic (x - δ)))
      (F := fun y w ↦ u₂ w * tail (y - w)) (F' := fun y w ↦ u₂ w * tail' (y - w))
      (bound := fun w ↦ (a / (δ / 2)) * |u₂ w|) (isOpen_Ioo.mem_nhds hz)
      (Eventually.of_forall fun y ↦ hu₂_i.aestronglyMeasurable.restrict.mul
        ((measurable_levyMeasureTail _).comp
          (measurable_const.sub measurable_id)).aestronglyMeasurable)
      (hi_Iic z hz) (hm_tail' z)
      ((ae_restrict_iff' measurableSet_Iic).mpr (ae_of_all _ fun w hw y hy ↦ hbd_tail' hy hw))
      (hu₂_i.abs.integrableOn.const_mul _)
      ((ae_restrict_iff' measurableSet_Iic).mpr (ae_of_all _ fun w (hw : w ≤ x - δ) y hy ↦ by
        have hcomp : HasDerivAt (fun t : ℝ ↦ tail (t - w)) (tail' (y - w)) y := by
          simpa only [Function.comp_def, tail, tail', mul_one] using
            (hasDerivAt_gammaLevyTail ha hβ (by linarith [hy.1] : 0 < y - w)).comp y
              ((hasDerivAt_id' y).sub_const w)
        exact hcomp.const_mul (u₂ w)))).2
      ).congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hz) h2_eq)
  have h2_cont : ContinuousOn (fun z : ℝ ↦ ∫ w in Iic (x - δ), u₂ w * tail' (z - w))
      (Ioo (x - δ / 2) (x + δ / 2)) := fun z hz ↦
    (continuousAt_of_dominated (μ := volume.restrict (Iic (x - δ)))
      (F := fun y w ↦ u₂ w * tail' (y - w)) (bound := fun w ↦ (a / (δ / 2)) * |u₂ w|)
      (Eventually.of_forall hm_tail')
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hz) fun y hy ↦
        (ae_restrict_mem measurableSet_Iic).mono fun w hw ↦ hbd_tail' hy hw)
      (hu₂_i.abs.integrableOn.const_mul _)
      ((ae_restrict_mem measurableSet_Iic).mono fun w (hw : w ≤ x - δ) ↦
        continuousAt_const.mul ((continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul (continuous_id.sub continuous_const)))).continuousAt.div
          (continuousAt_id.sub continuousAt_const)
          (by linarith [hz.1] : 0 < z - w).ne'))).continuousWithinAt
  have hadd : ∀ z ∈ Ioo (x - δ / 2) (x + δ / 2),
      weylTailConvPos a β u z = weylTailConvPos a β u₁ z + weylTailConvPos a β u₂ z := fun z hz ↦ by
    simp only [weylTailConvPos, integral_Iic_mul_levyMeasureTail_eq_Ioi]
    have hi₁ : IntegrableOn (fun r : ℝ ↦ u₁ (z - r) * tail r) (Ioi 0) :=
      ((integrableOn_levyMeasureTail_gammaRateLevyMeasure ha hβ).const_mul M₀).mono'
        ((hu₁_d.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
          (measurable_levyMeasureTail _).aestronglyMeasurable)
        ((ae_restrict_mem measurableSet_Ioi).mono fun r _ ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (levyMeasureTail_nonneg _ r)]
          exact mul_le_mul_of_nonneg_right (hu₁_b0 _) (levyMeasureTail_nonneg _ r))
    have hi₂ : IntegrableOn (fun r : ℝ ↦ u₂ (z - r) * tail r) (Ioi 0) :=
      ((hu₂_i.abs.comp_sub_left z).integrableOn.const_mul (a / (β * (δ / 2)))).mono'
        (((hu₂_m.comp (measurable_const.sub measurable_id)).mul
          (measurable_levyMeasureTail _)).aestronglyMeasurable)
        ((ae_restrict_mem measurableSet_Ioi).mono fun r (hr : 0 < r) ↦ by
          by_cases hr' : r ≤ δ / 2
          · rw [hu₂_0 (z - r) ⟨by linarith [hz.1], by linarith [hz.2]⟩, zero_mul, norm_zero]
            exact mul_nonneg (by positivity) (abs_nonneg _)
          · push Not at hr'; rw [Real.norm_eq_abs, abs_mul, mul_comm]
            exact mul_le_mul_of_nonneg_right
              (abs_gammaLevyTail_le ha hβ (half_pos hδ) hr'.le) (abs_nonneg _))
    rw [← integral_add hi₁ hi₂]
    exact setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by rw [hsum (z - r), add_mul]
  have htot : ∀ z ∈ Ioo (x - δ / 2) (x + δ / 2), HasDerivAt (weylTailConvPos a β u)
      (generalizedWeylDerivPos a β u₁ z + ∫ w in Iic (x - δ), u₂ w * tail' (z - w)) z := fun z hz ↦
    ((h1_deriv z).add (h2_deriv z hz)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hz) hadd)
  exact ⟨fun z hz ↦ (htot z hz).differentiableAt,
    ((continuous_generalizedWeylDerivPos ha hβ hu₁_d hu₁_c hu₁_b0 hu₁_b1).continuousOn.add
      h2_cont).congr fun z hz ↦ (htot z hz).deriv⟩

private lemma tendsto_generalizedWeylDerivPos_heatSemigroupPDE {a β δ : ℝ}
    (ha : 0 < a) (hβ : 0 < β) (hδ : 0 < δ)
    {u : ℝ → ℝ} (hu_meas : Measurable u) (hu_int : Integrable u volume) (x : ℝ)
    (hu_diff : ∀ y ∈ Ioo (x - 2 * δ) (x + 2 * δ), DifferentiableAt ℝ u y)
    (hu'_cont : ContinuousOn (deriv u) (Ioo (x - 2 * δ) (x + 2 * δ))) :
    Tendsto (fun ε : ℝ ↦ generalizedWeylDerivPos a β (heatSemigroupPDE ε u) x)
      (𝓝[>] (0 : ℝ)) (𝓝 (generalizedWeylDerivPos a β u x)) := by
  obtain ⟨hF_d, hF_c⟩ := local_c1_weylTailConvPos ha hβ hδ hu_meas hu_int x hu_diff hu'_cont
  have hlim := tendsto_deriv_heatSemigroupPDE_of_local_c1 (r := δ / 4) (by positivity)
    (measurable_weylTailConvPos a β hu_meas) (integrable_weylTailConvPos ha hβ hu_meas hu_int) x
    (by simpa [show 2 * (δ / 4) = δ / 2 by ring] using hF_d)
    (by simpa [show 2 * (δ / 4) = δ / 2 by ring] using hF_c)
  refine hlim.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ ?_)
  dsimp only; rw [generalizedWeylDerivPos_apply]
  change deriv (heatSemigroupPDE ε (weylTailConvPos a β u)) x =
    deriv (weylTailConvPos a β (heatSemigroupPDE ε u)) x
  rw [show weylTailConvPos a β (heatSemigroupPDE ε u) =
    heatSemigroupPDE ε (weylTailConvPos a β u) from
    funext (weylTailConvPos_heatSemigroupPDE ha hβ hε hu_meas hu_int)]

private lemma generalizedWeylDerivNeg_eq_pos_comp_neg (a β : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    generalizedWeylDerivNeg a β f x = generalizedWeylDerivPos a β (fun w : ℝ ↦ f (-w)) (-x) := by
  rw [generalizedWeylDerivNeg_apply, generalizedWeylDerivPos_apply]
  let G : ℝ → ℝ := fun y ↦
    ∫ s in Iic y, f (-s) * levyMeasureTail (gammaRateLevyMeasure a β) (y - s)
  have heq : (fun z : ℝ ↦ ∫ s in Ioi z, f s * levyMeasureTail (gammaRateLevyMeasure a β) (s - z)) =
      fun z : ℝ ↦ G (-z) := by
    ext z; dsimp only [G]
    rw [integral_Ioi_mul_levyMeasureTail_eq_Ioi, integral_Iic_mul_levyMeasureTail_eq_Ioi]
    exact setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by
      rw [show -(-z - r) = z + r by ring]
  rw [heq, deriv_comp_neg, neg_neg]

private lemma heatSemigroupPDE_comp_neg {ε : ℝ} (hε : 0 < ε) (u : ℝ → ℝ) (y : ℝ) :
    heatSemigroupPDE ε (fun w : ℝ ↦ u (-w)) y = heatSemigroupPDE ε u (-y) := by
  rw [heatSemigroupPDE_of_pos hε, heatSemigroupPDE_of_pos hε,
    ← integral_neg_eq_self (fun w : ℝ ↦ heatKernelPDE ε (y - w) * u (-w)) volume]
  exact integral_congr_ae (Eventually.of_forall fun w ↦ by
    dsimp only; rw [neg_neg, show y - -w = -(-y - w) by ring, heatKernelPDE_neg_right])

private lemma tendsto_generalizedWeylDerivNeg_heatSemigroupPDE {a β δ : ℝ}
    (ha : 0 < a) (hβ : 0 < β) (hδ : 0 < δ)
    {u : ℝ → ℝ} (hu_meas : Measurable u) (hu_int : Integrable u volume) (x : ℝ)
    (hu_diff : ∀ y ∈ Ioo (x - 2 * δ) (x + 2 * δ), DifferentiableAt ℝ u y)
    (hu'_cont : ContinuousOn (deriv u) (Ioo (x - 2 * δ) (x + 2 * δ))) :
    Tendsto (fun ε : ℝ ↦ generalizedWeylDerivNeg a β (heatSemigroupPDE ε u) x)
      (𝓝[>] (0 : ℝ)) (𝓝 (generalizedWeylDerivNeg a β u x)) := by
  let u_neg : ℝ → ℝ := fun w ↦ u (-w)
  have hmem_neg : ∀ y ∈ Ioo (-x - 2 * δ) (-x + 2 * δ), -y ∈ Ioo (x - 2 * δ) (x + 2 * δ) :=
    fun y hy ↦ ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have hlim := tendsto_generalizedWeylDerivPos_heatSemigroupPDE ha hβ hδ
    (u := u_neg) (hu_meas.comp measurable_neg) hu_int.comp_neg (-x)
    (fun y hy ↦ (hu_diff (-y) (hmem_neg y hy)).comp y differentiableAt_id.neg)
    (by rw [show deriv u_neg = fun y : ℝ ↦ -deriv u (-y) from funext fun y ↦ deriv_comp_neg u y]
        exact (hu'_cont.comp continuousOn_neg hmem_neg).neg)
  rw [← generalizedWeylDerivNeg_eq_pos_comp_neg a β u x] at hlim
  refine hlim.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ ?_)
  dsimp only; rw [generalizedWeylDerivNeg_eq_pos_comp_neg a β (heatSemigroupPDE ε u) x]
  congr 1; ext w; exact heatSemigroupPDE_comp_neg hε u w

/-! ### 5. Non-Local Evolution Equations Away from the Origin (`x ≠ 0`) -/

/-- Non-local evolution equation for the drifted Variance Gamma density away from the origin:
for all `0 < a`, `0 < b`, `0 < t`, `θ : ℝ`, and `x ≠ 0`,
$$\frac{\partial}{\partial t} p^\theta(t, x) =
  -\left(\mathcal{D}_{a, r_1}^+ p^\theta(t, x) + \mathcal{D}_{a, r_2}^- p^\theta(t, x)\right).$$ -/
theorem deriv_driftedVgDensity_time_eq_neg_add_generalizedWeylDeriv_of_ne_zero {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (θ : ℝ) (ht : 0 < t) {x : ℝ} (hx : x ≠ 0) :
    deriv (fun τ : ℝ ↦ driftedVgDensity a b θ τ x) t =
      -(generalizedWeylDerivPos a (driftedGammaRatePos b θ) (driftedVgDensity a b θ t) x +
        generalizedWeylDerivNeg a (driftedGammaRateNeg b θ) (driftedVgDensity a b θ t) x) := by
  let δ : ℝ := |x| / 3; have hδ : 0 < δ := div_pos (abs_pos.mpr hx) (by norm_num)
  obtain ⟨hu_diff, hu'_cont⟩ := local_c1_driftedVgDensity_of_abs_gt ha hb ht θ hδ
  have hsub : ∀ y ∈ Ioo (x - 2 * δ) (x + 2 * δ), δ < |y| := fun y hy ↦ by
    have hdist : |x - y| < 2 * δ := abs_lt.mpr ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have htri := abs_sub_abs_le_abs_sub x y; dsimp [δ] at hdist ⊢; linarith
  have hu_m := measurable_driftedVgDensity a b θ t
  have hu_i := integrable_driftedVgDensity ha hb ht θ
  have hlhs := tendsto_heatSemigroupPDE_of_continuousAt
    (integrable_driftedVgTimeDeriv ha hb ht θ) (continuousAt_driftedVgTimeDeriv ha hb ht θ hx)
  have hpos := tendsto_generalizedWeylDerivPos_heatSemigroupPDE ha (driftedGammaRatePos_pos hb θ)
    hδ hu_m hu_i x (fun y hy ↦ hu_diff y (hsub y hy))
    (fun y hy ↦ (hu'_cont y (hsub y hy)).continuousWithinAt)
  have hneg := tendsto_generalizedWeylDerivNeg_heatSemigroupPDE ha (driftedGammaRateNeg_pos hb θ)
    hδ hu_m hu_i x (fun y hy ↦ hu_diff y (hsub y hy))
    (fun y hy ↦ (hu'_cont y (hsub y hy)).continuousWithinAt)
  have hrhs := (hpos.add hneg).neg.congr' <|
    Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦
      (heatSemigroupPDE_driftedVgTimeDeriv_eq_neg_add_generalizedWeylDeriv ha hb ht hε θ x).symm
  rw [(hasDerivAt_driftedVgDensity_time_of_ne_zero ha hb ht θ hx).deriv]
  exact tendsto_nhds_unique hlhs hrhs

/-- Non-local evolution equation for the symmetric Variance Gamma density away from the origin:
for all `0 < a`, `0 < b`, `0 < t`, and `x ≠ 0`,
$$\frac{\partial}{\partial t} p(t, x) =
  -\left(\mathcal{D}_{a,\sqrt{b}}^+ p(t, x) + \mathcal{D}_{a,\sqrt{b}}^- p(t, x)\right).$$ -/
theorem deriv_vgDensity_time_eq_neg_add_generalizedWeylDeriv_of_ne_zero {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) {x : ℝ} (hx : x ≠ 0) :
    deriv (fun τ : ℝ ↦ vgDensity a b τ x) t =
      -(generalizedWeylDerivPos a (Real.sqrt b) (vgDensity a b t) x +
        generalizedWeylDerivNeg a (Real.sqrt b) (vgDensity a b t) x) := by
  have h := deriv_driftedVgDensity_time_eq_neg_add_generalizedWeylDeriv_of_ne_zero ha hb 0 ht hx
  rw [driftedGammaRatePos_zero, driftedGammaRateNeg_zero,
    show driftedVgDensity a b 0 t = vgDensity a b t from funext (driftedVgDensity_zero_drift a b t)]
    at h
  simpa only [driftedVgDensity_zero_drift] using h

/-- Zero-drift specialization of the drifted non-local evolution equation away from the origin
for all `0 < a`, `0 < b`, `0 < t`, and `x ≠ 0`. -/
theorem deriv_driftedVgDensity_time_zero_drift_of_ne_zero {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) {x : ℝ} (hx : x ≠ 0) :
    deriv (fun τ : ℝ ↦ driftedVgDensity a b 0 τ x) t =
      -(generalizedWeylDerivPos a (Real.sqrt b) (vgDensity a b t) x +
        generalizedWeylDerivNeg a (Real.sqrt b) (vgDensity a b t) x) := by
  simpa only [driftedVgDensity_zero_drift] using
    deriv_vgDensity_time_eq_neg_add_generalizedWeylDeriv_of_ne_zero ha hb ht hx

/-! ### 6. Phillips Forward Equation and Operator Equivalence Away from the Origin (`x ≠ 0`) -/

private lemma integral_abs_mul_heatKernelPDE_le {y : ℝ} (hy : 0 < y) :
    Integrable (fun w : ℝ ↦ heatKernelPDE y w * |w|) volume ∧
      ∫ w : ℝ, heatKernelPDE y w * |w| ≤ (3 / 2) * Real.sqrt y := by
  obtain ⟨hsq_int, hsq_eq⟩ := integral_sq_mul_heatKernelPDE hy
  have hdom : Integrable (fun w : ℝ ↦ ((1 / 2) * Real.sqrt y) * heatKernelPDE y w +
      (1 / (2 * Real.sqrt y)) * (w ^ 2 * heatKernelPDE y w)) volume :=
    ((integrable_heatKernelPDE hy).const_mul _).add (hsq_int.const_mul _)
  have hsy : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
  have hss : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt hy.le
  have hpt : ∀ w : ℝ, heatKernelPDE y w * |w| ≤ ((1 / 2) * Real.sqrt y) * heatKernelPDE y w +
      (1 / (2 * Real.sqrt y)) * (w ^ 2 * heatKernelPDE y w) := fun w ↦ by
    have hsq : |w| * (2 * Real.sqrt y) ≤ y + w ^ 2 := by
      have h1 := sq_nonneg (Real.sqrt y - |w|)
      rw [sub_sq, Real.sq_sqrt hy.le, sq_abs] at h1; linarith
    have hw_le : |w| ≤ (1 / 2) * Real.sqrt y + (1 / (2 * Real.sqrt y)) * w ^ 2 := by
      rw [show (1 / 2) * Real.sqrt y + (1 / (2 * Real.sqrt y)) * w ^ 2 =
          (y + w ^ 2) / (2 * Real.sqrt y) by field_simp [hsy.ne']; nlinarith [hss]]
      exact (le_div_iff₀ (by positivity)).mpr hsq
    exact (mul_le_mul_of_nonneg_left hw_le (heatKernelPDE_nonneg y w)).trans_eq (by ring)
  have hint : Integrable (fun w : ℝ ↦ heatKernelPDE y w * |w|) volume :=
    hdom.mono' (((contDiff_heatKernelPDE y).continuous.mul continuous_abs).aestronglyMeasurable)
      (Eventually.of_forall fun w ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (heatKernelPDE_nonneg y w) (abs_nonneg w))]
        exact hpt w)
  refine ⟨hint, (integral_mono hint hdom hpt).trans_eq ?_⟩
  rw [integral_add ((integrable_heatKernelPDE hy).const_mul _) (hsq_int.const_mul _),
    integral_const_mul, integral_const_mul, integral_heatKernelPDE hy, hsq_eq]
  field_simp [hsy.ne']; nlinarith [hss]

private lemma abs_heatSemigroupPDE_sub_le_of_local_bounds {δ K₀ K₁ I Cg : ℝ}
    (hδ : 0 < δ) (hK₁ : 0 ≤ K₁) (hCg_nn : 0 ≤ Cg)
    (hCg_le : ∀ {s w : ℝ}, 0 < s → δ ≤ |w| → heatKernelPDE s w ≤ Cg * Real.sqrt s)
    {f : ℝ → ℝ} (hf_int : Integrable f volume) (hf_l1 : ∫ z : ℝ, |f z| ≤ I)
    (hf_diff : Differentiable ℝ f) {x : ℝ}
    (hfx : |f x| ≤ K₀) (hf' : ∀ z ∈ Icc (x - δ) (x + δ), |deriv f z| ≤ K₁)
    {y : ℝ} (hy : 0 < y) :
    |heatSemigroupPDE y f x - f x| ≤
      ((3 / 2) * K₁ + Cg * I) * Real.sqrt y + (2 / δ ^ 2) * K₀ * y := by
  let S : Set ℝ := {w : ℝ | |w| ≤ δ}
  have hS_meas : MeasurableSet S := measurableSet_le continuous_abs.measurable measurable_const
  rw [heatSemigroupPDE_sub_eq_integral hy hf_int x,
    ← integral_add_compl hS_meas (integrable_heatKernelPDE_mul_sub hy hf_int x)]
  obtain ⟨habs_int, habs_le⟩ := integral_abs_mul_heatKernelPDE_le hy
  have h1 : |∫ w in S, heatKernelPDE y w * (f (x - w) - f x)| ≤ (3 / 2) * K₁ * Real.sqrt y :=
    calc |∫ w in S, heatKernelPDE y w * (f (x - w) - f x)|
        ≤ ∫ w in S, |heatKernelPDE y w * (f (x - w) - f x)| := abs_integral_le_integral_abs
      _ ≤ ∫ w in S, K₁ * (heatKernelPDE y w * |w|) :=
          setIntegral_mono_on (integrable_heatKernelPDE_mul_sub hy hf_int x).integrableOn.abs
            (habs_int.const_mul K₁).integrableOn hS_meas fun w (hw : |w| ≤ δ) ↦ by
              have hx_mem : x ∈ Icc (x - δ) (x + δ) := ⟨by linarith, by linarith⟩
              have hmem : x - w ∈ Icc (x - δ) (x + δ) :=
                ⟨by linarith [(abs_le.mp hw).2], by linarith [(abs_le.mp hw).1]⟩
              have hmvt := (convex_Icc (x - δ) (x + δ)).norm_image_sub_le_of_norm_deriv_le
                (fun z _ ↦ hf_diff z) (fun z hz ↦ by rw [Real.norm_eq_abs]; exact hf' z hz)
                hx_mem hmem
              rw [Real.norm_eq_abs, Real.norm_eq_abs, show x - w - x = -w by ring, abs_neg] at hmvt
              rw [abs_mul, abs_of_nonneg (heatKernelPDE_nonneg y w)]
              exact (mul_le_mul_of_nonneg_left hmvt (heatKernelPDE_nonneg y w)).trans_eq (by ring)
      _ ≤ ∫ w : ℝ, K₁ * (heatKernelPDE y w * |w|) :=
          setIntegral_le_integral (habs_int.const_mul K₁) (ae_of_all _ fun w ↦
            mul_nonneg hK₁ (mul_nonneg (heatKernelPDE_nonneg y w) (abs_nonneg w)))
      _ ≤ (3 / 2) * K₁ * Real.sqrt y := by rw [integral_const_mul]; nlinarith [habs_le]
  have h2 := abs_integral_compl_heatKernelPDE_mul_sub_le hδ hy hCg_nn
    (fun hw ↦ hCg_le hy hw) hf_int x hS_meas (fun _ hw ↦ (not_le.mp hw).le)
  have h2a := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hf_l1 hCg_nn) (Real.sqrt_nonneg y)
  have h2b := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hfx (by positivity : 0 ≤ 2 / δ ^ 2)) hy.le
  linarith [abs_add_le (∫ w in S, heatKernelPDE y w * (f (x - w) - f x))
    (∫ w in Sᶜ, heatKernelPDE y w * (f (x - w) - f x))]

private lemma integral_abs_heatSemigroupPDE_vgDensity {a b t ε : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hε : 0 < ε) :
    ∫ z : ℝ, |heatSemigroupPDE ε (vgDensity a b t) z| ≤ 1 := by
  have hnn : ∀ z : ℝ, 0 ≤ heatSemigroupPDE ε (vgDensity a b t) z := fun z ↦ by
    rw [heatSemigroupPDE_of_pos hε]
    exact integral_nonneg fun y ↦ mul_nonneg (heatKernelPDE_nonneg ε _) (vgDensity_nonneg a b t y)
  rw [show (fun z : ℝ ↦ |heatSemigroupPDE ε (vgDensity a b t) z|) =
      heatSemigroupPDE ε (vgDensity a b t) from funext fun z ↦ abs_of_nonneg (hnn z)]
  have hF0 := angularFourierPos_heatSemigroupPDE hε (integrable_vgDensity ha hb ht) 0
  rw [MeasureTheory.angularFourierPos_def, angularFourierPos_vgDensity ha hb ht 0] at hF0
  exact (Complex.ofReal_injective (by simpa [integral_complex_ofReal] using hF0 :
    ((∫ z : ℝ, heatSemigroupPDE ε (vgDensity a b t) z : ℝ) : ℂ) = ((1 : ℝ) : ℂ))).le

/-- Phillips Kolmogorov forward equation for the symmetric Variance Gamma density away from the
origin: for all `0 < a`, `0 < b`, `0 < t`, and `x ≠ 0`,
$$\frac{\partial}{\partial t} p(t, x) = \mathrm{phillipsGammaOp}\; a\; b\; (p(t, \cdot))\; x.$$ -/
theorem deriv_vgDensity_time_eq_phillipsGammaOp_of_ne_zero {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) {x : ℝ} (hx : x ≠ 0) :
    deriv (fun τ : ℝ ↦ vgDensity a b τ x) t = phillipsGammaOp a b (vgDensity a b t) x := by
  let u := vgDensity a b t; have hu_int := integrable_vgDensity ha hb ht
  have hu_meas := measurable_vgDensity a b t
  have h0 : driftedVgDensity a b 0 t = u := funext (driftedVgDensity_zero_drift a b t)
  let δ : ℝ := |x| / 6; have hδ : 0 < δ := div_pos (abs_pos.mpr hx) (by norm_num)
  obtain ⟨hu_diff, hu'_cont⟩ := local_c1_driftedVgDensity_of_abs_gt ha hb ht 0 hδ
  rw [h0] at hu_diff hu'_cont
  have hsub : ∀ y ∈ Ioo (x - 4 * δ) (x + 4 * δ), δ < |y| := fun y hy ↦ by
    have hdist : |x - y| < 4 * δ := abs_lt.mpr ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have htri := abs_sub_abs_le_abs_sub x y; have hx6 : |x| = 6 * δ := by dsimp [δ]; ring
    linarith
  obtain ⟨K₀, K₁, _, hK₁, hK₀_bd, hK₁_bd⟩ :=
    exists_uniform_bounds_heatSemigroupPDE_of_local_c1 hδ hu_meas hu_int x
      (fun y hy ↦ hu_diff y (hsub y hy)) (fun y hy ↦ (hu'_cont y (hsub y hy)).continuousWithinAt)
  obtain ⟨Cg, hCg_nn, hCg_le⟩ := heatKernelPDE_le_mul_sqrt_of_abs_ge hδ
  let C₁ : ℝ := (3 / 2) * K₁ + Cg * 1; let C₂ : ℝ := (2 / δ ^ 2) * K₀
  let F : ℝ → ℝ → ℝ := fun ε y ↦
    (heatSemigroupPDE y (heatSemigroupPDE ε u) x - heatSemigroupPDE ε u x) *
      (Real.exp (-b * y) / y)
  let G : ℝ → ℝ := fun y ↦ (heatSemigroupPDE y u x - u x) * (Real.exp (-b * y) / y)
  let D : ℝ → ℝ := fun y ↦ C₁ * (y ^ (-(1 / 2 : ℝ)) * Real.exp (-b * y)) + C₂ * Real.exp (-b * y)
  have hD_int : IntegrableOn D (Ioi 0) := by
    have hgam := integrableOn_gammaSubordinatorDensity (a := 1 / 2) (b := b) (t := 1)
      (by norm_num) hb one_pos
    have h1 : IntegrableOn (fun y : ℝ ↦ y ^ (-(1 / 2 : ℝ)) * Real.exp (-b * y)) (Ioi 0) :=
      IntegrableOn.congr_fun (hgam.const_mul ((b ^ (1 / 2 : ℝ) / Real.Gamma (1 / 2))⁻¹))
        (fun y (hy : 0 < y) ↦ by
          rw [gammaSubordinatorDensity_of_pos (by norm_num) hb one_pos hy]
          have hpos : b ^ (1 / 2 : ℝ) / Real.Gamma (1 / 2) ≠ 0 :=
            div_ne_zero (Real.rpow_pos_of_pos hb _).ne' (Real.Gamma_pos_of_pos (by norm_num)).ne'
          rw [show (1 / 2 : ℝ) * 1 = 1 / 2 by ring, show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring]
          field_simp [hpos]) measurableSet_Ioi
    exact (h1.const_mul C₁).add ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hb) 0).const_mul C₂)
  have hF_meas : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (F ε) (volume.restrict (Ioi (0 : ℝ))) :=
    Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ by
      have huε_m : Measurable (heatSemigroupPDE ε u) :=
        (differentiable_heatSemigroupPDE_of_integrable hε hu_int).continuous.measurable
      have hm_ker : Measurable (fun y : ℝ ↦ heatSemigroupPDE y (heatSemigroupPDE ε u) x) :=
        Measurable.ite measurableSet_Ioi (((measurable_uncurry_heatKernelPDE.comp
          (measurable_fst.prodMk (measurable_const.sub measurable_snd))).mul
          (huε_m.comp measurable_snd)).stronglyMeasurable.integral_prod_right).measurable
          measurable_const
      exact ((hm_ker.sub measurable_const).mul (by fun_prop)).aestronglyMeasurable
  have hF_bd : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ y ∂(volume.restrict (Ioi (0 : ℝ))), ‖F ε y‖ ≤ D y :=
    Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦
      (ae_restrict_mem measurableSet_Ioi).mono fun y (hy : 0 < y) ↦ by
        have hbd_y := abs_heatSemigroupPDE_sub_le_of_local_bounds hδ hK₁ hCg_nn hCg_le
          (integrable_heatSemigroupPDE hε hu_int)
          (integral_abs_heatSemigroupPDE_vgDensity ha hb ht hε)
          (differentiable_heatSemigroupPDE_of_integrable hε hu_int)
          (hK₀_bd ε hε) (hK₁_bd ε hε) hy
        rw [Real.norm_eq_abs]; dsimp [F, D]
        rw [abs_mul, abs_of_pos (div_pos (Real.exp_pos _) hy)]
        have hsqrt_div : Real.sqrt y / y = y ^ (-(1 / 2 : ℝ)) := by
          rw [Real.sqrt_eq_rpow, Real.rpow_neg hy.le]
          have h1 : y ^ (1 / 2 : ℝ) * y ^ (1 / 2 : ℝ) = y := by rw [← Real.rpow_add hy]; norm_num
          field_simp [hy.ne', (Real.rpow_pos_of_pos hy (1 / 2 : ℝ)).ne']; linarith
        exact (mul_le_mul_of_nonneg_right hbd_y (by positivity)).trans_eq (by
          dsimp only [C₁, C₂]; rw [← hsqrt_div]; field_simp [hy.ne', hδ.ne'])
  have hF_lim : ∀ᵐ y ∂(volume.restrict (Ioi (0 : ℝ))),
      Tendsto (fun ε : ℝ ↦ F ε y) (𝓝[>] (0 : ℝ)) (𝓝 (G y)) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun y (hy : 0 < y) ↦ by
      have h1 : Tendsto (fun ε : ℝ ↦ heatSemigroupPDE y (heatSemigroupPDE ε u) x)
          (𝓝[>] (0 : ℝ)) (𝓝 (heatSemigroupPDE y u x)) :=
        (tendsto_heatSemigroupPDE_of_continuousAt (integrable_heatSemigroupPDE hy hu_int)
          (differentiable_heatSemigroupPDE_of_integrable hy hu_int).continuous.continuousAt (x := x)
        ).congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ by
          dsimp only; rw [heatSemigroupPDE_add hε.le hy.le hu_int x, add_comm,
            ← heatSemigroupPDE_add hy.le hε.le hu_int x])
      have h2 := tendsto_heatSemigroupPDE_of_continuousAt hu_int
        (hu_diff x (hsub x ⟨by linarith, by linarith⟩)).continuousAt
      exact (h1.sub h2).mul_const _
  have hphil_lim : Tendsto (fun ε : ℝ ↦ phillipsGammaOp a b (heatSemigroupPDE ε u) x)
      (𝓝[>] (0 : ℝ)) (𝓝 (phillipsGammaOp a b u x)) := by
    simpa only [phillipsGammaOp_apply, F, G] using
      (MeasureTheory.tendsto_integral_filter_of_dominated_convergence D
        hF_meas hF_bd hD_int hF_lim).const_mul a
  have hlhs := tendsto_heatSemigroupPDE_of_continuousAt
    (integrable_driftedVgTimeDeriv ha hb ht 0) (continuousAt_driftedVgTimeDeriv ha hb ht 0 hx)
  have hrhs := hphil_lim.congr' <|
    Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦
      (heatSemigroupPDE_vgTimeDeriv_eq_phillipsGammaOp ha hb ht hε x).symm
  have hd0 := (hasDerivAt_driftedVgDensity_time_of_ne_zero ha hb ht 0 hx).deriv
  simp_rw [driftedVgDensity_zero_drift] at hd0
  rw [hd0]; exact tendsto_nhds_unique hlhs hrhs

/-- Pointwise equality of Phillips' operator and the negative sum of the positive and negative
generalized Weyl derivatives on `vgDensity` away from the origin for all `0 < a`, `0 < b`,
`0 < t`, and `x ≠ 0`. -/
theorem phillipsGammaOp_vgDensity_eq_neg_add_generalizedWeylDeriv_of_ne_zero {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) {x : ℝ} (hx : x ≠ 0) :
    phillipsGammaOp a b (vgDensity a b t) x =
      -(generalizedWeylDerivPos a (Real.sqrt b) (vgDensity a b t) x +
        generalizedWeylDerivNeg a (Real.sqrt b) (vgDensity a b t) x) := by
  rw [← deriv_vgDensity_time_eq_phillipsGammaOp_of_ne_zero ha hb ht hx,
    deriv_vgDensity_time_eq_neg_add_generalizedWeylDeriv_of_ne_zero ha hb ht hx]

/-! ### 7. Joint Non-Vacuity Witnesses -/

/-- Joint non-vacuity witness for the pointwise off-origin non-local, Phillips, drifted non-local,
and spatial Bessel-$K$ equations at `(a, b, t, θ, x) = (1, 1, 1/4, 1, 1)`, where
`a * t = 1/4 < 1/2` lies strictly below the global $C^1(\mathbb{R})$ threshold. -/
theorem witness_pointwiseNonlocalEquations :
    deriv (fun τ : ℝ ↦ vgDensity 1 1 τ 1) (1 / 4) =
      -(generalizedWeylDerivPos 1 (Real.sqrt 1) (vgDensity 1 1 (1 / 4)) 1 +
        generalizedWeylDerivNeg 1 (Real.sqrt 1) (vgDensity 1 1 (1 / 4)) 1) ∧
    deriv (fun τ : ℝ ↦ vgDensity 1 1 τ 1) (1 / 4) =
      phillipsGammaOp 1 1 (vgDensity 1 1 (1 / 4)) 1 ∧
    deriv (fun τ : ℝ ↦ driftedVgDensity 1 1 1 τ 1) (1 / 4) =
      -(generalizedWeylDerivPos 1 (driftedGammaRatePos 1 1)
          (driftedVgDensity 1 1 1 (1 / 4)) 1 +
        generalizedWeylDerivNeg 1 (driftedGammaRateNeg 1 1)
          (driftedVgDensity 1 1 1 (1 / 4)) 1) ∧
    (1 : ℝ) * deriv (deriv (vgDensity 1 1 (1 / 4))) 1 -
      (2 * (1 : ℝ) * (1 / 4) - 2) * deriv (vgDensity 1 1 (1 / 4)) 1 -
      (1 : ℝ) * 1 * vgDensity 1 1 (1 / 4) 1 = 0 := by
  have h1 : (0 : ℝ) < 1 := by norm_num
  have ht : (0 : ℝ) < 1 / 4 := by norm_num
  exact ⟨deriv_vgDensity_time_eq_neg_add_generalizedWeylDeriv_of_ne_zero h1 h1 ht one_ne_zero,
    deriv_vgDensity_time_eq_phillipsGammaOp_of_ne_zero h1 h1 ht one_ne_zero,
    deriv_driftedVgDensity_time_eq_neg_add_generalizedWeylDeriv_of_ne_zero h1 h1 1 ht one_ne_zero,
    vgDensity_spatial_ode_of_ne_zero h1 h1 ht one_ne_zero⟩

/-- Joint non-vacuity witness for the global ($C^2(\mathbb{R})$, `3 < 2 * a * t`) non-local,
Phillips, drifted non-local, spatial Bessel-$K$, and Beghin time-difference equations at
`(a, b, t, θ, x) = (2, 1, 1, 1, 0)`. -/
theorem witness_varianceGammaEquations :
    deriv (fun τ : ℝ ↦ vgDensity 2 1 τ 0) 1 =
      -(generalizedWeylDerivPos 2 (Real.sqrt 1) (vgDensity 2 1 1) 0 +
        generalizedWeylDerivNeg 2 (Real.sqrt 1) (vgDensity 2 1 1) 0) ∧
    deriv (fun τ : ℝ ↦ vgDensity 2 1 τ 0) 1 = phillipsGammaOp 2 1 (vgDensity 2 1 1) 0 ∧
    deriv (fun τ : ℝ ↦ driftedVgDensity 2 1 1 τ 0) 1 =
      -(generalizedWeylDerivPos 2 (driftedGammaRatePos 1 1) (driftedVgDensity 2 1 1 1) 0 +
        generalizedWeylDerivNeg 2 (driftedGammaRateNeg 1 1) (driftedVgDensity 2 1 1 1) 0) ∧
    (0 : ℝ) * deriv (deriv (vgDensity 2 1 1)) 0 -
      (2 * (2 : ℝ) * 1 - 2) * deriv (vgDensity 2 1 1) 0 -
      (1 : ℝ) * 0 * vgDensity 2 1 1 0 = 0 ∧
    deriv (deriv (vgDensity 2 1 1)) 0 =
      (1 : ℝ) * (vgDensity 2 1 1 0 - vgDensity 2 1 (1 - 1 / 2) 0) := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have h1 : (0 : ℝ) < 1 := by norm_num
  have hat1 : (1 : ℝ) < 2 * 2 * 1 := by norm_num
  have hat3 : (3 : ℝ) < 2 * 2 * 1 := by norm_num
  exact ⟨deriv_vgDensity_time_eq_neg_add_generalizedWeylDeriv h2 h1 h1 hat1 0,
    deriv_vgDensity_time_eq_phillipsGammaOp h2 h1 h1 hat1 0,
    deriv_driftedVgDensity_time_eq_neg_add_generalizedWeylDeriv h2 h1 1 h1 hat1 0,
    vgDensity_spatial_ode h2 h1 h1 hat3 0, deriv_deriv_vgDensity_eq_sub h2 h1 h1 hat3 0⟩

end Papers.arxiv_2210_09816
