module

public import PaperLib.Analysis.Complex.DiskSpace.QuasiRadialLimit
public import PaperLib.Analysis.Complex.DiskSpace.RadialDensity
public import PaperLib.Analysis.Fourier.CircleHausdorffYoung
public import Mathlib.Analysis.Normed.Module.DoubleDual

import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Submodule
import TauCeti.MeasureTheory.Function.Lp.UniformConvex

/-!
# Hardy Space $H^p(\mathbb{D})$ Preliminaries (`arXiv:2207.05274`, Section 2)

This module formalizes the Hardy-space propositions from Section 2 of Zhen Rong,
*Hypercyclic and mixing composition operators on $H^p$* (`arXiv:2207.05274`), stated on the
canonical disc Hardy space `Complex.DiskHardySpace p` (`1 ≤ p < ∞`):

1. **Continuity of point evaluations** (`Proposition 2.5`): for every `1 ≤ p < ∞` and
   `λ ∈ Metric.ball (0 : ℂ) 1`, point evaluation `k_λ(f) = f(λ)` defines a continuous linear
   functional on `Complex.DiskHardySpace p` (`pointEvalCLM`, `pointEvalCLM_apply`,
   `continuous_pointEval`).
2. **Reflexivity for `1 < p < ∞`** (`Proposition 2.6`): via the isometric boundary-value
   embedding `Complex.DiskHardySpace.boundaryLp p` into `L^p(𝕋)`, `Complex.DiskHardySpace p` is
   reflexive (`reflexive_diskHardySpace`, `reflexive_banach_diskHardySpace`).
3. **Radial limit existence and identities** (`Proposition 2.7`): for every `1 ≤ p < ∞` and
   `f : Complex.DiskHardySpace p`, the pointwise radial limit
   `Complex.DiskHardySpace.radialLimit f` exists almost everywhere on the circle and on `ℝ`
   (`ae_tendsto_radialLimit_diskHardySpace`, `ae_tendsto_radialLimit_real_diskHardySpace`). As
   `r → 1⁻`, the radial $L^p$ norms converge to `‖f‖`, the radial $p$-th power means and
   `[0, 2π]` interval integrals converge to the boundary $L^p$ integrals of both `radialLimit f`
   and `boundaryLp p f`, and the radial slices converge in $L^p$ mean to `radialLimit f` and
   `boundaryLp p f`; furthermore, when `f` extends continuously to `Metric.closedBall (0 : ℂ) 1`,
   `‖f‖ ^ p` equals the boundary circle integral (`tendsto_radialNorm_diskHardySpace`,
   `tendsto_intervalIntegral_radialNorm_diskHardySpace`,
   `tendsto_radialIntegral_rpow_eq_radialLimit`, `tendsto_radialIntegral_rpow_eq_boundaryLp`,
   `tendsto_radialIntegral_sub_radialLimit_eq_zero`,
   `tendsto_radialIntegral_sub_boundaryLp_eq_zero`, `tendsto_intervalIntegral_rpow_eq_radialLimit`,
   `tendsto_intervalIntegral_sub_radialLimit_eq_zero`,
   `norm_rpow_eq_integral_circle_of_continuousOn`).
4. **Density of polynomials and separability** (`Proposition 2.8`): for every `1 ≤ p < ∞`, the
   complex span of analytic monomials is dense in `Complex.DiskHardySpace p`, and hence
   `Complex.DiskHardySpace p` is separable (`dense_polynomials_diskHardySpace`,
   `separableSpace_diskHardySpace`).
5. **Hausdorff--Young sequence bound for Taylor coefficients** (`Proposition 2.9`): for
   `1 ≤ p ≤ 2` and `f : Complex.DiskHardySpace p`, the Taylor coefficient sequence
   `(taylorCoeffCLM p n f)_{n ≥ 0}` lies in `ℓ^q` where `1/p + 1/q = 1`
   (`memℓp_taylorCoeff_diskHardySpace`).

## Main declarations

* `Papers.arxiv_2207_05274.pointEvalCLM`, `Papers.arxiv_2207_05274.pointEvalCLM_apply`,
  `Papers.arxiv_2207_05274.continuous_pointEval`:
  continuous point evaluation functionals on `Complex.DiskHardySpace p` (Proposition 2.5).
* `Papers.arxiv_2207_05274.reflexive_diskHardySpace`,
  `Papers.arxiv_2207_05274.reflexive_banach_diskHardySpace`:
  reflexivity of `Complex.DiskHardySpace p` for `1 < p < ∞` (Proposition 2.6).
* `Papers.arxiv_2207_05274.ae_tendsto_radialLimit_diskHardySpace`,
  `Papers.arxiv_2207_05274.ae_tendsto_radialLimit_real_diskHardySpace`,
  `Papers.arxiv_2207_05274.tendsto_radialNorm_diskHardySpace`,
  `Papers.arxiv_2207_05274.tendsto_intervalIntegral_radialNorm_diskHardySpace`,
  `Papers.arxiv_2207_05274.tendsto_radialIntegral_rpow_eq_radialLimit`,
  `Papers.arxiv_2207_05274.tendsto_radialIntegral_rpow_eq_boundaryLp`,
  `Papers.arxiv_2207_05274.tendsto_radialIntegral_sub_radialLimit_eq_zero`,
  `Papers.arxiv_2207_05274.tendsto_radialIntegral_sub_boundaryLp_eq_zero`,
  `Papers.arxiv_2207_05274.tendsto_intervalIntegral_rpow_eq_radialLimit`,
  `Papers.arxiv_2207_05274.tendsto_intervalIntegral_sub_radialLimit_eq_zero`,
  `Papers.arxiv_2207_05274.norm_rpow_eq_integral_circle_of_continuousOn`:
  almost everywhere radial limits, radial $L^p$ limit identities, and boundary integral formula
  for functions continuous on `Metric.closedBall 0 1` (Proposition 2.7).
* `Papers.arxiv_2207_05274.dense_polynomials_diskHardySpace`,
  `Papers.arxiv_2207_05274.separableSpace_diskHardySpace`:
  polynomial density and separability of `Complex.DiskHardySpace p` (Proposition 2.8).
* `Papers.arxiv_2207_05274.memℓp_taylorCoeff_diskHardySpace`:
  `ℓ^q` membership of Taylor coefficients for `1 ≤ p ≤ 2` (Proposition 2.9).

## Source correspondence

In `main.tex`:
* Proposition 2.5 (lines 417–445): `pointEvalCLM`, `pointEvalCLM_apply`, `continuous_pointEval`.
* Proposition 2.6 (lines 453–472): `reflexive_diskHardySpace`, `reflexive_banach_diskHardySpace`.
* Radial limits and Proposition 2.7 (lines 451, 480–488):
  `ae_tendsto_radialLimit_diskHardySpace`, `ae_tendsto_radialLimit_real_diskHardySpace`,
  `tendsto_radialNorm_diskHardySpace`, `tendsto_intervalIntegral_radialNorm_diskHardySpace`,
  `tendsto_radialIntegral_rpow_eq_radialLimit`, `tendsto_radialIntegral_rpow_eq_boundaryLp`,
  `tendsto_radialIntegral_sub_radialLimit_eq_zero`, `tendsto_radialIntegral_sub_boundaryLp_eq_zero`,
  `tendsto_intervalIntegral_rpow_eq_radialLimit`,
  `tendsto_intervalIntegral_sub_radialLimit_eq_zero`,
  `norm_rpow_eq_integral_circle_of_continuousOn`.
* Proposition 2.8 (lines 490–520): `dense_polynomials_diskHardySpace`,
  `separableSpace_diskHardySpace`.
* Proposition 2.9 (lines 528–530): `memℓp_taylorCoeff_diskHardySpace`.

## Formalization Notes

None.
-/

@[expose] public section

open Complex Filter MeasureTheory Metric Set Topology PolydiscHardyCore
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2207_05274

/-! ### Proposition 2.5: Continuity of Point Evaluations on $H^p(\mathbb{D})$ -/

section PointEval

/-- **Proposition 2.5** of `arXiv:2207.05274`: for any `1 ≤ p < ∞` and `lam ∈ Metric.ball 0 1`,
point evaluation `k_lam(f) = f(lam)` is a continuous linear functional on
`Complex.DiskHardySpace p`. -/
noncomputable def pointEvalCLM (p : ℝ) [Fact (1 ≤ p)] (lam : ℂ)
    (hlam : lam ∈ Metric.ball (0 : ℂ) 1) : Complex.DiskHardySpace p →L[ℂ] ℂ :=
  Complex.DiskHardySpace.evalCLM p lam hlam

/-- Point evaluation `pointEvalCLM p lam hlam` evaluates `f : Complex.DiskHardySpace p` at
`lam ∈ Metric.ball 0 1`. -/
@[simp]
theorem pointEvalCLM_apply (p : ℝ) [Fact (1 ≤ p)] (lam : ℂ)
    (hlam : lam ∈ Metric.ball (0 : ℂ) 1) (f : Complex.DiskHardySpace p) :
    pointEvalCLM p lam hlam f = f lam :=
  Complex.DiskHardySpace.evalCLM_apply p lam hlam f

/-- Point evaluation `f ↦ f lam` is continuous on `Complex.DiskHardySpace p` for
`lam ∈ Metric.ball 0 1` (Proposition 2.5 of `arXiv:2207.05274`). -/
theorem continuous_pointEval (p : ℝ) [Fact (1 ≤ p)] {lam : ℂ}
    (hlam : lam ∈ Metric.ball (0 : ℂ) 1) :
    Continuous (fun f : Complex.DiskHardySpace p ↦ f lam) :=
  (pointEvalCLM p lam hlam).continuous

end PointEval

/-! ### Proposition 2.6: Reflexivity of $H^p(\mathbb{D})$ for $1 < p < \infty$ -/

section Reflexivity

/-- **Proposition 2.6** of `arXiv:2207.05274`: for any `1 < p < ∞`, `Complex.DiskHardySpace p`
is reflexive (`Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ _)`). -/
theorem reflexive_diskHardySpace {p : ℝ} [Fact (1 ≤ p)] (hp1 : 1 < p) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ (Complex.DiskHardySpace p)) := by
  let ι := Complex.DiskHardySpace.boundaryLp p
  let R : Submodule ℂ (Lp ℂ (ENNReal.ofReal p) unitCircleMeasure) := ι.toLinearMap.range
  have hR_closed : IsClosed (R : Set (Lp ℂ (ENNReal.ofReal p) unitCircleMeasure)) :=
    ι.isometry.isClosedEmbedding.isClosed_range
  let e : Complex.DiskHardySpace p ≃ₗᵢ[ℂ] R :=
    { LinearEquiv.ofInjective ι.toLinearMap ι.injective with
      norm_map' := fun f ↦ ι.norm_map f }
  have hLp_refl : Function.Surjective
      (NormedSpace.inclusionInDoubleDual ℂ
        (Lp ℂ (ENNReal.ofReal p) unitCircleMeasure)) :=
    MeasureTheory.Lp.surjective_inclusionInDoubleDual (𝕜 := ℂ)
      (ENNReal.one_lt_ofReal.mpr hp1) ENNReal.ofReal_ne_top
  have hR_refl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ R) :=
    R.surjective_inclusionInDoubleDual hR_closed hLp_refl
  exact e.toContinuousLinearEquiv.surjective_inclusionInDoubleDual_iff.mpr hR_refl

/-- **Proposition 2.6** of `arXiv:2207.05274` (Banach reflexivity form): for any `1 < p < ∞`,
`Complex.DiskHardySpace p` is a complete normed space whose canonical embedding into its bidual
is surjective. -/
theorem reflexive_banach_diskHardySpace {p : ℝ} [Fact (1 ≤ p)] (hp1 : 1 < p) :
    CompleteSpace (Complex.DiskHardySpace p) ∧
      Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ (Complex.DiskHardySpace p)) :=
  ⟨inferInstance, reflexive_diskHardySpace hp1⟩

end Reflexivity

/-! ### Proposition 2.7: Radial Limit Identities on $H^p(\mathbb{D})$ -/

section RadialLimits

variable (p : ℝ) [Fact (1 ≤ p)]

private lemma hp_pos' : (0 : ℝ) < p := lt_of_lt_of_le zero_lt_one Fact.out

/-- **Proposition 2.7(1)** of `arXiv:2207.05274`: for `1 ≤ p < ∞` and `f : DiskHardySpace p`,
the radial $L^p$ norms `(radialMean p f r) ^ (1 / p)` converge to `‖f‖` as `r → 1⁻`. -/
theorem tendsto_radialNorm_diskHardySpace (f : Complex.DiskHardySpace p) :
    Tendsto (fun r : ℝ ↦ (Complex.DiskHardySpace.radialMean p f r) ^ (1 / p))
      (𝓝[<] (1 : ℝ)) (nhds ‖f‖) := by
  have hp0 : (0 : ℝ) < p := hp_pos' p
  have hlim := ((Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ 1 / p)).tendsto
    (‖f‖ ^ p)).comp (Complex.DiskHardySpace.tendsto_radialMean f)
  simpa only [Function.comp_def, ← Real.rpow_mul (norm_nonneg f),
    mul_one_div_cancel hp0.ne', Real.rpow_one] using hlim

/-- **Proposition 2.7(2)** of `arXiv:2207.05274`: for `1 ≤ p < ∞` and `f : DiskHardySpace p`,
the radial $p$-th power means converge to the boundary $L^p$ integral as `r → 1⁻`. -/
theorem tendsto_radialIntegral_rpow_eq_boundaryLp (f : Complex.DiskHardySpace p) :
    Tendsto (fun r : ℝ ↦ Complex.DiskHardySpace.radialMean p f r) (𝓝[<] (1 : ℝ))
      (nhds (∫ θ, ‖(Complex.DiskHardySpace.boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ‖ ^ p
        ∂unitCircleMeasure)) := by
  have hp0 : (0 : ℝ) < p := hp_pos' p
  have hnorm_eq : ∫ θ, ‖(Complex.DiskHardySpace.boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ‖ ^ p
      ∂unitCircleMeasure = ‖f‖ ^ p := by
    let bv := Complex.DiskHardySpace.boundaryLp p f
    have hbv_norm : ‖bv‖ = ‖f‖ := LinearIsometry.norm_map _ f
    have hint : Integrable (fun θ : AddCircle (1 : ℝ) ↦ ‖bv θ‖ ^ p) unitCircleMeasure := by
      simpa [ENNReal.toReal_ofReal hp0.le] using
        (Lp.memLp bv).integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
    have hlin : ∫⁻ θ, ‖bv θ‖ₑ ^ p ∂unitCircleMeasure =
        ENNReal.ofReal (∫ θ, ‖bv θ‖ ^ p ∂unitCircleMeasure) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint
        (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
      exact lintegral_congr_ae (ae_of_all _ fun θ ↦ by
        dsimp only
        rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le])
    have hnonneg : 0 ≤ ∫ θ, ‖bv θ‖ ^ p ∂unitCircleMeasure :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    rw [← hbv_norm, Lp.norm_def,
      eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
        (Lp.aestronglyMeasurable bv),
      eLpNorm', ENNReal.toReal_ofReal hp0.le, hlin,
      ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hnonneg,
      ← Real.rpow_mul hnonneg, one_div_mul_cancel hp0.ne', Real.rpow_one]
  rw [hnorm_eq]
  exact Complex.DiskHardySpace.tendsto_radialMean f

/-- **Proposition 2.7(3)** of `arXiv:2207.05274`: for `1 ≤ p < ∞` and `f : DiskHardySpace p`,
the radial $L^p$ discrepancy `∫ θ, ‖f(r e^{2πiθ}) - f*(e^{2πiθ})‖^p dθ` converges to `0` as
`r → 1⁻`. -/
theorem tendsto_radialIntegral_sub_boundaryLp_eq_zero (f : Complex.DiskHardySpace p) :
    Tendsto (fun r : ℝ ↦ ∫ θ,
        ‖f ((r : ℂ) * circleChar θ) -
          (Complex.DiskHardySpace.boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ‖ ^ p
        ∂unitCircleMeasure)
      (𝓝[<] (1 : ℝ)) (nhds 0) := by
  have hp0 : (0 : ℝ) < p := hp_pos' p
  let uFn : ℝ → Lp ℂ (ENNReal.ofReal p) unitCircleMeasure := fun r ↦
    if hr : r ∈ Set.Ico (0 : ℝ) 1 then Complex.DiskHardySpace.radialSliceLp p r hr.1 hr.2 f else 0
  let bv := Complex.DiskHardySpace.boundaryLp p f
  have hnorm_tend : Tendsto (fun r : ℝ ↦ ‖uFn r - bv‖ ^ p) (𝓝[<] (1 : ℝ)) (nhds 0) := by
    have h0 : Tendsto (fun r : ℝ ↦ ‖uFn r - bv‖) (𝓝[<] (1 : ℝ)) (nhds 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp
        (Complex.DiskHardySpace.tendsto_radialSliceLp_boundaryLp p f)
    have hcomp := ((Real.continuous_rpow_const hp0.le).tendsto 0).comp h0
    simpa only [Function.comp_def, Real.zero_rpow hp0.ne'] using hcomp
  refine hnorm_tend.congr' ?_
  filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
  dsimp only [uFn]
  rw [dite_eq_left hr]
  let d := Complex.DiskHardySpace.radialSliceLp p r hr.1 hr.2 f - bv
  have hae : (d : AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure]
      fun θ ↦ f ((r : ℂ) * circleChar θ) - (bv : AddCircle (1 : ℝ) → ℂ) θ := by
    filter_upwards [Lp.coeFn_sub (Complex.DiskHardySpace.radialSliceLp p r hr.1 hr.2 f) bv,
      Complex.DiskHardySpace.radialSliceLp_ae_eq r hr.1 hr.2 f] with θ h1 h2
    rw [h1, Pi.sub_apply, h2]
  have hint : Integrable (fun θ : AddCircle (1 : ℝ) ↦ ‖d θ‖ ^ p) unitCircleMeasure := by
    simpa [ENNReal.toReal_ofReal hp0.le] using
      (Lp.memLp d).integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
  have hlin : ∫⁻ θ, ‖d θ‖ₑ ^ p ∂unitCircleMeasure =
      ENNReal.ofReal (∫ θ, ‖d θ‖ ^ p ∂unitCircleMeasure) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    exact lintegral_congr_ae (ae_of_all _ fun θ ↦ by
      dsimp only
      rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le])
  have hnonneg : 0 ≤ ∫ θ, ‖d θ‖ ^ p ∂unitCircleMeasure :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hnorm_d : ‖d‖ ^ p = ∫ θ, ‖d θ‖ ^ p ∂unitCircleMeasure := by
    rw [Lp.norm_def,
      eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
        (Lp.aestronglyMeasurable d),
      eLpNorm', ENNReal.toReal_ofReal hp0.le, hlin,
      ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hnonneg,
      ← Real.rpow_mul hnonneg, one_div_mul_cancel hp0.ne', Real.rpow_one]
  rw [hnorm_d]
  exact integral_congr_ae (hae.mono fun θ hθ ↦ by dsimp only; rw [hθ])

/-- Boundary integral formula for `‖f‖ ^ p` when `f : DiskHardySpace p` agrees on
`Metric.ball 0 1` with a function `g : ℂ → ℂ` continuous on `Metric.closedBall 0 1`
(used in Claim 2 of `arXiv:2207.05274`). -/
theorem norm_rpow_eq_integral_circle_of_continuousOn (f : Complex.DiskHardySpace p) {g : ℂ → ℂ}
    (hg_cont : ContinuousOn g (Metric.closedBall (0 : ℂ) 1))
    (hfg : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = g z) :
    ‖f‖ ^ p = ∫ θ, ‖g (circleChar θ)‖ ^ p ∂unitCircleMeasure := by
  have hp0 : (0 : ℝ) < p := hp_pos' p
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hg_cont
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hM 0 (mem_closedBall_self zero_le_one))
  have hlim : Tendsto (fun r : ℝ ↦ Complex.DiskHardySpace.radialMean p f r) (𝓝[<] (1 : ℝ))
      (nhds (∫ θ, ‖g (circleChar θ)‖ ^ p ∂unitCircleMeasure)) := by
    have hcongr : (fun r : ℝ ↦ Complex.DiskHardySpace.radialMean p f r) =ᶠ[𝓝[<] (1 : ℝ)]
        fun r : ℝ ↦ ∫ θ, ‖g ((r : ℂ) * circleChar θ)‖ ^ p ∂unitCircleMeasure := by
      filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
      simp only [Complex.DiskHardySpace.radialMean_def]
      congr 1; funext θ
      have hmem : (r : ℂ) * circleChar θ ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
          norm_circleChar, mul_one]
        exact hr.2
      rw [hfg _ hmem]
    refine (tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M ^ p)
      ?_ ?_ (integrable_const _) ?_).congr' hcongr.symm
    · filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
      have hsub : ∀ θ : AddCircle (1 : ℝ),
          (r : ℂ) * circleChar θ ∈ Metric.closedBall (0 : ℂ) 1 := by
        intro θ
        rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
          norm_circleChar, mul_one]
        exact hr.2.le
      exact ((hg_cont.comp_continuous (continuous_const.mul continuous_circleChar)
        hsub).norm.rpow_const fun _ ↦ Or.inr hp0.le).aestronglyMeasurable
    · filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
      refine Eventually.of_forall fun θ ↦ ?_
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
      have hmem : (r : ℂ) * circleChar θ ∈ Metric.closedBall (0 : ℂ) 1 := by
        rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
          norm_circleChar, mul_one]
        exact hr.2.le
      exact Real.rpow_le_rpow (norm_nonneg _) (hM _ hmem) hp0.le
    · refine Eventually.of_forall fun θ ↦ ?_
      have hcl : circleChar θ ∈ Metric.closedBall (0 : ℂ) 1 := by
        rw [mem_closedBall_zero_iff, norm_circleChar]
      have hmap_r : Tendsto (fun r : ℝ ↦ (r : ℂ) * circleChar θ) (𝓝[<] (1 : ℝ))
          (𝓝[Metric.closedBall (0 : ℂ) 1] circleChar θ) :=
        tendsto_nhdsWithin_iff.mpr
          ⟨by simpa using ((by fun_prop : Continuous fun r : ℝ ↦
              (r : ℂ) * circleChar θ).tendsto 1).mono_left nhdsWithin_le_nhds,
            by filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
               rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
                 norm_circleChar, mul_one]
               exact hr.2.le⟩
      exact ((Real.continuous_rpow_const hp0.le).tendsto _).comp
        ((continuous_norm.tendsto _).comp ((hg_cont _ hcl).tendsto.comp hmap_r))
  exact tendsto_nhds_unique (Complex.DiskHardySpace.tendsto_radialMean f) hlim

/-- Almost everywhere radial convergence of `f : Complex.DiskHardySpace p` to its pointwise
radial boundary limit `Complex.DiskHardySpace.radialLimit f` (`arXiv:2207.05274`, Section 2). -/
theorem ae_tendsto_radialLimit_diskHardySpace (f : Complex.DiskHardySpace p) :
    ∀ᵐ θ : AddCircle (1 : ℝ) ∂unitCircleMeasure,
      Tendsto (fun r : ℝ ↦ f ((r : ℂ) * circleChar θ)) (𝓝[<] (1 : ℝ))
        (𝓝 (Complex.DiskHardySpace.radialLimit f θ)) := by
  let _ : Fact (0 < p) := ⟨hp_pos' p⟩
  exact Complex.DiskHardySpace.ae_tendsto_radialLimit f

/-- Real-angle almost everywhere radial convergence of `f : Complex.DiskHardySpace p` as
`r → 1⁻` (`arXiv:2207.05274`, Section 2). -/
theorem ae_tendsto_radialLimit_real_diskHardySpace (f : Complex.DiskHardySpace p) :
    ∀ᵐ θ : ℝ ∂volume,
      Tendsto (fun r : ℝ ↦ f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))
        (𝓝[<] (1 : ℝ))
        (𝓝 (limUnder (𝓝[<] (1 : ℝ))
          (fun r : ℝ ↦ f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))))) := by
  let _ : Fact (0 < p) := ⟨hp_pos' p⟩
  exact Complex.DiskHardySpace.ae_tendsto_radialLimit_real f

/-- **Proposition 2.7(2)** of `arXiv:2207.05274` (pointwise radial-limit form): for `1 ≤ p < ∞`
and `f : Complex.DiskHardySpace p`, the radial $p$-th power means converge to the boundary $L^p$
integral of `Complex.DiskHardySpace.radialLimit f` as `r → 1⁻`. -/
theorem tendsto_radialIntegral_rpow_eq_radialLimit (f : Complex.DiskHardySpace p) :
    Tendsto (fun r : ℝ ↦ Complex.DiskHardySpace.radialMean p f r) (𝓝[<] (1 : ℝ))
      (nhds (∫ θ, ‖Complex.DiskHardySpace.radialLimit f θ‖ ^ p ∂unitCircleMeasure)) := by
  let _ : Fact (0 < p) := ⟨hp_pos' p⟩
  rw [← Complex.DiskHardySpace.norm_rpow_eq_integral_radialLimit f]
  exact Complex.DiskHardySpace.tendsto_radialMean f

/-- **Proposition 2.7(3)** of `arXiv:2207.05274` (pointwise radial-limit form): for `1 ≤ p < ∞`
and `f : Complex.DiskHardySpace p`, the radial $L^p$ discrepancy
`∫ θ, ‖f(r e^{2πiθ}) - radialLimit f θ‖^p dθ` converges to `0` as `r → 1⁻`. -/
theorem tendsto_radialIntegral_sub_radialLimit_eq_zero (f : Complex.DiskHardySpace p) :
    Tendsto (fun r : ℝ ↦
        ∫ θ, ‖f ((r : ℂ) * circleChar θ) - Complex.DiskHardySpace.radialLimit f θ‖ ^ p
          ∂unitCircleMeasure)
      (𝓝[<] (1 : ℝ)) (nhds 0) := by
  let _ : Fact (0 < p) := ⟨hp_pos' p⟩
  exact Complex.DiskHardySpace.tendsto_integral_radialLimit_sub_rpow f

/-- **Proposition 2.7(1)** of `arXiv:2207.05274` (real-angle interval-integral form): for
`1 ≤ p < ∞` and `f : Complex.DiskHardySpace p`,
`((2π)⁻¹ * ∫ θ in 0..2π, ‖f(r e^{iθ})‖^p dθ)^(1/p) → ‖f‖` as `r → 1⁻`. -/
theorem tendsto_intervalIntegral_radialNorm_diskHardySpace (f : Complex.DiskHardySpace p) :
    Tendsto
      (fun r : ℝ ↦ ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ p) ^ (1 / p))
      (𝓝[<] (1 : ℝ)) (nhds ‖f‖) := by
  exact (tendsto_radialNorm_diskHardySpace p f).congr fun r ↦ by
    rw [Complex.DiskHardySpace.radialMean_eq_intervalIntegral]

/-- **Proposition 2.7(2)** of `arXiv:2207.05274` (real-angle interval-integral form): for
`1 ≤ p < ∞` and `f : Complex.DiskHardySpace p`,
`∫ θ in 0..2π, ‖f(r e^{iθ})‖^p dθ → ∫ θ in 0..2π, ‖f(e^{iθ})‖^p dθ` as `r → 1⁻`. -/
theorem tendsto_intervalIntegral_rpow_eq_radialLimit (f : Complex.DiskHardySpace p) :
    Tendsto
      (fun r : ℝ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ p)
      (𝓝[<] (1 : ℝ))
      (nhds (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖limUnder (𝓝[<] (1 : ℝ))
          (fun r : ℝ ↦ f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))‖ ^ p)) := by
  let _ : Fact (0 < p) := ⟨hp_pos' p⟩
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  have hlhs : (fun r : ℝ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ‖f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ p) =
      fun r : ℝ ↦ (2 * Real.pi) * Complex.DiskHardySpace.radialMean p f r := by
    ext r
    rw [Complex.DiskHardySpace.radialMean_eq_intervalIntegral, mul_inv_cancel_left₀ hpi]
  have hrhs : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ‖limUnder (𝓝[<] (1 : ℝ))
        (fun r : ℝ ↦ f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))‖ ^ p =
      (2 * Real.pi) * ‖f‖ ^ p := by
    rw [Complex.DiskHardySpace.norm_rpow_eq_intervalIntegral_radialLimit f,
      mul_inv_cancel_left₀ hpi]
  rw [hlhs, hrhs]
  exact tendsto_const_nhds.mul (Complex.DiskHardySpace.tendsto_radialMean f)

/-- **Proposition 2.7(3)** of `arXiv:2207.05274` (real-angle interval-integral form): for
`1 ≤ p < ∞` and `f : Complex.DiskHardySpace p`,
`∫ θ in 0..2π, ‖f(r e^{iθ}) - f(e^{iθ})‖^p dθ → 0` as `r → 1⁻`. -/
theorem tendsto_intervalIntegral_sub_radialLimit_eq_zero (f : Complex.DiskHardySpace p) :
    Tendsto
      (fun r : ℝ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) -
          limUnder (𝓝[<] (1 : ℝ))
            (fun s : ℝ ↦ f ((s : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))‖ ^ p)
      (𝓝[<] (1 : ℝ)) (nhds 0) := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have heq :
      (fun r : ℝ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) -
          limUnder (𝓝[<] (1 : ℝ))
            (fun s : ℝ ↦ f ((s : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))‖ ^ p) =
      fun r : ℝ ↦ (2 * Real.pi) *
        ∫ θ, ‖f ((r : ℂ) * circleChar θ) - Complex.DiskHardySpace.radialLimit f θ‖ ^ p
          ∂unitCircleMeasure := by
    ext r
    rw [unitCircleMeasure_def, AddCircle.integral_haarAddCircle,
      ← AddCircle.intervalIntegral_preimage (T := (1 : ℝ)) 0, zero_add]
    simp only [inv_one, one_smul]
    have hcomp : ∀ t : ℝ,
        ‖f ((r : ℂ) * circleChar (t : AddCircle (1 : ℝ))) -
          Complex.DiskHardySpace.radialLimit f (t : AddCircle (1 : ℝ))‖ ^ p =
        ‖f ((r : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi * t : ℝ) : ℂ))) -
          limUnder (𝓝[<] (1 : ℝ))
            (fun s : ℝ ↦
              f ((s : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi * t : ℝ) : ℂ))))‖ ^ p :=
      fun t ↦ by
        have ht : (t : AddCircle (1 : ℝ)) =
            (((2 * Real.pi * t) / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)) := by
          rw [mul_div_cancel_left₀ _ Real.two_pi_pos.ne']
        rw [circleChar_coe_real,
          show 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) =
            Complex.I * ((2 * Real.pi * t : ℝ) : ℂ) by push_cast; ring,
          ht, Complex.DiskHardySpace.radialLimit_div_two_pi]
    simp_rw [hcomp]
    have hmul := intervalIntegral.integral_comp_mul_left
      (fun θ : ℝ ↦
        ‖f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) -
          limUnder (𝓝[<] (1 : ℝ))
            (fun s : ℝ ↦ f ((s : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))‖ ^ p)
      (a := (0 : ℝ)) (b := (1 : ℝ)) (c := 2 * Real.pi) Real.two_pi_pos.ne'
    simp only [mul_zero, mul_one, smul_eq_mul] at hmul
    rw [hmul, mul_inv_cancel_left₀ Real.two_pi_pos.ne']
  rw [heq]
  simpa only [mul_zero] using
    tendsto_const_nhds.mul (tendsto_radialIntegral_sub_radialLimit_eq_zero p f)

end RadialLimits

/-! ### Proposition 2.8: Polynomial Density and Separability of $H^p(\mathbb{D})$ -/

section DensityAndSeparability

variable (p : ℝ) [Fact (1 ≤ p)]

/-- **Proposition 2.8(1)** of `arXiv:2207.05274`: for every `1 ≤ p < ∞`, polynomials
(the complex linear span of analytic monomials) are dense in `Complex.DiskHardySpace p`. -/
theorem dense_polynomials_diskHardySpace :
    Dense ((Submodule.span ℂ (Set.range (Complex.DiskHardySpace.monomial p)) :
      Submodule ℂ (Complex.DiskHardySpace p)) : Set (Complex.DiskHardySpace p)) :=
  Complex.DiskHardySpace.dense_span_monomial p

/-- **Proposition 2.8(2)** of `arXiv:2207.05274`: for every `1 ≤ p < ∞`,
`Complex.DiskHardySpace p` is a separable topological space. -/
theorem separableSpace_diskHardySpace :
    TopologicalSpace.SeparableSpace (Complex.DiskHardySpace p) := by
  let evalList : List (ℚ × ℚ × ℕ) → Complex.DiskHardySpace p := fun l ↦
    (l.map fun t ↦
      ((t.1 : ℂ) + (t.2.1 : ℂ) * Complex.I) • Complex.DiskHardySpace.monomial p t.2.2).sum
  refine ⟨Set.range evalList, Set.countable_range evalList, ?_⟩
  have hsub : ((Submodule.span ℂ (Set.range (Complex.DiskHardySpace.monomial p)) :
      Submodule ℂ (Complex.DiskHardySpace p)) : Set (Complex.DiskHardySpace p)) ⊆
      closure (Set.range evalList) := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
        rcases hx with ⟨n, rfl⟩
        refine subset_closure ⟨[(1, 0, n)], ?_⟩
        simp [evalList]
    | zero =>
        refine subset_closure ⟨[], ?_⟩
        simp [evalList]
    | add u v _ _ hu hv =>
        rw [Metric.mem_closure_iff] at hu hv ⊢
        intro ε hε
        obtain ⟨_, ⟨lu, rfl⟩, hdu⟩ := hu (ε / 2) (half_pos hε)
        obtain ⟨_, ⟨lv, rfl⟩, hdv⟩ := hv (ε / 2) (half_pos hε)
        refine ⟨evalList (lu ++ lv), ⟨lu ++ lv, rfl⟩, ?_⟩
        have happ : evalList (lu ++ lv) = evalList lu + evalList lv := by
          simp [evalList]
        rw [happ]
        rw [dist_eq_norm] at hdu hdv ⊢
        calc ‖(u + v) - (evalList lu + evalList lv)‖
            = ‖(u - evalList lu) + (v - evalList lv)‖ := by congr 1; abel
          _ ≤ ‖u - evalList lu‖ + ‖v - evalList lv‖ := norm_add_le _ _
          _ < ε / 2 + ε / 2 := add_lt_add hdu hdv
          _ = ε := add_halves ε
    | smul c u _ hu =>
        rw [Metric.mem_closure_iff] at hu ⊢
        intro ε hε
        have hM : 0 < ‖u‖ + 1 := by positivity
        have hδ : 0 < min (ε / (4 * (‖u‖ + 1))) 1 :=
          lt_min (div_pos hε (by positivity)) zero_lt_one
        obtain ⟨q₁, hq₁⟩ := Rat.denseRange_cast.exists_dist_lt c.re hδ
        obtain ⟨q₂, hq₂⟩ := Rat.denseRange_cast.exists_dist_lt c.im hδ
        let q : ℂ := (q₁ : ℂ) + (q₂ : ℂ) * Complex.I
        have hre : |c.re - (q₁ : ℝ)| < ε / (4 * (‖u‖ + 1)) := by
          rw [← Real.dist_eq]; exact hq₁.trans_le (min_le_left _ _)
        have him : |c.im - (q₂ : ℝ)| < ε / (4 * (‖u‖ + 1)) := by
          rw [← Real.dist_eq]; exact hq₂.trans_le (min_le_left _ _)
        have hre1 : |c.re - (q₁ : ℝ)| < 1 := by
          rw [← Real.dist_eq]; exact hq₁.trans_le (min_le_right _ _)
        have him1 : |c.im - (q₂ : ℝ)| < 1 := by
          rw [← Real.dist_eq]; exact hq₂.trans_le (min_le_right _ _)
        have hcq_tri : ‖c - q‖ ≤ |c.re - (q₁ : ℝ)| + |c.im - (q₂ : ℝ)| := by
          have hsub_eq : c - q =
              ((c.re - (q₁ : ℝ) : ℝ) : ℂ) + ((c.im - (q₂ : ℝ) : ℝ) : ℂ) * Complex.I := by
            apply Complex.ext <;> simp [q]
          calc ‖c - q‖
              ≤ ‖((c.re - (q₁ : ℝ) : ℝ) : ℂ)‖ +
                  ‖((c.im - (q₂ : ℝ) : ℝ) : ℂ) * Complex.I‖ := by
                  rw [hsub_eq]; exact norm_add_le _ _
            _ = |c.re - (q₁ : ℝ)| + |c.im - (q₂ : ℝ)| := by
                  rw [norm_mul, Complex.norm_I, mul_one,
                    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
        have hcq : ‖c - q‖ < ε / (2 * (‖u‖ + 1)) := by
          calc ‖c - q‖ ≤ |c.re - (q₁ : ℝ)| + |c.im - (q₂ : ℝ)| := hcq_tri
            _ < ε / (4 * (‖u‖ + 1)) + ε / (4 * (‖u‖ + 1)) := add_lt_add hre him
            _ = ε / (2 * (‖u‖ + 1)) := by field_simp [hM.ne']; norm_num
        have hq_bound : ‖q‖ ≤ ‖c‖ + 2 := by
          have h2 : ‖q - c‖ ≤ 2 := by
            rw [norm_sub_rev]
            linarith
          calc ‖q‖ = ‖c + (q - c)‖ := by abel_nf
            _ ≤ ‖c‖ + ‖q - c‖ := norm_add_le _ _
            _ ≤ ‖c‖ + 2 := add_le_add_right h2 _
        have hC : 0 < ‖c‖ + 2 := by positivity
        let mkLq : List (ℚ × ℚ × ℕ) → List (ℚ × ℚ × ℕ) := fun l ↦
          l.map fun t ↦ (q₁ * t.1 - q₂ * t.2.1, q₁ * t.2.1 + q₂ * t.1, t.2.2)
        have hq_smul : ∀ l : List (ℚ × ℚ × ℕ), evalList (mkLq l) = q • evalList l := by
          intro l
          dsimp only [evalList, mkLq, q]
          rw [List.map_map]
          induction l with
          | nil => simp
          | cons hd tl ih =>
              simp only [List.map_cons, List.sum_cons, smul_add]
              rw [ih]
              congr 1
              rw [smul_smul]
              refine congrArg (· • DiskHardySpace.monomial p hd.2.2) ?_
              push_cast
              ring_nf
              rw [Complex.I_sq]
              ring
        obtain ⟨_, ⟨lu, rfl⟩, hdu⟩ := hu (ε / (2 * (‖c‖ + 2))) (div_pos hε (by positivity))
        refine ⟨evalList (mkLq lu), ⟨mkLq lu, rfl⟩, ?_⟩
        rw [hq_smul lu]
        rw [dist_eq_norm] at hdu ⊢
        calc ‖c • u - q • evalList lu‖
            = ‖(c - q) • u + q • (u - evalList lu)‖ := by
                congr 1; rw [sub_smul, smul_sub]; abel
          _ ≤ ‖(c - q) • u‖ + ‖q • (u - evalList lu)‖ := norm_add_le _ _
          _ = ‖c - q‖ * ‖u‖ + ‖q‖ * ‖u - evalList lu‖ := by
                rw [norm_smul, norm_smul]
          _ < (ε / (2 * (‖u‖ + 1))) * (‖u‖ + 1) + (‖c‖ + 2) * (ε / (2 * (‖c‖ + 2))) := by
                refine add_lt_add_of_le_of_lt ?_ ?_
                · exact mul_le_mul hcq.le (by linarith) (norm_nonneg u)
                    (div_nonneg hε.le (by positivity))
                · exact (mul_le_mul_of_nonneg_right hq_bound (norm_nonneg _)).trans_lt
                    (mul_lt_mul_of_pos_left hdu hC)
          _ = ε := by
                rw [show (ε / (2 * (‖u‖ + 1))) * (‖u‖ + 1) = ε / 2 by field_simp [hM.ne'],
                  show (‖c‖ + 2) * (ε / (2 * (‖c‖ + 2))) = ε / 2 by field_simp [hC.ne']]
                ring
  have hcl := closure_mono hsub
  rw [closure_closure, (dense_polynomials_diskHardySpace p).closure_eq, Set.univ_subset_iff] at hcl
  exact fun f ↦ hcl ▸ Set.mem_univ f

end DensityAndSeparability

/-! ### Proposition 2.9: Taylor Coefficients of $H^p(\mathbb{D})$ ($1 \le p \le 2$) in $\ell^q$ -/

section TaylorHausdorffYoung

/-- **Proposition 2.9** of `arXiv:2207.05274`: for `1 ≤ p ≤ 2` and `f : Complex.DiskHardySpace p`,
the Taylor coefficient sequence `(taylorCoeffCLM p n f)_{n ≥ 0}` belongs to `ℓ^q`, where
`1 / p + 1 / q = 1` (`q = (ENNReal.ofReal p).conjExponent`). -/
theorem memℓp_taylorCoeff_diskHardySpace {p : ℝ} [Fact (1 ≤ p)] (hp2 : p ≤ 2)
    (f : Complex.DiskHardySpace p) :
    Memℓp (fun n : ℕ ↦ Complex.DiskHardySpace.taylorCoeffCLM p n f)
      (ENNReal.ofReal p).conjExponent := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hhy : Memℓp (fourierCoeff (T := 1)
      (Complex.DiskHardySpace.boundaryLp p f : AddCircle (1 : ℝ) → ℂ))
      (ENNReal.ofReal p).conjExponent :=
    AddCircle.memℓp_fourierCoeff_lp Fact.out hp2 (Complex.DiskHardySpace.boundaryLp p f)
  have hcomp : ∀ n : ℕ, Complex.DiskHardySpace.taylorCoeffCLM p n f =
      fourierCoeff (T := 1)
        (Complex.DiskHardySpace.boundaryLp p f : AddCircle (1 : ℝ) → ℂ) (n : ℤ) :=
    fun n ↦ (Complex.DiskHardySpace.fourierCoeff_boundaryLp_nat p n f).symm
  simp_rw [hcomp]
  set q := (ENNReal.ofReal p).conjExponent
  rcases eq_or_ne q ∞ with hq_top | hq_ne_top
  · rw [hq_top] at hhy ⊢
    obtain ⟨C, hC⟩ := hhy.bddAbove
    refine memℓp_infty ⟨C, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact hC ⟨(n : ℤ), rfl⟩
  · have hq_pos : 0 < q.toReal :=
      ENNReal.toReal_pos (zero_lt_one.trans_le le_self_add).ne' hq_ne_top
    rw [memℓp_gen_iff hq_pos]
    exact (hhy.summable hq_pos).comp_injective fun _ _ h ↦ Int.ofNat.inj h

end TaylorHausdorffYoung

end Papers.arxiv_2207_05274
