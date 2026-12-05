module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomás Godoy, Pablo Rocha, "A decay estimate
   for the Fourier transform of certain singular measures in $\mathbb{R}^{4}$ and applications",
   arXiv:2204.11347, https://arxiv.org/abs/2204.11347. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_11347.Defs

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Function.Lp.Duality

/-!
# Necessary Restriction Condition and Tomas–Stein $TT^*$ Reduction (Section 4)

This module formalizes the first two results of Section 4 of Godoy and Rocha
(`arXiv:2204.11347`), together with shared rectangular bump (`rectBumpSchwartz`), anisotropic
dilation volume (`volume_anisoDil_image`), and Fourier-measure regularity helpers used in later
Section 4 modules:
- Lemma `\ref{Knapp}` (`knapp_necessary_condition`): Knapp homogeneity necessary condition for
  $L^p(\mathbb{R}^4) \to L^q(\Sigma, d\mu)$ Fourier restriction;
- Lemma `\ref{muhat conv estim}` (`hasRestrictionBound_two_of_fourierMeasure_conv`): Tomas–Stein
  $TT^*$ reduction from $L^p(\mathbb{R}^4) \to L^{p'}(\mathbb{R}^4)$ convolution by
  $\widehat{\mu}$ to $L^p(\mathbb{R}^4) \to L^2(\Sigma, d\mu)$ restriction.

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2204_11347

open MeasureTheory Set Filter Complex
open scoped Convolution ENNReal NNReal Topology InnerProductSpace SchwartzMap Real FourierTransform
open scoped ContDiff

/-! ### Exponent, continuity, and Fourier helpers -/

private lemma norm_le_sum_abs_R4 (x : R4) : ‖x‖ ≤ |x 0| + |x 1| + |x 2| + |x 3| := by
  have hsq : ‖x‖ ^ 2 ≤ (|x 0| + |x 1| + |x 2| + |x 3|) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [Real.norm_eq_abs]
    nlinarith [abs_nonneg (x 0), abs_nonneg (x 1), abs_nonneg (x 2), abs_nonneg (x 3)]
  nlinarith [norm_nonneg x, abs_nonneg (x 0), abs_nonneg (x 1), abs_nonneg (x 2), abs_nonneg (x 3)]

private lemma le_of_rpow_le_rpow_small {c₀ C A B : ℝ} (hc₀ : 0 < c₀)
    (h : ∀ ε : ℝ, 0 < ε → ε < 1 → c₀ * ε ^ A ≤ C * ε ^ B) : B ≤ A := by
  by_contra hlt
  push Not at hlt
  have hd : 0 < B - A := sub_pos.mpr hlt
  have htend : Tendsto (fun n : ℕ ↦ Real.exp (Real.log 2 * (((n : ℝ) + 1) * (B - A))))
      atTop atTop :=
    Real.tendsto_exp_atTop.comp
      (((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const hd
        ).const_mul_atTop (Real.log_pos (by norm_num)))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend.eventually_gt_atTop (C / c₀ + 1))
  let ε : ℝ := (1 / 2 : ℝ) ^ (N + 1)
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hε_lt : ε < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero N)
  have h1 : c₀ * ε ^ A ≤ C * ε ^ B := h ε hε_pos hε_lt
  have hdiv : ε ^ (A - B) ≤ C / c₀ := by
    rw [Real.rpow_sub hε_pos, div_le_div_iff₀ (Real.rpow_pos_of_pos hε_pos B) hc₀]
    linarith
  have hpow2 : ε ^ (A - B) = Real.exp (Real.log 2 * (((N : ℝ) + 1) * (B - A))) := by
    dsimp only [ε]
    rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by positivity),
      ← Real.rpow_mul (by positivity), Real.rpow_def_of_pos two_pos, Nat.cast_add, Nat.cast_one]
    congr 1; ring
  linarith [hN N le_rfl]

theorem eLpNorm_indicator_one_eq_R4 {μ : Measure R4} {S : Set R4} (hS : MeasurableSet S)
    (hμS : 0 < μ S) {q : ℝ≥0∞} (hq1 : 1 ≤ q) :
    eLpNorm (S.indicator (fun _ ↦ (1 : ℂ))) q μ = (μ S) ^ (q⁻¹).toReal := by
  by_cases hq_top : q = (∞ : ℝ≥0∞)
  · subst hq_top
    simp only [ENNReal.inv_top, ENNReal.toReal_zero, ENNReal.rpow_zero]
    rw [eLpNorm_exponent_top (aestronglyMeasurable_const.indicator hS)]
    refine le_antisymm (eLpNormEssSup_le_of_ae_eNorm_bound (Filter.Eventually.of_forall fun x ↦ by
      by_cases hx : x ∈ S <;> simp [hx])) ?_
    have hne : μ.restrict S ≠ 0 := fun h0 ↦ hμS.ne' (by
      simpa [Measure.restrict_apply_univ] using congrArg (fun m : Measure R4 ↦ m univ) h0)
    have : NeBot (ae (μ.restrict S)) := ae_neBot.mpr hne
    have hmem : ∀ᵐ x ∂μ.restrict S, 1 ≤ ‖S.indicator (fun _ ↦ (1 : ℂ)) x‖ₑ := by
      rw [ae_restrict_iff' hS]
      exact Filter.Eventually.of_forall fun x hx ↦ by simp [hx]
    obtain ⟨x, hx1, hx2⟩ :=
      (hmem.and (ae_le_eLpNormEssSup (f := S.indicator (fun _ ↦ (1 : ℂ))).filter_mono
        ae_restrict_le)).exists
    exact hx1.trans hx2
  · rw [eLpNorm_indicator_const hS.nullMeasurableSet (zero_lt_one.trans_le hq1).ne' hq_top,
      eNorm_one, one_mul, one_div, ENNReal.toReal_inv]

theorem eLpNorm_ge_of_ae_on_set_R4 {μ : Measure R4} {g : R4 → ℂ} {S : Set R4}
    {q : ℝ≥0∞} (hq1 : 1 ≤ q) (hS : MeasurableSet S) (hμS : 0 < μ S)
    {c : ℝ} (hc : 0 ≤ c) (hbd : ∀ᵐ x ∂μ.restrict S, c ≤ ‖g x‖) :
    ENNReal.ofReal c * (μ S) ^ (q⁻¹).toReal ≤ eLpNorm g q μ := by
  have hind_smul : S.indicator (fun _ ↦ (c : ℂ)) = (c : ℂ) • S.indicator (fun _ ↦ (1 : ℂ)) := by
    ext x; by_cases hx : x ∈ S <;> simp [hx]
  have h1 : ENNReal.ofReal c * (μ S) ^ (q⁻¹).toReal =
      eLpNorm (S.indicator (fun _ ↦ (c : ℂ))) q μ := by
    rw [hind_smul, eLpNorm_const_smul, eLpNorm_indicator_one_eq_R4 hS hμS hq1, ← ofReal_norm,
      Complex.norm_real, Real.norm_of_nonneg hc]
  rw [h1, eLpNorm_indicator_eq_eLpNorm_restrict hS.nullMeasurableSet]
  refine (eLpNorm_mono_ae aestronglyMeasurable_const ?_).trans
    (MeasureTheory.eLpNorm_restrict_le _ _ _ _)
  filter_upwards [hbd] with x hx
  rwa [Complex.norm_real, Real.norm_of_nonneg hc]

theorem continuous_fourierUnnorm_of_integrable {f : R4 → ℂ} (hf : Integrable f volume) :
    Continuous (fourierUnnorm f) := by
  have heq : fourierUnnorm f = fun ξ : R4 ↦ 𝓕 f (((2 * π : ℝ)⁻¹) • ξ) := by
    ext ξ
    rw [fourierUnnorm_apply, Real.fourier_eq]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have h2pi : (2 * π : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    rw [Circle.smul_def, Real.fourierChar_apply, inner_smul_right, smul_eq_mul,
      show 2 * π * -((2 * π)⁻¹ * ⟪x, ξ⟫_ℝ) = -⟪x, ξ⟫_ℝ by field_simp [h2pi],
      Complex.ofReal_neg, neg_mul]
  rw [heq]
  exact hf.continuous_fourier.comp (continuous_const_smul _)

theorem continuous_fourierMeasureUnnorm {ν : Measure R4} [IsFiniteMeasure ν] :
    Continuous (fourierMeasureUnnorm ν) := by
  rw [continuous_iff_seqContinuous]
  intro u x₀ hu
  change Tendsto (fun n ↦ fourierMeasureUnnorm ν (u n)) atTop (𝓝 (fourierMeasureUnnorm ν x₀))
  simp_rw [fourierMeasureUnnorm_apply]
  refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ : R4 ↦ (1 : ℝ))
    (fun n ↦ (Complex.continuous_exp.comp
      (((Complex.continuous_ofReal.comp
        (continuous_id.inner continuous_const)).mul continuous_const).neg)).aestronglyMeasurable)
    (integrable_const 1)
    (fun _ ↦ Filter.Eventually.of_forall fun _ ↦ by rw [Complex.norm_exp]; simp)
    (Filter.Eventually.of_forall fun ξ ↦ ?_)
  exact ((Complex.continuous_exp.comp
    (((Complex.continuous_ofReal.comp
      (continuous_const.inner continuous_id)).mul continuous_const).neg)).tendsto x₀).comp hu

theorem norm_fourierMeasureUnnorm_le {ν : Measure R4} [IsFiniteMeasure ν] (ξ : R4) :
    ‖fourierMeasureUnnorm ν ξ‖ ≤ ν.real univ := by
  rw [fourierMeasureUnnorm_apply]
  calc ‖∫ x : R4, Complex.exp (-((⟪x, ξ⟫_ℝ : ℂ) * Complex.I)) ∂ν‖
      ≤ ∫ _ : R4, (1 : ℝ) ∂ν :=
        MeasureTheory.norm_integral_le_of_norm_le (integrable_const 1)
          (Filter.Eventually.of_forall fun _ ↦ by simp [Complex.norm_exp])
    _ = ν.real univ := by simp

private lemma fourierUnnorm_mul_convolution {g f : R4 → ℂ} (hg : Integrable g volume)
    (hf : Integrable f volume) (ξ : R4) :
    fourierUnnorm (g ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] f) ξ =
      fourierUnnorm g ξ * fourierUnnorm f ξ := by
  have heq : ∀ h : R4 → ℂ, fourierUnnorm h ξ = 𝓕 h (((2 * π : ℝ)⁻¹) • ξ) := fun h ↦ by
    rw [fourierUnnorm_apply, Real.fourier_eq]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have h2pi : (2 * π : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    rw [Circle.smul_def, Real.fourierChar_apply, inner_smul_right, smul_eq_mul,
      show 2 * π * -((2 * π)⁻¹ * ⟪x, ξ⟫_ℝ) = -⟪x, ξ⟫_ℝ by field_simp [h2pi],
      Complex.ofReal_neg, neg_mul]
  rw [heq, heq, heq]
  exact Real.fourier_mul_convolution_eq hg hf (((2 * π : ℝ)⁻¹) • ξ)

/-! ### Smooth compactly supported mollifiers and bump test functions on $\mathbb{R}^4$ -/

private noncomputable def mollifyKernel (n : ℕ) : ContDiffBump (0 : R4) :=
  ⟨1 / (2 * ((n : ℝ) + 1)), 1 / ((n : ℝ) + 1), by positivity, by
    rw [div_lt_div_iff_of_pos_left zero_lt_one (by positivity) (by positivity)]
    linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]⟩

private noncomputable def mollifiedSchwartz {f : R4 → ℂ} (hf_int : Integrable f volume)
    (hf_cs : HasCompactSupport f) (n : ℕ) : 𝓢(R4, ℂ) :=
  let ρ : R4 → ℂ := fun y ↦ ((mollifyKernel n).normed volume y : ℂ)
  have hρ_cs : HasCompactSupport ρ :=
    (mollifyKernel n).hasCompactSupport_normed.comp_left Complex.ofReal_zero
  have hρ_cd : ContDiff ℝ (⊤ : ℕ∞) ρ :=
    Complex.ofRealCLM.contDiff.comp (mollifyKernel n).contDiff_normed
  have hconv_cs : HasCompactSupport (ρ ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] f) :=
    hρ_cs.convolution (ContinuousLinearMap.mul ℂ ℂ) hf_cs
  have hconv_cd : ContDiff ℝ (⊤ : ℕ∞) (ρ ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] f) := by
    have heq : (ρ ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] f) =
        (ρ ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] f) := rfl
    rw [heq]
    exact hρ_cs.contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℂ) hρ_cd
      hf_int.locallyIntegrable
  hconv_cs.toSchwartzMap hconv_cd

private lemma mollifiedSchwartz_apply {f : R4 → ℂ} (hf_int : Integrable f volume)
    (hf_cs : HasCompactSupport f) (n : ℕ) (x : R4) :
    mollifiedSchwartz hf_int hf_cs n x =
      ((fun y : R4 ↦ ((mollifyKernel n).normed volume y : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ,
        volume] f) x := rfl

private lemma eLpNorm_mollifiedSchwartz_le {f : R4 → ℂ} (hf_int : Integrable f volume)
    (hf_cs : HasCompactSupport f) {p : ℝ≥0∞} (hp : 1 ≤ p) (n : ℕ) :
    eLpNorm (fun x ↦ mollifiedSchwartz hf_int hf_cs n x) p volume ≤ eLpNorm f p volume := by
  simp_rw [mollifiedSchwartz_apply]
  let ρ : R4 → ℂ := fun y ↦ ((mollifyKernel n).normed volume y : ℂ)
  have hρ_int : Integrable ρ volume :=
    Complex.ofRealCLM.integrable_comp
      ((mollifyKernel n).integrable_normed (μ := (volume : Measure R4)))
  have hconv := MeasureTheory.eLpNorm_convolution_le (ContinuousLinearMap.mul ℂ ℂ)
    hρ_int.aestronglyMeasurable hf_int.aestronglyMeasurable hp
  have hmul_norm : ‖ContinuousLinearMap.mul ℂ ℂ‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_one.mpr (ContinuousLinearMap.opNorm_mul_le (𝕜 := ℂ) (R := ℂ))
  have hρ_one : eLpNorm ρ 1 volume = 1 := by
    rw [eLpNorm_one_eq_lintegral_eNorm hρ_int.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hρ_int]
    have heq : ∫ y : R4, ‖ρ y‖ = ∫ y : R4, (mollifyKernel n).normed volume y := by
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      simp only [ρ, Complex.norm_real, Real.norm_of_nonneg (ContDiffBump.nonneg_normed _ _)]
    rw [heq, (mollifyKernel n).integral_normed (μ := (volume : Measure R4)), ENNReal.ofReal_one]
  refine hconv.trans ?_
  have h1 : ‖ContinuousLinearMap.mul ℂ ℂ‖ₑ * eLpNorm ρ 1 volume ≤ 1 := by
    simp [hρ_one]
  calc ‖ContinuousLinearMap.mul ℂ ℂ‖ₑ * eLpNorm ρ 1 volume * eLpNorm f p volume
      ≤ 1 * eLpNorm f p volume := by gcongr
    _ = eLpNorm f p volume := one_mul _

private lemma tendsto_fourierUnnorm_mollifiedSchwartz {f : R4 → ℂ} (hf_int : Integrable f volume)
    (hf_cs : HasCompactSupport f) (ξ : R4) :
    Tendsto (fun n ↦ fourierUnnorm (fun x ↦ mollifiedSchwartz hf_int hf_cs n x) ξ)
      atTop (𝓝 (fourierUnnorm f ξ)) := by
  have hker : Tendsto (fun n ↦
      fourierUnnorm (fun y : R4 ↦ ((mollifyKernel n).normed volume y : ℂ)) ξ) atTop (𝓝 1) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hcont : ContinuousAt (fun y : R4 ↦ Complex.exp (-((⟪y, ξ⟫_ℝ : ℂ) * Complex.I))) 0 :=
      Continuous.continuousAt (by fun_prop)
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (half_pos hε)
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
    rw [Filter.eventually_atTop]
    refine ⟨N, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hrOut : (mollifyKernel n).rOut < δ := by
      dsimp only [mollifyKernel]
      rw [div_lt_iff₀ hn_pos]
      have h1 : 1 < δ * (N : ℝ) := (div_lt_iff₀' hδ).mp hN
      have h2 : (N : ℝ) < (n : ℝ) + 1 := by
        have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        linarith
      nlinarith
    have hint_kern_real : Integrable ((mollifyKernel n).normed volume) (volume : Measure R4) :=
      (mollifyKernel n).integrable_normed
    have hint_one : ∫ y : R4, ((mollifyKernel n).normed volume y : ℂ) = 1 := by
      have h := Complex.ofRealCLM.integral_comp_comm hint_kern_real
      simpa [(mollifyKernel n).integral_normed (μ := (volume : Measure R4))] using h
    have hint_kern : Integrable (fun y : R4 ↦ ((mollifyKernel n).normed volume y : ℂ)) volume :=
      Complex.ofRealCLM.integrable_comp hint_kern_real
    have hphase_meas : AEStronglyMeasurable
        (fun y : R4 ↦ Complex.exp (-((⟪y, ξ⟫_ℝ : ℂ) * Complex.I))) volume :=
      (Complex.continuous_exp.comp
        (((Complex.continuous_ofReal.comp
          (continuous_id.inner continuous_const)).mul continuous_const).neg)).aestronglyMeasurable
    have hint_prod : Integrable (fun y : R4 ↦
        Complex.exp (-((⟪y, ξ⟫_ℝ : ℂ) * Complex.I)) *
          ((mollifyKernel n).normed volume y : ℂ)) volume :=
      hint_kern.norm.mono' (hphase_meas.mul hint_kern.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun y ↦ by simp [Complex.norm_exp])
    rw [dist_eq_norm, fourierUnnorm_apply, ← hint_one, ← MeasureTheory.integral_sub hint_prod
      hint_kern]
    have hsub_eq : (fun y : R4 ↦ Complex.exp (-((⟪y, ξ⟫_ℝ : ℂ) * Complex.I)) *
        ((mollifyKernel n).normed volume y : ℂ) - ((mollifyKernel n).normed volume y : ℂ)) =
        fun y : R4 ↦ (Complex.exp (-((⟪y, ξ⟫_ℝ : ℂ) * Complex.I)) - 1) *
          ((mollifyKernel n).normed volume y : ℂ) := by
      ext y; ring
    rw [hsub_eq]
    have hnorm_le : ‖∫ y : R4, (Complex.exp (-((⟪y, ξ⟫_ℝ : ℂ) * Complex.I)) - 1) *
        ((mollifyKernel n).normed volume y : ℂ)‖ ≤
        ∫ y : R4, (ε / 2) * (mollifyKernel n).normed volume y := by
      refine MeasureTheory.norm_integral_le_of_norm_le
        (hint_kern_real.const_mul _) (Filter.Eventually.of_forall fun y ↦ ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ContDiffBump.nonneg_normed _ _)]
      by_cases hy : y ∈ Function.support ((mollifyKernel n).normed volume)
      · rw [(mollifyKernel n).support_normed_eq, Metric.mem_ball, dist_zero_right] at hy
        have hdist : dist y 0 < δ := by simpa [dist_zero_right] using lt_trans hy hrOut
        have hclose := hball hdist
        simp only [dist_eq_norm, inner_zero_left, Complex.ofReal_zero, zero_mul, neg_zero,
          Complex.exp_zero] at hclose
        exact mul_le_mul_of_nonneg_right hclose.le (ContDiffBump.nonneg_normed _ _)
      · rw [Function.notMem_support] at hy
        simp [hy]
    rw [MeasureTheory.integral_const_mul,
      (mollifyKernel n).integral_normed (μ := (volume : Measure R4)), mul_one] at hnorm_le
    linarith
  have heq : (fun n ↦ fourierUnnorm (fun x ↦ mollifiedSchwartz hf_int hf_cs n x) ξ) =
      fun n ↦ fourierUnnorm (fun y : R4 ↦ ((mollifyKernel n).normed volume y : ℂ)) ξ *
        fourierUnnorm f ξ := by
    ext n
    simp_rw [mollifiedSchwartz_apply]
    exact fourierUnnorm_mul_convolution
      (Complex.ofRealCLM.integrable_comp
        ((mollifyKernel n).integrable_normed (μ := (volume : Measure R4)))) hf_int ξ
  rw [heq]
  simpa using hker.mul_const (fourierUnnorm f ξ)

private lemma eLpNorm_fourierUnnorm_le_of_hasRestrictionBound
    {φ : R2 → R2} {U : Set R2} {p q : ℝ≥0∞} {C : ℝ}
    (hR : ∀ f : 𝓢(R4, ℂ),
      eLpNorm (fourierUnnorm (fun x ↦ f x)) q (singularMeasureU φ U) ≤
        ENNReal.ofReal C * eLpNorm (fun x ↦ f x) p volume)
    (hp : 1 ≤ p) {f : R4 → ℂ} (hf_int : Integrable f volume) (hf_cs : HasCompactSupport f) :
    eLpNorm (fourierUnnorm f) q (singularMeasureU φ U) ≤
      ENNReal.ofReal C * eLpNorm f p volume := by
  let ψ : ℕ → 𝓢(R4, ℂ) := mollifiedSchwartz hf_int hf_cs
  have hft_tend : ∀ ξ : R4,
      Tendsto (fun n ↦ fourierUnnorm (fun x ↦ ψ n x) ξ) atTop (𝓝 (fourierUnnorm f ξ)) :=
    tendsto_fourierUnnorm_mollifiedSchwartz hf_int hf_cs
  have hmeas_n : ∀ n, AEStronglyMeasurable (fourierUnnorm (fun x ↦ ψ n x)) (singularMeasureU φ U) :=
    fun n ↦ (continuous_fourierUnnorm_of_integrable (ψ n).integrable).aestronglyMeasurable
  have hmeas_f : AEStronglyMeasurable (fourierUnnorm f) (singularMeasureU φ U) :=
    (continuous_fourierUnnorm_of_integrable hf_int).aestronglyMeasurable
  have hfatou := MeasureTheory.Lp.eLpNorm_lim_le_liminf_eLpNorm (μ := singularMeasureU φ U)
    (p := q) hmeas_n (fourierUnnorm f) hmeas_f (Filter.Eventually.of_forall hft_tend)
  refine hfatou.trans (liminf_le_of_le ⟨0, Filter.Eventually.of_forall fun _ ↦ bot_le⟩
    fun b hb ↦ ?_)
  obtain ⟨n, hn⟩ := hb.exists
  refine hn.trans ((hR (ψ n)).trans ?_)
  exact mul_le_mul_of_nonneg_left (eLpNorm_mollifiedSchwartz_le hf_int hf_cs hp n) zero_le

private noncomputable def stdBump1D : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩

/-- Smooth rectangular bump function on $\mathbb{R}^4$ equal to $1$ on $\prod_i [-L_i, L_i]$
and supported in $\prod_i [-2L_i, 2L_i]$. -/
noncomputable def rectBump (L : Fin 4 → ℝ) (x : R4) : ℂ :=
  ((∏ i : Fin 4, stdBump1D (x i / L i) : ℝ) : ℂ)

theorem rectBump_nonneg_re (L : Fin 4 → ℝ) (x : R4) : 0 ≤ (rectBump L x).re := by
  simp only [rectBump, Complex.ofReal_re]
  exact Finset.prod_nonneg fun _ _ ↦ stdBump1D.nonneg

theorem rectBump_im (L : Fin 4 → ℝ) (x : R4) : (rectBump L x).im = 0 := by
  rw [rectBump, Complex.ofReal_im]

theorem rectBump_le_one (L : Fin 4 → ℝ) (x : R4) : (rectBump L x).re ≤ 1 := by
  simp only [rectBump, Complex.ofReal_re]
  exact Finset.prod_le_one₀ (fun _ _ ↦ stdBump1D.nonneg) (fun _ _ ↦ stdBump1D.le_one)

theorem rectBump_eq_one_of_abs_le {L : Fin 4 → ℝ} (hL : ∀ i, 0 < L i) {x : R4}
    (hx : ∀ i : Fin 4, |x i| ≤ L i) : rectBump L x = 1 := by
  simp only [rectBump, ← Complex.ofReal_one]
  congr 1
  refine Finset.prod_eq_one fun i _ ↦ ?_
  refine stdBump1D.one_of_mem_closedBall ?_
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_div, abs_of_pos (hL i)]
  exact (div_le_one (hL i)).mpr (hx i)

private lemma rectBump_eq_zero_of_le_abs {L : Fin 4 → ℝ} (hL : ∀ i, 0 < L i) {x : R4}
    {i : Fin 4} (hx : 2 * L i ≤ |x i|) : rectBump L x = 0 := by
  simp only [rectBump, Complex.ofReal_eq_zero]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  refine stdBump1D.zero_of_le_dist ?_
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (hL i), le_div_iff₀ (hL i)]
  simpa [stdBump1D] using hx

/-- The rectangular bump `rectBump L` packaged as a Schwartz function in `𝓢(R4, ℂ)`. -/
noncomputable def rectBumpSchwartz {L : Fin 4 → ℝ} (hL : ∀ i, 0 < L i) : 𝓢(R4, ℂ) :=
  let hcd : ContDiff ℝ (⊤ : ℕ∞) (rectBump L) := by
    have h1d : ∀ i : Fin 4, ContDiff ℝ (⊤ : ℕ∞) (fun x : R4 ↦ stdBump1D (x i / L i)) := fun i ↦
      stdBump1D.contDiff.comp ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.div_const (L i))
    have heq : rectBump L = fun x : R4 ↦ (((stdBump1D (x 0 / L 0) * stdBump1D (x 1 / L 1)) *
        (stdBump1D (x 2 / L 2) * stdBump1D (x 3 / L 3)) : ℝ) : ℂ) := by
      ext x
      simp only [rectBump, Fin.prod_univ_four]
      ring_nf
    rw [heq]
    exact Complex.ofRealCLM.contDiff.comp
      (((h1d 0).mul (h1d 1)).mul ((h1d 2).mul (h1d 3)))
  let R : ℝ := 2 * (L 0 + L 1 + L 2 + L 3) + 1
  have hcs : HasCompactSupport (rectBump L) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R4) R)
      fun x hx ↦ ?_
    by_contra hnot
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
    have hsum : ‖x‖ ≤ |x 0| + |x 1| + |x 2| + |x 3| := norm_le_sum_abs_R4 x
    have hex : ∃ i : Fin 4, 2 * L i ≤ |x i| := by
      by_contra hno
      push Not at hno
      have h0 := hno 0
      have h1 := hno 1
      have h2 := hno 2
      have h3 := hno 3
      dsimp only [R] at hnot
      linarith
    rcases hex with ⟨i, hi⟩
    exact hx (rectBump_eq_zero_of_le_abs hL hi)
  hcs.toSchwartzMap hcd

@[simp]
theorem rectBumpSchwartz_apply {L : Fin 4 → ℝ} (hL : ∀ i, 0 < L i) (x : R4) :
    rectBumpSchwartz hL x = rectBump L x := by
  rw [rectBumpSchwartz]
  rfl

theorem eLpNorm_rectBumpSchwartz_le {L : Fin 4 → ℝ} (hL : ∀ i, 0 < L i) (p : ℝ≥0∞) :
    eLpNorm (fun x ↦ rectBumpSchwartz hL x) p volume ≤
      (ENNReal.ofReal (∏ i : Fin 4, 4 * L i)) ^ (p⁻¹).toReal := by
  let B : Set R4 := {x : R4 | ∀ i : Fin 4, x i ∈ Icc (-(2 * L i)) (2 * L i)}
  have hBm : MeasurableSet B := by
    have heq : B = ⋂ i : Fin 4, (fun x : R4 ↦ x i) ⁻¹' Icc (-(2 * L i)) (2 * L i) := by
      ext x; simp [B]
    rw [heq]
    exact MeasurableSet.iInter fun i ↦
      measurableSet_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable
  have hvol : volume B = ENNReal.ofReal (∏ i : Fin 4, 4 * L i) := by
    have hmp := PiLp.volume_preserving_toLp (Fin 4)
    have hpre : (WithLp.toLp 2) ⁻¹' B =
        Set.univ.pi (fun i : Fin 4 ↦ Icc (-(2 * L i)) (2 * L i)) := by
      ext v
      simp only [B, Set.mem_preimage, Set.mem_univ_pi, Set.mem_ofPred_eq]
    rw [← hmp.measure_preimage hBm.nullMeasurableSet, hpre, MeasureTheory.volume_pi_pi]
    simp only [Real.volume_Icc]
    have hprod : ∏ i : Fin 4, ENNReal.ofReal (2 * L i - -(2 * L i)) =
        ENNReal.ofReal (∏ i : Fin 4, 4 * L i) := by
      simp only [Fin.prod_univ_four]
      have hpos : ∀ i : Fin 4, 0 ≤ 4 * L i := fun i ↦ by linarith [hL i]
      rw [show 2 * L 0 - -(2 * L 0) = 4 * L 0 by ring,
        show 2 * L 1 - -(2 * L 1) = 4 * L 1 by ring,
        show 2 * L 2 - -(2 * L 2) = 4 * L 2 by ring,
        show 2 * L 3 - -(2 * L 3) = 4 * L 3 by ring,
        ← ENNReal.ofReal_mul (hpos 0),
        ← ENNReal.ofReal_mul (mul_nonneg (hpos 0) (hpos 1)),
        ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (hpos 0) (hpos 1)) (hpos 2))]
    exact hprod
  have hpt : ∀ x : R4, ‖rectBumpSchwartz hL x‖ ≤ ‖B.indicator (fun _ ↦ (1 : ℂ)) x‖ := by
    intro x
    rw [rectBumpSchwartz_apply]
    by_cases hx : x ∈ B
    · simp only [Set.indicator_of_mem hx, norm_one]
      have hnorm_eq : ‖rectBump L x‖ = (rectBump L x).re := by
        rw [Complex.norm_def, Complex.normSq_apply, rectBump_im, mul_zero, add_zero,
          ← sq, Real.sqrt_sq (rectBump_nonneg_re L x)]
      rw [hnorm_eq]
      exact rectBump_le_one L x
    · have hex : ∃ i : Fin 4, 2 * L i ≤ |x i| := by
        by_contra hno
        push Not at hno
        apply hx
        intro i
        exact abs_le.mp (hno i).le
      rcases hex with ⟨i, hi⟩
      rw [rectBump_eq_zero_of_le_abs hL hi, Set.indicator_of_notMem hx, norm_zero]
  have hmono : eLpNorm (fun x ↦ rectBumpSchwartz hL x) p volume ≤
      eLpNorm (B.indicator (fun _ ↦ (1 : ℂ))) p volume :=
    eLpNorm_mono_ae (rectBumpSchwartz hL).continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall hpt)
  refine hmono.trans ?_
  by_cases hp0 : p = 0
  · subst hp0
    rw [eLpNorm_exponent_zero (aestronglyMeasurable_const.indicator hBm)]
    exact zero_le
  by_cases hp_top : p = (∞ : ℝ≥0∞)
  · subst hp_top
    simp only [ENNReal.inv_top, ENNReal.toReal_zero, ENNReal.rpow_zero]
    rw [eLpNorm_exponent_top ((aestronglyMeasurable_const).indicator hBm)]
    exact eLpNormEssSup_le_of_ae_eNorm_bound (Filter.Eventually.of_forall fun x ↦ by
      by_cases hx : x ∈ B <;> simp [hx])
  · rw [eLpNorm_indicator_const hBm.nullMeasurableSet hp0 hp_top, eNorm_one, one_mul, one_div,
      hvol, ENNReal.toReal_inv]

/-! ### Lemma `\ref{Knapp}`: Knapp homogeneity necessary condition -/

private lemma norm_integral_cexp_unit_ge {a : ℝ} (ha : |a| ≤ 1) :
    (2 / π : ℝ) ≤ ‖∫ u in (0 : ℝ)..1, Complex.exp (-((a * u : ℝ) : ℂ) * Complex.I)‖ := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp only [zero_mul, Complex.ofReal_zero, neg_zero, Complex.exp_zero,
      intervalIntegral.integral_const, sub_zero, one_smul, norm_one]
    rw [div_le_one Real.pi_pos]
    exact Real.two_le_pi
  · have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha0
    have hint : ∫ u in (0 : ℝ)..1, Complex.exp (-((a * u : ℝ) : ℂ) * Complex.I) =
        (Complex.exp (-((a : ℂ) * Complex.I)) - 1) / (-((a : ℂ) * Complex.I)) := by
      have hderiv : ∀ u ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun t : ℝ ↦ Complex.exp (-((a * t : ℝ) : ℂ) * Complex.I) /
            (-((a : ℂ) * Complex.I)))
            (Complex.exp (-((a * u : ℝ) : ℂ) * Complex.I)) u := by
        intro u _
        have hlin : HasDerivAt (fun t : ℝ ↦ -((a * t : ℝ) : ℂ) * Complex.I)
            (-((a : ℂ) * Complex.I)) u := by
          have h1 : HasDerivAt (fun t : ℝ ↦ ((a * t : ℝ) : ℂ)) (a : ℂ) u := by
            simpa using ((hasDerivAt_id u).const_mul a).ofReal_comp
          simpa using (h1.neg.mul_const Complex.I)
        have hdiv := hlin.cexp.div_const (-((a : ℂ) * Complex.I))
        have hne : -((a : ℂ) * Complex.I) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero haC Complex.I_ne_zero)
        convert hdiv using 1
        field_simp [hne]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((Continuous.continuousOn (by fun_prop)).intervalIntegrable_of_Icc zero_le_one)]
      simp [sub_div]
    rw [hint, norm_div, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_I, mul_one]
    have hnum : ‖Complex.exp (-((a : ℂ) * Complex.I)) - 1‖ = 2 * |Real.sin (a / 2)| := by
      have heuler : Complex.exp (-((a : ℂ) * Complex.I)) - 1 =
          Complex.exp (-(((a / 2 : ℝ) : ℂ) * Complex.I)) *
            (-2 * Complex.I * ((Real.sin (a / 2) : ℝ) : ℂ)) := by
        have hhalf : -((a : ℂ) * Complex.I) =
            -(((a / 2 : ℝ) : ℂ) * Complex.I) + -(((a / 2 : ℝ) : ℂ) * Complex.I) := by
          push_cast; ring
        have h1 : Complex.exp (-(((a / 2 : ℝ) : ℂ) * Complex.I)) *
            Complex.exp (((a / 2 : ℝ) : ℂ) * Complex.I) = 1 := by
          rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
        rw [hhalf, Complex.exp_add, ← h1, ← mul_sub]
        congr 1
        rw [show -(((a / 2 : ℝ) : ℂ) * Complex.I) = (-((a / 2 : ℝ) : ℂ)) * Complex.I by ring,
          Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
          ← Complex.ofReal_sin]
        ring
      rw [heuler, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I,
        mul_one, Complex.norm_real, Real.norm_eq_abs]
      have hnorm1 : ‖Complex.exp (-(((a / 2 : ℝ) : ℂ) * Complex.I))‖ = 1 := by
        rw [Complex.norm_exp]; simp
      rw [hnorm1, one_mul]
    rw [hnum, le_div_iff₀ (abs_pos.mpr ha0)]
    have hjor := Real.mul_abs_le_abs_sin (x := a / 2) (by
      rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      linarith [Real.two_le_pi])
    rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)] at hjor
    calc (2 / π) * |a| = 2 * (2 / π * (|a| / 2)) := by ring
      _ ≤ 2 * |Real.sin (a / 2)| := mul_le_mul_of_nonneg_left hjor zero_le_two

theorem volume_real_sectorV1_subbox_pos {α₁ α₂ s₁ s₂ t₁ t₂ : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hs : s₁ < s₂) (ht₀ : 0 < t₁) (ht : t₁ < t₂) :
    0 < volume.real {x : R2 | ∃ s ∈ Ioo s₁ s₂, ∃ t ∈ Ioo t₁ t₂,
      x = anisoDil α₁ α₂ t (vec2 1 s)} := by
  let S : Set R2 := {x : R2 | ∃ s ∈ Ioo s₁ s₂, ∃ t ∈ Ioo t₁ t₂, x = anisoDil α₁ α₂ t (vec2 1 s)}
  have hopen : IsOpen S := by
    let p0 : R2 → ℝ := fun x ↦ x 0
    let p1 : R2 → ℝ := fun x ↦ x 1
    have hp0 : Continuous p0 := (EuclideanSpace.proj (0 : Fin 2)).continuous
    have hp1 : Continuous p1 := (EuclideanSpace.proj (1 : Fin 2)).continuous
    let Tcoord : R2 → ℝ := fun x ↦ (p0 x) ^ (1 / α₁)
    let Scoord : R2 → ℝ := fun x ↦ p1 x / (p0 x) ^ (α₂ / α₁)
    have heq : S = {x : R2 | 0 < p0 x} ∩
        ({x : R2 | Tcoord x ∈ Ioo t₁ t₂} ∩ {x : R2 | Scoord x ∈ Ioo s₁ s₂}) := by
      ext x
      simp only [S, mem_inter_iff, mem_ofPred_eq]
      constructor
      · rintro ⟨s, hs_m, t, ht_m, rfl⟩
        have ht1 : ((t ^ α₁) ^ (1 / α₁)) = t := by
          rw [← Real.rpow_mul (lt_trans ht₀ ht_m.1).le, one_div, mul_inv_cancel₀ hα₁.ne',
            Real.rpow_one]
        have ht2 : ((t ^ α₁) ^ (α₂ / α₁)) = t ^ α₂ := by
          rw [← Real.rpow_mul (lt_trans ht₀ ht_m.1).le, mul_div_cancel₀ _ hα₁.ne']
        refine ⟨by simp [p0, Real.rpow_pos_of_pos (lt_trans ht₀ ht_m.1) α₁], ?_, ?_⟩
        · dsimp only [Tcoord, p0]
          rw [anisoDil_apply_zero, vec2_apply_zero, mul_one, ht1]
          exact ht_m
        · have hpos : 0 < t ^ α₂ := Real.rpow_pos_of_pos (lt_trans ht₀ ht_m.1) α₂
          dsimp only [Scoord, p0, p1]
          rw [anisoDil_apply_one, anisoDil_apply_zero, vec2_apply_one, vec2_apply_zero,
            mul_one, ht2, mul_div_cancel_left₀ _ hpos.ne']
          exact hs_m
      · rintro ⟨hx0, ht_m, hs_m⟩
        refine ⟨Scoord x, hs_m, Tcoord x, ht_m, ?_⟩
        ext i
        fin_cases i
        · simp only [Fin.zero_eta, anisoDil_apply_zero, vec2_apply_zero, mul_one, Tcoord]
          rw [← Real.rpow_mul hx0.le, one_div_mul_cancel hα₁.ne', Real.rpow_one]
        · simp only [Fin.mk_one, anisoDil_apply_one, vec2_apply_one, Tcoord, Scoord]
          rw [← Real.rpow_mul hx0.le, one_div_mul_eq_div,
            mul_div_cancel₀ _ (Real.rpow_pos_of_pos hx0 _).ne']
    rw [heq]
    have hU : IsOpen {x : R2 | 0 < p0 x} := isOpen_lt continuous_const hp0
    have hTc : ContinuousOn Tcoord {x : R2 | 0 < p0 x} := fun x (hx : 0 < p0 x) ↦
      ((Real.continuousAt_rpow_const (p0 x) (1 / α₁) (Or.inl hx.ne')).comp
        (hp0.continuousAt (x := x))).continuousWithinAt
    have hSc : ContinuousOn Scoord {x : R2 | 0 < p0 x} := fun x (hx : 0 < p0 x) ↦
      ((hp1.continuousAt (x := x)).div
        ((Real.continuousAt_rpow_const (p0 x) (α₂ / α₁) (Or.inl hx.ne')).comp
          (hp0.continuousAt (x := x)))
        (Real.rpow_pos_of_pos hx _).ne').continuousWithinAt
    have hT_open : IsOpen ({x : R2 | 0 < p0 x} ∩ {x : R2 | Tcoord x ∈ Ioo t₁ t₂}) :=
      hTc.isOpen_inter_preimage hU isOpen_Ioo
    have hS_open : IsOpen ({x : R2 | 0 < p0 x} ∩ {x : R2 | Scoord x ∈ Ioo s₁ s₂}) :=
      hSc.isOpen_inter_preimage hU isOpen_Ioo
    convert hT_open.inter hS_open using 1
    ext x
    simp only [mem_inter_iff]
    tauto
  have hne : S.Nonempty := ⟨anisoDil α₁ α₂ ((t₁ + t₂) / 2) (vec2 1 ((s₁ + s₂) / 2)),
    (s₁ + s₂) / 2, ⟨by linarith, by linarith⟩, (t₁ + t₂) / 2, ⟨by linarith, by linarith⟩, rfl⟩
  have hsub : S ⊆ Metric.closedBall 0
      ((max 1 t₂) ^ α₁ + (max 1 t₂) ^ α₂ * max |s₁| |s₂| + 1) := by
    intro x hx
    rcases hx with ⟨s, hs_m, t, ht_m, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have ht_pos : 0 < t := lt_trans ht₀ ht_m.1
    have ht_le : t ≤ max 1 t₂ := le_trans ht_m.2.le (le_max_right 1 t₂)
    have hmax_pos : 0 < max 1 t₂ := lt_of_lt_of_le zero_lt_one (le_max_left 1 t₂)
    have h1 : t ^ α₁ ≤ (max 1 t₂) ^ α₁ := Real.rpow_le_rpow ht_pos.le ht_le hα₁.le
    have h2 : t ^ α₂ ≤ (max 1 t₂) ^ α₂ := Real.rpow_le_rpow ht_pos.le ht_le hα₂.le
    have hs_abs : |s| ≤ max |s₁| |s₂| :=
      abs_le.mpr ⟨by linarith [hs_m.1, neg_abs_le s₁, le_max_left |s₁| |s₂|],
        by linarith [hs_m.2, le_abs_self s₂, le_max_right |s₁| |s₂|]⟩
    have hnorm_le : ‖anisoDil α₁ α₂ t (vec2 1 s)‖ ≤
        |(anisoDil α₁ α₂ t (vec2 1 s)) 0| + |(anisoDil α₁ α₂ t (vec2 1 s)) 1| := by
      have hsq : ‖anisoDil α₁ α₂ t (vec2 1 s)‖ ^ 2 ≤
          (|(anisoDil α₁ α₂ t (vec2 1 s)) 0| + |(anisoDil α₁ α₂ t (vec2 1 s)) 1|) ^ 2 := by
        rw [anisoDil_apply_zero, anisoDil_apply_one, anisoDil_def, norm_sq_vec2,
          vec2_apply_zero, vec2_apply_one]
        nlinarith [abs_nonneg (t ^ α₁ * 1), abs_nonneg (t ^ α₂ * s),
          sq_abs (t ^ α₁ * 1), sq_abs (t ^ α₂ * s)]
      nlinarith [norm_nonneg (anisoDil α₁ α₂ t (vec2 1 s)),
        abs_nonneg ((anisoDil α₁ α₂ t (vec2 1 s)) 0),
        abs_nonneg ((anisoDil α₁ α₂ t (vec2 1 s)) 1)]
    simp only [anisoDil_apply_zero, anisoDil_apply_one, vec2_apply_zero, vec2_apply_one, mul_one,
      abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht_pos α₁),
      abs_of_pos (Real.rpow_pos_of_pos ht_pos α₂)] at hnorm_le
    have hprod_le : t ^ α₂ * |s| ≤ (max 1 t₂) ^ α₂ * max |s₁| |s₂| :=
      mul_le_mul h2 hs_abs (abs_nonneg s) (Real.rpow_pos_of_pos hmax_pos α₂).le
    linarith
  exact ENNReal.toReal_pos (hopen.measure_pos volume hne).ne'
    (ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono hsub))

private noncomputable def rectBoxR4 (L : Fin 4 → ℝ) : Set R4 :=
  {ξ : R4 | ∀ i : Fin 4, ξ i ∈ Icc (0 : ℝ) (L i)}

private lemma measurableSet_rectBoxR4 (L : Fin 4 → ℝ) : MeasurableSet (rectBoxR4 L) := by
  have heq : rectBoxR4 L = ⋂ i : Fin 4, (fun ξ : R4 ↦ ξ i) ⁻¹' Icc (0 : ℝ) (L i) := by
    ext ξ; simp [rectBoxR4]
  rw [heq]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable

private lemma volume_rectBoxR4 {L : Fin 4 → ℝ} (hL : ∀ i : Fin 4, 0 ≤ L i) :
    volume (rectBoxR4 L) = ENNReal.ofReal (∏ i : Fin 4, L i) := by
  have hmp := PiLp.volume_preserving_toLp (Fin 4)
  have hbm := measurableSet_rectBoxR4 L
  have hpre : (WithLp.toLp 2) ⁻¹' rectBoxR4 L =
      Set.univ.pi (fun i : Fin 4 ↦ Icc (0 : ℝ) (L i)) := by
    ext v
    simp only [rectBoxR4, Set.mem_preimage, Set.mem_univ_pi, Set.mem_ofPred_eq]
  rw [← hmp.measure_preimage hbm.nullMeasurableSet, hpre, MeasureTheory.volume_pi_pi]
  simp only [Real.volume_Icc, sub_zero, Fin.prod_univ_four]
  rw [← ENNReal.ofReal_mul (hL 0), ← ENNReal.ofReal_mul (mul_nonneg (hL 0) (hL 1)),
    ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (hL 0) (hL 1)) (hL 2))]

private lemma fourierUnnorm_indicator_rectBoxR4 {L freq : Fin 4 → ℝ}
    (hL : ∀ i : Fin 4, 0 < L i) :
    fourierUnnorm ((rectBoxR4 L).indicator (fun _ ↦ (1 : ℂ)))
      (joinR2 (vec2 (freq 0) (freq 1)) (vec2 (freq 2) (freq 3))) =
      ∏ i : Fin 4, ((L i : ℂ) *
        ∫ u in (0 : ℝ)..1, Complex.exp (-(((L i * freq i) * u : ℝ) : ℂ) * Complex.I)) := by
  rw [fourierUnnorm_apply]
  have hmp := PiLp.volume_preserving_toLp (Fin 4)
  have hemb := (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).measurableEmbedding
  rw [← hmp.integral_comp hemb (fun x : R4 ↦
    Complex.exp (-((⟪x, joinR2 (vec2 (freq 0) (freq 1)) (vec2 (freq 2) (freq 3))⟫_ℝ : ℂ) *
      Complex.I)) * (rectBoxR4 L).indicator (fun _ ↦ (1 : ℂ)) x)]
  have hsplit : (fun v : Fin 4 → ℝ ↦
      Complex.exp (-((⟪WithLp.toLp 2 v,
        joinR2 (vec2 (freq 0) (freq 1)) (vec2 (freq 2) (freq 3))⟫_ℝ : ℂ) * Complex.I)) *
        (rectBoxR4 L).indicator (fun _ ↦ (1 : ℂ)) (WithLp.toLp 2 v)) =
      fun v : Fin 4 → ℝ ↦ ∏ i : Fin 4,
        (Icc (0 : ℝ) (L i)).indicator
          (fun t : ℝ ↦ Complex.exp (-((t * freq i : ℝ) : ℂ) * Complex.I)) (v i) := by
    ext v
    by_cases hv : ∀ i : Fin 4, v i ∈ Icc (0 : ℝ) (L i)
    · have hmemE : WithLp.toLp 2 v ∈ rectBoxR4 L := hv
      simp only [Set.indicator_of_mem hmemE, mul_one]
      have hfinset : ∀ i : Fin 4,
          (Icc (0 : ℝ) (L i)).indicator
            (fun t : ℝ ↦ Complex.exp (-((t * freq i : ℝ) : ℂ) * Complex.I)) (v i) =
            Complex.exp (-((v i * freq i : ℝ) : ℂ) * Complex.I) := fun i ↦
        Set.indicator_of_mem (hv i) _
      simp_rw [hfinset, ← Complex.exp_sum]
      congr 1
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four,
        star_trivial, joinR2_apply_zero, joinR2_apply_one, joinR2_apply_two,
        joinR2_apply_three, vec2_apply_zero, vec2_apply_one, Complex.ofReal_add,
        Complex.ofReal_mul]
      ring
    · push Not at hv
      rcases hv with ⟨i₀, hi₀⟩
      have hnotE : WithLp.toLp 2 v ∉ rectBoxR4 L := fun hmem ↦ hi₀ (hmem i₀)
      simp only [Set.indicator_of_notMem hnotE, mul_zero]
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)
  rw [hsplit, MeasureTheory.integral_fintype_prod_volume_eq_prod (E := fun _ : Fin 4 ↦ ℝ)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [MeasureTheory.integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (hL i).le]
  have heq_u : (fun u : ℝ ↦ Complex.exp (-(((L i * freq i) * u : ℝ) : ℂ) * Complex.I)) =
      fun u : ℝ ↦ Complex.exp (-(((L i * u) * freq i : ℝ) : ℂ) * Complex.I) := by
    ext u; congr 2; push_cast; ring
  have hcomp := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
    (fun t : ℝ ↦ Complex.exp (-((t * freq i : ℝ) : ℂ) * Complex.I)) (hL i).ne'
  rw [heq_u, hcomp, mul_zero, mul_one, Complex.real_smul, Complex.ofReal_inv, ← mul_assoc,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hL i).ne'), one_mul]

theorem volume_anisoDil_image {α₁ α₂ r : ℝ} (hr : 0 < r) (Q : Set R2) :
    volume ((anisoDil α₁ α₂ r) '' Q) = ENNReal.ofReal (r ^ (α₁ + α₂)) * volume Q := by
  let A : R2 →ₗ[ℝ] R2 :=
    { toFun := fun y ↦ vec2 (r ^ α₁ * y 0) (r ^ α₂ * y 1)
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp <;> ring }
  have hdet : |LinearMap.det A| = r ^ (α₁ + α₂) := by
    let eqv := EuclideanSpace.equiv (Fin 2) ℝ
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![r ^ α₁, 0; 0, r ^ α₂]
    have hconj : A = eqv.symm.toLinearEquiv.toLinearMap ∘ₗ Matrix.toLin' M ∘ₗ
        (eqv.symm.toLinearEquiv).symm.toLinearMap := by
      ext v i
      fin_cases i <;> simp [A, eqv, M, dotProduct]
    rw [hconj, LinearMap.det_conj _ eqv.symm.toLinearEquiv, LinearMap.det_toLin',
      Matrix.det_fin_two]
    simp only [M, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, sub_zero]
    rw [← Real.rpow_add hr, abs_of_pos (Real.rpow_pos_of_pos hr _)]
  have h_eq : (anisoDil α₁ α₂ r) '' Q = A '' Q := by
    ext x; simp [A, anisoDil_def]
  rw [h_eq, Measure.addHaar_image_linearMap volume A Q, hdet]

/-- **Lemma `\ref{Knapp}`**: if the restriction operator $\mathcal{R}f = \widehat{f}|_\Sigma$
is bounded from $L^p(\mathbb{R}^4)$ to $L^q(\Sigma, d\mu)$ ($1 \le p, q \le \infty$), then
$\frac{1}{q} \ge \frac{\alpha_1 + \alpha_2 + 2m}{\alpha_1 + \alpha_2}
\left(1 - \frac{1}{p}\right)$. -/
theorem knapp_necessary_condition {φ : R2 → R2} {α₁ α₂ m a b c d : ℝ}
    (hac : a < c) (hcd : c < d) (hdb : d < b)
    (hH1 : HasHypH1 φ α₁ α₂ a b) (hH2 : HasHypH2 φ α₁ α₂ m a b)
    {p q : ℝ≥0∞} (hp1 : 1 ≤ p) (hq1 : 1 ≤ q)
    (hR : HasRestrictionBound φ (sectorV1 α₁ α₂ c d) p q) :
    ((α₁ + α₂ + 2 * m) / (α₁ + α₂)) * (1 - (p⁻¹).toReal) ≤ (q⁻¹).toReal := by
  rw [hasRestrictionBound_iff] at hR
  obtain ⟨C, hC, hR_bd⟩ := hR
  obtain ⟨hα₁, hα₂, _, hm_le, hhom⟩ := (hasHypH2_iff φ α₁ α₂ m a b).mp hH2
  have hm : 0 < m := by linarith
  have hφ_cont : ContinuousOn φ (sectorV α₁ α₂ a b) :=
    ((hasHypH1_iff φ α₁ α₂ a b).mp hH1).continuousOn
  let s₁ : ℝ := c + (d - c) / 3
  let s₂ : ℝ := c + 2 * (d - c) / 3
  have hs₁_gt : c < s₁ := by dsimp [s₁]; linarith
  have hs₁_lt_s₂ : s₁ < s₂ := by dsimp [s₁, s₂]; linarith
  have hs₂_lt : s₂ < d := by dsimp [s₂]; linarith
  let Q : Set R2 := {x : R2 | ∃ s ∈ Icc s₁ s₂, ∃ t ∈ Icc (1 / 2 : ℝ) 1,
    x = anisoDil α₁ α₂ t (vec2 1 s)}
  have hQ_sub_V : Q ⊆ sectorV α₁ α₂ a b := by
    intro x hx
    rcases hx with ⟨s, hs, t, ht, rfl⟩
    exact mem_sectorV_iff.mpr ⟨s, ⟨lt_of_lt_of_le (lt_trans hac hs₁_gt) hs.1,
      lt_of_le_of_lt hs.2 (lt_trans hs₂_lt hdb)⟩, t, by linarith [ht.1], rfl⟩
  have hQ_compact : IsCompact Q := by
    have heq : Q = (fun p : ℝ × ℝ ↦ anisoDil α₁ α₂ p.2 (vec2 1 p.1)) ''
        (Icc s₁ s₂ ×ˢ Icc (1 / 2 : ℝ) 1) := by
      ext x
      simp only [Q, mem_ofPred_eq, mem_image, mem_prod]
      exact ⟨fun ⟨s, hs, t, ht, h⟩ ↦ ⟨(s, t), ⟨hs, ht⟩, h.symm⟩,
        fun ⟨⟨s, t⟩, ⟨hs, ht⟩, h⟩ ↦ ⟨s, hs, t, ht, h.symm⟩⟩
    rw [heq]
    refine (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn fun p hp ↦ ?_
    have ht_pos : 0 < p.2 := by linarith [hp.2.1]
    have h1 : ContinuousAt (fun q : ℝ × ℝ ↦ q.2 ^ α₁ * 1) p :=
      ((Real.continuousAt_rpow_const p.2 α₁ (Or.inl ht_pos.ne')).comp
        continuous_snd.continuousAt).mul continuousAt_const
    have h2 : ContinuousAt (fun q : ℝ × ℝ ↦ q.2 ^ α₂ * q.1) p :=
      ((Real.continuousAt_rpow_const p.2 α₂ (Or.inl ht_pos.ne')).comp
        continuous_snd.continuousAt).mul continuous_fst.continuousAt
    have hfn : (fun q : ℝ × ℝ ↦ anisoDil α₁ α₂ q.2 (vec2 1 q.1)) =
        fun q : ℝ × ℝ ↦ vec2 (q.2 ^ α₁ * 1) (q.2 ^ α₂ * q.1) := by
      ext q; simp [anisoDil_def]
    rw [hfn]
    exact (continuous_vec2.continuousAt.comp (h1.prodMk h2)).continuousWithinAt
  obtain ⟨M, hM_bd⟩ := hQ_compact.exists_bound_of_continuousOn (hφ_cont.mono hQ_sub_V).norm
  let M₀ : ℝ := max 1 M
  let S_max : ℝ := max |s₁| |s₂| + 1
  let η : ℝ := min (1 / 2 : ℝ) (min (M₀ ^ (-(1 / m))) (S_max ^ (-(1 / α₂))))
  have hη_pos : 0 < η := lt_min (by norm_num) (lt_min
    (Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 M)) _)
    (Real.rpow_pos_of_pos (by linarith [abs_nonneg s₁, le_max_left |s₁| |s₂|]) _))
  have hη_lt_one : η < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hη_m : η ^ m * M₀ ≤ 1 := by
    have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_left 1 M)
    have h2 : η ^ m ≤ (M₀ ^ (-(1 / m))) ^ m :=
      Real.rpow_le_rpow hη_pos.le (le_trans (min_le_right _ _) (min_le_left _ _)) hm.le
    rw [← Real.rpow_mul hM₀_pos.le, show -(1 / m) * m = -1 by field_simp [hm.ne'],
      Real.rpow_neg_one] at h2
    calc η ^ m * M₀ ≤ M₀⁻¹ * M₀ := mul_le_mul_of_nonneg_right h2 hM₀_pos.le
      _ = 1 := inv_mul_cancel₀ hM₀_pos.ne'
  have hη_a2 : η ^ α₂ * S_max ≤ 1 := by
    have hS_pos : 0 < S_max := by dsimp [S_max]; linarith [abs_nonneg s₁, le_max_left |s₁| |s₂|]
    have h2 : η ^ α₂ ≤ (S_max ^ (-(1 / α₂))) ^ α₂ :=
      Real.rpow_le_rpow hη_pos.le (le_trans (min_le_right _ _) (min_le_right _ _)) hα₂.le
    rw [← Real.rpow_mul hS_pos.le, show -(1 / α₂) * α₂ = -1 by field_simp [hα₂.ne'],
      Real.rpow_neg_one] at h2
    calc η ^ α₂ * S_max ≤ S_max⁻¹ * S_max := mul_le_mul_of_nonneg_right h2 hS_pos.le
      _ = 1 := inv_mul_cancel₀ hS_pos.ne'
  have hQ_fin : volume Q ≠ (∞ : ℝ≥0∞) := hQ_compact.measure_lt_top.ne
  have hQ_pos : 0 < volume.real Q := by
    refine lt_of_lt_of_le
      (volume_real_sectorV1_subbox_pos hα₁ hα₂ hs₁_lt_s₂ (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)) ?_
    refine ENNReal.toReal_mono hQ_fin (measure_mono fun x ⟨s, hs, t, ht, hx⟩ ↦
      ⟨s, Ioo_subset_Icc_self hs, t, Ioo_subset_Icc_self ht, hx⟩)
  have hstep_eps : ∀ ε : ℝ, 0 < ε → ε < 1 →
      ((2 / π : ℝ) ^ 4 * (η ^ (α₁ + α₂) * volume.real Q) ^ (q⁻¹).toReal) *
        ε ^ (-(α₁ + α₂ + 2 * m) + (α₁ + α₂) * (q⁻¹).toReal) ≤
      C * ε ^ (-(α₁ + α₂ + 2 * m) * (p⁻¹).toReal) := by
    intro ε hε hε1
    let L : Fin 4 → ℝ := ![ε ^ (-α₁), ε ^ (-α₂), ε ^ (-m), ε ^ (-m)]
    have hL_pos : ∀ i : Fin 4, 0 < L i := fun i ↦ by
      fin_cases i <;> exact Real.rpow_pos_of_pos hε _
    let E_ε : Set R4 := rectBoxR4 L
    let f_ε : R4 → ℂ := E_ε.indicator (fun _ ↦ (1 : ℂ))
    have hE_meas : MeasurableSet E_ε := measurableSet_rectBoxR4 L
    have hE_vol : volume E_ε = ENNReal.ofReal (ε ^ (-(α₁ + α₂ + 2 * m))) := by
      rw [volume_rectBoxR4 (fun i ↦ (hL_pos i).le)]
      congr 1
      rw [Fin.prod_univ_four]
      simp only [L, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [← Real.rpow_add hε, ← Real.rpow_add hε, ← Real.rpow_add hε]
      congr 1; ring
    have hf_int : Integrable f_ε volume := by
      rw [integrable_indicator_iff hE_meas]
      exact integrableOn_const (by rw [hE_vol]; exact ENNReal.ofReal_ne_top)
    have hf_cs : HasCompactSupport f_ε := by
      have hsub : Function.support f_ε ⊆
          Metric.closedBall (0 : R4) (L 0 + L 1 + L 2 + L 3 + 1) := by
        intro ξ hξ
        have hmem : ξ ∈ E_ε := by
          by_contra hnot
          exact hξ (Set.indicator_of_notMem hnot _)
        rw [Metric.mem_closedBall, dist_zero_right]
        have hsum : ‖ξ‖ ≤ |ξ 0| + |ξ 1| + |ξ 2| + |ξ 3| := norm_le_sum_abs_R4 ξ
        have h0 : |ξ 0| ≤ L 0 := abs_le.mpr ⟨by linarith [(hmem 0).1, hL_pos 0], (hmem 0).2⟩
        have h1 : |ξ 1| ≤ L 1 := abs_le.mpr ⟨by linarith [(hmem 1).1, hL_pos 1], (hmem 1).2⟩
        have h2 : |ξ 2| ≤ L 2 := abs_le.mpr ⟨by linarith [(hmem 2).1, hL_pos 2], (hmem 2).2⟩
        have h3 : |ξ 3| ≤ L 3 := abs_le.mpr ⟨by linarith [(hmem 3).1, hL_pos 3], (hmem 3).2⟩
        linarith
      exact HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 _) hsub
    have hf_p : eLpNorm f_ε p volume =
        ENNReal.ofReal (ε ^ (-(α₁ + α₂ + 2 * m) * (p⁻¹).toReal)) := by
      have hE_pos : 0 < volume E_ε := by
        rw [hE_vol]
        exact ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hε _)
      rw [eLpNorm_indicator_one_eq_R4 hE_meas hE_pos hp1, hE_vol,
        ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hε _), ← Real.rpow_mul hε.le]
    let F_ε : Set R2 := (anisoDil α₁ α₂ (ε * η)) '' Q
    have hF_sub : F_ε ⊆ sectorV1 α₁ α₂ c d := by
      intro x ⟨y, ⟨s, hs, t, ht, hy⟩, hx⟩
      rw [← hx, hy, anisoDil_mul α₁ α₂ (mul_pos hε hη_pos) (by linarith [ht.1])]
      refine mem_sectorV1_iff.mpr ⟨s, ⟨lt_of_lt_of_le hs₁_gt hs.1, lt_of_le_of_lt hs.2 hs₂_lt⟩,
        (ε * η) * t, ⟨mul_pos (mul_pos hε hη_pos) (by linarith [ht.1]), ?_⟩, rfl⟩
      nlinarith [ht.2, mul_pos hε hη_pos]
    have hft_ge : ∀ x ∈ F_ε,
        (2 / π : ℝ) ^ 4 * ε ^ (-(α₁ + α₂ + 2 * m)) ≤
          ‖fourierUnnorm f_ε (joinR2 x (φ x))‖ := by
      intro x ⟨y, hyQ, hx⟩
      subst hx
      let xε : R2 := anisoDil α₁ α₂ (ε * η) y
      let freq : Fin 4 → ℝ := ![xε 0, xε 1, φ xε 0, φ xε 1]
      have hφ_scale : φ xε = (ε * η) ^ m • φ y :=
        hhom y (hQ_sub_V hyQ) (ε * η) (mul_pos hε hη_pos)
      have hfreq_abs : ∀ i : Fin 4, |L i * freq i| ≤ 1 := by
        rcases hyQ with ⟨s, hs, t, ht, hy⟩
        have ht_pos : 0 < t := by linarith [ht.1]
        have ht1 : t ^ α₁ ≤ 1 := Real.rpow_le_one ht_pos.le ht.2 hα₁.le
        have ht2 : t ^ α₂ ≤ 1 := Real.rpow_le_one ht_pos.le ht.2 hα₂.le
        have hs_abs : |s| ≤ S_max := abs_le.mpr
          ⟨by linarith [hs.1, neg_abs_le s₁, le_max_left |s₁| |s₂|],
           by linarith [hs.2, le_abs_self s₂, le_max_right |s₁| |s₂|]⟩
        have hM_y : ‖φ (anisoDil α₁ α₂ t (vec2 1 s))‖ ≤ M₀ := by
          have hb := hM_bd _ ⟨s, hs, t, ht, rfl⟩
          rw [Real.norm_of_nonneg (norm_nonneg _)] at hb
          exact hb.trans (le_max_right 1 M)
        have hη_mul : ε ^ (-α₁) * ((ε * η) ^ α₁ * t ^ α₁) = η ^ α₁ * t ^ α₁ := by
          rw [Real.mul_rpow hε.le hη_pos.le,
            show ε ^ (-α₁) * (ε ^ α₁ * η ^ α₁ * t ^ α₁) =
              (ε ^ (-α₁) * ε ^ α₁) * (η ^ α₁ * t ^ α₁) by ring,
            ← Real.rpow_add hε, neg_add_cancel, Real.rpow_zero, one_mul]
        have hη_mul2 : ε ^ (-α₂) * ((ε * η) ^ α₂ * (t ^ α₂ * s)) =
            η ^ α₂ * (t ^ α₂ * s) := by
          rw [Real.mul_rpow hε.le hη_pos.le,
            show ε ^ (-α₂) * (ε ^ α₂ * η ^ α₂ * (t ^ α₂ * s)) =
              (ε ^ (-α₂) * ε ^ α₂) * (η ^ α₂ * (t ^ α₂ * s)) by ring,
            ← Real.rpow_add hε, neg_add_cancel, Real.rpow_zero, one_mul]
        have hη_mulm : ∀ z : ℝ, ε ^ (-m) * ((ε * η) ^ m * z) = η ^ m * z := fun z ↦ by
          rw [Real.mul_rpow hε.le hη_pos.le,
            show ε ^ (-m) * (ε ^ m * η ^ m * z) =
              (ε ^ (-m) * ε ^ m) * (η ^ m * z) by ring,
            ← Real.rpow_add hε, neg_add_cancel, Real.rpow_zero, one_mul]
        intro i
        fin_cases i <;> dsimp
        · have h0 : L 0 * freq 0 = η ^ α₁ * t ^ α₁ := by
            have hL0 : L 0 = ε ^ (-α₁) := rfl
            have hf0 : freq 0 = (ε * η) ^ α₁ * t ^ α₁ := by
              simp [freq, xε, hy]
            rw [hL0, hf0, hη_mul]
          rw [h0, abs_of_pos (mul_pos (Real.rpow_pos_of_pos hη_pos α₁)
            (Real.rpow_pos_of_pos ht_pos α₁))]
          have hη1 : η ^ α₁ ≤ 1 := Real.rpow_le_one hη_pos.le hη_lt_one.le hα₁.le
          nlinarith [Real.rpow_pos_of_pos hη_pos α₁]
        · have h1 : L 1 * freq 1 = η ^ α₂ * (t ^ α₂ * s) := by
            have hL1 : L 1 = ε ^ (-α₂) := rfl
            have hf1 : freq 1 = (ε * η) ^ α₂ * (t ^ α₂ * s) := by
              simp [freq, xε, hy]
            rw [hL1, hf1, hη_mul2]
          rw [h1, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hη_pos α₂),
            abs_of_pos (Real.rpow_pos_of_pos ht_pos α₂)]
          have hprod1 : η ^ α₂ * (t ^ α₂ * |s|) ≤ η ^ α₂ * S_max :=
            mul_le_mul_of_nonneg_left (by nlinarith [abs_nonneg s])
              (Real.rpow_pos_of_pos hη_pos α₂).le
          linarith
        · have h2 : L 2 * freq 2 = η ^ m * φ (anisoDil α₁ α₂ t (vec2 1 s)) 0 := by
            have hL2 : L 2 = ε ^ (-m) := rfl
            have hf2 : freq 2 = (ε * η) ^ m * φ (anisoDil α₁ α₂ t (vec2 1 s)) 0 := by
              simp [freq, hφ_scale, hy]
            rw [hL2, hf2, hη_mulm]
          rw [h2, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hη_pos m)]
          have hcomp0 : |φ (anisoDil α₁ α₂ t (vec2 1 s)) 0| ≤ M₀ :=
            (PiLp.norm_apply_le (φ (anisoDil α₁ α₂ t (vec2 1 s))) 0).trans hM_y
          nlinarith [Real.rpow_pos_of_pos hη_pos m]
        · have h3 : L 3 * freq 3 = η ^ m * φ (anisoDil α₁ α₂ t (vec2 1 s)) 1 := by
            have hL3 : L 3 = ε ^ (-m) := rfl
            have hf3 : freq 3 = (ε * η) ^ m * φ (anisoDil α₁ α₂ t (vec2 1 s)) 1 := by
              simp [freq, hφ_scale, hy]
            rw [hL3, hf3, hη_mulm]
          rw [h3, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hη_pos m)]
          have hcomp1 : |φ (anisoDil α₁ α₂ t (vec2 1 s)) 1| ≤ M₀ :=
            (PiLp.norm_apply_le (φ (anisoDil α₁ α₂ t (vec2 1 s))) 1).trans hM_y
          nlinarith [Real.rpow_pos_of_pos hη_pos m]
      have hjoin_eq : joinR2 xε (φ xε) =
          joinR2 (vec2 (freq 0) (freq 1)) (vec2 (freq 2) (freq 3)) := by
        simp [freq]
      rw [hjoin_eq, fourierUnnorm_indicator_rectBoxR4 hL_pos, norm_prod, Fin.prod_univ_four]
      have hfac : ∀ i : Fin 4,
          (2 / π : ℝ) * L i ≤
            ‖(L i : ℂ) * ∫ u in (0 : ℝ)..1,
              Complex.exp (-(((L i * freq i) * u : ℝ) : ℂ) * Complex.I)‖ := fun i ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hL_pos i).le, mul_comm]
        exact mul_le_mul_of_nonneg_left (norm_integral_cexp_unit_ge (hfreq_abs i)) (hL_pos i).le
      have hexp : ε ^ (-(α₁ + α₂ + 2 * m)) = L 0 * L 1 * L 2 * L 3 := by
        simp only [L, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [← Real.rpow_add hε, ← Real.rpow_add hε, ← Real.rpow_add hε]
        congr 1; ring
      rw [hexp]
      have h1_nn : 0 ≤ (2 / π : ℝ) * L 1 := mul_nonneg (by positivity) (hL_pos 1).le
      have h2_nn : 0 ≤ (2 / π : ℝ) * L 2 := mul_nonneg (by positivity) (hL_pos 2).le
      have h3_nn : 0 ≤ (2 / π : ℝ) * L 3 := mul_nonneg (by positivity) (hL_pos 3).le
      calc (2 / π : ℝ) ^ 4 * (L 0 * L 1 * L 2 * L 3)
          = ((2 / π : ℝ) * L 0) * ((2 / π : ℝ) * L 1) *
              ((2 / π : ℝ) * L 2) * ((2 / π : ℝ) * L 3) := by ring
        _ ≤ _ := mul_le_mul
              (mul_le_mul (mul_le_mul (hfac 0) (hfac 1) h1_nn (by positivity))
                (hfac 2) h2_nn (by positivity))
              (hfac 3) h3_nn (by positivity)
    have haniso_cont : Continuous (anisoDil α₁ α₂ (ε * η)) := by
      have heq : anisoDil α₁ α₂ (ε * η) =
          fun y : R2 ↦ vec2 ((ε * η) ^ α₁ * y 0) ((ε * η) ^ α₂ * y 1) := by
        ext y; rw [anisoDil_def]
      rw [heq]
      exact continuous_vec2.comp
        ((continuous_const.mul (EuclideanSpace.proj (0 : Fin 2)).continuous).prodMk
          (continuous_const.mul (EuclideanSpace.proj (1 : Fin 2)).continuous))
    have hF_vol : volume F_ε = ENNReal.ofReal ((ε * η) ^ (α₁ + α₂)) * volume Q :=
      volume_anisoDil_image (mul_pos hε hη_pos) Q
    have hF_pos : 0 < volume F_ε := by
      rw [hF_vol]
      refine ENNReal.mul_pos
        (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (mul_pos hε hη_pos) _)).ne' ?_
      intro h0
      have hQr : volume.real Q = 0 := by simp [Measure.real, h0]
      linarith
    have hupper := eLpNorm_fourierUnnorm_le_of_hasRestrictionBound hR_bd hp1 hf_int hf_cs
    have hlower : ENNReal.ofReal ((2 / π : ℝ) ^ 4 * ε ^ (-(α₁ + α₂ + 2 * m))) *
        (volume F_ε) ^ (q⁻¹).toReal ≤
        eLpNorm (fourierUnnorm f_ε) q (singularMeasureU φ (sectorV1 α₁ α₂ c d)) := by
      let S_ε : Set R4 := (fun x : R2 ↦ joinR2 x (φ x)) '' F_ε
      have hV1_sub_V : sectorV1 α₁ α₂ c d ⊆ sectorV α₁ α₂ a b := by
        intro x hx
        rcases mem_sectorV1_iff.mp hx with ⟨s, hs, t, ht, rfl⟩
        exact mem_sectorV_iff.mpr ⟨s, ⟨lt_trans hac hs.1, lt_trans hs.2 hdb⟩, t, ht.1, rfl⟩
      have hS_meas : MeasurableSet S_ε := by
        have hcont_g : ContinuousOn (fun x : R2 ↦ joinR2 x (φ x)) F_ε :=
          continuous_joinR2.comp_continuousOn
            (continuousOn_id.prodMk ((hφ_cont.mono hV1_sub_V).mono hF_sub))
        exact ((hQ_compact.image haniso_cont).image_of_continuousOn hcont_g).measurableSet
      have hmu_S : singularMeasureU φ (sectorV1 α₁ α₂ c d) S_ε = volume F_ε := by
        rw [singularMeasureU_apply (isOpen_sectorV1 hα₁.ne').measurableSet
          (hφ_cont.mono hV1_sub_V) hS_meas, Measure.restrict_apply'
          (isOpen_sectorV1 hα₁.ne').measurableSet]
        congr 1
        ext x
        simp only [mem_inter_iff, mem_preimage, S_ε, mem_image]
        exact ⟨fun ⟨⟨y, hyF, hEq⟩, _⟩ ↦ by
            have hyx : y = x := by simpa using congrArg fstR2 hEq
            rwa [← hyx],
          fun hxF ↦ ⟨⟨x, hxF, rfl⟩, hF_sub hxF⟩⟩
      let c_ft : ℝ := (2 / π : ℝ) ^ 4 * ε ^ (-(α₁ + α₂ + 2 * m))
      have hbound_S : ∀ᵐ ξ ∂(singularMeasureU φ (sectorV1 α₁ α₂ c d)).restrict S_ε,
          c_ft ≤ ‖fourierUnnorm f_ε ξ‖ := by
        rw [ae_restrict_iff' hS_meas]
        refine Filter.Eventually.of_forall fun ξ ⟨x, hxF, hxEq⟩ ↦ ?_
        rw [← hxEq]
        exact hft_ge x hxF
      have hS_pos : 0 < singularMeasureU φ (sectorV1 α₁ α₂ c d) S_ε := by rwa [hmu_S]
      rw [← hmu_S]
      exact eLpNorm_ge_of_ae_on_set_R4 hq1 hS_meas hS_pos (by positivity) hbound_S
    have hcomb := hlower.trans (hupper.trans_eq (by rw [hf_p]))
    have hvolQ_eq : volume Q = ENNReal.ofReal (volume.real Q) := (ENNReal.ofReal_toReal hQ_fin).symm
    have hpos1 : 0 < (2 / π : ℝ) ^ 4 * ε ^ (-(α₁ + α₂ + 2 * m)) := by positivity
    have hpos2 : 0 < (ε * η) ^ (α₁ + α₂) * volume.real Q :=
      mul_pos (Real.rpow_pos_of_pos (mul_pos hε hη_pos) _) hQ_pos
    have hpos3 : 0 < ε ^ (-(α₁ + α₂ + 2 * m) * (p⁻¹).toReal) := Real.rpow_pos_of_pos hε _
    rw [hF_vol, hvolQ_eq, ← ENNReal.ofReal_mul (Real.rpow_nonneg (mul_nonneg hε.le hη_pos.le) _),
      ENNReal.ofReal_rpow_of_pos hpos2, ← ENNReal.ofReal_mul hpos1.le,
      ← ENNReal.ofReal_mul hC.le] at hcomb
    have hreal := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC.le hpos3.le)).mp hcomb
    have hrpow_split :
        ((ε * η) ^ (α₁ + α₂) * volume.real Q) ^ (q⁻¹).toReal =
          (η ^ (α₁ + α₂) * volume.real Q) ^ (q⁻¹).toReal *
            ε ^ ((α₁ + α₂) * (q⁻¹).toReal) := by
      have h1 : (ε * η) ^ (α₁ + α₂) * volume.real Q =
          (η ^ (α₁ + α₂) * volume.real Q) * ε ^ (α₁ + α₂) := by
        rw [Real.mul_rpow hε.le hη_pos.le]; ring
      rw [h1, Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hη_pos.le _) hQ_pos.le)
        (Real.rpow_nonneg hε.le _), ← Real.rpow_mul hε.le]
    rw [hrpow_split] at hreal
    have hlhs :
        (2 / π : ℝ) ^ 4 * ε ^ (-(α₁ + α₂ + 2 * m)) *
          ((η ^ (α₁ + α₂) * volume.real Q) ^ (q⁻¹).toReal *
            ε ^ ((α₁ + α₂) * (q⁻¹).toReal)) =
        ((2 / π : ℝ) ^ 4 * (η ^ (α₁ + α₂) * volume.real Q) ^ (q⁻¹).toReal) *
          ε ^ (-(α₁ + α₂ + 2 * m) + (α₁ + α₂) * (q⁻¹).toReal) := by
      rw [Real.rpow_add hε]; ring
    rwa [hlhs] at hreal
  let c₀ : ℝ := (2 / π : ℝ) ^ 4 * (η ^ (α₁ + α₂) * volume.real Q) ^ (q⁻¹).toReal
  have hc₀ : 0 < c₀ := mul_pos (by positivity)
    (Real.rpow_pos_of_pos (mul_pos (Real.rpow_pos_of_pos hη_pos _) hQ_pos) _)
  let A : ℝ := -(α₁ + α₂ + 2 * m) + (α₁ + α₂) * (q⁻¹).toReal
  let B : ℝ := -(α₁ + α₂ + 2 * m) * (p⁻¹).toReal
  have hAB : B ≤ A := le_of_rpow_le_rpow_small hc₀ hstep_eps
  rw [div_mul_eq_mul_div, div_le_iff₀ (add_pos hα₁ hα₂)]
  dsimp only [A, B] at hAB
  nlinarith

/-! ### Lemma `\ref{muhat conv estim}`: Tomas–Stein $TT^*$ reduction -/

private noncomputable def negSchwartzR4 : 𝓢(R4, ℂ) →L[ℂ] 𝓢(R4, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ)

private lemma negSchwartzR4_apply (f : 𝓢(R4, ℂ)) (x : R4) :
    negSchwartzR4 f x = f (-x) := rfl

private lemma eLpNorm_negSchwartzR4 (f : 𝓢(R4, ℂ)) (p : ℝ≥0∞) :
    eLpNorm (fun x : R4 ↦ negSchwartzR4 f x) p volume = eLpNorm (fun x : R4 ↦ f x) p volume :=
  eLpNorm_comp_measurePreserving (f.continuous.aestronglyMeasurable)
    (Measure.measurePreserving_neg volume)

/-- **Lemma `\ref{muhat conv estim}`**: if for some $1 \le p < 2$ with conjugate exponent $p'$,
$\|\widehat{\mu} \ast f\|_{L^{p'}(\mathbb{R}^4)} \le C_p^2 \|f\|_{L^p(\mathbb{R}^4)}$ holds for
all $f \in \mathcal{S}(\mathbb{R}^4)$, then the restriction operator $\mathcal{R}f =
\widehat{f}|_\Sigma$ satisfies
$\|\mathcal{R}f\|_{L^2(\Sigma, d\mu)} \le C_p \|f\|_{L^p(\mathbb{R}^4)}$
for all $f \in \mathcal{S}(\mathbb{R}^4)$. -/
theorem hasRestrictionBound_two_of_fourierMeasure_conv
    {φ : R2 → R2} {α₁ α₂ c d : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp2 : p < 2) {Cp : ℝ} (hCp : 0 < Cp)
    (hconv : ∀ f : 𝓢(R4, ℂ),
      eLpNorm (funcConvolution (fourierMeasureUnnorm (singularMeasure φ α₁ α₂ c d))
        (fun x ↦ f x)) p.conjExponent volume ≤
        ENNReal.ofReal (Cp ^ 2) * eLpNorm (fun x ↦ f x) p volume) :
    ∀ f : 𝓢(R4, ℂ),
      eLpNorm (fourierUnnorm (fun x ↦ f x)) 2 (singularMeasure φ α₁ α₂ c d) ≤
        ENNReal.ofReal Cp * eLpNorm (fun x ↦ f x) p volume := by
  intro f
  let _ : p < 2 := hp2
  let μ : Measure R4 := singularMeasure φ α₁ α₂ c d
  have : IsFiniteMeasure μ := isFiniteMeasure_singularMeasure hα₁ hα₂
  change eLpNorm (fourierUnnorm (fun x ↦ f x)) 2 μ ≤
    ENNReal.ofReal Cp * eLpNorm (fun x ↦ f x) p volume
  let g_neg : 𝓢(R4, ℂ) := negSchwartzR4 f
  let K3 : R4 × (R4 × R4) → ℂ := fun p ↦
    Complex.exp (-((⟪p.2.2 - p.2.1, p.1⟫_ℝ : ℂ) * Complex.I)) *
      (starRingEnd ℂ (f p.2.1) * f p.2.2)
  have hK3_meas : AEStronglyMeasurable K3 (μ.prod (volume.prod volume)) := by
    dsimp only [K3]; fun_prop
  have hK3_int : Integrable K3 (μ.prod (volume.prod volume)) := by
    have hdom : Integrable (fun p : R4 × (R4 × R4) ↦ ‖f p.2.1‖ * ‖f p.2.2‖)
        (μ.prod (volume.prod volume)) :=
      (f.integrable.norm.mul_prod f.integrable.norm).comp_snd (μ := μ)
    refine hdom.mono' hK3_meas (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only [K3]
    rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_conj]
    simp
  have hsq_eq : ∫ ξ : R4, ((‖fourierUnnorm (fun x ↦ f x) ξ‖ ^ 2 : ℝ) : ℂ) ∂μ =
      ∫ x : R4, starRingEnd ℂ (f x) *
        funcConvolution (fourierMeasureUnnorm μ) (fun y ↦ g_neg y) (-x) := by
    have h1 : ∫ ξ : R4, ((‖fourierUnnorm (fun x ↦ f x) ξ‖ ^ 2 : ℝ) : ℂ) ∂μ =
        ∫ ξ : R4, ∫ q : R4 × R4, K3 (ξ, q) ∂(volume.prod volume) ∂μ := by
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
      dsimp only
      have hnorm : ((‖fourierUnnorm (fun x ↦ f x) ξ‖ ^ 2 : ℝ) : ℂ) =
          starRingEnd ℂ (fourierUnnorm (fun x ↦ f x) ξ) * fourierUnnorm (fun x ↦ f x) ξ := by
        rw [Complex.conj_mul', Complex.ofReal_pow]
      rw [hnorm, fourierUnnorm_apply, ← integral_conj, ← MeasureTheory.integral_prod_mul]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
      dsimp only [K3]
      simp only [map_mul, ← Complex.exp_conj, map_neg, Complex.conj_ofReal, Complex.conj_I,
        mul_neg, neg_neg, inner_sub_left, Complex.ofReal_sub, sub_mul]
      calc Complex.exp ((⟪q.1, ξ⟫_ℝ : ℂ) * Complex.I) * (starRingEnd ℂ) (f q.1) *
            (Complex.exp (-((⟪q.2, ξ⟫_ℝ : ℂ) * Complex.I)) * f q.2)
          = (Complex.exp ((⟪q.1, ξ⟫_ℝ : ℂ) * Complex.I) *
              Complex.exp (-((⟪q.2, ξ⟫_ℝ : ℂ) * Complex.I))) *
              ((starRingEnd ℂ) (f q.1) * f q.2) := by ring
        _ = Complex.exp (-((⟪q.2, ξ⟫_ℝ : ℂ) * Complex.I - (⟪q.1, ξ⟫_ℝ : ℂ) * Complex.I)) *
              ((starRingEnd ℂ) (f q.1) * f q.2) := by
            rw [← Complex.exp_add]; congr 2; ring
    rw [h1, MeasureTheory.integral_integral_swap hK3_int]
    have hcont_mu : Continuous (fourierMeasureUnnorm μ) := continuous_fourierMeasureUnnorm
    have hprod_int : Integrable (fun q : R4 × R4 ↦
        fourierMeasureUnnorm μ (q.2 - q.1) * (starRingEnd ℂ (f q.1) * f q.2))
        (volume.prod volume) := by
      have hdom : Integrable (fun q : R4 × R4 ↦ μ.real univ * (‖f q.1‖ * ‖f q.2‖))
          (volume.prod volume) :=
        (f.integrable.norm.mul_prod f.integrable.norm).const_mul _
      refine hdom.mono' (by fun_prop) (Filter.Eventually.of_forall fun q ↦ ?_)
      rw [norm_mul, norm_mul, Complex.norm_conj]
      exact mul_le_mul_of_nonneg_right (norm_fourierMeasureUnnorm_le (q.2 - q.1)) (by positivity)
    have hinner : ∫ q : R4 × R4, ∫ ξ : R4, K3 (ξ, q) ∂μ ∂(volume.prod volume) =
        ∫ q : R4 × R4, fourierMeasureUnnorm μ (q.2 - q.1) * (starRingEnd ℂ (f q.1) * f q.2)
          ∂(volume.prod volume) := by
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
      dsimp only [K3]
      rw [MeasureTheory.integral_mul_const, fourierMeasureUnnorm_apply]
      simp_rw [real_inner_comm (q.2 - q.1)]
    rw [hinner, MeasureTheory.integral_prod _ hprod_int]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [funcConvolution_apply,
      ← (Measure.measurePreserving_neg (volume : Measure R4)).integral_comp
        (MeasurableEquiv.neg R4).measurableEmbedding
        (fun y : R4 ↦ fourierMeasureUnnorm μ (-x - y) * g_neg y)]
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    simp only [g_neg, negSchwartzR4_apply, neg_neg, sub_neg_eq_add]
    rw [show -x + y = y - x by abel]
    ring
  have hft_cont : Continuous (fourierUnnorm (fun x ↦ f x)) :=
    continuous_fourierUnnorm_of_integrable f.integrable
  have hft_bd : ∀ ξ : R4, ‖fourierUnnorm (fun x ↦ f x) ξ‖ ≤ ∫ x : R4, ‖f x‖ := fun ξ ↦ by
    rw [fourierUnnorm_apply]
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans_eq ?_
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [norm_mul, Complex.norm_exp]; simp
  have hft2_int : Integrable (fun ξ : R4 ↦ fourierUnnorm (fun x ↦ f x) ξ ^ 2) μ := by
    refine (integrable_const ((∫ x : R4, ‖f x‖) ^ 2)).mono'
      (hft_cont.pow 2).aestronglyMeasurable (Filter.Eventually.of_forall fun ξ ↦ ?_)
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hft_bd ξ) 2
  have hL2_sq : eLpNorm (fourierUnnorm (fun x ↦ f x)) 2 μ ^ (2 : ℝ) =
      ‖∫ x : R4, starRingEnd ℂ (f x) *
        funcConvolution (fourierMeasureUnnorm μ) (fun y ↦ g_neg y) (-x)‖ₑ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hft_cont.aestronglyMeasurable, ENNReal.toReal_ofNat,
      ← ENNReal.rpow_mul, one_div_mul_cancel two_ne_zero, ENNReal.rpow_one]
    simp only [ENNReal.rpow_two, ← eNorm_pow]
    rw [← ofReal_integral_norm_eq_lintegral_eNorm hft2_int]
    have hpow_eq : ∫ ξ : R4, ‖fourierUnnorm (fun x ↦ f x) ξ ^ 2‖ ∂μ =
        ∫ ξ : R4, ‖fourierUnnorm (fun x ↦ f x) ξ‖ ^ 2 ∂μ := by
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
      dsimp only
      rw [norm_pow]
    have hft_norm_int : Integrable (fun ξ : R4 ↦ ‖fourierUnnorm (fun x ↦ f x) ξ‖ ^ 2) μ :=
      hft2_int.norm.congr (Filter.Eventually.of_forall fun ξ ↦ by simp)
    have hint_eq : ((∫ ξ : R4, ‖fourierUnnorm (fun x ↦ f x) ξ‖ ^ 2 ∂μ : ℝ) : ℂ) =
        ∫ ξ : R4, ((‖fourierUnnorm (fun x ↦ f x) ξ‖ ^ 2 : ℝ) : ℂ) ∂μ :=
      (Complex.ofRealCLM.integral_comp_comm hft_norm_int).symm
    rw [hpow_eq,
      show ∫ ξ : R4, ‖fourierUnnorm (fun x ↦ f x) ξ‖ ^ 2 ∂μ =
          ‖((∫ ξ : R4, ‖fourierUnnorm (fun x ↦ f x) ξ‖ ^ 2 ∂μ : ℝ) : ℂ)‖ by
        rw [Complex.norm_real, Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)],
      hint_eq, hsq_eq, ofReal_norm]
  have hconj_norm : eLpNorm (fun x : R4 ↦ starRingEnd ℂ (f x)) p volume =
      eLpNorm (fun x : R4 ↦ f x) p volume :=
    eLpNorm_congr_norm_ae (Complex.conjCLE.continuous.comp_aestronglyMeasurable
      f.continuous.aestronglyMeasurable) f.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ ↦ by simp)
  let Tfg : R4 → ℂ := funcConvolution (fourierMeasureUnnorm μ) (fun y ↦ g_neg y)
  have hTfg_cont : Continuous Tfg := by
    rw [continuous_iff_seqContinuous]
    intro u x₀ hu
    change Tendsto (fun n ↦ Tfg (u n)) atTop (𝓝 (Tfg x₀))
    simp_rw [Tfg, funcConvolution_apply]
    have hcont_mu : Continuous (fourierMeasureUnnorm μ) := continuous_fourierMeasureUnnorm
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun y : R4 ↦ μ.real univ * ‖g_neg y‖)
      (fun n ↦ ((hcont_mu.comp (continuous_const.sub continuous_id)).mul
        g_neg.continuous).aestronglyMeasurable)
      (g_neg.integrable.norm.const_mul _)
      (fun n ↦ Filter.Eventually.of_forall fun y ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (norm_fourierMeasureUnnorm_le (u n - y)) (norm_nonneg _))
      (Filter.Eventually.of_forall fun y ↦
        ((hcont_mu.tendsto (x₀ - y)).comp (hu.sub tendsto_const_nhds)).mul_const (g_neg y))
  have hTfg_neg : eLpNorm (fun x : R4 ↦ Tfg (-x)) p.conjExponent volume =
      eLpNorm Tfg p.conjExponent volume :=
    eLpNorm_comp_measurePreserving hTfg_cont.aestronglyMeasurable
      (Measure.measurePreserving_neg volume)
  have : p.HolderConjugate p.conjExponent := ENNReal.HolderConjugate.conjExponent hp1
  have hholder : ‖∫ x : R4, starRingEnd ℂ (f x) * Tfg (-x)‖ₑ ≤
      eLpNorm (fun x : R4 ↦ starRingEnd ℂ (f x)) p volume *
        eLpNorm (fun x : R4 ↦ Tfg (-x)) p.conjExponent volume :=
    TauCeti.enorm_integral_mul_le
  have hsq_le : eLpNorm (fourierUnnorm (fun x ↦ f x)) 2 μ ^ (2 : ℝ) ≤
      (ENNReal.ofReal Cp * eLpNorm (fun x ↦ f x) p volume) ^ (2 : ℝ) := by
    rw [hL2_sq]
    refine hholder.trans ?_
    rw [hconj_norm, hTfg_neg]
    have hconv_g := (hconv g_neg).trans_eq (by rw [eLpNorm_negSchwartzR4 f p])
    refine (mul_le_mul_of_nonneg_left hconv_g zero_le).trans ?_
    rw [ENNReal.ofReal_pow hCp.le, ENNReal.rpow_two]
    exact le_of_eq (by ring)
  exact ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2) |>.mp hsq_le

end Papers.arxiv_2204_11347

end
