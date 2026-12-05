module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaswat Mohanty, Christopher B. Cooper, Hui
   Wang, Mengning Liang, Wei Cai, "Computational Approaches to Model X-ray Photon Correlation
   Spectroscopy from Molecular Dynamics", arXiv:2204.13241v2,
   https://arxiv.org/abs/2204.13241, DOI: https://doi.org/10.1088/1361-651X/ac860c. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Papers.arxiv_2204_13241.Defs

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Bartlett Finite-Exposure XSVS Contrast and Diffusive Master-Curve Collapse

This module formalizes the Bartlett finite-exposure X-ray speckle visibility spectroscopy (XSVS)
optical contrast integral and its analytic consequences in `namespace Papers.arxiv_2204_13241`
for Mohanty, Cooper, Wang, Liang, and Cai, *Computational Approaches to Model X-ray Photon
Correlation Spectroscopy from Molecular Dynamics*, `arXiv:2204.13241v2`
(`XPCS_paper.tex`).

## Main declarations

- **Finite-exposure XSVS contrast**: `xsvsExposureContrast`, `xsvsExposureContrast_def`,
  `xsvsExposureContrast_zero_beta`, `xsvsExposureContrast_zero_exposure`,
  `xsvsExposureContrast_eq_unit_integral`.
- **Bartlett derivation from the Siegert relation**: `bartlett_exposure_mean`,
  `bartlett_exposure_contrast`, `exists_bartlett_exposure_contrast_witness`.
- **Limits, monotonicity, closed form, and master-curve collapse**:
  `tendsto_xsvsExposureContrast_nhdsWithin_zero`, `antitoneOn_xsvsExposureContrast`,
  `xsvsExposureContrast_mono_field`, `xsvsExposureContrast_exp_neg`,
  `xsvsExposureContrast_multiMode_eq_master_curve`, `xsvsExposureContrast_multiMode_collapse`.
- **Diffusive relaxation rate and contrast**: `diffusiveDecayRate_div_norm_sq`,
  `xsvsExposureContrast_diffusive`, `xsvsExposureContrast_antitone_diffusivity`.
- **Printed-index discrepancy verification (`eq:beta_alt_int`)**: `literal_eq_beta_alt_int_eval`,
  `xsvsExposureContrast_diffusive_lt_literal_eq_beta_alt_int`,
  `exists_literal_eq_beta_alt_int_ne`, `not_forall_eq_literal_eq_beta_alt_int`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2204_13241

open Filter MeasureTheory Set
open scoped Topology

/-! ### 1. Finite-Exposure XSVS Contrast and Bartlett Derivation -/

/-- Finite-exposure XSVS optical contrast `β_Δ`:
`2 * β₀ * ∫ t in 0..Δt, (1 - t / Δt) * ‖F_hat t‖ ^ 2 / Δt`. -/
noncomputable def xsvsExposureContrast (β₀ : ℝ) (F_hat : ℝ → ℂ) (Δt : ℝ) : ℝ :=
  2 * β₀ * ∫ t in (0 : ℝ)..Δt, (1 - t / Δt) * ‖F_hat t‖ ^ 2 / Δt

theorem xsvsExposureContrast_def (β₀ : ℝ) (F_hat : ℝ → ℂ) (Δt : ℝ) :
    xsvsExposureContrast β₀ F_hat Δt =
      2 * β₀ * ∫ t in (0 : ℝ)..Δt, (1 - t / Δt) * ‖F_hat t‖ ^ 2 / Δt := by
  unfold xsvsExposureContrast; rfl

@[simp, grind =]
theorem xsvsExposureContrast_zero_beta (F_hat : ℝ → ℂ) (Δt : ℝ) :
    xsvsExposureContrast 0 F_hat Δt = 0 := by
  simp [xsvsExposureContrast_def]

@[simp, grind =]
theorem xsvsExposureContrast_zero_exposure (β₀ : ℝ) (F_hat : ℝ → ℂ) :
    xsvsExposureContrast β₀ F_hat 0 = 0 := by
  simp [xsvsExposureContrast_def]

/-- Rescaling `t = u * Δt` (`0 < Δt`) expresses `xsvsExposureContrast` as a fixed-domain integral
over `[0, 1]`: `2 * β₀ * ∫ u in 0..1, (1 - u) * ‖F_hat (u * Δt)‖ ^ 2`. -/
theorem xsvsExposureContrast_eq_unit_integral (β₀ : ℝ) (F_hat : ℝ → ℂ)
    {Δt : ℝ} (hΔt : 0 < Δt) :
    xsvsExposureContrast β₀ F_hat Δt =
      2 * β₀ * ∫ u in (0 : ℝ)..1, (1 - u) * ‖F_hat (u * Δt)‖ ^ 2 := by
  rw [xsvsExposureContrast_def]
  have hsub : (fun u : ℝ ↦ (1 - u) * ‖F_hat (u * Δt)‖ ^ 2) =
      fun u : ℝ ↦ (1 - u * Δt / Δt) * ‖F_hat (u * Δt)‖ ^ 2 := by
    ext u; rw [mul_div_cancel_right₀ u hΔt.ne']
  rw [hsub,
    intervalIntegral.integral_comp_mul_right (fun t ↦ (1 - t / Δt) * ‖F_hat t‖ ^ 2) hΔt.ne',
    zero_mul, one_mul, smul_eq_mul, ← intervalIntegral.integral_const_mul Δt⁻¹]
  congr 1
  exact intervalIntegral.integral_congr fun t _ ↦ by ring

private lemma bartlett_double_integral_even {g : ℝ → ℝ} (hg : Continuous g)
    (heven : ∀ u : ℝ, g (-u) = g u) (T : ℝ) :
    (∫ s in (0 : ℝ)..T, ∫ t in (0 : ℝ)..T, g (t - s)) =
      2 * ∫ u in (0 : ℝ)..T, (T - u) * g u := by
  let G : ℝ → ℝ := fun x ↦ ∫ u in (0 : ℝ)..x, g u
  let H : ℝ → ℝ := fun x ↦ ∫ u in (0 : ℝ)..x, u * g u
  have hG_deriv : ∀ x : ℝ, HasDerivAt G (g x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have hG_cont : Continuous G :=
    (intervalIntegral.differentiable_integral_of_continuous hg).continuous
  have hug_cont : Continuous (fun u : ℝ ↦ u * g u) := continuous_id.mul hg
  have hH_deriv : ∀ x : ℝ, HasDerivAt H (x * g x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (hug_cont.intervalIntegrable _ _)
      hug_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hug_cont.continuousAt
  have hK_deriv : ∀ x : ℝ, HasDerivAt (fun s ↦ s * G s - H s) (G x) x := fun x ↦ by
    refine (((hasDerivAt_id' x).mul (hG_deriv x)).sub (hH_deriv x)).congr_deriv ?_
    ring
  have hG_int : ∫ s in (0 : ℝ)..T, G s = T * G T - H T := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hK_deriv x)
      (hG_cont.intervalIntegrable _ _)]
    simp [G, H]
  have hG_odd : ∀ s : ℝ, G (-s) = -G s := by
    intro s
    have hcomp := intervalIntegral.integral_comp_neg g (a := 0) (b := s)
    simp only [neg_zero, heven] at hcomp
    rw [intervalIntegral.integral_symm 0 (-s)] at hcomp
    change G s = -G (-s) at hcomp
    linarith
  have hinner : ∀ s : ℝ, (∫ t in (0 : ℝ)..T, g (t - s)) = G s + G (T - s) := by
    intro s
    rw [intervalIntegral.integral_comp_sub_right g s, zero_sub,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hg.intervalIntegrable (-s) 0) (hg.intervalIntegrable 0 (T - s)),
      intervalIntegral.integral_symm 0 (-s)]
    change -G (-s) + G (T - s) = G s + G (T - s)
    rw [hG_odd s, neg_neg]
  simp_rw [hinner]
  have hshift : (∫ s in (0 : ℝ)..T, G (T - s)) = ∫ s in (0 : ℝ)..T, G s := by
    rw [intervalIntegral.integral_comp_sub_left G T, sub_self, sub_zero]
  have hG_sub_int : IntervalIntegrable (fun s : ℝ ↦ G (T - s)) volume 0 T :=
    (hG_cont.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (hG_cont.intervalIntegrable _ _) hG_sub_int,
    hshift, ← two_mul, hG_int]
  have hrhs : ∫ u in (0 : ℝ)..T, (T - u) * g u = T * G T - H T := by
    have hexp : (fun u : ℝ ↦ (T - u) * g u) = fun u ↦ T * g u - u * g u := by ext u; ring
    have hTg_int : IntervalIntegrable (fun u : ℝ ↦ T * g u) volume 0 T :=
      (hg.const_mul T).intervalIntegrable _ _
    rw [hexp, intervalIntegral.integral_sub hTg_int (hug_cont.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul]
  rw [hrhs]

/-- **Mean Finite-Exposure Intensity**: for a process `I` on `[0, Δt]` (`0 < Δt`) with constant
mean `μ` and product integrability on `[0, Δt] × Ω`, the exposure-integrated intensity
`∫ s in 0..Δt, I s ω` has expectation `μ * Δt`. -/
theorem bartlett_exposure_mean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {I : ℝ → Ω → ℝ} {Δt μ : ℝ}
    (hΔt : 0 < Δt)
    (hint₁ : Integrable (fun p : ℝ × Ω ↦ I p.1 p.2) ((volume.restrict (Icc 0 Δt)).prod P))
    (hmean : ∀ s ∈ Icc 0 Δt, ∫ ω, I s ω ∂P = μ) :
    ∫ ω, (∫ s in (0 : ℝ)..Δt, I s ω) ∂P = μ * Δt := by
  have _ : Fact (0 ≤ Δt) := ⟨hΔt.le⟩
  have hrewrite : (fun ω ↦ ∫ s in (0 : ℝ)..Δt, I s ω) =
      fun ω ↦ ∫ s in Icc 0 Δt, I s ω := by
    ext ω
    rw [intervalIntegral.integral_of_le hΔt.le, integral_Icc_eq_integral_Ioc]
  rw [hrewrite, ← integral_prod_symm _ hint₁, integral_prod _ hint₁,
    setIntegral_congr_fun measurableSet_Icc (fun s hs ↦ hmean s hs), setIntegral_const,
    Real.volume_real_Icc_of_le hΔt.le, sub_zero, smul_eq_mul, mul_comm]

/-- **Bartlett Finite-Exposure XSVS Contrast Derivation**: for a stationary intensity process `I`
on `[0, Δt]` (`0 < Δt`) with positive mean `μ` satisfying the Siegert relation with continuous
even-modulus `F_hat`, the optical contrast `(𝔼[I_Δ²] - 𝔼[I_Δ]²) / 𝔼[I_Δ]²` of
`I_Δ(ω) = ∫₀^{Δt} I(s, ω) ds` equals `xsvsExposureContrast β₀ F_hat Δt`. -/
theorem bartlett_exposure_contrast {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {I : ℝ → Ω → ℝ} {Δt μ β₀ : ℝ} {F_hat : ℝ → ℂ}
    (hΔt : 0 < Δt)
    (hint₁ : Integrable (fun p : ℝ × Ω ↦ I p.1 p.2) ((volume.restrict (Icc 0 Δt)).prod P))
    (hint₂ : Integrable (fun q : (ℝ × ℝ) × Ω ↦ I q.1.1 q.2 * I q.1.2 q.2)
      (((volume.restrict (Icc 0 Δt)).prod (volume.restrict (Icc 0 Δt))).prod P))
    (hμ_pos : 0 < μ)
    (hmean : ∀ s ∈ Icc 0 Δt, ∫ ω, I s ω ∂P = μ)
    (hcont : Continuous F_hat)
    (hsym : ∀ u : ℝ, ‖F_hat (-u)‖ = ‖F_hat u‖)
    (hsiegert : ∀ s ∈ Icc 0 Δt, ∀ t ∈ Icc 0 Δt,
      ∫ ω, I s ω * I t ω ∂P = μ ^ 2 * (1 + β₀ * ‖F_hat (t - s)‖ ^ 2)) :
    (∫ ω, (∫ s in (0 : ℝ)..Δt, I s ω) ^ 2 ∂P -
        (∫ ω, (∫ s in (0 : ℝ)..Δt, I s ω) ∂P) ^ 2) /
      (∫ ω, (∫ s in (0 : ℝ)..Δt, I s ω) ∂P) ^ 2 =
      xsvsExposureContrast β₀ F_hat Δt := by
  let ν : Measure ℝ := volume.restrict (Icc 0 Δt)
  have _ : Fact (0 ≤ Δt) := ⟨hΔt.le⟩
  have hmean_IΔ := bartlett_exposure_mean hΔt hint₁ hmean
  have hsq_eq : (fun ω ↦ (∫ s in (0 : ℝ)..Δt, I s ω) ^ 2) =
      fun ω ↦ ∫ z : ℝ × ℝ, I z.1 ω * I z.2 ω ∂(ν.prod ν) := by
    ext ω
    rw [intervalIntegral.integral_of_le hΔt.le, ← integral_Icc_eq_integral_Ioc, sq,
      ← integral_prod_mul (μ := ν) (ν := ν) (fun s ↦ I s ω) (fun t ↦ I t ω)]
  have hg_cont : Continuous (fun u : ℝ ↦ ‖F_hat u‖ ^ 2) := hcont.norm.pow 2
  have hker_cont : Continuous (fun z : ℝ × ℝ ↦ μ ^ 2 * (1 + β₀ * ‖F_hat (z.2 - z.1)‖ ^ 2)) := by
    fun_prop
  have hprod_rest : ν.prod ν = volume.restrict (Icc 0 Δt ×ˢ Icc 0 Δt) :=
    Measure.prod_restrict (Icc 0 Δt) (Icc 0 Δt)
  have hker_int : Integrable (fun z : ℝ × ℝ ↦ μ ^ 2 * (1 + β₀ * ‖F_hat (z.2 - z.1)‖ ^ 2))
      (ν.prod ν) := by
    rw [hprod_rest]
    exact hker_cont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hsecond : ∫ ω, (∫ s in (0 : ℝ)..Δt, I s ω) ^ 2 ∂P =
      μ ^ 2 * Δt ^ 2 +
        2 * μ ^ 2 * β₀ * ∫ t in (0 : ℝ)..Δt, (Δt - t) * ‖F_hat t‖ ^ 2 := by
    rw [hsq_eq, ← integral_prod_symm _ hint₂, integral_prod _ hint₂]
    have hcongr : ∫ z : ℝ × ℝ, (∫ ω, I z.1 ω * I z.2 ω ∂P) ∂(ν.prod ν) =
        ∫ z : ℝ × ℝ, μ ^ 2 * (1 + β₀ * ‖F_hat (z.2 - z.1)‖ ^ 2) ∂(ν.prod ν) := by
      rw [hprod_rest]
      exact setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc)
        fun z hz ↦ hsiegert z.1 hz.1 z.2 hz.2
    rw [hcongr, integral_prod _ hker_int]
    have hto_int : (∫ s, (∫ t, μ ^ 2 * (1 + β₀ * ‖F_hat (t - s)‖ ^ 2) ∂ν) ∂ν) =
        ∫ s in (0 : ℝ)..Δt, ∫ t in (0 : ℝ)..Δt,
          μ ^ 2 * (1 + β₀ * ‖F_hat (t - s)‖ ^ 2) := by
      change (∫ s in Icc 0 Δt, ∫ t in Icc 0 Δt,
          μ ^ 2 * (1 + β₀ * ‖F_hat (t - s)‖ ^ 2)) = _
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hΔt.le]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hΔt.le]
    rw [hto_int]
    have hinner_split : ∀ s : ℝ,
        (∫ t in (0 : ℝ)..Δt, μ ^ 2 * (1 + β₀ * ‖F_hat (t - s)‖ ^ 2)) =
          μ ^ 2 * Δt + μ ^ 2 * β₀ * ∫ t in (0 : ℝ)..Δt, ‖F_hat (t - s)‖ ^ 2 := by
      intro s
      have hts_cont : Continuous (fun t : ℝ ↦ ‖F_hat (t - s)‖ ^ 2) :=
        hg_cont.comp (continuous_id.sub continuous_const)
      have hexp : (fun t : ℝ ↦ μ ^ 2 * (1 + β₀ * ‖F_hat (t - s)‖ ^ 2)) =
          fun t ↦ μ ^ 2 + (μ ^ 2 * β₀) * ‖F_hat (t - s)‖ ^ 2 := by ext t; ring
      rw [hexp, intervalIntegral.integral_add intervalIntegrable_const
        ((hts_cont.const_mul _).intervalIntegrable _ _),
        intervalIntegral.integral_const, sub_zero, smul_eq_mul,
        intervalIntegral.integral_const_mul]
      ring
    simp_rw [hinner_split]
    have hout_cont : Continuous (fun s : ℝ ↦ ∫ t in (0 : ℝ)..Δt, ‖F_hat (t - s)‖ ^ 2) := by
      refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 Δt
      fun_prop
    rw [intervalIntegral.integral_add intervalIntegrable_const
      ((hout_cont.const_mul _).intervalIntegrable _ _),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      intervalIntegral.integral_const_mul,
      bartlett_double_integral_even hg_cont (fun u ↦ by rw [hsym u]) Δt]
    ring
  rw [hsecond, hmean_IΔ, xsvsExposureContrast_def]
  have hpull : (∫ t in (0 : ℝ)..Δt, (1 - t / Δt) * ‖F_hat t‖ ^ 2 / Δt) =
      (1 / Δt ^ 2) * ∫ t in (0 : ℝ)..Δt, (Δt - t) * ‖F_hat t‖ ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    field_simp [hΔt.ne']
  rw [hpull]
  field_simp [hμ_pos.ne', hΔt.ne']
  ring

/-- **Non-Vacuity Witness for `bartlett_exposure_contrast`**: the standard exponential speckle
intensity law `ProbabilityTheory.expMeasure 1` on `ℝ` with `I _ ω = ω`, `Δt = 1`, `μ = 1`,
`β₀ = 1`, and `F_hat _ = 1` satisfies all joint hypotheses of `bartlett_exposure_contrast`
simultaneously and yields the contrast identity. -/
theorem exists_bartlett_exposure_contrast_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (I : ℝ → Ω → ℝ)
      (Δt μ β₀ : ℝ) (F_hat : ℝ → ℂ),
      IsProbabilityMeasure P ∧ Nontrivial Ω ∧
      0 < Δt ∧ 0 < μ ∧ 0 < β₀ ∧
      Integrable (fun p : ℝ × Ω ↦ I p.1 p.2) ((volume.restrict (Icc 0 Δt)).prod P) ∧
      Integrable (fun q : (ℝ × ℝ) × Ω ↦ I q.1.1 q.2 * I q.1.2 q.2)
        (((volume.restrict (Icc 0 Δt)).prod (volume.restrict (Icc 0 Δt))).prod P) ∧
      (∀ s ∈ Icc 0 Δt, ∫ ω, I s ω ∂P = μ) ∧
      Continuous F_hat ∧
      (∀ u : ℝ, ‖F_hat (-u)‖ = ‖F_hat u‖) ∧
      (∀ s ∈ Icc 0 Δt, ∀ t ∈ Icc 0 Δt,
        ∫ ω, I s ω * I t ω ∂P = μ ^ 2 * (1 + β₀ * ‖F_hat (t - s)‖ ^ 2)) ∧
      (∫ ω, (∫ s in (0 : ℝ)..Δt, I s ω) ^ 2 ∂P -
          (∫ ω, (∫ s in (0 : ℝ)..Δt, I s ω) ∂P) ^ 2) /
        (∫ ω, (∫ s in (0 : ℝ)..Δt, I s ω) ∂P) ^ 2 =
        xsvsExposureContrast β₀ F_hat Δt := by
  refine ⟨ℝ, inferInstance, ProbabilityTheory.expMeasure 1, fun _ ω ↦ ω, 1, 1, 1, fun _ ↦ 1, ?_⟩
  have hprob : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  have hint1_base : Integrable (fun ω : ℝ ↦ ω) (ProbabilityTheory.expMeasure 1) := by
    simpa only [pow_one] using TauCeti.Probability.integrable_pow_expMeasure zero_lt_one 1
  have hint2_base : Integrable (fun ω : ℝ ↦ ω * ω) (ProbabilityTheory.expMeasure 1) := by
    simpa only [sq] using TauCeti.Probability.integrable_pow_expMeasure zero_lt_one 2
  have hint₁ : Integrable (fun p : ℝ × ℝ ↦ p.2)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (ProbabilityTheory.expMeasure 1)) :=
    hint1_base.comp_snd _
  have hint₂ : Integrable (fun q : (ℝ × ℝ) × ℝ ↦ q.2 * q.2)
      (((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1))).prod
        (ProbabilityTheory.expMeasure 1)) :=
    hint2_base.comp_snd _
  have hmean : ∀ s ∈ Icc (0 : ℝ) 1,
      ∫ ω : ℝ, ω ∂(ProbabilityTheory.expMeasure 1) = 1 := fun _ _ ↦ by
    rw [TauCeti.Probability.integral_id_expMeasure zero_lt_one, inv_one]
  have hcont : Continuous (fun _ : ℝ ↦ (1 : ℂ)) := continuous_const
  have hsym : ∀ u : ℝ, ‖(fun _ : ℝ ↦ (1 : ℂ)) (-u)‖ = ‖(fun _ : ℝ ↦ (1 : ℂ)) u‖ :=
    fun _ ↦ rfl
  have hsiegert : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ∫ ω : ℝ, ω * ω ∂(ProbabilityTheory.expMeasure 1) =
        1 ^ 2 * (1 + 1 * ‖(fun _ : ℝ ↦ (1 : ℂ)) (t - s)‖ ^ 2) := fun _ _ _ _ ↦ by
    have hsq : (fun ω : ℝ ↦ ω * ω) = fun ω : ℝ ↦ ω ^ 2 := by ext ω; ring
    rw [hsq, TauCeti.Probability.integral_sq_expMeasure zero_lt_one]
    norm_num
  exact ⟨hprob, inferInstance, zero_lt_one, zero_lt_one, zero_lt_one, hint₁, hint₂, hmean,
    hcont, hsym, hsiegert,
    bartlett_exposure_contrast zero_lt_one hint₁ hint₂ zero_lt_one hmean hcont hsym hsiegert⟩

/-! ### 2. Short-Pulse Limit, Monotonicity, Closed Form, and Master-Curve Collapse -/

private lemma integral_one_sub_unit : ∫ u in (0 : ℝ)..1, (1 - u) = 1 / 2 := by
  have hderiv : ∀ u : ℝ, HasDerivAt (fun x : ℝ ↦ x - x ^ 2 / 2) (1 - u) u := fun u ↦ by
    refine ((hasDerivAt_id' u).sub ((hasDerivAt_pow 2 u).div_const 2)).congr_deriv ?_
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hderiv u)
    ((continuous_const.sub continuous_id).intervalIntegrable _ _)]
  ring

/-- **Short-Pulse Limit of XSVS Contrast**: if `F_hat` is continuous and normalized so that
`‖F_hat 0‖ = 1`, then `xsvsExposureContrast β₀ F_hat Δt → β₀` as `Δt → 0⁺`. -/
theorem tendsto_xsvsExposureContrast_nhdsWithin_zero (β₀ : ℝ) {F_hat : ℝ → ℂ}
    (hcont : Continuous F_hat) (hzero : ‖F_hat 0‖ = 1) :
    Tendsto (xsvsExposureContrast β₀ F_hat) (𝓝[>] 0) (𝓝 β₀) := by
  let ψ : ℝ → ℝ := fun Δt ↦ 2 * β₀ * ∫ u in (0 : ℝ)..1, (1 - u) * ‖F_hat (u * Δt)‖ ^ 2
  have hψ_cont : Continuous ψ := by
    refine continuous_const.mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1)
    fun_prop
  have hψ_zero : ψ 0 = β₀ := by
    dsimp only [ψ]
    simp only [mul_zero, hzero, one_pow, mul_one, integral_one_sub_unit]
    ring
  have htend : Tendsto ψ (𝓝[>] 0) (𝓝 β₀) := by
    rw [← hψ_zero]
    exact hψ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with Δt hΔt
  exact (xsvsExposureContrast_eq_unit_integral β₀ F_hat hΔt).symm

/-- **Exposure-Duration Monotonicity of XSVS Contrast**: if `0 ≤ β₀`, `F_hat` is continuous, and
`τ ↦ ‖F_hat τ‖ ^ 2` is antitone on `[0, ∞)`, then `xsvsExposureContrast β₀ F_hat` is antitone on
`(0, ∞)`. -/
theorem antitoneOn_xsvsExposureContrast {β₀ : ℝ} (hβ : 0 ≤ β₀) {F_hat : ℝ → ℂ}
    (hcont : Continuous F_hat)
    (hanti : AntitoneOn (fun τ : ℝ ↦ ‖F_hat τ‖ ^ 2) (Ici 0)) :
    AntitoneOn (xsvsExposureContrast β₀ F_hat) (Ioi 0) := by
  intro Δt₁ hΔt₁ Δt₂ hΔt₂ hle
  rw [xsvsExposureContrast_eq_unit_integral β₀ F_hat hΔt₂,
    xsvsExposureContrast_eq_unit_integral β₀ F_hat hΔt₁]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity : 0 ≤ 2 * β₀)
  refine intervalIntegral.integral_mono_on zero_le_one
    ((by fun_prop : Continuous fun u : ℝ ↦ (1 - u) * ‖F_hat (u * Δt₂)‖ ^ 2).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun u : ℝ ↦ (1 - u) * ‖F_hat (u * Δt₁)‖ ^ 2).intervalIntegrable _ _)
    fun u hu ↦ ?_
  have hu0 : 0 ≤ u := hu.1
  have hu1 : 0 ≤ 1 - u := sub_nonneg.mpr hu.2
  exact mul_le_mul_of_nonneg_left
    (hanti (mul_nonneg hu0 hΔt₁.out.le) (mul_nonneg hu0 hΔt₂.out.le)
      (mul_le_mul_of_nonneg_left hle hu0))
    hu1

/-- **Correlation-Decay Monotonicity of XSVS Contrast**: faster decay of the normalized
intermediate scattering function (`‖F₂ τ‖ ≤ ‖F₁ τ‖` on `[0, Δt]`) yields lower finite-exposure
XSVS contrast (`0 ≤ β₀`, `0 < Δt`). -/
theorem xsvsExposureContrast_mono_field {β₀ Δt : ℝ} (hβ : 0 ≤ β₀) (hΔt : 0 < Δt)
    {F₁ F₂ : ℝ → ℂ} (hcont₁ : Continuous F₁) (hcont₂ : Continuous F₂)
    (hle : ∀ τ ∈ Icc 0 Δt, ‖F₂ τ‖ ≤ ‖F₁ τ‖) :
    xsvsExposureContrast β₀ F₂ Δt ≤ xsvsExposureContrast β₀ F₁ Δt := by
  rw [xsvsExposureContrast_def, xsvsExposureContrast_def]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity : 0 ≤ 2 * β₀)
  refine intervalIntegral.integral_mono_on hΔt.le
    ((by fun_prop : Continuous fun t : ℝ ↦ (1 - t / Δt) * ‖F₂ t‖ ^ 2 / Δt).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun t : ℝ ↦ (1 - t / Δt) * ‖F₁ t‖ ^ 2 / Δt).intervalIntegrable _ _)
    fun t ht ↦ ?_
  have hw_nonneg : 0 ≤ 1 - t / Δt := by
    rw [sub_nonneg, div_le_one hΔt]
    exact ht.2
  have hsq_le : ‖F₂ t‖ ^ 2 ≤ ‖F₁ t‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hle t ht) 2
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_le hw_nonneg) hΔt.le

/-- **Closed-Form Diffusive XSVS Exposure Contrast**: for single-exponential diffusive decay
`F_hat(τ) = exp(-Γ τ)` (`0 < Γ`, `0 < Δt`),
`xsvsExposureContrast β₀ (fun τ ↦ exp(-Γ τ)) Δt = β₀ * (exp(-2 Γ Δt) - 1 + 2 Γ Δt) / (2 (Γ Δt)²)`.
-/
theorem xsvsExposureContrast_exp_neg (β₀ : ℝ) {Γ Δt : ℝ} (hΓ : 0 < Γ) (hΔt : 0 < Δt) :
    xsvsExposureContrast β₀ (fun τ : ℝ ↦ (Real.exp (-Γ * τ) : ℂ)) Δt =
      β₀ * (Real.exp (-2 * Γ * Δt) - 1 + 2 * Γ * Δt) / (2 * (Γ * Δt) ^ 2) := by
  rw [xsvsExposureContrast_eq_unit_integral β₀ _ hΔt]
  let a : ℝ := 2 * Γ * Δt
  have ha : 0 < a := by positivity
  have hint_eq : (fun u : ℝ ↦ (1 - u) * ‖(Real.exp (-Γ * (u * Δt)) : ℂ)‖ ^ 2) =
      fun u ↦ (1 - u) * Real.exp (-a * u) := by
    ext u
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, sq, ← Real.exp_add]
    congr 2
    dsimp only [a]
    ring
  rw [intervalIntegral.integral_congr fun u _ ↦ congrFun hint_eq u]
  let A : ℝ → ℝ := fun u ↦ ((a * u - a + 1) * Real.exp (-a * u)) / a ^ 2
  have hA_deriv : ∀ u : ℝ, HasDerivAt A ((1 - u) * Real.exp (-a * u)) u := by
    intro u
    have hp : HasDerivAt (fun x : ℝ ↦ a * x - a + 1) a u := by
      refine ((((hasDerivAt_id' u).const_mul a).sub_const a).add_const 1).congr_deriv ?_
      ring
    have he : HasDerivAt (fun x : ℝ ↦ Real.exp (-(a * x))) (-a * Real.exp (-(a * u))) u := by
      refine (((hasDerivAt_id' u).const_mul a).neg.exp).congr_deriv ?_
      simp only [Pi.neg_apply]
      ring
    have he' : HasDerivAt (fun x : ℝ ↦ Real.exp (-a * x)) (-a * Real.exp (-a * u)) u := by
      simpa only [neg_mul] using he
    refine ((hp.mul he').div_const (a ^ 2)).congr_deriv ?_
    field_simp [ha.ne']
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hA_deriv u)
    ((by fun_prop : Continuous fun u : ℝ ↦ (1 - u) * Real.exp (-a * u)).intervalIntegrable _ _)]
  dsimp only [A, a]
  simp only [mul_one, mul_zero, zero_sub, Real.exp_zero]
  have hexp : -(2 * Γ * Δt) = -2 * Γ * Δt := by ring
  rw [hexp]
  field_simp [hΓ.ne', hΔt.ne']
  ring

/-- **$M$-Mode Master Curve Formula**: for `M > 0`, normalizing the `M`-mode finite-exposure XSVS
contrast `xsvsExposureContrast (1 / M) F_hat Δt` by `1 / M` yields the `M`-independent master
curve `2 * ∫ t in 0..Δt, (1 - t / Δt) * ‖F_hat t‖ ^ 2 / Δt`. -/
theorem xsvsExposureContrast_multiMode_eq_master_curve {M : ℕ} (hM : 0 < M)
    (F_hat : ℝ → ℂ) (Δt : ℝ) :
    xsvsExposureContrast (1 / (M : ℝ)) F_hat Δt / (1 / (M : ℝ)) =
      2 * ∫ t in (0 : ℝ)..Δt, (1 - t / Δt) * ‖F_hat t‖ ^ 2 / Δt := by
  have hM_ne : (1 / (M : ℝ)) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr hM.ne')
  rw [xsvsExposureContrast_def]
  field_simp [hM_ne]

/-- **$M$-Mode Master-Curve Collapse**: for every `M > 0`, the normalized finite-exposure XSVS
contrast `β_Δ / β₀` with `β₀ = 1 / M` equals the single-mode (`β₀ = 1`) normalized curve. -/
theorem xsvsExposureContrast_multiMode_collapse {M : ℕ} (hM : 0 < M)
    (F_hat : ℝ → ℂ) (Δt : ℝ) :
    xsvsExposureContrast (1 / (M : ℝ)) F_hat Δt / (1 / (M : ℝ)) =
      xsvsExposureContrast 1 F_hat Δt / 1 := by
  rw [xsvsExposureContrast_multiMode_eq_master_curve hM, xsvsExposureContrast_def]
  ring

/-! ### 3. Diffusive Decay Rate and 3D Diffusive XSVS Contrast -/

private lemma diffusiveDecayRate_pos {D : ℝ} {q : EuclideanSpace ℝ (Fin 3)}
    (hD : 0 < D) (hq : q ≠ 0) : 0 < diffusiveDecayRate D q := by
  rw [diffusiveDecayRate_def]
  exact mul_pos hD (pow_pos (norm_pos_iff.mpr hq) 2)

/-- Exact diffusivity extraction `Γ(q) / ‖q‖^2 = D` for every nonzero wavevector `q ≠ 0`. -/
theorem diffusiveDecayRate_div_norm_sq (D : ℝ) {q : EuclideanSpace ℝ (Fin 3)} (hq : q ≠ 0) :
    diffusiveDecayRate D q / ‖q‖ ^ 2 = D := by
  rw [diffusiveDecayRate_def, mul_div_cancel_right₀ D (pow_ne_zero 2 (norm_ne_zero_iff.mpr hq))]

/-- **Closed-Form 3D Diffusive XSVS Contrast**: for `0 < D`, `q ≠ 0`, and `0 < Δt`, the Bartlett
finite-exposure XSVS contrast of a diffusive mode with rate `Γ = diffusiveDecayRate D q` evaluates
in closed form. -/
theorem xsvsExposureContrast_diffusive (β₀ : ℝ) {D Δt : ℝ} {q : EuclideanSpace ℝ (Fin 3)}
    (hD : 0 < D) (hq : q ≠ 0) (hΔt : 0 < Δt) :
    xsvsExposureContrast β₀ (fun τ : ℝ ↦ (Real.exp (-diffusiveDecayRate D q * τ) : ℂ)) Δt =
      β₀ * (Real.exp (-2 * diffusiveDecayRate D q * Δt) - 1 +
          2 * diffusiveDecayRate D q * Δt) /
        (2 * (diffusiveDecayRate D q * Δt) ^ 2) :=
  xsvsExposureContrast_exp_neg β₀ (diffusiveDecayRate_pos hD hq) hΔt

/-- **Thermal / Diffusivity Monotonicity of XSVS Contrast**: increasing the diffusion constant
`D₁ ≤ D₂` lowers the finite-exposure XSVS contrast (`0 ≤ β₀`, `0 < Δt`). -/
theorem xsvsExposureContrast_antitone_diffusivity {β₀ Δt D₁ D₂ : ℝ} (hβ : 0 ≤ β₀) (hΔt : 0 < Δt)
    (hD : D₁ ≤ D₂) (q : EuclideanSpace ℝ (Fin 3)) :
    xsvsExposureContrast β₀ (fun τ : ℝ ↦ (Real.exp (-diffusiveDecayRate D₂ q * τ) : ℂ)) Δt ≤
      xsvsExposureContrast β₀ (fun τ : ℝ ↦ (Real.exp (-diffusiveDecayRate D₁ q * τ) : ℂ)) Δt := by
  refine xsvsExposureContrast_mono_field hβ hΔt (by fun_prop) (by fun_prop) fun τ hτ ↦ ?_
  rw [Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
  have hΓ : diffusiveDecayRate D₁ q ≤ diffusiveDecayRate D₂ q := by
    rw [diffusiveDecayRate_def, diffusiveDecayRate_def]
    exact mul_le_mul_of_nonneg_right hD (sq_nonneg ‖q‖)
  have hmul : diffusiveDecayRate D₁ q * τ ≤ diffusiveDecayRate D₂ q * τ :=
    mul_le_mul_of_nonneg_right hΓ hτ.1
  linarith

/-! ### 4. Printed-Index Discrepancy Verification (`eq:beta_alt_int`) -/

/-- **Evaluation of the Literal Printed XSVS Integrand**: if the argument `τ` of `F_hat` is held
fixed rather than set equal to the integration variable `t`, then for every `Δt ≠ 0` the integral
collapses to the exposure-independent constant `β₀ * ‖F_hat τ‖ ^ 2`. -/
theorem literal_eq_beta_alt_int_eval (β₀ : ℝ) (F_hat : ℝ → ℂ) (τ : ℝ)
    {Δt : ℝ} (hΔt : Δt ≠ 0) :
    2 * β₀ * ∫ t in (0 : ℝ)..Δt, (1 - t / Δt) * ‖F_hat τ‖ ^ 2 / Δt =
      β₀ * ‖F_hat τ‖ ^ 2 := by
  have hpull : (∫ t in (0 : ℝ)..Δt, (1 - t / Δt) * ‖F_hat τ‖ ^ 2 / Δt) =
      (‖F_hat τ‖ ^ 2 / Δt) * ∫ t in (0 : ℝ)..Δt, (1 - t / Δt) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    ring
  have hderiv : ∀ t : ℝ, HasDerivAt (fun x : ℝ ↦ x - x ^ 2 / (2 * Δt)) (1 - t / Δt) t := fun t ↦ by
    refine ((hasDerivAt_id' t).sub ((hasDerivAt_pow 2 t).div_const (2 * Δt))).congr_deriv ?_
    field_simp [hΔt]
    ring
  have hint : ∫ t in (0 : ℝ)..Δt, (1 - t / Δt) = Δt / 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
      ((continuous_const.sub (continuous_id.div_const Δt)).intervalIntegrable _ _)]
    field_simp [hΔt]
    ring
  rw [hpull, hint]
  field_simp [hΔt]

/-- **Strict Discrepancy of the Literal Printed Integrand**: for any `0 < β₀`, `0 < D`, `q ≠ 0`,
and `0 < Δt`, the true Bartlett finite-exposure contrast for diffusive decay
`F_hat u = exp(-diffusiveDecayRate D q * u)` is strictly less than the literal printed integral
evaluated with frozen argument `τ = 0`. -/
theorem xsvsExposureContrast_diffusive_lt_literal_eq_beta_alt_int
    {β₀ D Δt : ℝ} {q : EuclideanSpace ℝ (Fin 3)}
    (hβ : 0 < β₀) (hD : 0 < D) (hq : q ≠ 0) (hΔt : 0 < Δt) :
    let F_hat : ℝ → ℂ := fun u ↦ (Real.exp (-diffusiveDecayRate D q * u) : ℂ)
    xsvsExposureContrast β₀ F_hat Δt <
      2 * β₀ * ∫ t in (0 : ℝ)..Δt, (1 - t / Δt) * ‖F_hat 0‖ ^ 2 / Δt := by
  intro F_hat
  have hΓ : 0 < diffusiveDecayRate D q := diffusiveDecayRate_pos hD hq
  rw [literal_eq_beta_alt_int_eval β₀ F_hat 0 hΔt.ne',
    xsvsExposureContrast_eq_unit_integral β₀ F_hat hΔt]
  have hF0 : ‖F_hat 0‖ ^ 2 = 1 := by
    simp [F_hat]
  rw [hF0, mul_one]
  have hint_lt :
      (∫ u in (0 : ℝ)..1, (1 - u) * ‖F_hat (u * Δt)‖ ^ 2) < ∫ u in (0 : ℝ)..1, (1 - u) := by
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
      (by fun_prop) (by fun_prop) ?_ ?_
    · intro u hu
      have hnorm : ‖F_hat (u * Δt)‖ ^ 2 ≤ 1 := by
        dsimp only [F_hat]
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        have hexp : Real.exp (-diffusiveDecayRate D q * (u * Δt)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [mul_pos hu.1 hΔt, hΓ])
        nlinarith [Real.exp_pos (-diffusiveDecayRate D q * (u * Δt))]
      have hu1 : 0 ≤ 1 - u := sub_nonneg.mpr hu.2
      nlinarith
    · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      dsimp only [F_hat]
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hexp : Real.exp (-diffusiveDecayRate D q * (1 / 2 * Δt)) < 1 :=
        Real.exp_lt_one_iff.mpr (by nlinarith [hΓ, hΔt])
      have hpos : 0 < Real.exp (-diffusiveDecayRate D q * (1 / 2 * Δt)) := Real.exp_pos _
      nlinarith
  rw [integral_one_sub_unit] at hint_lt
  nlinarith

/-- **Counterexample to the Literal Printed XSVS Integrand**: for any `0 < β₀`, `0 < D`, `q ≠ 0`,
and `0 < Δt`, the literal printed integral with frozen argument `τ = 0` disagrees with
`xsvsExposureContrast` for diffusive decay `F_hat u = exp(-diffusiveDecayRate D q * u)`. The
sharp repair replacing the frozen argument by the integration variable `t` holds in
`bartlett_exposure_contrast`. -/
theorem exists_literal_eq_beta_alt_int_ne
    {β₀ D Δt : ℝ} {q : EuclideanSpace ℝ (Fin 3)}
    (hβ : 0 < β₀) (hD : 0 < D) (hq : q ≠ 0) (hΔt : 0 < Δt) :
    let F_hat : ℝ → ℂ := fun u ↦ (Real.exp (-diffusiveDecayRate D q * u) : ℂ)
    2 * β₀ * ∫ t in (0 : ℝ)..Δt, (1 - t / Δt) * ‖F_hat 0‖ ^ 2 / Δt ≠
      xsvsExposureContrast β₀ F_hat Δt :=
  (xsvsExposureContrast_diffusive_lt_literal_eq_beta_alt_int hβ hD hq hΔt).ne'

/-- **Universal Discrepancy Over All Frozen Arguments**: for any `0 < β₀`, `0 < D`, `q ≠ 0`,
and any frozen argument `τ : ℝ`, the literal printed integral fails to match
`xsvsExposureContrast` across all positive exposure durations `Δt > 0` because the former is
independent of `Δt` whereas `xsvsExposureContrast` strictly decreases from `Δt = 1` to `Δt = 2`.
-/
theorem not_forall_eq_literal_eq_beta_alt_int
    {β₀ D : ℝ} {q : EuclideanSpace ℝ (Fin 3)}
    (hβ : 0 < β₀) (hD : 0 < D) (hq : q ≠ 0) :
    let F_hat : ℝ → ℂ := fun u ↦ (Real.exp (-diffusiveDecayRate D q * u) : ℂ)
    ∀ τ : ℝ, ¬ ∀ Δt : ℝ, 0 < Δt →
      2 * β₀ * ∫ t in (0 : ℝ)..Δt, (1 - t / Δt) * ‖F_hat τ‖ ^ 2 / Δt =
        xsvsExposureContrast β₀ F_hat Δt := by
  intro F_hat τ h
  have hΓ : 0 < diffusiveDecayRate D q := diffusiveDecayRate_pos hD hq
  have h1 := h 1 zero_lt_one
  rw [literal_eq_beta_alt_int_eval β₀ F_hat τ one_ne_zero] at h1
  have h2 := h 2 zero_lt_two
  rw [literal_eq_beta_alt_int_eval β₀ F_hat τ two_ne_zero] at h2
  have heq : xsvsExposureContrast β₀ F_hat 2 = xsvsExposureContrast β₀ F_hat 1 := h2.symm.trans h1
  have hlt : xsvsExposureContrast β₀ F_hat 2 < xsvsExposureContrast β₀ F_hat 1 := by
    rw [xsvsExposureContrast_eq_unit_integral β₀ F_hat zero_lt_two,
      xsvsExposureContrast_eq_unit_integral β₀ F_hat zero_lt_one]
    refine mul_lt_mul_of_pos_left ?_ (by positivity : 0 < 2 * β₀)
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
      (by fun_prop) (by fun_prop) ?_ ?_
    · intro u hu
      have hnorm : ‖F_hat (u * 2)‖ ^ 2 ≤ ‖F_hat (u * 1)‖ ^ 2 := by
        dsimp only [F_hat]
        rw [Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
          Real.norm_of_nonneg (Real.exp_pos _).le]
        have hexp : Real.exp (-diffusiveDecayRate D q * (u * 2)) ≤
            Real.exp (-diffusiveDecayRate D q * (u * 1)) :=
          Real.exp_le_exp.mpr (by nlinarith [hu.1, hΓ])
        exact pow_le_pow_left₀ (Real.exp_pos _).le hexp 2
      exact mul_le_mul_of_nonneg_left hnorm (sub_nonneg.mpr hu.2)
    · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      have hnorm : ‖F_hat ((1 / 2 : ℝ) * 2)‖ ^ 2 < ‖F_hat ((1 / 2 : ℝ) * 1)‖ ^ 2 := by
        dsimp only [F_hat]
        rw [Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
          Real.norm_of_nonneg (Real.exp_pos _).le]
        have hexp : Real.exp (-diffusiveDecayRate D q * ((1 / 2 : ℝ) * 2)) <
            Real.exp (-diffusiveDecayRate D q * ((1 / 2 : ℝ) * 1)) :=
          Real.exp_lt_exp.mpr (by nlinarith [hΓ])
        have hpos : 0 < Real.exp (-diffusiveDecayRate D q * ((1 / 2 : ℝ) * 2)) := Real.exp_pos _
        nlinarith
      nlinarith
  exact hlt.ne heq

end Papers.arxiv_2204_13241
