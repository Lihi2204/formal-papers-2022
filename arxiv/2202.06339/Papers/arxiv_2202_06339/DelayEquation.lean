module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Douglas Wright, "A simple model of
   radiating solitary waves", arXiv:2202.06339, https://arxiv.org/abs/2202.06339. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_06339.Defs
public import PaperLib.Analysis.Sobolev.WeightedExponential.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# A Simple Model of Radiating Solitary Waves: Duhamel, Delay, Renewal, and Laplace Equations

This module formalizes the analytical reductions of J. Douglas Wright's model of radiating solitary
waves (`arXiv:2202.06339v1`) from the coupled `L²(ℝ; ℂ) × ℝ` system to the scalar delay
differential equation, the integrated scalar renewal equation, and the complex Laplace-domain
resolvent equation:

1. **Bochner and pointwise Duhamel formulas**: variation-of-constants representation of `modelField`
   (and any `IsModelSolution`) in `L²(ℝ; ℂ)`, pointwise almost-everywhere identification with
   `duhamelField` and `spacetimeField`, and almost-everywhere profile congruence.
2. **Scalar delay differential equation and renewal equation**: elimination of the oscillator field
   via the `L²` inner product yields the delay equation for `modelAmp` (`ω ≠ 0`) and, upon time
   integration and Fubini exchange, the Volterra renewal equation.
3. **Exponential boundedness and Laplace transform equation**: uniform boundedness of `modelAmp`
   (`ExpBoundedOnIci 0`) and Laplace transformation of the delay equation to the algebraic resolvent
   relation on `{z : ℂ | 0 < z.re}` under standard Lean axioms.

## Main declarations

- **Duhamel representations**:
  `Papers.arxiv_2202_06339.eq_bochner_duhamel_of_isModelSolution`,
  `Papers.arxiv_2202_06339.modelField_eq_bochner_duhamel`,
  `Papers.arxiv_2202_06339.modelField_ae_eq_duhamelField`,
  `Papers.arxiv_2202_06339.modelField_ae_eq_spacetimeField`,
  `Papers.arxiv_2202_06339.duhamelField_congr_profile_ae`,
  `Papers.arxiv_2202_06339.spacetimeField_congr_profile_ae`.
- **Scalar delay and renewal equations**:
  `Papers.arxiv_2202_06339.hasDerivAt_delay_of_isModelSolution`,
  `Papers.arxiv_2202_06339.hasDerivAt_modelAmp_delay`,
  `Papers.arxiv_2202_06339.modelAmp_eq_renewal`.
- **Laplace-domain equation**:
  `Papers.arxiv_2202_06339.expBoundedOnIci_zero_modelAmp`,
  `Papers.arxiv_2202_06339.expBoundedOnIci_delayKernel_of_autoCorr`,
  `Papers.arxiv_2202_06339.laplace_modelAmp_eq`.

## Source correspondence

- Specification file: `simplestmodel.tex` (`arXiv:2202.06339v1`):
  - Section 2.2 (`lines 292–330`), `\eqref{duham1}` (`line 296`), and `\eqref{the chosen one}`
    (`line 313`): `modelField_eq_bochner_duhamel`, `modelField_ae_eq_duhamelField`,
    `hasDerivAt_delay_of_isModelSolution`, `hasDerivAt_modelAmp_delay`.
  - Section 2.3 (`lines 332–362`) and `\eqref{renewal}` (`line 356`): `modelAmp_eq_renewal`.
  - Section 3 (`lines 374–396`), `\eqref{THE CHOSEN ONE}` (`line 383`), and `\eqref{here is A}`
    (`line 395`): `expBoundedOnIci_zero_modelAmp`, `laplace_modelAmp_eq`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2202_06339

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace Interval

/-! ### 1. Bochner and Pointwise Duhamel Representations -/

private lemma hasDerivAt_cexp_const_mul (c : ℂ) (t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ Complex.exp (c * (r : ℂ))) (c * Complex.exp (c * (t : ℂ))) t :=
  (((hasDerivAt_id t).ofReal_comp.const_mul c).cexp).congr_deriv (by simp; ring)

/-- Variation-of-constants Duhamel representation in `L²(ℝ; ℂ)` for any global solution `(ψ, a)`
satisfying `IsModelSolution`. -/
theorem eq_bochner_duhamel_of_isModelSolution {q : ℝ → ℝ} {hq : MemLp q 2 (volume : Measure ℝ)}
    {ω : ℝ} {ψ : ℝ → Lp ℂ 2 (volume : Measure ℝ)} {a : ℝ → ℝ}
    (hsol : IsModelSolution q hq ω ψ a) (t : ℝ) :
    ψ t =
      Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) • ψ 0 +
        (ω : ℂ) • ∫ s in (0 : ℝ)..t,
          Complex.exp (Complex.I * (ω : ℂ) * ((t - s : ℝ) : ℂ)) •
            ((a s : ℂ) • shiftComplexLp (hq.toLp q) s) := by
  rcases (isModelSolution_iff q hq ω ψ a).mp hsol with ⟨hcd, hψ, _⟩
  have ha_cont : Continuous a := continuous_snd.comp hcd.continuous
  let c : ℝ → ℂ := fun s ↦ Complex.exp (-(Complex.I * (ω : ℂ)) * (s : ℂ))
  let F₀ : ℝ → Lp ℂ 2 (volume : Measure ℝ) :=
    fun s ↦ (ω : ℂ) • (c s • ((a s : ℂ) • shiftComplexLp (hq.toLp q) s))
  have hF₀_cont : Continuous F₀ := by
    have h1 : Continuous fun s : ℝ ↦ (a s : ℂ) • shiftComplexLp (hq.toLp q) s :=
      (Complex.continuous_ofReal.comp ha_cont).smul (continuous_shiftComplexLp (hq.toLp q))
    exact ((by fun_prop : Continuous c).smul h1).const_smul (ω : ℂ)
  have hderiv : ∀ s : ℝ, HasDerivAt (fun r ↦ c r • ψ r) (F₀ s) s := fun s ↦ by
    refine ((hasDerivAt_cexp_const_mul (-(Complex.I * (ω : ℂ))) s).smul (hψ s)).congr_deriv ?_
    rw [waveFieldRHS_def]; simp only [F₀, smul_add, smul_smul]
    have hcancel : c s * (Complex.I * (ω : ℂ)) + -(Complex.I * (ω : ℂ)) * c s = 0 := by ring
    have hcoeff : c s * ((ω * a s : ℝ) : ℂ) = (ω : ℂ) * (c s * (a s : ℂ)) := by push_cast; ring
    rw [add_right_comm, ← add_smul, hcancel, zero_smul, zero_add, hcoeff]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hderiv s) (hF₀_cont.intervalIntegrable 0 t)
  have hL := congrArg (fun v : Lp ℂ 2 (volume : Measure ℝ) ↦
      Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) • v) hftc
  have hL_int :
      Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) • ∫ s in (0 : ℝ)..t, F₀ s =
        (ω : ℂ) • ∫ s in (0 : ℝ)..t,
          Complex.exp (Complex.I * (ω : ℂ) * ((t - s : ℝ) : ℂ)) •
            ((a s : ℂ) • shiftComplexLp (hq.toLp q) s) := by
    rw [← intervalIntegral.integral_smul, ← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only [F₀, smul_smul]
    have hce : Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * c s =
        Complex.exp (Complex.I * (ω : ℂ) * ((t - s : ℝ) : ℂ)) := by
      dsimp only [c]; rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [show Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * ((ω : ℂ) * (c s * (a s : ℂ))) =
      (ω : ℂ) * ((Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * c s) * (a s : ℂ)) by ring, hce]
  have hL_rhs :
      Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) • (c t • ψ t - c 0 • ψ 0) =
        ψ t - Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) • ψ 0 := by
    rw [smul_sub, smul_smul, smul_smul]
    have hexp_t : Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * c t = 1 := by
      dsimp only [c]; rw [← Complex.exp_add]
      rw [show Complex.I * (ω : ℂ) * (t : ℂ) + -(Complex.I * (ω : ℂ)) * (t : ℂ) = 0 by ring,
        Complex.exp_zero]
    rw [hexp_t, one_smul, show c 0 = 1 by simp [c], mul_one]
  rw [hL_int, hL_rhs] at hL
  exact eq_add_of_sub_eq' hL.symm

/-- Bochner Duhamel representation in `L²(ℝ; ℂ)` for `modelField`. -/
theorem modelField_eq_bochner_duhamel (q : ℝ → ℝ) (hq : MemLp q 2 (volume : Measure ℝ))
    (ω : ℝ) (ψ₀ : ℝ → ℂ) (hψ₀ : MemLp ψ₀ 2 (volume : Measure ℝ)) (a₀ t : ℝ) :
    modelField q hq ω ψ₀ hψ₀ a₀ t =
      Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) • hψ₀.toLp ψ₀ +
        (ω : ℂ) • ∫ s in (0 : ℝ)..t,
          Complex.exp (Complex.I * (ω : ℂ) * ((t - s : ℝ) : ℂ)) •
            ((modelAmp q hq ω ψ₀ hψ₀ a₀ s : ℂ) • shiftComplexLp (hq.toLp q) s) := by
  have h := eq_bochner_duhamel_of_isModelSolution
    (isModelSolution_modelField_modelAmp q hq ω ψ₀ hψ₀ a₀) t
  rwa [modelField_zero] at h

/-- Congruence of `duhamelField` under almost-everywhere equality of the spatial profile `q`. -/
theorem duhamelField_congr_profile_ae {q₁ q₂ : ℝ → ℝ} (hq : q₁ =ᵐ[volume] q₂)
    (ω : ℝ) (ψ₀ : ℝ → ℂ) (a : ℝ → ℝ) (x t : ℝ) :
    duhamelField q₁ ω ψ₀ a x t = duhamelField q₂ ω ψ₀ a x t := by
  rw [duhamelField_def, duhamelField_def]
  congr 2
  refine intervalIntegral.integral_congr_ae ?_
  have hshift : (fun s : ℝ ↦ q₁ (x - s)) =ᵐ[volume] fun s : ℝ ↦ q₂ (x - s) :=
    (Measure.measurePreserving_sub_left (volume : Measure ℝ) x).quasiMeasurePreserving.ae_eq_comp hq
  filter_upwards [hshift] with s hs _
  rw [hs]

/-- Congruence of `spacetimeField` under almost-everywhere equality of the spatial profile `q`. -/
theorem spacetimeField_congr_profile_ae {q₁ q₂ : ℝ → ℝ}
    (hq₁ : MemLp q₁ 2 (volume : Measure ℝ)) (hq₂ : MemLp q₂ 2 (volume : Measure ℝ))
    (hq : q₁ =ᵐ[volume] q₂) (ω : ℝ) (ψ₀ : ℝ → ℂ) (hψ₀ : MemLp ψ₀ 2 (volume : Measure ℝ))
    (a₀ x t : ℝ) :
    spacetimeField q₁ hq₁ ω ψ₀ hψ₀ a₀ x t = spacetimeField q₂ hq₂ ω ψ₀ hψ₀ a₀ x t := by
  rw [spacetimeField_def, spacetimeField_def]
  have htoLp : hq₁.toLp q₁ = hq₂.toLp q₂ :=
    Lp.ext (hq₁.coeFn_toLp.trans (hq.trans hq₂.coeFn_toLp.symm))
  have hamp : modelAmp q₁ hq₁ ω ψ₀ hψ₀ a₀ = modelAmp q₂ hq₂ ω ψ₀ hψ₀ a₀ := by
    ext1 s; rw [modelAmp_def, modelAmp_def, htoLp]
  rw [hamp]
  exact duhamelField_congr_profile_ae hq ω ψ₀ (modelAmp q₂ hq₂ ω ψ₀ hψ₀ a₀) x t

private lemma integrable_duhamel_prod {q' a : ℝ → ℝ} (hq'_meas : Measurable q')
    (hq' : MemLp q' 2 (volume : Measure ℝ)) (ha_cont : Continuous a)
    (ω t : ℝ) {E : Set ℝ} (hE_fin : volume E < ⊤) :
    Integrable
      (fun p : ℝ × ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * ((t - p.1 : ℝ) : ℂ)) *
        (a p.1 : ℂ) * (q' (p.2 - p.1) : ℂ))
      ((volume.restrict (uIoc 0 t)).prod (volume.restrict E)) := by
  let μ₁ : Measure ℝ := volume.restrict (uIoc 0 t)
  let μ₂ : Measure ℝ := volume.restrict E
  let H : ℝ × ℝ → ℂ := fun p ↦ Complex.exp (Complex.I * (ω : ℂ) * ((t - p.1 : ℝ) : ℂ)) *
    (a p.1 : ℂ) * (q' (p.2 - p.1) : ℂ)
  have hH_meas : AEStronglyMeasurable H (μ₁.prod μ₂) := by
    have hm1 : Measurable fun p : ℝ × ℝ ↦
        Complex.exp (Complex.I * (ω : ℂ) * ((t - p.1 : ℝ) : ℂ)) * (a p.1 : ℂ) :=
      ((Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.sub continuous_fst)))).mul
        (Complex.continuous_ofReal.comp (ha_cont.comp continuous_fst))).measurable
    exact (hm1.mul (Complex.continuous_ofReal.measurable.comp
      (hq'_meas.comp (continuous_snd.sub continuous_fst).measurable))).aestronglyMeasurable
  obtain ⟨M, hM⟩ := isCompact_uIcc.exists_bound_of_continuousOn
    (s := uIcc (0 : ℝ) t) ha_cont.continuousOn
  let M₀ : ℝ := max M 0
  have hM₀ : 0 ≤ M₀ := le_max_right _ _
  have hq_sq_lt : ∫⁻ y : ℝ, ENNReal.ofReal (q' y ^ 2) < ⊤ := by
    simpa only [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, sq_abs] using
      (hasFiniteIntegral_iff_norm _).mp hq'.norm.integrable_sq.2
  refine ⟨hH_meas, ?_⟩
  change ∫⁻ p : ℝ × ℝ, ‖H p‖ₑ ∂(μ₁.prod μ₂) < ⊤
  rw [lintegral_prod _ hH_meas.eNorm]
  have hinner : ∀ s ∈ uIoc (0 : ℝ) t, ∫⁻ x : ℝ, ‖H (s, x)‖ₑ ∂μ₂ ≤
      ENNReal.ofReal M₀ * (volume E + ∫⁻ y : ℝ, ENNReal.ofReal (q' y ^ 2)) := fun s hs ↦ by
    have has_le : |a s| ≤ M₀ := (hM s (Set.Ioc_subset_Icc_self hs)).trans (le_max_left _ _)
    have hpt : ∀ x : ℝ, ‖H (s, x)‖ₑ ≤
        ENNReal.ofReal M₀ * (1 + ENNReal.ofReal (q' (x - s) ^ 2)) := fun x ↦ by
      have hexp : ‖Complex.exp (Complex.I * (ω : ℂ) * ((t - s : ℝ) : ℂ))‖ = 1 := by
        rw [show Complex.I * (ω : ℂ) * ((t - s : ℝ) : ℂ) =
          ((ω * (t - s) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      have hle : ‖H (s, x)‖ ≤ M₀ * (1 + q' (x - s) ^ 2) := by
        dsimp only [H]
        rw [norm_mul, norm_mul, hexp, one_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_mul has_le (by nlinarith [sq_nonneg (|q' (x - s)| - 1), sq_abs (q' (x - s))])
          (abs_nonneg _) hM₀
      rw [← ofReal_norm]
      exact (ENNReal.ofReal_le_ofReal hle).trans (by
        rw [ENNReal.ofReal_mul hM₀, ENNReal.ofReal_add zero_le_one (sq_nonneg _),
          ENNReal.ofReal_one])
    have hsub : ∫⁻ x : ℝ, ENNReal.ofReal (q' (x - s) ^ 2) ∂μ₂ ≤
        ∫⁻ y : ℝ, ENNReal.ofReal (q' y ^ 2) :=
      (lintegral_mono' Measure.restrict_le_self le_rfl).trans_eq (by
        simpa only [sub_eq_add_neg] using
          lintegral_add_right_eq_self (fun y ↦ ENNReal.ofReal (q' y ^ 2)) (-s))
    calc ∫⁻ x : ℝ, ‖H (s, x)‖ₑ ∂μ₂
        ≤ ∫⁻ x : ℝ, ENNReal.ofReal M₀ * (1 + ENNReal.ofReal (q' (x - s) ^ 2)) ∂μ₂ :=
          lintegral_mono hpt
      _ = ENNReal.ofReal M₀ *
            ((∫⁻ _ : ℝ, (1 : ENNReal) ∂μ₂) + ∫⁻ x : ℝ, ENNReal.ofReal (q' (x - s) ^ 2) ∂μ₂) := by
          rw [lintegral_const_mul _ (by fun_prop), lintegral_add_left (by fun_prop)]
      _ ≤ ENNReal.ofReal M₀ * (volume E + ∫⁻ y : ℝ, ENNReal.ofReal (q' y ^ 2)) :=
          mul_le_mul_right (add_le_add (by simp [μ₂]) hsub) _
  have hae : ∀ᵐ s ∂μ₁, ∫⁻ x : ℝ, ‖H (s, x)‖ₑ ∂μ₂ ≤
      ENNReal.ofReal M₀ * (volume E + ∫⁻ y : ℝ, ENNReal.ofReal (q' y ^ 2)) :=
    (ae_restrict_mem measurableSet_uIoc).mono hinner
  calc ∫⁻ s : ℝ, ∫⁻ x : ℝ, ‖H (s, x)‖ₑ ∂μ₂ ∂μ₁
      ≤ (ENNReal.ofReal M₀ * (volume E + ∫⁻ y : ℝ, ENNReal.ofReal (q' y ^ 2))) *
          volume (uIoc 0 t) := (lintegral_mono_ae hae).trans_eq (by simp [μ₁])
    _ < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.add_lt_top.mpr ⟨hE_fin, hq_sq_lt⟩))
          (Real.volume_Ioc.symm ▸ ENNReal.ofReal_lt_top)

/-- Pointwise almost-everywhere agreement of `modelField` with `duhamelField` for every
`t : ℝ`. -/
theorem modelField_ae_eq_duhamelField (q : ℝ → ℝ) (hq : MemLp q 2 (volume : Measure ℝ))
    (ω : ℝ) (ψ₀ : ℝ → ℂ) (hψ₀ : MemLp ψ₀ 2 (volume : Measure ℝ)) (a₀ t : ℝ) :
    ⇑(modelField q hq ω ψ₀ hψ₀ a₀ t) =ᵐ[volume]
      fun x ↦ duhamelField q ω ψ₀ (modelAmp q hq ω ψ₀ hψ₀ a₀) x t := by
  let a := modelAmp q hq ω ψ₀ hψ₀ a₀
  let q' : ℝ → ℝ := hq.aestronglyMeasurable.mk q
  have hq_ae : q =ᵐ[volume] q' := hq.aestronglyMeasurable.ae_eq_mk
  have hq'_meas : Measurable q' := hq.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hq' : MemLp q' 2 (volume : Measure ℝ) := hq.ae_eq hq_ae
  have htoLp : hq.toLp q = hq'.toLp q' :=
    Lp.ext (hq.coeFn_toLp.trans (hq_ae.trans hq'.coeFn_toLp.symm))
  have ha_cont : Continuous a := continuous_snd.comp
    (((isModelSolution_iff _ _ _ _ _).mp
      (isModelSolution_modelField_modelAmp q hq ω ψ₀ hψ₀ a₀)).1.continuous)
  let F : ℝ → Lp ℂ 2 (volume : Measure ℝ) := fun s ↦
    Complex.exp (Complex.I * (ω : ℂ) * ((t - s : ℝ) : ℂ)) •
      ((a s : ℂ) • shiftComplexLp (hq.toLp q) s)
  have hF_int : IntervalIntegrable F volume 0 t := by
    have h1 : Continuous fun s : ℝ ↦ (a s : ℂ) • shiftComplexLp (hq.toLp q) s :=
      (Complex.continuous_ofReal.comp ha_cont).smul (continuous_shiftComplexLp (hq.toLp q))
    exact ((Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)))).smul
        h1).intervalIntegrable 0 t
  let I_lp : Lp ℂ 2 (volume : Measure ℝ) := ∫ s in (0 : ℝ)..t, F s
  let G : ℝ → ℝ → ℂ := fun x s ↦
    Complex.exp (Complex.I * (ω : ℂ) * ((t - s : ℝ) : ℂ)) * (a s : ℂ) * (q' (x - s) : ℂ)
  let J : ℝ → ℂ := fun x ↦ ∫ s in (0 : ℝ)..t, G x s
  have hI_eq_J : (⇑I_lp : ℝ → ℂ) =ᵐ[volume] J := by
    refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite ?_ ?_ ?_
    · intro E _ hE_fin
      have hdom : IntegrableOn (fun x : ℝ ↦ (1 : ℝ) + ‖I_lp x‖ ^ 2) E volume :=
        (integrableOn_const (C := (1 : ℝ)) hE_fin.ne).add
          (Lp.memLp I_lp).norm.integrable_sq.integrableOn
      refine hdom.mono' (Lp.aestronglyMeasurable I_lp).restrict ?_
      filter_upwards with x; nlinarith [sq_nonneg (‖I_lp x‖ - 1)]
    · intro E _ hE_fin
      have hright : IntegrableOn (fun x : ℝ ↦ ∫ s in uIoc 0 t, G x s) E volume :=
        (integrable_duhamel_prod hq'_meas hq' ha_cont ω t hE_fin).integral_prod_right
      rcases le_total 0 t with ht0 | ht0
      · have hJ_eq : (fun x : ℝ ↦ ∫ s in uIoc 0 t, G x s) = J := by
          ext x; dsimp only [J]; rw [intervalIntegral.integral_of_le ht0, Set.uIoc_of_le ht0]
        rwa [hJ_eq] at hright
      · have hJ_eq : J = fun x : ℝ ↦ -(∫ s in uIoc 0 t, G x s) := by
          ext x; dsimp only [J]; rw [intervalIntegral.integral_of_ge ht0, Set.uIoc_of_ge ht0]
        rw [hJ_eq]; exact hright.neg
    · intro E hE_meas hE_fin
      have hχ_mem : MemLp (E.indicator fun _ : ℝ ↦ (1 : ℂ)) 2 (volume : Measure ℝ) :=
        memLp_indicator_const 2 hE_meas.nullMeasurableSet (1 : ℂ) (Or.inr hE_fin.ne)
      let χ : Lp ℂ 2 (volume : Measure ℝ) := hχ_mem.toLp _
      have hinner_I : ⟪χ, I_lp⟫_ℂ = ∫ x in E, I_lp x := by
        rw [L2.inner_def]
        have hfae : (fun x : ℝ ↦ ⟪χ x, I_lp x⟫_ℂ) =ᵐ[volume] E.indicator (⇑I_lp) := by
          filter_upwards [hχ_mem.coeFn_toLp] with x hx
          rw [hx, RCLike.inner_apply]; by_cases hxE : x ∈ E <;> simp [hxE]
        rw [integral_congr_ae hfae, integral_indicator hE_meas]
      have hinner_F : ⟪χ, I_lp⟫_ℂ = ∫ s in (0 : ℝ)..t, ⟪χ, F s⟫_ℂ :=
        ((innerSL ℂ χ).intervalIntegral_comp_comm hF_int).symm
      have hFs_eq : ∀ s : ℝ, ⟪χ, F s⟫_ℂ = ∫ x in E, G x s := fun s ↦ by
        rw [L2.inner_def]
        have hF_ae : ⇑(F s) =ᵐ[volume] fun x ↦ G x s := by
          filter_upwards [Lp.coeFn_smul (Complex.exp (Complex.I * (ω : ℂ) * ((t - s : ℝ) : ℂ)))
            ((a s : ℂ) • shiftComplexLp (hq.toLp q) s),
            Lp.coeFn_smul (a s : ℂ) (shiftComplexLp (hq.toLp q) s),
            shiftComplexLp_toLp_ae hq' s] with x hx1 hx2 hx3
          rw [hx1, Pi.smul_apply, smul_eq_mul, hx2, Pi.smul_apply, smul_eq_mul, htoLp, hx3]
          dsimp only [G]; ring
        have hfae : (fun x : ℝ ↦ ⟪χ x, (F s) x⟫_ℂ) =ᵐ[volume] E.indicator (fun x ↦ G x s) := by
          filter_upwards [hχ_mem.coeFn_toLp, hF_ae] with x hx1 hx2
          rw [hx1, hx2, RCLike.inner_apply]; by_cases hxE : x ∈ E <;> simp [hxE]
        rw [integral_congr_ae hfae, integral_indicator hE_meas]
      have hswap : ∫ s in uIoc 0 t, ∫ x in E, G x s = ∫ x in E, ∫ s in uIoc 0 t, G x s :=
        integral_integral_swap (integrable_duhamel_prod hq'_meas hq' ha_cont ω t hE_fin)
      rw [← hinner_I, hinner_F]
      simp_rw [hFs_eq]
      rcases le_total 0 t with ht0 | ht0
      · dsimp only [J]
        simp_rw [intervalIntegral.integral_of_le ht0, ← Set.uIoc_of_le ht0]; exact hswap
      · dsimp only [J]
        simp_rw [intervalIntegral.integral_of_ge ht0, ← Set.uIoc_of_ge ht0]
        rw [integral_neg, hswap]
  have hcoe : ⇑(modelField q hq ω ψ₀ hψ₀ a₀ t) =ᵐ[volume] fun x : ℝ ↦
      Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * ψ₀ x + (ω : ℂ) * J x := by
    rw [modelField_eq_bochner_duhamel q hq ω ψ₀ hψ₀ a₀ t]
    filter_upwards [Lp.coeFn_add (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) • hψ₀.toLp ψ₀)
        ((ω : ℂ) • I_lp),
      Lp.coeFn_smul (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) (hψ₀.toLp ψ₀),
      Lp.coeFn_smul (ω : ℂ) I_lp, hψ₀.coeFn_toLp, hI_eq_J] with x hadd hsm1 hsm2 hψ hxJ
    dsimp only [I_lp, F, a] at hadd hsm2 hxJ ⊢
    rw [hadd, Pi.add_apply, hsm1, Pi.smul_apply, smul_eq_mul, hψ, hsm2, Pi.smul_apply,
      smul_eq_mul, hxJ]
  filter_upwards [hcoe] with x hx
  rw [hx, duhamelField_congr_profile_ae hq_ae ω ψ₀ a x t, duhamelField_def]

/-- Pointwise almost-everywhere agreement of `modelField` with `spacetimeField` for every
`t : ℝ`. -/
theorem modelField_ae_eq_spacetimeField (q : ℝ → ℝ) (hq : MemLp q 2 (volume : Measure ℝ))
    (ω : ℝ) (ψ₀ : ℝ → ℂ) (hψ₀ : MemLp ψ₀ 2 (volume : Measure ℝ)) (a₀ t : ℝ) :
    ⇑(modelField q hq ω ψ₀ hψ₀ a₀ t) =ᵐ[volume]
      fun x ↦ spacetimeField q hq ω ψ₀ hψ₀ a₀ x t := by
  simpa only [spacetimeField_def] using modelField_ae_eq_duhamelField q hq ω ψ₀ hψ₀ a₀ t

/-! ### 2. Scalar Delay Differential Equation and Renewal Equation -/

private lemma inner_shiftRealLp_eq_autoCorr {q : ℝ → ℝ} (hq : MemLp q 2 (volume : Measure ℝ))
    (s t : ℝ) :
    ⟪shiftRealLp (hq.toLp q) s, shiftRealLp (hq.toLp q) t⟫_ℝ = autoCorr q (t - s) := by
  rw [L2.inner_def, autoCorr_def]
  have heq : ∫ x : ℝ, ⟪(shiftRealLp (hq.toLp q) s) x, (shiftRealLp (hq.toLp q) t) x⟫_ℝ =
      ∫ x : ℝ, q (x - s) * q (x - t) := by
    refine integral_congr_ae ?_
    filter_upwards [shiftRealLp_toLp_ae hq s, shiftRealLp_toLp_ae hq t] with x hx1 hx2
    rw [Real.inner_apply, hx1, hx2]
  rw [heq, ← integral_add_right_eq_self (fun x : ℝ ↦ q (x - s) * q (x - t)) t]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [add_sub_cancel_right, add_sub_assoc, mul_comm]

private lemma reCLM_compLpL_smul_toComplexLp (z : ℂ) (u : Lp ℝ 2 (volume : Measure ℝ)) :
    Complex.reCLM.compLpL 2 (volume : Measure ℝ) (z • toComplexLp u) = z.re • u := by
  refine Lp.ext ?_
  filter_upwards [Complex.reCLM.coeFn_compLpL (p := 2) (μ := (volume : Measure ℝ))
      (z • toComplexLp u),
    Lp.coeFn_smul z (toComplexLp u), toComplexLp_ae u, Lp.coeFn_smul z.re u] with x h1 h2 h3 h4
  rw [h1, Complex.reCLM_apply, h2, Pi.smul_apply, smul_eq_mul, h3, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, h4, Pi.smul_apply, smul_eq_mul]

/-- Elimination of the oscillator field in any `IsModelSolution` with `ψ 0 = hψ₀.toLp ψ₀` and
`ω ≠ 0` yields the scalar delay differential equation `\eqref{the chosen one}`. -/
theorem hasDerivAt_delay_of_isModelSolution {q : ℝ → ℝ}
    {hq : MemLp q 2 (volume : Measure ℝ)} {ω : ℝ} (hω : ω ≠ 0)
    {ψ₀ : ℝ → ℂ} {hψ₀ : MemLp ψ₀ 2 (volume : Measure ℝ)}
    {ψ : ℝ → Lp ℂ 2 (volume : Measure ℝ)} {a : ℝ → ℝ}
    (hsol : IsModelSolution q hq ω ψ a) (hψ0 : ψ 0 = hψ₀.toLp ψ₀) (t : ℝ) :
    HasDerivAt a
      (forcingJ q ω ψ₀ t - ∫ s in (0 : ℝ)..t, delayKernel q ω (t - s) * a s) t := by
  have ha_orig := ((isModelSolution_iff q hq ω ψ a).mp hsol).2.2 t
  have hduham := eq_bochner_duhamel_of_isModelSolution hsol t
  rw [hψ0] at hduham
  have ha_cont : Continuous a :=
    continuous_snd.comp (((isModelSolution_iff q hq ω ψ a).mp hsol).1.continuous)
  let F : ℝ → Lp ℂ 2 (volume : Measure ℝ) := fun s ↦
    Complex.exp (Complex.I * (ω : ℂ) * ((t - s : ℝ) : ℂ)) •
      ((a s : ℂ) • shiftComplexLp (hq.toLp q) s)
  have hF_int : IntervalIntegrable F volume 0 t := by
    have h1 : Continuous fun s : ℝ ↦ (a s : ℂ) • shiftComplexLp (hq.toLp q) s :=
      (Complex.continuous_ofReal.comp ha_cont).smul (continuous_shiftComplexLp (hq.toLp q))
    exact ((Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)))).smul
        h1).intervalIntegrable 0 t
  let Lre : Lp ℂ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
    Complex.reCLM.compLpL 2 (volume : Measure ℝ)
  let Φ : Lp ℂ 2 (volume : Measure ℝ) →L[ℝ] ℝ :=
    (innerSL ℝ (shiftRealLp (hq.toLp q) t)).comp Lre
  have hΦ_apply : ∀ v : Lp ℂ 2 (volume : Measure ℝ),
      Φ v = ⟪Lre v, shiftRealLp (hq.toLp q) t⟫_ℝ := fun v ↦ by
    dsimp only [Φ, ContinuousLinearMap.comp_apply, innerSL_apply_apply]; exact real_inner_comm _ _
  have hderiv_eq : -(1 / ω) * ∫ x : ℝ, (ψ t x).re * q (x - t) =
      forcingJ q ω ψ₀ t - ∫ s in (0 : ℝ)..t, delayKernel q ω (t - s) * a s := by
    have hamp : -(1 / ω) * ∫ x : ℝ, (ψ t x).re * q (x - t) = -(1 / ω) * Φ (ψ t) := by
      rw [← ampRHS_toLp hq ω t (ψ t, a t), ampRHS_eq_inner, hΦ_apply]
    have hfirst : -(1 / ω) * Φ (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) • hψ₀.toLp ψ₀) =
        forcingJ q ω ψ₀ t := by
      rw [hΦ_apply, forcingJ_def, L2.inner_def]; congr 1
      refine integral_congr_ae ?_
      let u : Lp ℂ 2 (volume : Measure ℝ) :=
        Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) • hψ₀.toLp ψ₀
      filter_upwards [Complex.reCLM.coeFn_compLpL (p := 2) (μ := (volume : Measure ℝ)) u,
        Lp.coeFn_smul (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) (hψ₀.toLp ψ₀),
        hψ₀.coeFn_toLp, shiftRealLp_toLp_ae hq t] with x hx1 hx2 hx3 hx4
      rw [Real.inner_apply, hx1, Complex.reCLM_apply, hx4, hx2, Pi.smul_apply, smul_eq_mul, hx3]
    have hsecond : -(1 / ω) * Φ ((ω : ℂ) • ∫ s in (0 : ℝ)..t, F s) =
        -∫ s in (0 : ℝ)..t, delayKernel q ω (t - s) * a s := by
      have hsmul : ((ω : ℂ) • ∫ s in (0 : ℝ)..t, F s) = ω • ∫ s in (0 : ℝ)..t, F s := by
        refine Lp.ext ?_
        filter_upwards [Lp.coeFn_smul (ω : ℂ) (∫ s in (0 : ℝ)..t, F s),
          Lp.coeFn_smul ω (∫ s in (0 : ℝ)..t, F s)] with x hx1 hx2
        rw [hx1, hx2, Pi.smul_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
      rw [hsmul, Φ.map_smul, smul_eq_mul, ← Φ.intervalIntegral_comp_comm hF_int,
        show -(1 / ω) * (ω * ∫ s in (0 : ℝ)..t, Φ (F s)) =
          -∫ s in (0 : ℝ)..t, Φ (F s) by field_simp]
      congr 1
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [hΦ_apply]
      have hre_F : Lre (F s) = (Real.cos (ω * (t - s)) * a s) • shiftRealLp (hq.toLp q) s := by
        dsimp only [F, Lre]
        rw [smul_smul, shiftComplexLp_def, reCLM_compLpL_smul_toComplexLp]
        congr 1
        have hexp : Complex.exp (Complex.I * (ω : ℂ) * ((t - s : ℝ) : ℂ)) =
            Complex.exp (((ω * (t - s) : ℝ) : ℂ) * Complex.I) := by congr 1; push_cast; ring
        rw [Complex.mul_re, hexp, Complex.exp_ofReal_mul_I_re, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, sub_zero]
      rw [hre_F, real_inner_smul_left, inner_shiftRealLp_eq_autoCorr hq s t, delayKernel_def]; ring
    rw [hamp, hduham, Φ.map_add, mul_add, hfirst, hsecond, sub_eq_add_neg]
  exact ha_orig.congr_deriv hderiv_eq

/-- Scalar delay differential equation `\eqref{the chosen one}` for `modelAmp`. -/
theorem hasDerivAt_modelAmp_delay (q : ℝ → ℝ) (hq : MemLp q 2 (volume : Measure ℝ))
    {ω : ℝ} (hω : ω ≠ 0) (ψ₀ : ℝ → ℂ) (hψ₀ : MemLp ψ₀ 2 (volume : Measure ℝ)) (a₀ t : ℝ) :
    HasDerivAt (modelAmp q hq ω ψ₀ hψ₀ a₀)
      (forcingJ q ω ψ₀ t -
        ∫ s in (0 : ℝ)..t, delayKernel q ω (t - s) * modelAmp q hq ω ψ₀ hψ₀ a₀ s) t :=
  hasDerivAt_delay_of_isModelSolution hω (isModelSolution_modelField_modelAmp q hq ω ψ₀ hψ₀ a₀)
    (modelField_zero q hq ω ψ₀ hψ₀ a₀) t

private lemma integrable_indicator_Ioc_prod {F : ℝ × ℝ → ℝ} (hF : Continuous F)
    (a b : ℝ) {P : ℝ × ℝ → Prop} (hP : MeasurableSet {p : ℝ × ℝ | P p}) [DecidablePred P] :
    Integrable (fun p : ℝ × ℝ ↦ if P p then F p else 0)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc a b))) := by
  have hF_box : IntegrableOn F (Ioc a b ×ˢ Ioc a b) (volume.prod volume) :=
    (hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  rw [IntegrableOn, ← Measure.prod_restrict] at hF_box
  exact (hF_box.indicator hP).congr (Eventually.of_forall fun p ↦ by simp [Set.indicator])

private lemma integral_integral_delayKernel_eq {q : ℝ → ℝ}
    (hq : MemLp q 2 (volume : Measure ℝ)) (ω : ℝ) {a : ℝ → ℝ} (ha : Continuous a) (t : ℝ) :
    ∫ τ in (0 : ℝ)..t, ∫ s in (0 : ℝ)..τ, delayKernel q ω (τ - s) * a s =
      -∫ s in (0 : ℝ)..t, renewalKernel q ω (t - s) * a s := by
  let F : ℝ × ℝ → ℝ := fun p ↦ delayKernel q ω (p.1 - p.2) * a p.2
  have hF_cont : Continuous F :=
    ((continuous_delayKernel hq ω).comp (continuous_fst.sub continuous_snd)).mul
      (ha.comp continuous_snd)
  rcases le_total 0 t with ht0 | ht0
  · let G : ℝ × ℝ → ℝ := fun p ↦ if p.2 ≤ p.1 then F p else 0
    have hG_int := integrable_indicator_Ioc_prod hF_cont 0 t
      (measurableSet_le continuous_snd.measurable continuous_fst.measurable)
    have hlhs : ∫ τ in (0 : ℝ)..t, ∫ s in (0 : ℝ)..τ, delayKernel q ω (τ - s) * a s =
        ∫ τ in Ioc 0 t, ∫ s in Ioc 0 t, G (τ, s) := by
      rw [intervalIntegral.integral_of_le ht0]
      refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_
      rw [intervalIntegral.integral_of_le hτ.1.le, ← integral_indicator measurableSet_Ioc,
        ← integral_indicator measurableSet_Ioc]
      congr 1; ext s
      by_cases hs0 : 0 < s
      · by_cases hst : s ≤ t
        · by_cases hsτ : s ≤ τ <;> simp [G, F, hs0, hst, hsτ]
        · have hnot : ¬ s ≤ τ := fun h ↦ hst (h.trans hτ.2)
          simp [G, F, hs0, hst, hnot]
      · simp [G, F, hs0]
    have hrhs : -∫ s in (0 : ℝ)..t, renewalKernel q ω (t - s) * a s =
        ∫ s in Ioc 0 t, ∫ τ in Ioc 0 t, G (τ, s) := by
      rw [intervalIntegral.integral_of_le ht0, ← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      have hinner : -(renewalKernel q ω (t - s) * a s) =
          ∫ τ in s..t, delayKernel q ω (τ - s) * a s := by
        rw [renewalKernel_def, neg_mul, neg_neg, intervalIntegral.integral_mul_const]
        congr 1
        simpa only [sub_self] using (intervalIntegral.integral_comp_sub_right
          (delayKernel q ω) s (a := s) (b := t)).symm
      rw [hinner, intervalIntegral.integral_of_le hs.2, ← integral_indicator measurableSet_Ioc,
        ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae ?_
      filter_upwards [volume.ae_ne s] with τ hτ_ne
      by_cases hτt : τ ≤ t
      · by_cases hsτ : s < τ
        · have hτ0 : 0 < τ := lt_trans hs.1 hsτ
          simp [G, F, hsτ, hτt, hτ0, hsτ.le]
        · have hnot : ¬ s ≤ τ := fun hle ↦ hsτ (lt_of_le_of_ne hle hτ_ne.symm)
          simp [G, F, Set.indicator_apply, hsτ, hnot, hτt]
      · simp [G, F, hτt]
    rw [hlhs, hrhs]; exact integral_integral_swap hG_int
  · let G : ℝ × ℝ → ℝ := fun p ↦ if p.1 ≤ p.2 then F p else 0
    have hG_int := integrable_indicator_Ioc_prod hF_cont t 0
      (measurableSet_le continuous_fst.measurable continuous_snd.measurable)
    have hlhs : ∫ τ in (0 : ℝ)..t, ∫ s in (0 : ℝ)..τ, delayKernel q ω (τ - s) * a s =
        ∫ τ in Ioc t 0, ∫ s in Ioc t 0, G (τ, s) := by
      rw [intervalIntegral.integral_of_ge ht0, ← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_
      rw [intervalIntegral.integral_of_ge hτ.2, neg_neg, ← integral_indicator measurableSet_Ioc,
        ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae ?_
      filter_upwards [volume.ae_ne τ] with s hs_ne
      by_cases hs0 : s ≤ 0
      · by_cases hts : t < s
        · by_cases hτs : τ < s
          · simp [G, F, hs0, hts, hτs, hτs.le]
          · have hnot : ¬ τ ≤ s := fun hle ↦ hτs (lt_of_le_of_ne hle hs_ne.symm)
            simp [G, F, hs0, hts, hτs, hnot]
        · have hnot : ¬ τ < s := fun h ↦ hts (lt_trans hτ.1 h)
          simp [G, F, hs0, hts, hnot]
      · simp [G, F, hs0]
    have hrhs : -∫ s in (0 : ℝ)..t, renewalKernel q ω (t - s) * a s =
        ∫ s in Ioc t 0, ∫ τ in Ioc t 0, G (τ, s) := by
      rw [intervalIntegral.integral_of_ge ht0, neg_neg]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      have hinner : renewalKernel q ω (t - s) * a s =
          ∫ τ in t..s, delayKernel q ω (τ - s) * a s := by
        have hch : -(∫ u in (0 : ℝ)..(t - s), delayKernel q ω u) =
            ∫ τ in t..s, delayKernel q ω (τ - s) := by
          rw [intervalIntegral.integral_symm s t, neg_inj]
          simpa only [sub_self] using (intervalIntegral.integral_comp_sub_right
            (delayKernel q ω) s (a := s) (b := t)).symm
        rw [renewalKernel_def, hch, intervalIntegral.integral_mul_const]
      rw [hinner, intervalIntegral.integral_of_le hs.1.le, ← integral_indicator measurableSet_Ioc,
        ← integral_indicator measurableSet_Ioc]
      congr 1; ext τ
      by_cases htτ : t < τ
      · by_cases hτs : τ ≤ s
        · have hτ0 : τ ≤ 0 := hτs.trans hs.2
          simp [G, F, htτ, hτs, hτ0]
        · simp [G, F, Set.indicator_apply, htτ, hτs]
      · simp [G, F, htτ]
    rw [hlhs, hrhs]; exact integral_integral_swap hG_int

/-- Integrated scalar renewal equation `\eqref{renewal}` for `modelAmp`. -/
theorem modelAmp_eq_renewal (q : ℝ → ℝ) (hq : MemLp q 2 (volume : Measure ℝ))
    {ω : ℝ} (hω : ω ≠ 0) (ψ₀ : ℝ → ℂ) (hψ₀ : MemLp ψ₀ 2 (volume : Measure ℝ)) (a₀ t : ℝ) :
    modelAmp q hq ω ψ₀ hψ₀ a₀ t =
      a₀ + integratedForcing q ω ψ₀ t +
        ∫ s in (0 : ℝ)..t, renewalKernel q ω (t - s) * modelAmp q hq ω ψ₀ hψ₀ a₀ s := by
  let a := modelAmp q hq ω ψ₀ hψ₀ a₀
  have hsol := isModelSolution_modelField_modelAmp q hq ω ψ₀ hψ₀ a₀
  have hcd := ((isModelSolution_iff q hq ω _ a).mp hsol).1
  have ha_cont : Continuous a := continuous_snd.comp hcd.continuous
  have hderiv_all : ∀ τ : ℝ, HasDerivAt a
      (forcingJ q ω ψ₀ τ - ∫ s in (0 : ℝ)..τ, delayKernel q ω (τ - s) * a s) τ :=
    hasDerivAt_modelAmp_delay q hq hω ψ₀ hψ₀ a₀
  have ha'_eq : (fun τ : ℝ ↦
      forcingJ q ω ψ₀ τ - ∫ s in (0 : ℝ)..τ, delayKernel q ω (τ - s) * a s) = deriv a :=
    funext fun τ ↦ (hderiv_all τ).deriv.symm
  have ha'_cont : Continuous (fun τ : ℝ ↦
      forcingJ q ω ψ₀ τ - ∫ s in (0 : ℝ)..τ, delayKernel q ω (τ - s) * a s) := by
    rw [ha'_eq]; exact (contDiff_one_iff_deriv.mp (contDiff_snd.comp hcd)).2
  have hint_total : IntervalIntegrable (fun τ : ℝ ↦
      forcingJ q ω ψ₀ τ - ∫ s in (0 : ℝ)..τ, delayKernel q ω (τ - s) * a s) volume 0 t :=
    ha'_cont.intervalIntegrable 0 t
  have hint_j : IntervalIntegrable (forcingJ q ω ψ₀) volume 0 t :=
    (continuous_forcingJ hq ω hψ₀).intervalIntegrable 0 t
  have hint_c : IntervalIntegrable (fun τ : ℝ ↦
      ∫ s in (0 : ℝ)..τ, delayKernel q ω (τ - s) * a s) volume 0 t := by
    have heq : (fun τ : ℝ ↦ ∫ s in (0 : ℝ)..τ, delayKernel q ω (τ - s) * a s) =
        fun τ : ℝ ↦ forcingJ q ω ψ₀ τ -
          (forcingJ q ω ψ₀ τ - ∫ s in (0 : ℝ)..τ, delayKernel q ω (τ - s) * a s) := by
      ext τ; ring
    rw [heq]; exact hint_j.sub hint_total
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hderiv_all τ) hint_total
  dsimp only [a] at hftc
  rw [intervalIntegral.integral_sub hint_j hint_c,
    integral_integral_delayKernel_eq hq ω ha_cont t, modelAmp_zero] at hftc
  rw [integratedForcing_def]; linarith

/-! ### 3. Exponential Boundedness and Laplace-Domain Equation -/

/-- Conservation of energy yields uniform boundedness `ExpBoundedOnIci 0` for `modelAmp`. -/
theorem expBoundedOnIci_zero_modelAmp (q : ℝ → ℝ) (hq : MemLp q 2 (volume : Measure ℝ))
    (ω : ℝ) (ψ₀ : ℝ → ℂ) (hψ₀ : MemLp ψ₀ 2 (volume : Measure ℝ)) (a₀ : ℝ) :
    MeasureTheory.ExpBoundedOnIci 0 (modelAmp q hq ω ψ₀ hψ₀ a₀) := by
  rw [MeasureTheory.expBoundedOnIci_iff]
  refine ⟨Real.sqrt (2 * modelEnergy ω (hψ₀.toLp ψ₀) a₀), fun t _ ↦ ?_⟩
  rw [zero_mul, Real.exp_zero, one_mul, Real.norm_eq_abs]
  exact abs_modelAmp_le_sqrt_two_energy q hq ω ψ₀ hψ₀ a₀ t

/-- Exponential weighted boundedness of `autoCorr q` transfers directly to `delayKernel q ω`. -/
theorem expBoundedOnIci_delayKernel_of_autoCorr {q : ℝ → ℝ} {ρ : ℝ} (ω : ℝ)
    (hac : MeasureTheory.ExpBoundedOnIci ρ (autoCorr q)) :
    MeasureTheory.ExpBoundedOnIci ρ (delayKernel q ω) := by
  rw [MeasureTheory.expBoundedOnIci_iff] at hac ⊢
  obtain ⟨C, hC⟩ := hac
  refine ⟨max C 0, fun t ht ↦ ?_⟩
  rw [delayKernel_def, Real.norm_eq_abs, abs_mul, ← mul_assoc, mul_comm (Real.exp (ρ * t)),
    mul_assoc]
  calc |Real.cos (ω * t)| * (Real.exp (ρ * t) * |autoCorr q t|)
      ≤ 1 * max C 0 := mul_le_mul (Real.abs_cos_le_one _)
          ((hC t ht).trans (le_max_left _ _))
          (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)) zero_le_one
    _ = max C 0 := one_mul _

private lemma integrableOn_cexp_neg_mul_of_expBoundedOnIci {ρ : ℝ} {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_bd : MeasureTheory.ExpBoundedOnIci ρ f)
    {z : ℂ} (hz : -ρ < z.re) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * (f t : ℂ)) (Ioi 0) := by
  rw [MeasureTheory.expBoundedOnIci_iff] at hf_bd
  obtain ⟨C, hC⟩ := hf_bd
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * (f t : ℂ))
      (volume.restrict (Ioi 0)) :=
    (Continuous.aestronglyMeasurable (by fun_prop)).mul
      (Complex.continuous_ofReal.comp hf_cont).aestronglyMeasurable
  have hzρ : 0 < z.re + ρ := by linarith
  refine ((exp_neg_integrableOn_Ioi 0 hzρ).const_mul (max C 0)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_mul, Complex.norm_exp, neg_mul, Complex.neg_re, Complex.re_mul_ofReal,
    Complex.norm_real, Real.norm_eq_abs]
  have hexp : Real.exp (-(z.re * t)) = Real.exp (-(z.re + ρ) * t) * Real.exp (ρ * t) := by
    rw [← Real.exp_add]; congr 1; ring
  calc Real.exp (-(z.re * t)) * |f t|
      = Real.exp (-(z.re + ρ) * t) * (Real.exp (ρ * t) * |f t|) := by
        linear_combination |f t| * hexp
    _ ≤ Real.exp (-(z.re + ρ) * t) * max C 0 :=
        mul_le_mul_of_nonneg_left ((hC t (le_of_lt ht)).trans (le_max_left _ _))
          (Real.exp_pos _).le
    _ = max C 0 * Real.exp (-(z.re + ρ) * t) := mul_comm _ _

private lemma complexLaplace_convolution_delayKernel {q : ℝ → ℝ}
    (hq : MemLp q 2 (volume : Measure ℝ)) {ω : ℝ} {ψ₀ : ℝ → ℂ}
    (hψ₀ : MemLp ψ₀ 2 (volume : Measure ℝ)) (a₀ : ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (hac : MeasureTheory.ExpBoundedOnIci ρ (autoCorr q)) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) *
        ((∫ s in (0 : ℝ)..t, delayKernel q ω (t - s) * modelAmp q hq ω ψ₀ hψ₀ a₀ s : ℝ) : ℂ))
        (Ioi 0) ∧
      LaplaceTransform.complexLaplace (fun t : ℝ ↦
        ((∫ s in (0 : ℝ)..t, delayKernel q ω (t - s) *
          modelAmp q hq ω ψ₀ hψ₀ a₀ s : ℝ) : ℂ)) z =
        laplaceKernel q ω z *
          LaplaceTransform.complexLaplace (fun t ↦ (modelAmp q hq ω ψ₀ hψ₀ a₀ t : ℂ)) z := by
  let a := modelAmp q hq ω ψ₀ hψ₀ a₀
  let k := delayKernel q ω
  have hsol := isModelSolution_modelField_modelAmp q hq ω ψ₀ hψ₀ a₀
  have ha_cont : Continuous a :=
    continuous_snd.comp (((isModelSolution_iff q hq ω _ a).mp hsol).1.continuous)
  have hk_cont : Continuous k := continuous_delayKernel hq ω
  have hk_int : IntegrableOn (fun u : ℝ ↦ Complex.exp (-z * (u : ℂ)) * (k u : ℂ)) (Ioi 0) :=
    integrableOn_cexp_neg_mul_of_expBoundedOnIci hk_cont
      (expBoundedOnIci_delayKernel_of_autoCorr ω hac) (by linarith)
  have ha_int : IntegrableOn (fun s : ℝ ↦ Complex.exp (-z * (s : ℂ)) * (a s : ℂ)) (Ioi 0) :=
    integrableOn_cexp_neg_mul_of_expBoundedOnIci ha_cont
      (expBoundedOnIci_zero_modelAmp q hq ω ψ₀ hψ₀ a₀) (by linarith)
  let μ₀ : Measure ℝ := volume.restrict (Ioi 0)
  let H : ℝ × ℝ → ℂ := fun p ↦
    if p.2 < p.1 then Complex.exp (-z * (p.1 : ℂ)) * (k (p.1 - p.2) : ℂ) * (a p.2 : ℂ) else 0
  have hH_meas : AEStronglyMeasurable H (μ₀.prod μ₀) := by
    have hm_set : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
      isOpen_lt continuous_snd continuous_fst |>.measurableSet
    have hm_val : Measurable fun p : ℝ × ℝ ↦
        Complex.exp (-z * (p.1 : ℂ)) * (k (p.1 - p.2) : ℂ) * (a p.2 : ℂ) :=
      (((Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp continuous_fst))).mul
        (Complex.continuous_ofReal.comp (hk_cont.comp (continuous_fst.sub continuous_snd)))).mul
        (Complex.continuous_ofReal.comp (ha_cont.comp continuous_snd))).measurable
    exact (hm_val.indicator hm_set).aestronglyMeasurable.congr
      (Eventually.of_forall fun p ↦ by simp [H, Set.indicator])
  have hH_ind : ∀ {s : ℝ}, s ∈ Ioi (0 : ℝ) →
      (fun u : ℝ ↦ (Ioi (0 : ℝ)).indicator (fun t ↦ H (t, s)) (u + s)) =
        (Ioi (0 : ℝ)).indicator (fun u ↦
          (Complex.exp (-z * (u : ℂ)) * (k u : ℂ)) *
            (Complex.exp (-z * (s : ℂ)) * (a s : ℂ))) := fun {s} hs ↦ by
    ext u
    by_cases hu : 0 < u
    · have hus : u + s ∈ Ioi (0 : ℝ) := add_pos hu hs
      have hsu : s < u + s := by linarith
      rw [Set.indicator_of_mem hus, Set.indicator_of_mem hu]
      dsimp only [H]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hsu h, add_sub_cancel_right]
      have hexp : Complex.exp (-z * ((u + s : ℝ) : ℂ)) =
          Complex.exp (-z * (u : ℂ)) * Complex.exp (-z * (s : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hexp]; ring
    · have hnot : ¬ s < u + s := by linarith
      by_cases hus : 0 < u + s <;> simp [Set.mem_Ioi, hu, hus, H, hnot]
  have hH_fin : ∫⁻ p : ℝ × ℝ, ‖H p‖ₑ ∂(μ₀.prod μ₀) < ⊤ := by
    rw [lintegral_prod_symm _ hH_meas.eNorm]
    have hae : ∀ᵐ s ∂μ₀, ∫⁻ t : ℝ, ‖H (t, s)‖ₑ ∂μ₀ =
        (∫⁻ u : ℝ, ‖Complex.exp (-z * (u : ℂ)) * (k u : ℂ)‖ₑ ∂μ₀) *
          ‖Complex.exp (-z * (s : ℂ)) * (a s : ℂ)‖ₑ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_add_right_eq_self _ s]
      have heq : (fun u : ℝ ↦ (Ioi (0 : ℝ)).indicator (fun t ↦ ‖H (t, s)‖ₑ) (u + s)) =
          (Ioi (0 : ℝ)).indicator (fun u ↦
            ‖Complex.exp (-z * (u : ℂ)) * (k u : ℂ)‖ₑ *
              ‖Complex.exp (-z * (s : ℂ)) * (a s : ℂ)‖ₑ) := by
        ext u
        have h := congrArg (‖·‖ₑ) (congrFun (hH_ind hs) u)
        by_cases hu : 0 < u <;> by_cases hus : 0 < u + s <;>
          simp_all [Set.indicator_apply, eNorm_mul]
      rw [heq, lintegral_indicator measurableSet_Ioi, lintegral_mul_const _ (by fun_prop)]
    rw [lintegral_congr_ae hae, lintegral_const_mul _ (by fun_prop)]
    exact ENNReal.mul_lt_top hk_int.2 ha_int.2
  have hH_int : Integrable H (μ₀.prod μ₀) := ⟨hH_meas, hH_fin⟩
  have hconv_ae : (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) *
      ((∫ s in (0 : ℝ)..t, k (t - s) * a s : ℝ) : ℂ)) =ᵐ[μ₀]
      fun t : ℝ ↦ ∫ s : ℝ, H (t, s) ∂μ₀ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hcast : ((∫ s in Ioc 0 t, k (t - s) * a s : ℝ) : ℂ) =
        ∫ s in Ioc 0 t, ((k (t - s) * a s : ℝ) : ℂ) := (integral_ofReal (𝕜 := ℂ)).symm
    rw [intervalIntegral.integral_of_le (le_of_lt ht), hcast, ← integral_const_mul,
      ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae ?_
    filter_upwards [volume.ae_ne t] with s hs_ne
    by_cases hs1 : s ∈ Ioc 0 t <;> by_cases hs2 : s ∈ Ioi 0
    · have hlt : s < t := lt_of_le_of_ne hs1.2 hs_ne
      simp only [Set.indicator_of_mem hs1, Set.indicator_of_mem hs2, H, hlt, ↓reduceIte,
        Complex.ofReal_mul]; ring
    · exfalso; exact hs2 hs1.1
    · have hnot : ¬ s < t := fun hlt ↦ hs1 ⟨hs2, hlt.le⟩
      simp [hs1, hs2, H, hnot]
    · simp [hs1, hs2]
  refine ⟨hH_int.integral_prod_left.congr hconv_ae.symm, ?_⟩
  rw [LaplaceTransform.complexLaplace_def, laplaceKernel_def,
    LaplaceTransform.complexLaplace_def, LaplaceTransform.complexLaplace_def,
    integral_congr_ae hconv_ae, integral_integral_swap hH_int]
  have hinner_s : ∀ᵐ s ∂μ₀, ∫ t : ℝ, H (t, s) ∂μ₀ =
      (∫ u : ℝ, Complex.exp (-z * (u : ℂ)) * (k u : ℂ) ∂μ₀) *
        (Complex.exp (-z * (s : ℂ)) * (a s : ℂ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [← integral_indicator measurableSet_Ioi, ← integral_add_right_eq_self _ s,
      hH_ind hs, integral_indicator measurableSet_Ioi, integral_mul_const]
  rw [integral_congr_ae hinner_s, integral_const_mul]

/-- Laplace-domain delay equation `\eqref{THE CHOSEN ONE}` and resolvent representation
`\eqref{here is A}` for `modelAmp` in `{z : ℂ | 0 < z.re}`. -/
theorem laplace_modelAmp_eq (q : ℝ → ℝ) (hq : MemLp q 2 (volume : Measure ℝ))
    {ω : ℝ} (hω : ω ≠ 0) (ψ₀ : ℝ → ℂ) (hψ₀ : MemLp ψ₀ 2 (volume : Measure ℝ)) (a₀ : ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) (hac : MeasureTheory.ExpBoundedOnIci ρ (autoCorr q))
    (hfj : MeasureTheory.ExpBoundedOnIci ρ (forcingJ q ω ψ₀))
    {z : ℂ} (hz : 0 < z.re) :
    let A := LaplaceTransform.complexLaplace (fun t ↦ (modelAmp q hq ω ψ₀ hψ₀ a₀ t : ℂ)) z
    z * A - (a₀ : ℂ) = laplaceForcing q ω ψ₀ z - laplaceKernel q ω z * A ∧
      (z + laplaceKernel q ω z ≠ 0 →
        A = ((a₀ : ℂ) + laplaceForcing q ω ψ₀ z) * laplaceResolv q ω z) := by
  dsimp only
  let a := modelAmp q hq ω ψ₀ hψ₀ a₀
  let a' : ℝ → ℝ := fun t ↦ forcingJ q ω ψ₀ t -
    ∫ s in (0 : ℝ)..t, delayKernel q ω (t - s) * a s
  have hsol := isModelSolution_modelField_modelAmp q hq ω ψ₀ hψ₀ a₀
  have hcd := ((isModelSolution_iff q hq ω _ a).mp hsol).1
  have ha_cont : Continuous a := continuous_snd.comp hcd.continuous
  have hderiv : ∀ t : ℝ, HasDerivAt a (a' t) t :=
    hasDerivAt_modelAmp_delay q hq hω ψ₀ hψ₀ a₀
  have ha'_eq : a' = deriv a := funext fun t ↦ (hderiv t).deriv.symm
  have ha'_cont : Continuous a' := by
    rw [ha'_eq]; exact (contDiff_one_iff_deriv.mp (contDiff_snd.comp hcd)).2
  have ha_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * (a t : ℂ)) (Ioi 0) :=
    integrableOn_cexp_neg_mul_of_expBoundedOnIci ha_cont
      (expBoundedOnIci_zero_modelAmp q hq ω ψ₀ hψ₀ a₀) (by linarith)
  have hj_int :
      IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * (forcingJ q ω ψ₀ t : ℂ)) (Ioi 0) :=
    integrableOn_cexp_neg_mul_of_expBoundedOnIci (continuous_forcingJ hq ω hψ₀) hfj
      (by linarith)
  obtain ⟨hc_int, hc_lap⟩ := complexLaplace_convolution_delayKernel hq hψ₀ a₀ hρ hac hz
  have ha'_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * (a' t : ℂ)) (Ioi 0) := by
    have heq : (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * (a' t : ℂ)) =
        fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * (forcingJ q ω ψ₀ t : ℂ) -
          Complex.exp (-z * (t : ℂ)) *
            ((∫ s in (0 : ℝ)..t, delayKernel q ω (t - s) * a s : ℝ) : ℂ) := by
      ext t; dsimp only [a']; push_cast; ring
    rw [heq]; exact hj_int.sub hc_int
  have hIBP : ∀ R : ℝ, 0 < R →
      z * ∫ t in (0 : ℝ)..R, Complex.exp (-z * (t : ℂ)) * (a t : ℂ) =
        (a₀ : ℂ) - Complex.exp (-z * (R : ℂ)) * (a R : ℂ) +
          ∫ t in (0 : ℝ)..R, Complex.exp (-z * (t : ℂ)) * (a' t : ℂ) := fun R _ ↦ by
    have hprod_deriv : ∀ t : ℝ,
        HasDerivAt (fun r : ℝ ↦ Complex.exp (-z * (r : ℂ)) * (a r : ℂ))
          (-z * (Complex.exp (-z * (t : ℂ)) * (a t : ℂ)) +
            Complex.exp (-z * (t : ℂ)) * (a' t : ℂ)) t := fun t ↦
      ((hasDerivAt_cexp_const_mul (-z) t).mul (hderiv t).ofReal_comp).congr_deriv (by ring)
    have hcont1 : Continuous fun t : ℝ ↦ -z * (Complex.exp (-z * (t : ℂ)) * (a t : ℂ)) := by
      fun_prop
    have hcont2 : Continuous fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * (a' t : ℂ) :=
      Continuous.mul (by fun_prop) (Complex.continuous_ofReal.comp ha'_cont)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hprod_deriv t)
      ((hcont1.add hcont2).intervalIntegrable 0 R)
    rw [intervalIntegral.integral_add (hcont1.intervalIntegrable 0 R)
      (hcont2.intervalIntegrable 0 R), intervalIntegral.integral_const_mul] at hftc
    have ha0_eq : a 0 = a₀ := modelAmp_zero q hq ω ψ₀ hψ₀ a₀
    rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, ha0_eq] at hftc
    linear_combination -hftc
  have hlim_bd : Tendsto (fun R : ℝ ↦ Complex.exp (-z * (R : ℂ)) * (a R : ℂ)) atTop (𝓝 0) := by
    let M : ℝ := Real.sqrt (2 * modelEnergy ω (hψ₀.toLp ψ₀) a₀)
    have h0 : Tendsto (fun R : ℝ ↦ M * Real.exp (-(z.re * R))) atTop (𝓝 0) := by
      have h0_aux := (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hz))).const_mul M
      rw [mul_zero] at h0_aux
      exact h0_aux.congr fun R ↦ by dsimp only [Function.comp_apply, id_eq]; rw [neg_mul]
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds h0 (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R _
    rw [norm_mul, Complex.norm_exp, neg_mul, Complex.neg_re, Complex.re_mul_ofReal,
      Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (abs_modelAmp_le_sqrt_two_energy q hq ω ψ₀ hψ₀ a₀ R)
      (Real.exp_pos _).le).trans_eq (mul_comm _ _)
  have hL_eq : z * LaplaceTransform.complexLaplace (fun t ↦ (a t : ℂ)) z =
      (a₀ : ℂ) + LaplaceTransform.complexLaplace (fun t ↦ (a' t : ℂ)) z := by
    rw [LaplaceTransform.complexLaplace_def, LaplaceTransform.complexLaplace_def]
    exact tendsto_nhds_unique
      (by simpa only [id_eq] using
        (((intervalIntegral_tendsto_integral_Ioi 0 ha_int tendsto_id).const_mul z).congr'
          (eventually_gt_atTop (0 : ℝ) |>.mono hIBP)))
      (by simpa only [sub_zero, id_eq] using ((tendsto_const_nhds.sub hlim_bd).add
        (intervalIntegral_tendsto_integral_Ioi 0 ha'_int tendsto_id)))
  have hsub_lap : LaplaceTransform.complexLaplace (fun t ↦ (a' t : ℂ)) z =
      laplaceForcing q ω ψ₀ z - laplaceKernel q ω z *
        LaplaceTransform.complexLaplace (fun t ↦ (a t : ℂ)) z := by
    have heq : (fun t : ℝ ↦ (a' t : ℂ)) = (fun t : ℝ ↦ (forcingJ q ω ψ₀ t : ℂ)) -
        (fun t : ℝ ↦ ((∫ s in (0 : ℝ)..t, delayKernel q ω (t - s) * a s : ℝ) : ℂ)) := by
      ext t; dsimp only [a']; push_cast; rfl
    rw [heq, LaplaceTransform.complexLaplace_sub hj_int hc_int, laplaceForcing_def, hc_lap]
  have hmain : z * LaplaceTransform.complexLaplace (fun t ↦ (a t : ℂ)) z - (a₀ : ℂ) =
      laplaceForcing q ω ψ₀ z -
        laplaceKernel q ω z * LaplaceTransform.complexLaplace (fun t ↦ (a t : ℂ)) z := by
    linear_combination hL_eq + hsub_lap
  refine ⟨hmain, fun hz_ne ↦ ?_⟩
  rw [laplaceResolv_def]
  have hmul : (z + laplaceKernel q ω z) *
      LaplaceTransform.complexLaplace (fun t ↦ (a t : ℂ)) z =
      (a₀ : ℂ) + laplaceForcing q ω ψ₀ z := by
    linear_combination hmain
  calc LaplaceTransform.complexLaplace (fun t ↦ (a t : ℂ)) z
      = ((z + laplaceKernel q ω z) *
          LaplaceTransform.complexLaplace (fun t ↦ (a t : ℂ)) z) *
            (z + laplaceKernel q ω z)⁻¹ := by
        rw [mul_comm, ← mul_assoc, inv_mul_cancel₀ hz_ne, one_mul]
    _ = ((a₀ : ℂ) + laplaceForcing q ω ψ₀ z) * (z + laplaceKernel q ω z)⁻¹ := by
        rw [hmul]

end Papers.arxiv_2202_06339
