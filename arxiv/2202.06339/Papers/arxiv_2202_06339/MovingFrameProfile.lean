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

public import Papers.arxiv_2202_06339.DelayEquation
public import Papers.arxiv_2202_06339.ResolventPole

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Moving-Frame Radiation Dynamics and Asymptotic Spatial Profile Analysis

This module formalizes the pointwise oscillator-field evolution, stationary-frame large-time limit,
moving-frame Laplace convolution-shift representation, simple-pole residue formula, asymptotic
spatial profile properties, and Duhamel moving-frame decomposition for J. Douglas Wright,
"A simple model of radiating solitary waves" (`arXiv:2202.06339v1`), proved under standard Lean
axioms.

## Main declarations

- **Pointwise ODE and stationary-frame limit** (Section 4, `lines 639–652`, Corollary 4.1):
  `cexp_neg_mul_duhamelField`, `hasDerivAt_duhamelField`, `hasDerivAt_spacetimeField`,
  `tendsto_cexp_neg_mul_spacetimeField_atTop_of_memLp`,
  `tendsto_cexp_neg_mul_spacetimeField_atTop`.
- **Moving-frame field, Laplace convolution-shift, and residue** (`lines 657–682`,
  `\eqref{duhammove}`, `\eqref{sigma}`): `fundMovingFrame`, `fundMovingFrame_def`,
  `fundMovingFrame_zero_time`, `fundMovingFrame_eq_integral`, `shiftedLaplace_congr_ae`,
  `asymptoticProfile_congr_ae`, `differentiableOn_shiftedLaplace`, `exists_norm_shiftedLaplace_le`,
  `complexLaplace_fundMovingFrame`, `tendsto_residue_fundMovingFrame`.
- **Asymptotic spatial profile analysis** (`lines 706–739`): `shiftedLaplace_neg_I_mul_eq`,
  `tendsto_cexp_mul_shiftedLaplace_neg_I_atBot`, `exists_norm_asymptoticProfile_le_exp_neg`,
  `exists_norm_shiftedLaplace_neg_I_le_exp_neg`,
  `exists_norm_asymptoticProfile_sub_shiftedLaplace_le`,
  `exists_norm_shiftedLaplace_neg_I_le_div_abs`, `exists_norm_shiftedLaplace_neg_I_sub_le_div_sq`,
  `exists_norm_asymptoticProfile_sub_core_le`.
- **Duhamel moving-frame transfer** (`lines 684–699`, Theorem 4.2): `duhamel_movingFrame_decomp`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped Interval

namespace Papers.arxiv_2202_06339

/-! ### 1. Pointwise Oscillator ODE and Stationary-Frame Asymptotics -/

private lemma hasDerivAt_cexp_mul_ofReal (c : ℂ) (t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ Complex.exp (c * (r : ℂ))) (c * Complex.exp (c * (t : ℂ))) t :=
  (((hasDerivAt_id t).ofReal_comp.const_mul c).cexp).congr_deriv (by simp; ring)

private lemma norm_cexp_I_mul_real (c s : ℝ) :
    ‖Complex.exp (Complex.I * (c : ℂ) * (s : ℂ))‖ = 1 := by
  rw [show Complex.I * (c : ℂ) * (s : ℂ) = ((c * s : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma cexp_neg_mul_cexp_pos (ω t : ℝ) :
    Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) *
      Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) = 1 := by
  rw [← Complex.exp_add, show -Complex.I * (ω : ℂ) * (t : ℂ) +
    Complex.I * (ω : ℂ) * (t : ℂ) = 0 by ring, Complex.exp_zero]

private lemma continuous_modelAmp_aux (q : ℝ → ℝ) (hq : MemLp q 2 volume) (ω : ℝ)
    (ψ₀ : ℝ → ℂ) (hψ₀ : MemLp ψ₀ 2 volume) (a₀ : ℝ) :
    Continuous (modelAmp q hq ω ψ₀ hψ₀ a₀) :=
  continuous_snd.comp (((isModelSolution_iff q hq ω _ _).mp
    (isModelSolution_modelField_modelAmp q hq ω ψ₀ hψ₀ a₀)).1.continuous)

private lemma tendsto_const_mul_exp_neg_atTop {c : ℝ} (hc : 0 < c) (B : ℝ) :
    Tendsto (fun t : ℝ ↦ B * Real.exp (-c * t)) atTop (𝓝 0) := by
  simpa only [mul_zero, Function.comp_def, id_eq] using
    (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc))).const_mul
      B

/-- Factoring out the free-oscillator phase `exp (i ω t)` from `duhamelField` yields the
variation-of-constants integral on `0..t`. -/
theorem cexp_neg_mul_duhamelField (q : ℝ → ℝ) (ω : ℝ) (ψ₀ : ℝ → ℂ) (a : ℝ → ℝ) (x t : ℝ) :
    Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) * duhamelField q ω ψ₀ a x t =
      ψ₀ x + (ω : ℂ) * ∫ s in (0 : ℝ)..t,
        Complex.exp (-Complex.I * (ω : ℂ) * (s : ℂ)) * (a s : ℂ) * (q (x - s) : ℂ) := by
  rw [duhamelField_def, mul_add, ← mul_assoc, cexp_neg_mul_cexp_pos, one_mul,
    mul_left_comm _ (ω : ℂ), ← intervalIntegral.integral_const_mul]
  congr 2; refine intervalIntegral.integral_congr fun s _ ↦ ?_
  have hexp : Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) *
      Complex.exp (Complex.I * (ω : ℂ) * ((t - s : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * (ω : ℂ) * (s : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  linear_combination (a s : ℂ) * (q (x - s) : ℂ) * hexp

/-- When `q` and `a` are continuous, `duhamelField q ω ψ₀ a x` satisfies the pointwise driven
harmonic-oscillator ODE in time at every `(x, t) ∈ ℝ × ℝ`. -/
theorem hasDerivAt_duhamelField {q : ℝ → ℝ} (hq_cont : Continuous q) (ω : ℝ) (ψ₀ : ℝ → ℂ)
    {a : ℝ → ℝ} (ha_cont : Continuous a) (x t : ℝ) :
    HasDerivAt (fun τ ↦ duhamelField q ω ψ₀ a x τ)
      (Complex.I * (ω : ℂ) * duhamelField q ω ψ₀ a x t +
        (ω : ℂ) * (a t : ℂ) * (q (x - t) : ℂ)) t := by
  let g : ℝ → ℂ := fun s ↦
    Complex.exp (-Complex.I * (ω : ℂ) * (s : ℂ)) * (a s : ℂ) * (q (x - s) : ℂ)
  have hg_cont : Continuous g := by fun_prop
  have hduham_eq : (fun τ : ℝ ↦ duhamelField q ω ψ₀ a x τ) =
      fun τ : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ)) *
        (ψ₀ x + (ω : ℂ) * ∫ s in (0 : ℝ)..τ, g s) := funext fun τ ↦ by
    have hmul := congrArg (Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ)) * ·)
      (cexp_neg_mul_duhamelField q ω ψ₀ a x τ)
    rwa [← mul_assoc, mul_comm (Complex.exp _) (Complex.exp _), cexp_neg_mul_cexp_pos,
      one_mul] at hmul
  have hint_deriv : HasDerivAt (fun τ ↦ ∫ s in (0 : ℝ)..τ, g s) (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 t)
      (hg_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hg_cont.continuousAt
  rw [hduham_eq]
  refine ((hasDerivAt_cexp_mul_ofReal (Complex.I * (ω : ℂ)) t).mul
    ((hint_deriv.const_mul (ω : ℂ)).const_add (ψ₀ x))).congr_deriv ?_
  linear_combination Complex.I * (ω : ℂ) * (congrFun hduham_eq t).symm +
    (ω : ℂ) * (a t : ℂ) * (q (x - t) : ℂ) * cexp_neg_mul_cexp_pos ω t

/-- When `q` is continuous and `q, ψ₀ ∈ L²`, `spacetimeField` satisfies the driven oscillator ODE
pointwise at every `(x, t) ∈ ℝ × ℝ`. -/
theorem hasDerivAt_spacetimeField {q : ℝ → ℝ} (hq_cont : Continuous q)
    (hq : MemLp q 2 volume) (ω : ℝ) {ψ₀ : ℝ → ℂ} (hψ₀ : MemLp ψ₀ 2 volume) (a₀ x t : ℝ) :
    HasDerivAt (fun τ ↦ spacetimeField q hq ω ψ₀ hψ₀ a₀ x τ)
      (Complex.I * (ω : ℂ) * spacetimeField q hq ω ψ₀ hψ₀ a₀ x t +
        (ω : ℂ) * (modelAmp q hq ω ψ₀ hψ₀ a₀ t : ℂ) * (q (x - t) : ℂ)) t := by
  simpa only [spacetimeField_def] using
    hasDerivAt_duhamelField hq_cont ω ψ₀ (continuous_modelAmp_aux q hq ω ψ₀ hψ₀ a₀) x t

/-- Pointwise stationary-frame asymptotic limit of `exp (-i ω t) * spacetimeField` as `t → +∞`
for any initial field `ψ₀ ∈ L²(ℝ; ℂ)` and exponentially localized profile
`hq : MeasureTheory.MemExpW1Infty ρ q`. -/
theorem tendsto_cexp_neg_mul_spacetimeField_atTop_of_memLp {ρ : ℝ} (hρ : 0 < ρ)
    {q : ℝ → ℝ} (hq : MeasureTheory.MemExpW1Infty ρ q) (ω : ℝ)
    {ψ₀ : ℝ → ℂ} (hψ₀ : MemLp ψ₀ 2 volume) (a₀ x : ℝ) :
    let a := modelAmp q (hq.memLp_two hρ) ω ψ₀ hψ₀ a₀
    IntegrableOn
      (fun s : ℝ ↦ Complex.exp (-Complex.I * (ω : ℂ) * (s : ℂ)) * (a s : ℂ) * (q (x - s) : ℂ))
      (Set.Ioi 0) ∧
    Tendsto
      (fun t : ℝ ↦ Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) *
        spacetimeField q (hq.memLp_two hρ) ω ψ₀ hψ₀ a₀ x t)
      atTop (𝓝 (ψ₀ x + (ω : ℂ) * ∫ s in Set.Ioi (0 : ℝ),
        Complex.exp (-Complex.I * (ω : ℂ) * (s : ℂ)) * (a s : ℂ) * (q (x - s) : ℂ))) := by
  dsimp only
  let hq2 := hq.memLp_two hρ
  let a := modelAmp q hq2 ω ψ₀ hψ₀ a₀
  have ha_cont : Continuous a := continuous_modelAmp_aux q hq2 ω ψ₀ hψ₀ a₀
  have hq_sub : Integrable (fun s : ℝ ↦ q (x - s)) volume :=
    (Measure.measurePreserving_sub_left (volume : Measure ℝ) x).integrable_comp_of_integrable
      (hq.integrable hρ)
  let g : ℝ → ℂ := fun s ↦
    Complex.exp (-Complex.I * (ω : ℂ) * (s : ℂ)) * (a s : ℂ) * (q (x - s) : ℂ)
  have hg_meas : AEStronglyMeasurable g volume :=
    ((by fun_prop : Continuous fun s : ℝ ↦
      Complex.exp (-Complex.I * (ω : ℂ) * (s : ℂ)) * (a s : ℂ)).aestronglyMeasurable).mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hq_sub.aestronglyMeasurable)
  have hg_int : IntegrableOn g (Set.Ioi 0) := by
    refine ((hq_sub.norm.const_mul (Real.sqrt (2 * modelEnergy ω (hψ₀.toLp ψ₀) a₀))).mono' hg_meas
      (Eventually.of_forall fun s ↦ ?_)).integrableOn
    rw [norm_mul, norm_mul, show ‖Complex.exp (-Complex.I * (ω : ℂ) * (s : ℂ))‖ = 1 by
      simpa [neg_mul] using norm_cexp_I_mul_real (-ω) s, one_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (abs_modelAmp_le_sqrt_two_energy q hq2 ω ψ₀ hψ₀ a₀ s)
      (norm_nonneg _)
  refine ⟨hg_int, ?_⟩
  rw [show (fun t : ℝ ↦ Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) *
      spacetimeField q hq2 ω ψ₀ hψ₀ a₀ x t) = fun t ↦ ψ₀ x + (ω : ℂ) * ∫ s in (0 : ℝ)..t, g s from
    funext fun t ↦ by rw [spacetimeField_def]; exact cexp_neg_mul_duhamelField q ω ψ₀ a x t]
  exact tendsto_const_nhds.add
    ((intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hg_int tendsto_id).const_mul (ω : ℂ))

/-- Pointwise stationary-frame asymptotic limit of `exp (-i ω t) * spacetimeField` as `t → +∞`
for exponentially localized profile `MemExpW1Infty ρ q` and initial field satisfying
`MemLp (fun x ↦ Real.exp (ρ * |x|) • ψ₀ x) ⊤ volume`. -/
theorem tendsto_cexp_neg_mul_spacetimeField_atTop {ρ : ℝ} (hρ : 0 < ρ)
    {q : ℝ → ℝ} (hq : MeasureTheory.MemExpW1Infty ρ q)
    {ψ₀ : ℝ → ℂ} (hψ₀ : MemLp (fun x ↦ Real.exp (ρ * |x|) • ψ₀ x) ⊤ volume)
    (ω a₀ x : ℝ) :
    let hψ₀_l2 := MeasureTheory.memLp_of_memLp_top_exp_mul_abs hρ hψ₀ one_le_two
    let a := modelAmp q (hq.memLp_two hρ) ω ψ₀ hψ₀_l2 a₀
    IntegrableOn
      (fun s : ℝ ↦ Complex.exp (-Complex.I * (ω : ℂ) * (s : ℂ)) * (a s : ℂ) * (q (x - s) : ℂ))
      (Set.Ioi 0) ∧
    Tendsto
      (fun t : ℝ ↦ Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) *
        spacetimeField q (hq.memLp_two hρ) ω ψ₀ hψ₀_l2 a₀ x t)
      atTop (𝓝 (ψ₀ x + (ω : ℂ) * ∫ s in Set.Ioi (0 : ℝ),
        Complex.exp (-Complex.I * (ω : ℂ) * (s : ℂ)) * (a s : ℂ) * (q (x - s) : ℂ))) :=
  tendsto_cexp_neg_mul_spacetimeField_atTop_of_memLp hρ hq ω
    (MeasureTheory.memLp_of_memLp_top_exp_mul_abs hρ hψ₀ one_le_two) a₀ x

/-! ### 2. Fundamental Moving-Frame Field, Shifted Laplace Transform, and Simple-Pole Residue -/

/-- Fundamental moving-frame oscillator field `γ_ω(l, t) = ψ(t + l, t)` starting from `ψ₀ = 0`
and `a₀ = 1`. -/
def fundMovingFrame (q : ℝ → ℝ) (hq : MemLp q 2 volume) (ω l t : ℝ) : ℂ :=
  spacetimeField q hq ω 0 MemLp.zero 1 (t + l) t

/-- Defining formula for `Papers.arxiv_2202_06339.fundMovingFrame`. -/
theorem fundMovingFrame_def (q : ℝ → ℝ) (hq : MemLp q 2 volume) (ω l t : ℝ) :
    fundMovingFrame q hq ω l t = spacetimeField q hq ω 0 MemLp.zero 1 (t + l) t := rfl

/-- Initial value of `fundMovingFrame` at `t = 0`. -/
@[simp, grind =]
theorem fundMovingFrame_zero_time (q : ℝ → ℝ) (hq : MemLp q 2 volume) (ω l : ℝ) :
    fundMovingFrame q hq ω l 0 = 0 := by
  rw [fundMovingFrame_def, spacetimeField_zero_time, Pi.zero_apply]

/-- Integral representation of `fundMovingFrame` in terms of `fundAmp`. -/
theorem fundMovingFrame_eq_integral (q : ℝ → ℝ) (hq : MemLp q 2 volume) (ω l t : ℝ) :
    fundMovingFrame q hq ω l t = (ω : ℂ) * ∫ s in (0 : ℝ)..t,
      Complex.exp (Complex.I * (ω : ℂ) * ((t - s : ℝ) : ℂ)) *
        (fundAmp q hq ω s : ℂ) * (q (t + l - s) : ℂ) := by
  rw [fundMovingFrame_def, spacetimeField_def, duhamelField_def, Pi.zero_apply, mul_zero,
    zero_add]; congr 2

/-- Almost-everywhere congruence of `shiftedLaplace` in the profile `q`. -/
theorem shiftedLaplace_congr_ae {q₁ q₂ : ℝ → ℝ} (hq : q₁ =ᵐ[volume] q₂) (l : ℝ) (z : ℂ) :
    shiftedLaplace q₁ l z = shiftedLaplace q₂ l z := by
  rw [shiftedLaplace_def, shiftedLaplace_def, LaplaceTransform.complexLaplace_def,
    LaplaceTransform.complexLaplace_def]
  have htr := (measurePreserving_add_right (volume : Measure ℝ) l
    ).quasiMeasurePreserving.ae_eq_comp hq
  exact integral_congr_ae ((ae_restrict_of_ae htr).mono fun t ht ↦
    congrArg (fun r : ℝ ↦ Complex.exp (-z * (t : ℂ)) * (r : ℂ)) ht)

/-- Almost-everywhere congruence of `asymptoticProfile` in the profile `q`. -/
theorem asymptoticProfile_congr_ae {q₁ q₂ : ℝ → ℝ} (hq : q₁ =ᵐ[volume] q₂) (θ ω l : ℝ) :
    asymptoticProfile q₁ θ ω l = asymptoticProfile q₂ θ ω l := by
  rw [asymptoticProfile_def, asymptoticProfile_def]; exact shiftedLaplace_congr_ae hq l _

private lemma exp_shift_bound_of_abs_bound {ρ C : ℝ} (hρ : 0 < ρ) {qRep : ℝ → ℝ}
    (hqRep_bd : ∀ x : ℝ, Real.exp (ρ * |x|) * |qRep x| ≤ C) (l : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (ρ * t) * |qRep (t + l)| ≤ C * Real.exp (ρ * |l|) := by
  have htri : t ≤ |t + l| + |l| := by
    simpa [abs_of_nonneg ht, abs_neg] using abs_add_le (t + l) (-l)
  have hexp : Real.exp (ρ * t) ≤ Real.exp (ρ * |t + l|) * Real.exp (ρ * |l|) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
  exact ((mul_le_mul_of_nonneg_right hexp (abs_nonneg _)).trans_eq (by ring)).trans
    (mul_le_mul_of_nonneg_right (hqRep_bd (t + l)) (Real.exp_pos _).le)

private lemma abs_qRep_shift_le {ρ C : ℝ} (hρ : 0 < ρ) {qRep : ℝ → ℝ}
    (hqRep_bd : ∀ x : ℝ, Real.exp (ρ * |x|) * |qRep x| ≤ C) (l : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    |qRep (t + l)| ≤ C * Real.exp (ρ * |l|) * Real.exp (-ρ * t) := by
  have h1 : |qRep (t + l)| = (Real.exp (ρ * t) * |qRep (t + l)|) * Real.exp (-ρ * t) := by
    rw [mul_assoc, mul_comm |qRep (t + l)|, ← mul_assoc, ← Real.exp_add,
      show ρ * t + -ρ * t = 0 by ring, Real.exp_zero, one_mul]
  exact h1 ▸ mul_le_mul_of_nonneg_right (exp_shift_bound_of_abs_bound hρ hqRep_bd l ht)
    (Real.exp_pos _).le

private lemma expBoundedOnIci_shift_of_abs_bound {ρ C : ℝ} (hρ : 0 < ρ) {qRep : ℝ → ℝ}
    (hqRep_bd : ∀ x : ℝ, Real.exp (ρ * |x|) * |qRep x| ≤ C) (l : ℝ) :
    MeasureTheory.ExpBoundedOnIci ρ (fun t : ℝ ↦ qRep (t + l)) ∧
      MeasureTheory.expSupNorm ρ (fun t : ℝ ↦ qRep (t + l)) ≤ C * Real.exp (ρ * |l|) := by
  have hpt : ∀ t : ℝ, 0 ≤ t → Real.exp (ρ * t) * ‖qRep (t + l)‖ ≤ C * Real.exp (ρ * |l|) :=
    fun t ht ↦ Real.norm_eq_abs _ ▸ exp_shift_bound_of_abs_bound hρ hqRep_bd l ht
  exact ⟨(MeasureTheory.expBoundedOnIci_iff ρ _).mpr ⟨C * Real.exp (ρ * |l|), hpt⟩,
    MeasureTheory.expSupNorm_le hpt⟩

private lemma integrableOn_cexp_qRep_shift {ρ C : ℝ} (hρ : 0 < ρ) {qRep : ℝ → ℝ}
    (hqRep_cont : Continuous qRep) (hqRep_bd : ∀ x : ℝ, Real.exp (ρ * |x|) * |qRep x| ≤ C)
    (l : ℝ) {z : ℂ} (hz : -ρ < z.re) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * (qRep (t + l) : ℂ)) (Set.Ioi 0) :=
  LaplaceTransform.integrableOn_cexp_neg_mul_of_exp_bound
    (by fun_prop : Continuous fun t : ℝ ↦ (qRep (t + l) : ℂ)).aestronglyMeasurable
    (M := C * Real.exp (ρ * |l|)) (σ := -ρ)
    (fun t ht ↦ by simpa only [Complex.norm_real, Real.norm_eq_abs] using
      abs_qRep_shift_le hρ hqRep_bd l ht) hz

private lemma norm_setIntegral_Ioi_le_of_exp_neg {a B : ℝ} (ha : 0 < a) (t : ℝ) {f : ℝ → ℂ}
    (hf : ∀ u : ℝ, t < u → ‖f u‖ ≤ B * Real.exp (-a * u)) :
    ‖∫ u in Set.Ioi t, f u‖ ≤ B * Real.exp (-a * t) / a := by
  refine (norm_integral_le_of_norm_le ((exp_neg_integrableOn_Ioi t ha).const_mul B)
    ((ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦ hf u hu)).trans_eq ?_
  rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr ha) t]; field_simp [ha.ne']

private lemma expBoundedOnIci_autoCorr_of_lt {ρ ρ₁ : ℝ} (hρ : 0 < ρ)
    {q : ℝ → ℝ} (hq : MeasureTheory.MemExpW1Infty ρ q) (hρ₁ : ρ₁ < ρ) :
    MeasureTheory.ExpBoundedOnIci ρ₁ (autoCorr q) := by
  have hac_pos : MeasureTheory.MemExpW1InftyPos ρ₁ (autoCorr q) := by
    rw [show autoCorr q = fun t : ℝ ↦ ∫ x : ℝ, q (x + t) * q x from funext (autoCorr_def q)]
    exact MeasureTheory.memExpW1InftyPos_autoCorr_of_memExpW1Infty hρ hq hρ₁
  exact hac_pos.expBoundedOnIci_of_continuousOn (continuous_autoCorr (hq.memLp_two hρ)).continuousOn

/-- Analyticity of `shiftedLaplace q l` on `{z : ℂ | -ρ < z.re}` for every spatial offset `l : ℝ`
when `hq : MeasureTheory.MemExpW1Infty ρ q`. -/
theorem differentiableOn_shiftedLaplace {ρ : ℝ} (hρ : 0 < ρ)
    {q : ℝ → ℝ} (hq : MeasureTheory.MemExpW1Infty ρ q) (l : ℝ) :
    DifferentiableOn ℂ (shiftedLaplace q l) {z : ℂ | -ρ < z.re} := by
  obtain ⟨qRep, C, _, hq_ae, hqRep_bd⟩ := hq.continuous_rep
  rw [show shiftedLaplace q l = fun z : ℂ ↦
      ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) * (qRep (t + l) : ℂ) from
    funext fun z ↦ by
      rw [shiftedLaplace_congr_ae hq_ae l z, shiftedLaplace_def,
        LaplaceTransform.complexLaplace_def] ]
  exact MeasureTheory.differentiableOn_integral_cexp_neg_mul_of_expBoundedOnIci
    (expBoundedOnIci_shift_of_abs_bound hρ hqRep_bd l).1

/-- Uniform exponential-in-`|l|` bound on `shiftedLaplace q l z` across `{z : ℂ | -ρ < z.re}`. -/
theorem exists_norm_shiftedLaplace_le {ρ : ℝ} (hρ : 0 < ρ)
    {q : ℝ → ℝ} (hq : MeasureTheory.MemExpW1Infty ρ q) :
    ∃ C ≥ 0, ∀ l : ℝ, ∀ z : ℂ, -ρ < z.re →
      ‖shiftedLaplace q l z‖ ≤ C * Real.exp (ρ * |l|) / (z.re + ρ) := by
  obtain ⟨qRep, C, _, hq_ae, hqRep_bd⟩ := hq.continuous_rep
  refine ⟨C, (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)).trans (hqRep_bd 0), fun l z hz ↦ ?_⟩
  obtain ⟨hbd, hsup⟩ := expBoundedOnIci_shift_of_abs_bound hρ hqRep_bd l
  rw [shiftedLaplace_congr_ae hq_ae l z, shiftedLaplace_def]
  exact (norm_complexLaplace_le_of_expBoundedOnIci hbd hz).trans
    (div_le_div_of_nonneg_right hsup (by linarith))

private lemma complexLaplace_convolution_continuous {k g : ℝ → ℂ}
    (hk_cont : Continuous k) (hg_cont : Continuous g) {z : ℂ}
    (hk_int : IntegrableOn (fun u : ℝ ↦ Complex.exp (-z * (u : ℂ)) * k u) (Ioi 0))
    (hg_int : IntegrableOn (fun s : ℝ ↦ Complex.exp (-z * (s : ℂ)) * g s) (Ioi 0)) :
    LaplaceTransform.complexLaplace (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, k (t - s) * g s) z =
      LaplaceTransform.complexLaplace k z * LaplaceTransform.complexLaplace g z := by
  let μ₀ : Measure ℝ := volume.restrict (Ioi 0)
  let H : ℝ × ℝ → ℂ := fun p ↦
    if p.2 < p.1 then Complex.exp (-z * (p.1 : ℂ)) * k (p.1 - p.2) * g p.2 else 0
  have hH_meas : AEStronglyMeasurable H (μ₀.prod μ₀) :=
    (((by fun_prop : Continuous fun p : ℝ × ℝ ↦
        Complex.exp (-z * (p.1 : ℂ)) * k (p.1 - p.2) * g p.2).measurable.indicator
      (isOpen_lt continuous_snd continuous_fst).measurableSet).aestronglyMeasurable).congr
      (Eventually.of_forall fun p ↦ by simp [H, Set.indicator])
  have hH_ind : ∀ {s : ℝ}, s ∈ Ioi (0 : ℝ) →
      (fun u : ℝ ↦ (Ioi (0 : ℝ)).indicator (fun t ↦ H (t, s)) (u + s)) =
        (Ioi (0 : ℝ)).indicator fun u ↦
          (Complex.exp (-z * (u : ℂ)) * k u) * (Complex.exp (-z * (s : ℂ)) * g s) :=
    fun {s} hs ↦ funext fun u ↦ by
      by_cases hu : 0 < u
      · rw [Set.indicator_of_mem (add_pos hu hs), Set.indicator_of_mem hu]
        dsimp only [H]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (by linarith : s < u + s) h, add_sub_cancel_right]
        have hexp : Complex.exp (-z * ((u + s : ℝ) : ℂ)) =
            Complex.exp (-z * (u : ℂ)) * Complex.exp (-z * (s : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        linear_combination k u * g s * hexp
      · by_cases hus : 0 < u + s <;>
          simp [Set.mem_Ioi, hu, hus, H, show ¬ s < u + s by linarith]
  have hH_int : Integrable H (μ₀.prod μ₀) := by
    refine ⟨hH_meas, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod_symm _ hH_meas.eNorm]
    have hae : ∀ᵐ s ∂μ₀, ∫⁻ t : ℝ, ‖H (t, s)‖ₑ ∂μ₀ =
        (∫⁻ u : ℝ, ‖Complex.exp (-z * (u : ℂ)) * k u‖ₑ ∂μ₀) *
          ‖Complex.exp (-z * (s : ℂ)) * g s‖ₑ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_add_right_eq_self _ s,
        show (fun u : ℝ ↦ (Ioi (0 : ℝ)).indicator (fun t ↦ ‖H (t, s)‖ₑ) (u + s)) =
          (Ioi (0 : ℝ)).indicator fun u ↦
            ‖Complex.exp (-z * (u : ℂ)) * k u‖ₑ * ‖Complex.exp (-z * (s : ℂ)) * g s‖ₑ from
          funext fun u ↦ by
            have hu_eq := congrArg (‖·‖ₑ) (congrFun (hH_ind hs) u)
            by_cases hu : 0 < u
            · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr (add_pos hu hs)),
                Set.indicator_of_mem (Set.mem_Ioi.mpr hu)] at hu_eq ⊢
              simpa [eNorm_mul] using hu_eq
            · have hu_notMem : u ∉ Ioi (0 : ℝ) := by simpa [Set.mem_Ioi] using hu
              rw [Set.indicator_of_notMem hu_notMem] at hu_eq ⊢
              simpa using hu_eq,
        lintegral_indicator measurableSet_Ioi, lintegral_mul_const _ (by fun_prop)]
    rw [lintegral_congr_ae hae, lintegral_const_mul _ (by fun_prop)]
    exact ENNReal.mul_lt_top hk_int.2 hg_int.2
  have hconv_ae : (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) *
      ∫ s in (0 : ℝ)..t, k (t - s) * g s) =ᵐ[μ₀] fun t : ℝ ↦ ∫ s : ℝ, H (t, s) ∂μ₀ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [intervalIntegral.integral_of_le ht.le, ← integral_const_mul,
      ← Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self, ← setIntegral_indicator measurableSet_Ioc]
    refine integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mp
      ((ae_restrict_of_ae (volume.ae_ne t)).mono fun s hs_ne hs0 ↦ ?_))
    by_cases hst : s < t
    · simp only [Set.indicator_of_mem (show s ∈ Set.Ioc 0 t from ⟨Set.mem_Ioi.mp hs0, hst.le⟩),
        H, hst, ↓reduceIte, mul_assoc]
    · simp [Set.indicator_of_notMem fun h : s ∈ Set.Ioc 0 t ↦ hst (lt_of_le_of_ne h.2 hs_ne),
        H, hst]
  rw [LaplaceTransform.complexLaplace_def, LaplaceTransform.complexLaplace_def,
    LaplaceTransform.complexLaplace_def, integral_congr_ae hconv_ae,
    integral_integral_swap hH_int]
  have hinner_s : ∀ᵐ s ∂μ₀, ∫ t : ℝ, H (t, s) ∂μ₀ =
      (∫ u : ℝ, Complex.exp (-z * (u : ℂ)) * k u ∂μ₀) * (Complex.exp (-z * (s : ℂ)) * g s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [← integral_indicator measurableSet_Ioi, ← integral_add_right_eq_self _ s,
      hH_ind hs, integral_indicator measurableSet_Ioi, integral_mul_const]
  rw [integral_congr_ae hinner_s, integral_const_mul]

/-- Laplace convolution-shift formula for `fundMovingFrame` on `{z : ℂ | 0 < z.re}` away from
zeros of `z + laplaceKernel q ω z`. -/
theorem complexLaplace_fundMovingFrame {ρ : ℝ} (hρ : 0 < ρ)
    {q : ℝ → ℝ} (hq : MeasureTheory.MemExpW1Infty ρ q) (ω l : ℝ) {z : ℂ}
    (hz : 0 < z.re) (hz_ne : z + laplaceKernel q ω z ≠ 0) :
    LaplaceTransform.complexLaplace (fun t ↦ fundMovingFrame q (hq.memLp_two hρ) ω l t) z =
      (ω : ℂ) * shiftedLaplace q l (z - Complex.I * (ω : ℂ)) * laplaceResolv q ω z := by
  by_cases hω : ω = 0
  · subst hω
    rw [show (fun t : ℝ ↦ fundMovingFrame q (hq.memLp_two hρ) 0 l t) = 0 from
      funext fun t ↦ by rw [fundMovingFrame_eq_integral]; simp,
      LaplaceTransform.complexLaplace_zero]; simp
  · let hq2 := hq.memLp_two hρ
    obtain ⟨qRep, C, hqRep_cont, hq_ae, hqRep_bd⟩ := hq.continuous_rep
    let v := fundAmp q hq2 ω
    have hv_cont : Continuous v := (continuous_modelAmp_aux q hq2 ω 0 MemLp.zero 1).congr
      fun t ↦ (fundAmp_def q hq2 ω t).symm
    have hv_lap :
        LaplaceTransform.complexLaplace (fun t ↦ (v t : ℂ)) z = laplaceResolv q ω z := by
      have h := (laplace_modelAmp_eq q hq2 hω 0 MemLp.zero 1 (by positivity : 0 < ρ / 2)
        (expBoundedOnIci_autoCorr_of_lt hρ hq (by linarith))
        ((MeasureTheory.expBoundedOnIci_iff (ρ / 2) _).mpr ⟨0, fun _ _ ↦ by simp⟩) hz).2 hz_ne
      simpa only [v, fundAmp_def, laplaceForcing_zero_init, Complex.ofReal_one, add_zero,
        one_mul] using h
    let k : ℝ → ℂ := fun u ↦ Complex.exp (Complex.I * (ω : ℂ) * (u : ℂ)) * (qRep (u + l) : ℂ)
    let g : ℝ → ℂ := fun s ↦ (v s : ℂ)
    have hk_cont : Continuous k := by fun_prop
    have hg_cont : Continuous g := by fun_prop
    have hk_exp : (fun u : ℝ ↦ Complex.exp (-z * (u : ℂ)) * k u) =
        fun u : ℝ ↦ Complex.exp (-(z - Complex.I * (ω : ℂ)) * (u : ℂ)) * (qRep (u + l) : ℂ) :=
      funext fun u ↦ by dsimp only [k]; rw [← mul_assoc, ← Complex.exp_add]; congr 2; ring
    have hk_int : IntegrableOn (fun u : ℝ ↦ Complex.exp (-z * (u : ℂ)) * k u) (Ioi 0) :=
      hk_exp ▸ integrableOn_cexp_qRep_shift hρ hqRep_cont hqRep_bd l (by simpa using by linarith)
    have hg_int : IntegrableOn (fun s : ℝ ↦ Complex.exp (-z * (s : ℂ)) * g s) (Ioi 0) :=
      LaplaceTransform.integrableOn_cexp_neg_mul_of_exp_bound hg_cont.aestronglyMeasurable
        (M := 1) (σ := 0) (fun s _ ↦ by simpa [g] using abs_fundAmp_le_one q hq2 ω s) hz
    have hfun : (fun t : ℝ ↦ fundMovingFrame q hq2 ω l t) =
        fun t : ℝ ↦ (ω : ℂ) * ∫ s in (0 : ℝ)..t, k (t - s) * g s := funext fun t ↦ by
      rw [fundMovingFrame_eq_integral]; congr 1
      have hsub := (Measure.measurePreserving_sub_left (volume : Measure ℝ)
        (t + l)).quasiMeasurePreserving.ae_eq_comp hq_ae
      refine intervalIntegral.integral_congr_ae (hsub.mono fun s hs _ ↦ ?_)
      dsimp only [Function.comp_apply] at hs
      dsimp only [k, g, v]; rw [hs, show t + l - s = t - s + l by ring]; ring
    have hk_lap : LaplaceTransform.complexLaplace k z =
        shiftedLaplace q l (z - Complex.I * (ω : ℂ)) := by
      rw [shiftedLaplace_congr_ae hq_ae l _, shiftedLaplace_def,
        LaplaceTransform.complexLaplace_def, LaplaceTransform.complexLaplace_def, hk_exp]
    rw [hfun, LaplaceTransform.complexLaplace_const_mul,
      complexLaplace_convolution_continuous hk_cont hg_cont hk_int hg_int, hk_lap, hv_lap,
      mul_assoc]

/-- Simple-pole residue limit of `(z + θ) * Γ_ω(l, z)` as `z → -θ` (`z ≠ -θ`), recovering
`ω * (1 + Re K'_ω(-θ))⁻¹ * asymptoticProfile q θ ω l`. -/
theorem tendsto_residue_fundMovingFrame {ρ : ℝ} (hρ : 0 < ρ)
    {q : ℝ → ℝ} (hq : MeasureTheory.MemExpW1Infty ρ q) {θ ω : ℝ} (l : ℝ) (hθ : θ < ρ)
    (hpole : (-(θ : ℝ) : ℂ) + laplaceKernel q ω (-(θ : ℝ) : ℂ) = 0)
    (hderiv : 1 / 2 ≤ 1 + (deriv (laplaceKernel q ω) (-(θ : ℝ) : ℂ)).re) :
    Tendsto
      (fun z : ℂ ↦ (z + (θ : ℂ)) *
        ((ω : ℂ) * shiftedLaplace q l (z - Complex.I * (ω : ℂ)) * laplaceResolv q ω z))
      (𝓝[≠] (-(θ : ℝ) : ℂ))
      (𝓝 ((ω : ℂ) * (((1 + (deriv (laplaceKernel q ω) (-(θ : ℝ) : ℂ)).re)⁻¹ : ℝ) : ℂ) *
        asymptoticProfile q θ ω l)) := by
  let c : ℂ := -(θ : ℝ)
  let ρ₁ : ℝ := (θ + ρ) / 2
  have hqq_bd := expBoundedOnIci_autoCorr_of_lt hρ hq (show ρ₁ < ρ by dsimp only [ρ₁]; linarith)
  have hopen₁ : IsOpen {z : ℂ | -ρ₁ < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hc_mem₁ : c ∈ {z : ℂ | -ρ₁ < z.re} := by
    rw [Set.mem_ofPred_eq]; dsimp only [c, ρ₁]; simp; linarith
  let f : ℂ → ℂ := fun z ↦ z + laplaceKernel q ω z
  let d : ℝ := 1 + (deriv (laplaceKernel q ω) c).re
  have hd_pos : 0 < d := by dsimp only [d]; linarith
  have hdf : HasDerivAt f (d : ℂ) c := by
    have hdK := ((differentiableOn_laplaceKernel hqq_bd ω).differentiableAt
      (hopen₁.mem_nhds hc_mem₁)).hasDerivAt
    have him0 : (deriv (laplaceKernel q ω) c).im = 0 := by
      simpa [c, Complex.ofReal_neg] using
        deriv_laplaceKernel_ofReal_im_eq_zero hqq_bd ω (-θ) (by dsimp only [ρ₁]; linarith)
    exact ((hasDerivAt_id c).add hdK).congr_deriv (Complex.ext (by simp [d]) (by simp [him0]))
  have hres_V : Tendsto (fun z : ℂ ↦ (z + (θ : ℂ)) * laplaceResolv q ω z) (𝓝[≠] c)
      (𝓝 (((d⁻¹ : ℝ) : ℂ))) := by
    have hsl := (hasDerivAt_iff_tendsto_slope.mp hdf).inv₀ (Complex.ofReal_ne_zero.mpr hd_pos.ne')
    rw [← Complex.ofReal_inv] at hsl
    refine hsl.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun z _ ↦ ?_)
    have hfc : f c = 0 := hpole
    dsimp only
    rw [slope_def_field, hfc, sub_zero, div_eq_inv_mul, mul_inv, inv_inv,
      show z - c = z + (θ : ℂ) by dsimp only [c]; ring, laplaceResolv_def]
  have hopen_ρ : IsOpen {w : ℂ | -ρ < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hc_shift : c - Complex.I * (ω : ℂ) ∈ {w : ℂ | -ρ < w.re} := by
    rw [Set.mem_ofPred_eq]; dsimp only [c]; simp [hθ]
  have hQ_cont : ContinuousAt (fun z : ℂ ↦ shiftedLaplace q l (z - Complex.I * (ω : ℂ))) c :=
    ContinuousAt.comp
      ((differentiableOn_shiftedLaplace hρ hq l).differentiableAt
        (hopen_ρ.mem_nhds hc_shift)).continuousAt
      (continuousAt_id.sub continuousAt_const)
  have hQ_lim : Tendsto (fun z : ℂ ↦ shiftedLaplace q l (z - Complex.I * (ω : ℂ))) (𝓝[≠] c)
      (𝓝 (asymptoticProfile q θ ω l)) := by
    rw [asymptoticProfile_def]; exact tendsto_nhdsWithin_of_tendsto_nhds hQ_cont.tendsto
  exact (((tendsto_const_nhds (x := (ω : ℂ)).mul hres_V).mul hQ_lim).congr fun _ ↦ by ring)

/-! ### 3. Asymptotic Spatial Profile Analysis -/

/-- Spatial change-of-variables representation of `shiftedLaplace q l (-i ω)` as an oscillatory
tail integral over `(l, ∞)`. -/
theorem shiftedLaplace_neg_I_mul_eq (q : ℝ → ℝ) (ω l : ℝ) :
    shiftedLaplace q l (-Complex.I * (ω : ℂ)) =
      Complex.exp (-Complex.I * (ω : ℂ) * (l : ℂ)) *
        ∫ x in Set.Ioi l, Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) * (q x : ℂ) := by
  have hshift : ∫ x in Set.Ioi l, Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) * (q x : ℂ) =
      ∫ t in Set.Ioi (0 : ℝ),
        Complex.exp (Complex.I * (ω : ℂ) * ((t + l : ℝ) : ℂ)) * (q (t + l) : ℂ) := by
    rw [← integral_indicator measurableSet_Ioi,
      ← integral_add_right_eq_self ((Set.Ioi l).indicator fun x : ℝ ↦
        Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) * (q x : ℂ)) l,
      ← integral_indicator measurableSet_Ioi]
    congr 1; ext t
    by_cases ht : 0 < t
    · rw [Set.indicator_of_mem (show t + l ∈ Set.Ioi l by simp; linarith),
        Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem (show t + l ∉ Set.Ioi l by simp; linarith),
        Set.indicator_of_notMem ht]
  rw [shiftedLaplace_def, LaplaceTransform.complexLaplace_def, hshift, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun t ↦ by
    dsimp only; rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring)

/-- Trailing periodic-wave limit: as `l → -∞`, `exp (i ω l) * shiftedLaplace q l (-i ω)` converges
to `2π * paperFourierReal q (-ω)`. -/
theorem tendsto_cexp_mul_shiftedLaplace_neg_I_atBot {ρ : ℝ} (hρ : 0 < ρ)
    {q : ℝ → ℝ} (hq : MeasureTheory.MemExpW1Infty ρ q) (ω : ℝ) :
    Tendsto
      (fun l : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * (l : ℂ)) *
        shiftedLaplace q l (-Complex.I * (ω : ℂ)))
      atBot (𝓝 (2 * (Real.pi : ℂ) * paperFourierReal q (-ω))) := by
  have hq_int : Integrable q volume := hq.integrable hρ
  let F : ℝ → ℂ := fun x ↦ Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) * (q x : ℂ)
  have hF_int : Integrable F volume :=
    hq_int.mono ((Continuous.aestronglyMeasurable (by fun_prop)).mul
      (Complex.ofRealCLM.integrable_comp hq_int).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        dsimp only [F]; rw [norm_mul, norm_cexp_I_mul_real ω x, one_mul, Complex.norm_real])
  have hfun : (fun l : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * (l : ℂ)) *
      shiftedLaplace q l (-Complex.I * (ω : ℂ))) =
      fun l : ℝ ↦ ∫ x : ℝ, (Set.Ioi l).indicator F x := funext fun l ↦ by
    rw [shiftedLaplace_neg_I_mul_eq, ← mul_assoc, mul_comm (Complex.exp _) (Complex.exp _),
      cexp_neg_mul_cexp_pos, one_mul, integral_indicator measurableSet_Ioi]
  have hval : ∫ x : ℝ, F x = 2 * (Real.pi : ℂ) * paperFourierReal q (-ω) := by
    have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by
      exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
    rw [paperFourierReal_def, paperFourier_def, ← mul_assoc, mul_inv_cancel₀ hpi, one_mul]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only [F]; push_cast; ring_nf)
  rw [hfun, ← hval]
  exact tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖F x‖)
    (Eventually.of_forall fun _ ↦ hF_int.aestronglyMeasurable.indicator measurableSet_Ioi)
    (Eventually.of_forall fun _ ↦ Eventually.of_forall fun x ↦ norm_indicator_le_norm_self F x)
    hF_int.norm (Eventually.of_forall fun x ↦ tendsto_const_nhds.congr'
      ((eventually_lt_atBot x).mono fun _ hl ↦ (Set.indicator_of_mem hl F).symm))

/-- Leading-edge exponential decay of `asymptoticProfile q θ ω l` for `l ≥ 0` and `θ ≤ ρ / 2`,
uniformly in `ω` and `θ`. -/
theorem exists_norm_asymptoticProfile_le_exp_neg {ρ : ℝ} (hρ : 0 < ρ)
    {q : ℝ → ℝ} (hq : MeasureTheory.MemExpW1Infty ρ q) :
    ∃ C ≥ 0, ∀ ω θ l : ℝ, θ ≤ ρ / 2 → 0 ≤ l →
      ‖asymptoticProfile q θ ω l‖ ≤ C * Real.exp (-ρ * l) := by
  obtain ⟨qRep, C₀, _, hq_ae, hqRep_bd⟩ := hq.continuous_rep
  have hC₀ : 0 ≤ C₀ := (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)).trans (hqRep_bd 0)
  refine ⟨2 * C₀ / ρ, by positivity, fun ω θ l hθ hl ↦ ?_⟩
  have hpt : ∀ t : ℝ, 0 ≤ t → Real.exp (ρ * t) * ‖qRep (t + l)‖ ≤ C₀ * Real.exp (-ρ * l) := by
    intro t ht; rw [Real.norm_eq_abs]
    have hsplit : Real.exp (ρ * t) * |qRep (t + l)| =
        (Real.exp (ρ * |t + l|) * |qRep (t + l)|) * Real.exp (-ρ * l) := by
      rw [abs_of_nonneg (add_nonneg ht hl), mul_right_comm, ← Real.exp_add]; congr 2; ring
    exact hsplit ▸ mul_le_mul_of_nonneg_right (hqRep_bd (t + l)) (Real.exp_pos _).le
  have hbd := (MeasureTheory.expBoundedOnIci_iff ρ _).mpr ⟨C₀ * Real.exp (-ρ * l), hpt⟩
  let z : ℂ := -(θ : ℂ) - Complex.I * (ω : ℂ)
  have hz_re : z.re = -θ := by dsimp only [z]; simp
  rw [asymptoticProfile_congr_ae hq_ae θ ω l, asymptoticProfile_def, shiftedLaplace_def]
  calc ‖LaplaceTransform.complexLaplace (fun t ↦ (qRep (t + l) : ℂ)) z‖
      ≤ MeasureTheory.expSupNorm ρ (fun t : ℝ ↦ qRep (t + l)) / (z.re + ρ) :=
        norm_complexLaplace_le_of_expBoundedOnIci hbd (by linarith)
    _ ≤ (C₀ * Real.exp (-ρ * l)) / (ρ / 2) :=
        (div_le_div_of_nonneg_right (MeasureTheory.expSupNorm_le hpt) (by linarith)).trans
          (div_le_div_of_nonneg_left (mul_nonneg hC₀ (Real.exp_pos _).le) (by positivity)
            (by linarith))
    _ = (2 * C₀ / ρ) * Real.exp (-ρ * l) := by ring

/-- Leading-edge exponential decay of `shiftedLaplace q l (-i ω)` for `l ≥ 0`, uniformly
in `ω`. -/
theorem exists_norm_shiftedLaplace_neg_I_le_exp_neg {ρ : ℝ} (hρ : 0 < ρ)
    {q : ℝ → ℝ} (hq : MeasureTheory.MemExpW1Infty ρ q) :
    ∃ C ≥ 0, ∀ ω l : ℝ, 0 ≤ l →
      ‖shiftedLaplace q l (-Complex.I * (ω : ℂ))‖ ≤ C * Real.exp (-ρ * l) := by
  obtain ⟨C, hC, hbd⟩ := exists_norm_asymptoticProfile_le_exp_neg hρ hq
  refine ⟨C, hC, fun ω l hl ↦ ?_⟩
  have h0 := hbd ω 0 l (by positivity) hl
  rwa [asymptoticProfile_def, Complex.ofReal_zero, neg_zero, zero_sub, ← neg_mul] at h0

/-- Uniform-in-`ω` Lipschitz perturbation bound comparing `asymptoticProfile q θ ω l` to
`shiftedLaplace q l (-i ω)` for `0 ≤ θ ≤ ρ / 2`. -/
theorem exists_norm_asymptoticProfile_sub_shiftedLaplace_le {ρ : ℝ} (hρ : 0 < ρ)
    {q : ℝ → ℝ} (hq : MeasureTheory.MemExpW1Infty ρ q) (l : ℝ) :
    ∃ C_l ≥ 0, ∀ ω θ : ℝ, 0 ≤ θ → θ ≤ ρ / 2 →
      ‖asymptoticProfile q θ ω l - shiftedLaplace q l (-Complex.I * (ω : ℂ))‖ ≤ C_l * θ := by
  obtain ⟨qRep, C₀, hqRep_cont, hq_ae, hqRep_bd⟩ := hq.continuous_rep
  have hC₀ : 0 ≤ C₀ := (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)).trans (hqRep_bd 0)
  let B : ℝ := C₀ * Real.exp (ρ * |l|) * (4 / ρ)
  refine ⟨B * (4 / ρ), by positivity, fun ω θ hθ0 hθ_le ↦ ?_⟩
  let z₁ : ℂ := -(θ : ℂ) - Complex.I * (ω : ℂ)
  let z₀ : ℂ := -Complex.I * (ω : ℂ)
  have hi₁ := integrableOn_cexp_qRep_shift hρ hqRep_cont hqRep_bd l
    (z := z₁) (by dsimp only [z₁]; simp; linarith)
  have hi₀ := integrableOn_cexp_qRep_shift hρ hqRep_cont hqRep_bd l
    (z := z₀) (by dsimp only [z₀]; simp [hρ])
  rw [asymptoticProfile_congr_ae hq_ae θ ω l, shiftedLaplace_congr_ae hq_ae l z₀,
    asymptoticProfile_def, shiftedLaplace_def, shiftedLaplace_def,
    LaplaceTransform.complexLaplace_def, LaplaceTransform.complexLaplace_def,
    ← integral_sub hi₁ hi₀]
  refine (norm_setIntegral_Ioi_le_of_exp_neg (a := ρ / 4) (B := θ * B) (by positivity) 0
    fun t ht ↦ ?_).trans_eq (by rw [mul_zero, Real.exp_zero]; field_simp [hρ.ne'])
  have ht0 : 0 ≤ t := ht.le
  have hdiff_eq : Complex.exp (-z₁ * (t : ℂ)) * (qRep (t + l) : ℂ) -
      Complex.exp (-z₀ * (t : ℂ)) * (qRep (t + l) : ℂ) =
      ((Real.exp (θ * t) - 1 : ℝ) : ℂ) *
        Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * (qRep (t + l) : ℂ) := by
    have hz₁_exp : Complex.exp (-z₁ * (t : ℂ)) =
        ((Real.exp (θ * t) : ℝ) : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]; dsimp only [z₁]; congr 1; push_cast; ring
    rw [hz₁_exp, show Complex.exp (-z₀ * (t : ℂ)) =
      Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) by dsimp only [z₀]; congr 1; ring]
    push_cast; ring
  have hexp_mvt : |Real.exp (θ * t) - 1| ≤ θ * t * Real.exp ((ρ / 2) * t) := by
    have hle : 1 - θ * t ≤ Real.exp (-(θ * t)) := by linarith [Real.add_one_le_exp (-(θ * t))]
    have h1 : (1 - θ * t) * Real.exp (θ * t) ≤ 1 :=
      (mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le).trans_eq
        (by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero])
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hθ0 ht0)))]
    exact (by linarith : Real.exp (θ * t) - 1 ≤ θ * t * Real.exp (θ * t)).trans
      (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hθ_le ht0)) (mul_nonneg hθ0 ht0))
  have ht_exp : t * Real.exp (-(ρ / 4 * t)) ≤ 4 / ρ := by
    simpa only [inv_div] using MeasureTheory.mul_exp_neg_le_inv (by positivity : 0 < ρ / 4) t
  rw [hdiff_eq, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    norm_cexp_I_mul_real ω t, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have he : Real.exp ((ρ / 2) * t) * Real.exp (-ρ * t) =
      Real.exp (-(ρ / 4 * t)) * Real.exp (-(ρ / 4) * t) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  calc |Real.exp (θ * t) - 1| * |qRep (t + l)|
      ≤ (θ * t * Real.exp ((ρ / 2) * t)) * (C₀ * Real.exp (ρ * |l|) * Real.exp (-ρ * t)) :=
        mul_le_mul hexp_mvt (abs_qRep_shift_le hρ hqRep_bd l ht0) (abs_nonneg _) (by positivity)
    _ = θ * C₀ * Real.exp (ρ * |l|) * (t * Real.exp (-(ρ / 4 * t))) *
          Real.exp (-(ρ / 4) * t) := by linear_combination θ * C₀ * Real.exp (ρ * |l|) * t * he
    _ ≤ θ * C₀ * Real.exp (ρ * |l|) * (4 / ρ) * Real.exp (-(ρ / 4) * t) := by gcongr
    _ = (θ * B) * Real.exp (-(ρ / 4) * t) := by dsimp only [B]; ring

/-- High-frequency `1 / |ω|` decay bound on `shiftedLaplace q l (-i ω)` for any continuous
profile `hq : MeasureTheory.MemExpW1Infty ρ q`. -/
theorem exists_norm_shiftedLaplace_neg_I_le_div_abs {ρ : ℝ} (hρ : 0 < ρ)
    {q : ℝ → ℝ} (hq : MeasureTheory.MemExpW1Infty ρ q) (hq_cont : Continuous q) (l : ℝ) :
    ∃ C_l ≥ 0, ∀ ω : ℝ, ω ≠ 0 →
      ‖shiftedLaplace q l (-Complex.I * (ω : ℂ))‖ ≤ C_l / |ω| := by
  obtain ⟨C₁, hC₁, hbd⟩ := exists_norm_complexLaplace_le_of_memExpW1InftyPos (hq.translate_pos l)
    (hq_cont.comp (continuous_id.add continuous_const)).continuousOn
  refine ⟨|q l| + C₁ / ρ, by positivity, fun ω hω ↦ ?_⟩
  let z : ℂ := -Complex.I * (ω : ℂ)
  have hz_re : z.re = 0 := by dsimp only [z]; simp
  have hz_norm : ‖z‖ = |ω| := by
    dsimp only [z]
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hz_ne : z ≠ 0 := fun h0 ↦ hω (abs_eq_zero.mp (hz_norm.symm.trans (by rw [h0, norm_zero])))
  rw [shiftedLaplace_def]
  have h1 := hbd z (by linarith) hz_ne
  simp only [hz_re, zero_add, hz_norm] at h1
  exact h1.trans_eq (div_eq_inv_mul _ _).symm

/-- High-frequency solitary-wave core expansion
`shiftedLaplace q l (-i ω) = i q(l) / ω + O(1 / ω²)` when `q` is `C¹` and both `q` and `deriv q`
belong to `MeasureTheory.MemExpW1Infty ρ`. -/
theorem exists_norm_shiftedLaplace_neg_I_sub_le_div_sq {ρ : ℝ} (hρ : 0 < ρ)
    {q : ℝ → ℝ} (hq : MeasureTheory.MemExpW1Infty ρ q) (hq1 : ContDiff ℝ 1 q)
    (hq' : MeasureTheory.MemExpW1Infty ρ (deriv q)) (l : ℝ) :
    ∃ C_l ≥ 0, ∀ ω : ℝ, ω ≠ 0 →
      ‖shiftedLaplace q l (-Complex.I * (ω : ℂ)) - Complex.I * (q l : ℂ) / (ω : ℂ)‖ ≤
        C_l / ω ^ 2 := by
  have hq'_cont : Continuous (deriv q) := hq1.continuous_deriv le_rfl
  obtain ⟨qRep, C_q, hqRep_cont, hq_ae, hqRep_bd⟩ := hq.continuous_rep
  have hq_eq : q = qRep := (Continuous.ae_eq_iff_eq volume hq1.continuous hqRep_cont).mp hq_ae
  obtain ⟨dqRep, C_dq, hdqRep_cont, hdq_ae, hdqRep_bd⟩ := hq'.continuous_rep
  have hdq_eq : deriv q = dqRep :=
    (Continuous.ae_eq_iff_eq volume hq'_cont hdqRep_cont).mp hdq_ae
  obtain ⟨C', hC', hbd'⟩ := exists_norm_shiftedLaplace_neg_I_le_div_abs hρ hq' hq'_cont l
  refine ⟨C', hC', fun ω hω ↦ ?_⟩
  let z : ℂ := -Complex.I * (ω : ℂ)
  have hz_re : z.re = 0 := by dsimp only [z]; simp
  have hz_norm : ‖z‖ = |ω| := by
    dsimp only [z]
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hz_ne : z ≠ 0 := fun h0 ↦ hω (abs_eq_zero.mp (hz_norm.symm.trans (by rw [h0, norm_zero])))
  have hi_q := hq_eq ▸ integrableOn_cexp_qRep_shift hρ hqRep_cont hqRep_bd l (z := z) (by linarith)
  have hi_q' := hdq_eq ▸ integrableOn_cexp_qRep_shift hρ hdqRep_cont hdqRep_bd l
    (z := z) (by linarith)
  let F : ℝ → ℂ := fun t ↦ Complex.exp (-z * (t : ℂ)) * (q (t + l) : ℂ)
  let F' : ℝ → ℂ := fun t ↦
    -z * F t + Complex.exp (-z * (t : ℂ)) * ((deriv q (t + l) : ℝ) : ℂ)
  have hF_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt F (F' t) t := fun t _ ↦ by
    have hq_d : HasDerivAt (fun r : ℝ ↦ (q (r + l) : ℂ)) ((deriv q (t + l) : ℝ) : ℂ) t :=
      ((((hq1.differentiable one_ne_zero (t + l)).hasDerivAt).comp_add_const t l)).ofReal_comp
    exact ((hasDerivAt_cexp_mul_ofReal (-z) t).mul hq_d).congr_deriv (by dsimp only [F, F']; ring)
  have hF_lim : Tendsto F atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds (tendsto_const_mul_exp_neg_atTop hρ (C_q * Real.exp (ρ * |l|)))
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      ((eventually_ge_atTop (0 : ℝ)).mono fun R hR ↦ by
        dsimp only [F]
        rw [norm_mul, Complex.norm_exp, neg_mul, Complex.neg_re, Complex.re_mul_ofReal, hz_re,
          zero_mul, neg_zero, Real.exp_zero, one_mul, Complex.norm_real, Real.norm_eq_abs, hq_eq]
        exact abs_qRep_shift_le hρ hqRep_bd l hR))
  have hibp_lim : z * shiftedLaplace q l z = (q l : ℂ) + shiftedLaplace (deriv q) l z := by
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hF_deriv
      ((hi_q.const_mul (-z)).add hi_q') hF_lim
    rw [show F 0 = (q l : ℂ) by dsimp only [F]; simp,
      integral_add (hi_q.const_mul (-z)) hi_q', integral_const_mul] at hftc
    rw [shiftedLaplace_def, shiftedLaplace_def, LaplaceTransform.complexLaplace_def,
      LaplaceTransform.complexLaplace_def]
    linear_combination -hftc
  have hz_core : z * (Complex.I * (q l : ℂ) / (ω : ℂ)) = (q l : ℂ) := by
    dsimp only [z]
    calc -Complex.I * (ω : ℂ) * (Complex.I * (q l : ℂ) / (ω : ℂ))
        = (-(Complex.I ^ 2)) * (q l : ℂ) * ((ω : ℂ) / (ω : ℂ)) := by ring
      _ = (q l : ℂ) := by rw [Complex.I_sq, div_self (Complex.ofReal_ne_zero.mpr hω)]; ring
  have hsub_eq : shiftedLaplace q l z - Complex.I * (q l : ℂ) / (ω : ℂ) =
      z⁻¹ * shiftedLaplace (deriv q) l z := by
    rw [← show z * (shiftedLaplace q l z - Complex.I * (q l : ℂ) / (ω : ℂ)) =
      shiftedLaplace (deriv q) l z by rw [mul_sub, hibp_lim, hz_core, add_sub_cancel_left],
      ← mul_assoc, inv_mul_cancel₀ hz_ne, one_mul]
  rw [hsub_eq, norm_mul, norm_inv, hz_norm]
  refine (mul_le_mul_of_nonneg_left (hbd' ω hω) (inv_nonneg.mpr (abs_nonneg ω))).trans_eq ?_
  field_simp [abs_ne_zero.mpr hω]; rw [sq_abs]; ring

/-- Combined solitary-wave core approximation for `asymptoticProfile q θ ω l`:
`‖asymptoticProfile q θ ω l - i q(l) / ω‖ ≤ C₁ * θ + C₂ / ω²` for `0 ≤ θ ≤ ρ / 2` and `ω ≠ 0`. -/
theorem exists_norm_asymptoticProfile_sub_core_le {ρ : ℝ} (hρ : 0 < ρ)
    {q : ℝ → ℝ} (hq : MeasureTheory.MemExpW1Infty ρ q) (hq1 : ContDiff ℝ 1 q)
    (hq' : MeasureTheory.MemExpW1Infty ρ (deriv q)) (l : ℝ) :
    ∃ C₁ ≥ 0, ∃ C₂ ≥ 0, ∀ ω θ : ℝ, ω ≠ 0 → 0 ≤ θ → θ ≤ ρ / 2 →
      ‖asymptoticProfile q θ ω l - Complex.I * (q l : ℂ) / (ω : ℂ)‖ ≤ C₁ * θ + C₂ / ω ^ 2 := by
  obtain ⟨C₁, hC₁, hlip⟩ := exists_norm_asymptoticProfile_sub_shiftedLaplace_le hρ hq l
  obtain ⟨C₂, hC₂, hcore⟩ := exists_norm_shiftedLaplace_neg_I_sub_le_div_sq hρ hq hq1 hq' l
  exact ⟨C₁, hC₁, C₂, hC₂, fun ω θ hω hθ0 hθ_le ↦
    (norm_sub_le_norm_sub_add_norm_sub _ (shiftedLaplace q l (-Complex.I * (ω : ℂ))) _).trans
      (add_le_add (hlip ω θ hθ0 hθ_le) (hcore ω hω))⟩

/-! ### 4. Duhamel Moving-Frame Transfer Engine -/

/-- Moving-frame Duhamel transfer theorem: decomposing a continuous amplitude trajectory
`a(s) = c * exp (-θ * s) + b(s)` (`θ < ρ / 2`) with `b` exponentially bounded at every rate
`ρ' < ρ / 2` splits `duhamelField q ω ψ₀ a (t + l) t` into the free-oscillator shift
`exp (i ω t) * ψ₀ (t + l)`, the radiating solitary-wave profile mode
`c * ω * asymptoticProfile q θ ω l * exp (-θ * t)`, and a remainder `η_int l t` that satisfies
both `ExpBoundedOnIci ρ' (η_int l)` and `exp (ρ' * t) * ‖η_int l t‖ → 0` for every `ρ' < ρ / 2`
and every spatial offset `l : ℝ`. -/
theorem duhamel_movingFrame_decomp {ρ : ℝ} (hρ : 0 < ρ)
    {q : ℝ → ℝ} (hq : MeasureTheory.MemExpW1Infty ρ q)
    (ω : ℝ) (ψ₀ : ℝ → ℂ) {c θ : ℝ} (hθ_lt : θ < ρ / 2)
    {a b : ℝ → ℝ} (ha_cont : Continuous a)
    (hab : ∀ s : ℝ, a s = c * Real.exp (-θ * s) + b s)
    (hb_bd : ∀ ρ' : ℝ, ρ' < ρ / 2 → MeasureTheory.ExpBoundedOnIci ρ' b) :
    let η_int : ℝ → ℝ → ℂ := fun l t ↦
      (ω : ℂ) * (∫ s in (0 : ℝ)..t,
        Complex.exp (Complex.I * (ω : ℂ) * ((t - s : ℝ) : ℂ)) * (a s : ℂ) * (q (t + l - s) : ℂ)) -
        (c : ℂ) * (ω : ℂ) * asymptoticProfile q θ ω l * Complex.exp (-(θ : ℂ) * (t : ℂ))
    (∀ l t : ℝ, duhamelField q ω ψ₀ a (t + l) t =
      Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * ψ₀ (t + l) +
        (c : ℂ) * (ω : ℂ) * asymptoticProfile q θ ω l * Complex.exp (-(θ : ℂ) * (t : ℂ)) +
        η_int l t) ∧
      ∀ l : ℝ, ∀ ρ' : ℝ, ρ' < ρ / 2 →
        MeasureTheory.ExpBoundedOnIci ρ' (η_int l) ∧
          Tendsto (fun t : ℝ ↦ Real.exp (ρ' * t) * ‖η_int l t‖) atTop (𝓝 0) := by
  dsimp only
  let η_int : ℝ → ℝ → ℂ := fun l t ↦
    (ω : ℂ) * (∫ s in (0 : ℝ)..t,
      Complex.exp (Complex.I * (ω : ℂ) * ((t - s : ℝ) : ℂ)) * (a s : ℂ) * (q (t + l - s) : ℂ)) -
      (c : ℂ) * (ω : ℂ) * asymptoticProfile q θ ω l * Complex.exp (-(θ : ℂ) * (t : ℂ))
  have hb_cont : Continuous b :=
    (funext fun s ↦ eq_sub_of_add_eq' (hab s).symm : b = _) ▸ ha_cont.sub (by fun_prop)
  refine ⟨fun l t ↦ by rw [duhamelField_def]; ring, fun l ρ' hρ' ↦ ?_⟩
  obtain ⟨qRep, C_q, hqRep_cont, hq_ae, hqRep_bd⟩ := hq.continuous_rep
  have hC_q : 0 ≤ C_q := (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)).trans (hqRep_bd 0)
  let ρ'' : ℝ := (max ρ' 0 + ρ / 2) / 2
  have hρ'_lt_ρ'' : ρ' < ρ'' := by
    dsimp only [ρ'']; linarith [le_max_left ρ' 0, max_lt hρ' (by positivity : (0 : ℝ) < ρ / 2)]
  have hρ''_lt : ρ'' < ρ / 2 := by
    dsimp only [ρ'']; linarith [max_lt hρ' (by positivity : (0 : ℝ) < ρ / 2)]
  have hhb : MeasureTheory.ExpBoundedOnIci ρ'' b := hb_bd ρ'' hρ''_lt
  let C_b : ℝ := MeasureTheory.expSupNorm ρ'' b
  have hC_b : 0 ≤ C_b := MeasureTheory.expSupNorm_nonneg ρ'' b
  let K_l : ℝ := C_q * Real.exp (ρ * |l|)
  have hK_l : 0 ≤ K_l := by positivity
  let M : ℝ := |c| * |ω| * K_l / (ρ - θ) + |ω| * C_b * K_l / (ρ - ρ'')
  have hM : 0 ≤ M := add_nonneg (div_nonneg (by positivity) (by linarith))
    (div_nonneg (by positivity) (by linarith))
  have hη_bound : ∀ t : ℝ, 0 ≤ t → ‖η_int l t‖ ≤ M * Real.exp (-ρ'' * t) := fun t ht ↦ by
    let g_t : ℝ → ℂ := fun u ↦
      Complex.exp (Complex.I * (ω : ℂ) * (u : ℂ)) * (a (t - u) : ℂ) * (qRep (u + l) : ℂ)
    have hrep_int : (∫ s in (0 : ℝ)..t,
          Complex.exp (Complex.I * (ω : ℂ) * ((t - s : ℝ) : ℂ)) * (a s : ℂ) *
            (q (t + l - s) : ℂ)) = ∫ u in (0 : ℝ)..t, g_t u := by
      have hae_sub := (Measure.measurePreserving_sub_left (volume : Measure ℝ)
        (t + l)).quasiMeasurePreserving.ae_eq_comp hq_ae
      have h1 : (∫ s in (0 : ℝ)..t,
            Complex.exp (Complex.I * (ω : ℂ) * ((t - s : ℝ) : ℂ)) * (a s : ℂ) *
              (q (t + l - s) : ℂ)) = ∫ s in (0 : ℝ)..t, g_t (t - s) :=
        intervalIntegral.integral_congr_ae (hae_sub.mono fun s hs _ ↦ by
          dsimp only [Function.comp_apply] at hs
          dsimp only [g_t]; rw [hs, sub_sub_cancel, show t + l - s = t - s + l by ring])
      rw [h1, intervalIntegral.integral_comp_sub_left g_t t, sub_self, sub_zero]
    let f_p : ℝ → ℂ := fun u ↦
      Complex.exp (((θ : ℂ) + Complex.I * (ω : ℂ)) * (u : ℂ)) * (qRep (u + l) : ℂ)
    let f_b : ℝ → ℂ := fun u ↦
      Complex.exp (Complex.I * (ω : ℂ) * (u : ℂ)) * (b (t - u) : ℂ) * (qRep (u + l) : ℂ)
    have hf_p_cont : Continuous f_p := by fun_prop
    have hf_b_cont : Continuous f_b := by fun_prop
    have hsplit_u : g_t = fun u : ℝ ↦
        ((c : ℂ) * Complex.exp (-(θ : ℂ) * (t : ℂ))) * f_p u + f_b u := funext fun u ↦ by
      dsimp only [g_t, f_p, f_b]
      rw [hab (t - u), Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_exp]
      have hexp : Complex.exp (((-θ * (t - u) : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (ω : ℂ) * (u : ℂ)) =
          Complex.exp (-(θ : ℂ) * (t : ℂ)) *
            Complex.exp (((θ : ℂ) + Complex.I * (ω : ℂ)) * (u : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
      linear_combination (c : ℂ) * (qRep (u + l) : ℂ) * hexp
    have hf_p_eq : f_p = fun u : ℝ ↦
        Complex.exp (-(-(θ : ℂ) - Complex.I * (ω : ℂ)) * (u : ℂ)) * (qRep (u + l) : ℂ) :=
      funext fun u ↦ by dsimp only [f_p]; congr 2; ring
    have hf_p_int : IntegrableOn f_p (Set.Ioi 0) :=
      hf_p_eq ▸ integrableOn_cexp_qRep_shift hρ hqRep_cont hqRep_bd l (by simp; linarith)
    have htail_eq : (∫ u in (0 : ℝ)..t, f_p u) - asymptoticProfile q θ ω l =
        -∫ u in Set.Ioi t, f_p u := by
      rw [intervalIntegral.integral_of_le ht, asymptoticProfile_congr_ae hq_ae θ ω l,
        asymptoticProfile_def, shiftedLaplace_def, LaplaceTransform.complexLaplace_def, ← hf_p_eq]
      have hunion : Set.Ioc (0 : ℝ) t ∪ Set.Ioi t = Set.Ioi 0 := Set.Ioc_union_Ioi_eq_Ioi ht
      rw [← hunion, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hf_p_int.mono_set (hunion ▸ Set.subset_union_left))
        (hf_p_int.mono_set (hunion ▸ Set.subset_union_right))]; abel
    have hη_eq : η_int l t =
        -((c : ℂ) * (ω : ℂ) * Complex.exp (-(θ : ℂ) * (t : ℂ)) * ∫ u in Set.Ioi t, f_p u) +
          (ω : ℂ) * ∫ u in Set.Ioc 0 t, f_b u := by
      dsimp only [η_int]
      rw [hrep_int, hsplit_u,
        intervalIntegral.integral_add ((hf_p_cont.const_mul _).intervalIntegrable 0 t)
          (hf_b_cont.intervalIntegrable 0 t),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le ht (f := f_b)]
      linear_combination (c : ℂ) * (ω : ℂ) * Complex.exp (-(θ : ℂ) * (t : ℂ)) * htail_eq
    have htail_bd : ‖(c : ℂ) * (ω : ℂ) * Complex.exp (-(θ : ℂ) * (t : ℂ)) *
        ∫ u in Set.Ioi t, f_p u‖ ≤ (|c| * |ω| * K_l / (ρ - θ)) * Real.exp (-ρ'' * t) := by
      have hint_n := norm_setIntegral_Ioi_le_of_exp_neg (a := ρ - θ) (B := K_l) (f := f_p)
        (by linarith) t fun u hu ↦ by
          dsimp only [f_p]
          rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
            show (((θ : ℂ) + Complex.I * (ω : ℂ)) * (u : ℂ)).re = θ * u by simp]
          exact (mul_le_mul_of_nonneg_left (abs_qRep_shift_le hρ hqRep_bd l (ht.trans hu.le))
            (Real.exp_pos _).le).trans_eq (by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring)
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, Complex.norm_exp, show (-(θ : ℂ) * (t : ℂ)).re = -θ * t by simp]
      have he : Real.exp (-θ * t) * Real.exp (-(ρ - θ) * t) = Real.exp (-ρ * t) := by
        rw [← Real.exp_add]; congr 1; ring
      exact ((mul_le_mul_of_nonneg_left hint_n (by positivity)).trans_eq
        (by linear_combination (|c| * |ω| * K_l / (ρ - θ)) * he)).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith : -ρ * t ≤ -ρ'' * t))
          (div_nonneg (by positivity) (by linarith)))
    have hb_int_bd : ‖(ω : ℂ) * ∫ u in Set.Ioc 0 t, f_b u‖ ≤
        (|ω| * C_b * K_l / (ρ - ρ'')) * Real.exp (-ρ'' * t) := by
      have hind_eq : ∫ u in Set.Ioc 0 t, f_b u =
          ∫ u in Set.Ioi (0 : ℝ), (Set.Ioc 0 t).indicator f_b u := by
        rw [setIntegral_indicator measurableSet_Ioc,
          Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self]
      have hint_n := norm_setIntegral_Ioi_le_of_exp_neg (a := ρ - ρ'')
        (B := C_b * K_l * Real.exp (-ρ'' * t)) (by linarith) 0
        (f := (Set.Ioc 0 t).indicator f_b) fun u hu ↦ by
          by_cases hmem : u ∈ Set.Ioc 0 t
          · rw [Set.indicator_of_mem hmem]; dsimp only [f_b]
            rw [norm_mul, norm_mul, norm_cexp_I_mul_real ω u, one_mul, Complex.norm_real,
              Complex.norm_real, Real.norm_eq_abs]
            have he : Real.exp (-(ρ'' * (t - u))) * Real.exp (-ρ * u) =
                Real.exp (-ρ'' * t) * Real.exp (-(ρ - ρ'') * u) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
            exact (mul_le_mul
              (MeasureTheory.norm_le_expSupNorm_mul_exp_neg hhb (sub_nonneg.mpr hmem.2))
              (abs_qRep_shift_le hρ hqRep_bd l hu.le) (abs_nonneg _) (by positivity)).trans_eq
              (by linear_combination C_b * K_l * he)
          · rw [Set.indicator_of_notMem hmem, norm_zero]; positivity
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hind_eq]
      exact (mul_le_mul_of_nonneg_left hint_n (abs_nonneg ω)).trans_eq
        (by rw [mul_zero, Real.exp_zero]; ring)
    rw [hη_eq]
    exact ((norm_add_le _ _).trans_eq (by rw [norm_neg])).trans
      ((add_le_add htail_bd hb_int_bd).trans_eq (by dsimp only [M]; ring))
  have hwt_le : ∀ t : ℝ, 0 ≤ t →
      Real.exp (ρ' * t) * ‖η_int l t‖ ≤ M * Real.exp (-(ρ'' - ρ') * t) := fun t ht ↦
    (mul_le_mul_of_nonneg_left (hη_bound t ht) (Real.exp_pos _).le).trans_eq
      (by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring)
  refine ⟨(MeasureTheory.expBoundedOnIci_iff ρ' _).mpr ⟨M, fun t ht ↦
    (hwt_le t ht).trans ((mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith : -(ρ'' - ρ') * t ≤ 0)) hM).trans_eq
      (by rw [Real.exp_zero, mul_one]))⟩,
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_mul_exp_neg_atTop (by linarith : 0 < ρ'' - ρ') M)
      (Eventually.of_forall fun _ ↦ by positivity)
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ hwt_le t ht)⟩

end Papers.arxiv_2202_06339
