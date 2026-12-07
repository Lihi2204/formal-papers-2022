module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balázs Tóth, Zsombor Molnár, Róbert Kovács,
   "Two-field mixed hp-finite elements for time-dependent problems in the refined theories of
   thermodynamics", arXiv:2209.08525 (v2), https://arxiv.org/abs/2209.08525. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_08525.PureNeumannTransient
public import Papers.arxiv_2209_08525.TransientAnalysis

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 3 Heat-Pulse Excitation, Rock-Material Parameters, and Joint Non-Vacuity

This module formalizes under standard Lean axioms the problem-data properties, benchmark
parameters, and joint intended-domain non-vacuity from Section 3 ("Numerical experiments") of Balázs
Tóth, Zsombor Molnár, and Róbert Kovács, *Two-field mixed hp-finite elements for time-dependent
problems in the refined theories of thermodynamics* (`arXiv:2209.08525v2`). It covers:

* The Section 3 Neumann heat-pulse excitation `\tilde{q}_0(t)`, its positivity, smoothness,
  exponential decay, closed-form integral and total heat input (`80` J/m²), peak time, and
  equilibrium initial conditions `T_0(x) = 293` K, `q_0(x) = 0` (`\tilde{q}_\ell(t) = 0`).
* Section 3 rock-material parameters, $h$- and $p$-refinement schedules, and joint
  intended-domain non-vacuity instantiating both the Section 2 `HpHomogLeftDOF` operators
  (`section3_rock_joint_nonvacuity`) and the Section 3 pure-Neumann operators driven by
  `heatPulseFlux` / `rearPulseFlux` (`section3_neumann_rock_joint_nonvacuity`) across all benchmark
  meshes, polynomial degrees, relaxation times, nonlocal parameters, and $\theta \in [0, 1]$.

## Main declarations

* Heat-pulse & equilibrium: `pulseC₁`, `pulseC₂`, `pulseDuration`, `pulseAmp`, `rockInitTemp`,
  `rockInitFlux`, `rearPulseFlux`, `heatPulseFlux`, `heatPulseFlux_pos`, `heatPulseFlux_nonneg`,
  `contDiff_heatPulseFlux`, `tendsto_heatPulseFlux_atTop`, `integral_heatPulseFlux`,
  `integral_Ioi_heatPulseFlux`, `integral_Ioi_heatPulseFlux_eq_80`, `heatPulsePeakTime`,
  `heatPulsePeakTime_pos`, `deriv_heatPulseFlux_peakTime`,
  `equilibrium_initial_energyBalance_gkConstitutive`, `initial_equilibrium_at_zero_of_deriv_zero`.
* Rock-material parameters & joint non-vacuity: `rockLength`, `rockSpecificHeat`, `rockDensity`,
  `section3Dt`, `section3Nt`, `section3FinalTime`, `section3Nt_mul_section3Dt`, `section3TauSet`,
  `section3KappaSqSet`, `gkLargeHRefineSchedule`, `gkSmallHRefineSchedule`, `mcvHRefineSchedule`,
  `hRefineSchedules_endpoints_and_strictMono`, `section3_rock_joint_nonvacuity`,
  `section3_neumann_rock_joint_nonvacuity`.

## Source correspondence

* Section 3 (heat-pulse Neumann excitation & equilibrium ICs): `pulseC₁`, `pulseC₂`,
  `pulseDuration`, `pulseAmp`, `heatPulseFlux`, `rearPulseFlux`, `rockInitTemp`, `rockInitFlux`,
  `heatPulsePeakTime`, `equilibrium_initial_energyBalance_gkConstitutive`.
* Section 3 (rock parameters, $h$/$p$ schedules): `rockLength`, `rockSpecificHeat`,
  `rockDensity`, `section3Dt`, `section3Nt`, `section3FinalTime`, `section3TauSet`,
  `section3KappaSqSet`, `gkLargeHRefineSchedule`, `gkSmallHRefineSchedule`, `mcvHRefineSchedule`,
  `section3_rock_joint_nonvacuity`, `section3_neumann_rock_joint_nonvacuity`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_08525

open Filter MeasureTheory Set
open scoped Topology

/-! ### Section 3: Heat-Pulse Neumann Excitation and Equilibrium Initial Conditions -/

section HeatPulseAndEquilibrium

/-- First exponential decay constant `c₁ = 1 / 0.075` in the Section 3 heat pulse. -/
@[expose] def pulseC₁ : ℝ := 1 / (75 / 1000 : ℝ)
/-- Second exponential decay constant `c₂ = 6` in the Section 3 heat pulse. -/
@[expose] def pulseC₂ : ℝ := (6 : ℝ)
/-- Pulse characteristic duration `t_p = 0.008` s in the Section 3 heat pulse. -/
@[expose] def pulseDuration : ℝ := (8 / 1000 : ℝ)
/-- Heat-pulse prefactor `10000` in the Section 3 Neumann excitation. -/
@[expose] def pulseAmp : ℝ := (10000 : ℝ)
/-- Uniform initial rock temperature `T_0 = 293` K. -/
@[expose] def rockInitTemp : ℝ := (293 : ℝ)
/-- Uniform initial heat flux `q_0 = 0`. -/
@[expose] def rockInitFlux : ℝ := (0 : ℝ)
/-- Insulated rear-boundary Neumann flux `\tilde{q}_\ell(t) = 0`. -/
@[expose] def rearPulseFlux (_ : ℝ) : ℝ := 0
/-- Front-boundary Neumann heat-pulse excitation `\tilde{q}_0(t)`. -/
@[expose] def heatPulseFlux (t : ℝ) : ℝ :=
  pulseAmp * (pulseC₁ * pulseC₂ / (pulseC₂ - pulseC₁)) *
    (Real.exp (-pulseC₁ * t / pulseDuration) - Real.exp (-pulseC₂ * t / pulseDuration))
theorem heatPulseFlux_def (t : ℝ) :
    heatPulseFlux t = pulseAmp * (pulseC₁ * pulseC₂ / (pulseC₂ - pulseC₁)) *
      (Real.exp (-pulseC₁ * t / pulseDuration) - Real.exp (-pulseC₂ * t / pulseDuration)) := rfl
theorem rearPulseFlux_apply (t : ℝ) : rearPulseFlux t = 0 := rfl
private lemma pulseC₂_lt_pulseC₁ : pulseC₂ < pulseC₁ := by rw [pulseC₁, pulseC₂]; norm_num
private lemma pulseC₁_pos : 0 < pulseC₁ := by rw [pulseC₁]; norm_num
private lemma pulseC₂_pos : 0 < pulseC₂ := by rw [pulseC₂]; norm_num
private lemma pulseDuration_pos : 0 < pulseDuration := by rw [pulseDuration]; norm_num
private lemma pulseAmp_pos : 0 < pulseAmp := by rw [pulseAmp]; norm_num
private lemma heatPulse_prefactor_neg :
    pulseAmp * (pulseC₁ * pulseC₂ / (pulseC₂ - pulseC₁)) < 0 :=
  mul_neg_of_pos_of_neg pulseAmp_pos
    (div_neg_of_pos_of_neg (mul_pos pulseC₁_pos pulseC₂_pos) (sub_neg.mpr pulseC₂_lt_pulseC₁))
@[simp] theorem heatPulseFlux_zero : heatPulseFlux 0 = 0 := by rw [heatPulseFlux_def]; simp
/-- Strict positivity of the heat-pulse flux `heatPulseFlux t` for all `t > 0`. -/
theorem heatPulseFlux_pos {t : ℝ} (ht : 0 < t) : 0 < heatPulseFlux t := by
  rw [heatPulseFlux_def]
  have hexp_arg : -pulseC₁ * t / pulseDuration < -pulseC₂ * t / pulseDuration :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (neg_lt_neg pulseC₂_lt_pulseC₁) ht)
      pulseDuration_pos
  exact mul_pos_of_neg_of_neg heatPulse_prefactor_neg (sub_neg.mpr (Real.exp_lt_exp.mpr hexp_arg))
/-- Nonnegativity of the heat-pulse flux `heatPulseFlux t` for all `t ≥ 0`. -/
theorem heatPulseFlux_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ heatPulseFlux t := by
  rcases ht.eq_or_lt with rfl | hpos
  · simp
  · exact (heatPulseFlux_pos hpos).le
/-- Smoothness (`C^∞`) of the Neumann heat-pulse function on `ℝ`. -/
theorem contDiff_heatPulseFlux : ContDiff ℝ ⊤ heatPulseFlux := by
  rw [show heatPulseFlux = fun t : ℝ ↦ pulseAmp * (pulseC₁ * pulseC₂ / (pulseC₂ - pulseC₁)) *
      (Real.exp ((-pulseC₁ / pulseDuration) * t) - Real.exp ((-pulseC₂ / pulseDuration) * t)) from
    funext fun t ↦ by rw [heatPulseFlux_def]; ring_nf]
  exact contDiff_const.mul
    (((contDiff_const.mul contDiff_id).exp).sub ((contDiff_const.mul contDiff_id).exp))
/-- Exponential decay `heatPulseFlux t → 0` as `t → +∞`. -/
theorem tendsto_heatPulseFlux_atTop : Filter.Tendsto heatPulseFlux Filter.atTop (𝓝 0) := by
  rw [show heatPulseFlux = fun t : ℝ ↦ pulseAmp * (pulseC₁ * pulseC₂ / (pulseC₂ - pulseC₁)) *
      (Real.exp ((-pulseC₁ / pulseDuration) * t) - Real.exp ((-pulseC₂ / pulseDuration) * t)) from
    funext fun t ↦ by rw [heatPulseFlux_def]; ring_nf]
  have h1 : Tendsto (fun t : ℝ ↦ Real.exp ((-pulseC₁ / pulseDuration) * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      ((tendsto_const_nhds (x := -pulseC₁ / pulseDuration)).neg_mul_atTop
        (div_neg_of_neg_of_pos (neg_neg_of_pos pulseC₁_pos) pulseDuration_pos) tendsto_id)
  have h2 : Tendsto (fun t : ℝ ↦ Real.exp ((-pulseC₂ / pulseDuration) * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      ((tendsto_const_nhds (x := -pulseC₂ / pulseDuration)).neg_mul_atTop
        (div_neg_of_neg_of_pos (neg_neg_of_pos pulseC₂_pos) pulseDuration_pos) tendsto_id)
  simpa using tendsto_const_nhds.mul (h1.sub h2)

/-- Exact finite-horizon integral of `heatPulseFlux` over `0..T`. -/
theorem integral_heatPulseFlux (T : ℝ) :
    ∫ t in (0 : ℝ)..T, heatPulseFlux t = pulseAmp * pulseDuration *
      ((pulseC₂ * (1 - Real.exp (-pulseC₁ * T / pulseDuration)) -
        pulseC₁ * (1 - Real.exp (-pulseC₂ * T / pulseDuration))) / (pulseC₂ - pulseC₁)) := by
  let F : ℝ → ℝ := fun t ↦ pulseAmp * pulseDuration *
    ((pulseC₂ * (1 - Real.exp (-pulseC₁ * t / pulseDuration)) -
      pulseC₁ * (1 - Real.exp (-pulseC₂ * t / pulseDuration))) / (pulseC₂ - pulseC₁))
  have hderiv : ∀ t ∈ Set.uIcc 0 T, HasDerivAt F (heatPulseFlux t) t := fun t _ ↦ by
    have h1 := (((hasDerivAt_id t).const_mul (-pulseC₁)).div_const pulseDuration).exp
    have h2 := (((hasDerivAt_id t).const_mul (-pulseC₂)).div_const pulseDuration).exp
    have hF := ((((hasDerivAt_const t 1).sub h1).const_mul pulseC₂).sub
      (((hasDerivAt_const t 1).sub h2).const_mul pulseC₁)).div_const
        (pulseC₂ - pulseC₁) |>.const_mul (pulseAmp * pulseDuration)
    refine hF.congr_deriv ?_
    have htp : pulseDuration ≠ 0 := pulseDuration_pos.ne'
    have hdiff : pulseC₂ - pulseC₁ ≠ 0 := (sub_neg.mpr pulseC₂_lt_pulseC₁).ne
    rw [heatPulseFlux_def]; simp only [id_eq, mul_one]; field_simp [htp, hdiff]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    contDiff_heatPulseFlux.continuous.continuousOn.intervalIntegrable]; simp [F]

/-- Improper integral of `heatPulseFlux` over `(0, ∞)` equals `pulseAmp * pulseDuration`. -/
theorem integral_Ioi_heatPulseFlux :
    ∫ t in Set.Ioi 0, heatPulseFlux t = pulseAmp * pulseDuration := by
  have ha₁ : -pulseC₁ / pulseDuration < 0 :=
    div_neg_of_neg_of_pos (neg_neg_of_pos pulseC₁_pos) pulseDuration_pos
  have ha₂ : -pulseC₂ / pulseDuration < 0 :=
    div_neg_of_neg_of_pos (neg_neg_of_pos pulseC₂_pos) pulseDuration_pos
  have hi₁ : IntegrableOn (fun t : ℝ ↦ Real.exp ((-pulseC₁ / pulseDuration) * t)) (Set.Ioi 0) :=
    integrableOn_exp_mul_Ioi ha₁ 0
  have hi₂ : IntegrableOn (fun t : ℝ ↦ Real.exp ((-pulseC₂ / pulseDuration) * t)) (Set.Ioi 0) :=
    integrableOn_exp_mul_Ioi ha₂ 0
  have heq : heatPulseFlux = fun t : ℝ ↦ pulseAmp * (pulseC₁ * pulseC₂ / (pulseC₂ - pulseC₁)) *
      (Real.exp ((-pulseC₁ / pulseDuration) * t) - Real.exp ((-pulseC₂ / pulseDuration) * t)) :=
    funext fun t ↦ by rw [heatPulseFlux_def]; ring_nf
  rw [heq, MeasureTheory.integral_const_mul, integral_sub hi₁ hi₂,
    integral_exp_mul_Ioi ha₁ 0, integral_exp_mul_Ioi ha₂ 0]
  have htp : pulseDuration ≠ 0 := pulseDuration_pos.ne'
  have hc1 : pulseC₁ ≠ 0 := pulseC₁_pos.ne'
  have hc2 : pulseC₂ ≠ 0 := pulseC₂_pos.ne'
  have hdiff : pulseC₂ - pulseC₁ ≠ 0 := (sub_neg.mpr pulseC₂_lt_pulseC₁).ne
  simp only [mul_zero, Real.exp_zero]; field_simp [htp, hc1, hc2, hdiff]

/-- Total absorbed energy per unit area of the Section 3 heat pulse equals `80` J/m². -/
theorem integral_Ioi_heatPulseFlux_eq_80 : ∫ t in Set.Ioi 0, heatPulseFlux t = 80 := by
  rw [integral_Ioi_heatPulseFlux, pulseAmp, pulseDuration]; norm_num

/-- Peak time `t_peak = t_p log(c₁ / c₂) / (c₁ - c₂)` of the heat-pulse excitation. -/
@[expose]
def heatPulsePeakTime : ℝ := pulseDuration * Real.log (pulseC₁ / pulseC₂) / (pulseC₁ - pulseC₂)

theorem heatPulsePeakTime_def :
    heatPulsePeakTime = pulseDuration * Real.log (pulseC₁ / pulseC₂) / (pulseC₁ - pulseC₂) := rfl

/-- Strict positivity of the heat-pulse peak time `heatPulsePeakTime`. -/
theorem heatPulsePeakTime_pos : 0 < heatPulsePeakTime := by
  rw [heatPulsePeakTime_def]
  exact div_pos (mul_pos pulseDuration_pos (Real.log_pos ((one_lt_div pulseC₂_pos).mpr
    pulseC₂_lt_pulseC₁))) (sub_pos.mpr pulseC₂_lt_pulseC₁)

/-- Stationarity `deriv heatPulseFlux heatPulsePeakTime = 0` at the peak time. -/
theorem deriv_heatPulseFlux_peakTime : deriv heatPulseFlux heatPulsePeakTime = 0 := by
  let t := heatPulsePeakTime
  have h1 := (((hasDerivAt_id t).const_mul (-pulseC₁)).div_const pulseDuration).exp
  have h2 := (((hasDerivAt_id t).const_mul (-pulseC₂)).div_const pulseDuration).exp
  have hderiv : HasDerivAt heatPulseFlux
      (pulseAmp * (pulseC₁ * pulseC₂ / (pulseC₂ - pulseC₁)) *
        (((-pulseC₁) / pulseDuration) * Real.exp (-pulseC₁ * t / pulseDuration) -
          ((-pulseC₂) / pulseDuration) * Real.exp (-pulseC₂ * t / pulseDuration))) t := by
    have heq : heatPulseFlux = fun s : ℝ ↦ pulseAmp * (pulseC₁ * pulseC₂ / (pulseC₂ - pulseC₁)) *
        (Real.exp (-pulseC₁ * s / pulseDuration) - Real.exp (-pulseC₂ * s / pulseDuration)) :=
      funext heatPulseFlux_def
    rw [heq]; refine ((h1.sub h2).const_mul _).congr_deriv ?_; simp only [id_eq, mul_one]; ring
  rw [hderiv.deriv]
  have htp : pulseDuration ≠ 0 := pulseDuration_pos.ne'
  have hc1 : pulseC₁ ≠ 0 := pulseC₁_pos.ne'
  have hc2 : pulseC₂ ≠ 0 := pulseC₂_pos.ne'
  have hdiff : pulseC₁ - pulseC₂ ≠ 0 := (sub_pos.mpr pulseC₂_lt_pulseC₁).ne'
  have harg : -pulseC₁ * t / pulseDuration =
      -pulseC₂ * t / pulseDuration - Real.log (pulseC₁ / pulseC₂) := by
    dsimp [t]; rw [heatPulsePeakTime_def]; field_simp [htp, hdiff]; ring
  rw [harg, Real.exp_sub, Real.exp_log (div_pos pulseC₁_pos pulseC₂_pos)]
  field_simp [htp, hc1, hc2]; ring

/-- Constant equilibrium fields `T_0(x) = 293`, `q_0(x) = 0` satisfy the energy balance,
GK constitutive PDE, MCV constitutive PDE, initial conditions, and insulated rear BC on `(0, ℓ)`. -/
theorem equilibrium_initial_energyBalance_gkConstitutive (ρ cV τ lam κ ℓ t : ℝ) :
    let T_eq : ℝ → ℝ → ℝ := fun _ _ ↦ rockInitTemp
    let q_eq : ℝ → ℝ → ℝ := fun _ _ ↦ rockInitFlux
    IsEnergyBalanceOn ρ cV ℓ T_eq q_eq t ∧ IsGKConstitutiveOn τ lam κ ℓ T_eq q_eq t ∧
      IsMCVConstitutiveOn τ lam ℓ T_eq q_eq t ∧
      HasInitialConditions ℓ T_eq q_eq (fun _ ↦ rockInitTemp) (fun _ ↦ rockInitFlux) ∧
      HasNeumannFluxBC ℓ q_eq rearPulseFlux t := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [isEnergyBalanceOn_iff]; intro x _
    exact ⟨differentiableAt_const _, differentiableAt_const _, by simp [rockInitFlux]⟩
  · rw [isGKConstitutiveOn_iff]; intro x _
    refine ⟨differentiableAt_const _, differentiableAt_const _, differentiableAt_const _, ?_, ?_⟩
    · simp only [deriv_const']; exact differentiableAt_const 0
    · simp [rockInitFlux]
  · rw [isMCVConstitutiveOn_iff]; intro x _
    exact ⟨differentiableAt_const _, differentiableAt_const _, by simp [rockInitFlux]⟩
  · rw [hasInitialConditions_iff]; intro x _; exact ⟨rfl, rfl⟩
  · rw [hasNeumannFluxBC_iff, rearPulseFlux_apply, rockInitFlux]

/-- Any field pair `(T, q)` equal to `(rockInitTemp, rockInitFlux)` on `(0, ℓ)` at `t = 0` with
zero time derivatives at `t = 0` satisfies the strong energy balance, GK, and MCV PDEs at `t = 0`.
-/
theorem initial_equilibrium_at_zero_of_deriv_zero (ρ cV τ lam κ ℓ : ℝ) {T q : ℝ → ℝ → ℝ}
    (hinit : ∀ x ∈ Set.Ioo 0 ℓ, T 0 x = rockInitTemp ∧ q 0 x = rockInitFlux)
    (hdt : ∀ x ∈ Set.Ioo 0 ℓ,
      HasDerivAt (fun s ↦ T s x) 0 0 ∧ HasDerivAt (fun s ↦ q s x) 0 0) :
    IsEnergyBalanceOn ρ cV ℓ T q 0 ∧
      IsGKConstitutiveOn τ lam κ ℓ T q 0 ∧ IsMCVConstitutiveOn τ lam ℓ T q 0 := by
  have hTev : ∀ x ∈ Set.Ioo 0 ℓ, T 0 =ᶠ[nhds x] fun _ ↦ rockInitTemp := fun x hx ↦
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) fun y hy ↦ (hinit y hy).1
  have hqev : ∀ x ∈ Set.Ioo 0 ℓ, q 0 =ᶠ[nhds x] fun _ ↦ rockInitFlux := fun x hx ↦
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) fun y hy ↦ (hinit y hy).2
  have hqderiv_ev : ∀ x ∈ Set.Ioo 0 ℓ, deriv (q 0) =ᶠ[nhds x] fun _ ↦ (0 : ℝ) := fun x hx ↦
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) fun y hy ↦ by
      rw [(hqev y hy).deriv_eq, deriv_const]
  refine ⟨?_, ?_, ?_⟩
  · rw [isEnergyBalanceOn_iff]; intro x hx
    refine ⟨(hdt x hx).1.differentiableAt,
      (differentiableAt_const _).congr_of_eventuallyEq (hqev x hx), ?_⟩
    rw [(hdt x hx).1.deriv, (hqev x hx).deriv_eq, deriv_const, mul_zero, add_zero]
  · rw [isGKConstitutiveOn_iff]; intro x hx
    refine ⟨(hdt x hx).2.differentiableAt,
      (differentiableAt_const _).congr_of_eventuallyEq (hTev x hx),
      (differentiableAt_const _).congr_of_eventuallyEq (hqev x hx),
      (differentiableAt_const _).congr_of_eventuallyEq (hqderiv_ev x hx), ?_⟩
    rw [(hdt x hx).2.deriv, (hinit x hx).2, (hTev x hx).deriv_eq, (hqderiv_ev x hx).deriv_eq,
      deriv_const, deriv_const, rockInitFlux]; ring
  · rw [isMCVConstitutiveOn_iff]; intro x hx
    refine ⟨(hdt x hx).2.differentiableAt,
      (differentiableAt_const _).congr_of_eventuallyEq (hTev x hx), ?_⟩
    rw [(hdt x hx).2.deriv, (hinit x hx).2, (hTev x hx).deriv_eq, deriv_const, rockInitFlux]; ring

end HeatPulseAndEquilibrium

/-! ### Section 3: Rock-Material Parameters, Schedules, and Joint Non-Vacuity -/

section RockParametersAndNonVacuity

/-- Sample length `ℓ = 0.005` m for Section 3 rock-like specimens. -/
@[expose] def rockLength : ℝ := (5 / 1000 : ℝ)
/-- Specific heat `c_V = 800` J/(kg K) for Section 3 rock-like specimens. -/
@[expose] def rockSpecificHeat : ℝ := (800 : ℝ)
/-- Mass density `ρ = 2600` kg/m³ for Section 3 rock-like specimens. -/
@[expose] def rockDensity : ℝ := (2600 : ℝ)
/-- Time step size `Δt = 0.001` s in Section 3. -/
@[expose] def section3Dt : ℝ := (1 / 1000 : ℝ)
/-- Number of uniform time steps `n_t = 10000` in Section 3. -/
@[expose] def section3Nt : ℕ := 10000
/-- Final simulation time `t_1 = 10` s in Section 3. -/
@[expose] def section3FinalTime : ℝ := (10 : ℝ)
/-- Exact Section 3 time-grid relation `n_t * Δt = 10` s. -/
theorem section3Nt_mul_section3Dt : (section3Nt : ℝ) * section3Dt = section3FinalTime := by
  rw [section3Nt, section3Dt, section3FinalTime]; norm_num
/-- Set of Section 3 relaxation times `τ ∈ {0.05, 0.15, 0.3}` s. -/
@[expose] def section3TauSet : Set ℝ := {1 / 20, 3 / 20, 3 / 10}
/-- Set of Section 3 nonlocal GK squared parameters `κ² ∈ {8 × 10⁻⁶, 0.8}` m². -/
@[expose] def section3KappaSqSet : Set ℝ := {8 / 1000000, 4 / 5}
/-- Fixed polynomial degree `p = 2` for the 7-step `h`-convergence studies. -/
@[expose] def section3HRefineDegree : ℕ := 2
/-- 7-step `h`-refinement element schedule `n = 8, 10, ..., 20` for GK with `κ² = 0.8` m². -/
@[expose] def gkLargeHRefineSchedule (k : Fin 7) : ℕ := 8 + 2 * k.val
/-- 7-step `h`-refinement element schedule `n = 52, 58, ..., 88` for GK with `κ² = 8×10⁻⁶` m². -/
@[expose] def gkSmallHRefineSchedule (k : Fin 7) : ℕ := 52 + 6 * k.val
/-- 7-step `h`-refinement element schedule `n = 20, 24, ..., 44` for the MCV model. -/
@[expose] def mcvHRefineSchedule (k : Fin 7) : ℕ := 20 + 4 * k.val
/-- Fixed uniform element count `n = 8` for `p`-convergence (`κ² = 0.8` m² GK). -/
@[expose] def gkLargePMeshElems : ℕ := 8
/-- Fixed uniform element count `n = 52` for `p`-convergence (`κ² = 8×10⁻⁶` m² GK). -/
@[expose] def gkSmallPMeshElems : ℕ := 52
/-- Fixed uniform element count `n = 20` for `p`-convergence (MCV). -/
@[expose] def mcvPMeshElems : ℕ := 20
/-- Fixed uniform element count `n = 100` for Section 3 solution time-series illustrations. -/
@[expose] def section3IllustrationElems : ℕ := 100
/-- Polynomial degree `p = 10` for Section 3 solution time-series illustrations. -/
@[expose] def section3IllustrationDegree : ℕ := 10

/-- Strict positivity of `rockLength`. -/
theorem rockLength_pos : 0 < rockLength := by rw [rockLength]; norm_num
/-- Strict positivity of `rockSpecificHeat`. -/
theorem rockSpecificHeat_pos : 0 < rockSpecificHeat := by rw [rockSpecificHeat]; norm_num
/-- Strict positivity of `rockDensity`. -/
theorem rockDensity_pos : 0 < rockDensity := by rw [rockDensity]; norm_num
/-- Strict positivity of `section3Dt`. -/
theorem section3Dt_pos : 0 < section3Dt := by rw [section3Dt]; norm_num
/-- Strict positivity of every relaxation time in `section3TauSet`. -/
theorem section3Tau_pos {τ : ℝ} (hτ : τ ∈ section3TauSet) : 0 < τ := by
  rw [section3TauSet] at hτ; rcases hτ with rfl | rfl | rfl <;> norm_num
/-- Strict positivity of every nonlocal squared parameter in `section3KappaSqSet`. -/
theorem section3KappaSq_pos {κ_sq : ℝ} (hκ : κ_sq ∈ section3KappaSqSet) : 0 < κ_sq := by
  rw [section3KappaSqSet] at hκ; rcases hκ with rfl | rfl <;> norm_num

/-- Strict monotonicity and exact endpoint element counts of the three 7-step `h`-refinement
schedules. -/
theorem hRefineSchedules_endpoints_and_strictMono :
    StrictMono gkLargeHRefineSchedule ∧
      gkLargeHRefineSchedule 0 = 8 ∧ gkLargeHRefineSchedule (Fin.last 6) = 20 ∧
      StrictMono gkSmallHRefineSchedule ∧
      gkSmallHRefineSchedule 0 = 52 ∧ gkSmallHRefineSchedule (Fin.last 6) = 88 ∧
      StrictMono mcvHRefineSchedule ∧
      mcvHRefineSchedule 0 = 20 ∧ mcvHRefineSchedule (Fin.last 6) = 44 := by
  refine ⟨fun a b hab ↦ ?_, rfl, rfl, fun a b hab ↦ ?_, rfl, rfl, fun a b hab ↦ ?_, rfl, rfl⟩
  · have : a.val < b.val := hab; dsimp [gkLargeHRefineSchedule]; omega
  · have : a.val < b.val := hab; dsimp [gkSmallHRefineSchedule]; omega
  · have : a.val < b.val := hab; dsimp [mcvHRefineSchedule]; omega

/-- Joint intended-domain non-vacuity instantiating the Section 2 `HpHomogLeftDOF` operators
(`q_ℓ = 0`) across all Section 3 rock-material parameters (`ρ = 2600`, `c_V = 800`, `ℓ = 0.005`,
`τ ∈ {0.05, 0.15, 0.3}`, `κ² ∈ {8 × 10⁻⁶, 0.8}`), benchmark uniform meshes
(`n ∈ {8, 20, 44, 52, 88, 100}`), polynomial degrees (`2 ≤ p ≤ 10`), and implicit
time-integration weights (`θ ∈ [0, 1]`, `Δt = 0.001`). -/
theorem section3_rock_joint_nonvacuity {lam τ κ_sq κ : ℝ} (hlam : 0 < lam)
    (hτ : τ ∈ section3TauSet) (hκ_sq : κ_sq ∈ section3KappaSqSet) (hκ : κ ^ 2 = κ_sq)
    {n p : ℕ} (hn_mem : n ∈ ({8, 20, 44, 52, 88, 100} : Set ℕ)) (hp : 2 ≤ p ∧ p ≤ 10)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    have hn : 0 < n := by rcases hn_mem with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    let hmesh := uniformMesh_isStrictIntervalSubdivision hn rockLength_pos
    0 < κ ^ 2 ∧ 3 ≤ tempPolyDegree .mcv p ∧ tempPolyDegree .mcv p ≤ 11 ∧
      2 ≤ fluxPolyDegree .mcv p ∧
      (mcvPosBlockMatrixA rockDensity rockSpecificHeat τ lam hn hmesh p).PosDef ∧
      (gkPosBlockMatrixA rockDensity rockSpecificHeat τ lam hn hmesh p).PosDef ∧
      (mcvConductivityMatrix hmesh p).PosDef ∧ (gkConductivityMatrix κ hn hmesh p).PosDef ∧
      Function.Injective (mcvCouplingMatrix lam hn hmesh p).mulVec ∧
      Function.Injective (gkCouplingMatrix lam hn hmesh p).mulVec ∧
      Function.Bijective
        (mcvStepMatrix rockDensity rockSpecificHeat τ lam section3Dt θ hn hmesh p).mulVec ∧
      IsUnit (mcvStepMatrix rockDensity rockSpecificHeat τ lam section3Dt θ hn hmesh p).det ∧
      Function.Bijective
        (gkStepMatrix rockDensity rockSpecificHeat τ lam κ section3Dt θ hn hmesh p).mulVec ∧
      IsUnit (gkStepMatrix rockDensity rockSpecificHeat τ lam κ section3Dt θ hn hmesh p).det ∧
      (∃ α_mcv : ℕ → HpHomogLeftDOF n (fun _ ↦ p + 1) ⊕ HpBrokenDOF n (fun _ ↦ p) → ℝ,
        α_mcv 0 ≠ 0 ∧
          0 < mcvDiscreteEnergy rockDensity rockSpecificHeat τ lam hn hmesh p (α_mcv 0) ∧
          (∀ k : ℕ, mcvThetaStep rockDensity rockSpecificHeat τ lam section3Dt θ hn hmesh p
            (rearPulseFlux ((k : ℝ) * section3Dt)) (α_mcv k) (α_mcv (k + 1))) ∧
          (∀ k : ℕ, mcvDiscreteEnergy rockDensity rockSpecificHeat τ lam hn hmesh p (α_mcv k) ≤
            mcvDiscreteEnergy rockDensity rockSpecificHeat τ lam hn hmesh p (α_mcv 0))) ∧
      (∃ α_gk : ℕ → HpHomogLeftDOF n (fun _ ↦ p + 1) ⊕ HpConformingDOF n (fun _ ↦ p + 1) → ℝ,
        α_gk 0 ≠ 0 ∧
          0 < gkDiscreteEnergy rockDensity rockSpecificHeat τ lam hn hmesh p (α_gk 0) ∧
          (∀ k : ℕ, gkThetaStep rockDensity rockSpecificHeat τ lam κ section3Dt θ hn hmesh p
            (rearPulseFlux ((k : ℝ) * section3Dt)) (α_gk k) (α_gk (k + 1))) ∧
          (∀ k : ℕ, gkDiscreteEnergy rockDensity rockSpecificHeat τ lam hn hmesh p (α_gk k) ≤
            gkDiscreteEnergy rockDensity rockSpecificHeat τ lam hn hmesh p (α_gk 0))) := by
  have hn : 0 < n := by rcases hn_mem with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  let hmesh := uniformMesh_isStrictIntervalSubdivision hn rockLength_pos
  have hτ_pos : 0 < τ := section3Tau_pos hτ
  have hκ_pos : 0 < κ ^ 2 := hκ ▸ section3KappaSq_pos hκ_sq
  have hθ_gt : -1 < θ := by linarith [hθ.1]
  have hp_deg : 3 ≤ tempPolyDegree .mcv p ∧ tempPolyDegree .mcv p ≤ 11 ∧
      2 ≤ fluxPolyDegree .mcv p := by rw [tempPolyDegree_mcv, fluxPolyDegree_mcv]; omega
  refine ⟨hκ_pos, hp_deg.1, hp_deg.2.1, hp_deg.2.2,
    posDef_mcvPosBlockMatrixA rockDensity_pos rockSpecificHeat_pos hτ_pos hlam hn hmesh p,
    posDef_gkPosBlockMatrixA rockDensity_pos rockSpecificHeat_pos hτ_pos hlam hn hmesh p,
    posDef_mcvConductivityMatrix hmesh p, posDef_gkConductivityMatrix κ hn hmesh p,
    mcvCouplingMatrix_mulVec_injective hlam.ne' hn hmesh p,
    gkCouplingMatrix_mulVec_injective hlam.ne' hn hmesh p,
    mcvStepMatrix_mulVec_bijective rockDensity_pos rockSpecificHeat_pos hτ_pos hlam section3Dt_pos
      hθ_gt hn hmesh p,
    isUnit_mcvStepMatrix_det rockDensity_pos rockSpecificHeat_pos hτ_pos hlam section3Dt_pos
      hθ_gt hn hmesh p,
    gkStepMatrix_mulVec_bijective κ rockDensity_pos rockSpecificHeat_pos hτ_pos hlam section3Dt_pos
      hθ_gt hn hmesh p,
    isUnit_gkStepMatrix_det κ rockDensity_pos rockSpecificHeat_pos hτ_pos hlam section3Dt_pos
      hθ_gt hn hmesh p, ?_, ?_⟩
  · let α₀ : HpHomogLeftDOF n (fun _ ↦ p + 1) ⊕ HpBrokenDOF n (fun _ ↦ p) → ℝ :=
      Sum.elim (Pi.single (Sum.inl ⟨0, hn⟩) 1) 0
    have hα₀_ne : α₀ ≠ 0 := fun h0 ↦ by
      have h1 := congrFun h0 (Sum.inl (Sum.inl ⟨0, hn⟩)); simp [α₀] at h1
    let α_mcv : ℕ → HpHomogLeftDOF n (fun _ ↦ p + 1) ⊕ HpBrokenDOF n (fun _ ↦ p) → ℝ :=
      Nat.rec α₀ fun _ u ↦ Classical.choose (existsUnique_mcvThetaStep rockDensity_pos
        rockSpecificHeat_pos hτ_pos hlam section3Dt_pos hθ_gt hn hmesh p 0 u)
    have hsteps : ∀ k, mcvThetaStep rockDensity rockSpecificHeat τ lam section3Dt θ hn hmesh p 0
        (α_mcv k) (α_mcv (k + 1)) := fun k ↦
      (Classical.choose_spec (existsUnique_mcvThetaStep rockDensity_pos rockSpecificHeat_pos
        hτ_pos hlam section3Dt_pos hθ_gt hn hmesh p 0 (α_mcv k))).1
    refine ⟨α_mcv, hα₀_ne, mcvDiscreteEnergy_pos rockDensity_pos rockSpecificHeat_pos hτ_pos hlam
      hn hmesh p hα₀_ne, fun k ↦ by simpa [rearPulseFlux_apply] using hsteps k,
      mcvDiscreteEnergy_telescoping_le rockDensity_pos rockSpecificHeat_pos hτ_pos hlam
        section3Dt_pos hθ.1 hn hmesh p hsteps⟩
  · let α₀ : HpHomogLeftDOF n (fun _ ↦ p + 1) ⊕ HpConformingDOF n (fun _ ↦ p + 1) → ℝ :=
      Sum.elim (Pi.single (Sum.inl ⟨0, hn⟩) 1) 0
    have hα₀_ne : α₀ ≠ 0 := fun h0 ↦ by
      have h1 := congrFun h0 (Sum.inl (Sum.inl ⟨0, hn⟩)); simp [α₀] at h1
    let α_gk : ℕ → HpHomogLeftDOF n (fun _ ↦ p + 1) ⊕ HpConformingDOF n (fun _ ↦ p + 1) → ℝ :=
      Nat.rec α₀ fun _ u ↦ Classical.choose (existsUnique_gkThetaStep κ rockDensity_pos
        rockSpecificHeat_pos hτ_pos hlam section3Dt_pos hθ_gt hn hmesh p 0 u)
    have hsteps : ∀ k, gkThetaStep rockDensity rockSpecificHeat τ lam κ section3Dt θ hn hmesh p 0
        (α_gk k) (α_gk (k + 1)) := fun k ↦
      (Classical.choose_spec (existsUnique_gkThetaStep κ rockDensity_pos rockSpecificHeat_pos
        hτ_pos hlam section3Dt_pos hθ_gt hn hmesh p 0 (α_gk k))).1
    refine ⟨α_gk, hα₀_ne, gkDiscreteEnergy_pos rockDensity_pos rockSpecificHeat_pos hτ_pos hlam
      hn hmesh p hα₀_ne, fun k ↦ by simpa [rearPulseFlux_apply] using hsteps k,
      gkDiscreteEnergy_telescoping_le κ rockDensity_pos rockSpecificHeat_pos hτ_pos hlam
        section3Dt_pos hθ.1 hn hmesh p hsteps⟩

/-- Pure-Neumann joint intended-domain non-vacuity instantiating the Section 3 pure-Neumann
operators (`HpConformingDOF` temperature, broken MCV flux, essential boundary-lifted GK flux on
`HpHomogBothDOF`) across all Section 3 rock-material parameters, benchmark uniform meshes,
polynomial degrees (`2 ≤ p ≤ 10`), and implicit weights `θ ∈ [0, 1]`, including heat-pulse
(`heatPulseFlux`, `rearPulseFlux`) trajectories from equilibrium `(rockInitTemp, rockInitFlux)` and
homogeneous energy-dissipative trajectories. -/
theorem section3_neumann_rock_joint_nonvacuity {lam τ κ_sq κ : ℝ} (hlam : 0 < lam)
    (hτ : τ ∈ section3TauSet) (hκ_sq : κ_sq ∈ section3KappaSqSet) (hκ : κ ^ 2 = κ_sq)
    {n p : ℕ} (hn_mem : n ∈ ({8, 20, 44, 52, 88, 100} : Set ℕ)) (hp : 2 ≤ p ∧ p ≤ 10)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    have hn : 0 < n := by rcases hn_mem with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    let hmesh := uniformMesh_isStrictIntervalSubdivision hn rockLength_pos
    0 < κ ^ 2 ∧ 3 ≤ tempPolyDegree .mcv p ∧ tempPolyDegree .mcv p ≤ 11 ∧
      2 ≤ fluxPolyDegree .mcv p ∧
      (mcvNeumannPosBlockMatrixA rockDensity rockSpecificHeat τ lam hn hmesh p).PosDef ∧
      (gkNeumannPosBlockMatrixA rockDensity rockSpecificHeat τ lam hn hmesh p).PosDef ∧
      (gkNeumannConductivityMatrix κ hn hmesh p).PosDef ∧
      (∀ c : ℝ, (mcvNeumannCouplingMatrix lam hn hmesh p).mulVec
        (constTempCoeff n (fun _ ↦ p + 1) c) = 0) ∧
      Function.Bijective
        (mcvNeumannStepMatrix rockDensity rockSpecificHeat τ lam section3Dt θ hn hmesh p).mulVec ∧
      IsUnit
        (mcvNeumannStepMatrix rockDensity rockSpecificHeat τ lam section3Dt θ hn hmesh p).det ∧
      Function.Bijective
        (gkNeumannStepMatrix rockDensity rockSpecificHeat τ lam κ section3Dt θ hn hmesh p).mulVec ∧
      IsUnit
        (gkNeumannStepMatrix rockDensity rockSpecificHeat τ lam κ section3Dt θ hn hmesh p).det ∧
      (∃ α_mcv : ℕ → HpConformingDOF n (fun _ ↦ p + 1) ⊕ HpBrokenDOF n (fun _ ↦ p) → ℝ,
        α_mcv 0 = Sum.elim (constTempCoeff n (fun _ ↦ p + 1) rockInitTemp) 0 ∧
          0 < mcvNeumannDiscreteEnergy rockDensity rockSpecificHeat τ lam hn hmesh p (α_mcv 0) ∧
          (∀ k : ℕ, mcvNeumannThetaStep rockDensity rockSpecificHeat τ lam section3Dt θ hn hmesh p
            (NumericalAnalysis.thetaWeight θ (heatPulseFlux ((k : ℝ) * section3Dt))
              (heatPulseFlux (((k + 1 : ℕ) : ℝ) * section3Dt)))
            (NumericalAnalysis.thetaWeight θ (rearPulseFlux ((k : ℝ) * section3Dt))
              (rearPulseFlux (((k + 1 : ℕ) : ℝ) * section3Dt)))
            (α_mcv k) (α_mcv (k + 1)))) ∧
      (∃ α_gk : ℕ → HpConformingDOF n (fun _ ↦ p + 1) ⊕ HpHomogBothDOF n (fun _ ↦ p + 1) → ℝ,
        α_gk 0 = Sum.elim (constTempCoeff n (fun _ ↦ p + 1) rockInitTemp) 0 ∧
          0 < gkNeumannDiscreteEnergy rockDensity rockSpecificHeat τ lam hn hmesh p (α_gk 0) ∧
          (∀ k : ℕ, gkNeumannThetaStep rockDensity rockSpecificHeat τ lam κ section3Dt θ hn hmesh p
            (heatPulseFlux ((k : ℝ) * section3Dt))
            (heatPulseFlux (((k + 1 : ℕ) : ℝ) * section3Dt))
            (rearPulseFlux ((k : ℝ) * section3Dt))
            (rearPulseFlux (((k + 1 : ℕ) : ℝ) * section3Dt))
            (α_gk k) (α_gk (k + 1)))) ∧
      (∃ α_mcv0 : ℕ → HpConformingDOF n (fun _ ↦ p + 1) ⊕ HpBrokenDOF n (fun _ ↦ p) → ℝ,
        α_mcv0 0 ≠ 0 ∧
          0 < mcvNeumannDiscreteEnergy rockDensity rockSpecificHeat τ lam hn hmesh p (α_mcv0 0) ∧
          (∀ k : ℕ, mcvNeumannThetaStep rockDensity rockSpecificHeat τ lam section3Dt θ hn hmesh p
            0 0 (α_mcv0 k) (α_mcv0 (k + 1))) ∧
          (∀ k : ℕ, mcvNeumannDiscreteEnergy rockDensity rockSpecificHeat τ lam hn hmesh p
            (α_mcv0 k) ≤
            mcvNeumannDiscreteEnergy rockDensity rockSpecificHeat τ lam hn hmesh p (α_mcv0 0))) ∧
      (∃ α_gk0 : ℕ → HpConformingDOF n (fun _ ↦ p + 1) ⊕ HpHomogBothDOF n (fun _ ↦ p + 1) → ℝ,
        α_gk0 0 ≠ 0 ∧
          0 < gkNeumannDiscreteEnergy rockDensity rockSpecificHeat τ lam hn hmesh p (α_gk0 0) ∧
          (∀ k : ℕ, gkNeumannThetaStep rockDensity rockSpecificHeat τ lam κ section3Dt θ hn hmesh p
            0 0 0 0 (α_gk0 k) (α_gk0 (k + 1))) ∧
          (∀ k : ℕ, gkNeumannDiscreteEnergy rockDensity rockSpecificHeat τ lam hn hmesh p
            (α_gk0 k) ≤
            gkNeumannDiscreteEnergy rockDensity rockSpecificHeat τ lam hn hmesh p (α_gk0 0))) := by
  have hn : 0 < n := by rcases hn_mem with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  let hmesh := uniformMesh_isStrictIntervalSubdivision hn rockLength_pos
  have hτ_pos : 0 < τ := section3Tau_pos hτ
  have hκ_pos : 0 < κ ^ 2 := hκ ▸ section3KappaSq_pos hκ_sq
  have hθ_gt : -1 < θ := by linarith [hθ.1]
  have hp_deg : 3 ≤ tempPolyDegree .mcv p ∧ tempPolyDegree .mcv p ≤ 11 ∧
      2 ≤ fluxPolyDegree .mcv p := by rw [tempPolyDegree_mcv, fluxPolyDegree_mcv]; omega
  refine ⟨hκ_pos, hp_deg.1, hp_deg.2.1, hp_deg.2.2,
    posDef_mcvNeumannPosBlockMatrixA rockDensity_pos rockSpecificHeat_pos hτ_pos hlam hn hmesh p,
    posDef_gkNeumannPosBlockMatrixA rockDensity_pos rockSpecificHeat_pos hτ_pos hlam hn hmesh p,
    posDef_gkNeumannConductivityMatrix κ hn hmesh p,
    fun c ↦ (mcvNeumannCouplingMatrix_mulVec_eq_zero_iff hlam.ne' hn hmesh p _).mpr ⟨c, rfl⟩,
    mcvNeumannStepMatrix_mulVec_bijective rockDensity_pos rockSpecificHeat_pos hτ_pos hlam
      section3Dt_pos hθ_gt hn hmesh p,
    isUnit_mcvNeumannStepMatrix_det rockDensity_pos rockSpecificHeat_pos hτ_pos hlam
      section3Dt_pos hθ_gt hn hmesh p,
    gkNeumannStepMatrix_mulVec_bijective κ rockDensity_pos rockSpecificHeat_pos hτ_pos hlam
      section3Dt_pos hθ_gt hn hmesh p,
    isUnit_gkNeumannStepMatrix_det κ rockDensity_pos rockSpecificHeat_pos hτ_pos hlam
      section3Dt_pos hθ_gt hn hmesh p, ?_, ?_, ?_, ?_⟩
  · let α₀ : HpConformingDOF n (fun _ ↦ p + 1) ⊕ HpBrokenDOF n (fun _ ↦ p) → ℝ :=
      Sum.elim (constTempCoeff n (fun _ ↦ p + 1) rockInitTemp) 0
    have hα₀_ne : α₀ ≠ 0 := fun h0 ↦ by
      have h1 := congrFun h0 (Sum.inl (Sum.inl 0)); simp [α₀, rockInitTemp] at h1
    let α_mcv : ℕ → HpConformingDOF n (fun _ ↦ p + 1) ⊕ HpBrokenDOF n (fun _ ↦ p) → ℝ :=
      Nat.rec α₀ fun k u ↦ Classical.choose (existsUnique_mcvNeumannThetaStep rockDensity_pos
        rockSpecificHeat_pos hτ_pos hlam section3Dt_pos hθ_gt hn hmesh p
        (NumericalAnalysis.thetaWeight θ (heatPulseFlux ((k : ℝ) * section3Dt))
          (heatPulseFlux (((k + 1 : ℕ) : ℝ) * section3Dt)))
        (NumericalAnalysis.thetaWeight θ (rearPulseFlux ((k : ℝ) * section3Dt))
          (rearPulseFlux (((k + 1 : ℕ) : ℝ) * section3Dt))) u)
    refine ⟨α_mcv, rfl, mcvNeumannDiscreteEnergy_pos rockDensity_pos rockSpecificHeat_pos hτ_pos
      hlam hn hmesh p hα₀_ne, fun k ↦ (Classical.choose_spec (existsUnique_mcvNeumannThetaStep
        rockDensity_pos rockSpecificHeat_pos hτ_pos hlam section3Dt_pos hθ_gt hn hmesh p
        (NumericalAnalysis.thetaWeight θ (heatPulseFlux ((k : ℝ) * section3Dt))
          (heatPulseFlux (((k + 1 : ℕ) : ℝ) * section3Dt)))
        (NumericalAnalysis.thetaWeight θ (rearPulseFlux ((k : ℝ) * section3Dt))
          (rearPulseFlux (((k + 1 : ℕ) : ℝ) * section3Dt))) (α_mcv k))).1⟩
  · let α₀ : HpConformingDOF n (fun _ ↦ p + 1) ⊕ HpHomogBothDOF n (fun _ ↦ p + 1) → ℝ :=
      Sum.elim (constTempCoeff n (fun _ ↦ p + 1) rockInitTemp) 0
    have hα₀_ne : α₀ ≠ 0 := fun h0 ↦ by
      have h1 := congrFun h0 (Sum.inl (Sum.inl 0)); simp [α₀, rockInitTemp] at h1
    let α_gk : ℕ → HpConformingDOF n (fun _ ↦ p + 1) ⊕ HpHomogBothDOF n (fun _ ↦ p + 1) → ℝ :=
      Nat.rec α₀ fun k u ↦ Classical.choose (existsUnique_gkNeumannThetaStep κ rockDensity_pos
        rockSpecificHeat_pos hτ_pos hlam section3Dt_pos hθ_gt hn hmesh p
        (heatPulseFlux ((k : ℝ) * section3Dt)) (heatPulseFlux (((k + 1 : ℕ) : ℝ) * section3Dt))
        (rearPulseFlux ((k : ℝ) * section3Dt)) (rearPulseFlux (((k + 1 : ℕ) : ℝ) * section3Dt))
        u)
    refine ⟨α_gk, rfl, gkNeumannDiscreteEnergy_pos rockDensity_pos rockSpecificHeat_pos hτ_pos
      hlam hn hmesh p hα₀_ne, fun k ↦ (Classical.choose_spec (existsUnique_gkNeumannThetaStep κ
        rockDensity_pos rockSpecificHeat_pos hτ_pos hlam section3Dt_pos hθ_gt hn hmesh p
        (heatPulseFlux ((k : ℝ) * section3Dt)) (heatPulseFlux (((k + 1 : ℕ) : ℝ) * section3Dt))
        (rearPulseFlux ((k : ℝ) * section3Dt)) (rearPulseFlux (((k + 1 : ℕ) : ℝ) * section3Dt))
        (α_gk k))).1⟩
  · let α₀ : HpConformingDOF n (fun _ ↦ p + 1) ⊕ HpBrokenDOF n (fun _ ↦ p) → ℝ :=
      Sum.elim (constTempCoeff n (fun _ ↦ p + 1) rockInitTemp) 0
    have hα₀_ne : α₀ ≠ 0 := fun h0 ↦ by
      have h1 := congrFun h0 (Sum.inl (Sum.inl 0)); simp [α₀, rockInitTemp] at h1
    let α_mcv0 : ℕ → HpConformingDOF n (fun _ ↦ p + 1) ⊕ HpBrokenDOF n (fun _ ↦ p) → ℝ :=
      Nat.rec α₀ fun _ u ↦ Classical.choose (existsUnique_mcvNeumannThetaStep rockDensity_pos
        rockSpecificHeat_pos hτ_pos hlam section3Dt_pos hθ_gt hn hmesh p 0 0 u)
    have hsteps : ∀ k, mcvNeumannThetaStep rockDensity rockSpecificHeat τ lam section3Dt θ hn
        hmesh p 0 0 (α_mcv0 k) (α_mcv0 (k + 1)) := fun k ↦
      (Classical.choose_spec (existsUnique_mcvNeumannThetaStep rockDensity_pos
        rockSpecificHeat_pos hτ_pos hlam section3Dt_pos hθ_gt hn hmesh p 0 0 (α_mcv0 k))).1
    refine ⟨α_mcv0, hα₀_ne, mcvNeumannDiscreteEnergy_pos rockDensity_pos rockSpecificHeat_pos
      hτ_pos hlam hn hmesh p hα₀_ne, hsteps,
      mcvNeumannDiscreteEnergy_telescoping_le rockDensity_pos rockSpecificHeat_pos hτ_pos hlam
        section3Dt_pos hθ.1 hn hmesh p hsteps⟩
  · let α₀ : HpConformingDOF n (fun _ ↦ p + 1) ⊕ HpHomogBothDOF n (fun _ ↦ p + 1) → ℝ :=
      Sum.elim (constTempCoeff n (fun _ ↦ p + 1) rockInitTemp) 0
    have hα₀_ne : α₀ ≠ 0 := fun h0 ↦ by
      have h1 := congrFun h0 (Sum.inl (Sum.inl 0)); simp [α₀, rockInitTemp] at h1
    let α_gk0 : ℕ → HpConformingDOF n (fun _ ↦ p + 1) ⊕ HpHomogBothDOF n (fun _ ↦ p + 1) → ℝ :=
      Nat.rec α₀ fun _ u ↦ Classical.choose (existsUnique_gkNeumannThetaStep κ rockDensity_pos
        rockSpecificHeat_pos hτ_pos hlam section3Dt_pos hθ_gt hn hmesh p 0 0 0 0 u)
    have hsteps : ∀ k, gkNeumannThetaStep rockDensity rockSpecificHeat τ lam κ section3Dt θ hn
        hmesh p 0 0 0 0 (α_gk0 k) (α_gk0 (k + 1)) := fun k ↦
      (Classical.choose_spec (existsUnique_gkNeumannThetaStep κ rockDensity_pos
        rockSpecificHeat_pos hτ_pos hlam section3Dt_pos hθ_gt hn hmesh p 0 0 0 0 (α_gk0 k))).1
    refine ⟨α_gk0, hα₀_ne, gkNeumannDiscreteEnergy_pos rockDensity_pos rockSpecificHeat_pos hτ_pos
      hlam hn hmesh p hα₀_ne, hsteps,
      gkNeumannDiscreteEnergy_telescoping_le κ rockDensity_pos rockSpecificHeat_pos hτ_pos hlam
        section3Dt_pos hθ.1 hn hmesh p hsteps⟩

end RockParametersAndNonVacuity

end Papers.arxiv_2209_08525
end
