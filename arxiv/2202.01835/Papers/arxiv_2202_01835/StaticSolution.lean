module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Håkan Andreasson, Markus Kunze, "Static
   Solutions to the Spherically Symmetric Einstein–Vlasov System: A Particle Number–Casimir
   Approach", arXiv:2202.01835, https://arxiv.org/abs/2202.01835, DOI:
   https://doi.org/10.1137/22m1522887. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_01835.DualityBridge
public import Papers.arxiv_2202_01835.EulerLagrangeLagrangian
public import Papers.arxiv_2202_01835.SphericalPhaseSpace

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Static Einstein--Vlasov Solution Construction, Ansatz Identification, and Field Equations

This module constructs the static spherically symmetric Einstein--Vlasov tuple
`(f_\ast, \lambda_\ast, p_\ast, \mu_\ast)` from any compactly supported, horizon-free radial
Euler--Lagrange density profile `(R_\ast, \rho_\ast)` and establishes its macroscopic moments,
pressure isotropy, vanishing current density, Schwarzschild exterior and asymptotic flatness, all
four static Einstein field equations (including the Tolman--Oppenheimer--Volkoff pressure ODE),
multiplier-to-lapse proportionality, polytropic particle-energy ansatz identification, and the
stationary Vlasov equation and characteristic conservation, following Håkan Andréasson and Markus
Kunze, *Static solutions to the spherically symmetric Einstein-Vlasov system: a
particle-number-Casimir approach* (arXiv:2202.01835). All results are proved under standard Lean
axioms.

## Main declarations

- **Static solution definitions**: `staticDensityFiber`, `staticLambda`, `staticEpsTilde`,
  `staticPressure`, `staticMu`, `staticConstC`, `staticParticleEnergy`, `staticF`.
- **Euler--Lagrange ODE bridge and horizon-free bounds**:
  `hasDerivAt_polytropicZeta_of_eulerLagrangeResidual_eq_zero`, `compactnessRatio_lt_one_Ici`,
  `staticConstC_pos`.
- **Moments, isotropy, and pressure**: `energyDensity_staticDensityFiber`,
  `staticDensityFiber_eq_zero_of_ge`, `staticPressure_eq_radialPressure`,
  `staticPressure_eq_polytropicG`, `staticPressure_eq_zero_of_ge`, `continuousOn_staticPressure`,
  `tangentialPressure_chiStar_eq_radialPressure`, `tangentialPressure_staticDensityFiber_eq`,
  `currentDensity_staticDensityFiber_eq_zero`.
- **Metric asymptotics and first two Einstein equations**: `staticLambda_zero`,
  `tendsto_staticLambda_atTop`, `tendsto_staticMu_atTop`, `exp_staticMu_eq_sqrt_of_ge`,
  `exp_staticMu_at_Rstar`, `hasDerivAt_staticLambda`, `contDiffOn_staticMu`, `hasDerivAt_staticMu`,
  `hasDerivAt_exp_staticMu`, `static_einsteinField1`, `static_einsteinField2`.
- **Multiplier ODE and polytropic ansatz**: `staticEpsTilde_eq_neg_polytropicZeta`,
  `hasDerivAt_staticEpsTilde`, `hasDerivAt_exp_neg_staticMu_mul_staticEpsTilde`,
  `staticEpsTilde_eq_const_mul_exp_staticMu`, `staticF_eq_zero_of_ge`,
  `coeFn_staticDensityFiber_eq_staticF`.
- **TOV equation and fourth Einstein equation**: `hasDerivAt_staticPressure_tov`,
  `hasDerivAt_staticPressure_tov_of_gt`, `static_einsteinField4`.
- **Stationary Vlasov equation and characteristic conservation**:
  `hasDerivAt_staticParticleEnergy_along_characteristic`, `staticF_const_along_characteristic`,
  `static_vlasov_pde_of_ne`, `static_vlasov_pde_of_one_lt`.

## Source correspondence

- Section 2 (, , `j = 0`, fourth Einstein equation, Vlasov PDE
  , lines 242--301): `static_einsteinField1`, `static_einsteinField2`,
  `currentDensity_staticDensityFiber_eq_zero`, `static_einsteinField4`,
  `hasDerivAt_staticParticleEnergy_along_characteristic`, `staticF_const_along_characteristic`,
  `static_vlasov_pde_of_ne`, `static_vlasov_pde_of_one_lt`.
- Section 5 (, , , ,
  , lines 1313--1375): `staticDensityFiber`, `staticLambda`, `staticPressure`,
  `staticMu`, `energyDensity_staticDensityFiber`, `staticDensityFiber_eq_zero_of_ge`,
  `staticLambda_zero`, `tendsto_staticLambda_atTop`, `tendsto_staticMu_atTop`,
  `exp_staticMu_at_Rstar`, `static_einsteinField1`, `static_einsteinField2`.
- Section 5 (, , , ,
  lines 1634--1695): `staticEpsTilde`, `staticConstC`, `staticParticleEnergy`, `staticF`,
  `hasDerivAt_polytropicZeta_of_eulerLagrangeResidual_eq_zero`,
  `staticEpsTilde_eq_neg_polytropicZeta`, `hasDerivAt_staticEpsTilde`,
  `hasDerivAt_exp_neg_staticMu_mul_staticEpsTilde`, `staticEpsTilde_eq_const_mul_exp_staticMu`,
  `staticF_eq_zero_of_ge`, `coeFn_staticDensityFiber_eq_staticF`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2202_01835

/-! ### Part 1: Static Solution Definitions -/

section Definitions

/-- Phase-fiber density `f_\ast(r, \cdot, \cdot) = \chi(\cdot, \cdot; r, \rho(r))` in
`L^{1 + 1/\sigma}` associated to a radial density profile `\rho`. -/
noncomputable def staticDensityFiber (σ α : ℝ) (ρ : ℝ → ℝ) (r : ℝ) :
    Lp ℝ (lpExp σ) phaseFiberMeasure :=
  variationalChi σ α r (ρ r)

theorem staticDensityFiber_def (σ α : ℝ) (ρ : ℝ → ℝ) (r : ℝ) :
    staticDensityFiber σ α ρ r = variationalChi σ α r (ρ r) := (rfl)

/-- Radial metric potential `\lambda_\ast(r) = -\frac{1}{2} \log(1 - 2 m(r) / r)` generated by
the radial density profile `\rho`. -/
noncomputable def staticLambda (ρ : ℝ → ℝ) (r : ℝ) : ℝ :=
  metricLambda (massFunction ρ) r

theorem staticLambda_def (ρ : ℝ → ℝ) (r : ℝ) :
    staticLambda ρ r = metricLambda (massFunction ρ) r := (rfl)

/-- Dual Lagrange multiplier `\tilde{\varepsilon}(r) = (G')^{-1}(-4 \pi \kappa \rho(r))`
associated to a radial density profile `\rho`. -/
noncomputable def staticEpsTilde (α σ : ℝ) (ρ : ℝ → ℝ) (r : ℝ) : ℝ :=
  polytropicGDerivInv α σ (-(4 * Real.pi * casimirKappa σ * ρ r))

theorem staticEpsTilde_def (α σ : ℝ) (ρ : ℝ → ℝ) (r : ℝ) :
    staticEpsTilde α σ ρ r =
      polytropicGDerivInv α σ (-(4 * Real.pi * casimirKappa σ * ρ r)) := (rfl)

/-- Static radial pressure `p_\ast(r)`, explicitly extended by its continuous limit at `r = 0`
and equal to the radial pressure moment of `staticDensityFiber` for `r \ne 0`. -/
noncomputable def staticPressure (σ α : ℝ) (ρ : ℝ → ℝ) (r : ℝ) : ℝ :=
  if r = 0 then
    (4 * Real.pi / (σ + 1)) * polytropicG α σ (staticEpsTilde α σ ρ 0) / staticEpsTilde α σ ρ 0
  else radialPressure r (staticDensityFiber σ α ρ r)

theorem staticPressure_def (σ α : ℝ) (ρ : ℝ → ℝ) (r : ℝ) :
    staticPressure σ α ρ r =
      if r = 0 then
        (4 * Real.pi / (σ + 1)) * polytropicG α σ (staticEpsTilde α σ ρ 0) /
          staticEpsTilde α σ ρ 0
      else radialPressure r (staticDensityFiber σ α ρ r) := (rfl)

/-- Lapse metric potential `\mu_\ast(r)` integrated inward from spatial infinity using the
enclosed mass `massFunction \rho` and static radial pressure `staticPressure`. -/
noncomputable def staticMu (σ α : ℝ) (ρ : ℝ → ℝ) (r : ℝ) : ℝ :=
  metricMu (massFunction ρ) (staticPressure σ α ρ) r

theorem staticMu_def (σ α : ℝ) (ρ : ℝ → ℝ) (r : ℝ) :
    staticMu σ α ρ r = metricMu (massFunction ρ) (staticPressure σ α ρ) r := (rfl)

/-- Normalization constant `c_\ast = \alpha / \sqrt{1 - 2 m(R_\ast) / R_\ast}` matching the dual
multiplier `\tilde{\varepsilon}` to the lapse exponential `e^{\mu_\ast}` at the boundary
`R_\ast`. -/
noncomputable def staticConstC (α Rstar : ℝ) (ρ : ℝ → ℝ) : ℝ :=
  α / Real.sqrt (1 - 2 * massFunction ρ Rstar / Rstar)

theorem staticConstC_def (α Rstar : ℝ) (ρ : ℝ → ℝ) :
    staticConstC α Rstar ρ = α / Real.sqrt (1 - 2 * massFunction ρ Rstar / Rstar) := (rfl)

/-- Relativistic particle energy `E_\ast(r, w, \beta) = e^{\mu_\ast(r)} \sqrt{1 + w^2 +
\beta / r^2}` in spherical phase-space coordinates. -/
noncomputable def staticParticleEnergy (σ α : ℝ) (ρ : ℝ → ℝ) (r w β : ℝ) : ℝ :=
  Real.exp (staticMu σ α ρ r) * particleWeight r (w, β)

theorem staticParticleEnergy_def (σ α : ℝ) (ρ : ℝ → ℝ) (r w β : ℝ) :
    staticParticleEnergy σ α ρ r w β =
      Real.exp (staticMu σ α ρ r) * particleWeight r (w, β) := (rfl)

/-- Polytropic particle-energy ansatz `f_\ast(r, w, \beta) = \phi(\alpha - c_\ast
E_\ast(r, w, \beta))` for the static Einstein--Vlasov distribution function. -/
noncomputable def staticF (σ α Rstar : ℝ) (ρ : ℝ → ℝ) (r w β : ℝ) : ℝ :=
  polytropicPhi σ (α - staticConstC α Rstar ρ * staticParticleEnergy σ α ρ r w β)

theorem staticF_def (σ α Rstar : ℝ) (ρ : ℝ → ℝ) (r w β : ℝ) :
    staticF σ α Rstar ρ r w β =
      polytropicPhi σ (α - staticConstC α Rstar ρ * staticParticleEnergy σ α ρ r w β) := (rfl)

end Definitions

/-! ### Part 2: Euler--Lagrange ODE Bridge and Horizon-Free Bounds -/

section HorizonFreeAndBridge

private lemma rho_mem_Icc_of_nonneg {α σ Rstar : ℝ} {ρ : ℝ → ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hρ_bd : ∀ r ∈ Set.Icc 0 Rstar, 0 ≤ ρ r ∧ ρ r ≤ etaThreshold α σ)
    (hρ_zero : ∀ r ≥ Rstar, ρ r = 0) {r : ℝ} (hr : 0 ≤ r) :
    ρ r ∈ Set.Icc 0 (etaThreshold α σ) := by
  rcases le_or_gt r Rstar with hle | hgt
  · exact hρ_bd r ⟨hr, hle⟩
  · rw [hρ_zero r hgt.le]; exact ⟨le_rfl, (etaThreshold_pos hα hσ).le⟩

private lemma rho_nonneg_of_nonneg {α σ Rstar : ℝ} {ρ : ℝ → ℝ}
    (hρ_bd : ∀ r ∈ Set.Icc 0 Rstar, 0 ≤ ρ r ∧ ρ r ≤ etaThreshold α σ)
    (hρ_zero : ∀ r ≥ Rstar, ρ r = 0) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ ρ r := by
  rcases le_or_gt r Rstar with hle | hgt
  · exact (hρ_bd r ⟨hr, hle⟩).1
  · rw [hρ_zero r hgt.le]

private lemma staticEpsTilde_mem_Icc {α σ Rstar : ℝ} {ρ : ℝ → ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hρ_bd : ∀ r ∈ Set.Icc 0 Rstar, 0 ≤ ρ r ∧ ρ r ≤ etaThreshold α σ)
    (hρ_zero : ∀ r ≥ Rstar, ρ r = 0) {r : ℝ} (hr : 0 ≤ r) :
    staticEpsTilde α σ ρ r ∈ Set.Icc (α / Real.sqrt 2) α := by
  rw [staticEpsTilde_def]
  exact polytropicGDerivInv_neg_density_mem_Icc hα hσ
    (rho_mem_Icc_of_nonneg hα hσ hρ_bd hρ_zero hr)

private lemma staticEpsTilde_pos {α σ Rstar : ℝ} {ρ : ℝ → ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hρ_bd : ∀ r ∈ Set.Icc 0 Rstar, 0 ≤ ρ r ∧ ρ r ≤ etaThreshold α σ)
    (hρ_zero : ∀ r ≥ Rstar, ρ r = 0) {r : ℝ} (hr : 0 ≤ r) : 0 < staticEpsTilde α σ ρ r :=
  lt_of_lt_of_le (div_pos hα (Real.sqrt_pos.2 two_pos))
    (staticEpsTilde_mem_Icc hα hσ hρ_bd hρ_zero hr).1

private lemma continuousOn_staticEpsTilde {α σ Rstar : ℝ} {ρ : ℝ → ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hρ_cont : ContinuousOn ρ (Set.Ici 0))
    (hρ_bd : ∀ r ∈ Set.Icc 0 Rstar, 0 ≤ ρ r ∧ ρ r ≤ etaThreshold α σ)
    (hρ_zero : ∀ r ≥ Rstar, ρ r = 0) :
    ContinuousOn (staticEpsTilde α σ ρ) (Set.Ici 0) := by
  have hG := isCutoffConvexProfile_polytropicG hα hσ
  have hk_pos : 0 < 4 * Real.pi * casimirKappa σ :=
    mul_pos (mul_pos (by norm_num) Real.pi_pos) (casimirKappa_pos (by linarith))
  have hfun : staticEpsTilde α σ ρ =
      fun r ↦ cutoffDerivInv α (polytropicG α σ) (-(4 * Real.pi * casimirKappa σ * ρ r)) :=
    funext fun r ↦ by rw [staticEpsTilde_def, polytropicGDerivInv_def]
  rw [hfun]
  exact (continuousOn_cutoffDerivInv hG).comp
    ((continuousOn_const.mul hρ_cont).neg)
    fun r (hr : 0 ≤ r) ↦ neg_nonpos.2 (mul_nonneg hk_pos.le (rho_nonneg_of_nonneg hρ_bd hρ_zero hr))

private lemma massFunction_Rstar_nonneg {α σ Rstar : ℝ} {ρ : ℝ → ℝ} (hR : 0 < Rstar)
    (hρ_bd : ∀ r ∈ Set.Icc 0 Rstar, 0 ≤ ρ r ∧ ρ r ≤ etaThreshold α σ) :
    0 ≤ massFunction ρ Rstar := by
  rw [massFunction_def]
  exact mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg hR.le fun s hs ↦ mul_nonneg (sq_nonneg s) (hρ_bd s hs).1)

/-- Vanishing of the Euler--Lagrange residual `l(r) = 0` at an interior radius `r \in (0, R_\ast)`
with differentiable `\zeta(\rho(\cdot))` yields the explicit first-order radial ODE for
`\zeta(\rho(\cdot))`. -/
theorem hasDerivAt_polytropicZeta_of_eulerLagrangeResidual_eq_zero
    {α σ Rstar r ζ' : ℝ} {ρ : ℝ → ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hρ_cont : ContinuousOn ρ (Set.Icc 0 Rstar)) (hρ_nn : ∀ s ∈ Set.Icc 0 Rstar, 0 ≤ ρ s)
    (hr : r ∈ Set.Ioo 0 Rstar) (hcomp : compactnessRatio (massFunction ρ) r < 1)
    (hζ : HasDerivAt (fun s ↦ polytropicZeta α σ (ρ s)) ζ' r)
    (hl : eulerLagrangeResidual α σ ρ r = 0) :
    HasDerivAt (fun s ↦ polytropicZeta α σ (ρ s))
      ((massFunction ρ r / r ^ 2) * (1 - compactnessRatio (massFunction ρ) r)⁻¹ *
          polytropicZeta α σ (ρ r) -
        (casimirKappa σ)⁻¹ * (r * (1 - compactnessRatio (massFunction ρ) r)⁻¹ *
          polytropicG α σ (-polytropicZeta α σ (ρ r)))) r := by
  have heq := eulerLagrangeResidual_eq hα hσ hρ_cont hρ_nn hr hcomp hζ
  rw [hl] at heq
  have hsqrt_ne : (Real.sqrt (1 - compactnessRatio (massFunction ρ) r))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.2 (sub_pos.2 hcomp)).ne'
  have hinner : -casimirKappa σ * ζ' +
      casimirKappa σ * (massFunction ρ r / r ^ 2) *
        (1 - compactnessRatio (massFunction ρ) r)⁻¹ * polytropicZeta α σ (ρ r) -
      r * (1 - compactnessRatio (massFunction ρ) r)⁻¹ *
        polytropicG α σ (-polytropicZeta α σ (ρ r)) = 0 :=
    (mul_eq_zero.1 heq.symm).resolve_left hsqrt_ne
  have hk_ne : casimirKappa σ ≠ 0 := (casimirKappa_pos (by linarith)).ne'
  refine hζ.congr_deriv ?_
  have hmul : casimirKappa σ * ζ' =
      casimirKappa σ * (massFunction ρ r / r ^ 2) *
        (1 - compactnessRatio (massFunction ρ) r)⁻¹ * polytropicZeta α σ (ρ r) -
      r * (1 - compactnessRatio (massFunction ρ) r)⁻¹ *
        polytropicG α σ (-polytropicZeta α σ (ρ r)) := by linarith
  have hsolve := congrArg ((casimirKappa σ)⁻¹ * ·) hmul
  rw [inv_mul_cancel_left₀ hk_ne] at hsolve
  rw [hsolve]; field_simp [hk_ne]

/-- Extension of the horizon-free compactness bound `2 m(r) / r < 1` from `[0, R_\ast]` to all of
`[0, \infty)` when `\rho` vanishes outside `[0, R_\ast]`. -/
theorem compactnessRatio_lt_one_Ici {Rstar : ℝ} {ρ : ℝ → ℝ} (hR : 0 < Rstar)
    (hρ_cont : ContinuousOn ρ (Set.Ici 0)) (hρ_zero : ∀ r ≥ Rstar, ρ r = 0)
    (hcomp : ∀ r ∈ Set.Icc 0 Rstar, compactnessRatio (massFunction ρ) r < 1)
    {r : ℝ} (hr : r ∈ Set.Ici 0) :
    compactnessRatio (massFunction ρ) r < 1 := by
  rcases le_or_gt r Rstar with hle | hgt
  · exact hcomp r ⟨hr, hle⟩
  · have hR_comp : 2 * massFunction ρ Rstar / Rstar < 1 := by
      simpa only [compactnessRatio_eq_div] using hcomp Rstar ⟨hR.le, le_rfl⟩
    rw [compactnessRatio_eq_div, massFunction_eq_of_ge hR.le hρ_cont hρ_zero hgt.le]
    exact (div_lt_one (hR.trans hgt)).2 (((div_lt_one hR).1 hR_comp).trans hgt)

/-- Strict positivity of the boundary matching constant `c_\ast > 0` whenever `\alpha > 0` and
`2 m(R_\ast) / R_\ast < 1`. -/
theorem staticConstC_pos {α Rstar : ℝ} {ρ : ℝ → ℝ} (hα : 0 < α)
    (hcomp : compactnessRatio (massFunction ρ) Rstar < 1) :
    0 < staticConstC α Rstar ρ := by
  rw [staticConstC_def]
  have hpos : 0 < 1 - 2 * massFunction ρ Rstar / Rstar := by
    rw [← compactnessRatio_eq_div]; exact sub_pos.2 hcomp
  exact div_pos hα (Real.sqrt_pos.2 hpos)

end HorizonFreeAndBridge

/-! ### Part 3: Macroscopic Moments, Pressure Formula, Isotropy, and Zero Current -/

section MomentsAndIsotropy

/-- The variational phase-fiber density reproduces the prescribed radial energy density `\rho(r)`
at every positive radius `r > 0`. -/
theorem energyDensity_staticDensityFiber {σ α Rstar : ℝ} {ρ : ℝ → ℝ} (hσ : 0 < σ)
    (hρ_bd : ∀ r ∈ Set.Icc 0 Rstar, 0 ≤ ρ r ∧ ρ r ≤ etaThreshold α σ)
    (hρ_zero : ∀ r ≥ Rstar, ρ r = 0) {r : ℝ} (hr : 0 < r) :
    energyDensity r (staticDensityFiber σ α ρ r) = ρ r := by
  rw [staticDensityFiber_def]
  exact energyDensity_variationalChi hσ α hr (rho_nonneg_of_nonneg hρ_bd hρ_zero hr.le)

/-- Outside the support radius `[0, R_\ast]`, the static phase-fiber density vanishes identically
in `L^{1 + 1/\sigma}`. -/
theorem staticDensityFiber_eq_zero_of_ge {σ α Rstar : ℝ} {ρ : ℝ → ℝ}
    (hρ_zero : ∀ r ≥ Rstar, ρ r = 0) {r : ℝ} (hr : Rstar ≤ r) :
    staticDensityFiber σ α ρ r = 0 := by
  rw [staticDensityFiber_def, hρ_zero r hr, variationalChi_zero]

/-- At every positive radius `r > 0`, `staticPressure` coincides with the radial pressure moment
of `staticDensityFiber`. -/
theorem staticPressure_eq_radialPressure (σ α : ℝ) (ρ : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    staticPressure σ α ρ r = radialPressure r (staticDensityFiber σ α ρ r) := by
  simp only [staticPressure_def, hr.ne', ↓reduceIte]

/-- Closed-form kernel formula
`p_\ast(r) = \frac{4 \pi}{\sigma + 1} G(\tilde{\varepsilon}(r)) / \tilde{\varepsilon}(r)` valid
at every radius `r \ge 0`. -/
theorem staticPressure_eq_polytropicG {σ α Rstar : ℝ} {ρ : ℝ → ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hρ_bd : ∀ r ∈ Set.Icc 0 Rstar, 0 ≤ ρ r ∧ ρ r ≤ etaThreshold α σ)
    (hρ_zero : ∀ r ≥ Rstar, ρ r = 0) {r : ℝ} (hr : 0 ≤ r) :
    staticPressure σ α ρ r =
      (4 * Real.pi / (σ + 1)) * polytropicG α σ (staticEpsTilde α σ ρ r) /
        staticEpsTilde α σ ρ r := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp only [staticPressure_def, ↓reduceIte]
  · rw [staticPressure_eq_radialPressure σ α ρ hr_pos]
    set ε : ℝ := staticEpsTilde α σ ρ r
    have hε_pos : 0 < ε := staticEpsTilde_pos hα hσ hρ_bd hρ_zero hr
    have hae : (staticDensityFiber σ α ρ r : ℝ × ℝ → ℝ) =ᵐ[phaseFiberMeasure]
        chiStar σ α r ε :=
      coeFn_variationalChi_eq_chiStar hα hσ hr_pos (rho_mem_Icc_of_nonneg hα hσ hρ_bd hρ_zero hr)
    have hrad_eq : radialPressure r (staticDensityFiber σ α ρ r) =
        radialPressure r (chiStar σ α r ε) := by
      rw [radialPressure_def, radialPressure_def]
      exact congrArg _ (integral_congr_ae (hae.mono fun p hp ↦ by dsimp only; rw [hp]))
    have hpsi1 := polytropicPsi_eq_radialPressure_chiStar hσ hα hε_pos hr_pos
    have hpsi2 := polytropicPsi_eq_mul_polytropicG (σ := σ) (by linarith) α ε hr_pos
    have heq : ε * (r ^ 2 / Real.pi) * radialPressure r (chiStar σ α r ε) =
        (4 * r ^ 2 / (σ + 1)) * polytropicG α σ ε := hpsi1.symm.trans hpsi2
    rw [hrad_eq]
    have hσ1_ne : σ + 1 ≠ 0 := by linarith
    have hfac_ne : ε * (r ^ 2 / Real.pi) ≠ 0 := by positivity
    have hsolve := congrArg (· / (ε * (r ^ 2 / Real.pi))) heq
    rw [mul_div_cancel_left₀ _ hfac_ne] at hsolve
    rw [hsolve]; field_simp [hε_pos.ne', hr_pos.ne', Real.pi_ne_zero, hσ1_ne]

/-- The static radial pressure vanishes identically on `[R_\ast, \infty)`. -/
theorem staticPressure_eq_zero_of_ge {σ α Rstar : ℝ} {ρ : ℝ → ℝ} (hR : 0 < Rstar)
    (hρ_zero : ∀ r ≥ Rstar, ρ r = 0) {r : ℝ} (hr : Rstar ≤ r) :
    staticPressure σ α ρ r = 0 := by
  rw [staticPressure_eq_radialPressure σ α ρ (hR.trans_le hr),
    staticDensityFiber_eq_zero_of_ge hρ_zero hr, radialPressure_def]
  have hint : ∫ p, (p.1 ^ 2 / particleWeight r p) *
      (0 : Lp ℝ (lpExp σ) phaseFiberMeasure) p ∂phaseFiberMeasure = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_zero ℝ (lpExp σ) phaseFiberMeasure] with p hp
    rw [hp, Pi.zero_apply, mul_zero]
  rw [hint, mul_zero]

/-- Continuity of the static radial pressure `p_\ast` on `[0, \infty)`, including at `r = 0`. -/
theorem continuousOn_staticPressure {σ α Rstar : ℝ} {ρ : ℝ → ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hρ_cont : ContinuousOn ρ (Set.Ici 0))
    (hρ_bd : ∀ r ∈ Set.Icc 0 Rstar, 0 ≤ ρ r ∧ ρ r ≤ etaThreshold α σ)
    (hρ_zero : ∀ r ≥ Rstar, ρ r = 0) :
    ContinuousOn (staticPressure σ α ρ) (Set.Ici 0) := by
  have hε_cont := continuousOn_staticEpsTilde hα hσ hρ_cont hρ_bd hρ_zero
  have hG_cont : ContinuousOn (fun r ↦ polytropicG α σ (staticEpsTilde α σ ρ r)) (Set.Ici 0) :=
    (continuousOn_polytropicG_Ioi hα (by linarith)).comp hε_cont
      fun r hr ↦ staticEpsTilde_pos hα hσ hρ_bd hρ_zero hr
  have hquot : ContinuousOn
      (fun r ↦ (4 * Real.pi / (σ + 1)) * polytropicG α σ (staticEpsTilde α σ ρ r) /
        staticEpsTilde α σ ρ r) (Set.Ici 0) :=
    (continuousOn_const.mul hG_cont).div hε_cont
      fun r hr ↦ (staticEpsTilde_pos hα hσ hρ_bd hρ_zero hr).ne'
  exact hquot.congr fun r hr ↦ staticPressure_eq_polytropicG hα hσ hρ_bd hρ_zero hr

private noncomputable def permEquiv3 (e : Equiv.Perm (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  { toLinearEquiv :=
      { toFun := fun v ↦ WithLp.toLp 2 (fun i ↦ v (e i))
        invFun := fun v ↦ WithLp.toLp 2 (fun i ↦ v (e.symm i))
        left_inv := fun v ↦ by ext i; simp
        right_inv := fun v ↦ by ext i; simp
        map_add' := fun u v ↦ by ext i; simp
        map_smul' := fun c v ↦ by ext i; simp }
    norm_map' := fun v ↦ by
      simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, EuclideanSpace.norm_eq]
      exact congrArg Real.sqrt (Fintype.sum_equiv e _ _ fun i ↦ by simp) }

private lemma permEquiv3_apply (e : Equiv.Perm (Fin 3)) (v : EuclideanSpace ℝ (Fin 3))
    (i : Fin 3) : permEquiv3 e v i = v (e i) := (rfl)

/-- Isotropy of the polytropic Young minimizer: the tangential and radial pressures of
`chiStar \sigma \alpha r \varepsilon` coincide for all `\sigma, r, \varepsilon > 0`. -/
theorem tangentialPressure_chiStar_eq_radialPressure {σ α r ε : ℝ}
    (hσ : 0 < σ) (hr : 0 < r) (hε : 0 < ε) :
    tangentialPressure r (chiStar σ α r ε) = radialPressure r (chiStar σ α r ε) := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let x₀ : EuclideanSpace ℝ (Fin 3) := r • e₀
  have hx₀_norm : ‖x₀‖ = r := by
    rw [norm_smul, show ‖e₀‖ = 1 by simp [e₀, PiLp.norm_single], mul_one, Real.norm_of_nonneg hr.le]
  have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hx₀_norm; linarith
  have hinner_x₀ : ∀ v : EuclideanSpace ℝ (Fin 3), inner ℝ x₀ v = r * v 0 := fun v ↦ by
    dsimp only [x₀, e₀]
    rw [real_inner_smul_left, EuclideanSpace.inner_single_left, map_one, one_mul]
  have hrad_x₀ : ∀ v : EuclideanSpace ℝ (Fin 3), radialMomentum x₀ v = v 0 := fun v ↦ by
    rw [radialMomentum_eq_div, hinner_x₀, hx₀_norm, mul_div_cancel_left₀ _ hr.ne']
  have hang_x₀ : ∀ v : EuclideanSpace ℝ (Fin 3),
      angMomentumSq x₀ v = r ^ 2 * ((v 1) ^ 2 + (v 2) ^ 2) := fun v ↦ by
    have hnv : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]
    rw [angMomentumSq_def, hx₀_norm, hnv, hinner_x₀]; ring
  let f3D : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun z ↦ polytropicPhi σ (α - ε * Real.sqrt (1 + ‖z.2‖ ^ 2))
  have hχ_meas : AEStronglyMeasurable (chiStar σ α r ε) phaseFiberMeasure := by
    rw [funext (chiStar_def σ α r ε)]
    exact ((continuous_polytropicPhi hσ).comp
      (continuous_const.sub ((continuous_particleWeight r).const_mul ε))).aestronglyMeasurable
  have hf_eq : ∀ v : EuclideanSpace ℝ (Fin 3),
      f3D (x₀, v) = chiStar σ α ‖x₀‖ ε (radialMomentum x₀ v, angMomentumSq x₀ v) := fun v ↦ by
    dsimp only [f3D]; rw [chiStar_def, particleWeight_norm_eq hx₀_ne v]
  have hrad_3d := radialPressure3D_eq_radialPressure hx₀_ne (hx₀_norm.symm ▸ hχ_meas) hf_eq
  have htan_3d := tangentialPressure3D_eq_tangentialPressure hx₀_ne (hx₀_norm.symm ▸ hχ_meas) hf_eq
  rw [hx₀_norm] at hrad_3d htan_3d
  rw [← htan_3d, ← hrad_3d, tangentialPressure3D_def, radialPressure3D_def]
  let g : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ := fun i v ↦
    ((v i) ^ 2 / Real.sqrt (1 + ‖v‖ ^ 2)) * polytropicPhi σ (α - ε * Real.sqrt (1 + ‖v‖ ^ 2))
  have hrad_g0 : (∫ v : EuclideanSpace ℝ (Fin 3),
      (radialMomentum x₀ v ^ 2 / Real.sqrt (1 + ‖v‖ ^ 2)) * f3D (x₀, v)) =
      ∫ v : EuclideanSpace ℝ (Fin 3), g 0 v :=
    integral_congr_ae (ae_of_all _ fun v ↦ by dsimp only [g, f3D]; rw [hrad_x₀ v])
  have htan_g12 : (∫ v : EuclideanSpace ℝ (Fin 3),
      (angMomentumSq x₀ v / (2 * ‖x₀‖ ^ 2 * Real.sqrt (1 + ‖v‖ ^ 2))) * f3D (x₀, v)) =
      ∫ v : EuclideanSpace ℝ (Fin 3), ((1 / 2 : ℝ) * (g 1 v + g 2 v)) := by
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    dsimp only [g, f3D]; rw [hang_x₀ v, hx₀_norm]
    have hrt_ne : Real.sqrt (1 + ‖v‖ ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    field_simp [hr.ne', hrt_ne]
  have hg0_int : Integrable (g 0) volume := by
    rcases le_or_gt α 0 with hα | hα
    · have hg0_zero : g 0 = 0 := by
        ext v; dsimp only [g, Pi.zero_apply]
        have h1 : 1 ≤ Real.sqrt (1 + ‖v‖ ^ 2) := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖v‖])
        rw [polytropicPhi_of_le_zero (by nlinarith) hσ, mul_zero]
      rw [hg0_zero]; exact integrable_zero _ _ _
    · have hw := integrable_weighted_polytropicPhi hσ hα hε hr
      refine ((integrable_radialMomentum_angMomentumSq_iff hx₀_ne hw.1).2 hw).congr
        (ae_of_all _ fun v ↦ ?_)
      dsimp only [g]; rw [← hx₀_norm, particleWeight_norm_eq hx₀_ne v, hrad_x₀ v]
  have hswap : ∀ i : Fin 3, Integrable (g i) volume ∧
      (∫ v : EuclideanSpace ℝ (Fin 3), g i v) = ∫ v : EuclideanSpace ℝ (Fin 3), g 0 v := by
    intro i
    let U := permEquiv3 (Equiv.swap 0 i)
    have hcomp : ∀ v, g 0 (U v) = g i v := fun v ↦ by
      dsimp only [g, U]
      rw [permEquiv3_apply, Equiv.swap_apply_left, (permEquiv3 (Equiv.swap 0 i)).norm_map]
    refine ⟨((U.measurePreserving.integrable_comp_emb U.toHomeomorph.measurableEmbedding).2
      hg0_int).congr (ae_of_all _ hcomp), ?_⟩
    calc ∫ v, g i v = ∫ v, g 0 (U v) := integral_congr_ae (ae_of_all _ fun v ↦ (hcomp v).symm)
      _ = ∫ v, g 0 v := U.measurePreserving.integral_comp U.toHomeomorph.measurableEmbedding (g 0)
  rw [hrad_g0, htan_g12, integral_const_mul, integral_add (hswap 1).1 (hswap 2).1,
    (hswap 1).2, (hswap 2).2]
  ring

/-- Pressure isotropy `p_T(r) = p_\ast(r)` of the static solution at every positive radius
`r > 0`. -/
theorem tangentialPressure_staticDensityFiber_eq {σ α Rstar : ℝ} {ρ : ℝ → ℝ}
    (hα : 0 < α) (hσ : 0 < σ)
    (hρ_bd : ∀ r ∈ Set.Icc 0 Rstar, 0 ≤ ρ r ∧ ρ r ≤ etaThreshold α σ)
    (hρ_zero : ∀ r ≥ Rstar, ρ r = 0) {r : ℝ} (hr : 0 < r) :
    tangentialPressure r (staticDensityFiber σ α ρ r) = staticPressure σ α ρ r := by
  set ε : ℝ := staticEpsTilde α σ ρ r
  have hae : (staticDensityFiber σ α ρ r : ℝ × ℝ → ℝ) =ᵐ[phaseFiberMeasure]
      chiStar σ α r ε :=
    coeFn_variationalChi_eq_chiStar hα hσ hr (rho_mem_Icc_of_nonneg hα hσ hρ_bd hρ_zero hr.le)
  have htan : tangentialPressure r (staticDensityFiber σ α ρ r) =
      tangentialPressure r (chiStar σ α r ε) := by
    rw [tangentialPressure_def, tangentialPressure_def]
    exact congrArg _ (integral_congr_ae (hae.mono fun p hp ↦ by dsimp only; rw [hp]))
  have hrad : radialPressure r (staticDensityFiber σ α ρ r) =
      radialPressure r (chiStar σ α r ε) := by
    rw [radialPressure_def, radialPressure_def]
    exact congrArg _ (integral_congr_ae (hae.mono fun p hp ↦ by dsimp only; rw [hp]))
  rw [staticPressure_eq_radialPressure σ α ρ hr, htan, hrad]
  exact tangentialPressure_chiStar_eq_radialPressure hσ hr
    (staticEpsTilde_pos hα hσ hρ_bd hρ_zero hr.le)

/-- Vanishing of the matter current density `j(r) = 0` at every positive radius `r > 0`, which
trivially satisfies the third Einstein field equation `\dot{\lambda} = -4 \pi r e^{\lambda + \mu}
j` for a static spacetime. -/
theorem currentDensity_staticDensityFiber_eq_zero {σ α Rstar : ℝ} {ρ : ℝ → ℝ}
    (hα : 0 < α) (hσ : 0 < σ)
    (hρ_bd : ∀ r ∈ Set.Icc 0 Rstar, 0 ≤ ρ r ∧ ρ r ≤ etaThreshold α σ)
    (hρ_zero : ∀ r ≥ Rstar, ρ r = 0) {r : ℝ} (hr : 0 < r) :
    currentDensity r (staticDensityFiber σ α ρ r) = 0 := by
  set ε : ℝ := staticEpsTilde α σ ρ r
  have hae : (staticDensityFiber σ α ρ r : ℝ × ℝ → ℝ) =ᵐ[phaseFiberMeasure]
      chiStar σ α r ε :=
    coeFn_variationalChi_eq_chiStar hα hσ hr (rho_mem_Icc_of_nonneg hα hσ hρ_bd hρ_zero hr.le)
  have hcur : currentDensity r (staticDensityFiber σ α ρ r) =
      currentDensity r (chiStar σ α r ε) := by
    rw [currentDensity_def, currentDensity_def]
    exact congrArg _ (integral_congr_ae (hae.mono fun p hp ↦ by dsimp only; rw [hp]))
  rw [hcur]
  exact currentDensity_eq_zero_of_even_fst fun w β ↦ by
    simp only [chiStar_def, particleWeight_def, neg_sq]

end MomentsAndIsotropy

/-! ### Part 4: Metric Asymptotics and First Two Einstein Field Equations -/

section MetricAndEinstein12

/-- Center regularity `\lambda_\ast(0) = 0`. -/
@[simp, grind =] theorem staticLambda_zero (ρ : ℝ → ℝ) : staticLambda ρ 0 = 0 := by
  simp [staticLambda_def]

/-- Asymptotic flatness `\lim_{r \to \infty} \lambda_\ast(r) = 0` for a compactly supported
density profile. -/
theorem tendsto_staticLambda_atTop {Rstar : ℝ} {ρ : ℝ → ℝ} (hR : 0 < Rstar)
    (hρ_cont : ContinuousOn ρ (Set.Ici 0)) (hρ_zero : ∀ r ≥ Rstar, ρ r = 0) :
    Tendsto (staticLambda ρ) atTop (𝓝 0) :=
  tendsto_metricLambda_atTop (Rstar := Rstar) (M := massFunction ρ Rstar) fun _ hr ↦
    massFunction_eq_of_ge hR.le hρ_cont hρ_zero hr

/-- Asymptotic flatness `\lim_{r \to \infty} \mu_\ast(r) = 0` for a compactly supported
horizon-free density profile. -/
theorem tendsto_staticMu_atTop {σ α Rstar : ℝ} {ρ : ℝ → ℝ} (hR : 0 < Rstar)
    (hρ_cont : ContinuousOn ρ (Set.Ici 0)) (hρ_zero : ∀ r ≥ Rstar, ρ r = 0)
    (hcomp : compactnessRatio (massFunction ρ) Rstar < 1) :
    Tendsto (staticMu σ α ρ) atTop (𝓝 0) :=
  tendsto_metricMu_atTop hR hρ_cont hρ_zero
    (fun _ hr ↦ staticPressure_eq_zero_of_ge hR hρ_zero hr) hcomp

/-- Schwarzschild exterior lapse exponential `e^{\mu_\ast(r)} = \sqrt{1 - 2 m(R_\ast) / r}` for
all `r \ge R_\ast`. -/
theorem exp_staticMu_eq_sqrt_of_ge {σ α Rstar : ℝ} {ρ : ℝ → ℝ} (hR : 0 < Rstar)
    (hρ_cont : ContinuousOn ρ (Set.Ici 0)) (hρ_zero : ∀ r ≥ Rstar, ρ r = 0)
    (hcomp : compactnessRatio (massFunction ρ) Rstar < 1) {r : ℝ} (hr : Rstar ≤ r) :
    Real.exp (staticMu σ α ρ r) = Real.sqrt (1 - 2 * massFunction ρ Rstar / r) :=
  exp_metricMu_eq_sqrt_of_ge hR hρ_cont hρ_zero
    (fun _ hs ↦ staticPressure_eq_zero_of_ge hR hρ_zero hs) hcomp hr

/-- Boundary Schwarzschild lapse value
`e^{\mu_\ast(R_\ast)} = \sqrt{1 - 2 m(R_\ast) / R_\ast}`. -/
theorem exp_staticMu_at_Rstar {σ α Rstar : ℝ} {ρ : ℝ → ℝ} (hR : 0 < Rstar)
    (hρ_cont : ContinuousOn ρ (Set.Ici 0)) (hρ_zero : ∀ r ≥ Rstar, ρ r = 0)
    (hcomp : compactnessRatio (massFunction ρ) Rstar < 1) :
    Real.exp (staticMu σ α ρ Rstar) = Real.sqrt (1 - 2 * massFunction ρ Rstar / Rstar) :=
  exp_staticMu_eq_sqrt_of_ge hR hρ_cont hρ_zero hcomp le_rfl

/-- Two-sided derivative of the radial metric potential `\lambda_\ast` for `r > 0`. -/
theorem hasDerivAt_staticLambda {Rstar : ℝ} {ρ : ℝ → ℝ} (hR : 0 < Rstar)
    (hρ_cont : ContinuousOn ρ (Set.Ici 0)) (hρ_zero : ∀ r ≥ Rstar, ρ r = 0)
    (hcomp : ∀ r ∈ Set.Icc 0 Rstar, compactnessRatio (massFunction ρ) r < 1)
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (staticLambda ρ)
      ((4 * Real.pi * r * ρ r - massFunction ρ r / r ^ 2) /
        (1 - compactnessRatio (massFunction ρ) r)) r :=
  hasDerivAt_metricLambda hρ_cont hr (compactnessRatio_lt_one_Ici hR hρ_cont hρ_zero hcomp hr.le)

/-- `C^1([0, \infty))` regularity of the lapse potential `\mu_\ast`. -/
theorem contDiffOn_staticMu {σ α Rstar : ℝ} {ρ : ℝ → ℝ} (hα : 0 < α) (hσ : 0 < σ) (hR : 0 < Rstar)
    (hρ_cont : ContinuousOn ρ (Set.Ici 0))
    (hρ_bd : ∀ r ∈ Set.Icc 0 Rstar, 0 ≤ ρ r ∧ ρ r ≤ etaThreshold α σ)
    (hρ_zero : ∀ r ≥ Rstar, ρ r = 0)
    (hcomp : ∀ r ∈ Set.Icc 0 Rstar, compactnessRatio (massFunction ρ) r < 1) :
    ContDiffOn ℝ 1 (staticMu σ α ρ) (Set.Ici 0) :=
  contDiffOn_metricMu hR hρ_cont (continuousOn_staticPressure hα hσ hρ_cont hρ_bd hρ_zero)
    hρ_zero (fun _ hs ↦ staticPressure_eq_zero_of_ge hR hρ_zero hs)
    (fun _ hs ↦ compactnessRatio_lt_one_Ici hR hρ_cont hρ_zero hcomp hs)

/-- Two-sided derivative `\mu'_\ast(r) = e^{2 \lambda_\ast(r)} (m(r) / r^2 + 4 \pi r p_\ast(r))`
for every `r > 0`. -/
theorem hasDerivAt_staticMu {σ α Rstar : ℝ} {ρ : ℝ → ℝ} (hα : 0 < α) (hσ : 0 < σ) (hR : 0 < Rstar)
    (hρ_cont : ContinuousOn ρ (Set.Ici 0))
    (hρ_bd : ∀ r ∈ Set.Icc 0 Rstar, 0 ≤ ρ r ∧ ρ r ≤ etaThreshold α σ)
    (hρ_zero : ∀ r ≥ Rstar, ρ r = 0)
    (hcomp : ∀ r ∈ Set.Icc 0 Rstar, compactnessRatio (massFunction ρ) r < 1)
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (staticMu σ α ρ)
      (Real.exp (2 * staticLambda ρ r) *
        (massFunction ρ r / r ^ 2 + 4 * Real.pi * r * staticPressure σ α ρ r)) r :=
  hasDerivAt_metricMu hR hρ_cont (continuousOn_staticPressure hα hσ hρ_cont hρ_bd hρ_zero)
    hρ_zero (fun _ hs ↦ staticPressure_eq_zero_of_ge hR hρ_zero hs)
    (fun _ hs ↦ compactnessRatio_lt_one_Ici hR hρ_cont hρ_zero hcomp hs) hr

/-- Exponential lapse ODE `\frac{d}{dr} e^{\mu_\ast(r)} = e^{\mu_\ast(r) + 2 \lambda_\ast(r)}
(m(r) / r^2 + 4 \pi r p_\ast(r))` for every `r > 0`. -/
theorem hasDerivAt_exp_staticMu {σ α Rstar : ℝ} {ρ : ℝ → ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hR : 0 < Rstar) (hρ_cont : ContinuousOn ρ (Set.Ici 0))
    (hρ_bd : ∀ r ∈ Set.Icc 0 Rstar, 0 ≤ ρ r ∧ ρ r ≤ etaThreshold α σ)
    (hρ_zero : ∀ r ≥ Rstar, ρ r = 0)
    (hcomp : ∀ r ∈ Set.Icc 0 Rstar, compactnessRatio (massFunction ρ) r < 1)
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s ↦ Real.exp (staticMu σ α ρ s))
      (Real.exp (staticMu σ α ρ r + 2 * staticLambda ρ r) *
        (massFunction ρ r / r ^ 2 + 4 * Real.pi * r * staticPressure σ α ρ r)) r :=
  hasDerivAt_exp_metricMu hR hρ_cont (continuousOn_staticPressure hα hσ hρ_cont hρ_bd hρ_zero)
    hρ_zero (fun _ hs ↦ staticPressure_eq_zero_of_ge hR hρ_zero hs)
    (fun _ hs ↦ compactnessRatio_lt_one_Ici hR hρ_cont hρ_zero hcomp hs) hr

/-- First static Einstein field equation
`e^{-2 \lambda_\ast(r)} (2 r \lambda'_\ast(r) - 1) + 1 = 8 \pi r^2 \rho(r)` for all `r > 0`. -/
theorem static_einsteinField1 {Rstar : ℝ} {ρ : ℝ → ℝ} (hR : 0 < Rstar)
    (hρ_cont : ContinuousOn ρ (Set.Ici 0)) (hρ_zero : ∀ r ≥ Rstar, ρ r = 0)
    (hcomp : ∀ r ∈ Set.Icc 0 Rstar, compactnessRatio (massFunction ρ) r < 1)
    {r : ℝ} (hr : 0 < r) :
    Real.exp (-2 * staticLambda ρ r) * (2 * r * deriv (staticLambda ρ) r - 1) + 1 =
      8 * Real.pi * r ^ 2 * ρ r :=
  einsteinField1_deriv hρ_cont hr (compactnessRatio_lt_one_Ici hR hρ_cont hρ_zero hcomp hr.le)

/-- Second static Einstein field equation
`e^{-2 \lambda_\ast(r)} (2 r \mu'_\ast(r) + 1) - 1 = 8 \pi r^2 p_\ast(r)` for all `r > 0`. -/
theorem static_einsteinField2 {σ α Rstar : ℝ} {ρ : ℝ → ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hR : 0 < Rstar) (hρ_cont : ContinuousOn ρ (Set.Ici 0))
    (hρ_bd : ∀ r ∈ Set.Icc 0 Rstar, 0 ≤ ρ r ∧ ρ r ≤ etaThreshold α σ)
    (hρ_zero : ∀ r ≥ Rstar, ρ r = 0)
    (hcomp : ∀ r ∈ Set.Icc 0 Rstar, compactnessRatio (massFunction ρ) r < 1)
    {r : ℝ} (hr : 0 < r) :
    Real.exp (-2 * staticLambda ρ r) * (2 * r * deriv (staticMu σ α ρ) r + 1) - 1 =
      8 * Real.pi * r ^ 2 * staticPressure σ α ρ r :=
  einsteinField2_deriv hR hρ_cont (continuousOn_staticPressure hα hσ hρ_cont hρ_bd hρ_zero)
    hρ_zero (fun _ hs ↦ staticPressure_eq_zero_of_ge hR hρ_zero hs)
    (fun _ hs ↦ compactnessRatio_lt_one_Ici hR hρ_cont hρ_zero hcomp hs) hr

end MetricAndEinstein12

/-! ### Part 5: Multiplier ODE and Polytropic Ansatz Identification -/

section MultiplierODEAndAnsatz

/-- Identification `\tilde{\varepsilon}(r) = -\zeta(\rho(r))` for all `r \ge 0`. -/
theorem staticEpsTilde_eq_neg_polytropicZeta {α σ Rstar : ℝ} {ρ : ℝ → ℝ}
    (hα : 0 < α) (hσ : 0 < σ)
    (hρ_bd : ∀ r ∈ Set.Icc 0 Rstar, 0 ≤ ρ r ∧ ρ r ≤ etaThreshold α σ)
    (hρ_zero : ∀ r ≥ Rstar, ρ r = 0) {r : ℝ} (hr : 0 ≤ r) :
    staticEpsTilde α σ ρ r = -polytropicZeta α σ (ρ r) := by
  rw [staticEpsTilde_def]
  exact polytropicGDerivInv_neg_density_eq_neg_polytropicZeta hα hσ
    (rho_nonneg_of_nonneg hρ_bd hρ_zero hr)

/-- Radial ODE for the dual multiplier `\tilde{\varepsilon}'(r) = \tilde{\varepsilon}(r)
e^{2 \lambda_\ast(r)} (m(r) / r^2 + 4 \pi r p_\ast(r))` on `(0, R_\ast)`. -/
theorem hasDerivAt_staticEpsTilde {α σ Rstar : ℝ} {ρ : ℝ → ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hρ_bd : ∀ r ∈ Set.Icc 0 Rstar, 0 ≤ ρ r ∧ ρ r ≤ etaThreshold α σ)
    (hρ_zero : ∀ r ≥ Rstar, ρ r = 0)
    (hcomp : ∀ r ∈ Set.Icc 0 Rstar, compactnessRatio (massFunction ρ) r < 1)
    (hζ_ode : ∀ r ∈ Set.Ioo 0 Rstar, HasDerivAt (fun s ↦ polytropicZeta α σ (ρ s))
      ((massFunction ρ r / r ^ 2) * (1 - compactnessRatio (massFunction ρ) r)⁻¹ *
          polytropicZeta α σ (ρ r) -
        (casimirKappa σ)⁻¹ * (r * (1 - compactnessRatio (massFunction ρ) r)⁻¹ *
          polytropicG α σ (-polytropicZeta α σ (ρ r)))) r)
    {r : ℝ} (hr : r ∈ Set.Ioo 0 Rstar) :
    HasDerivAt (staticEpsTilde α σ ρ)
      (staticEpsTilde α σ ρ r * Real.exp (2 * staticLambda ρ r) *
        (massFunction ρ r / r ^ 2 + 4 * Real.pi * r * staticPressure σ α ρ r)) r := by
  have hev : staticEpsTilde α σ ρ =ᶠ[𝓝 r] fun s ↦ -polytropicZeta α σ (ρ s) := by
    filter_upwards [Ioi_mem_nhds hr.1] with s (hs : 0 < s)
    exact staticEpsTilde_eq_neg_polytropicZeta hα hσ hρ_bd hρ_zero hs.le
  refine ((hζ_ode r hr).neg.congr_of_eventuallyEq hev).congr_deriv ?_
  have hε_eq := staticEpsTilde_eq_neg_polytropicZeta hα hσ hρ_bd hρ_zero hr.1.le
  have hε_pos := staticEpsTilde_pos hα hσ hρ_bd hρ_zero hr.1.le
  have hexp : Real.exp (2 * staticLambda ρ r) = (1 - compactnessRatio (massFunction ρ) r)⁻¹ :=
    exp_two_mul_metricLambda (hcomp r ⟨hr.1.le, hr.2.le⟩)
  have hp_eq := staticPressure_eq_polytropicG hα hσ hρ_bd hρ_zero hr.1.le
  have hσ1_ne : σ + 1 ≠ 0 := by linarith
  have hζ_val : polytropicZeta α σ (ρ r) = -staticEpsTilde α σ ρ r := by linarith
  rw [hexp, hp_eq, ← hε_eq, casimirKappa_def, hζ_val]
  field_simp [hσ1_ne, Real.pi_ne_zero, hε_pos.ne']
  ring

/-- Vanishing derivative `\frac{d}{dr}(e^{-\mu_\ast(r)} \tilde{\varepsilon}(r)) = 0` on
`(0, R_\ast)`. -/
theorem hasDerivAt_exp_neg_staticMu_mul_staticEpsTilde {α σ Rstar : ℝ} {ρ : ℝ → ℝ}
    (hα : 0 < α) (hσ : 0 < σ) (hR : 0 < Rstar) (hρ_cont : ContinuousOn ρ (Set.Ici 0))
    (hρ_bd : ∀ r ∈ Set.Icc 0 Rstar, 0 ≤ ρ r ∧ ρ r ≤ etaThreshold α σ)
    (hρ_zero : ∀ r ≥ Rstar, ρ r = 0)
    (hcomp : ∀ r ∈ Set.Icc 0 Rstar, compactnessRatio (massFunction ρ) r < 1)
    (hζ_ode : ∀ r ∈ Set.Ioo 0 Rstar, HasDerivAt (fun s ↦ polytropicZeta α σ (ρ s))
      ((massFunction ρ r / r ^ 2) * (1 - compactnessRatio (massFunction ρ) r)⁻¹ *
          polytropicZeta α σ (ρ r) -
        (casimirKappa σ)⁻¹ * (r * (1 - compactnessRatio (massFunction ρ) r)⁻¹ *
          polytropicG α σ (-polytropicZeta α σ (ρ r)))) r)
    {r : ℝ} (hr : r ∈ Set.Ioo 0 Rstar) :
    HasDerivAt (fun s ↦ Real.exp (-staticMu σ α ρ s) * staticEpsTilde α σ ρ s) 0 r := by
  have hd_mu := hasDerivAt_staticMu hα hσ hR hρ_cont hρ_bd hρ_zero hcomp hr.1
  have hd_eps := hasDerivAt_staticEpsTilde hα hσ hρ_bd hρ_zero hcomp hζ_ode hr
  exact (hd_mu.neg.exp.mul hd_eps).congr_deriv (by ring)

/-- Exact proportionality `\tilde{\varepsilon}(r) = c_\ast e^{\mu_\ast(r)}` on `[0, R_\ast]`. -/
theorem staticEpsTilde_eq_const_mul_exp_staticMu {α σ Rstar : ℝ} {ρ : ℝ → ℝ}
    (hα : 0 < α) (hσ : 0 < σ) (hR : 0 < Rstar) (hρ_cont : ContinuousOn ρ (Set.Ici 0))
    (hρ_bd : ∀ r ∈ Set.Icc 0 Rstar, 0 ≤ ρ r ∧ ρ r ≤ etaThreshold α σ)
    (hρ_zero : ∀ r ≥ Rstar, ρ r = 0)
    (hcomp : ∀ r ∈ Set.Icc 0 Rstar, compactnessRatio (massFunction ρ) r < 1)
    (hζ_ode : ∀ r ∈ Set.Ioo 0 Rstar, HasDerivAt (fun s ↦ polytropicZeta α σ (ρ s))
      ((massFunction ρ r / r ^ 2) * (1 - compactnessRatio (massFunction ρ) r)⁻¹ *
          polytropicZeta α σ (ρ r) -
        (casimirKappa σ)⁻¹ * (r * (1 - compactnessRatio (massFunction ρ) r)⁻¹ *
          polytropicG α σ (-polytropicZeta α σ (ρ r)))) r)
    {r : ℝ} (hr : r ∈ Set.Icc 0 Rstar) :
    staticEpsTilde α σ ρ r = staticConstC α Rstar ρ * Real.exp (staticMu σ α ρ r) := by
  let F : ℝ → ℝ := fun s ↦ Real.exp (-staticMu σ α ρ s) * staticEpsTilde α σ ρ s
  have hF_cont : ContinuousOn F (Set.Icc 0 Rstar) :=
    (Real.continuous_exp.comp_continuousOn
      ((contDiffOn_staticMu hα hσ hR hρ_cont hρ_bd hρ_zero hcomp).continuousOn.mono
        Icc_subset_Ici_self).neg).mul
      ((continuousOn_staticEpsTilde hα hσ hρ_cont hρ_bd hρ_zero).mono Icc_subset_Ici_self)
  have hF_eq : F r = F Rstar := by
    rcases eq_or_lt_of_le hr.2 with rfl | hlt
    · rfl
    · obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope F (fun _ ↦ 0) hlt
        (hF_cont.mono fun s hs ↦ ⟨hr.1.trans hs.1, hs.2⟩)
        (fun s hs ↦ hasDerivAt_exp_neg_staticMu_mul_staticEpsTilde hα hσ hR hρ_cont hρ_bd
          hρ_zero hcomp hζ_ode ⟨lt_of_le_of_lt hr.1 hs.1, hs.2⟩)
      have h := (eq_div_iff (sub_ne_zero.2 hlt.ne')).1 hslope
      linarith
  have hε_R : staticEpsTilde α σ ρ Rstar = α := by
    rw [staticEpsTilde_def, hρ_zero Rstar le_rfl, mul_zero, neg_zero, polytropicGDerivInv_def,
      cutoffDerivInv_of_nonneg le_rfl]
  have hFR : F Rstar = staticConstC α Rstar ρ := by
    dsimp only [F]
    rw [Real.exp_neg, exp_staticMu_at_Rstar hR hρ_cont hρ_zero (hcomp Rstar ⟨hR.le, le_rfl⟩),
      hε_R, staticConstC_def, inv_mul_eq_div]
  have hmul := congrArg (Real.exp (staticMu σ α ρ r) * ·) (hF_eq.trans hFR)
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, mul_comm] at hmul
  exact hmul

/-- Exterior vacuum vanishing of the polytropic particle-energy ansatz `f_\ast(r, w, \beta) = 0`
for `r \ge R_\ast` and `\beta \ge 0`. -/
theorem staticF_eq_zero_of_ge {σ α Rstar : ℝ} {ρ : ℝ → ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hR : 0 < Rstar) (hρ_cont : ContinuousOn ρ (Set.Ici 0))
    (hρ_bd : ∀ r ∈ Set.Icc 0 Rstar, 0 ≤ ρ r ∧ ρ r ≤ etaThreshold α σ)
    (hρ_zero : ∀ r ≥ Rstar, ρ r = 0) (hcomp : compactnessRatio (massFunction ρ) Rstar < 1)
    {r : ℝ} (hr : Rstar ≤ r) (w : ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    staticF σ α Rstar ρ r w β = 0 := by
  rw [staticF_def, staticParticleEnergy_def]
  refine polytropicPhi_of_le_zero ?_ hσ
  have hM_nn : 0 ≤ massFunction ρ Rstar := massFunction_Rstar_nonneg hR hρ_bd
  have hR_pos : 0 < 1 - 2 * massFunction ρ Rstar / Rstar := by
    rw [← compactnessRatio_eq_div]; exact sub_pos.2 hcomp
  have hdiv_le : 2 * massFunction ρ Rstar / r ≤ 2 * massFunction ρ Rstar / Rstar :=
    div_le_div_of_nonneg_left (by positivity) hR hr
  have hsqrt_le : Real.sqrt (1 - 2 * massFunction ρ Rstar / Rstar) ≤
      Real.sqrt (1 - 2 * massFunction ρ Rstar / r) := Real.sqrt_le_sqrt (by linarith)
  have hC_exp : α ≤ staticConstC α Rstar ρ * Real.exp (staticMu σ α ρ r) := by
    rw [exp_staticMu_eq_sqrt_of_ge hR hρ_cont hρ_zero hcomp hr, staticConstC_def]
    calc α = (α / Real.sqrt (1 - 2 * massFunction ρ Rstar / Rstar)) *
            Real.sqrt (1 - 2 * massFunction ρ Rstar / Rstar) :=
          (div_mul_cancel₀ α (Real.sqrt_pos.2 hR_pos).ne').symm
      _ ≤ (α / Real.sqrt (1 - 2 * massFunction ρ Rstar / Rstar)) *
            Real.sqrt (1 - 2 * massFunction ρ Rstar / r) :=
          mul_le_mul_of_nonneg_left hsqrt_le (div_pos hα (Real.sqrt_pos.2 hR_pos)).le
  have hprod : α ≤ staticConstC α Rstar ρ *
      (Real.exp (staticMu σ α ρ r) * particleWeight r (w, β)) := by
    rw [← mul_assoc]
    exact hC_exp.trans (le_mul_of_one_le_right
      (mul_pos (staticConstC_pos hα hcomp) (Real.exp_pos _)).le (one_le_particleWeight hβ))
  linarith

/-- Almost-everywhere identification of the variational phase-fiber density with the polytropic
particle-energy ansatz `f_\ast(r, w, \beta) = \phi(\alpha - c_\ast E_\ast(r, w, \beta))` at every
positive radius `r > 0`. -/
theorem coeFn_staticDensityFiber_eq_staticF {σ α Rstar : ℝ} {ρ : ℝ → ℝ}
    (hα : 0 < α) (hσ : 0 < σ) (hR : 0 < Rstar) (hρ_cont : ContinuousOn ρ (Set.Ici 0))
    (hρ_bd : ∀ r ∈ Set.Icc 0 Rstar, 0 ≤ ρ r ∧ ρ r ≤ etaThreshold α σ)
    (hρ_zero : ∀ r ≥ Rstar, ρ r = 0)
    (hcomp : ∀ r ∈ Set.Icc 0 Rstar, compactnessRatio (massFunction ρ) r < 1)
    (hζ_ode : ∀ r ∈ Set.Ioo 0 Rstar, HasDerivAt (fun s ↦ polytropicZeta α σ (ρ s))
      ((massFunction ρ r / r ^ 2) * (1 - compactnessRatio (massFunction ρ) r)⁻¹ *
          polytropicZeta α σ (ρ r) -
        (casimirKappa σ)⁻¹ * (r * (1 - compactnessRatio (massFunction ρ) r)⁻¹ *
          polytropicG α σ (-polytropicZeta α σ (ρ r)))) r)
    {r : ℝ} (hr : 0 < r) :
    (staticDensityFiber σ α ρ r : ℝ × ℝ → ℝ) =ᵐ[phaseFiberMeasure]
      fun p ↦ staticF σ α Rstar ρ r p.1 p.2 := by
  rcases le_or_gt r Rstar with hle | hgt
  · have hae : (staticDensityFiber σ α ρ r : ℝ × ℝ → ℝ) =ᵐ[phaseFiberMeasure]
        chiStar σ α r (staticEpsTilde α σ ρ r) :=
      coeFn_variationalChi_eq_chiStar hα hσ hr (hρ_bd r ⟨hr.le, hle⟩)
    have hε := staticEpsTilde_eq_const_mul_exp_staticMu hα hσ hR hρ_cont hρ_bd hρ_zero hcomp
      hζ_ode ⟨hr.le, hle⟩
    filter_upwards [hae] with p hp
    rw [hp, chiStar_def, hε, staticF_def, staticParticleEnergy_def, mul_assoc]
  · rw [staticDensityFiber_eq_zero_of_ge hρ_zero hgt.le]
    filter_upwards [Lp.coeFn_zero ℝ (lpExp σ) phaseFiberMeasure,
      ae_snd_nonneg_phaseFiberMeasure] with p hp0 hp2
    rw [hp0, Pi.zero_apply,
      staticF_eq_zero_of_ge hα hσ hR hρ_cont hρ_bd hρ_zero (hcomp Rstar ⟨hR.le, le_rfl⟩)
        hgt.le p.1 hp2]

end MultiplierODEAndAnsatz

/-! ### Part 6: Tolman--Oppenheimer--Volkoff Equation and Fourth Einstein Equation -/

section TOVAndEinstein4

/-- Interior Tolman--Oppenheimer--Volkoff pressure balance
`p'_\ast(r) = -(\rho(r) + p_\ast(r)) \mu'_\ast(r)` for `r \in (0, R_\ast)`. -/
theorem hasDerivAt_staticPressure_tov {σ α Rstar : ℝ} {ρ : ℝ → ℝ}
    (hα : 0 < α) (hσ : 0 < σ) (hR : 0 < Rstar) (hρ_cont : ContinuousOn ρ (Set.Ici 0))
    (hρ_bd : ∀ r ∈ Set.Icc 0 Rstar, 0 ≤ ρ r ∧ ρ r ≤ etaThreshold α σ)
    (hρ_zero : ∀ r ≥ Rstar, ρ r = 0)
    (hcomp : ∀ r ∈ Set.Icc 0 Rstar, compactnessRatio (massFunction ρ) r < 1)
    (hζ_ode : ∀ r ∈ Set.Ioo 0 Rstar, HasDerivAt (fun s ↦ polytropicZeta α σ (ρ s))
      ((massFunction ρ r / r ^ 2) * (1 - compactnessRatio (massFunction ρ) r)⁻¹ *
          polytropicZeta α σ (ρ r) -
        (casimirKappa σ)⁻¹ * (r * (1 - compactnessRatio (massFunction ρ) r)⁻¹ *
          polytropicG α σ (-polytropicZeta α σ (ρ r)))) r)
    {r : ℝ} (hr : r ∈ Set.Ioo 0 Rstar) :
    HasDerivAt (staticPressure σ α ρ)
      (-(ρ r + staticPressure σ α ρ r) * deriv (staticMu σ α ρ) r) r := by
  have hG := isCutoffConvexProfile_polytropicG hα hσ
  have hd_mu := hasDerivAt_staticMu hα hσ hR hρ_cont hρ_bd hρ_zero hcomp hr.1
  have hd_eps : HasDerivAt (staticEpsTilde α σ ρ)
      (staticEpsTilde α σ ρ r * deriv (staticMu σ α ρ) r) r :=
    (hasDerivAt_staticEpsTilde hα hσ hρ_bd hρ_zero hcomp hζ_ode hr).congr_deriv
      (by rw [hd_mu.deriv]; ring)
  have hε_pos : 0 < staticEpsTilde α σ ρ r := staticEpsTilde_pos hα hσ hρ_bd hρ_zero hr.1.le
  have hd_G : HasDerivAt (polytropicG α σ) (deriv (polytropicG α σ) (staticEpsTilde α σ ρ r))
      (staticEpsTilde α σ ρ r) :=
    (hasDerivAt_polytropicG hα hσ hε_pos).differentiableAt.hasDerivAt
  have hG'_val : deriv (polytropicG α σ) (staticEpsTilde α σ ρ r) =
      -(4 * Real.pi * casimirKappa σ * ρ r) := by
    have hu : -(4 * Real.pi * casimirKappa σ * ρ r) ≤ 0 :=
      neg_nonpos.2 (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le)
        (casimirKappa_pos (by linarith)).le) (hρ_bd r ⟨hr.1.le, hr.2.le⟩).1)
    rw [staticEpsTilde_def, polytropicGDerivInv_def]
    exact deriv_cutoffDerivInv_eq hG hu
  have hd_quot := ((hd_G.comp r hd_eps).const_mul (4 * Real.pi / (σ + 1))).div hd_eps hε_pos.ne'
  have hev : staticPressure σ α ρ =ᶠ[𝓝 r]
      fun s ↦ (4 * Real.pi / (σ + 1)) * polytropicG α σ (staticEpsTilde α σ ρ s) /
        staticEpsTilde α σ ρ s := by
    filter_upwards [Ioi_mem_nhds hr.1] with s (hs : 0 < s)
    exact staticPressure_eq_polytropicG hα hσ hρ_bd hρ_zero hs.le
  refine (hd_quot.congr_of_eventuallyEq hev).congr_deriv ?_
  have hσ1_ne : σ + 1 ≠ 0 := by linarith
  dsimp only [Function.comp_apply]
  rw [staticPressure_eq_polytropicG hα hσ hρ_bd hρ_zero hr.1.le, hG'_val,
    four_pi_mul_casimirKappa σ]
  field_simp [hσ1_ne, Real.pi_ne_zero, hε_pos.ne']
  ring

/-- Exterior Tolman--Oppenheimer--Volkoff identity `p'_\ast(r) = 0 = -(\rho(r) + p_\ast(r))
\mu'_\ast(r)` for `r > R_\ast`. -/
theorem hasDerivAt_staticPressure_tov_of_gt {σ α Rstar : ℝ} {ρ : ℝ → ℝ}
    (hR : 0 < Rstar) (hρ_zero : ∀ r ≥ Rstar, ρ r = 0) {r : ℝ} (hr : Rstar < r) :
    HasDerivAt (staticPressure σ α ρ)
      (-(ρ r + staticPressure σ α ρ r) * deriv (staticMu σ α ρ) r) r := by
  have hval : -(ρ r + staticPressure σ α ρ r) * deriv (staticMu σ α ρ) r = 0 := by
    rw [hρ_zero r hr.le, staticPressure_eq_zero_of_ge hR hρ_zero hr.le]; ring
  rw [hval]
  refine (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hr] with s (hs : Rstar < s)
  exact staticPressure_eq_zero_of_ge hR hρ_zero hs.le

/-- Fourth static Einstein field equation
`e^{-2 \lambda_\ast} (\mu''_\ast + (\mu'_\ast - \lambda'_\ast)(\mu'_\ast + 1 / r)) = 8 \pi p_T`
on `(0, R_\ast) \cup (R_\ast, \infty)`. -/
theorem static_einsteinField4 {σ α Rstar : ℝ} {ρ : ℝ → ℝ}
    (hα : 0 < α) (hσ : 0 < σ) (hR : 0 < Rstar) (hρ_cont : ContinuousOn ρ (Set.Ici 0))
    (hρ_bd : ∀ r ∈ Set.Icc 0 Rstar, 0 ≤ ρ r ∧ ρ r ≤ etaThreshold α σ)
    (hρ_zero : ∀ r ≥ Rstar, ρ r = 0)
    (hcomp : ∀ r ∈ Set.Icc 0 Rstar, compactnessRatio (massFunction ρ) r < 1)
    (hζ_ode : ∀ r ∈ Set.Ioo 0 Rstar, HasDerivAt (fun s ↦ polytropicZeta α σ (ρ s))
      ((massFunction ρ r / r ^ 2) * (1 - compactnessRatio (massFunction ρ) r)⁻¹ *
          polytropicZeta α σ (ρ r) -
        (casimirKappa σ)⁻¹ * (r * (1 - compactnessRatio (massFunction ρ) r)⁻¹ *
          polytropicG α σ (-polytropicZeta α σ (ρ r)))) r)
    {r : ℝ} (hr : r ∈ Set.Ioo 0 Rstar ∪ Set.Ioi Rstar) :
    Real.exp (-2 * staticLambda ρ r) *
        (deriv (deriv (staticMu σ α ρ)) r +
          (deriv (staticMu σ α ρ) r - deriv (staticLambda ρ) r) *
            (deriv (staticMu σ α ρ) r + 1 / r)) =
      8 * Real.pi * tangentialPressure r (staticDensityFiber σ α ρ r) := by
  have hr_pos : 0 < r := hr.elim (fun h ↦ h.1) (fun h ↦ hR.trans h)
  have hcomp_r : compactnessRatio (massFunction ρ) r < 1 :=
    compactnessRatio_lt_one_Ici hR hρ_cont hρ_zero hcomp hr_pos.le
  have hd_m := hasDerivAt_massFunction hρ_cont hr_pos
  have hd_lam := hasDerivAt_staticLambda hR hρ_cont hρ_zero hcomp hr_pos
  have hd_mu := hasDerivAt_staticMu hα hσ hR hρ_cont hρ_bd hρ_zero hcomp hr_pos
  have hd_p : HasDerivAt (staticPressure σ α ρ)
      (-(ρ r + staticPressure σ α ρ r) * deriv (staticMu σ α ρ) r) r :=
    hr.elim
      (fun h ↦ hasDerivAt_staticPressure_tov hα hσ hR hρ_cont hρ_bd hρ_zero hcomp hζ_ode h)
      (fun h ↦ hasDerivAt_staticPressure_tov_of_gt hR hρ_zero h)
  have hd_exp2lam : HasDerivAt (fun s ↦ Real.exp (2 * staticLambda ρ s))
      (Real.exp (2 * staticLambda ρ r) * (2 * deriv (staticLambda ρ) r)) r := by
    have h := (hd_lam.const_mul 2).exp; rwa [← hd_lam.deriv] at h
  have hd_m_div : HasDerivAt (fun s ↦ massFunction ρ s / s ^ 2)
      ((4 * Real.pi * r ^ 2 * ρ r * r ^ 2 - massFunction ρ r * (2 * r)) / (r ^ 2) ^ 2) r := by
    have hpow : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * r) r := by
      simpa using (hasDerivAt_pow 2 r).congr_deriv (by ring : (2 : ℝ) * r ^ (2 - 1) = 2 * r)
    exact hd_m.div hpow (pow_ne_zero 2 hr_pos.ne')
  have hd_rp : HasDerivAt (fun s ↦ 4 * Real.pi * s * staticPressure σ α ρ s)
      (4 * Real.pi * staticPressure σ α ρ r +
        4 * Real.pi * r * (-(ρ r + staticPressure σ α ρ r) * deriv (staticMu σ α ρ) r)) r := by
    have hlin : HasDerivAt (fun s : ℝ ↦ 4 * Real.pi * s) (4 * Real.pi) r := by
      simpa only [mul_one] using (hasDerivAt_id' r).const_mul (4 * Real.pi)
    exact (hlin.mul hd_p).congr_deriv (by ring)
  have hd_mu' : HasDerivAt (deriv (staticMu σ α ρ))
      (Real.exp (2 * staticLambda ρ r) * (2 * deriv (staticLambda ρ) r) *
          (massFunction ρ r / r ^ 2 + 4 * Real.pi * r * staticPressure σ α ρ r) +
        Real.exp (2 * staticLambda ρ r) *
          ((4 * Real.pi * r ^ 2 * ρ r * r ^ 2 - massFunction ρ r * (2 * r)) / (r ^ 2) ^ 2 +
            (4 * Real.pi * staticPressure σ α ρ r +
              4 * Real.pi * r *
                (-(ρ r + staticPressure σ α ρ r) * deriv (staticMu σ α ρ) r)))) r := by
    refine (hd_exp2lam.mul (hd_m_div.add hd_rp)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hr_pos] with s (hs : 0 < s)
    exact (hasDerivAt_staticMu hα hσ hR hρ_cont hρ_bd hρ_zero hcomp hs).deriv
  have hlam' : deriv (staticLambda ρ) r =
      Real.exp (2 * staticLambda ρ r) * (4 * Real.pi * r * ρ r - massFunction ρ r / r ^ 2) := by
    rw [hd_lam.deriv, staticLambda_def, exp_two_mul_metricLambda hcomp_r, div_eq_mul_inv, mul_comm]
  have hmu' : deriv (staticMu σ α ρ) r =
      Real.exp (2 * staticLambda ρ r) *
        (massFunction ρ r / r ^ 2 + 4 * Real.pi * r * staticPressure σ α ρ r) := hd_mu.deriv
  have hexp_cancel : Real.exp (-2 * staticLambda ρ r) * Real.exp (2 * staticLambda ρ r) = 1 := by
    rw [← Real.exp_add, show -2 * staticLambda ρ r + 2 * staticLambda ρ r = 0 by ring,
      Real.exp_zero]
  rw [tangentialPressure_staticDensityFiber_eq hα hσ hρ_bd hρ_zero hr_pos, hd_mu'.deriv]
  set E : ℝ := Real.exp (2 * staticLambda ρ r)
  set m : ℝ := massFunction ρ r
  set p : ℝ := staticPressure σ α ρ r
  have hsum : deriv (staticMu σ α ρ) r + deriv (staticLambda ρ) r =
      E * (4 * Real.pi * r * (ρ r + p)) := by rw [hmu', hlam']; ring
  have hdiff : deriv (staticMu σ α ρ) r - deriv (staticLambda ρ) r =
      E * (2 * m / r ^ 2 + 4 * Real.pi * r * (p - ρ r)) := by rw [hmu', hlam']; ring
  have hcomb :
      E * (2 * deriv (staticLambda ρ) r) * (m / r ^ 2 + 4 * Real.pi * r * p) +
        (deriv (staticMu σ α ρ) r - deriv (staticLambda ρ) r) *
          (deriv (staticMu σ α ρ) r + 1 / r) =
      deriv (staticMu σ α ρ) r * (deriv (staticMu σ α ρ) r + deriv (staticLambda ρ) r) +
        (deriv (staticMu σ α ρ) r - deriv (staticLambda ρ) r) / r := by
    have h1 : E * (2 * deriv (staticLambda ρ) r) * (m / r ^ 2 + 4 * Real.pi * r * p) =
        2 * deriv (staticLambda ρ) r * deriv (staticMu σ α ρ) r := by rw [hmu']; ring
    rw [h1]; ring
  have hinner :
      E * (2 * deriv (staticLambda ρ) r) * (m / r ^ 2 + 4 * Real.pi * r * p) +
        E * ((4 * Real.pi * r ^ 2 * ρ r * r ^ 2 - m * (2 * r)) / (r ^ 2) ^ 2 +
          (4 * Real.pi * p + 4 * Real.pi * r * (-(ρ r + p) * deriv (staticMu σ α ρ) r))) +
        (deriv (staticMu σ α ρ) r - deriv (staticLambda ρ) r) *
          (deriv (staticMu σ α ρ) r + 1 / r) = E * (8 * Real.pi * p) := by
    have hrearr :
        E * (2 * deriv (staticLambda ρ) r) * (m / r ^ 2 + 4 * Real.pi * r * p) +
          E * ((4 * Real.pi * r ^ 2 * ρ r * r ^ 2 - m * (2 * r)) / (r ^ 2) ^ 2 +
            (4 * Real.pi * p + 4 * Real.pi * r * (-(ρ r + p) * deriv (staticMu σ α ρ) r))) +
          (deriv (staticMu σ α ρ) r - deriv (staticLambda ρ) r) *
            (deriv (staticMu σ α ρ) r + 1 / r) =
        (E * (2 * deriv (staticLambda ρ) r) * (m / r ^ 2 + 4 * Real.pi * r * p) +
          (deriv (staticMu σ α ρ) r - deriv (staticLambda ρ) r) *
            (deriv (staticMu σ α ρ) r + 1 / r)) +
          E * ((4 * Real.pi * r ^ 2 * ρ r * r ^ 2 - m * (2 * r)) / (r ^ 2) ^ 2 +
            (4 * Real.pi * p +
              4 * Real.pi * r * (-(ρ r + p) * deriv (staticMu σ α ρ) r))) := by ring
    rw [hrearr, hcomb, hsum, hdiff]; field_simp [hr_pos.ne']; ring
  rw [hinner, ← mul_assoc, hexp_cancel, one_mul]

end TOVAndEinstein4

/-! ### Part 7: Stationary Vlasov Equation and Characteristic Conservation -/

section StationaryVlasov

private lemma hasDerivAt_staticParticleEnergy_r {σ α Rstar r w β : ℝ} {ρ : ℝ → ℝ}
    (hα : 0 < α) (hσ : 0 < σ) (hR : 0 < Rstar) (hρ_cont : ContinuousOn ρ (Set.Ici 0))
    (hρ_bd : ∀ s ∈ Set.Icc 0 Rstar, 0 ≤ ρ s ∧ ρ s ≤ etaThreshold α σ)
    (hρ_zero : ∀ s ≥ Rstar, ρ s = 0)
    (hcomp : ∀ s ∈ Set.Icc 0 Rstar, compactnessRatio (massFunction ρ) s < 1)
    (hr : 0 < r) (hβ : 0 ≤ β) :
    HasDerivAt (fun r' ↦ staticParticleEnergy σ α ρ r' w β)
      (Real.exp (staticMu σ α ρ r) *
        (deriv (staticMu σ α ρ) r * particleWeight r (w, β) -
          β / (r ^ 3 * particleWeight r (w, β)))) r := by
  have hd_mu := hasDerivAt_staticMu hα hσ hR hρ_cont hρ_bd hρ_zero hcomp hr
  have hd_exp : HasDerivAt (fun r' ↦ Real.exp (staticMu σ α ρ r'))
      (Real.exp (staticMu σ α ρ r) * deriv (staticMu σ α ρ) r) r := by
    have h := hd_mu.exp; rwa [← hd_mu.deriv] at h
  have hω_pos : 0 < particleWeight r (w, β) :=
    zero_lt_one.trans_le (one_le_particleWeight (r := r) hβ)
  have hbase_pos : 0 < 1 + w ^ 2 + β / r ^ 2 := by positivity
  have hd_r2 : HasDerivAt (fun r' : ℝ ↦ r' ^ 2) (2 * r) r := by
    simpa using (hasDerivAt_pow 2 r).congr_deriv (by ring : (2 : ℝ) * r ^ (2 - 1) = 2 * r)
  have hd_div : HasDerivAt (fun r' : ℝ ↦ β / r' ^ 2) (-(2 * β / r ^ 3)) r :=
    ((hasDerivAt_const r β).div hd_r2 (pow_ne_zero 2 hr.ne')).congr_deriv
      (by field_simp [hr.ne']; ring)
  have hd_arg : HasDerivAt (fun r' : ℝ ↦ 1 + w ^ 2 + β / r' ^ 2) (-(2 * β / r ^ 3)) r := by
    simpa only [zero_add] using hd_div.const_add (1 + w ^ 2)
  have hd_ω : HasDerivAt (fun r' : ℝ ↦ particleWeight r' (w, β))
      (-(β / (r ^ 3 * particleWeight r (w, β)))) r := by
    have hsqrt := (hd_arg.sqrt hbase_pos.ne').congr_of_eventuallyEq
      (Eventually.of_forall fun r' ↦ particleWeight_def r' (w, β))
    refine hsqrt.congr_deriv ?_
    rw [← particleWeight_def r (w, β)]; field_simp [hr.ne', hω_pos.ne']
  exact (hd_exp.mul hd_ω).congr_deriv (by ring)

private lemma hasDerivAt_staticParticleEnergy_w (σ α : ℝ) (ρ : ℝ → ℝ) (r w : ℝ)
    {β : ℝ} (hβ : 0 ≤ β) :
    HasDerivAt (fun w' ↦ staticParticleEnergy σ α ρ r w' β)
      (Real.exp (staticMu σ α ρ r) * (w / particleWeight r (w, β))) w := by
  have hω_pos : 0 < particleWeight r (w, β) :=
    zero_lt_one.trans_le (one_le_particleWeight (r := r) hβ)
  have hbase_pos : 0 < 1 + w ^ 2 + β / r ^ 2 :=
    lt_of_lt_of_le zero_lt_one (by linarith [sq_nonneg w, div_nonneg hβ (sq_nonneg r)])
  have hd_w2 : HasDerivAt (fun w' : ℝ ↦ w' ^ 2) (2 * w) w := by
    simpa using (hasDerivAt_pow 2 w).congr_deriv (by ring : (2 : ℝ) * w ^ (2 - 1) = 2 * w)
  have hd_arg : HasDerivAt (fun w' : ℝ ↦ 1 + w' ^ 2 + β / r ^ 2) (2 * w) w := by
    simpa only [zero_add, add_zero] using (hd_w2.const_add 1).add_const (β / r ^ 2)
  have hd_ω : HasDerivAt (fun w' : ℝ ↦ particleWeight r (w', β))
      (w / particleWeight r (w, β)) w := by
    have hsqrt := (hd_arg.sqrt hbase_pos.ne').congr_of_eventuallyEq
      (Eventually.of_forall fun w' ↦ particleWeight_def r (w', β))
    refine hsqrt.congr_deriv ?_
    rw [← particleWeight_def r (w, β)]; field_simp [hω_pos.ne']
  exact hd_ω.const_mul (Real.exp (staticMu σ α ρ r))

/-- Conservation of particle energy `E_\ast(r(t), w(t), \beta)` along any solution `(r, w)` of
the static Vlasov characteristic system at `t` with `r(t) > 0` and `\beta \ge 0`. -/
theorem hasDerivAt_staticParticleEnergy_along_characteristic
    {α σ Rstar β t : ℝ} {ρ r w : ℝ → ℝ} (hα : 0 < α) (hσ : 0 < σ) (hR : 0 < Rstar)
    (hρ_cont : ContinuousOn ρ (Set.Ici 0))
    (hρ_bd : ∀ s ∈ Set.Icc 0 Rstar, 0 ≤ ρ s ∧ ρ s ≤ etaThreshold α σ)
    (hρ_zero : ∀ s ≥ Rstar, ρ s = 0)
    (hcomp : ∀ s ∈ Set.Icc 0 Rstar, compactnessRatio (massFunction ρ) s < 1)
    (hr_pos : 0 < r t) (hβ : 0 ≤ β)
    (hr_ode : HasDerivAt r (Real.exp (staticMu σ α ρ (r t) - staticLambda ρ (r t)) *
      (w t / particleWeight (r t) (w t, β))) t)
    (hw_ode : HasDerivAt w (-(Real.exp (staticMu σ α ρ (r t) - staticLambda ρ (r t)) *
      (deriv (staticMu σ α ρ) (r t) * particleWeight (r t) (w t, β) -
        β / (r t ^ 3 * particleWeight (r t) (w t, β))))) t) :
    HasDerivAt (fun s ↦ staticParticleEnergy σ α ρ (r s) (w s) β) 0 t := by
  set r' : ℝ := Real.exp (staticMu σ α ρ (r t) - staticLambda ρ (r t)) *
    (w t / particleWeight (r t) (w t, β))
  set w' : ℝ := -(Real.exp (staticMu σ α ρ (r t) - staticLambda ρ (r t)) *
    (deriv (staticMu σ α ρ) (r t) * particleWeight (r t) (w t, β) -
      β / (r t ^ 3 * particleWeight (r t) (w t, β))))
  have hd_mu := hasDerivAt_staticMu hα hσ hR hρ_cont hρ_bd hρ_zero hcomp hr_pos
  have hd_exp_mu : HasDerivAt (fun s ↦ Real.exp (staticMu σ α ρ (r s)))
      (Real.exp (staticMu σ α ρ (r t)) * (deriv (staticMu σ α ρ) (r t) * r')) t := by
    have h := (hd_mu.comp t hr_ode).exp
    rw [← hd_mu.deriv] at h; exact h.congr_deriv (by dsimp only [Function.comp_apply])
  have hω_pos : 0 < particleWeight (r t) (w t, β) :=
    zero_lt_one.trans_le (one_le_particleWeight (r := r t) hβ)
  have hbase_pos : 0 < 1 + w t ^ 2 + β / r t ^ 2 := by positivity
  have hd_w2 : HasDerivAt (fun s ↦ w s ^ 2) (2 * w t * w') t :=
    ((hasDerivAt_pow 2 (w t)).comp t hw_ode).congr_deriv (by ring)
  have hd_r2 : HasDerivAt (fun s ↦ r s ^ 2) (2 * r t * r') t :=
    ((hasDerivAt_pow 2 (r t)).comp t hr_ode).congr_deriv (by ring)
  have hd_div : HasDerivAt (fun s ↦ β / r s ^ 2) (-(2 * β * r' / r t ^ 3)) t :=
    ((hasDerivAt_const t β).div hd_r2 (pow_ne_zero 2 hr_pos.ne')).congr_deriv
      (by field_simp [hr_pos.ne']; ring)
  have hd_arg : HasDerivAt (fun s ↦ 1 + w s ^ 2 + β / r s ^ 2)
      (2 * w t * w' - 2 * β * r' / r t ^ 3) t := by
    simpa only [zero_add, sub_eq_add_neg] using (hd_w2.const_add 1).fun_add hd_div
  have hd_ω : HasDerivAt (fun s ↦ particleWeight (r s) (w s, β))
      ((w t * w' - β * r' / r t ^ 3) / particleWeight (r t) (w t, β)) t := by
    have hsqrt := (hd_arg.sqrt hbase_pos.ne').congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ particleWeight_def (r s) (w s, β))
    refine hsqrt.congr_deriv ?_
    rw [← particleWeight_def (r t) (w t, β)]; field_simp [hr_pos.ne', hω_pos.ne']
  refine (hd_exp_mu.mul hd_ω).congr_deriv ?_
  dsimp only [r', w']; field_simp [hr_pos.ne', hω_pos.ne']; ring

/-- Constancy of `staticF` along any static Vlasov characteristic `(r, w)` on a convex time
interval `I` with `r > 0`, valid for every polytropic exponent `\sigma > 0`. -/
theorem staticF_const_along_characteristic
    {α σ Rstar β : ℝ} {ρ r w : ℝ → ℝ} {I : Set ℝ}
    (hα : 0 < α) (hσ : 0 < σ) (hR : 0 < Rstar) (hρ_cont : ContinuousOn ρ (Set.Ici 0))
    (hρ_bd : ∀ s ∈ Set.Icc 0 Rstar, 0 ≤ ρ s ∧ ρ s ≤ etaThreshold α σ)
    (hρ_zero : ∀ s ≥ Rstar, ρ s = 0)
    (hcomp : ∀ s ∈ Set.Icc 0 Rstar, compactnessRatio (massFunction ρ) s < 1)
    (hI : Convex ℝ I) (hr_pos : ∀ t ∈ I, 0 < r t) (hβ : 0 ≤ β)
    (hr_ode : ∀ t ∈ I, HasDerivAt r (Real.exp (staticMu σ α ρ (r t) - staticLambda ρ (r t)) *
      (w t / particleWeight (r t) (w t, β))) t)
    (hw_ode : ∀ t ∈ I, HasDerivAt w (-(Real.exp (staticMu σ α ρ (r t) - staticLambda ρ (r t)) *
      (deriv (staticMu σ α ρ) (r t) * particleWeight (r t) (w t, β) -
        β / (r t ^ 3 * particleWeight (r t) (w t, β))))) t) :
    ∀ t₁ ∈ I, ∀ t₂ ∈ I,
      staticF σ α Rstar ρ (r t₁) (w t₁) β = staticF σ α Rstar ρ (r t₂) (w t₂) β := by
  let E : ℝ → ℝ := fun s ↦ staticParticleEnergy σ α ρ (r s) (w s) β
  have hE_deriv : ∀ t ∈ I, HasDerivAt E 0 t := fun t ht ↦
    hasDerivAt_staticParticleEnergy_along_characteristic hα hσ hR hρ_cont hρ_bd hρ_zero hcomp
      (hr_pos t ht) hβ (hr_ode t ht) (hw_ode t ht)
  have hE_eq : ∀ t₁ ∈ I, ∀ t₂ ∈ I,
      staticParticleEnergy σ α ρ (r t₁) (w t₁) β =
        staticParticleEnergy σ α ρ (r t₂) (w t₂) β := by
    intro t₁ ht₁ t₂ ht₂
    rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
    · have hsub : Set.Icc t₁ t₂ ⊆ I := hI.ordConnected.out ht₁ ht₂
      obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope E (fun _ ↦ 0) hlt
        (fun s hs ↦ (hE_deriv s (hsub hs)).continuousAt.continuousWithinAt)
        (fun s hs ↦ hE_deriv s (hsub ⟨hs.1.le, hs.2.le⟩))
      have h := (eq_div_iff (sub_ne_zero.2 hlt.ne')).1 hslope; linarith
    · rfl
    · have hsub : Set.Icc t₂ t₁ ⊆ I := hI.ordConnected.out ht₂ ht₁
      obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope E (fun _ ↦ 0) hgt
        (fun s hs ↦ (hE_deriv s (hsub hs)).continuousAt.continuousWithinAt)
        (fun s hs ↦ hE_deriv s (hsub ⟨hs.1.le, hs.2.le⟩))
      have h := (eq_div_iff (sub_ne_zero.2 hgt.ne')).1 hslope; linarith
  intro t₁ ht₁ t₂ ht₂
  rw [staticF_def, staticF_def, hE_eq t₁ ht₁ t₂ ht₂]

private lemma static_vlasov_pde_of_hasDerivAt_polytropicPhi
    {σ α Rstar r w β φ' : ℝ} {ρ : ℝ → ℝ} (hα : 0 < α) (hσ : 0 < σ) (hR : 0 < Rstar)
    (hρ_cont : ContinuousOn ρ (Set.Ici 0))
    (hρ_bd : ∀ s ∈ Set.Icc 0 Rstar, 0 ≤ ρ s ∧ ρ s ≤ etaThreshold α σ)
    (hρ_zero : ∀ s ≥ Rstar, ρ s = 0)
    (hcomp : ∀ s ∈ Set.Icc 0 Rstar, compactnessRatio (massFunction ρ) s < 1)
    (hr : 0 < r) (hβ : 0 ≤ β)
    (hφ : HasDerivAt (polytropicPhi σ) φ'
      (α - staticConstC α Rstar ρ * staticParticleEnergy σ α ρ r w β)) :
    Real.exp (staticMu σ α ρ r - staticLambda ρ r) * (w / particleWeight r (w, β)) *
        deriv (fun r' ↦ staticF σ α Rstar ρ r' w β) r -
      Real.exp (staticMu σ α ρ r - staticLambda ρ r) *
        (deriv (staticMu σ α ρ) r * particleWeight r (w, β) -
          β / (r ^ 3 * particleWeight r (w, β))) *
        deriv (fun w' ↦ staticF σ α Rstar ρ r w' β) w = 0 := by
  have hd_Er := hasDerivAt_staticParticleEnergy_r (w := w) hα hσ hR hρ_cont hρ_bd hρ_zero hcomp
    hr hβ
  have hd_Ew := hasDerivAt_staticParticleEnergy_w σ α ρ r w hβ
  have hd_argr : HasDerivAt
      (fun r' ↦ α - staticConstC α Rstar ρ * staticParticleEnergy σ α ρ r' w β)
      (-(staticConstC α Rstar ρ * (Real.exp (staticMu σ α ρ r) *
        (deriv (staticMu σ α ρ) r * particleWeight r (w, β) -
          β / (r ^ 3 * particleWeight r (w, β)))))) r := by
    simpa only [zero_sub] using (hd_Er.const_mul (staticConstC α Rstar ρ)).const_sub α
  have hd_argw : HasDerivAt
      (fun w' ↦ α - staticConstC α Rstar ρ * staticParticleEnergy σ α ρ r w' β)
      (-(staticConstC α Rstar ρ *
        (Real.exp (staticMu σ α ρ r) * (w / particleWeight r (w, β))))) w := by
    simpa only [zero_sub] using (hd_Ew.const_mul (staticConstC α Rstar ρ)).const_sub α
  have hd_fr : deriv (fun r' ↦ staticF σ α Rstar ρ r' w β) r =
      φ' * (-(staticConstC α Rstar ρ * (Real.exp (staticMu σ α ρ r) *
        (deriv (staticMu σ α ρ) r * particleWeight r (w, β) -
          β / (r ^ 3 * particleWeight r (w, β)))))) := (hφ.comp r hd_argr).deriv
  have hd_fw : deriv (fun w' ↦ staticF σ α Rstar ρ r w' β) w =
      φ' * (-(staticConstC α Rstar ρ *
        (Real.exp (staticMu σ α ρ r) * (w / particleWeight r (w, β))))) :=
    (hφ.comp w hd_argw).deriv
  rw [hd_fr, hd_fw]
  ring

/-- Classical stationary spherically symmetric Vlasov PDE for `staticF` at every point
`(r, w, \beta)` with `r > 0`, `\beta \ge 0` away from the energy cutoff
`\alpha = c_\ast E_\ast`, valid for all `\sigma > 0`. -/
theorem static_vlasov_pde_of_ne {σ α Rstar r w β : ℝ} {ρ : ℝ → ℝ}
    (hα : 0 < α) (hσ : 0 < σ) (hR : 0 < Rstar) (hρ_cont : ContinuousOn ρ (Set.Ici 0))
    (hρ_bd : ∀ s ∈ Set.Icc 0 Rstar, 0 ≤ ρ s ∧ ρ s ≤ etaThreshold α σ)
    (hρ_zero : ∀ s ≥ Rstar, ρ s = 0)
    (hcomp : ∀ s ∈ Set.Icc 0 Rstar, compactnessRatio (massFunction ρ) s < 1)
    (hr : 0 < r) (hβ : 0 ≤ β)
    (hne : α - staticConstC α Rstar ρ * staticParticleEnergy σ α ρ r w β ≠ 0) :
    Real.exp (staticMu σ α ρ r - staticLambda ρ r) * (w / particleWeight r (w, β)) *
        deriv (fun r' ↦ staticF σ α Rstar ρ r' w β) r -
      Real.exp (staticMu σ α ρ r - staticLambda ρ r) *
        (deriv (staticMu σ α ρ) r * particleWeight r (w, β) -
          β / (r ^ 3 * particleWeight r (w, β))) *
        deriv (fun w' ↦ staticF σ α Rstar ρ r w' β) w = 0 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact static_vlasov_pde_of_hasDerivAt_polytropicPhi hα hσ hR hρ_cont hρ_bd hρ_zero hcomp
      hr hβ (hasDerivAt_polytropicPhi_of_neg hlt hσ)
  · exact static_vlasov_pde_of_hasDerivAt_polytropicPhi hα hσ hR hρ_cont hρ_bd hρ_zero hcomp
      hr hβ (hasDerivAt_polytropicPhi_of_pos hgt)

/-- Everywhere classical stationary spherically symmetric Vlasov PDE for `staticF` when
`\sigma > 1`, holding at every `r > 0`, `w \in \mathbb{R}`, and `\beta \ge 0` including across
the cutoff. -/
theorem static_vlasov_pde_of_one_lt {σ α Rstar r w β : ℝ} {ρ : ℝ → ℝ}
    (hα : 0 < α) (hσ : 1 < σ) (hR : 0 < Rstar) (hρ_cont : ContinuousOn ρ (Set.Ici 0))
    (hρ_bd : ∀ s ∈ Set.Icc 0 Rstar, 0 ≤ ρ s ∧ ρ s ≤ etaThreshold α σ)
    (hρ_zero : ∀ s ≥ Rstar, ρ s = 0)
    (hcomp : ∀ s ∈ Set.Icc 0 Rstar, compactnessRatio (massFunction ρ) s < 1)
    (hr : 0 < r) (hβ : 0 ≤ β) :
    Real.exp (staticMu σ α ρ r - staticLambda ρ r) * (w / particleWeight r (w, β)) *
        deriv (fun r' ↦ staticF σ α Rstar ρ r' w β) r -
      Real.exp (staticMu σ α ρ r - staticLambda ρ r) *
        (deriv (staticMu σ α ρ) r * particleWeight r (w, β) -
          β / (r ^ 3 * particleWeight r (w, β))) *
        deriv (fun w' ↦ staticF σ α Rstar ρ r w' β) w = 0 :=
  static_vlasov_pde_of_hasDerivAt_polytropicPhi hα (by linarith) hR hρ_cont hρ_bd hρ_zero hcomp
    hr hβ (hasDerivAt_polytropicPhi_of_one_lt hσ _)

end StationaryVlasov

end Papers.arxiv_2202_01835
