module

/- Source paper attribution (adapted work):
Filippo Dell'Oro and Vittorino Pata, "A hierarchy of heat conduction laws",
arXiv:2207.01428 (2022-07-04), https://arxiv.org/abs/2207.01428.
Copyright © 2022 Filippo Dell'Oro and Vittorino Pata.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the authors or licensor is implied. See README.md. -/

public import Papers.arxiv_2207_01428.Foundations

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import TauCeti.Analysis.Calculus.Gradient
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace

/-!
# Memory Relaxations and Phase-Lag Models (Sections 1 and 2)

Formalizes Sections 1 and 2 of Dell'Oro and Pata, *A hierarchy of heat conduction laws*
(`arXiv:2207.01428v1`, `main.tex`, lines 72–416), deriving the
parabolic, hyperbolic, and integro-differential evolution equations from energy balance
(`HeatConduction.EnergyBalanceOn`) and constitutive heat-flux relaxations.

## Main declarations

* **Section 1 — Phase-lag models**:
  `Papers.arxiv_2207_01428.HeatConduction.DualPhaseLagLawOn`,
  `Papers.arxiv_2207_01428.HeatConduction.dualPhaseLagLawOn_iff`,
  `Papers.arxiv_2207_01428.HeatConduction.ThreePhaseLagLawOn`,
  `Papers.arxiv_2207_01428.HeatConduction.threePhaseLagLawOn_iff`.
* **Section 2.1 — Classical Fourier law**:
  `Papers.arxiv_2207_01428.HeatConduction.FourierLawOn`,
  `Papers.arxiv_2207_01428.HeatConduction.fourierLawOn_iff`,
  `Papers.arxiv_2207_01428.HeatConduction.HeatEqFourierOn`,
  `Papers.arxiv_2207_01428.HeatConduction.heatEqFourierOn_iff`,
  `Papers.arxiv_2207_01428.HeatConduction.heatEqFourierOn_of_fourierLawOn`.
* **Section 2.2 — Maxwell–Cattaneo law**:
  `Papers.arxiv_2207_01428.HeatConduction.MaxwellCattaneoLawOn`,
  `Papers.arxiv_2207_01428.HeatConduction.maxwellCattaneoLawOn_iff`,
  `Papers.arxiv_2207_01428.HeatConduction.WeaklyDampedWaveEqMCTOn`,
  `Papers.arxiv_2207_01428.HeatConduction.weaklyDampedWaveEqMCTOn_iff`,
  `Papers.arxiv_2207_01428.HeatConduction.weaklyDampedWaveEqMCTOn_of_maxwellCattaneoLawOn`.
* **Section 2.3 — Gurtin–Pipkin and Coleman–Gurtin laws**:
  `Papers.arxiv_2207_01428.HeatConduction.GurtinPipkinColemanGurtinLawOn`,
  `Papers.arxiv_2207_01428.HeatConduction.gurtinPipkinColemanGurtinLawOn_iff`,
  `Papers.arxiv_2207_01428.HeatConduction.erratum_gpcg_counterexample`,
  `Papers.arxiv_2207_01428.HeatConduction.GurtinPipkinColemanGurtinEqOn`,
  `Papers.arxiv_2207_01428.HeatConduction.gurtinPipkinColemanGurtinEqOn_iff`,
  `Papers.arxiv_2207_01428.HeatConduction.gurtinPipkinColemanGurtinEqOn_of_law`,
  `HeatConduction.integral_Ioi_laplacian_eq_Ioc_of_vanishing_past`,
  `HeatConduction.gurtinPipkinColemanGurtinEqOn_volterra_of_vanishing_past`.
* **Section 2.4 — Exponential kernel relaxation**:
  `Papers.arxiv_2207_01428.HeatConduction.ExponentialRelaxedFourierLawOn`,
  `Papers.arxiv_2207_01428.HeatConduction.exponentialRelaxedFourierLawOn_iff`,
  `Papers.arxiv_2207_01428.HeatConduction.WeaklyStronglyDampedWaveEqOn`,
  `Papers.arxiv_2207_01428.HeatConduction.weaklyStronglyDampedWaveEqOn_iff`,
  `HeatConduction.exponentialRelaxedFourierLawOn_of_expMemoryKernel`,
  `HeatConduction.weaklyStronglyDampedWaveEqOn_of_exponentialRelaxedFourierLawOn`,
  `Papers.arxiv_2207_01428.HeatConduction.exponentialRelaxedFourierLawOn_zero_omega_iff`,
  `Papers.arxiv_2207_01428.HeatConduction.weaklyStronglyDampedWaveEqOn_zero_omega_iff`,
  `Papers.arxiv_2207_01428.HeatConduction.exponentialRelaxedFourierLawOn_zero_eps_iff`,
  `Papers.arxiv_2207_01428.HeatConduction.weaklyStronglyDampedWaveEqOn_zero_eps_iff`,
  `Papers.arxiv_2207_01428.HeatConduction.omega_one_exponential_decay`.
* **Section 2.5 — Green–Naghdi type III heat conduction**:
  `Papers.arxiv_2207_01428.HeatConduction.GreenNaghdiTypeIIILawOn`,
  `Papers.arxiv_2207_01428.HeatConduction.greenNaghdiTypeIIILawOn_iff`,
  `Papers.arxiv_2207_01428.HeatConduction.StronglyDampedWaveEqGNOn`,
  `Papers.arxiv_2207_01428.HeatConduction.stronglyDampedWaveEqGNOn_iff`,
  `Papers.arxiv_2207_01428.HeatConduction.stronglyDampedWaveEqGNOn_of_greenNaghdiTypeIIILawOn`,
  `Papers.arxiv_2207_01428.HeatConduction.greenNaghdiTypeIIILawOn_zero_kappa1_iff`.

## Source correspondence

* Section 1 (`\eqref{UNO}`, `\eqref{DUE}`): `DualPhaseLagLawOn`, `ThreePhaseLagLawOn`.
* Section 2.1 (`\eqref{Fourier}`, `\eqref{FourierE}`): `FourierLawOn`, `HeatEqFourierOn`,
  `heatEqFourierOn_of_fourierLawOn`.
* Section 2.2 (`\eqref{MC}`, `\eqref{WDWE}`): `MaxwellCattaneoLawOn`, `WeaklyDampedWaveEqMCTOn`,
  `weaklyDampedWaveEqMCTOn_of_maxwellCattaneoLawOn`.
* Section 2.3 (`\eqref{GPCG}`, `\eqref{GPCGE}`, Remark 2.1):
  `GurtinPipkinColemanGurtinLawOn`, `erratum_gpcg_counterexample`,
  `GurtinPipkinColemanGurtinEqOn`, `gurtinPipkinColemanGurtinEqOn_of_law`,
  `gurtinPipkinColemanGurtinEqOn_volterra_of_vanishing_past`.
* Section 2.4 (`\eqref{MC2}`, `\eqref{WSDWE}`, Remark ):
  `ExponentialRelaxedFourierLawOn`, `WeaklyStronglyDampedWaveEqOn`,
  `exponentialRelaxedFourierLawOn_of_expMemoryKernel`,
  `weaklyStronglyDampedWaveEqOn_of_exponentialRelaxedFourierLawOn`,
  `omega_one_exponential_decay`.
* Section 2.5 (`\eqref{GN}`, `\eqref{SDWE}`): `GreenNaghdiTypeIIILawOn`,
  `StronglyDampedWaveEqGNOn`, `stronglyDampedWaveEqGNOn_of_greenNaghdiTypeIIILawOn`.

## Formalization Notes

* `main.tex:290` (`\eqref{GPCG}` in `arXiv:2207.01428v1`): the
  printed display contains a typographical trailing `= 0`, reading
  `q = -ω κ ∇u - (1 - ω) κ ∫_0^∞ g(s) ∇u(t - s) ds = 0`. Setting `q = 0` contradicts energy
  balance `\eqref{BASE}` for non-stationary solutions under standing assumptions (proved in
  `erratum_gpcg_counterexample`); `GurtinPipkinColemanGurtinLawOn` omits the stray `= 0` in
  accordance with `\eqref{GPCGE}` and `\eqref{MC2}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2207_01428

namespace HeatConduction

open Filter MeasureTheory Set
open scoped Gradient InnerProductSpace Topology

/-! ### Space-time gradient and energy-balance helpers -/

section Helpers

/-- Spatial differentiability of the gradient of a `C²` spatial slice on an open domain `Ω`. -/
theorem differentiableAt_gradient_space_slice {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} {t : ℝ}
    (hu : ContDiffOn ℝ 2 (fun y ↦ u y t) Ω)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω) :
    DifferentiableAt ℝ (gradient (fun y ↦ u y t)) x :=
  (((hu.contDiffAt (hΩ.mem_nhds hx)).gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero)

private lemma contDiffOn_gradient_time_slice {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ}
    (hΩ : IsOpen Ω) (hI : IsOpen I)
    {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) (Ω ×ˢ I))
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω) :
    ContDiffOn ℝ 1 (fun s ↦ gradient (fun y ↦ u y s) x) I := by
  let E := EuclideanSpace ℝ (Fin N)
  let e : StrongDual ℝ E ≃L[ℝ] E := (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv
  let pre : ((E × ℝ) →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) := (ContinuousLinearMap.inl ℝ E ℝ).precomp ℝ
  have hf1 : ContDiffOn ℝ 1 (pre ∘ fderiv ℝ (Function.uncurry u)) (Ω ×ˢ I) :=
    pre.contDiff.comp_contDiffOn (hu.fderiv_of_isOpen (hΩ.prod hI) (by norm_cast))
  have hf2 : ContDiffOn ℝ 1 (Function.uncurry fun y s ↦ fderiv ℝ (fun z ↦ u z s) y) (Ω ×ˢ I) := by
    refine hf1.congr fun p hp ↦ ?_
    rcases p with ⟨y, s⟩
    have hdiff : DifferentiableAt ℝ (Function.uncurry u) (y, s) :=
      ((hu.contDiffAt ((hΩ.prod hI).mem_nhds hp)).of_le (by norm_cast)).differentiableAt one_ne_zero
    ext v
    have h1 := (hdiff.hasFDerivAt.comp y (hasFDerivAt_prodMk_left (𝕜 := ℝ) y s)).fderiv
    simp only [pre, Function.comp_def, ContinuousLinearMap.precomp_apply]
    exact congrArg (fun T : E →L[ℝ] ℝ ↦ T v) h1
  have hslice : ContDiffOn ℝ 1 (fun s ↦ fderiv ℝ (fun z ↦ u z s) x) I :=
    contDiffOn_time_slice hf2 hx
  have hcomp : e ∘ (fun s ↦ fderiv ℝ (fun z ↦ u z s) x) =
      fun s ↦ gradient (fun z ↦ u z s) x := by
    ext s
    rfl
  rw [← hcomp]
  exact e.contDiff.comp_contDiffOn hslice

/-- Time-derivative formula `∂_t (∇u(x, t)) = ∇(∂_t u(x, t))` for `C²` maps on open `Ω ×ˢ I`. -/
theorem hasDerivAt_gradient_time {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ}
    (hΩ : IsOpen Ω) (hI : IsOpen I)
    {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) (Ω ×ˢ I))
    {x : EuclideanSpace ℝ (Fin N)} {t : ℝ} (hx : x ∈ Ω) (ht : t ∈ I) :
    HasDerivAt (fun r ↦ gradient (fun y ↦ u y r) x)
      (gradient (fun y ↦ deriv (u y) t) x) t := by
  have hcd := contDiffOn_gradient_time_slice hΩ hI hu hx
  have hdiff : DifferentiableAt ℝ (fun r ↦ gradient (fun y ↦ u y r) x) t :=
    ((hcd.contDiffAt (hI.mem_nhds ht)).of_le le_rfl).differentiableAt one_ne_zero
  have hcomm : gradient (fun y ↦ deriv (u y) t) x =
      deriv (fun r ↦ gradient (fun y ↦ u y r) x) t := by
    simpa only [iteratedDeriv_one] using
      gradient_iteratedDeriv_time_comm hΩ hI (k := 1) hu hx ht
  rw [hcomm]
  exact hdiff.hasDerivAt

/-- Spatial differentiability of the memory integral `y ↦ ∫_0^∞ g(s) ∇u(y, t - s) ds` under
dominated bounds on the Hessian. -/
theorem differentiableAt_integral_Ioi_gradient {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {g : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} {t : ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hΩ : IsOpen Ω) (hx : x ∈ Ω)
    (hu : ∀ s ∈ Set.Ioi (0 : ℝ), ContDiffOn ℝ 2 (fun z ↦ u z (t - s)) Ω)
    (hmeas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable
      (fun s ↦ g s • gradient (fun z ↦ u z (t - s)) y) (volume.restrict (Set.Ioi 0)))
    (hint : IntegrableOn (fun s ↦ g s • gradient (fun z ↦ u z (t - s)) x) (Set.Ioi 0))
    (hmeas' : AEStronglyMeasurable
      (fun s ↦ g s • fderiv ℝ (gradient (fun z ↦ u z (t - s))) x)
      (volume.restrict (Set.Ioi 0)))
    {bound : ℝ → ℝ} (hbound_int : IntegrableOn bound (Set.Ioi 0))
    (hbound : ∀ᵐ s ∂(volume.restrict (Set.Ioi 0)), ∀ y ∈ Ω,
      ‖g s • fderiv ℝ (gradient (fun z ↦ u z (t - s))) y‖ ≤ bound s) :
    DifferentiableAt ℝ
      (fun y ↦ ∫ s in Set.Ioi 0, g s • gradient (fun z ↦ u z (t - s)) y) x := by
  have hdiff : ∀ᵐ s ∂(volume.restrict (Set.Ioi 0)), ∀ y ∈ Ω,
      HasFDerivAt (fun z ↦ g s • gradient (fun w ↦ u w (t - s)) z)
        (g s • fderiv ℝ (gradient (fun w ↦ u w (t - s))) y) y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs y hy
    exact (differentiableAt_gradient_space_slice hΩ (hu s hs) hy).hasFDerivAt.const_smul (g s)
  exact (hasFDerivAt_integral_of_dominated_of_fderiv_le (hΩ.mem_nhds hx) hmeas hint hmeas'
    hbound hbound_int hdiff).differentiableAt

/-- First-order linear combination `\eqref{BASE} + \varepsilon \partial_t \eqref{BASE}` of the
energy balance equation. -/
theorem energyBalance_linear_comb {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ}
    (hΩ : IsOpen Ω) (hI : IsOpen I) (ε : ℝ)
    {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {q : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N)}
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) (Ω ×ˢ I))
    (hq : ContDiffOn ℝ 2 (Function.uncurry q) (Ω ×ˢ I))
    (hbal : EnergyBalanceOn Ω I u q)
    {x : EuclideanSpace ℝ (Fin N)} {t : ℝ} (hx : x ∈ Ω) (ht : t ∈ I) :
    ε * iteratedDeriv 2 (u x) t + deriv (u x) t +
      spatialDiv (fun y ↦ q y t + ε • deriv (q y) t) x = 0 := by
  have h0 : deriv (u x) t + spatialDiv (fun y ↦ q y t) x = 0 :=
    (energyBalanceOn_iff.mp hbal) x hx t ht
  have h1 : iteratedDeriv 2 (u x) t + spatialDiv (fun y ↦ deriv (q y) t) x = 0 := by
    simpa only [iteratedDeriv_one] using
      iteratedDeriv_energyBalanceOn hΩ hI (k := 1) hu hq hbal hx ht
  have hq0_diff : DifferentiableAt ℝ (fun y ↦ q y t) x :=
    (((contDiffOn_space_slice hq ht).contDiffAt (hΩ.mem_nhds hx)).of_le
      (by norm_cast)).differentiableAt one_ne_zero
  have hq1_diff : DifferentiableAt ℝ (fun y ↦ deriv (q y) t) x := by
    have hcd : ContDiffOn ℝ 1 (fun y ↦ deriv (q y) t) Ω := by
      simpa only [iteratedDeriv_one] using
        contDiffOn_space_iteratedDeriv hΩ hI (m := (2 : WithTop ℕ∞))
          (n := (1 : WithTop ℕ∞)) (k := 1) (by norm_cast) hq ht
    exact (hcd.contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero
  have hq1_smul : DifferentiableAt ℝ (fun y ↦ ε • deriv (q y) t) x := hq1_diff.const_smul ε
  rw [spatialDiv_fun_add hq0_diff hq1_smul, spatialDiv_fun_const_smul]
  calc
    ε * iteratedDeriv 2 (u x) t + deriv (u x) t +
        (spatialDiv (fun y ↦ q y t) x + ε * spatialDiv (fun y ↦ deriv (q y) t) x)
      = (deriv (u x) t + spatialDiv (fun y ↦ q y t) x) +
          ε * (iteratedDeriv 2 (u x) t + spatialDiv (fun y ↦ deriv (q y) t) x) := by ring
    _ = 0 := by rw [h0, h1]; ring

/-- Exponential-kernel relaxation identity
`q₀ + \varepsilon \partial_t q₀ = -\kappa \nabla u - \varepsilon \omega \kappa \nabla \partial_t u`
for `q₀ = -\omega \kappa \nabla u`
`- (1 - \omega) \kappa \int_0^\infty (1/\varepsilon) e^{-s/\varepsilon} \nabla u(t - s) ds`. -/
theorem expMemory_step_identity {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ}
    (hΩ : IsOpen Ω) (hI : IsOpen I) {ω ε κ : ℝ} (hε : 0 < ε)
    {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) (Ω ×ˢ I))
    (hint : ∀ x ∈ Ω, ∀ t ∈ I, IntegrableOn
      (fun s ↦ expMemoryKernel ε s • gradient (fun y ↦ u y (t - s)) x) (Set.Ioi 0))
    {x : EuclideanSpace ℝ (Fin N)} {t : ℝ} (hx : x ∈ Ω) (ht : t ∈ I) :
    let q₀ : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N) :=
      fun y r ↦
        -(ω * κ) • gradient (fun z ↦ u z r) y -
          ((1 - ω) * κ) •
            ∫ s in Set.Ioi 0, expMemoryKernel ε s • gradient (fun z ↦ u z (r - s)) y
    HasDerivAt (q₀ x)
      (-(ω * κ) • gradient (fun y ↦ deriv (u y) t) x -
        ((1 - ω) * κ) •
          (ε⁻¹ • gradient (fun y ↦ u y t) x -
            ε⁻¹ • ∫ s in Set.Ioi 0, expMemoryKernel ε s •
              gradient (fun y ↦ u y (t - s)) x)) t ∧
      q₀ x t + ε • deriv (q₀ x) t =
        -κ • gradient (fun y ↦ u y t) x -
          (ε * ω * κ) • gradient (fun y ↦ deriv (u y) t) x := by
  intro q₀
  have hG : HasDerivAt (fun r ↦ gradient (fun y ↦ u y r) x)
      (gradient (fun y ↦ deriv (u y) t) x) t :=
    hasDerivAt_gradient_time hΩ hI hu hx ht
  have hM : HasDerivAt
      (fun r ↦ ∫ s in Set.Ioi 0, expMemoryKernel ε s • gradient (fun y ↦ u y (r - s)) x)
      (ε⁻¹ • gradient (fun y ↦ u y t) x -
        ε⁻¹ • ∫ s in Set.Ioi 0, expMemoryKernel ε s •
          gradient (fun y ↦ u y (t - s)) x) t := by
    refine hasDerivAt_integral_Ioi_expMemoryKernel hε hG.continuousAt ?_
    filter_upwards [hI.mem_nhds ht] with r hr
    exact hint x hx r hr
  have hq₀ : HasDerivAt (q₀ x)
      (-(ω * κ) • gradient (fun y ↦ deriv (u y) t) x -
        ((1 - ω) * κ) •
          (ε⁻¹ • gradient (fun y ↦ u y t) x -
            ε⁻¹ • ∫ s in Set.Ioi 0, expMemoryKernel ε s •
              gradient (fun y ↦ u y (t - s)) x)) t :=
    (hG.const_smul (-(ω * κ))).sub (hM.const_smul ((1 - ω) * κ))
  refine ⟨hq₀, ?_⟩
  rw [hq₀.deriv]
  have hε0 : ε ≠ 0 := hε.ne'
  simp only [q₀, smul_sub, smul_smul]
  have hc1 : ε * ((1 - ω) * κ * ε⁻¹) = (1 - ω) * κ := by field_simp
  rw [hc1]
  module

end Helpers

/-! ### Section 1: Phase-lag models -/

section PhaseLag

/-- The dual-phase-lag constitutive law `q(x, t + τ_q) = -κ ∇u(x, t + τ_u)` (`\eqref{UNO}`)
on `Ω ×ˢ I`. -/
def DualPhaseLagLawOn {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N))) (I : Set ℝ)
    (κ τq τu : ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (q : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N)) : Prop :=
  ∀ x ∈ Ω, ∀ t ∈ I, q x (t + τq) = -κ • gradient (fun y ↦ u y (t + τu)) x

@[simp, grind =]
theorem dualPhaseLagLawOn_iff {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ}
    {κ τq τu : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {q : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N)} :
    DualPhaseLagLawOn Ω I κ τq τu u q ↔
      ∀ x ∈ Ω, ∀ t ∈ I, q x (t + τq) = -κ • gradient (fun y ↦ u y (t + τu)) x :=
  Iff.rfl

/-- The three-phase-lag constitutive law
`q(x, t + τ_q) = -κ ∇u(x, t + τ_u) - κ₁ ∇u₁(x, t + τ_{u₁})` (`\eqref{DUE}`) on `Ω ×ˢ I`. -/
def ThreePhaseLagLawOn {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N))) (I : Set ℝ)
    (κ κ₁ τq τu τu₁ : ℝ)
    (u u₁ : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (q : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N)) : Prop :=
  ∀ x ∈ Ω, ∀ t ∈ I,
    q x (t + τq) =
      -κ • gradient (fun y ↦ u y (t + τu)) x - κ₁ • gradient (fun y ↦ u₁ y (t + τu₁)) x

@[simp, grind =]
theorem threePhaseLagLawOn_iff {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ}
    {κ κ₁ τq τu τu₁ : ℝ}
    {u u₁ : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {q : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N)} :
    ThreePhaseLagLawOn Ω I κ κ₁ τq τu τu₁ u u₁ q ↔
      ∀ x ∈ Ω, ∀ t ∈ I,
        q x (t + τq) =
          -κ • gradient (fun y ↦ u y (t + τu)) x - κ₁ • gradient (fun y ↦ u₁ y (t + τu₁)) x :=
  Iff.rfl

end PhaseLag

/-! ### Section 2.1: The Fourier law -/

section Fourier

/-- The classical Fourier constitutive law `\q = -\kappa \nabla u` (`\eqref{Fourier}`)
on `Ω ×ˢ I`. -/
def FourierLawOn {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N))) (I : Set ℝ)
    (κ : ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (q : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N)) : Prop :=
  ∀ x ∈ Ω, ∀ t ∈ I, q x t = -κ • gradient (fun y ↦ u y t) x

@[simp, grind =]
theorem fourierLawOn_iff {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ}
    {κ : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {q : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N)} :
    FourierLawOn Ω I κ u q ↔
      ∀ x ∈ Ω, ∀ t ∈ I, q x t = -κ • gradient (fun y ↦ u y t) x :=
  Iff.rfl

/-- The classical parabolic heat equation `\partial_t u - \kappa \Delta u = 0`
(`\eqref{FourierE}`) on `Ω ×ˢ I`. -/
def HeatEqFourierOn {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N))) (I : Set ℝ)
    (κ : ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ t ∈ I, deriv (u x) t - κ * Laplacian.laplacian (fun y ↦ u y t) x = 0

@[simp, grind =]
theorem heatEqFourierOn_iff {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ}
    {κ : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} :
    HeatEqFourierOn Ω I κ u ↔
      ∀ x ∈ Ω, ∀ t ∈ I, deriv (u x) t - κ * Laplacian.laplacian (fun y ↦ u y t) x = 0 :=
  Iff.rfl

/-- Combining energy balance `\eqref{BASE}` with the Fourier law `\eqref{Fourier}` on an open
spatial domain `Ω` yields the classical heat equation `\eqref{FourierE}`. -/
theorem heatEqFourierOn_of_fourierLawOn {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ}
    (hΩ : IsOpen Ω) {κ : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {q : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N)}
    (hbal : EnergyBalanceOn Ω I u q)
    (hlaw : FourierLawOn Ω I κ u q) :
    HeatEqFourierOn Ω I κ u := by
  intro x hx t ht
  have hgerm : (fun y ↦ q y t) =ᶠ[𝓝 x] fun y ↦ -κ • gradient (fun z ↦ u z t) y := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    exact hlaw y hy t ht
  have hdiv : spatialDiv (fun y ↦ q y t) x = -κ * Laplacian.laplacian (fun z ↦ u z t) x := by
    rw [spatialDiv_congr_nhds hgerm, spatialDiv_fun_const_smul, spatialDiv_gradient]
  have h0 := (energyBalanceOn_iff.mp hbal) x hx t ht
  rw [hdiv] at h0
  linarith

end Fourier

/-! ### Section 2.2: The Maxwell–Cattaneo law -/

section MaxwellCattaneo

/-- The Maxwell–Cattaneo constitutive law `\q + \varepsilon \partial_t \q = -\kappa \nabla u`
(`\eqref{MC}`) on `Ω ×ˢ I`. -/
def MaxwellCattaneoLawOn {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N))) (I : Set ℝ)
    (ε κ : ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (q : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N)) : Prop :=
  ∀ x ∈ Ω, ∀ t ∈ I, q x t + ε • deriv (q x) t = -κ • gradient (fun y ↦ u y t) x

@[simp, grind =]
theorem maxwellCattaneoLawOn_iff {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ}
    {ε κ : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {q : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N)} :
    MaxwellCattaneoLawOn Ω I ε κ u q ↔
      ∀ x ∈ Ω, ∀ t ∈ I, q x t + ε • deriv (q x) t = -κ • gradient (fun y ↦ u y t) x :=
  Iff.rfl

/-- The weakly damped wave (telegrapher) equation
`\varepsilon \partial_{tt} u + \partial_t u - \kappa \Delta u = 0` (`\eqref{WDWE}`)
on `Ω ×ˢ I`. -/
def WeaklyDampedWaveEqMCTOn {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N))) (I : Set ℝ)
    (ε κ : ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ t ∈ I,
    ε * iteratedDeriv 2 (u x) t + deriv (u x) t -
      κ * Laplacian.laplacian (fun y ↦ u y t) x = 0

@[simp, grind =]
theorem weaklyDampedWaveEqMCTOn_iff {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ}
    {ε κ : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} :
    WeaklyDampedWaveEqMCTOn Ω I ε κ u ↔
      ∀ x ∈ Ω, ∀ t ∈ I,
        ε * iteratedDeriv 2 (u x) t + deriv (u x) t -
          κ * Laplacian.laplacian (fun y ↦ u y t) x = 0 :=
  Iff.rfl

/-- Forming `\eqref{BASE} + \varepsilon \partial_t \eqref{BASE}` under the Maxwell–Cattaneo law
`\eqref{MC}` yields the weakly damped wave equation `\eqref{WDWE}`. -/
theorem weaklyDampedWaveEqMCTOn_of_maxwellCattaneoLawOn {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ}
    (hΩ : IsOpen Ω) (hI : IsOpen I) {ε κ : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {q : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N)}
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) (Ω ×ˢ I))
    (hq : ContDiffOn ℝ 2 (Function.uncurry q) (Ω ×ˢ I))
    (hbal : EnergyBalanceOn Ω I u q)
    (hlaw : MaxwellCattaneoLawOn Ω I ε κ u q) :
    WeaklyDampedWaveEqMCTOn Ω I ε κ u := by
  intro x hx t ht
  have hcomb := energyBalance_linear_comb hΩ hI ε hu hq hbal hx ht
  have hgerm : (fun y ↦ q y t + ε • deriv (q y) t) =ᶠ[𝓝 x]
      fun y ↦ -κ • gradient (fun z ↦ u z t) y := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    exact hlaw y hy t ht
  have hdiv : spatialDiv (fun y ↦ q y t + ε • deriv (q y) t) x =
      -κ * Laplacian.laplacian (fun z ↦ u z t) x := by
    rw [spatialDiv_congr_nhds hgerm, spatialDiv_fun_const_smul, spatialDiv_gradient]
  rw [hdiv] at hcomb
  linarith

end MaxwellCattaneo

/-! ### Section 2.3: The Gurtin–Pipkin and Coleman–Gurtin laws -/

section GurtinPipkinColemanGurtin

/-- The Gurtin–Pipkin (`\omega = 0`) and Coleman–Gurtin (`\omega \in (0, 1)`) constitutive law
`\q = -\omega \kappa \nabla u - (1 - \omega) \kappa \int_0^\infty g(s) \nabla u(t - s)\,ds`
(`\eqref{GPCG}`) on `Ω ×ˢ I`. -/
def GurtinPipkinColemanGurtinLawOn {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N))) (I : Set ℝ)
    (ω κ : ℝ) (g : ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (q : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N)) : Prop :=
  ∀ x ∈ Ω, ∀ t ∈ I,
    q x t =
      -(ω * κ) • gradient (fun y ↦ u y t) x -
        ((1 - ω) * κ) • ∫ s in Set.Ioi 0, g s • gradient (fun y ↦ u y (t - s)) x

@[simp, grind =]
theorem gurtinPipkinColemanGurtinLawOn_iff {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ}
    {ω κ : ℝ} {g : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {q : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N)} :
    GurtinPipkinColemanGurtinLawOn Ω I ω κ g u q ↔
      ∀ x ∈ Ω, ∀ t ∈ I,
        q x t =
          -(ω * κ) • gradient (fun y ↦ u y t) x -
            ((1 - ω) * κ) • ∫ s in Set.Ioi 0, g s • gradient (fun y ↦ u y (t - s)) x :=
  Iff.rfl

/-- The Gurtin–Pipkin / Coleman–Gurtin integro-differential evolution equation
`\partial_t u - \omega \kappa \Delta u`
`- (1 - \omega) \kappa \int_0^\infty g(s) \Delta u(t - s)\,ds = 0` (`\eqref{GPCGE}`) on `Ω ×ˢ I`. -/
def GurtinPipkinColemanGurtinEqOn {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N))) (I : Set ℝ)
    (ω κ : ℝ) (g : ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ t ∈ I,
    deriv (u x) t - ω * κ * Laplacian.laplacian (fun y ↦ u y t) x -
      (1 - ω) * κ * ∫ s in Set.Ioi 0, g s * Laplacian.laplacian (fun y ↦ u y (t - s)) x = 0

@[simp, grind =]
theorem gurtinPipkinColemanGurtinEqOn_iff {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ}
    {ω κ : ℝ} {g : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} :
    GurtinPipkinColemanGurtinEqOn Ω I ω κ g u ↔
      ∀ x ∈ Ω, ∀ t ∈ I,
        deriv (u x) t - ω * κ * Laplacian.laplacian (fun y ↦ u y t) x -
          (1 - ω) * κ *
            ∫ s in Set.Ioi 0, g s * Laplacian.laplacian (fun y ↦ u y (t - s)) x = 0 :=
  Iff.rfl

/-- Combining energy balance `\eqref{BASE}` with the Gurtin–Pipkin / Coleman–Gurtin law
`\eqref{GPCG}` yields the integro-differential equation `\eqref{GPCGE}`. -/
theorem gurtinPipkinColemanGurtinEqOn_of_law {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ}
    (hΩ : IsOpen Ω) {ω κ : ℝ} {g : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {q : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N)}
    (hu0 : ∀ t ∈ I, ContDiffOn ℝ 2 (fun y ↦ u y t) Ω)
    (hu : ∀ t ∈ I, ∀ s ∈ Set.Ioi (0 : ℝ), ContDiffOn ℝ 2 (fun z ↦ u z (t - s)) Ω)
    (hmeas : ∀ x ∈ Ω, ∀ t ∈ I, ∀ᶠ y in 𝓝 x, AEStronglyMeasurable
      (fun s ↦ g s • gradient (fun z ↦ u z (t - s)) y) (volume.restrict (Set.Ioi 0)))
    (hint : ∀ x ∈ Ω, ∀ t ∈ I, IntegrableOn
      (fun s ↦ g s • gradient (fun z ↦ u z (t - s)) x) (Set.Ioi 0))
    (hmeas' : ∀ x ∈ Ω, ∀ t ∈ I, AEStronglyMeasurable
      (fun s ↦ g s • fderiv ℝ (gradient (fun z ↦ u z (t - s))) x)
      (volume.restrict (Set.Ioi 0)))
    (hbound : ∀ t ∈ I, ∃ bound : ℝ → ℝ, IntegrableOn bound (Set.Ioi 0) ∧
      ∀ᵐ s ∂(volume.restrict (Set.Ioi 0)), ∀ y ∈ Ω,
        ‖g s • fderiv ℝ (gradient (fun z ↦ u z (t - s))) y‖ ≤ bound s)
    (hbal : EnergyBalanceOn Ω I u q)
    (hlaw : GurtinPipkinColemanGurtinLawOn Ω I ω κ g u q) :
    GurtinPipkinColemanGurtinEqOn Ω I ω κ g u := by
  intro x hx t ht
  obtain ⟨bound, hbound_int, hbound_le⟩ := hbound t ht
  have hgerm : (fun y ↦ q y t) =ᶠ[𝓝 x] fun y ↦
      -(ω * κ) • gradient (fun z ↦ u z t) y -
        ((1 - ω) * κ) • ∫ s in Set.Ioi 0, g s • gradient (fun z ↦ u z (t - s)) y := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    exact hlaw y hy t ht
  have hd1 : DifferentiableAt ℝ (fun y ↦ -(ω * κ) • gradient (fun z ↦ u z t) y) x :=
    (differentiableAt_gradient_space_slice hΩ (hu0 t ht) hx).const_smul (-(ω * κ))
  have hd2 : DifferentiableAt ℝ
      (fun y ↦ ((1 - ω) * κ) • ∫ s in Set.Ioi 0, g s • gradient (fun z ↦ u z (t - s)) y) x :=
    (differentiableAt_integral_Ioi_gradient hΩ hx (hu t ht) (hmeas x hx t ht)
      (hint x hx t ht) (hmeas' x hx t ht) hbound_int hbound_le).const_smul ((1 - ω) * κ)
  have hdiv : spatialDiv (fun y ↦ q y t) x =
      -(ω * κ) * Laplacian.laplacian (fun z ↦ u z t) x -
        (1 - ω) * κ * ∫ s in Set.Ioi 0, g s * Laplacian.laplacian (fun z ↦ u z (t - s)) x := by
    rw [spatialDiv_congr_nhds hgerm, spatialDiv_fun_sub hd1 hd2,
      spatialDiv_fun_const_smul, spatialDiv_fun_const_smul, spatialDiv_gradient,
      spatialDiv_integral_Ioi_gradient hΩ hx (hu t ht) (hmeas x hx t ht)
        (hint x hx t ht) (hmeas' x hx t ht) hbound_int hbound_le]
  have h0 := (energyBalanceOn_iff.mp hbal) x hx t ht
  rw [hdiv] at h0
  linarith

/-- When `u` vanishes on `Ω ×ˢ (-∞, 0]` and `0 < t`, the memory integral over `(0, ∞)` equals the
Volterra integral over `(0, t]` (Remark 2.1). -/
theorem integral_Ioi_laplacian_eq_Ioc_of_vanishing_past {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    {g : ℝ → ℝ} {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω) {t : ℝ} (ht : 0 < t)
    (hpast : ∀ y ∈ Ω, ∀ r ≤ 0, u y r = 0)
    (hint : IntegrableOn (fun s ↦ g s * Laplacian.laplacian (fun y ↦ u y (t - s)) x) (Set.Ioi 0)) :
    (∫ s in Set.Ioi 0, g s * Laplacian.laplacian (fun y ↦ u y (t - s)) x) =
      ∫ s in Set.Ioc 0 t, g s * Laplacian.laplacian (fun y ↦ u y (t - s)) x := by
  have hunion : Set.Ioc 0 t ∪ Set.Ioi t = Set.Ioi 0 := Set.Ioc_union_Ioi_eq_Ioi ht.le
  rw [← hunion, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hint.mono_set Set.Ioc_subset_Ioi_self) (hint.mono_set (Set.Ioi_subset_Ioi ht.le))]
  have hzero : ∫ s in Set.Ioi t, g s * Laplacian.laplacian (fun y ↦ u y (t - s)) x = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
    have hts : t - s ≤ 0 := sub_nonpos.2 (le_of_lt hs)
    have hgerm : (fun y ↦ u y (t - s)) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hΩ.mem_nhds hx] with y hy
      exact hpast y hy (t - s) hts
    have hlap : Laplacian.laplacian (fun y ↦ u y (t - s)) x = 0 := by
      rw [TauCeti.laplacian_eq_traceL, (Filter.EventuallyEq.fderiv hgerm).fderiv_eq]
      simp
    simp [hlap]
  rw [hzero, add_zero]

/-- Under null initial past history `u(x, t) = 0` for `t ≤ 0`, `\eqref{GPCGE}` reduces for `t > 0`
to its Volterra form over `(0, t]` (Remark 2.1). -/
theorem gurtinPipkinColemanGurtinEqOn_volterra_of_vanishing_past {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ}
    (hΩ : IsOpen Ω) {ω κ : ℝ} {g : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hpast : ∀ y ∈ Ω, ∀ r ≤ 0, u y r = 0)
    (hint : ∀ x ∈ Ω, ∀ t ∈ I, 0 < t → IntegrableOn
      (fun s ↦ g s * Laplacian.laplacian (fun y ↦ u y (t - s)) x) (Set.Ioi 0))
    (heq : GurtinPipkinColemanGurtinEqOn Ω I ω κ g u) :
    ∀ x ∈ Ω, ∀ t ∈ I, 0 < t →
      deriv (u x) t - ω * κ * Laplacian.laplacian (fun y ↦ u y t) x -
        (1 - ω) * κ *
          ∫ s in Set.Ioc 0 t, g s * Laplacian.laplacian (fun y ↦ u y (t - s)) x = 0 := by
  intro x hx t ht hpos
  rw [← integral_Ioi_laplacian_eq_Ioc_of_vanishing_past hΩ hx hpos hpast (hint x hx t ht hpos)]
  exact heq x hx t ht

private lemma witness_gradient_zero_time_shift {N : ℕ} (hN : 0 < N)
    (x : EuclideanSpace ℝ (Fin N)) (t s : ℝ) :
    gradient (fun y ↦ witnessThermalChain hN 0 y (t - s)) x =
      Real.exp s • gradient (fun y ↦ witnessThermalChain hN 0 y t) x := by
  have hfun : (fun y ↦ witnessThermalChain hN 0 y (t - s)) =
      fun y ↦ Real.exp s * witnessThermalChain hN 0 y t := by
    ext y
    simp only [witnessThermalChain_apply, pow_zero, one_mul]
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [hfun, gradient_const_smul_real]

private lemma witness_integral_exp_half_gradient {N : ℕ} (hN : 0 < N)
    (x : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    (∫ s in Set.Ioi 0,
        expMemoryKernel (1 / 2) s • gradient (fun y ↦ witnessThermalChain hN 0 y (t - s)) x) =
      (2 : ℝ) • gradient (fun y ↦ witnessThermalChain hN 0 y t) x := by
  have hfun :
      (fun s ↦ expMemoryKernel (1 / 2) s •
          gradient (fun y ↦ witnessThermalChain hN 0 y (t - s)) x) =
        fun s ↦ Real.exp ((-1 : ℝ) * s) •
          ((2 : ℝ) • gradient (fun y ↦ witnessThermalChain hN 0 y t) x) := by
    funext s
    rw [expMemoryKernel_apply, witness_gradient_zero_time_shift hN x t s, smul_smul, smul_smul]
    refine congrArg (fun c : ℝ ↦ c • gradient (fun y ↦ witnessThermalChain hN 0 y t) x) ?_
    calc
      (1 / 2 : ℝ)⁻¹ * Real.exp (-s / (1 / 2)) * Real.exp s
          = 2 * (Real.exp (-2 * s) * Real.exp s) := by ring_nf
      _ = 2 * Real.exp (-2 * s + s) := by rw [Real.exp_add]
      _ = Real.exp ((-1 : ℝ) * s) * 2 := by
          rw [mul_comm]
          congr 2
          ring
  rw [hfun, integral_smul_const, integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0]
  norm_num

/-- **Counterexample for the `\eqref{GPCG}` source erratum (`main.tex:290`)**:
with `ω = 1 / 2 ∈ [0, 1)`, `κ = 2 / 3 > 0`, `g = expMemoryKernel (1 / 2)`, and the global smooth
solution `(witnessThermalChain hN 0, witnessHeatFlux hN)` satisfying `\eqref{BASE}` and the
intended constitutive law `GurtinPipkinColemanGurtinLawOn`, the flux at
`x₀ = EuclideanSpace.single ⟨0, hN⟩ (π / 2)` and `t = 0` is nonzero, falsifying the literal
trailing `= 0` printed in `main.tex:290`. -/
theorem erratum_gpcg_counterexample {N : ℕ} (hN : 0 < N) :
    let g := expMemoryKernel (1 / 2)
    let x₀ : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single (⟨0, hN⟩ : Fin N) (Real.pi / 2)
    (0 ≤ (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1) ∧
    (0 < (2 / 3 : ℝ)) ∧
    IsMemoryKernel g ∧
    EnergyBalanceOn Set.univ Set.univ (witnessThermalChain hN 0) (witnessHeatFlux hN) ∧
    GurtinPipkinColemanGurtinLawOn Set.univ Set.univ (1 / 2) (2 / 3) g
      (witnessThermalChain hN 0) (witnessHeatFlux hN) ∧
    witnessHeatFlux hN x₀ 0 ≠ 0 ∧
    ¬ (∀ x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin N))), ∀ t ∈ (Set.univ : Set ℝ),
        -((1 / 2 : ℝ) * (2 / 3)) • gradient (fun y ↦ witnessThermalChain hN 0 y t) x -
          ((1 - (1 / 2 : ℝ)) * (2 / 3)) •
            (∫ s in Set.Ioi 0, g s • gradient (fun y ↦ witnessThermalChain hN 0 y (t - s)) x) =
          0) := by
  intro g x₀
  have hlaw : GurtinPipkinColemanGurtinLawOn Set.univ Set.univ (1 / 2) (2 / 3) g
      (witnessThermalChain hN 0) (witnessHeatFlux hN) := by
    rw [gurtinPipkinColemanGurtinLawOn_iff]
    intro x _ t _
    rw [witness_integral_exp_half_gradient hN x t, witnessHeatFlux_apply, smul_smul]
    module
  have hflux : witnessHeatFlux hN x₀ 0 ≠ 0 := by
    intro hzero
    let i₀ : Fin N := ⟨0, hN⟩
    let e₀ := EuclideanSpace.single i₀ (1 : ℝ)
    have hcoord : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) ↦ y i₀) (innerSL ℝ e₀) x₀ := by
      have hL : HasFDerivAt (innerSL ℝ e₀) (innerSL ℝ e₀) x₀ := (innerSL ℝ e₀).hasFDerivAt
      refine hL.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
      simp [e₀, EuclideanSpace.inner_single_left]
    have hcos : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) ↦ witnessThermalChain hN 0 y 0)
        ((-Real.sin (x₀ i₀)) • innerSL ℝ e₀) x₀ := by
      have hfun : (fun y ↦ witnessThermalChain hN 0 y 0) = fun y ↦ Real.cos (y i₀) := by
        ext y
        simp [witnessThermalChain_apply, i₀]
      rw [hfun]
      have h0 := (Real.hasDerivAt_cos (x₀ i₀)).comp_hasFDerivAt x₀ hcoord
      exact h0.congr_fderiv rfl
    have hdual : (-Real.sin (x₀ i₀)) • innerSL ℝ e₀ =
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N)) ((-Real.sin (x₀ i₀)) • e₀) := by
      ext v
      simp [e₀, EuclideanSpace.inner_single_left]
    rw [hdual] at hcos
    have hq : witnessHeatFlux hN x₀ 0 = Real.sin (x₀ i₀) • e₀ := by
      have hg : gradient (fun y ↦ witnessThermalChain hN 0 y 0) x₀ =
          (-Real.sin (x₀ i₀)) • e₀ := by
        simpa using hcos.hasGradientAt.gradient
      rw [witnessHeatFlux_apply, hg, neg_smul, neg_neg]
    have hval := congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v i₀) (hq.symm.trans hzero)
    have hx₀ : x₀ i₀ = Real.pi / 2 := by
      simp [x₀, i₀]
    simp only [PiLp.smul_apply, smul_eq_mul, e₀, PiLp.single_apply, ite_true, mul_one,
      PiLp.zero_apply, hx₀, Real.sin_pi_div_two] at hval
    exact one_ne_zero hval
  refine ⟨⟨by norm_num, by norm_num⟩, by norm_num,
    isMemoryKernel_expMemoryKernel (by norm_num),
    energyBalanceOn_witnessThermalChain hN, hlaw, hflux, fun hlit ↦ hflux ?_⟩
  have h0 := hlit x₀ (Set.mem_univ x₀) 0 (Set.mem_univ 0)
  have h1 := (gurtinPipkinColemanGurtinLawOn_iff.mp hlaw) x₀ (Set.mem_univ x₀) 0 (Set.mem_univ 0)
  rw [h0] at h1
  exact h1

end GurtinPipkinColemanGurtin

/-! ### Section 2.4: The exponential kernel -/

section ExponentialKernel

/-- The exponentially relaxed Fourier constitutive law
`\q + \varepsilon \partial_t \q = -\kappa \nabla u - \varepsilon \omega \kappa \nabla \partial_t u`
(`\eqref{MC2}`) on `Ω ×ˢ I`. -/
def ExponentialRelaxedFourierLawOn {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N))) (I : Set ℝ)
    (ω ε κ : ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (q : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N)) : Prop :=
  ∀ x ∈ Ω, ∀ t ∈ I,
    q x t + ε • deriv (q x) t =
      -κ • gradient (fun y ↦ u y t) x -
        (ε * ω * κ) • gradient (fun y ↦ deriv (u y) t) x

@[simp, grind =]
theorem exponentialRelaxedFourierLawOn_iff {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ}
    {ω ε κ : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {q : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N)} :
    ExponentialRelaxedFourierLawOn Ω I ω ε κ u q ↔
      ∀ x ∈ Ω, ∀ t ∈ I,
        q x t + ε • deriv (q x) t =
          -κ • gradient (fun y ↦ u y t) x -
            (ε * ω * κ) • gradient (fun y ↦ deriv (u y) t) x :=
  Iff.rfl

/-- The weakly/strongly damped wave equation
`\varepsilon \partial_{tt} u + \partial_t u - \varepsilon \omega \kappa \Delta \partial_t u`
`- \kappa \Delta u = 0` (`\eqref{WSDWE}`) on `Ω ×ˢ I`. -/
def WeaklyStronglyDampedWaveEqOn {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N))) (I : Set ℝ)
    (ω ε κ : ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ t ∈ I,
    ε * iteratedDeriv 2 (u x) t + deriv (u x) t -
      ε * ω * κ * Laplacian.laplacian (fun y ↦ deriv (u y) t) x -
      κ * Laplacian.laplacian (fun y ↦ u y t) x = 0

@[simp, grind =]
theorem weaklyStronglyDampedWaveEqOn_iff {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ}
    {ω ε κ : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} :
    WeaklyStronglyDampedWaveEqOn Ω I ω ε κ u ↔
      ∀ x ∈ Ω, ∀ t ∈ I,
        ε * iteratedDeriv 2 (u x) t + deriv (u x) t -
          ε * ω * κ * Laplacian.laplacian (fun y ↦ deriv (u y) t) x -
          κ * Laplacian.laplacian (fun y ↦ u y t) x = 0 :=
  Iff.rfl

/-- Taking `\eqref{GPCG} + \varepsilon \partial_t \eqref{GPCG}` for the exponential memory
kernel `g = expMemoryKernel ε` (`ε > 0`) yields the differential constitutive law `\eqref{MC2}`. -/
theorem exponentialRelaxedFourierLawOn_of_expMemoryKernel {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ}
    (hΩ : IsOpen Ω) (hI : IsOpen I) {ω ε κ : ℝ} (hε : 0 < ε)
    {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {q : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N)}
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) (Ω ×ˢ I))
    (hint : ∀ x ∈ Ω, ∀ t ∈ I, IntegrableOn
      (fun s ↦ expMemoryKernel ε s • gradient (fun y ↦ u y (t - s)) x) (Set.Ioi 0))
    (hlaw : GurtinPipkinColemanGurtinLawOn Ω I ω κ (expMemoryKernel ε) u q) :
    ExponentialRelaxedFourierLawOn Ω I ω ε κ u q := by
  intro x hx t ht
  obtain ⟨hd, hid⟩ := expMemory_step_identity (ω := ω) (κ := κ) hΩ hI hε hu hint hx ht
  have hev : q x =ᶠ[𝓝 t] fun r ↦
      -(ω * κ) • gradient (fun z ↦ u z r) x -
        ((1 - ω) * κ) •
          ∫ s in Set.Ioi 0, expMemoryKernel ε s • gradient (fun z ↦ u z (r - s)) x := by
    filter_upwards [hI.mem_nhds ht] with r hr
    exact hlaw x hx r hr
  rw [hlaw x hx t ht, hev.deriv_eq, hd.deriv]
  rw [hd.deriv] at hid
  dsimp only at hid
  exact hid

/-- Forming `\eqref{BASE} + \varepsilon \partial_t \eqref{BASE}` under `\eqref{MC2}` yields the
evolution equation `\eqref{WSDWE}`. -/
theorem weaklyStronglyDampedWaveEqOn_of_exponentialRelaxedFourierLawOn {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ}
    (hΩ : IsOpen Ω) (hI : IsOpen I) {ω ε κ : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {q : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N)}
    (hu : ContDiffOn ℝ 3 (Function.uncurry u) (Ω ×ˢ I))
    (hq : ContDiffOn ℝ 2 (Function.uncurry q) (Ω ×ˢ I))
    (hbal : EnergyBalanceOn Ω I u q)
    (hlaw : ExponentialRelaxedFourierLawOn Ω I ω ε κ u q) :
    WeaklyStronglyDampedWaveEqOn Ω I ω ε κ u := by
  intro x hx t ht
  have hu2 : ContDiffOn ℝ 2 (Function.uncurry u) (Ω ×ˢ I) := hu.of_le (by norm_cast)
  have hcomb := energyBalance_linear_comb hΩ hI ε hu2 hq hbal hx ht
  have hgerm : (fun y ↦ q y t + ε • deriv (q y) t) =ᶠ[𝓝 x]
      fun y ↦
        -κ • gradient (fun z ↦ u z t) y -
          (ε * ω * κ) • gradient (fun z ↦ deriv (u z) t) y := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    exact hlaw y hy t ht
  have hu_t_c2 : ContDiffOn ℝ 2 (fun y ↦ deriv (u y) t) Ω := by
    simpa only [iteratedDeriv_one] using
      contDiffOn_space_iteratedDeriv hΩ hI (m := (3 : WithTop ℕ∞))
        (n := (2 : WithTop ℕ∞)) (k := 1) (by norm_cast) hu ht
  have hd1 : DifferentiableAt ℝ (fun y ↦ -κ • gradient (fun z ↦ u z t) y) x :=
    (differentiableAt_gradient_space_slice hΩ (contDiffOn_space_slice hu2 ht) hx).const_smul (-κ)
  have hd2 : DifferentiableAt ℝ (fun y ↦ (ε * ω * κ) • gradient (fun z ↦ deriv (u z) t) y) x :=
    (differentiableAt_gradient_space_slice hΩ hu_t_c2 hx).const_smul (ε * ω * κ)
  have hdiv : spatialDiv (fun y ↦ q y t + ε • deriv (q y) t) x =
      -κ * Laplacian.laplacian (fun z ↦ u z t) x -
        ε * ω * κ * Laplacian.laplacian (fun z ↦ deriv (u z) t) x := by
    rw [spatialDiv_congr_nhds hgerm, spatialDiv_fun_sub hd1 hd2,
      spatialDiv_fun_const_smul, spatialDiv_fun_const_smul, spatialDiv_gradient,
      spatialDiv_gradient]
  rw [hdiv] at hcomb
  linarith

/-- At `\omega = 0`, `\eqref{MC2}` reduces to the Maxwell–Cattaneo law `\eqref{MC}`. -/
theorem exponentialRelaxedFourierLawOn_zero_omega_iff {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ} {ε κ : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {q : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N)} :
    ExponentialRelaxedFourierLawOn Ω I 0 ε κ u q ↔ MaxwellCattaneoLawOn Ω I ε κ u q := by
  simp [ExponentialRelaxedFourierLawOn, MaxwellCattaneoLawOn]

/-- At `\omega = 0`, `\eqref{WSDWE}` reduces to the weakly damped wave equation
`\eqref{WDWE}`. -/
theorem weaklyStronglyDampedWaveEqOn_zero_omega_iff {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ} {ε κ : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} :
    WeaklyStronglyDampedWaveEqOn Ω I 0 ε κ u ↔ WeaklyDampedWaveEqMCTOn Ω I ε κ u := by
  simp [WeaklyStronglyDampedWaveEqOn, WeaklyDampedWaveEqMCTOn]

/-- At `\varepsilon = 0`, `\eqref{MC2}` reduces to the classical Fourier law `\eqref{Fourier}`. -/
theorem exponentialRelaxedFourierLawOn_zero_eps_iff {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ} {ω κ : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {q : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N)} :
    ExponentialRelaxedFourierLawOn Ω I ω 0 κ u q ↔ FourierLawOn Ω I κ u q := by
  simp [ExponentialRelaxedFourierLawOn, FourierLawOn]

/-- At `\varepsilon = 0`, `\eqref{WSDWE}` reduces to the classical heat equation
`\eqref{FourierE}`. -/
theorem weaklyStronglyDampedWaveEqOn_zero_eps_iff {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ} {ω κ : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} :
    WeaklyStronglyDampedWaveEqOn Ω I ω 0 κ u ↔ HeatEqFourierOn Ω I κ u := by
  simp [WeaklyStronglyDampedWaveEqOn, HeatEqFourierOn]

/-- Remark  (limit `\omega = 1`): for `0 < ε`, the discrepancy
`φ(x, t) = q(x, t) + κ ∇u(x, t)` satisfies `\partial_t φ + ε⁻¹ φ = 0`, hence
`φ(x, t) = exp(-t / ε) • φ(x, 0)` for all `t : ℝ`. Moreover, if `\eqref{GPCG}` with `ω = 1`
holds at `t = 0`, then `φ(x, 0) = 0`, so `q(x, t) = -κ ∇u(x, t)` for all `t : ℝ`. -/
theorem omega_one_exponential_decay {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsOpen Ω) {ε κ : ℝ} (hε : 0 < ε)
    {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {q : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N)}
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) (Ω ×ˢ Set.univ))
    (hq : ContDiffOn ℝ 1 (Function.uncurry q) (Ω ×ˢ Set.univ))
    (hlaw : ExponentialRelaxedFourierLawOn Ω Set.univ 1 ε κ u q) :
    let φ : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N) :=
      fun y s ↦ q y s + κ • gradient (fun z ↦ u z s) y
    (∀ x ∈ Ω, ∀ t : ℝ, deriv (φ x) t + ε⁻¹ • φ x t = 0) ∧
      (∀ x ∈ Ω, ∀ t : ℝ, φ x t = Real.exp (-t / ε) • φ x 0) ∧
      (GurtinPipkinColemanGurtinLawOn Ω {0} 1 κ (expMemoryKernel ε) u q →
        (∀ x ∈ Ω, φ x 0 = 0) ∧ FourierLawOn Ω Set.univ κ u q) := by
  intro φ
  have hφ_deriv : ∀ x ∈ Ω, ∀ t : ℝ,
      HasDerivAt (φ x) (deriv (q x) t + κ • gradient (fun z ↦ deriv (u z) t) x) t := by
    intro x hx t
    have hq_diff : DifferentiableAt ℝ (q x) t :=
      differentiableAt_time_of_contDiffOn hΩ isOpen_univ le_rfl hq hx (Set.mem_univ t)
    have hG := hasDerivAt_gradient_time hΩ isOpen_univ hu hx (Set.mem_univ t)
    exact hq_diff.hasDerivAt.add (hG.const_smul κ)
  have hode : ∀ x ∈ Ω, ∀ t : ℝ, deriv (φ x) t + ε⁻¹ • φ x t = 0 := by
    intro x hx t
    rw [(hφ_deriv x hx t).deriv]
    have hmc := hlaw x hx t (Set.mem_univ t)
    have hqt : q x t =
        -κ • gradient (fun y ↦ u y t) x -
          (ε * 1 * κ) • gradient (fun y ↦ deriv (u y) t) x - ε • deriv (q x) t :=
      eq_sub_of_add_eq hmc
    have hε0 : ε ≠ 0 := hε.ne'
    have hscaled : ε • (deriv (q x) t + κ • gradient (fun z ↦ deriv (u z) t) x + ε⁻¹ • φ x t) =
        0 := by
      simp only [φ, hqt, smul_add, smul_sub, smul_smul, ← mul_assoc]
      have hc : ε * ε⁻¹ = 1 := mul_inv_cancel₀ hε0
      simp only [hc, one_mul]
      module
    exact (smul_eq_zero.mp hscaled).resolve_left hε0
  have hexp : ∀ x ∈ Ω, ∀ t : ℝ, φ x t = Real.exp (-t / ε) • φ x 0 := by
    intro x hx t
    let ψ : ℝ → EuclideanSpace ℝ (Fin N) := fun s ↦ Real.exp (s / ε) • φ x s
    have hψ_deriv : ∀ s : ℝ, HasDerivAt ψ 0 s := by
      intro s
      have hexp_s : HasDerivAt (fun r : ℝ ↦ Real.exp (r / ε))
          (ε⁻¹ * Real.exp (s / ε)) s := by
        have hlin : HasDerivAt (fun r : ℝ ↦ r / ε) ε⁻¹ s := by
          simpa [div_eq_inv_mul] using (hasDerivAt_id s).div_const ε
        convert hlin.exp using 1
        ring
      have hprod := hexp_s.smul (hφ_deriv x hx s)
      convert hprod using 1
      have hode_s := hode x hx s
      calc
        (0 : EuclideanSpace ℝ (Fin N))
            = Real.exp (s / ε) • (deriv (φ x) s + ε⁻¹ • φ x s) := by rw [hode_s, smul_zero]
        _ = Real.exp (s / ε) • (deriv (q x) s + κ • gradient (fun z ↦ deriv (u z) s) x) +
              (ε⁻¹ * Real.exp (s / ε)) • φ x s := by
            rw [← (hφ_deriv x hx s).deriv, smul_add, smul_smul, mul_comm]
    have hψ_const : ∀ s r : ℝ, ψ s = ψ r :=
      is_const_of_deriv_eq_zero (fun s ↦ (hψ_deriv s).differentiableAt)
        fun s ↦ (hψ_deriv s).deriv
    have h0 := hψ_const t 0
    simp only [ψ, zero_div, Real.exp_zero, one_smul] at h0
    calc
      φ x t = (Real.exp (-t / ε) * Real.exp (t / ε)) • φ x t := by
              rw [← Real.exp_add, show -t / ε + t / ε = 0 by ring, Real.exp_zero, one_smul]
      _ = Real.exp (-t / ε) • (Real.exp (t / ε) • φ x t) := by rw [smul_smul]
      _ = Real.exp (-t / ε) • φ x 0 := by rw [h0]
  refine ⟨hode, hexp, fun hgpcg0 ↦ ?_⟩
  have hφ0 : ∀ x ∈ Ω, φ x 0 = 0 := by
    intro x hx
    have h0 := hgpcg0 x hx 0 rfl
    simp only [one_mul, sub_self, zero_mul, zero_smul, sub_zero] at h0
    simp only [φ, h0]
    rw [neg_smul]
    exact neg_add_cancel _
  refine ⟨hφ0, fun x hx t _ ↦ ?_⟩
  have ht := hexp x hx t
  rw [hφ0 x hx, smul_zero] at ht
  calc
    q x t = (q x t + κ • gradient (fun z ↦ u z t) x) -
        κ • gradient (fun z ↦ u z t) x := by abel
    _ = -κ • gradient (fun y ↦ u y t) x := by
        change φ x t - κ • gradient (fun z ↦ u z t) x = _
        rw [ht, zero_sub, neg_smul]

end ExponentialKernel

/-! ### Section 2.5: Heat conduction of type III -/

section GreenNaghdiTypeIII

/-- The Green–Naghdi type III constitutive law
`\q = -\kappa \nabla u - \kappa_1 \nabla u_1` (`\eqref{GN}`) on `Ω ×ˢ I`. -/
def GreenNaghdiTypeIIILawOn {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N))) (I : Set ℝ)
    (κ κ₁ : ℝ)
    (u u₁ : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (q : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N)) : Prop :=
  ∀ x ∈ Ω, ∀ t ∈ I,
    q x t = -κ • gradient (fun y ↦ u y t) x - κ₁ • gradient (fun y ↦ u₁ y t) x

@[simp, grind =]
theorem greenNaghdiTypeIIILawOn_iff {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ}
    {κ κ₁ : ℝ}
    {u u₁ : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {q : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N)} :
    GreenNaghdiTypeIIILawOn Ω I κ κ₁ u u₁ q ↔
      ∀ x ∈ Ω, ∀ t ∈ I,
        q x t = -κ • gradient (fun y ↦ u y t) x - κ₁ • gradient (fun y ↦ u₁ y t) x :=
  Iff.rfl

/-- The strongly damped wave (Kelvin–Voigt) equation
`\partial_{tt} u_1 - \kappa \Delta \partial_t u_1 - \kappa_1 \Delta u_1 = 0` (`\eqref{SDWE}`)
on `Ω ×ˢ I`. -/
def StronglyDampedWaveEqGNOn {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N))) (I : Set ℝ)
    (κ κ₁ : ℝ)
    (u₁ : EuclideanSpace ℝ (Fin N) → ℝ → ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ t ∈ I,
    iteratedDeriv 2 (u₁ x) t -
      κ * Laplacian.laplacian (fun y ↦ deriv (u₁ y) t) x -
      κ₁ * Laplacian.laplacian (fun y ↦ u₁ y t) x = 0

@[simp, grind =]
theorem stronglyDampedWaveEqGNOn_iff {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ}
    {κ κ₁ : ℝ}
    {u₁ : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} :
    StronglyDampedWaveEqGNOn Ω I κ κ₁ u₁ ↔
      ∀ x ∈ Ω, ∀ t ∈ I,
        iteratedDeriv 2 (u₁ x) t -
          κ * Laplacian.laplacian (fun y ↦ deriv (u₁ y) t) x -
          κ₁ * Laplacian.laplacian (fun y ↦ u₁ y t) x = 0 :=
  Iff.rfl

/-- Combining energy balance `\eqref{BASE}`, `\partial_t u_1 = u`, and the Green–Naghdi
type III law `\eqref{GN}` yields the strongly damped wave equation `\eqref{SDWE}`. -/
theorem stronglyDampedWaveEqGNOn_of_greenNaghdiTypeIIILawOn {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ}
    (hΩ : IsOpen Ω) (hI : IsOpen I) {κ κ₁ : ℝ}
    {u u₁ : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {q : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N)}
    (hu : ∀ t ∈ I, ContDiffOn ℝ 2 (fun y ↦ u y t) Ω)
    (hu₁ : ∀ t ∈ I, ContDiffOn ℝ 2 (fun y ↦ u₁ y t) Ω)
    (hchain : ∀ x ∈ Ω, ∀ t ∈ I, deriv (u₁ x) t = u x t)
    (hbal : EnergyBalanceOn Ω I u q)
    (hlaw : GreenNaghdiTypeIIILawOn Ω I κ κ₁ u u₁ q) :
    StronglyDampedWaveEqGNOn Ω I κ κ₁ u₁ := by
  intro x hx t ht
  have hgerm_q : (fun y ↦ q y t) =ᶠ[𝓝 x]
      fun y ↦ -κ • gradient (fun z ↦ u z t) y - κ₁ • gradient (fun z ↦ u₁ z t) y := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    exact hlaw y hy t ht
  have hd1 : DifferentiableAt ℝ (fun y ↦ -κ • gradient (fun z ↦ u z t) y) x :=
    (differentiableAt_gradient_space_slice hΩ (hu t ht) hx).const_smul (-κ)
  have hd2 : DifferentiableAt ℝ (fun y ↦ κ₁ • gradient (fun z ↦ u₁ z t) y) x :=
    (differentiableAt_gradient_space_slice hΩ (hu₁ t ht) hx).const_smul κ₁
  have hdiv : spatialDiv (fun y ↦ q y t) x =
      -κ * Laplacian.laplacian (fun z ↦ u z t) x -
        κ₁ * Laplacian.laplacian (fun z ↦ u₁ z t) x := by
    rw [spatialDiv_congr_nhds hgerm_q, spatialDiv_fun_sub hd1 hd2,
      spatialDiv_fun_const_smul, spatialDiv_fun_const_smul, spatialDiv_gradient,
      spatialDiv_gradient]
  have ht_germ : deriv (u₁ x) =ᶠ[𝓝 t] u x := by
    filter_upwards [hI.mem_nhds ht] with s hs
    exact hchain x hx s hs
  have hx_germ : (fun y ↦ deriv (u₁ y) t) =ᶠ[𝓝 x] fun y ↦ u y t := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    exact hchain y hy t ht
  have hutt : iteratedDeriv 2 (u₁ x) t = deriv (u x) t := by
    rw [iteratedDeriv_succ', iteratedDeriv_one, ht_germ.deriv_eq]
  have hlap_t : Laplacian.laplacian (fun y ↦ deriv (u₁ y) t) x =
      Laplacian.laplacian (fun y ↦ u y t) x := by
    simp only [TauCeti.laplacian_eq_traceL, (Filter.EventuallyEq.fderiv hx_germ).fderiv_eq]
  have h0 := (energyBalanceOn_iff.mp hbal) x hx t ht
  rw [hdiv] at h0
  rw [hutt, hlap_t]
  linarith

/-- At `\kappa_1 = 0`, the Green–Naghdi type III law `\eqref{GN}` collapses to the Fourier law
`\eqref{Fourier}`. -/
theorem greenNaghdiTypeIIILawOn_zero_kappa1_iff {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ} {κ : ℝ}
    {u u₁ : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {q : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N)} :
    GreenNaghdiTypeIIILawOn Ω I κ 0 u u₁ q ↔ FourierLawOn Ω I κ u q := by
  simp [GreenNaghdiTypeIIILawOn, FourierLawOn]

end GreenNaghdiTypeIII

end HeatConduction

end Papers.arxiv_2207_01428

end
