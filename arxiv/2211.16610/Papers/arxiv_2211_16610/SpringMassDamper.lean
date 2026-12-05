module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sourav Saha, Chanwook Park,
   Stefan Knapik, Jiachen Guo, Owen Huang, and Wing Kam Liu, "Deep Learning
   Discrete Calculus (DLDC): A Family of Discrete Numerical Methods by Universal
   Approximation for STEM Education to Frontier Research", arXiv:2211.16610 (v1),
   https://arxiv.org/abs/2211.16610. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied.
   See README.md. -/

public import Papers.arxiv_2211_16610.SpaceTimeFEM
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Spring-Mass-Damper Temporal FEM, ARNN, and Parameter Identifiability (`arXiv:2211.16610v1`)

Formalization of the spring-mass-damper temporal finite element formulation, weak form via
integration by parts, linear parameter-to-stencil isomorphism, L1 trajectory prediction loss, and
exact rollout parameter identifiability from Section 3.1.2 and Appendix 2 of Sourav Saha,
Chanwook Park, Stefan Knapik, Jiachen Guo, Owen Huang, and Wing Kam Liu, *Deep Learning Discrete
Calculus (DLDC): A Family of Discrete Numerical Methods by Universal Approximation for STEM
Education to Frontier Research*, `arXiv:2211.16610v1`
(`DLDC_paper_new.tex`), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* **Spring-Mass-Damper Temporal Weak Form and Integration by Parts**:
  `Papers.arxiv_2211_16610.smdResidual`, `Papers.arxiv_2211_16610.smdWeakIntegral`,
  `Papers.arxiv_2211_16610.smdElemMass`, `Papers.arxiv_2211_16610.smdElemDamping`,
  `Papers.arxiv_2211_16610.smdElemStiffness`, `Papers.arxiv_2211_16610.smdElemForce`,
  `Papers.arxiv_2211_16610.smdTimeBoundary`, `Papers.arxiv_2211_16610.smdWeakIBP`,
  `Papers.arxiv_2211_16610.smd_weak_ibp_eq`.
* **Temporal Hat Assembly, Linear Parameter Isomorphism, and Second-Order ARNN**:
  `Papers.arxiv_2211_16610.smdCoeffA`, `Papers.arxiv_2211_16610.smdCoeffB`,
  `Papers.arxiv_2211_16610.smdCoeffC`,
  `Papers.arxiv_2211_16610.smd_assembly_eq_coeffs`,
  `Papers.arxiv_2211_16610.smdCoeffA_eq_smdCoeffC_iff`,
  `Papers.arxiv_2211_16610.smdCoeffC_pos`, `Papers.arxiv_2211_16610.smdCoeffEquiv`,
  `Papers.arxiv_2211_16610.smdARNNStep`, `Papers.arxiv_2211_16610.smd_step_eq_arnn_iff`,
  `Papers.arxiv_2211_16610.smdL1Loss`, `Papers.arxiv_2211_16610.smdL1Loss_eq_zero_iff`.
* **Assembled Nodal Forcing, Discrete Rollout, and 150- / 50-Element Mesh Identifiability**:
  `Papers.arxiv_2211_16610.smdNodeForce`, `Papers.arxiv_2211_16610.smdNodeForce_eq`,
  `Papers.arxiv_2211_16610.smdRollout`,
  `Papers.arxiv_2211_16610.smdL1Loss_smdRollout_eq_zero`,
  `Papers.arxiv_2211_16610.smd_param_identifiable`,
  `Papers.arxiv_2211_16610.smd_rollout_threeStep_identifiable`,
  `Papers.arxiv_2211_16610.smd_param_identifiable_paper_params`,
  `Papers.arxiv_2211_16610.smd_param_identifiable_coarse_mesh`,
  `Papers.arxiv_2211_16610.smdARNNStep_zero_forcing_scale_invariant`.

## Source correspondence

* `DLDC_paper_new.tex` (`arXiv:2211.16610v1`):
  *  and training benchmarks on 150-element and 50-element meshes over
    `[0, 3]` (lines 480–528): `smdResidual`, `smdARNNStep`, `smdL1Loss`,
    `smdL1Loss_eq_zero_iff`, `smdNodeForce`, `smdRollout`,
    `smd_param_identifiable_paper_params`, `smd_param_identifiable_coarse_mesh`.
  * Appendix 2 – (lines 752–805): `smdWeakIntegral`,
    `smdElemMass`, `smdElemDamping`, `smdElemStiffness`, `smdElemForce`, `smdTimeBoundary`,
    `smdWeakIBP`, `smd_weak_ibp_eq`, `smdCoeffA`, `smdCoeffB`, `smdCoeffC`.
  * Note on duplicate  in `DLDC_paper_new.tex` (lines 787 & 799): Appendix 2
    reuses  for both the element stiffness matrix and the time boundary
    condition display; both equations are formalized as `smdElemStiffness` and `smdTimeBoundary`.
-/

public section

namespace Papers.arxiv_2211_16610

open Matrix MeasureTheory Set
open scoped BigOperators ContDiff

/-! ### 1. Spring-Mass-Damper Temporal Weak Form and Integration by Parts -/

section SpringMassDamperWeakForm

/-- Strong-form ODE residual for the forced spring-mass-damper system:
`m u''(t) + c u'(t) + k u(t) - f₀ sin(freq t)`. -/
noncomputable def smdResidual (m c k f₀ freq : ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  m * deriv (deriv u) t + c * deriv u t + k * u t - f₀ * Real.sin (freq * t)
theorem smdResidual_def (m c k f₀ freq : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    smdResidual m c k f₀ freq u t =
      m * deriv (deriv u) t + c * deriv u t + k * u t - f₀ * Real.sin (freq * t) := by rfl
@[simp, grind =] theorem smdResidual_apply (m c k f₀ freq : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    smdResidual m c k f₀ freq u t =
      m * deriv (deriv u) t + c * deriv u t + k * u t - f₀ * Real.sin (freq * t) := by rfl

/-- Temporal virtual-work weak integral for the spring-mass-damper system over `[0, T]`. -/
noncomputable def smdWeakIntegral (m c k f₀ freq T : ℝ) (v u : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, v t * smdResidual m c k f₀ freq u t
theorem smdWeakIntegral_def (m c k f₀ freq T : ℝ) (v u : ℝ → ℝ) :
    smdWeakIntegral m c k f₀ freq T v u =
      ∫ t in (0 : ℝ)..T, v t * smdResidual m c k f₀ freq u t := by rfl
@[simp, grind =] theorem smdWeakIntegral_apply (m c k f₀ freq T : ℝ) (v u : ℝ → ℝ) :
    smdWeakIntegral m c k f₀ freq T v u =
      ∫ t in (0 : ℝ)..T, v t * smdResidual m c k f₀ freq u t := by rfl

/-- Element mass integral `∫_{t₀}^{t₁} m v'(t) u'(t) dt`. -/
noncomputable def smdElemMass (m t₀ t₁ : ℝ) (v u : ℝ → ℝ) : ℝ :=
  ∫ t in t₀..t₁, m * deriv v t * deriv u t
theorem smdElemMass_def (m t₀ t₁ : ℝ) (v u : ℝ → ℝ) :
    smdElemMass m t₀ t₁ v u = ∫ t in t₀..t₁, m * deriv v t * deriv u t := by rfl
@[simp, grind =] theorem smdElemMass_apply (m t₀ t₁ : ℝ) (v u : ℝ → ℝ) :
    smdElemMass m t₀ t₁ v u = ∫ t in t₀..t₁, m * deriv v t * deriv u t := by rfl

/-- Element damping integral `∫_{t₀}^{t₁} c v(t) u'(t) dt`. -/
noncomputable def smdElemDamping (c t₀ t₁ : ℝ) (v u : ℝ → ℝ) : ℝ :=
  ∫ t in t₀..t₁, c * v t * deriv u t
theorem smdElemDamping_def (c t₀ t₁ : ℝ) (v u : ℝ → ℝ) :
    smdElemDamping c t₀ t₁ v u = ∫ t in t₀..t₁, c * v t * deriv u t := by rfl
@[simp, grind =] theorem smdElemDamping_apply (c t₀ t₁ : ℝ) (v u : ℝ → ℝ) :
    smdElemDamping c t₀ t₁ v u = ∫ t in t₀..t₁, c * v t * deriv u t := by rfl

/-- Element stiffness integral `∫_{t₀}^{t₁} k v(t) u(t) dt`. -/
noncomputable def smdElemStiffness (k t₀ t₁ : ℝ) (v u : ℝ → ℝ) : ℝ :=
  ∫ t in t₀..t₁, k * v t * u t
theorem smdElemStiffness_def (k t₀ t₁ : ℝ) (v u : ℝ → ℝ) :
    smdElemStiffness k t₀ t₁ v u = ∫ t in t₀..t₁, k * v t * u t := by rfl
@[simp, grind =] theorem smdElemStiffness_apply (k t₀ t₁ : ℝ) (v u : ℝ → ℝ) :
    smdElemStiffness k t₀ t₁ v u = ∫ t in t₀..t₁, k * v t * u t := by rfl

/-- Element sinusoidal force integral `∫_{t₀}^{t₁} v(t) f₀ sin(freq t) dt`. -/
noncomputable def smdElemForce (f₀ freq t₀ t₁ : ℝ) (v : ℝ → ℝ) : ℝ :=
  ∫ t in t₀..t₁, v t * f₀ * Real.sin (freq * t)
theorem smdElemForce_def (f₀ freq t₀ t₁ : ℝ) (v : ℝ → ℝ) :
    smdElemForce f₀ freq t₀ t₁ v = ∫ t in t₀..t₁, v t * f₀ * Real.sin (freq * t) := by rfl
@[simp, grind =] theorem smdElemForce_apply (f₀ freq t₀ t₁ : ℝ) (v : ℝ → ℝ) :
    smdElemForce f₀ freq t₀ t₁ v = ∫ t in t₀..t₁, v t * f₀ * Real.sin (freq * t) := by rfl

/-- Temporal boundary virtual-work term `m v(t) u'(t)` evaluated at time `t`. -/
noncomputable def smdTimeBoundary (m : ℝ) (v u : ℝ → ℝ) (t : ℝ) : ℝ :=
  m * v t * deriv u t
theorem smdTimeBoundary_def (m : ℝ) (v u : ℝ → ℝ) (t : ℝ) :
    smdTimeBoundary m v u t = m * v t * deriv u t := by rfl
@[simp, grind =] theorem smdTimeBoundary_apply (m : ℝ) (v u : ℝ → ℝ) (t : ℝ) :
    smdTimeBoundary m v u t = m * v t * deriv u t := by rfl

/-- Integrated-by-parts temporal weak form `[m v u']_0^T - M_e + C_e + K_e - F_e`. -/
noncomputable def smdWeakIBP (m c k f₀ freq T : ℝ) (v u : ℝ → ℝ) : ℝ :=
  (smdTimeBoundary m v u T - smdTimeBoundary m v u 0) -
    smdElemMass m 0 T v u + smdElemDamping c 0 T v u +
    smdElemStiffness k 0 T v u - smdElemForce f₀ freq 0 T v
theorem smdWeakIBP_def (m c k f₀ freq T : ℝ) (v u : ℝ → ℝ) :
    smdWeakIBP m c k f₀ freq T v u =
      (smdTimeBoundary m v u T - smdTimeBoundary m v u 0) -
        smdElemMass m 0 T v u + smdElemDamping c 0 T v u +
        smdElemStiffness k 0 T v u - smdElemForce f₀ freq 0 T v := by rfl
@[simp, grind =] theorem smdWeakIBP_apply (m c k f₀ freq T : ℝ) (v u : ℝ → ℝ) :
    smdWeakIBP m c k f₀ freq T v u =
      (smdTimeBoundary m v u T - smdTimeBoundary m v u 0) -
        smdElemMass m 0 T v u + smdElemDamping c 0 T v u +
        smdElemStiffness k 0 T v u - smdElemForce f₀ freq 0 T v := by rfl

/-- **Exact Temporal Integration by Parts**: for any `C^1` virtual displacement `v` and `C^2`
trajectory `u`, `smdWeakIntegral` equals `smdWeakIBP`. -/
theorem smd_weak_ibp_eq (m c k f₀ freq T : ℝ) {v u : ℝ → ℝ}
    (hv : ContDiff ℝ 1 v) (hu : ContDiff ℝ 2 u) :
    smdWeakIntegral m c k f₀ freq T v u = smdWeakIBP m c k f₀ freq T v u := by
  have hu1 : ContDiff ℝ 1 (deriv u) := by simpa using (hu.deriv' (n := 1))
  have hv1 : Continuous (deriv v) := hv.continuous_deriv le_rfl
  have hu2 : Continuous (deriv (deriv u)) := hu1.continuous_deriv le_rfl
  have hmass : (∫ t in (0 : ℝ)..T, m * v t * deriv (deriv u) t) =
      (smdTimeBoundary m v u T - smdTimeBoundary m v u 0) - smdElemMass m 0 T v u := by
    have hv_d : ∀ t ∈ uIcc (0 : ℝ) T, HasDerivAt (fun τ ↦ m * v τ) (m * deriv v t) t :=
      fun t _ ↦ (hv.differentiable one_ne_zero t).hasDerivAt.const_mul m
    have hu_d : ∀ t ∈ uIcc (0 : ℝ) T, HasDerivAt (deriv u) (deriv (deriv u) t) t :=
      fun t _ ↦ (hu1.differentiable one_ne_zero t).hasDerivAt
    simpa [smdTimeBoundary_def, smdElemMass_def, mul_assoc] using
      intervalIntegral.integral_mul_deriv_eq_deriv_mul hv_d hu_d
        ((continuous_const.mul hv1).intervalIntegrable 0 T) (hu2.intervalIntegrable 0 T)
  have h1_int : IntervalIntegrable (fun t ↦ m * v t * deriv (deriv u) t) volume 0 T :=
    ((continuous_const.mul hv.continuous).mul hu2).intervalIntegrable 0 T
  have h2_int : IntervalIntegrable (fun t ↦ c * v t * deriv u t) volume 0 T :=
    ((continuous_const.mul hv.continuous).mul hu1.continuous).intervalIntegrable 0 T
  have h3_int : IntervalIntegrable (fun t ↦ k * v t * u t) volume 0 T :=
    ((continuous_const.mul hv.continuous).mul hu.continuous).intervalIntegrable 0 T
  have h4_int : IntervalIntegrable (fun t ↦ v t * f₀ * Real.sin (freq * t)) volume 0 T :=
    ((hv.continuous.mul continuous_const).mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 T
  have hpt : (fun t ↦ v t * smdResidual m c k f₀ freq u t) = fun t ↦
      m * v t * deriv (deriv u) t + c * v t * deriv u t +
        k * v t * u t - v t * f₀ * Real.sin (freq * t) := by
    ext t; simp only [smdResidual_apply]; ring
  rw [smdWeakIntegral_def, hpt,
    intervalIntegral.integral_sub ((h1_int.add h2_int).add h3_int) h4_int,
    intervalIntegral.integral_add (h1_int.add h2_int) h3_int,
    intervalIntegral.integral_add h1_int h2_int, hmass]
  simp

end SpringMassDamperWeakForm

/-! ### 2. Temporal Hat Assembly, Parameter Isomorphism, and Second-Order ARNN -/

section SpringMassDamperAssembly

/-- Exact temporal hat assembly coefficient `A(Δt, m, c, k) = m / Δt - c / 2 + k Δt / 6` for
`u^{t-1}` in the spring-mass-damper Galerkin discretization. -/
noncomputable def smdCoeffA (Δt m c k : ℝ) : ℝ := m / Δt - c / 2 + k * Δt / 6
theorem smdCoeffA_def (Δt m c k : ℝ) :
    smdCoeffA Δt m c k = m / Δt - c / 2 + k * Δt / 6 := by rfl
@[simp, grind =] theorem smdCoeffA_apply (Δt m c k : ℝ) :
    smdCoeffA Δt m c k = m / Δt - c / 2 + k * Δt / 6 := by rfl

/-- Exact temporal hat assembly coefficient `B(Δt, m, c, k) = -2 m / Δt + 2 k Δt / 3` for
`u^t` in the spring-mass-damper Galerkin discretization. -/
noncomputable def smdCoeffB (Δt m _c k : ℝ) : ℝ := -2 * m / Δt + 2 * k * Δt / 3
theorem smdCoeffB_def (Δt m c k : ℝ) :
    smdCoeffB Δt m c k = -2 * m / Δt + 2 * k * Δt / 3 := by rfl
@[simp, grind =] theorem smdCoeffB_apply (Δt m c k : ℝ) :
    smdCoeffB Δt m c k = -2 * m / Δt + 2 * k * Δt / 3 := by rfl

/-- Exact temporal hat assembly coefficient `C(Δt, m, c, k) = m / Δt + c / 2 + k Δt / 6` for
`u^{t+1}` in the spring-mass-damper Galerkin discretization. -/
noncomputable def smdCoeffC (Δt m c k : ℝ) : ℝ := m / Δt + c / 2 + k * Δt / 6
theorem smdCoeffC_def (Δt m c k : ℝ) :
    smdCoeffC Δt m c k = m / Δt + c / 2 + k * Δt / 6 := by rfl
@[simp, grind =] theorem smdCoeffC_apply (Δt m c k : ℝ) :
    smdCoeffC Δt m c k = m / Δt + c / 2 + k * Δt / 6 := by rfl

private lemma integral_temporalHatRight (a b : ℝ) :
    (∫ t in a..b, temporalHatRight a b t) = (b - a) / 2 := by
  by_cases hab : a = b
  · subst hab; simp
  · have hdt : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
    let F : ℝ → ℝ := fun t ↦ (t - a) ^ 2 / (2 * (b - a))
    have hd : ∀ t ∈ uIcc a b, HasDerivAt F (temporalHatRight a b t) t := fun t _ ↦ by
      rw [temporalHatRight_apply]
      have hlin : HasDerivAt (fun τ : ℝ ↦ τ - a) 1 t :=
        ((hasDerivAt_id t).sub (hasDerivAt_const t a)).congr_deriv (by ring)
      exact ((hlin.pow 2).div_const (2 * (b - a))).congr_deriv (by field_simp [hdt]; ring)
    have hcont : Continuous (temporalHatRight a b) := by
      rw [funext (temporalHatRight_apply a b)]
      exact (continuous_id.sub continuous_const).div_const _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable a b)]
    dsimp [F]; field_simp [hdt]; ring

private lemma integral_temporalHatLeft (a b : ℝ) :
    (∫ t in a..b, temporalHatLeft a b t) = (b - a) / 2 := by
  by_cases hab : a = b
  · subst hab; simp
  · have hdt : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
    let F : ℝ → ℝ := fun t ↦ -((b - t) ^ 2) / (2 * (b - a))
    have hd : ∀ t ∈ uIcc a b, HasDerivAt F (temporalHatLeft a b t) t := fun t _ ↦ by
      rw [temporalHatLeft_apply]
      have hlin : HasDerivAt (fun τ : ℝ ↦ b - τ) (-1) t :=
        ((hasDerivAt_const t b).sub (hasDerivAt_id t)).congr_deriv (by ring)
      exact (((hlin.pow 2).neg).div_const (2 * (b - a))).congr_deriv (by field_simp [hdt]; ring)
    have hcont : Continuous (temporalHatLeft a b) := by
      rw [funext (temporalHatLeft_apply a b)]
      exact (continuous_const.sub continuous_id).div_const _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable a b)]
    dsimp [F]; field_simp [hdt]; ring

/-- Exact assembly of `smdCoeffA`, `smdCoeffB`, `smdCoeffC` from the two-element hat integrals
`-M_e + C_e + K_e` over `[t - Δt, t]` and `[t, t + Δt]`. -/
theorem smd_assembly_eq_coeffs {t Δt m c k : ℝ} (hΔt : Δt ≠ 0) :
    let φL1 := temporalHatLeft (t - Δt) t
    let φR1 := temporalHatRight (t - Δt) t
    let φL2 := temporalHatLeft t (t + Δt)
    let φR2 := temporalHatRight t (t + Δt)
    (-smdElemMass m (t - Δt) t φR1 φL1 + smdElemDamping c (t - Δt) t φR1 φL1 +
        smdElemStiffness k (t - Δt) t φR1 φL1) =
      smdCoeffA Δt m c k ∧
    ((-smdElemMass m (t - Δt) t φR1 φR1 + smdElemDamping c (t - Δt) t φR1 φR1 +
        smdElemStiffness k (t - Δt) t φR1 φR1) +
      (-smdElemMass m t (t + Δt) φL2 φL2 + smdElemDamping c t (t + Δt) φL2 φL2 +
        smdElemStiffness k t (t + Δt) φL2 φL2)) =
      smdCoeffB Δt m c k ∧
    (-smdElemMass m t (t + Δt) φL2 φR2 + smdElemDamping c t (t + Δt) φL2 φR2 +
        smdElemStiffness k t (t + Δt) φL2 φR2) =
      smdCoeffC Δt m c k := by
  intro φL1 φR1 φL2 φR2
  obtain ⟨hLL1, hLR1, hRR1⟩ := integral_temporalHat_mul (t₀ := t - Δt) hΔt
  obtain ⟨hLL2, hLR2, _⟩ := integral_temporalHat_mul (t₀ := t) hΔt
  obtain ⟨_, hdLR1, hdRR1⟩ := integral_deriv_temporalHat_mul (t₀ := t - Δt) hΔt
  obtain ⟨hdLL2, hdLR2, _⟩ := integral_deriv_temporalHat_mul (t₀ := t) hΔt
  have hsub : (t - Δt) + Δt = t := by ring
  rw [hsub] at hLL1 hLR1 hRR1 hdLR1 hdRR1
  have hRL1' : (∫ τ in (t - Δt)..t, φR1 τ * φL1 τ) = Δt / 6 := by
    have hmul : (fun τ ↦ φR1 τ * φL1 τ) =
        fun τ ↦ temporalHatLeft (t - Δt) t τ * temporalHatRight (t - Δt) t τ := by
      ext τ; dsimp [φR1, φL1]; ring
    rw [hmul, hLR1]
  have hdRL1 : (∫ τ in (t - Δt)..t, deriv φR1 τ * deriv φL1 τ) = -1 / Δt := by
    have hmul : (fun τ ↦ deriv φR1 τ * deriv φL1 τ) =
        fun τ ↦ deriv (temporalHatLeft (t - Δt) t) τ *
          deriv (temporalHatRight (t - Δt) t) τ := by
      ext τ; dsimp [φR1, φL1]; ring
    rw [hmul, hdLR1]
  have hR1_int : (∫ τ in (t - Δt)..t, φR1 τ) = Δt / 2 := by
    dsimp [φR1]; rw [integral_temporalHatRight]; ring
  have hL2_int : (∫ τ in t..(t + Δt), φL2 τ) = Δt / 2 := by
    dsimp [φL2]; rw [integral_temporalHatLeft]; ring
  have hdamp_RL1 : (∫ τ in (t - Δt)..t, φR1 τ * deriv φL1 τ) = -1 / 2 := by
    have heq : (fun τ ↦ φR1 τ * deriv φL1 τ) = fun τ ↦ -(1 / Δt) * φR1 τ := by
      ext τ; dsimp [φL1]; rw [deriv_temporalHatLeft, show t - (t - Δt) = Δt by ring]; ring
    rw [heq, intervalIntegral.integral_const_mul, hR1_int]; field_simp [hΔt]
  have hdamp_RR1 : (∫ τ in (t - Δt)..t, φR1 τ * deriv φR1 τ) = 1 / 2 := by
    have heq : (fun τ ↦ φR1 τ * deriv φR1 τ) = fun τ ↦ (1 / Δt) * φR1 τ := by
      ext τ; dsimp [φR1]; rw [deriv_temporalHatRight, show t - (t - Δt) = Δt by ring]; ring
    rw [heq, intervalIntegral.integral_const_mul, hR1_int]; field_simp [hΔt]
  have hdamp_LL2 : (∫ τ in t..(t + Δt), φL2 τ * deriv φL2 τ) = -1 / 2 := by
    have heq : (fun τ ↦ φL2 τ * deriv φL2 τ) = fun τ ↦ -(1 / Δt) * φL2 τ := by
      ext τ; dsimp [φL2]; rw [deriv_temporalHatLeft, show (t + Δt) - t = Δt by ring]; ring
    rw [heq, intervalIntegral.integral_const_mul, hL2_int]; field_simp [hΔt]
  have hdamp_LR2 : (∫ τ in t..(t + Δt), φL2 τ * deriv φR2 τ) = 1 / 2 := by
    have heq : (fun τ ↦ φL2 τ * deriv φR2 τ) = fun τ ↦ (1 / Δt) * φL2 τ := by
      ext τ; dsimp [φR2]; rw [deriv_temporalHatRight, show (t + Δt) - t = Δt by ring]; ring
    rw [heq, intervalIntegral.integral_const_mul, hL2_int]; field_simp [hΔt]
  have hsplit :
      (∀ (a b : ℝ) (f g : ℝ → ℝ) (v : ℝ),
        (∫ τ in a..b, deriv f τ * deriv g τ) = v → smdElemMass m a b f g = m * v) ∧
      (∀ (a b : ℝ) (f g : ℝ → ℝ) (v : ℝ),
        (∫ τ in a..b, f τ * deriv g τ) = v → smdElemDamping c a b f g = c * v) ∧
      (∀ (a b : ℝ) (f g : ℝ → ℝ) (v : ℝ),
        (∫ τ in a..b, f τ * g τ) = v → smdElemStiffness k a b f g = k * v) := by
    refine ⟨fun a b f g v hv ↦ ?_, fun a b f g v hv ↦ ?_, fun a b f g v hv ↦ ?_⟩
    · rw [smdElemMass_def]; simp_rw [mul_assoc, intervalIntegral.integral_const_mul, hv]
    · rw [smdElemDamping_def]; simp_rw [mul_assoc, intervalIntegral.integral_const_mul, hv]
    · rw [smdElemStiffness_def]; simp_rw [mul_assoc, intervalIntegral.integral_const_mul, hv]
  refine ⟨?_, ?_, ?_⟩
  · rw [hsplit.1 _ _ _ _ _ hdRL1, hsplit.2.1 _ _ _ _ _ hdamp_RL1,
      hsplit.2.2 _ _ _ _ _ hRL1', smdCoeffA_def]; ring
  · rw [hsplit.1 _ _ _ _ _ hdRR1, hsplit.2.1 _ _ _ _ _ hdamp_RR1,
      hsplit.2.2 _ _ _ _ _ hRR1, hsplit.1 _ _ _ _ _ hdLL2,
      hsplit.2.1 _ _ _ _ _ hdamp_LL2, hsplit.2.2 _ _ _ _ _ hLL2, smdCoeffB_def]; ring
  · rw [hsplit.1 _ _ _ _ _ hdLR2, hsplit.2.1 _ _ _ _ _ hdamp_LR2,
      hsplit.2.2 _ _ _ _ _ hLR2, smdCoeffC_def]; ring

/-- Damping breaks block symmetry: `smdCoeffA = smdCoeffC ↔ c = 0`. -/
theorem smdCoeffA_eq_smdCoeffC_iff (Δt m c k : ℝ) :
    smdCoeffA Δt m c k = smdCoeffC Δt m c k ↔ c = 0 := by
  rw [smdCoeffA_def, smdCoeffC_def]; constructor <;> intro h <;> linarith

/-- Positivity of the leading coefficient `smdCoeffC Δt m c k` when `0 < Δt`, `0 < m`, `0 ≤ c`,
and `0 ≤ k`. -/
theorem smdCoeffC_pos {Δt m c k : ℝ} (hΔt : 0 < Δt) (hm : 0 < m) (hc : 0 ≤ c) (hk : 0 ≤ k) :
    0 < smdCoeffC Δt m c k := by
  rw [smdCoeffC_def]
  have h1 : 0 < m / Δt := div_pos hm hΔt
  have h2 : 0 ≤ c / 2 := by linarith
  have h3 : 0 ≤ k * Δt / 6 := by positivity
  linarith

/-- Explicit `ℝ`-linear equivalence between spring-mass-damper parameters `![m, c, k]` and
time-FEM stencil coefficients `![A, B, C]` for any `Δt ≠ 0`. -/
noncomputable def smdCoeffEquiv (Δt : ℝ) (hΔt : Δt ≠ 0) :
    (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun p := ![smdCoeffA Δt (p 0) (p 1) (p 2), smdCoeffB Δt (p 0) (p 1) (p 2),
    smdCoeffC Δt (p 0) (p 1) (p 2)]
  invFun q := ![((2 * (q 0) + 2 * (q 2) - (q 1)) * Δt) / 6,
    (q 2) - (q 0),
    ((q 0) + (q 1) + (q 2)) / Δt]
  left_inv p := by
    ext i; fin_cases i
    · simp; field_simp [hΔt]; ring
    · simp
    · simp; field_simp [hΔt]; ring
  right_inv q := by
    ext i; fin_cases i
    · simp; field_simp [hΔt]; ring
    · simp; field_simp [hΔt]; ring
    · simp; field_simp [hΔt]; ring
  map_add' p₁ p₂ := by
    ext i; fin_cases i <;> simp <;> ring
  map_smul' r p := by
    ext i; fin_cases i <;> simp <;> ring

theorem smdCoeffEquiv_def (Δt : ℝ) (hΔt : Δt ≠ 0) :
    (smdCoeffEquiv Δt hΔt : (Fin 3 → ℝ) → (Fin 3 → ℝ)) =
      fun p ↦ ![smdCoeffA Δt (p 0) (p 1) (p 2), smdCoeffB Δt (p 0) (p 1) (p 2),
        smdCoeffC Δt (p 0) (p 1) (p 2)] := by rfl

@[simp, grind =] theorem smdCoeffEquiv_apply (Δt : ℝ) (hΔt : Δt ≠ 0) (p : Fin 3 → ℝ) :
    smdCoeffEquiv Δt hΔt p =
      ![smdCoeffA Δt (p 0) (p 1) (p 2), smdCoeffB Δt (p 0) (p 1) (p 2),
        smdCoeffC Δt (p 0) (p 1) (p 2)] := by rfl

@[simp, grind =] theorem smdCoeffEquiv_symm_apply (Δt : ℝ) (hΔt : Δt ≠ 0) (q : Fin 3 → ℝ) :
    (smdCoeffEquiv Δt hΔt).symm q =
      ![((2 * q 0 + 2 * q 2 - q 1) * Δt) / 6, q 2 - q 0, (q 0 + q 1 + q 2) / Δt] := by rfl

/-- Scalar second-order ARNN update for the spring-mass-damper system:
`u^{t+1} = (f_t - A u^{t-1} - B u^t) / C`. -/
noncomputable def smdARNNStep (Δt m c k f_t uCurr uPrev : ℝ) : ℝ :=
  (f_t - smdCoeffA Δt m c k * uPrev - smdCoeffB Δt m c k * uCurr) / smdCoeffC Δt m c k

/-- Definitional formula for `smdARNNStep`. -/
theorem smdARNNStep_def (Δt m c k f_t uCurr uPrev : ℝ) :
    smdARNNStep Δt m c k f_t uCurr uPrev =
      (f_t - smdCoeffA Δt m c k * uPrev - smdCoeffB Δt m c k * uCurr) /
        smdCoeffC Δt m c k := by rfl

@[simp, grind =] theorem smdARNNStep_apply (Δt m c k f_t uCurr uPrev : ℝ) :
    smdARNNStep Δt m c k f_t uCurr uPrev =
      (f_t - smdCoeffA Δt m c k * uPrev - smdCoeffB Δt m c k * uCurr) /
        smdCoeffC Δt m c k := by rfl

/-- Step equivalence for the scalar spring-mass-damper ARNN update when `smdCoeffC ≠ 0`. -/
theorem smd_step_eq_arnn_iff {Δt m c k : ℝ} (hC : smdCoeffC Δt m c k ≠ 0)
    (f_t uPrev uCurr uNext : ℝ) :
    smdCoeffA Δt m c k * uPrev + smdCoeffB Δt m c k * uCurr +
        smdCoeffC Δt m c k * uNext = f_t ↔
      uNext = smdARNNStep Δt m c k f_t uCurr uPrev := by
  rw [smdARNNStep_def, eq_div_iff hC]; constructor <;> intro h <;> linarith

/-- L1 trajectory prediction loss
`∑ i, |uNext i - smdARNNStep Δt m c k (f i) (uCurr i) (uPrev i)|`. -/
noncomputable def smdL1Loss {M : ℕ} (Δt m c k : ℝ) (f uPrev uCurr uNext : Fin M → ℝ) : ℝ :=
  ∑ i : Fin M, |uNext i - smdARNNStep Δt m c k (f i) (uCurr i) (uPrev i)|

/-- Definitional formula for `smdL1Loss`. -/
theorem smdL1Loss_def {M : ℕ} (Δt m c k : ℝ) (f uPrev uCurr uNext : Fin M → ℝ) :
    smdL1Loss Δt m c k f uPrev uCurr uNext =
      ∑ i : Fin M, |uNext i - smdARNNStep Δt m c k (f i) (uCurr i) (uPrev i)| := by rfl

@[simp, grind =] theorem smdL1Loss_apply {M : ℕ} (Δt m c k : ℝ)
    (f uPrev uCurr uNext : Fin M → ℝ) :
    smdL1Loss Δt m c k f uPrev uCurr uNext =
      ∑ i : Fin M, |uNext i - smdARNNStep Δt m c k (f i) (uCurr i) (uPrev i)| := by rfl

/-- Zero L1 loss characterization: `smdL1Loss = 0` iff every step prediction is exact. -/
theorem smdL1Loss_eq_zero_iff {M : ℕ} (Δt m c k : ℝ) (f uPrev uCurr uNext : Fin M → ℝ) :
    smdL1Loss Δt m c k f uPrev uCurr uNext = 0 ↔
      ∀ i : Fin M, uNext i = smdARNNStep Δt m c k (f i) (uCurr i) (uPrev i) := by
  rw [smdL1Loss_def, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ abs_nonneg _]
  refine ⟨fun h i ↦ sub_eq_zero.mp (abs_eq_zero.mp (h i (Finset.mem_univ i))),
    fun h i _ ↦ abs_eq_zero.mpr (sub_eq_zero.mpr (h i))⟩

end SpringMassDamperAssembly

/-! ### 3. Assembled Nodal Forcing, Discrete Rollout, and Parameter Identifiability -/

section SpringMassDamperIdentifiability

/-- Assembled Galerkin temporal force at interior node `(n + 1) * Δt` obtained by summing
`smdElemForce` over the two adjacent time elements `[n * Δt, (n + 1) * Δt]` and
`[(n + 1) * Δt, (n + 2) * Δt]` against the temporal hat basis functions. -/
noncomputable def smdNodeForce (f₀ freq Δt : ℝ) (n : ℕ) : ℝ :=
  smdElemForce f₀ freq (n * Δt) ((n + 1) * Δt)
      (temporalHatRight (n * Δt) ((n + 1) * Δt)) +
    smdElemForce f₀ freq ((n + 1) * Δt) ((n + 2) * Δt)
      (temporalHatLeft ((n + 1) * Δt) ((n + 2) * Δt))
theorem smdNodeForce_def (f₀ freq Δt : ℝ) (n : ℕ) :
    smdNodeForce f₀ freq Δt n =
      smdElemForce f₀ freq (n * Δt) ((n + 1) * Δt)
          (temporalHatRight (n * Δt) ((n + 1) * Δt)) +
        smdElemForce f₀ freq ((n + 1) * Δt) ((n + 2) * Δt)
          (temporalHatLeft ((n + 1) * Δt) ((n + 2) * Δt)) := by rfl
@[simp, grind =] theorem smdNodeForce_apply (f₀ freq Δt : ℝ) (n : ℕ) :
    smdNodeForce f₀ freq Δt n =
      smdElemForce f₀ freq (n * Δt) ((n + 1) * Δt)
          (temporalHatRight (n * Δt) ((n + 1) * Δt)) +
        smdElemForce f₀ freq ((n + 1) * Δt) ((n + 2) * Δt)
          (temporalHatLeft ((n + 1) * Δt) ((n + 2) * Δt)) := by rfl

private lemma integral_affine_mul_sin {c₁ c₀ f₀ freq a b : ℝ} (hfreq : freq ≠ 0) :
    (∫ t in a..b, (c₁ * t + c₀) * f₀ * Real.sin (freq * t)) =
      -(f₀ / freq) * ((c₁ * b + c₀) * Real.cos (freq * b) -
        (c₁ * a + c₀) * Real.cos (freq * a)) +
        (c₁ * f₀ / freq ^ 2) * (Real.sin (freq * b) - Real.sin (freq * a)) := by
  let u : ℝ → ℝ := fun t ↦ c₁ * t + c₀
  let v : ℝ → ℝ := fun t ↦ -(f₀ / freq) * Real.cos (freq * t)
  have hu : ∀ t ∈ uIcc a b, HasDerivAt u c₁ t := fun t _ ↦
    (((hasDerivAt_id t).const_mul c₁).add (hasDerivAt_const t c₀)).congr_deriv (by ring)
  have hv : ∀ t ∈ uIcc a b, HasDerivAt v (f₀ * Real.sin (freq * t)) t := fun t _ ↦
    (((Real.hasDerivAt_cos (freq * t)).comp t
      ((hasDerivAt_id t).const_mul freq)).const_mul (-(f₀ / freq))).congr_deriv
      (by field_simp [hfreq])
  have hv_int : IntervalIntegrable (fun t ↦ f₀ * Real.sin (freq * t)) volume a b :=
    (continuous_const.mul (Real.continuous_sin.comp
      (continuous_const.mul continuous_id))).intervalIntegrable a b
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
    intervalIntegrable_const hv_int
  have hW_int : (∫ t in a..b, c₁ * v t) =
      -(c₁ * f₀ / freq ^ 2) * (Real.sin (freq * b) - Real.sin (freq * a)) := by
    let W : ℝ → ℝ := fun t ↦ -(c₁ * f₀ / freq ^ 2) * Real.sin (freq * t)
    have hW : ∀ t ∈ uIcc a b, HasDerivAt W (c₁ * v t) t := fun t _ ↦
      (((Real.hasDerivAt_sin (freq * t)).comp t
        ((hasDerivAt_id t).const_mul freq)).const_mul (-(c₁ * f₀ / freq ^ 2))).congr_deriv
        (by dsimp [v]; field_simp [hfreq])
    have hW_cont : Continuous (fun t ↦ c₁ * v t) :=
      continuous_const.mul (continuous_const.mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hW (hW_cont.intervalIntegrable a b)]
    dsimp [W]; ring
  have hlhs : (fun t ↦ (c₁ * t + c₀) * f₀ * Real.sin (freq * t)) =
      fun t ↦ u t * (f₀ * Real.sin (freq * t)) := by
    ext t; dsimp [u]; ring
  rw [hlhs, hibp, hW_int]
  dsimp [u, v]
  ring

/-- Closed-form integration-by-parts evaluation of the assembled Galerkin nodal force
`smdNodeForce f₀ freq Δt n`. -/
theorem smdNodeForce_eq {f₀ freq Δt : ℝ} (hfreq : freq ≠ 0) (hΔt : Δt ≠ 0) (n : ℕ) :
    smdNodeForce f₀ freq Δt n =
      f₀ * (2 * (1 - Real.cos (freq * Δt)) / (freq ^ 2 * Δt)) *
        Real.sin (freq * ((n + 1 : ℕ) * Δt)) := by
  have h1 : smdElemForce f₀ freq (n * Δt) ((n + 1) * Δt)
      (temporalHatRight (n * Δt) ((n + 1) * Δt)) =
      -(f₀ / freq) * Real.cos (freq * (((n : ℝ) + 1) * Δt)) +
        (f₀ / (freq ^ 2 * Δt)) *
          (Real.sin (freq * (((n : ℝ) + 1) * Δt)) - Real.sin (freq * ((n : ℝ) * Δt))) := by
    rw [smdElemForce_def]
    have hfn : (fun t ↦ temporalHatRight (n * Δt) ((n + 1) * Δt) t * f₀ * Real.sin (freq * t)) =
        fun t ↦ ((1 / Δt) * t + (-(n * Δt) / Δt)) * f₀ * Real.sin (freq * t) := by
      ext t; rw [temporalHatRight_apply]
      rw [show ((n : ℝ) + 1) * Δt - (n : ℝ) * Δt = Δt by ring]; ring
    rw [hfn, integral_affine_mul_sin hfreq]
    have hR : (1 / Δt) * (((n : ℝ) + 1) * Δt) + (-(n * Δt) / Δt) = 1 := by
      field_simp [hΔt]; ring
    have hL : (1 / Δt) * ((n : ℝ) * Δt) + (-(n * Δt) / Δt) = 0 := by
      field_simp [hΔt]; ring
    rw [hR, hL]
    field_simp [hfreq, hΔt]
    ring
  have h2 : smdElemForce f₀ freq ((n + 1) * Δt) ((n + 2) * Δt)
      (temporalHatLeft ((n + 1) * Δt) ((n + 2) * Δt)) =
      (f₀ / freq) * Real.cos (freq * (((n : ℝ) + 1) * Δt)) -
        (f₀ / (freq ^ 2 * Δt)) *
          (Real.sin (freq * (((n : ℝ) + 2) * Δt)) -
            Real.sin (freq * (((n : ℝ) + 1) * Δt))) := by
    rw [smdElemForce_def]
    have hfn : (fun t ↦ temporalHatLeft ((n + 1) * Δt) ((n + 2) * Δt) t * f₀ *
        Real.sin (freq * t)) =
        fun t ↦ ((-1 / Δt) * t + (((n + 2) * Δt) / Δt)) * f₀ * Real.sin (freq * t) := by
      ext t; rw [temporalHatLeft_apply]
      rw [show ((n : ℝ) + 2) * Δt - ((n : ℝ) + 1) * Δt = Δt by ring]; ring
    rw [hfn, integral_affine_mul_sin hfreq]
    have hR : (-1 / Δt) * (((n : ℝ) + 2) * Δt) + (((n + 2) * Δt) / Δt) = 0 := by
      field_simp [hΔt]; ring
    have hL : (-1 / Δt) * (((n : ℝ) + 1) * Δt) + (((n + 2) * Δt) / Δt) = 1 := by
      field_simp [hΔt]; ring
    rw [hR, hL]
    field_simp [hfreq, hΔt]
    ring
  have hs2 : Real.sin (freq * (((n : ℝ) + 2) * Δt)) =
      Real.sin (freq * (((n : ℝ) + 1) * Δt)) * Real.cos (freq * Δt) +
        Real.cos (freq * (((n : ℝ) + 1) * Δt)) * Real.sin (freq * Δt) := by
    rw [show freq * (((n : ℝ) + 2) * Δt) =
      freq * (((n : ℝ) + 1) * Δt) + freq * Δt by ring, Real.sin_add]
  have hs0 : Real.sin (freq * ((n : ℝ) * Δt)) =
      Real.sin (freq * (((n : ℝ) + 1) * Δt)) * Real.cos (freq * Δt) -
        Real.cos (freq * (((n : ℝ) + 1) * Δt)) * Real.sin (freq * Δt) := by
    rw [show freq * ((n : ℝ) * Δt) =
      freq * (((n : ℝ) + 1) * Δt) - freq * Δt by ring, Real.sin_sub]
  rw [smdNodeForce_def, h1, h2, hs2, hs0]
  push_cast
  field_simp [hfreq, hΔt]
  ring

/-- Discrete sequential second-order ARNN rollout for the spring-mass-damper system starting
from initial displacements `(u₀, u₁)` under discrete nodal forcing `f : ℕ → ℝ`. -/
noncomputable def smdRollout (m c k Δt u₀ u₁ : ℝ) (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => u₀
  | 1 => u₁
  | n + 2 => smdARNNStep Δt m c k (f n) (smdRollout m c k Δt u₀ u₁ f (n + 1))
      (smdRollout m c k Δt u₀ u₁ f n)
theorem smdRollout_def (m c k Δt u₀ u₁ : ℝ) (f : ℕ → ℝ) :
    smdRollout m c k Δt u₀ u₁ f 0 = u₀ ∧
      smdRollout m c k Δt u₀ u₁ f 1 = u₁ ∧
      ∀ n : ℕ, smdRollout m c k Δt u₀ u₁ f (n + 2) =
        smdARNNStep Δt m c k (f n) (smdRollout m c k Δt u₀ u₁ f (n + 1))
          (smdRollout m c k Δt u₀ u₁ f n) := ⟨by rfl, by rfl, fun _ ↦ by rfl⟩
@[simp, grind =] theorem smdRollout_zero (m c k Δt u₀ u₁ : ℝ) (f : ℕ → ℝ) :
    smdRollout m c k Δt u₀ u₁ f 0 = u₀ := by rfl
@[simp, grind =] theorem smdRollout_one (m c k Δt u₀ u₁ : ℝ) (f : ℕ → ℝ) :
    smdRollout m c k Δt u₀ u₁ f 1 = u₁ := by rfl
@[simp, grind =] theorem smdRollout_succ_succ (m c k Δt u₀ u₁ : ℝ) (f : ℕ → ℝ) (n : ℕ) :
    smdRollout m c k Δt u₀ u₁ f (n + 2) =
      smdARNNStep Δt m c k (f n) (smdRollout m c k Δt u₀ u₁ f (n + 1))
        (smdRollout m c k Δt u₀ u₁ f n) := by rfl

/-- The discrete rollout `smdRollout m c k Δt u₀ u₁ f` achieves zero L1 loss over any horizon
`M : ℕ`. -/
theorem smdL1Loss_smdRollout_eq_zero (M : ℕ) (m c k Δt u₀ u₁ : ℝ) (f : ℕ → ℝ) :
    let u := smdRollout m c k Δt u₀ u₁ f
    smdL1Loss Δt m c k (fun i : Fin M ↦ f i) (fun i : Fin M ↦ u i)
      (fun i : Fin M ↦ u (i + 1)) (fun i : Fin M ↦ u (i + 2)) = 0 := by
  intro u
  rw [smdL1Loss_eq_zero_iff]
  intro i
  rfl

/-- **Exact parameter identifiability**: if a 3-observation data matrix
`X = Matrix.of (fun i : Fin 3 ↦ ![uPrev i, uCurr i, uNext i])` is nonsingular (`IsUnit X`) and
both candidate parameter triples `(m₁, c₁, k₁)` and `(m₂, c₂, k₂)` yield `smdL1Loss = 0` with
nonzero leading coefficients `smdCoeffC ≠ 0`, then `(m₁, c₁, k₁) = (m₂, c₂, k₂)`. -/
theorem smd_param_identifiable {Δt : ℝ} (hΔt : Δt ≠ 0)
    (f uPrev uCurr uNext : Fin 3 → ℝ)
    (hX : IsUnit (Matrix.of fun i : Fin 3 ↦ ![uPrev i, uCurr i, uNext i]))
    {m₁ c₁ k₁ m₂ c₂ k₂ : ℝ}
    (hC₁ : smdCoeffC Δt m₁ c₁ k₁ ≠ 0) (hC₂ : smdCoeffC Δt m₂ c₂ k₂ ≠ 0)
    (hL₁ : smdL1Loss Δt m₁ c₁ k₁ f uPrev uCurr uNext = 0)
    (hL₂ : smdL1Loss Δt m₂ c₂ k₂ f uPrev uCurr uNext = 0) :
    m₁ = m₂ ∧ c₁ = c₂ ∧ k₁ = k₂ := by
  have he₁ := (smdL1Loss_eq_zero_iff Δt m₁ c₁ k₁ f uPrev uCurr uNext).mp hL₁
  have he₂ := (smdL1Loss_eq_zero_iff Δt m₂ c₂ k₂ f uPrev uCurr uNext).mp hL₂
  let X : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i ↦ ![uPrev i, uCurr i, uNext i]
  let q₁ : Fin 3 → ℝ := ![smdCoeffA Δt m₁ c₁ k₁, smdCoeffB Δt m₁ c₁ k₁, smdCoeffC Δt m₁ c₁ k₁]
  let q₂ : Fin 3 → ℝ := ![smdCoeffA Δt m₂ c₂ k₂, smdCoeffB Δt m₂ c₂ k₂, smdCoeffC Δt m₂ c₂ k₂]
  have hXq₁ : X *ᵥ q₁ = f := by
    ext i
    have hi := (smd_step_eq_arnn_iff hC₁ (f i) (uPrev i) (uCurr i) (uNext i)).mpr (he₁ i)
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, X, q₁, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linarith
  have hXq₂ : X *ᵥ q₂ = f := by
    ext i
    have hi := (smd_step_eq_arnn_iff hC₂ (f i) (uPrev i) (uCurr i) (uNext i)).mpr (he₂ i)
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, X, q₂, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linarith
  have hq : q₁ = q₂ := (Matrix.mulVec_injective_of_isUnit hX) (hXq₁.trans hXq₂.symm)
  let e := smdCoeffEquiv Δt hΔt
  have hp₁ : e ![m₁, c₁, k₁] = q₁ := by simp [e, q₁]
  have hp₂ : e ![m₂, c₂, k₂] = q₂ := by simp [e, q₂]
  have hp : ![m₁, c₁, k₁] = ![m₂, c₂, k₂] := e.injective (hp₁.trans (hq.trans hp₂.symm))
  exact ⟨congr_fun hp 0, congr_fun hp 1, congr_fun hp 2⟩

/-- General 3-step rollout identifiability: if the 3-step Hankel matrix built from
`u = smdRollout m c k Δt u₀ u₁ f` has nonzero determinant, then any candidate `(m', c', k')`
with `smdCoeffC Δt m' c' k' ≠ 0` achieving zero 3-step L1 loss satisfies `(m', c', k') =
  (m, c, k)`. -/
theorem smd_rollout_threeStep_identifiable {Δt m c k u₀ u₁ : ℝ} (hΔt : Δt ≠ 0)
    (f : ℕ → ℝ)
    (hdet : (Matrix.of fun i : Fin 3 ↦
      ![smdRollout m c k Δt u₀ u₁ f i, smdRollout m c k Δt u₀ u₁ f (i + 1),
        smdRollout m c k Δt u₀ u₁ f (i + 2)]).det ≠ 0)
    {m' c' k' : ℝ} (hC' : smdCoeffC Δt m' c' k' ≠ 0)
    (hL' : smdL1Loss Δt m' c' k' (fun i : Fin 3 ↦ f i)
      (fun i : Fin 3 ↦ smdRollout m c k Δt u₀ u₁ f i)
      (fun i : Fin 3 ↦ smdRollout m c k Δt u₀ u₁ f (i + 1))
      (fun i : Fin 3 ↦ smdRollout m c k Δt u₀ u₁ f (i + 2)) = 0) :
    m' = m ∧ c' = c ∧ k' = k := by
  let u := smdRollout m c k Δt u₀ u₁ f
  have hX : IsUnit (Matrix.of fun i : Fin 3 ↦ ![u i, u (i + 1), u (i + 2)]) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hdet)
  have hL : smdL1Loss Δt m c k (fun i : Fin 3 ↦ f i)
      (fun i : Fin 3 ↦ u i) (fun i : Fin 3 ↦ u (i + 1)) (fun i : Fin 3 ↦ u (i + 2)) = 0 :=
    smdL1Loss_smdRollout_eq_zero 3 m c k Δt u₀ u₁ f
  exact smd_param_identifiable hΔt (fun i : Fin 3 ↦ f i)
    (fun i : Fin 3 ↦ u i) (fun i : Fin 3 ↦ u (i + 1)) (fun i : Fin 3 ↦ u (i + 2))
    hX hC' (by
      intro hC0
      have h0 : u 2 = 0 := by
        rw [show u 2 = smdARNNStep Δt m c k (f 0) (u 1) (u 0) from rfl,
          smdARNNStep_def, hC0, div_zero]
      have h1 : u 3 = 0 := by
        rw [show u 3 = smdARNNStep Δt m c k (f 1) (u 2) (u 1) from rfl,
          smdARNNStep_def, hC0, div_zero]
      have h2 : u 4 = 0 := by
        rw [show u 4 = smdARNNStep Δt m c k (f 2) (u 3) (u 2) from rfl,
          smdARNNStep_def, hC0, div_zero]
      have hcol : (Matrix.of fun i : Fin 3 ↦ ![u i, u (i + 1), u (i + 2)]).det = 0 := by
        rw [Matrix.det_fin_three]
        simp [Matrix.of_apply, h0, h1, h2]
      exact hdet hcol) hL' hL

private lemma det_fin3_eq (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℝ) :
    (Matrix.of ![![a00, a01, a02], ![a10, a11, a12], ![a20, a21, a22]]).det =
      a00 * (a11 * a22 - a12 * a21) - a01 * (a10 * a22 - a12 * a20) +
        a02 * (a10 * a21 - a11 * a20) := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma sin_three_mul_eq (θ : ℝ) :
    Real.sin (3 * θ) = Real.sin θ * (4 * Real.cos θ ^ 2 - 1) := by
  have h1 : Real.sin (3 * θ) = Real.sin (2 * θ + θ) := by ring_nf
  rw [h1, Real.sin_add, Real.sin_two_mul, Real.cos_two_mul]
  ring

private lemma nodeForce_first_three {f₀ freq Δt : ℝ} (hfreq : freq ≠ 0) (hΔt : Δt ≠ 0) :
    let w := smdNodeForce f₀ freq Δt 0
    let x := Real.cos (freq * Δt)
    smdNodeForce f₀ freq Δt 0 = w ∧
      smdNodeForce f₀ freq Δt 1 = 2 * w * x ∧
      smdNodeForce f₀ freq Δt 2 = w * (4 * x ^ 2 - 1) := by
  intro w x
  refine ⟨rfl, ?_, ?_⟩
  · dsimp [w, x]
    rw [smdNodeForce_eq hfreq hΔt 1, smdNodeForce_eq hfreq hΔt 0]
    rw [show freq * (((1 + 1 : ℕ) : ℝ) * Δt) = 2 * (freq * Δt) by push_cast; ring,
      show freq * (((0 + 1 : ℕ) : ℝ) * Δt) = freq * Δt by push_cast; ring, Real.sin_two_mul]
    ring
  · dsimp [w, x]
    rw [smdNodeForce_eq hfreq hΔt 2, smdNodeForce_eq hfreq hΔt 0]
    rw [show freq * (((2 + 1 : ℕ) : ℝ) * Δt) = 3 * (freq * Δt) by push_cast; ring,
      show freq * (((0 + 1 : ℕ) : ℝ) * Δt) = freq * Δt by push_cast; ring, sin_three_mul_eq]
    ring

private lemma nodeForce_zero_bounds {Δt : ℝ} (hΔt_pos : 0 < Δt) (hΔt_le : Δt ≤ 1 / 10) :
    let θ := 2 * Real.pi * Δt
    let w := smdNodeForce 10 (2 * Real.pi) Δt 0
    0 < w ∧ w ≤ 10 * Δt ∧ 1 - θ ^ 2 / 2 ≤ Real.cos θ ∧ Real.cos θ ≤ 1 := by
  intro θ w
  have hpi_lt : Real.pi < 4 := by linarith [Real.pi_lt_d2]
  have hfreq_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hθ_pos : 0 < θ := by dsimp [θ]; positivity
  have hθ_lt_one : θ < 1 := by dsimp [θ]; nlinarith
  have hθ_lt_pi : θ < Real.pi := by linarith [Real.pi_gt_d2]
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi
  have hcos_le : Real.cos θ ≤ 1 - 2 / Real.pi ^ 2 * θ ^ 2 :=
    Real.cos_le_one_sub_mul_cos_sq (by rw [abs_of_pos hθ_pos]; exact hθ_lt_pi.le)
  have h1mcos_lb : 8 * Δt ^ 2 ≤ 1 - Real.cos θ := by
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have heq : 2 / Real.pi ^ 2 * θ ^ 2 = 8 * Δt ^ 2 := by
      dsimp [θ]; field_simp [hpi_ne]; ring
    linarith
  have hw_eq : w = 10 * (2 * (1 - Real.cos θ) / ((2 * Real.pi) ^ 2 * Δt)) * Real.sin θ := by
    dsimp [w, θ]
    rw [smdNodeForce_eq hfreq_ne hΔt_pos.ne' 0]
    simp
  have hw_pos : 0 < w := by
    rw [hw_eq]
    have hnum_pos : 0 < 2 * (1 - Real.cos θ) := by nlinarith [sq_pos_of_pos hΔt_pos]
    have hden_pos : 0 < (2 * Real.pi) ^ 2 * Δt := by positivity
    exact mul_pos (mul_pos (by norm_num) (div_pos hnum_pos hden_pos)) hsin_pos
  have hcos_lb : 1 - θ ^ 2 / 2 ≤ Real.cos θ := Real.one_sub_sq_div_two_le_cos
  have hw_le : w ≤ 10 * Δt := by
    rw [hw_eq]
    have h1mcos_ub : 1 - Real.cos θ ≤ 2 * Real.pi ^ 2 * Δt ^ 2 := by
      have heq : θ ^ 2 / 2 = 2 * Real.pi ^ 2 * Δt ^ 2 := by dsimp [θ]; ring
      linarith
    have hfac_le : 2 * (1 - Real.cos θ) / ((2 * Real.pi) ^ 2 * Δt) ≤ Δt := by
      rw [div_le_iff₀ (by positivity)]
      calc 2 * (1 - Real.cos θ) ≤ 2 * (2 * Real.pi ^ 2 * Δt ^ 2) := by linarith
        _ = Δt * ((2 * Real.pi) ^ 2 * Δt) := by ring
    have hfac_nonneg : 0 ≤ 10 * (2 * (1 - Real.cos θ) / ((2 * Real.pi) ^ 2 * Δt)) := by
      have : 0 ≤ 1 - Real.cos θ := by linarith [Real.cos_le_one θ]
      positivity
    calc 10 * (2 * (1 - Real.cos θ) / ((2 * Real.pi) ^ 2 * Δt)) * Real.sin θ
        ≤ 10 * (2 * (1 - Real.cos θ) / ((2 * Real.pi) ^ 2 * Δt)) * 1 :=
          mul_le_mul_of_nonneg_left (Real.sin_le_one θ) hfac_nonneg
      _ ≤ 10 * Δt := by linarith
  exact ⟨hw_pos, hw_le, hcos_lb, Real.cos_le_one θ⟩

private lemma smd_paper_mesh_summary {M : ℕ} (hM : 3 ≤ M) {Δt : ℝ} (hΔt : 0 < Δt)
    (hdet : (Matrix.of fun i : Fin 3 ↦
      ![smdRollout 1 10 100 Δt 1 (1 + Δt) (smdNodeForce 10 (2 * Real.pi) Δt) i,
        smdRollout 1 10 100 Δt 1 (1 + Δt) (smdNodeForce 10 (2 * Real.pi) Δt) (i + 1),
        smdRollout 1 10 100 Δt 1 (1 + Δt) (smdNodeForce 10 (2 * Real.pi) Δt) (i + 2)]).det ≠ 0)
    (hf0_pos : 0 < smdNodeForce 10 (2 * Real.pi) Δt 0) :
    let f : ℕ → ℝ := smdNodeForce 10 (2 * Real.pi) Δt
    let u : ℕ → ℝ := smdRollout 1 10 100 Δt 1 (1 + Δt) f
    0 < smdCoeffC Δt 1 10 100 ∧
      smdCoeffA Δt 1 10 100 ≠ smdCoeffC Δt 1 10 100 ∧
      0 < f 0 ∧
      smdL1Loss Δt 1 10 100 (fun i : Fin M ↦ f i) (fun i : Fin M ↦ u i)
        (fun i : Fin M ↦ u (i + 1)) (fun i : Fin M ↦ u (i + 2)) = 0 ∧
      (∀ m' c' k', smdCoeffC Δt m' c' k' ≠ 0 →
        smdL1Loss Δt m' c' k' (fun i : Fin 3 ↦ f i) (fun i : Fin 3 ↦ u i)
          (fun i : Fin 3 ↦ u (i + 1)) (fun i : Fin 3 ↦ u (i + 2)) = 0 →
        m' = 1 ∧ c' = 10 ∧ k' = 100) ∧
      (∀ m' c' k', smdCoeffC Δt m' c' k' ≠ 0 →
        smdL1Loss Δt m' c' k' (fun i : Fin M ↦ f i) (fun i : Fin M ↦ u i)
          (fun i : Fin M ↦ u (i + 1)) (fun i : Fin M ↦ u (i + 2)) = 0 →
        m' = 1 ∧ c' = 10 ∧ k' = 100) := by
  intro f u
  have hC : 0 < smdCoeffC Δt 1 10 100 :=
    smdCoeffC_pos hΔt (by norm_num) (by norm_num) (by norm_num)
  have hAC : smdCoeffA Δt 1 10 100 ≠ smdCoeffC Δt 1 10 100 := by
    rw [ne_eq, smdCoeffA_eq_smdCoeffC_iff]; norm_num
  have hL_full : smdL1Loss Δt 1 10 100 (fun i : Fin M ↦ f i) (fun i : Fin M ↦ u i)
      (fun i : Fin M ↦ u (i + 1)) (fun i : Fin M ↦ u (i + 2)) = 0 :=
    smdL1Loss_smdRollout_eq_zero M 1 10 100 Δt 1 (1 + Δt) f
  have h3step : ∀ m' c' k', smdCoeffC Δt m' c' k' ≠ 0 →
      smdL1Loss Δt m' c' k' (fun i : Fin 3 ↦ f i) (fun i : Fin 3 ↦ u i)
        (fun i : Fin 3 ↦ u (i + 1)) (fun i : Fin 3 ↦ u (i + 2)) = 0 →
      m' = 1 ∧ c' = 10 ∧ k' = 100 :=
    fun m' c' k' hC' hL' ↦ smd_rollout_threeStep_identifiable hΔt.ne' f hdet hC' hL'
  refine ⟨hC, hAC, hf0_pos, hL_full, h3step, fun m' c' k' hC' hL' ↦ ?_⟩
  rw [smdL1Loss_eq_zero_iff] at hL'
  refine h3step m' c' k' hC' ((smdL1Loss_eq_zero_iff _ _ _ _ _ _ _ _).mpr fun i ↦ ?_)
  exact hL' ⟨i.val, by omega⟩

private lemma smd_paper_mesh_det_ne_zero {Δt A B C u₁_val c₀ c₁ c₂ d₀ d₁ e₀ x_min w_max : ℝ}
    (hΔt_pos : 0 < Δt) (hΔt_le : Δt ≤ 1 / 10)
    (hA : smdCoeffA Δt 1 10 100 = A) (hB : smdCoeffB Δt 1 10 100 = B)
    (hC : smdCoeffC Δt 1 10 100 = C) (hu₁ : 1 + Δt = u₁_val)
    (hx_lb : x_min ≤ Real.cos (2 * Real.pi * Δt))
    (hw_ub : smdNodeForce 10 (2 * Real.pi) Δt 0 ≤ w_max)
    (hpoly : ∀ w x : ℝ,
      let u2 := (w - A * 1 - B * u₁_val) / C
      let u3 := (2 * w * x - A * u₁_val - B * u2) / C
      let u4 := (w * (4 * x ^ 2 - 1) - A * u2 - B * u3) / C
      (1 * (u2 * u4 - u3 ^ 2) - u₁_val * (u₁_val * u4 - u3 * u2) +
        u2 * (u₁_val * u3 - u2 ^ 2)) =
        w * (c₀ + c₁ * x - c₂ * x ^ 2 + w * (d₁ * x - d₀) - e₀ * w ^ 2))
    (hneg : ∀ w x : ℝ, 0 < w → w ≤ w_max → x_min ≤ x → x ≤ 1 →
      c₀ + c₁ * x - c₂ * x ^ 2 + w * (d₁ * x - d₀) - e₀ * w ^ 2 < 0) :
    (Matrix.of fun i : Fin 3 ↦
      ![smdRollout 1 10 100 Δt 1 (1 + Δt) (smdNodeForce 10 (2 * Real.pi) Δt) i,
        smdRollout 1 10 100 Δt 1 (1 + Δt) (smdNodeForce 10 (2 * Real.pi) Δt) (i + 1),
        smdRollout 1 10 100 Δt 1 (1 + Δt) (smdNodeForce 10 (2 * Real.pi) Δt) (i + 2)]).det ≠ 0 := by
  have hfreq_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  obtain ⟨hw_pos, _, _, hcos_ub⟩ := nodeForce_zero_bounds hΔt_pos hΔt_le
  obtain ⟨hf0, hf1, hf2⟩ :=
    nodeForce_first_three (f₀ := 10) (freq := 2 * Real.pi) hfreq_ne hΔt_pos.ne'
  set w : ℝ := smdNodeForce 10 (2 * Real.pi) Δt 0
  set x : ℝ := Real.cos (2 * Real.pi * Δt)
  let f : ℕ → ℝ := smdNodeForce 10 (2 * Real.pi) Δt
  let u : ℕ → ℝ := smdRollout 1 10 100 Δt 1 (1 + Δt) f
  have hmat_eq : (Matrix.of fun i : Fin 3 ↦ ![u i, u (i + 1), u (i + 2)]) =
      Matrix.of ![![u 0, u 1, u 2], ![u 1, u 2, u 3], ![u 2, u 3, u 4]] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hu0 : u 0 = 1 := rfl
  have hu1 : u 1 = u₁_val := by dsimp [u]; rw [smdRollout_one, hu₁]
  have hu2 : u 2 = (w - A * 1 - B * u₁_val) / C := by
    change smdARNNStep Δt 1 10 100 (f 0) (u 1) (u 0) = _
    dsimp [f]; rw [smdARNNStep_def, hf0, hA, hB, hC, hu0, hu1]
  have hu3 : u 3 = (2 * w * x - A * u₁_val - B * u 2) / C := by
    change smdARNNStep Δt 1 10 100 (f 1) (u 2) (u 1) = _
    dsimp [f]; rw [smdARNNStep_def, hf1, hA, hB, hC, hu1]
  have hu4 : u 4 = (w * (4 * x ^ 2 - 1) - A * u 2 - B * u 3) / C := by
    change smdARNNStep Δt 1 10 100 (f 2) (u 3) (u 2) = _
    dsimp [f]; rw [smdARNNStep_def, hf2, hA, hB, hC]
  have hdet_eq : (Matrix.of fun i : Fin 3 ↦ ![u i, u (i + 1), u (i + 2)]).det =
      w * (c₀ + c₁ * x - c₂ * x ^ 2 + w * (d₁ * x - d₀) - e₀ * w ^ 2) := by
    rw [hmat_eq, det_fin3_eq, hu4, hu3, hu2, hu1, hu0]
    simpa [sq] using hpoly w x
  rw [hdet_eq]
  exact (mul_neg_of_pos_of_neg hw_pos (hneg w x hw_pos hw_ub hx_lb hcos_ub)).ne

/-- **Genuine rollout parameter identifiability on the 150-element benchmark mesh**:
starting from the paper's initial conditions `u₀ = 1`, `u₁ = 1 + Δt` (`u(0) = 1, u'(0) = 1`) with
`m = 1, c = 10, k = 100, f₀ = 10, ω = 2π`, `Δt = 3 / 150` (150 elements spanning `T = 3`), and
assembled Galerkin forcing `f = smdNodeForce f₀ ω Δt` wired through `smdElemForce`, the genuine
rollout `u = smdRollout m c k Δt u₀ u₁ f` achieves zero L1 loss across all 149 interior steps and
uniquely identifies `(m', c', k') = (1, 10, 100)` from either the 3-step window or the full
150-element trajectory. -/
theorem smd_param_identifiable_paper_params :
    let Δt : ℝ := 3 / 150
    let m : ℝ := 1
    let c : ℝ := 10
    let k : ℝ := 100
    let f₀ : ℝ := 10
    let freq : ℝ := 2 * Real.pi
    let u₀ : ℝ := 1
    let u₁ : ℝ := 1 + Δt
    let f : ℕ → ℝ := smdNodeForce f₀ freq Δt
    let u : ℕ → ℝ := smdRollout m c k Δt u₀ u₁ f
    (150 : ℝ) * Δt = 3 ∧
      0 < smdCoeffC Δt m c k ∧
      smdCoeffA Δt m c k ≠ smdCoeffC Δt m c k ∧
      0 < f 0 ∧
      smdL1Loss Δt m c k (fun i : Fin 149 ↦ f i) (fun i : Fin 149 ↦ u i)
        (fun i : Fin 149 ↦ u (i + 1)) (fun i : Fin 149 ↦ u (i + 2)) = 0 ∧
      (∀ m' c' k', smdCoeffC Δt m' c' k' ≠ 0 →
        smdL1Loss Δt m' c' k' (fun i : Fin 3 ↦ f i) (fun i : Fin 3 ↦ u i)
          (fun i : Fin 3 ↦ u (i + 1)) (fun i : Fin 3 ↦ u (i + 2)) = 0 →
        m' = m ∧ c' = c ∧ k' = k) ∧
      (∀ m' c' k', smdCoeffC Δt m' c' k' ≠ 0 →
        smdL1Loss Δt m' c' k' (fun i : Fin 149 ↦ f i) (fun i : Fin 149 ↦ u i)
          (fun i : Fin 149 ↦ u (i + 1)) (fun i : Fin 149 ↦ u (i + 2)) = 0 →
        m' = m ∧ c' = c ∧ k' = k) := by
  dsimp only
  have hΔt : (0 : ℝ) < 3 / 150 := by norm_num
  obtain ⟨hw_pos, hw_le, hcos_lb, _⟩ := nodeForce_zero_bounds (Δt := 3 / 150) hΔt (by norm_num)
  have hpi_lt : Real.pi < 4 := by linarith [Real.pi_lt_d2]
  have hθ_ub : 2 * Real.pi * (3 / 150) < 4 / 25 := by nlinarith
  have hx_lb : (617 / 625 : ℝ) ≤ Real.cos (2 * Real.pi * (3 / 150)) := by
    have hsq : (2 * Real.pi * (3 / 150)) ^ 2 < (4 / 25 : ℝ) ^ 2 := by nlinarith [Real.pi_pos]
    linarith
  have hw_ub : smdNodeForce 10 (2 * Real.pi) (3 / 150) 0 ≤ 1 / 5 := by linarith
  have hdet_ne := smd_paper_mesh_det_ne_zero (Δt := 3 / 150)
    (A := 136 / 3) (B := -296 / 3) (C := 166 / 3) (u₁_val := 51 / 50)
    (c₀ := 76347 / 571787000) (c₁ := 941613 / 357366875) (c₂ := 25449 / 8611250)
    (d₀ := 22041 / 57178700) (d₁ := 4797 / 28589350) (e₀ := 27 / 4574296)
    (x_min := 617 / 625) (w_max := 1 / 5) hΔt (by norm_num)
    (by rw [smdCoeffA_def]; norm_num) (by rw [smdCoeffB_def]; norm_num)
    (by rw [smdCoeffC_def]; norm_num) (by norm_num) hx_lb hw_ub
    (fun w x ↦ by ring) (fun w x hw hw1 hx hx1 ↦ by
      have hx2 : (617 / 625 : ℝ) ^ 2 ≤ x ^ 2 := by nlinarith
      have hw2 : 0 ≤ w ^ 2 := sq_nonneg w
      have hq : w * ((4797 / 28589350 : ℝ) * x - 22041 / 57178700) ≤ 0 := by nlinarith
      linarith)
  exact ⟨by norm_num, smd_paper_mesh_summary (M := 149) (by omega) hΔt hdet_ne hw_pos⟩

/-- **Genuine rollout parameter identifiability on the coarse 50-element benchmark mesh**:
starting from `u₀ = 1`, `u₁ = 1 + Δt` with `m = 1, c = 10, k = 100, f₀ = 10, ω = 2π`,
`Δt = 3 / 50` (50 elements spanning `T = 3`), and assembled Galerkin forcing
`f = smdNodeForce f₀ ω Δt`, the genuine rollout `u = smdRollout m c k Δt u₀ u₁ f` achieves
zero L1 loss across all 49 interior steps and uniquely identifies `(m', c', k') = (1, 10, 100)`. -/
theorem smd_param_identifiable_coarse_mesh :
    let Δt : ℝ := 3 / 50
    let m : ℝ := 1
    let c : ℝ := 10
    let k : ℝ := 100
    let f₀ : ℝ := 10
    let freq : ℝ := 2 * Real.pi
    let u₀ : ℝ := 1
    let u₁ : ℝ := 1 + Δt
    let f : ℕ → ℝ := smdNodeForce f₀ freq Δt
    let u : ℕ → ℝ := smdRollout m c k Δt u₀ u₁ f
    (50 : ℝ) * Δt = 3 ∧
      0 < smdCoeffC Δt m c k ∧
      smdCoeffA Δt m c k ≠ smdCoeffC Δt m c k ∧
      0 < f 0 ∧
      smdL1Loss Δt m c k (fun i : Fin 49 ↦ f i) (fun i : Fin 49 ↦ u i)
        (fun i : Fin 49 ↦ u (i + 1)) (fun i : Fin 49 ↦ u (i + 2)) = 0 ∧
      (∀ m' c' k', smdCoeffC Δt m' c' k' ≠ 0 →
        smdL1Loss Δt m' c' k' (fun i : Fin 3 ↦ f i) (fun i : Fin 3 ↦ u i)
          (fun i : Fin 3 ↦ u (i + 1)) (fun i : Fin 3 ↦ u (i + 2)) = 0 →
        m' = m ∧ c' = c ∧ k' = k) ∧
      (∀ m' c' k', smdCoeffC Δt m' c' k' ≠ 0 →
        smdL1Loss Δt m' c' k' (fun i : Fin 49 ↦ f i) (fun i : Fin 49 ↦ u i)
          (fun i : Fin 49 ↦ u (i + 1)) (fun i : Fin 49 ↦ u (i + 2)) = 0 →
        m' = m ∧ c' = c ∧ k' = k) := by
  dsimp only
  have hΔt : (0 : ℝ) < 3 / 50 := by norm_num
  obtain ⟨hw_pos, hw_le, hcos_lb, _⟩ := nodeForce_zero_bounds (Δt := 3 / 50) hΔt (by norm_num)
  have hpi_lt : Real.pi < 4 := by linarith [Real.pi_lt_d2]
  have hθ_ub : 2 * Real.pi * (3 / 50) < 12 / 25 := by nlinarith
  have hx_lb : (553 / 625 : ℝ) ≤ Real.cos (2 * Real.pi * (3 / 50)) := by
    have hsq : (2 * Real.pi * (3 / 50)) ^ 2 < (12 / 25 : ℝ) ^ 2 := by nlinarith [Real.pi_pos]
    linarith
  have hw_ub : smdNodeForce 10 (2 * Real.pi) (3 / 50) 0 ≤ 3 / 5 := by linarith
  have hdet_ne := smd_paper_mesh_det_ne_zero (Δt := 3 / 50)
    (A := 38 / 3) (B := -88 / 3) (C := 68 / 3) (u₁_val := 53 / 50)
    (c₀ := 118827 / 19652000) (c₁ := 435699 / 12282500) (c₂ := 39609 / 722500)
    (d₀ := 4797 / 1965200) (d₁ := 3159 / 982600) (e₀ := 27 / 314432)
    (x_min := 553 / 625) (w_max := 3 / 5) hΔt (by norm_num)
    (by rw [smdCoeffA_def]; norm_num) (by rw [smdCoeffB_def]; norm_num)
    (by rw [smdCoeffC_def]; norm_num) (by norm_num) hx_lb hw_ub
    (fun w x ↦ by ring) (fun w x hw hw1 hx hx1 ↦ by
      have hx2 : (553 / 625 : ℝ) ^ 2 ≤ x ^ 2 := by nlinarith
      have hw2 : 0 ≤ w ^ 2 := sq_nonneg w
      have hq : w * ((3159 / 982600 : ℝ) * x - 4797 / 1965200) ≤
          (3 / 5 : ℝ) * (3159 / 982600 - 4797 / 1965200) := by
        have h1 : (3159 / 982600 : ℝ) * x - 4797 / 1965200 ≤
            3159 / 982600 - 4797 / 1965200 := by linarith
        nlinarith
      linarith)
  exact ⟨by norm_num, smd_paper_mesh_summary (M := 49) (by omega) hΔt hdet_ne hw_pos⟩

/-- Sharpness of the nonzero forcing assumption: under homogeneous forcing `f = 0`, scaling all
parameters `(m, c, k) ↦ (α m, α c, α k)` by any `α ≠ 0` leaves `smdARNNStep` unchanged. -/
theorem smdARNNStep_zero_forcing_scale_invariant {Δt m c k α : ℝ} (hα : α ≠ 0)
    (uCurr uPrev : ℝ) :
    smdARNNStep Δt (α * m) (α * c) (α * k) 0 uCurr uPrev =
      smdARNNStep Δt m c k 0 uCurr uPrev := by
  simp only [smdARNNStep_def, smdCoeffA_def, smdCoeffB_def, smdCoeffC_def]
  have hA : α * m / Δt - α * c / 2 + α * k * Δt / 6 = α * (m / Δt - c / 2 + k * Δt / 6) := by
    ring
  have hB : -2 * (α * m) / Δt + 2 * (α * k) * Δt / 3 = α * (-2 * m / Δt + 2 * k * Δt / 3) := by
    ring
  have hC : α * m / Δt + α * c / 2 + α * k * Δt / 6 = α * (m / Δt + c / 2 + k * Δt / 6) := by
    ring
  rw [hA, hB, hC, show 0 - α * (m / Δt - c / 2 + k * Δt / 6) * uPrev -
      α * (-2 * m / Δt + 2 * k * Δt / 3) * uCurr =
      α * (0 - (m / Δt - c / 2 + k * Δt / 6) * uPrev -
        (-2 * m / Δt + 2 * k * Δt / 3) * uCurr) by ring]
  exact mul_div_mul_left _ _ hα

end SpringMassDamperIdentifiability

end Papers.arxiv_2211_16610
