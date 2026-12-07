module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felisia Angela Chiarello, Andrea Tosin,
   "Macroscopic limits of non-local kinetic descriptions of vehicular traffic", arXiv:2206.00914
   (v1), https://arxiv.org/abs/2206.00914, DOI: https://doi.org/10.3934/krm.2022038. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_00914.Defs
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Optimal Speed Dynamics and Non-Local First-Order Macroscopic Limit

This module formalizes Section 2 (`sect:optimal.speed`) of Chiarello and Tosin:
1. Physical consistency (`0 ≤ a ≤ 1`) of the discrete-time optimal speed particle update
   (`eq:OV_particle.1`).
2. Strong and weak Povzner-type collisional operators (`eq:Q`, `eq:Q.weak`) and exact equality
   via the one-dimensional change of variables `v' = v + a (𝒱(ρ(x_*)) - v)` with Jacobian
   `J = 1 - a` for `a ∈ [0, 1)`.
3. Collisional invariants: mass conservation (`φ ≡ 1`, `eq:int.Q`) and first-moment relaxation
   (`φ(v) = v`, `eq:int.vQ`).
4. Hyperbolic scaling conservation law (`eq:feps-cons.law`), local Maxwellian equilibrium
   `Q(f⁰, f⁰) = 0` (`eq:local.Maxwellian`) giving the closure for `u⁰`, and the resulting
   first-order conservation law with non-local reflected-kernel flux (`eq:1st_order.non-local`).
5. Comparison with heuristic non-local first-order traffic models (`eq:M2`, `eq:M3`, and the
   Sopasakis–Katsoulakis model in Remark 2.3).

## Main declarations

- `ovParticleStep_mem_Icc`, `ovParticleStep_mem_Icc_iff`: Physical consistency (`V_{t+Δt} ∈ [0, 1]`)
  iff `a ∈ [0, 1]` on `[0, 1]` (`eq:OV_particle.1`).
- `ovKineticOperator`, `ovWeakKineticOperator`: Strong (`eq:Q`) and weak (`eq:Q.weak`) Povzner
  collisional operators for optimal speed dynamics.
- `integral_mul_ovKineticOperator_eq_weak`: Exact equivalence of strong and weak formulations for
  arbitrary observables `φ` under `a ∈ [0, 1)` and `𝒱(ρ) ∈ [0, 1]`.
- `integral_ovKineticOperator_one_eq_zero`, `integral_ovWeakKineticOperator_one_eq_zero`: Mass
  conservation (`φ ≡ 1` is a collisional invariant, `eq:int.Q`).
- `integral_id_mul_ovWeakKineticOperator`: First-moment relaxation identity (`eq:int.vQ`).
- `ovScaledConservationLaw`: Hyperbolic scaling conservation law `∂_t ρ^ε + ∂_x (ρ^ε u^ε) = 0`
  derived from the scaled kinetic PDE (`eq:kinetic.strong.eps-1st.ord`, `eq:feps-cons.law`).
- `ovLocalMaxwellian_meanSpeed_eq`: Local Maxwellian condition `Q(f⁰, f⁰) = 0` implies the closure
  formula `u⁰(x) = (B̃ * (ρ⁰ 𝒱(ρ⁰)))(x) / (B̃ * ρ⁰)(x)` (`eq:local.Maxwellian`).
- `ovHydrodynamicLimit_flux`, `ovHydrodynamicLimit_conservationLaw`: Equivalence of the scaled
  continuity equation under the local Maxwellian closure with the non-local first-order
  conservation law (`eq:1st_order.non-local`).
- `nonLocalFluxModelOne`, `nonLocalFluxModelTwo`, `nonLocalFluxModelThree`, `nonLocalFluxSopasakis`:
  Flux operators for Model 1 (`eq:1st_order.non-local`), Model 2 (`eq:M2`), Model 3 (`eq:M3`), and
  the exponential look-ahead model of Remark 2.3.

## Source correspondence

- `CfTa-kinetic_nonlocal.tex` (`arXiv:2206.00914v2`), Section 2:
  `eq:OV_particle.1`, `eq:OV_particle.2`, `eq:Q`, `eq:int.OV`, `eq:kinetic.strong.eps-1st.ord`,
  `eq:Q.weak`, `eq:int.Q`, `eq:int.vQ`, `eq:feps-cons.law`, `eq:local.Maxwellian`,
  `eq:1st_order.non-local`, `eq:M2`, `eq:M3`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2206_00914

open MeasureTheory Set Filter
open scoped Topology

/-! ### Physical Consistency of Optimal Speed Particle Dynamics (`eq:OV_particle.1`) -/

/-- For `a ∈ [0, 1]`, `v ∈ [0, 1]`, and `vOpt ∈ [0, 1]`, the post-interaction speed
`ovParticleStep` stays in `[0, 1]` (`eq:OV_particle.1`). -/
theorem ovParticleStep_mem_Icc (dt a vOpt : ℝ) (theta : Bool) (x v : ℝ)
    (ha : a ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) (hvOpt : vOpt ∈ Icc (0 : ℝ) 1) :
    (ovParticleStep dt a vOpt theta (x, v)).2 ∈ Icc (0 : ℝ) 1 := by
  simp only [ovParticleStep_apply]
  cases theta
  · simpa using hv
  · simp only [↓reduceIte, mul_one]
    have hrew : v + a * (vOpt - v) = (1 - a) * v + a * vOpt := by ring
    rw [hrew]
    constructor <;> nlinarith [ha.1, ha.2, hv.1, hv.2, hvOpt.1, hvOpt.2]

/-- Physical consistency characterization (`eq:OV_particle.1`): `0 ≤ a ≤ 1` is necessary and
sufficient for `(ovParticleStep dt a vOpt theta (x, v)).2 ∈ [0, 1]` for all `theta`,
`v ∈ [0, 1]`, and `vOpt ∈ [0, 1]`. -/
theorem ovParticleStep_mem_Icc_iff (dt a x : ℝ) :
    (∀ (theta : Bool) (v vOpt : ℝ),
      v ∈ Icc (0 : ℝ) 1 → vOpt ∈ Icc (0 : ℝ) 1 →
      (ovParticleStep dt a vOpt theta (x, v)).2 ∈ Icc (0 : ℝ) 1) ↔ a ∈ Icc (0 : ℝ) 1 := by
  constructor
  · intro h
    simpa [ovParticleStep_apply] using h true 0 1 (by norm_num) (by norm_num)
  · intro ha theta v vOpt hv hvOpt
    exact ovParticleStep_mem_Icc dt a vOpt theta x v ha hv hvOpt

/-! ### Strong and Weak Povzner Collisional Operators (`eq:Q`, `eq:Q.weak`) -/

/-- Strong Povzner-type collisional operator for optimal speed dynamics (`eq:Q`), with Jacobian
`J = 1 - a` and phase-space indicator restricting the pre-interaction velocity `'v` to `[0, 1]`. -/
noncomputable def ovKineticOperator (B V : ℝ → ℝ) (a : ℝ) (f : ℝ → ℝ → ℝ) (x v : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ xStar : ℝ, ∫ vStar in (0 : ℝ)..1,
    B (xStar - x) *
      ((1 / (1 - a)) *
          ((Icc (0 : ℝ) 1).indicator (f x) (ovInverseVel a (V (velDensity f xStar)) v)) *
          f xStar vStar - f x v * f xStar vStar)

lemma ovKineticOperator_def (B V : ℝ → ℝ) (a : ℝ) (f : ℝ → ℝ → ℝ) (x v : ℝ) :
    ovKineticOperator B V a f x v =
      (1 / 2 : ℝ) * ∫ xStar : ℝ, ∫ vStar in (0 : ℝ)..1,
        B (xStar - x) *
          ((1 / (1 - a)) *
              ((Icc (0 : ℝ) 1).indicator (f x) (ovInverseVel a (V (velDensity f xStar)) v)) *
              f xStar vStar - f x v * f xStar vStar) := rfl

/-- Weak form of the optimal speed collisional operator tested against `φ : ℝ → ℝ` (`eq:Q.weak`). -/
noncomputable def ovWeakKineticOperator (B V : ℝ → ℝ) (a : ℝ) (f : ℝ → ℝ → ℝ)
    (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ xStar : ℝ, ∫ vStar in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
    B (xStar - x) * (φ (ovDirectVel a (V (velDensity f xStar)) v) - φ v) *
      f x v * f xStar vStar

lemma ovWeakKineticOperator_def (B V : ℝ → ℝ) (a : ℝ) (f : ℝ → ℝ → ℝ)
    (φ : ℝ → ℝ) (x : ℝ) :
    ovWeakKineticOperator B V a f φ x =
      (1 / 2 : ℝ) * ∫ xStar : ℝ, ∫ vStar in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
        B (xStar - x) * (φ (ovDirectVel a (V (velDensity f xStar)) v) - φ v) *
          f x v * f xStar vStar := rfl

/-- Change-of-variables identity on `[0, 1]` for `v ↦ v + a (vOpt - v)` (`eq:int.OV`): for
`a ∈ [0, 1)` and `vOpt ∈ [0, 1]`, substituting `v = ovDirectVel a vOpt w` transforms the gain
integral over `[0, 1]` with Jacobian `1 / (1 - a)` into
`∫ w in 0..1, φ (ovDirectVel a vOpt w) * g w`. -/
lemma ovGainIntegral_change_of_vars {a vOpt : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hvOpt : vOpt ∈ Icc (0 : ℝ) 1) (φ g : ℝ → ℝ) :
    (∫ v in (0 : ℝ)..1,
        φ v * ((1 / (1 - a)) * (Icc (0 : ℝ) 1).indicator g (ovInverseVel a vOpt v))) =
      ∫ w in (0 : ℝ)..1, φ (ovDirectVel a vOpt w) * g w := by
  simp only [ovInverseVel_apply, ovDirectVel_apply]
  exact linearGainIntegral_change_of_vars ha0 ha1 hvOpt φ g

/-- Equivalence of strong and weak Povzner collisional operators (`eq:Q` = `eq:Q.weak`): for any
observable `φ`, forward-looking kernel `B`, optimal speed `V`, parameter `a ∈ [0, 1)`, and
distribution `f` with `velDensity f x_* ≥ 0`, integrating `φ(v) Q(f, f)(x, v)` over `v ∈ [0, 1]`
equals `ovWeakKineticOperator B V a f φ x` (`eq:Q.weak`). -/
theorem integral_mul_ovKineticOperator_eq_weak {B V : ℝ → ℝ} {a : ℝ} {f : ℝ → ℝ → ℝ}
    {x : ℝ} {φ : ℝ → ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hV : IsOptimalSpeed V) (hρ_nn : ∀ xStar : ℝ, 0 ≤ velDensity f xStar)
    (hgain : ∀ xStar : ℝ,
      IntervalIntegrable
        (fun v ↦ φ v * ((1 / (1 - a)) *
          (Icc (0 : ℝ) 1).indicator (f x) (ovInverseVel a (V (velDensity f xStar)) v)))
        volume 0 1)
    (hloss : IntervalIntegrable (fun v ↦ φ v * f x v) volume 0 1)
    (hpost : ∀ xStar : ℝ,
      IntervalIntegrable (fun v ↦ φ (ovDirectVel a (V (velDensity f xStar)) v) * f x v) volume 0 1)
    (hswap1 : Integrable
      (Function.uncurry fun v xStar : ℝ ↦
        φ v * ∫ vStar in (0 : ℝ)..1,
          B (xStar - x) * ((1 / (1 - a)) *
            (Icc (0 : ℝ) 1).indicator (f x) (ovInverseVel a (V (velDensity f xStar)) v) *
            f xStar vStar - f x v * f xStar vStar))
      ((volume.restrict (uIoc 0 1)).prod volume))
    (hswap2 : ∀ xStar : ℝ, Integrable
      (fun p : ℝ × ℝ ↦
        φ p.1 * (B (xStar - x) * ((1 / (1 - a)) *
          (Icc (0 : ℝ) 1).indicator (f x) (ovInverseVel a (V (velDensity f xStar)) p.1) *
          f xStar p.2 - f x p.1 * f xStar p.2)))
      ((volume.restrict (Ioc 0 1)).prod (volume.restrict (Ioc 0 1)))) :
    (∫ v in (0 : ℝ)..1, φ v * ovKineticOperator B V a f x v) =
      ovWeakKineticOperator B V a f φ x := by
  simp only [ovKineticOperator_def]
  have hpull (v : ℝ) :
      φ v * ((1 / 2 : ℝ) * ∫ xStar : ℝ, ∫ vStar in (0 : ℝ)..1, B (xStar - x) *
        ((1 / (1 - a)) * (Icc (0 : ℝ) 1).indicator (f x)
          (ovInverseVel a (V (velDensity f xStar)) v) * f xStar vStar - f x v * f xStar vStar)) =
      (1 / 2 : ℝ) * ∫ xStar : ℝ, φ v * ∫ vStar in (0 : ℝ)..1, B (xStar - x) *
        ((1 / (1 - a)) * (Icc (0 : ℝ) 1).indicator (f x)
          (ovInverseVel a (V (velDensity f xStar)) v) * f xStar vStar - f x v * f xStar vStar) := by
    rw [← mul_assoc, mul_comm (φ v) (1 / 2 : ℝ), mul_assoc, ← integral_const_mul]
  simp_rw [hpull]
  rw [intervalIntegral.integral_const_mul, ovWeakKineticOperator_def]
  congr 1
  rw [intervalIntegral_integral_swap hswap1]
  refine integral_congr_ae (ae_of_all _ fun xStar ↦ ?_)
  dsimp only
  have hpush (v : ℝ) :
      φ v * ∫ vStar in (0 : ℝ)..1, B (xStar - x) * ((1 / (1 - a)) *
        (Icc (0 : ℝ) 1).indicator (f x) (ovInverseVel a (V (velDensity f xStar)) v) *
        f xStar vStar - f x v * f xStar vStar) =
      ∫ vStar in (0 : ℝ)..1, φ v * (B (xStar - x) * ((1 / (1 - a)) *
        (Icc (0 : ℝ) 1).indicator (f x) (ovInverseVel a (V (velDensity f xStar)) v) *
        f xStar vStar - f x v * f xStar vStar)) :=
    (intervalIntegral.integral_const_mul _ _).symm
  simp_rw [hpush]
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  rw [integral_integral_swap (hswap2 xStar)]
  refine setIntegral_congr_fun measurableSet_Ioc fun vStar _ ↦ ?_
  rw [← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_of_le zero_le_one]
  have hfact1 :
      (fun v ↦ φ v * (B (xStar - x) * ((1 / (1 - a)) *
        (Icc (0 : ℝ) 1).indicator (f x) (ovInverseVel a (V (velDensity f xStar)) v) *
        f xStar vStar - f x v * f xStar vStar))) =
      (fun v ↦ (B (xStar - x) * f xStar vStar) *
        (φ v * ((1 / (1 - a)) *
          (Icc (0 : ℝ) 1).indicator (f x) (ovInverseVel a (V (velDensity f xStar)) v)) -
         φ v * f x v)) := by
    ext v; ring
  have hfact2 :
      (fun v ↦ B (xStar - x) * (φ (ovDirectVel a (V (velDensity f xStar)) v) - φ v) *
        f x v * f xStar vStar) =
      (fun v ↦ (B (xStar - x) * f xStar vStar) *
        (φ (ovDirectVel a (V (velDensity f xStar)) v) * f x v - φ v * f x v)) := by
    ext v; ring
  rw [hfact1, hfact2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (hgain xStar) hloss,
    intervalIntegral.integral_sub (hpost xStar) hloss,
    ovGainIntegral_change_of_vars ha0 ha1 (hV _ (hρ_nn xStar)) φ (f x)]

/-! ### Collisional Invariants and Relaxation of the Mean Speed (`eq:int.Q`, `eq:int.vQ`) -/

private lemma intervalIntegrable_ovGain {a vOpt : ℝ} (ha1 : a < 1) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume 0 1) :
    IntervalIntegrable
      (fun v ↦ (1 / (1 - a)) * (Icc (0 : ℝ) 1).indicator g (ovInverseVel a vOpt v))
      volume 0 1 := by
  have h1ane : 1 - a ≠ 0 := (sub_pos.mpr ha1).ne'
  have hg_int : Integrable ((Icc (0 : ℝ) 1).indicator g) volume :=
    (((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hg).congr_set_ae
      Ioc_ae_eq_Icc.symm).integrable_indicator measurableSet_Icc
  have h1 := (hg_int.intervalIntegrable
    (a := -a * vOpt / (1 - a)) (b := (1 - a * vOpt) / (1 - a))).comp_mul_left
    (c := 1 / (1 - a))
  have hlo : (-a * vOpt / (1 - a)) / (1 / (1 - a)) = -a * vOpt := by field_simp [h1ane]
  have hhi : ((1 - a * vOpt) / (1 - a)) / (1 / (1 - a)) = 1 - a * vOpt := by field_simp [h1ane]
  rw [hlo, hhi] at h1
  have h2 := h1.comp_sub_right (a * vOpt)
  have h0' : -a * vOpt + a * vOpt = 0 := by ring
  have h1' : (1 - a * vOpt) + a * vOpt = 1 := by ring
  rw [h0', h1'] at h2
  have h3 := h2.const_mul (1 / (1 - a))
  have heq :
      (fun v ↦ (1 / (1 - a)) * (Icc (0 : ℝ) 1).indicator g ((1 / (1 - a)) * (v - a * vOpt))) =
      (fun v ↦ (1 / (1 - a)) * (Icc (0 : ℝ) 1).indicator g (ovInverseVel a vOpt v)) := by
    ext v; congr 2; simp only [ovInverseVel_apply]; field_simp [h1ane]; ring
  rw [heq] at h3
  exact h3

/-- Mass conservation: `φ ≡ 1` is a collisional invariant of `ovWeakKineticOperator`, so
`∫₀¹ Q(f, f)(x, v) dv = 0` (`eq:int.Q`). -/
theorem integral_ovWeakKineticOperator_one_eq_zero (B V : ℝ → ℝ) (a : ℝ) (f : ℝ → ℝ → ℝ)
    (x : ℝ) :
    ovWeakKineticOperator B V a f (fun _ ↦ 1) x = 0 := by
  simp [ovWeakKineticOperator_def]

/-- Mass conservation for the strong Povzner collisional operator (`eq:int.Q`):
`∫₀¹ Q(f, f)(x, v) dv = 0` via `integral_mul_ovKineticOperator_eq_weak` with `φ ≡ 1`. -/
theorem integral_ovKineticOperator_one_eq_zero {B V : ℝ → ℝ} {a : ℝ} {f : ℝ → ℝ → ℝ} {x : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hV : IsOptimalSpeed V) (hρ_nn : ∀ xStar : ℝ, 0 ≤ velDensity f xStar)
    (hf0 : IntervalIntegrable (f x) volume 0 1)
    (hswap1 : Integrable
      (Function.uncurry fun v xStar : ℝ ↦
        ∫ vStar in (0 : ℝ)..1,
          B (xStar - x) * ((1 / (1 - a)) *
            (Icc (0 : ℝ) 1).indicator (f x) (ovInverseVel a (V (velDensity f xStar)) v) *
            f xStar vStar - f x v * f xStar vStar))
      ((volume.restrict (uIoc 0 1)).prod volume))
    (hswap2 : ∀ xStar : ℝ, Integrable
      (fun p : ℝ × ℝ ↦
        B (xStar - x) * ((1 / (1 - a)) *
          (Icc (0 : ℝ) 1).indicator (f x) (ovInverseVel a (V (velDensity f xStar)) p.1) *
          f xStar p.2 - f x p.1 * f xStar p.2))
      ((volume.restrict (Ioc 0 1)).prod (volume.restrict (Ioc 0 1)))) :
    (∫ v in (0 : ℝ)..1, ovKineticOperator B V a f x v) = 0 := by
  have heq :
      (∫ v in (0 : ℝ)..1, ovKineticOperator B V a f x v) =
      ∫ v in (0 : ℝ)..1, (1 : ℝ) * ovKineticOperator B V a f x v := by
    simp only [one_mul]
  rw [heq, integral_mul_ovKineticOperator_eq_weak ha0 ha1 hV hρ_nn
    (fun _ ↦ by simpa only [one_mul] using intervalIntegrable_ovGain ha1 hf0)
    (by simpa only [one_mul] using hf0)
    (fun _ ↦ by simpa only [one_mul] using hf0)
    (by simpa only [one_mul] using hswap1)
    (fun xStar ↦ by simpa only [one_mul] using hswap2 xStar)]
  exact integral_ovWeakKineticOperator_one_eq_zero B V a f x

/-- First-moment relaxation identity (`eq:int.vQ`): testing the optimal speed weak collisional
operator against `φ(v) = v` yields
`(a / 2) * ρ(x) * ∫ x_*, B(x_* - x) ρ(x_*) (𝒱(ρ(x_*)) - u(x))`. -/
theorem integral_id_mul_ovWeakKineticOperator {B V : ℝ → ℝ} {a : ℝ} {f : ℝ → ℝ → ℝ} {x : ℝ}
    (hρx : velDensity f x ≠ 0)
    (hf0 : IntervalIntegrable (f x) volume 0 1)
    (hf1 : IntervalIntegrable (fun v ↦ v * f x v) volume 0 1) :
    ovWeakKineticOperator B V a f id x =
      (a / 2 : ℝ) * velDensity f x *
        ∫ xStar : ℝ, B (xStar - x) * velDensity f xStar *
          (V (velDensity f xStar) - velMeanSpeed f x) := by
  rw [ovWeakKineticOperator_def]
  have hinner (xStar : ℝ) :
      (∫ vStar in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, B (xStar - x) *
        (id (ovDirectVel a (V (velDensity f xStar)) v) - id v) * f x v * f xStar vStar) =
      a * (B (xStar - x) * velDensity f xStar *
        (V (velDensity f xStar) * velDensity f x - velMomentum f x)) := by
    have hv_eval (vStar : ℝ) :
        (∫ v in (0 : ℝ)..1, B (xStar - x) *
          (id (ovDirectVel a (V (velDensity f xStar)) v) - id v) * f x v * f xStar vStar) =
        (a * B (xStar - x) * f xStar vStar) *
          (V (velDensity f xStar) * velDensity f x - velMomentum f x) := by
      have hrew :
          (fun v ↦ B (xStar - x) * (id (ovDirectVel a (V (velDensity f xStar)) v) - id v) *
            f x v * f xStar vStar) =
          (fun v ↦ (a * B (xStar - x) * f xStar vStar) *
            (V (velDensity f xStar) * f x v - v * f x v)) := by
        ext v; simp only [id_eq, ovDirectVel_apply]; ring
      rw [hrew, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (hf0.const_mul _) hf1,
        intervalIntegral.integral_const_mul, ← velDensity_def, ← velMomentum_def]
    simp_rw [hv_eval]
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, ← velDensity_def]
    ring
  simp_rw [hinner, integral_const_mul]
  have hmean :
      (∫ xStar : ℝ, B (xStar - x) * velDensity f xStar *
        (V (velDensity f xStar) * velDensity f x - velMomentum f x)) =
      velDensity f x * ∫ xStar : ℝ,
        B (xStar - x) * velDensity f xStar * (V (velDensity f xStar) - velMeanSpeed f x) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun xStar ↦ ?_)
    linear_combination B (xStar - x) * velDensity f xStar * (velDensity_mul_velMeanSpeed hρx)
  rw [hmean]
  ring

/-! ### Scaled Conservation Law, Local Maxwellian Closure & Hydrodynamic Limit
(`eq:feps-cons.law`, `eq:local.Maxwellian`, `eq:1st_order.non-local`) -/

/-- Hyperbolic scaling conservation law (`eq:feps-cons.law`): if `(x, t) ↦ fEps x v t` satisfies
the scaled Povzner kinetic equation `∂_t f^ε + v ∂_x f^ε = (1 / ε) Q(f^ε, f^ε)`
(`eq:kinetic.strong.eps-1st.ord`) for `v ∈ (0, 1]` with `ε ≠ 0` and dominated parametric
differentiation hypotheses for `t` near `t₀` and `x` near `x₀`, then
`∂_t ρ^ε(x₀, t₀) + ∂_x (ρ^ε u^ε)(x₀, t₀) = 0`. -/
theorem ovScaledConservationLaw {B V : ℝ → ℝ} {a eps : ℝ} (fEps : ℝ → ℝ → ℝ → ℝ)
    (df_t df_x : ℝ → ℝ → ℝ → ℝ) (bound_t bound_x : ℝ → ℝ) {t₀ x₀ : ℝ} {s_t s_x : Set ℝ}
    (ha0 : 0 ≤ a) (ha1 : a < 1) (heps : eps ≠ 0)
    (hV : IsOptimalSpeed V)
    (hρ_nn : ∀ xStar : ℝ, 0 ≤ velDensity (fun y w ↦ fEps y w t₀) xStar)
    (hs_t : s_t ∈ 𝓝 t₀)
    (hf_t_meas : ∀ᶠ τ in 𝓝 t₀,
      AEStronglyMeasurable (fun v ↦ fEps x₀ v τ) (volume.restrict (Ioc 0 1)))
    (hf0 : IntervalIntegrable (fun v ↦ fEps x₀ v t₀) volume 0 1)
    (hdf_t_meas : AEStronglyMeasurable (fun v ↦ df_t x₀ v t₀) (volume.restrict (Ioc 0 1)))
    (ht_bound : ∀ᵐ v ∂(volume.restrict (Ioc 0 1)), ∀ τ ∈ s_t, ‖df_t x₀ v τ‖ ≤ bound_t v)
    (hbound_t_int : IntervalIntegrable bound_t volume 0 1)
    (ht_diff : ∀ᵐ v ∂(volume.restrict (Ioc 0 1)), ∀ τ ∈ s_t,
      HasDerivAt (fun q ↦ fEps x₀ v q) (df_t x₀ v τ) τ)
    (hs_x : s_x ∈ 𝓝 x₀)
    (hf_x_meas : ∀ᶠ y in 𝓝 x₀,
      AEStronglyMeasurable (fun v ↦ fEps y v t₀) (volume.restrict (Ioc 0 1)))
    (hdf_x_meas : AEStronglyMeasurable (fun v ↦ df_x x₀ v t₀) (volume.restrict (Ioc 0 1)))
    (hx_bound : ∀ᵐ v ∂(volume.restrict (Ioc 0 1)), ∀ y ∈ s_x, ‖df_x y v t₀‖ ≤ bound_x v)
    (hbound_x_int : IntervalIntegrable bound_x volume 0 1)
    (hx_diff : ∀ᵐ v ∂(volume.restrict (Ioc 0 1)), ∀ y ∈ s_x,
      HasDerivAt (fun z ↦ fEps z v t₀) (df_x y v t₀) y)
    (hswap1 : Integrable
      (Function.uncurry fun v xStar : ℝ ↦
        ∫ vStar in (0 : ℝ)..1,
          B (xStar - x₀) * ((1 / (1 - a)) *
            (Icc (0 : ℝ) 1).indicator (fun w ↦ fEps x₀ w t₀)
              (ovInverseVel a (V (velDensity (fun y w ↦ fEps y w t₀) xStar)) v) *
            fEps xStar vStar t₀ - fEps x₀ v t₀ * fEps xStar vStar t₀))
      ((volume.restrict (uIoc 0 1)).prod volume))
    (hswap2 : ∀ xStar : ℝ, Integrable
      (fun p : ℝ × ℝ ↦
        B (xStar - x₀) * ((1 / (1 - a)) *
          (Icc (0 : ℝ) 1).indicator (fun w ↦ fEps x₀ w t₀)
            (ovInverseVel a (V (velDensity (fun y w ↦ fEps y w t₀) xStar)) p.1) *
          fEps xStar p.2 t₀ - fEps x₀ p.1 t₀ * fEps xStar p.2 t₀))
      ((volume.restrict (Ioc 0 1)).prod (volume.restrict (Ioc 0 1))))
    (hpde : ∀ v ∈ Ioc (0 : ℝ) 1,
      df_t x₀ v t₀ + v * df_x x₀ v t₀ =
        (1 / eps) * ovKineticOperator B V a (fun y w ↦ fEps y w t₀) x₀ v) :
    deriv (fun τ ↦ velDensity (fun y v ↦ fEps y v τ) x₀) t₀ +
      deriv (fun y ↦ velMomentum (fun z v ↦ fEps z v t₀) y) x₀ = 0 := by
  have hvf0 : IntervalIntegrable (fun v ↦ v * fEps x₀ v t₀) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hf0 ⊢
    refine hf0.norm.mono' (measurable_id.aestronglyMeasurable.mul hf0.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    rw [norm_mul, Real.norm_of_nonneg hv.1.le]
    exact mul_le_of_le_one_left (norm_nonneg _) hv.2
  have hvdf_x_meas : AEStronglyMeasurable (fun v ↦ v * df_x x₀ v t₀) (volume.restrict (Ioc 0 1)) :=
    measurable_id.aestronglyMeasurable.mul hdf_x_meas
  have hvx_bound :
      ∀ᵐ v ∂(volume.restrict (Ioc 0 1)), ∀ y ∈ s_x, ‖v * df_x y v t₀‖ ≤ bound_x v := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hx_bound] with v hv hbd y hy
    rw [norm_mul, Real.norm_of_nonneg hv.1.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) hv.2).trans (hbd y hy)
  have hd_t : HasDerivAt (fun τ ↦ velDensity (fun y v ↦ fEps y v τ) x₀)
      (∫ v in (0 : ℝ)..1, df_t x₀ v t₀) t₀ := by
    simpa only [velDensity_def] using hasDerivAt_intervalIntegral_zero_one hs_t hf_t_meas hf0
      hdf_t_meas ht_bound hbound_t_int ht_diff
  have hd_x : HasDerivAt (fun y ↦ velMomentum (fun z v ↦ fEps z v t₀) y)
      (∫ v in (0 : ℝ)..1, v * df_x x₀ v t₀) x₀ := by
    have hvf_meas : ∀ᶠ y in 𝓝 x₀,
        AEStronglyMeasurable (fun v ↦ v * fEps y v t₀) (volume.restrict (Ioc 0 1)) :=
      hf_x_meas.mono fun _ hy ↦ measurable_id.aestronglyMeasurable.mul hy
    have hvx_diff : ∀ᵐ v ∂(volume.restrict (Ioc 0 1)), ∀ y ∈ s_x,
        HasDerivAt (fun z ↦ v * fEps z v t₀) (v * df_x y v t₀) y := by
      filter_upwards [hx_diff] with v hv y hy using (hv y hy).const_mul v
    simpa only [velMomentum_def] using hasDerivAt_intervalIntegral_zero_one hs_x hvf_meas hvf0
      hvdf_x_meas hvx_bound hbound_x_int hvx_diff
  have hdf_t_int : IntervalIntegrable (fun v ↦ df_t x₀ v t₀) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hbound_t_int ⊢
    refine hbound_t_int.mono' hdf_t_meas ?_
    filter_upwards [ht_bound] with v hv using hv t₀ (mem_of_mem_nhds hs_t)
  have hdf_x_int : IntervalIntegrable (fun v ↦ v * df_x x₀ v t₀) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hbound_x_int ⊢
    refine hbound_x_int.mono' hvdf_x_meas ?_
    filter_upwards [hvx_bound] with v hv using hv x₀ (mem_of_mem_nhds hs_x)
  have hmul :
      eps * (deriv (fun τ ↦ velDensity (fun y v ↦ fEps y v τ) x₀) t₀ +
        deriv (fun y ↦ velMomentum (fun z v ↦ fEps z v t₀) y) x₀) = 0 := by
    rw [hd_t.deriv, hd_x.deriv, ← intervalIntegral.integral_add hdf_t_int hdf_x_int,
      ← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one,
      setIntegral_congr_fun measurableSet_Ioc (fun v hv ↦ by
        rw [hpde v hv, ← mul_assoc, mul_one_div_cancel heps, one_mul]),
      ← intervalIntegral.integral_of_le zero_le_one]
    exact integral_ovKineticOperator_one_eq_zero ha0 ha1 hV hρ_nn hf0 hswap1 hswap2
  exact (mul_eq_zero.mp hmul).resolve_left heps

/-- Local Maxwellian closure (`eq:local.Maxwellian`): if `a ≠ 0`, `ρ⁰(x) ≠ 0`, `(B̃ * ρ⁰)(x) ≠ 0`,
and the first moment of `Q(f⁰, f⁰)` vanishes at `x`, then the limit mean speed `u⁰(x)` equals
`(B̃ * (ρ⁰ 𝒱(ρ⁰)))(x) / (B̃ * ρ⁰)(x)`. -/
theorem ovLocalMaxwellian_meanSpeed_eq {B V : ℝ → ℝ} {a : ℝ} {f0 : ℝ → ℝ → ℝ} {x : ℝ}
    (ha : a ≠ 0) (hρx : velDensity f0 x ≠ 0)
    (hf0 : IntervalIntegrable (f0 x) volume 0 1)
    (hf1 : IntervalIntegrable (fun v ↦ v * f0 x v) volume 0 1)
    (hInt1 : Integrable (fun xStar ↦ B (xStar - x) * velDensity f0 xStar * V (velDensity f0 xStar))
      volume)
    (hInt2 : Integrable (fun xStar ↦ B (xStar - x) * velDensity f0 xStar) volume)
    (hden : (convolution (reflectKernel B) (velDensity f0)
      (ContinuousLinearMap.mul ℝ ℝ) volume) x ≠ 0)
    (hmaxw : ovWeakKineticOperator B V a f0 id x = 0) :
    velMeanSpeed f0 x =
      (convolution (reflectKernel B) (fun y ↦ velDensity f0 y * V (velDensity f0 y))
        (ContinuousLinearMap.mul ℝ ℝ) volume) x /
      (convolution (reflectKernel B) (velDensity f0)
        (ContinuousLinearMap.mul ℝ ℝ) volume) x := by
  rw [integral_id_mul_ovWeakKineticOperator hρx hf0 hf1] at hmaxw
  have hint0 := (mul_eq_zero.mp hmaxw).resolve_left (mul_ne_zero (div_ne_zero ha two_ne_zero) hρx)
  have hrew :
      (fun xStar ↦ B (xStar - x) * velDensity f0 xStar *
        (V (velDensity f0 xStar) - velMeanSpeed f0 x)) =
      (fun xStar ↦ B (xStar - x) * velDensity f0 xStar * V (velDensity f0 xStar) -
        (B (xStar - x) * velDensity f0 xStar) * velMeanSpeed f0 x) := by
    ext xStar; ring
  rw [hrew, integral_sub hInt1 (hInt2.mul_const _), integral_mul_const, sub_eq_zero] at hint0
  simp only [reflectKernel_convolution_apply] at hden ⊢
  rw [eq_div_iff hden]
  have hnum : (∫ xStar : ℝ, B (xStar - x) * (velDensity f0 xStar * V (velDensity f0 xStar))) =
      ∫ xStar : ℝ, B (xStar - x) * velDensity f0 xStar * V (velDensity f0 xStar) :=
    integral_congr_ae (ae_of_all _ fun xStar ↦ by ring)
  rw [hnum, hint0, mul_comm]

/-- Non-local flux of the derived first-order macroscopic model (`eq:1st_order.non-local`):
`F₁(ρ)(x) = ρ(x) * ((B̃ * (ρ 𝒱(ρ)))(x) / (B̃ * ρ)(x))`. -/
noncomputable def nonLocalFluxModelOne (B V ρ : ℝ → ℝ) (x : ℝ) : ℝ :=
  ρ x *
    ((convolution (reflectKernel B) (fun y ↦ ρ y * V (ρ y))
      (ContinuousLinearMap.mul ℝ ℝ) volume) x /
     (convolution (reflectKernel B) ρ (ContinuousLinearMap.mul ℝ ℝ) volume) x)

lemma nonLocalFluxModelOne_def (B V ρ : ℝ → ℝ) (x : ℝ) :
    nonLocalFluxModelOne B V ρ x =
      ρ x *
        ((convolution (reflectKernel B) (fun y ↦ ρ y * V (ρ y))
          (ContinuousLinearMap.mul ℝ ℝ) volume) x /
         (convolution (reflectKernel B) ρ (ContinuousLinearMap.mul ℝ ℝ) volume) x) := rfl

/-- Under the local Maxwellian closure (`eq:local.Maxwellian`), the momentum `∫₀¹ v f⁰(x, v) dv`
in the continuity equation (`eq:feps-cons.law`) coincides with `nonLocalFluxModelOne B V ρ⁰ x`
(`eq:1st_order.non-local`). -/
theorem ovHydrodynamicLimit_flux {B V : ℝ → ℝ} {a : ℝ} {f0 : ℝ → ℝ → ℝ} {x : ℝ}
    (ha : a ≠ 0) (hρx : velDensity f0 x ≠ 0)
    (hf0 : IntervalIntegrable (f0 x) volume 0 1)
    (hf1 : IntervalIntegrable (fun v ↦ v * f0 x v) volume 0 1)
    (hInt1 : Integrable (fun xStar ↦ B (xStar - x) * velDensity f0 xStar * V (velDensity f0 xStar))
      volume)
    (hInt2 : Integrable (fun xStar ↦ B (xStar - x) * velDensity f0 xStar) volume)
    (hden : (convolution (reflectKernel B) (velDensity f0)
      (ContinuousLinearMap.mul ℝ ℝ) volume) x ≠ 0)
    (hmaxw : ovWeakKineticOperator B V a f0 id x = 0) :
    velMomentum f0 x = nonLocalFluxModelOne B V (velDensity f0) x := by
  rw [← velDensity_mul_velMeanSpeed hρx,
    ovLocalMaxwellian_meanSpeed_eq ha hρx hf0 hf1 hInt1 hInt2 hden hmaxw,
    nonLocalFluxModelOne_def]

/-- Non-local first-order conservation law (`eq:1st_order.non-local`): if `f0` satisfies the limit
continuity equation `∂_t ρ⁰ + ∂_x (ρ⁰ u⁰) = 0` at `(x₀, t₀)` and the local Maxwellian closure
`Q(f⁰, f⁰) = 0` holds in a spatial neighborhood of `x₀` (with `a ≠ 0`, `ρ⁰ ≠ 0`, `(B̃ * ρ⁰) ≠ 0`,
and integrability near `x₀`), then `∂_t ρ⁰(x₀, t₀) + ∂_x (F₁(ρ⁰))(x₀) = 0`. -/
theorem ovHydrodynamicLimit_conservationLaw {B V : ℝ → ℝ} {a : ℝ} {f0 : ℝ → ℝ → ℝ → ℝ}
    {x₀ t₀ : ℝ}
    (ha : a ≠ 0)
    (hcont :
      deriv (fun τ ↦ velDensity (fun y v ↦ f0 y v τ) x₀) t₀ +
        deriv (fun y ↦ velMomentum (fun z v ↦ f0 z v t₀) y) x₀ = 0)
    (hρ : ∀ᶠ y in 𝓝 x₀, velDensity (fun z v ↦ f0 z v t₀) y ≠ 0)
    (hf0 : ∀ᶠ y in 𝓝 x₀, IntervalIntegrable (fun v ↦ f0 y v t₀) volume 0 1)
    (hf1 : ∀ᶠ y in 𝓝 x₀, IntervalIntegrable (fun v ↦ v * f0 y v t₀) volume 0 1)
    (hInt1 : ∀ᶠ y in 𝓝 x₀,
      Integrable (fun xStar ↦ B (xStar - y) * velDensity (fun z v ↦ f0 z v t₀) xStar *
        V (velDensity (fun z v ↦ f0 z v t₀) xStar)) volume)
    (hInt2 : ∀ᶠ y in 𝓝 x₀,
      Integrable (fun xStar ↦ B (xStar - y) * velDensity (fun z v ↦ f0 z v t₀) xStar) volume)
    (hden : ∀ᶠ y in 𝓝 x₀,
      (convolution (reflectKernel B) (velDensity (fun z v ↦ f0 z v t₀))
        (ContinuousLinearMap.mul ℝ ℝ) volume) y ≠ 0)
    (hmaxw : ∀ᶠ y in 𝓝 x₀, ovWeakKineticOperator B V a (fun z v ↦ f0 z v t₀) id y = 0) :
    deriv (fun τ ↦ velDensity (fun y v ↦ f0 y v τ) x₀) t₀ +
      deriv (fun y ↦
        nonLocalFluxModelOne B V (fun z ↦ velDensity (fun w v ↦ f0 w v t₀) z) y) x₀ = 0 := by
  have hev :
      (fun y ↦ velMomentum (fun z v ↦ f0 z v t₀) y) =ᶠ[𝓝 x₀]
        fun y ↦ nonLocalFluxModelOne B V (fun z ↦ velDensity (fun w v ↦ f0 w v t₀) z) y := by
    filter_upwards [hρ, hf0, hf1, hInt1, hInt2, hden, hmaxw] with
      y hyρ hyf0 hyf1 hy1 hy2 hyden hymax
    exact ovHydrodynamicLimit_flux ha hyρ hyf0 hyf1 hy1 hy2 hyden hymax
  rw [← hev.deriv_eq]
  exact hcont

/-! ### Heuristic Non-Local First-Order Models (`eq:M2`, `eq:M3`, Remark 2.3) -/

/-- Heuristic Model 2 non-local flux (`eq:M2`):
`F₂(ρ)(x) = g(ρ(x)) * 𝒱(∫_{x}^{x+η} B(x_* - x) ρ(x_*) dx_*)`. -/
noncomputable def nonLocalFluxModelTwo (B V g ρ : ℝ → ℝ) (η x : ℝ) : ℝ :=
  g (ρ x) * V (∫ xStar in x..(x + η), B (xStar - x) * ρ xStar)

lemma nonLocalFluxModelTwo_def (B V g ρ : ℝ → ℝ) (η x : ℝ) :
    nonLocalFluxModelTwo B V g ρ η x =
      g (ρ x) * V (∫ xStar in x..(x + η), B (xStar - x) * ρ xStar) := rfl

/-- Heuristic Model 3 non-local flux (`eq:M3`):
`F₃(ρ)(x) = g(ρ(x)) * ∫_{x}^{x+η} B(x_* - x) 𝒱(ρ(x_*)) dx_*`. -/
noncomputable def nonLocalFluxModelThree (B V g ρ : ℝ → ℝ) (η x : ℝ) : ℝ :=
  g (ρ x) * ∫ xStar in x..(x + η), B (xStar - x) * V (ρ xStar)

lemma nonLocalFluxModelThree_def (B V g ρ : ℝ → ℝ) (η x : ℝ) :
    nonLocalFluxModelThree B V g ρ η x =
      g (ρ x) * ∫ xStar in x..(x + η), B (xStar - x) * V (ρ xStar) := rfl

/-- Sopasakis–Katsoulakis non-local exponential flux (Remark 2.3):
`F_SK(ρ)(x) = ρ(x) (1 - ρ(x)) (1 / τ) exp(-∫_x^∞ B(x_* - x) ρ(x_*) dx_*)`. -/
noncomputable def nonLocalFluxSopasakis (B ρ : ℝ → ℝ) (tau x : ℝ) : ℝ :=
  ρ x * (1 - ρ x) * (1 / tau) * Real.exp (-∫ xStar in Ici x, B (xStar - x) * ρ xStar)

lemma nonLocalFluxSopasakis_def (B ρ : ℝ → ℝ) (tau x : ℝ) :
    nonLocalFluxSopasakis B ρ tau x =
      ρ x * (1 - ρ x) * (1 / tau) * Real.exp (-∫ xStar in Ici x, B (xStar - x) * ρ xStar) := rfl

/-- Structural comparison between Model 1 (`eq:1st_order.non-local`) and Model 3 (`eq:M3`,
Remark 2.3) under Assumption `ass:B`: Model 1 averages the macroscopic flux `ρ 𝒱(ρ)` against
`(B̃ * ρ)(x)` rather than averaging `𝒱(ρ)` directly against `B` on `[x, x + η]`. -/
theorem nonLocalFluxModelOne_mul_conv_eq {B V ρ : ℝ → ℝ} {η M_B x : ℝ}
    (hB : IsForwardLookingKernel B η M_B)
    (hden : (convolution (reflectKernel B) ρ (ContinuousLinearMap.mul ℝ ℝ) volume) x ≠ 0) :
    nonLocalFluxModelOne B V ρ x *
        (convolution (reflectKernel B) ρ (ContinuousLinearMap.mul ℝ ℝ) volume) x =
      ρ x * ∫ xStar in x..(x + η), B (xStar - x) * (ρ xStar * V (ρ xStar)) := by
  rw [nonLocalFluxModelOne_def, mul_assoc, div_mul_cancel₀ _ hden]
  simp only [reflectKernel_convolution_apply]
  congr 1
  rw [intervalIntegral.integral_of_le (by linarith [hB.1])]
  rw [← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.mpr (by simp : volume ({x} : Set ℝ) = 0)] with xStar hxStar
  by_cases hmem : xStar ∈ Ioc x (x + η)
  · simp [hmem]
  · simp only [mem_Ioc, not_and, not_le] at hmem
    have hzero : B (xStar - x) = 0 := by
      rcases le_or_gt xStar x with hle | hgt
      · have hlt : xStar < x := lt_of_le_of_ne hle (by simpa using hxStar)
        exact hB.eq_zero_of_neg (sub_lt_zero.mpr hlt)
      · exact hB.eq_zero_of_gt (by linarith [hmem hgt])
    have hnot : xStar ∉ Ioc x (x + η) := by
      intro h
      rcases le_or_gt xStar x with hle | hgt
      · exact (not_lt.mpr hle) h.1
      · exact (hmem hgt).not_ge h.2
    rw [Set.indicator_of_notMem hnot, hzero, zero_mul]

end Papers.arxiv_2206_00914
