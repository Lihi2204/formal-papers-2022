module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nunzio Dimola, Alessandro Coclite, Giuseppe
   Fanizza, Tiziano Politi, "Bond-based peridynamics, a survey prospecting nonlocal theories of
   fluid-dynamics", arXiv:2207.06194, https://arxiv.org/abs/2207.06194. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
  Authors: Nunzio Dimola, Alessandro Coclite, Giuseppe Fanizza, Tiziano Politi
  Title: "Bond-based peridynamics, a survey prospecting nonlocal theories of fluid-dynamics"
  Source: arXiv:2207.06194 (v2), https://arxiv.org/abs/2207.06194
  Copyright © 2022 Nunzio Dimola, Alessandro Coclite, Giuseppe Fanizza, Tiziano Politi
  License: Creative Commons Attribution 4.0 International (CC BY 4.0)
    https://creativecommons.org/licenses/by/4.0/
    https://creativecommons.org/licenses/by/4.0/legalcode
  Disclaimer of warranties: provided without warranties (CC BY 4.0, Section 5).
  Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
  Non-endorsement: nothing herein implies endorsement by the original authors or licensor.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2207_06194.Defs

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Structural Foundations and Conservation Laws for Bond-Based Peridynamics

This module establishes the global linear and angular momentum conservation laws, hyperelastic and
isotropic kernel representation theorems, and small-displacement micro-modulus linearization
formulas for bond-based peridynamics on `EuclideanSpace ℝ (Fin n)`.

## Main declarations

* Global linear momentum balance: `Papers.arxiv_2207_06194.integrableOn_peridynamicForceOp`,
  `Papers.arxiv_2207_06194.integral_peridynamicForceOp_eq_zero`,
  `Papers.arxiv_2207_06194.integral_totalForceDensity`,
  `Papers.arxiv_2207_06194.IsClassicalPeridynamicSolution.integral_accel`.
* Angular momentum conservation and deformed-bond collinearity:
  `Papers.arxiv_2207_06194.crossProduct3_deformedBond_eq_zero_iff_eq_smul`,
  `Papers.arxiv_2207_06194.crossProduct3_deformedBond_eq_zero_iff`,
  `Papers.arxiv_2207_06194.IsCollinearWithDeformedBond.isAngularMomentumConserving3D`,
  `Papers.arxiv_2207_06194.isCollinearWithDeformedBond_iff_isAngularMomentumConserving3D`,
  `Papers.arxiv_2207_06194.integral_crossProduct3_peridynamicForceOp_eq_zero`,
  `Papers.arxiv_2207_06194.integral_bivectorTorque_peridynamicForceOp_eq_zero`.
* Hyperelasticity, curl-free symmetry, radial potential, and isotropy:
  `Papers.arxiv_2207_06194.integral_closedCurve_work_eq_zero`,
  `Papers.arxiv_2207_06194.inner_fderiv_symm_of_isHyperelasticWith`,
  `Papers.arxiv_2207_06194.fderiv_single_sub_eq_zero_of_isHyperelasticWith`,
  `Papers.arxiv_2207_06194.eq_smul_deformedBond_of_hasGradientAt`,
  `Papers.arxiv_2207_06194.exists_smul_deformedBond_of_hasGradientAt`,
  `Papers.arxiv_2207_06194.eq_of_norm_deformedBond_eq_of_fderiv_collinear`,
  `Papers.arxiv_2207_06194.exists_radial_of_fderiv_collinear`,
  `Papers.arxiv_2207_06194.exists_radial_of_isHyperelasticWith`,
  `Papers.arxiv_2207_06194.hasGradientAt_radialPotential`,
  `Papers.arxiv_2207_06194.isHyperelasticWith_radialKernel`,
  `Papers.arxiv_2207_06194.exists_isotropic_radial_of_isIsotropicKernel`,
  `Papers.arxiv_2207_06194.isActioReactio_isotropicRadialKernel`,
  `Papers.arxiv_2207_06194.isCollinearWithDeformedBond_isotropicRadialKernel`,
  `Papers.arxiv_2207_06194.isIsotropicKernel_isotropicRadialKernel`,
  `Papers.arxiv_2207_06194.isHyperelasticKernel_isotropicRadialKernel`.
* Linearized hyperelastic material and micro-modulus tensor:
  `Papers.arxiv_2207_06194.isLittleO_sub_linearizedKernel`,
  `Papers.arxiv_2207_06194.differentiableAt_of_collinear_hasGradientAt`,
  `Papers.arxiv_2207_06194.microModulusTensor_apply_of_collinear`,
  `Papers.arxiv_2207_06194.microModulusTensor_neg`,
  `Papers.arxiv_2207_06194.microModulusTensor_linearIsometryEquiv`,
  `Papers.arxiv_2207_06194.exists_isotropic_microModulusTensor`.

## Source correspondence

* `sec:foundation`, `evolution`, `linbal` — global linear momentum conservation and reduction of
  integrated internal forces (`integrableOn_peridynamicForceOp`,
  `integral_peridynamicForceOp_eq_zero`, `integral_totalForceDensity`,
  `IsClassicalPeridynamicSolution.integral_accel`).
* `sec:foundation`, `mombal` — local and global angular momentum conservation and equivalence with
  deformed-bond collinearity (`crossProduct3_deformedBond_eq_zero_iff_eq_smul`,
  `crossProduct3_deformedBond_eq_zero_iff`,
  `IsCollinearWithDeformedBond.isAngularMomentumConserving3D`,
  `isCollinearWithDeformedBond_iff_isAngularMomentumConserving3D`,
  `integral_crossProduct3_peridynamicForceOp_eq_zero`,
  `integral_bivectorTorque_peridynamicForceOp_eq_zero`).
* `sec:foundation`, `rotor`, `hyperel`, `hypermod` — closed-loop work vanishing, symmetry of the
  displacement derivative and curl-free condition, gradient collinearity, deformed-length radial
  representation, and isotropic reduction (`integral_closedCurve_work_eq_zero`,
  `inner_fderiv_symm_of_isHyperelasticWith`, `fderiv_single_sub_eq_zero_of_isHyperelasticWith`,
  `eq_smul_deformedBond_of_hasGradientAt`, `exists_smul_deformedBond_of_hasGradientAt`,
  `eq_of_norm_deformedBond_eq_of_fderiv_collinear`, `exists_radial_of_fderiv_collinear`,
  `exists_radial_of_isHyperelasticWith`, `hasGradientAt_radialPotential`,
  `isHyperelasticWith_radialKernel`, `exists_isotropic_radial_of_isIsotropicKernel`,
  `isActioReactio_isotropicRadialKernel`, `isCollinearWithDeformedBond_isotropicRadialKernel`,
  `isIsotropicKernel_isotropicRadialKernel`, `isHyperelasticKernel_isotropicRadialKernel`).
* `sec:foundation` (linearized hyperelastic material and micro-modulus tensor) — first-order
  asymptotic expansion, collinear micro-modulus formula, action-reaction parity, orthogonal
  equivariance, and symmetric isotropic rank-one decomposition (`isLittleO_sub_linearizedKernel`,
  `differentiableAt_of_collinear_hasGradientAt`, `microModulusTensor_apply_of_collinear`,
  `microModulusTensor_neg`, `microModulusTensor_linearIsometryEquiv`,
  `exists_isotropic_microModulusTensor`).

## Formalization notes

None.
-/

public section

open Asymptotics Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace Papers.arxiv_2207_06194

/-! ### 1. Actio et Reactio and Global Linear Momentum Balance -/

section LinearMomentum

variable {n : ℕ}
  {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} {δ : ℝ}

private lemma measurableSet_horizonPairs (hΩ : MeasurableSet Ω₀) (δ : ℝ) :
    MeasurableSet {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
      p.1 ∈ Ω₀ ∧ p.2 ∈ Ω₀ ∧ ‖p.2 - p.1‖ ≤ δ} :=
  (hΩ.preimage measurable_fst).inter <| (hΩ.preimage measurable_snd).inter <|
    (isClosed_le (continuous_snd.sub continuous_fst).norm continuous_const).measurableSet

private lemma indicator_horizonPairs_slice {V : Type*} [Zero V]
    (G : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → V)
    (Ω₀ : Set (EuclideanSpace ℝ (Fin n))) (δ : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω₀) (x' : EuclideanSpace ℝ (Fin n)) :
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
      p.1 ∈ Ω₀ ∧ p.2 ∈ Ω₀ ∧ ‖p.2 - p.1‖ ≤ δ}.indicator G (x, x') =
      (Ω₀ ∩ Metric.closedBall x δ).indicator (fun y ↦ G (x, y)) x' := by
  by_cases hx' : x' ∈ Ω₀ ∩ Metric.closedBall x δ
  · have hx'B : ‖x' - x‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx'.2
    have hp : (x, x') ∈ {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
        p.1 ∈ Ω₀ ∧ p.2 ∈ Ω₀ ∧ ‖p.2 - p.1‖ ≤ δ} := ⟨hx, hx'.1, hx'B⟩
    rw [indicator_of_mem hp, indicator_of_mem hx']
  · have hp : (x, x') ∉ {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
        p.1 ∈ Ω₀ ∧ p.2 ∈ Ω₀ ∧ ‖p.2 - p.1‖ ≤ δ} := fun h ↦
      hx' ⟨h.2.1, Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact h.2.2)⟩
    rw [indicator_of_notMem hp, indicator_of_notMem hx']

private lemma integral_indicator_horizonPairs_eq {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (G : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → V)
    (hΩ : MeasurableSet Ω₀) (δ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (∫ x', {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
        p.1 ∈ Ω₀ ∧ p.2 ∈ Ω₀ ∧ ‖p.2 - p.1‖ ≤ δ}.indicator G (x, x')) =
      Ω₀.indicator (fun y ↦ ∫ x' in Ω₀ ∩ Metric.closedBall y δ, G (y, x')) x := by
  by_cases hx : x ∈ Ω₀
  · rw [indicator_of_mem hx, funext (indicator_horizonPairs_slice G Ω₀ δ hx),
      integral_indicator (hΩ.inter Metric.isClosed_closedBall.measurableSet)]
  · rw [indicator_of_notMem hx]
    have hzero : (fun x' ↦ {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
        p.1 ∈ Ω₀ ∧ p.2 ∈ Ω₀ ∧ ‖p.2 - p.1‖ ≤ δ}.indicator G (x, x')) = fun _ ↦ 0 := by
      ext x'
      simp [show ¬(x ∈ Ω₀ ∧ x' ∈ Ω₀ ∧ ‖x' - x‖ ≤ δ) from fun h ↦ hx h.1]
    rw [hzero, integral_zero]

private lemma integral_antisymm_eq_zero {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {G : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → V} (hΩ : MeasurableSet Ω₀)
    (hint : IntegrableOn G {p | p.1 ∈ Ω₀ ∧ p.2 ∈ Ω₀ ∧ ‖p.2 - p.1‖ ≤ δ} (volume.prod volume))
    (hanti : ∀ x ∈ Ω₀, ∀ x' ∈ Ω₀, ‖x' - x‖ ≤ δ → G (x', x) = -G (x, x')) :
    ∫ x in Ω₀, (∫ x' in Ω₀ ∩ Metric.closedBall x δ, G (x, x')) = 0 := by
  let S : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
    {p | p.1 ∈ Ω₀ ∧ p.2 ∈ Ω₀ ∧ ‖p.2 - p.1‖ ≤ δ}
  have hF : Integrable (S.indicator G) (volume.prod volume) :=
    (integrable_indicator_iff (measurableSet_horizonPairs hΩ δ)).mpr hint
  have hiter : (∫ x in Ω₀, ∫ x' in Ω₀ ∩ Metric.closedBall x δ, G (x, x')) =
      ∫ p, S.indicator G p ∂volume.prod volume := by
    rw [← integral_indicator hΩ,
      show Ω₀.indicator (fun y ↦ ∫ x' in Ω₀ ∩ Metric.closedBall y δ, G (y, x')) =
        fun x ↦ ∫ x', S.indicator G (x, x') from
        funext fun x ↦ (integral_indicator_horizonPairs_eq G hΩ δ x).symm,
      ← integral_prod (S.indicator G) hF]
  rw [hiter]
  have hswap_point : ∀ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      S.indicator G p.swap = -S.indicator G p := by
    rintro ⟨x, x'⟩
    by_cases hp : (x, x') ∈ S
    · have hp' : (x', x) ∈ S := ⟨hp.2.1, hp.1, by rw [norm_sub_rev]; exact hp.2.2⟩
      change S.indicator G (x', x) = -S.indicator G (x, x')
      rw [indicator_of_mem hp', indicator_of_mem hp, hanti x hp.1 x' hp.2.1 hp.2.2]
    · have hp' : (x', x) ∉ S := fun ⟨hx', hx, hnorm⟩ ↦ hp ⟨hx, hx', by rwa [norm_sub_rev]⟩
      change S.indicator G (x', x) = -S.indicator G (x, x')
      rw [indicator_of_notMem hp', indicator_of_notMem hp, neg_zero]
  have hself : (∫ p, S.indicator G p ∂volume.prod volume) =
      -(∫ p, S.indicator G p ∂volume.prod volume) := by
    nth_rw 1 [← integral_prod_swap (μ := volume) (ν := volume) (S.indicator G)]
    simp_rw [hswap_point]; exact integral_neg (S.indicator G)
  have htwo : (2 : ℝ) • (∫ p, S.indicator G p ∂volume.prod volume) = 0 := by
    rw [two_smul]; nth_rw 1 [hself]; exact neg_add_cancel _
  exact (smul_eq_zero.mp htwo).resolve_left two_ne_zero

private lemma ae_integrableOn_horizonSlice
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hΩ : MeasurableSet Ω₀)
    (hint : IntegrableOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      f (p.2 - p.1) (u p.2 - u p.1)) {p | p.1 ∈ Ω₀ ∧ p.2 ∈ Ω₀ ∧ ‖p.2 - p.1‖ ≤ δ}
      (volume.prod volume)) :
    ∀ᵐ x ∂volume.restrict Ω₀, IntegrableOn (fun x' ↦ f (x' - x) (u x' - u x))
      (Ω₀ ∩ Metric.closedBall x δ) volume := by
  have hF := (integrable_indicator_iff (measurableSet_horizonPairs hΩ δ)).mpr hint
  filter_upwards [ae_restrict_of_ae hF.prod_right_ae, ae_restrict_mem hΩ] with x hx hxΩ
  rwa [funext (indicator_horizonPairs_slice _ Ω₀ δ hxΩ),
    integrable_indicator_iff (hΩ.inter Metric.isClosed_closedBall.measurableSet)] at hx

/-- Product integrability of the pairwise bond force over interacting horizon pairs implies volume
integrability of `peridynamicForceOp f Ω₀ δ u` over the reference configuration `Ω₀`. -/
theorem integrableOn_peridynamicForceOp
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hΩ : MeasurableSet Ω₀)
    (hint : IntegrableOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      f (p.2 - p.1) (u p.2 - u p.1)) {p | p.1 ∈ Ω₀ ∧ p.2 ∈ Ω₀ ∧ ‖p.2 - p.1‖ ≤ δ}
      (volume.prod volume)) :
    IntegrableOn (peridynamicForceOp f Ω₀ δ u) Ω₀ volume := by
  have hleft := ((integrable_indicator_iff (measurableSet_horizonPairs hΩ δ)).mpr
    hint).integral_prod_left
  have hcongr : (fun x ↦ ∫ x', {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
      p.1 ∈ Ω₀ ∧ p.2 ∈ Ω₀ ∧ ‖p.2 - p.1‖ ≤ δ}.indicator
      (fun p ↦ f (p.2 - p.1) (u p.2 - u p.1)) (x, x')) =
      Ω₀.indicator (peridynamicForceOp f Ω₀ δ u) := by
    ext x; rw [integral_indicator_horizonPairs_eq _ hΩ δ x]
    by_cases hx : x ∈ Ω₀
    · rw [indicator_of_mem hx, indicator_of_mem hx, peridynamicForceOp_def]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx]
  rwa [hcongr, integrable_indicator_iff hΩ] at hleft

/-- Global linear momentum conservation: if the pairwise force kernel `f` satisfies Newton's third
law (`IsActioReactio f`), `Ω₀` is measurable, and the pairwise force is integrable over horizon
interaction pairs, then the total internal peridynamic force over `Ω₀` vanishes. -/
theorem integral_peridynamicForceOp_eq_zero
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : IsActioReactio f) (hΩ : MeasurableSet Ω₀)
    (hint : IntegrableOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      f (p.2 - p.1) (u p.2 - u p.1)) {p | p.1 ∈ Ω₀ ∧ p.2 ∈ Ω₀ ∧ ‖p.2 - p.1‖ ≤ δ}
      (volume.prod volume)) :
    ∫ x in Ω₀, peridynamicForceOp f Ω₀ δ u x = 0 := by
  simp_rw [peridynamicForceOp_def]
  refine integral_antisymm_eq_zero hΩ hint fun x _ x' _ _ ↦ ?_
  rw [isActioReactio_iff] at hf
  rw [show x - x' = -(x' - x) from (neg_sub x' x).symm,
    show u x - u x' = -(u x' - u x) from (neg_sub (u x') (u x)).symm, hf]

/-- Under `IsActioReactio f`, the volume integral of `totalForceDensity` over `Ω₀` reduces to the
volume integral of the external body force density `b`. -/
theorem integral_totalForceDensity
    {u b : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hf : IsActioReactio f) (hΩ : MeasurableSet Ω₀)
    (hint : IntegrableOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      f (p.2 - p.1) (u p.2 t - u p.1 t)) {p | p.1 ∈ Ω₀ ∧ p.2 ∈ Ω₀ ∧ ‖p.2 - p.1‖ ≤ δ}
      (volume.prod volume))
    (hb : IntegrableOn (fun x ↦ b x t) Ω₀ volume) :
    ∫ x in Ω₀, totalForceDensity f Ω₀ δ u b x t = ∫ x in Ω₀, b x t := by
  simp_rw [totalForceDensity_def]
  rw [integral_add (integrableOn_peridynamicForceOp hΩ hint) hb,
    integral_peridynamicForceOp_eq_zero hf hΩ hint, zero_add]

/-- Global linear momentum balance for classical solutions of the peridynamic Cauchy problem: at
every positive time `t > 0`, the integrated inertial force `∫ x in Ω₀, ρ • u_tt(x, t)` equals the
integrated external body force `∫ x in Ω₀, b(x, t)`. -/
theorem IsClassicalPeridynamicSolution.integral_accel {ρ : ℝ}
    {b : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    {u₀ v₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hu : IsClassicalPeridynamicSolution ρ δ Ω₀ f b u₀ v₀ u)
    (hf : IsActioReactio f) (hΩ : MeasurableSet Ω₀) (ht : t > 0)
    (hint : IntegrableOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      f (p.2 - p.1) (u p.2 t - u p.1 t)) {p | p.1 ∈ Ω₀ ∧ p.2 ∈ Ω₀ ∧ ‖p.2 - p.1‖ ≤ δ}
      (volume.prod volume))
    (hb : IntegrableOn (fun x ↦ b x t) Ω₀ volume) :
    ∫ x in Ω₀, ρ • deriv (deriv (u x)) t = ∫ x in Ω₀, b x t := by
  rw [setIntegral_congr_fun hΩ (fun x hx ↦ hu.evolution_eq hx ht),
    integral_totalForceDensity hf hΩ hint hb]

end LinearMomentum

/-! ### 2. Angular Momentum Conservation and Deformed-Bond Collinearity -/

section AngularMomentum

private lemma crossProduct3_eq_zero_iff_eq_proj {w v : EuclideanSpace ℝ (Fin 3)} (hw : w ≠ 0) :
    crossProduct3 w v = 0 ↔ v = (⟪v, w⟫_ℝ / ‖w‖ ^ 2) • w := by
  refine ⟨fun hcross ↦ ?_, fun hv ↦ by rw [hv, crossProduct3_smul_right, crossProduct3_self,
    smul_zero]⟩
  have hw2 : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
  let c : ℝ := ⟪v, w⟫_ℝ / ‖w‖ ^ 2
  have hsq : ‖v - c • w‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right]
    have hlag := norm_crossProduct3_sq w v
    rw [hcross, norm_zero, zero_pow two_ne_zero, real_inner_comm v w] at hlag
    have hprod : ‖w‖ ^ 2 * ‖v‖ ^ 2 = ⟪v, w⟫_ℝ ^ 2 := sub_eq_zero.mp hlag.symm
    dsimp only [c]
    field_simp [hw2]
    linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))

/-- On any non-collapsed 3D deformed bond `ξ + η ≠ 0`, vanishing of the cross product
`(ξ + η) × f(ξ, η)` is equivalent to the explicit orthogonal-projection collinearity identity
`f(ξ, η) = (⟪f(ξ, η), ξ + η⟫ / ‖ξ + η‖²) (ξ + η)`. -/
theorem crossProduct3_deformedBond_eq_zero_iff_eq_smul
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    {ξ η : EuclideanSpace ℝ (Fin 3)} (h : ξ + η ≠ 0) :
    crossProduct3 (ξ + η) (f ξ η) = 0 ↔
      f ξ η = (⟪f ξ η, ξ + η⟫_ℝ / ‖ξ + η‖ ^ 2) • (ξ + η) :=
  crossProduct3_eq_zero_iff_eq_proj h

/-- Pointwise 3D angular momentum characterization: for `ξ + η ≠ 0`, `(ξ + η) × f(ξ, η) = 0` holds
if and only if `f(ξ, η)` is a scalar multiple of the deformed bond vector `ξ + η`. -/
theorem crossProduct3_deformedBond_eq_zero_iff
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    {ξ η : EuclideanSpace ℝ (Fin 3)} (h : ξ + η ≠ 0) :
    crossProduct3 (ξ + η) (f ξ η) = 0 ↔ ∃ c : ℝ, f ξ η = c • (ξ + η) :=
  ⟨fun hc ↦ ⟨_, (crossProduct3_deformedBond_eq_zero_iff_eq_smul f h).mp hc⟩,
    fun ⟨c, hc⟩ ↦ by rw [hc, crossProduct3_smul_right, crossProduct3_self, smul_zero]⟩

/-- Any 3D pairwise force kernel collinear with the deformed bond satisfies local angular momentum
conservation `IsAngularMomentumConserving3D`. -/
theorem IsCollinearWithDeformedBond.isAngularMomentumConserving3D
    {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hf : IsCollinearWithDeformedBond f) : IsAngularMomentumConserving3D f := by
  rcases (isCollinearWithDeformedBond_iff f).mp hf with ⟨φ, hφ⟩
  exact (isAngularMomentumConserving3D_iff f).mpr fun ξ η ↦ by
    rw [hφ ξ η, crossProduct3_smul_right, crossProduct3_self, smul_zero]

/-- Global 3D characterization of deformed-bond collinearity: a kernel `f` is collinear with the
deformed bond for all `(ξ, η)` if and only if it satisfies `IsAngularMomentumConserving3D f` and
vanishes when the deformed bond collapses (`f ξ (-ξ) = 0`). -/
theorem isCollinearWithDeformedBond_iff_isAngularMomentumConserving3D
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    (IsAngularMomentumConserving3D f ∧ ∀ ξ, f ξ (-ξ) = 0) ↔ IsCollinearWithDeformedBond f := by
  refine ⟨fun ⟨hang, hzero⟩ ↦ (isCollinearWithDeformedBond_iff f).mpr
    ⟨fun ξ η ↦ ⟪f ξ η, ξ + η⟫_ℝ / ‖ξ + η‖ ^ 2, fun ξ η ↦ ?_⟩,
    fun hcol ↦ ⟨hcol.isAngularMomentumConserving3D, hcol.apply_neg_self⟩⟩
  by_cases h : ξ + η = 0
  · rw [h, smul_zero, eq_neg_of_add_eq_zero_right h, hzero ξ]
  · exact (crossProduct3_deformedBond_eq_zero_iff_eq_smul f h).mp
      ((isAngularMomentumConserving3D_iff f).mp hang ξ η)

private noncomputable def crossProduct3LeftCLM (w : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := crossProduct3 w, map_add' := crossProduct3_add_right w
      map_smul' := fun c v ↦ crossProduct3_smul_right c w v }

@[simp]
private lemma crossProduct3LeftCLM_apply (w v : EuclideanSpace ℝ (Fin 3)) :
    crossProduct3LeftCLM w v = crossProduct3 w v := rfl

/-- Global 3D angular momentum conservation: if `f` satisfies `IsActioReactio f` and
`IsAngularMomentumConserving3D f`, `Ω₀` is measurable, and both the pairwise bond force and
pairwise torque are integrable over interacting horizon pairs, then the total internal torque over
`Ω₀` vanishes. -/
theorem integral_crossProduct3_peridynamicForceOp_eq_zero
    {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {Ω₀ : Set (EuclideanSpace ℝ (Fin 3))} {δ : ℝ}
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hf : IsActioReactio f) (hang : IsAngularMomentumConserving3D f) (hΩ : MeasurableSet Ω₀)
    (hforce : IntegrableOn (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      f (p.2 - p.1) (u p.2 - u p.1)) {p | p.1 ∈ Ω₀ ∧ p.2 ∈ Ω₀ ∧ ‖p.2 - p.1‖ ≤ δ}
      (volume.prod volume))
    (htorque : IntegrableOn (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      crossProduct3 (deformedPos u p.1) (f (p.2 - p.1) (u p.2 - u p.1)))
      {p | p.1 ∈ Ω₀ ∧ p.2 ∈ Ω₀ ∧ ‖p.2 - p.1‖ ≤ δ} (volume.prod volume)) :
    ∫ x in Ω₀, crossProduct3 (deformedPos u x) (peridynamicForceOp f Ω₀ δ u x) = 0 := by
  have hae : ∀ᵐ x ∂volume.restrict Ω₀,
      crossProduct3 (deformedPos u x) (peridynamicForceOp f Ω₀ δ u x) =
        ∫ x' in Ω₀ ∩ Metric.closedBall x δ,
          crossProduct3 (deformedPos u x) (f (x' - x) (u x' - u x)) := by
    filter_upwards [ae_integrableOn_horizonSlice hΩ hforce] with x hx
    rw [peridynamicForceOp_def, ← crossProduct3LeftCLM_apply]
    exact ((crossProduct3LeftCLM (deformedPos u x)).integral_comp_comm hx).symm
  rw [integral_congr_ae hae]
  refine integral_antisymm_eq_zero hΩ htorque fun x _ x' _ _ ↦ ?_
  rw [isActioReactio_iff] at hf; rw [isAngularMomentumConserving3D_iff] at hang
  rw [show x - x' = -(x' - x) from (neg_sub x' x).symm,
    show u x - u x' = -(u x' - u x) from (neg_sub (u x') (u x)).symm,
    hf, crossProduct3_neg_right, eq_neg_iff_add_eq_zero]
  have hsum : ∀ a b c : EuclideanSpace ℝ (Fin 3),
      -crossProduct3 a c + crossProduct3 b c = -crossProduct3 (a - b) c := fun a b c ↦ by
    rw [sub_eq_add_neg, crossProduct3_add_left, crossProduct3_neg_left, neg_add_rev, neg_neg,
      add_comm]
  rw [hsum, deformedPos_sub_deformedPos u x x', hang, neg_zero]

/-- General `n`-dimensional bivector internal torque conservation: if `f` satisfies
`IsActioReactio f` and `IsCollinearWithDeformedBond f`, `Ω₀` is measurable, and both the pairwise
bond force and pairwise bivector torque are integrable over interacting horizon pairs, then for
every pair of test vectors `v, w`, the integrated bivector torque over `Ω₀` vanishes. -/
theorem integral_bivectorTorque_peridynamicForceOp_eq_zero {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} {δ : ℝ}
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (v w : EuclideanSpace ℝ (Fin n))
    (hf : IsActioReactio f) (hcol : IsCollinearWithDeformedBond f) (hΩ : MeasurableSet Ω₀)
    (hforce : IntegrableOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      f (p.2 - p.1) (u p.2 - u p.1)) {p | p.1 ∈ Ω₀ ∧ p.2 ∈ Ω₀ ∧ ‖p.2 - p.1‖ ≤ δ}
      (volume.prod volume))
    (htorque : IntegrableOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ⟪deformedPos u p.1, v⟫_ℝ * ⟪f (p.2 - p.1) (u p.2 - u p.1), w⟫_ℝ -
        ⟪deformedPos u p.1, w⟫_ℝ * ⟪f (p.2 - p.1) (u p.2 - u p.1), v⟫_ℝ)
      {p | p.1 ∈ Ω₀ ∧ p.2 ∈ Ω₀ ∧ ‖p.2 - p.1‖ ≤ δ} (volume.prod volume)) :
    ∫ x in Ω₀, (⟪deformedPos u x, v⟫_ℝ * ⟪peridynamicForceOp f Ω₀ δ u x, w⟫_ℝ -
      ⟪deformedPos u x, w⟫_ℝ * ⟪peridynamicForceOp f Ω₀ δ u x, v⟫_ℝ) = 0 := by
  have hae : ∀ᵐ x ∂volume.restrict Ω₀,
      ⟪deformedPos u x, v⟫_ℝ * ⟪peridynamicForceOp f Ω₀ δ u x, w⟫_ℝ -
        ⟪deformedPos u x, w⟫_ℝ * ⟪peridynamicForceOp f Ω₀ δ u x, v⟫_ℝ =
      ∫ x' in Ω₀ ∩ Metric.closedBall x δ,
        (⟪deformedPos u x, v⟫_ℝ * ⟪f (x' - x) (u x' - u x), w⟫_ℝ -
          ⟪deformedPos u x, w⟫_ℝ * ⟪f (x' - x) (u x' - u x), v⟫_ℝ) := by
    filter_upwards [ae_integrableOn_horizonSlice hΩ hforce] with x hx
    let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
      ⟪deformedPos u x, v⟫_ℝ • innerSL ℝ w - ⟪deformedPos u x, w⟫_ℝ • innerSL ℝ v
    have hL : ∀ z, L z = ⟪deformedPos u x, v⟫_ℝ * ⟪z, w⟫_ℝ -
        ⟪deformedPos u x, w⟫_ℝ * ⟪z, v⟫_ℝ := fun z ↦ by simp [L, real_inner_comm]
    rw [peridynamicForceOp_def, ← hL]
    simpa only [hL] using (L.integral_comp_comm hx).symm
  rw [integral_congr_ae hae]
  refine integral_antisymm_eq_zero hΩ htorque fun x _ x' _ _ ↦ ?_
  rw [isActioReactio_iff] at hf
  rcases (isCollinearWithDeformedBond_iff f).mp hcol with ⟨φ, hφ⟩
  rw [show x - x' = -(x' - x) from (neg_sub x' x).symm,
    show u x - u x' = -(u x' - u x) from (neg_sub (u x') (u x)).symm,
    hf, hφ (x' - x) (u x' - u x), (deformedPos_sub_deformedPos u x x').symm]
  simp only [inner_neg_left, real_inner_smul_left, inner_sub_left]; ring

end AngularMomentum

/-! ### 3. Hyperelasticity, Curl-Free Symmetry, Radial Potential, and Isotropy -/

section HyperelasticSymmetry

variable {n : ℕ}
  {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}

/-- Zero work along closed relative-displacement curves: for any hyperelastic kernel satisfying
`IsHyperelasticWith f Φ` and any closed differentiable path `γ : [a, b] → ℝⁿ` (`γ a = γ b`), the
line integral of `⟪f ξ (γ t), γ' t⟫` over `[a, b]` vanishes. -/
theorem integral_closedCurve_work_eq_zero {γ γ' : ℝ → EuclideanSpace ℝ (Fin n)} {a b : ℝ}
    (hf : IsHyperelasticWith f Φ) (ξ : EuclideanSpace ℝ (Fin n))
    (hab : a ≤ b) (hclosed : γ a = γ b) (hγ : ∀ t ∈ Set.Icc a b, HasDerivAt γ (γ' t) t)
    (hint : IntervalIntegrable (fun t ↦ ⟪f ξ (γ t), γ' t⟫_ℝ) volume a b) :
    ∫ t in a..b, ⟪f ξ (γ t), γ' t⟫_ℝ = 0 := by
  rw [isHyperelasticWith_iff] at hf
  have hchain : ∀ t ∈ Set.uIcc a b, HasDerivAt (fun s ↦ Φ ξ (γ s)) ⟪f ξ (γ t), γ' t⟫_ℝ t := by
    intro t ht; rw [Set.uIcc_of_le hab] at ht
    exact ((hf ξ (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ t ht)).congr_deriv
      (InnerProductSpace.toDual_apply_apply)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hchain hint, hclosed, sub_self]

/-- Symmetry of the `η`-Fréchet derivative of a hyperelastic pairwise force kernel with `C²`
potential `Φ ξ`. -/
theorem inner_fderiv_symm_of_isHyperelasticWith {ξ : EuclideanSpace ℝ (Fin n)}
    (hf : IsHyperelasticWith f Φ) (hΦ : ContDiff ℝ 2 (Φ ξ)) (η v w : EuclideanSpace ℝ (Fin n)) :
    ⟪fderiv ℝ (f ξ) η v, w⟫_ℝ = ⟪fderiv ℝ (f ξ) η w, v⟫_ℝ := by
  rw [isHyperelasticWith_iff] at hf
  let T := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
  have hfeq : f ξ = fun y ↦ T (fderiv ℝ (Φ ξ) y) := by
    ext y i; rw [(hf ξ y).hasFDerivAt.fderiv]; simp [T]
  have hd1 := ((hΦ.contDiffAt (x := η)).fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hdf : HasFDerivAt (f ξ)
      (T.toLinearIsometry.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ (Φ ξ)) η)) η := by
    rw [hfeq]; exact T.toLinearIsometry.toContinuousLinearMap.hasFDerivAt.comp η hd1.hasFDerivAt
  rw [hdf.fderiv]
  change ⟪T ((fderiv ℝ (fderiv ℝ (Φ ξ)) η) v), w⟫_ℝ = ⟪T ((fderiv ℝ (fderiv ℝ (Φ ξ)) η) w), v⟫_ℝ
  rw [InnerProductSpace.toDual_symm_apply, InnerProductSpace.toDual_symm_apply]
  exact ((hΦ.contDiffAt (x := η)).isSymmSndFDerivAt (by simp)).eq v w

/-- Vanishing of the Jacobian curl components `∂_{η_j} f_i(ξ, η) - ∂_{η_i} f_j(ξ, η) = 0` for any
hyperelastic kernel with `C²` potential `Φ ξ`. -/
theorem fderiv_single_sub_eq_zero_of_isHyperelasticWith {ξ : EuclideanSpace ℝ (Fin n)}
    (hf : IsHyperelasticWith f Φ) (hΦ : ContDiff ℝ 2 (Φ ξ))
    (η : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    fderiv ℝ (f ξ) η (EuclideanSpace.single j 1) i -
      fderiv ℝ (f ξ) η (EuclideanSpace.single i 1) j = 0 := by
  have h := inner_fderiv_symm_of_isHyperelasticWith hf hΦ η
    (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)
  have happly (z : EuclideanSpace ℝ (Fin n)) (k : Fin n) : ⟪z, EuclideanSpace.single k 1⟫_ℝ = z k :=
    by simp [EuclideanSpace.inner_single_right]
  rw [happly, happly] at h; exact sub_eq_zero.mpr h

/-- Explicit gradient collinearity for a collinear bond force with symmetric `η`-derivative: if
`f(ξ, y) = φ(y) (ξ + y)` has symmetric Fréchet derivative `Df` at `η` with `ξ + η ≠ 0` and `φ` has
gradient `g_η` at `η`, then `g_η` is the orthogonal projection of `g_η` onto `ξ + η`. -/
theorem eq_smul_deformedBond_of_hasGradientAt {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {Df : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {ξ η g_η : EuclideanSpace ℝ (Fin n)} (hcol : ∀ y, f ξ y = φ y • (ξ + y))
    (hgrad : HasGradientAt φ g_η η) (hfderiv : HasFDerivAt (f ξ) Df η)
    (hsym : ∀ v w, ⟪Df v, w⟫_ℝ = ⟪Df w, v⟫_ℝ) (hξη : ξ + η ≠ 0) :
    g_η = (⟪g_η, ξ + η⟫_ℝ / ‖ξ + η‖ ^ 2) • (ξ + η) := by
  have hprod := hgrad.hasFDerivAt.smul ((hasFDerivAt_id η).const_add ξ)
  rw [funext hcol] at hfderiv; have hDf := hfderiv.unique hprod
  have happly : ∀ z, Df z = φ η • z + ⟪g_η, z⟫_ℝ • (ξ + η) := fun z ↦ by rw [hDf]; rfl
  have hnorm2 : ‖ξ + η‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hξη)
  refine ext_inner_right ℝ fun v ↦ ?_
  have hvw := hsym v (ξ + η)
  rw [happly v, happly (ξ + η), inner_add_left, inner_add_left,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, real_inner_comm (ξ + η) v] at hvw
  rw [real_inner_smul_left]; field_simp [hnorm2]; linarith

/-- Existential form of scalar gradient collinearity: under `f(ξ, y) = φ(y)(ξ + y)`, symmetry of
`Df` at `η`, and `ξ + η ≠ 0`, the gradient `g_η` of `φ` at `η` is collinear with `ξ + η`. -/
theorem exists_smul_deformedBond_of_hasGradientAt {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {Df : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {ξ η g_η : EuclideanSpace ℝ (Fin n)} (hcol : ∀ y, f ξ y = φ y • (ξ + y))
    (hgrad : HasGradientAt φ g_η η) (hfderiv : HasFDerivAt (f ξ) Df η)
    (hsym : ∀ v w, ⟪Df v, w⟫_ℝ = ⟪Df w, v⟫_ℝ) (hξη : ξ + η ≠ 0) :
    ∃ c : ℝ, g_η = c • (ξ + η) :=
  ⟨⟪g_η, ξ + η⟫_ℝ / ‖ξ + η‖ ^ 2, eq_smul_deformedBond_of_hasGradientAt hcol hgrad hfderiv hsym hξη⟩

end HyperelasticSymmetry

section RadialAndIsotropic

variable {n : ℕ}

private lemma exists_unit_orthogonal (hn : 2 ≤ n) (e₁ : EuclideanSpace ℝ (Fin n)) :
    ∃ e₂ : EuclideanSpace ℝ (Fin n), ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫_ℝ = 0 := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := fun h ↦ Nat.zero_ne_one (congr_arg Fin.val h)
  let b₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ 1
  let b₁ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₁ 1
  have hb₀ : ⟪e₁, b₀⟫_ℝ = e₁ i₀ := by simp [b₀, EuclideanSpace.inner_single_right]
  have hb₁ : ⟪e₁, b₁⟫_ℝ = e₁ i₁ := by simp [b₁, EuclideanSpace.inner_single_right]
  by_cases h0 : e₁ i₀ = 0
  · exact ⟨b₀, by simp [b₀], by rw [hb₀, h0]⟩
  · let w : EuclideanSpace ℝ (Fin n) := e₁ i₁ • b₀ - e₁ i₀ • b₁
    have hw_ne : w ≠ 0 := fun hw ↦ by
      have hcoord := congr_arg (fun z : EuclideanSpace ℝ (Fin n) ↦ z i₁) hw
      simp [w, b₀, b₁, hi₀₁, h0] at hcoord
    refine ⟨‖w‖⁻¹ • w, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)]
    · rw [real_inner_smul_right, show ⟪e₁, w⟫_ℝ = e₁ i₁ * ⟪e₁, b₀⟫_ℝ - e₁ i₀ * ⟪e₁, b₁⟫_ℝ by
        simp [w, inner_sub_right, real_inner_smul_right], hb₀, hb₁]
      ring

private lemma orthonormal_arc_props {e₁ e₂ : EuclideanSpace ℝ (Fin n)}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (hperp : ⟪e₁, e₂⟫_ℝ = 0) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    r • (Real.cos θ • e₁ + Real.sin θ • e₂) ≠ 0 ∧
      ⟪r • (Real.cos θ • e₁ + Real.sin θ • e₂),
        r • (-Real.sin θ • e₁ + Real.cos θ • e₂)⟫_ℝ = 0 := by
  have hunit : ‖Real.cos θ • e₁ + Real.sin θ • e₂‖ ^ 2 = 1 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, he₁, he₂, one_pow, mul_one, mul_one,
      real_inner_smul_left, real_inner_smul_right, hperp, mul_zero, mul_zero, mul_zero,
      add_zero, Real.cos_sq_add_sin_sq]
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · have hnorm0 : ‖r • (Real.cos θ • e₁ + Real.sin θ • e₂)‖ = 0 := by rw [h0, norm_zero]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_eq_zero] at hnorm0
    rcases hnorm0 with hfalse | hu0
    · exact hr.ne' hfalse
    · rw [hu0, zero_pow two_ne_zero] at hunit; exact zero_ne_one hunit
  · simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, he₁, he₂, real_inner_comm e₁ e₂, hperp]
    ring

/-- Spherical rigidity in dimension `2 ≤ n`: if `φ` is differentiable on `{η | ξ + η ≠ 0}` and its
Fréchet derivative at every `η` with `ξ + η ≠ 0` is collinear with `⟪ξ + η, ·⟫`, then `φ` takes
equal values on any two displacements `η₁, η₂` with equal nonzero deformed bond length
`‖ξ + η₁‖ = ‖ξ + η₂‖`. -/
theorem eq_of_norm_deformedBond_eq_of_fderiv_collinear
    {ξ : EuclideanSpace ℝ (Fin n)} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {η₁ η₂ : EuclideanSpace ℝ (Fin n)} (hn : 2 ≤ n)
    (hdiff : DifferentiableOn ℝ φ {η | ξ + η ≠ 0})
    (hcol : ∀ η, ξ + η ≠ 0 → ∃ g : ℝ, ∀ v, fderiv ℝ φ η v = g * ⟪ξ + η, v⟫_ℝ)
    (h₁ : ξ + η₁ ≠ 0) (hr : ‖ξ + η₁‖ = ‖ξ + η₂‖) :
    φ η₁ = φ η₂ := by
  let r : ℝ := ‖ξ + η₁‖
  have hr_pos : 0 < r := norm_pos_iff.mpr h₁
  have hr_ne : r ≠ 0 := hr_pos.ne'
  let e₁ : EuclideanSpace ℝ (Fin n) := r⁻¹ • (ξ + η₁)
  let u₂ : EuclideanSpace ℝ (Fin n) := r⁻¹ • (ξ + η₂)
  have he₁ : ‖e₁‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr_pos, inv_mul_cancel₀ hr_ne]
  have hu₂ : ‖u₂‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr_pos, ← hr, inv_mul_cancel₀ hr_ne]
  let a : ℝ := ⟪e₁, u₂⟫_ℝ
  let v : EuclideanSpace ℝ (Fin n) := u₂ - a • e₁
  have he₁v : ⟪e₁, v⟫_ℝ = 0 := by
    change ⟪e₁, u₂ - a • e₁⟫_ℝ = 0
    rw [inner_sub_right, real_inner_smul_right e₁ e₁ a, real_inner_self_eq_norm_sq, he₁,
      one_pow, mul_one, sub_self]
  have ha_sq_add : a ^ 2 + ‖v‖ ^ 2 = 1 := by
    have hnorm : ‖a • e₁ + v‖ ^ 2 = 1 := by rw [add_sub_cancel, hu₂, one_pow]
    rw [norm_add_sq_real, norm_smul a e₁, Real.norm_eq_abs, mul_pow, sq_abs, he₁, one_pow, mul_one,
      real_inner_smul_left e₁ v a, he₁v, mul_zero, mul_zero, add_zero] at hnorm
    exact hnorm
  have ha_abs : |a| ≤ 1 := by rw [← sq_le_one_iff_abs_le_one]; linarith [sq_nonneg ‖v‖]
  rcases abs_le.mp ha_abs with ⟨ha_low, ha_high⟩
  let θ₀ : ℝ := Real.arccos a
  have hcos : Real.cos θ₀ = a := Real.cos_arccos ha_low ha_high
  have hsin : Real.sin θ₀ = ‖v‖ := by
    rw [Real.sin_arccos, show 1 - a ^ 2 = ‖v‖ ^ 2 by linarith, Real.sqrt_sq (norm_nonneg v)]
  have hex_e₂ : ∃ e₂ : EuclideanSpace ℝ (Fin n), ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫_ℝ = 0 ∧
      Real.cos θ₀ • e₁ + Real.sin θ₀ • e₂ = u₂ := by
    by_cases hv : v = 0
    · rcases exists_unit_orthogonal hn e₁ with ⟨e₂, he₂, hperp⟩
      exact ⟨e₂, he₂, hperp, by
        rw [hcos, hsin, hv, norm_zero, zero_smul, add_zero, (sub_eq_zero.mp hv).symm]⟩
    · refine ⟨‖v‖⁻¹ • v, ?_, by rw [real_inner_smul_right e₁ v (‖v‖)⁻¹, he₁v, mul_zero], ?_⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
      · rw [hcos, hsin, ← mul_smul ‖v‖ (‖v‖)⁻¹ v,
          mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul, add_sub_cancel]
  rcases hex_e₂ with ⟨e₂, he₂, hperp, hu₂_eq⟩
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun θ ↦ r • (Real.cos θ • e₁ + Real.sin θ • e₂) - ξ
  let γ' : ℝ → EuclideanSpace ℝ (Fin n) := fun θ ↦ r • ((-Real.sin θ) • e₁ + Real.cos θ • e₂)
  have hopen : IsOpen {η : EuclideanSpace ℝ (Fin n) | ξ + η ≠ 0} :=
    (isClosed_eq (continuous_const.add continuous_id) continuous_const).isOpen_compl
  have hcomp_deriv : ∀ θ : ℝ, HasDerivAt (φ ∘ γ) 0 θ := fun θ ↦ by
    have hprops := orthonormal_arc_props he₁ he₂ hperp hr_pos θ
    have hγ_ne : ξ + γ θ ≠ 0 := by simpa only [γ, add_sub_cancel] using hprops.1
    have hdφ := (hdiff (γ θ) hγ_ne).differentiableAt (hopen.mem_nhds hγ_ne)
    have hγ_deriv : HasDerivAt γ (γ' θ) θ :=
      (((Real.hasDerivAt_cos θ).smul_const e₁).add
        ((Real.hasDerivAt_sin θ).smul_const e₂)).const_smul r |>.sub_const ξ
    rcases hcol (γ θ) hγ_ne with ⟨g, hg⟩
    refine (hdφ.hasFDerivAt.comp_hasDerivAt θ hγ_deriv).congr_deriv ?_
    rw [hg (γ' θ), show ξ + γ θ = r • (Real.cos θ • e₁ + Real.sin θ • e₂) from add_sub_cancel _ _,
      hprops.2, mul_zero]
  have heq := is_const_of_deriv_eq_zero (fun θ ↦ (hcomp_deriv θ).differentiableAt)
    (fun θ ↦ (hcomp_deriv θ).deriv) 0 θ₀
  have hγ0 : γ 0 = η₁ := by
    dsimp only [γ, e₁]; rw [Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero,
      smul_smul, mul_inv_cancel₀ hr_ne, one_smul, add_sub_cancel_left]
  have hγθ₀ : γ θ₀ = η₂ := by
    dsimp only [γ]; rw [hu₂_eq]; dsimp only [u₂]
    rw [smul_smul, mul_inv_cancel₀ hr_ne, one_smul, add_sub_cancel_left]
  simpa only [Function.comp_apply, hγ0, hγθ₀] using heq

/-- Deformed-length radial representation from gradient collinearity in dimension `2 ≤ n`: if
`f(ξ, η) = φ(ξ, η)(ξ + η)` and each `φ ξ` has Fréchet derivative collinear with `ξ + η` on
`{η | ξ + η ≠ 0}`, then there exists `h : ℝ → ℝⁿ → ℝ` such that `f(ξ, η) = h(‖ξ + η‖, ξ)(ξ + η)`
for all `ξ, η`. -/
theorem exists_radial_of_fderiv_collinear
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} (hn : 2 ≤ n)
    (hf : ∀ ξ η, f ξ η = φ ξ η • (ξ + η))
    (hdiff : ∀ ξ, DifferentiableOn ℝ (φ ξ) {η | ξ + η ≠ 0})
    (hcol : ∀ ξ η, ξ + η ≠ 0 → ∃ g : ℝ, ∀ v, fderiv ℝ (φ ξ) η v = g * ⟪ξ + η, v⟫_ℝ) :
    ∃ h : ℝ → EuclideanSpace ℝ (Fin n) → ℝ, ∀ ξ η, f ξ η = h ‖ξ + η‖ ξ • (ξ + η) := by
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  refine ⟨fun r ξ ↦ φ ξ (r • e₀ - ξ), fun ξ η ↦ ?_⟩
  by_cases hξη : ξ + η = 0
  · rw [hf ξ η, hξη, smul_zero, smul_zero]
  · have hnorm : ‖ξ + η‖ = ‖ξ + (‖ξ + η‖ • e₀ - ξ)‖ := by
      rw [add_sub_cancel, norm_smul, Real.norm_eq_abs, abs_norm, he₀, mul_one]
    rw [hf ξ η, eq_of_norm_deformedBond_eq_of_fderiv_collinear hn (hdiff ξ) (hcol ξ) hξη hnorm]

/-- Hyperelastic radial representation theorem in dimension `2 ≤ n`: every pairwise force kernel
that is collinear with the deformed bond (`IsCollinearWithDeformedBond f`) and hyperelastic with a
`C²` potential (`IsHyperelasticWith f Φ`) takes the form `f(ξ, η) = h(‖ξ + η‖, ξ)(ξ + η)`. -/
theorem exists_radial_of_isHyperelasticWith
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} (hn : 2 ≤ n)
    (hcol : IsCollinearWithDeformedBond f) (hhyp : IsHyperelasticWith f Φ)
    (hΦ : ∀ ξ, ContDiff ℝ 2 (Φ ξ)) :
    ∃ h : ℝ → EuclideanSpace ℝ (Fin n) → ℝ, ∀ ξ η, f ξ η = h ‖ξ + η‖ ξ • (ξ + η) := by
  let φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun ξ η ↦ ⟪f ξ η, ξ + η⟫_ℝ * (‖ξ + η‖ ^ 2)⁻¹
  have hfφ : ∀ ξ η, f ξ η = φ ξ η • (ξ + η) := by
    rcases (isCollinearWithDeformedBond_iff f).mp hcol with ⟨φ₀, hφ₀⟩
    intro ξ η; by_cases hξη : ξ + η = 0
    · rw [hξη, smul_zero, eq_neg_of_add_eq_zero_right hξη, hcol.apply_neg_self ξ]
    · dsimp only [φ]; rw [hφ₀ ξ η, real_inner_smul_left, real_inner_self_eq_norm_sq,
        mul_inv_cancel_right₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hξη))]
  have hdf : ∀ ξ, Differentiable ℝ (f ξ) := fun ξ ↦ by
    have hhyp' := (isHyperelasticWith_iff f Φ).mp hhyp
    let T := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
    have hfeq : f ξ = fun y ↦ T (fderiv ℝ (Φ ξ) y) := by
      ext y i; rw [(hhyp' ξ y).hasFDerivAt.fderiv]; simp [T]
    rw [hfeq]
    exact fun η ↦ T.toLinearIsometry.toContinuousLinearMap.differentiableAt.comp η
      ((hΦ ξ).contDiffAt.fderiv_right (m := 1) le_rfl |>.differentiableAt one_ne_zero)
  have hdiffφ : ∀ ξ, DifferentiableOn ℝ (φ ξ) {η | ξ + η ≠ 0} := fun ξ η hξη ↦
    (((hdf ξ η).inner ℝ (differentiableAt_id.const_add ξ)).mul
      (((differentiableAt_id.const_add ξ).norm_sq ℝ).inv
        (pow_ne_zero 2 (norm_ne_zero_iff.mpr hξη)))).differentiableWithinAt
  have hopen : ∀ ξ, IsOpen {η : EuclideanSpace ℝ (Fin n) | ξ + η ≠ 0} :=
    fun _ ↦ (isClosed_eq (continuous_const.add continuous_id) continuous_const).isOpen_compl
  refine exists_radial_of_fderiv_collinear hn hfφ hdiffφ fun ξ η hξη ↦ ?_
  have hdφ := (hdiffφ ξ η hξη).differentiableAt ((hopen ξ).mem_nhds hξη)
  rcases exists_smul_deformedBond_of_hasGradientAt (hfφ ξ) hdφ.hasGradientAt
    (hdf ξ η).hasFDerivAt (inner_fderiv_symm_of_isHyperelasticWith hhyp (hΦ ξ) η) hξη with ⟨c, hc⟩
  exact ⟨c, fun v ↦ by
    rw [hdφ.hasGradientAt.hasFDerivAt.fderiv, hc, InnerProductSpace.toDual_apply_apply,
      real_inner_smul_left]⟩

private lemma hasGradientAt_radialOrigin {h : ℝ → ℝ} (hh : Continuous h) :
    HasGradientAt (fun u : EuclideanSpace ℝ (Fin n) ↦ ∫ s in (0 : ℝ)..‖u‖, s * h s) 0 0 := by
  rw [hasGradientAt_iff_hasFDerivAt, map_zero, hasFDerivAt_iff_isLittleO_nhds_zero]
  have h0 : (∫ s in (0 : ℝ)..‖(0 : EuclideanSpace ℝ (Fin n))‖, s * h s) = 0 := by simp
  rcases (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hh.continuousOn with
    ⟨C, hC⟩
  let M : ℝ := max C 0
  have hbigO : (fun v : EuclideanSpace ℝ (Fin n) ↦
      (∫ s in (0 : ℝ)..‖(0 : EuclideanSpace ℝ (Fin n)) + v‖, s * h s) -
        (∫ s in (0 : ℝ)..‖(0 : EuclideanSpace ℝ (Fin n))‖, s * h s) -
        (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) v) =O[𝓝 0]
      (fun v : EuclideanSpace ℝ (Fin n) ↦ ‖v‖ ^ 2) := by
    refine IsBigO.of_bound M ?_
    filter_upwards [Metric.closedBall_mem_nhds (0 : EuclideanSpace ℝ (Fin n)) zero_lt_one] with v hv
    rw [Metric.mem_closedBall, dist_zero_right] at hv
    simp only [zero_add, h0, sub_zero, zero_apply, Real.norm_eq_abs, abs_pow, abs_norm]
    have hbound : ∀ s ∈ Set.uIoc (0 : ℝ) ‖v‖, ‖s * h s‖ ≤ ‖v‖ * M := fun s hs ↦ by
      rw [Set.uIoc_of_le (norm_nonneg v)] at hs; rw [norm_mul, Real.norm_eq_abs, abs_of_pos hs.1]
      exact mul_le_mul hs.2 ((hC s ⟨hs.1.le, hs.2.trans hv⟩).trans (le_max_left C 0))
        (norm_nonneg _) (norm_nonneg v)
    calc |∫ s in (0 : ℝ)..‖v‖, s * h s| = ‖∫ s in (0 : ℝ)..‖v‖, s * h s‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ (‖v‖ * M) * |‖v‖ - 0| := intervalIntegral.norm_integral_le_of_norm_le_const hbound
      _ = M * ‖v‖ ^ 2 := by rw [sub_zero, abs_of_nonneg (norm_nonneg v)]; ring
  refine hbigO.trans_isLittleO (isLittleO_iff.mpr fun c hc ↦ ?_)
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin n)) hc] with v hv
  rw [Metric.mem_ball, dist_zero_right] at hv
  rw [Real.norm_eq_abs, abs_pow, abs_norm, sq]
  exact mul_le_mul_of_nonneg_right hv.le (norm_nonneg v)

private lemma hasGradientAt_radialVec {h : ℝ → ℝ} (hh : Continuous h)
    (u : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun v : EuclideanSpace ℝ (Fin n) ↦ ∫ s in (0 : ℝ)..‖v‖, s * h s)
      (h ‖u‖ • u) u := by
  by_cases hu : u = 0
  · subst hu; rw [smul_zero]; exact hasGradientAt_radialOrigin hh
  · have hnorm_ne : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
    have hsq_ne : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 hnorm_ne
    have hnorm_fderiv : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin n) ↦ ‖v‖)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (‖u‖⁻¹ • u)) u := by
      have hsqrt := ((Real.hasDerivAt_sqrt hsq_ne).comp_hasFDerivAt u
        (hasStrictFDerivAt_norm_sq u).hasFDerivAt).congr_of_eventuallyEq
        (Eventually.of_forall fun v ↦ (Real.sqrt_sq (norm_nonneg v)).symm)
      refine hsqrt.congr_fderiv ?_; ext w; rw [Real.sqrt_sq (norm_nonneg u)]
      simp only [smul_apply, innerSL_apply_apply, InnerProductSpace.toDual_apply_apply,
        nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, real_inner_smul_left]; field_simp [hnorm_ne]
    have hcont_sh : Continuous (fun s : ℝ ↦ s * h s) := continuous_id.mul hh
    have hftc : HasDerivAt (fun r : ℝ ↦ ∫ s in (0 : ℝ)..r, s * h s) (‖u‖ * h ‖u‖) ‖u‖ :=
      intervalIntegral.integral_hasDerivAt_right (hcont_sh.intervalIntegrable 0 ‖u‖)
        hcont_sh.aestronglyMeasurable.stronglyMeasurableAtFilter hcont_sh.continuousAt
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (hftc.comp_hasFDerivAt u hnorm_fderiv).congr_fderiv ?_; ext w
    change (‖u‖ * h ‖u‖) * ⟪‖u‖⁻¹ • u, w⟫_ℝ = ⟪h ‖u‖ • u, w⟫_ℝ
    rw [real_inner_smul_left, real_inner_smul_left]; field_simp [hnorm_ne]

/-- Sufficiency of the radial integral micro-potential in every dimension `n`: for any continuous
profile `h : ℝ → ℝ`, the potential `η ↦ ∫ s in 0..‖ξ + η‖, s * h s` has gradient
`h ‖ξ + η‖ • (ξ + η)` at every `η` (including at `ξ + η = 0`). -/
theorem hasGradientAt_radialPotential {h : ℝ → ℝ} (hh : Continuous h)
    (ξ η : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ∫ s in (0 : ℝ)..‖ξ + y‖, s * h s)
      (h ‖ξ + η‖ • (ξ + η)) η := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((hasGradientAt_radialVec hh (ξ + η)).hasFDerivAt.comp η
    ((hasFDerivAt_id η).const_add ξ)).congr_fderiv ?_
  ext w; simp [InnerProductSpace.toDual_apply_apply]

/-- Any radial bond force kernel `f(ξ, η) = h(‖ξ + η‖, ξ)(ξ + η)` whose scalar profile `r ↦ h(r, ξ)`
is continuous for every `ξ` is globally hyperelastic with potential
`Φ(ξ, η) = ∫ s in 0..‖ξ + η‖, s * h(s, ξ)` in all dimensions `n`. -/
theorem isHyperelasticWith_radialKernel
    {h : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hh : ∀ ξ, Continuous (fun s ↦ h s ξ)) :
    IsHyperelasticWith (fun ξ η : EuclideanSpace ℝ (Fin n) ↦ h ‖ξ + η‖ ξ • (ξ + η))
      (fun ξ η : EuclideanSpace ℝ (Fin n) ↦ ∫ s in (0 : ℝ)..‖ξ + η‖, s * h s ξ) :=
  (isHyperelasticWith_iff _ _).mpr fun ξ η ↦ hasGradientAt_radialPotential (hh ξ) ξ η

private noncomputable def householderEquiv {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := by
  have hu2 : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  let L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun x ↦ x - (2 * ⟪u, x⟫_ℝ / ‖u‖ ^ 2) • u
      map_add' := fun x y ↦ by
        rw [inner_add_right]; ext i
        simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      map_smul' := fun c x ↦ by
        rw [real_inner_smul_right]; ext i
        simp only [RingHom.id_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring }
  have hinv : ∀ x, L (L x) = x := fun x ↦ by
    have hux : ⟪u, L x⟫_ℝ = -⟪u, x⟫_ℝ := by
      dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk]
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hu2]; ring
    dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk] at hux ⊢; rw [hux]; ext i
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; field_simp [hu2]; ring
  have hnorm : ∀ x, ‖L x‖ = ‖x‖ := fun x ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk]
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right,
      real_inner_comm u x]; field_simp [hu2]; ring
  exact { toLinearEquiv := LinearEquiv.ofInvolutive L hinv, norm_map' := hnorm }

private lemma exists_linearIsometryEquiv_map_eq_of_norm_eq
    {a b : EuclideanSpace ℝ (Fin n)} (h : ‖a‖ = ‖b‖) :
    ∃ Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n), Q a = b := by
  by_cases hab : a = b
  · exact ⟨LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin n)), hab⟩
  · have hu : a - b ≠ 0 := sub_ne_zero.mpr hab
    refine ⟨householderEquiv hu, ?_⟩
    change a - (2 * ⟪a - b, a⟫_ℝ / ‖a - b‖ ^ 2) • (a - b) = b
    have hinner : 2 * ⟪a - b, a⟫_ℝ = ‖a - b‖ ^ 2 := by
      rw [norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm b a, ← h]
      ring
    rw [hinner, div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)), one_smul, sub_sub_cancel]

/-- Isotropic hyperelastic reduction (`[NeZero n]`): if `f(ξ, η) = h(‖ξ + η‖, ξ)(ξ + η)` satisfies
`IsIsotropicKernel f`, then its dependence on the reference bond vector `ξ` reduces to `‖ξ‖`, i.e.,
there exists `h_iso : ℝ → ℝ → ℝ` such that `f(ξ, η) = h_iso(‖ξ + η‖, ‖ξ‖)(ξ + η)`. -/
theorem exists_isotropic_radial_of_isIsotropicKernel [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ∀ ξ η, f ξ η = h ‖ξ + η‖ ξ • (ξ + η)) (hiso : IsIsotropicKernel f) :
    ∃ h_iso : ℝ → ℝ → ℝ, ∀ ξ η, f ξ η = h_iso ‖ξ + η‖ ‖ξ‖ • (ξ + η) := by
  rw [isIsotropicKernel_iff] at hiso
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, NeZero.pos n⟩ 1
  refine ⟨fun r s ↦ h r (s • e₀), fun ξ η ↦ ?_⟩
  have hnorm : ‖‖ξ‖ • e₀‖ = ‖ξ‖ := by simp [e₀, norm_smul]
  rcases exists_linearIsometryEquiv_map_eq_of_norm_eq hnorm with ⟨Q, hQ⟩
  calc f ξ η = f (Q (‖ξ‖ • e₀)) (Q (Q.symm η)) := by rw [hQ, Q.apply_symm_apply]
    _ = Q (h ‖‖ξ‖ • e₀ + Q.symm η‖ (‖ξ‖ • e₀) • (‖ξ‖ • e₀ + Q.symm η)) := by rw [hiso, hf]
    _ = h ‖ξ + η‖ (‖ξ‖ • e₀) • (ξ + η) := by
      rw [map_smul, map_add, ← Q.norm_map (‖ξ‖ • e₀ + Q.symm η), map_add, hQ, Q.apply_symm_apply]

/-- Every isotropic radial kernel `f(ξ, η) = h_iso(‖ξ + η‖, ‖ξ‖)(ξ + η)` satisfies Newton's third
law `IsActioReactio`. -/
theorem isActioReactio_isotropicRadialKernel (h_iso : ℝ → ℝ → ℝ) :
    IsActioReactio (fun ξ η : EuclideanSpace ℝ (Fin n) ↦ h_iso ‖ξ + η‖ ‖ξ‖ • (ξ + η)) :=
  (isActioReactio_iff _).mpr fun ξ η ↦ by
    rw [show -ξ + -η = -(ξ + η) from (neg_add ξ η).symm, norm_neg, norm_neg, smul_neg]

/-- Every isotropic radial kernel `f(ξ, η) = h_iso(‖ξ + η‖, ‖ξ‖)(ξ + η)` is collinear with the
deformed bond (`IsCollinearWithDeformedBond`). -/
theorem isCollinearWithDeformedBond_isotropicRadialKernel (h_iso : ℝ → ℝ → ℝ) :
    IsCollinearWithDeformedBond
      (fun ξ η : EuclideanSpace ℝ (Fin n) ↦ h_iso ‖ξ + η‖ ‖ξ‖ • (ξ + η)) :=
  (isCollinearWithDeformedBond_iff _).mpr ⟨fun ξ η ↦ h_iso ‖ξ + η‖ ‖ξ‖, fun _ _ ↦ rfl⟩

/-- Every isotropic radial kernel `f(ξ, η) = h_iso(‖ξ + η‖, ‖ξ‖)(ξ + η)` is orthogonally
equivariant (`IsIsotropicKernel`). -/
theorem isIsotropicKernel_isotropicRadialKernel (h_iso : ℝ → ℝ → ℝ) :
    IsIsotropicKernel (fun ξ η : EuclideanSpace ℝ (Fin n) ↦ h_iso ‖ξ + η‖ ‖ξ‖ • (ξ + η)) :=
  (isIsotropicKernel_iff _).mpr fun Q ξ η ↦ by
    rw [← map_add, Q.norm_map, Q.norm_map, map_smul, map_add]

/-- Every isotropic radial kernel `f(ξ, η) = h_iso(‖ξ + η‖, ‖ξ‖)(ξ + η)` with continuous radial
dependence `r ↦ h_iso(r, s)` satisfies `IsHyperelasticKernel`. -/
theorem isHyperelasticKernel_isotropicRadialKernel {h_iso : ℝ → ℝ → ℝ}
    (hh : ∀ s, Continuous (fun r ↦ h_iso r s)) :
    IsHyperelasticKernel (fun ξ η : EuclideanSpace ℝ (Fin n) ↦ h_iso ‖ξ + η‖ ‖ξ‖ • (ξ + η)) :=
  (isHyperelasticWith_radialKernel (h := fun r ξ ↦ h_iso r ‖ξ‖) fun ξ ↦ hh ‖ξ‖).isHyperelasticKernel

end RadialAndIsotropic

/-! ### 4. Linearized Hyperelastic Material and Micro-Modulus Tensor -/

section Linearization

variable {n : ℕ}
  {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}

/-- First-order Taylor approximation of a differentiable bond force kernel around `η = 0`: the
remainder `f(ξ, η) - linearizedKernel f ξ η` is `o(η)` as `η → 0`. -/
theorem isLittleO_sub_linearizedKernel
    {ξ : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ (f ξ) 0) :
    (fun η ↦ f ξ η - linearizedKernel f ξ η) =o[𝓝 0] (fun η ↦ η) :=
  (hasFDerivAt_iff_isLittleO_nhds_zero.mp hf.hasFDerivAt).congr_left fun η ↦ by
    rw [zero_add, linearizedKernel_def, microModulusTensor_apply, sub_add_eq_sub_sub]

/-- Differentiability at `η = 0` of a collinear bond force kernel `f(ξ, η) = φ(ξ, η)(ξ + η)` whose
scalar response `φ ξ` admits a gradient at `0`. -/
theorem differentiableAt_of_collinear_hasGradientAt
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} {ξ g₀ : EuclideanSpace ℝ (Fin n)}
    (hcol : ∀ η, f ξ η = φ ξ η • (ξ + η)) (hgrad : HasGradientAt (φ ξ) g₀ 0) :
    DifferentiableAt ℝ (f ξ) 0 := by
  rw [funext hcol]
  exact hgrad.hasFDerivAt.differentiableAt.smul (differentiableAt_id.const_add ξ)

/-- Explicit action of the second-order micro-modulus tensor `microModulusTensor f ξ` for a
collinear bond force kernel `f(ξ, η) = φ(ξ, η)(ξ + η)` with gradient `g₀ = ∇_η φ(ξ, 0)`:
`C(ξ) η = ⟪g₀, η⟫ ξ + φ(ξ, 0) η`. -/
theorem microModulusTensor_apply_of_collinear
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} {ξ g₀ : EuclideanSpace ℝ (Fin n)}
    (hcol : ∀ η, f ξ η = φ ξ η • (ξ + η)) (hgrad : HasGradientAt (φ ξ) g₀ 0)
    (η : EuclideanSpace ℝ (Fin n)) :
    microModulusTensor f ξ η = ⟪g₀, η⟫_ℝ • ξ + φ ξ 0 • η := by
  have hprod : HasFDerivAt (fun y ↦ φ ξ y • (ξ + y))
      (φ ξ 0 • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) +
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) g₀).smulRight
          (ξ + (0 : EuclideanSpace ℝ (Fin n)))) 0 :=
    hgrad.hasFDerivAt.smul ((hasFDerivAt_id (0 : EuclideanSpace ℝ (Fin n))).const_add ξ)
  rw [← funext hcol] at hprod
  rw [microModulusTensor_apply, hprod.fderiv]; simp [InnerProductSpace.toDual_apply_apply, add_comm]

private lemma fderiv_zero_conj_linearIsometryEquiv
    {g h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (hgh : ∀ y, g (Q y) = Q (h y)) (η : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ g 0 (Q η) = Q (fderiv ℝ h 0 η) := by
  have hfeq : g = fun y ↦ Q (h (Q.symm y)) := funext fun y ↦ by
    simpa only [Q.apply_symm_apply] using hgh (Q.symm y)
  by_cases hd : DifferentiableAt ℝ h 0
  · have hd' : HasFDerivAt h (fderiv ℝ h 0) (Q.symm 0) := by rw [map_zero]; exact hd.hasFDerivAt
    have hcomp : HasFDerivAt g (Q.toLinearIsometry.toContinuousLinearMap.comp
        ((fderiv ℝ h 0).comp Q.symm.toLinearIsometry.toContinuousLinearMap)) 0 := by
      rw [hfeq]; exact Q.toLinearIsometry.toContinuousLinearMap.hasFDerivAt.comp 0
        (hd'.comp 0 Q.symm.toLinearIsometry.toContinuousLinearMap.hasFDerivAt)
    rw [hcomp.fderiv]; simp
  · have hdQ : ¬ DifferentiableAt ℝ g 0 := fun hdQ ↦ hd <| by
      have hback : h = fun y ↦ Q.symm (g (Q y)) := funext fun y ↦ by rw [hgh y, Q.symm_apply_apply]
      rw [hback]; exact Q.symm.toLinearIsometry.toContinuousLinearMap.differentiableAt.comp 0
        (DifferentiableAt.comp 0 (by rw [map_zero]; exact hdQ)
          Q.toLinearIsometry.toContinuousLinearMap.differentiableAt)
    rw [fderiv_zero_of_not_differentiableAt hdQ, fderiv_zero_of_not_differentiableAt hd]; simp

/-- Evenness of the micro-modulus tensor `C(-ξ) = C(ξ)` for any kernel satisfying Newton's third
law `IsActioReactio`. -/
theorem microModulusTensor_neg (hf : IsActioReactio f) (ξ : EuclideanSpace ℝ (Fin n)) :
    microModulusTensor f (-ξ) = microModulusTensor f ξ := by
  ext η i; rw [microModulusTensor_apply, microModulusTensor_apply]
  have h := fderiv_zero_conj_linearIsometryEquiv (g := f (-ξ)) (h := f ξ)
    (LinearIsometryEquiv.neg ℝ) ((isActioReactio_iff f).mp hf ξ) (-η)
  simpa using congr_arg (fun w : EuclideanSpace ℝ (Fin n) ↦ (-w) i) h

/-- Orthogonal equivariance `C(Qξ)(Qη) = Q(C(ξ)η)` of the micro-modulus tensor for any isotropic
pairwise force kernel `IsIsotropicKernel f`. -/
theorem microModulusTensor_linearIsometryEquiv (hiso : IsIsotropicKernel f)
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (ξ η : EuclideanSpace ℝ (Fin n)) :
    microModulusTensor f (Q ξ) (Q η) = Q (microModulusTensor f ξ η) := by
  rw [microModulusTensor_apply, microModulusTensor_apply]
  exact fderiv_zero_conj_linearIsometryEquiv Q ((isIsotropicKernel_iff f).mp hiso Q ξ) η

/-- Symmetric isotropic micro-modulus decomposition and linearized kernel structure (`[NeZero n]`):
if `f(ξ, η) = φ(ξ, η)(ξ + η)` has differentiable scalar response `φ ξ` at `0`, symmetric
micro-modulus tensor `C(ξ)`, and satisfies `IsIsotropicKernel f`, then there exist scalar functions
`lam, f₀ : ℝ → ℝ` such that `C(ξ) = lam(‖ξ‖) (ξ ⊗ ξ) + f₀(‖ξ‖) I` and
`linearizedKernel f ξ η = f(ξ, 0) + (lam(‖ξ‖)(ξ ⊗ ξ) + f₀(‖ξ‖) I) η` for all `ξ, η`. -/
theorem exists_isotropic_microModulusTensor [NeZero n]
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hcol : ∀ ξ η, f ξ η = φ ξ η • (ξ + η)) (hdiff : ∀ ξ, DifferentiableAt ℝ (φ ξ) 0)
    (hsym : ∀ ξ v w, ⟪microModulusTensor f ξ v, w⟫_ℝ = ⟪microModulusTensor f ξ w, v⟫_ℝ)
    (hiso : IsIsotropicKernel f) :
    ∃ lam f₀ : ℝ → ℝ, ∀ ξ : EuclideanSpace ℝ (Fin n),
      microModulusTensor f ξ = lam ‖ξ‖ • rankOneSymm ξ +
        f₀ ‖ξ‖ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) ∧
      ∀ η, linearizedKernel f ξ η = f ξ 0 + (lam ‖ξ‖ • rankOneSymm ξ +
        f₀ ‖ξ‖ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) η := by
  rw [isIsotropicKernel_iff] at hiso
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, NeZero.pos n⟩ 1
  let g₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun ξ ↦ gradient (φ ξ) 0
  let μ : EuclideanSpace ℝ (Fin n) → ℝ := fun ξ ↦ ⟪g₀ ξ, ξ⟫_ℝ / ‖ξ‖ ^ 2
  refine ⟨fun r ↦ μ (r • e₀), fun r ↦ φ (r • e₀) 0, fun ξ ↦ ?_⟩
  have hC : microModulusTensor f ξ = μ (‖ξ‖ • e₀) • rankOneSymm ξ +
      φ (‖ξ‖ • e₀) 0 • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
    by_cases hξ : ξ = 0
    · subst hξ; ext η i
      rw [microModulusTensor_apply_of_collinear (hcol 0) (hdiff 0).hasGradientAt η]; simp
    · have hg_col : g₀ ξ = μ ξ • ξ := by
        have hnorm2 : ‖ξ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hξ)
        refine ext_inner_right ℝ fun v ↦ ?_
        have hvw := hsym ξ v ξ
        rw [microModulusTensor_apply_of_collinear (hcol ξ) (hdiff ξ).hasGradientAt v,
          microModulusTensor_apply_of_collinear (hcol ξ) (hdiff ξ).hasGradientAt ξ] at hvw
        simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at hvw
        rw [real_inner_comm ξ v] at hvw
        dsimp only [μ]; rw [real_inner_smul_left]; field_simp [hnorm2]; linarith
      have hnorm : ‖‖ξ‖ • e₀‖ = ‖ξ‖ := by simp [e₀, norm_smul]
      rcases exists_linearIsometryEquiv_map_eq_of_norm_eq hnorm with ⟨Q, hQ⟩
      have hev : (fun y : EuclideanSpace ℝ (Fin n) ↦ φ ξ (Q y)) =ᶠ[𝓝 0] φ (‖ξ‖ • e₀) := by
        filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin n))
          (norm_pos_iff.mpr hξ)] with y hy
        rw [Metric.mem_ball, dist_zero_right] at hy
        have hsum_ne : ξ + Q y ≠ 0 := fun hsum ↦ hy.ne <| by
          rw [← Q.norm_map y, eq_neg_of_add_eq_zero_right hsum, norm_neg]
        have hiso_eq := hiso Q (‖ξ‖ • e₀) y
        rw [hQ, hcol ξ (Q y), hcol (‖ξ‖ • e₀) y, map_smul, map_add, hQ] at hiso_eq
        exact smul_left_injective ℝ hsum_ne hiso_eq
      have hgrad_comp : HasGradientAt (fun y ↦ φ ξ (Q y)) (Q.symm (g₀ ξ)) 0 := by
        rw [hasGradientAt_iff_hasFDerivAt]
        have hd : HasFDerivAt (φ ξ)
            (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (g₀ ξ)) (Q 0) := by
          rw [map_zero]; exact (hdiff ξ).hasGradientAt.hasFDerivAt
        refine (hd.comp 0 Q.toLinearIsometry.toContinuousLinearMap.hasFDerivAt).congr_fderiv ?_
        ext v; change ⟪g₀ ξ, Q v⟫_ℝ = ⟪Q.symm (g₀ ξ), v⟫_ℝ
        rw [← Q.inner_map_map (Q.symm (g₀ ξ)) v, Q.apply_symm_apply]
      have hg_eq : g₀ (‖ξ‖ • e₀) = Q.symm (g₀ ξ) := (hdiff (‖ξ‖ • e₀)).hasGradientAt.unique
        (hasGradientAt_iff_hasFDerivAt.mpr (hgrad_comp.hasFDerivAt.congr_of_eventuallyEq hev.symm))
      have hμ_eq : μ (‖ξ‖ • e₀) = μ ξ := by
        dsimp only [μ]
        rw [hg_eq, hnorm, ← Q.inner_map_map (Q.symm (g₀ ξ)) (‖ξ‖ • e₀), Q.apply_symm_apply, hQ]
      dsimp only [g₀] at hg_col; ext η i
      rw [microModulusTensor_apply_of_collinear (hcol ξ) (hdiff ξ).hasGradientAt η,
        hg_col, (by simpa using hev.eq_of_nhds : φ ξ 0 = φ (‖ξ‖ • e₀) 0), ← hμ_eq]
      simp [rankOneSymm_apply, real_inner_smul_left, mul_smul]
  exact ⟨hC, fun η ↦ by rw [linearizedKernel_def, hC]⟩

end Linearization

end Papers.arxiv_2207_06194

end
