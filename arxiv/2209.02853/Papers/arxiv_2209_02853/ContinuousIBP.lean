module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Carter, Daozhi Han, Nan Jiang, "Second
   Order, Unconditionally Stable, Linear Ensemble Algorithms for the Magnetohydrodynamics
   Equations", arXiv:2209.02853, https://arxiv.org/abs/2209.02853, DOI:
   https://doi.org/10.1007/s10915-022-02091-4. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_02853.Defs
public import PaperLib.Analysis.LipschitzMaxwellRegularity.CostabelPotential
public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.GaussGreen
public import PaperLib.Analysis.PDE.IncompressibleFluid

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Distribution.TestFunction.Divergence
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace

/-!
# Continuous GPAV Energy Identity and Repaired Integration by Parts

This module formalizes the continuous GPAV chain rule and the repaired continuous MHD
integration-by-parts energy identities in Section 1 of John Carter, Daozhi Han, and Nan Jiang,
*"Second Order, Unconditionally Stable, Linear Ensemble Algorithms for the Magnetohydrodynamics
Equations"* (`arXiv:2209.02853`) under standard Lean axioms.

## Main declarations
- Continuous GPAV energy law: `continuous_gpav_chain_rule`.
- Boundary flux and box geometry: `ibpFlux`, `boundaryForcingIntegrand`, `ibpFlux_inner_eq`,
  `boxIcc`, `boxBoundaryForcingTerm`, `continuous_ibp_integrand_identity`.
- Repaired continuous IBP and modified energy identities on general bounded Gauss–Green domains,
  open 3D Euclidean balls, and coordinate boxes: `continuous_ibp_energy_identity_of_gaussGreen`,
  `continuous_ibp_energy_identity_of_gaussGreen_surface`,
  `continuous_ibp_energy_identity_of_gaussGreen_homogeneous`,
  `continuous_ibp_energy_identity_ball3`, `continuous_modified_energy_identity_of_gaussGreen`,
  `continuous_modified_energy_identity_ball3`, `continuous_ibp_energy_identity_repaired`,
  `continuous_ibp_energy_identity_repaired_homogeneous`, and
  `continuous_modified_energy_identity`.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_02853

open Bornology Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open TauCeti TauCeti.PDE
open scoped ContDiff Gradient InnerProductSpace Topology

section ContinuousGPAVAndIBP

private lemma hasDerivAt_integral_half_norm_sq {d : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (hΩ : MeasurableSet Ω) (t δ : ℝ) (hδ : 0 < δ)
    (v : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hv_meas : ∀ᶠ τ in 𝓝 t, AEStronglyMeasurable (fun x ↦ v (τ, x)) (volume.restrict Ω))
    (hv_int : IntegrableOn (fun x ↦ ‖v (t, x)‖ ^ 2) Ω)
    (hvt_meas : AEStronglyMeasurable (fun x ↦ deriv (fun σ ↦ v (σ, x)) t) (volume.restrict Ω))
    (hv_diff : ∀ x ∈ Ω, ∀ τ ∈ Metric.ball t δ, DifferentiableAt ℝ (fun σ ↦ v (σ, x)) τ)
    (bound : EuclideanSpace ℝ (Fin d) → ℝ) (hbound_int : IntegrableOn bound Ω)
    (hbound_le : ∀ x ∈ Ω, ∀ τ ∈ Metric.ball t δ,
      ‖v (τ, x)‖ * ‖deriv (fun σ ↦ v (σ, x)) τ‖ ≤ bound x) :
    HasDerivAt (fun τ ↦ ∫ x in Ω, (1 / 2 : ℝ) * ‖v (τ, x)‖ ^ 2)
      (∫ x in Ω, ⟪v (t, x), deriv (fun σ ↦ v (σ, x)) t⟫_ℝ) t := by
  let μ := volume.restrict Ω
  let F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun τ x ↦ (1 / 2 : ℝ) * ‖v (τ, x)‖ ^ 2
  let F' : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun τ x ↦ ⟪v (τ, x), deriv (fun σ ↦ v (σ, x)) τ⟫_ℝ
  have hF_meas : ∀ᶠ τ in 𝓝 t, AEStronglyMeasurable (F τ) μ := by
    filter_upwards [hv_meas] with τ hτ
    exact (continuous_const.mul (continuous_norm.pow 2)).comp_aestronglyMeasurable hτ
  have hF_int : Integrable (F t) μ := by simpa [F, IntegrableOn, μ] using hv_int.const_mul (1 / 2)
  have h_bound : ∀ᵐ x ∂μ, ∀ τ ∈ Metric.ball t δ, ‖F' τ x‖ ≤ bound x := by
    filter_upwards [ae_restrict_mem hΩ] with x hx τ hτ
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (hbound_le x hx τ hτ)
  have h_diff : ∀ᵐ x ∂μ, ∀ τ ∈ Metric.ball t δ, HasDerivAt (F · x) (F' τ x) τ := by
    filter_upwards [ae_restrict_mem hΩ] with x hx τ hτ
    have hd := (hv_diff x hx τ hτ).hasDerivAt
    have hsq : HasDerivAt (fun σ ↦ ‖v (σ, x)‖ ^ 2) (2 * F' τ x) τ := by
      simpa [F', two_mul, real_inner_comm] using hd.hasFDerivAt.norm_sq.hasDerivAt
    simpa [F] using hsq.const_mul (1 / 2 : ℝ)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t hδ)
    hF_meas hF_int (hv_meas.self_of_nhds.inner hvt_meas) h_bound hbound_int h_diff).2

/-- Continuous GPAV chain rule (`FEnergyEq`, Section 1, line 309): for
`E(τ) = strongShiftedEnergy Ω s C₀ (u (τ, ·)) (B (τ, ·))` and `R(τ) = gp.G (E(τ))`,
`F'(R(t)) dR/dt = ∫_Ω u · ∂_t u + ∫_Ω s B · ∂_t B`. -/
theorem continuous_gpav_chain_rule {d : ℕ} (gp : GPAVPair)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (hΩ : MeasurableSet Ω) (s C₀ t δ : ℝ) (hδ : 0 < δ)
    (u B : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hu_meas : ∀ᶠ τ in 𝓝 t, AEStronglyMeasurable (fun x ↦ u (τ, x)) (volume.restrict Ω))
    (hB_meas : ∀ᶠ τ in 𝓝 t, AEStronglyMeasurable (fun x ↦ B (τ, x)) (volume.restrict Ω))
    (hu_int : IntegrableOn (fun x ↦ ‖u (t, x)‖ ^ 2) Ω)
    (hB_int : IntegrableOn (fun x ↦ ‖B (t, x)‖ ^ 2) Ω)
    (hut_meas : AEStronglyMeasurable (fun x ↦ deriv (fun σ ↦ u (σ, x)) t) (volume.restrict Ω))
    (hBt_meas : AEStronglyMeasurable (fun x ↦ deriv (fun σ ↦ B (σ, x)) t) (volume.restrict Ω))
    (hu_diff : ∀ x ∈ Ω, ∀ τ ∈ Metric.ball t δ, DifferentiableAt ℝ (fun σ ↦ u (σ, x)) τ)
    (hB_diff : ∀ x ∈ Ω, ∀ τ ∈ Metric.ball t δ, DifferentiableAt ℝ (fun σ ↦ B (σ, x)) τ)
    (boundU boundB : EuclideanSpace ℝ (Fin d) → ℝ)
    (hboundU_int : IntegrableOn boundU Ω) (hboundB_int : IntegrableOn boundB Ω)
    (hboundU_le : ∀ x ∈ Ω, ∀ τ ∈ Metric.ball t δ,
      ‖u (τ, x)‖ * ‖deriv (fun σ ↦ u (σ, x)) τ‖ ≤ boundU x)
    (hboundB_le : ∀ x ∈ Ω, ∀ τ ∈ Metric.ball t δ,
      ‖B (τ, x)‖ * ‖deriv (fun σ ↦ B (σ, x)) τ‖ ≤ boundB x)
    (hE_pos : ∀ᶠ τ in 𝓝 t,
      0 < strongShiftedEnergy Ω s C₀ (fun x ↦ u (τ, x)) (fun x ↦ B (τ, x)))
    (hG_diff : DifferentiableAt ℝ gp.G
      (strongShiftedEnergy Ω s C₀ (fun x ↦ u (t, x)) (fun x ↦ B (t, x)))) :
    let E : ℝ → ℝ := fun τ ↦ strongShiftedEnergy Ω s C₀ (fun x ↦ u (τ, x)) (fun x ↦ B (τ, x))
    let R : ℝ → ℝ := fun τ ↦ gp.G (E τ)
    deriv gp.F (R t) * deriv R t =
      (∫ x in Ω, ⟪u (t, x), deriv (fun σ ↦ u (σ, x)) t⟫_ℝ) +
        ∫ x in Ω, s * ⟪B (t, x), deriv (fun σ ↦ B (σ, x)) t⟫_ℝ := by
  intro E R
  have hEu := hasDerivAt_integral_half_norm_sq Ω hΩ t δ hδ u hu_meas hu_int hut_meas hu_diff
    boundU hboundU_int hboundU_le
  have hEB : HasDerivAt (fun τ ↦ ∫ x in Ω, (s / 2 : ℝ) * ‖B (τ, x)‖ ^ 2)
      (∫ x in Ω, s * ⟪B (t, x), deriv (fun σ ↦ B (σ, x)) t⟫_ℝ) t := by
    have hsmul := (hasDerivAt_integral_half_norm_sq Ω hΩ t δ hδ B hB_meas hB_int hBt_meas hB_diff
      boundB hboundB_int hboundB_le).const_mul s
    have hf1 : (fun τ ↦ s * ∫ x in Ω, (1 / 2 : ℝ) * ‖B (τ, x)‖ ^ 2) =
        fun τ ↦ ∫ x in Ω, (s / 2 : ℝ) * ‖B (τ, x)‖ ^ 2 := funext fun τ ↦ by
      rw [← integral_const_mul]; exact setIntegral_congr_fun hΩ fun x _ ↦ by ring
    rw [hf1, ← integral_const_mul] at hsmul
    exact hsmul
  have hE_deriv : HasDerivAt E ((∫ x in Ω, ⟪u (t, x), deriv (fun σ ↦ u (σ, x)) t⟫_ℝ) +
      ∫ x in Ω, s * ⟪B (t, x), deriv (fun σ ↦ B (σ, x)) t⟫_ℝ) t := by
    simpa [E, strongShiftedEnergy_def] using (hEu.add hEB).add_const C₀
  have hFR_deriv := (gp.differentiableOn_F.differentiableAt
    (isOpen_Ioi.mem_nhds (gp.G_pos hE_pos.self_of_nhds))).hasDerivAt.comp t
      (hG_diff.comp t hE_deriv.differentiableAt).hasDerivAt
  refine hFR_deriv.unique (hE_deriv.congr_of_eventuallyEq ?_)
  filter_upwards [hE_pos] with τ hτ
  exact gp.F_G_id hτ

theorem continuous_gpav_chain_rule_of_isBounded {d : ℕ} (gp : GPAVPair)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (hΩm : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    (s C₀ t δ : ℝ) (hδ : 0 < δ)
    (u B : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hu_cont : ContinuousOn u (Metric.closedBall t δ ×ˢ closure Ω))
    (hB_cont : ContinuousOn B (Metric.closedBall t δ ×ˢ closure Ω))
    (hut_cont : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      deriv (fun σ ↦ u (σ, q.2)) q.1) (Metric.closedBall t δ ×ˢ closure Ω))
    (hBt_cont : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      deriv (fun σ ↦ B (σ, q.2)) q.1) (Metric.closedBall t δ ×ˢ closure Ω))
    (hu_diff : ∀ x ∈ Ω, ∀ τ ∈ Metric.ball t δ, DifferentiableAt ℝ (fun σ ↦ u (σ, x)) τ)
    (hB_diff : ∀ x ∈ Ω, ∀ τ ∈ Metric.ball t δ, DifferentiableAt ℝ (fun σ ↦ B (σ, x)) τ)
    (hE_pos : ∀ τ ∈ Metric.ball t δ,
      0 < strongShiftedEnergy Ω s C₀ (fun x ↦ u (τ, x)) (fun x ↦ B (τ, x)))
    (hG_diff : DifferentiableAt ℝ gp.G
      (strongShiftedEnergy Ω s C₀ (fun x ↦ u (t, x)) (fun x ↦ B (t, x)))) :
    let E : ℝ → ℝ := fun τ ↦ strongShiftedEnergy Ω s C₀ (fun x ↦ u (τ, x)) (fun x ↦ B (τ, x))
    let R : ℝ → ℝ := fun τ ↦ gp.G (E τ)
    deriv gp.F (R t) * deriv R t =
      (∫ x in Ω, ⟪u (t, x), deriv (fun σ ↦ u (σ, x)) t⟫_ℝ) +
        ∫ x in Ω, s * ⟪B (t, x), deriv (fun σ ↦ B (σ, x)) t⟫_ℝ := by
  have hKcl : IsCompact (closure Ω) := hΩb.isCompact_closure
  have hK : IsCompact (Metric.closedBall t δ ×ˢ closure Ω) := (isCompact_closedBall t δ).prod hKcl
  obtain ⟨Mu, hMu⟩ := hK.exists_bound_of_continuousOn hu_cont
  obtain ⟨MB, hMB⟩ := hK.exists_bound_of_continuousOn hB_cont
  obtain ⟨Mut, hMut⟩ := hK.exists_bound_of_continuousOn hut_cont
  obtain ⟨MBt, hMBt⟩ := hK.exists_bound_of_continuousOn hBt_cont
  have slice : ∀ {f : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)},
      ContinuousOn f (Metric.closedBall t δ ×ˢ closure Ω) → ∀ τ ∈ Metric.ball t δ,
      ContinuousOn (fun x ↦ f (τ, x)) (closure Ω) := fun hf τ hτ ↦
    hf.comp (continuous_const.prodMk continuous_id).continuousOn
      fun x hx ↦ ⟨Metric.ball_subset_closedBall hτ, hx⟩
  have ht_mem : t ∈ Metric.ball t δ := Metric.mem_ball_self hδ
  refine continuous_gpav_chain_rule gp Ω hΩm s C₀ t δ hδ u B
    (Filter.Eventually.mono (Metric.ball_mem_nhds t hδ) fun τ hτ ↦
      ((slice hu_cont τ hτ).mono subset_closure).aestronglyMeasurable hΩm)
    (Filter.Eventually.mono (Metric.ball_mem_nhds t hδ) fun τ hτ ↦
      ((slice hB_cont τ hτ).mono subset_closure).aestronglyMeasurable hΩm)
    (((slice hu_cont t ht_mem).norm.pow 2).integrableOn_compact hKcl |>.mono_set subset_closure)
    (((slice hB_cont t ht_mem).norm.pow 2).integrableOn_compact hKcl |>.mono_set subset_closure)
    (((slice hut_cont t ht_mem).mono subset_closure).aestronglyMeasurable hΩm)
    (((slice hBt_cont t ht_mem).mono subset_closure).aestronglyMeasurable hΩm)
    hu_diff hB_diff (fun _ ↦ Mu * Mut) (fun _ ↦ MB * MBt)
    ((continuousOn_const.integrableOn_compact hKcl).mono_set subset_closure)
    ((continuousOn_const.integrableOn_compact hKcl).mono_set subset_closure)
    (fun x hx τ hτ ↦ mul_le_mul (hMu (τ, x) ⟨Metric.ball_subset_closedBall hτ, subset_closure hx⟩)
      (hMut (τ, x) ⟨Metric.ball_subset_closedBall hτ, subset_closure hx⟩) (norm_nonneg _)
      ((norm_nonneg _).trans (hMu (τ, x) ⟨Metric.ball_subset_closedBall hτ, subset_closure hx⟩)))
    (fun x hx τ hτ ↦ mul_le_mul (hMB (τ, x) ⟨Metric.ball_subset_closedBall hτ, subset_closure hx⟩)
      (hMBt (τ, x) ⟨Metric.ball_subset_closedBall hτ, subset_closure hx⟩) (norm_nonneg _)
      ((norm_nonneg _).trans (hMB (τ, x) ⟨Metric.ball_subset_closedBall hτ, subset_closure hx⟩)))
    (Filter.Eventually.mono (Metric.ball_mem_nhds t hδ) hE_pos) hG_diff

/-- Explicit IBP boundary flux vector field whose normal component matches the integrand of
`boundaryForcingTerm` (`B_S`, Section 1, lines 335–337). -/
def ibpFlux {d : ℕ} (s ν γ : ℝ)
    (u B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p lam : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (-(1 / 2 : ℝ) * ‖u x‖ ^ 2) • u x - ((s / 2 : ℝ) * ‖B x‖ ^ 2) • u x +
    (ν / 2 : ℝ) • ∇ (fun y ↦ ‖u y‖ ^ 2) x - p x • u x +
    (s * ⟪B x, u x⟫_ℝ) • B x + (s * γ / 2 : ℝ) • ∇ (fun y ↦ ‖B y‖ ^ 2) x - (s * lam x) • B x

theorem ibpFlux_def {d : ℕ} (s ν γ : ℝ)
    (u B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p lam : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ibpFlux s ν γ u B p lam x =
      (-(1 / 2 : ℝ) * ‖u x‖ ^ 2) • u x - ((s / 2 : ℝ) * ‖B x‖ ^ 2) • u x +
        (ν / 2 : ℝ) • ∇ (fun y ↦ ‖u y‖ ^ 2) x - p x • u x +
        (s * ⟪B x, u x⟫_ℝ) • B x + (s * γ / 2 : ℝ) • ∇ (fun y ↦ ‖B y‖ ^ 2) x -
        (s * lam x) • B x := by
  rfl

/-- Pointwise integrand of `boundaryForcingTerm` (`B_S`, Section 1, lines 335–337) in normal
direction `n`. -/
def boundaryForcingIntegrand {d : ℕ} (s ν γ : ℝ)
    (u B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p lam : EuclideanSpace ℝ (Fin d) → ℝ) (n x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -(1 / 2 : ℝ) * ‖u x‖ ^ 2 * ⟪u x, n⟫_ℝ - (s / 2 : ℝ) * ‖B x‖ ^ 2 * ⟪u x, n⟫_ℝ +
    ν * ⟪u x, fderiv ℝ u x n⟫_ℝ - p x * ⟪u x, n⟫_ℝ + s * ⟪B x, u x⟫_ℝ * ⟪B x, n⟫_ℝ +
    s * γ * ⟪B x, fderiv ℝ B x n⟫_ℝ - s * lam x * ⟪B x, n⟫_ℝ

theorem boundaryForcingIntegrand_def {d : ℕ} (s ν γ : ℝ)
    (u B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p lam : EuclideanSpace ℝ (Fin d) → ℝ) (n x : EuclideanSpace ℝ (Fin d)) :
    boundaryForcingIntegrand s ν γ u B p lam n x =
      -(1 / 2 : ℝ) * ‖u x‖ ^ 2 * ⟪u x, n⟫_ℝ - (s / 2 : ℝ) * ‖B x‖ ^ 2 * ⟪u x, n⟫_ℝ +
        ν * ⟪u x, fderiv ℝ u x n⟫_ℝ - p x * ⟪u x, n⟫_ℝ + s * ⟪B x, u x⟫_ℝ * ⟪B x, n⟫_ℝ +
        s * γ * ⟪B x, fderiv ℝ B x n⟫_ℝ - s * lam x * ⟪B x, n⟫_ℝ := by
  rfl

theorem boundaryForcingTerm_eq_setIntegral_integrand {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (s ν γ : ℝ) (nHat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p lam : EuclideanSpace ℝ (Fin d) → ℝ) :
    boundaryForcingTerm Ω s ν γ nHat u B p lam =
      ∫ x in frontier Ω,
        boundaryForcingIntegrand s ν γ u B p lam (nHat x) x ∂euclideanSurfaceMeasure Ω := by
  rw [boundaryForcingTerm_def]
  rfl

/-- Normal component `⟪ibpFlux s ν γ u B p lam x, nHat x⟫_ℝ` equals the `B_S` integrand from
`Defs.lean` whenever `u` and `B` are Fréchet differentiable at `x`. -/
theorem ibpFlux_inner_eq {d : ℕ} (s ν γ : ℝ)
    {u B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (p lam : EuclideanSpace ℝ (Fin d) → ℝ)
    (nHat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {x : EuclideanSpace ℝ (Fin d)} (hu : DifferentiableAt ℝ u x) (hB : DifferentiableAt ℝ B x) :
    ⟪ibpFlux s ν γ u B p lam x, nHat x⟫_ℝ =
      boundaryForcingIntegrand s ν γ u B p lam (nHat x) x := by
  have hgu : ⟪∇ (fun y ↦ ‖u y‖ ^ 2) x, nHat x⟫_ℝ = 2 * ⟪u x, fderiv ℝ u x (nHat x)⟫_ℝ := by
    rw [inner_gradient_left, hu.hasFDerivAt.norm_sq.fderiv]; simp [two_mul]
  have hgB : ⟪∇ (fun y ↦ ‖B y‖ ^ 2) x, nHat x⟫_ℝ = 2 * ⟪B x, fderiv ℝ B x (nHat x)⟫_ℝ := by
    rw [inner_gradient_left, hB.hasFDerivAt.norm_sq.fderiv]; simp [two_mul]
  rw [ibpFlux_def, boundaryForcingIntegrand_def]
  simp only [inner_sub_left, inner_add_left, real_inner_smul_left, hgu, hgB]
  ring

private lemma pointwiseDiv_smul_local {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {φ : E → ℝ} {u : E → E} {x : E}
    (hφ : DifferentiableAt ℝ φ x) (hu : DifferentiableAt ℝ u x) :
    pointwiseDiv (fun y ↦ φ y • u y) x = ⟪∇ φ x, u x⟫_ℝ + φ x * pointwiseDiv u x := by
  rw [pointwiseDiv_apply, pointwiseDiv_apply, TauCeti.trace_fderiv_smul hφ hu,
    inner_gradient_left, add_comm]

private lemma pointwiseDiv_add_local {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f g : E → E} {x : E} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pointwiseDiv (fun y ↦ f y + g y) x = pointwiseDiv f x + pointwiseDiv g x := by
  rw [pointwiseDiv_apply, fderiv_fun_add hf hg, ContinuousLinearMap.toLinearMap_add, map_add,
    pointwiseDiv_apply, pointwiseDiv_apply]

private lemma pointwiseDiv_sub_local {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f g : E → E} {x : E} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pointwiseDiv (fun y ↦ f y - g y) x = pointwiseDiv f x - pointwiseDiv g x := by
  rw [pointwiseDiv_apply, fderiv_fun_sub hf hg, ContinuousLinearMap.toLinearMap_sub, map_sub,
    pointwiseDiv_apply, pointwiseDiv_apply]

private lemma pointwiseDiv_const_smul_grad_local {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (c : ℝ) {φ : E → ℝ} {x : E}
    (hφ : DifferentiableAt ℝ (∇ φ) x) :
    pointwiseDiv (fun y ↦ c • ∇ φ y) x = c * Δ φ x := by
  have hd : HasFDerivAt (fun y ↦ c • ∇ φ y) (c • fderiv ℝ (∇ φ) x) x :=
    hφ.hasFDerivAt.const_smul c
  rw [pointwiseDiv_apply, hd.fderiv, ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul,
    TauCeti.laplacian_eq_trace_iteratedGradientChain_one, TauCeti.iteratedGradientChain_succ,
    TauCeti.iteratedGradientChain_zero]

/-- Pointwise divergence identity underlying the repaired continuous MHD IBP step
(Section 1, lines 330–331). -/
theorem continuous_ibp_integrand_identity {d : ℕ} (s ν γ : ℝ)
    {u B f gCurl : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p lam : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hu : ContDiffAt ℝ 2 u x) (hB : ContDiffAt ℝ 2 B x)
    (hp : DifferentiableAt ℝ p x) (hlam : DifferentiableAt ℝ lam x)
    (hdivU : pointwiseDiv u x = 0) (hdivB : pointwiseDiv B x = 0) :
    ⟪u x, ν • Δ u x - ∇ p x + s • directionalConvection B B x -
        directionalConvection u u x + f x⟫_ℝ +
      s * ⟪B x, γ • Δ B x - ∇ lam x + directionalConvection B u x -
        directionalConvection u B x + gCurl x⟫_ℝ =
      -(ν * ∑ i : Fin d, ‖fderiv ℝ u x (EuclideanSpace.single i 1)‖ ^ 2 +
          s * γ * ∑ i : Fin d, ‖fderiv ℝ B x (EuclideanSpace.single i 1)‖ ^ 2) +
        (⟪f x, u x⟫_ℝ + s * ⟪gCurl x, B x⟫_ℝ) +
        pointwiseDiv (ibpFlux s ν γ u B p lam) x := by
  have hu1 : DifferentiableAt ℝ u x := hu.differentiableAt (by norm_num)
  have hB1 : DifferentiableAt ℝ B x := hB.differentiableAt (by norm_num)
  have huSq1 := hu1.hasFDerivAt.norm_sq.differentiableAt
  have hBSq1 := hB1.hasFDerivAt.norm_sq.differentiableAt
  have hgu1 : DifferentiableAt ℝ (∇ (fun y ↦ ‖u y‖ ^ 2)) x :=
    ((hu.norm_sq ℝ).gradient_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hgB1 : DifferentiableAt ℝ (∇ (fun y ↦ ‖B y‖ ^ 2)) x :=
    ((hB.norm_sq ℝ).gradient_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  let f1 := fun y ↦ (-(1 / 2 : ℝ) * ‖u y‖ ^ 2) • u y
  let f2 := fun y ↦ ((s / 2 : ℝ) * ‖B y‖ ^ 2) • u y
  let f3 := fun y ↦ (ν / 2 : ℝ) • ∇ (fun z ↦ ‖u z‖ ^ 2) y
  let f4 := fun y ↦ p y • u y
  let f5 := fun y ↦ (s * ⟪B y, u y⟫_ℝ) • B y
  let f6 := fun y ↦ (s * γ / 2 : ℝ) • ∇ (fun z ↦ ‖B z‖ ^ 2) y
  let f7 := fun y ↦ (s * lam y) • B y
  have ht1 : DifferentiableAt ℝ f1 x := (huSq1.const_mul (-(1 / 2 : ℝ))).smul hu1
  have ht2 : DifferentiableAt ℝ f2 x := (hBSq1.const_mul (s / 2 : ℝ)).smul hu1
  have ht3 : DifferentiableAt ℝ f3 x := hgu1.const_smul (ν / 2 : ℝ)
  have ht4 : DifferentiableAt ℝ f4 x := hp.smul hu1
  have ht5 : DifferentiableAt ℝ f5 x := ((hB1.inner ℝ hu1).const_mul s).smul hB1
  have ht6 : DifferentiableAt ℝ f6 x := hgB1.const_smul (s * γ / 2 : ℝ)
  have ht7 : DifferentiableAt ℝ f7 x := (hlam.const_mul s).smul hB1
  have hdiv_eq : pointwiseDiv (ibpFlux s ν γ u B p lam) x =
      pointwiseDiv f1 x - pointwiseDiv f2 x + pointwiseDiv f3 x -
      pointwiseDiv f4 x + pointwiseDiv f5 x + pointwiseDiv f6 x - pointwiseDiv f7 x := by
    rw [show ibpFlux s ν γ u B p lam =
        fun y ↦ (((((f1 y - f2 y) + f3 y) - f4 y) + f5 y) + f6 y) - f7 y from
      funext (ibpFlux_def s ν γ u B p lam)]
    rw [pointwiseDiv_sub_local
        ((((ht1.fun_sub ht2).fun_add ht3).fun_sub ht4).fun_add ht5 |>.fun_add ht6) ht7,
      pointwiseDiv_add_local ((((ht1.fun_sub ht2).fun_add ht3).fun_sub ht4).fun_add ht5) ht6,
      pointwiseDiv_add_local (((ht1.fun_sub ht2).fun_add ht3).fun_sub ht4) ht5,
      pointwiseDiv_sub_local ((ht1.fun_sub ht2).fun_add ht3) ht4,
      pointwiseDiv_add_local (ht1.fun_sub ht2) ht3, pointwiseDiv_sub_local ht1 ht2]
  have hd1 : pointwiseDiv f1 x = -⟪u x, directionalConvection u u x⟫_ℝ := by
    rw [pointwiseDiv_smul_local (huSq1.const_mul (-(1 / 2 : ℝ))) hu1, hdivU, mul_zero, add_zero,
      inner_gradient_left, fderiv_const_mul huSq1, smul_apply, smul_eq_mul,
      hu1.hasFDerivAt.norm_sq.fderiv]
    simp only [directionalConvection_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.comp_apply, coe_innerSL_apply]
    ring
  have hd2 : pointwiseDiv f2 x = s * ⟪B x, directionalConvection u B x⟫_ℝ := by
    rw [pointwiseDiv_smul_local (hBSq1.const_mul (s / 2 : ℝ)) hu1, hdivU, mul_zero, add_zero,
      inner_gradient_left, fderiv_const_mul hBSq1, smul_apply, smul_eq_mul,
      hB1.hasFDerivAt.norm_sq.fderiv]
    simp only [directionalConvection_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.comp_apply, coe_innerSL_apply]
    ring
  have hd3 : pointwiseDiv f3 x =
      ν * ∑ i : Fin d, ‖fderiv ℝ u x (EuclideanSpace.single i 1)‖ ^ 2 + ν * ⟪u x, Δ u x⟫_ℝ := by
    rw [pointwiseDiv_const_smul_grad_local (ν / 2 : ℝ) hgu1,
      hu.laplacian_norm_sq (EuclideanSpace.basisFun (Fin d) ℝ)]
    simp only [EuclideanSpace.basisFun_apply]; ring
  have hd4 : pointwiseDiv f4 x = ⟪∇ p x, u x⟫_ℝ := by
    rw [pointwiseDiv_smul_local hp hu1, hdivU, mul_zero, add_zero]
  have hd5 : pointwiseDiv f5 x =
      s * ⟪B x, directionalConvection B u x⟫_ℝ + s * ⟪u x, directionalConvection B B x⟫_ℝ := by
    rw [pointwiseDiv_smul_local ((hB1.inner ℝ hu1).const_mul s) hB1, hdivB, mul_zero, add_zero,
      inner_gradient_left, fderiv_const_mul (hB1.inner ℝ hu1), smul_apply, smul_eq_mul,
      fderiv_inner_apply ℝ hB1 hu1]
    simp only [directionalConvection_apply, real_inner_comm (fderiv ℝ B x (B x)) (u x)]; ring
  have hd6 : pointwiseDiv f6 x =
      s * γ * ∑ i : Fin d, ‖fderiv ℝ B x (EuclideanSpace.single i 1)‖ ^ 2 +
        s * γ * ⟪B x, Δ B x⟫_ℝ := by
    rw [pointwiseDiv_const_smul_grad_local (s * γ / 2 : ℝ) hgB1,
      hB.laplacian_norm_sq (EuclideanSpace.basisFun (Fin d) ℝ)]
    simp only [EuclideanSpace.basisFun_apply]; ring
  have hd7 : pointwiseDiv f7 x = s * ⟪∇ lam x, B x⟫_ℝ := by
    rw [pointwiseDiv_smul_local (hlam.const_mul s) hB1, hdivB, mul_zero, add_zero,
      inner_gradient_left, fderiv_const_mul hlam, smul_apply, smul_eq_mul, ← inner_gradient_left]
  rw [hdiv_eq, hd1, hd2, hd3, hd4, hd5, hd6, hd7]
  simp only [inner_add_right, inner_sub_right, real_inner_smul_right]
  rw [real_inner_comm (u x) (∇ p x), real_inner_comm (B x) (∇ lam x),
    real_inner_comm (u x) (f x), real_inner_comm (B x) (gCurl x)]
  ring

/-- Closed coordinate box `[a, b]` inside `EuclideanSpace ℝ (Fin n)`. -/
def boxIcc {n : ℕ} (a b : Fin n → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm '' Set.Icc a b

theorem boxIcc_def {n : ℕ} (a b : Fin n → ℝ) :
    boxIcc a b = (EuclideanSpace.equiv (Fin n) ℝ).symm '' Set.Icc a b := by
  rfl

@[simp]
theorem mem_boxIcc_iff {n : ℕ} {a b : Fin n → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ boxIcc a b ↔ (∀ i, a i ≤ x i ∧ x i ≤ b i) := by
  let eL := EuclideanSpace.equiv (Fin n) ℝ
  constructor
  · rintro ⟨y, ⟨h1, h2⟩, rfl⟩ i
    exact ⟨by simpa [eL] using h1 i, by simpa [eL] using h2 i⟩
  · intro h
    refine ⟨eL x, ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩, eL.symm_apply_apply x⟩

theorem boxIcc_eq_preimage {n : ℕ} (a b : Fin n → ℝ) :
    boxIcc a b = (EuclideanSpace.equiv (Fin n) ℝ) ⁻¹' Set.Icc a b := by
  ext x; simp [mem_boxIcc_iff, Set.mem_Icc, Pi.le_def, forall_and]

theorem isClosed_boxIcc {n : ℕ} (a b : Fin n → ℝ) : IsClosed (boxIcc a b) := by
  rw [boxIcc_eq_preimage]
  exact isClosed_Icc.preimage (EuclideanSpace.equiv (Fin n) ℝ).continuous

theorem isCompact_boxIcc {n : ℕ} (a b : Fin n → ℝ) : IsCompact (boxIcc a b) :=
  isCompact_Icc.image (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous

theorem mem_frontier_boxIcc_iff {n : ℕ} {a b : Fin n → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ frontier (boxIcc a b) ↔ x ∈ boxIcc a b ∧ ∃ i, x i = a i ∨ x i = b i := by
  let eL := EuclideanSpace.equiv (Fin n) ℝ
  have hint : interior (boxIcc a b) =
      {y : EuclideanSpace ℝ (Fin n) | ∀ i, a i < y i ∧ y i < b i} := by
    rw [boxIcc_eq_preimage]
    change interior (eL.toHomeomorph ⁻¹' Set.Icc a b) = _
    rw [← eL.toHomeomorph.preimage_interior,
      show Set.Icc a b = Set.pi Set.univ fun k ↦ Set.Icc (a k) (b k) from by
        ext z; simp [Pi.le_def],
      interior_pi_set Set.finite_univ]
    ext y
    simp only [Set.mem_preimage, ContinuousLinearEquiv.coe_toHomeomorph, Set.mem_pi,
      Set.mem_univ, interior_Icc, Set.mem_Ioo, true_implies, Set.mem_ofPred_eq]; rfl
  rw [frontier_eq_closure_inter_closure, (isClosed_boxIcc a b).closure_eq, closure_compl]
  simp only [Set.mem_inter_iff, Set.mem_compl_iff, hint, Set.mem_ofPred_eq, not_forall]
  refine ⟨fun ⟨hx, i, hi⟩ ↦ ⟨hx, i, ?_⟩, fun ⟨hx, i, hi⟩ ↦ ⟨hx, i, ?_⟩⟩
  · have hxi := (mem_boxIcc_iff.mp hx) i
    rcases lt_or_eq_of_le hxi.1 with hlt | heq
    · right; exact le_antisymm hxi.2 (le_of_not_gt fun h ↦ hi ⟨hlt, h⟩)
    · exact Or.inl heq.symm
  · rcases hi with hi | hi <;> simp [hi]

/-- Explicit boundary forcing flux integral over the `2(n+1)` faces of `boxIcc a b`
(`B_S` on a rectangular box, repairing `L335–337`). -/
def boxBoundaryForcingTerm {n : ℕ} (a b : Fin (n + 1) → ℝ) (s ν γ : ℝ)
    (u B : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
    (p lam : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) : ℝ :=
  ∑ i : Fin (n + 1),
    ((∫ y in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
        boundaryForcingIntegrand s ν γ u B p lam (EuclideanSpace.single i 1)
          ((EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm (i.insertNth (b i) y))) -
      ∫ y in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
        boundaryForcingIntegrand s ν γ u B p lam (EuclideanSpace.single i 1)
          ((EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm (i.insertNth (a i) y)))

theorem boxBoundaryForcingTerm_def {n : ℕ} (a b : Fin (n + 1) → ℝ) (s ν γ : ℝ)
    (u B : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
    (p lam : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) :
    boxBoundaryForcingTerm a b s ν γ u B p lam =
      ∑ i : Fin (n + 1),
        ((∫ y in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
            boundaryForcingIntegrand s ν γ u B p lam (EuclideanSpace.single i 1)
              ((EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm (i.insertNth (b i) y))) -
          ∫ y in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
            boundaryForcingIntegrand s ν γ u B p lam (EuclideanSpace.single i 1)
              ((EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm (i.insertNth (a i) y))) := by
  rfl

private lemma mem_boxIcc_insertNth {n : ℕ} {a b : Fin (n + 1) → ℝ}
    (i : Fin (n + 1)) {c : ℝ} (hc : a i ≤ c ∧ c ≤ b i)
    {y : Fin n → ℝ} (hy : y ∈ Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) :
    (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm (i.insertNth c y) ∈ boxIcc a b := by
  rw [mem_boxIcc_iff]
  intro k
  refine Fin.succAboveCases i ?_ (fun j ↦ ?_) k
  · simpa [PiLp.continuousLinearEquiv_symm_apply] using hc
  · simpa [PiLp.continuousLinearEquiv_symm_apply] using ⟨hy.1 j, hy.2 j⟩

theorem boxBoundaryForcingTerm_eq_zero_of_zero_on_frontier {n : ℕ}
    {a b : Fin (n + 1) → ℝ} (hle : a ≤ b) (s ν γ : ℝ)
    {u B : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (p lam : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (hu : ∀ x ∈ frontier (boxIcc a b), u x = 0)
    (hB : ∀ x ∈ frontier (boxIcc a b), B x = 0) :
    boxBoundaryForcingTerm a b s ν γ u B p lam = 0 := by
  rw [boxBoundaryForcingTerm_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have zero_face : ∀ {c : ℝ}, (c = a i ∨ c = b i) → a i ≤ c ∧ c ≤ b i →
      ∫ y in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
        boundaryForcingIntegrand s ν γ u B p lam (EuclideanSpace.single i 1)
          ((EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm (i.insertNth c y)) = 0 := by
    intro c hc hcb
    refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
    have hfr : (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm (i.insertNth c y) ∈
        frontier (boxIcc a b) := by
      rw [mem_frontier_boxIcc_iff]
      exact ⟨mem_boxIcc_insertNth i hcb hy, i,
        by simpa [PiLp.continuousLinearEquiv_symm_apply] using hc⟩
    rw [boundaryForcingIntegrand_def, hu _ hfr, hB _ hfr]; simp
  rw [zero_face (Or.inr rfl) ⟨hle i, le_rfl⟩, zero_face (Or.inl rfl) ⟨le_rfl, hle i⟩, sub_zero]

private lemma integrableOn_inner_continuousOn_of_isBounded {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩm : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    {f u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : IntegrableOn f Ω) (hu : ContinuousOn u (closure Ω)) :
    IntegrableOn (fun x ↦ ⟪f x, u x⟫_ℝ) Ω := by
  obtain ⟨M, hM⟩ := hΩb.isCompact_closure.exists_bound_of_continuousOn hu
  refine Integrable.mono' (hf.norm.const_mul M)
    (hf.aestronglyMeasurable.inner ((hu.mono subset_closure).aestronglyMeasurable hΩm)) ?_
  filter_upwards [ae_restrict_mem hΩm] with x hx
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left (hM x (subset_closure hx)) (norm_nonneg _)).trans_eq (mul_comm _ _))

private lemma contDiffOn_ibpFlux {d : ℕ} (s ν γ : ℝ)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {u B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p lam : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiffOn ℝ 2 u U) (hB : ContDiffOn ℝ 2 B U)
    (hp : ContDiffOn ℝ 1 p U) (hlam : ContDiffOn ℝ 1 lam U) :
    ContDiffOn ℝ 1 (ibpFlux s ν γ u B p lam) U := by
  have hu1 : ContDiffOn ℝ 1 u U := hu.of_le (by norm_num)
  have hB1 : ContDiffOn ℝ 1 B U := hB.of_le (by norm_num)
  have hgradSq : ∀ {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)},
      ContDiffOn ℝ 2 v U → ContDiffOn ℝ 1 (∇ (fun y ↦ ‖v y‖ ^ 2)) U := fun hv ↦
    (InnerProductSpace.toDual ℝ _).symm.contDiff.comp_contDiffOn
      ((hv.norm_sq ℝ).fderiv_of_isOpen hU (by norm_num))
  have huSq : ContDiffOn ℝ 1 (fun y ↦ ‖u y‖ ^ 2) U := (hu.norm_sq ℝ).of_le (by norm_num)
  have hBSq : ContDiffOn ℝ 1 (fun y ↦ ‖B y‖ ^ 2) U := (hB.norm_sq ℝ).of_le (by norm_num)
  exact ((((((contDiffOn_const.mul huSq).smul hu1).sub
    ((contDiffOn_const.mul hBSq).smul hu1)).add ((hgradSq hu).const_smul (ν / 2 : ℝ))).sub
    (hp.smul hu1)).add ((contDiffOn_const.mul (hB1.inner ℝ hu1)).smul hB1)).add
    ((hgradSq hB).const_smul (s * γ / 2 : ℝ)) |>.sub ((contDiffOn_const.mul hlam).smul hB1)

private lemma pointwiseDiv_eq_fderivDivergence {d : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hF : DifferentiableAt ℝ F x) :
    pointwiseDiv F x = fderivDivergence F x := by
  rw [pointwiseDiv_apply, fderivDivergence_apply,
    LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin d) ℝ)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hproj : HasFDerivAt (fun y ↦ F y j)
      ((EuclideanSpace.proj (𝕜 := ℝ) j).comp (fderiv ℝ F x)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp x hF.hasFDerivAt
  rw [hproj.fderiv]
  simp [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left, PiLp.proj_apply]

private lemma integral_pointwiseDiv_ibpFlux {n : ℕ}
    {a b : Fin (n + 1) → ℝ} (hle : a ≤ b) (s ν γ : ℝ)
    {U : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hU : IsOpen U) (hsub : boxIcc a b ⊆ U)
    {u B : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {p lam : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hu : ContDiffOn ℝ 2 u U) (hB : ContDiffOn ℝ 2 B U)
    (hp : ContDiffOn ℝ 1 p U) (hlam : ContDiffOn ℝ 1 lam U) :
    (∫ x in boxIcc a b, pointwiseDiv (ibpFlux s ν γ u B p lam) x) =
      boxBoundaryForcingTerm a b s ν γ u B p lam ∧
      IntegrableOn (pointwiseDiv (ibpFlux s ν γ u B p lam)) (boxIcc a b) := by
  let eL := EuclideanSpace.equiv (Fin (n + 1)) ℝ
  let flux := ibpFlux s ν γ u B p lam
  have hflux_cd : ContDiffOn ℝ 1 flux U := contDiffOn_ibpFlux s ν γ hU hu hB hp hlam
  have hdiv_int : IntegrableOn (pointwiseDiv flux) (boxIcc a b) := by
    have hcont : ContinuousOn (pointwiseDiv flux) U := by
      rw [show pointwiseDiv flux = TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin (n + 1))) ∘
          fderiv ℝ flux from funext fun x ↦ by simp [pointwiseDiv_apply]]
      exact (TauCeti.traceCLM ℝ _).continuous.comp_continuousOn
        (hflux_cd.continuousOn_fderiv_of_isOpen hU le_rfl)
    exact (hcont.mono hsub).integrableOn_compact (isCompact_boxIcc a b)
  have hmp : MeasurePreserving (⇑eL.symm) volume volume :=
    PiLp.volume_preserving_toLp (Fin (n + 1))
  have hemb : MeasurableEmbedding (⇑eL.symm) := eL.symm.toHomeomorph.measurableEmbedding
  have hpre : (⇑eL.symm) ⁻¹' boxIcc a b = Set.Icc a b := by
    rw [boxIcc_eq_preimage]; ext y; simp [eL]
  let g : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ :=
    fun i y ↦ ⟪flux (eL.symm y), EuclideanSpace.single i 1⟫_ℝ
  let g' : Fin (n + 1) → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] ℝ :=
    fun i y ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).comp
      ((fderiv ℝ flux (eL.symm y)).comp eL.symm.toContinuousLinearMap)
  have hg_cont : ∀ i, ContinuousOn (g i) (Set.Icc a b) := fun i ↦
    ((hflux_cd.continuousOn.mono hsub).comp eL.symm.continuousOn
      (fun y hy ↦ ⟨y, hy, rfl⟩)).inner continuousOn_const
  have hg_diff : ∀ y ∈ (Set.pi Set.univ fun i ↦ Set.Ioo (a i) (b i)) \ ∅,
      ∀ i, HasFDerivAt (g i) (g' i y) y := by
    intro y hy i
    have hxU : eL.symm y ∈ U := hsub ⟨y, ⟨fun j ↦ (hy.1 j (Set.mem_univ j)).1.le,
      fun j ↦ (hy.1 j (Set.mem_univ j)).2.le⟩, rfl⟩
    have hfd := ((hflux_cd.contDiffAt (hU.mem_nhds hxU)).differentiableAt one_ne_zero).hasFDerivAt
    have hproj : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin (n + 1)) ↦
          ⟪v, EuclideanSpace.single i 1⟫_ℝ)
        (EuclideanSpace.proj (𝕜 := ℝ) i) (flux (eL.symm y)) := by
      rw [show (fun v : EuclideanSpace ℝ (Fin (n + 1)) ↦ ⟪v, EuclideanSpace.single i 1⟫_ℝ) =
          EuclideanSpace.proj (𝕜 := ℝ) i from funext fun v ↦ by
        simp [EuclideanSpace.inner_single_right, PiLp.proj_apply]]
      exact (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
    exact (hproj.comp (eL.symm y) hfd).comp y eL.symm.hasFDerivAt
  have hsum_eq : ∀ y, (∑ i : Fin (n + 1), g' i y (Pi.single i 1)) =
      pointwiseDiv flux (eL.symm y) := by
    intro y
    rw [pointwiseDiv_apply,
      LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin (n + 1)) ℝ)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 : eL.symm (Pi.single i 1) = EuclideanSpace.single i (1 : ℝ) := by ext j; simp [eL]
    simp [g', h1, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left,
      PiLp.proj_apply]
  have hgi_int : IntegrableOn (fun y ↦ ∑ i : Fin (n + 1), g' i y (Pi.single i 1))
      (Set.Icc a b) := by
    simp_rw [hsum_eq]; rw [← hpre]; exact (hmp.integrableOn_comp_preimage hemb).mpr hdiv_int
  have hdiv_thm := integral_divergence_of_hasFDerivAt_off_countable' a b hle g g' ∅
    Set.countable_empty hg_cont hg_diff hgi_int
  refine ⟨?_, hdiv_int⟩
  rw [← hmp.setIntegral_preimage_emb hemb (pointwiseDiv flux) (boxIcc a b), hpre]
  simp_rw [← hsum_eq]; rw [hdiv_thm, boxBoundaryForcingTerm_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hface : ∀ {c : ℝ}, a i ≤ c ∧ c ≤ b i →
      ∫ y in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove), g i (i.insertNth c y) =
      ∫ y in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
        boundaryForcingIntegrand s ν γ u B p lam (EuclideanSpace.single i 1)
          (eL.symm (i.insertNth c y)) := by
    intro c hc
    refine setIntegral_congr_fun measurableSet_Icc fun y hy ↦ ?_
    have hy_mem := mem_boxIcc_insertNth i hc hy
    exact ibpFlux_inner_eq s ν γ p lam (fun _ ↦ EuclideanSpace.single i 1)
      ((hu.contDiffAt (hU.mem_nhds (hsub hy_mem))).differentiableAt (by norm_num))
      ((hB.contDiffAt (hU.mem_nhds (hsub hy_mem))).differentiableAt (by norm_num))
  rw [hface ⟨hle i, le_rfl⟩, hface ⟨le_rfl, hle i⟩]

private lemma integral_pointwiseDiv_ibpFlux_of_gaussGreen {d : ℕ} (s ν γ : ℝ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩm : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    {D : GaussGreenBundle d} (hD : IsGaussGreenBoundaryDomain Ω D)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hsub : closure Ω ⊆ U)
    {u B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p lam : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiffOn ℝ 2 u U) (hB : ContDiffOn ℝ 2 B U)
    (hp : ContDiffOn ℝ 1 p U) (hlam : ContDiffOn ℝ 1 lam U) :
    (∫ x in Ω, pointwiseDiv (ibpFlux s ν γ u B p lam) x) =
      (∫ x in frontier Ω,
        boundaryForcingIntegrand s ν γ u B p lam (D.outwardNormal x) x ∂D.boundaryMeasure) ∧
      IntegrableOn (pointwiseDiv (ibpFlux s ν γ u B p lam)) Ω := by
  let flux := ibpFlux s ν γ u B p lam
  have hflux_cd : ContDiffOn ℝ 1 flux U := contDiffOn_ibpFlux s ν γ hU hu hB hp hlam
  obtain ⟨ψ, hψ_cd, _, hψ_one, _, hψ_tsup⟩ :=
    hΩb.isCompact_closure.exists_contDiff_cutoff hU hsub
  let F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ ψ x • flux x
  have hF_cd : ContDiff ℝ 1 F :=
    hflux_cd.contDiff_smul_of_tsupport_subset hU
      ((hψ_cd.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)).contDiffOn) hψ_tsup
  obtain ⟨_, _, _, _, _, _, _, hGG⟩ := isGaussGreenBoundaryDomain_iff.mp hD
  obtain ⟨hF_int, _, hF_div⟩ := hGG F hF_cd
  have hF_ev : ∀ x ∈ closure Ω, F =ᶠ[𝓝 x] flux := fun x hx ↦ by
    filter_upwards [isOpen_interior.mem_nhds (hψ_one hx)] with y hy
    have hy1 : ψ y = 1 := interior_subset hy
    simp [F, hy1]
  have hdiv_eqOn : Set.EqOn (fderivDivergence F) (pointwiseDiv flux) Ω := fun x hx ↦ by
    rw [← pointwiseDiv_eq_fderivDivergence ((hF_cd.differentiable one_ne_zero) x),
      pointwiseDiv_apply, pointwiseDiv_apply, (hF_ev x (subset_closure hx)).fderiv_eq]
  have hdiv_int : IntegrableOn (pointwiseDiv flux) Ω := hF_int.congr_fun hdiv_eqOn hΩm
  refine ⟨?_, hdiv_int⟩
  rw [← setIntegral_congr_fun hΩm hdiv_eqOn, hF_div]
  refine setIntegral_congr_fun isClosed_frontier.measurableSet fun x hx ↦ ?_
  have hxcl : x ∈ closure Ω := frontier_subset_closure hx
  have hxW : ψ x = 1 := interior_subset (hψ_one hxcl)
  have hFx : F x = flux x := by simp [F, hxW]
  rw [hFx]
  exact ibpFlux_inner_eq s ν γ p lam D.outwardNormal
    ((hu.contDiffAt (hU.mem_nhds (hsub hxcl))).differentiableAt (by norm_num))
    ((hB.contDiffAt (hU.mem_nhds (hsub hxcl))).differentiableAt (by norm_num))

private lemma continuous_ibp_energy_identity_core {d : ℕ} (s ν γ : ℝ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩm : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hsub : closure Ω ⊆ U)
    {u B f gCurl : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p lam : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiffOn ℝ 2 u U) (hB : ContDiffOn ℝ 2 B U)
    (hp : ContDiffOn ℝ 1 p U) (hlam : ContDiffOn ℝ 1 lam U)
    (hdivU : ∀ x ∈ U, pointwiseDiv u x = 0) (hdivB : ∀ x ∈ U, pointwiseDiv B x = 0)
    (hf_int : IntegrableOn f Ω) (hg_int : IntegrableOn gCurl Ω)
    {bdTerm : ℝ}
    (hdiv : (∫ x in Ω, pointwiseDiv (ibpFlux s ν γ u B p lam) x) = bdTerm ∧
      IntegrableOn (pointwiseDiv (ibpFlux s ν γ u B p lam)) Ω) :
    (∫ x in Ω,
        ⟪u x, ν • Δ u x - ∇ p x + s • directionalConvection B B x -
          directionalConvection u u x + f x⟫_ℝ) +
      (∫ x in Ω,
        s * ⟪B x, γ • Δ B x - ∇ lam x + directionalConvection B u x -
          directionalConvection u B x + gCurl x⟫_ℝ) =
      -(∫ x in Ω,
          (ν * ∑ i : Fin d, ‖fderiv ℝ u x (EuclideanSpace.single i 1)‖ ^ 2 +
            s * γ * ∑ i : Fin d, ‖fderiv ℝ B x (EuclideanSpace.single i 1)‖ ^ 2)) +
        (∫ x in Ω, (⟪f x, u x⟫_ℝ + s * ⟪gCurl x, B x⟫_ℝ)) + bdTerm := by
  let flux := ibpFlux s ν γ u B p lam
  obtain ⟨hbd_div, hdiv_int⟩ := hdiv
  have hKcl : IsCompact (closure Ω) := hΩb.isCompact_closure
  have hu1 : ContDiffOn ℝ 1 u U := hu.of_le (by norm_num)
  have hB1 : ContDiffOn ℝ 1 B U := hB.of_le (by norm_num)
  have hu_cl : ContinuousOn u (closure Ω) := hu.continuousOn.mono hsub
  have hB_cl : ContinuousOn B (closure Ω) := hB.continuousOn.mono hsub
  have hDu : ContinuousOn (fderiv ℝ u) (closure Ω) :=
    (hu1.continuousOn_fderiv_of_isOpen hU le_rfl).mono hsub
  have hDB : ContinuousOn (fderiv ℝ B) (closure Ω) :=
    (hB1.continuousOn_fderiv_of_isOpen hU le_rfl).mono hsub
  have hBB : ContinuousOn (fun x ↦ directionalConvection B B x) (closure Ω) := by
    simp_rw [directionalConvection_apply]; exact hDB.clm_apply hB_cl
  have huu : ContinuousOn (fun x ↦ directionalConvection u u x) (closure Ω) := by
    simp_rw [directionalConvection_apply]; exact hDu.clm_apply hu_cl
  have hBu : ContinuousOn (fun x ↦ directionalConvection B u x) (closure Ω) := by
    simp_rw [directionalConvection_apply]; exact hDu.clm_apply hB_cl
  have huB : ContinuousOn (fun x ↦ directionalConvection u B x) (closure Ω) := by
    simp_rw [directionalConvection_apply]; exact hDB.clm_apply hu_cl
  have hL1_int : IntegrableOn (fun x ↦ ⟪u x, ν • Δ u x - ∇ p x +
      s • directionalConvection B B x - directionalConvection u u x⟫_ℝ) Ω :=
    ((hu_cl.inner ((((((hu.continuousOn_laplacian hU).mono hsub).const_smul ν).sub
      (((InnerProductSpace.toDual ℝ _).symm.continuous.comp_continuousOn
        (hp.continuousOn_fderiv_of_isOpen hU le_rfl)).mono hsub)).add
      (hBB.const_smul s)).sub huu)).integrableOn_compact hKcl).mono_set subset_closure
  have hL2_int : IntegrableOn (fun x ↦ s * ⟪B x, γ • Δ B x - ∇ lam x +
      directionalConvection B u x - directionalConvection u B x⟫_ℝ) Ω :=
    ((continuousOn_const.mul (hB_cl.inner ((((((hB.continuousOn_laplacian hU).mono hsub).const_smul
      γ).sub (((InnerProductSpace.toDual ℝ _).symm.continuous.comp_continuousOn
      (hlam.continuousOn_fderiv_of_isOpen hU le_rfl)).mono hsub)).add
      hBu).sub huB))).integrableOn_compact hKcl).mono_set subset_closure
  have hD_int : IntegrableOn (fun x ↦
      ν * ∑ i : Fin d, ‖fderiv ℝ u x (EuclideanSpace.single i 1)‖ ^ 2 +
        s * γ * ∑ i : Fin d, ‖fderiv ℝ B x (EuclideanSpace.single i 1)‖ ^ 2) Ω :=
    (((continuousOn_const.mul (continuousOn_finsetSum _ fun i _ ↦
        (hDu.clm_apply continuousOn_const).norm.pow 2)).add
      (continuousOn_const.mul (continuousOn_finsetSum _ fun i _ ↦
        (hDB.clm_apply continuousOn_const).norm.pow 2))).integrableOn_compact hKcl).mono_set
      subset_closure
  have hfu_int := integrableOn_inner_continuousOn_of_isBounded hΩm hΩb hf_int hu_cl
  have hgB_int : IntegrableOn (fun x ↦ s * ⟪gCurl x, B x⟫_ℝ) Ω :=
    (integrableOn_inner_continuousOn_of_isBounded hΩm hΩb hg_int hB_cl).const_mul s
  have huf_int : IntegrableOn (fun x ↦ ⟪u x, f x⟫_ℝ) Ω :=
    hfu_int.congr_fun (fun x _ ↦ real_inner_comm _ _) hΩm
  have hBg_int : IntegrableOn (fun x ↦ s * ⟪B x, gCurl x⟫_ℝ) Ω :=
    hgB_int.congr_fun (fun x _ ↦ by rw [real_inner_comm]) hΩm
  have huf_eq : (∫ x in Ω, ⟪u x, f x⟫_ℝ) = ∫ x in Ω, ⟪f x, u x⟫_ℝ :=
    setIntegral_congr_fun hΩm fun x _ ↦ real_inner_comm _ _
  have hBg_eq : (∫ x in Ω, s * ⟪B x, gCurl x⟫_ℝ) = ∫ x in Ω, s * ⟪gCurl x, B x⟫_ℝ :=
    setIntegral_congr_fun hΩm fun x _ ↦ by rw [real_inner_comm]
  have hL_split1 : (∫ x in Ω, ⟪u x, ν • Δ u x - ∇ p x +
      s • directionalConvection B B x - directionalConvection u u x + f x⟫_ℝ) =
      (∫ x in Ω, ⟪u x, ν • Δ u x - ∇ p x +
        s • directionalConvection B B x - directionalConvection u u x⟫_ℝ) +
      ∫ x in Ω, ⟪f x, u x⟫_ℝ := by
    simp_rw [inner_add_right]
    rw [integral_add hL1_int huf_int, huf_eq]
  have hL_split2 : (∫ x in Ω, s * ⟪B x, γ • Δ B x - ∇ lam x +
      directionalConvection B u x - directionalConvection u B x + gCurl x⟫_ℝ) =
      (∫ x in Ω, s * ⟪B x, γ • Δ B x - ∇ lam x +
        directionalConvection B u x - directionalConvection u B x⟫_ℝ) +
      ∫ x in Ω, s * ⟪gCurl x, B x⟫_ℝ := by
    simp_rw [inner_add_right, mul_add]
    rw [integral_add hL2_int hBg_int, hBg_eq]
  have hpt : ∫ x in Ω,
      (⟪u x, ν • Δ u x - ∇ p x + s • directionalConvection B B x -
        directionalConvection u u x⟫_ℝ +
      s * ⟪B x, γ • Δ B x - ∇ lam x + directionalConvection B u x -
        directionalConvection u B x⟫_ℝ) =
      ∫ x in Ω,
        (-(ν * ∑ i : Fin d, ‖fderiv ℝ u x (EuclideanSpace.single i 1)‖ ^ 2 +
            s * γ * ∑ i : Fin d, ‖fderiv ℝ B x (EuclideanSpace.single i 1)‖ ^ 2) +
          pointwiseDiv flux x) := by
    refine setIntegral_congr_fun hΩm fun x hx ↦ ?_
    have hxU := hsub (subset_closure hx)
    simpa [flux] using continuous_ibp_integrand_identity s ν γ (f := 0) (gCurl := 0)
      (hu.contDiffAt (hU.mem_nhds hxU)) (hB.contDiffAt (hU.mem_nhds hxU))
      ((hp.contDiffAt (hU.mem_nhds hxU)).differentiableAt one_ne_zero)
      ((hlam.contDiffAt (hU.mem_nhds hxU)).differentiableAt one_ne_zero)
      (hdivU x hxU) (hdivB x hxU)
  rw [integral_add hL1_int hL2_int, integral_add hD_int.fun_neg hdiv_int,
    integral_neg, hbd_div] at hpt
  rw [hL_split1, hL_split2, integral_add hfu_int hgB_int]
  linarith

/-- Repaired continuous MHD integration-by-parts identity on any bounded measurable Gauss–Green
domain `(Ω, D)` with `closure Ω ⊆ U` (repairing `MHD_submit.tex`, lines 315, 319, 325,
330–337, 342). -/
theorem continuous_ibp_energy_identity_of_gaussGreen {d : ℕ} (s ν γ : ℝ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩm : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    {D : GaussGreenBundle d} (hD : IsGaussGreenBoundaryDomain Ω D)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hsub : closure Ω ⊆ U)
    {u B f gCurl : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p lam : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiffOn ℝ 2 u U) (hB : ContDiffOn ℝ 2 B U)
    (hp : ContDiffOn ℝ 1 p U) (hlam : ContDiffOn ℝ 1 lam U)
    (hdivU : ∀ x ∈ U, pointwiseDiv u x = 0) (hdivB : ∀ x ∈ U, pointwiseDiv B x = 0)
    (hf_int : IntegrableOn f Ω) (hg_int : IntegrableOn gCurl Ω) :
    (∫ x in Ω,
        ⟪u x, ν • Δ u x - ∇ p x + s • directionalConvection B B x -
          directionalConvection u u x + f x⟫_ℝ) +
      (∫ x in Ω,
        s * ⟪B x, γ • Δ B x - ∇ lam x + directionalConvection B u x -
          directionalConvection u B x + gCurl x⟫_ℝ) =
      -(∫ x in Ω,
          (ν * ∑ i : Fin d, ‖fderiv ℝ u x (EuclideanSpace.single i 1)‖ ^ 2 +
            s * γ * ∑ i : Fin d, ‖fderiv ℝ B x (EuclideanSpace.single i 1)‖ ^ 2)) +
        (∫ x in Ω, (⟪f x, u x⟫_ℝ + s * ⟪gCurl x, B x⟫_ℝ)) +
        ∫ x in frontier Ω,
          boundaryForcingIntegrand s ν γ u B p lam (D.outwardNormal x) x ∂D.boundaryMeasure :=
  continuous_ibp_energy_identity_core s ν γ hΩm hΩb hU hsub hu hB hp hlam hdivU hdivB
    hf_int hg_int
    (integral_pointwiseDiv_ibpFlux_of_gaussGreen s ν γ hΩm hΩb hD hU hsub hu hB hp hlam)

/-- Repaired continuous MHD integration-by-parts identity on a bounded measurable Gauss–Green
domain `(Ω, D)` whose boundary measure equals `euclideanSurfaceMeasure Ω`, expressing the
boundary integral via `boundaryForcingTerm`. -/
theorem continuous_ibp_energy_identity_of_gaussGreen_surface {d : ℕ} (s ν γ : ℝ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩm : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    {D : GaussGreenBundle d} (hD : IsGaussGreenBoundaryDomain Ω D)
    (hμ : D.boundaryMeasure = euclideanSurfaceMeasure Ω)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hsub : closure Ω ⊆ U)
    {u B f gCurl : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p lam : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiffOn ℝ 2 u U) (hB : ContDiffOn ℝ 2 B U)
    (hp : ContDiffOn ℝ 1 p U) (hlam : ContDiffOn ℝ 1 lam U)
    (hdivU : ∀ x ∈ U, pointwiseDiv u x = 0) (hdivB : ∀ x ∈ U, pointwiseDiv B x = 0)
    (hf_int : IntegrableOn f Ω) (hg_int : IntegrableOn gCurl Ω) :
    (∫ x in Ω,
        ⟪u x, ν • Δ u x - ∇ p x + s • directionalConvection B B x -
          directionalConvection u u x + f x⟫_ℝ) +
      (∫ x in Ω,
        s * ⟪B x, γ • Δ B x - ∇ lam x + directionalConvection B u x -
          directionalConvection u B x + gCurl x⟫_ℝ) =
      -(∫ x in Ω,
          (ν * ∑ i : Fin d, ‖fderiv ℝ u x (EuclideanSpace.single i 1)‖ ^ 2 +
            s * γ * ∑ i : Fin d, ‖fderiv ℝ B x (EuclideanSpace.single i 1)‖ ^ 2)) +
        (∫ x in Ω, (⟪f x, u x⟫_ℝ + s * ⟪gCurl x, B x⟫_ℝ)) +
        boundaryForcingTerm Ω s ν γ D.outwardNormal u B p lam := by
  have hid := continuous_ibp_energy_identity_of_gaussGreen s ν γ hΩm hΩb hD hU hsub
    hu hB hp hlam hdivU hdivB hf_int hg_int
  rwa [hμ, ← boundaryForcingTerm_eq_setIntegral_integrand] at hid

/-- Homogeneous-boundary continuous MHD integration-by-parts identity on any bounded measurable
Gauss–Green domain `(Ω, D)`. -/
theorem continuous_ibp_energy_identity_of_gaussGreen_homogeneous {d : ℕ} (s ν γ : ℝ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩm : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    {D : GaussGreenBundle d} (hD : IsGaussGreenBoundaryDomain Ω D)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hsub : closure Ω ⊆ U)
    {u B f gCurl : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p lam : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiffOn ℝ 2 u U) (hB : ContDiffOn ℝ 2 B U)
    (hp : ContDiffOn ℝ 1 p U) (hlam : ContDiffOn ℝ 1 lam U)
    (hdivU : ∀ x ∈ U, pointwiseDiv u x = 0) (hdivB : ∀ x ∈ U, pointwiseDiv B x = 0)
    (hf_int : IntegrableOn f Ω) (hg_int : IntegrableOn gCurl Ω)
    (hu_bd : ∀ x ∈ frontier Ω, u x = 0) (hB_bd : ∀ x ∈ frontier Ω, B x = 0) :
    (∫ x in Ω,
        ⟪u x, ν • Δ u x - ∇ p x + s • directionalConvection B B x -
          directionalConvection u u x + f x⟫_ℝ) +
      (∫ x in Ω,
        s * ⟪B x, γ • Δ B x - ∇ lam x + directionalConvection B u x -
          directionalConvection u B x + gCurl x⟫_ℝ) =
      -(∫ x in Ω,
          (ν * ∑ i : Fin d, ‖fderiv ℝ u x (EuclideanSpace.single i 1)‖ ^ 2 +
            s * γ * ∑ i : Fin d, ‖fderiv ℝ B x (EuclideanSpace.single i 1)‖ ^ 2)) +
        (∫ x in Ω, (⟪f x, u x⟫_ℝ + s * ⟪gCurl x, B x⟫_ℝ)) := by
  have hid := continuous_ibp_energy_identity_of_gaussGreen s ν γ hΩm hΩb hD hU hsub
    hu hB hp hlam hdivU hdivB hf_int hg_int
  have hbd : (∫ x in frontier Ω,
      boundaryForcingIntegrand s ν γ u B p lam (D.outwardNormal x) x ∂D.boundaryMeasure) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    rw [boundaryForcingIntegrand_def, hu_bd x hx, hB_bd x hx]
    simp
  rwa [hbd, add_zero] at hid

/-- Repaired continuous MHD integration-by-parts identity on an open 3D Euclidean ball
`ball x₀ R` (`0 < R`), expressing the boundary forcing via `boundaryForcingTerm` and the
outward unit normal `x ↦ ‖x - x₀‖⁻¹ • (x - x₀)`. -/
theorem continuous_ibp_energy_identity_ball3 (x₀ : Euclid3) {R : ℝ} (hR : 0 < R)
    (s ν γ : ℝ) {U : Set Euclid3} (hU : IsOpen U) (hsub : closedBall x₀ R ⊆ U)
    {u B f gCurl : Euclid3 → Euclid3} {p lam : Euclid3 → ℝ}
    (hu : ContDiffOn ℝ 2 u U) (hB : ContDiffOn ℝ 2 B U)
    (hp : ContDiffOn ℝ 1 p U) (hlam : ContDiffOn ℝ 1 lam U)
    (hdivU : ∀ x ∈ U, pointwiseDiv u x = 0) (hdivB : ∀ x ∈ U, pointwiseDiv B x = 0)
    (hf_int : IntegrableOn f (ball x₀ R)) (hg_int : IntegrableOn gCurl (ball x₀ R)) :
    (∫ x in ball x₀ R,
        ⟪u x, ν • Δ u x - ∇ p x + s • directionalConvection B B x -
          directionalConvection u u x + f x⟫_ℝ) +
      (∫ x in ball x₀ R,
        s * ⟪B x, γ • Δ B x - ∇ lam x + directionalConvection B u x -
          directionalConvection u B x + gCurl x⟫_ℝ) =
      -(∫ x in ball x₀ R,
          (ν * ∑ i : Fin 3, ‖fderiv ℝ u x (EuclideanSpace.single i 1)‖ ^ 2 +
            s * γ * ∑ i : Fin 3, ‖fderiv ℝ B x (EuclideanSpace.single i 1)‖ ^ 2)) +
        (∫ x in ball x₀ R, (⟪f x, u x⟫_ℝ + s * ⟪gCurl x, B x⟫_ℝ)) +
        boundaryForcingTerm (ball x₀ R) s ν γ (fun x ↦ ‖x - x₀‖⁻¹ • (x - x₀)) u B p lam := by
  have hid := continuous_ibp_energy_identity_of_gaussGreen_surface s ν γ
    isOpen_ball.measurableSet isBounded_ball (isGaussGreenBoundaryDomain_ball3 x₀ hR)
    ((ballGaussGreenBundle3_boundaryMeasure x₀ R).trans
      (euclideanSurfaceMeasure_def (ball x₀ R)).symm)
    hU (closure_ball_subset_closedBall.trans hsub) hu hB hp hlam hdivU hdivB hf_int hg_int
  rwa [ballGaussGreenBundle3_outwardNormal] at hid

/-- Full repaired continuous GPAV modified energy identity (`MHD_submit.tex`, lines 340–352)
on any bounded measurable Gauss–Green domain `(Ω, D)` with `closure Ω ⊆ U`. -/
theorem continuous_modified_energy_identity_of_gaussGreen {d : ℕ} (gp : GPAVPair)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩm : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    {D : GaussGreenBundle d} (hD : IsGaussGreenBoundaryDomain Ω D)
    (s C₀ ν γ t δ : ℝ) (hδ : 0 < δ)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hsub : closure Ω ⊆ U)
    (u B f gCurl : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p lam : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (hu_cont : ContinuousOn u (Metric.closedBall t δ ×ˢ closure Ω))
    (hB_cont : ContinuousOn B (Metric.closedBall t δ ×ˢ closure Ω))
    (hut_cont : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      deriv (fun σ ↦ u (σ, q.2)) q.1) (Metric.closedBall t δ ×ˢ closure Ω))
    (hBt_cont : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      deriv (fun σ ↦ B (σ, q.2)) q.1) (Metric.closedBall t δ ×ˢ closure Ω))
    (hu_diff : ∀ x ∈ Ω, ∀ τ ∈ Metric.ball t δ, DifferentiableAt ℝ (fun σ ↦ u (σ, x)) τ)
    (hB_diff : ∀ x ∈ Ω, ∀ τ ∈ Metric.ball t δ, DifferentiableAt ℝ (fun σ ↦ B (σ, x)) τ)
    (hu_sp : ContDiffOn ℝ 2 (fun x ↦ u (t, x)) U) (hB_sp : ContDiffOn ℝ 2 (fun x ↦ B (t, x)) U)
    (hp_sp : ContDiffOn ℝ 1 (fun x ↦ p (t, x)) U)
    (hlam_sp : ContDiffOn ℝ 1 (fun x ↦ lam (t, x)) U)
    (hdivU : ∀ x ∈ U, pointwiseDiv (fun y ↦ u (t, y)) x = 0)
    (hdivB : ∀ x ∈ U, pointwiseDiv (fun y ↦ B (t, y)) x = 0)
    (hf_int : IntegrableOn (fun x ↦ f (t, x)) Ω)
    (hg_int : IntegrableOn (fun x ↦ gCurl (t, x)) Ω)
    (hE_pos : ∀ τ ∈ Metric.ball t δ,
      0 < strongShiftedEnergy Ω s C₀ (fun x ↦ u (τ, x)) (fun x ↦ B (τ, x)))
    (hG_diff : DifferentiableAt ℝ gp.G
      (strongShiftedEnergy Ω s C₀ (fun x ↦ u (t, x)) (fun x ↦ B (t, x)))) :
    let E : ℝ := strongShiftedEnergy Ω s C₀ (fun x ↦ u (t, x)) (fun x ↦ B (t, x))
    let R : ℝ → ℝ :=
      fun τ ↦ gp.G (strongShiftedEnergy Ω s C₀ (fun x ↦ u (τ, x)) (fun x ↦ B (τ, x)))
    let ξ : ℝ := gp.F (R t) / E
    let bs : ℝ := ∫ x in frontier Ω,
      boundaryForcingIntegrand s ν γ (fun x ↦ u (t, x)) (fun x ↦ B (t, x))
        (fun x ↦ p (t, x)) (fun x ↦ lam (t, x)) (D.outwardNormal x) x ∂D.boundaryMeasure
    deriv gp.F (R t) * deriv R t =
      ((∫ x in Ω, ⟪u (t, x), deriv (fun σ ↦ u (σ, x)) t⟫_ℝ) +
        ∫ x in Ω, s * ⟪B (t, x), deriv (fun σ ↦ B (σ, x)) t⟫_ℝ) -
      (∫ x in Ω, ⟪u (t, x), ν • Δ (fun y ↦ u (t, y)) x - ∇ (fun y ↦ p (t, y)) x +
        ξ • (s • directionalConvection (fun y ↦ B (t, y)) (fun y ↦ B (t, y)) x -
          directionalConvection (fun y ↦ u (t, y)) (fun y ↦ u (t, y)) x) + f (t, x)⟫_ℝ) -
      (∫ x in Ω, s * ⟪B (t, x), γ • Δ (fun y ↦ B (t, y)) x - ∇ (fun y ↦ lam (t, y)) x +
        ξ • (directionalConvection (fun y ↦ B (t, y)) (fun y ↦ u (t, y)) x -
          directionalConvection (fun y ↦ u (t, y)) (fun y ↦ B (t, y)) x) + gCurl (t, x)⟫_ℝ) +
      ξ * (-(∫ x in Ω,
          (ν * ∑ i : Fin d,
              ‖fderiv ℝ (fun y ↦ u (t, y)) x (EuclideanSpace.single i 1)‖ ^ 2 +
            s * γ * ∑ i : Fin d,
              ‖fderiv ℝ (fun y ↦ B (t, y)) x (EuclideanSpace.single i 1)‖ ^ 2)) +
        (∫ x in Ω, (⟪f (t, x), u (t, x)⟫_ℝ + s * ⟪gCurl (t, x), B (t, x)⟫_ℝ)) + bs) +
      (1 - ξ) * |(∫ x in Ω, (⟪f (t, x), u (t, x)⟫_ℝ + s * ⟪gCurl (t, x), B (t, x)⟫_ℝ)) +
        bs| := by
  intro E R ξ bs
  have hE0 : 0 < E := hE_pos t (Metric.mem_ball_self hδ)
  have hξ : ξ = 1 := by simp only [ξ, R, E]; rw [gp.F_G_id hE0, div_self hE0.ne']
  have hchain := continuous_gpav_chain_rule_of_isBounded gp Ω hΩm hΩb s C₀ t δ hδ u B
    hu_cont hB_cont hut_cont hBt_cont hu_diff hB_diff hE_pos hG_diff
  have hibp := continuous_ibp_energy_identity_of_gaussGreen s ν γ hΩm hΩb hD hU hsub
    hu_sp hB_sp hp_sp hlam_sp hdivU hdivB hf_int hg_int
  change deriv gp.F (R t) * deriv R t = _
  rw [hchain, hξ]
  simp only [one_smul, one_mul, sub_self, zero_mul, add_zero, ← add_sub_assoc]
  rw [show bs = ∫ x in frontier Ω,
      boundaryForcingIntegrand s ν γ (fun x ↦ u (t, x)) (fun x ↦ B (t, x))
        (fun x ↦ p (t, x)) (fun x ↦ lam (t, x)) (D.outwardNormal x) x ∂D.boundaryMeasure
      from rfl]
  linarith

/-- Full repaired continuous GPAV modified energy identity (`MHD_submit.tex`, lines 340–352)
on an open 3D Euclidean ball `ball x₀ R` (`0 < R`), expressing the boundary forcing via
`boundaryForcingTerm`. -/
theorem continuous_modified_energy_identity_ball3 (gp : GPAVPair)
    (x₀ : Euclid3) {R_rad : ℝ} (hR : 0 < R_rad)
    (s C₀ ν γ t δ : ℝ) (hδ : 0 < δ)
    {U : Set Euclid3} (hU : IsOpen U) (hsub : closedBall x₀ R_rad ⊆ U)
    (u B f gCurl : ℝ × Euclid3 → Euclid3) (p lam : ℝ × Euclid3 → ℝ)
    (hu_cont : ContinuousOn u (Metric.closedBall t δ ×ˢ closedBall x₀ R_rad))
    (hB_cont : ContinuousOn B (Metric.closedBall t δ ×ˢ closedBall x₀ R_rad))
    (hut_cont : ContinuousOn (fun q : ℝ × Euclid3 ↦
      deriv (fun σ ↦ u (σ, q.2)) q.1) (Metric.closedBall t δ ×ˢ closedBall x₀ R_rad))
    (hBt_cont : ContinuousOn (fun q : ℝ × Euclid3 ↦
      deriv (fun σ ↦ B (σ, q.2)) q.1) (Metric.closedBall t δ ×ˢ closedBall x₀ R_rad))
    (hu_diff : ∀ x ∈ ball x₀ R_rad, ∀ τ ∈ Metric.ball t δ, DifferentiableAt ℝ (fun σ ↦ u (σ, x)) τ)
    (hB_diff : ∀ x ∈ ball x₀ R_rad, ∀ τ ∈ Metric.ball t δ, DifferentiableAt ℝ (fun σ ↦ B (σ, x)) τ)
    (hu_sp : ContDiffOn ℝ 2 (fun x ↦ u (t, x)) U) (hB_sp : ContDiffOn ℝ 2 (fun x ↦ B (t, x)) U)
    (hp_sp : ContDiffOn ℝ 1 (fun x ↦ p (t, x)) U)
    (hlam_sp : ContDiffOn ℝ 1 (fun x ↦ lam (t, x)) U)
    (hdivU : ∀ x ∈ U, pointwiseDiv (fun y ↦ u (t, y)) x = 0)
    (hdivB : ∀ x ∈ U, pointwiseDiv (fun y ↦ B (t, y)) x = 0)
    (hf_int : IntegrableOn (fun x ↦ f (t, x)) (ball x₀ R_rad))
    (hg_int : IntegrableOn (fun x ↦ gCurl (t, x)) (ball x₀ R_rad))
    (hE_pos : ∀ τ ∈ Metric.ball t δ,
      0 < strongShiftedEnergy (ball x₀ R_rad) s C₀ (fun x ↦ u (τ, x)) (fun x ↦ B (τ, x)))
    (hG_diff : DifferentiableAt ℝ gp.G
      (strongShiftedEnergy (ball x₀ R_rad) s C₀ (fun x ↦ u (t, x)) (fun x ↦ B (t, x)))) :
    let E : ℝ := strongShiftedEnergy (ball x₀ R_rad) s C₀ (fun x ↦ u (t, x)) (fun x ↦ B (t, x))
    let R : ℝ → ℝ :=
      fun τ ↦ gp.G (strongShiftedEnergy (ball x₀ R_rad) s C₀
        (fun x ↦ u (τ, x)) (fun x ↦ B (τ, x)))
    let ξ : ℝ := gp.F (R t) / E
    let bs : ℝ := boundaryForcingTerm (ball x₀ R_rad) s ν γ
      (fun x ↦ ‖x - x₀‖⁻¹ • (x - x₀))
      (fun x ↦ u (t, x)) (fun x ↦ B (t, x)) (fun x ↦ p (t, x)) (fun x ↦ lam (t, x))
    deriv gp.F (R t) * deriv R t =
      ((∫ x in ball x₀ R_rad, ⟪u (t, x), deriv (fun σ ↦ u (σ, x)) t⟫_ℝ) +
        ∫ x in ball x₀ R_rad, s * ⟪B (t, x), deriv (fun σ ↦ B (σ, x)) t⟫_ℝ) -
      (∫ x in ball x₀ R_rad, ⟪u (t, x), ν • Δ (fun y ↦ u (t, y)) x - ∇ (fun y ↦ p (t, y)) x +
        ξ • (s • directionalConvection (fun y ↦ B (t, y)) (fun y ↦ B (t, y)) x -
          directionalConvection (fun y ↦ u (t, y)) (fun y ↦ u (t, y)) x) + f (t, x)⟫_ℝ) -
      (∫ x in ball x₀ R_rad, s * ⟪B (t, x), γ • Δ (fun y ↦ B (t, y)) x -
        ∇ (fun y ↦ lam (t, y)) x +
        ξ • (directionalConvection (fun y ↦ B (t, y)) (fun y ↦ u (t, y)) x -
          directionalConvection (fun y ↦ u (t, y)) (fun y ↦ B (t, y)) x) + gCurl (t, x)⟫_ℝ) +
      ξ * (-(∫ x in ball x₀ R_rad,
          (ν * ∑ i : Fin 3,
              ‖fderiv ℝ (fun y ↦ u (t, y)) x (EuclideanSpace.single i 1)‖ ^ 2 +
            s * γ * ∑ i : Fin 3,
              ‖fderiv ℝ (fun y ↦ B (t, y)) x (EuclideanSpace.single i 1)‖ ^ 2)) +
        (∫ x in ball x₀ R_rad, (⟪f (t, x), u (t, x)⟫_ℝ + s * ⟪gCurl (t, x), B (t, x)⟫_ℝ)) + bs) +
      (1 - ξ) * |(∫ x in ball x₀ R_rad, (⟪f (t, x), u (t, x)⟫_ℝ +
        s * ⟪gCurl (t, x), B (t, x)⟫_ℝ)) + bs| := by
  intro E R ξ bs
  have hcl : Metric.closedBall t δ ×ˢ closure (ball x₀ R_rad) ⊆
      Metric.closedBall t δ ×ˢ closedBall x₀ R_rad :=
    Set.prod_mono Subset.rfl closure_ball_subset_closedBall
  have hid := continuous_modified_energy_identity_of_gaussGreen gp isOpen_ball.measurableSet
    isBounded_ball (isGaussGreenBoundaryDomain_ball3 x₀ hR) s C₀ ν γ t δ hδ hU
    (closure_ball_subset_closedBall.trans hsub) u B f gCurl p lam
    (hu_cont.mono hcl) (hB_cont.mono hcl) (hut_cont.mono hcl) (hBt_cont.mono hcl)
    hu_diff hB_diff hu_sp hB_sp hp_sp hlam_sp hdivU hdivB hf_int hg_int hE_pos hG_diff
  have hbs : (∫ x in frontier (ball x₀ R_rad),
      boundaryForcingIntegrand s ν γ (fun x ↦ u (t, x)) (fun x ↦ B (t, x))
        (fun x ↦ p (t, x)) (fun x ↦ lam (t, x))
        ((ballGaussGreenBundle3 x₀ R_rad).outwardNormal x) x
        ∂(ballGaussGreenBundle3 x₀ R_rad).boundaryMeasure) = bs := by
    rw [ballGaussGreenBundle3_outwardNormal, ballGaussGreenBundle3_boundaryMeasure]
    have hmeas : (μHE[2] : Measure Euclid3).restrict (frontier (ball x₀ R_rad)) =
        euclideanSurfaceMeasure (ball x₀ R_rad) :=
      (euclideanSurfaceMeasure_def (ball x₀ R_rad)).symm
    rw [hmeas]
    exact (boundaryForcingTerm_eq_setIntegral_integrand (ball x₀ R_rad) s ν γ
      (fun x ↦ ‖x - x₀‖⁻¹ • (x - x₀))
      (fun x ↦ u (t, x)) (fun x ↦ B (t, x)) (fun x ↦ p (t, x)) (fun x ↦ lam (t, x))).symm
  simpa only [hbs] using hid

/-- Repaired continuous MHD integration-by-parts identity over `boxIcc a b`
(repairing `MHD_submit.tex`, lines 315, 319, 325, 330–337, 342). -/
theorem continuous_ibp_energy_identity_repaired {n : ℕ}
    {a b : Fin (n + 1) → ℝ} (hle : a ≤ b) (s ν γ : ℝ)
    {U : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hU : IsOpen U) (hsub : boxIcc a b ⊆ U)
    {u B f gCurl : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {p lam : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hu : ContDiffOn ℝ 2 u U) (hB : ContDiffOn ℝ 2 B U)
    (hp : ContDiffOn ℝ 1 p U) (hlam : ContDiffOn ℝ 1 lam U)
    (hdivU : ∀ x ∈ U, pointwiseDiv u x = 0) (hdivB : ∀ x ∈ U, pointwiseDiv B x = 0)
    (hf_int : IntegrableOn f (boxIcc a b)) (hg_int : IntegrableOn gCurl (boxIcc a b)) :
    (∫ x in boxIcc a b,
        ⟪u x, ν • Δ u x - ∇ p x + s • directionalConvection B B x -
          directionalConvection u u x + f x⟫_ℝ) +
      (∫ x in boxIcc a b,
        s * ⟪B x, γ • Δ B x - ∇ lam x + directionalConvection B u x -
          directionalConvection u B x + gCurl x⟫_ℝ) =
      -(∫ x in boxIcc a b,
          (ν * ∑ i : Fin (n + 1), ‖fderiv ℝ u x (EuclideanSpace.single i 1)‖ ^ 2 +
            s * γ * ∑ i : Fin (n + 1), ‖fderiv ℝ B x (EuclideanSpace.single i 1)‖ ^ 2)) +
        (∫ x in boxIcc a b, (⟪f x, u x⟫_ℝ + s * ⟪gCurl x, B x⟫_ℝ)) +
        boxBoundaryForcingTerm a b s ν γ u B p lam :=
  continuous_ibp_energy_identity_core s ν γ (isClosed_boxIcc a b).measurableSet
    (isCompact_boxIcc a b).isBounded hU ((isClosed_boxIcc a b).closure_eq.symm ▸ hsub)
    hu hB hp hlam hdivU hdivB hf_int hg_int
    (integral_pointwiseDiv_ibpFlux hle s ν γ hU hsub hu hB hp hlam)

theorem continuous_ibp_energy_identity_repaired_homogeneous {n : ℕ}
    {a b : Fin (n + 1) → ℝ} (hle : a ≤ b) (s ν γ : ℝ)
    {U : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hU : IsOpen U) (hsub : boxIcc a b ⊆ U)
    {u B f gCurl : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {p lam : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hu : ContDiffOn ℝ 2 u U) (hB : ContDiffOn ℝ 2 B U)
    (hp : ContDiffOn ℝ 1 p U) (hlam : ContDiffOn ℝ 1 lam U)
    (hdivU : ∀ x ∈ U, pointwiseDiv u x = 0) (hdivB : ∀ x ∈ U, pointwiseDiv B x = 0)
    (hf_int : IntegrableOn f (boxIcc a b)) (hg_int : IntegrableOn gCurl (boxIcc a b))
    (hu_bd : ∀ x ∈ frontier (boxIcc a b), u x = 0)
    (hB_bd : ∀ x ∈ frontier (boxIcc a b), B x = 0) :
    (∫ x in boxIcc a b, ⟪u x, ν • Δ u x - ∇ p x + s • directionalConvection B B x -
          directionalConvection u u x + f x⟫_ℝ) +
      (∫ x in boxIcc a b, s * ⟪B x, γ • Δ B x - ∇ lam x + directionalConvection B u x -
          directionalConvection u B x + gCurl x⟫_ℝ) =
      -(∫ x in boxIcc a b,
          (ν * ∑ i : Fin (n + 1), ‖fderiv ℝ u x (EuclideanSpace.single i 1)‖ ^ 2 +
            s * γ * ∑ i : Fin (n + 1), ‖fderiv ℝ B x (EuclideanSpace.single i 1)‖ ^ 2)) +
        (∫ x in boxIcc a b, (⟪f x, u x⟫_ℝ + s * ⟪gCurl x, B x⟫_ℝ)) := by
  have hid := continuous_ibp_energy_identity_repaired hle s ν γ hU hsub hu hB hp hlam hdivU hdivB
    hf_int hg_int
  rwa [boxBoundaryForcingTerm_eq_zero_of_zero_on_frontier hle s ν γ p lam hu_bd hB_bd, add_zero]
    at hid

/-- Full repaired continuous GPAV modified energy identity (`MHD_submit.tex`, lines 340–352)
over `boxIcc a b`, combining `continuous_gpav_chain_rule` with `ξ = gp.F R / E = 1` and
`continuous_ibp_energy_identity_repaired`. -/
theorem continuous_modified_energy_identity {n : ℕ} (gp : GPAVPair)
    {a b : Fin (n + 1) → ℝ} (hle : a ≤ b) (s C₀ ν γ t δ : ℝ) (hδ : 0 < δ)
    {U : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hU : IsOpen U) (hsub : boxIcc a b ⊆ U)
    (u B f gCurl : ℝ × EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
    (p lam : ℝ × EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (hu_cont : ContinuousOn u (Metric.closedBall t δ ×ˢ boxIcc a b))
    (hB_cont : ContinuousOn B (Metric.closedBall t δ ×ˢ boxIcc a b))
    (hut_cont : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin (n + 1)) ↦
      deriv (fun σ ↦ u (σ, q.2)) q.1) (Metric.closedBall t δ ×ˢ boxIcc a b))
    (hBt_cont : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin (n + 1)) ↦
      deriv (fun σ ↦ B (σ, q.2)) q.1) (Metric.closedBall t δ ×ˢ boxIcc a b))
    (hu_diff : ∀ x ∈ boxIcc a b, ∀ τ ∈ Metric.ball t δ, DifferentiableAt ℝ (fun σ ↦ u (σ, x)) τ)
    (hB_diff : ∀ x ∈ boxIcc a b, ∀ τ ∈ Metric.ball t δ, DifferentiableAt ℝ (fun σ ↦ B (σ, x)) τ)
    (hu_sp : ContDiffOn ℝ 2 (fun x ↦ u (t, x)) U) (hB_sp : ContDiffOn ℝ 2 (fun x ↦ B (t, x)) U)
    (hp_sp : ContDiffOn ℝ 1 (fun x ↦ p (t, x)) U)
    (hlam_sp : ContDiffOn ℝ 1 (fun x ↦ lam (t, x)) U)
    (hdivU : ∀ x ∈ U, pointwiseDiv (fun y ↦ u (t, y)) x = 0)
    (hdivB : ∀ x ∈ U, pointwiseDiv (fun y ↦ B (t, y)) x = 0)
    (hf_int : IntegrableOn (fun x ↦ f (t, x)) (boxIcc a b))
    (hg_int : IntegrableOn (fun x ↦ gCurl (t, x)) (boxIcc a b))
    (hE_pos : ∀ τ ∈ Metric.ball t δ,
      0 < strongShiftedEnergy (boxIcc a b) s C₀ (fun x ↦ u (τ, x)) (fun x ↦ B (τ, x)))
    (hG_diff : DifferentiableAt ℝ gp.G
      (strongShiftedEnergy (boxIcc a b) s C₀ (fun x ↦ u (t, x)) (fun x ↦ B (t, x)))) :
    let E : ℝ := strongShiftedEnergy (boxIcc a b) s C₀ (fun x ↦ u (t, x)) (fun x ↦ B (t, x))
    let R : ℝ → ℝ :=
      fun τ ↦ gp.G (strongShiftedEnergy (boxIcc a b) s C₀ (fun x ↦ u (τ, x)) (fun x ↦ B (τ, x)))
    let ξ : ℝ := gp.F (R t) / E
    let bs : ℝ := boxBoundaryForcingTerm a b s ν γ (fun x ↦ u (t, x)) (fun x ↦ B (t, x))
      (fun x ↦ p (t, x)) (fun x ↦ lam (t, x))
    deriv gp.F (R t) * deriv R t =
      ((∫ x in boxIcc a b, ⟪u (t, x), deriv (fun σ ↦ u (σ, x)) t⟫_ℝ) +
        ∫ x in boxIcc a b, s * ⟪B (t, x), deriv (fun σ ↦ B (σ, x)) t⟫_ℝ) -
      (∫ x in boxIcc a b, ⟪u (t, x), ν • Δ (fun y ↦ u (t, y)) x - ∇ (fun y ↦ p (t, y)) x +
        ξ • (s • directionalConvection (fun y ↦ B (t, y)) (fun y ↦ B (t, y)) x -
          directionalConvection (fun y ↦ u (t, y)) (fun y ↦ u (t, y)) x) + f (t, x)⟫_ℝ) -
      (∫ x in boxIcc a b, s * ⟪B (t, x), γ • Δ (fun y ↦ B (t, y)) x - ∇ (fun y ↦ lam (t, y)) x +
        ξ • (directionalConvection (fun y ↦ B (t, y)) (fun y ↦ u (t, y)) x -
          directionalConvection (fun y ↦ u (t, y)) (fun y ↦ B (t, y)) x) + gCurl (t, x)⟫_ℝ) +
      ξ * (-(∫ x in boxIcc a b,
          (ν * ∑ i : Fin (n + 1),
              ‖fderiv ℝ (fun y ↦ u (t, y)) x (EuclideanSpace.single i 1)‖ ^ 2 +
            s * γ * ∑ i : Fin (n + 1),
              ‖fderiv ℝ (fun y ↦ B (t, y)) x (EuclideanSpace.single i 1)‖ ^ 2)) +
        (∫ x in boxIcc a b, (⟪f (t, x), u (t, x)⟫_ℝ + s * ⟪gCurl (t, x), B (t, x)⟫_ℝ)) + bs) +
      (1 - ξ) * |(∫ x in boxIcc a b, (⟪f (t, x), u (t, x)⟫_ℝ +
        s * ⟪gCurl (t, x), B (t, x)⟫_ℝ)) + bs| := by
  intro E R ξ bs
  have hE0 : 0 < E := hE_pos t (Metric.mem_ball_self hδ)
  have hξ : ξ = 1 := by simp only [ξ, R, E]; rw [gp.F_G_id hE0, div_self hE0.ne']
  have hcl : Metric.closedBall t δ ×ˢ closure (boxIcc a b) ⊆
      Metric.closedBall t δ ×ˢ boxIcc a b :=
    Set.prod_mono Subset.rfl (isClosed_boxIcc a b).closure_eq.subset
  have hchain := continuous_gpav_chain_rule_of_isBounded gp (boxIcc a b)
    (isClosed_boxIcc a b).measurableSet (isCompact_boxIcc a b).isBounded s C₀ t δ hδ u B
    (hu_cont.mono hcl) (hB_cont.mono hcl) (hut_cont.mono hcl) (hBt_cont.mono hcl)
    hu_diff hB_diff hE_pos hG_diff
  have hibp := continuous_ibp_energy_identity_repaired hle s ν γ hU hsub
    hu_sp hB_sp hp_sp hlam_sp hdivU hdivB hf_int hg_int
  change deriv gp.F (R t) * deriv R t = _
  rw [hchain, hξ]
  simp only [one_smul, one_mul, sub_self, zero_mul, add_zero, ← add_sub_assoc]
  rw [show bs = boxBoundaryForcingTerm a b s ν γ (fun x ↦ u (t, x)) (fun x ↦ B (t, x))
      (fun x ↦ p (t, x)) (fun x ↦ lam (t, x)) from rfl]
  linarith

end ContinuousGPAVAndIBP

end Papers.arxiv_2209_02853

end
