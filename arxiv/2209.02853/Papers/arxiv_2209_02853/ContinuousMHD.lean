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
public import PaperLib.Analysis.PDE.IncompressibleFluid

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Distribution.TestFunction.Divergence
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace

/-!
# Continuous MHD Equations, Repaired Energy Identity, Strong Algorithms, and Analytical Tests

This module formalizes the strong-form continuous parts of John Carter, Daozhi Han, and Nan
Jiang, *"Second Order, Unconditionally Stable, Linear Ensemble Algorithms for the
Magnetohydrodynamics Equations"* (`arXiv:2209.02853`) under standard Lean axioms.

## Main declarations
- Strong MHD systems: `IsStrongMHDSolution`, `IsStrongMHD3DSolution`,
  `IsStrongModifiedMHDSolution`, and `modifiedKineticEnergy`.
- Continuous GPAV energy law and repaired continuous integration by parts:
  `continuous_gpav_chain_rule`, `ibpFlux`, `ibpFlux_inner_eq`,
  `continuous_ibp_integrand_identity`, `boxIcc`, `boxBoundaryForcingTerm`,
  `continuous_ibp_energy_identity_repaired`, and `continuous_modified_energy_identity`.
- Strong-form time-stepping algorithms: `IsAlgoCNStep` (Algorithm 1) and `IsAlgoBDF2Step`
  (Algorithm 2).
- Section 5 analytical test solutions: `convTestU`, `convTestP`, `convTestB`, `stabTestU0`,
  `stabTestP0`, and `stabTestB0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_02853

open Bornology Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open TauCeti TauCeti.PDE
open scoped ContDiff Gradient InnerProductSpace Topology

section StrongMHD

/-- Strong-form solution `(u, B, p, lam)` to the incompressible MHD system `\eqref{eq:MHD}`
on `Ω × (0, T)` in arbitrary spatial dimension `d`, with initial data `(u₀, B₀)` at `t = 0`
(Section 1, lines 248–263). -/
def IsStrongMHDSolution {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (T s ν γ : ℝ)
    (f gCurl : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u₀ B₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u B : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p lam : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∀ t ∈ Set.Ioo (0 : ℝ) T,
    ContDiffOn ℝ 2 (fun x ↦ u (t, x)) Ω ∧ IsClassicalDivergenceFreeOn Ω (fun x ↦ u (t, x)) ∧
    ContDiffOn ℝ 2 (fun x ↦ B (t, x)) Ω ∧ IsClassicalDivergenceFreeOn Ω (fun x ↦ B (t, x)) ∧
    DifferentiableOn ℝ (fun x ↦ p (t, x)) Ω ∧ DifferentiableOn ℝ (fun x ↦ lam (t, x)) Ω ∧
    ∀ x ∈ Ω, DifferentiableAt ℝ (fun τ ↦ u (τ, x)) t ∧
      DifferentiableAt ℝ (fun τ ↦ B (τ, x)) t ∧
      deriv (fun τ ↦ u (τ, x)) t +
        directionalConvection (fun y ↦ u (t, y)) (fun y ↦ u (t, y)) x -
        s • directionalConvection (fun y ↦ B (t, y)) (fun y ↦ B (t, y)) x -
        ν • Δ (fun y ↦ u (t, y)) x + ∇ (fun y ↦ p (t, y)) x = f (t, x) ∧
      deriv (fun τ ↦ B (τ, x)) t +
        directionalConvection (fun y ↦ u (t, y)) (fun y ↦ B (t, y)) x -
        directionalConvection (fun y ↦ B (t, y)) (fun y ↦ u (t, y)) x -
        γ • Δ (fun y ↦ B (t, y)) x + ∇ (fun y ↦ lam (t, y)) x = gCurl (t, x)) ∧
  (∀ x ∈ Ω, u (0, x) = u₀ x ∧ B (0, x) = B₀ x)

@[grind =]
theorem isStrongMHDSolution_iff {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (T s ν γ : ℝ)
    (f gCurl : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u₀ B₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u B : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p lam : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) :
    IsStrongMHDSolution Ω T s ν γ f gCurl u₀ B₀ u B p lam ↔
      (∀ t ∈ Set.Ioo (0 : ℝ) T,
        ContDiffOn ℝ 2 (fun x ↦ u (t, x)) Ω ∧ IsClassicalDivergenceFreeOn Ω (fun x ↦ u (t, x)) ∧
        ContDiffOn ℝ 2 (fun x ↦ B (t, x)) Ω ∧ IsClassicalDivergenceFreeOn Ω (fun x ↦ B (t, x)) ∧
        DifferentiableOn ℝ (fun x ↦ p (t, x)) Ω ∧ DifferentiableOn ℝ (fun x ↦ lam (t, x)) Ω ∧
        ∀ x ∈ Ω, DifferentiableAt ℝ (fun τ ↦ u (τ, x)) t ∧
          DifferentiableAt ℝ (fun τ ↦ B (τ, x)) t ∧
          deriv (fun τ ↦ u (τ, x)) t +
            directionalConvection (fun y ↦ u (t, y)) (fun y ↦ u (t, y)) x -
            s • directionalConvection (fun y ↦ B (t, y)) (fun y ↦ B (t, y)) x -
            ν • Δ (fun y ↦ u (t, y)) x + ∇ (fun y ↦ p (t, y)) x = f (t, x) ∧
          deriv (fun τ ↦ B (τ, x)) t +
            directionalConvection (fun y ↦ u (t, y)) (fun y ↦ B (t, y)) x -
            directionalConvection (fun y ↦ B (t, y)) (fun y ↦ u (t, y)) x -
            γ • Δ (fun y ↦ B (t, y)) x + ∇ (fun y ↦ lam (t, y)) x = gCurl (t, x)) ∧
      (∀ x ∈ Ω, u (0, x) = u₀ x ∧ B (0, x) = B₀ x) := by
  rfl

/-- Three-dimensional strong-form MHD solution (`\eqref{eq:MHD}`) with magnetic forcing
`MeasureTheory.curlReal (g (t, ·))` on `Euclid3` (Section 1, line 257). -/
def IsStrongMHD3DSolution (Ω : Set Euclid3) (T s ν γ : ℝ) (f g : ℝ × Euclid3 → Euclid3)
    (u₀ B₀ : Euclid3 → Euclid3) (u B : ℝ × Euclid3 → Euclid3) (p lam : ℝ × Euclid3 → ℝ) : Prop :=
  IsStrongMHDSolution Ω T s ν γ f
    (fun q ↦ MeasureTheory.curlReal (fun y ↦ g (q.1, y)) q.2) u₀ B₀ u B p lam

@[grind =]
theorem isStrongMHD3DSolution_iff (Ω : Set Euclid3) (T s ν γ : ℝ)
    (f g : ℝ × Euclid3 → Euclid3) (u₀ B₀ : Euclid3 → Euclid3) (u B : ℝ × Euclid3 → Euclid3)
    (p lam : ℝ × Euclid3 → ℝ) :
    IsStrongMHD3DSolution Ω T s ν γ f g u₀ B₀ u B p lam ↔
      IsStrongMHDSolution Ω T s ν γ f
        (fun q ↦ MeasureTheory.curlReal (fun y ↦ g (q.1, y)) q.2) u₀ B₀ u B p lam := by
  rfl

/-- Strong-form solution to the artificially regularized modified MHD equations
`\eqref{eq:MHDmod}` with velocity stabilization `-α h k Δ u_t` and magnetic stabilization
`-s αM h k Δ B_t` (Section 2, lines 566–581). -/
def IsStrongModifiedMHDSolution {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (T s ν γ α αM h k : ℝ)
    (f gCurl : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u₀ B₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u B : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p lam : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∀ t ∈ Set.Ioo (0 : ℝ) T,
    ContDiffOn ℝ 2 (fun x ↦ u (t, x)) Ω ∧
    ContDiffOn ℝ 2 (fun y ↦ deriv (fun τ ↦ u (τ, y)) t) Ω ∧
    IsClassicalDivergenceFreeOn Ω (fun x ↦ u (t, x)) ∧
    ContDiffOn ℝ 2 (fun x ↦ B (t, x)) Ω ∧
    ContDiffOn ℝ 2 (fun y ↦ deriv (fun τ ↦ B (τ, y)) t) Ω ∧
    IsClassicalDivergenceFreeOn Ω (fun x ↦ B (t, x)) ∧
    DifferentiableOn ℝ (fun x ↦ p (t, x)) Ω ∧ DifferentiableOn ℝ (fun x ↦ lam (t, x)) Ω ∧
    ∀ x ∈ Ω, DifferentiableAt ℝ (fun τ ↦ u (τ, x)) t ∧
      DifferentiableAt ℝ (fun τ ↦ B (τ, x)) t ∧
      (deriv (fun τ ↦ u (τ, x)) t - (α * h * k) • Δ (fun y ↦ deriv (fun τ ↦ u (τ, y)) t) x) +
        directionalConvection (fun y ↦ u (t, y)) (fun y ↦ u (t, y)) x -
        s • directionalConvection (fun y ↦ B (t, y)) (fun y ↦ B (t, y)) x -
        ν • Δ (fun y ↦ u (t, y)) x + ∇ (fun y ↦ p (t, y)) x = f (t, x) ∧
      (deriv (fun τ ↦ B (τ, x)) t -
          (s * αM * h * k) • Δ (fun y ↦ deriv (fun τ ↦ B (τ, y)) t) x) +
        directionalConvection (fun y ↦ u (t, y)) (fun y ↦ B (t, y)) x -
        directionalConvection (fun y ↦ B (t, y)) (fun y ↦ u (t, y)) x -
        γ • Δ (fun y ↦ B (t, y)) x + ∇ (fun y ↦ lam (t, y)) x = gCurl (t, x)) ∧
  (∀ x ∈ Ω, u (0, x) = u₀ x ∧ B (0, x) = B₀ x)

@[grind =]
theorem isStrongModifiedMHDSolution_iff {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (T s ν γ α αM h k : ℝ)
    (f gCurl : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u₀ B₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u B : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p lam : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) :
    IsStrongModifiedMHDSolution Ω T s ν γ α αM h k f gCurl u₀ B₀ u B p lam ↔
      (∀ t ∈ Set.Ioo (0 : ℝ) T,
        ContDiffOn ℝ 2 (fun x ↦ u (t, x)) Ω ∧
        ContDiffOn ℝ 2 (fun y ↦ deriv (fun τ ↦ u (τ, y)) t) Ω ∧
        IsClassicalDivergenceFreeOn Ω (fun x ↦ u (t, x)) ∧
        ContDiffOn ℝ 2 (fun x ↦ B (t, x)) Ω ∧
        ContDiffOn ℝ 2 (fun y ↦ deriv (fun τ ↦ B (τ, y)) t) Ω ∧
        IsClassicalDivergenceFreeOn Ω (fun x ↦ B (t, x)) ∧
        DifferentiableOn ℝ (fun x ↦ p (t, x)) Ω ∧ DifferentiableOn ℝ (fun x ↦ lam (t, x)) Ω ∧
        ∀ x ∈ Ω, DifferentiableAt ℝ (fun τ ↦ u (τ, x)) t ∧
          DifferentiableAt ℝ (fun τ ↦ B (τ, x)) t ∧
          (deriv (fun τ ↦ u (τ, x)) t -
              (α * h * k) • Δ (fun y ↦ deriv (fun τ ↦ u (τ, y)) t) x) +
            directionalConvection (fun y ↦ u (t, y)) (fun y ↦ u (t, y)) x -
            s • directionalConvection (fun y ↦ B (t, y)) (fun y ↦ B (t, y)) x -
            ν • Δ (fun y ↦ u (t, y)) x + ∇ (fun y ↦ p (t, y)) x = f (t, x) ∧
          (deriv (fun τ ↦ B (τ, x)) t -
              (s * αM * h * k) • Δ (fun y ↦ deriv (fun τ ↦ B (τ, y)) t) x) +
            directionalConvection (fun y ↦ u (t, y)) (fun y ↦ B (t, y)) x -
            directionalConvection (fun y ↦ B (t, y)) (fun y ↦ u (t, y)) x -
            γ • Δ (fun y ↦ B (t, y)) x + ∇ (fun y ↦ lam (t, y)) x = gCurl (t, x)) ∧
      (∀ x ∈ Ω, u (0, x) = u₀ x ∧ B (0, x) = B₀ x) := by
  rfl

theorem IsStrongModifiedMHDSolution.toStrongMHDSolution_of_alpha_zero {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {T s ν γ α αM h k : ℝ}
    {f gCurl u B : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u₀ B₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p lam : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hmod : IsStrongModifiedMHDSolution Ω T s ν γ α αM h k f gCurl u₀ B₀ u B p lam)
    (hα : α = 0) (hαM : αM = 0) :
    IsStrongMHDSolution Ω T s ν γ f gCurl u₀ B₀ u B p lam := by
  refine ⟨fun t ht ↦ ?_, hmod.2⟩
  obtain ⟨hu2, _, huDiv, hB2, _, hBDiv, hp, hlam, hpt⟩ := hmod.1 t ht
  refine ⟨hu2, huDiv, hB2, hBDiv, hp, hlam, fun x hx ↦ ?_⟩
  obtain ⟨hut, hBt, hm1, hm2⟩ := hpt x hx
  exact ⟨hut, hBt, by simpa [hα] using hm1, by simpa [hαM] using hm2⟩

/-- Modified kinetic energy `‖u‖² + α h k ‖∇ u‖² + s ‖B‖² + s α_M h k ‖∇ B‖²`
corresponding to `\eqref{eq:MHDmod}` (Section 2, line 584). -/
def modifiedKineticEnergy {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (s α αM h k : ℝ) (u B : SobolevH10Vec Ω) : ℝ :=
  formNorm (velocityL2Form Ω) u ^ 2 + α * h * k * formNorm (velocityGradForm Ω) u ^ 2 +
    s * formNorm (velocityL2Form Ω) B ^ 2 + s * αM * h * k * formNorm (velocityGradForm Ω) B ^ 2

theorem modifiedKineticEnergy_def {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (s α αM h k : ℝ) (u B : SobolevH10Vec Ω) :
    modifiedKineticEnergy Ω s α αM h k u B =
      formNorm (velocityL2Form Ω) u ^ 2 + α * h * k * formNorm (velocityGradForm Ω) u ^ 2 +
        s * formNorm (velocityL2Form Ω) B ^ 2 +
        s * αM * h * k * formNorm (velocityGradForm Ω) B ^ 2 := by
  rfl

theorem modifiedKineticEnergy_nonneg {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    {s α αM h k : ℝ} (hs : 0 ≤ s) (hα : 0 ≤ α) (hαM : 0 ≤ αM) (hh : 0 ≤ h) (hk : 0 ≤ k)
    (u B : SobolevH10Vec Ω) : 0 ≤ modifiedKineticEnergy Ω s α αM h k u B := by
  rw [modifiedKineticEnergy_def]; positivity

end StrongMHD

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

/-- Continuous GPAV chain rule `\eqref{FEnergyEq}` (Section 1, line 309): for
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

private lemma continuous_gpav_chain_rule_of_compact {d : ℕ} (gp : GPAVPair)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (hΩ : IsCompact Ω) (s C₀ t δ : ℝ) (hδ : 0 < δ)
    (u B : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hu_cont : ContinuousOn u (Metric.closedBall t δ ×ˢ Ω))
    (hB_cont : ContinuousOn B (Metric.closedBall t δ ×ˢ Ω))
    (hut_cont : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      deriv (fun σ ↦ u (σ, q.2)) q.1) (Metric.closedBall t δ ×ˢ Ω))
    (hBt_cont : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      deriv (fun σ ↦ B (σ, q.2)) q.1) (Metric.closedBall t δ ×ˢ Ω))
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
  have hK : IsCompact (Metric.closedBall t δ ×ˢ Ω) := (isCompact_closedBall t δ).prod hΩ
  obtain ⟨Mu, hMu⟩ := hK.exists_bound_of_continuousOn hu_cont
  obtain ⟨MB, hMB⟩ := hK.exists_bound_of_continuousOn hB_cont
  obtain ⟨Mut, hMut⟩ := hK.exists_bound_of_continuousOn hut_cont
  obtain ⟨MBt, hMBt⟩ := hK.exists_bound_of_continuousOn hBt_cont
  have slice : ∀ {f : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)},
      ContinuousOn f (Metric.closedBall t δ ×ˢ Ω) → ∀ τ ∈ Metric.ball t δ,
      ContinuousOn (fun x ↦ f (τ, x)) Ω := fun hf τ hτ ↦
    hf.comp (continuous_const.prodMk continuous_id).continuousOn
      fun x hx ↦ ⟨Metric.ball_subset_closedBall hτ, hx⟩
  have ht_mem : t ∈ Metric.ball t δ := Metric.mem_ball_self hδ
  refine continuous_gpav_chain_rule gp Ω hΩ.measurableSet s C₀ t δ hδ u B
    (Filter.Eventually.mono (Metric.ball_mem_nhds t hδ) fun τ hτ ↦
      (slice hu_cont τ hτ).aestronglyMeasurable hΩ.measurableSet)
    (Filter.Eventually.mono (Metric.ball_mem_nhds t hδ) fun τ hτ ↦
      (slice hB_cont τ hτ).aestronglyMeasurable hΩ.measurableSet)
    (((slice hu_cont t ht_mem).norm.pow 2).integrableOn_compact hΩ)
    (((slice hB_cont t ht_mem).norm.pow 2).integrableOn_compact hΩ)
    ((slice hut_cont t ht_mem).aestronglyMeasurable hΩ.measurableSet)
    ((slice hBt_cont t ht_mem).aestronglyMeasurable hΩ.measurableSet)
    hu_diff hB_diff (fun _ ↦ Mu * Mut) (fun _ ↦ MB * MBt)
    (continuousOn_const.integrableOn_compact hΩ) (continuousOn_const.integrableOn_compact hΩ)
    (fun x hx τ hτ ↦ mul_le_mul (hMu (τ, x) ⟨Metric.ball_subset_closedBall hτ, hx⟩)
      (hMut (τ, x) ⟨Metric.ball_subset_closedBall hτ, hx⟩) (norm_nonneg _)
      ((norm_nonneg _).trans (hMu (τ, x) ⟨Metric.ball_subset_closedBall hτ, hx⟩)))
    (fun x hx τ hτ ↦ mul_le_mul (hMB (τ, x) ⟨Metric.ball_subset_closedBall hτ, hx⟩)
      (hMBt (τ, x) ⟨Metric.ball_subset_closedBall hτ, hx⟩) (norm_nonneg _)
      ((norm_nonneg _).trans (hMB (τ, x) ⟨Metric.ball_subset_closedBall hτ, hx⟩)))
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

private lemma boxIcc_eq_preimage {n : ℕ} (a b : Fin n → ℝ) :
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

private lemma integrableOn_inner_continuousOn {d : ℕ} {s : Set (EuclideanSpace ℝ (Fin d))}
    (hs : IsCompact s) {f u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : IntegrableOn f s) (hu : ContinuousOn u s) :
    IntegrableOn (fun x ↦ ⟪f x, u x⟫_ℝ) s := by
  obtain ⟨M, hM⟩ := hs.exists_bound_of_continuousOn hu
  refine Integrable.mono' (hf.norm.const_mul M)
    (hf.aestronglyMeasurable.inner (hu.aestronglyMeasurable hs.measurableSet)) ?_
  filter_upwards [ae_restrict_mem hs.measurableSet] with x hx
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left (hM x hx) (norm_nonneg _)).trans_eq (mul_comm _ _))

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
  have hu1 : ContDiffOn ℝ 1 u U := hu.of_le (by norm_num)
  have hB1 : ContDiffOn ℝ 1 B U := hB.of_le (by norm_num)
  have hgradSq : ∀ {v : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))},
      ContDiffOn ℝ 2 v U → ContDiffOn ℝ 1 (∇ (fun y ↦ ‖v y‖ ^ 2)) U := fun hv ↦
    (InnerProductSpace.toDual ℝ _).symm.contDiff.comp_contDiffOn
      ((hv.norm_sq ℝ).fderiv_of_isOpen hU (by norm_num))
  have hflux_cd : ContDiffOn ℝ 1 flux U := by
    have huSq : ContDiffOn ℝ 1 (fun y ↦ ‖u y‖ ^ 2) U := (hu.norm_sq ℝ).of_le (by norm_num)
    have hBSq : ContDiffOn ℝ 1 (fun y ↦ ‖B y‖ ^ 2) U := (hB.norm_sq ℝ).of_le (by norm_num)
    exact ((((((contDiffOn_const.mul huSq).smul hu1).sub
      ((contDiffOn_const.mul hBSq).smul hu1)).add ((hgradSq hu).const_smul (ν / 2 : ℝ))).sub
      (hp.smul hu1)).add ((contDiffOn_const.mul (hB1.inner ℝ hu1)).smul hB1)).add
      ((hgradSq hB).const_smul (s * γ / 2 : ℝ)) |>.sub ((contDiffOn_const.mul hlam).smul hB1)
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
        boxBoundaryForcingTerm a b s ν γ u B p lam := by
  let flux := ibpFlux s ν γ u B p lam
  obtain ⟨hbox_div, hdiv_int⟩ :=
    integral_pointwiseDiv_ibpFlux hle s ν γ hU hsub hu hB hp hlam
  have hu1 : ContDiffOn ℝ 1 u U := hu.of_le (by norm_num)
  have hB1 : ContDiffOn ℝ 1 B U := hB.of_le (by norm_num)
  have hu_box : ContinuousOn u (boxIcc a b) := hu.continuousOn.mono hsub
  have hB_box : ContinuousOn B (boxIcc a b) := hB.continuousOn.mono hsub
  have hDu : ContinuousOn (fderiv ℝ u) (boxIcc a b) :=
    (hu1.continuousOn_fderiv_of_isOpen hU le_rfl).mono hsub
  have hDB : ContinuousOn (fderiv ℝ B) (boxIcc a b) :=
    (hB1.continuousOn_fderiv_of_isOpen hU le_rfl).mono hsub
  have hBB : ContinuousOn (fun x ↦ directionalConvection B B x) (boxIcc a b) := by
    simp_rw [directionalConvection_apply]; exact hDB.clm_apply hB_box
  have huu : ContinuousOn (fun x ↦ directionalConvection u u x) (boxIcc a b) := by
    simp_rw [directionalConvection_apply]; exact hDu.clm_apply hu_box
  have hBu : ContinuousOn (fun x ↦ directionalConvection B u x) (boxIcc a b) := by
    simp_rw [directionalConvection_apply]; exact hDu.clm_apply hB_box
  have huB : ContinuousOn (fun x ↦ directionalConvection u B x) (boxIcc a b) := by
    simp_rw [directionalConvection_apply]; exact hDB.clm_apply hu_box
  have hL1_int : IntegrableOn (fun x ↦ ⟪u x, ν • Δ u x - ∇ p x +
      s • directionalConvection B B x - directionalConvection u u x⟫_ℝ) (boxIcc a b) :=
    ((hu_box.inner (((((hu.continuousOn_laplacian hU).mono hsub).const_smul ν).sub
      (((InnerProductSpace.toDual ℝ _).symm.continuous.comp_continuousOn
        (hp.continuousOn_fderiv_of_isOpen hU le_rfl)).mono hsub)).add
      (hBB.const_smul s) |>.sub huu))).integrableOn_compact (isCompact_boxIcc a b)
  have hL2_int : IntegrableOn (fun x ↦ s * ⟪B x, γ • Δ B x - ∇ lam x +
      directionalConvection B u x - directionalConvection u B x⟫_ℝ) (boxIcc a b) :=
    (continuousOn_const.mul (hB_box.inner (((((hB.continuousOn_laplacian hU).mono hsub).const_smul
      γ).sub (((InnerProductSpace.toDual ℝ _).symm.continuous.comp_continuousOn
      (hlam.continuousOn_fderiv_of_isOpen hU le_rfl)).mono hsub)).add
      hBu |>.sub huB))).integrableOn_compact (isCompact_boxIcc a b)
  have hD_int : IntegrableOn (fun x ↦
      ν * ∑ i : Fin (n + 1), ‖fderiv ℝ u x (EuclideanSpace.single i 1)‖ ^ 2 +
        s * γ * ∑ i : Fin (n + 1), ‖fderiv ℝ B x (EuclideanSpace.single i 1)‖ ^ 2)
      (boxIcc a b) :=
    ((continuousOn_const.mul (continuousOn_finsetSum _ fun i _ ↦
        (hDu.clm_apply continuousOn_const).norm.pow 2)).add
      (continuousOn_const.mul (continuousOn_finsetSum _ fun i _ ↦
        (hDB.clm_apply continuousOn_const).norm.pow 2))).integrableOn_compact
      (isCompact_boxIcc a b)
  have hfu_int := integrableOn_inner_continuousOn (isCompact_boxIcc a b) hf_int hu_box
  have hgB_int : IntegrableOn (fun x ↦ s * ⟪gCurl x, B x⟫_ℝ) (boxIcc a b) :=
    (integrableOn_inner_continuousOn (isCompact_boxIcc a b) hg_int hB_box).const_mul s
  have huf_int : IntegrableOn (fun x ↦ ⟪u x, f x⟫_ℝ) (boxIcc a b) :=
    hfu_int.congr_fun (fun x _ ↦ real_inner_comm _ _) (isClosed_boxIcc a b).measurableSet
  have hBg_int : IntegrableOn (fun x ↦ s * ⟪B x, gCurl x⟫_ℝ) (boxIcc a b) :=
    hgB_int.congr_fun (fun x _ ↦ by rw [real_inner_comm]) (isClosed_boxIcc a b).measurableSet
  have huf_eq : (∫ x in boxIcc a b, ⟪u x, f x⟫_ℝ) = ∫ x in boxIcc a b, ⟪f x, u x⟫_ℝ :=
    setIntegral_congr_fun (isClosed_boxIcc a b).measurableSet fun x _ ↦ real_inner_comm _ _
  have hBg_eq :
      (∫ x in boxIcc a b, s * ⟪B x, gCurl x⟫_ℝ) = ∫ x in boxIcc a b, s * ⟪gCurl x, B x⟫_ℝ :=
    setIntegral_congr_fun (isClosed_boxIcc a b).measurableSet fun x _ ↦ by rw [real_inner_comm]
  have hL_split1 : (∫ x in boxIcc a b, ⟪u x, ν • Δ u x - ∇ p x +
      s • directionalConvection B B x - directionalConvection u u x + f x⟫_ℝ) =
      (∫ x in boxIcc a b, ⟪u x, ν • Δ u x - ∇ p x +
        s • directionalConvection B B x - directionalConvection u u x⟫_ℝ) +
      ∫ x in boxIcc a b, ⟪f x, u x⟫_ℝ := by
    simp_rw [inner_add_right]
    rw [integral_add hL1_int huf_int, huf_eq]
  have hL_split2 : (∫ x in boxIcc a b, s * ⟪B x, γ • Δ B x - ∇ lam x +
      directionalConvection B u x - directionalConvection u B x + gCurl x⟫_ℝ) =
      (∫ x in boxIcc a b, s * ⟪B x, γ • Δ B x - ∇ lam x +
        directionalConvection B u x - directionalConvection u B x⟫_ℝ) +
      ∫ x in boxIcc a b, s * ⟪gCurl x, B x⟫_ℝ := by
    simp_rw [inner_add_right, mul_add]
    rw [integral_add hL2_int hBg_int, hBg_eq]
  have hpt : ∫ x in boxIcc a b,
      (⟪u x, ν • Δ u x - ∇ p x + s • directionalConvection B B x -
        directionalConvection u u x⟫_ℝ +
      s * ⟪B x, γ • Δ B x - ∇ lam x + directionalConvection B u x -
        directionalConvection u B x⟫_ℝ) =
      ∫ x in boxIcc a b,
        (-(ν * ∑ i : Fin (n + 1), ‖fderiv ℝ u x (EuclideanSpace.single i 1)‖ ^ 2 +
            s * γ * ∑ i : Fin (n + 1), ‖fderiv ℝ B x (EuclideanSpace.single i 1)‖ ^ 2) +
          pointwiseDiv flux x) := by
    refine setIntegral_congr_fun (isClosed_boxIcc a b).measurableSet fun x hx ↦ ?_
    have hxU := hsub hx
    simpa [flux] using continuous_ibp_integrand_identity s ν γ (f := 0) (gCurl := 0)
      (hu.contDiffAt (hU.mem_nhds hxU)) (hB.contDiffAt (hU.mem_nhds hxU))
      ((hp.contDiffAt (hU.mem_nhds hxU)).differentiableAt one_ne_zero)
      ((hlam.contDiffAt (hU.mem_nhds hxU)).differentiableAt one_ne_zero)
      (hdivU x hxU) (hdivB x hxU)
  rw [integral_add hL1_int hL2_int, integral_add hD_int.fun_neg hdiv_int,
    integral_neg, hbox_div] at hpt
  rw [hL_split1, hL_split2, integral_add hfu_int hgB_int]
  linarith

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
      (1 - ξ) * |∫ x in boxIcc a b, (⟪f (t, x), u (t, x)⟫_ℝ + s * ⟪gCurl (t, x), B (t, x)⟫_ℝ) +
        bs| := by
  intro E R ξ bs
  have hE0 : 0 < E := hE_pos t (Metric.mem_ball_self hδ)
  have hξ : ξ = 1 := by simp only [ξ, R, E]; rw [gp.F_G_id hE0, div_self hE0.ne']
  have hchain := continuous_gpav_chain_rule_of_compact gp (boxIcc a b) (isCompact_boxIcc a b)
    s C₀ t δ hδ u B hu_cont hB_cont hut_cont hBt_cont hu_diff hB_diff hE_pos hG_diff
  have hibp := continuous_ibp_energy_identity_repaired hle s ν γ hU hsub
    hu_sp hB_sp hp_sp hlam_sp hdivU hdivB hf_int hg_int
  change deriv gp.F (R t) * deriv R t = _
  rw [hchain, hξ]
  simp only [one_smul, one_mul, sub_self, zero_mul, add_zero, ← add_sub_assoc]
  rw [show bs = boxBoundaryForcingTerm a b s ν γ (fun x ↦ u (t, x)) (fun x ↦ B (t, x))
      (fun x ↦ p (t, x)) (fun x ↦ lam (t, x)) from rfl]
  linarith

end ContinuousGPAVAndIBP

section StrongAlgorithms

/-- Strong-form Crank–Nicolson GPAV ensemble step (Algorithm 1, `\ref{AlgoCN}`,
`MHD_submit.tex`, lines 356–387). -/
def IsAlgoCNStep {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (gp : GPAVPair)
    (s C₀ dt νBar νPrime γBar γPrime νj γj : ℝ)
    (fNextHalf gCurlNextHalf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (bs : ℝ)
    (uCurr uNext BCurr BNext uTilde BTilde uBarNext BBarNext :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (pCurr pNext lamCurr lamNext : EuclideanSpace ℝ (Fin d) → ℝ)
    (rCurr rNext xi : ℝ) : Prop :=
  ContDiffOn ℝ 2 uNext Ω ∧ ContDiffOn ℝ 2 BNext Ω ∧
  ContDiffOn ℝ 2 (cnAvg uCurr uNext) Ω ∧ ContDiffOn ℝ 2 (cnAvg BCurr BNext) Ω ∧
  ContDiffOn ℝ 2 uTilde Ω ∧ ContDiffOn ℝ 2 BTilde Ω ∧
  DifferentiableOn ℝ (cnAvg pCurr pNext) Ω ∧ DifferentiableOn ℝ (cnAvg lamCurr lamNext) Ω ∧
  IsClassicalDivergenceFreeOn Ω uNext ∧ IsClassicalDivergenceFreeOn Ω BNext ∧
  (∀ x ∈ Ω, (1 / dt) • (uNext x - uCurr x) =
    -xi • directionalConvection uTilde uTilde x +
      (s * xi) • directionalConvection BTilde BTilde x +
      νBar • Δ (cnAvg uCurr uNext) x + νPrime • Δ uTilde x -
      ∇ (cnAvg pCurr pNext) x + fNextHalf x) ∧
  (∀ x ∈ Ω, (1 / dt) • (BNext x - BCurr x) =
    xi • directionalConvection BTilde uTilde x - xi • directionalConvection uTilde BTilde x +
      γBar • Δ (cnAvg BCurr BNext) x + γPrime • Δ BTilde x -
      ∇ (cnAvg lamCurr lamNext) x + gCurlNextHalf x) ∧
  xi = gp.F rNext / strongShiftedEnergy Ω s C₀ uBarNext BBarNext ∧
  (let uHalf := cnAvg uCurr uNext; let BHalf := cnAvg BCurr BNext
   let pHalf := cnAvg pCurr pNext; let lamHalf := cnAvg lamCurr lamNext
   let uBarHalf := cnAvg uCurr uBarNext; let BBarHalf := cnAvg BCurr BBarNext
   let s0 := (∫ x in Ω, ⟪fNextHalf x, uBarHalf x⟫_ℝ) +
     (∫ x in Ω, s * ⟪gCurlNextHalf x, BBarHalf x⟫_ℝ) + bs
   (gp.F rNext - gp.F rCurr) / dt =
     (∫ x in Ω, ⟪uHalf x, (1 / dt) • (uNext x - uCurr x)⟫_ℝ) +
       (∫ x in Ω, s * ⟪BHalf x, (1 / dt) • (BNext x - BCurr x)⟫_ℝ) -
       (∫ x in Ω, ⟪uHalf x, -xi • directionalConvection uTilde uTilde x +
         (s * xi) • directionalConvection BTilde BTilde x +
         νBar • Δ uHalf x + νPrime • Δ uTilde x - ∇ pHalf x + fNextHalf x⟫_ℝ) -
       (∫ x in Ω, s * ⟪BHalf x, xi • directionalConvection BTilde uTilde x -
         xi • directionalConvection uTilde BTilde x +
         γBar • Δ BHalf x + γPrime • Δ BTilde x - ∇ lamHalf x + gCurlNextHalf x⟫_ℝ) +
       xi * (-(∫ x in Ω,
           (νj * ∑ i : Fin d, ‖fderiv ℝ uBarHalf x (EuclideanSpace.single i 1)‖ ^ 2 +
            s * γj * ∑ i : Fin d, ‖fderiv ℝ BBarHalf x (EuclideanSpace.single i 1)‖ ^ 2)) + s0) +
       (1 - xi) * |s0|)

@[grind =]
theorem isAlgoCNStep_iff {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (gp : GPAVPair)
    (s C₀ dt νBar νPrime γBar γPrime νj γj : ℝ)
    (fNextHalf gCurlNextHalf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (bs : ℝ)
    (uCurr uNext BCurr BNext uTilde BTilde uBarNext BBarNext :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (pCurr pNext lamCurr lamNext : EuclideanSpace ℝ (Fin d) → ℝ) (rCurr rNext xi : ℝ) :
    IsAlgoCNStep Ω gp s C₀ dt νBar νPrime γBar γPrime νj γj fNextHalf gCurlNextHalf bs
        uCurr uNext BCurr BNext uTilde BTilde uBarNext BBarNext pCurr pNext lamCurr lamNext
        rCurr rNext xi ↔
      ContDiffOn ℝ 2 uNext Ω ∧ ContDiffOn ℝ 2 BNext Ω ∧
      ContDiffOn ℝ 2 (cnAvg uCurr uNext) Ω ∧ ContDiffOn ℝ 2 (cnAvg BCurr BNext) Ω ∧
      ContDiffOn ℝ 2 uTilde Ω ∧ ContDiffOn ℝ 2 BTilde Ω ∧
      DifferentiableOn ℝ (cnAvg pCurr pNext) Ω ∧ DifferentiableOn ℝ (cnAvg lamCurr lamNext) Ω ∧
      IsClassicalDivergenceFreeOn Ω uNext ∧ IsClassicalDivergenceFreeOn Ω BNext ∧
      (∀ x ∈ Ω, (1 / dt) • (uNext x - uCurr x) =
        -xi • directionalConvection uTilde uTilde x +
          (s * xi) • directionalConvection BTilde BTilde x +
          νBar • Δ (cnAvg uCurr uNext) x + νPrime • Δ uTilde x -
          ∇ (cnAvg pCurr pNext) x + fNextHalf x) ∧
      (∀ x ∈ Ω, (1 / dt) • (BNext x - BCurr x) =
        xi • directionalConvection BTilde uTilde x - xi • directionalConvection uTilde BTilde x +
          γBar • Δ (cnAvg BCurr BNext) x + γPrime • Δ BTilde x -
          ∇ (cnAvg lamCurr lamNext) x + gCurlNextHalf x) ∧
      xi = gp.F rNext / strongShiftedEnergy Ω s C₀ uBarNext BBarNext ∧
      (let uHalf := cnAvg uCurr uNext; let BHalf := cnAvg BCurr BNext
       let pHalf := cnAvg pCurr pNext; let lamHalf := cnAvg lamCurr lamNext
       let uBarHalf := cnAvg uCurr uBarNext; let BBarHalf := cnAvg BCurr BBarNext
       let s0 := (∫ x in Ω, ⟪fNextHalf x, uBarHalf x⟫_ℝ) +
         (∫ x in Ω, s * ⟪gCurlNextHalf x, BBarHalf x⟫_ℝ) + bs
       (gp.F rNext - gp.F rCurr) / dt =
         (∫ x in Ω, ⟪uHalf x, (1 / dt) • (uNext x - uCurr x)⟫_ℝ) +
           (∫ x in Ω, s * ⟪BHalf x, (1 / dt) • (BNext x - BCurr x)⟫_ℝ) -
           (∫ x in Ω, ⟪uHalf x, -xi • directionalConvection uTilde uTilde x +
             (s * xi) • directionalConvection BTilde BTilde x +
             νBar • Δ uHalf x + νPrime • Δ uTilde x - ∇ pHalf x + fNextHalf x⟫_ℝ) -
           (∫ x in Ω, s * ⟪BHalf x, xi • directionalConvection BTilde uTilde x -
             xi • directionalConvection uTilde BTilde x +
             γBar • Δ BHalf x + γPrime • Δ BTilde x - ∇ lamHalf x + gCurlNextHalf x⟫_ℝ) +
           xi * (-(∫ x in Ω,
             (νj * ∑ i : Fin d, ‖fderiv ℝ uBarHalf x (EuclideanSpace.single i 1)‖ ^ 2 +
              s * γj * ∑ i : Fin d, ‖fderiv ℝ BBarHalf x (EuclideanSpace.single i 1)‖ ^ 2)) +
             s0) + (1 - xi) * |s0|) := by
  rfl

/-- Strong-form BDF2 GPAV ensemble step (Algorithm 2, `\ref{AlgoBDF2}`,
`MHD_submit.tex`, lines 390–424). -/
def IsAlgoBDF2Step {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (gp : GPAVPair)
    (s C₀ dt νBar νPrime γBar γPrime νj γj : ℝ)
    (fNext gCurlNext : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (bs : ℝ)
    (uPrev uCurr uNext BPrev BCurr BNext uTilde BTilde
      uBarNext BBarNext uBarHalfNext BBarHalfNext :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (pNext lamNext : EuclideanSpace ℝ (Fin d) → ℝ) (rStarCurr rStarNext xi : ℝ) : Prop :=
  ContDiffOn ℝ 2 uNext Ω ∧ ContDiffOn ℝ 2 BNext Ω ∧
  ContDiffOn ℝ 2 uTilde Ω ∧ ContDiffOn ℝ 2 BTilde Ω ∧
  DifferentiableOn ℝ pNext Ω ∧ DifferentiableOn ℝ lamNext Ω ∧
  IsClassicalDivergenceFreeOn Ω uNext ∧ IsClassicalDivergenceFreeOn Ω BNext ∧
  (∀ x ∈ Ω, bdf2Diff dt (uPrev x) (uCurr x) (uNext x) =
    -xi • directionalConvection uTilde uTilde x +
      (s * xi) • directionalConvection BTilde BTilde x +
      νBar • Δ uNext x + νPrime • Δ uTilde x - ∇ pNext x + fNext x) ∧
  (∀ x ∈ Ω, bdf2Diff dt (BPrev x) (BCurr x) (BNext x) =
    xi • directionalConvection BTilde uTilde x - xi • directionalConvection uTilde BTilde x +
      γBar • Δ BNext x + γPrime • Δ BTilde x - ∇ lamNext x + gCurlNext x) ∧
  xi = gp.F rStarNext / strongShiftedEnergy Ω s C₀ uBarHalfNext BBarHalfNext ∧
  (let s0 := (∫ x in Ω, ⟪fNext x, uBarNext x⟫_ℝ) +
     (∫ x in Ω, s * ⟪gCurlNext x, BBarNext x⟫_ℝ) + bs
   (gp.F rStarNext - gp.F rStarCurr) / dt =
     (∫ x in Ω, ⟪uNext x, bdf2Diff dt (uPrev x) (uCurr x) (uNext x)⟫_ℝ) +
       (∫ x in Ω, s * ⟪BNext x, bdf2Diff dt (BPrev x) (BCurr x) (BNext x)⟫_ℝ) -
       (∫ x in Ω, ⟪uNext x, -xi • directionalConvection uTilde uTilde x +
         (s * xi) • directionalConvection BTilde BTilde x +
         νBar • Δ uNext x + νPrime • Δ uTilde x - ∇ pNext x + fNext x⟫_ℝ) -
       (∫ x in Ω, s * ⟪BNext x, xi • directionalConvection BTilde uTilde x -
         xi • directionalConvection uTilde BTilde x +
         γBar • Δ BNext x + γPrime • Δ BTilde x - ∇ lamNext x + gCurlNext x⟫_ℝ) +
       xi * (-(∫ x in Ω,
           (νj * ∑ i : Fin d, ‖fderiv ℝ uBarNext x (EuclideanSpace.single i 1)‖ ^ 2 +
            s * γj * ∑ i : Fin d, ‖fderiv ℝ BBarNext x (EuclideanSpace.single i 1)‖ ^ 2)) + s0) +
       (1 - xi) * |s0|)

@[grind =]
theorem isAlgoBDF2Step_iff {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (gp : GPAVPair)
    (s C₀ dt νBar νPrime γBar γPrime νj γj : ℝ)
    (fNext gCurlNext : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (bs : ℝ)
    (uPrev uCurr uNext BPrev BCurr BNext uTilde BTilde
      uBarNext BBarNext uBarHalfNext BBarHalfNext :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (pNext lamNext : EuclideanSpace ℝ (Fin d) → ℝ) (rStarCurr rStarNext xi : ℝ) :
    IsAlgoBDF2Step Ω gp s C₀ dt νBar νPrime γBar γPrime νj γj fNext gCurlNext bs
        uPrev uCurr uNext BPrev BCurr BNext uTilde BTilde
        uBarNext BBarNext uBarHalfNext BBarHalfNext pNext lamNext rStarCurr rStarNext xi ↔
      ContDiffOn ℝ 2 uNext Ω ∧ ContDiffOn ℝ 2 BNext Ω ∧
      ContDiffOn ℝ 2 uTilde Ω ∧ ContDiffOn ℝ 2 BTilde Ω ∧
      DifferentiableOn ℝ pNext Ω ∧ DifferentiableOn ℝ lamNext Ω ∧
      IsClassicalDivergenceFreeOn Ω uNext ∧ IsClassicalDivergenceFreeOn Ω BNext ∧
      (∀ x ∈ Ω, bdf2Diff dt (uPrev x) (uCurr x) (uNext x) =
        -xi • directionalConvection uTilde uTilde x +
          (s * xi) • directionalConvection BTilde BTilde x +
          νBar • Δ uNext x + νPrime • Δ uTilde x - ∇ pNext x + fNext x) ∧
      (∀ x ∈ Ω, bdf2Diff dt (BPrev x) (BCurr x) (BNext x) =
        xi • directionalConvection BTilde uTilde x - xi • directionalConvection uTilde BTilde x +
          γBar • Δ BNext x + γPrime • Δ BTilde x - ∇ lamNext x + gCurlNext x) ∧
      xi = gp.F rStarNext / strongShiftedEnergy Ω s C₀ uBarHalfNext BBarHalfNext ∧
      (let s0 := (∫ x in Ω, ⟪fNext x, uBarNext x⟫_ℝ) +
         (∫ x in Ω, s * ⟪gCurlNext x, BBarNext x⟫_ℝ) + bs
       (gp.F rStarNext - gp.F rStarCurr) / dt =
         (∫ x in Ω, ⟪uNext x, bdf2Diff dt (uPrev x) (uCurr x) (uNext x)⟫_ℝ) +
           (∫ x in Ω, s * ⟪BNext x, bdf2Diff dt (BPrev x) (BCurr x) (BNext x)⟫_ℝ) -
           (∫ x in Ω, ⟪uNext x, -xi • directionalConvection uTilde uTilde x +
             (s * xi) • directionalConvection BTilde BTilde x +
             νBar • Δ uNext x + νPrime • Δ uTilde x - ∇ pNext x + fNext x⟫_ℝ) -
           (∫ x in Ω, s * ⟪BNext x, xi • directionalConvection BTilde uTilde x -
             xi • directionalConvection uTilde BTilde x +
             γBar • Δ BNext x + γPrime • Δ BTilde x - ∇ lamNext x + gCurlNext x⟫_ℝ) +
           xi * (-(∫ x in Ω,
             (νj * ∑ i : Fin d, ‖fderiv ℝ uBarNext x (EuclideanSpace.single i 1)‖ ^ 2 +
              s * γj * ∑ i : Fin d, ‖fderiv ℝ BBarNext x (EuclideanSpace.single i 1)‖ ^ 2)) +
             s0) + (1 - xi) * |s0|) := by
  rfl

end StrongAlgorithms

section AnalyticalTestSolutions

private lemma hasFDerivAt_proj_comp {k : Fin 2} {φ : ℝ → ℝ} {φ' : ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hφ : HasDerivAt φ φ' (x k)) :
    HasFDerivAt (fun y ↦ φ (y k)) (φ' • EuclideanSpace.proj (𝕜 := ℝ) k) x :=
  hφ.comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt

private lemma pointwiseDiv_fin2_basis {f g : EuclideanSpace ℝ (Fin 2) → ℝ}
    {Lf Lg : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hf : HasFDerivAt f Lf x) (hg : HasFDerivAt g Lg x) :
    pointwiseDiv (fun y ↦ f y • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        g y • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) x =
      Lf (EuclideanSpace.single (0 : Fin 2) 1) + Lg (EuclideanSpace.single (1 : Fin 2) 1) := by
  have hd : HasFDerivAt (fun y ↦ f y • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        g y • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
      (Lf.smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
        Lg.smulRight (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) x :=
    (hf.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add
      (hg.smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
  rw [pointwiseDiv_apply, hd.fderiv, ContinuousLinearMap.toLinearMap_add, map_add,
    ContinuousLinearMap.coe_smulRight, ContinuousLinearMap.coe_smulRight,
    LinearMap.trace_smulRight, LinearMap.trace_smulRight]; rfl

/-- Exact velocity `u_ε(x, y, t) = ((y⁵ + t²)(1 + ε), (x⁵ + t²)(1 + ε))` for the Section 5.1
convergence test (`MHD_submit.tex`, line 769). -/
def convTestU (ε t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  ((x 1 ^ 5 + t ^ 2) * (1 + ε)) • EuclideanSpace.single 0 1 +
    ((x 0 ^ 5 + t ^ 2) * (1 + ε)) • EuclideanSpace.single 1 1

@[simp] theorem convTestU_apply_zero (ε t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    convTestU ε t x 0 = (x 1 ^ 5 + t ^ 2) * (1 + ε) := by simp [convTestU]

@[simp] theorem convTestU_apply_one (ε t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    convTestU ε t x 1 = (x 0 ^ 5 + t ^ 2) * (1 + ε) := by simp [convTestU]

/-- Exact pressure `p_ε(x, y, t) = 10 (2x - 1)(2y - 1)(1 + t²)(1 + ε)` for the Section 5.1
convergence test (`MHD_submit.tex`, line 770). -/
def convTestP (ε t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  10 * (2 * x 0 - 1) * (2 * x 1 - 1) * (1 + t ^ 2) * (1 + ε)

@[simp] theorem convTestP_apply (ε t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    convTestP ε t x = 10 * (2 * x 0 - 1) * (2 * x 1 - 1) * (1 + t ^ 2) * (1 + ε) := by rfl

/-- Exact magnetic field `B_ε(x, y, t) = ((sin(π y) + t²)(1 + ε), (sin(π x) + t²)(1 + ε))` for
the Section 5.1 convergence test (`MHD_submit.tex`, line 771). -/
def convTestB (ε t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  ((Real.sin (Real.pi * x 1) + t ^ 2) * (1 + ε)) • EuclideanSpace.single 0 1 +
    ((Real.sin (Real.pi * x 0) + t ^ 2) * (1 + ε)) • EuclideanSpace.single 1 1

@[simp] theorem convTestB_apply_zero (ε t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    convTestB ε t x 0 = (Real.sin (Real.pi * x 1) + t ^ 2) * (1 + ε) := by simp [convTestB]

@[simp] theorem convTestB_apply_one (ε t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    convTestB ε t x 1 = (Real.sin (Real.pi * x 0) + t ^ 2) * (1 + ε) := by simp [convTestB]

theorem isClassicalDivergenceFreeOn_convTestU (ε t : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    IsClassicalDivergenceFreeOn Ω (convTestU ε t) := by
  let φ : ℝ → ℝ := fun z ↦ (z ^ 5 + t ^ 2) * (1 + ε)
  have hφ : ∀ z, HasDerivAt φ (5 * z ^ 4 * (1 + ε)) z := fun z ↦
    (((hasDerivAt_pow 5 z).add_const (t ^ 2)).mul_const (1 + ε)).congr_deriv (by ring)
  have heq : convTestU ε t = fun y ↦ φ (y 1) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      φ (y 0) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := rfl
  have hdiff : ∀ x : EuclideanSpace ℝ (Fin 2), DifferentiableAt ℝ (convTestU ε t) x := fun x ↦
    (((hasFDerivAt_proj_comp (hφ (x 1))).smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
      |>.add ((hasFDerivAt_proj_comp (hφ (x 0))).smul_const
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun y ↦ congrFun heq y)).differentiableAt
  refine ⟨fun x _ ↦ (hdiff x).differentiableWithinAt, fun x _ ↦ ?_⟩
  rw [heq, pointwiseDiv_fin2_basis (hasFDerivAt_proj_comp (hφ (x 1)))
    (hasFDerivAt_proj_comp (hφ (x 0)))]
  simp [PiLp.proj_apply]

theorem isClassicalDivergenceFreeOn_convTestB (ε t : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    IsClassicalDivergenceFreeOn Ω (convTestB ε t) := by
  let ψ : ℝ → ℝ := fun z ↦ (Real.sin (Real.pi * z) + t ^ 2) * (1 + ε)
  have hψ : ∀ z, HasDerivAt ψ (Real.cos (Real.pi * z) * Real.pi * (1 + ε)) z := fun z ↦
    ((((Real.hasDerivAt_sin (Real.pi * z)).comp z ((hasDerivAt_id z).const_mul Real.pi)).add_const
      (t ^ 2)).mul_const (1 + ε)).congr_deriv (by ring)
  have heq : convTestB ε t = fun y ↦ ψ (y 1) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      ψ (y 0) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := rfl
  have hdiff : ∀ x : EuclideanSpace ℝ (Fin 2), DifferentiableAt ℝ (convTestB ε t) x := fun x ↦
    (((hasFDerivAt_proj_comp (hψ (x 1))).smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
      |>.add ((hasFDerivAt_proj_comp (hψ (x 0))).smul_const
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun y ↦ congrFun heq y)).differentiableAt
  refine ⟨fun x _ ↦ (hdiff x).differentiableWithinAt, fun x _ ↦ ?_⟩
  rw [heq, pointwiseDiv_fin2_basis (hasFDerivAt_proj_comp (hψ (x 1)))
    (hasFDerivAt_proj_comp (hψ (x 0)))]
  simp [PiLp.proj_apply]

theorem integral_convTestP_unitSquare_eq_zero (ε t : ℝ) :
    ∫ x in boxIcc (0 : Fin 2 → ℝ) 1, convTestP ε t x = 0 := by
  let eL := EuclideanSpace.equiv (Fin 2) ℝ
  have hmp1 : MeasurePreserving (⇑eL.symm) volume volume := PiLp.volume_preserving_toLp (Fin 2)
  have hemb1 : MeasurableEmbedding (⇑eL.symm) := eL.symm.toHomeomorph.measurableEmbedding
  have hpre1 : (⇑eL.symm) ⁻¹' boxIcc (0 : Fin 2 → ℝ) 1 = Set.Icc (0 : Fin 2 → ℝ) 1 := by
    rw [boxIcc_eq_preimage]; ext y; simp [eL]
  rw [← hmp1.setIntegral_preimage_emb hemb1 (convTestP ε t) (boxIcc 0 1), hpre1]
  have hmp2 : MeasurePreserving (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ)
      volume volume := volume_preserving_finTwoArrow ℝ
  have hemb2 := (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ).measurableEmbedding
  have hpre2 : (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ) ⁻¹'
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) = Set.Icc (0 : Fin 2 → ℝ) 1 := by
    ext y; simp [Set.mem_Icc, Pi.le_def, Fin.forall_fin_two]
  let g : ℝ × ℝ → ℝ := fun z ↦ 10 * (2 * z.1 - 1) * (2 * z.2 - 1) * (1 + t ^ 2) * (1 + ε)
  have hfun : (fun y : Fin 2 → ℝ ↦ convTestP ε t (eL.symm y)) =
      fun y ↦ g (MeasurableEquiv.finTwoArrow y) := by
    ext y; simp [convTestP, g, eL]
  rw [hfun, ← hpre2, hmp2.setIntegral_preimage_emb hemb2 g (Set.Icc 0 1 ×ˢ Set.Icc 0 1)]
  have hg_int : IntegrableOn g (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    (by fun_prop : Continuous g).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  rw [Measure.volume_eq_prod ℝ ℝ] at hg_int ⊢
  rw [setIntegral_prod g hg_int]
  have hy_zero : ∫ y in Set.Icc (0 : ℝ) 1, (2 * y - 1) = 0 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun z : ℝ ↦ z ^ 2 - z)
        (fun y _ ↦ ((hasDerivAt_pow 2 y).sub (hasDerivAt_id y)).congr_deriv (by ring))
        ((by fun_prop : Continuous (fun y : ℝ ↦ 2 * y - 1)).intervalIntegrable 0 1)]
    norm_num
  refine setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦ ?_
  rw [show (fun y : ℝ ↦ g (x, y)) =
      fun y ↦ (10 * (2 * x - 1) * (1 + t ^ 2) * (1 + ε)) * (2 * y - 1) from
      funext fun y ↦ by dsimp [g]; ring, integral_const_mul, hy_zero, mul_zero]

/-- Initial velocity `u_ε^0` for the Section 5.2 stability test (`MHD_submit.tex`, line 1000). -/
def stabTestU0 (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (x 0 ^ 2 * (x 0 - 1) ^ 2 * x 1 * (x 1 - 1) * (2 * x 1 - 1) * (1 + ε)) •
      EuclideanSpace.single 0 1 -
    (x 1 ^ 2 * (x 1 - 1) ^ 2 * x 0 * (x 0 - 1) * (2 * x 0 - 1) * (1 + ε)) •
      EuclideanSpace.single 1 1

@[simp] theorem stabTestU0_apply_zero (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    stabTestU0 ε x 0 =
      x 0 ^ 2 * (x 0 - 1) ^ 2 * x 1 * (x 1 - 1) * (2 * x 1 - 1) * (1 + ε) := by
  simp [stabTestU0]

@[simp] theorem stabTestU0_apply_one (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    stabTestU0 ε x 1 =
      -(x 1 ^ 2 * (x 1 - 1) ^ 2 * x 0 * (x 0 - 1) * (2 * x 0 - 1) * (1 + ε)) := by
  simp [stabTestU0]

/-- Initial pressure `p_ε^0 = 0` for the Section 5.2 stability test
(`MHD_submit.tex`, line 1001). -/
def stabTestP0 (_ : ℝ) (_ : EuclideanSpace ℝ (Fin 2)) : ℝ := 0

@[simp] theorem stabTestP0_apply (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    stabTestP0 ε x = 0 := by rfl

/-- Initial magnetic field `B_ε^0(x, y) = (sin(π x) cos(π y)(1 + ε), -sin(π y) cos(π x))` for
the Section 5.2 stability test (`MHD_submit.tex`, line 1002). -/
def stabTestB0 (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (Real.sin (Real.pi * x 0) * Real.cos (Real.pi * x 1) * (1 + ε)) • EuclideanSpace.single 0 1 -
    (Real.sin (Real.pi * x 1) * Real.cos (Real.pi * x 0)) • EuclideanSpace.single 1 1

@[simp] theorem stabTestB0_apply_zero (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    stabTestB0 ε x 0 = Real.sin (Real.pi * x 0) * Real.cos (Real.pi * x 1) * (1 + ε) := by
  simp [stabTestB0]

@[simp] theorem stabTestB0_apply_one (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    stabTestB0 ε x 1 = -(Real.sin (Real.pi * x 1) * Real.cos (Real.pi * x 0)) := by
  simp [stabTestB0]

theorem isClassicalDivergenceFreeOn_stabTestU0 (ε : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    IsClassicalDivergenceFreeOn Ω (stabTestU0 ε) := by
  let φ : ℝ → ℝ := fun z ↦ z ^ 2 * (z - 1) ^ 2
  let φ' : ℝ → ℝ := fun z ↦ 2 * z * (z - 1) * (2 * z - 1)
  let ψ : ℝ → ℝ := fun z ↦ z * (z - 1) * (2 * z - 1) * (1 + ε)
  have hφ : ∀ z, HasDerivAt φ (φ' z) z := fun z ↦
    ((hasDerivAt_pow 2 z).mul ((hasDerivAt_id z |>.sub_const 1).pow 2)).congr_deriv
      (by dsimp [φ']; ring)
  have hψ : ∀ z, HasDerivAt ψ ((6 * z ^ 2 - 6 * z + 1) * (1 + ε)) z := fun z ↦ by
    have heqψ : ψ = fun y ↦ (2 * y ^ 3 - 3 * y ^ 2 + y) * (1 + ε) :=
      funext fun y ↦ by dsimp [ψ]; ring
    rw [heqψ]
    exact (((((hasDerivAt_pow 3 z).const_mul 2).sub ((hasDerivAt_pow 2 z).const_mul 3)).add
      (hasDerivAt_id z)).mul_const (1 + ε)).congr_deriv (by ring)
  have heq : stabTestU0 ε = fun y ↦ (φ (y 0) * ψ (y 1)) • EuclideanSpace.single (0 : Fin 2) 1 +
      (-(φ (y 1) * ψ (y 0))) • EuclideanSpace.single (1 : Fin 2) 1 := by
    ext y; simp [stabTestU0, φ, ψ, sub_eq_add_neg]; ring
  have hd0 : ∀ x, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ φ (y 0) * ψ (y 1)) _ x :=
    fun x ↦ (hasFDerivAt_proj_comp (hφ (x 0))).mul (hasFDerivAt_proj_comp (hψ (x 1)))
  have hd1 : ∀ x, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ -(φ (y 1) * ψ (y 0))) _ x :=
    fun x ↦ ((hasFDerivAt_proj_comp (hφ (x 1))).mul (hasFDerivAt_proj_comp (hψ (x 0)))).neg
  have hd : ∀ x, HasFDerivAt (stabTestU0 ε) _ x := fun x ↦
    ((hd0 x).smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) |>.add
      ((hd1 x).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ congrFun heq y)
  refine ⟨fun x _ ↦ (hd x).differentiableAt.differentiableWithinAt, fun x _ ↦ ?_⟩
  rw [heq, pointwiseDiv_fin2_basis (hd0 x) (hd1 x)]
  simp [PiLp.proj_apply, φ', ψ]; ring

theorem stabTestU0_eq_zero_on_frontier_unitSquare (ε : ℝ) :
    ∀ x ∈ frontier (boxIcc (0 : Fin 2 → ℝ) 1), stabTestU0 ε x = 0 := by
  intro x hx
  rcases mem_frontier_boxIcc_iff.mp hx with ⟨_, i, hi⟩
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> rcases hi with h | h <;>
    simp only [Pi.zero_apply, Pi.one_apply] at h <;>
    ext j <;> rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp [h]

theorem pointwiseDiv_stabTestB0 (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    pointwiseDiv (stabTestB0 ε) x =
      ε * Real.pi * Real.cos (Real.pi * x 0) * Real.cos (Real.pi * x 1) := by
  let s := fun z ↦ Real.sin (Real.pi * z)
  let c := fun z ↦ Real.cos (Real.pi * z)
  have hs : ∀ z, HasDerivAt s (Real.pi * c z) z := fun z ↦
    ((Real.hasDerivAt_sin (Real.pi * z)).comp z ((hasDerivAt_id z).const_mul Real.pi)).congr_deriv
      (by dsimp [c]; ring)
  have hc : ∀ z, HasDerivAt c (-Real.pi * s z) z := fun z ↦
    ((Real.hasDerivAt_cos (Real.pi * z)).comp z ((hasDerivAt_id z).const_mul Real.pi)).congr_deriv
      (by dsimp [s]; ring)
  have heq : stabTestB0 ε = fun y ↦ (s (y 0) * c (y 1) * (1 + ε)) • EuclideanSpace.single 0 1 +
      (-(s (y 1) * c (y 0))) • EuclideanSpace.single 1 1 := by
    ext y; simp [stabTestB0, s, c, sub_eq_add_neg]
  have hd0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ s (y 0) * c (y 1) * (1 + ε)) _ x :=
    ((hasFDerivAt_proj_comp (hs (x 0))).mul (hasFDerivAt_proj_comp (hc (x 1)))).mul_const (1 + ε)
  have hd1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ -(s (y 1) * c (y 0))) _ x :=
    ((hasFDerivAt_proj_comp (hs (x 1))).mul (hasFDerivAt_proj_comp (hc (x 0)))).neg
  rw [heq, pointwiseDiv_fin2_basis hd0 hd1]
  simp [PiLp.proj_apply, c, s]; ring

theorem isClassicalDivergenceFreeOn_stabTestB0_zero (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    IsClassicalDivergenceFreeOn Ω (stabTestB0 0) := by
  let p0 := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p1 := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hdiff : Differentiable ℝ (stabTestB0 0) := by
    change Differentiable ℝ fun x ↦
      (Real.sin (Real.pi * p0 x) * Real.cos (Real.pi * p1 x) * (1 + (0 : ℝ))) •
        EuclideanSpace.single 0 1 -
      (Real.sin (Real.pi * p1 x) * Real.cos (Real.pi * p0 x)) • EuclideanSpace.single 1 1
    fun_prop
  refine ⟨hdiff.differentiableOn, fun x _ ↦ by rw [pointwiseDiv_stabTestB0 0 x]; simp⟩

end AnalyticalTestSolutions

end Papers.arxiv_2209_02853

end
