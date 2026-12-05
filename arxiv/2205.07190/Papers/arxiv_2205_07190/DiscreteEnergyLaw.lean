module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lingyue Shen, Ping Lin, Zhiliang Xu, Shixin Xu, "Thermodynamically Consistent Diffuse Interface
Model for Cell Adhesion and Aggregation", arXiv:2205.07190, https://arxiv.org/abs/2205.07190v1.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2205_07190.DiscreteLemmas

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Time-Discrete Energy Stability Law (Section 3.1, Theorem 3.1)

Formalizes Section 3.1 of `arXiv:2205.07190` (`\eqref{sys_nd_dis}`–`\eqref{bd_nd_dis}`,
Theorem `\label{energyTh_dis}`, lines 620–745) under standard Lean axioms:
* Discrete energy functionals (`discreteKineticEnergy`, `discreteCellEnergy`, `discreteWallEnergy`,
  `discreteTotalEnergy`), `discreteBoundaryChemicalPotential`, `discreteDissipation`, and
  `discreteDissipation_nonneg`.
* Time-discrete midpoint scheme `IsDiscreteMidpointStep`, intermediate pairing identities
  `discreteKineticPairing_eq` (`\eqref{kenetic_dis}`), `discreteChemicalPotentialPairing_eq`
  (`\eqref{mu_dis}`), `discretePhaseFieldPairing_eq` (`\eqref{phit_dis}`), and
  `discreteMultiplierPairing_eq` (`\eqref{lamda_dis}`).
* Theorem 3.1 (`\label{energyTh_dis}`, `\eqref{energye3_dis}`): `discreteTotalEnergy_sub_eq`,
  `discreteTotalEnergy_le`, non-vacuity `isDiscreteMidpointStep_quiescent_witness`, and
  nonlinearity counterexample `surfaceAreaFunctional_midpoint_ne`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped BigOperators ContDiff InnerProductSpace Topology

namespace Papers.arxiv_2205_07190

/-! ### Discrete Energy Functionals, Boundary Potential, and Dissipation -/

section DiscreteEnergyDefs

variable {d N : ℕ}

/-- Vector-valued midpoint average $\frac{1}{2}(\mathbf{u}^{n+1} + \mathbf{u}^n)$. -/
@[expose] def midpointVecFn {E : Type*} [AddCommGroup E] [Module ℝ E]
    (u₁ u₀ : E → E) (x : E) : E := (1 / 2 : ℝ) • (u₁ x + u₀ x)

theorem midpointVecFn_def {E : Type*} [AddCommGroup E] [Module ℝ E] (u₁ u₀ : E → E) :
    midpointVecFn u₁ u₀ = fun x ↦ (1 / 2 : ℝ) • (u₁ x + u₀ x) := rfl

@[simp, grind =] theorem midpointVecFn_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (u₁ u₀ : E → E) (x : E) : midpointVecFn u₁ u₀ x = (1 / 2 : ℝ) • (u₁ x + u₀ x) := rfl

theorem contDiff_midpointVecFn {k : WithTop ℕ∞}
    {u₁ u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h₁ : ContDiff ℝ k u₁) (h₀ : ContDiff ℝ k u₀) : ContDiff ℝ k (midpointVecFn u₁ u₀) :=
  (contDiff_const (c := (1 / 2 : ℝ))).smul (h₁.add h₀)

/-- Discrete kinetic energy $\mathcal{E}_{kin}^n = \frac{1}{2}\int_\Omega \|\mathbf{u}^n\|^2$. -/
@[expose] def discreteKineticEnergy (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * ∫ x in Ω, ‖u x‖ ^ 2

theorem discreteKineticEnergy_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    discreteKineticEnergy Ω u = (1 / 2 : ℝ) * ∫ x in Ω, ‖u x‖ ^ 2 := rfl

/-- Discrete cell bending, surface-area, and cell–cell interaction energy. -/
@[expose] def discreteCellEnergy (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (Re ε κ_B M_s α q₁ q₂ : ℝ) (S₀ : Fin N → ℝ)
    (φ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (κ_B / (2 * Re * ε)) * ∑ i : Fin N, (∫ x in Ω, phaseCurvature ε (φ i) x ^ 2) +
    M_s * ∑ i : Fin N, (surfaceAreaFunctional Ω ε (φ i) - S₀ i) ^ 2 / (2 * Re * S₀ i) +
    (α / Re) * (∫ x in Ω, multiInteraction q₁ q₂ (fun i ↦ φ i x))

theorem discreteCellEnergy_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (Re ε κ_B M_s α q₁ q₂ : ℝ) (S₀ : Fin N → ℝ)
    (φ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) :
    discreteCellEnergy Ω Re ε κ_B M_s α q₁ q₂ S₀ φ =
      (κ_B / (2 * Re * ε)) * ∑ i : Fin N, (∫ x in Ω, phaseCurvature ε (φ i) x ^ 2) +
        M_s * ∑ i : Fin N, (surfaceAreaFunctional Ω ε (φ i) - S₀ i) ^ 2 / (2 * Re * S₀ i) +
        (α / Re) * (∫ x in Ω, multiInteraction q₁ q₂ (fun i ↦ φ i x)) := rfl

/-- Discrete cell–wall adhesion energy $\mathcal{E}_w^n$. -/
@[expose] def discreteWallEnergy (Ω : Set (EuclideanSpace ℝ (Fin d))) (Re α qw₁ qw₂ : ℝ)
    (φw : EuclideanSpace ℝ (Fin d) → ℝ) (φ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (α / Re) * ∑ i : Fin N, ∫ x in Ω, pairInteraction qw₁ qw₂ (φ i x) (φw x)

theorem discreteWallEnergy_def (Ω : Set (EuclideanSpace ℝ (Fin d))) (Re α qw₁ qw₂ : ℝ)
    (φw : EuclideanSpace ℝ (Fin d) → ℝ) (φ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) :
    discreteWallEnergy Ω Re α qw₁ qw₂ φw φ =
      (α / Re) * ∑ i : Fin N, ∫ x in Ω, pairInteraction qw₁ qw₂ (φ i x) (φw x) := rfl

/-- Discrete total free energy $\mathcal{E}_{total}^n$. -/
@[expose] def discreteTotalEnergy (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (Re ε κ_B M_s α q₁ q₂ qw₁ qw₂ : ℝ) (S₀ : Fin N → ℝ) (φw : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (φ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  discreteKineticEnergy Ω u + discreteCellEnergy Ω Re ε κ_B M_s α q₁ q₂ S₀ φ +
    discreteWallEnergy Ω Re α qw₁ qw₂ φw φ

theorem discreteTotalEnergy_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (Re ε κ_B M_s α q₁ q₂ qw₁ qw₂ : ℝ) (S₀ : Fin N → ℝ) (φw : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (φ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) :
    discreteTotalEnergy Ω Re ε κ_B M_s α q₁ q₂ qw₁ qw₂ S₀ φw u φ =
      discreteKineticEnergy Ω u + discreteCellEnergy Ω Re ε κ_B M_s α q₁ q₂ S₀ φ +
        discreteWallEnergy Ω Re α qw₁ qw₂ φw φ := rfl

/-- Mixed $C^0$ finite element discrete boundary chemical potential $L_{i,h}^{n+1/2}$. -/
@[expose] def weakBoundaryChemicalPotential
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ε κ_B M_s : ℝ) (S₀ : Fin N → ℝ) (φ₁ φ₀ f₁ f₀ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  κ_B * normalDeriv ρ (midpointFn (f₁ i) (f₀ i)) x +
    M_s * ε * (((surfaceAreaFunctional Ω ε (φ₁ i) + surfaceAreaFunctional Ω ε (φ₀ i)) / 2 -
      S₀ i) / S₀ i) * normalDeriv ρ (midpointFn (φ₁ i) (φ₀ i)) x

/-- Discrete boundary chemical potential $L_i^{n+1/2}$ (Eq. `\eqref{bd_nd_dis}`). -/
@[expose] def discreteBoundaryChemicalPotential
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ε κ_B M_s : ℝ) (S₀ : Fin N → ℝ) (φ₁ φ₀ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  weakBoundaryChemicalPotential Ω ρ ε κ_B M_s S₀ φ₁ φ₀
    (fun j ↦ phaseCurvature ε (φ₁ j)) (fun j ↦ phaseCurvature ε (φ₀ j)) i x

theorem discreteBoundaryChemicalPotential_def
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ε κ_B M_s : ℝ) (S₀ : Fin N → ℝ) (φ₁ φ₀ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) :
    discreteBoundaryChemicalPotential Ω ρ ε κ_B M_s S₀ φ₁ φ₀ = fun i x ↦
      κ_B * normalDeriv ρ (midpointFn (phaseCurvature ε (φ₁ i)) (phaseCurvature ε (φ₀ i))) x +
        M_s * ε * (((surfaceAreaFunctional Ω ε (φ₁ i) + surfaceAreaFunctional Ω ε (φ₀ i)) / 2 -
          S₀ i) / S₀ i) * normalDeriv ρ (midpointFn (φ₁ i) (φ₀ i)) x := rfl

@[simp, grind =] theorem discreteBoundaryChemicalPotential_apply
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ε κ_B M_s : ℝ) (S₀ : Fin N → ℝ) (φ₁ φ₀ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) :
    discreteBoundaryChemicalPotential Ω ρ ε κ_B M_s S₀ φ₁ φ₀ i x =
      κ_B * normalDeriv ρ (midpointFn (phaseCurvature ε (φ₁ i)) (phaseCurvature ε (φ₀ i))) x +
        M_s * ε * (((surfaceAreaFunctional Ω ε (φ₁ i) + surfaceAreaFunctional Ω ε (φ₀ i)) / 2 -
          S₀ i) / S₀ i) * normalDeriv ρ (midpointFn (φ₁ i) (φ₀ i)) x := rfl

/-- Total discrete free energy in the mixed $C^0$ finite element scheme. -/
@[expose] def weakTotalEnergy (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (Re ε κ_B M_s α q₁ q₂ qw₁ qw₂ : ℝ) (S₀ : Fin N → ℝ) (φw : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (φ f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  discreteKineticEnergy Ω u + (κ_B / (2 * Re * ε)) * ∑ i : Fin N, (∫ x in Ω, f i x ^ 2) +
    M_s * ∑ i : Fin N, (surfaceAreaFunctional Ω ε (φ i) - S₀ i) ^ 2 / (2 * Re * S₀ i) +
    (α / Re) * (∫ x in Ω, multiInteraction q₁ q₂ (fun i ↦ φ i x)) +
    discreteWallEnergy Ω Re α qw₁ qw₂ φw φ

theorem weakTotalEnergy_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (Re ε κ_B M_s α q₁ q₂ qw₁ qw₂ : ℝ) (S₀ : Fin N → ℝ) (φw : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (φ f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) :
    weakTotalEnergy Ω Re ε κ_B M_s α q₁ q₂ qw₁ qw₂ S₀ φw u φ f =
      discreteKineticEnergy Ω u + (κ_B / (2 * Re * ε)) * ∑ i : Fin N, (∫ x in Ω, f i x ^ 2) +
        M_s * ∑ i : Fin N, (surfaceAreaFunctional Ω ε (φ i) - S₀ i) ^ 2 / (2 * Re * S₀ i) +
        (α / Re) * (∫ x in Ω, multiInteraction q₁ q₂ (fun i ↦ φ i x)) +
        discreteWallEnergy Ω Re α qw₁ qw₂ φw φ := rfl

/-- Per-step discrete dissipation in the $C^0$ finite element scheme. -/
@[expose] def weakDissipation
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (Δt Re ε κ_B M M_s ξ κ l_s : ℝ) (S₀ : Fin N → ℝ) (η₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u₁ u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (φ₁ φ₀ f₁ f₀ μ_mid lam_mid : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (Δt / Re) *
    (2 * (∫ x in Ω, η₀ x *
        matContract (symmGradMat (midpointVecFn u₁ u₀) x) (symmGradMat (midpointVecFn u₁ u₀) x)) +
      M * ∑ i : Fin N, (∫ x in Ω, ‖gradient (μ_mid i) x‖ ^ 2) +
      ξ * ∑ i : Fin N, (∫ x in Ω, ε ^ 2 * (φ₀ i x) ^ 2 * ‖gradient (lam_mid i) x‖ ^ 2) +
      κ⁻¹ * ∑ i : Fin N, (∫ x,
        weakBoundaryChemicalPotential Ω ρ ε κ_B M_s S₀ φ₁ φ₀ f₁ f₀ i x ^ 2
        ∂(TauCeti.PDE.surfaceMeasure Ω)) +
      l_s⁻¹ * (∫ x, ‖tangentialPart ρ (midpointVecFn u₁ u₀) x‖ ^ 2
        ∂(TauCeti.PDE.surfaceMeasure Ω)))

theorem weakDissipation_def
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (Δt Re ε κ_B M M_s ξ κ l_s : ℝ) (S₀ : Fin N → ℝ) (η₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u₁ u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (φ₁ φ₀ f₁ f₀ μ_mid lam_mid : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) :
    weakDissipation Ω ρ Δt Re ε κ_B M M_s ξ κ l_s S₀ η₀ u₁ u₀ φ₁ φ₀ f₁ f₀ μ_mid lam_mid =
      (Δt / Re) *
        (2 * (∫ x in Ω, η₀ x *
            matContract (symmGradMat (midpointVecFn u₁ u₀) x)
              (symmGradMat (midpointVecFn u₁ u₀) x)) +
          M * ∑ i : Fin N, (∫ x in Ω, ‖gradient (μ_mid i) x‖ ^ 2) +
          ξ * ∑ i : Fin N, (∫ x in Ω, ε ^ 2 * (φ₀ i x) ^ 2 * ‖gradient (lam_mid i) x‖ ^ 2) +
          κ⁻¹ * ∑ i : Fin N, (∫ x,
            weakBoundaryChemicalPotential Ω ρ ε κ_B M_s S₀ φ₁ φ₀ f₁ f₀ i x ^ 2
            ∂(TauCeti.PDE.surfaceMeasure Ω)) +
          l_s⁻¹ * (∫ x, ‖tangentialPart ρ (midpointVecFn u₁ u₀) x‖ ^ 2
            ∂(TauCeti.PDE.surfaceMeasure Ω))) := rfl

/-- Total per-step discrete energy dissipation $\mathcal{D}_{dis} \ge 0$ in Theorem 3.1. -/
@[expose] def discreteDissipation
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (Δt Re ε κ_B M M_s ξ κ l_s : ℝ) (S₀ : Fin N → ℝ) (η₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u₁ u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (φ₁ φ₀ μ_mid lam_mid : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  weakDissipation Ω ρ Δt Re ε κ_B M M_s ξ κ l_s S₀ η₀ u₁ u₀ φ₁ φ₀
    (fun i ↦ phaseCurvature ε (φ₁ i)) (fun i ↦ phaseCurvature ε (φ₀ i)) μ_mid lam_mid

theorem discreteDissipation_def
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (Δt Re ε κ_B M M_s ξ κ l_s : ℝ) (S₀ : Fin N → ℝ) (η₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u₁ u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (φ₁ φ₀ μ_mid lam_mid : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) :
    discreteDissipation Ω ρ Δt Re ε κ_B M M_s ξ κ l_s S₀ η₀ u₁ u₀ φ₁ φ₀ μ_mid lam_mid =
      (Δt / Re) *
        (2 * (∫ x in Ω, η₀ x *
            matContract (symmGradMat (midpointVecFn u₁ u₀) x)
              (symmGradMat (midpointVecFn u₁ u₀) x)) +
          M * ∑ i : Fin N, (∫ x in Ω, ‖gradient (μ_mid i) x‖ ^ 2) +
          ξ * ∑ i : Fin N, (∫ x in Ω, ε ^ 2 * (φ₀ i x) ^ 2 * ‖gradient (lam_mid i) x‖ ^ 2) +
          κ⁻¹ * ∑ i : Fin N, (∫ x,
            discreteBoundaryChemicalPotential Ω ρ ε κ_B M_s S₀ φ₁ φ₀ i x ^ 2
            ∂(TauCeti.PDE.surfaceMeasure Ω)) +
          l_s⁻¹ * (∫ x, ‖tangentialPart ρ (midpointVecFn u₁ u₀) x‖ ^ 2
            ∂(TauCeti.PDE.surfaceMeasure Ω))) := rfl

/-- Nonnegativity of `discreteDissipation` under physical parameter signs. -/
theorem discreteDissipation_nonneg
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} {Δt Re ε κ_B M M_s ξ κ l_s : ℝ} {S₀ : Fin N → ℝ}
    {η₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {u₁ u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {φ₁ φ₀ μ_mid lam_mid : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hΔt : 0 ≤ Δt) (hRe : 0 < Re) (hM : 0 ≤ M) (hξ : 0 ≤ ξ)
    (hκ : 0 < κ) (hls : 0 < l_s) (hη : ∀ x ∈ Ω, 0 ≤ η₀ x) :
    0 ≤ discreteDissipation Ω ρ Δt Re ε κ_B M M_s ξ κ l_s S₀ η₀ u₁ u₀ φ₁ φ₀ μ_mid lam_mid := by
  rw [discreteDissipation_def]
  refine mul_nonneg (div_nonneg hΔt hRe.le)
    (add_nonneg (add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_) ?_)
  · exact mul_nonneg (by norm_num) (setIntegral_nonneg hΩ.isOpen.measurableSet fun x hx ↦
      mul_nonneg (hη x hx) (matContract_self_nonneg _))
  · exact mul_nonneg hM (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
  · exact mul_nonneg hξ (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ by positivity)
  · exact mul_nonneg (inv_nonneg.mpr hκ.le)
      (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
  · exact mul_nonneg (inv_nonneg.mpr hls.le) (integral_nonneg fun _ ↦ sq_nonneg _)

end DiscreteEnergyDefs

/-! ### Shared Analytic and Weak-Pairing Helpers -/

section Helpers

private abbrev ESp (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev σ {d : ℕ} := @TauCeti.PDE.surfaceMeasure d

private lemma cont_grad {d : ℕ} {w : ESp d → ℝ} (hw : ContDiff ℝ 1 w) : Continuous (gradient w) :=
  (InnerProductSpace.toDual ℝ (ESp d)).symm.continuous.comp (hw.continuous_fderiv (by simp))

private lemma iOn_c {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f) : IntegrableOn f Ω :=
  (hf.continuousOn.integrableOn_compact hΩ.isCompact_closure).mono_set subset_closure

private lemma setInt_add {d : ℕ} {Ω : Set (ESp d)} {f g : ESp d → ℝ}
    (hf : IntegrableOn f Ω) (hg : IntegrableOn g Ω) :
    (∫ x in Ω, (f x + g x)) = (∫ x in Ω, f x) + (∫ x in Ω, g x) :=
  integral_add hf hg

private lemma iOn_add {d : ℕ} {Ω : Set (ESp d)} {f g : ESp d → ℝ}
    (hf : IntegrableOn f Ω) (hg : IntegrableOn g Ω) :
    IntegrableOn (fun x ↦ f x + g x) Ω := hf.add hg

private lemma iSurf_c {d : ℕ} (hd : 2 ≤ d) {Ω : Set (ESp d)}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) {f : ESp d → ℝ} (hf : Continuous f) :
    Integrable f (σ Ω) := by
  have _ := TauCeti.PDE.isFiniteMeasure_surfaceMeasure hd hΩ
  obtain ⟨C, hC⟩ := (hΩ.isCompact_closure.of_isClosed_subset isClosed_frontier
    frontier_subset_closure).exists_bound_of_continuousOn hf.continuousOn
  refine Integrable.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [TauCeti.PDE.ae_surfaceMeasure_frontier Ω] with x hx using hC x hx

private lemma iOn_fin {d : ℕ} {Ω : Set (ESp d)} (hΩ : MeasurableSet Ω) :
    ∀ {N : ℕ} {f : Fin N → ESp d → ℝ}, (∀ i, IntegrableOn (f i) Ω) →
      IntegrableOn (fun x ↦ ∑ i, f i x) Ω
  | 0, _, _ => by simp
  | _ + 1, f, hf => ((iOn_fin hΩ fun i ↦ hf i.castSucc).add (hf (Fin.last _))).congr_fun
      (fun x _ ↦ (Fin.sum_univ_castSucc fun i ↦ f i x).symm) hΩ

private lemma sum_int_fin {d : ℕ} {Ω : Set (ESp d)} (hΩ : MeasurableSet Ω) :
    ∀ {N : ℕ} {f : Fin N → ESp d → ℝ}, (∀ i, IntegrableOn (f i) Ω) →
      (∑ i, ∫ x in Ω, f i x) = ∫ x in Ω, ∑ i, f i x
  | 0, _, _ => by simp
  | _ + 1, f, hf => by
    rw [Fin.sum_univ_castSucc, sum_int_fin hΩ fun i ↦ hf i.castSucc,
      ← integral_add (iOn_fin hΩ fun i ↦ hf i.castSucc) (hf (Fin.last _))]
    exact setIntegral_congr_fun hΩ fun x _ ↦ (Fin.sum_univ_castSucc fun i ↦ f i x).symm

private lemma iSurf_fin {d : ℕ} {Ω : Set (ESp d)} : ∀ {N : ℕ} {f : Fin N → ESp d → ℝ},
    (∀ i, Integrable (f i) (σ Ω)) → Integrable (fun x ↦ ∑ i, f i x) (σ Ω)
  | 0, _, _ => by simp
  | _ + 1, f, hf => ((iSurf_fin fun i ↦ hf i.castSucc).add (hf (Fin.last _))).congr
      (Eventually.of_forall fun x ↦ (Fin.sum_univ_castSucc fun i ↦ f i x).symm)

private lemma sum_surf_fin {d : ℕ} {Ω : Set (ESp d)} : ∀ {N : ℕ} {f : Fin N → ESp d → ℝ},
    (∀ i, Integrable (f i) (σ Ω)) → (∑ i, ∫ x, f i x ∂(σ Ω)) = ∫ x, ∑ i, f i x ∂(σ Ω)
  | 0, _, _ => by simp
  | _ + 1, f, hf => by
    rw [Fin.sum_univ_castSucc, sum_surf_fin fun i ↦ hf i.castSucc,
      ← integral_add (iSurf_fin fun i ↦ hf i.castSucc) (hf (Fin.last _))]
    exact integral_congr_ae
      (Eventually.of_forall fun x ↦ (Fin.sum_univ_castSucc fun i ↦ f i x).symm)

private lemma cont_surfGrad {d : ℕ} {ρ φ : ESp d → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hφ : ContDiff ℝ 1 φ) : Continuous (surfaceGradient ρ φ) := by
  have hout : Continuous (outwardNormal ρ) := (cont_grad (hρ.of_le (by simp))).neg
  rw [show surfaceGradient ρ φ = fun x ↦ gradient φ x - ⟪gradient φ x, outwardNormal ρ x⟫_ℝ •
      outwardNormal ρ x from funext fun x ↦ by rw [surfaceGradient_def, normalDeriv_def]]
  exact (cont_grad hφ).sub ((Continuous.inner (𝕜 := ℝ) (cont_grad hφ) hout).smul hout)

private lemma cont_tensionContract {d : ℕ} (ε : ℝ) {lam φ : ESp d → ℝ} {u : ESp d → ESp d}
    (hlam : ContDiff ℝ 1 lam) (hφ : ContDiff ℝ 2 φ) (hu : ContDiff ℝ 1 u) :
    Continuous (fun x ↦ matContract
      (lam x • (surfaceDelta ε φ x • surfaceProj (gradient φ x))) (gradMat u x)) := by
  simp_rw [matContract_def]
  refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ ?_
  have hvi : ContDiff ℝ 1 (fun y ↦ u y i) :=
    (EuclideanSpace.proj i : ESp d →L[ℝ] ℝ).contDiff.comp hu
  exact (contDiff_surfaceTensionTensor_entry ε hlam hφ i j).continuous.mul
    ((hvi.continuous_fderiv (by simp)).clm_apply continuous_const)

/-- Continuity of the mixed discrete boundary chemical potential $L_{i,h}^{n+1/2}$. -/
lemma cont_weakL {d N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (ε κ_B M_s : ℝ) (S₀ : Fin N → ℝ)
    {φ₁ φ₀ f₁ f₀ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ1 : ∀ i, ContDiff ℝ 1 (φ₁ i)) (hφ0 : ∀ i, ContDiff ℝ 1 (φ₀ i))
    (hf1 : ∀ i, ContDiff ℝ 1 (f₁ i)) (hf0 : ∀ i, ContDiff ℝ 1 (f₀ i)) (i : Fin N) :
    Continuous (weakBoundaryChemicalPotential Ω ρ ε κ_B M_s S₀ φ₁ φ₀ f₁ f₀ i) := by
  have hout : Continuous (outwardNormal ρ) := (cont_grad (hρ.of_le (by simp))).neg
  have hg1 := (cont_grad (contDiff_midpointFn (hf1 i) (hf0 i))).inner (𝕜 := ℝ) hout
  have hg2 := (cont_grad (contDiff_midpointFn (hφ1 i) (hφ0 i))).inner (𝕜 := ℝ) hout
  exact (continuous_const.mul hg1).add (continuous_const.mul hg2)

private lemma matContract_stress_split {d N : ℕ} {Ω : Set (ESp d)}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) {ε : ℝ} {η₀ : ESp d → ℝ} {u_mid : ESp d → ESp d}
    {φ₀ lam_mid : Fin N → ESp d → ℝ} (hη₀ : ContDiff ℝ 1 η₀) (hu_mid2 : ContDiff ℝ 2 u_mid)
    (hφ₀ : ∀ k, ContDiff ℝ 2 (φ₀ k)) (hlam : ∀ k, ContDiff ℝ 1 (lam_mid k)) :
    (∫ x in Ω, matContract ((2 * η₀ x) • symmGradMat u_mid x +
        ∑ i : Fin N, lam_mid i x • (surfaceDelta ε (φ₀ i) x • surfaceProj (gradient (φ₀ i) x)))
        (gradMat u_mid x)) =
      (∫ x in Ω, matContract ((2 * η₀ x) • symmGradMat u_mid x) (gradMat u_mid x)) +
      ∑ i : Fin N, ∫ x in Ω, matContract
        (lam_mid i x • (surfaceDelta ε (φ₀ i) x • surfaceProj (gradient (φ₀ i) x)))
        (gradMat u_mid x) := by
  have hdd : Continuous (fun x ↦ matContract (symmGradMat u_mid x) (symmGradMat u_mid x)) := by
    simp_rw [matContract_def]
    exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      (contDiff_symmGradMat_entry hu_mid2 i j).continuous.mul
        (contDiff_symmGradMat_entry hu_mid2 i j).continuous
  have hv : IntegrableOn (fun x ↦ matContract ((2 * η₀ x) • symmGradMat u_mid x)
      (gradMat u_mid x)) Ω :=
    IntegrableOn.congr_fun ((iOn_c hΩ (hη₀.continuous.mul hdd)).const_mul 2)
      (fun x _ ↦ by
        dsimp only [Pi.mul_apply]; rw [matContract_viscous_gradMat (η₀ x) u_mid x]; ring)
      hΩ.isOpen.measurableSet
  have hsi : ∀ k : Fin N, IntegrableOn (fun x ↦ matContract
      (lam_mid k x • (surfaceDelta ε (φ₀ k) x • surfaceProj (gradient (φ₀ k) x)))
      (gradMat u_mid x)) Ω := fun k ↦
    iOn_c hΩ (cont_tensionContract ε (hlam k) (hφ₀ k) (hu_mid2.of_le (by norm_num)))
  rw [setIntegral_congr_fun hΩ.isOpen.measurableSet
      (g := fun x ↦ matContract ((2 * η₀ x) • symmGradMat u_mid x) (gradMat u_mid x) +
        ∑ i : Fin N, matContract
          (lam_mid i x • (surfaceDelta ε (φ₀ i) x • surfaceProj (gradient (φ₀ i) x)))
          (gradMat u_mid x))
      (fun x _ ↦ by
        simp only [matContract_def, Matrix.add_apply, Matrix.sum_apply, add_mul,
          Finset.sum_add_distrib, Finset.sum_mul]
        congr 1
        calc ∑ j : Fin d, ∑ k : Fin d, ∑ i : Fin N,
              (lam_mid i x • surfaceDelta ε (φ₀ i) x •
                surfaceProj (gradient (φ₀ i) x)) j k * gradMat u_mid x j k
            = ∑ j : Fin d, ∑ i : Fin N, ∑ k : Fin d,
              (lam_mid i x • surfaceDelta ε (φ₀ i) x •
                surfaceProj (gradient (φ₀ i) x)) j k * gradMat u_mid x j k :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ i : Fin N, ∑ j : Fin d, ∑ k : Fin d,
              (lam_mid i x • surfaceDelta ε (φ₀ i) x •
                surfaceProj (gradient (φ₀ i) x)) j k * gradMat u_mid x j k :=
              Finset.sum_comm),
    setInt_add hv (iOn_fin hΩ.isOpen.measurableSet hsi), ← sum_int_fin hΩ.isOpen.measurableSet hsi]

/-- Boundary phase-relaxation pairing identity under $\kappa\dot{\phi}_i^{n+1/2} = -L_i$. -/
lemma boundary_relax_sum_eq {d N : ℕ} (hd : 2 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ_cd : ContDiff ℝ ∞ ρ)
    {Δt Re κ : ℝ} (hΔt : Δt ≠ 0) (hκ : κ ≠ 0)
    {u_mid : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hu_mid : ContDiff ℝ 1 u_mid)
    {L φ₁ φ₀ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} (hL_cont : ∀ i, Continuous (L i))
    (hφ_cd : ∀ i, ContDiff ℝ 1 (φ₁ i) ∧ ContDiff ℝ 1 (φ₀ i))
    (hbc : ∀ i : Fin N, ∀ x ∈ frontier Ω, κ * ((φ₁ i x - φ₀ i x) / Δt +
        ⟪u_mid x, surfaceGradient ρ (midpointFn (φ₁ i) (φ₀ i)) x⟫_ℝ) = -L i x) :
    (1 / Re) * ∑ i : Fin N, ∫ x, L i x * (φ₁ i x - φ₀ i x) ∂(TauCeti.PDE.surfaceMeasure Ω) +
      (Δt / Re) * ∑ i : Fin N, ∫ x, L i x *
        ⟪u_mid x, surfaceGradient ρ (midpointFn (φ₁ i) (φ₀ i)) x⟫_ℝ
        ∂(TauCeti.PDE.surfaceMeasure Ω) =
    -((Δt / Re) * κ⁻¹ * ∑ i : Fin N, ∫ x, L i x ^ 2 ∂(TauCeti.PDE.surfaceMeasure Ω)) := by
  have hti : ∀ i : Fin N, (1 / Re) * (∫ x, L i x * (φ₁ i x - φ₀ i x) ∂(σ Ω)) +
      (Δt / Re) * (∫ x, L i x * ⟪u_mid x, surfaceGradient ρ (midpointFn (φ₁ i) (φ₀ i)) x⟫_ℝ
        ∂(σ Ω)) = -((Δt / Re) * κ⁻¹ * ∫ x, L i x ^ 2 ∂(σ Ω)) := fun i ↦ by
    have hi1 : Integrable (fun x ↦ (1 / Re) * (L i x * (φ₁ i x - φ₀ i x))) (σ Ω) :=
      (iSurf_c hd hΩ ((hL_cont i).mul ((hφ_cd i).1.continuous.sub
        (hφ_cd i).2.continuous))).const_mul _
    have hi2 : Integrable (fun x ↦ (Δt / Re) * (L i x *
        ⟪u_mid x, surfaceGradient ρ (midpointFn (φ₁ i) (φ₀ i)) x⟫_ℝ)) (σ Ω) :=
      (iSurf_c hd hΩ ((hL_cont i).mul (hu_mid.continuous.inner
        (cont_surfGrad hρ_cd (contDiff_midpointFn (hφ_cd i).1 (hφ_cd i).2))))).const_mul _
    have hae : (fun x ↦ (1 / Re) * (L i x * (φ₁ i x - φ₀ i x)) + (Δt / Re) * (L i x *
        ⟪u_mid x, surfaceGradient ρ (midpointFn (φ₁ i) (φ₀ i)) x⟫_ℝ)) =ᵐ[σ Ω]
        fun x ↦ (-((Δt / Re) * κ⁻¹)) * L i x ^ 2 := by
      filter_upwards [TauCeti.PDE.ae_surfaceMeasure_frontier Ω] with x hx
      have h1 := congrArg (fun z : ℝ ↦ κ⁻¹ * z) (hbc i x hx)
      simp only [← mul_assoc, inv_mul_cancel₀ hκ, one_mul, mul_neg] at h1
      have hdt : (φ₁ i x - φ₀ i x) +
          Δt * ⟪u_mid x, surfaceGradient ρ (midpointFn (φ₁ i) (φ₀ i)) x⟫_ℝ =
          Δt * (-(κ⁻¹ * L i x)) := by rw [← h1]; field_simp [hΔt]
      calc (1 / Re) * (L i x * (φ₁ i x - φ₀ i x)) + (Δt / Re) * (L i x *
            ⟪u_mid x, surfaceGradient ρ (midpointFn (φ₁ i) (φ₀ i)) x⟫_ℝ)
          = (1 / Re) * L i x * ((φ₁ i x - φ₀ i x) + Δt *
              ⟪u_mid x, surfaceGradient ρ (midpointFn (φ₁ i) (φ₀ i)) x⟫_ℝ) := by ring
        _ = (-((Δt / Re) * κ⁻¹)) * L i x ^ 2 := by rw [hdt]; ring
    rw [← integral_const_mul (1 / Re) (fun x ↦ L i x * (φ₁ i x - φ₀ i x)),
      ← integral_const_mul (Δt / Re) (fun x ↦ L i x *
        ⟪u_mid x, surfaceGradient ρ (midpointFn (φ₁ i) (φ₀ i)) x⟫_ℝ),
      ← integral_add hi1 hi2, integral_congr_ae hae, integral_const_mul]; ring
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ hti i

/-- Weak-form discrete kinetic energy pairing identity for the momentum step. -/
lemma kinetic_weak_pairing_eq {d N : ℕ} (hd : 2 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ Ω, 0 < ρ x) (hρ_zero : ∀ x ∈ frontier Ω, ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1) {Δt Re ε l_s : ℝ} (hΔt : Δt ≠ 0)
    {η₀ P_mid : EuclideanSpace ℝ (Fin d) → ℝ}
    {u₁ u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {φ₁ φ₀ μ_mid lam_mid L : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu₁ : ContDiff ℝ 1 u₁) (hu₀ : ContDiff ℝ 1 u₀) (hP : ContDiff ℝ 1 P_mid)
    (hL_cont : ∀ i, Continuous (L i)) (hφ_cd : ∀ i, ContDiff ℝ 1 (φ₁ i) ∧ ContDiff ℝ 1 (φ₀ i))
    (hdiv : ∀ x ∈ Ω, TauCeti.PDE.divVec (midpointVecFn u₁ u₀) x = 0)
    (hnopen : ∀ x ∈ frontier Ω, ⟪midpointVecFn u₁ u₀ x, outwardNormal ρ x⟫_ℝ = 0)
    (hslip : ∀ x ∈ frontier Ω, -l_s⁻¹ • tangentialPart ρ (midpointVecFn u₁ u₀) x =
      tangentialPart ρ (fun y ↦ matMulVec ((2 * η₀ y) • symmGradMat (midpointVecFn u₁ u₀) y +
          ∑ i : Fin N, lam_mid i y • (surfaceDelta ε (φ₀ i) y • surfaceProj (gradient (φ₀ i) y)))
        (outwardNormal ρ y)) x -
        ∑ i : Fin N, L i x • surfaceGradient ρ (midpointFn (φ₁ i) (φ₀ i)) x)
    (hmom_w : ∫ x in Ω, ⟪Δt⁻¹ • (u₁ x - u₀ x) +
        TauCeti.PDE.directionalConvection (midpointVecFn u₁ u₀) (midpointVecFn u₁ u₀) x +
        (1 / Re) • gradient P_mid x, midpointVecFn u₁ u₀ x⟫_ℝ =
      -(1 / Re) * (∫ x in Ω, matContract ((2 * η₀ x) • symmGradMat (midpointVecFn u₁ u₀) x)
          (gradMat (midpointVecFn u₁ u₀) x)) +
      (1 / Re) * ∑ i : Fin N, (∫ x in Ω,
          μ_mid i x * ⟪gradient (midpointFn (φ₁ i) (φ₀ i)) x, midpointVecFn u₁ u₀ x⟫_ℝ) -
      (1 / Re) * ∑ i : Fin N, (∫ x in Ω, matContract
          (lam_mid i x • (surfaceDelta ε (φ₀ i) x • surfaceProj (gradient (φ₀ i) x)))
          (gradMat (midpointVecFn u₁ u₀) x)) +
      (1 / Re) * (∫ x, ⟪matMulVec ((2 * η₀ x) • symmGradMat (midpointVecFn u₁ u₀) x +
            ∑ i : Fin N, lam_mid i x • (surfaceDelta ε (φ₀ i) x • surfaceProj (gradient (φ₀ i) x)))
          (outwardNormal ρ x), midpointVecFn u₁ u₀ x⟫_ℝ ∂(TauCeti.PDE.surfaceMeasure Ω))) :
    discreteKineticEnergy Ω u₁ - discreteKineticEnergy Ω u₀ =
      (Δt / Re) * (-(2 * ∫ x in Ω, η₀ x * matContract (symmGradMat (midpointVecFn u₁ u₀) x)
          (symmGradMat (midpointVecFn u₁ u₀) x)) +
        ∑ i : Fin N, (∫ x in Ω,
          μ_mid i x * ⟪gradient (midpointFn (φ₁ i) (φ₀ i)) x, midpointVecFn u₁ u₀ x⟫_ℝ) -
        ∑ i : Fin N, (∫ x in Ω, matContract
          (lam_mid i x • (surfaceDelta ε (φ₀ i) x • surfaceProj (gradient (φ₀ i) x)))
          (gradMat (midpointVecFn u₁ u₀) x)) -
        l_s⁻¹ * (∫ x, ‖tangentialPart ρ (midpointVecFn u₁ u₀) x‖ ^ 2
          ∂(TauCeti.PDE.surfaceMeasure Ω)) +
        ∑ i : Fin N, (∫ x, L i x *
          ⟪midpointVecFn u₁ u₀ x, surfaceGradient ρ (midpointFn (φ₁ i) (φ₀ i)) x⟫_ℝ
          ∂(TauCeti.PDE.surfaceMeasure Ω))) := by
  have hu_mid1 := contDiff_midpointVecFn hu₁ hu₀
  have hconv_c : Continuous (fun x ↦ ⟪TauCeti.PDE.directionalConvection (midpointVecFn u₁ u₀)
      (midpointVecFn u₁ u₀) x, midpointVecFn u₁ u₀ x⟫_ℝ) := by
    rw [show TauCeti.PDE.directionalConvection (midpointVecFn u₁ u₀) (midpointVecFn u₁ u₀) =
        fun x ↦ fderiv ℝ (midpointVecFn u₁ u₀) x (midpointVecFn u₁ u₀ x) from
      funext (TauCeti.PDE.directionalConvection_apply _ _)]
    exact ((hu_mid1.continuous_fderiv (by simp)).clm_apply hu_mid1.continuous).inner
      hu_mid1.continuous
  have hi1 : IntegrableOn (fun x ↦ ⟪Δt⁻¹ • (u₁ x - u₀ x), midpointVecFn u₁ u₀ x⟫_ℝ) Ω :=
    iOn_c hΩ (((continuous_const (y := Δt⁻¹)).smul
      (hu₁.continuous.sub hu₀.continuous)).inner hu_mid1.continuous)
  have hi2 : IntegrableOn (fun x ↦ ⟪TauCeti.PDE.directionalConvection (midpointVecFn u₁ u₀)
      (midpointVecFn u₁ u₀) x, midpointVecFn u₁ u₀ x⟫_ℝ) Ω := iOn_c hΩ hconv_c
  have hi3 : IntegrableOn (fun x ↦ (1 / Re) * ⟪gradient P_mid x, midpointVecFn u₁ u₀ x⟫_ℝ) Ω :=
    (iOn_c hΩ ((cont_grad hP).inner hu_mid1.continuous)).const_mul (1 / Re)
  have hlhs_split : (∫ x in Ω, ⟪Δt⁻¹ • (u₁ x - u₀ x) +
        TauCeti.PDE.directionalConvection (midpointVecFn u₁ u₀) (midpointVecFn u₁ u₀) x +
        (1 / Re) • gradient P_mid x, midpointVecFn u₁ u₀ x⟫_ℝ) =
      (∫ x in Ω, ⟪Δt⁻¹ • (u₁ x - u₀ x), midpointVecFn u₁ u₀ x⟫_ℝ) +
        (∫ x in Ω, ⟪TauCeti.PDE.directionalConvection (midpointVecFn u₁ u₀)
          (midpointVecFn u₁ u₀) x, midpointVecFn u₁ u₀ x⟫_ℝ) +
        ∫ x in Ω, (1 / Re) * ⟪gradient P_mid x, midpointVecFn u₁ u₀ x⟫_ℝ := by
    rw [setIntegral_congr_fun hΩ.isOpen.measurableSet
        (g := fun x ↦ ⟪Δt⁻¹ • (u₁ x - u₀ x), midpointVecFn u₁ u₀ x⟫_ℝ +
          ⟪TauCeti.PDE.directionalConvection (midpointVecFn u₁ u₀) (midpointVecFn u₁ u₀) x,
            midpointVecFn u₁ u₀ x⟫_ℝ + (1 / Re) * ⟪gradient P_mid x, midpointVecFn u₁ u₀ x⟫_ℝ)
        (fun x _ ↦ by simp only [inner_add_left, real_inner_smul_left]),
      setInt_add (iOn_add hi1 hi2) hi3, setInt_add hi1 hi2]
  have hkin_i : (∫ x in Ω, ⟪Δt⁻¹ • (u₁ x - u₀ x), midpointVecFn u₁ u₀ x⟫_ℝ) =
      Δt⁻¹ * (discreteKineticEnergy Ω u₁ - discreteKineticEnergy Ω u₀) := by
    rw [setIntegral_congr_fun hΩ.isOpen.measurableSet
        (g := fun x ↦ Δt⁻¹ * ((1 / 2 : ℝ) * ‖u₁ x‖ ^ 2 - (1 / 2 : ℝ) * ‖u₀ x‖ ^ 2))
        (fun x _ ↦ by
          simp only [midpointVecFn_apply, real_inner_smul_left, real_inner_smul_right,
            inner_sub_left, inner_add_right, real_inner_comm (u₀ x) (u₁ x),
            real_inner_self_eq_norm_sq]; ring),
      integral_const_mul, discreteKineticEnergy_def, discreteKineticEnergy_def,
      integral_sub]
    · rw [integral_const_mul, integral_const_mul]
    · exact (iOn_c hΩ (hu₁.continuous.norm.pow 2)).const_mul _
    · exact (iOn_c hΩ (hu₀.continuous.norm.pow 2)).const_mul _
  have hout : Continuous (outwardNormal ρ) := (cont_grad (hρ_cd.of_le (by simp))).neg
  have htan : Continuous (tangentialPart ρ (midpointVecFn u₁ u₀)) := by
    rw [show tangentialPart ρ (midpointVecFn u₁ u₀) = fun x ↦ midpointVecFn u₁ u₀ x -
        ⟪midpointVecFn u₁ u₀ x, outwardNormal ρ x⟫_ℝ • outwardNormal ρ x from
      funext fun x ↦ tangentialPart_def ρ _ x]
    exact hu_mid1.continuous.sub ((Continuous.inner (𝕜 := ℝ) hu_mid1.continuous hout).smul hout)
  have hs_cap : ∀ i : Fin N, Integrable (fun x ↦ L i x *
      ⟪midpointVecFn u₁ u₀ x, surfaceGradient ρ (midpointFn (φ₁ i) (φ₀ i)) x⟫_ℝ) (σ Ω) := fun i ↦
    iSurf_c hd hΩ ((hL_cont i).mul (hu_mid1.continuous.inner
      (cont_surfGrad hρ_cd (contDiff_midpointFn (hφ_cd i).1 (hφ_cd i).2))))
  have hs_slip : Integrable (fun x ↦ (-l_s⁻¹) * ‖tangentialPart ρ (midpointVecFn u₁ u₀) x‖ ^ 2)
      (σ Ω) :=
    (iSurf_c hd hΩ (htan.norm.pow 2)).const_mul (-l_s⁻¹)
  have hae_surf : (fun x ↦ ⟪matMulVec ((2 * η₀ x) • symmGradMat (midpointVecFn u₁ u₀) x +
          ∑ i : Fin N, lam_mid i x • (surfaceDelta ε (φ₀ i) x • surfaceProj (gradient (φ₀ i) x)))
        (outwardNormal ρ x), midpointVecFn u₁ u₀ x⟫_ℝ) =ᵐ[σ Ω]
      fun x ↦ (-l_s⁻¹) * ‖tangentialPart ρ (midpointVecFn u₁ u₀) x‖ ^ 2 +
        ∑ i : Fin N, L i x *
          ⟪midpointVecFn u₁ u₀ x, surfaceGradient ρ (midpointFn (φ₁ i) (φ₀ i)) x⟫_ℝ := by
    filter_upwards [TauCeti.PDE.ae_surfaceMeasure_frontier Ω] with x hx
    exact inner_slipBC_self (hnopen x hx) (hslip x hx)
  have hsurf : (∫ x, ⟪matMulVec ((2 * η₀ x) • symmGradMat (midpointVecFn u₁ u₀) x +
          ∑ i : Fin N, lam_mid i x • (surfaceDelta ε (φ₀ i) x • surfaceProj (gradient (φ₀ i) x)))
        (outwardNormal ρ x), midpointVecFn u₁ u₀ x⟫_ℝ ∂(σ Ω)) =
      -(l_s⁻¹ * ∫ x, ‖tangentialPart ρ (midpointVecFn u₁ u₀) x‖ ^ 2 ∂(σ Ω)) +
      ∑ i : Fin N, ∫ x, L i x *
        ⟪midpointVecFn u₁ u₀ x, surfaceGradient ρ (midpointFn (φ₁ i) (φ₀ i)) x⟫_ℝ ∂(σ Ω) := by
    rw [integral_congr_ae hae_surf, integral_add hs_slip (iSurf_fin hs_cap),
      integral_const_mul, ← sum_surf_fin hs_cap]; ring
  rw [hlhs_split, hkin_i, integral_const_mul,
    integral_convection_inner_self_eq_zero hd hΩ hρ_cd hρ_pos hρ_zero hρ_norm hu_mid1 hdiv hnopen,
    integral_inner_gradient_pressure_eq_zero hd hΩ hρ_cd hρ_pos hρ_zero hρ_norm
      hP hu_mid1 hdiv hnopen, mul_zero, add_zero, add_zero, hsurf,
    show (∫ x in Ω, matContract ((2 * η₀ x) • symmGradMat (midpointVecFn u₁ u₀) x)
        (gradMat (midpointVecFn u₁ u₀) x)) =
      2 * ∫ x in Ω, η₀ x * matContract (symmGradMat (midpointVecFn u₁ u₀) x)
        (symmGradMat (midpointVecFn u₁ u₀) x) by
      rw [← integral_const_mul]; exact setIntegral_congr_fun hΩ.isOpen.measurableSet fun x _ ↦ by
        rw [matContract_viscous_gradMat (η₀ x) (midpointVecFn u₁ u₀) x]; ring] at hmom_w
  have hmul := congrArg (fun z : ℝ ↦ Δt * z) hmom_w
  simp only [← mul_assoc, mul_inv_cancel₀ hΔt, one_mul] at hmul; rw [hmul]; ring

/-- Weak-form discrete Cahn–Hilliard chemical-potential pairing identity. -/
lemma ch_weak_pairing_eq {d N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) {Δt Re M : ℝ} (hΔt : Δt ≠ 0) (hRe : Re ≠ 0)
    {u₁ u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {φ₁ φ₀ μ_mid : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu₁ : ContDiff ℝ 1 u₁) (hu₀ : ContDiff ℝ 1 u₀)
    (hφ_cd : ∀ i, ContDiff ℝ 1 (φ₁ i) ∧ ContDiff ℝ 1 (φ₀ i)) (hμ_cd : ∀ i, ContDiff ℝ 1 (μ_mid i))
    (hw_ch : ∀ i : Fin N, ∫ x in Ω, ((φ₁ i x - φ₀ i x) / Δt +
        ⟪midpointVecFn u₁ u₀ x, gradient (midpointFn (φ₁ i) (φ₀ i)) x⟫_ℝ) * μ_mid i x =
      -M * ∫ x in Ω, ⟪gradient (μ_mid i) x, gradient (μ_mid i) x⟫_ℝ) :
    (1 / Re) * ∑ i : Fin N, (∫ x in Ω, μ_mid i x * (φ₁ i x - φ₀ i x)) +
      (Δt / Re) * ∑ i : Fin N, (∫ x in Ω,
        μ_mid i x * ⟪midpointVecFn u₁ u₀ x, gradient (midpointFn (φ₁ i) (φ₀ i)) x⟫_ℝ) =
      -(Δt / Re) * M * ∑ i : Fin N, (∫ x in Ω, ‖gradient (μ_mid i) x‖ ^ 2) := by
  have hu_mid1 := contDiff_midpointVecFn hu₁ hu₀
  have hti : ∀ i : Fin N, (1 / Re) * (∫ x in Ω, μ_mid i x * (φ₁ i x - φ₀ i x)) +
      (Δt / Re) * (∫ x in Ω,
        μ_mid i x * ⟪midpointVecFn u₁ u₀ x, gradient (midpointFn (φ₁ i) (φ₀ i)) x⟫_ℝ) =
      -(Δt / Re) * M * ∫ x in Ω, ‖gradient (μ_mid i) x‖ ^ 2 := fun i ↦ by
    have hw := hw_ch i
    have hi1 : IntegrableOn (fun x ↦ (φ₁ i x - φ₀ i x) / Δt * μ_mid i x) Ω :=
      iOn_c hΩ ((((hφ_cd i).1.continuous.sub
        (hφ_cd i).2.continuous).div_const Δt).mul (hμ_cd i).continuous)
    have hi2 : IntegrableOn (fun x ↦
        ⟪midpointVecFn u₁ u₀ x, gradient (midpointFn (φ₁ i) (φ₀ i)) x⟫_ℝ * μ_mid i x) Ω :=
      iOn_c hΩ ((hu_mid1.continuous.inner (cont_grad
        (contDiff_midpointFn (hφ_cd i).1 (hφ_cd i).2))).mul (hμ_cd i).continuous)
    rw [setIntegral_congr_fun hΩ.isOpen.measurableSet
        (g := fun x ↦ (φ₁ i x - φ₀ i x) / Δt * μ_mid i x +
          ⟪midpointVecFn u₁ u₀ x, gradient (midpointFn (φ₁ i) (φ₀ i)) x⟫_ℝ * μ_mid i x)
        (fun _ _ ↦ add_mul _ _ _),
      integral_add hi1 hi2,
      setIntegral_congr_fun hΩ.isOpen.measurableSet
        (g := fun x ↦ ‖gradient (μ_mid i) x‖ ^ 2) (fun _ _ ↦ real_inner_self_eq_norm_sq _),
      show (∫ x in Ω, ((φ₁ i x - φ₀ i x) / Δt) * μ_mid i x) =
          Δt⁻¹ * ∫ x in Ω, μ_mid i x * (φ₁ i x - φ₀ i x) by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun hΩ.isOpen.measurableSet fun _ _ ↦ by ring,
      show (∫ x in Ω,
          ⟪midpointVecFn u₁ u₀ x, gradient (midpointFn (φ₁ i) (φ₀ i)) x⟫_ℝ * μ_mid i x) =
          ∫ x in Ω, μ_mid i x * ⟪midpointVecFn u₁ u₀ x, gradient (midpointFn (φ₁ i) (φ₀ i)) x⟫_ℝ by
        exact setIntegral_congr_fun hΩ.isOpen.measurableSet fun _ _ ↦ mul_comm _ _] at hw
    have hmul := congrArg (fun z : ℝ ↦ (Δt / Re) * z) hw
    have hsc : (Δt / Re) * (Δt⁻¹ * ∫ x in Ω, μ_mid i x * (φ₁ i x - φ₀ i x)) =
        (1 / Re) * ∫ x in Ω, μ_mid i x * (φ₁ i x - φ₀ i x) := by field_simp [hΔt, hRe]
    linarith
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ hti i

/-- Weak-form discrete surface-inextensibility multiplier pairing identity. -/
lemma lam_weak_pairing_eq {d N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) {Δt Re ε ξ : ℝ}
    {u₁ u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {φ₀ lam_mid : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_lam : ∀ i : Fin N, (∫ x in Ω, matContract
        (surfaceDelta ε (φ₀ i) x • surfaceProj (gradient (φ₀ i) x))
        (gradMat (midpointVecFn u₁ u₀) x) * lam_mid i x) -
      ξ * ε ^ 2 *
        (∫ x in Ω, (φ₀ i x) ^ 2 * ⟪gradient (lam_mid i) x, gradient (lam_mid i) x⟫_ℝ) = 0) :
    (Δt / Re) * ∑ i : Fin N, (∫ x in Ω, matContract
        (lam_mid i x • (surfaceDelta ε (φ₀ i) x • surfaceProj (gradient (φ₀ i) x)))
        (gradMat (midpointVecFn u₁ u₀) x)) -
      (Δt / Re) * ξ * ∑ i : Fin N, (∫ x in Ω,
        ε ^ 2 * (φ₀ i x) ^ 2 * ‖gradient (lam_mid i) x‖ ^ 2) = 0 := by
  have hti : ∀ i : Fin N, (∫ x in Ω, matContract
      (lam_mid i x • (surfaceDelta ε (φ₀ i) x • surfaceProj (gradient (φ₀ i) x)))
      (gradMat (midpointVecFn u₁ u₀) x)) -
      ξ * ∫ x in Ω, ε ^ 2 * (φ₀ i x) ^ 2 * ‖gradient (lam_mid i) x‖ ^ 2 = 0 := fun i ↦ by
    have hw := hw_lam i
    have h1 : (∫ x in Ω, matContract
        (surfaceDelta ε (φ₀ i) x • surfaceProj (gradient (φ₀ i) x))
        (gradMat (midpointVecFn u₁ u₀) x) * lam_mid i x) =
        ∫ x in Ω, matContract
          (lam_mid i x • (surfaceDelta ε (φ₀ i) x • surfaceProj (gradient (φ₀ i) x)))
          (gradMat (midpointVecFn u₁ u₀) x) :=
      setIntegral_congr_fun hΩ.isOpen.measurableSet fun _ _ ↦ by
        simp only [matContract_smul_left]; ring
    have h2 : (∫ x in Ω, (φ₀ i x) ^ 2 * ⟪gradient (lam_mid i) x, gradient (lam_mid i) x⟫_ℝ) =
        ∫ x in Ω, (φ₀ i x) ^ 2 * ‖gradient (lam_mid i) x‖ ^ 2 :=
      setIntegral_congr_fun hΩ.isOpen.measurableSet fun _ _ ↦ by rw [real_inner_self_eq_norm_sq]
    rw [h1, h2] at hw
    rw [show (∫ x in Ω, ε ^ 2 * (φ₀ i x) ^ 2 * ‖gradient (lam_mid i) x‖ ^ 2) =
        ε ^ 2 * ∫ x in Ω, (φ₀ i x) ^ 2 * ‖gradient (lam_mid i) x‖ ^ 2 from by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun hΩ.isOpen.measurableSet fun _ _ ↦ by ring]
    linarith
  have hsum : ∑ i : Fin N, ((∫ x in Ω, matContract
      (lam_mid i x • (surfaceDelta ε (φ₀ i) x • surfaceProj (gradient (φ₀ i) x)))
      (gradMat (midpointVecFn u₁ u₀) x)) -
      ξ * ∫ x in Ω, ε ^ 2 * (φ₀ i x) ^ 2 * ‖gradient (lam_mid i) x‖ ^ 2) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ hti i
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum; linear_combination (Δt / Re) * hsum

/-- Boundary integral decomposition for the mixed discrete boundary chemical potential. -/
lemma weakL_integral_split {d N : ℕ} (hd : 2 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ_cd : ContDiff ℝ ∞ ρ)
    (ε κ_B M_s : ℝ) (S₀ : Fin N → ℝ)
    {φ₁ φ₀ f₁ f₀ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} (i : Fin N)
    (hφ1 : ContDiff ℝ 1 (φ₁ i)) (hφ0 : ContDiff ℝ 1 (φ₀ i))
    (hf1 : ContDiff ℝ 1 (f₁ i)) (hf0 : ContDiff ℝ 1 (f₀ i)) :
    (∫ x, weakBoundaryChemicalPotential Ω ρ ε κ_B M_s S₀ φ₁ φ₀ f₁ f₀ i x *
        (φ₁ i x - φ₀ i x) ∂(TauCeti.PDE.surfaceMeasure Ω)) =
      κ_B * (∫ x, normalDeriv ρ (midpointFn (f₁ i) (f₀ i)) x * (φ₁ i x - φ₀ i x)
        ∂(TauCeti.PDE.surfaceMeasure Ω)) +
      M_s * (((surfaceAreaFunctional Ω ε (φ₁ i) + surfaceAreaFunctional Ω ε (φ₀ i)) / 2 -
        S₀ i) / S₀ i) * ∫ x, ε * normalDeriv ρ (midpointFn (φ₁ i) (φ₀ i)) x *
        (φ₁ i x - φ₀ i x) ∂(TauCeti.PDE.surfaceMeasure Ω) := by
  have hout : Continuous (outwardNormal ρ) := (cont_grad (hρ_cd.of_le (by simp))).neg
  have hdiff_c : Continuous (fun x ↦ φ₁ i x - φ₀ i x) := hφ1.continuous.sub hφ0.continuous
  let cS := M_s * (((surfaceAreaFunctional Ω ε (φ₁ i) + surfaceAreaFunctional Ω ε (φ₀ i)) / 2 -
    S₀ i) / S₀ i)
  have hi1 : Integrable (fun x ↦ κ_B * (normalDeriv ρ (midpointFn (f₁ i) (f₀ i)) x *
      (φ₁ i x - φ₀ i x))) (σ Ω) := by
    simp_rw [normalDeriv_def]
    exact (iSurf_c hd hΩ (((cont_grad (contDiff_midpointFn hf1 hf0)).inner hout).mul
      hdiff_c)).const_mul _
  have hi2 : Integrable (fun x ↦ cS * (ε * normalDeriv ρ (midpointFn (φ₁ i) (φ₀ i)) x *
      (φ₁ i x - φ₀ i x))) (σ Ω) := by
    simp_rw [normalDeriv_def, mul_assoc]
    exact ((iSurf_c hd hΩ (((cont_grad (contDiff_midpointFn hφ1 hφ0)).inner hout).mul
      hdiff_c)).const_mul ε).const_mul cS
  rw [← integral_const_mul κ_B (fun x ↦ normalDeriv ρ (midpointFn (f₁ i) (f₀ i)) x *
        (φ₁ i x - φ₀ i x)),
    ← integral_const_mul cS (fun x ↦ ε * normalDeriv ρ (midpointFn (φ₁ i) (φ₀ i)) x *
        (φ₁ i x - φ₀ i x)),
    ← integral_add hi1 hi2]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
    dsimp only [weakBoundaryChemicalPotential, cS]; ring)

/-- Telescoping free-energy difference identity from the discrete chemical potential pairing. -/
lemma chemPotential_telescoping_master {d N : ℕ} (hd : 2 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ_cd : ContDiff ℝ ∞ ρ)
    {S₀ : Fin N → ℝ} {Re ε κ_B M_s α q₁ q₂ qw₁ qw₂ : ℝ} (hRe : Re ≠ 0)
    (hS₀ : ∀ i : Fin N, S₀ i ≠ 0) {φw : EuclideanSpace ℝ (Fin d) → ℝ} (hφw : ContDiff ℝ 1 φw)
    {φ₁ φ₀ f₁ f₀ μ_mid : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ_cd : ∀ i, ContDiff ℝ 1 (φ₁ i) ∧ ContDiff ℝ 1 (φ₀ i))
    (hf_cd : ∀ i, ContDiff ℝ 1 (f₁ i) ∧ ContDiff ℝ 1 (f₀ i))
    (hbend_id : ∀ i : Fin N, (∫ x in Ω, μ_mid i x * (φ₁ i x - φ₀ i x)) =
      (κ_B / (2 * ε)) * ((∫ x in Ω, f₁ i x ^ 2) - (∫ x in Ω, f₀ i x ^ 2)) -
      κ_B * (∫ x, normalDeriv ρ (midpointFn (f₁ i) (f₀ i)) x * (φ₁ i x - φ₀ i x)
        ∂(TauCeti.PDE.surfaceMeasure Ω)) +
      M_s * (((surfaceAreaFunctional Ω ε (φ₁ i) + surfaceAreaFunctional Ω ε (φ₀ i)) / 2 -
        S₀ i) / S₀ i) * (surfaceAreaFunctional Ω ε (φ₁ i) - surfaceAreaFunctional Ω ε (φ₀ i) -
          ∫ x, ε * normalDeriv ρ (midpointFn (φ₁ i) (φ₀ i)) x * (φ₁ i x - φ₀ i x)
            ∂(TauCeti.PDE.surfaceMeasure Ω)) +
      α * (∫ x in Ω, telescopingMultiInteractionSlope q₁ q₂ (fun j ↦ φ₁ j x)
        (fun j ↦ φ₀ j x) i * (φ₁ i x - φ₀ i x)) +
      α * (∫ x in Ω, pairInteractionDiscreteSlope qw₁ qw₂ (φ₁ i x) (φ₀ i x) (φw x) *
        (φ₁ i x - φ₀ i x))) :
    (1 / Re) * ∑ i : Fin N, (∫ x in Ω, μ_mid i x * (φ₁ i x - φ₀ i x)) =
      ((κ_B / (2 * Re * ε)) * ∑ i : Fin N, (∫ x in Ω, f₁ i x ^ 2) +
        M_s * ∑ i : Fin N, (surfaceAreaFunctional Ω ε (φ₁ i) - S₀ i) ^ 2 / (2 * Re * S₀ i) +
        (α / Re) * (∫ x in Ω, multiInteraction q₁ q₂ (fun i ↦ φ₁ i x))) -
      ((κ_B / (2 * Re * ε)) * ∑ i : Fin N, (∫ x in Ω, f₀ i x ^ 2) +
        M_s * ∑ i : Fin N, (surfaceAreaFunctional Ω ε (φ₀ i) - S₀ i) ^ 2 / (2 * Re * S₀ i) +
        (α / Re) * (∫ x in Ω, multiInteraction q₁ q₂ (fun i ↦ φ₀ i x))) +
      ((α / Re) * ∑ i : Fin N, (∫ x in Ω, pairInteraction qw₁ qw₂ (φ₁ i x) (φw x))) -
      ((α / Re) * ∑ i : Fin N, (∫ x in Ω, pairInteraction qw₁ qw₂ (φ₀ i x) (φw x))) -
      (1 / Re) * ∑ i : Fin N, (∫ x,
        weakBoundaryChemicalPotential Ω ρ ε κ_B M_s S₀ φ₁ φ₀ f₁ f₀ i x * (φ₁ i x - φ₀ i x)
          ∂(TauCeti.PDE.surfaceMeasure Ω)) := by
  have hterm_i : ∀ i : Fin N, (∫ x in Ω, μ_mid i x * (φ₁ i x - φ₀ i x)) =
      (κ_B / (2 * ε)) * ((∫ x in Ω, f₁ i x ^ 2) - (∫ x in Ω, f₀ i x ^ 2)) +
      M_s * ((surfaceAreaFunctional Ω ε (φ₁ i) - S₀ i) ^ 2 / (2 * S₀ i) -
        (surfaceAreaFunctional Ω ε (φ₀ i) - S₀ i) ^ 2 / (2 * S₀ i)) +
      α * (∫ x in Ω, telescopingMultiInteractionSlope q₁ q₂ (fun j ↦ φ₁ j x)
        (fun j ↦ φ₀ j x) i * (φ₁ i x - φ₀ i x)) +
      α * ((∫ x in Ω, pairInteraction qw₁ qw₂ (φ₁ i x) (φw x)) -
        (∫ x in Ω, pairInteraction qw₁ qw₂ (φ₀ i x) (φw x))) -
      ∫ x, weakBoundaryChemicalPotential Ω ρ ε κ_B M_s S₀ φ₁ φ₀ f₁ f₀ i x * (φ₁ i x - φ₀ i x)
        ∂(σ Ω) := fun i ↦ by
    have hwall : (∫ x in Ω, pairInteractionDiscreteSlope qw₁ qw₂ (φ₁ i x) (φ₀ i x) (φw x) *
        (φ₁ i x - φ₀ i x)) = (∫ x in Ω, pairInteraction qw₁ qw₂ (φ₁ i x) (φw x)) -
        ∫ x in Ω, pairInteraction qw₁ qw₂ (φ₀ i x) (φw x) := by
      simp_rw [pairInteractionDiscreteSlope_mul_sub]
      have h1 := (hφ_cd i).1.continuous; have h0 := (hφ_cd i).2.continuous
      have hw := hφw.continuous
      exact integral_sub (iOn_c hΩ (by simp only [pairInteraction_def]; fun_prop))
        (iOn_c hΩ (by simp only [pairInteraction_def]; fun_prop))
    have hs_alg : M_s * (((surfaceAreaFunctional Ω ε (φ₁ i) + surfaceAreaFunctional Ω ε (φ₀ i)) /
        2 - S₀ i) / S₀ i) * (surfaceAreaFunctional Ω ε (φ₁ i) - surfaceAreaFunctional Ω ε (φ₀ i)) =
        M_s * ((surfaceAreaFunctional Ω ε (φ₁ i) - S₀ i) ^ 2 / (2 * S₀ i) -
          (surfaceAreaFunctional Ω ε (φ₀ i) - S₀ i) ^ 2 / (2 * S₀ i)) := by
      have hS := hS₀ i; field_simp [hS]; ring
    have hL := weakL_integral_split hd hΩ hρ_cd ε κ_B M_s S₀ i
      (hφ_cd i).1 (hφ_cd i).2 (hf_cd i).1 (hf_cd i).2
    rw [hbend_id i, hwall, hL]; simp only [div_eq_mul_inv] at hs_alg ⊢; linear_combination hs_alg
  simp_rw [hterm_i, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have htel_sum : (∑ i : Fin N, ∫ x in Ω, telescopingMultiInteractionSlope q₁ q₂
      (fun j ↦ φ₁ j x) (fun j ↦ φ₀ j x) i * (φ₁ i x - φ₀ i x)) =
      (∫ x in Ω, multiInteraction q₁ q₂ (fun j ↦ φ₁ j x)) -
        ∫ x in Ω, multiInteraction q₁ q₂ (fun j ↦ φ₀ j x) := by
    have hts : ∀ i : Fin N, Continuous (fun x ↦
        telescopingMultiInteractionSlope q₁ q₂ (fun j ↦ φ₁ j x) (fun j ↦ φ₀ j x) i) := fun i ↦ by
      simp only [telescopingMultiInteractionSlope_def]; refine continuous_finsetSum _ fun j _ ↦ ?_
      have hi1 := (hφ_cd i).1.continuous; have hi0 := (hφ_cd i).2.continuous
      have hj1 := (hφ_cd j).1.continuous; have hj0 := (hφ_cd j).2.continuous; fun_prop
    have hm_c : ∀ ψ : Fin N → ESp d → ℝ, (∀ i, Continuous (ψ i)) →
        Continuous (fun x ↦ multiInteraction q₁ q₂ (fun j ↦ ψ j x)) := fun ψ hψ ↦ by
      simp only [multiInteraction_def]
      refine continuous_const.mul
        (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ ?_)
      have hi := hψ i; have hj := hψ j; simp only [pairInteraction_def]; fun_prop
    have h_int : ∀ i : Fin N, IntegrableOn (fun x ↦ telescopingMultiInteractionSlope q₁ q₂
        (fun j ↦ φ₁ j x) (fun j ↦ φ₀ j x) i * (φ₁ i x - φ₀ i x)) Ω := fun i ↦
      iOn_c hΩ ((hts i).mul ((hφ_cd i).1.continuous.sub (hφ_cd i).2.continuous))
    rw [sum_int_fin hΩ.isOpen.measurableSet h_int]
    exact (setIntegral_congr_fun hΩ.isOpen.measurableSet fun x _ ↦
      sum_telescopingMultiInteractionSlope_mul_sub q₁ q₂ _ _).trans (integral_sub
        (iOn_c hΩ (hm_c φ₁ fun j ↦ (hφ_cd j).1.continuous))
        (iOn_c hΩ (hm_c φ₀ fun j ↦ (hφ_cd j).2.continuous)))
  have hS_sum : (1 / Re) * (M_s * ∑ i : Fin N,
        ((surfaceAreaFunctional Ω ε (φ₁ i) - S₀ i) ^ 2 / (2 * S₀ i) -
          (surfaceAreaFunctional Ω ε (φ₀ i) - S₀ i) ^ 2 / (2 * S₀ i))) =
      M_s * ∑ i : Fin N, (surfaceAreaFunctional Ω ε (φ₁ i) - S₀ i) ^ 2 / (2 * Re * S₀ i) -
      M_s * ∑ i : Fin N, (surfaceAreaFunctional Ω ε (φ₀ i) - S₀ i) ^ 2 / (2 * Re * S₀ i) := by
    rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; have hS := hS₀ i; field_simp [hRe, hS]
  have hF_sum : (1 / Re) * ((κ_B / (2 * ε)) * ∑ i : Fin N,
        ((∫ x in Ω, f₁ i x ^ 2) - ∫ x in Ω, f₀ i x ^ 2)) =
      (κ_B / (2 * Re * ε)) * ∑ i : Fin N, (∫ x in Ω, f₁ i x ^ 2) -
      (κ_B / (2 * Re * ε)) * ∑ i : Fin N, (∫ x in Ω, f₀ i x ^ 2) := by
    rw [Finset.sum_sub_distrib]; ring_nf
  have hW_sum : (1 / Re) * (α * ∑ i : Fin N, ((∫ x in Ω, pairInteraction qw₁ qw₂ (φ₁ i x) (φw x)) -
        ∫ x in Ω, pairInteraction qw₁ qw₂ (φ₀ i x) (φw x))) =
      (α / Re) * ∑ i : Fin N, (∫ x in Ω, pairInteraction qw₁ qw₂ (φ₁ i x) (φw x)) -
      (α / Re) * ∑ i : Fin N, (∫ x in Ω, pairInteraction qw₁ qw₂ (φ₀ i x) (φw x)) := by
    rw [Finset.sum_sub_distrib]; ring_nf
  rw [htel_sum]; linear_combination hS_sum + hF_sum + hW_sum

/-- Weak-form discrete bending and surface-area integration-by-parts identities. -/
lemma weak_bend_surf_id {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} {ε : ℝ} (hε : ε ≠ 0)
    {φ₁ φ₀ f₁ f₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ1 : ContDiff ℝ 1 φ₁) (hφ0 : ContDiff ℝ 1 φ₀) (hf1 : ContDiff ℝ 1 f₁) (hf0 : ContDiff ℝ 1 f₀)
    (hbd0 : ∀ x ∈ frontier Ω, f₁ x = 0 ∧ f₀ x = 0)
    (hw_f : (∫ x in Ω, f₁ x * midpointFn f₁ f₀ x = ε * (∫ x in Ω, ⟪gradient φ₁ x,
          gradient (midpointFn f₁ f₀) x⟫_ℝ) + (1 / ε) * (∫ x in Ω, doubleWellDeriv (φ₁ x) *
          midpointFn f₁ f₀ x) - ∫ x, ε * normalDeriv ρ φ₁ x * midpointFn f₁ f₀ x
            ∂(TauCeti.PDE.surfaceMeasure Ω)) ∧
      (∫ x in Ω, f₀ x * midpointFn f₁ f₀ x = ε * (∫ x in Ω, ⟪gradient φ₀ x,
          gradient (midpointFn f₁ f₀) x⟫_ℝ) + (1 / ε) * (∫ x in Ω, doubleWellDeriv (φ₀ x) *
          midpointFn f₁ f₀ x) - ∫ x, ε * normalDeriv ρ φ₀ x * midpointFn f₁ f₀ x
            ∂(TauCeti.PDE.surfaceMeasure Ω))) :
    ((∫ x in Ω, (doubleWellDiscreteSecondDeriv (φ₁ x) (φ₀ x) / ε ^ 2) *
          midpointFn f₁ f₀ x * (φ₁ x - φ₀ x)) +
        (∫ x in Ω, ⟪gradient (midpointFn f₁ f₀) x, gradient (fun y ↦ φ₁ y - φ₀ y) x⟫_ℝ) =
      (1 / (2 * ε)) * ((∫ x in Ω, f₁ x ^ 2) - (∫ x in Ω, f₀ x ^ 2))) ∧
    ((∫ x in Ω, (doubleWellDiscreteDeriv (φ₁ x) (φ₀ x) / ε) * (φ₁ x - φ₀ x)) +
        ε * (∫ x in Ω, ⟪gradient (midpointFn φ₁ φ₀) x, gradient (fun y ↦ φ₁ y - φ₀ y) x⟫_ℝ) =
      surfaceAreaFunctional Ω ε φ₁ - surfaceAreaFunctional Ω ε φ₀) := by
  have hfmid := contDiff_midpointFn hf1 hf0
  have hbd_f : ∀ g : ESp d → ℝ, ∫ x, ε * normalDeriv ρ g x * midpointFn f₁ f₀ x ∂(σ Ω) = 0 :=
    fun g ↦ integral_eq_zero_of_ae (by
      filter_upwards [TauCeti.PDE.ae_surfaceMeasure_frontier Ω] with x hx
      change ε * normalDeriv ρ g x * midpointFn f₁ f₀ x = 0
      rw [midpointFn_def, (hbd0 x hx).1, (hbd0 x hx).2]; ring)
  have h1 := hw_f.1; have h2 := hw_f.2
  rw [hbd_f φ₁, sub_zero] at h1; rw [hbd_f φ₀, sub_zero] at h2
  have hf_sub : (∫ x in Ω, (f₁ x - f₀ x) * midpointFn f₁ f₀ x) =
      ε * (∫ x in Ω, ⟪gradient (fun y ↦ φ₁ y - φ₀ y) x, gradient (midpointFn f₁ f₀) x⟫_ℝ) +
      (1 / ε) * (∫ x in Ω, (doubleWellDeriv (φ₁ x) - doubleWellDeriv (φ₀ x)) *
        midpointFn f₁ f₀ x) := by
    have hi_f1 : IntegrableOn (fun x ↦ f₁ x * midpointFn f₁ f₀ x) Ω :=
      iOn_c hΩ (hf1.continuous.mul hfmid.continuous)
    have hi_f0 : IntegrableOn (fun x ↦ f₀ x * midpointFn f₁ f₀ x) Ω :=
      iOn_c hΩ (hf0.continuous.mul hfmid.continuous)
    have hi_g1 : IntegrableOn (fun x ↦ ⟪gradient φ₁ x, gradient (midpointFn f₁ f₀) x⟫_ℝ) Ω :=
      iOn_c hΩ ((cont_grad hφ1).inner (cont_grad hfmid))
    have hi_g0 : IntegrableOn (fun x ↦ ⟪gradient φ₀ x, gradient (midpointFn f₁ f₀) x⟫_ℝ) Ω :=
      iOn_c hΩ ((cont_grad hφ0).inner (cont_grad hfmid))
    have hi_w1 : IntegrableOn (fun x ↦ doubleWellDeriv (φ₁ x) * midpointFn f₁ f₀ x) Ω :=
      iOn_c hΩ (((contDiff_doubleWellDeriv (k := 0)).continuous.comp
        hφ1.continuous).mul hfmid.continuous)
    have hi_w0 : IntegrableOn (fun x ↦ doubleWellDeriv (φ₀ x) * midpointFn f₁ f₀ x) Ω :=
      iOn_c hΩ (((contDiff_doubleWellDeriv (k := 0)).continuous.comp
        hφ0.continuous).mul hfmid.continuous)
    have h_lhs : (∫ x in Ω, (f₁ x - f₀ x) * midpointFn f₁ f₀ x) =
        (∫ x in Ω, f₁ x * midpointFn f₁ f₀ x) - ∫ x in Ω, f₀ x * midpointFn f₁ f₀ x := by
      rw [setIntegral_congr_fun hΩ.isOpen.measurableSet
        (g := fun x ↦ f₁ x * midpointFn f₁ f₀ x - f₀ x * midpointFn f₁ f₀ x)
        (fun _ _ ↦ sub_mul _ _ _), integral_sub hi_f1 hi_f0]
    have h_rhs1 : (∫ x in Ω, ⟪gradient (fun y ↦ φ₁ y - φ₀ y) x, gradient (midpointFn f₁ f₀) x⟫_ℝ) =
        (∫ x in Ω, ⟪gradient φ₁ x, gradient (midpointFn f₁ f₀) x⟫_ℝ) -
          ∫ x in Ω, ⟪gradient φ₀ x, gradient (midpointFn f₁ f₀) x⟫_ℝ := by
      rw [setIntegral_congr_fun hΩ.isOpen.measurableSet
        (g := fun x ↦ ⟪gradient φ₁ x, gradient (midpointFn f₁ f₀) x⟫_ℝ -
          ⟪gradient φ₀ x, gradient (midpointFn f₁ f₀) x⟫_ℝ)
        (fun x _ ↦ by
          rw [gradient_sub_fn (hφ1.differentiable (by simp) x) (hφ0.differentiable (by simp) x),
            inner_sub_left]), integral_sub hi_g1 hi_g0]
    have h_rhs2 : (∫ x in Ω, (doubleWellDeriv (φ₁ x) - doubleWellDeriv (φ₀ x)) *
          midpointFn f₁ f₀ x) =
        (∫ x in Ω, doubleWellDeriv (φ₁ x) * midpointFn f₁ f₀ x) -
          ∫ x in Ω, doubleWellDeriv (φ₀ x) * midpointFn f₁ f₀ x := by
      rw [setIntegral_congr_fun hΩ.isOpen.measurableSet
        (g := fun x ↦ doubleWellDeriv (φ₁ x) * midpointFn f₁ f₀ x -
          doubleWellDeriv (φ₀ x) * midpointFn f₁ f₀ x)
        (fun _ _ ↦ sub_mul _ _ _), integral_sub hi_w1 hi_w0]
    rw [h_lhs, h_rhs1, h_rhs2, h1, h2]; ring
  have h3 : (∫ x in Ω, (f₁ x - f₀ x) * midpointFn f₁ f₀ x) =
      (1 / 2 : ℝ) * ((∫ x in Ω, f₁ x ^ 2) - (∫ x in Ω, f₀ x ^ 2)) := by
    have hsq1 : IntegrableOn (fun x ↦ f₁ x ^ 2) Ω := iOn_c hΩ (hf1.continuous.pow 2)
    have hsq0 : IntegrableOn (fun x ↦ f₀ x ^ 2) Ω := iOn_c hΩ (hf0.continuous.pow 2)
    rw [← integral_sub hsq1 hsq0, ← integral_const_mul]
    exact setIntegral_congr_fun hΩ.isOpen.measurableSet fun x _ ↦ by rw [midpointFn_def]; ring
  refine ⟨?_, ?_⟩
  · have hb1 : (∫ x in Ω, (doubleWellDiscreteSecondDeriv (φ₁ x) (φ₀ x) / ε ^ 2) *
        midpointFn f₁ f₀ x * (φ₁ x - φ₀ x)) = (1 / ε ^ 2) *
        ∫ x in Ω, (doubleWellDeriv (φ₁ x) - doubleWellDeriv (φ₀ x)) * midpointFn f₁ f₀ x := by
      rw [← integral_const_mul]; refine setIntegral_congr_fun hΩ.isOpen.measurableSet fun x _ ↦ ?_
      linear_combination (midpointFn f₁ f₀ x / ε ^ 2) *
        doubleWellDiscreteSecondDeriv_mul_sub (φ₁ x) (φ₀ x)
    rw [hb1, setIntegral_congr_fun hΩ.isOpen.measurableSet
      (g := fun x ↦ ⟪gradient (fun y ↦ φ₁ y - φ₀ y) x, gradient (midpointFn f₁ f₀) x⟫_ℝ)
      (fun _ _ ↦ real_inner_comm _ _)]
    have hmul := congrArg (fun z : ℝ ↦ (1 / ε) * z) hf_sub
    rw [h3] at hmul; field_simp [hε] at hmul ⊢; linarith
  · have hs1 : (∫ x in Ω, (doubleWellDiscreteDeriv (φ₁ x) (φ₀ x) / ε) * (φ₁ x - φ₀ x)) =
        (∫ x in Ω, doubleWell (φ₁ x) / ε) - ∫ x in Ω, doubleWell (φ₀ x) / ε := by
      rw [setIntegral_congr_fun hΩ.isOpen.measurableSet
        (g := fun x ↦ doubleWell (φ₁ x) / ε - doubleWell (φ₀ x) / ε)
        (fun x _ ↦ by
          have hdw := doubleWellDiscreteDeriv_mul_sub (φ₁ x) (φ₀ x); field_simp [hε]; linarith)]
      exact integral_sub
        (iOn_c hΩ (((contDiff_doubleWell (k := 0)).continuous.comp hφ1.continuous).div_const ε))
        (iOn_c hΩ (((contDiff_doubleWell (k := 0)).continuous.comp hφ0.continuous).div_const ε))
    have hs2 : ε * (∫ x in Ω, ⟪gradient (midpointFn φ₁ φ₀) x,
        gradient (fun y ↦ φ₁ y - φ₀ y) x⟫_ℝ) =
        (∫ x in Ω, (ε / 2) * ‖gradient φ₁ x‖ ^ 2) - ∫ x in Ω, (ε / 2) * ‖gradient φ₀ x‖ ^ 2 := by
      rw [← integral_const_mul, ← integral_sub]
      · refine setIntegral_congr_fun hΩ.isOpen.measurableSet fun x _ ↦ ?_
        rw [gradient_midpointFn (hφ1.differentiable (by simp) x) (hφ0.differentiable (by simp) x),
          gradient_sub_fn (hφ1.differentiable (by simp) x) (hφ0.differentiable (by simp) x),
          real_inner_smul_left, inner_add_left, inner_sub_right, inner_sub_right,
          real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
          real_inner_comm (gradient φ₀ x) (gradient φ₁ x)]; ring
      · exact (iOn_c hΩ ((cont_grad hφ1).norm.pow 2)).const_mul _
      · exact (iOn_c hΩ ((cont_grad hφ0).norm.pow 2)).const_mul _
    have hS_eq : ∀ ψ : ESp d → ℝ, ContDiff ℝ 1 ψ →
        (∫ x in Ω, doubleWell (ψ x) / ε) + (∫ x in Ω, (ε / 2) * ‖gradient ψ x‖ ^ 2) =
          surfaceAreaFunctional Ω ε ψ := fun ψ hψ ↦ by
      rw [← integral_add, surfaceAreaFunctional_def]
      · exact setIntegral_congr_fun hΩ.isOpen.measurableSet fun x _ ↦ by
          rw [surfaceAreaDensity_def]; ring
      · exact iOn_c hΩ (((contDiff_doubleWell (k := 0)).continuous.comp hψ.continuous).div_const ε)
      · exact (iOn_c hΩ ((cont_grad hψ).norm.pow 2)).const_mul _
    rw [hs1, hs2, sub_add_sub_comm, hS_eq φ₁ hφ1, hS_eq φ₀ hφ0]

end Helpers

/-! ### Time-Discrete Midpoint Scheme and Intermediate Pairing Identities (Section 3.1) -/

section DiscreteScheme

variable {d N : ℕ}

/-- Smooth time-discrete midpoint step solving Eqs. `\eqref{sys_nd_dis}`–`\eqref{bd_nd_dis}`
with the energy-telescoping surface-area average $\frac{1}{2}(S(\phi_i^{n+1}) + S(\phi_i^n))$,
`telescopingMultiInteractionSlope`, and consistent $+\mathcal{M}\Delta\mu_i^{n+1/2}$ sign. -/
def IsDiscreteMidpointStep
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (Δt Re ε κ_B M M_s α ξ κ l_s q₁ q₂ qw₁ qw₂ : ℝ) (S₀ : Fin N → ℝ)
    (φw η₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u₁ u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (P_mid : EuclideanSpace ℝ (Fin d) → ℝ)
    (φ₁ φ₀ μ_mid lam_mid : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  Δt ≠ 0 ∧ Re ≠ 0 ∧ ε ≠ 0 ∧ κ ≠ 0 ∧ (∀ i : Fin N, S₀ i ≠ 0) ∧
  ContDiff ℝ 2 u₁ ∧ ContDiff ℝ 2 u₀ ∧ ContDiff ℝ 1 P_mid ∧
  ContDiff ℝ 1 η₀ ∧ ContDiff ℝ 1 φw ∧
  (∀ i : Fin N, ContDiff ℝ 4 (φ₁ i) ∧ ContDiff ℝ 4 (φ₀ i) ∧
    ContDiff ℝ 2 (μ_mid i) ∧ ContDiff ℝ 2 (lam_mid i)) ∧
  (∀ x ∈ Ω, Δt⁻¹ • (u₁ x - u₀ x) +
      TauCeti.PDE.directionalConvection (midpointVecFn u₁ u₀) (midpointVecFn u₁ u₀) x +
      (1 / Re) • gradient P_mid x =
    (1 / Re) • matDiv (fun y ↦ (2 * η₀ y) • symmGradMat (midpointVecFn u₁ u₀) y +
        ∑ i : Fin N, lam_mid i y • (surfaceDelta ε (φ₀ i) y • surfaceProj (gradient (φ₀ i) y))) x +
      (1 / Re) • ∑ i : Fin N, μ_mid i x • gradient (midpointFn (φ₁ i) (φ₀ i)) x) ∧
  (∀ x ∈ Ω, TauCeti.PDE.divVec (midpointVecFn u₁ u₀) x = 0) ∧
  (∀ i : Fin N, ∀ x ∈ Ω, (φ₁ i x - φ₀ i x) / Δt +
      ⟪midpointVecFn u₁ u₀ x, gradient (midpointFn (φ₁ i) (φ₀ i)) x⟫_ℝ =
      M * Laplacian.laplacian (μ_mid i) x) ∧
  (∀ i : Fin N, ∀ x ∈ Ω, μ_mid i x =
      κ_B * discreteBendingVariation ε (φ₁ i) (φ₀ i) x +
      M_s * (((surfaceAreaFunctional Ω ε (φ₁ i) + surfaceAreaFunctional Ω ε (φ₀ i)) / 2 -
        S₀ i) / S₀ i) * discretePhaseCurvature ε (φ₁ i) (φ₀ i) x +
      α * telescopingMultiInteractionSlope q₁ q₂ (fun j ↦ φ₁ j x) (fun j ↦ φ₀ j x) i +
      α * pairInteractionDiscreteSlope qw₁ qw₂ (φ₁ i x) (φ₀ i x) (φw x)) ∧
  (∀ i : Fin N, ∀ x ∈ Ω, matContract
        (surfaceDelta ε (φ₀ i) x • surfaceProj (gradient (φ₀ i) x))
        (gradMat (midpointVecFn u₁ u₀) x) +
      ξ * ε ^ 2 * TauCeti.PDE.divVec (fun y ↦ (φ₀ i y) ^ 2 • gradient (lam_mid i) y) x = 0) ∧
  (∀ x ∈ frontier Ω, ⟪midpointVecFn u₁ u₀ x, outwardNormal ρ x⟫_ℝ = 0) ∧
  (∀ x ∈ frontier Ω, -l_s⁻¹ • tangentialPart ρ (midpointVecFn u₁ u₀) x =
      tangentialPart ρ (fun y ↦ matMulVec
          ((2 * η₀ y) • symmGradMat (midpointVecFn u₁ u₀) y +
            ∑ i : Fin N, lam_mid i y • (surfaceDelta ε (φ₀ i) y • surfaceProj (gradient (φ₀ i) y)))
          (outwardNormal ρ y)) x -
        ∑ i : Fin N, discreteBoundaryChemicalPotential Ω ρ ε κ_B M_s S₀ φ₁ φ₀ i x •
          surfaceGradient ρ (midpointFn (φ₁ i) (φ₀ i)) x) ∧
  (∀ i : Fin N, ∀ x ∈ frontier Ω,
    midpointFn (phaseCurvature ε (φ₁ i)) (phaseCurvature ε (φ₀ i)) x = 0 ∧
    normalDeriv ρ (μ_mid i) x = 0 ∧ normalDeriv ρ (lam_mid i) x = 0 ∧
    κ * ((φ₁ i x - φ₀ i x) / Δt +
      ⟪midpointVecFn u₁ u₀ x, surfaceGradient ρ (midpointFn (φ₁ i) (φ₀ i)) x⟫_ℝ) =
      -discreteBoundaryChemicalPotential Ω ρ ε κ_B M_s S₀ φ₁ φ₀ i x)

variable {Ω : Set (EuclideanSpace ℝ (Fin d))} {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
  {Δt Re ε κ_B M M_s α ξ κ l_s q₁ q₂ qw₁ qw₂ : ℝ} {S₀ : Fin N → ℝ}
  {φw η₀ : EuclideanSpace ℝ (Fin d) → ℝ}
  {u₁ u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {P_mid : EuclideanSpace ℝ (Fin d) → ℝ}
  {φ₁ φ₀ μ_mid lam_mid : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}

/-- **Intermediate Identity 1 (`\eqref{kenetic_dis}`)**: discrete kinetic energy balance obtained
by pairing the discrete momentum equation with $\Delta t\,\mathbf{u}^{n+1/2}$. -/
theorem discreteKineticPairing_eq (hd : 2 ≤ d) (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    (hρ_cd : ContDiff ℝ ∞ ρ) (hρ_pos : ∀ x ∈ Ω, 0 < ρ x)
    (hρ_zero : ∀ x ∈ frontier Ω, ρ x = 0) (hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1)
    (hstep : IsDiscreteMidpointStep Ω ρ Δt Re ε κ_B M M_s α ξ κ l_s q₁ q₂ qw₁ qw₂ S₀ φw η₀
      u₁ u₀ P_mid φ₁ φ₀ μ_mid lam_mid) :
    discreteKineticEnergy Ω u₁ - discreteKineticEnergy Ω u₀ =
      (Δt / Re) * (-(2 * ∫ x in Ω, η₀ x * matContract (symmGradMat (midpointVecFn u₁ u₀) x)
          (symmGradMat (midpointVecFn u₁ u₀) x)) +
        ∑ i : Fin N, (∫ x in Ω,
          μ_mid i x * ⟪gradient (midpointFn (φ₁ i) (φ₀ i)) x, midpointVecFn u₁ u₀ x⟫_ℝ) -
        ∑ i : Fin N, (∫ x in Ω, matContract
          (lam_mid i x • (surfaceDelta ε (φ₀ i) x • surfaceProj (gradient (φ₀ i) x)))
          (gradMat (midpointVecFn u₁ u₀) x)) -
        l_s⁻¹ * (∫ x, ‖tangentialPart ρ (midpointVecFn u₁ u₀) x‖ ^ 2
          ∂(TauCeti.PDE.surfaceMeasure Ω)) +
        ∑ i : Fin N, (∫ x, discreteBoundaryChemicalPotential Ω ρ ε κ_B M_s S₀ φ₁ φ₀ i x *
          ⟪midpointVecFn u₁ u₀ x, surfaceGradient ρ (midpointFn (φ₁ i) (φ₀ i)) x⟫_ℝ
          ∂(TauCeti.PDE.surfaceMeasure Ω))) := by
  rcases hstep with ⟨hΔt, _, _, _, _, hu₁, hu₀, hP, hη₀, _, hreg,
    hmom, hdiv, _, _, _, hnopen, hslip, _⟩
  let u_mid := midpointVecFn u₁ u₀
  have hu_mid2 : ContDiff ℝ 2 u_mid := contDiff_midpointVecFn hu₁ hu₀
  have hu_mid1 : ContDiff ℝ 1 u_mid := hu_mid2.of_le (by norm_num)
  let T : ESp d → Matrix (Fin d) (Fin d) ℝ := fun y ↦
    (2 * η₀ y) • symmGradMat u_mid y +
      ∑ i : Fin N, lam_mid i y • (surfaceDelta ε (φ₀ i) y • surfaceProj (gradient (φ₀ i) y))
  have hT_cd : ∀ i j : Fin d, ContDiff ℝ 1 (fun y ↦ T y i j) := fun i j ↦ by
    have heq : (fun y ↦ (∑ k : Fin N, lam_mid k y •
        (surfaceDelta ε (φ₀ k) y • surfaceProj (gradient (φ₀ k) y))) i j) =
        fun y ↦ ∑ k : Fin N, (lam_mid k y •
          (surfaceDelta ε (φ₀ k) y • surfaceProj (gradient (φ₀ k) y))) i j := by
      ext y; simp [Matrix.sum_apply]
    refine (contDiff_viscousStress_entry hη₀ hu_mid2 i j).add ?_
    rw [heq]; exact ContDiff.sum fun k _ ↦ contDiff_surfaceTensionTensor_entry ε
      ((hreg k).2.2.2.of_le (by norm_num)) ((hreg k).2.1.of_le (by norm_num)) i j
  have hmatDiv := integral_inner_matDiv_eq hd hΩ hρ_cd hρ_pos hρ_zero hρ_norm hT_cd hu_mid1
  refine kinetic_weak_pairing_eq hd hΩ hρ_cd hρ_pos hρ_zero hρ_norm hΔt
    (hu₁.of_le (by norm_num)) (hu₀.of_le (by norm_num)) hP
    (fun i ↦ cont_weakL hρ_cd ε κ_B M_s S₀ (fun k ↦ (hreg k).1.of_le (by norm_num))
      (fun k ↦ (hreg k).2.1.of_le (by norm_num))
      (fun k ↦ (contDiff_phaseCurvature (k := 2) ε (hreg k).1).of_le (by norm_num))
      (fun k ↦ (contDiff_phaseCurvature (k := 2) ε (hreg k).2.1).of_le (by norm_num)) i)
    (fun i ↦ ⟨(hreg i).1.of_le (by norm_num), (hreg i).2.1.of_le (by norm_num)⟩)
    hdiv hnopen hslip ?_
  have hint_cap : ∀ i : Fin N, IntegrableOn (fun x ↦
      μ_mid i x * ⟪gradient (midpointFn (φ₁ i) (φ₀ i)) x, u_mid x⟫_ℝ) Ω := fun i ↦
    iOn_c hΩ ((hreg i).2.2.1.continuous.mul ((cont_grad
      ((contDiff_midpointFn (hreg i).1 (hreg i).2.1).of_le (by norm_num))).inner
        hu_mid1.continuous))
  have hm1 : IntegrableOn (fun x ↦ (1 / Re) * ⟪matDiv T x, u_mid x⟫_ℝ) Ω := by
    refine iOn_c hΩ (continuous_const.mul ?_)
    rw [show (fun x ↦ ⟪matDiv T x, u_mid x⟫_ℝ) = fun x ↦ ∑ i : Fin d, u_mid x i *
        ∑ j : Fin d, fderiv ℝ (fun y ↦ T y i j) x (EuclideanSpace.single j 1) from funext fun x ↦ by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [star_trivial, matDiv_apply]]
    exact continuous_finsetSum _ fun i _ ↦ ((EuclideanSpace.proj i : ESp d →L[ℝ] ℝ).continuous.comp
      hu_mid1.continuous).mul (continuous_finsetSum _ fun j _ ↦
      ((hT_cd i j).continuous_fderiv (by simp)).clm_apply continuous_const)
  rw [setIntegral_congr_fun hΩ.isOpen.measurableSet
      (g := fun x ↦ (1 / Re) * ⟪matDiv T x, u_mid x⟫_ℝ +
        (1 / Re) * ∑ i : Fin N, μ_mid i x * ⟪gradient (midpointFn (φ₁ i) (φ₀ i)) x, u_mid x⟫_ℝ)
      (fun x hx ↦ by
        have hdot := congrArg (fun z : ESp d ↦ ⟪z, midpointVecFn u₁ u₀ x⟫_ℝ) (hmom x hx)
        dsimp only [u_mid, T]
        exact hdot.trans (by
          simp only [inner_add_left, real_inner_smul_left, sum_inner])),
    integral_add hm1 ((iOn_fin hΩ.isOpen.measurableSet hint_cap).const_mul (1 / Re)),
    integral_const_mul, integral_const_mul, ← sum_int_fin hΩ.isOpen.measurableSet hint_cap, hmatDiv,
    matContract_stress_split hΩ hη₀ hu_mid2 (fun k ↦ (hreg k).2.1.of_le (by norm_num))
      (fun k ↦ (hreg k).2.2.2.of_le (by norm_num))]; ring

/-- **Intermediate Identity 2 (`\eqref{mu_dis}`)**: discrete free-energy difference obtained by
pairing the discrete chemical potential equation with $\frac{1}{\mathrm{Re}}(\phi_i^{n+1} -
\phi_i^n)$ and applying Lemmas `\label{lma:1}` and `\label{lma:2}`. -/
theorem discreteChemicalPotentialPairing_eq (hd : 2 ≤ d) (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    (hρ_cd : ContDiff ℝ ∞ ρ) (hρ_pos : ∀ x ∈ Ω, 0 < ρ x)
    (hρ_zero : ∀ x ∈ frontier Ω, ρ x = 0) (hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1)
    (hstep : IsDiscreteMidpointStep Ω ρ Δt Re ε κ_B M M_s α ξ κ l_s q₁ q₂ qw₁ qw₂ S₀ φw η₀
      u₁ u₀ P_mid φ₁ φ₀ μ_mid lam_mid) :
    (1 / Re) * ∑ i : Fin N, ∫ x in Ω, μ_mid i x * (φ₁ i x - φ₀ i x) =
      (discreteCellEnergy Ω Re ε κ_B M_s α q₁ q₂ S₀ φ₁ -
        discreteCellEnergy Ω Re ε κ_B M_s α q₁ q₂ S₀ φ₀) +
      (discreteWallEnergy Ω Re α qw₁ qw₂ φw φ₁ -
        discreteWallEnergy Ω Re α qw₁ qw₂ φw φ₀) -
      (1 / Re) * ∑ i : Fin N, ∫ x,
        discreteBoundaryChemicalPotential Ω ρ ε κ_B M_s S₀ φ₁ φ₀ i x * (φ₁ i x - φ₀ i x)
          ∂(TauCeti.PDE.surfaceMeasure Ω) := by
  rcases hstep with ⟨_, hRe, hε, _, hS₀, _, _, _, _, hφw, hreg, _, _, _, hmu, _, _, _, hbc⟩
  rw [discreteCellEnergy_def, discreteCellEnergy_def, discreteWallEnergy_def,
    discreteWallEnergy_def]
  have hmaster := chemPotential_telescoping_master hd hΩ hρ_cd hRe hS₀ hφw
    (S₀ := S₀) (ε := ε) (κ_B := κ_B) (M_s := M_s) (α := α)
    (q₁ := q₁) (q₂ := q₂) (qw₁ := qw₁) (qw₂ := qw₂)
    (f₁ := fun i ↦ phaseCurvature ε (φ₁ i)) (f₀ := fun i ↦ phaseCurvature ε (φ₀ i))
    (μ_mid := μ_mid)
    (fun i ↦ ⟨(hreg i).1.of_le (by norm_num), (hreg i).2.1.of_le (by norm_num)⟩)
    (fun i ↦ ⟨(contDiff_phaseCurvature (k := 2) ε (hreg i).1).of_le (by norm_num),
      (contDiff_phaseCurvature (k := 2) ε (hreg i).2.1).of_le (by norm_num)⟩)
    fun i ↦ by
      have hbend := discreteBendingEnergy_identity hd hΩ hρ_cd hρ_pos hρ_zero hρ_norm
        hε (hreg i).1 (hreg i).2.1 (fun x hx ↦ (hbc i x hx).1)
      have hsurf := discreteSurfaceEnergy_identity hd hΩ hρ_cd hρ_pos hρ_zero hρ_norm
        hε ((hreg i).1.of_le (by norm_num)) ((hreg i).2.1.of_le (by norm_num))
      have hf1 := contDiff_phaseCurvature (k := 2) ε (hreg i).1
      have hf0 := contDiff_phaseCurvature (k := 2) ε (hreg i).2.1
      have hdiff : Continuous (fun x ↦ φ₁ i x - φ₀ i x) :=
        (hreg i).1.continuous.sub (hreg i).2.1.continuous
      have h1 := (hreg i).1.continuous; have h0 := (hreg i).2.1.continuous
      have hw := hφw.continuous
      have hlap_f := (contDiff_midpointFn hf1 hf0).continuous_laplacian
      have hm_c := (contDiff_midpointFn hf1 hf0).continuous
      have hlap_φ := (contDiff_midpointFn ((hreg i).1.of_le (by norm_num))
        ((hreg i).2.1.of_le (by norm_num))).continuous_laplacian
      have hg_cont : Continuous (discreteBendingVariation ε (φ₁ i) (φ₀ i)) := by
        rw [show discreteBendingVariation ε (φ₁ i) (φ₀ i) = fun x ↦
            -Laplacian.laplacian (midpointFn (phaseCurvature ε (φ₁ i))
              (phaseCurvature ε (φ₀ i))) x + (doubleWellDiscreteSecondDeriv (φ₁ i x) (φ₀ i x) /
              ε ^ 2) * midpointFn (phaseCurvature ε (φ₁ i)) (phaseCurvature ε (φ₀ i)) x from
          funext fun x ↦ discreteBendingVariation_def _ _ _ x]
        simp only [doubleWellDiscreteSecondDeriv_def]; fun_prop
      have hf_cont : Continuous (discretePhaseCurvature ε (φ₁ i) (φ₀ i)) := by
        rw [show discretePhaseCurvature ε (φ₁ i) (φ₀ i) = fun x ↦
            -ε * Laplacian.laplacian (midpointFn (φ₁ i) (φ₀ i)) x +
              doubleWellDiscreteDeriv (φ₁ i x) (φ₀ i x) / ε from
          funext fun x ↦ discretePhaseCurvature_def _ _ _ x]
        simp only [doubleWellDiscreteDeriv_def]; fun_prop
      have hts_cont : Continuous (fun x ↦
          telescopingMultiInteractionSlope q₁ q₂ (fun j ↦ φ₁ j x) (fun j ↦ φ₀ j x) i) := by
        simp only [telescopingMultiInteractionSlope_def]
        refine continuous_finsetSum _ fun j _ ↦ ?_
        have hi1 := (hreg i).1.continuous; have hi0 := (hreg i).2.1.continuous
        have hj1 := (hreg j).1.continuous; have hj0 := (hreg j).2.1.continuous; fun_prop
      let cM := M_s * (((surfaceAreaFunctional Ω ε (φ₁ i) +
        surfaceAreaFunctional Ω ε (φ₀ i)) / 2 - S₀ i) / S₀ i)
      have hi1 : IntegrableOn (fun x ↦
          κ_B * (discreteBendingVariation ε (φ₁ i) (φ₀ i) x * (φ₁ i x - φ₀ i x))) Ω :=
        (iOn_c hΩ (hg_cont.mul hdiff)).const_mul κ_B
      have hi2 : IntegrableOn (fun x ↦
          cM * (discretePhaseCurvature ε (φ₁ i) (φ₀ i) x * (φ₁ i x - φ₀ i x))) Ω :=
        (iOn_c hΩ (hf_cont.mul hdiff)).const_mul cM
      have hi3 : IntegrableOn (fun x ↦
          α * (telescopingMultiInteractionSlope q₁ q₂ (fun j ↦ φ₁ j x) (fun j ↦ φ₀ j x) i *
            (φ₁ i x - φ₀ i x))) Ω :=
        (iOn_c hΩ (hts_cont.mul hdiff)).const_mul α
      have hi4 : IntegrableOn (fun x ↦ α *
          (pairInteractionDiscreteSlope qw₁ qw₂ (φ₁ i x) (φ₀ i x) (φw x) * (φ₁ i x - φ₀ i x))) Ω :=
        iOn_c hΩ (by simp only [pairInteractionDiscreteSlope_def]; fun_prop)
      have hi_all : (∫ x in Ω, κ_B * (discreteBendingVariation ε (φ₁ i) (φ₀ i) x *
            (φ₁ i x - φ₀ i x)) + cM * (discretePhaseCurvature ε (φ₁ i) (φ₀ i) x *
            (φ₁ i x - φ₀ i x)) + α * (telescopingMultiInteractionSlope q₁ q₂
            (fun j ↦ φ₁ j x) (fun j ↦ φ₀ j x) i * (φ₁ i x - φ₀ i x)) +
            α * (pairInteractionDiscreteSlope qw₁ qw₂ (φ₁ i x) (φ₀ i x) (φw x) *
            (φ₁ i x - φ₀ i x))) =
          (∫ x in Ω, κ_B * (discreteBendingVariation ε (φ₁ i) (φ₀ i) x * (φ₁ i x - φ₀ i x))) +
          (∫ x in Ω, cM * (discretePhaseCurvature ε (φ₁ i) (φ₀ i) x * (φ₁ i x - φ₀ i x))) +
          (∫ x in Ω, α * (telescopingMultiInteractionSlope q₁ q₂ (fun j ↦ φ₁ j x)
            (fun j ↦ φ₀ j x) i * (φ₁ i x - φ₀ i x))) +
          (∫ x in Ω, α * (pairInteractionDiscreteSlope qw₁ qw₂ (φ₁ i x) (φ₀ i x) (φw x) *
            (φ₁ i x - φ₀ i x))) := by
        rw [integral_add (f := fun x ↦ κ_B * (discreteBendingVariation ε (φ₁ i) (φ₀ i) x *
              (φ₁ i x - φ₀ i x)) + cM * (discretePhaseCurvature ε (φ₁ i) (φ₀ i) x *
              (φ₁ i x - φ₀ i x)) + α * (telescopingMultiInteractionSlope q₁ q₂
              (fun j ↦ φ₁ j x) (fun j ↦ φ₀ j x) i * (φ₁ i x - φ₀ i x)))
            (g := fun x ↦ α * (pairInteractionDiscreteSlope qw₁ qw₂ (φ₁ i x) (φ₀ i x) (φw x) *
              (φ₁ i x - φ₀ i x))) ((hi1.add hi2).add hi3) hi4,
          integral_add (f := fun x ↦ κ_B * (discreteBendingVariation ε (φ₁ i) (φ₀ i) x *
              (φ₁ i x - φ₀ i x)) + cM * (discretePhaseCurvature ε (φ₁ i) (φ₀ i) x *
              (φ₁ i x - φ₀ i x)))
            (g := fun x ↦ α * (telescopingMultiInteractionSlope q₁ q₂
              (fun j ↦ φ₁ j x) (fun j ↦ φ₀ j x) i * (φ₁ i x - φ₀ i x))) (hi1.add hi2) hi3,
          integral_add (f := fun x ↦ κ_B * (discreteBendingVariation ε (φ₁ i) (φ₀ i) x *
              (φ₁ i x - φ₀ i x)))
            (g := fun x ↦ cM * (discretePhaseCurvature ε (φ₁ i) (φ₀ i) x *
              (φ₁ i x - φ₀ i x))) hi1 hi2]
      rw [setIntegral_congr_fun hΩ.isOpen.measurableSet
          (g := fun x ↦ κ_B * (discreteBendingVariation ε (φ₁ i) (φ₀ i) x * (φ₁ i x - φ₀ i x)) +
            cM * (discretePhaseCurvature ε (φ₁ i) (φ₀ i) x * (φ₁ i x - φ₀ i x)) +
            α * (telescopingMultiInteractionSlope q₁ q₂ (fun j ↦ φ₁ j x) (fun j ↦ φ₀ j x) i *
              (φ₁ i x - φ₀ i x)) +
            α * (pairInteractionDiscreteSlope qw₁ qw₂ (φ₁ i x) (φ₀ i x) (φw x) *
              (φ₁ i x - φ₀ i x)))
          (fun x hx ↦ by dsimp only [cM]; rw [hmu i x hx]; ring),
        hi_all, integral_const_mul, integral_const_mul, integral_const_mul,
        integral_const_mul, hbend, hsurf,
        setIntegral_congr_fun hΩ.isOpen.measurableSet
          (g := fun x ↦ (1 / (2 * ε)) * (phaseCurvature ε (φ₁ i) x ^ 2 -
            phaseCurvature ε (φ₀ i) x ^ 2)) fun _ _ ↦ rfl,
        integral_const_mul,
        integral_sub (by exact iOn_c hΩ (hf1.continuous.pow 2))
          (by exact iOn_c hΩ (hf0.continuous.pow 2))]
      dsimp only [cM]; simp only [div_eq_mul_inv]; ring
  rw [hmaster]; dsimp only [discreteBoundaryChemicalPotential]; ring

/-- **Intermediate Identity 3 (`\eqref{phit_dis}`)**: Cahn–Hilliard transport pairing. -/
theorem discretePhaseFieldPairing_eq (hd : 2 ≤ d) (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    (hρ_cd : ContDiff ℝ ∞ ρ) (hρ_pos : ∀ x ∈ Ω, 0 < ρ x)
    (hρ_zero : ∀ x ∈ frontier Ω, ρ x = 0) (hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1)
    (hstep : IsDiscreteMidpointStep Ω ρ Δt Re ε κ_B M M_s α ξ κ l_s q₁ q₂ qw₁ qw₂ S₀ φw η₀
      u₁ u₀ P_mid φ₁ φ₀ μ_mid lam_mid) :
    (1 / Re) * ∑ i : Fin N, (∫ x in Ω, μ_mid i x * (φ₁ i x - φ₀ i x)) +
      (Δt / Re) * ∑ i : Fin N, (∫ x in Ω,
        μ_mid i x * ⟪midpointVecFn u₁ u₀ x, gradient (midpointFn (φ₁ i) (φ₀ i)) x⟫_ℝ) =
      -(Δt / Re) * M * ∑ i : Fin N, (∫ x in Ω, ‖gradient (μ_mid i) x‖ ^ 2) := by
  rcases hstep with ⟨hΔt, hRe, _, _, _, hu₁, hu₀, _, _, _, hreg, _, _, hch, _, _, _, _, hbc⟩
  refine ch_weak_pairing_eq hΩ hΔt hRe (hu₁.of_le (by norm_num)) (hu₀.of_le (by norm_num))
    (fun i ↦ ⟨(hreg i).1.of_le (by norm_num), (hreg i).2.1.of_le (by norm_num)⟩)
    (fun i ↦ (hreg i).2.2.1.of_le (by norm_num)) fun i ↦ ?_
  have hgreen := greenFirstIdentity_outwardNormal hd hΩ hρ_cd hρ_pos hρ_zero hρ_norm
    (hreg i).2.2.1 ((hreg i).2.2.1.of_le (by norm_num))
  have hsurf0 : ∫ x, μ_mid i x * normalDeriv ρ (μ_mid i) x ∂(σ Ω) = 0 :=
    integral_eq_zero_of_ae (by
      filter_upwards [TauCeti.PDE.ae_surfaceMeasure_frontier Ω] with x hx
      change μ_mid i x * normalDeriv ρ (μ_mid i) x = 0; rw [(hbc i x hx).2.1, mul_zero])
  rw [hsurf0, add_zero] at hgreen
  rw [setIntegral_congr_fun hΩ.isOpen.measurableSet
      (g := fun x ↦ M * (Laplacian.laplacian (μ_mid i) x * μ_mid i x))
      fun x hx ↦ by rw [hch i x hx, mul_assoc],
    integral_const_mul, hgreen]; ring

/-- **Intermediate Identity 4 (`\eqref{lamda_dis}`)**: inextensibility multiplier pairing. -/
theorem discreteMultiplierPairing_eq (hd : 2 ≤ d) (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    (hρ_cd : ContDiff ℝ ∞ ρ) (hρ_pos : ∀ x ∈ Ω, 0 < ρ x)
    (hρ_zero : ∀ x ∈ frontier Ω, ρ x = 0) (hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1)
    (hstep : IsDiscreteMidpointStep Ω ρ Δt Re ε κ_B M M_s α ξ κ l_s q₁ q₂ qw₁ qw₂ S₀ φw η₀
      u₁ u₀ P_mid φ₁ φ₀ μ_mid lam_mid) :
    (Δt / Re) * ∑ i : Fin N, (∫ x in Ω, matContract
        (lam_mid i x • (surfaceDelta ε (φ₀ i) x • surfaceProj (gradient (φ₀ i) x)))
        (gradMat (midpointVecFn u₁ u₀) x)) -
      (Δt / Re) * ξ * ∑ i : Fin N, (∫ x in Ω,
        ε ^ 2 * (φ₀ i x) ^ 2 * ‖gradient (lam_mid i) x‖ ^ 2) = 0 := by
  rcases hstep with ⟨_, _, _, _, _, hu₁, hu₀, _, _, _, hreg, _, _, _, _, hinext, _, _, hbc⟩
  have hu_mid1 : ContDiff ℝ 1 (midpointVecFn u₁ u₀) :=
    (contDiff_midpointVecFn hu₁ hu₀).of_le (by norm_num)
  refine lam_weak_pairing_eq hΩ fun i ↦ ?_
  have hφ₀_2 : ContDiff ℝ 2 (φ₀ i) := (hreg i).2.1.of_le (by norm_num)
  have hlam_1 : ContDiff ℝ 1 (lam_mid i) := (hreg i).2.2.2.of_le (by norm_num)
  have ha_cd : ContDiff ℝ 1 (fun y ↦ (φ₀ i y) ^ 2) := (hφ₀_2.of_le (by norm_num)).pow 2
  have hibp := integral_div_scalar_smul_gradient hd hΩ hρ_cd hρ_pos hρ_zero hρ_norm
    ha_cd (hreg i).2.2.2 hlam_1
  have hsurf0 : ∫ x, lam_mid i x * (φ₀ i x) ^ 2 * normalDeriv ρ (lam_mid i) x ∂(σ Ω) = 0 :=
    integral_eq_zero_of_ae (by
      filter_upwards [TauCeti.PDE.ae_surfaceMeasure_frontier Ω] with x hx
      change lam_mid i x * (φ₀ i x) ^ 2 * normalDeriv ρ (lam_mid i) x = 0
      rw [(hbc i x hx).2.2.1, mul_zero])
  rw [hsurf0, add_zero] at hibp
  have hint1 : IntegrableOn (fun x ↦ matContract
      (surfaceDelta ε (φ₀ i) x • surfaceProj (gradient (φ₀ i) x))
      (gradMat (midpointVecFn u₁ u₀) x) * lam_mid i x) Ω :=
    (iOn_c hΩ (cont_tensionContract ε hlam_1 hφ₀_2 hu_mid1)).congr_fun
      (fun x _ ↦ by dsimp only; rw [matContract_smul_left, mul_comm]) hΩ.isOpen.measurableSet
  have hgrad_lam : ContDiff ℝ 1 (gradient (lam_mid i)) :=
    (InnerProductSpace.toDual ℝ (ESp d)).symm.contDiff.comp
      ((hreg i).2.2.2.fderiv_right (m := 1) (by norm_num))
  have hint2 : IntegrableOn (fun x ↦ (ξ * ε ^ 2) * (TauCeti.PDE.divVec
      (fun y ↦ (φ₀ i y) ^ 2 • gradient (lam_mid i) y) x * lam_mid i x)) Ω :=
    (iOn_c hΩ ((TauCeti.PDE.continuous_divVec (ha_cd.smul hgrad_lam)).mul
      (hreg i).2.2.2.continuous)).const_mul _
  have hsum0 : (∫ x in Ω, matContract (surfaceDelta ε (φ₀ i) x • surfaceProj (gradient (φ₀ i) x))
      (gradMat (midpointVecFn u₁ u₀) x) * lam_mid i x) +
      (ξ * ε ^ 2) * ∫ x in Ω, TauCeti.PDE.divVec (fun y ↦ (φ₀ i y) ^ 2 • gradient (lam_mid i) y) x *
        lam_mid i x = 0 := by
    rw [← integral_const_mul, ← integral_add hint1 hint2,
      setIntegral_congr_fun hΩ.isOpen.measurableSet (g := fun _ ↦ (0 : ℝ)) fun x hx ↦ by
        linear_combination lam_mid i x * hinext i x hx, integral_zero]
  rw [hibp] at hsum0; linarith

/-! ### Theorem 3.1, Non-Vacuity, and Nonlinearity Counterexample -/

/-- **Theorem 3.1 (`\label{energyTh_dis}`, Eq. `\eqref{energye3_dis}`)**: Every smooth solution of
the time-discrete midpoint scheme satisfies $\mathcal{E}_{total}^{n+1} - \mathcal{E}_{total}^n =
-\mathcal{D}_{dis}$. -/
theorem discreteTotalEnergy_sub_eq (hd : 2 ≤ d) (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    (hρ_cd : ContDiff ℝ ∞ ρ) (hρ_pos : ∀ x ∈ Ω, 0 < ρ x)
    (hρ_zero : ∀ x ∈ frontier Ω, ρ x = 0) (hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1)
    (hstep : IsDiscreteMidpointStep Ω ρ Δt Re ε κ_B M M_s α ξ κ l_s q₁ q₂ qw₁ qw₂ S₀ φw η₀
      u₁ u₀ P_mid φ₁ φ₀ μ_mid lam_mid) :
    discreteTotalEnergy Ω Re ε κ_B M_s α q₁ q₂ qw₁ qw₂ S₀ φw u₁ φ₁ -
      discreteTotalEnergy Ω Re ε κ_B M_s α q₁ q₂ qw₁ qw₂ S₀ φw u₀ φ₀ =
      -discreteDissipation Ω ρ Δt Re ε κ_B M M_s ξ κ l_s S₀ η₀ u₁ u₀ φ₁ φ₀ μ_mid lam_mid := by
  have hkin := discreteKineticPairing_eq hd hΩ hρ_cd hρ_pos hρ_zero hρ_norm hstep
  have hmu := discreteChemicalPotentialPairing_eq hd hΩ hρ_cd hρ_pos hρ_zero hρ_norm hstep
  have hphi := discretePhaseFieldPairing_eq hd hΩ hρ_cd hρ_pos hρ_zero hρ_norm hstep
  have hlam := discreteMultiplierPairing_eq hd hΩ hρ_cd hρ_pos hρ_zero hρ_norm hstep
  rcases hstep with ⟨hΔt, _, _, hκ, _, hu₁, hu₀, _, _, _, hreg, _, _, _, _, _, _, _, hbc⟩
  have hbd_rel := boundary_relax_sum_eq hd hΩ hρ_cd hΔt hκ (Re := Re)
    (L := discreteBoundaryChemicalPotential Ω ρ ε κ_B M_s S₀ φ₁ φ₀)
    ((contDiff_midpointVecFn (k := 2) hu₁ hu₀).of_le (by norm_num))
    (fun i ↦ cont_weakL hρ_cd ε κ_B M_s S₀ (fun k ↦ (hreg k).1.of_le (by norm_num))
      (fun k ↦ (hreg k).2.1.of_le (by norm_num))
      (fun k ↦ (contDiff_phaseCurvature (k := 2) ε (hreg k).1).of_le (by norm_num))
      (fun k ↦ (contDiff_phaseCurvature (k := 2) ε (hreg k).2.1).of_le (by norm_num)) i)
    (fun i ↦ ⟨(hreg i).1.of_le (by norm_num), (hreg i).2.1.of_le (by norm_num)⟩)
    (fun i x hx ↦ (hbc i x hx).2.2.2)
  rw [show (∑ i : Fin N, ∫ x in Ω,
        μ_mid i x * ⟪midpointVecFn u₁ u₀ x, gradient (midpointFn (φ₁ i) (φ₀ i)) x⟫_ℝ) =
      ∑ i : Fin N, ∫ x in Ω,
        μ_mid i x * ⟪gradient (midpointFn (φ₁ i) (φ₀ i)) x, midpointVecFn u₁ u₀ x⟫_ℝ from
    Finset.sum_congr rfl fun i _ ↦ setIntegral_congr_fun hΩ.isOpen.measurableSet fun _ _ ↦ by
      rw [real_inner_comm]] at hphi
  rw [discreteTotalEnergy_def, discreteTotalEnergy_def, discreteDissipation_def]
  simp only [div_eq_mul_inv] at hkin hmu hphi hlam hbd_rel ⊢
  linear_combination hkin - hmu + hphi - hlam + hbd_rel

/-- **Unconditional discrete energy stability** (Corollary of Theorem `\label{energyTh_dis}`):
for any $\Delta t \ge 0$ and physical parameters, $\mathcal{E}_{total}^{n+1} \le
\mathcal{E}_{total}^n$. -/
theorem discreteTotalEnergy_le (hd : 2 ≤ d) (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    (hρ_cd : ContDiff ℝ ∞ ρ) (hρ_pos : ∀ x ∈ Ω, 0 < ρ x)
    (hρ_zero : ∀ x ∈ frontier Ω, ρ x = 0) (hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1)
    (hΔt : 0 ≤ Δt) (hRe : 0 < Re) (hM : 0 ≤ M) (hξ : 0 ≤ ξ)
    (hκ : 0 < κ) (hls : 0 < l_s) (hη : ∀ x ∈ Ω, 0 ≤ η₀ x)
    (hstep : IsDiscreteMidpointStep Ω ρ Δt Re ε κ_B M M_s α ξ κ l_s q₁ q₂ qw₁ qw₂ S₀ φw η₀
      u₁ u₀ P_mid φ₁ φ₀ μ_mid lam_mid) :
    discreteTotalEnergy Ω Re ε κ_B M_s α q₁ q₂ qw₁ qw₂ S₀ φw u₁ φ₁ ≤
      discreteTotalEnergy Ω Re ε κ_B M_s α q₁ q₂ qw₁ qw₂ S₀ φw u₀ φ₀ := by
  have hsub := discreteTotalEnergy_sub_eq hd hΩ hρ_cd hρ_pos hρ_zero hρ_norm hstep
  have hdiss := discreteDissipation_nonneg hΩ hΔt hRe hM hξ hκ hls hη (ρ := ρ) (ε := ε)
    (κ_B := κ_B) (M_s := M_s) (S₀ := S₀) (u₁ := u₁) (u₀ := u₀) (φ₁ := φ₁) (φ₀ := φ₀)
    (μ_mid := μ_mid) (lam_mid := lam_mid)
  linarith

end DiscreteScheme

section MainDiscreteEnergyTheorem

/-- Joint non-vacuity witness for `IsDiscreteMidpointStep` on $B(0, 1) \subset \mathbb{R}^2$
with strictly positive parameters and a quiescent pure-phase vesicle state. -/
theorem isDiscreteMidpointStep_quiescent_witness :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
    let ρ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 - ‖x‖ ^ 2) / 2
    let u₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let P_mid : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 0
    let φ₀ : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ ↦ 1
    let μ_mid : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ ↦ 0
    let lam_mid : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ ↦ 0
    let φw : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ -1
    let η₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
    let S₀ : Fin 1 → ℝ := fun _ ↦ 1
    TauCeti.PDE.IsSmoothBoundedDomain Ω ∧ ContDiff ℝ ∞ ρ ∧
    (∀ x ∈ Ω, 0 < ρ x) ∧ (∀ x ∈ frontier Ω, ρ x = 0) ∧
    (∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1) ∧
    IsDiscreteMidpointStep Ω ρ 1 1 1 1 1 1 1 1 1 1 1 1 1 1 S₀ φw η₀
      u₀ u₀ P_mid φ₀ φ₀ μ_mid lam_mid := by
  intro Ω ρ u₀ P_mid φ₀ μ_mid lam_mid φw η₀ S₀
  have hΩ := TauCeti.PDE.isSmoothBoundedDomain_ball (0 : ESp 2) zero_lt_one
  have hnsq : ContDiff ℝ ∞ (fun x : ESp 2 ↦ ‖x‖ ^ 2) := by
    rw [show (fun x : ESp 2 ↦ ‖x‖ ^ 2) = fun x ↦ ⟪x, x⟫_ℝ from
      funext fun x ↦ (real_inner_self_eq_norm_sq _).symm]
    exact contDiff_id.inner ℝ contDiff_id
  have hfr_eq : ∀ x ∈ frontier Ω, ‖x‖ = 1 := fun x hx ↦ by
    have hcl : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using
      Metric.closure_ball_subset_closedBall (x := (0 : ESp 2)) (ε := 1) hx.1
    have hnot : ¬ ‖x‖ < 1 := fun hlt ↦
      hx.2 (hΩ.isOpen.interior_eq.symm ▸ (by simpa [Ω, Metric.mem_ball] using hlt))
    linarith
  have hgrad_ρ : ∀ x : ESp 2, gradient ρ x = -x := fun x ↦ by
    have hgn : gradient (fun y ↦ ‖y‖ ^ 2) x = (2 : ℝ) • x := by
      simpa only [sub_zero] using TauCeti.gradient_norm_sq_sub (0 : ESp 2) x
    have h1 : HasGradientAt (fun y : ESp 2 ↦ ‖y‖ ^ 2) ((2 : ℝ) • x) x := by
      rw [← hgn]; exact (hnsq.differentiable (by simp) x).hasGradientAt
    have hdiv := ((hasFDerivAt_const (1 : ℝ) x).fun_sub
      (hasGradientAt_iff_hasFDerivAt.mp h1)).const_mul (1 / 2 : ℝ)
    rw [show (fun y : ESp 2 ↦ (1 / 2 : ℝ) * (1 - ‖y‖ ^ 2)) = ρ from
      funext fun y ↦ by dsimp [ρ]; ring] at hdiv
    refine (hasGradientAt_iff_hasFDerivAt.mpr (hdiv.congr_fderiv ?_)).gradient
    ext v; simp [InnerProductSpace.toDual_apply_apply]
  have hgrad_c : ∀ (c : ℝ) (x : ESp 2), gradient (fun _ : ESp 2 ↦ c) x = 0 := fun c x ↦ by
    apply WithLp.ofLp_injective; ext i; change (gradient (fun _ ↦ c) x).ofLp i = 0; simp [gradient]
  have hlap_c : ∀ (c : ℝ) (x : ESp 2), Laplacian.laplacian (fun _ : ESp 2 ↦ c) x = 0 :=
    fun c x ↦ by
      rw [← TauCeti.PDE.divVec_gradient_eq_laplacian (contDiff_const.contDiffAt (x := x)),
        show gradient (fun _ : ESp 2 ↦ c) = fun _ ↦ 0 from funext (hgrad_c c),
        TauCeti.PDE.divVec_eq_sum_single (differentiableAt_const 0)]; simp
  have hcurv0 : ∀ x, phaseCurvature 1 (φ₀ 0) x = 0 := fun x ↦ by
    rw [phaseCurvature_def, hlap_c 1 x, doubleWellDeriv_one]; norm_num
  have hdcurv0 : ∀ x, discretePhaseCurvature 1 (φ₀ 0) (φ₀ 0) x = 0 := fun x ↦ by
    have hmid : midpointFn (φ₀ 0) (φ₀ 0) = fun _ ↦ 1 := by ext y; simp [midpointFn_def, φ₀]
    rw [discretePhaseCurvature_def, hmid, hlap_c 1 x, doubleWellDiscreteDeriv_diag,
      doubleWellDeriv_one]; norm_num
  have hfmid : midpointFn (phaseCurvature 1 (φ₀ 0)) (phaseCurvature 1 (φ₀ 0)) = fun _ ↦ 0 := by
    ext y; simp [midpointFn_def, hcurv0 y]
  have hφmid : midpointFn (φ₀ 0) (φ₀ 0) = fun _ ↦ 1 := by ext y; simp [midpointFn_def, φ₀]
  have humid : midpointVecFn u₀ u₀ = fun _ ↦ 0 := by ext y; simp [u₀]
  have hL0 : ∀ x, discreteBoundaryChemicalPotential Ω ρ 1 1 1 S₀ φ₀ φ₀ 0 x = 0 := fun x ↦ by
    rw [discreteBoundaryChemicalPotential_apply, hfmid, hφmid, normalDeriv_def, normalDeriv_def,
      hgrad_c 0 x, hgrad_c 1 x]; simp
  refine ⟨hΩ, (contDiff_const.sub hnsq).div_const 2,
    fun x hx ↦ by have hlt : ‖x‖ < 1 := by simpa [Ω, Metric.mem_ball] using hx
                  have hsq : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x]
                  change 0 < (1 - ‖x‖ ^ 2) / 2; linarith,
    fun x hx ↦ by change (1 - ‖x‖ ^ 2) / 2 = 0; rw [hfr_eq x hx]; norm_num,
    fun x hx ↦ by rw [hgrad_ρ x, norm_neg, hfr_eq x hx],
    one_ne_zero, one_ne_zero, one_ne_zero, one_ne_zero, fun _ ↦ one_ne_zero,
    contDiff_const, contDiff_const, contDiff_const, contDiff_const, contDiff_const,
    fun _ ↦ ⟨contDiff_const, contDiff_const, contDiff_const, contDiff_const⟩, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · intro x _
    have hT0 : (fun y ↦ (2 * η₀ y) • symmGradMat (midpointVecFn u₀ u₀) y +
        ∑ i : Fin 1, lam_mid i y • (surfaceDelta 1 (φ₀ i) y • surfaceProj (gradient (φ₀ i) y))) =
        fun _ ↦ 0 := by ext y a b; simp [humid, symmGradMat_apply, gradMat_apply, lam_mid]
    have hmd0 : matDiv (fun _ : ESp 2 ↦ (0 : Matrix (Fin 2) (Fin 2) ℝ)) x = 0 := by
      apply WithLp.ofLp_injective; ext a; simp [matDiv_apply]
    rw [hT0, hmd0]; simp [u₀, humid, TauCeti.PDE.directionalConvection_apply, μ_mid, P_mid]
  · intro x _; rw [humid, TauCeti.PDE.divVec_eq_sum_single (differentiableAt_const 0)]; simp
  · intro i x _; fin_cases i; simp [φ₀, u₀, hφmid, hgrad_c 1 x, μ_mid, hlap_c 0 x]
  · intro i x _; fin_cases i
    have hdb0 : discreteBendingVariation 1 (φ₀ 0) (φ₀ 0) x = 0 := by
      rw [discreteBendingVariation_def, hfmid, hlap_c 0 x]; simp
    simp [μ_mid, hdb0, hdcurv0 x, φ₀, φw, multiInteractionPartial_def, pairInteractionDeriv₁_def]
  · intro i x _; fin_cases i
    have hi0 : (fun j : Fin 1 ↦ j) ⟨0, by omega⟩ = 0 := rfl
    have hlam0 : (fun y ↦ (φ₀ 0 y) ^ 2 • gradient (lam_mid 0) y) = fun _ ↦ 0 := by
      ext y; simp [lam_mid]
    rw [hi0, hgrad_c 1 x, surfaceDelta_def, hgrad_c 1 x, norm_zero, matContract_def, hlam0,
      TauCeti.PDE.divVec_eq_sum_single (differentiableAt_const 0)]; simp
  · intro x _; simp [u₀, inner_zero_left]
  · intro x _
    have hT0 : (fun y ↦ matMulVec ((2 * η₀ y) • symmGradMat (midpointVecFn u₀ u₀) y +
        ∑ i : Fin 1, lam_mid i y • (surfaceDelta 1 (φ₀ i) y • surfaceProj (gradient (φ₀ i) y)))
        (outwardNormal ρ y)) = fun _ ↦ 0 := by
      apply funext; intro y; apply WithLp.ofLp_injective
      ext a; simp [humid, symmGradMat_apply, gradMat_apply, lam_mid]
    rw [hT0, Fin.sum_univ_one, hL0 x]; simp [humid, tangentialPart_def]
  · intro i x _; fin_cases i
    refine ⟨?_, by simp [normalDeriv_def, μ_mid], by simp [normalDeriv_def, lam_mid], ?_⟩
    · change midpointFn (phaseCurvature 1 (φ₀ 0)) (phaseCurvature 1 (φ₀ 0)) x = 0; rw [hfmid]
    · change 1 * ((φ₀ 0 x - φ₀ 0 x) / 1 +
        ⟪midpointVecFn u₀ u₀ x, surfaceGradient ρ (midpointFn (φ₀ 0) (φ₀ 0)) x⟫_ℝ) =
        -discreteBoundaryChemicalPotential Ω ρ 1 1 1 S₀ φ₀ φ₀ 0 x
      rw [hφmid, hL0 x]; simp [φ₀, u₀, surfaceGradient_def, normalDeriv_def, hgrad_c 1 x]

/-- Surface-area midpoint nonlinearity counterexample on $B(0, 1) \subset \mathbb{R}^2$
with $\varepsilon = 1$, $\phi_0 = 0$, $\phi_1 = 1$:
$S(\frac{1}{2}(\phi_1 + \phi_0)) \ne \frac{1}{2}(S(\phi_1) + S(\phi_0))$. -/
theorem surfaceAreaFunctional_midpoint_ne :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
    let φ₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 0
    let φ₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
    TauCeti.PDE.IsSmoothBoundedDomain Ω ∧ ContDiff ℝ 4 φ₀ ∧ ContDiff ℝ 4 φ₁ ∧
    (∀ x ∈ Ω, φ₀ x ∈ Set.Icc (-1 : ℝ) 1 ∧ φ₁ x ∈ Set.Icc (-1 : ℝ) 1) ∧
    surfaceAreaFunctional Ω 1 (midpointFn φ₁ φ₀) ≠
      (surfaceAreaFunctional Ω 1 φ₁ + surfaceAreaFunctional Ω 1 φ₀) / 2 := by
  intro Ω φ₀ φ₁
  have hΩ := TauCeti.PDE.isSmoothBoundedDomain_ball (0 : ESp 2) zero_lt_one
  have hgrad_c : ∀ (c : ℝ) (x : ESp 2), gradient (fun _ : ESp 2 ↦ c) x = 0 := fun c x ↦ by
    apply WithLp.ofLp_injective; ext i; change (gradient (fun _ ↦ c) x).ofLp i = 0; simp [gradient]
  have hS_c : ∀ c : ℝ, surfaceAreaFunctional Ω 1 (fun _ : ESp 2 ↦ c) =
      volume.real Ω * (doubleWell c / 1) := fun c ↦ by
    rw [surfaceAreaFunctional_def,
      setIntegral_congr_fun hΩ.isOpen.measurableSet fun x _ ↦ by
        rw [surfaceAreaDensity_def, hgrad_c c x, norm_zero],
      MeasureTheory.setIntegral_const, smul_eq_mul]; ring
  have hvol_pos : 0 < volume.real Ω := ENNReal.toReal_pos
    (Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self zero_lt_one⟩).ne'
    Metric.isBounded_ball.measure_lt_top.ne
  refine ⟨hΩ, contDiff_const, contDiff_const, fun x _ ↦ ⟨by simp [φ₀], by simp [φ₁]⟩, ?_⟩
  rw [show midpointFn φ₁ φ₀ = fun _ ↦ (1 / 2 : ℝ) by ext x; simp [midpointFn_def, φ₁, φ₀],
    hS_c (1 / 2 : ℝ), hS_c 1, hS_c 0, doubleWell_def, doubleWell_def, doubleWell_def]
  intro heq
  have hne : (volume.real Ω) * (((1 / 2 : ℝ) ^ 2 - 1) ^ 2 / 4 / 1) ≠
      ((volume.real Ω) * (((1 : ℝ) ^ 2 - 1) ^ 2 / 4 / 1) +
        (volume.real Ω) * (((0 : ℝ) ^ 2 - 1) ^ 2 / 4 / 1)) / 2 := by nlinarith
  exact hne heq

/-- Counterexample on $B(0, 1) \subset \mathbb{R}^2$ ($N = 2$) showing that placing the phase sum
inside the boundary norm (`\eqref{energye3_dis}`, line 682) differs from the sum of squared norms
$\sum_{i=1}^N \|L_i\|_{L^2(\partial\Omega)}^2$. -/
theorem boundaryNorm_sum_sq_ne :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
    let L : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ ↦ 1
    (∫ x, (∑ i : Fin 2, L i x) ^ 2 ∂(TauCeti.PDE.surfaceMeasure Ω)) ≠
      ∑ i : Fin 2, ∫ x, L i x ^ 2 ∂(TauCeti.PDE.surfaceMeasure Ω) := by
  intro Ω L
  have hΩ := TauCeti.PDE.isSmoothBoundedDomain_ball (0 : ESp 2) zero_lt_one
  let x₀ : ESp 2 := WithLp.toLp 2 ![1, 0]
  have hx₀ : x₀ ∈ frontier Ω := by
    rw [frontier_ball (0 : ESp 2) one_ne_zero]; simp [x₀, EuclideanSpace.norm_eq]
  have hpos := TauCeti.PDE.surfaceMeasure_ball_pos (by norm_num : 2 ≤ 2) hΩ hx₀ zero_lt_one
  have htop := TauCeti.PDE.surfaceMeasure_lt_top (by norm_num : 2 ≤ 2) hΩ
  have harea_pos : 0 < (σ Ω).real Set.univ :=
    ENNReal.toReal_pos (lt_of_lt_of_le hpos (measure_mono (Set.subset_univ _))).ne' htop.ne
  have hint_c : ∀ c : ℝ, ∫ _ : ESp 2, c ∂(σ Ω) = (σ Ω).real Set.univ * c := fun c ↦ by
    rw [MeasureTheory.integral_const, smul_eq_mul]
  simp only [Fin.sum_univ_two, L]
  rw [show (fun _ : ESp 2 ↦ ((1 : ℝ) + 1) ^ 2) = fun _ ↦ (4 : ℝ) by ext; norm_num,
    show (fun _ : ESp 2 ↦ (1 : ℝ) ^ 2) = fun _ ↦ (1 : ℝ) by ext; norm_num,
    hint_c 4, hint_c 1]
  linarith

end MainDiscreteEnergyTheorem

end Papers.arxiv_2205_07190
