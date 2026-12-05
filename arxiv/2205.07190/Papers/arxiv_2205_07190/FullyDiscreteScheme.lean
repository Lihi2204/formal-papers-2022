module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lingyue Shen, Ping Lin, Zhiliang Xu, Shixin Xu, "Thermodynamically Consistent Diffuse Interface
Model for Cell Adhesion and Aggregation", arXiv:2205.07190, https://arxiv.org/abs/2205.07190v1.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2205_07190.DiscreteEnergyLaw

import Mathlib.Tactic.Ring

/-!
# Fully Discrete $C^0$ Finite Element Scheme and Optical Tweezers (Sections 3.2 & 4.1)

Formalizes Section 3.2 and Section 4.1 of `arXiv:2205.07190` (`\eqref{sys_nd_fully_dis_weak}`,
lines 746–769, and the optical-tweezers benchmark force, lines 780–795):
* `IsFullyDiscreteWeakStep` and `fullyDiscreteWeakStep_energy_law`: mixed $C^0$ finite element
  formulation with auxiliary curvature variable $f_{i,h}$ and discrete energy law
  $\mathcal{E}_{total,h}^{n+1} - \mathcal{E}_{total,h}^n = -\mathcal{D}_{dis,h}$.
* `opticalTweezersPotential`, `opticalTweezersForce`, and
  `opticalTweezersForce_eq_zero_of_disjoint_support`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped BigOperators ContDiff InnerProductSpace Topology

namespace Papers.arxiv_2205_07190

/-! ### Fully Discrete $C^0$ Finite Element Scheme and Optical Tweezers (Sections 3.2 & 4.1) -/

section FullyDiscreteAndTweezers

private abbrev σ_fd {d : ℕ} := @TauCeti.PDE.surfaceMeasure d
variable {d N : ℕ}

/-- Fully discrete $C^0$ finite element weak formulation (Section 3.2,
Eq. `\eqref{sys_nd_fully_dis_weak}`, lines 751–766) on subspaces
$V_{\mathbf{u}}, V_\phi, V_\mu, V_\lambda, V_P$. -/
def IsFullyDiscreteWeakStep
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (Vu : Submodule ℝ (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)))
    (Vφ Vμ Vlam VP : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ))
    (Δt Re ε κ_B M M_s α ξ κ l_s q₁ q₂ qw₁ qw₂ : ℝ) (S₀ : Fin N → ℝ)
    (φw η₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u₁ u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (P_mid : EuclideanSpace ℝ (Fin d) → ℝ)
    (φ₁ φ₀ f₁ f₀ μ_mid lam_mid : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  Δt ≠ 0 ∧ Re ≠ 0 ∧ ε ≠ 0 ∧ κ ≠ 0 ∧ (∀ i : Fin N, S₀ i ≠ 0) ∧
  u₁ ∈ Vu ∧ u₀ ∈ Vu ∧ P_mid ∈ VP ∧ ContDiff ℝ 1 η₀ ∧ ContDiff ℝ 1 φw ∧
  (∀ v ∈ Vu, ContDiff ℝ 1 v ∧ (∀ x ∈ frontier Ω, ⟪v x, outwardNormal ρ x⟫_ℝ = 0)) ∧
  (∀ q ∈ VP, ContDiff ℝ 1 q) ∧ (∀ ψ ∈ Vφ, ContDiff ℝ 1 ψ) ∧
  (∀ ψ ∈ Vμ, ContDiff ℝ 1 ψ) ∧ (∀ ψ ∈ Vlam, ContDiff ℝ 1 ψ) ∧
  (∀ x ∈ Ω, TauCeti.PDE.divVec (midpointVecFn u₁ u₀) x = 0) ∧
  (∀ i : Fin N, φ₁ i ∈ Vφ ∧ φ₀ i ∈ Vφ ∧ f₁ i ∈ Vφ ∧ f₀ i ∈ Vφ ∧ μ_mid i ∈ Vμ ∧ lam_mid i ∈ Vlam) ∧
  (∀ v ∈ Vu, ∫ x in Ω, ⟪Δt⁻¹ • (u₁ x - u₀ x) +
        TauCeti.PDE.directionalConvection (midpointVecFn u₁ u₀) (midpointVecFn u₁ u₀) x +
        (1 / Re) • gradient P_mid x, v x⟫_ℝ =
      -(1 / Re) * (∫ x in Ω, matContract ((2 * η₀ x) • symmGradMat (midpointVecFn u₁ u₀) x)
          (gradMat v x)) +
      (1 / Re) * ∑ i : Fin N, (∫ x in Ω,
          μ_mid i x * ⟪gradient (midpointFn (φ₁ i) (φ₀ i)) x, v x⟫_ℝ) -
      (1 / Re) * ∑ i : Fin N, (∫ x in Ω, matContract
          (lam_mid i x • (surfaceDelta ε (φ₀ i) x • surfaceProj (gradient (φ₀ i) x)))
          (gradMat v x)) +
      (1 / Re) * (∫ x, ⟪matMulVec ((2 * η₀ x) • symmGradMat (midpointVecFn u₁ u₀) x +
            ∑ i : Fin N, lam_mid i x • (surfaceDelta ε (φ₀ i) x • surfaceProj (gradient (φ₀ i) x)))
          (outwardNormal ρ x), v x⟫_ℝ ∂(σ_fd Ω))) ∧
  (∀ q ∈ VP, ∫ x in Ω, TauCeti.PDE.divVec (midpointVecFn u₁ u₀) x * q x = 0) ∧
  (∀ i : Fin N, ∀ ψ ∈ Vμ, ∫ x in Ω, ((φ₁ i x - φ₀ i x) / Δt +
        ⟪midpointVecFn u₁ u₀ x, gradient (midpointFn (φ₁ i) (φ₀ i)) x⟫_ℝ) * ψ x =
      -M * ∫ x in Ω, ⟪gradient (μ_mid i) x, gradient ψ x⟫_ℝ) ∧
  (∀ i : Fin N, ∀ χ ∈ Vφ, ∫ x in Ω, μ_mid i x * χ x =
      κ_B * ((∫ x in Ω, (doubleWellDiscreteSecondDeriv (φ₁ i x) (φ₀ i x) / ε ^ 2) *
          midpointFn (f₁ i) (f₀ i) x * χ x) +
        (∫ x in Ω, ⟪gradient (midpointFn (f₁ i) (f₀ i)) x, gradient χ x⟫_ℝ)) +
      M_s * (((surfaceAreaFunctional Ω ε (φ₁ i) + surfaceAreaFunctional Ω ε (φ₀ i)) / 2 -
        S₀ i) / S₀ i) * ((∫ x in Ω, (doubleWellDiscreteDeriv (φ₁ i x) (φ₀ i x) / ε) * χ x) +
          ε * (∫ x in Ω, ⟪gradient (midpointFn (φ₁ i) (φ₀ i)) x, gradient χ x⟫_ℝ)) +
      α * (∫ x in Ω, telescopingMultiInteractionSlope q₁ q₂ (fun j ↦ φ₁ j x)
        (fun j ↦ φ₀ j x) i * χ x) +
      α * (∫ x in Ω, pairInteractionDiscreteSlope qw₁ qw₂ (φ₁ i x) (φ₀ i x) (φw x) * χ x) -
      (∫ x, weakBoundaryChemicalPotential Ω ρ ε κ_B M_s S₀ φ₁ φ₀ f₁ f₀ i x * χ x ∂(σ_fd Ω))) ∧
  (∀ i : Fin N, ∀ ζ ∈ Vφ,
    (∫ x in Ω, f₁ i x * ζ x = ε * (∫ x in Ω, ⟪gradient (φ₁ i) x, gradient ζ x⟫_ℝ) +
      (1 / ε) * (∫ x in Ω, doubleWellDeriv (φ₁ i x) * ζ x) -
      ∫ x, ε * normalDeriv ρ (φ₁ i) x * ζ x ∂(σ_fd Ω)) ∧
    (∫ x in Ω, f₀ i x * ζ x = ε * (∫ x in Ω, ⟪gradient (φ₀ i) x, gradient ζ x⟫_ℝ) +
      (1 / ε) * (∫ x in Ω, doubleWellDeriv (φ₀ i x) * ζ x) -
      ∫ x, ε * normalDeriv ρ (φ₀ i) x * ζ x ∂(σ_fd Ω))) ∧
  (∀ i : Fin N, ∀ Θ ∈ Vlam, (∫ x in Ω, matContract
        (surfaceDelta ε (φ₀ i) x • surfaceProj (gradient (φ₀ i) x))
        (gradMat (midpointVecFn u₁ u₀) x) * Θ x) -
      ξ * ε ^ 2 * (∫ x in Ω, (φ₀ i x) ^ 2 * ⟪gradient (lam_mid i) x, gradient Θ x⟫_ℝ) +
      ξ * ε ^ 2 * (∫ x, (φ₀ i x) ^ 2 * normalDeriv ρ (lam_mid i) x * Θ x ∂(σ_fd Ω)) = 0) ∧
  (∀ x ∈ frontier Ω, -l_s⁻¹ • tangentialPart ρ (midpointVecFn u₁ u₀) x =
      tangentialPart ρ (fun y ↦ matMulVec
          ((2 * η₀ y) • symmGradMat (midpointVecFn u₁ u₀) y +
            ∑ i : Fin N, lam_mid i y • (surfaceDelta ε (φ₀ i) y • surfaceProj (gradient (φ₀ i) y)))
          (outwardNormal ρ y)) x -
        ∑ i : Fin N, weakBoundaryChemicalPotential Ω ρ ε κ_B M_s S₀ φ₁ φ₀ f₁ f₀ i x •
          surfaceGradient ρ (midpointFn (φ₁ i) (φ₀ i)) x) ∧
  (∀ i : Fin N, ∀ x ∈ frontier Ω, f₁ i x = 0 ∧ f₀ i x = 0 ∧ normalDeriv ρ (lam_mid i) x = 0 ∧
    κ * ((φ₁ i x - φ₀ i x) / Δt +
      ⟪midpointVecFn u₁ u₀ x, surfaceGradient ρ (midpointFn (φ₁ i) (φ₀ i)) x⟫_ℝ) =
      -weakBoundaryChemicalPotential Ω ρ ε κ_B M_s S₀ φ₁ φ₀ f₁ f₀ i x)

/-- **Fully discrete $C^0$ finite element energy law (Section 3.2)**:
$\mathcal{E}_{total,h}^{n+1} - \mathcal{E}_{total,h}^n = -\mathcal{D}_{dis,h}$. -/
theorem fullyDiscreteWeakStep_energy_law (hd : 2 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ Ω, 0 < ρ x) (hρ_zero : ∀ x ∈ frontier Ω, ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1)
    {Vu : Submodule ℝ (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))}
    {Vφ Vμ Vlam VP : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)}
    {Δt Re ε κ_B M M_s α ξ κ l_s q₁ q₂ qw₁ qw₂ : ℝ} {S₀ : Fin N → ℝ}
    {φw η₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {u₁ u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {P_mid : EuclideanSpace ℝ (Fin d) → ℝ}
    {φ₁ φ₀ f₁ f₀ μ_mid lam_mid : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hstep : IsFullyDiscreteWeakStep Ω ρ Vu Vφ Vμ Vlam VP Δt Re ε κ_B M M_s α ξ κ l_s
      q₁ q₂ qw₁ qw₂ S₀ φw η₀ u₁ u₀ P_mid φ₁ φ₀ f₁ f₀ μ_mid lam_mid) :
    weakTotalEnergy Ω Re ε κ_B M_s α q₁ q₂ qw₁ qw₂ S₀ φw u₁ φ₁ f₁ -
      weakTotalEnergy Ω Re ε κ_B M_s α q₁ q₂ qw₁ qw₂ S₀ φw u₀ φ₀ f₀ =
      -weakDissipation Ω ρ Δt Re ε κ_B M M_s ξ κ l_s S₀ η₀ u₁ u₀ φ₁ φ₀ f₁ f₀ μ_mid lam_mid := by
  rcases hstep with ⟨hΔt, hRe, hε, hκ, hS₀, hu₁_mem, hu₀_mem, hP_mem, _, hφw,
    hVu_reg, hVP_reg, hVφ_reg, hVμ_reg, _, hdiv, hspaces,
    hw_mom, _, hw_ch, hw_mu, hw_f, hw_lam, hslip, hbc⟩
  have hu_mid_mem : midpointVecFn u₁ u₀ ∈ Vu := by
    rw [midpointVecFn_def]; exact Vu.smul_mem (1 / 2 : ℝ) (Vu.add_mem hu₁_mem hu₀_mem)
  have hu_mid1 := (hVu_reg _ hu_mid_mem).1
  have hnopen := (hVu_reg _ hu_mid_mem).2
  have hL_cont : ∀ i, Continuous (weakBoundaryChemicalPotential Ω ρ ε κ_B M_s S₀ φ₁ φ₀ f₁ f₀ i) :=
    fun i ↦ cont_weakL hρ_cd ε κ_B M_s S₀ (fun k ↦ hVφ_reg _ (hspaces k).1)
      (fun k ↦ hVφ_reg _ (hspaces k).2.1) (fun k ↦ hVφ_reg _ (hspaces k).2.2.1)
      (fun k ↦ hVφ_reg _ (hspaces k).2.2.2.1) i
  have hkin_step := kinetic_weak_pairing_eq hd hΩ hρ_cd hρ_pos hρ_zero hρ_norm hΔt
    (hVu_reg _ hu₁_mem).1 (hVu_reg _ hu₀_mem).1 (hVP_reg _ hP_mem) hL_cont
    (fun i ↦ ⟨hVφ_reg _ (hspaces i).1, hVφ_reg _ (hspaces i).2.1⟩) hdiv hnopen hslip
    (hw_mom (midpointVecFn u₁ u₀) hu_mid_mem)
  have hch_step := ch_weak_pairing_eq hΩ hΔt hRe (hVu_reg _ hu₁_mem).1 (hVu_reg _ hu₀_mem).1
    (fun i ↦ ⟨hVφ_reg _ (hspaces i).1, hVφ_reg _ (hspaces i).2.1⟩)
    (fun i ↦ hVμ_reg _ (hspaces i).2.2.2.2.1) fun i ↦ hw_ch i (μ_mid i) (hspaces i).2.2.2.2.1
  have hlam_step := lam_weak_pairing_eq hΩ (Δt := Δt) (Re := Re) fun i ↦ by
    have hw := hw_lam i (lam_mid i) (hspaces i).2.2.2.2.2
    have hsurf0 : (∫ x, (φ₀ i x) ^ 2 * normalDeriv ρ (lam_mid i) x * lam_mid i x ∂(σ_fd Ω)) = 0 :=
      integral_eq_zero_of_ae (by
        filter_upwards [TauCeti.PDE.ae_surfaceMeasure_frontier Ω] with x hx
        change (φ₀ i x) ^ 2 * normalDeriv ρ (lam_mid i) x * lam_mid i x = 0
        rw [(hbc i x hx).2.2.1, mul_zero, zero_mul])
    rw [hsurf0, mul_zero, add_zero] at hw; exact hw
  have hmu_step := chemPotential_telescoping_master hd hΩ hρ_cd hRe hS₀ hφw
    (S₀ := S₀) (ε := ε) (κ_B := κ_B) (M_s := M_s) (α := α)
    (q₁ := q₁) (q₂ := q₂) (qw₁ := qw₁) (qw₂ := qw₂) (f₁ := f₁) (f₀ := f₀) (μ_mid := μ_mid)
    (fun i ↦ ⟨hVφ_reg _ (hspaces i).1, hVφ_reg _ (hspaces i).2.1⟩)
    (fun i ↦ ⟨hVφ_reg _ (hspaces i).2.2.1, hVφ_reg _ (hspaces i).2.2.2.1⟩)
    fun i ↦ by
      have hw4 := hw_mu i (φ₁ i - φ₀ i) (Vφ.sub_mem (hspaces i).1 (hspaces i).2.1)
      have hfmid_mem : midpointFn (f₁ i) (f₀ i) ∈ Vφ := by
        convert Vφ.smul_mem (1 / 2 : ℝ) (Vφ.add_mem (hspaces i).2.2.1 (hspaces i).2.2.2.1)
        ext x; simp [midpointFn_def]; ring
      obtain ⟨hbend_weak, hsurf_weak⟩ := weak_bend_surf_id hΩ hε
        (hVφ_reg _ (hspaces i).1) (hVφ_reg _ (hspaces i).2.1)
        (hVφ_reg _ (hspaces i).2.2.1) (hVφ_reg _ (hspaces i).2.2.2.1)
        (fun x hx ↦ ⟨(hbc i x hx).1, (hbc i x hx).2.1⟩)
        (hw_f i (midpointFn (f₁ i) (f₀ i)) hfmid_mem)
      have hsub_fn : (fun y ↦ φ₁ i y - φ₀ i y) = φ₁ i - φ₀ i := rfl
      rw [hsub_fn] at hbend_weak hsurf_weak
      dsimp only [Pi.sub_apply] at hw4
      have hL := weakL_integral_split hd hΩ hρ_cd ε κ_B M_s S₀ i
        (hVφ_reg _ (hspaces i).1) (hVφ_reg _ (hspaces i).2.1)
        (hVφ_reg _ (hspaces i).2.2.1) (hVφ_reg _ (hspaces i).2.2.2.1)
      rw [hbend_weak, hsurf_weak, hL] at hw4; rw [hw4]; ring
  have hbd_rel := boundary_relax_sum_eq hd hΩ hρ_cd hΔt hκ (Re := Re)
    (L := weakBoundaryChemicalPotential Ω ρ ε κ_B M_s S₀ φ₁ φ₀ f₁ f₀) hu_mid1 hL_cont
    (fun i ↦ ⟨hVφ_reg _ (hspaces i).1, hVφ_reg _ (hspaces i).2.1⟩)
    (fun i x hx ↦ (hbc i x hx).2.2.2)
  rw [show (∑ i : Fin N, ∫ x in Ω,
        μ_mid i x * ⟪midpointVecFn u₁ u₀ x, gradient (midpointFn (φ₁ i) (φ₀ i)) x⟫_ℝ) =
      ∑ i : Fin N, ∫ x in Ω,
        μ_mid i x * ⟪gradient (midpointFn (φ₁ i) (φ₀ i)) x, midpointVecFn u₁ u₀ x⟫_ℝ from
    Finset.sum_congr rfl fun i _ ↦ setIntegral_congr_fun hΩ.isOpen.measurableSet fun _ _ ↦ by
      rw [real_inner_comm]] at hch_step
  rw [weakTotalEnergy_def, weakTotalEnergy_def, discreteWallEnergy_def, discreteWallEnergy_def,
    weakDissipation_def]
  simp only [div_eq_mul_inv] at hkin_step hch_step hmu_step hlam_step hbd_rel ⊢
  linear_combination hkin_step - hmu_step + hch_step - hlam_step + hbd_rel

/-- Optical-tweezers interaction energy density (Section 4.1):
$H_{tw}(\phi, \phi_{tw}) = Q_{tw_1}(\phi+1)^2(\phi_{tw}+1)^2
- Q_{tw_2}(\phi^2-1)^2(\phi_{tw}^2-1)^2$. -/
@[expose] def opticalTweezersPotential (Qtw₁ Qtw₂ : ℝ)
    (φ φtw : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  pairInteraction Qtw₁ Qtw₂ (φ x) (φtw x)

theorem opticalTweezersPotential_def (Qtw₁ Qtw₂ : ℝ)
    (φ φtw : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    opticalTweezersPotential Qtw₁ Qtw₂ φ φtw x = pairInteraction Qtw₁ Qtw₂ (φ x) (φtw x) := rfl

/-- Optical-tweezers stretching force
$\mathbf{F} = \int_\Omega \partial_\phi H_{tw}(\phi,\phi_{tw})\nabla\phi\,d\mathbf{x}$. -/
@[expose] def opticalTweezersForce (Ω : Set (EuclideanSpace ℝ (Fin d))) (Qtw₁ Qtw₂ : ℝ)
    (φ φtw : EuclideanSpace ℝ (Fin d) → ℝ) : EuclideanSpace ℝ (Fin d) :=
  ∫ x in Ω, pairInteractionDeriv₁ Qtw₁ Qtw₂ (φ x) (φtw x) • gradient φ x

theorem opticalTweezersForce_def (Ω : Set (EuclideanSpace ℝ (Fin d))) (Qtw₁ Qtw₂ : ℝ)
    (φ φtw : EuclideanSpace ℝ (Fin d) → ℝ) :
    opticalTweezersForce Ω Qtw₁ Qtw₂ φ φtw =
      ∫ x in Ω, pairInteractionDeriv₁ Qtw₁ Qtw₂ (φ x) (φtw x) • gradient φ x := rfl

/-- Stretching force vanishes identically when $\phi = -1$ or $\phi_{tw} = -1$ on $\Omega$. -/
theorem opticalTweezersForce_eq_zero_of_disjoint_support
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω) (Qtw₁ Qtw₂ : ℝ)
    {φ φtw : EuclideanSpace ℝ (Fin d) → ℝ} (hdisj : ∀ x ∈ Ω, φ x = -1 ∨ φtw x = -1) :
    opticalTweezersForce Ω Qtw₁ Qtw₂ φ φtw = 0 := by
  rw [opticalTweezersForce_def, setIntegral_congr_fun hΩ fun x hx ↦ ?_, integral_zero]
  rcases hdisj x hx with h1 | h2
  · have hd0 : pairInteractionDeriv₁ Qtw₁ Qtw₂ (-1) (φtw x) = 0 := by
      rw [pairInteractionDeriv₁_def]; ring
    rw [h1, hd0, zero_smul]
  · have hd0 : pairInteractionDeriv₁ Qtw₁ Qtw₂ (φ x) (-1) = 0 := by
      rw [pairInteractionDeriv₁_def]; ring
    rw [h2, hd0, zero_smul]

/-- Joint non-vacuity witness for `IsFullyDiscreteWeakStep` on
$\Omega = B(0,1) \subset \mathbb{R}^2$ ($N = 1$, $\rho(x) = \frac{1}{2}(1 - \|x\|^2)$)
with explicit finite-dimensional subspaces $V_{\mathbf{u}} = \{0\}$ and
$V_\phi = V_\mu = V_\lambda = V_P = \mathrm{span}\{1\}$ and quiescent cell state
$\phi_1 = \phi_0 \equiv 1$, $\phi_w \equiv -1$. -/
theorem isFullyDiscreteWeakStep_quiescent_witness :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
    let ρ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 - ‖x‖ ^ 2) / 2
    let Vu : Submodule ℝ (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) := ⊥
    let V1 : Submodule ℝ (EuclideanSpace ℝ (Fin 2) → ℝ) :=
      Submodule.span ℝ {fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)}
    let S₀ : Fin 1 → ℝ := fun _ ↦ 1
    let φw : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ -1
    let η₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
    let u₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let P_mid : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 0
    let φ₀ : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ ↦ 1
    let f₀ : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ ↦ 0
    let μ_mid : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ ↦ 0
    let lam_mid : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ ↦ 0
    TauCeti.PDE.IsSmoothBoundedDomain Ω ∧ ContDiff ℝ ∞ ρ ∧
    (∀ x ∈ Ω, 0 < ρ x) ∧ (∀ x ∈ frontier Ω, ρ x = 0) ∧
    (∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1) ∧
    IsFullyDiscreteWeakStep Ω ρ Vu V1 V1 V1 V1 1 1 1 1 1 1 1 1 1 1 1 1 1 1
      S₀ φw η₀ u₀ u₀ P_mid φ₀ φ₀ f₀ f₀ μ_mid lam_mid := by
  intro Ω ρ Vu V1 S₀ φw η₀ u₀ P_mid φ₀ f₀ μ_mid lam_mid
  have hΩ := TauCeti.PDE.isSmoothBoundedDomain_ball (0 : EuclideanSpace ℝ (Fin 2)) zero_lt_one
  have hnsq : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) := by
    rw [show (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) = fun x ↦ ⟪x, x⟫_ℝ from
      funext fun x ↦ (real_inner_self_eq_norm_sq _).symm]
    exact contDiff_id.inner ℝ contDiff_id
  have hfr_eq : ∀ x ∈ frontier Ω, ‖x‖ = 1 := fun x hx ↦ by
    have hcl : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using
      Metric.closure_ball_subset_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2))) (ε := 1) hx.1
    have hnot : ¬ ‖x‖ < 1 := fun hlt ↦
      hx.2 (hΩ.isOpen.interior_eq.symm ▸ (by simpa [Ω, Metric.mem_ball] using hlt))
    linarith
  have hgrad_ρ : ∀ x : EuclideanSpace ℝ (Fin 2), gradient ρ x = -x := fun x ↦ by
    have hgn : gradient (fun y ↦ ‖y‖ ^ 2) x = (2 : ℝ) • x := by
      simpa only [sub_zero] using TauCeti.gradient_norm_sq_sub (0 : EuclideanSpace ℝ (Fin 2)) x
    have h1 : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) ((2 : ℝ) • x) x := by
      rw [← hgn]; exact (hnsq.differentiable (by simp) x).hasGradientAt
    have hdiv := ((hasFDerivAt_const (1 : ℝ) x).fun_sub
      (hasGradientAt_iff_hasFDerivAt.mp h1)).const_mul (1 / 2 : ℝ)
    rw [show (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * (1 - ‖y‖ ^ 2)) = ρ from
      funext fun y ↦ by dsimp [ρ]; ring] at hdiv
    refine (hasGradientAt_iff_hasFDerivAt.mpr (hdiv.congr_fderiv ?_)).gradient
    ext v; simp [InnerProductSpace.toDual_apply_apply]
  have hgrad_c : ∀ (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)),
      gradient (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c) x = 0 := fun c x ↦ by
    apply WithLp.ofLp_injective; ext i
    change (gradient (fun _ ↦ c) x).ofLp i = 0; simp [gradient]
  have hV1_cd : ∀ ψ ∈ V1, ContDiff ℝ 1 ψ := fun ψ hψ ↦ by
    rw [Submodule.mem_span_singleton] at hψ
    rcases hψ with ⟨c, rfl⟩
    exact (contDiff_const (c := c)).smul contDiff_const
  have humid : midpointVecFn u₀ u₀ = fun _ ↦ 0 := by ext x; simp [u₀]
  have hφmid : midpointFn (φ₀ 0) (φ₀ 0) = fun _ ↦ 1 := by ext x; simp [midpointFn_def, φ₀]
  have hfmid : midpointFn (f₀ 0) (f₀ 0) = fun _ ↦ 0 := by ext x; simp [midpointFn_def, f₀]
  have hL0 : ∀ x, weakBoundaryChemicalPotential Ω ρ 1 1 1 S₀ φ₀ φ₀ f₀ f₀ 0 x = 0 := fun x ↦ by
    change 1 * normalDeriv ρ (midpointFn (f₀ 0) (f₀ 0)) x +
      1 * 1 * (((surfaceAreaFunctional Ω 1 (φ₀ 0) + surfaceAreaFunctional Ω 1 (φ₀ 0)) / 2 -
        S₀ 0) / S₀ 0) * normalDeriv ρ (midpointFn (φ₀ 0) (φ₀ 0)) x = 0
    simp [hfmid, hφmid, normalDeriv_def, hgrad_c 1 x]
  refine ⟨hΩ, (contDiff_const.sub hnsq).div_const 2,
    fun x hx ↦ by
      have hlt : ‖x‖ < 1 := by simpa [Ω, Metric.mem_ball] using hx
      have hsq : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x]
      change 0 < (1 - ‖x‖ ^ 2) / 2; linarith,
    fun x hx ↦ by change (1 - ‖x‖ ^ 2) / 2 = 0; rw [hfr_eq x hx]; norm_num,
    fun x hx ↦ by rw [hgrad_ρ x, norm_neg, hfr_eq x hx],
    one_ne_zero, one_ne_zero, one_ne_zero, one_ne_zero, fun _ ↦ one_ne_zero,
    Submodule.zero_mem Vu, Submodule.zero_mem Vu, Submodule.zero_mem V1,
    contDiff_const, contDiff_const,
    fun v hv ↦ by
      rw [Submodule.mem_bot] at hv; subst hv
      exact ⟨contDiff_const, fun x _ ↦ by simp⟩,
    hV1_cd, hV1_cd, hV1_cd, hV1_cd,
    fun x _ ↦ by rw [humid, TauCeti.PDE.divVec_eq_sum_single (differentiableAt_const 0)]; simp,
    fun i ↦ by
      fin_cases i
      exact ⟨Submodule.subset_span rfl, Submodule.subset_span rfl,
        Submodule.zero_mem V1, Submodule.zero_mem V1,
        Submodule.zero_mem V1, Submodule.zero_mem V1⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    rw [Submodule.mem_bot] at hv; subst hv
    simp [humid, matContract_def, gradMat_def, lam_mid]
  · intro q _
    have hdiv0 : ∀ x, TauCeti.PDE.divVec (midpointVecFn u₀ u₀) x = 0 := fun x ↦ by
      rw [humid, TauCeti.PDE.divVec_eq_sum_single (differentiableAt_const 0)]; simp
    simp [hdiv0]
  · intro i ψ _
    fin_cases i
    simp [φ₀, u₀, hφmid, hgrad_c 1, μ_mid]
  · intro i χ _
    fin_cases i
    simp [μ_mid, φ₀, f₀, hfmid, hφmid, hL0, hgrad_c 1,
      multiInteractionPartial_def, pairInteractionDeriv₁_def, φw]
  · intro i ζ _
    fin_cases i
    simp [f₀, φ₀, hgrad_c 1, doubleWellDeriv_def, normalDeriv_def]
  · intro i Θ _
    fin_cases i
    simp [φ₀, hgrad_c 1, surfaceDelta_def, norm_zero, matContract_def, lam_mid, normalDeriv_def]
  · intro x _
    have hT0 : (fun y ↦ matMulVec ((2 * η₀ y) • symmGradMat (midpointVecFn u₀ u₀) y +
        ∑ i : Fin 1, lam_mid i y • (surfaceDelta 1 (φ₀ i) y • surfaceProj (gradient (φ₀ i) y)))
        (outwardNormal ρ y)) = fun _ ↦ 0 := by
      apply funext; intro y; apply WithLp.ofLp_injective
      ext a; simp [humid, symmGradMat_apply, gradMat_apply, lam_mid]
    rw [hT0, Fin.sum_univ_one, hL0 x]; simp [humid, tangentialPart_def]
  · intro i x _
    fin_cases i; dsimp only
    refine ⟨rfl, rfl, by simp [normalDeriv_def, lam_mid], ?_⟩
    simp [φ₀, u₀, hφmid, hL0, surfaceGradient_def, normalDeriv_def, hgrad_c 1]

/-- Counterexample showing that midpoint evaluation $W'(\frac{a+b}{2})$
(`\eqref{sys_nd_fully_dis_weak}`, line 763) differs from the trapezoidal average
$\frac{1}{2}(W'(a) + W'(b))$: $W'(\frac{2+0}{2}) = 0 \ne 3 = \frac{1}{2}(W'(2) + W'(0))$. -/
theorem doubleWellDeriv_midpoint_ne :
    doubleWellDeriv ((2 + 0) / 2) ≠ (doubleWellDeriv 2 + doubleWellDeriv 0) / 2 := by
  rw [doubleWellDeriv_def, doubleWellDeriv_def, doubleWellDeriv_def]
  norm_num

end FullyDiscreteAndTweezers

end Papers.arxiv_2205_07190
