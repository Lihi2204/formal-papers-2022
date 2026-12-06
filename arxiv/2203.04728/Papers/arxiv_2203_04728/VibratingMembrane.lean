module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miha Rot, Martin Horvat, Gregor Kosec,
   "Dynamic mode decomposition as an analysis tool for time-dependent partial differential
   equations", arXiv:2203.04728 (v1), https://arxiv.org/abs/2203.04728 (DOI:
   10.23919/SpliTech55088.2022.9854243). Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Damped Two-Dimensional Wave Equation and Modal Analysis on a Square Membrane

This module formalizes the mathematical analysis of a vibrating planar membrane governed by the
damped two-dimensional wave equation

$$\frac{\partial^2 h}{\partial t^2} = c^2 \Delta h - \gamma \frac{\partial h}{\partial t}$$

with homogeneous Dirichlet boundary conditions on the unit square
$\Omega = [0, 1]^2 \subset \mathbb{R}^2$, Gaussian initial impact perturbations, analytical
Dirichlet Laplacian eigenmodes and eigenfrequencies, $L^2([0, 1]^2)$ orthogonality, invariance of
spatial eigenmodes under temporal damping, exact undamped and underdamped modal solutions,
sub-percent relative frequency accuracy under strong damping ($c = 1, \gamma = 1$), spectral
degeneracy, modal energy dissipation, and spatial-detail loss under the scalar height-sum
observable.

## Main declarations

* **Planar square membrane domain and Dirichlet boundary**:
  - `Papers.arxiv_2203_04728.unitSquareMembrane`, `Papers.arxiv_2203_04728.unitSquareBoundary`,
    `Papers.arxiv_2203_04728.isClosed_unitSquareMembrane`,
    `Papers.arxiv_2203_04728.isCompact_unitSquareMembrane`,
    `Papers.arxiv_2203_04728.interior_unitSquareMembrane`,
    `Papers.arxiv_2203_04728.mem_unitSquareBoundary_iff`.
* **Damped 2D wave PDE and Gaussian initial impact**:
  - `Papers.arxiv_2203_04728.IsDampedWaveSolutionOn`,
    `Papers.arxiv_2203_04728.isDampedWaveSolutionOn_zero`,
    `Papers.arxiv_2203_04728.IsDampedWaveSolutionOn.add`,
    `Papers.arxiv_2203_04728.IsDampedWaveSolutionOn.smul`,
    `Papers.arxiv_2203_04728.IsDampedWaveSolutionOn.sum`.
  - `Papers.arxiv_2203_04728.gaussianMembraneImpact`,
    `Papers.arxiv_2203_04728.paperImpactSigma`,
    `Papers.arxiv_2203_04728.paperImpactCenter`,
    `Papers.arxiv_2203_04728.contDiff_gaussianMembraneImpact`,
    `Papers.arxiv_2203_04728.gaussianMembraneImpact_pos`,
    `Papers.arxiv_2203_04728.gaussianMembraneImpact_le_one`,
    `Papers.arxiv_2203_04728.gaussianMembraneImpact_eq_one_iff`,
    `Papers.arxiv_2203_04728.mem_interior_unitSquareMembrane_paperImpactCenter`,
    `Papers.arxiv_2203_04728.paperImpact_ne_swap`,
    `Papers.arxiv_2203_04728.paperImpact_ne_reflectX`,
    `Papers.arxiv_2203_04728.integral_gaussianMembraneImpact_pos`.
* **Analytical eigenfrequencies, Dirichlet eigenmodes, orthogonality, and modal PDE solutions**:
  - `Papers.arxiv_2203_04728.membraneEigenfreq`, `Papers.arxiv_2203_04728.membraneEigenmode`,
    `Papers.arxiv_2203_04728.dampedEigenfreq`,
    `Papers.arxiv_2203_04728.contDiff_membraneEigenmode`,
    `Papers.arxiv_2203_04728.membraneEigenmode_eq_zero_of_mem_unitSquareBoundary`,
    `Papers.arxiv_2203_04728.membraneEigenmode_ne_zero`,
    `Papers.arxiv_2203_04728.laplacian_membraneEigenmode`,
    `Papers.arxiv_2203_04728.integral_membraneEigenmode_mul`,
    `Papers.arxiv_2203_04728.isDampedWaveSolutionOn_mul_membraneEigenmode_iff`.
  - `Papers.arxiv_2203_04728.undampedModalWave`, `Papers.arxiv_2203_04728.dampedModalWave`,
    `Papers.arxiv_2203_04728.dampedModalWave_zero_damp`,
    `Papers.arxiv_2203_04728.isDampedWaveSolutionOn_undampedModalWave`,
    `Papers.arxiv_2203_04728.isDampedWaveSolutionOn_dampedModalWave`,
    `Papers.arxiv_2203_04728.dampedEigenfreq_one_one_pos`,
    `Papers.arxiv_2203_04728.rel_error_dampedEigenfreq_one_one_lt_cent`.
* **Spectral degeneracy, modal energy dissipation, and scalar height-sum observable**:
  - `Papers.arxiv_2203_04728.membraneEigenfreq_comm`,
    `Papers.arxiv_2203_04728.dampedEigenfreq_comm`,
    `Papers.arxiv_2203_04728.membraneEigenfreq_eq_of_sq_add_sq_eq`,
    `Papers.arxiv_2203_04728.linearIndependent_membraneEigenmode_pair`,
    `Papers.arxiv_2203_04728.linearIndependent_membraneEigenmode_swap`,
    `Papers.arxiv_2203_04728.laplacian_smul_membraneEigenmode_add_smul`,
    `Papers.arxiv_2203_04728.laplacian_degenerate_pair_one_two`,
    `Papers.arxiv_2203_04728.laplacian_degenerate_pair_one_seven_five_five`.
  - `Papers.arxiv_2203_04728.modalWaveEnergy`,
    `Papers.arxiv_2203_04728.modalWaveEnergy_nonneg`,
    `Papers.arxiv_2203_04728.hasDerivAt_modalWaveEnergy`,
    `Papers.arxiv_2203_04728.deriv_modalWaveEnergy_nonpos`,
    `Papers.arxiv_2203_04728.hasDerivAt_modalWaveEnergy_zero_damp`.
  - `Papers.arxiv_2203_04728.heightSumObservable`,
    `Papers.arxiv_2203_04728.heightSumObservable_add`,
    `Papers.arxiv_2203_04728.heightSumObservable_smul`,
    `Papers.arxiv_2203_04728.heightSumObservable_sub`,
    `Papers.arxiv_2203_04728.heightSumObservable_membraneEigenmode_swap_eq`,
    `Papers.arxiv_2203_04728.membraneEigenmode_one_two_sub_two_one_ne_zero`,
    `Papers.arxiv_2203_04728.heightSumObservable_membraneEigenmode_one_two_sub_two_one`,
    `Papers.arxiv_2203_04728.heightSumObservable_dampedModalWave_one_two_sub_two_one`.

## Source correspondence

* `conference_dmd.tex`:
  - Section III, Eq. (14) (2D damped wave equation on $\Omega = [0, 1]^2$, homogeneous
    Dirichlet boundary $h|_{\partial\Omega} = 0$, and off-center Gaussian impact at $(0.3, 0.4)$
    with $\sigma = 0.1$): `Papers.arxiv_2203_04728.unitSquareMembrane`,
    `Papers.arxiv_2203_04728.unitSquareBoundary`,
    `Papers.arxiv_2203_04728.IsDampedWaveSolutionOn`,
    `Papers.arxiv_2203_04728.gaussianMembraneImpact`,
    `Papers.arxiv_2203_04728.paperImpactSigma`,
    `Papers.arxiv_2203_04728.paperImpactCenter`, `Papers.arxiv_2203_04728.paperImpact_ne_swap`,
    `Papers.arxiv_2203_04728.paperImpact_ne_reflectX`,
    `Papers.arxiv_2203_04728.integral_gaussianMembraneImpact_pos`.
  - Analytic separation of variables, Dirichlet Laplacian eigenmodes, and damped modal solutions:
    `Papers.arxiv_2203_04728.membraneEigenfreq`, `Papers.arxiv_2203_04728.membraneEigenmode`,
    `Papers.arxiv_2203_04728.dampedEigenfreq`,
    `Papers.arxiv_2203_04728.laplacian_membraneEigenmode`,
    `Papers.arxiv_2203_04728.integral_membraneEigenmode_mul`,
    `Papers.arxiv_2203_04728.isDampedWaveSolutionOn_mul_membraneEigenmode_iff`,
    `Papers.arxiv_2203_04728.undampedModalWave`, `Papers.arxiv_2203_04728.dampedModalWave`,
    `Papers.arxiv_2203_04728.isDampedWaveSolutionOn_undampedModalWave`,
    `Papers.arxiv_2203_04728.isDampedWaveSolutionOn_dampedModalWave`,
    `Papers.arxiv_2203_04728.rel_error_dampedEigenfreq_one_one_lt_cent`.
  - Spectral degeneracy, energy decay, and scalar height-sum reduction:
    `Papers.arxiv_2203_04728.membraneEigenfreq_comm`,
    `Papers.arxiv_2203_04728.linearIndependent_membraneEigenmode_swap`,
    `Papers.arxiv_2203_04728.laplacian_smul_membraneEigenmode_add_smul`,
    `Papers.arxiv_2203_04728.laplacian_degenerate_pair_one_two`,
    `Papers.arxiv_2203_04728.laplacian_degenerate_pair_one_seven_five_five`,
    `Papers.arxiv_2203_04728.modalWaveEnergy`,
    `Papers.arxiv_2203_04728.hasDerivAt_modalWaveEnergy`,
    `Papers.arxiv_2203_04728.heightSumObservable`,
    `Papers.arxiv_2203_04728.heightSumObservable_membraneEigenmode_one_two_sub_two_one`.

## Formalization Notes

None.
-/

public section

open scoped Laplacian

namespace Papers.arxiv_2203_04728

/-! ### Planar square membrane domain and Dirichlet boundary -/

/-- The unit square membrane domain $\Omega = [0, 1] \times [0, 1]$ in the Euclidean plane
$\mathbb{R}^2$. -/
@[expose, nolint defsWithUnderscore]
def unitSquareMembrane : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Icc 0 1 ∧ x 1 ∈ Set.Icc 0 1}

theorem unitSquareMembrane_def :
    unitSquareMembrane = {x | x 0 ∈ Set.Icc 0 1 ∧ x 1 ∈ Set.Icc 0 1} :=
  rfl

@[simp, grind =]
theorem mem_unitSquareMembrane_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ unitSquareMembrane ↔ x 0 ∈ Set.Icc 0 1 ∧ x 1 ∈ Set.Icc 0 1 :=
  Iff.rfl

/-- The topological boundary $\partial\Omega$ of the unit square membrane $\Omega = [0, 1]^2$,
where the homogeneous Dirichlet boundary condition is imposed. -/
@[expose, nolint defsWithUnderscore]
def unitSquareBoundary : Set (EuclideanSpace ℝ (Fin 2)) :=
  frontier unitSquareMembrane

theorem unitSquareBoundary_def :
    unitSquareBoundary = frontier unitSquareMembrane :=
  rfl

private theorem unitSquareMembrane_eq_preimage_pi :
    unitSquareMembrane =
      (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph ⁻¹'
        Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) := by
  ext x
  simp only [mem_unitSquareMembrane_iff, Set.mem_preimage, Set.mem_univ_pi, Fin.forall_fin_two]
  rfl

/-- The unit square membrane $\Omega = [0, 1]^2$ is closed in $\mathbb{R}^2$. -/
theorem isClosed_unitSquareMembrane : IsClosed unitSquareMembrane := by
  rw [unitSquareMembrane_eq_preimage_pi]
  exact (isClosed_set_pi fun _ _ ↦ isClosed_Icc).preimage
    (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.continuous

/-- The unit square membrane $\Omega = [0, 1]^2$ is compact in $\mathbb{R}^2$. -/
theorem isCompact_unitSquareMembrane : IsCompact unitSquareMembrane := by
  have heq : unitSquareMembrane =
      (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.symm ''
        Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) := by
    rw [Homeomorph.image_symm, unitSquareMembrane_eq_preimage_pi]
  rw [heq]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
    (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.symm.continuous

/-- The topological interior of the unit square membrane $[0, 1]^2$ is the open unit square
$(0, 1) \times (0, 1)$. -/
theorem interior_unitSquareMembrane :
    interior unitSquareMembrane = {x | x 0 ∈ Set.Ioo 0 1 ∧ x 1 ∈ Set.Ioo 0 1} := by
  rw [unitSquareMembrane_eq_preimage_pi,
    ← (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.preimage_interior,
    interior_pi_set Set.finite_univ]
  ext x
  simp only [Set.mem_preimage, Set.mem_univ_pi, interior_Icc, Fin.forall_fin_two,
    Set.mem_ofPred_eq]
  rfl

/-- A point lies on the boundary of the unit square membrane if and only if it belongs to
$[0, 1]^2$ and at least one of its coordinates equals $0$ or $1$. -/
@[simp, grind =]
theorem mem_unitSquareBoundary_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ unitSquareBoundary ↔
      x ∈ unitSquareMembrane ∧ (x 0 = 0 ∨ x 0 = 1 ∨ x 1 = 0 ∨ x 1 = 1) := by
  rw [unitSquareBoundary_def, frontier, isClosed_unitSquareMembrane.closure_eq,
    Set.mem_sdiff, interior_unitSquareMembrane]
  simp only [mem_unitSquareMembrane_iff, Set.mem_Icc, Set.mem_ofPred_eq, Set.mem_Ioo]
  constructor
  · rintro ⟨⟨⟨hx0_lo, hx0_hi⟩, ⟨hx1_lo, hx1_hi⟩⟩, hnot⟩
    refine ⟨⟨⟨hx0_lo, hx0_hi⟩, ⟨hx1_lo, hx1_hi⟩⟩, ?_⟩
    by_contra h_all
    push Not at h_all
    rcases h_all with ⟨hx0_ne0, hx0_ne1, hx1_ne0, hx1_ne1⟩
    exact hnot ⟨⟨lt_of_le_of_ne hx0_lo hx0_ne0.symm, lt_of_le_of_ne hx0_hi hx0_ne1⟩,
      ⟨lt_of_le_of_ne hx1_lo hx1_ne0.symm, lt_of_le_of_ne hx1_hi hx1_ne1⟩⟩
  · rintro ⟨hmem, hbd⟩
    refine ⟨hmem, ?_⟩
    rintro ⟨⟨hx0_gt, hx0_lt⟩, ⟨hx1_gt, hx1_lt⟩⟩
    rcases hbd with h0 | h0 | h1 | h1 <;> linarith

/-! ### Damped 2D wave equation and Gaussian initial impact -/

/-- A time-dependent scalar displacement field $h : \mathbb{R} \to \mathbb{R}^2 \to \mathbb{R}$ is a
classical solution of the damped two-dimensional wave equation with propagation speed $c$ and
damping coefficient $\gamma$ under homogeneous Dirichlet boundary conditions on a planar domain
$\Omega \subset \mathbb{R}^2$ if it is $C^2$ in time on the interior of $\Omega$, $C^2$ in space on
$\Omega$ at every time, vanishes on the topological boundary $\partial\Omega$, and satisfies
$\partial_t^2 h = c^2 \Delta h - \gamma \partial_t h$ pointwise on the interior of $\Omega$. -/
@[expose, nolint defsWithUnderscore]
def IsDampedWaveSolutionOn (Ω : Set (EuclideanSpace ℝ (Fin 2))) (c γ : ℝ)
    (h : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  (∀ x ∈ interior Ω, ContDiff ℝ 2 (fun t ↦ h t x)) ∧
    (∀ t, ContDiffOn ℝ 2 (h t) Ω) ∧
    (∀ t, ∀ x ∈ frontier Ω, h t x = 0) ∧
    (∀ t, ∀ x ∈ interior Ω,
      deriv (deriv (fun s ↦ h s x)) t = c ^ 2 * (Δ (h t)) x - γ * deriv (fun s ↦ h s x) t)

theorem isDampedWaveSolutionOn_def (Ω : Set (EuclideanSpace ℝ (Fin 2))) (c γ : ℝ)
    (h : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsDampedWaveSolutionOn Ω c γ h =
      ((∀ x ∈ interior Ω, ContDiff ℝ 2 (fun t ↦ h t x)) ∧
        (∀ t, ContDiffOn ℝ 2 (h t) Ω) ∧
        (∀ t, ∀ x ∈ frontier Ω, h t x = 0) ∧
        (∀ t, ∀ x ∈ interior Ω,
          deriv (deriv (fun s ↦ h s x)) t =
            c ^ 2 * (Δ (h t)) x - γ * deriv (fun s ↦ h s x) t)) :=
  rfl

@[simp, grind =]
theorem isDampedWaveSolutionOn_iff {Ω : Set (EuclideanSpace ℝ (Fin 2))} {c γ : ℝ}
    {h : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} :
    IsDampedWaveSolutionOn Ω c γ h ↔
      (∀ x ∈ interior Ω, ContDiff ℝ 2 (fun t ↦ h t x)) ∧
        (∀ t, ContDiffOn ℝ 2 (h t) Ω) ∧
        (∀ t, ∀ x ∈ frontier Ω, h t x = 0) ∧
        (∀ t, ∀ x ∈ interior Ω,
          deriv (deriv (fun s ↦ h s x)) t =
            c ^ 2 * (Δ (h t)) x - γ * deriv (fun s ↦ h s x) t) :=
  Iff.rfl

/-- The identically zero displacement field solves the homogeneous Dirichlet damped wave equation
on every planar domain. -/
theorem isDampedWaveSolutionOn_zero (Ω : Set (EuclideanSpace ℝ (Fin 2))) (c γ : ℝ) :
    IsDampedWaveSolutionOn Ω c γ 0 := by
  refine ⟨fun _ _ ↦ contDiff_const, fun _ ↦ contDiffOn_const, fun _ _ _ ↦ rfl, fun t x _ ↦ ?_⟩
  have h0 : (0 : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) t = fun _ ↦ 0 := rfl
  have ht0 : (fun s ↦ (0 : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) s x) = fun _ ↦ 0 := rfl
  rw [h0, ht0, InnerProductSpace.laplacian_const]
  simp

/-- Classical solutions of the homogeneous Dirichlet damped wave equation are closed under
pointwise addition. -/
theorem IsDampedWaveSolutionOn.add {Ω : Set (EuclideanSpace ℝ (Fin 2))} {c γ : ℝ}
    {h₁ h₂ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hh₁ : IsDampedWaveSolutionOn Ω c γ h₁) (hh₂ : IsDampedWaveSolutionOn Ω c γ h₂) :
    IsDampedWaveSolutionOn Ω c γ (h₁ + h₂) := by
  rcases hh₁ with ⟨ht₁, hs₁, hb₁, hp₁⟩
  rcases hh₂ with ⟨ht₂, hs₂, hb₂, hp₂⟩
  refine ⟨fun x hx ↦ (ht₁ x hx).add (ht₂ x hx), fun t ↦ (hs₁ t).add (hs₂ t),
    fun t x hx ↦ by simp [hb₁ t x hx, hb₂ t x hx], fun t x hx ↦ ?_⟩
  have hdf₁ : Differentiable ℝ (fun s ↦ h₁ s x) := (ht₁ x hx).differentiable (by norm_num)
  have hdf₂ : Differentiable ℝ (fun s ↦ h₂ s x) := (ht₂ x hx).differentiable (by norm_num)
  have hdd₁ : Differentiable ℝ (deriv (fun s ↦ h₁ s x)) :=
    ((ht₁ x hx).deriv' (n := 1)).differentiable one_ne_zero
  have hdd₂ : Differentiable ℝ (deriv (fun s ↦ h₂ s x)) :=
    ((ht₂ x hx).deriv' (n := 1)).differentiable one_ne_zero
  have hd_sum : deriv (fun s ↦ (h₁ + h₂) s x) =
      fun s ↦ deriv (fun u ↦ h₁ u x) s + deriv (fun u ↦ h₂ u x) s := by
    ext s
    exact deriv_add (hdf₁ s) (hdf₂ s)
  have hdd_sum : deriv (deriv (fun s ↦ (h₁ + h₂) s x)) t =
      deriv (deriv (fun u ↦ h₁ u x)) t + deriv (deriv (fun u ↦ h₂ u x)) t := by
    rw [hd_sum]
    exact deriv_add (hdd₁ t) (hdd₂ t)
  have hΩx : Ω ∈ nhds x := mem_interior_iff_mem_nhds.mp hx
  have hlap : (Δ ((h₁ + h₂) t)) x = (Δ (h₁ t)) x + (Δ (h₂ t)) x :=
    ((hs₁ t).contDiffAt hΩx).laplacian_add ((hs₂ t).contDiffAt hΩx)
  have hd_at : deriv (fun s ↦ (h₁ + h₂) s x) t =
      deriv (fun u ↦ h₁ u x) t + deriv (fun u ↦ h₂ u x) t :=
    congrFun hd_sum t
  rw [hdd_sum, hlap, hd_at, hp₁ t x hx, hp₂ t x hx]
  ring

/-- Classical solutions of the homogeneous Dirichlet damped wave equation are closed under real
scalar multiplication. -/
theorem IsDampedWaveSolutionOn.smul {Ω : Set (EuclideanSpace ℝ (Fin 2))} {c γ : ℝ}
    {h : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} (α : ℝ)
    (hh : IsDampedWaveSolutionOn Ω c γ h) :
    IsDampedWaveSolutionOn Ω c γ (α • h) := by
  rcases hh with ⟨ht, hs, hb, hp⟩
  refine ⟨fun x hx ↦ (ht x hx).const_smul α, fun t ↦ (hs t).const_smul α,
    fun t x hx ↦ by simp [hb t x hx], fun t x hx ↦ ?_⟩
  have hd_smul : deriv (fun s ↦ (α • h) s x) = fun s ↦ α * deriv (fun u ↦ h u x) s := by
    ext s
    exact deriv_const_mul α ((ht x hx).differentiable (by norm_num) s)
  have hdd_smul : deriv (deriv (fun s ↦ (α • h) s x)) t = α * deriv (deriv (fun u ↦ h u x)) t := by
    rw [hd_smul]
    exact deriv_const_mul α (((ht x hx).deriv' (n := 1)).differentiable one_ne_zero t)
  have hΩx : Ω ∈ nhds x := mem_interior_iff_mem_nhds.mp hx
  have hlap : (Δ ((α • h) t)) x = α * (Δ (h t)) x := by
    simpa using InnerProductSpace.laplacian_smul α ((hs t).contDiffAt hΩx)
  have hd_at : deriv (fun s ↦ (α • h) s x) t = α * deriv (fun u ↦ h u x) t :=
    congrFun hd_smul t
  rw [hdd_smul, hlap, hd_at, hp t x hx]
  ring

/-- Classical solutions of the homogeneous Dirichlet damped wave equation are closed under finite
sums. -/
theorem IsDampedWaveSolutionOn.sum {ι : Type*} (s : Finset ι)
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} {c γ : ℝ}
    {f : ι → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ∀ i ∈ s, IsDampedWaveSolutionOn Ω c γ (f i)) :
    IsDampedWaveSolutionOn Ω c γ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using isDampedWaveSolutionOn_zero Ω c γ
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- An isotropic two-dimensional Gaussian displacement profile
$x \mapsto \exp(-\|x - x_0\|^2 / (2\sigma^2))$ of peak amplitude $1$, width parameter $\sigma$, and
impact center $x_0 \in \mathbb{R}^2$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def gaussianMembraneImpact (σ : ℝ) (center x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.exp (-‖x - center‖ ^ 2 / (2 * σ ^ 2))

theorem gaussianMembraneImpact_def (σ : ℝ) (center : EuclideanSpace ℝ (Fin 2)) :
    gaussianMembraneImpact σ center = fun x ↦ Real.exp (-‖x - center‖ ^ 2 / (2 * σ ^ 2)) :=
  rfl

@[simp, grind =]
theorem gaussianMembraneImpact_apply (σ : ℝ) (center x : EuclideanSpace ℝ (Fin 2)) :
    gaussianMembraneImpact σ center x = Real.exp (-‖x - center‖ ^ 2 / (2 * σ ^ 2)) :=
  rfl

/-- Width parameter $\sigma = 1/10$ of the benchmark Gaussian membrane impact. -/
@[expose, nolint defsWithUnderscore]
noncomputable def paperImpactSigma : ℝ := 1 / 10

theorem paperImpactSigma_def : paperImpactSigma = 1 / 10 := rfl

@[simp, grind =]
theorem paperImpactSigma_eq : paperImpactSigma = 1 / 10 := rfl

/-- Off-center planar coordinates $(3/10, 4/10) \in \mathbb{R}^2$ of the benchmark Gaussian
membrane impact. -/
@[expose, nolint defsWithUnderscore]
noncomputable def paperImpactCenter : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![3 / 10, 4 / 10]

theorem paperImpactCenter_def :
    paperImpactCenter = WithLp.toLp 2 ![3 / 10, 4 / 10] :=
  rfl

@[simp, grind =]
theorem paperImpactCenter_apply_zero : paperImpactCenter 0 = 3 / 10 := rfl

@[simp, grind =]
theorem paperImpactCenter_apply_one : paperImpactCenter 1 = 4 / 10 := rfl

private theorem norm_sq_sub_eq_coords (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖x - y‖ ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

/-- For any nonzero width $\sigma \neq 0$ and center $x_0 \in \mathbb{R}^2$, the planar Gaussian
impact profile is $C^n$ (in particular smooth and real-analytic) on $\mathbb{R}^2$. -/
theorem contDiff_gaussianMembraneImpact {n : WithTop ℕ∞} {σ : ℝ} (hσ : σ ≠ 0)
    (center : EuclideanSpace ℝ (Fin 2)) :
    ContDiff ℝ n (gaussianMembraneImpact σ center) := by
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have heq : gaussianMembraneImpact σ center = fun x ↦
      Real.exp (-((p₀ x - center 0) ^ 2 + (p₁ x - center 1) ^ 2) / (2 * σ ^ 2)) := by
    ext x
    simp [p₀, p₁, norm_sq_sub_eq_coords]
  rw [heq]
  have h0 : ContDiff ℝ n (fun x : EuclideanSpace ℝ (Fin 2) ↦ (p₀ x - center 0) ^ 2) :=
    (p₀.contDiff.sub contDiff_const).pow 2
  have h1 : ContDiff ℝ n (fun x : EuclideanSpace ℝ (Fin 2) ↦ (p₁ x - center 1) ^ 2) :=
    (p₁.contDiff.sub contDiff_const).pow 2
  exact Real.contDiff_exp.comp
    (((h0.add h1).neg).div contDiff_const (fun _ ↦ mul_ne_zero two_ne_zero (pow_ne_zero 2 hσ)))

/-- For any nonzero width $\sigma \neq 0$, the planar Gaussian impact profile is strictly positive
everywhere on $\mathbb{R}^2$. -/
theorem gaussianMembraneImpact_pos {σ : ℝ} (hσ : σ ≠ 0)
    (center x : EuclideanSpace ℝ (Fin 2)) :
    0 < gaussianMembraneImpact σ center x := by
  rw [gaussianMembraneImpact_apply, neg_div, Real.exp_neg]
  exact inv_pos.mpr (lt_of_lt_of_le zero_lt_one (Real.one_le_exp
    (div_nonneg (sq_nonneg _) (mul_pos zero_lt_two (sq_pos_of_ne_zero hσ)).le)))

/-- For any nonzero width $\sigma \neq 0$, the planar Gaussian impact profile never exceeds its
unit peak amplitude $1$. -/
theorem gaussianMembraneImpact_le_one {σ : ℝ} (hσ : σ ≠ 0)
    (center x : EuclideanSpace ℝ (Fin 2)) :
    gaussianMembraneImpact σ center x ≤ 1 := by
  rw [gaussianMembraneImpact_apply]
  exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (sq_nonneg _)) (mul_pos zero_lt_two (sq_pos_of_ne_zero hσ)).le)

/-- For any nonzero width $\sigma \neq 0$, the Gaussian impact profile attains its unit maximum $1$
at $x$ if and only if $x$ equals the impact center. -/
theorem gaussianMembraneImpact_eq_one_iff {σ : ℝ} (hσ : σ ≠ 0)
    {center x : EuclideanSpace ℝ (Fin 2)} :
    gaussianMembraneImpact σ center x = 1 ↔ x = center := by
  have hden : 2 * σ ^ 2 ≠ 0 := by positivity
  rw [gaussianMembraneImpact_apply, Real.exp_eq_one_iff, div_eq_zero_iff, or_iff_left hden,
    neg_eq_zero, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]

/-- The benchmark impact center $(3/10, 4/10)$ lies strictly inside the open interior of the unit
square membrane. -/
theorem mem_interior_unitSquareMembrane_paperImpactCenter :
    paperImpactCenter ∈ interior unitSquareMembrane := by
  rw [interior_unitSquareMembrane]
  simp only [Set.mem_ofPred_eq, Set.mem_Ioo, paperImpactCenter_apply_zero,
    paperImpactCenter_apply_one]
  norm_num

private theorem paperImpact_ne_of_ne_at_center
    (T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hT : (T paperImpactCenter) 0 ≠ paperImpactCenter 0) :
    (fun x ↦ gaussianMembraneImpact paperImpactSigma paperImpactCenter (T x)) ≠
      gaussianMembraneImpact paperImpactSigma paperImpactCenter := by
  intro h
  have hval := congrFun h paperImpactCenter
  have hσ : paperImpactSigma ≠ 0 := by norm_num [paperImpactSigma_def]
  rw [(gaussianMembraneImpact_eq_one_iff hσ).mpr rfl] at hval
  exact hT (congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0)
    ((gaussianMembraneImpact_eq_one_iff hσ).mp hval))

/-- The benchmark Gaussian impact centered at $(3/10, 4/10)$ is not invariant under diagonal
coordinate transposition $(x_0, x_1) \mapsto (x_1, x_0)$. -/
theorem paperImpact_ne_swap :
    (fun x : EuclideanSpace ℝ (Fin 2) ↦
      gaussianMembraneImpact paperImpactSigma paperImpactCenter (WithLp.toLp 2 ![x 1, x 0])) ≠
    gaussianMembraneImpact paperImpactSigma paperImpactCenter :=
  paperImpact_ne_of_ne_at_center (fun x ↦ WithLp.toLp 2 ![x 1, x 0]) (by norm_num)

/-- The benchmark Gaussian impact centered at $(3/10, 4/10)$ is not invariant under horizontal
reflection $(x_0, x_1) \mapsto (1 - x_0, x_1)$ across the vertical midline of $[0, 1]^2$. -/
theorem paperImpact_ne_reflectX :
    (fun x : EuclideanSpace ℝ (Fin 2) ↦
      gaussianMembraneImpact paperImpactSigma paperImpactCenter (WithLp.toLp 2 ![1 - x 0, x 1])) ≠
    gaussianMembraneImpact paperImpactSigma paperImpactCenter :=
  paperImpact_ne_of_ne_at_center (fun x ↦ WithLp.toLp 2 ![1 - x 0, x 1]) (by norm_num)

/-- For any nonzero width $\sigma \neq 0$, the planar Gaussian impact profile has strictly positive
spatial integral over the unit square $[0, 1] \times [0, 1]$, ensuring a nonzero spatial mean in
its snapshot data. -/
theorem integral_gaussianMembraneImpact_pos {σ : ℝ} (hσ : σ ≠ 0)
    (center : EuclideanSpace ℝ (Fin 2)) :
    0 < ∫ x₀ in (0 : ℝ)..1, ∫ x₁ in (0 : ℝ)..1,
      gaussianMembraneImpact σ center (WithLp.toLp 2 ![x₀, x₁]) := by
  let emb₀ : ℝ → EuclideanSpace ℝ (Fin 2) := fun x₀ ↦ WithLp.toLp 2 ![x₀, center 1]
  let emb₁ : ℝ → EuclideanSpace ℝ (Fin 2) := fun x₁ ↦ WithLp.toLp 2 ![center 0, x₁]
  let g₀ : ℝ → ℝ := fun x₀ ↦ gaussianMembraneImpact σ center (emb₀ x₀)
  let g₁ : ℝ → ℝ := fun x₁ ↦ gaussianMembraneImpact σ center (emb₁ x₁)
  have hfac : ∀ x₀ x₁ : ℝ,
      gaussianMembraneImpact σ center (WithLp.toLp 2 ![x₀, x₁]) = g₀ x₀ * g₁ x₁ := by
    intro x₀ x₁
    simp only [g₀, g₁, emb₀, emb₁, gaussianMembraneImpact_apply, norm_sq_sub_eq_coords,
      ← Real.exp_add]
    congr 1
    change -((x₀ - center 0) ^ 2 + (x₁ - center 1) ^ 2) / (2 * σ ^ 2) =
      -((x₀ - center 0) ^ 2 + (center 1 - center 1) ^ 2) / (2 * σ ^ 2) +
        -((center 0 - center 0) ^ 2 + (x₁ - center 1) ^ 2) / (2 * σ ^ 2)
    ring
  simp_rw [hfac, intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]
  have hcont : Continuous (gaussianMembraneImpact σ center) :=
    (contDiff_gaussianMembraneImpact (n := ⊤) hσ center).continuous
  have hemb₀_cont : Continuous emb₀ :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
      (continuous_pi fun i ↦ by fin_cases i; exacts [continuous_id, continuous_const])
  have hemb₁_cont : Continuous emb₁ :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
      (continuous_pi fun i ↦ by fin_cases i; exacts [continuous_const, continuous_id])
  have hg₀_cont : Continuous g₀ := hcont.comp hemb₀_cont
  have hg₁_cont : Continuous g₁ := hcont.comp hemb₁_cont
  have hg₀_pos : 0 < ∫ x₀ in (0 : ℝ)..1, g₀ x₀ :=
    intervalIntegral.integral_pos zero_lt_one hg₀_cont.continuousOn
      (fun x _ ↦ (gaussianMembraneImpact_pos hσ center (emb₀ x)).le)
      ⟨0, Set.left_mem_Icc.mpr zero_le_one, gaussianMembraneImpact_pos hσ center (emb₀ 0)⟩
  have hg₁_pos : 0 < ∫ x₁ in (0 : ℝ)..1, g₁ x₁ :=
    intervalIntegral.integral_pos zero_lt_one hg₁_cont.continuousOn
      (fun x _ ↦ (gaussianMembraneImpact_pos hσ center (emb₁ x)).le)
      ⟨0, Set.left_mem_Icc.mpr zero_le_one, gaussianMembraneImpact_pos hσ center (emb₁ 0)⟩
  exact mul_pos hg₀_pos hg₁_pos

/-! ### Analytical eigenfrequencies, Dirichlet Laplacian eigenmodes, and damped modal waves -/

/-- Analytical undamped cyclic eigenfrequency
$\nu_{m, n} = \frac{c}{2}\sqrt{m^2 + n^2}$ of mode $(m, n)$ on the unit square membrane $[0, 1]^2$
with wave speed $c$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def membraneEigenfreq (c : ℝ) (m n : ℕ) : ℝ :=
  (c / 2) * Real.sqrt ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)

theorem membraneEigenfreq_def :
    membraneEigenfreq = fun (c : ℝ) (m n : ℕ) ↦ (c / 2) * Real.sqrt ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) :=
  rfl

@[simp, grind =]
theorem membraneEigenfreq_apply (c : ℝ) (m n : ℕ) :
    membraneEigenfreq c m n = (c / 2) * Real.sqrt ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) :=
  rfl

/-- Spatial Dirichlet eigenmode $\varphi_{m, n}(x_0, x_1) = \sin(m\pi x_0)\sin(n\pi x_1)$ of the
Euclidean Laplacian on the unit square membrane $[0, 1]^2$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def membraneEigenmode (m n : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sin ((m : ℝ) * Real.pi * x 0) * Real.sin ((n : ℝ) * Real.pi * x 1)

theorem membraneEigenmode_def (m n : ℕ) :
    membraneEigenmode m n =
      fun x : EuclideanSpace ℝ (Fin 2) ↦
        Real.sin ((m : ℝ) * Real.pi * x 0) * Real.sin ((n : ℝ) * Real.pi * x 1) :=
  rfl

@[simp, grind =]
theorem membraneEigenmode_apply (m n : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    membraneEigenmode m n x =
      Real.sin ((m : ℝ) * Real.pi * x 0) * Real.sin ((n : ℝ) * Real.pi * x 1) :=
  rfl

/-- Underdamped cyclic oscillation frequency
$\nu_{m, n}^{(\gamma)} = \sqrt{\nu_{m, n}^2 - (\gamma / (4\pi))^2}$ of mode $(m, n)$ for the
damped wave equation with propagation speed $c$ and damping rate $\gamma$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def dampedEigenfreq (c γ : ℝ) (m n : ℕ) : ℝ :=
  Real.sqrt (membraneEigenfreq c m n ^ 2 - (γ / (4 * Real.pi)) ^ 2)

theorem dampedEigenfreq_def :
    dampedEigenfreq =
      fun (c γ : ℝ) (m n : ℕ) ↦
        Real.sqrt (membraneEigenfreq c m n ^ 2 - (γ / (4 * Real.pi)) ^ 2) :=
  rfl

@[simp, grind =]
theorem dampedEigenfreq_apply (c γ : ℝ) (m n : ℕ) :
    dampedEigenfreq c γ m n =
      Real.sqrt (membraneEigenfreq c m n ^ 2 - (γ / (4 * Real.pi)) ^ 2) :=
  rfl

private theorem two_pi_mul_membraneEigenfreq_sq (c : ℝ) (m n : ℕ) :
    (2 * Real.pi * membraneEigenfreq c m n) ^ 2 =
      c ^ 2 * Real.pi ^ 2 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) := by
  rw [membraneEigenfreq_apply, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  ring

/-- Every spatial eigenmode $\varphi_{m, n}$ is smooth ($C^\infty$) on $\mathbb{R}^2$. -/
theorem contDiff_membraneEigenmode (m n : ℕ) : ContDiff ℝ ⊤ (membraneEigenmode m n) := by
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have heq : membraneEigenmode m n = fun x ↦
      Real.sin ((m : ℝ) * Real.pi * p₀ x) * Real.sin ((n : ℝ) * Real.pi * p₁ x) := by
    ext x
    rfl
  rw [heq]
  exact (Real.contDiff_sin.comp (contDiff_const.mul p₀.contDiff)).mul
    (Real.contDiff_sin.comp (contDiff_const.mul p₁.contDiff))

/-- Every spatial eigenmode $\varphi_{m, n}$ vanishes identically on the boundary
$\partial\Omega$ of the unit square membrane $[0, 1]^2$. -/
theorem membraneEigenmode_eq_zero_of_mem_unitSquareBoundary (m n : ℕ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ unitSquareBoundary) :
    membraneEigenmode m n x = 0 := by
  rcases (mem_unitSquareBoundary_iff.mp hx).2 with h | h | h | h
  · simp [h]
  · simp [h, Real.sin_nat_mul_pi]
  · simp [h]
  · simp [h, Real.sin_nat_mul_pi]

private noncomputable def modeAntinode (m n : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1 / (2 * (m : ℝ)), 1 / (2 * (n : ℝ))]

private theorem modeAntinode_mem_interior {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    modeAntinode m n ∈ interior unitSquareMembrane := by
  rw [interior_unitSquareMembrane]
  have hm' : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hn' : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · change 0 < 1 / (2 * (m : ℝ))
    positivity
  · change 1 / (2 * (m : ℝ)) < 1
    rw [div_lt_one (by positivity)]
    linarith
  · change 0 < 1 / (2 * (n : ℝ))
    positivity
  · change 1 / (2 * (n : ℝ)) < 1
    rw [div_lt_one (by positivity)]
    linarith

private theorem membraneEigenmode_modeAntinode {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    membraneEigenmode m n (modeAntinode m n) = 1 := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have harg₀ : (m : ℝ) * Real.pi * (modeAntinode m n 0) = Real.pi / 2 := by
    change (m : ℝ) * Real.pi * (1 / (2 * (m : ℝ))) = Real.pi / 2
    field_simp [hm0]
  have harg₁ : (n : ℝ) * Real.pi * (modeAntinode m n 1) = Real.pi / 2 := by
    change (n : ℝ) * Real.pi * (1 / (2 * (n : ℝ))) = Real.pi / 2
    field_simp [hn0]
  rw [membraneEigenmode_apply, harg₀, harg₁, Real.sin_pi_div_two, mul_one]

/-- For positive quantization indices $m \ge 1$ and $n \ge 1$, the Dirichlet eigenmode
$\varphi_{m, n}$ is nonzero on $\mathbb{R}^2$. -/
theorem membraneEigenmode_ne_zero {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    membraneEigenmode m n ≠ 0 := by
  intro h
  have hval := congrFun h (modeAntinode m n)
  rw [membraneEigenmode_modeAntinode hm hn] at hval
  exact one_ne_zero hval

/-- Exact Dirichlet Laplacian eigenvalue identity on $\mathbb{R}^2$:
$\Delta \varphi_{m, n} = -\pi^2 (m^2 + n^2) \varphi_{m, n}$. -/
theorem laplacian_membraneEigenmode (m n : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    Δ (membraneEigenmode m n) x =
      -(Real.pi ^ 2 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) * membraneEigenmode m n x := by
  let α : ℝ := (m : ℝ) * Real.pi
  let β : ℝ := (n : ℝ) * Real.pi
  let L₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := α • EuclideanSpace.proj 0
  let L₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := β • EuclideanSpace.proj 1
  let b : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    EuclideanSpace.basisFun (Fin 2) ℝ
  have hf_diff : DifferentiableAt ℝ (fderiv ℝ (membraneEigenmode m n)) x :=
    (((contDiff_membraneEigenmode m n).fderiv_right (m := 1) le_top).differentiable one_ne_zero) x
  have hmode_eq : membraneEigenmode m n = (Real.sin ∘ L₀) * (Real.sin ∘ L₁) := by
    ext z
    simp [L₀, L₁, α, β]
  have hsin₀ : ∀ y : EuclideanSpace ℝ (Fin 2),
      HasFDerivAt (Real.sin ∘ L₀) (Real.cos (L₀ y) • L₀) y :=
    fun y ↦ (Real.hasDerivAt_sin (L₀ y)).comp_hasFDerivAt y L₀.hasFDerivAt
  have hsin₁ : ∀ y : EuclideanSpace ℝ (Fin 2),
      HasFDerivAt (Real.sin ∘ L₁) (Real.cos (L₁ y) • L₁) y :=
    fun y ↦ (Real.hasDerivAt_sin (L₁ y)).comp_hasFDerivAt y L₁.hasFDerivAt
  have hcos₀ : HasFDerivAt (Real.cos ∘ L₀) ((-Real.sin (L₀ x)) • L₀) x :=
    (Real.hasDerivAt_cos (L₀ x)).comp_hasFDerivAt x L₀.hasFDerivAt
  have hcos₁ : HasFDerivAt (Real.cos ∘ L₁) ((-Real.sin (L₁ x)) • L₁) x :=
    (Real.hasDerivAt_cos (L₁ x)).comp_hasFDerivAt x L₁.hasFDerivAt
  have hfderiv : ∀ y : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ (membraneEigenmode m n) y =
        Real.sin (L₀ y) • (Real.cos (L₁ y) • L₁) +
          Real.sin (L₁ y) • (Real.cos (L₀ y) • L₀) := by
    intro y
    rw [hmode_eq]
    exact ((hsin₀ y).mul (hsin₁ y)).fderiv
  have hdir₀ : (fun y ↦ fderiv ℝ (membraneEigenmode m n) y (b 0)) =
      fun y ↦ α * ((Real.cos ∘ L₀) * (Real.sin ∘ L₁)) y := by
    ext y
    simp [hfderiv y, L₀, L₁, b, EuclideanSpace.basisFun_apply]
    ring
  have hdir₁ : (fun y ↦ fderiv ℝ (membraneEigenmode m n) y (b 1)) =
      fun y ↦ β * ((Real.sin ∘ L₀) * (Real.cos ∘ L₁)) y := by
    ext y
    simp [hfderiv y, L₀, L₁, b, EuclideanSpace.basisFun_apply]
    ring
  have hd₂₀ : fderiv ℝ (fun y ↦ fderiv ℝ (membraneEigenmode m n) y (b 0)) x (b 0) =
      -α ^ 2 * Real.sin (L₀ x) * Real.sin (L₁ x) := by
    rw [hdir₀, ((hcos₀.mul (hsin₁ x)).const_mul α).fderiv]
    simp [L₀, L₁, b, EuclideanSpace.basisFun_apply]
    ring
  have hd₂₁ : fderiv ℝ (fun y ↦ fderiv ℝ (membraneEigenmode m n) y (b 1)) x (b 1) =
      -β ^ 2 * Real.sin (L₀ x) * Real.sin (L₁ x) := by
    rw [hdir₁, (((hsin₀ x).mul hcos₁).const_mul β).fderiv]
    simp [L₀, L₁, b, EuclideanSpace.basisFun_apply]
    ring
  have hp₀ : L₀ x = α * x 0 := rfl
  have hp₁ : L₁ x = β * x 1 := rfl
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hf_diff, Fin.sum_univ_two, hd₂₀, hd₂₁,
    hp₀, hp₁, membraneEigenmode_apply]
  simp only [α, β]
  ring

private theorem integral_cos_int_mul_pi (k : ℤ) (hk : k ≠ 0) :
    ∫ x in (0 : ℝ)..1, Real.cos ((k : ℝ) * Real.pi * x) = 0 := by
  let ω : ℝ := (k : ℝ) * Real.pi
  have hω : ω ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hk) Real.pi_ne_zero
  let F : ℝ → ℝ := fun x ↦ Real.sin (ω * x) / ω
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (Real.cos (ω * x)) x := by
    intro x _
    have hd := ((Real.hasDerivAt_sin (ω * x)).comp x
      ((hasDerivAt_id x).const_mul ω)).div_const ω
    have hF : F = fun y ↦ (Real.sin ∘ HMul.hMul ω) y / ω := rfl
    rw [hF]
    convert hd using 1
    field_simp [hω]
  have hint : IntervalIntegrable (fun x ↦ Real.cos (ω * x)) MeasureTheory.volume 0 1 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [F, ω, Real.sin_int_mul_pi]

private theorem integral_sin_nat_mul_pi_mul {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    (∫ x in (0 : ℝ)..1, Real.sin ((k : ℝ) * Real.pi * x) * Real.sin ((l : ℝ) * Real.pi * x)) =
      if k = l then (1 / 2 : ℝ) else 0 := by
  have htrig : (fun x : ℝ ↦
        Real.sin ((k : ℝ) * Real.pi * x) * Real.sin ((l : ℝ) * Real.pi * x)) =
      fun x : ℝ ↦ (1 / 2 : ℝ) *
        (Real.cos ((((k : ℤ) - (l : ℤ) : ℤ) : ℝ) * Real.pi * x) -
          Real.cos ((((k : ℤ) + (l : ℤ) : ℤ) : ℝ) * Real.pi * x)) := by
    ext x
    have hcs := Real.cos_sub ((k : ℝ) * Real.pi * x) ((l : ℝ) * Real.pi * x)
    have hca := Real.cos_add ((k : ℝ) * Real.pi * x) ((l : ℝ) * Real.pi * x)
    have h1 : (k : ℝ) * Real.pi * x - (l : ℝ) * Real.pi * x =
        (((k : ℤ) - (l : ℤ) : ℤ) : ℝ) * Real.pi * x := by push_cast; ring
    have h2 : (k : ℝ) * Real.pi * x + (l : ℝ) * Real.pi * x =
        (((k : ℤ) + (l : ℤ) : ℤ) : ℝ) * Real.pi * x := by push_cast; ring
    rw [h1] at hcs
    rw [h2] at hca
    linarith
  have hc_sub : IntervalIntegrable
      (fun x : ℝ ↦ Real.cos ((((k : ℤ) - (l : ℤ) : ℤ) : ℝ) * Real.pi * x))
      MeasureTheory.volume 0 1 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  have hc_add : IntervalIntegrable
      (fun x : ℝ ↦ Real.cos ((((k : ℤ) + (l : ℤ) : ℤ) : ℝ) * Real.pi * x))
      MeasureTheory.volume 0 1 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  rw [htrig, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hc_sub hc_add,
    integral_cos_int_mul_pi ((k : ℤ) + (l : ℤ)) (by omega)]
  split_ifs with hkl
  · subst hkl
    simp
  · rw [integral_cos_int_mul_pi ((k : ℤ) - (l : ℤ)) (by omega)]
    norm_num

/-- $L^2([0, 1]^2)$ orthogonality and squared-norm identity for the spatial Dirichlet eigenmodes:
the integral of $\varphi_{m, n}(x_0, x_1)\,\varphi_{m', n'}(x_0, x_1)$ over $[0, 1]^2$ equals
$1/4$ when $(m, n) = (m', n')$ and $0$ otherwise, for all $m, n, m', n' \ge 1$. -/
theorem integral_membraneEigenmode_mul {m n m' n' : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hm' : 1 ≤ m') (hn' : 1 ≤ n') :
    (∫ x₀ in (0 : ℝ)..1, ∫ x₁ in (0 : ℝ)..1,
      membraneEigenmode m n (WithLp.toLp 2 ![x₀, x₁]) *
        membraneEigenmode m' n' (WithLp.toLp 2 ![x₀, x₁])) =
      if m = m' ∧ n = n' then (1 / 4 : ℝ) else 0 := by
  have hprod : ∀ x₀ x₁ : ℝ,
      membraneEigenmode m n (WithLp.toLp 2 ![x₀, x₁]) *
        membraneEigenmode m' n' (WithLp.toLp 2 ![x₀, x₁]) =
      (Real.sin ((m : ℝ) * Real.pi * x₀) * Real.sin ((m' : ℝ) * Real.pi * x₀)) *
        (Real.sin ((n : ℝ) * Real.pi * x₁) * Real.sin ((n' : ℝ) * Real.pi * x₁)) := by
    intro x₀ x₁
    simp only [membraneEigenmode_apply]
    change (Real.sin ((m : ℝ) * Real.pi * x₀) * Real.sin ((n : ℝ) * Real.pi * x₁)) *
        (Real.sin ((m' : ℝ) * Real.pi * x₀) * Real.sin ((n' : ℝ) * Real.pi * x₁)) = _
    ring
  simp_rw [hprod, intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const,
    integral_sin_nat_mul_pi_mul hm hm', integral_sin_nat_mul_pi_mul hn hn']
  by_cases h₁ : m = m' <;> by_cases h₂ : n = n' <;> norm_num [h₁, h₂]

private theorem isDampedWaveSolutionOn_mul_membraneEigenmode_of_ode
    {c γ : ℝ} {m n : ℕ} {T : ℝ → ℝ} (hT : ContDiff ℝ 2 T)
    (hode : ∀ t, deriv (deriv T) t + γ * deriv T t +
      (2 * Real.pi * membraneEigenfreq c m n) ^ 2 * T t = 0) :
    IsDampedWaveSolutionOn unitSquareMembrane c γ
      (fun t x ↦ T t * membraneEigenmode m n x) := by
  refine ⟨fun x _ ↦ hT.mul contDiff_const,
    fun t ↦ (contDiff_const.mul ((contDiff_membraneEigenmode m n).of_le le_top)).contDiffOn,
    fun t x hx ↦ ?_, fun t x _ ↦ ?_⟩
  · rw [← unitSquareBoundary_def] at hx
    dsimp only
    rw [membraneEigenmode_eq_zero_of_mem_unitSquareBoundary m n hx, mul_zero]
  · have hd₁ : deriv (fun s ↦ T s * membraneEigenmode m n x) =
        fun s ↦ deriv T s * membraneEigenmode m n x := by
      ext s
      exact deriv_mul_const (hT.differentiable (by norm_num) s) _
    have hd₂ : deriv (deriv (fun s ↦ T s * membraneEigenmode m n x)) t =
        deriv (deriv T) t * membraneEigenmode m n x := by
      rw [hd₁]
      exact deriv_mul_const ((hT.deriv' (n := 1)).differentiable one_ne_zero t) _
    have hlap : (Δ (fun y ↦ T t * membraneEigenmode m n y)) x =
        T t * Δ (membraneEigenmode m n) x :=
      InnerProductSpace.laplacian_smul (T t)
        (((contDiff_membraneEigenmode m n).of_le (by norm_num)).contDiffAt)
    have hd_at : deriv (fun s ↦ T s * membraneEigenmode m n x) t =
        deriv T t * membraneEigenmode m n x := congrFun hd₁ t
    rw [hd₂, hd_at, hlap, laplacian_membraneEigenmode]
    have ht' : deriv (deriv T) t =
        -γ * deriv T t - c ^ 2 * Real.pi ^ 2 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * T t := by
      have ht := hode t
      rw [two_pi_mul_membraneEigenfreq_sq] at ht
      linarith
    rw [ht']
    ring

/-- Invariance of the spatial Dirichlet eigenmode under temporal damping: for any $C^2$ temporal
amplitude $T : \mathbb{R} \to \mathbb{R}$ and any positive indices $m, n \ge 1$, the separated
field $(t, x) \mapsto T(t)\varphi_{m, n}(x)$ solves the damped wave equation on $[0, 1]^2$ if and
only if $T$ satisfies the damped harmonic oscillator equation
$T''(t) + \gamma T'(t) + (2\pi \nu_{m, n})^2 T(t) = 0$. -/
theorem isDampedWaveSolutionOn_mul_membraneEigenmode_iff
    {c γ : ℝ} {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {T : ℝ → ℝ} (hT : ContDiff ℝ 2 T) :
    IsDampedWaveSolutionOn unitSquareMembrane c γ
      (fun t x ↦ T t * membraneEigenmode m n x) ↔
      ∀ t, deriv (deriv T) t + γ * deriv T t +
        (2 * Real.pi * membraneEigenfreq c m n) ^ 2 * T t = 0 := by
  constructor
  · intro hh t
    have hpde := hh.2.2.2 t (modeAntinode m n) (modeAntinode_mem_interior hm hn)
    have hval := membraneEigenmode_modeAntinode hm hn
    have hfun : (fun s ↦ T s * membraneEigenmode m n (modeAntinode m n)) = T := by
      ext s
      rw [hval, mul_one]
    have hlap : (Δ (fun y ↦ T t * membraneEigenmode m n y)) (modeAntinode m n) =
        -(Real.pi ^ 2 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) * T t := by
      have hsmul : (Δ (fun y ↦ T t * membraneEigenmode m n y)) (modeAntinode m n) =
          T t * Δ (membraneEigenmode m n) (modeAntinode m n) :=
        InnerProductSpace.laplacian_smul (T t)
          (((contDiff_membraneEigenmode m n).of_le (by norm_num)).contDiffAt)
      rw [hsmul, laplacian_membraneEigenmode, hval]
      ring
    rw [hfun, hlap] at hpde
    rw [two_pi_mul_membraneEigenfreq_sq]
    linarith
  · exact isDampedWaveSolutionOn_mul_membraneEigenmode_of_ode hT

/-- Exact undamped standing-wave mode
$(a \cos(2\pi \nu_{m, n} t) + b \sin(2\pi \nu_{m, n} t)) \varphi_{m, n}(x)$ on $[0, 1]^2$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def undampedModalWave (c : ℝ) (m n : ℕ) (a b t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (a * Real.cos (2 * Real.pi * membraneEigenfreq c m n * t) +
    b * Real.sin (2 * Real.pi * membraneEigenfreq c m n * t)) *
    membraneEigenmode m n x

theorem undampedModalWave_def (c : ℝ) (m n : ℕ) (a b : ℝ) :
    undampedModalWave c m n a b = fun t x ↦
      (a * Real.cos (2 * Real.pi * membraneEigenfreq c m n * t) +
        b * Real.sin (2 * Real.pi * membraneEigenfreq c m n * t)) *
        membraneEigenmode m n x :=
  rfl

@[simp, grind =]
theorem undampedModalWave_apply (c : ℝ) (m n : ℕ) (a b t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    undampedModalWave c m n a b t x =
      (a * Real.cos (2 * Real.pi * membraneEigenfreq c m n * t) +
        b * Real.sin (2 * Real.pi * membraneEigenfreq c m n * t)) *
        membraneEigenmode m n x :=
  rfl

/-- Exact underdamped standing-wave mode
$e^{-(\gamma / 2)t}(a \cos(2\pi \nu_{m, n}^{(\gamma)} t) + b \sin(2\pi \nu_{m, n}^{(\gamma)} t))
\varphi_{m, n}(x)$ on $[0, 1]^2$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def dampedModalWave (c γ : ℝ) (m n : ℕ) (a b t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.exp (-(γ / 2) * t) *
    (a * Real.cos (2 * Real.pi * dampedEigenfreq c γ m n * t) +
      b * Real.sin (2 * Real.pi * dampedEigenfreq c γ m n * t)) *
    membraneEigenmode m n x

theorem dampedModalWave_def (c γ : ℝ) (m n : ℕ) (a b : ℝ) :
    dampedModalWave c γ m n a b = fun t x ↦
      Real.exp (-(γ / 2) * t) *
        (a * Real.cos (2 * Real.pi * dampedEigenfreq c γ m n * t) +
          b * Real.sin (2 * Real.pi * dampedEigenfreq c γ m n * t)) *
        membraneEigenmode m n x :=
  rfl

@[simp, grind =]
theorem dampedModalWave_apply (c γ : ℝ) (m n : ℕ) (a b t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    dampedModalWave c γ m n a b t x =
      Real.exp (-(γ / 2) * t) *
        (a * Real.cos (2 * Real.pi * dampedEigenfreq c γ m n * t) +
          b * Real.sin (2 * Real.pi * dampedEigenfreq c γ m n * t)) *
        membraneEigenmode m n x :=
  rfl

/-- At zero damping ($\gamma = 0$) and nonnegative wave speed $c \ge 0$, the underdamped modal
wave reduces identically to the undamped modal wave. -/
theorem dampedModalWave_zero_damp {c : ℝ} (hc : 0 ≤ c) (m n : ℕ) (a b : ℝ) :
    dampedModalWave c 0 m n a b = undampedModalWave c m n a b := by
  ext t x
  have hν : 0 ≤ membraneEigenfreq c m n := by
    rw [membraneEigenfreq_apply]
    positivity
  have hd : dampedEigenfreq c 0 m n = membraneEigenfreq c m n := by
    rw [dampedEigenfreq_apply, zero_div, zero_pow two_ne_zero, sub_zero, Real.sqrt_sq hν]
  rw [dampedModalWave_apply, undampedModalWave_apply, hd]
  simp

private theorem hasDerivAt_damped_oscillator (γ ω a b t : ℝ) :
    HasDerivAt
      (fun s ↦ Real.exp (-(γ / 2) * s) * (a * Real.cos (ω * s) + b * Real.sin (ω * s)))
      (Real.exp (-(γ / 2) * t) *
        ((-(γ / 2) * a + ω * b) * Real.cos (ω * t) +
          (-(γ / 2) * b - ω * a) * Real.sin (ω * t))) t := by
  have hexp := (Real.hasDerivAt_exp (-(γ / 2) * t)).comp t
    ((hasDerivAt_id t).const_mul (-(γ / 2)))
  have hcos := ((Real.hasDerivAt_cos (ω * t)).comp t
    ((hasDerivAt_id t).const_mul ω)).const_mul a
  have hsin := ((Real.hasDerivAt_sin (ω * t)).comp t
    ((hasDerivAt_id t).const_mul ω)).const_mul b
  convert hexp.mul (hcos.add hsin) using 1
  · rfl
  · dsimp only [Function.comp_apply, Pi.add_apply]
    ring

private theorem ode_damped_oscillator (γ ω a b t : ℝ) :
    let T := fun s ↦ Real.exp (-(γ / 2) * s) * (a * Real.cos (ω * s) + b * Real.sin (ω * s))
    deriv (deriv T) t + γ * deriv T t + (ω ^ 2 + (γ / 2) ^ 2) * T t = 0 := by
  intro T
  let a' : ℝ := -(γ / 2) * a + ω * b
  let b' : ℝ := -(γ / 2) * b - ω * a
  have hd₁ : deriv T = fun s ↦
      Real.exp (-(γ / 2) * s) * (a' * Real.cos (ω * s) + b' * Real.sin (ω * s)) := by
    ext s
    exact (hasDerivAt_damped_oscillator γ ω a b s).deriv
  have hd₂ : deriv (deriv T) t =
      Real.exp (-(γ / 2) * t) *
        ((-(γ / 2) * a' + ω * b') * Real.cos (ω * t) +
          (-(γ / 2) * b' - ω * a') * Real.sin (ω * t)) := by
    rw [hd₁]
    exact (hasDerivAt_damped_oscillator γ ω a' b' t).deriv
  have hd₁_at : deriv T t =
      Real.exp (-(γ / 2) * t) * (a' * Real.cos (ω * t) + b' * Real.sin (ω * t)) :=
    congrFun hd₁ t
  rw [hd₂, hd₁_at]
  simp only [T, a', b']
  ring

/-- Every undamped standing-wave mode solves the homogeneous Dirichlet wave equation ($\gamma = 0$)
on the unit square membrane $[0, 1]^2$. -/
theorem isDampedWaveSolutionOn_undampedModalWave (c : ℝ) (m n : ℕ) (a b : ℝ) :
    IsDampedWaveSolutionOn unitSquareMembrane c 0 (undampedModalWave c m n a b) := by
  let ω : ℝ := 2 * Real.pi * membraneEigenfreq c m n
  let T : ℝ → ℝ := fun t ↦ a * Real.cos (ω * t) + b * Real.sin (ω * t)
  have hT : ContDiff ℝ 2 T := by fun_prop
  have heq : undampedModalWave c m n a b = fun t x ↦ T t * membraneEigenmode m n x := rfl
  rw [heq]
  refine isDampedWaveSolutionOn_mul_membraneEigenmode_of_ode hT fun t ↦ ?_
  have hode := ode_damped_oscillator 0 ω a b t
  have hT_eq : (fun s ↦ Real.exp (-(0 / 2) * s) * (a * Real.cos (ω * s) + b * Real.sin (ω * s))) =
      T := by
    ext s
    simp [T]
  rw [hT_eq] at hode
  simpa [ω] using hode

/-- Under the underdamped condition $\gamma^2 \le (4\pi \nu_{m, n})^2$, every damped modal wave
solves the homogeneous Dirichlet damped wave equation on the unit square membrane $[0, 1]^2$. -/
theorem isDampedWaveSolutionOn_dampedModalWave {c γ : ℝ} {m n : ℕ}
    (hγ : γ ^ 2 ≤ (4 * Real.pi * membraneEigenfreq c m n) ^ 2) (a b : ℝ) :
    IsDampedWaveSolutionOn unitSquareMembrane c γ (dampedModalWave c γ m n a b) := by
  let ω : ℝ := 2 * Real.pi * dampedEigenfreq c γ m n
  let T : ℝ → ℝ := fun t ↦
    Real.exp (-(γ / 2) * t) * (a * Real.cos (ω * t) + b * Real.sin (ω * t))
  have hT : ContDiff ℝ 2 T := by fun_prop
  have heq : dampedModalWave c γ m n a b = fun t x ↦ T t * membraneEigenmode m n x := rfl
  rw [heq]
  refine isDampedWaveSolutionOn_mul_membraneEigenmode_of_ode hT fun t ↦ ?_
  have hpi : 0 < 4 * Real.pi := by positivity
  have hrad_nonneg : 0 ≤ membraneEigenfreq c m n ^ 2 - (γ / (4 * Real.pi)) ^ 2 := by
    have hdiv : (γ / (4 * Real.pi)) ^ 2 ≤ membraneEigenfreq c m n ^ 2 := by
      rw [div_pow, div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  have hω_sq : ω ^ 2 + (γ / 2) ^ 2 = (2 * Real.pi * membraneEigenfreq c m n) ^ 2 := by
    have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
    change (2 * Real.pi * dampedEigenfreq c γ m n) ^ 2 + (γ / 2) ^ 2 =
      (2 * Real.pi * membraneEigenfreq c m n) ^ 2
    rw [dampedEigenfreq_apply, mul_pow, Real.sq_sqrt hrad_nonneg]
    field_simp [hpi0]
    ring
  have hode := ode_damped_oscillator γ ω a b t
  rw [hω_sq] at hode
  exact hode

/-- At the strong-damping benchmark $c = 1, \gamma = 1$, every Dirichlet mode $(m, n)$ with
$m \ge 1$ and $n \ge 1$ remains strictly underdamped ($\nu_{m, n}^{(1)} > 0$). -/
theorem dampedEigenfreq_one_one_pos {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    0 < dampedEigenfreq 1 1 m n := by
  rw [dampedEigenfreq_apply]
  refine Real.sqrt_pos.mpr ?_
  have hm' : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hn' : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hν_sq : (1 / 2 : ℝ) ≤ membraneEigenfreq 1 m n ^ 2 := by
    rw [membraneEigenfreq_apply, mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have h16pi : (144 : ℝ) < (4 * Real.pi) ^ 2 := by nlinarith
  have hdamp : (1 / (4 * Real.pi)) ^ 2 < 1 / 144 := by
    rw [one_div_pow]
    exact one_div_lt_one_div_of_lt (by norm_num) h16pi
  linarith

/-- Sub-percent relative frequency shift under strong damping ($c = 1, \gamma = 1$): for every mode
$m \ge 1, n \ge 1$ on $[0, 1]^2$, the damped cyclic frequency $\nu_{m, n}^{(1)}$ differs from the
undamped analytical eigenfrequency $\nu_{m, n}$ by strictly less than $1\%$. -/
theorem rel_error_dampedEigenfreq_one_one_lt_cent {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    |dampedEigenfreq 1 1 m n - membraneEigenfreq 1 m n| / membraneEigenfreq 1 m n < 1 / 100 := by
  have hm' : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hn' : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hν_sq : (1 / 2 : ℝ) ≤ membraneEigenfreq 1 m n ^ 2 := by
    rw [membraneEigenfreq_apply, mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith
  have hν_pos : 0 < membraneEigenfreq 1 m n := by
    rw [membraneEigenfreq_apply]
    have hsum : 0 < (m : ℝ) ^ 2 + (n : ℝ) ^ 2 := by positivity
    positivity
  have hνd_pos : 0 < dampedEigenfreq 1 1 m n := dampedEigenfreq_one_one_pos hm hn
  have hνd_le : dampedEigenfreq 1 1 m n ≤ membraneEigenfreq 1 m n := by
    rw [dampedEigenfreq_apply]
    exact Real.sqrt_le_iff.mpr ⟨hν_pos.le, by linarith [sq_nonneg (1 / (4 * Real.pi))]⟩
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hνd_le), div_lt_iff₀ hν_pos]
  suffices h99 : (99 / 100 : ℝ) * membraneEigenfreq 1 m n < dampedEigenfreq 1 1 m n by linarith
  have h99_nonneg : 0 ≤ (99 / 100 : ℝ) * membraneEigenfreq 1 m n := by positivity
  rw [dampedEigenfreq_apply, Real.lt_sqrt h99_nonneg]
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have h16pi : (144 : ℝ) < (4 * Real.pi) ^ 2 := by nlinarith
  have hdamp : (1 / (4 * Real.pi)) ^ 2 < 1 / 144 := by
    rw [one_div_pow]
    exact one_div_lt_one_div_of_lt (by norm_num) h16pi
  nlinarith

/-! ### Spectral degeneracy, modal energy dissipation, and scalar height-sum observable -/

/-- Transposition symmetry of the analytical eigenfrequencies: $\nu_{m, n} = \nu_{n, m}$. -/
theorem membraneEigenfreq_comm (c : ℝ) (m n : ℕ) :
    membraneEigenfreq c m n = membraneEigenfreq c n m := by
  simp [add_comm]

/-- Transposition symmetry of the underdamped eigenfrequencies:
$\nu_{m, n}^{(\gamma)} = \nu_{n, m}^{(\gamma)}$. -/
theorem dampedEigenfreq_comm (c γ : ℝ) (m n : ℕ) :
    dampedEigenfreq c γ m n = dampedEigenfreq c γ n m := by
  simp [add_comm]

/-- Arithmetic degeneracy of analytical eigenfrequencies: any two quantization pairs with equal
sum of squares $m^2 + n^2 = m'^2 + n'^2$ share the same eigenfrequency. -/
theorem membraneEigenfreq_eq_of_sq_add_sq_eq (c : ℝ) {m n m' n' : ℕ}
    (h : m ^ 2 + n ^ 2 = m' ^ 2 + n' ^ 2) :
    membraneEigenfreq c m n = membraneEigenfreq c m' n' := by
  have hcast : (m : ℝ) ^ 2 + (n : ℝ) ^ 2 = (m' : ℝ) ^ 2 + (n' : ℝ) ^ 2 := by
    exact_mod_cast h
  rw [membraneEigenfreq_apply, membraneEigenfreq_apply, hcast]

/-- Distinct positive index pairs $(m, n) \neq (m', n')$ yield $\mathbb{R}$-linearly independent
Dirichlet eigenmodes on $\mathbb{R}^2$. -/
theorem linearIndependent_membraneEigenmode_pair {m n m' n' : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hm' : 1 ≤ m') (hn' : 1 ≤ n')
    (hne : (m, n) ≠ (m', n')) :
    LinearIndependent ℝ ![membraneEigenmode m n, membraneEigenmode m' n'] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_two] at hg
  have hnot_and : ¬ (m = m' ∧ n = n') := by
    rintro ⟨rfl, rfl⟩
    exact hne rfl
  have hint : (∫ x₀ in (0 : ℝ)..1, ∫ x₁ in (0 : ℝ)..1,
      (g 0 * (membraneEigenmode m n (WithLp.toLp 2 ![x₀, x₁]) *
          membraneEigenmode m n (WithLp.toLp 2 ![x₀, x₁])) +
        g 1 * (membraneEigenmode m' n' (WithLp.toLp 2 ![x₀, x₁]) *
          membraneEigenmode m n (WithLp.toLp 2 ![x₀, x₁])))) = 0 := by
    have hzero : ∀ x₀ x₁ : ℝ,
        g 0 * (membraneEigenmode m n (WithLp.toLp 2 ![x₀, x₁]) *
            membraneEigenmode m n (WithLp.toLp 2 ![x₀, x₁])) +
          g 1 * (membraneEigenmode m' n' (WithLp.toLp 2 ![x₀, x₁]) *
            membraneEigenmode m n (WithLp.toLp 2 ![x₀, x₁])) = 0 := by
      intro x₀ x₁
      have hpt := congrFun hg (WithLp.toLp 2 ![x₀, x₁])
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hpt
      linear_combination hpt * membraneEigenmode m n (WithLp.toLp 2 ![x₀, x₁])
    simp_rw [hzero, intervalIntegral.integral_zero]
  have hcont₁ : Continuous (membraneEigenmode m n) :=
    (contDiff_membraneEigenmode m n).continuous
  have hcont₂ : Continuous (membraneEigenmode m' n') :=
    (contDiff_membraneEigenmode m' n').continuous
  have hLp_cont : ∀ x₀ : ℝ, Continuous (fun x₁ : ℝ ↦
      (WithLp.toLp 2 ![x₀, x₁] : EuclideanSpace ℝ (Fin 2))) := by
    intro x₀
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
      (continuous_pi fun i ↦ by fin_cases i; exacts [continuous_const, continuous_id])
  have hi_inner₁ : ∀ x₀ : ℝ, IntervalIntegrable
      (fun x₁ : ℝ ↦ g 0 * (membraneEigenmode m n (WithLp.toLp 2 ![x₀, x₁]) *
        membraneEigenmode m n (WithLp.toLp 2 ![x₀, x₁]))) MeasureTheory.volume 0 1 := by
    intro x₀
    exact (continuous_const.mul ((hcont₁.comp (hLp_cont x₀)).mul
      (hcont₁.comp (hLp_cont x₀)))).intervalIntegrable 0 1
  have hi_inner₂ : ∀ x₀ : ℝ, IntervalIntegrable
      (fun x₁ : ℝ ↦ g 1 * (membraneEigenmode m' n' (WithLp.toLp 2 ![x₀, x₁]) *
        membraneEigenmode m n (WithLp.toLp 2 ![x₀, x₁]))) MeasureTheory.volume 0 1 := by
    intro x₀
    exact (continuous_const.mul ((hcont₂.comp (hLp_cont x₀)).mul
      (hcont₁.comp (hLp_cont x₀)))).intervalIntegrable 0 1
  have hnot_symm : ¬ (m' = m ∧ n' = n) := fun ⟨h1, h2⟩ ↦ hnot_and ⟨h1.symm, h2.symm⟩
  have h_eval₁ : (∫ x₀ in (0 : ℝ)..1, ∫ x₁ in (0 : ℝ)..1,
      g 0 * (membraneEigenmode m n (WithLp.toLp 2 ![x₀, x₁]) *
        membraneEigenmode m n (WithLp.toLp 2 ![x₀, x₁]))) = g 0 * (1 / 4) := by
    simp_rw [intervalIntegral.integral_const_mul]
    rw [integral_membraneEigenmode_mul hm hn hm hn]
    simp
  have h_eval₂ : (∫ x₀ in (0 : ℝ)..1, ∫ x₁ in (0 : ℝ)..1,
      g 1 * (membraneEigenmode m' n' (WithLp.toLp 2 ![x₀, x₁]) *
        membraneEigenmode m n (WithLp.toLp 2 ![x₀, x₁]))) = 0 := by
    simp_rw [intervalIntegral.integral_const_mul]
    rw [integral_membraneEigenmode_mul hm' hn' hm hn]
    simp [hnot_symm]
  have h_inner_eq : ∀ x₀ : ℝ,
      (∫ x₁ in (0 : ℝ)..1,
        (g 0 * (membraneEigenmode m n (WithLp.toLp 2 ![x₀, x₁]) *
            membraneEigenmode m n (WithLp.toLp 2 ![x₀, x₁])) +
          g 1 * (membraneEigenmode m' n' (WithLp.toLp 2 ![x₀, x₁]) *
            membraneEigenmode m n (WithLp.toLp 2 ![x₀, x₁])))) =
      (∫ x₁ in (0 : ℝ)..1, g 0 * (membraneEigenmode m n (WithLp.toLp 2 ![x₀, x₁]) *
          membraneEigenmode m n (WithLp.toLp 2 ![x₀, x₁]))) +
        (∫ x₁ in (0 : ℝ)..1, g 1 * (membraneEigenmode m' n' (WithLp.toLp 2 ![x₀, x₁]) *
          membraneEigenmode m n (WithLp.toLp 2 ![x₀, x₁]))) :=
    fun x₀ ↦ intervalIntegral.integral_add (hi_inner₁ x₀) (hi_inner₂ x₀)
  simp_rw [h_inner_eq] at hint
  have h_outer : ∀ (a : ℝ) (k₁ l₁ k₂ l₂ : ℕ), IntervalIntegrable
      (fun x₀ : ℝ ↦ ∫ x₁ in (0 : ℝ)..1,
        a * (membraneEigenmode k₁ l₁ (WithLp.toLp 2 ![x₀, x₁]) *
          membraneEigenmode k₂ l₂ (WithLp.toLp 2 ![x₀, x₁]))) MeasureTheory.volume 0 1 := by
    intro a k₁ l₁ k₂ l₂
    have hfac : (fun x₀ : ℝ ↦ ∫ x₁ in (0 : ℝ)..1,
        a * (membraneEigenmode k₁ l₁ (WithLp.toLp 2 ![x₀, x₁]) *
          membraneEigenmode k₂ l₂ (WithLp.toLp 2 ![x₀, x₁]))) =
        fun x₀ : ℝ ↦ (a * (Real.sin ((k₁ : ℝ) * Real.pi * x₀) *
            Real.sin ((k₂ : ℝ) * Real.pi * x₀))) *
          (∫ x₁ in (0 : ℝ)..1, Real.sin ((l₁ : ℝ) * Real.pi * x₁) *
            Real.sin ((l₂ : ℝ) * Real.pi * x₁)) := by
      ext x₀
      have hp : (fun x₁ : ℝ ↦ a * (membraneEigenmode k₁ l₁ (WithLp.toLp 2 ![x₀, x₁]) *
          membraneEigenmode k₂ l₂ (WithLp.toLp 2 ![x₀, x₁]))) =
          fun x₁ : ℝ ↦ (a * (Real.sin ((k₁ : ℝ) * Real.pi * x₀) *
              Real.sin ((k₂ : ℝ) * Real.pi * x₀))) *
            (Real.sin ((l₁ : ℝ) * Real.pi * x₁) * Real.sin ((l₂ : ℝ) * Real.pi * x₁)) := by
        ext x₁
        simp only [membraneEigenmode_apply]
        change a * ((Real.sin ((k₁ : ℝ) * Real.pi * x₀) * Real.sin ((l₁ : ℝ) * Real.pi * x₁)) *
          (Real.sin ((k₂ : ℝ) * Real.pi * x₀) * Real.sin ((l₂ : ℝ) * Real.pi * x₁))) = _
        ring
      rw [hp, intervalIntegral.integral_const_mul]
    rw [hfac]
    exact ((continuous_const.mul ((Real.continuous_sin.comp
      (continuous_const.mul continuous_id)).mul (Real.continuous_sin.comp
      (continuous_const.mul continuous_id)))).mul continuous_const).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add (h_outer (g 0) m n m n) (h_outer (g 1) m' n' m n),
    h_eval₁, h_eval₂, add_zero] at hint
  have hg₀ : g 0 = 0 := by linarith
  have hg₁_smul : g 1 • membraneEigenmode m' n' = 0 := by
    simpa [hg₀] using hg
  have hg₁ : g 1 = 0 :=
    (smul_eq_zero.mp hg₁_smul).resolve_right (membraneEigenmode_ne_zero hm' hn')
  intro i
  fin_cases i
  · exact hg₀
  · exact hg₁

/-- For distinct positive quantization indices $m \neq n$ ($m, n \ge 1$), the transposed degenerate
eigenmodes $\varphi_{m, n}$ and $\varphi_{n, m}$ are $\mathbb{R}$-linearly independent, spanning a
at least two-dimensional eigenspace at frequency $\nu_{m, n}$. -/
theorem linearIndependent_membraneEigenmode_swap {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hmn : m ≠ n) :
    LinearIndependent ℝ ![membraneEigenmode m n, membraneEigenmode n m] :=
  linearIndependent_membraneEigenmode_pair hm hn hn hm (fun h ↦ hmn (Prod.mk.inj h).1)

/-- Closure of a degenerate Dirichlet Laplacian eigenspace under linear combinations: whenever
$m^2 + n^2 = m'^2 + n'^2$, every linear combination
$\alpha \varphi_{m, n} + \beta \varphi_{m', n'}$ vanishes on $\partial\Omega$ and is an
eigenfunction of $\Delta$ with eigenvalue $-\pi^2 (m^2 + n^2)$. -/
theorem laplacian_smul_membraneEigenmode_add_smul {m n m' n' : ℕ}
    (hdeg : m ^ 2 + n ^ 2 = m' ^ 2 + n' ^ 2) (α β : ℝ) :
    (∀ x ∈ unitSquareBoundary,
      (α • membraneEigenmode m n + β • membraneEigenmode m' n') x = 0) ∧
    (∀ x : EuclideanSpace ℝ (Fin 2),
      Δ (α • membraneEigenmode m n + β • membraneEigenmode m' n') x =
        -(Real.pi ^ 2 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) *
          (α • membraneEigenmode m n + β • membraneEigenmode m' n') x) := by
  have hcast : (m' : ℝ) ^ 2 + (n' : ℝ) ^ 2 = (m : ℝ) ^ 2 + (n : ℝ) ^ 2 := by
    exact_mod_cast hdeg.symm
  refine ⟨fun x hx ↦ ?_, fun x ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      membraneEigenmode_eq_zero_of_mem_unitSquareBoundary m n hx,
      membraneEigenmode_eq_zero_of_mem_unitSquareBoundary m' n' hx, mul_zero, add_zero]
  · have hcd₁ : ContDiffAt ℝ 2 (membraneEigenmode m n) x :=
      ((contDiff_membraneEigenmode m n).of_le (by norm_num)).contDiffAt
    have hcd₂ : ContDiffAt ℝ 2 (membraneEigenmode m' n') x :=
      ((contDiff_membraneEigenmode m' n').of_le (by norm_num)).contDiffAt
    have hcd₁_smul : ContDiffAt ℝ 2 (α • membraneEigenmode m n) x := hcd₁.const_smul α
    have hcd₂_smul : ContDiffAt ℝ 2 (β • membraneEigenmode m' n') x := hcd₂.const_smul β
    rw [hcd₁_smul.laplacian_add hcd₂_smul,
      InnerProductSpace.laplacian_smul α hcd₁,
      InnerProductSpace.laplacian_smul β hcd₂,
      laplacian_membraneEigenmode, laplacian_membraneEigenmode, hcast]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- Degenerate transposition pair $(1, 2)$ and $(2, 1)$ ($1^2 + 2^2 = 2^2 + 1^2 = 5$): both modes
share eigenfrequency $\frac{c}{2}\sqrt{5}$, are linearly independent, and every linear combination
is a Dirichlet eigenfunction with eigenvalue $-5\pi^2$. -/
theorem laplacian_degenerate_pair_one_two (c α β : ℝ) :
    membraneEigenfreq c 1 2 = membraneEigenfreq c 2 1 ∧
      LinearIndependent ℝ ![membraneEigenmode 1 2, membraneEigenmode 2 1] ∧
      ∀ x : EuclideanSpace ℝ (Fin 2),
        Δ (α • membraneEigenmode 1 2 + β • membraneEigenmode 2 1) x =
          -(5 * Real.pi ^ 2) *
            (α • membraneEigenmode 1 2 + β • membraneEigenmode 2 1) x := by
  refine ⟨membraneEigenfreq_comm c 1 2,
    linearIndependent_membraneEigenmode_swap (by omega) (by omega) (by omega), fun x ↦ ?_⟩
  have hlap := (laplacian_smul_membraneEigenmode_add_smul (m := 1) (n := 2) (m' := 2) (n' := 1)
    (by norm_num) α β).2 x
  rw [hlap]
  ring

/-- Non-transposition arithmetic degeneracy $(1, 7)$ and $(5, 5)$ ($1^2 + 7^2 = 5^2 + 5^2 = 50$):
although $(5, 5)$ is symmetric and not obtained by swapping $(1, 7)$, the two modes share the exact
same eigenfrequency, are linearly independent, and span a Dirichlet eigenspace of eigenvalue
$-50\pi^2$. -/
theorem laplacian_degenerate_pair_one_seven_five_five (c α β : ℝ) :
    membraneEigenfreq c 1 7 = membraneEigenfreq c 5 5 ∧
      LinearIndependent ℝ ![membraneEigenmode 1 7, membraneEigenmode 5 5] ∧
      ∀ x : EuclideanSpace ℝ (Fin 2),
        Δ (α • membraneEigenmode 1 7 + β • membraneEigenmode 5 5) x =
          -(50 * Real.pi ^ 2) *
            (α • membraneEigenmode 1 7 + β • membraneEigenmode 5 5) x := by
  refine ⟨membraneEigenfreq_eq_of_sq_add_sq_eq c (by norm_num),
    linearIndependent_membraneEigenmode_pair (by omega) (by omega) (by omega) (by omega)
      (by decide), fun x ↦ ?_⟩
  have hlap := (laplacian_smul_membraneEigenmode_add_smul (m := 1) (n := 7) (m' := 5) (n' := 5)
    (by norm_num) α β).2 x
  rw [hlap]
  ring

/-- Mechanical wave energy
$E_{m, n}(t) = \frac{1}{8}\bigl(T'(t)^2 + (2\pi \nu_{m, n})^2 T(t)^2\bigr)$ of a separated
membrane mode $T(t)\varphi_{m, n}(x)$ on $[0, 1]^2$ (incorporating the spatial $L^2$ norm factor
$\frac{1}{2}\int_{[0, 1]^2} \varphi_{m, n}^2 = \frac{1}{8}$). -/
@[expose, nolint defsWithUnderscore]
noncomputable def modalWaveEnergy (c : ℝ) (m n : ℕ) (T : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / 8 : ℝ) * (deriv T t ^ 2 + (2 * Real.pi * membraneEigenfreq c m n) ^ 2 * T t ^ 2)

theorem modalWaveEnergy_def (c : ℝ) (m n : ℕ) (T : ℝ → ℝ) :
    modalWaveEnergy c m n T = fun t ↦
      (1 / 8 : ℝ) * (deriv T t ^ 2 + (2 * Real.pi * membraneEigenfreq c m n) ^ 2 * T t ^ 2) :=
  rfl

@[simp, grind =]
theorem modalWaveEnergy_apply (c : ℝ) (m n : ℕ) (T : ℝ → ℝ) (t : ℝ) :
    modalWaveEnergy c m n T t =
      (1 / 8 : ℝ) * (deriv T t ^ 2 + (2 * Real.pi * membraneEigenfreq c m n) ^ 2 * T t ^ 2) :=
  rfl

/-- The modal mechanical wave energy is nonnegative at every instant $t$. -/
theorem modalWaveEnergy_nonneg (c : ℝ) (m n : ℕ) (T : ℝ → ℝ) (t : ℝ) :
    0 ≤ modalWaveEnergy c m n T t := by
  rw [modalWaveEnergy_apply]
  positivity

/-- Instantaneous energy dissipation law for any $C^2$ solution of the damped modal oscillator ODE:
$\frac{\mathrm{d}}{\mathrm{d}t} E_{m, n}(t) = -\frac{\gamma}{4} T'(t)^2$. -/
theorem hasDerivAt_modalWaveEnergy {c γ : ℝ} {m n : ℕ} {T : ℝ → ℝ}
    (hT : ContDiff ℝ 2 T)
    (hode : ∀ s, deriv (deriv T) s + γ * deriv T s +
      (2 * Real.pi * membraneEigenfreq c m n) ^ 2 * T s = 0)
    (t : ℝ) :
    HasDerivAt (modalWaveEnergy c m n T) (-(γ / 4) * deriv T t ^ 2) t := by
  have hdT : HasDerivAt T (deriv T t) t :=
    (hT.differentiable (by norm_num) t).hasDerivAt
  have hddT : HasDerivAt (deriv T) (deriv (deriv T) t) t :=
    (((hT.deriv' (n := 1)).differentiable one_ne_zero) t).hasDerivAt
  have hraw : HasDerivAt (modalWaveEnergy c m n T)
      ((1 / 8 : ℝ) * (2 * deriv T t ^ 1 * deriv (deriv T) t +
        (2 * Real.pi * membraneEigenfreq c m n) ^ 2 * (2 * T t ^ 1 * deriv T t))) t :=
    (((hddT.pow 2).add ((hdT.pow 2).const_mul
      ((2 * Real.pi * membraneEigenfreq c m n) ^ 2))).const_mul (1 / 8 : ℝ))
  convert hraw using 1
  linear_combination -(1 / 4 : ℝ) * deriv T t * (hode t)

/-- For nonnegative damping $\gamma \ge 0$, the time derivative of the modal wave energy is
nonpositive everywhere. -/
theorem deriv_modalWaveEnergy_nonpos {c γ : ℝ} (hγ : 0 ≤ γ) {m n : ℕ} {T : ℝ → ℝ}
    (hT : ContDiff ℝ 2 T)
    (hode : ∀ s, deriv (deriv T) s + γ * deriv T s +
      (2 * Real.pi * membraneEigenfreq c m n) ^ 2 * T s = 0)
    (t : ℝ) :
    deriv (modalWaveEnergy c m n T) t ≤ 0 := by
  rw [(hasDerivAt_modalWaveEnergy hT hode t).deriv]
  nlinarith [sq_nonneg (deriv T t)]

/-- Exact conservation of modal wave energy in the undamped regime ($\gamma = 0$): the time
derivative of $E_{m, n}$ vanishes identically. -/
theorem hasDerivAt_modalWaveEnergy_zero_damp {c : ℝ} {m n : ℕ} {T : ℝ → ℝ}
    (hT : ContDiff ℝ 2 T)
    (hode : ∀ s, deriv (deriv T) s +
      (2 * Real.pi * membraneEigenfreq c m n) ^ 2 * T s = 0)
    (t : ℝ) :
    HasDerivAt (modalWaveEnergy c m n T) 0 t := by
  have hode₀ : ∀ s, deriv (deriv T) s + 0 * deriv T s +
      (2 * Real.pi * membraneEigenfreq c m n) ^ 2 * T s = 0 := by
    intro s
    simpa using hode s
  simpa using hasDerivAt_modalWaveEnergy hT hode₀ t

/-- Scalar height-sum observable $\mathcal{O}_{\mathrm{sum}}(f) = \sum_{p \in \mathcal{N}} f(p)$
evaluating the sum of membrane displacements across a finite set of computational nodes
$\mathcal{N} \subset \mathbb{R}^2$. -/
@[expose, nolint defsWithUnderscore]
def heightSumObservable (nodes : Finset (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  ∑ p ∈ nodes, f p

theorem heightSumObservable_def (nodes : Finset (EuclideanSpace ℝ (Fin 2))) :
    heightSumObservable nodes = fun f : EuclideanSpace ℝ (Fin 2) → ℝ ↦ ∑ p ∈ nodes, f p :=
  rfl

@[simp, grind =]
theorem heightSumObservable_apply (nodes : Finset (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    heightSumObservable nodes f = ∑ p ∈ nodes, f p :=
  rfl

/-- Additivity of the scalar height-sum observable over spatial fields. -/
theorem heightSumObservable_add (nodes : Finset (EuclideanSpace ℝ (Fin 2)))
    (f g : EuclideanSpace ℝ (Fin 2) → ℝ) :
    heightSumObservable nodes (f + g) =
      heightSumObservable nodes f + heightSumObservable nodes g := by
  simp [Finset.sum_add_distrib]

/-- Real scalar homogeneity of the scalar height-sum observable. -/
theorem heightSumObservable_smul (nodes : Finset (EuclideanSpace ℝ (Fin 2)))
    (α : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    heightSumObservable nodes (α • f) = α * heightSumObservable nodes f := by
  simp [Finset.mul_sum]

/-- Linearity of the scalar height-sum observable under subtraction of spatial fields. -/
theorem heightSumObservable_sub (nodes : Finset (EuclideanSpace ℝ (Fin 2)))
    (f g : EuclideanSpace ℝ (Fin 2) → ℝ) :
    heightSumObservable nodes (f - g) =
      heightSumObservable nodes f - heightSumObservable nodes g := by
  simp [Finset.sum_sub_distrib]

/-- On any finite node set invariant under diagonal reflection $(x_0, x_1) \mapsto (x_1, x_0)$,
transposed eigenmodes $\varphi_{m, n}$ and $\varphi_{n, m}$ produce identical height-sum
observables. -/
theorem heightSumObservable_membraneEigenmode_swap_eq
    {nodes : Finset (EuclideanSpace ℝ (Fin 2))}
    (hnodes : ∀ p ∈ nodes, WithLp.toLp 2 ![p 1, p 0] ∈ nodes) (m n : ℕ) :
    heightSumObservable nodes (membraneEigenmode m n) =
      heightSumObservable nodes (membraneEigenmode n m) := by
  rw [heightSumObservable_apply, heightSumObservable_apply]
  refine Finset.sum_bij (fun p _ ↦ WithLp.toLp 2 ![p 1, p 0]) hnodes ?_ ?_ ?_
  · intro p₁ _ p₂ _ heq
    ext i
    fin_cases i
    · exact congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) heq
    · exact congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) heq
  · intro q hq
    refine ⟨WithLp.toLp 2 ![q 1, q 0], hnodes q hq, ?_⟩
    ext i
    fin_cases i <;> rfl
  · intro p _
    simp only [membraneEigenmode_apply]
    change Real.sin ((m : ℝ) * Real.pi * p 0) * Real.sin ((n : ℝ) * Real.pi * p 1) =
      Real.sin ((n : ℝ) * Real.pi * p 1) * Real.sin ((m : ℝ) * Real.pi * p 0)
    ring

/-- The antisymmetric degenerate eigenmode $\varphi_{1, 2} - \varphi_{2, 1}$ is a nonzero spatial
field on $\mathbb{R}^2$. -/
theorem membraneEigenmode_one_two_sub_two_one_ne_zero :
    membraneEigenmode 1 2 - membraneEigenmode 2 1 ≠ 0 := by
  intro h
  have hlin := linearIndependent_membraneEigenmode_swap (m := 1) (n := 2)
    (by omega) (by omega) (by omega)
  rw [Fintype.linearIndependent_iff] at hlin
  have hcomb : ∑ i : Fin 2, (![(1 : ℝ), -1] i) • ![membraneEigenmode 1 2, membraneEigenmode 2 1] i =
      0 := by
    rw [Fin.sum_univ_two]
    ext x
    have hx := congrFun h x
    simp only [Pi.sub_apply, Pi.zero_apply] at hx
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    linarith
  have h0 := hlin ![(1 : ℝ), -1] hcomb 0
  norm_num at h0

/-- Spatial-detail loss of the scalar height-sum observable: on any diagonal-symmetric node set,
the nonzero antisymmetric degenerate eigenmode $\varphi_{1, 2} - \varphi_{2, 1}$ lies in the
kernel of `heightSumObservable`. -/
theorem heightSumObservable_membraneEigenmode_one_two_sub_two_one
    {nodes : Finset (EuclideanSpace ℝ (Fin 2))}
    (hnodes : ∀ p ∈ nodes, WithLp.toLp 2 ![p 1, p 0] ∈ nodes) :
    heightSumObservable nodes (membraneEigenmode 1 2 - membraneEigenmode 2 1) = 0 ∧
      membraneEigenmode 1 2 - membraneEigenmode 2 1 ≠ 0 := by
  refine ⟨?_, membraneEigenmode_one_two_sub_two_one_ne_zero⟩
  rw [heightSumObservable_sub, heightSumObservable_membraneEigenmode_swap_eq hnodes 1 2, sub_self]

/-- Dynamic invisibility of antisymmetric oscillations to the scalar height-sum reduction: on any
diagonal-symmetric node set, the antisymmetric superposition of the degenerate $(1, 2)$ and
$(2, 1)$ damped modal waves has identically zero height-sum observable at every time $t$. -/
theorem heightSumObservable_dampedModalWave_one_two_sub_two_one
    {nodes : Finset (EuclideanSpace ℝ (Fin 2))}
    (hnodes : ∀ p ∈ nodes, WithLp.toLp 2 ![p 1, p 0] ∈ nodes)
    (c γ a b t : ℝ) :
    heightSumObservable nodes
      (dampedModalWave c γ 1 2 a b t - dampedModalWave c γ 2 1 a b t) = 0 := by
  have hfactor : dampedModalWave c γ 1 2 a b t - dampedModalWave c γ 2 1 a b t =
      (Real.exp (-(γ / 2) * t) *
        (a * Real.cos (2 * Real.pi * dampedEigenfreq c γ 1 2 * t) +
          b * Real.sin (2 * Real.pi * dampedEigenfreq c γ 1 2 * t))) •
        (membraneEigenmode 1 2 - membraneEigenmode 2 1) := by
    have hfreq := dampedEigenfreq_comm c γ 1 2
    ext x
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, dampedModalWave_apply, ← hfreq]
    ring
  rw [hfactor, heightSumObservable_smul,
    (heightSumObservable_membraneEigenmode_one_two_sub_two_one hnodes).1, mul_zero]

end Papers.arxiv_2203_04728
