module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentin Carlier, Florent Renac, "Invariant
   domain preserving high-order spectral discontinuous approximations of hyperbolic systems",
   arXiv:2203.05452, https://arxiv.org/abs/2203.05452. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SummationByParts.CurvilinearTensor
public import Papers.arxiv_2203_05452.PseudoEquilibriumLocal

import Mathlib.Tactic.Module

/-!
# High-Order Spectral Discontinuous Schemes: Modal DG and Curvilinear DGSEM Core

Complete, `sorry`-free formalization of Sections 4.0, 4.1, and 4.2 (core discretization, metric
closure, and cell-average Euler evolution) of Valentin Carlier and Florent Renac, *Invariant domain
preserving high-order spectral discontinuous approximations of hyperbolic systems*
(`arXiv:2203.05452`).

## Main declarations

- **Section 4.0 (General spectral expansion and explicit Euler residual update)**:
  `spectralExpansion`, `spectralEulerUpdate`, `spectralEuler_residual_eq_zero_iff`.
- **Section 4.1 (Modal Discontinuous Galerkin method)**:
  `modalDGResidual`, `modalDGResidual_const_mode`,
  `spectralEulerUpdate_modalDGResidual_const_mode`, `modalDG_const_mode_conservation_iff`,
  `modalDG_cellAverage_eq_const_mode`, `modalDGResidual_freeStream_eq_zero`,
  `spectralExpansion_trace_quadrature_eq`, `modalDG_idp_of_cfl`,
  `modalDG_exists_pseudoEquilibrium_and_idp`.
- **Section 4.2 (Curvilinear hexahedral DGSEM core)**:
  `finFunctionFinEquiv_update`, `dgsemRefBasis`, `dgsemRefBasis_eval_nodes`, `sum_dgsemRefBasis`,
  `sum_dgsemRefBasis_smul_eq`, `spectralExpansion_dgsemRefBasis_eval_nodes`, `DGSEMFacet`,
  `card_dgsemFacet_succ`, `card_dgsemFacet`, `dgsemFacetNode`, `dgsemFacetRefWeight`,
  `dgsemOutwardNormal`, `dgsemResidual`, `dgsem_surface_sum_kronecker_eq`,
  `sum_tensorWeight_curvilinearFluxDiff_eq_sum_facet`, `dgsem_outwardNormal_sum_eq_zero`,
  `dgsem_satisfiesSurfaceClosure_of_metricIdentities`, `dgsemResidual_freeStream_eq_zero`,
  `sum_dgsemResidual_eq_surface_flux`, `dgsemCellAverage`, `dgsemCellAverage_eulerUpdate_eq`.

## Source correspondence

- `main.tex`:
  - Section 4 (`\label{sec:schemes}`, `\label{eq:DG_num_sol}`, `\label{eqn:fully-discr_DG}`):
    `spectralExpansion`, `spectralEulerUpdate`, `spectralEuler_residual_eq_zero_iff`.
  - Section 4.1 (`\label{sec:modalDG}`, `\label{eqn:weakDG}`, `\label{eq:CFL_modalDG}`):
    `modalDGResidual`, `modalDGResidual_const_mode`,
    `spectralEulerUpdate_modalDGResidual_const_mode`, `modalDG_const_mode_conservation_iff`,
    `modalDG_cellAverage_eq_const_mode`, `modalDGResidual_freeStream_eq_zero`,
    `modalDG_idp_of_cfl`, `modalDG_exists_pseudoEquilibrium_and_idp`.
  - Section 4.2 (`\label{sec:DGSEM}`, `\label{eq:semi-discr_DGSEM-res}`,
    `\label{eq:def_Jkappa_mean}`):
    `finFunctionFinEquiv_update`, `dgsemRefBasis`, `dgsemRefBasis_eval_nodes`, `DGSEMFacet`,
    `card_dgsemFacet`, `dgsemFacetNode`, `dgsemFacetRefWeight`, `dgsemOutwardNormal`,
    `dgsemResidual`, `dgsem_satisfiesSurfaceClosure_of_metricIdentities`,
    `dgsemResidual_freeStream_eq_zero`, `sum_dgsemResidual_eq_surface_flux`,
    `dgsemCellAverage_eulerUpdate_eq`.

## Formalization notes

- **Benign notation omission in Eq. (`\label{eq:CFL_modalDG}`) (line 825)**: the maximum
  wave-speed functional $|\lambda|(\mathbf{u}_h^-(\mathbf{x}_k^\kappa, t^{(n)}),
  \mathbf{u}_h^+(\mathbf{x}_k^\kappa, t^{(n)}))$ omits its third argument $\mathbf{n}_k^\kappa$
  (the unit outward normal from `\eqref{eqn:maxwavespeed}`, `\eqref{eqn:CFL}`, and
  `\eqref{eqn:CFLmodal}`).
-/

@[expose] public section

open Set NumericalAnalysis.DiscontinuousGalerkin NumericalAnalysis.SummationByParts
open scoped Polynomial

namespace Papers.arxiv_2203_05452

open _root_.NumericalAnalysis

namespace NumericalAnalysis


section GeneralSpectralScheme

section ExpansionMonoid
variable {X E : Type*} [AddCommMonoid E] [Module ℝ E] {Np : ℕ}

/-- Cellwise polynomial or spectral expansion
$\mathbf{u}_h(x) = \sum_{k=1}^{N_p} \phi_k^\kappa(x) \mathbf{U}_k^\kappa$. -/
def spectralExpansion (φ : Fin Np → X → ℝ) (U : Fin Np → E) (x : X) : E :=
  ∑ k : Fin Np, φ k x • U k

theorem spectralExpansion_def (φ : Fin Np → X → ℝ) (U : Fin Np → E) :
    spectralExpansion φ U = fun x ↦ ∑ k : Fin Np, φ k x • U k := rfl

@[simp, grind =]
theorem spectralExpansion_apply (φ : Fin Np → X → ℝ) (U : Fin Np → E) (x : X) :
    spectralExpansion φ U x = ∑ k : Fin Np, φ k x • U k := rfl

/-- Zero-vector specialization of `spectralExpansion`. -/
@[grind =]
theorem spectralExpansion_zero (φ : Fin Np → X → ℝ) (x : X) :
    spectralExpansion φ (0 : Fin Np → E) x = 0 := by
  simp [spectralExpansion_apply]

/-- Additivity of `spectralExpansion` in the degree-of-freedom vector `U`. -/
theorem spectralExpansion_add (φ : Fin Np → X → ℝ) (U₁ U₂ : Fin Np → E) (x : X) :
    spectralExpansion φ (U₁ + U₂) x = spectralExpansion φ U₁ x + spectralExpansion φ U₂ x := by
  simp only [spectralExpansion_apply, Pi.add_apply, smul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `spectralExpansion` in the degree-of-freedom vector `U`. -/
theorem spectralExpansion_smul (φ : Fin Np → X → ℝ) (c : ℝ) (U : Fin Np → E) (x : X) :
    spectralExpansion φ (c • U) x = c • spectralExpansion φ U x := by
  simp only [spectralExpansion_apply, Pi.smul_apply, smul_comm _ c, Finset.smul_sum]

end ExpansionMonoid

section EulerUpdateGroup
variable {X E : Type*} [AddCommGroup E] [Module ℝ E] {Np : ℕ}

/-- Subtraction linearity of `spectralExpansion` in the degree-of-freedom vector `U`. -/
theorem spectralExpansion_sub (φ : Fin Np → X → ℝ) (U₁ U₂ : Fin Np → E) (x : X) :
    spectralExpansion φ (U₁ - U₂) x = spectralExpansion φ U₁ x - spectralExpansion φ U₂ x := by
  simp only [spectralExpansion_apply, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]

/-- Explicit forward-Euler degree-of-freedom update
$\mathbf{U}_{k, n+1}^\kappa = \mathbf{U}_{k, n}^\kappa - \frac{\Delta t}{M_k^\kappa}
\mathbf{R}_k^\kappa(\mathbf{u}_h^{(n)})$ associated with diagonal mass entries $M_k^\kappa$. -/
noncomputable def spectralEulerUpdate (M : Fin Np → ℝ) (U R : Fin Np → E) (Δt : ℝ)
    (k : Fin Np) : E :=
  U k - (Δt / M k) • R k

theorem spectralEulerUpdate_def (M : Fin Np → ℝ) (U R : Fin Np → E) (Δt : ℝ) :
    spectralEulerUpdate M U R Δt = fun k ↦ U k - (Δt / M k) • R k := rfl

@[simp, grind =]
theorem spectralEulerUpdate_apply (M : Fin Np → ℝ) (U R : Fin Np → E) (Δt : ℝ) (k : Fin Np) :
    spectralEulerUpdate M U R Δt k = U k - (Δt / M k) • R k := rfl

/-- Zero time-step identity `spectralEulerUpdate M U R 0 k = U k`. -/
@[grind =]
theorem spectralEulerUpdate_zero_dt (M : Fin Np → ℝ) (U R : Fin Np → E) (k : Fin Np) :
    spectralEulerUpdate M U R 0 k = U k := by
  simp [spectralEulerUpdate_apply]

/-- **Exact Forward-Euler Residual Equivalence**: when $M_k^\kappa \ne 0$ and $\Delta t \ne 0$,
the fully discrete balance
$(M_k^\kappa / \Delta t)(\mathbf{U}_{k, n+1}^\kappa - \mathbf{U}_{k, n}^\kappa) +
\mathbf{R}_k^\kappa = 0$ holds if and only if $\mathbf{U}_{k, n+1}^\kappa =
\mathrm{spectralEulerUpdate}\,M\,U\,R\,\Delta t\,k$. -/
theorem spectralEuler_residual_eq_zero_iff {M : Fin Np → ℝ} {U U_next R : Fin Np → E} {Δt : ℝ}
    {k : Fin Np} (hM : M k ≠ 0) (hΔt : Δt ≠ 0) :
    (M k / Δt) • (U_next k - U k) + R k = 0 ↔ U_next k = spectralEulerUpdate M U R Δt k := by
  have hprod1 : (Δt / M k) * (M k / Δt) = 1 := by field_simp [hM, hΔt]
  have hprod2 : (M k / Δt) * (Δt / M k) = 1 := by field_simp [hM, hΔt]
  constructor
  · intro hres
    have hscaled := congrArg ((Δt / M k) • ·) hres
    rw [smul_add, smul_smul, hprod1, one_smul, smul_zero] at hscaled
    rw [spectralEulerUpdate_apply]
    exact eq_sub_of_add_eq (by
      calc
        U_next k + (Δt / M k) • R k = (U_next k - U k + (Δt / M k) • R k) + U k := by module
        _ = 0 + U k := by rw [hscaled]
        _ = U k := zero_add _)
  · intro hU
    rw [hU, spectralEulerUpdate_apply]
    have hdiff : U k - (Δt / M k) • R k - U k = -((Δt / M k) • R k) := by module
    rw [hdiff, smul_neg, smul_smul, hprod2, one_smul, neg_add_cancel]

end EulerUpdateGroup

end GeneralSpectralScheme

/-! ### 2. Section 4.1: Modal Discontinuous Galerkin Method -/

section ModalDG

private lemma normalFlux_finsetSum {E : Type*} [AddCommMonoid E] [Module ℝ E] {ι : Type*}
    {d : ℕ} (s : Finset ι) (f : Fin d → E → E) (v : ι → EuclideanSpace ℝ (Fin d)) (u : E) :
    normalFlux f (∑ a ∈ s, v a) u = ∑ a ∈ s, normalFlux f (v a) u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, normalFlux_add, ih]

end ModalDG

section ModalDGDefs

variable {X E : Type*} [AddCommGroup E] [Module ℝ E] {d Nv Np Nf : ℕ}

/-- Semi-discrete modal DG quadrature residual:
$\mathbf{R}_k^\kappa(\mathbf{u}_h) = \sum_{l=1}^{N_f} s_l^\kappa \phi_k^\kappa(\mathbf{x}_l^\kappa)
\mathbf{h}(\mathbf{u}_h^-(\mathbf{x}_l^\kappa), \mathbf{u}_h^+(\mathbf{x}_l^\kappa),
\mathbf{n}_l^\kappa) - \sum_{i=1}^{N_v} \varpi_i^\kappa
\mathbf{f}(\mathbf{u}_h(\mathbf{y}_i^\kappa)) \cdot \nabla \phi_k^\kappa(\mathbf{y}_i^\kappa)$. -/
def modalDGResidual (f : Fin d → E → E) (hFlux : E → E → EuclideanSpace ℝ (Fin d) → E)
    (φ : Fin Np → X → ℝ) (gradφ : Fin Np → X → EuclideanSpace ℝ (Fin d))
    (ϖ : Fin Nv → ℝ) (y : Fin Nv → X) (s : Fin Nf → ℝ) (x : Fin Nf → X)
    (n : Fin Nf → EuclideanSpace ℝ (Fin d)) (uVol : Fin Nv → E) (uMinus uPlus : Fin Nf → E)
    (k : Fin Np) : E :=
  (∑ l : Fin Nf, s l • (φ k (x l) • hFlux (uMinus l) (uPlus l) (n l))) -
    ∑ i : Fin Nv, ϖ i • normalFlux f (gradφ k (y i)) (uVol i)

theorem modalDGResidual_def (f : Fin d → E → E)
    (hFlux : E → E → EuclideanSpace ℝ (Fin d) → E)
    (φ : Fin Np → X → ℝ) (gradφ : Fin Np → X → EuclideanSpace ℝ (Fin d))
    (ϖ : Fin Nv → ℝ) (y : Fin Nv → X) (s : Fin Nf → ℝ) (x : Fin Nf → X)
    (n : Fin Nf → EuclideanSpace ℝ (Fin d)) (uVol : Fin Nv → E) (uMinus uPlus : Fin Nf → E) :
    modalDGResidual f hFlux φ gradφ ϖ y s x n uVol uMinus uPlus =
      fun k ↦ (∑ l : Fin Nf, s l • (φ k (x l) • hFlux (uMinus l) (uPlus l) (n l))) -
        ∑ i : Fin Nv, ϖ i • normalFlux f (gradφ k (y i)) (uVol i) := rfl

@[simp, grind =]
theorem modalDGResidual_apply (f : Fin d → E → E)
    (hFlux : E → E → EuclideanSpace ℝ (Fin d) → E)
    (φ : Fin Np → X → ℝ) (gradφ : Fin Np → X → EuclideanSpace ℝ (Fin d))
    (ϖ : Fin Nv → ℝ) (y : Fin Nv → X) (s : Fin Nf → ℝ) (x : Fin Nf → X)
    (n : Fin Nf → EuclideanSpace ℝ (Fin d)) (uVol : Fin Nv → E) (uMinus uPlus : Fin Nf → E)
    (k : Fin Np) :
    modalDGResidual f hFlux φ gradφ ϖ y s x n uVol uMinus uPlus k =
      (∑ l : Fin Nf, s l • (φ k (x l) • hFlux (uMinus l) (uPlus l) (n l))) -
        ∑ i : Fin Nv, ϖ i • normalFlux f (gradφ k (y i)) (uVol i) := rfl

/-- On the constant basis mode $\phi_{k_0} \equiv 1$ with $\nabla \phi_{k_0} \equiv 0$, the modal
DG volume integral vanishes identically and `modalDGResidual` reduces to the pure surface flux sum
$\sum_l s_l \mathbf{h}(u_l^-, u_l^+, n_l)$. -/
theorem modalDGResidual_const_mode (f : Fin d → E → E)
    (hFlux : E → E → EuclideanSpace ℝ (Fin d) → E)
    (φ : Fin Np → X → ℝ) (gradφ : Fin Np → X → EuclideanSpace ℝ (Fin d))
    (ϖ : Fin Nv → ℝ) (y : Fin Nv → X) (s : Fin Nf → ℝ) (x : Fin Nf → X)
    (n : Fin Nf → EuclideanSpace ℝ (Fin d)) (uVol : Fin Nv → E) (uMinus uPlus : Fin Nf → E)
    {k₀ : Fin Np} (hφ₀ : ∀ z : X, φ k₀ z = 1) (hgrad₀ : ∀ z : X, gradφ k₀ z = 0) :
    modalDGResidual f hFlux φ gradφ ϖ y s x n uVol uMinus uPlus k₀ =
      ∑ l : Fin Nf, s l • hFlux (uMinus l) (uPlus l) (n l) := by
  simp [modalDGResidual_apply, hφ₀, hgrad₀]

/-- Explicit Euler update at a constant mode $k_0$ (`∀ z, φ k₀ z = 1`, `∀ z, gradφ k₀ z = 0`):
`U k₀ - (Δt / M k₀) • ∑ l, s l • hFlux (uMinus l) (uPlus l) (n l)`. -/
theorem spectralEulerUpdate_modalDGResidual_const_mode (f : Fin d → E → E)
    (hFlux : E → E → EuclideanSpace ℝ (Fin d) → E)
    (φ : Fin Np → X → ℝ) (gradφ : Fin Np → X → EuclideanSpace ℝ (Fin d))
    (M : Fin Np → ℝ) (U : Fin Np → E)
    (ϖ : Fin Nv → ℝ) (y : Fin Nv → X) (s : Fin Nf → ℝ) (x : Fin Nf → X)
    (n : Fin Nf → EuclideanSpace ℝ (Fin d)) (uVol : Fin Nv → E) (uMinus uPlus : Fin Nf → E)
    (Δt : ℝ) {k₀ : Fin Np} (hφ₀ : ∀ z : X, φ k₀ z = 1) (hgrad₀ : ∀ z : X, gradφ k₀ z = 0) :
    spectralEulerUpdate M U
        (modalDGResidual f hFlux φ gradφ ϖ y s x n uVol uMinus uPlus) Δt k₀ =
      U k₀ - (Δt / M k₀) • ∑ l : Fin Nf, s l • hFlux (uMinus l) (uPlus l) (n l) := by
  rw [spectralEulerUpdate_apply,
    modalDGResidual_const_mode f hFlux φ gradφ ϖ y s x n uVol uMinus uPlus hφ₀ hgrad₀]

/-- Equivalence between the discrete modal DG conservation equation at the constant mode $k_0$
and `spectralEulerUpdate` with residual `modalDGResidual`. -/
theorem modalDG_const_mode_conservation_iff (f : Fin d → E → E)
    (hFlux : E → E → EuclideanSpace ℝ (Fin d) → E)
    (φ : Fin Np → X → ℝ) (gradφ : Fin Np → X → EuclideanSpace ℝ (Fin d))
    (M : Fin Np → ℝ) (U U_next : Fin Np → E)
    (ϖ : Fin Nv → ℝ) (y : Fin Nv → X) (s : Fin Nf → ℝ) (x : Fin Nf → X)
    (n : Fin Nf → EuclideanSpace ℝ (Fin d)) (uVol : Fin Nv → E) (uMinus uPlus : Fin Nf → E)
    (Δt : ℝ) {k₀ : Fin Np} (hφ₀ : ∀ z : X, φ k₀ z = 1) (hgrad₀ : ∀ z : X, gradφ k₀ z = 0)
    (hM : M k₀ ≠ 0) (hΔt : Δt ≠ 0) :
    (M k₀ / Δt) • (U_next k₀ - U k₀) +
        ∑ l : Fin Nf, s l • hFlux (uMinus l) (uPlus l) (n l) = 0 ↔
      U_next k₀ =
        spectralEulerUpdate M U
          (modalDGResidual f hFlux φ gradφ ϖ y s x n uVol uMinus uPlus) Δt k₀ := by
  rw [← modalDGResidual_const_mode f hFlux φ gradφ ϖ y s x n uVol uMinus uPlus hφ₀ hgrad₀]
  exact spectralEuler_residual_eq_zero_iff hM hΔt

/-- Under the discrete orthogonality relation
`∀ j : Fin Np, ∑ i : Fin Nv, ϖ i * φ j (y i) = if j = k₀ then 1 else 0` (`hortho0`), the
quadrature average `∑ i : Fin Nv, ϖ i • spectralExpansion φ U (y i)` equals the `k₀`-th modal
coefficient `U k₀`. -/
theorem modalDG_cellAverage_eq_const_mode (φ : Fin Np → X → ℝ) (U : Fin Np → E)
    {ϖ : Fin Nv → ℝ} {y : Fin Nv → X} {k₀ : Fin Np}
    (hortho0 : ∀ j : Fin Np, ∑ i : Fin Nv, ϖ i * φ j (y i) = if j = k₀ then 1 else 0) :
    ∑ i : Fin Nv, ϖ i • spectralExpansion φ U (y i) = U k₀ := by
  simp_rw [spectralExpansion_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have hterm : ∀ j : Fin Np,
      (∑ i : Fin Nv, (ϖ i * φ j (y i)) • U j) = (if j = k₀ then (1 : ℝ) else 0) • U j := fun j ↦ by
    rw [← Finset.sum_smul, hortho0 j]
  have hsum_j : ∑ j : Fin Np, ∑ i : Fin Nv, (ϖ i * φ j (y i)) • U j =
      ∑ j : Fin Np, (if j = k₀ then (1 : ℝ) else 0) • U j :=
    Finset.sum_congr rfl fun j _ ↦ hterm j
  rw [hsum_j, Finset.sum_eq_single k₀]
  · simp
  · intro j _ hjk; simp [hjk]
  · intro hk₀; exact absurd (Finset.mem_univ k₀) hk₀

/-- **Free-Stream Preservation for Modal DG**: for a consistent two-point flux
(`IsConsistentTwoPointFlux Ω f hFlux`) and unit normals `‖n l‖ = 1`, if every test function
satisfies discrete quadrature integration by parts
`∑ i : Fin Nv, ϖ i • gradφ k (y i) = ∑ l : Fin Nf, (s l * φ k (x l)) • n l` (`hibp`), then
`modalDGResidual` vanishes identically on any constant state `u₀ ∈ Ω`. -/
theorem modalDGResidual_freeStream_eq_zero {Ω : Set E} {f : Fin d → E → E}
    {hFlux : E → E → EuclideanSpace ℝ (Fin d) → E} (hcons : IsConsistentTwoPointFlux Ω f hFlux)
    (φ : Fin Np → X → ℝ) (gradφ : Fin Np → X → EuclideanSpace ℝ (Fin d))
    {ϖ : Fin Nv → ℝ} {y : Fin Nv → X} {s : Fin Nf → ℝ} {x : Fin Nf → X}
    {n : Fin Nf → EuclideanSpace ℝ (Fin d)} (hn : ∀ l, ‖n l‖ = 1)
    (hibp : ∀ k : Fin Np, ∑ i : Fin Nv, ϖ i • gradφ k (y i) = ∑ l : Fin Nf, (s l * φ k (x l)) • n l)
    {u₀ : E} (hu₀ : u₀ ∈ Ω) :
    modalDGResidual f hFlux φ gradφ ϖ y s x n (fun _ ↦ u₀) (fun _ ↦ u₀) (fun _ ↦ u₀) = 0 := by
  ext k
  rw [Pi.zero_apply, modalDGResidual_apply]
  have hsurf : (∑ l : Fin Nf, s l • (φ k (x l) • hFlux u₀ u₀ (n l))) =
      ∑ l : Fin Nf, (s l * φ k (x l)) • normalFlux f (n l) u₀ := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hcons u₀ hu₀ (n l) (hn l), smul_smul]
  have hvol : (∑ i : Fin Nv, ϖ i • normalFlux f (gradφ k (y i)) u₀) =
      normalFlux f (∑ i : Fin Nv, ϖ i • gradφ k (y i)) u₀ := by
    rw [normalFlux_finsetSum]
    exact Finset.sum_congr rfl fun i _ ↦ (normalFlux_smul f (ϖ i) (gradφ k (y i)) u₀).symm
  rw [hsurf, hvol, hibp k, normalFlux_finsetSum]
  have hmatch : (∑ l : Fin Nf, normalFlux f ((s l * φ k (x l)) • n l) u₀) =
      ∑ l : Fin Nf, (s l * φ k (x l)) • normalFlux f (n l) u₀ :=
    Finset.sum_congr rfl fun l _ ↦ normalFlux_smul f (s l * φ k (x l)) (n l) u₀
  rw [hmatch, sub_self]

/-- **Trace-Augmented Quadrature Evaluation on `spectralExpansion`**: for any basis
`b : Module.Basis (Fin Np) ℝ P` orthonormal under `ϖ > 0` (`∑ i, ϖ i = 1`) with `1 ∈ P`, the
modal trace-transfer splitting `ν i = ϖ i - ε α i ≥ 0`, `β k = ε s k > 0` exactly reproduces the
cell average `∑ i, ϖ i • spectralExpansion φ U (y i)` on any `spectralExpansion φ U`. -/
theorem spectralExpansion_trace_quadrature_eq [Nonempty (Fin Nf)]
    {P : Submodule ℝ (X → ℝ)} (h1 : (1 : X → ℝ) ∈ P) (b : Module.Basis (Fin Np) ℝ P)
    {ϖ : Fin Nv → ℝ} (hϖ : ∀ i, 0 < ϖ i) (hϖ_sum : ∑ i, ϖ i = 1) {y : Fin Nv → X}
    (hortho : ∀ i j : Fin Np,
      ∑ r : Fin Nv, ϖ r * (b i : X → ℝ) (y r) * (b j : X → ℝ) (y r) = if i = j then 1 else 0)
    {s : Fin Nf → ℝ} (hs : ∀ k, 0 < s k) (x : Fin Nf → X)
    (hNv : (Finset.univ : Finset (Fin Nv)).Nonempty) (U : Fin Np → E) :
    let φ : Fin Np → X → ℝ := fun j z ↦ (b j : X → ℝ) z
    let α := modalTraceAlpha ϖ φ s x y
    let ε := modalTraceEpsilon ϖ α
    let ν : Fin Nv → ℝ := fun i ↦ ϖ i - ε * α i
    let β : Fin Nf → ℝ := fun k ↦ ε * s k
    ∑ i : Fin Nv, ϖ i • spectralExpansion φ U (y i) =
      (∑ i : Fin Nv, ν i • spectralExpansion φ U (y i)) +
        ∑ k : Fin Nf, β k • spectralExpansion φ U (x k) := by
  intro φ α ε ν β
  have hcomp : ∀ c : Fin Np,
      ∑ i : Fin Nv, ϖ i * φ c (y i) =
        ∑ i : Fin Nv, ν i * φ c (y i) + ∑ k : Fin Nf, β k * φ c (x k) := by
    intro c
    have hm := modal_trace_s_div_beta_eq_sup' h1 b hϖ hϖ_sum hortho hs x hNv
    exact hm.2.2.2.2.1 (b c) (b c).2
  simp_rw [spectralExpansion_apply, Finset.smul_sum, smul_smul]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs =>
    arg 1; rw [Finset.sum_comm]
  conv_rhs =>
    arg 2; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← Finset.sum_smul, ← Finset.sum_smul, ← Finset.sum_smul, ← add_smul, hcomp c]

/-- **Modal DG High-Order IDP Cell-Average Bound**:
under an orthonormal modal basis `b` on `P ∋ 1`, normalized positive volume quadrature `ϖ > 0`,
constant mode `k₀` (`φ k₀ ≡ 1`, `gradφ k₀ ≡ 0`, mass `M k₀ = cellVol`), Rusanov balance at
`(uStar, lamStar)` with `uStar ∈ B` and `0 < lamStar`, and the modal CFL condition
`Δt * (cellVol⁻¹ * max_i ∑_j ∑_l s_l φ_j(x_l) φ_j(y_i)) * max lamStar (waveSpeed (uMinus k)
(uPlus k) (n k)) ≤ 1 / 2`, every face update `faceIDPUpdate` belongs to `B`, the modal DG
cell-average update `spectralEulerUpdate M U (modalDGResidual ...)` at mode `k₀` belongs to `B`,
and every quasiconcave functional `ψ` on `B` satisfies its `cellQuasiconcaveBound` lower bound. -/
theorem modalDG_idp_of_cfl [NeZero Nf]
    {P : Submodule ℝ (X → ℝ)} (h1 : (1 : X → ℝ) ∈ P) (b : Module.Basis (Fin Np) ℝ P)
    {ϖ : Fin Nv → ℝ} (hϖ : ∀ i, 0 < ϖ i) (hϖ_sum : ∑ i, ϖ i = 1) {y : Fin Nv → X}
    (hortho : ∀ i j : Fin Np,
      ∑ r : Fin Nv, ϖ r * (b i : X → ℝ) (y r) * (b j : X → ℝ) (y r) = if i = j then 1 else 0)
    (hNv : (Finset.univ : Finset (Fin Nv)).Nonempty)
    {f : Fin d → E → E} {waveSpeed : E → E → EuclideanSpace ℝ (Fin d) → ℝ} {B : Set E}
    {hFlux : E → E → EuclideanSpace ℝ (Fin d) → E}
    (hB : IsInvariantDomain f waveSpeed B)
    (hFlux_idp : SatisfiesLeftInterfaceIDP f waveSpeed B hFlux)
    (gradφ : Fin Np → X → EuclideanSpace ℝ (Fin d))
    {M : Fin Np → ℝ} {cellVol : ℝ} (hVol_pos : 0 < cellVol)
    {k₀ : Fin Np} (hMk₀ : M k₀ = cellVol)
    (hφ₀ : ∀ z : X, (b k₀ : X → ℝ) z = 1) (hgrad₀ : ∀ z : X, gradφ k₀ z = 0)
    (U : Fin Np → E)
    (hortho0 : ∀ j : Fin Np, ∑ i : Fin Nv, ϖ i * (b j : X → ℝ) (y i) = if j = k₀ then 1 else 0)
    (ϖRaw : Fin Nv → ℝ)
    {s : Fin Nf → ℝ} (hs : ∀ k, 0 < s k) (x : Fin Nf → X)
    {n : Fin Nf → EuclideanSpace ℝ (Fin d)} (hn : ∀ k, ‖n k‖ = 1)
    {Δt : ℝ} (hΔt : 0 ≤ Δt)
    (uVolRaw : Fin Nv → E) (uPlus : Fin Nf → E)
    (huVol : ∀ i, spectralExpansion (fun j z ↦ (b j : X → ℝ) z) U (y i) ∈ B)
    (huMinus : ∀ k, spectralExpansion (fun j z ↦ (b j : X → ℝ) z) U (x k) ∈ B)
    (huPlus : ∀ k, uPlus k ∈ B)
    {uStar : E} (huStar : uStar ∈ B) {lamStar : ℝ}
    (hlam_pos : 0 < lamStar)
    (hlam_ge : ∀ k,
      waveSpeed uStar (spectralExpansion (fun j z ↦ (b j : X → ℝ) z) U (x k)) (n k) ≤ lamStar)
    (hbal : ∑ k : Fin Nf,
      s k • rusanovDirFlux f lamStar uStar
        (spectralExpansion (fun j z ↦ (b j : X → ℝ) z) U (x k)) (n k) = 0)
    (hcfl : let φ : Fin Np → X → ℝ := fun j z ↦ (b j : X → ℝ) z
      ∀ k : Fin Nf, Δt * (cellVol⁻¹ * Finset.univ.sup' hNv
        (fun i ↦ ∑ j : Fin Np, ∑ l : Fin Nf, s l * φ j (x l) * φ j (y i))) *
          max lamStar (waveSpeed (spectralExpansion φ U (x k)) (uPlus k) (n k)) ≤ 1 / 2) :
    let φ : Fin Np → X → ℝ := fun j z ↦ (b j : X → ℝ) z
    let uVol : Fin Nv → E := fun i ↦ spectralExpansion φ U (y i)
    let uMinus : Fin Nf → E := fun k ↦ spectralExpansion φ U (x k)
    let sVol : Fin Nf → ℝ := fun k ↦ s k / cellVol
    let α := modalTraceAlpha ϖ φ s x y
    let ε := modalTraceEpsilon ϖ α
    let β : Fin Nf → ℝ := fun k ↦ ε * s k
    let uAvgNext := spectralEulerUpdate M U
      (modalDGResidual f hFlux φ gradφ ϖRaw y s x n uVolRaw uMinus uPlus) Δt k₀
    (∀ k : Fin Nf,
        faceIDPUpdate f hFlux Δt sVol β n uMinus uPlus uStar (fun _ ↦ lamStar) k ∈ B) ∧
      uAvgNext ∈ B ∧
      ∀ ψ : E → ℝ, QuasiconcaveOn ℝ B ψ →
        cellQuasiconcaveBound ψ uVol
          (faceIDPUpdate f hFlux Δt sVol β n uMinus uPlus uStar (fun _ ↦ lamStar)) ≤
          ψ uAvgNext := by
  intro φ uVol uMinus sVol α ε β uAvgNext
  have hm := modal_trace_s_div_beta_eq_sup' h1 b hϖ hϖ_sum hortho hs x hNv
  dsimp only at hm
  obtain ⟨_, hν_nn, hβ_pos, hsum1, _, hs_div_β, hε_inv⟩ := hm
  have hsVol_nn : ∀ k : Fin Nf, 0 ≤ sVol k := fun k ↦ div_nonneg (hs k).le hVol_pos.le
  have hmean : uAvgNext = U k₀ - Δt • ∑ k : Fin Nf, sVol k • hFlux (uMinus k) (uPlus k) (n k) := by
    dsimp only [uAvgNext]
    rw [spectralEulerUpdate_modalDGResidual_const_mode f hFlux φ gradφ M U ϖRaw y s x n
      uVolRaw uMinus uPlus Δt hφ₀ hgrad₀, hMk₀, div_eq_mul_inv, Finset.smul_sum]
    congr 1
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [sVol]
    rw [smul_smul, smul_smul]
    congr 1
    ring
  have hquad : U k₀ =
      (∑ i : Fin Nv, (ϖ i - ε * α i) • uVol i) + ∑ k : Fin Nf, β k • uMinus k := by
    have htr := spectralExpansion_trace_quadrature_eq h1 b hϖ hϖ_sum hortho hs x hNv U
    dsimp only at htr
    rw [← modalDG_cellAverage_eq_const_mode φ U hortho0]
    exact htr
  have hbal_vol : ∑ k : Fin Nf, sVol k • rusanovDirFlux f lamStar uStar (uMinus k) (n k) = 0 := by
    have hfactor : (∑ k : Fin Nf, sVol k • rusanovDirFlux f lamStar uStar (uMinus k) (n k)) =
        cellVol⁻¹ • ∑ k : Fin Nf, s k • rusanovDirFlux f lamStar uStar (uMinus k) (n k) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [sVol]
      rw [div_eq_inv_mul, mul_smul]
    rw [hfactor, hbal, smul_zero]
  have hcfl_vol : ∀ k : Fin Nf,
      Δt * (sVol k / β k) * max lamStar (waveSpeed (uMinus k) (uPlus k) (n k)) ≤ 1 / 2 := by
    intro k
    have hratio : sVol k / β k = cellVol⁻¹ * ε⁻¹ := by
      dsimp only [sVol]
      rw [div_right_comm, hs_div_β k, div_eq_inv_mul, mul_comm]
    rw [hratio, hε_inv]
    exact hcfl k
  exact cellAverage_mem_invariantDomain_of_cfl hB hFlux_idp hΔt hν_nn hsVol_nn hβ_pos hsum1 hn
    huVol huMinus huPlus huStar hlam_pos hlam_ge hmean hquad hbal_vol hcfl_vol

end ModalDGDefs

section ModalDGNormed

/-- **End-to-End Modal DG Pseudo-Equilibrium and Quasiconcave Limiter Bound**:
combining `exists_pseudoEquilibrium_of_continuousOn`, `modalDG_idp_of_cfl`, and
`multiQuasiconcaveTheta_mem_and_le_of_continuousOn` in a normed space `E`, if each face wave speed
is continuous on `B` and `ψ` is a finite family of continuous quasiconcave constraints on `B`, then
there exists `(uStar, lamStar)` for which the modal DG update satisfies `uAvgNext ∈ B`, preserves
all quasiconcave bounds `m c = cellQuasiconcaveBound (ψ c) uVol uFaceNext`, and any limited nodal
field `uNext` (`uNext_avg = uAvgNext`, `uNext z ∈ B`) limited around `uAvgNext` by
`multiQuasiconcaveTheta` remains in `B`, preserves the discrete quadrature cell average `uAvgNext`,
and enforces `m c ≤ ψ c (uLimited z)` simultaneously for all constraints and nodes. -/
theorem modalDG_exists_pseudoEquilibrium_and_idp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} {d Nv Np Nf : ℕ}
    [NeZero Nf] {P : Submodule ℝ (X → ℝ)} (h1 : (1 : X → ℝ) ∈ P) (b : Module.Basis (Fin Np) ℝ P)
    {ϖ : Fin Nv → ℝ} (hϖ : ∀ i, 0 < ϖ i) (hϖ_sum : ∑ i, ϖ i = 1) {y : Fin Nv → X}
    (hortho : ∀ i j : Fin Np,
      ∑ r : Fin Nv, ϖ r * (b i : X → ℝ) (y r) * (b j : X → ℝ) (y r) = if i = j then 1 else 0)
    (hNv : (Finset.univ : Finset (Fin Nv)).Nonempty)
    {f : Fin d → E → E} {waveSpeed : E → E → EuclideanSpace ℝ (Fin d) → ℝ} {B : Set E}
    {hFlux : E → E → EuclideanSpace ℝ (Fin d) → E}
    (hB : IsInvariantDomain f waveSpeed B)
    (hFlux_idp : SatisfiesLeftInterfaceIDP f waveSpeed B hFlux)
    (gradφ : Fin Np → X → EuclideanSpace ℝ (Fin d))
    {M : Fin Np → ℝ} {cellVol : ℝ} (hVol_pos : 0 < cellVol)
    {k₀ : Fin Np} (hMk₀ : M k₀ = cellVol)
    (hφ₀ : ∀ z : X, (b k₀ : X → ℝ) z = 1) (hgrad₀ : ∀ z : X, gradφ k₀ z = 0)
    (U : Fin Np → E)
    (hortho0 : ∀ j : Fin Np, ∑ i : Fin Nv, ϖ i * (b j : X → ℝ) (y i) = if j = k₀ then 1 else 0)
    (ϖRaw : Fin Nv → ℝ)
    {s : Fin Nf → ℝ} (hs : ∀ k, 0 < s k) (x : Fin Nf → X)
    {n : Fin Nf → EuclideanSpace ℝ (Fin d)} (hn : ∀ k, ‖n k‖ = 1)
    (hcl : SatisfiesSurfaceClosure s n)
    (uVolRaw : Fin Nv → E) (uPlus : Fin Nf → E)
    (huVol : ∀ i, spectralExpansion (fun j z ↦ (b j : X → ℝ) z) U (y i) ∈ B)
    (huMinus : ∀ k, spectralExpansion (fun j z ↦ (b j : X → ℝ) z) U (x k) ∈ B)
    (huPlus : ∀ k, uPlus k ∈ B)
    (hcont_ws : ∀ k : Fin Nf,
      ContinuousOn (fun u ↦ waveSpeed u (spectralExpansion (fun j z ↦ (b j : X → ℝ) z) U (x k))
        (n k)) B)
    {ι : Type*} (C : Finset ι) {ψ : ι → E → ℝ}
    (hψ : ∀ c ∈ C, QuasiconcaveOn ℝ B (ψ c)) (hcont_ψ : ∀ c ∈ C, ContinuousOn (ψ c) B) :
    let φ : Fin Np → X → ℝ := fun j z ↦ (b j : X → ℝ) z
    let uVol : Fin Nv → E := fun i ↦ spectralExpansion φ U (y i)
    let uMinus : Fin Nf → E := fun k ↦ spectralExpansion φ U (x k)
    let sVol : Fin Nf → ℝ := fun k ↦ s k / cellVol
    let α := modalTraceAlpha ϖ φ s x y
    let ε := modalTraceEpsilon ϖ α
    let ν : Fin Nv → ℝ := fun i ↦ ϖ i - ε * α i
    let β : Fin Nf → ℝ := fun k ↦ ε * s k
    ∃ uStar ∈ B, ∃ lamStar : ℝ,
      0 < lamStar ∧
      uStar = pseudoEquilibriumState f s n uMinus lamStar ∧
      (∀ k : Fin Nf, waveSpeed uStar (uMinus k) (n k) ≤ lamStar) ∧
      ∑ k : Fin Nf, s k • rusanovDirFlux f lamStar uStar (uMinus k) (n k) = 0 ∧
      ∀ {Δt : ℝ}, 0 ≤ Δt →
        (∀ k : Fin Nf, Δt * (cellVol⁻¹ * Finset.univ.sup' hNv
          (fun i ↦ ∑ j : Fin Np, ∑ l : Fin Nf, s l * φ j (x l) * φ j (y i))) *
            max lamStar (waveSpeed (uMinus k) (uPlus k) (n k)) ≤ 1 / 2) →
        let uAvgNext := spectralEulerUpdate M U
          (modalDGResidual f hFlux φ gradφ ϖRaw y s x n uVolRaw uMinus uPlus) Δt k₀
        let uFaceNext := faceIDPUpdate f hFlux Δt sVol β n uMinus uPlus uStar (fun _ ↦ lamStar)
        (∀ k : Fin Nf, uFaceNext k ∈ B) ∧
          uAvgNext ∈ B ∧
          (∀ c ∈ C, cellQuasiconcaveBound (ψ c) uVol uFaceNext ≤ ψ c uAvgNext) ∧
          ∀ {Z : Type*} (S : Finset Z) (hS : S.Nonempty) (pts : Fin Nv ⊕ Fin Nf → Z)
            (uNext : Z → E),
            (∀ z ∈ S, uNext z ∈ B) →
            (∑ i : Fin Nv, ν i • uNext (pts (Sum.inl i))) +
              ∑ k : Fin Nf, β k • uNext (pts (Sum.inr k)) = uAvgNext →
            let m := fun c ↦ cellQuasiconcaveBound (ψ c) uVol uFaceNext
            let θ := multiQuasiconcaveTheta C S hS ψ m uAvgNext uNext
            (∀ z ∈ S, entropyScalingPath uAvgNext uNext θ z ∈ B) ∧
              (∀ c ∈ C, ∀ z ∈ S, m c ≤ ψ c (entropyScalingPath uAvgNext uNext θ z)) ∧
              (∑ i : Fin Nv, ν i • entropyScalingPath uAvgNext uNext θ (pts (Sum.inl i))) +
                ∑ k : Fin Nf, β k • entropyScalingPath uAvgNext uNext θ (pts (Sum.inr k)) =
                  uAvgNext := by
  intro φ uVol uMinus sVol α ε ν β
  obtain ⟨uStar, huStar_mem, lamStar, hlam_pos, hpeq, hbd, hbal⟩ :=
    exists_pseudoEquilibrium_of_continuousOn hB hs hn hcl huMinus hcont_ws
  refine ⟨uStar, huStar_mem, lamStar, hlam_pos, hpeq, hbd, hbal, fun {Δt} hΔt hcfl ↦ ?_⟩
  intro uAvgNext uFaceNext
  have hidp := modalDG_idp_of_cfl h1 b hϖ hϖ_sum hortho hNv hB hFlux_idp gradφ hVol_pos hMk₀
    hφ₀ hgrad₀ U hortho0 ϖRaw hs x hn hΔt uVolRaw uPlus huVol huMinus huPlus huStar_mem
    hlam_pos hbd hbal hcfl
  refine ⟨hidp.1, hidp.2.1, fun c hc ↦ hidp.2.2 (ψ c) (hψ c hc), ?_⟩
  intro Z S hS pts uNext huNext hquad m θ
  have hm_adm : ∀ c ∈ C, m c ≤ ψ c uAvgNext := fun c hc ↦ hidp.2.2 (ψ c) (hψ c hc)
  have hlim := multiQuasiconcaveTheta_mem_and_le_of_continuousOn hS hB.convex hidp.2.1 huNext
    hψ hm_adm hcont_ψ
  have hm_weights := modal_trace_s_div_beta_eq_sup' h1 b hϖ hϖ_sum hortho hs x hNv
  have havg : (∑ i : Fin Nv, ν i • entropyScalingPath uAvgNext uNext θ (pts (Sum.inl i))) +
      ∑ k : Fin Nf, β k • entropyScalingPath uAvgNext uNext θ (pts (Sum.inr k)) = uAvgNext :=
    split_quadrature_entropyScalingPath_eq hm_weights.2.2.2.1 hquad θ
  exact ⟨hlim.1, hlim.2, havg⟩

end ModalDGNormed

/-! ### 3. Section 4.2: Curvilinear Hexahedral DGSEM & Metric Surface Closure -/

section DGSEMCore

/-- Directional coordinate-update shift identity for the radix-`(p + 1)` flattening
`finFunctionFinEquiv`: replacing coordinate `j` of `idx` by `l` shifts the linear index by
`(l - idx j) * (p + 1) ^ j`, stated in subtraction-free `ℕ` form. -/
theorem finFunctionFinEquiv_update {d p : ℕ} (idx : Fin d → Fin (p + 1))
    (j : Fin d) (l : Fin (p + 1)) :
    (finFunctionFinEquiv (Function.update idx j l) : ℕ) + (idx j : ℕ) * (p + 1) ^ (j : ℕ) =
      (finFunctionFinEquiv idx : ℕ) + (l : ℕ) * (p + 1) ^ (j : ℕ) := by
  rw [finFunctionFinEquiv_apply, finFunctionFinEquiv_apply,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase (Finset.univ : Finset (Fin d))
      (fun i ↦ (idx i : ℕ) * (p + 1) ^ (i : ℕ)) (Finset.mem_univ j)]
  have hrest : ∑ i ∈ Finset.univ.erase j,
      (Function.update idx j l i : ℕ) * (p + 1) ^ (i : ℕ) =
    ∑ i ∈ Finset.univ.erase j, (idx i : ℕ) * (p + 1) ^ (i : ℕ) :=
    Finset.sum_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  rw [hrest, Function.update_self]
  ring

/-- Unifying tensor-product Lagrange basis function
$\phi_{\mathbf{i}}(\xi) = \prod_{\alpha=1}^d \ell_{i_\alpha}(\xi_\alpha)$ on `Fin d → ℝ`
(`[-1, 1]^d`) at polynomial degree `p`. -/
noncomputable def dgsemRefBasis {d p : ℕ} (idx : Fin d → Fin (p + 1)) (ξ : Fin d → ℝ) : ℝ :=
  ∏ α : Fin d, (Lagrange.basis Finset.univ (gllRefNodes p) (idx α)).eval (ξ α)

theorem dgsemRefBasis_def {d p : ℕ} (idx : Fin d → Fin (p + 1)) (ξ : Fin d → ℝ) :
    dgsemRefBasis idx ξ =
      ∏ α : Fin d, (Lagrange.basis Finset.univ (gllRefNodes p) (idx α)).eval (ξ α) := rfl

@[simp, grind =]
theorem dgsemRefBasis_apply {d p : ℕ} (idx : Fin d → Fin (p + 1)) (ξ : Fin d → ℝ) :
    dgsemRefBasis idx ξ =
      ∏ α : Fin d, (Lagrange.basis Finset.univ (gllRefNodes p) (idx α)).eval (ξ α) := rfl

/-- Cardinal Kronecker-delta interpolation property of `dgsemRefBasis` at the tensor-product
GLL nodes $\xi_{\mathbf{j}} = (\xi_{j_1}, \dots, \xi_{j_d})$. -/
theorem dgsemRefBasis_eval_nodes {d p : ℕ} (idx j : Fin d → Fin (p + 1)) :
    dgsemRefBasis idx (fun α ↦ gllRefNodes p (j α)) = if idx = j then 1 else 0 := by
  classical
  have hinj : Set.InjOn (gllRefNodes p) (Finset.univ : Finset (Fin (p + 1))) :=
    (injective_gllRefNodes p).injOn
  rw [dgsemRefBasis_apply]
  by_cases h : idx = j
  · subst h
    simp only [↓reduceIte]
    exact Finset.prod_eq_one fun α _ ↦ Lagrange.eval_basis_self hinj (Finset.mem_univ (idx α))
  · simp only [h, ↓reduceIte]
    have hex : ∃ α : Fin d, idx α ≠ j α := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    obtain ⟨α₀, hα₀⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ α₀) ?_
    exact Lagrange.eval_basis_of_ne hα₀ (Finset.mem_univ (j α₀))

/-- Partition of unity $\sum_{\mathbf{i}} \phi_{\mathbf{i}}(\xi) = 1$ for `dgsemRefBasis`
everywhere on $\mathbb{R}^d$. -/
theorem sum_dgsemRefBasis {d p : ℕ} (ξ : Fin d → ℝ) :
    ∑ idx : Fin d → Fin (p + 1), dgsemRefBasis idx ξ = 1 := by
  have hinj : Set.InjOn (gllRefNodes p) (Finset.univ : Finset (Fin (p + 1))) :=
    (injective_gllRefNodes p).injOn
  have h1D : ∀ α : Fin d,
      ∑ i : Fin (p + 1), (Lagrange.basis Finset.univ (gllRefNodes p) i).eval (ξ α) = 1 :=
    fun α ↦ by
      have hsum := congrArg (fun r : ℝ[X] ↦ r.eval (ξ α)) (Lagrange.sum_basis hinj
        Finset.univ_nonempty)
      simpa [Polynomial.eval_finsetSum] using hsum
  simp_rw [dgsemRefBasis_apply]
  rw [← Fintype.prod_sum (fun α i ↦ (Lagrange.basis Finset.univ (gllRefNodes p) i).eval (ξ α))]
  exact Finset.prod_eq_one fun α _ ↦ h1D α

/-- Evaluating `∑ idx, dgsemRefBasis idx (fun α ↦ gllRefNodes p (j α)) • U idx` collapses
immediately to `U j`. -/
theorem sum_dgsemRefBasis_smul_eq {E : Type*} [AddCommMonoid E] [Module ℝ E] {d p : ℕ}
    (U : (Fin d → Fin (p + 1)) → E) (j : Fin d → Fin (p + 1)) :
    ∑ idx : Fin d → Fin (p + 1),
        dgsemRefBasis idx (fun α ↦ gllRefNodes p (j α)) • U idx = U j := by
  classical
  simp_rw [dgsemRefBasis_eval_nodes]
  rw [Finset.sum_eq_single j]
  · simp
  · intro idx _ hidx; simp [hidx]
  · intro hmem; exact absurd (Finset.mem_univ j) hmem

/-- `spectralExpansion` using the flattened DGSEM Lagrange basis along `finFunctionFinEquiv`
recovers `U j` at every tensor GLL node `j`. -/
theorem spectralExpansion_dgsemRefBasis_eval_nodes {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {d p : ℕ} (U : (Fin d → Fin (p + 1)) → E) (j : Fin d → Fin (p + 1)) :
    spectralExpansion (fun k ξ ↦ dgsemRefBasis ((@finFunctionFinEquiv (p + 1) d).symm k) ξ)
      (fun k ↦ U ((@finFunctionFinEquiv (p + 1) d).symm k))
      (fun α ↦ gllRefNodes p (j α)) = U j := by
  rw [spectralExpansion_apply, (@finFunctionFinEquiv (p + 1) d).symm.sum_comp (fun idx ↦
    dgsemRefBasis idx (fun α ↦ gllRefNodes p (j α)) • U idx)]
  exact sum_dgsemRefBasis_smul_eq U j

/-- A boundary facet of the `d`-dimensional reference cube `[-1, 1]^d` consists of a coordinate axis
`α : Fin d`, a sign `side : Bool` (`false` = `-1` at index `0`, `true` = `+1` at index `p`), and
the remaining `(d - 1)` tangential GLL indices `perp : {β : Fin d // β ≠ α} → Fin (p + 1)`. -/
structure DGSEMFacet (d p : ℕ) where
  /-- Normal reference coordinate axis $\alpha \in \{0, \dots, d - 1\}$. -/
  axis : Fin d
  /-- Endpoint face orientation (`false` at $\xi_\alpha = -1$, `true` at $\xi_\alpha = +1$). -/
  side : Bool
  /-- Tangential GLL node indices along all remaining coordinate axes $\beta \ne \alpha$. -/
  perp : {β : Fin d // β ≠ axis} → Fin (p + 1)
  deriving DecidableEq

/-- The signed endpoint GLL index (`0` for `false`, `Fin.last p` for `true`) along the facet
normal axis. -/
def DGSEMFacet.sideIdx {d p : ℕ} (k : DGSEMFacet d p) : Fin (p + 1) :=
  if k.side then Fin.last p else 0

theorem DGSEMFacet.sideIdx_def {d p : ℕ} (k : DGSEMFacet d p) :
    k.sideIdx = if k.side then Fin.last p else 0 := rfl

@[simp, grind =]
theorem DGSEMFacet.sideIdx_of_side_eq_true {d p : ℕ} {k : DGSEMFacet d p} (h : k.side = true) :
    k.sideIdx = Fin.last p := by
  simp [DGSEMFacet.sideIdx_def, h]

@[simp, grind =]
theorem DGSEMFacet.sideIdx_of_side_eq_false {d p : ℕ} {k : DGSEMFacet d p} (h : k.side = false) :
    k.sideIdx = 0 := by
  simp [DGSEMFacet.sideIdx_def, h]

/-- The signed outward reference normal component (`-1` for `false`, `+1` for `true`). -/
def DGSEMFacet.sign {d p : ℕ} (k : DGSEMFacet d p) : ℝ :=
  if k.side then 1 else -1

theorem DGSEMFacet.sign_def {d p : ℕ} (k : DGSEMFacet d p) :
    k.sign = if k.side then 1 else -1 := rfl

@[simp, grind =]
theorem DGSEMFacet.abs_sign {d p : ℕ} (k : DGSEMFacet d p) : |k.sign| = 1 := by
  rw [DGSEMFacet.sign_def]
  split_ifs <;> norm_num

/-- The outward normal orientation sign `k.sign` of any facet `k` is nonzero. -/
theorem DGSEMFacet.sign_ne_zero {d p : ℕ} (k : DGSEMFacet d p) : k.sign ≠ 0 := by
  rw [DGSEMFacet.sign_def]
  split_ifs <;> norm_num

/-- The volume GLL multi-index `Fin d → Fin (p + 1)` on the boundary facet `k : DGSEMFacet d p`. -/
def dgsemFacetNode {d p : ℕ} (k : DGSEMFacet d p) : Fin d → Fin (p + 1) :=
  (Equiv.funSplitAt k.axis (Fin (p + 1))).symm (k.sideIdx, k.perp)

theorem dgsemFacetNode_def {d p : ℕ} (k : DGSEMFacet d p) :
    dgsemFacetNode k = (Equiv.funSplitAt k.axis (Fin (p + 1))).symm (k.sideIdx, k.perp) := rfl

@[simp, grind =]
theorem dgsemFacetNode_axis {d p : ℕ} (k : DGSEMFacet d p) :
    dgsemFacetNode k k.axis = k.sideIdx := by
  simp [dgsemFacetNode, Equiv.funSplitAt, Equiv.piSplitAt]

@[simp, grind =]
theorem dgsemFacetNode_of_ne {d p : ℕ} (k : DGSEMFacet d p) {β : Fin d} (hβ : β ≠ k.axis) :
    dgsemFacetNode k β = k.perp ⟨β, hβ⟩ := by
  simp [dgsemFacetNode, Equiv.funSplitAt, Equiv.piSplitAt, hβ]

/-- Exact equivalence between `DGSEMFacet d p` and `(α : Fin d) × Bool ×
({β : Fin d // β ≠ α} → Fin (p + 1))`. -/
def dgsemFacetEquiv (d p : ℕ) :
    DGSEMFacet d p ≃ (α : Fin d) × Bool × ({β : Fin d // β ≠ α} → Fin (p + 1)) where
  toFun k := ⟨k.axis, k.side, k.perp⟩
  invFun x := ⟨x.1, x.2.1, x.2.2⟩
  left_inv k := by cases k; rfl
  right_inv x := by rcases x with ⟨_, _, _⟩; rfl

@[simp, grind =]
theorem dgsemFacetEquiv_apply (d p : ℕ) (k : DGSEMFacet d p) :
    dgsemFacetEquiv d p k = ⟨k.axis, k.side, k.perp⟩ := rfl

@[simp, grind =]
theorem dgsemFacetEquiv_symm_axis (d p : ℕ) (α : Fin d) (b : Bool)
    (perp : {β : Fin d // β ≠ α} → Fin (p + 1)) :
    ((dgsemFacetEquiv d p).symm ⟨α, b, perp⟩).axis = α := rfl

@[simp, grind =]
theorem dgsemFacetEquiv_symm_side (d p : ℕ) (α : Fin d) (b : Bool)
    (perp : {β : Fin d // β ≠ α} → Fin (p + 1)) :
    ((dgsemFacetEquiv d p).symm ⟨α, b, perp⟩).side = b := rfl

@[simp, grind =]
theorem dgsemFacetEquiv_symm_perp (d p : ℕ) (α : Fin d) (b : Bool)
    (perp : {β : Fin d // β ≠ α} → Fin (p + 1)) :
    ((dgsemFacetEquiv d p).symm ⟨α, b, perp⟩).perp = perp := rfl

@[simp, grind =]
theorem dgsemFacetNode_equiv_symm_of_ne (d p : ℕ) (α : Fin d) (b : Bool)
    (perp : {β : Fin d // β ≠ α} → Fin (p + 1)) {β : Fin d} (hβα : β ≠ α) :
    dgsemFacetNode ((dgsemFacetEquiv d p).symm ⟨α, b, perp⟩) β = perp ⟨β, hβα⟩ :=
  dgsemFacetNode_of_ne ((dgsemFacetEquiv d p).symm ⟨α, b, perp⟩) hβα

/-- Finite enumeration of `DGSEMFacet d p` transported along `dgsemFacetEquiv d p`. -/
noncomputable instance instFintypeDGSEMFacet (d p : ℕ) : Fintype (DGSEMFacet d p) :=
  Fintype.ofEquiv _ (dgsemFacetEquiv d p).symm

/-- Exact cardinality of `DGSEMFacet (d + 1) p`: `2 * (d + 1) * (p + 1) ^ d`. -/
theorem card_dgsemFacet_succ (d p : ℕ) :
    Fintype.card (DGSEMFacet (d + 1) p) = 2 * (d + 1) * (p + 1) ^ d := by
  rw [Fintype.card_congr (dgsemFacetEquiv (d + 1) p), Fintype.card_sigma]
  have hper : ∀ α : Fin (d + 1),
      Fintype.card (Bool × ({β : Fin (d + 1) // β ≠ α} → Fin (p + 1))) = 2 * (p + 1) ^ d := by
    intro α
    rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, Fintype.card_fin]
    have hsub : Fintype.card {β : Fin (d + 1) // β ≠ α} = d := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin]
      simp
    rw [hsub]
  simp_rw [hper, Finset.sum_const, Finset.card_fin, smul_eq_mul]
  ring

/-- Exact cardinality of `DGSEMFacet d p`: `2 * d * (p + 1) ^ (d - 1)` for `1 ≤ d` (and `0` for
`d = 0`). -/
theorem card_dgsemFacet {d : ℕ} (hd : 1 ≤ d) (p : ℕ) :
    Fintype.card (DGSEMFacet d p) = 2 * d * (p + 1) ^ (d - 1) := by
  rcases d with _ | d
  · omega
  · simpa using card_dgsemFacet_succ d p

/-- Whenever `1 ≤ d`, `DGSEMFacet d p` is nonempty. -/
theorem nonempty_dgsemFacet {d : ℕ} (hd : 1 ≤ d) (p : ℕ) : Nonempty (DGSEMFacet d p) :=
  ⟨⟨⟨0, hd⟩, false, fun _ ↦ 0⟩⟩

/-- Whenever `[NeZero d]`, `DGSEMFacet d p` has strictly positive cardinality. -/
instance instNeZeroCardDGSEMFacet (d p : ℕ) [NeZero d] :
    NeZero (Fintype.card (DGSEMFacet d p)) :=
  ⟨by
    have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
    rw [card_dgsemFacet hd p]
    positivity⟩

/-- Surface reference quadrature weight $\omega_k^f = \prod_{\beta \ne \alpha} \omega_{k_\beta}$
for a DGSEM boundary facet node `k : DGSEMFacet d p`. -/
noncomputable def dgsemFacetRefWeight {d p : ℕ} (k : DGSEMFacet d p) : ℝ :=
  ∏ β : {β : Fin d // β ≠ k.axis}, DiscontinuousGalerkin.gllRefWeights p (k.perp β)

theorem dgsemFacetRefWeight_def {d p : ℕ} (k : DGSEMFacet d p) :
    dgsemFacetRefWeight k =
      ∏ β : {β : Fin d // β ≠ k.axis}, DiscontinuousGalerkin.gllRefWeights p (k.perp β) := rfl

/-- For `1 ≤ p`, every DGSEM facet reference weight `dgsemFacetRefWeight k` is strictly positive.
-/
theorem dgsemFacetRefWeight_pos {d p : ℕ} (hp : 1 ≤ p) (k : DGSEMFacet d p) :
    0 < dgsemFacetRefWeight k :=
  Finset.prod_pos fun _ _ ↦ DiscontinuousGalerkin.gllRefWeights_pos hp _

/-- Exact factorization `tensorWeight (gllRefWeights p) (dgsemFacetNode k) =
gllRefWeights p k.sideIdx * dgsemFacetRefWeight k`. -/
theorem tensorWeight_dgsemFacetNode {d p : ℕ} (k : DGSEMFacet d p) :
    tensorWeight (DiscontinuousGalerkin.gllRefWeights p) (dgsemFacetNode k) =
      DiscontinuousGalerkin.gllRefWeights p k.sideIdx * dgsemFacetRefWeight k := by
  rw [tensorWeight_eq_mul_prod_erase _ k.axis, dgsemFacetNode_axis, dgsemFacetRefWeight_def]
  congr 1
  rw [← Finset.prod_coe_sort (Finset.univ.erase k.axis)]
  refine Fintype.prod_equiv
    { toFun := fun x ↦ ⟨x.1, (Finset.mem_erase.mp x.2).1⟩
      invFun := fun y ↦ ⟨y.1, Finset.mem_erase.mpr ⟨y.2, Finset.mem_univ y.1⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl } _ _ fun x ↦ ?_
  simp [(Finset.mem_erase.mp x.2).1]

/-- Scaled outward physical normal vector `s_k • n_k` at a DGSEM boundary facet node `k`:
`ω_k^f * k.sign * ∑ l, Ja k.axis l (dgsemFacetNode k) • e_l`. -/
noncomputable def dgsemScaledNormal {d p : ℕ}
    (Ja : Fin d → Fin d → (Fin d → Fin (p + 1)) → ℝ) (k : DGSEMFacet d p) :
    EuclideanSpace ℝ (Fin d) :=
  (dgsemFacetRefWeight k * k.sign) •
    ∑ l : Fin d, Ja k.axis l (dgsemFacetNode k) • EuclideanSpace.single l (1 : ℝ)

theorem dgsemScaledNormal_def {d p : ℕ}
    (Ja : Fin d → Fin d → (Fin d → Fin (p + 1)) → ℝ) (k : DGSEMFacet d p) :
    dgsemScaledNormal Ja k = (dgsemFacetRefWeight k * k.sign) •
      ∑ l : Fin d, Ja k.axis l (dgsemFacetNode k) • EuclideanSpace.single l (1 : ℝ) := rfl

/-- Physical surface quadrature weight `s_k = ‖dgsemScaledNormal Ja k‖`. -/
noncomputable def dgsemSurfaceWeight {d p : ℕ}
    (Ja : Fin d → Fin d → (Fin d → Fin (p + 1)) → ℝ) (k : DGSEMFacet d p) : ℝ :=
  ‖dgsemScaledNormal Ja k‖

theorem dgsemSurfaceWeight_def {d p : ℕ}
    (Ja : Fin d → Fin d → (Fin d → Fin (p + 1)) → ℝ) (k : DGSEMFacet d p) :
    dgsemSurfaceWeight Ja k = ‖dgsemScaledNormal Ja k‖ := rfl

/-- Outward unit normal $\mathbf{n}_k^\kappa$ at a DGSEM boundary facet node `k`, defaulting to
`0` if the surface metric vector degenerates (`s_k = 0`). -/
noncomputable def dgsemOutwardNormal {d p : ℕ}
    (Ja : Fin d → Fin d → (Fin d → Fin (p + 1)) → ℝ) (k : DGSEMFacet d p) :
    EuclideanSpace ℝ (Fin d) :=
  (dgsemSurfaceWeight Ja k)⁻¹ • dgsemScaledNormal Ja k

theorem dgsemOutwardNormal_def {d p : ℕ}
    (Ja : Fin d → Fin d → (Fin d → Fin (p + 1)) → ℝ) (k : DGSEMFacet d p) :
    dgsemOutwardNormal Ja k = (dgsemSurfaceWeight Ja k)⁻¹ • dgsemScaledNormal Ja k := rfl

/-- Whenever `dgsemScaledNormal Ja k ≠ 0`, `dgsemSurfaceWeight Ja k > 0`, `‖dgsemOutwardNormal Ja k‖
= 1`, and `dgsemSurfaceWeight Ja k • dgsemOutwardNormal Ja k = dgsemScaledNormal Ja k`. -/
theorem dgsemOutwardNormal_spec {d p : ℕ}
    {Ja : Fin d → Fin d → (Fin d → Fin (p + 1)) → ℝ} {k : DGSEMFacet d p}
    (hne : dgsemScaledNormal Ja k ≠ 0) :
    0 < dgsemSurfaceWeight Ja k ∧
      ‖dgsemOutwardNormal Ja k‖ = 1 ∧
      dgsemSurfaceWeight Ja k • dgsemOutwardNormal Ja k = dgsemScaledNormal Ja k := by
  have hpos : 0 < dgsemSurfaceWeight Ja k := norm_pos_iff.mpr hne
  refine ⟨hpos, ?_, ?_⟩
  · rw [dgsemOutwardNormal_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
    change (dgsemSurfaceWeight Ja k)⁻¹ * dgsemSurfaceWeight Ja k = 1
    exact inv_mul_cancel₀ hpos.ne'
  · rw [dgsemOutwardNormal_def, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]

/-- Coordinate component of `dgsemScaledNormal Ja k` in direction `l : Fin d`. -/
theorem dgsemScaledNormal_apply {d p : ℕ}
    (Ja : Fin d → Fin d → (Fin d → Fin (p + 1)) → ℝ) (k : DGSEMFacet d p) (l : Fin d) :
    dgsemScaledNormal Ja k l =
      dgsemFacetRefWeight k * k.sign * Ja k.axis l (dgsemFacetNode k) := by
  simp only [dgsemScaledNormal_def, PiLp.smul_apply, smul_eq_mul]
  have hsum : (∑ r : Fin d, Ja k.axis r (dgsemFacetNode k) • EuclideanSpace.single r (1 : ℝ)) l =
      Ja k.axis l (dgsemFacetNode k) := by
    rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single l]
    · simp [EuclideanSpace.single]
    · intro r _ hrl
      simp [EuclideanSpace.single, hrl]
    · intro hl; exact absurd (Finset.mem_univ l) hl
  change dgsemFacetRefWeight k * k.sign *
      (∑ r : Fin d, Ja k.axis r (dgsemFacetNode k) • EuclideanSpace.single r (1 : ℝ)) l =
    dgsemFacetRefWeight k * k.sign * Ja k.axis l (dgsemFacetNode k)
  rw [hsum]

/-- Exact normal physical flux identity along `dgsemScaledNormal Ja k`. -/
theorem normalFlux_dgsemScaledNormal {E : Type*} [AddCommMonoid E] [Module ℝ E] {d p : ℕ}
    (f : Fin d → E → E) (Ja : Fin d → Fin d → (Fin d → Fin (p + 1)) → ℝ) (k : DGSEMFacet d p)
    (u : E) :
    normalFlux f (dgsemScaledNormal Ja k) u =
      (dgsemFacetRefWeight k * k.sign) • ∑ l : Fin d, Ja k.axis l (dgsemFacetNode k) • f l u := by
  simp_rw [normalFlux_def, dgsemScaledNormal_apply, mul_smul, Finset.smul_sum]

/-- Semi-discrete curvilinear split-form DGSEM residual at GLL node `idx : Fin d → Fin (p + 1)`:
$\mathbf{R}_{\mathbf{i}}^\kappa = \omega_{\mathbf{i}}^V \mathrm{curvilinearFluxDiff}(D, Ja,
F_{\mathrm{num}}, u)_{\mathbf{i}} + \sum_{k : \mathrm{DGSEMFacet}\,d\,p} \delta_{\mathbf{i},
\mathrm{node}(k)} s_k (\mathbf{h}(u_k^-, u_k^+, \mathbf{n}_k) - \mathbf{f}(u_k^-) \cdot
\mathbf{n}_k)$. -/
noncomputable def dgsemResidual {d p m : ℕ} (D : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ)
    (Ja : Fin d → Fin d → (Fin d → Fin (p + 1)) → ℝ)
    (f : Fin d → (Fin m → ℝ) → (Fin m → ℝ))
    (Fnum : Fin d → (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (hFlux : (Fin m → ℝ) → (Fin m → ℝ) → EuclideanSpace ℝ (Fin d) → (Fin m → ℝ))
    (u : (Fin d → Fin (p + 1)) → (Fin m → ℝ))
    (uPlus : DGSEMFacet d p → (Fin m → ℝ)) (idx : Fin d → Fin (p + 1)) : Fin m → ℝ :=
  let ω := DiscontinuousGalerkin.gllRefWeights p
  tensorWeight ω idx • curvilinearFluxDiff D Ja Fnum u idx +
    ∑ k : DGSEMFacet d p,
      if idx = dgsemFacetNode k then
        dgsemSurfaceWeight Ja k •
          (hFlux (u (dgsemFacetNode k)) (uPlus k) (dgsemOutwardNormal Ja k) -
            normalFlux f (dgsemOutwardNormal Ja k) (u (dgsemFacetNode k)))
      else 0

theorem dgsemResidual_def {d p m : ℕ} (D : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ)
    (Ja : Fin d → Fin d → (Fin d → Fin (p + 1)) → ℝ)
    (f : Fin d → (Fin m → ℝ) → (Fin m → ℝ))
    (Fnum : Fin d → (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (hFlux : (Fin m → ℝ) → (Fin m → ℝ) → EuclideanSpace ℝ (Fin d) → (Fin m → ℝ))
    (u : (Fin d → Fin (p + 1)) → (Fin m → ℝ))
    (uPlus : DGSEMFacet d p → (Fin m → ℝ)) (idx : Fin d → Fin (p + 1)) :
    dgsemResidual D Ja f Fnum hFlux u uPlus idx =
      tensorWeight (DiscontinuousGalerkin.gllRefWeights p) idx •
          curvilinearFluxDiff D Ja Fnum u idx +
        ∑ k : DGSEMFacet d p,
          if idx = dgsemFacetNode k then
            dgsemSurfaceWeight Ja k •
              (hFlux (u (dgsemFacetNode k)) (uPlus k) (dgsemOutwardNormal Ja k) -
                normalFlux f (dgsemOutwardNormal Ja k) (u (dgsemFacetNode k)))
          else 0 := rfl

/-- Collapsing the Kronecker-delta sum over `idx : Fin d → Fin (p + 1)` and `k : DGSEMFacet d p`
for any facet quantity `G : DGSEMFacet d p → M`. -/
theorem dgsem_surface_sum_kronecker_eq {M : Type*} [AddCommMonoid M] {d p : ℕ}
    (G : DGSEMFacet d p → M) :
    ∑ idx : Fin d → Fin (p + 1), ∑ k : DGSEMFacet d p,
        (if idx = dgsemFacetNode k then G k else 0) =
      ∑ k : DGSEMFacet d p, G k := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_eq_single (dgsemFacetNode k)]
  · simp
  · intro idx _ hidx; simp [hidx]
  · intro hmem; exact absurd (Finset.mem_univ (dgsemFacetNode k)) hmem

/-- Reindexing the boundary facet sum over `DGSEMFacet d p` into the `axis`-split sum over
`(Fin d → Fin (p + 1))` from `tensorInner_one_curvilinearFluxDiff` (for `1 ≤ p`). -/
theorem sum_dgsemFacet_eq_axis_sum {M : Type*} [AddCommGroup M] [Module ℝ M] {d p : ℕ}
    (hp : 1 ≤ p) (G : Fin d → (Fin d → Fin (p + 1)) → M) :
    ∑ k : DGSEMFacet d p, (dgsemFacetRefWeight k * k.sign) • G k.axis (dgsemFacetNode k) =
      ∑ α : Fin d, ∑ idx : Fin d → Fin (p + 1),
        ((∏ β ∈ Finset.univ.erase α, DiscontinuousGalerkin.gllRefWeights p (idx β)) *
          sbpBoundaryOp (p + 1) (idx α) (idx α)) • G α idx := by
  have hp2 : 2 ≤ p + 1 := by omega
  have h0_ne_last : (0 : Fin (p + 1)) ≠ Fin.last p := fun h ↦ by
    have hv := congrArg Fin.val h; simp at hv; omega
  have hre : ∑ k : DGSEMFacet d p, (dgsemFacetRefWeight k * k.sign) • G k.axis (dgsemFacetNode k) =
      ∑ x : (α : Fin d) × Bool × ({β : Fin d // β ≠ α} → Fin (p + 1)),
        (dgsemFacetRefWeight ((dgsemFacetEquiv d p).symm x) *
          ((dgsemFacetEquiv d p).symm x).sign) •
          G ((dgsemFacetEquiv d p).symm x).axis
            (dgsemFacetNode ((dgsemFacetEquiv d p).symm x)) :=
    ((dgsemFacetEquiv d p).symm.sum_comp (fun k ↦
      (dgsemFacetRefWeight k * k.sign) • G k.axis (dgsemFacetNode k))).symm
  rw [hre, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  have hsplit : ∑ idx : Fin d → Fin (p + 1),
      ((∏ β ∈ Finset.univ.erase α, DiscontinuousGalerkin.gllRefWeights p (idx β)) *
        sbpBoundaryOp (p + 1) (idx α) (idx α)) • G α idx =
      ∑ perp : ({β : Fin d // β ≠ α} → Fin (p + 1)), ∑ s : Fin (p + 1),
        ((∏ β ∈ Finset.univ.erase α,
            DiscontinuousGalerkin.gllRefWeights p
              ((Equiv.funSplitAt α (Fin (p + 1))).symm (s, perp) β)) *
          sbpBoundaryOp (p + 1) s s) •
            G α ((Equiv.funSplitAt α (Fin (p + 1))).symm (s, perp)) := by
    rw [← (Equiv.funSplitAt α (Fin (p + 1))).symm.sum_comp, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun perp _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    have hself : (Equiv.funSplitAt α (Fin (p + 1))).symm (s, perp) α = s := by
      simp [Equiv.funSplitAt, Equiv.piSplitAt]
    rw [hself]
  rw [hsplit, add_comm]
  have hadd :
      (∑ perp : {β : Fin d // β ≠ α} → Fin (p + 1),
        (dgsemFacetRefWeight ((dgsemFacetEquiv d p).symm ⟨α, false, perp⟩) *
            ((dgsemFacetEquiv d p).symm ⟨α, false, perp⟩).sign) •
            G ((dgsemFacetEquiv d p).symm ⟨α, false, perp⟩).axis
              (dgsemFacetNode ((dgsemFacetEquiv d p).symm ⟨α, false, perp⟩))) +
      (∑ perp : {β : Fin d // β ≠ α} → Fin (p + 1),
        (dgsemFacetRefWeight ((dgsemFacetEquiv d p).symm ⟨α, true, perp⟩) *
            ((dgsemFacetEquiv d p).symm ⟨α, true, perp⟩).sign) •
            G ((dgsemFacetEquiv d p).symm ⟨α, true, perp⟩).axis
              (dgsemFacetNode ((dgsemFacetEquiv d p).symm ⟨α, true, perp⟩))) =
      ∑ perp : {β : Fin d // β ≠ α} → Fin (p + 1),
        ((dgsemFacetRefWeight ((dgsemFacetEquiv d p).symm ⟨α, false, perp⟩) *
            ((dgsemFacetEquiv d p).symm ⟨α, false, perp⟩).sign) •
            G ((dgsemFacetEquiv d p).symm ⟨α, false, perp⟩).axis
              (dgsemFacetNode ((dgsemFacetEquiv d p).symm ⟨α, false, perp⟩)) +
          (dgsemFacetRefWeight ((dgsemFacetEquiv d p).symm ⟨α, true, perp⟩) *
            ((dgsemFacetEquiv d p).symm ⟨α, true, perp⟩).sign) •
            G ((dgsemFacetEquiv d p).symm ⟨α, true, perp⟩).axis
              (dgsemFacetNode ((dgsemFacetEquiv d p).symm ⟨α, true, perp⟩))) :=
    Finset.sum_add_distrib.symm
  rw [hadd]
  have hperp : ∀ perp : {β : Fin d // β ≠ α} → Fin (p + 1),
      (dgsemFacetRefWeight ((dgsemFacetEquiv d p).symm ⟨α, false, perp⟩) *
          ((dgsemFacetEquiv d p).symm ⟨α, false, perp⟩).sign) •
          G ((dgsemFacetEquiv d p).symm ⟨α, false, perp⟩).axis
            (dgsemFacetNode ((dgsemFacetEquiv d p).symm ⟨α, false, perp⟩)) +
        (dgsemFacetRefWeight ((dgsemFacetEquiv d p).symm ⟨α, true, perp⟩) *
          ((dgsemFacetEquiv d p).symm ⟨α, true, perp⟩).sign) •
          G ((dgsemFacetEquiv d p).symm ⟨α, true, perp⟩).axis
            (dgsemFacetNode ((dgsemFacetEquiv d p).symm ⟨α, true, perp⟩)) =
        ∑ s : Fin (p + 1),
          ((∏ β ∈ Finset.univ.erase α,
              DiscontinuousGalerkin.gllRefWeights p
                ((Equiv.funSplitAt α (Fin (p + 1))).symm (s, perp) β)) *
            sbpBoundaryOp (p + 1) s s) •
              G α ((Equiv.funSplitAt α (Fin (p + 1))).symm (s, perp)) := fun perp ↦ by
    have hprod : ∀ s : Fin (p + 1),
        (∏ β ∈ Finset.univ.erase α,
            DiscontinuousGalerkin.gllRefWeights p
              ((Equiv.funSplitAt α (Fin (p + 1))).symm (s, perp) β)) =
          ∏ β : {β : Fin d // β ≠ α}, DiscontinuousGalerkin.gllRefWeights p (perp β) := fun s ↦ by
      rw [← Finset.prod_coe_sort (Finset.univ.erase α)]
      exact Fintype.prod_equiv
        { toFun := fun x ↦ ⟨x.1, (Finset.mem_erase.mp x.2).1⟩
          invFun := fun y ↦ ⟨y.1, Finset.mem_erase.mpr ⟨y.2, Finset.mem_univ y.1⟩⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl } _ _ fun x ↦ by
        simp [Equiv.funSplitAt, Equiv.piSplitAt, (Finset.mem_erase.mp x.2).1]
    have hinner :
        ∑ s : Fin (p + 1),
            ((∏ β ∈ Finset.univ.erase α,
                DiscontinuousGalerkin.gllRefWeights p
                  ((Equiv.funSplitAt α (Fin (p + 1))).symm (s, perp) β)) *
              sbpBoundaryOp (p + 1) s s) •
                G α ((Equiv.funSplitAt α (Fin (p + 1))).symm (s, perp)) =
          ((∏ β : {β : Fin d // β ≠ α}, DiscontinuousGalerkin.gllRefWeights p (perp β)) * 1) •
            G α ((Equiv.funSplitAt α (Fin (p + 1))).symm (Fin.last p, perp)) +
          ((∏ β : {β : Fin d // β ≠ α}, DiscontinuousGalerkin.gllRefWeights p (perp β)) * -1) •
            G α ((Equiv.funSplitAt α (Fin (p + 1))).symm (0, perp)) := by
      rw [Finset.sum_eq_add (0 : Fin (p + 1)) (Fin.last p) h0_ne_last]
      · have hb0 : sbpBoundaryOp (p + 1) 0 0 = -1 := sbpBoundaryOp_apply_zero_zero hp2
        have hbl : sbpBoundaryOp (p + 1) (Fin.last p) (Fin.last p) = 1 :=
          sbpBoundaryOp_apply_last_last hp2
        rw [hprod 0, hprod (Fin.last p), hb0, hbl, add_comm]
      · intro s _ ⟨hs0, hsl⟩
        have hs0' : 0 < s.1 := Nat.pos_of_ne_zero fun h ↦ hs0 (Fin.ext h)
        have hsl' : s.1 < p := lt_of_le_of_ne (Nat.lt_succ_iff.mp s.2) fun h ↦ hsl (Fin.ext h)
        rw [sbpBoundaryOp_apply_interior hp2 hs0' (by omega), mul_zero, zero_smul]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have h0 : dgsemFacetNode ((dgsemFacetEquiv d p).symm ⟨α, false, perp⟩) =
        (Equiv.funSplitAt α (Fin (p + 1))).symm (0, perp) := rfl
    have h1 : dgsemFacetNode ((dgsemFacetEquiv d p).symm ⟨α, true, perp⟩) =
        (Equiv.funSplitAt α (Fin (p + 1))).symm (Fin.last p, perp) := rfl
    have hs0 : ((dgsemFacetEquiv d p).symm ⟨α, false, perp⟩).sign = -1 := rfl
    have hs1 : ((dgsemFacetEquiv d p).symm ⟨α, true, perp⟩).sign = 1 := rfl
    have hw0 : dgsemFacetRefWeight ((dgsemFacetEquiv d p).symm ⟨α, false, perp⟩) =
        ∏ β : {β : Fin d // β ≠ α}, DiscontinuousGalerkin.gllRefWeights p (perp β) := rfl
    have hw1 : dgsemFacetRefWeight ((dgsemFacetEquiv d p).symm ⟨α, true, perp⟩) =
        ∏ β : {β : Fin d // β ≠ α}, DiscontinuousGalerkin.gllRefWeights p (perp β) := rfl
    have hax0 : ((dgsemFacetEquiv d p).symm ⟨α, false, perp⟩).axis = α := rfl
    have hax1 : ((dgsemFacetEquiv d p).symm ⟨α, true, perp⟩).axis = α := rfl
    rw [hinner, hax0, hax1, h0, h1, hs0, hs1, hw0, hw1, add_comm]
  exact Finset.sum_congr
    (rfl : (Finset.univ : Finset ({β : Fin d // β ≠ α} → Fin (p + 1))) = Finset.univ)
    (fun perp _ ↦ hperp perp)

/-- **Exact Curvilinear Volume-to-Boundary SBP Telescoping on `DGSEMFacet`**: under the GLL SBP
operator (`1 ≤ p`), consistent symmetric two-point fluxes `Fnum l`, and nondegenerate facet normals
`dgsemScaledNormal Ja k ≠ 0`, the total weighted volume flux-differencing sum equals the exact sum
of physical normal fluxes over `DGSEMFacet d p`. -/
theorem sum_tensorWeight_curvilinearFluxDiff_eq_sum_facet {d p m : ℕ} (hp : 1 ≤ p)
    {Ja : Fin d → Fin d → (Fin d → Fin (p + 1)) → ℝ}
    {Ω : Set (Fin m → ℝ)} {f : Fin d → (Fin m → ℝ) → (Fin m → ℝ)}
    {Fnum : Fin d → (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    {u : (Fin d → Fin (p + 1)) → (Fin m → ℝ)}
    (hcons : ∀ l, IsConsistentFlux Ω (f l) (Fnum l))
    (hsym : ∀ l, IsSymmetricFlux Ω (Fnum l))
    (hu : ∀ idx, u idx ∈ Ω)
    (hne : ∀ k : DGSEMFacet d p, dgsemScaledNormal Ja k ≠ 0) :
    ∑ idx : Fin d → Fin (p + 1),
        tensorWeight (DiscontinuousGalerkin.gllRefWeights p) idx •
          curvilinearFluxDiff (gllDiffMatrix p) Ja Fnum u idx =
      ∑ k : DGSEMFacet d p,
        dgsemSurfaceWeight Ja k •
          normalFlux f (dgsemOutwardNormal Ja k) (u (dgsemFacetNode k)) := by
  have hN : 2 ≤ p + 1 := by omega
  have hsbp : stiffnessMatrix (DiscontinuousGalerkin.gllRefWeights p) (gllDiffMatrix p) +
        Matrix.transpose
          (stiffnessMatrix (DiscontinuousGalerkin.gllRefWeights p) (gllDiffMatrix p)) =
      Matrix.diagonal (fun i : Fin (p + 1) ↦ sbpBoundaryOp (p + 1) i i) := by
    rw [gll_sbp_identity hp, sbpBoundaryOp_eq_diagonal hN]
    ext i j; simp [Matrix.diagonal_apply]
  have haxis :
      ∑ idx : Fin d → Fin (p + 1),
          tensorWeight (DiscontinuousGalerkin.gllRefWeights p) idx •
            curvilinearFluxDiff (gllDiffMatrix p) Ja Fnum u idx =
        ∑ α : Fin d, ∑ idx : Fin d → Fin (p + 1),
          ((∏ β ∈ Finset.univ.erase α, DiscontinuousGalerkin.gllRefWeights p (idx β)) *
            sbpBoundaryOp (p + 1) (idx α) (idx α)) •
              (∑ l : Fin d, Ja α l idx • f l (u idx)) := by
    ext c
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [tensorInner_one_curvilinearFluxDiff hsbp hcons hsym hu c]
  rw [haxis, ← sum_dgsemFacet_eq_axis_sum hp (fun α idx ↦ ∑ l : Fin d, Ja α l idx • f l (u idx))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hscal :
      dgsemSurfaceWeight Ja k • normalFlux f (dgsemOutwardNormal Ja k) (u (dgsemFacetNode k)) =
        normalFlux f (dgsemScaledNormal Ja k) (u (dgsemFacetNode k)) := by
    rw [← normalFlux_smul, (dgsemOutwardNormal_spec (hne k)).2.2]
  rw [hscal, normalFlux_dgsemScaledNormal]

/-- **DGSEM Closed-Surface Metric Identity**: when `1 ≤ p` and
`SatisfiesMetricIdentities (gllDiffMatrix p) Ja` holds, the scaled outward physical normals satisfy
`∑ k : DGSEMFacet d p, dgsemScaledNormal Ja k = 0`. -/
theorem dgsem_outwardNormal_sum_eq_zero {d p : ℕ} (hp : 1 ≤ p)
    {Ja : Fin d → Fin d → (Fin d → Fin (p + 1)) → ℝ}
    (hmetric : SatisfiesMetricIdentities (gllDiffMatrix p) Ja) :
    ∑ k : DGSEMFacet d p, dgsemScaledNormal Ja k = 0 := by
  have hp2 : 2 ≤ p + 1 := by omega
  have hsbp : stiffnessMatrix (DiscontinuousGalerkin.gllRefWeights p) (gllDiffMatrix p) +
        Matrix.transpose
          (stiffnessMatrix (DiscontinuousGalerkin.gllRefWeights p) (gllDiffMatrix p)) =
      Matrix.diagonal (fun i : Fin (p + 1) ↦ sbpBoundaryOp (p + 1) i i) := by
    rw [gll_sbp_identity hp, sbpBoundaryOp_eq_diagonal hp2]
    ext i j; simp [Matrix.diagonal_apply]
  have hsum_axis : ∀ l : Fin d,
      ∑ α : Fin d, ∑ idx : Fin d → Fin (p + 1),
        (∏ β ∈ Finset.univ.erase α, DiscontinuousGalerkin.gllRefWeights p (idx β)) *
          sbpBoundaryOp (p + 1) (idx α) (idx α) * Ja α l idx = 0 := by
    intro l
    let Ω1 : Set (Fin 1 → ℝ) := Set.univ
    let f1 : Fin d → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun l' _ _ ↦ if l' = l then (1 : ℝ) else 0
    let F1 : Fin d → (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) :=
      fun l' _ _ _ ↦ if l' = l then (1 : ℝ) else 0
    have hcons' : ∀ l' : Fin d, IsConsistentFlux Ω1 (f1 l') (F1 l') := by
      intro l' _ _
      rfl
    have hsym' : ∀ l' : Fin d, IsSymmetricFlux Ω1 (F1 l') := by
      intro l' _ _ _ _
      rfl
    have hfree' := curvilinearFluxDiff_const_eq_zero hcons'
      (Set.mem_univ (fun _ : Fin 1 ↦ (1 : ℝ))) (sum_gllDiffMatrix_row p) hmetric
    have hvol' := @tensorInner_one_curvilinearFluxDiff d (p + 1) 1
      (DiscontinuousGalerkin.gllRefWeights p) (fun i ↦ sbpBoundaryOp (p + 1) i i)
      (gllDiffMatrix p) Ja Ω1 f1 F1 (fun _ _ ↦ (1 : ℝ)) hsbp hcons' hsym'
      (fun _ ↦ Set.mem_univ (fun _ : Fin 1 ↦ (1 : ℝ))) 0
    rw [hfree'] at hvol'
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at hvol'
    have hvol_simp : ∑ α : Fin d, ∑ idx : Fin d → Fin (p + 1),
        (∏ β ∈ Finset.univ.erase α, DiscontinuousGalerkin.gllRefWeights p (idx β)) *
          sbpBoundaryOp (p + 1) (idx α) (idx α) *
          (∑ l' : Fin d, Ja α l' idx * f1 l' (fun _ ↦ (1 : ℝ)) 0) =
        ∑ α : Fin d, ∑ idx : Fin d → Fin (p + 1),
          (∏ β ∈ Finset.univ.erase α, DiscontinuousGalerkin.gllRefWeights p (idx β)) *
            sbpBoundaryOp (p + 1) (idx α) (idx α) * Ja α l idx := by
      refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun idx _ ↦ ?_
      congr 1
      rw [Finset.sum_eq_single l]
      · simp [f1]
      · intro l' _ hl'; simp [f1, hl']
      · intro hl; exact absurd (Finset.mem_univ l) hl
    rw [hvol_simp] at hvol'
    exact hvol'.symm
  ext l
  rw [PiLp.zero_apply]
  change (∑ k : DGSEMFacet d p, dgsemScaledNormal Ja k).ofLp l = 0
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  have hcomp : (∑ k : DGSEMFacet d p, (dgsemScaledNormal Ja k).ofLp l) =
      ∑ k : DGSEMFacet d p, (dgsemFacetRefWeight k * k.sign) • Ja k.axis l (dgsemFacetNode k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact (dgsemScaledNormal_apply Ja k l).trans (smul_eq_mul _ _).symm
  rw [hcomp, sum_dgsemFacet_eq_axis_sum hp (fun α idx ↦ Ja α l idx)]
  simp only [smul_eq_mul]
  exact hsum_axis l

/-- Whenever `1 ≤ p`, `SatisfiesMetricIdentities (gllDiffMatrix p) Ja`, and every facet normal is
nondegenerate (`dgsemScaledNormal Ja k ≠ 0`), the DGSEM surface quadrature satisfies
`0 < dgsemSurfaceWeight Ja k`, `‖dgsemOutwardNormal Ja k‖ = 1`, zero surface closure sum
`∑ k : DGSEMFacet d p, dgsemSurfaceWeight Ja k • dgsemOutwardNormal Ja k = 0`, and
`SatisfiesSurfaceClosure` under `Fintype.equivFin (DGSEMFacet d p)`. -/
theorem dgsem_satisfiesSurfaceClosure_of_metricIdentities {d p : ℕ} (hp : 1 ≤ p)
    {Ja : Fin d → Fin d → (Fin d → Fin (p + 1)) → ℝ}
    (hmetric : SatisfiesMetricIdentities (gllDiffMatrix p) Ja)
    (hne : ∀ k : DGSEMFacet d p, dgsemScaledNormal Ja k ≠ 0) :
    let e := Fintype.equivFin (DGSEMFacet d p)
    (∀ k : DGSEMFacet d p, 0 < dgsemSurfaceWeight Ja k) ∧
      (∀ k : DGSEMFacet d p, ‖dgsemOutwardNormal Ja k‖ = 1) ∧
      (∑ k : DGSEMFacet d p, dgsemSurfaceWeight Ja k • dgsemOutwardNormal Ja k = 0) ∧
      SatisfiesSurfaceClosure (fun j ↦ dgsemSurfaceWeight Ja (e.symm j))
        (fun j ↦ dgsemOutwardNormal Ja (e.symm j)) := by
  intro e
  have hsum_zero : ∑ k : DGSEMFacet d p, dgsemSurfaceWeight Ja k • dgsemOutwardNormal Ja k = 0 := by
    have hsum_eq : ∑ k : DGSEMFacet d p, dgsemSurfaceWeight Ja k • dgsemOutwardNormal Ja k =
        ∑ k : DGSEMFacet d p, dgsemScaledNormal Ja k :=
      Finset.sum_congr rfl fun k _ ↦ (dgsemOutwardNormal_spec (hne k)).2.2
    rw [hsum_eq, dgsem_outwardNormal_sum_eq_zero hp hmetric]
  refine ⟨fun k ↦ (dgsemOutwardNormal_spec (hne k)).1,
    fun k ↦ (dgsemOutwardNormal_spec (hne k)).2.1, hsum_zero, ?_⟩
  rw [satisfiesSurfaceClosure_iff, e.symm.sum_comp (fun k ↦
    dgsemSurfaceWeight Ja k • dgsemOutwardNormal Ja k)]
  exact hsum_zero

/-- **Free-Stream Preservation for Curvilinear DGSEM**: if `Fnum l` is consistent with `f l` on
`Ω`, `hFlux` is consistent on `Ω`, `SatisfiesMetricIdentities (gllDiffMatrix p) Ja`, and
`dgsemScaledNormal Ja k ≠ 0`, then `dgsemResidual` vanishes identically at every GLL node `idx` on a
uniform state `q₀ ∈ Ω`. -/
theorem dgsemResidual_freeStream_eq_zero {d p m : ℕ}
    {Ja : Fin d → Fin d → (Fin d → Fin (p + 1)) → ℝ}
    {Ω : Set (Fin m → ℝ)} {f : Fin d → (Fin m → ℝ) → (Fin m → ℝ)}
    {Fnum : Fin d → (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    {hFlux : (Fin m → ℝ) → (Fin m → ℝ) → EuclideanSpace ℝ (Fin d) → (Fin m → ℝ)}
    (hFcons : ∀ l, IsConsistentFlux Ω (f l) (Fnum l))
    (hhcons : IsConsistentTwoPointFlux Ω f hFlux)
    (hmetric : SatisfiesMetricIdentities (gllDiffMatrix p) Ja)
    (hne : ∀ k : DGSEMFacet d p, dgsemScaledNormal Ja k ≠ 0)
    {q₀ : Fin m → ℝ} (hq₀ : q₀ ∈ Ω) :
    dgsemResidual (gllDiffMatrix p) Ja f Fnum hFlux (fun _ ↦ q₀) (fun _ ↦ q₀) = 0 := by
  ext idx c
  rw [Pi.zero_apply, dgsemResidual_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    curvilinearFluxDiff_const_eq_zero hFcons hq₀ (sum_gllDiffMatrix_row p) hmetric]
  simp only [Pi.zero_apply, mul_zero, zero_add, Finset.sum_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  split_ifs
  · rw [hhcons q₀ hq₀ _ (dgsemOutwardNormal_spec (hne k)).2.1, sub_self, smul_zero, Pi.zero_apply]
  · rfl

/-- **Exact Conservation Identity for Curvilinear DGSEM**: under `1 ≤ p`, consistent symmetric
volume fluxes `Fnum l`, and nondegenerate facet normals `dgsemScaledNormal Ja k ≠ 0`, the sum of
`dgsemResidual` over all GLL nodes `idx : Fin d → Fin (p + 1)` telescopes identically to the total
surface numerical flux sum $\sum_{k : \mathrm{DGSEMFacet}\,d\,p} s_k^\kappa
\mathbf{h}(u_k^-, u_k^+, \mathbf{n}_k^\kappa)$. -/
theorem sum_dgsemResidual_eq_surface_flux {d p m : ℕ} (hp : 1 ≤ p)
    {Ja : Fin d → Fin d → (Fin d → Fin (p + 1)) → ℝ}
    {Ω : Set (Fin m → ℝ)} {f : Fin d → (Fin m → ℝ) → (Fin m → ℝ)}
    {Fnum : Fin d → (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    (hFlux : (Fin m → ℝ) → (Fin m → ℝ) → EuclideanSpace ℝ (Fin d) → (Fin m → ℝ))
    (u : (Fin d → Fin (p + 1)) → (Fin m → ℝ))
    (uPlus : DGSEMFacet d p → (Fin m → ℝ))
    (hcons : ∀ l, IsConsistentFlux Ω (f l) (Fnum l))
    (hsym : ∀ l, IsSymmetricFlux Ω (Fnum l))
    (hu : ∀ idx, u idx ∈ Ω)
    (hne : ∀ k : DGSEMFacet d p, dgsemScaledNormal Ja k ≠ 0) :
    ∑ idx : Fin d → Fin (p + 1), dgsemResidual (gllDiffMatrix p) Ja f Fnum hFlux u uPlus idx =
      ∑ k : DGSEMFacet d p,
        dgsemSurfaceWeight Ja k •
          hFlux (u (dgsemFacetNode k)) (uPlus k) (dgsemOutwardNormal Ja k) := by
  simp_rw [dgsemResidual_def, Finset.sum_add_distrib]
  rw [sum_tensorWeight_curvilinearFluxDiff_eq_sum_facet hp hcons hsym hu hne,
    dgsem_surface_sum_kronecker_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_sub, add_sub_cancel]

/-- DGSEM discrete element volume:
$|\kappa| = \sum_{\mathbf{i}} \omega_{\mathbf{i}}^V J_\kappa(\mathbf{y}_{\mathbf{i}}^\kappa)$. -/
noncomputable def dgsemCellVolume {d p : ℕ} (J : (Fin d → Fin (p + 1)) → ℝ) : ℝ :=
  ∑ idx : Fin d → Fin (p + 1), tensorWeight (DiscontinuousGalerkin.gllRefWeights p) idx * J idx

theorem dgsemCellVolume_def {d p : ℕ} (J : (Fin d → Fin (p + 1)) → ℝ) :
    dgsemCellVolume J = ∑ idx : Fin d → Fin (p + 1),
      tensorWeight (DiscontinuousGalerkin.gllRefWeights p) idx * J idx := rfl

/-- When `1 ≤ p` and `0 < J idx` everywhere, `0 < dgsemCellVolume J` (for all `d : ℕ`). -/
theorem dgsemCellVolume_pos {d p : ℕ} (hp : 1 ≤ p) {J : (Fin d → Fin (p + 1)) → ℝ}
    (hJ : ∀ idx, 0 < J idx) : 0 < dgsemCellVolume J :=
  Finset.sum_pos (fun idx _ ↦ mul_pos
    (tensorWeight_pos (DiscontinuousGalerkin.gllRefWeights_pos hp) idx) (hJ idx))
    Finset.univ_nonempty

/-- DGSEM discrete cell average:
$\langle u \rangle_\kappa = |\kappa|^{-1} \sum_{\mathbf{i}} \omega_{\mathbf{i}}^V
J_\kappa(\mathbf{y}_{\mathbf{i}}^\kappa) u(\mathbf{y}_{\mathbf{i}}^\kappa)$. -/
noncomputable def dgsemCellAverage {d p m : ℕ} (J : (Fin d → Fin (p + 1)) → ℝ)
    (u : (Fin d → Fin (p + 1)) → (Fin m → ℝ)) : Fin m → ℝ :=
  (dgsemCellVolume J)⁻¹ •
    ∑ idx : Fin d → Fin (p + 1),
      (tensorWeight (DiscontinuousGalerkin.gllRefWeights p) idx * J idx) • u idx

theorem dgsemCellAverage_def {d p m : ℕ} (J : (Fin d → Fin (p + 1)) → ℝ)
    (u : (Fin d → Fin (p + 1)) → (Fin m → ℝ)) :
    dgsemCellAverage J u = (dgsemCellVolume J)⁻¹ •
      ∑ idx : Fin d → Fin (p + 1),
        (tensorWeight (DiscontinuousGalerkin.gllRefWeights p) idx * J idx) • u idx := rfl

/-- Normalized DGSEM volume quadrature weight $\varpi_{\mathbf{i}}^\kappa = |\kappa|^{-1}
\omega_{\mathbf{i}}^V J_\kappa(\mathbf{y}_{\mathbf{i}}^\kappa)$. -/
noncomputable def dgsemNormVolWeight {d p : ℕ} (J : (Fin d → Fin (p + 1)) → ℝ)
    (idx : Fin d → Fin (p + 1)) : ℝ :=
  (dgsemCellVolume J)⁻¹ * (tensorWeight (DiscontinuousGalerkin.gllRefWeights p) idx * J idx)

theorem dgsemNormVolWeight_def {d p : ℕ} (J : (Fin d → Fin (p + 1)) → ℝ)
    (idx : Fin d → Fin (p + 1)) :
    dgsemNormVolWeight J idx =
      (dgsemCellVolume J)⁻¹ * (tensorWeight (DiscontinuousGalerkin.gllRefWeights p) idx * J idx) :=
  rfl

/-- Strict positivity of `dgsemNormVolWeight` when `1 ≤ p` and `J > 0`. -/
theorem dgsemNormVolWeight_pos {d p : ℕ} (hp : 1 ≤ p) {J : (Fin d → Fin (p + 1)) → ℝ}
    (hJ : ∀ idx, 0 < J idx) (idx : Fin d → Fin (p + 1)) :
    0 < dgsemNormVolWeight J idx :=
  mul_pos (inv_pos.mpr (dgsemCellVolume_pos hp hJ))
    (mul_pos (tensorWeight_pos (DiscontinuousGalerkin.gllRefWeights_pos hp) idx) (hJ idx))

/-- Normalized DGSEM volume weights sum to `1` whenever `dgsemCellVolume J ≠ 0`. -/
theorem sum_dgsemNormVolWeight {d p : ℕ} {J : (Fin d → Fin (p + 1)) → ℝ}
    (hvol : dgsemCellVolume J ≠ 0) :
    ∑ idx : Fin d → Fin (p + 1), dgsemNormVolWeight J idx = 1 := by
  simp_rw [dgsemNormVolWeight_def, ← Finset.mul_sum, ← dgsemCellVolume_def]
  exact inv_mul_cancel₀ hvol

/-- `dgsemCellAverage J u` expressed with `dgsemNormVolWeight J`. -/
theorem dgsemCellAverage_eq_sum_normVolWeight {d p m : ℕ} (J : (Fin d → Fin (p + 1)) → ℝ)
    (u : (Fin d → Fin (p + 1)) → (Fin m → ℝ)) :
    dgsemCellAverage J u = ∑ idx : Fin d → Fin (p + 1), dgsemNormVolWeight J idx • u idx := by
  rw [dgsemCellAverage_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [dgsemNormVolWeight_def, smul_smul]

/-- **Exact DGSEM Cell-Average Euler Evolution**:
with mass weights
$M_{\mathbf{i}}^\kappa = \omega_{\mathbf{i}}^V J_\kappa(\mathbf{y}_{\mathbf{i}}^\kappa)$,
radix-`(p + 1)` index flattening `idxE = finFunctionFinEquiv`, and
`uNext idx = spectralEulerUpdate (fun i ↦ M (idxE.symm i)) (fun i ↦ u (idxE.symm i))
(fun i ↦ R (idxE.symm i)) Δt (idxE idx)`, the updated cell average satisfies
`dgsemCellAverage J uNext = dgsemCellAverage J u - (Δt / |κ|) • ∑ k, s_k h(u_k^-, u_k^+,
n_k)`. -/
theorem dgsemCellAverage_eulerUpdate_eq {d p m : ℕ} (hp : 1 ≤ p)
    {J : (Fin d → Fin (p + 1)) → ℝ} (hJ : ∀ idx, J idx ≠ 0)
    {Ja : Fin d → Fin d → (Fin d → Fin (p + 1)) → ℝ}
    {Ω : Set (Fin m → ℝ)} {f : Fin d → (Fin m → ℝ) → (Fin m → ℝ)}
    {Fnum : Fin d → (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    (hFlux : (Fin m → ℝ) → (Fin m → ℝ) → EuclideanSpace ℝ (Fin d) → (Fin m → ℝ))
    (u : (Fin d → Fin (p + 1)) → (Fin m → ℝ))
    (uPlus : DGSEMFacet d p → (Fin m → ℝ))
    (hcons : ∀ l, IsConsistentFlux Ω (f l) (Fnum l))
    (hsym : ∀ l, IsSymmetricFlux Ω (Fnum l))
    (hu : ∀ idx, u idx ∈ Ω)
    (hne : ∀ k : DGSEMFacet d p, dgsemScaledNormal Ja k ≠ 0) (Δt : ℝ) :
    let idxE : (Fin d → Fin (p + 1)) ≃ Fin ((p + 1) ^ d) := finFunctionFinEquiv
    let M : (Fin d → Fin (p + 1)) → ℝ :=
      fun idx ↦ tensorWeight (DiscontinuousGalerkin.gllRefWeights p) idx * J idx
    let R := dgsemResidual (gllDiffMatrix p) Ja f Fnum hFlux u uPlus
    let uNext : (Fin d → Fin (p + 1)) → (Fin m → ℝ) :=
      fun idx ↦ spectralEulerUpdate (fun i ↦ M (idxE.symm i)) (fun i ↦ u (idxE.symm i))
        (fun i ↦ R (idxE.symm i)) Δt (idxE idx)
    dgsemCellAverage J uNext =
      dgsemCellAverage J u - (Δt / dgsemCellVolume J) •
        ∑ k : DGSEMFacet d p,
          dgsemSurfaceWeight Ja k •
            hFlux (u (dgsemFacetNode k)) (uPlus k) (dgsemOutwardNormal Ja k) := by
  intro idxE M R uNext
  have hM_ne : ∀ idx : Fin d → Fin (p + 1), M idx ≠ 0 := fun idx ↦
    mul_ne_zero (tensorWeight_pos (DiscontinuousGalerkin.gllRefWeights_pos hp) idx).ne' (hJ idx)
  have hterm : ∀ idx : Fin d → Fin (p + 1), M idx • uNext idx = M idx • u idx - Δt • R idx :=
    fun idx ↦ by
      dsimp only [uNext]
      rw [spectralEulerUpdate_apply, idxE.symm_apply_apply, smul_sub, smul_smul,
        mul_div_cancel₀ _ (hM_ne idx)]
  rw [dgsemCellAverage_def, dgsemCellAverage_def]
  have hsum_sub : ∑ idx : Fin d → Fin (p + 1), M idx • uNext idx =
      (∑ idx : Fin d → Fin (p + 1), M idx • u idx) -
        Δt • ∑ idx : Fin d → Fin (p + 1), R idx := by
    rw [Finset.sum_congr rfl (fun idx _ ↦ hterm idx), Finset.sum_sub_distrib, Finset.smul_sum]
  rw [hsum_sub, sum_dgsemResidual_eq_surface_flux hp hFlux u uPlus hcons hsym hu hne, smul_sub,
    smul_smul, div_eq_inv_mul]

end DGSEMCore


end NumericalAnalysis

end Papers.arxiv_2203_05452
