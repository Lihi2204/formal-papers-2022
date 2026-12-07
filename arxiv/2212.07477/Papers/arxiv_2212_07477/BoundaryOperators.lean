module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nadim Saad, Gaurav Gupta, Shima Alizadeh,
   Danielle C. Maddix, "Guiding continuous operator learning through Physics-based boundary
   constraints", arXiv:2212.07477 (v2), https://arxiv.org/abs/2212.07477. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.IntegralOperator.HilleTamarkinCompact
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Order.Real

/-!
# Boundary Value Problems, Sobolev Operators, and Discretization

Canonical definitions for Section 2 (`src/techBackground.tex`) and Appendix A (`src/appendix.tex`)
of Saad, Gupta, Alizadeh, and Maddix, *Guiding continuous operator learning through Physics-based
boundary constraints* (`arXiv:2212.07477v2`), proved under standard Lean axioms.

## Main declarations

- **Domain interior & boundary**: `domainInterior`, `domainBoundary`, and interval boundaries.
- **Boundary value problems & Table 1 BCs**: `IsBVPSolution`, `boundarySubspace`,
  `bvpSolutionSpace`, `bvpSolutionSpace_periodic_witness`, `dirichletResidual`,
  `SatisfiesDirichletBC`, `homogeneousDirichletSubmodule`, `neumannResidual`,
  `SatisfiesNeumannBC`, `spatiallyDifferentiableSubmodule`, `homogeneousNeumannSubmodule`,
  `periodicResidual`, `SatisfiesPeriodicBC`, and `periodicSubmodule`.
- **Sobolev & integral kernel operators**: `sobolevH2`, `sobolevH2Interval` (via `TauCeti.Wkp`),
  `sobolevH2ValueL_norm_le`, `sobolevH2IntervalValueL_norm_le`, `integralKernelOp` with
  Hilbert–Schmidt $L^2$ bounds, and compact Sobolev-to-$L^2$ integral operators
  `sobolevIntegralOp` (via `MeasureTheory.regularKernelCLM`).
- **Boundary error & discretization**: `boundaryError`, `uniformGrid`, `temporalGrid`,
  `discreteKernelOp`, `discreteNeumannOp`, `discreteBoundaryError`,
  `DiscreteBoundaryCondition`, `bdyResidual`, and `discreteBdyError`.

## Source correspondence

- Section 2 (`src/techBackground.tex:1-81`, Table 1).
- Appendix A (`src/appendix.tex:2-43`).
-/

public section

noncomputable section

namespace Papers.arxiv_2212_07477

/-! ### 1. Domain Interior and Boundary -/

section DomainTopology

/-- The interior $\mathring{\Omega}$ of a spatial domain $\Omega$ in a topological space. -/
def domainInterior {E : Type*} [TopologicalSpace E] (Ω : Set E) : Set E := interior Ω

/-- Unfolding lemma for `domainInterior`. -/
theorem domainInterior_def {E : Type*} [TopologicalSpace E] (Ω : Set E) :
    domainInterior Ω = interior Ω := by rfl

@[simp, grind =]
theorem mem_domainInterior_iff {E : Type*} [TopologicalSpace E] (Ω : Set E) (x : E) :
    x ∈ domainInterior Ω ↔ x ∈ interior Ω := Iff.rfl

/-- Ball characterization of `domainInterior` in a metric space: $x \in \mathring{\Omega}$ iff
there is an open ball centered at $x$ contained in $\Omega$. -/
theorem mem_domainInterior_iff_exists_ball {E : Type*} [PseudoMetricSpace E]
    (Ω : Set E) (x : E) : x ∈ domainInterior Ω ↔ ∃ r > 0, Metric.ball x r ⊆ Ω :=
  mem_interior_iff_mem_nhds.trans Metric.mem_nhds_iff

/-- The boundary $\partial\Omega = \{x \mid x \in \Omega \land x \notin \mathring{\Omega}\}$
of a spatial domain $\Omega$. -/
def domainBoundary {E : Type*} [TopologicalSpace E] (Ω : Set E) : Set E := Ω \ interior Ω

/-- Unfolding lemma for `domainBoundary`. -/
theorem domainBoundary_def {E : Type*} [TopologicalSpace E] (Ω : Set E) :
    domainBoundary Ω = Ω \ interior Ω := by rfl

@[simp, grind =]
theorem mem_domainBoundary_iff {E : Type*} [TopologicalSpace E] (Ω : Set E) (x : E) :
    x ∈ domainBoundary Ω ↔ x ∈ Ω ∧ x ∉ interior Ω := Iff.rfl

/-- For a closed domain $\Omega$, `domainBoundary Ω` coincides with the topological `frontier Ω`. -/
theorem domainBoundary_eq_frontier_of_isClosed {E : Type*} [TopologicalSpace E]
    {Ω : Set E} (hΩ : IsClosed Ω) : domainBoundary Ω = frontier Ω := by
  rw [domainBoundary_def, frontier, hΩ.closure_eq]

/-- The boundary $\partial[x_0, x_1]$ of a closed interval with $x_0 \le x_1$ is $\{x_0, x_1\}$. -/
theorem domainBoundary_Icc_eq_pair {x₀ x₁ : ℝ} (hx : x₀ ≤ x₁) :
    domainBoundary (Set.Icc x₀ x₁) = {x₀, x₁} := by
  rw [domainBoundary_eq_frontier_of_isClosed isClosed_Icc, frontier_Icc hx]

end DomainTopology

/-! ### 2. Boundary Value Problems, Linear Boundary Operators, and Solution Spaces -/

section BoundaryConditions

/-- General time-dependent boundary value problem solution predicate:
$\mathcal{F}u(x, t) = 0$ on $\Omega$, $u(x, 0) = u_0(x)$ on $\Omega$, and
$\mathcal{G}u(x, t) = 0$ on $\partial\Omega$ for all $t \ge 0$. -/
def IsBVPSolution {E : Type*} [TopologicalSpace E] (Ω : Set E)
    (F : (E → ℝ → ℝ) → E → ℝ → ℝ) (u₀ : E → ℝ)
    (G : (E → ℝ → ℝ) → E → ℝ → ℝ) (u : E → ℝ → ℝ) : Prop :=
  (∀ x ∈ Ω, ∀ t : ℝ, 0 ≤ t → F u x t = 0) ∧
  (∀ x ∈ Ω, u x 0 = u₀ x) ∧
  (∀ x ∈ domainBoundary Ω, ∀ t : ℝ, 0 ≤ t → G u x t = 0)

/-- Unfolding lemma for `IsBVPSolution`. -/
theorem isBVPSolution_def {E : Type*} [TopologicalSpace E] (Ω : Set E)
    (F : (E → ℝ → ℝ) → E → ℝ → ℝ) (u₀ : E → ℝ)
    (G : (E → ℝ → ℝ) → E → ℝ → ℝ) (u : E → ℝ → ℝ) :
    IsBVPSolution Ω F u₀ G u ↔
      (∀ x ∈ Ω, ∀ t : ℝ, 0 ≤ t → F u x t = 0) ∧
      (∀ x ∈ Ω, u x 0 = u₀ x) ∧
      (∀ x ∈ domainBoundary Ω, ∀ t : ℝ, 0 ≤ t → G u x t = 0) := Iff.rfl

/-- The linear boundary constraint subspace $\partial\mathcal{U} = \ker \mathcal{G}$ associated
with a linear boundary constraint operator
$\mathcal{G} : \mathcal{U} \to_{\mathbb{R}} \mathcal{B}$. -/
def boundarySubspace {U B : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup B] [Module ℝ B] (G : U →ₗ[ℝ] B) : Submodule ℝ U := LinearMap.ker G

/-- Unfolding lemma for `boundarySubspace`. -/
theorem boundarySubspace_def {U B : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup B] [Module ℝ B] (G : U →ₗ[ℝ] B) :
    boundarySubspace G = LinearMap.ker G := by rfl

@[simp, grind =]
theorem mem_boundarySubspace_iff {U B : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup B] [Module ℝ B] (G : U →ₗ[ℝ] B) (u : U) :
    u ∈ boundarySubspace G ↔ G u = 0 := by
  rw [boundarySubspace_def, LinearMap.mem_ker]

/-- The boundary-constrained solution subspace
$\mathcal{U}_{\mathrm{bdy}} = \mathcal{U}_0 \cap \partial\mathcal{U}$. -/
def bvpSolutionSpace {U B : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup B] [Module ℝ B] (U₀ : Submodule ℝ U) (G : U →ₗ[ℝ] B) : Submodule ℝ U :=
  U₀ ⊓ boundarySubspace G

/-- Unfolding lemma for `bvpSolutionSpace`. -/
theorem bvpSolutionSpace_def {U B : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup B] [Module ℝ B] (U₀ : Submodule ℝ U) (G : U →ₗ[ℝ] B) :
    bvpSolutionSpace U₀ G = U₀ ⊓ boundarySubspace G := by rfl

@[simp, grind =]
theorem mem_bvpSolutionSpace_iff {U B : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup B] [Module ℝ B] (U₀ : Submodule ℝ U) (G : U →ₗ[ℝ] B) (u : U) :
    u ∈ bvpSolutionSpace U₀ G ↔ u ∈ U₀ ∧ G u = 0 := by
  rw [bvpSolutionSpace_def, Submodule.mem_inf, mem_boundarySubspace_iff]

/-- Pointwise Dirichlet boundary residual
$\mathcal{G}_{\mathrm{D}} u(x, t) = u(x, t) - \alpha_{\mathrm{D}}(x, t)$. -/
def dirichletResidual (αD u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ := u x t - αD x t

/-- Unfolding lemma for `dirichletResidual`. -/
theorem dirichletResidual_def (αD u : ℝ → ℝ → ℝ) (x t : ℝ) :
    dirichletResidual αD u x t = u x t - αD x t := by rfl

@[simp, grind =]
theorem dirichletResidual_eq_zero_iff (αD u : ℝ → ℝ → ℝ) (x t : ℝ) :
    dirichletResidual αD u x t = 0 ↔ u x t = αD x t := by
  rw [dirichletResidual_def, sub_eq_zero]

/-- Dirichlet boundary condition satisfaction along $\Gamma \subseteq \mathbb{R}$ for $t \ge 0$. -/
def SatisfiesDirichletBC (Γ : Set ℝ) (αD u : ℝ → ℝ → ℝ) : Prop :=
  ∀ x ∈ Γ, ∀ t : ℝ, 0 ≤ t → dirichletResidual αD u x t = 0

/-- Unfolding lemma for `SatisfiesDirichletBC`. -/
theorem satisfiesDirichletBC_def (Γ : Set ℝ) (αD u : ℝ → ℝ → ℝ) :
    SatisfiesDirichletBC Γ αD u ↔
      ∀ x ∈ Γ, ∀ t : ℝ, 0 ≤ t → dirichletResidual αD u x t = 0 := Iff.rfl

@[simp, grind =]
theorem satisfiesDirichletBC_iff (Γ : Set ℝ) (αD u : ℝ → ℝ → ℝ) :
    SatisfiesDirichletBC Γ αD u ↔ ∀ x ∈ Γ, ∀ t : ℝ, 0 ≤ t → u x t = αD x t := by
  simp [SatisfiesDirichletBC]

/-- Linear restriction operator evaluating a function on $\Gamma \times [0, \infty)$. -/
def dirichletBCOp (Γ : Set ℝ) : (ℝ → ℝ → ℝ) →ₗ[ℝ] (Γ → {t : ℝ // 0 ≤ t} → ℝ) where
  toFun u x t := u x.1 t.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem dirichletBCOp_apply (Γ : Set ℝ) (u : ℝ → ℝ → ℝ) (x : Γ)
    (t : {t : ℝ // 0 ≤ t}) :
    dirichletBCOp Γ u x t = u x.1 t.1 := by rfl

/-- Linear submodule of functions satisfying homogeneous Dirichlet BCs
($\alpha_{\mathrm{D}} = 0$). -/
def homogeneousDirichletSubmodule (Γ : Set ℝ) : Submodule ℝ (ℝ → ℝ → ℝ) :=
  boundarySubspace (dirichletBCOp Γ)

/-- Unfolding lemma for `homogeneousDirichletSubmodule`. -/
theorem homogeneousDirichletSubmodule_def (Γ : Set ℝ) :
    homogeneousDirichletSubmodule Γ = boundarySubspace (dirichletBCOp Γ) := by rfl

@[simp, grind =]
theorem mem_homogeneousDirichletSubmodule_iff (Γ : Set ℝ) (u : ℝ → ℝ → ℝ) :
    u ∈ homogeneousDirichletSubmodule Γ ↔ SatisfiesDirichletBC Γ 0 u := by
  rw [homogeneousDirichletSubmodule_def, mem_boundarySubspace_iff, satisfiesDirichletBC_iff]
  simp [funext_iff]

/-- Pointwise Neumann boundary residual
$\mathcal{G}_{\mathrm{N}} u(x, t) = \partial_x u(x, t) - \alpha_{\mathrm{N}}(x, t)$. -/
def neumannResidual (αN u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun y ↦ u y t) x - αN x t

/-- Unfolding lemma for `neumannResidual`. -/
theorem neumannResidual_def (αN u : ℝ → ℝ → ℝ) (x t : ℝ) :
    neumannResidual αN u x t = deriv (fun y ↦ u y t) x - αN x t := by rfl

@[simp, grind =]
theorem neumannResidual_eq_zero_iff (αN u : ℝ → ℝ → ℝ) (x t : ℝ) :
    neumannResidual αN u x t = 0 ↔ deriv (fun y ↦ u y t) x = αN x t := by
  rw [neumannResidual_def, sub_eq_zero]

/-- Neumann boundary condition satisfaction along $\Gamma \subseteq \mathbb{R}$ for $t \ge 0$. -/
def SatisfiesNeumannBC (Γ : Set ℝ) (αN u : ℝ → ℝ → ℝ) : Prop :=
  ∀ x ∈ Γ, ∀ t : ℝ, 0 ≤ t → neumannResidual αN u x t = 0

/-- Unfolding lemma for `SatisfiesNeumannBC`. -/
theorem satisfiesNeumannBC_def (Γ : Set ℝ) (αN u : ℝ → ℝ → ℝ) :
    SatisfiesNeumannBC Γ αN u ↔
      ∀ x ∈ Γ, ∀ t : ℝ, 0 ≤ t → neumannResidual αN u x t = 0 := Iff.rfl

@[simp, grind =]
theorem satisfiesNeumannBC_iff (Γ : Set ℝ) (αN u : ℝ → ℝ → ℝ) :
    SatisfiesNeumannBC Γ αN u ↔
      ∀ x ∈ Γ, ∀ t : ℝ, 0 ≤ t → deriv (fun y ↦ u y t) x = αN x t := by
  simp [SatisfiesNeumannBC]

/-- Linear submodule of space-time functions $u : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$
that are spatially differentiable at every time $t$. -/
def spatiallyDifferentiableSubmodule : Submodule ℝ (ℝ → ℝ → ℝ) where
  carrier := {u | ∀ t : ℝ, Differentiable ℝ (fun y ↦ u y t)}
  zero_mem' _ := differentiable_const 0
  add_mem' hu hv t := (hu t).add (hv t)
  smul_mem' := fun c _ hu t ↦ (hu t).const_smul c

@[simp, grind =]
theorem mem_spatiallyDifferentiableSubmodule_iff (u : ℝ → ℝ → ℝ) :
    u ∈ spatiallyDifferentiableSubmodule ↔
      ∀ t : ℝ, Differentiable ℝ (fun y ↦ u y t) := Iff.rfl

/-- Linear spatial-derivative trace operator on spatially differentiable functions along
$\Gamma \times [0, \infty)$. -/
def neumannBCOp (Γ : Set ℝ) :
    spatiallyDifferentiableSubmodule →ₗ[ℝ] (Γ → {t : ℝ // 0 ≤ t} → ℝ) where
  toFun u x t := deriv (fun y ↦ u.1 y t.1) x.1
  map_add' u v := by ext x t; exact deriv_add ((u.2 t.1) x.1) ((v.2 t.1) x.1)
  map_smul' c u := by ext x t; exact deriv_const_smul c ((u.2 t.1) x.1)

@[simp, grind =]
theorem neumannBCOp_apply (Γ : Set ℝ) (u : spatiallyDifferentiableSubmodule)
    (x : Γ) (t : {t : ℝ // 0 ≤ t}) :
    neumannBCOp Γ u x t = deriv (fun y ↦ u.1 y t.1) x.1 := by rfl

/-- Linear submodule of spatially differentiable functions satisfying homogeneous Neumann BCs
($\alpha_{\mathrm{N}} = 0$). -/
def homogeneousNeumannSubmodule (Γ : Set ℝ) : Submodule ℝ spatiallyDifferentiableSubmodule :=
  boundarySubspace (neumannBCOp Γ)

/-- Unfolding lemma for `homogeneousNeumannSubmodule`. -/
theorem homogeneousNeumannSubmodule_def (Γ : Set ℝ) :
    homogeneousNeumannSubmodule Γ = boundarySubspace (neumannBCOp Γ) := by rfl

@[simp, grind =]
theorem mem_homogeneousNeumannSubmodule_iff (Γ : Set ℝ)
    (u : spatiallyDifferentiableSubmodule) :
    u ∈ homogeneousNeumannSubmodule Γ ↔ SatisfiesNeumannBC Γ 0 u.1 := by
  rw [homogeneousNeumannSubmodule_def, mem_boundarySubspace_iff, satisfiesNeumannBC_iff]
  simp [funext_iff]

/-- Periodic boundary residual $\mathcal{G}_{\mathrm{P}} u(t) = u(x_0, t) - u(x_1, t)$. -/
def periodicResidual (x₀ x₁ : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) : ℝ := u x₀ t - u x₁ t

/-- Unfolding lemma for `periodicResidual`. -/
theorem periodicResidual_def (x₀ x₁ : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) :
    periodicResidual x₀ x₁ u t = u x₀ t - u x₁ t := by rfl

@[simp, grind =]
theorem periodicResidual_eq_zero_iff (x₀ x₁ : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) :
    periodicResidual x₀ x₁ u t = 0 ↔ u x₀ t = u x₁ t := by
  rw [periodicResidual_def, sub_eq_zero]

/-- Periodic boundary condition satisfaction between $x_0$ and $x_1$ for all $t \ge 0$. -/
def SatisfiesPeriodicBC (x₀ x₁ : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → periodicResidual x₀ x₁ u t = 0

/-- Unfolding lemma for `SatisfiesPeriodicBC`. -/
theorem satisfiesPeriodicBC_def (x₀ x₁ : ℝ) (u : ℝ → ℝ → ℝ) :
    SatisfiesPeriodicBC x₀ x₁ u ↔ ∀ t : ℝ, 0 ≤ t → periodicResidual x₀ x₁ u t = 0 := Iff.rfl

@[simp, grind =]
theorem satisfiesPeriodicBC_iff (x₀ x₁ : ℝ) (u : ℝ → ℝ → ℝ) :
    SatisfiesPeriodicBC x₀ x₁ u ↔ ∀ t : ℝ, 0 ≤ t → u x₀ t = u x₁ t := by
  simp [SatisfiesPeriodicBC]

/-- Linear periodic boundary discrepancy operator $u \mapsto (t \mapsto u(x_0, t) - u(x_1, t))$
for $t \ge 0$. -/
def periodicBCOp (x₀ x₁ : ℝ) : (ℝ → ℝ → ℝ) →ₗ[ℝ] ({t : ℝ // 0 ≤ t} → ℝ) where
  toFun u t := u x₀ t.1 - u x₁ t.1
  map_add' u v := by ext t; simp only [Pi.add_apply]; ring
  map_smul' c u := by ext t; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

@[simp, grind =]
theorem periodicBCOp_apply (x₀ x₁ : ℝ) (u : ℝ → ℝ → ℝ) (t : {t : ℝ // 0 ≤ t}) :
    periodicBCOp x₀ x₁ u t = u x₀ t.1 - u x₁ t.1 := by rfl

/-- Linear submodule of functions satisfying periodic BCs between $x_0$ and $x_1$. -/
def periodicSubmodule (x₀ x₁ : ℝ) : Submodule ℝ (ℝ → ℝ → ℝ) :=
  boundarySubspace (periodicBCOp x₀ x₁)

/-- Unfolding lemma for `periodicSubmodule`. -/
theorem periodicSubmodule_def (x₀ x₁ : ℝ) :
    periodicSubmodule x₀ x₁ = boundarySubspace (periodicBCOp x₀ x₁) := by rfl

@[simp, grind =]
theorem mem_periodicSubmodule_iff (x₀ x₁ : ℝ) (u : ℝ → ℝ → ℝ) :
    u ∈ periodicSubmodule x₀ x₁ ↔ SatisfiesPeriodicBC x₀ x₁ u := by
  rw [periodicSubmodule_def, mem_boundarySubspace_iff, satisfiesPeriodicBC_iff]
  simp [funext_iff, sub_eq_zero]

/-- Concrete non-trivial witness inhabiting `bvpSolutionSpace` for spatial differentiability and
periodic boundary constraints on $[0, 1]$, taking nonzero value `t + 1` at both endpoints. -/
theorem bvpSolutionSpace_periodic_witness :
    let u : ℝ → ℝ → ℝ := fun x t ↦ (x * (x - 1) + 1) * (t + 1)
    u ∈ bvpSolutionSpace spatiallyDifferentiableSubmodule (periodicBCOp 0 1) ∧
      u 0 0 = 1 := by
  intro u
  rw [mem_bvpSolutionSpace_iff, mem_spatiallyDifferentiableSubmodule_iff]
  refine ⟨⟨fun t ↦ (((differentiable_id.mul (differentiable_id.sub_const 1)).add_const 1).mul_const
      (t + 1)), ?_⟩, ?_⟩
  · ext t
    simp [u]
  · simp [u]

end BoundaryConditions

/-! ### 3. Sobolev Spaces and Integral Kernel Operators -/

section SobolevAndIntegralOperators

/-- The Hilbert–Sobolev space $\mathcal{H}^{k,2}(\Omega)$ on an open subset
$\Omega \subseteq \mathbb{R}^n$, defined via `TauCeti.Wkp`. -/
@[expose] def sobolevH2 {n : ℕ} (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (k : ℕ) : Type :=
  TauCeti.Wkp MeasureTheory.volume Ω 2 k

/-- Unfolding lemma for `sobolevH2`. -/
theorem sobolevH2_def {n : ℕ} (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (k : ℕ) : sobolevH2 Ω k = TauCeti.Wkp MeasureTheory.volume Ω 2 k := rfl

instance instNormedAddCommGroupSobolevH2 {n : ℕ}
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) (k : ℕ) :
    NormedAddCommGroup (sobolevH2 Ω k) := TauCeti.Wkp.instNormedAddCommGroup k

instance instNormedSpaceSobolevH2 {n : ℕ}
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) (k : ℕ) :
    NormedSpace ℝ (sobolevH2 Ω k) := TauCeti.Wkp.instNormedSpace k

instance instCompleteSpaceSobolevH2 {n : ℕ}
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) (k : ℕ) :
    CompleteSpace (sobolevH2 Ω k) := TauCeti.Wkp.instCompleteSpace k

/-- Continuous linear projection sending $u \in \mathcal{H}^{k,2}(\Omega)$ to its
$L^2(\Omega)$ value component. -/
def sobolevH2ValueL {n : ℕ} (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (k : ℕ) : sobolevH2 Ω k →L[ℝ]
      MeasureTheory.Lp ℝ 2
        (MeasureTheory.volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
  TauCeti.Wkp.valueL k

/-- $L^2(\Omega)$ value projection norm bound `‖sobolevH2ValueL Ω k u‖ ≤ ‖u‖`. -/
theorem sobolevH2ValueL_norm_le {n : ℕ}
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) (k : ℕ) (u : sobolevH2 Ω k) :
    ‖sobolevH2ValueL Ω k u‖ ≤ ‖u‖ := by
  let u' : TauCeti.Wkp MeasureTheory.volume Ω 2 k := u
  have hval : sobolevH2ValueL Ω k u = TauCeti.Wkp.value k u' := TauCeti.Wkp.valueL_apply k u'
  rw [hval]
  exact TauCeti.Wkp.norm_value_le k u'

/-- The one-dimensional Hilbert–Sobolev space $\mathcal{H}^{k,2}(a, b)$ on $(a, b)$. -/
@[expose] def sobolevH2Interval (a b : ℝ) (k : ℕ) : Type :=
  TauCeti.Wkp MeasureTheory.volume ⟨Set.Ioo a b, isOpen_Ioo⟩ 2 k

/-- Unfolding lemma for `sobolevH2Interval`. -/
theorem sobolevH2Interval_def (a b : ℝ) (k : ℕ) :
    sobolevH2Interval a b k =
      TauCeti.Wkp MeasureTheory.volume ⟨Set.Ioo a b, isOpen_Ioo⟩ 2 k := rfl

instance instNormedAddCommGroupSobolevH2Interval (a b : ℝ) (k : ℕ) :
    NormedAddCommGroup (sobolevH2Interval a b k) := TauCeti.Wkp.instNormedAddCommGroup k

instance instNormedSpaceSobolevH2Interval (a b : ℝ) (k : ℕ) :
    NormedSpace ℝ (sobolevH2Interval a b k) := TauCeti.Wkp.instNormedSpace k

instance instCompleteSpaceSobolevH2Interval (a b : ℝ) (k : ℕ) :
    CompleteSpace (sobolevH2Interval a b k) := TauCeti.Wkp.instCompleteSpace k

/-- Continuous linear projection sending $u \in \mathcal{H}^{k,2}(a, b)$ to its
$L^2(a, b)$ value component. -/
def sobolevH2IntervalValueL (a b : ℝ) (k : ℕ) : sobolevH2Interval a b k →L[ℝ]
    MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioo a b)) :=
  TauCeti.Wkp.valueL k

/-- $L^2(a, b)$ value projection norm bound `‖sobolevH2IntervalValueL a b k u‖ ≤ ‖u‖`. -/
theorem sobolevH2IntervalValueL_norm_le (a b : ℝ) (k : ℕ) (u : sobolevH2Interval a b k) :
    ‖sobolevH2IntervalValueL a b k u‖ ≤ ‖u‖ := by
  let u' : TauCeti.Wkp MeasureTheory.volume ⟨Set.Ioo a b, isOpen_Ioo⟩ 2 k := u
  have hval : sobolevH2IntervalValueL a b k u = TauCeti.Wkp.value k u' :=
    TauCeti.Wkp.valueL_apply k u'
  rw [hval]
  exact TauCeti.Wkp.norm_value_le k u'

/-- Compact continuous linear integral operator from $\mathcal{H}^{k,2}(a, b)$ into $L^2(a, b)$
induced by a Hilbert–Schmidt kernel $K \in L^2((a, b) \times (a, b))$. -/
def sobolevIntegralOp {a b : ℝ} (k : ℕ) (K : ℝ → ℝ → ℝ)
    (hK : MeasureTheory.MemLp (Function.uncurry K) 2
      ((MeasureTheory.volume.restrict (Set.Ioo a b)).prod
        (MeasureTheory.volume.restrict (Set.Ioo a b)))) :
    sobolevH2Interval a b k →L[ℝ]
      MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioo a b)) :=
  (MeasureTheory.regularKernelCLM K 2
    (MeasureTheory.isRegularKernelLp_two_of_memLp hK)).comp
    (sobolevH2IntervalValueL a b k)

/-- Unfolding lemma for `sobolevIntegralOp`. -/
theorem sobolevIntegralOp_def {a b : ℝ} (k : ℕ) (K : ℝ → ℝ → ℝ)
    (hK : MeasureTheory.MemLp (Function.uncurry K) 2
      ((MeasureTheory.volume.restrict (Set.Ioo a b)).prod
        (MeasureTheory.volume.restrict (Set.Ioo a b)))) :
    sobolevIntegralOp k K hK =
      (MeasureTheory.regularKernelCLM K 2
        (MeasureTheory.isRegularKernelLp_two_of_memLp hK)).comp
        (sobolevH2IntervalValueL a b k) := by rfl

/-- Any Hilbert–Schmidt integral operator `sobolevIntegralOp k K hK` from $\mathcal{H}^{k,2}(a, b)$
to $L^2(a, b)$ is a compact linear operator. -/
theorem isCompactOperator_sobolevIntegralOp {a b : ℝ} (k : ℕ) (K : ℝ → ℝ → ℝ)
    (hK : MeasureTheory.MemLp (Function.uncurry K) 2
      ((MeasureTheory.volume.restrict (Set.Ioo a b)).prod
        (MeasureTheory.volume.restrict (Set.Ioo a b)))) :
    IsCompactOperator (sobolevIntegralOp k K hK) := by
  rw [sobolevIntegralOp_def]
  exact (MeasureTheory.isCompactOperator_regularKernelCLM_two hK
    (MeasureTheory.isRegularKernelLp_two_of_memLp hK)).comp_clm
    (sobolevH2IntervalValueL a b k)

/-- Continuous integral kernel operator $(T a)(x) = \int K(x, y) a(y) \, d\mu(y)$ on a space
$E$ equipped with measure $\mu$. -/
def integralKernelOp {E : Type*} [MeasurableSpace E] (μ : MeasureTheory.Measure E)
    (K : E → E → ℝ) (a : E → ℝ) (x : E) : ℝ :=
  ∫ y, K x y * a y ∂μ

/-- Unfolding lemma for `integralKernelOp`. -/
theorem integralKernelOp_def {E : Type*} [MeasurableSpace E] (μ : MeasureTheory.Measure E)
    (K : E → E → ℝ) (a : E → ℝ) (x : E) :
    integralKernelOp μ K a x = ∫ y, K x y * a y ∂μ := by rfl

@[simp, grind =]
theorem integralKernelOp_apply {E : Type*} [MeasurableSpace E] (μ : MeasureTheory.Measure E)
    (K : E → E → ℝ) (a : E → ℝ) (x : E) :
    integralKernelOp μ K a x = ∫ y, K x y * a y ∂μ := by rfl

/-- `integralKernelOp` maps the zero function to zero. -/
theorem integralKernelOp_zero {E : Type*} [MeasurableSpace E] (μ : MeasureTheory.Measure E)
    (K : E → E → ℝ) (x : E) :
    integralKernelOp μ K 0 x = 0 := by simp

/-- Scalar homogeneity of `integralKernelOp`. -/
theorem integralKernelOp_smul {E : Type*} [MeasurableSpace E] (μ : MeasureTheory.Measure E)
    (K : E → E → ℝ) (c : ℝ) (a : E → ℝ) (x : E) :
    integralKernelOp μ K (c • a) x = c * integralKernelOp μ K a x := by
  simp only [integralKernelOp_apply, Pi.smul_apply, smul_eq_mul]
  have hmul : (fun y ↦ K x y * (c * a y)) = fun y ↦ c * (K x y * a y) := by ext y; ring
  rw [hmul, MeasureTheory.integral_const_mul]

/-- Additivity of `integralKernelOp` under pointwise product integrability. -/
theorem integralKernelOp_add {E : Type*} [MeasurableSpace E] (μ : MeasureTheory.Measure E)
    (K : E → E → ℝ) (a₁ a₂ : E → ℝ) (x : E)
    (h₁ : MeasureTheory.Integrable (fun y ↦ K x y * a₁ y) μ)
    (h₂ : MeasureTheory.Integrable (fun y ↦ K x y * a₂ y) μ) :
    integralKernelOp μ K (a₁ + a₂) x =
      integralKernelOp μ K a₁ x + integralKernelOp μ K a₂ x := by
  simp only [integralKernelOp_apply, Pi.add_apply, mul_add]
  exact MeasureTheory.integral_add h₁ h₂

/-- Cauchy–Schwarz $L^2(\mu)$ pointwise bound for `integralKernelOp`. -/
theorem integralKernelOp_abs_le {E : Type*} [MeasurableSpace E] (μ : MeasureTheory.Measure E)
    (K : E → E → ℝ) (a : E → ℝ) (x : E) (hK : MeasureTheory.MemLp (K x) 2 μ)
    (ha : MeasureTheory.MemLp a 2 μ) :
    |integralKernelOp μ K a x| ≤
      (∫ y, K x y ^ 2 ∂μ) ^ (1 / 2 : ℝ) * (∫ y, a y ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
  rw [integralKernelOp_apply]
  have hpq : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hK' : MeasureTheory.MemLp (K x) (ENNReal.ofReal 2) μ := by simpa using hK
  have ha' : MeasureTheory.MemLp a (ENNReal.ofReal 2) μ := by simpa using ha
  have hcs := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq hpq hK' ha'
  have hnorm_eq : ∀ f : E → ℝ, (fun y ↦ ‖f y‖ ^ (2 : ℝ)) = fun y ↦ f y ^ 2 := fun f ↦ by
    ext y; rw [Real.norm_eq_abs, Real.rpow_two, sq_abs]
  rw [hnorm_eq (K x), hnorm_eq a] at hcs
  have habs_int : |∫ y, K x y * a y ∂μ| ≤ ∫ y, ‖K x y‖ * ‖a y‖ ∂μ := by
    refine (MeasureTheory.abs_integral_le_integral_abs).trans_eq ?_
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only; rw [abs_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact habs_int.trans hcs

/-- Pointwise squared Cauchy–Schwarz $L^2(\mu)$ estimate for `integralKernelOp`. -/
theorem integralKernelOp_sq_le {E : Type*} [MeasurableSpace E] (μ : MeasureTheory.Measure E)
    (K : E → E → ℝ) (a : E → ℝ) (x : E) (hK : MeasureTheory.MemLp (K x) 2 μ)
    (ha : MeasureTheory.MemLp a 2 μ) :
    integralKernelOp μ K a x ^ 2 ≤ (∫ y, K x y ^ 2 ∂μ) * (∫ y, a y ^ 2 ∂μ) := by
  have habs := integralKernelOp_abs_le μ K a x hK ha
  have hsq : integralKernelOp μ K a x ^ 2 ≤
      ((∫ y, K x y ^ 2 ∂μ) ^ (1 / 2 : ℝ) * (∫ y, a y ^ 2 ∂μ) ^ (1 / 2 : ℝ)) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  rw [mul_pow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _),
    Real.sq_sqrt (MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _)] at hsq
  exact hsq

/-- Hilbert–Schmidt $L^2$ boundedness estimate for `integralKernelOp`. -/
theorem integral_integralKernelOp_sq_le {E : Type*} [MeasurableSpace E]
    (μ ν : MeasureTheory.Measure E) (K : E → E → ℝ) (a : E → ℝ)
    (hK : ∀ x, MeasureTheory.MemLp (K x) 2 μ) (ha : MeasureTheory.MemLp a 2 μ)
    (hOp : MeasureTheory.Integrable (fun x ↦ integralKernelOp μ K a x ^ 2) ν)
    (hK_int : MeasureTheory.Integrable (fun x ↦ ∫ y, K x y ^ 2 ∂μ) ν) :
    ∫ x, integralKernelOp μ K a x ^ 2 ∂ν ≤
      (∫ x, ∫ y, K x y ^ 2 ∂μ ∂ν) * (∫ y, a y ^ 2 ∂μ) := by
  calc
    ∫ x, integralKernelOp μ K a x ^ 2 ∂ν
        ≤ ∫ x, (∫ y, K x y ^ 2 ∂μ) * (∫ y, a y ^ 2 ∂μ) ∂ν :=
      MeasureTheory.integral_mono hOp (hK_int.mul_const _)
        fun x ↦ integralKernelOp_sq_le μ K a x (hK x) ha
    _ = (∫ x, ∫ y, K x y ^ 2 ∂μ ∂ν) * (∫ y, a y ^ 2 ∂μ) :=
      MeasureTheory.integral_mul_const _ _

end SobolevAndIntegralOperators

/-! ### 4. Boundary Error Functional and Discretization -/

section BoundaryErrorAndDiscretization

open scoped Matrix

/-- Empirical boundary error functional
$\mathcal{E}_{\mathrm{bdy}}(T) = \frac{1}{|\mathcal{D}|} \sum_{(a, \cdot) \in \mathcal{D}}
\|\mathcal{G} T(a) - \mathcal{G} \mathcal{P}(a)\|$. -/
def boundaryError {A U B : Type*} [NormedAddCommGroup B]
    (G : U → B) (P : A → U) {m : ℕ} (D : Fin m → A × U) (T : A → U) : ℝ :=
  (1 / (m : ℝ)) * ∑ k : Fin m, ‖G (T (D k).1) - G (P (D k).1)‖

/-- Unfolding lemma for `boundaryError`. -/
theorem boundaryError_def {A U B : Type*} [NormedAddCommGroup B]
    (G : U → B) (P : A → U) {m : ℕ} (D : Fin m → A × U) (T : A → U) :
    boundaryError G P D T =
      (1 / (m : ℝ)) * ∑ k : Fin m, ‖G (T (D k).1) - G (P (D k).1)‖ := by rfl

/-- Nonnegativity of `boundaryError`. -/
theorem boundaryError_nonneg {A U B : Type*} [NormedAddCommGroup B]
    (G : U → B) (P : A → U) {m : ℕ} (D : Fin m → A × U) (T : A → U) :
    0 ≤ boundaryError G P D T := by
  rw [boundaryError_def]; positivity

/-- Exact boundary agreement on dataset inputs implies zero boundary error. -/
theorem boundaryError_eq_zero_of_exact {A U B : Type*} [NormedAddCommGroup B]
    (G : U → B) (P : A → U) {m : ℕ} (D : Fin m → A × U) (T : A → U)
    (h : ∀ k : Fin m, G (T (D k).1) = G (P (D k).1)) : boundaryError G P D T = 0 := by
  rw [boundaryError_def]; simp [h]

/-- On a nonempty dataset ($m > 0$), `boundaryError G P D T = 0` iff $T$ and $\mathcal{P}$ have
identical boundary traces on every dataset sample. -/
theorem boundaryError_eq_zero_iff {A U B : Type*} [NormedAddCommGroup B]
    (G : U → B) (P : A → U) {m : ℕ} (hm : 0 < m) (D : Fin m → A × U) (T : A → U) :
    boundaryError G P D T = 0 ↔ ∀ k : Fin m, G (T (D k).1) = G (P (D k).1) := by
  rw [boundaryError_def, mul_eq_zero, one_div, inv_eq_zero, Nat.cast_eq_zero,
    or_iff_right hm.ne', Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ norm_nonneg _]
  simp [sub_eq_zero]

/-- Uniform spatial grid $x_i = x_0 + i \cdot \frac{x_1 - x_0}{N}$ for $i \in \{0, \dots, N-1\}$. -/
def uniformGrid (x₀ x₁ : ℝ) (N : ℕ) (i : Fin N) : ℝ :=
  x₀ + (i : ℝ) * ((x₁ - x₀) / (N : ℝ))

/-- Unfolding lemma for `uniformGrid`. -/
theorem uniformGrid_def (x₀ x₁ : ℝ) (N : ℕ) (i : Fin N) :
    uniformGrid x₀ x₁ N i = x₀ + (i : ℝ) * ((x₁ - x₀) / (N : ℝ)) := by rfl

@[simp, grind =]
theorem uniformGrid_zero (x₀ x₁ : ℝ) (N : ℕ) [NeZero N] :
    uniformGrid x₀ x₁ N 0 = x₀ := by simp [uniformGrid_def]

/-- Strict monotonicity of `uniformGrid` whenever $x_0 < x_1$. -/
theorem uniformGrid_strictMono {x₀ x₁ : ℝ} (hx : x₀ < x₁) (N : ℕ) :
    StrictMono (uniformGrid x₀ x₁ N) := by
  intro i j hij
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) j.isLt)
  have hstep : 0 < (x₁ - x₀) / (N : ℝ) := div_pos (sub_pos.mpr hx) hN
  have hij_real : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
  simp only [uniformGrid_def]
  linarith [mul_lt_mul_of_pos_right hij_real hstep]

/-- Every point of `uniformGrid x₀ x₁ N` lies in $[x_0, x_1]$ when $x_0 \le x_1$. -/
theorem uniformGrid_mem_Icc {x₀ x₁ : ℝ} (hx : x₀ ≤ x₁) (N : ℕ) (i : Fin N) :
    uniformGrid x₀ x₁ N i ∈ Set.Icc x₀ x₁ := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) i.isLt)
  have hstep : 0 ≤ (x₁ - x₀) / (N : ℝ) := div_nonneg (sub_nonneg.mpr hx) hN_pos.le
  have hi_le : (i : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr i.isLt.le
  refine ⟨?_, ?_⟩
  · rw [uniformGrid_def]; linarith [mul_nonneg (Nat.cast_nonneg (i : ℕ)) hstep]
  · rw [uniformGrid_def]
    have hmul : (i : ℝ) * ((x₁ - x₀) / (N : ℝ)) ≤ (N : ℝ) * ((x₁ - x₀) / (N : ℝ)) :=
      mul_le_mul_of_nonneg_right hi_le hstep
    rw [mul_div_cancel₀ _ hN_pos.ne'] at hmul
    linarith

/-- Uniform temporal grid $t_j = (j + 1) \cdot \frac{t_{\mathrm{end}}}{N_t}$ on
$(0, t_{\mathrm{end}}]$. -/
def temporalGrid (tEnd : ℝ) (Nt : ℕ) (j : Fin Nt) : ℝ :=
  ((j : ℕ) + 1 : ℝ) * (tEnd / (Nt : ℝ))

/-- Unfolding lemma for `temporalGrid`. -/
theorem temporalGrid_def (tEnd : ℝ) (Nt : ℕ) (j : Fin Nt) :
    temporalGrid tEnd Nt j = ((j : ℕ) + 1 : ℝ) * (tEnd / (Nt : ℝ)) := by rfl

/-- Strict monotonicity of `temporalGrid` whenever $t_{\mathrm{end}} > 0$. -/
theorem temporalGrid_strictMono {tEnd : ℝ} (ht : 0 < tEnd) (Nt : ℕ) :
    StrictMono (temporalGrid tEnd Nt) := by
  intro i j hij
  have hNt : (0 : ℝ) < (Nt : ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) j.isLt)
  have hdt : 0 < tEnd / (Nt : ℝ) := div_pos ht hNt
  have hij_real : ((i : ℕ) + 1 : ℝ) < ((j : ℕ) + 1 : ℝ) := by exact_mod_cast Nat.succ_lt_succ hij
  simp only [temporalGrid_def]
  exact mul_lt_mul_of_pos_right hij_real hdt

/-- Discretized kernel matrix-vector multiplication operator
$\mathcal{K}(\mathbf{u}) = \mathbf{K}\mathbf{u}$ on $\mathbb{R}^N$. -/
def discreteKernelOp {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) :
    (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ) := Matrix.mulVecLin K

/-- Unfolding lemma for `discreteKernelOp`. -/
theorem discreteKernelOp_def {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) :
    discreteKernelOp K = Matrix.mulVecLin K := by rfl

/-- Vector-application identity for `discreteKernelOp`. -/
theorem discreteKernelOp_vec {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) (u : Fin N → ℝ) :
    discreteKernelOp K u = K *ᵥ u := by
  rw [discreteKernelOp_def, Matrix.mulVecLin_apply]

@[simp, grind =]
theorem discreteKernelOp_apply {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ)
    (u : Fin N → ℝ) (i : Fin N) :
    discreteKernelOp K u i = ∑ j : Fin N, K i j * u j := by
  rw [discreteKernelOp_vec, Matrix.mulVec, dotProduct]

/-- One-sided finite-difference Neumann boundary functional
$\mathbf{u} \mapsto \sum_{k=0}^{N-1} c_k \mathbf{u}[k]$. -/
def discreteNeumannOp {N : ℕ} (c : Fin N → ℝ) : (Fin N → ℝ) →ₗ[ℝ] ℝ where
  toFun u := ∑ k : Fin N, c k * u k
  map_add' u v := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r u := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Unfolding lemma for `discreteNeumannOp`. -/
theorem discreteNeumannOp_def {N : ℕ} (c : Fin N → ℝ) (u : Fin N → ℝ) :
    discreteNeumannOp c u = ∑ k : Fin N, c k * u k := by rfl

@[simp, grind =]
theorem discreteNeumannOp_apply {N : ℕ} (c : Fin N → ℝ) (u : Fin N → ℝ) :
    discreteNeumannOp c u = ∑ k : Fin N, c k * u k := by rfl

/-- Splitting `discreteNeumannOp c u` into the boundary term $c_0 u_0$ and interior terms
$k \ne 0$. -/
theorem discreteNeumannOp_eq_add_erase {N : ℕ} [NeZero N] (c u : Fin N → ℝ) :
    discreteNeumannOp c u = c 0 * u 0 + ∑ k ∈ Finset.univ.erase 0, c k * u k := by
  rw [discreteNeumannOp_apply, ← Finset.add_sum_erase Finset.univ (fun k ↦ c k * u k)
    (Finset.mem_univ 0)]

/-- Exact boundary agreement implies $\mathcal{E}_{\mathrm{bdy}}(T) < \varepsilon$ for every
$\varepsilon > 0$. -/
theorem boundaryError_lt_of_exact {A U B : Type*} [NormedAddCommGroup B]
    (G : U → B) (P : A → U) {m : ℕ} (D : Fin m → A × U) (T : A → U)
    (h : ∀ k : Fin m, G (T (D k).1) = G (P (D k).1)) {ε : ℝ} (hε : 0 < ε) :
    boundaryError G P D T < ε := by
  rw [boundaryError_eq_zero_of_exact G P D T h]; exact hε

/-- Discretized boundary error functional over a finite evaluation dataset in $\mathbb{R}^N$. -/
def discreteBoundaryError {N : ℕ} {B : Type*} [NormedAddCommGroup B]
    (G : (Fin N → ℝ) → B) (P : (Fin N → ℝ) → (Fin N → ℝ))
    {m : ℕ} (D : Fin m → (Fin N → ℝ) × (Fin N → ℝ))
    (T : (Fin N → ℝ) → (Fin N → ℝ)) : ℝ := boundaryError G P D T

/-- Unfolding lemma for `discreteBoundaryError`. -/
theorem discreteBoundaryError_def {N : ℕ} {B : Type*} [NormedAddCommGroup B]
    (G : (Fin N → ℝ) → B) (P : (Fin N → ℝ) → (Fin N → ℝ))
    {m : ℕ} (D : Fin m → (Fin N → ℝ) × (Fin N → ℝ))
    (T : (Fin N → ℝ) → (Fin N → ℝ)) :
    discreteBoundaryError G P D T = boundaryError G P D T := by rfl

/-- Exact discrete boundary agreement implies zero discrete boundary error. -/
theorem discreteBoundaryError_eq_zero_of_exact {N : ℕ} {B : Type*} [NormedAddCommGroup B]
    (G : (Fin N → ℝ) → B) (P : (Fin N → ℝ) → (Fin N → ℝ))
    {m : ℕ} (D : Fin m → (Fin N → ℝ) × (Fin N → ℝ))
    (T : (Fin N → ℝ) → (Fin N → ℝ))
    (h : ∀ k : Fin m, G (T (D k).1) = G (P (D k).1)) :
    discreteBoundaryError G P D T = 0 :=
  boundaryError_eq_zero_of_exact G P D T h

/-- Exact discrete boundary agreement implies `discreteBoundaryError G P D T < ε` for any
$\varepsilon > 0$. -/
theorem discreteBoundaryError_lt_of_exact {N : ℕ} {B : Type*} [NormedAddCommGroup B]
    (G : (Fin N → ℝ) → B) (P : (Fin N → ℝ) → (Fin N → ℝ))
    {m : ℕ} (D : Fin m → (Fin N → ℝ) × (Fin N → ℝ))
    (T : (Fin N → ℝ) → (Fin N → ℝ))
    (h : ∀ k : Fin m, G (T (D k).1) = G (P (D k).1)) {ε : ℝ} (hε : 0 < ε) :
    discreteBoundaryError G P D T < ε :=
  boundaryError_lt_of_exact G P D T h hε

/-- Euclidean $\ell^2$ coordinate expansion of `discreteBoundaryError` when the boundary trace
space is `EuclideanSpace ℝ (Fin d)`. -/
theorem discreteBoundaryError_euclidean_eq {N d : ℕ}
    (G : (Fin N → ℝ) → EuclideanSpace ℝ (Fin d)) (P : (Fin N → ℝ) → (Fin N → ℝ))
    {m : ℕ} (D : Fin m → (Fin N → ℝ) × (Fin N → ℝ)) (T : (Fin N → ℝ) → (Fin N → ℝ)) :
    discreteBoundaryError G P D T =
      (1 / (m : ℝ)) * ∑ k : Fin m,
        √(∑ j : Fin d, (G (T (D k).1) j - G (P (D k).1) j) ^ 2) := by
  rw [discreteBoundaryError_def, boundaryError_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [EuclideanSpace.norm_eq]
  simp [Real.norm_eq_abs, sq_abs]

/-- Canonical discretized boundary conditions (Dirichlet, one-sided Neumann, periodic) on a grid
of resolution `N`. -/
inductive DiscreteBoundaryCondition (N : ℕ) where
  | dirichlet (α₀ αt : ℝ) : DiscreteBoundaryCondition N
  | neumann (α₀ αN : ℝ) (c : Fin N → ℝ) : DiscreteBoundaryCondition N
  | periodic (α β : ℝ) : DiscreteBoundaryCondition N

/-- Kernel and parameter admissibility for matrix-factorized boundary refinement. -/
def DiscreteBoundaryCondition.AdmissibleKernel {N : ℕ} [NeZero N]
    (bc : DiscreteBoundaryCondition N) (K : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  match bc with
  | .dirichlet α₀ _ => K 0 0 ≠ 0 ∧ α₀ ≠ 0
  | .neumann α₀ _ c => K 0 0 ≠ 0 ∧ α₀ ≠ 0 ∧ c 0 ≠ 0
  | .periodic _ _ => 2 ≤ N

/-- Unfolding lemma for `DiscreteBoundaryCondition.AdmissibleKernel`. -/
theorem DiscreteBoundaryCondition.admissibleKernel_def {N : ℕ} [NeZero N]
    (bc : DiscreteBoundaryCondition N) (K : Matrix (Fin N) (Fin N) ℝ) :
    bc.AdmissibleKernel K = (match bc with
      | .dirichlet α₀ _ => K 0 0 ≠ 0 ∧ α₀ ≠ 0
      | .neumann α₀ _ c => K 0 0 ≠ 0 ∧ α₀ ≠ 0 ∧ c 0 ≠ 0
      | .periodic _ _ => 2 ≤ N) := by rfl

/-- Input initial-condition boundary compatibility for matrix-factorized refinement. -/
def DiscreteBoundaryCondition.AdmissibleInput {N : ℕ} [NeZero N]
    (bc : DiscreteBoundaryCondition N) (u₀ : Fin N → ℝ) : Prop :=
  match bc with
  | .dirichlet α₀ _ => u₀ 0 = α₀
  | .neumann α₀ _ _ => u₀ 0 = α₀
  | .periodic _ _ => True

/-- Unfolding lemma for `DiscreteBoundaryCondition.AdmissibleInput`. -/
theorem DiscreteBoundaryCondition.admissibleInput_def {N : ℕ} [NeZero N]
    (bc : DiscreteBoundaryCondition N) (u₀ : Fin N → ℝ) :
    bc.AdmissibleInput u₀ = (match bc with
      | .dirichlet α₀ _ => u₀ 0 = α₀
      | .neumann α₀ _ _ => u₀ 0 = α₀
      | .periodic _ _ => True) := by rfl

/-- Linear boundary trace operator for `bc` (point evaluation, `discreteNeumannOp`, or endpoint
difference). -/
def DiscreteBoundaryCondition.linearBCOp {N : ℕ} [NeZero N]
    (bc : DiscreteBoundaryCondition N) : (Fin N → ℝ) →ₗ[ℝ] ℝ :=
  match bc with
  | .dirichlet _ _ =>
    { toFun := fun u ↦ u 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  | .neumann _ _ c => discreteNeumannOp c
  | .periodic _ _ =>
    { toFun := fun u ↦ u 0 - u ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩
      map_add' := fun u v ↦ by simp only [Pi.add_apply]; ring
      map_smul' := fun r u ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }

/-- Pointwise evaluation formula for `DiscreteBoundaryCondition.linearBCOp`. -/
@[simp, grind =]
theorem DiscreteBoundaryCondition.linearBCOp_apply {N : ℕ} [NeZero N]
    (bc : DiscreteBoundaryCondition N) (u : Fin N → ℝ) :
    bc.linearBCOp u = (match bc with
      | .dirichlet _ _ => u 0
      | .neumann _ _ c => discreteNeumannOp c u
      | .periodic _ _ => u 0 - u ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩) := by
  cases bc <;> rfl

/-- Target scalar boundary value associated with a `DiscreteBoundaryCondition N`. -/
def DiscreteBoundaryCondition.target {N : ℕ} (bc : DiscreteBoundaryCondition N) : ℝ :=
  match bc with | .dirichlet _ αt => αt | .neumann _ αN _ => αN | .periodic _ _ => 0

/-- Unfolding lemma for `DiscreteBoundaryCondition.target`. -/
@[simp, grind =]
theorem DiscreteBoundaryCondition.target_def {N : ℕ} (bc : DiscreteBoundaryCondition N) :
    bc.target =
      match bc with | .dirichlet _ αt => αt | .neumann _ αN _ => αN | .periodic _ _ => 0 := by
  rfl

/-- Discrete boundary residual `|bc.linearBCOp u - bc.target|` on the `N`-point grid. -/
def bdyResidual {N : ℕ} [NeZero N] (bc : DiscreteBoundaryCondition N) (u : Fin N → ℝ) : ℝ :=
  |bc.linearBCOp u - bc.target|

/-- Unfolding lemma for `bdyResidual`. -/
theorem bdyResidual_def {N : ℕ} [NeZero N] (bc : DiscreteBoundaryCondition N)
    (u : Fin N → ℝ) : bdyResidual bc u = |bc.linearBCOp u - bc.target| := by rfl

/-- `bdyResidual bc u` vanishes iff `bc.linearBCOp u = bc.target`. -/
@[simp, grind =]
theorem bdyResidual_eq_zero_iff {N : ℕ} [NeZero N] (bc : DiscreteBoundaryCondition N)
    (u : Fin N → ℝ) : bdyResidual bc u = 0 ↔ bc.linearBCOp u = bc.target := by
  rw [bdyResidual_def, abs_eq_zero, sub_eq_zero]

/-- Mean discrete boundary error of an operator `T` over an evaluation dataset `dataset`. -/
def discreteBdyError {N : ℕ} [NeZero N] (bc : DiscreteBoundaryCondition N)
    (T : (Fin N → ℝ) → (Fin N → ℝ)) (dataset : List (Fin N → ℝ)) : ℝ :=
  (dataset.map (fun u₀ ↦ bdyResidual bc (T u₀))).sum / (dataset.length : ℝ)

/-- Unfolding lemma for `discreteBdyError`. -/
theorem discreteBdyError_def {N : ℕ} [NeZero N] (bc : DiscreteBoundaryCondition N)
    (T : (Fin N → ℝ) → (Fin N → ℝ)) (dataset : List (Fin N → ℝ)) :
    discreteBdyError bc T dataset =
      (dataset.map (fun u₀ ↦ bdyResidual bc (T u₀))).sum / (dataset.length : ℝ) := by rfl

/-- Vanishing of `bdyResidual` across a list dataset implies `discreteBdyError = 0`. -/
theorem discreteBdyError_eq_zero_of_forall {N : ℕ} [NeZero N]
    (bc : DiscreteBoundaryCondition N) (T : (Fin N → ℝ) → (Fin N → ℝ))
    (dataset : List (Fin N → ℝ)) (h : ∀ u₀ ∈ dataset, bdyResidual bc (T u₀) = 0) :
    discreteBdyError bc T dataset = 0 := by
  rw [discreteBdyError_def]
  have hsum : (dataset.map (fun u₀ ↦ bdyResidual bc (T u₀))).sum = 0 := by
    induction dataset with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, h x (by simp), zero_add]
      exact ih (fun u₀ hu₀ ↦ h u₀ (by simp [hu₀]))
  rw [hsum, zero_div]

end BoundaryErrorAndDiscretization

end Papers.arxiv_2212_07477
