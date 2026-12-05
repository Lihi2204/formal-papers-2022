module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yuanyang Hu and Chengxia Lei, "Monotone methods for semilinear parabolic and elliptic equations on
graphs", arXiv:2208.06637 (2022-08-13), https://arxiv.org/abs/2208.06637. Original paper copyright
(c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2208_06637.LinearParabolic
public import Papers.arxiv_2208_06637.StrongMaximumPrinciples

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Monotone Iterative Method for Parabolic Initial-Boundary Value Problems (`arxiv-2208.06637`)

Upper and lower solutions method for semilinear parabolic initial-boundary value problems on
finite connected weighted graphs $G = (V, E)$ and induced subgraph domains $\Omega \subseteq V$
with Dirichlet or Neumann boundary conditions.

## Main declarations

- **Finite-horizon predicates**: `IsParabolicIBVUpperSol`, `IsParabolicIBVLowerSol`,
  `IsParabolicIBVSol`, together with `_def`/`_iff` lemmas, `.isUpperSol`/`.isLowerSol`, and
  `.mono_T`.
- **Global $[0, \infty)$ predicates**: `IsGlobalParabolicIBVUpperSol`,
  `IsGlobalParabolicIBVLowerSol`, `IsGlobalParabolicIBVSol`, and finite-horizon restriction
  lemmas `.toFinite`.
- **Compactness bound helper**: `exists_parabolic_bounds`.
- **Ordering of upper and lower solutions**: `parabolic_ibv_ordering`.
- **Monotone iterative method**: `parabolic_ibv_monotone_method`.
- **Global gluing**: `parabolic_ibv_global_exists_unique_of_bounds`.

## Source correspondence

Section 4.1.1 (Definition of upper and lower solutions, Theorem `\label{o}`, and
Theorem `\label{sxj1}`) of `sx1f.tex`, formalized under standard
Lean axioms.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_06637

open Filter MeasureTheory
open scoped Topology

/-! ### Finite-Horizon and Global Parabolic IBV Predicates -/

section ParabolicIBVDefs

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {Ω : Finset V}
  {ω : V → V → ℝ} {μ : V → ℝ}

/-- An upper solution on $\bar{\Omega} \times [0, T]$ of the semilinear parabolic initial-boundary
value problem $u_t - \Delta_\Omega u = f(x, t, u)$ in $\Omega \times (0, T]$,
$\mathcal{B}[u] = g$ on $\partial\Omega \times (0, T]$, $u(\cdot, 0) = \psi$ on $\Omega$. -/
def IsParabolicIBVUpperSol (G : SimpleGraph V) (Ω : Finset V) (ω : V → V → ℝ) (μ : V → ℝ)
    (bc : BoundaryCondition) (T : ℝ) (f : V → ℝ → ℝ → ℝ) (g : V → ℝ → ℝ) (ψ : V → ℝ)
    (u u' : V → ℝ → ℝ) : Prop :=
  IsParabolicC1 Ω (Set.Icc 0 T) u u' ∧ IsParabolicC0 (subgraphClosure G Ω) (Set.Icc 0 T) u ∧
    (∀ x ∈ Ω, ∀ t ∈ Set.Ioc 0 T,
      f x t (u x t) ≤ u' x t - laplacianOmega G Ω ω μ (fun y ↦ u y t) x) ∧
    (∀ z ∈ vertexBoundary G Ω, ∀ t ∈ Set.Ioc 0 T,
      g z t ≤ boundaryOp bc Ω ω μ (fun y ↦ u y t) z) ∧
    (∀ x ∈ Ω, ψ x ≤ u x 0)

lemma isParabolicIBVUpperSol_def (G : SimpleGraph V) (Ω : Finset V) (ω : V → V → ℝ) (μ : V → ℝ)
    (bc : BoundaryCondition) (T : ℝ) (f : V → ℝ → ℝ → ℝ) (g : V → ℝ → ℝ) (ψ : V → ℝ)
    (u u' : V → ℝ → ℝ) :
    IsParabolicIBVUpperSol G Ω ω μ bc T f g ψ u u' =
      (IsParabolicC1 Ω (Set.Icc 0 T) u u' ∧
        IsParabolicC0 (subgraphClosure G Ω) (Set.Icc 0 T) u ∧
        (∀ x ∈ Ω, ∀ t ∈ Set.Ioc 0 T,
          f x t (u x t) ≤ u' x t - laplacianOmega G Ω ω μ (fun y ↦ u y t) x) ∧
        (∀ z ∈ vertexBoundary G Ω, ∀ t ∈ Set.Ioc 0 T,
          g z t ≤ boundaryOp bc Ω ω μ (fun y ↦ u y t) z) ∧
        (∀ x ∈ Ω, ψ x ≤ u x 0)) := rfl

@[simp, grind =]
lemma isParabolicIBVUpperSol_iff (G : SimpleGraph V) (Ω : Finset V) (ω : V → V → ℝ) (μ : V → ℝ)
    (bc : BoundaryCondition) (T : ℝ) (f : V → ℝ → ℝ → ℝ) (g : V → ℝ → ℝ) (ψ : V → ℝ)
    (u u' : V → ℝ → ℝ) :
    IsParabolicIBVUpperSol G Ω ω μ bc T f g ψ u u' ↔
      IsParabolicC1 Ω (Set.Icc 0 T) u u' ∧
        IsParabolicC0 (subgraphClosure G Ω) (Set.Icc 0 T) u ∧
        (∀ x ∈ Ω, ∀ t ∈ Set.Ioc 0 T,
          f x t (u x t) ≤ u' x t - laplacianOmega G Ω ω μ (fun y ↦ u y t) x) ∧
        (∀ z ∈ vertexBoundary G Ω, ∀ t ∈ Set.Ioc 0 T,
          g z t ≤ boundaryOp bc Ω ω μ (fun y ↦ u y t) z) ∧
        (∀ x ∈ Ω, ψ x ≤ u x 0) := Iff.rfl

/-- A lower solution on $\bar{\Omega} \times [0, T]$ of the semilinear parabolic initial-boundary
value problem $u_t - \Delta_\Omega u = f(x, t, u)$ in $\Omega \times (0, T]$,
$\mathcal{B}[u] = g$ on $\partial\Omega \times (0, T]$, $u(\cdot, 0) = \psi$ on $\Omega$. -/
def IsParabolicIBVLowerSol (G : SimpleGraph V) (Ω : Finset V) (ω : V → V → ℝ) (μ : V → ℝ)
    (bc : BoundaryCondition) (T : ℝ) (f : V → ℝ → ℝ → ℝ) (g : V → ℝ → ℝ) (ψ : V → ℝ)
    (u u' : V → ℝ → ℝ) : Prop :=
  IsParabolicC1 Ω (Set.Icc 0 T) u u' ∧ IsParabolicC0 (subgraphClosure G Ω) (Set.Icc 0 T) u ∧
    (∀ x ∈ Ω, ∀ t ∈ Set.Ioc 0 T,
      u' x t - laplacianOmega G Ω ω μ (fun y ↦ u y t) x ≤ f x t (u x t)) ∧
    (∀ z ∈ vertexBoundary G Ω, ∀ t ∈ Set.Ioc 0 T,
      boundaryOp bc Ω ω μ (fun y ↦ u y t) z ≤ g z t) ∧
    (∀ x ∈ Ω, u x 0 ≤ ψ x)

lemma isParabolicIBVLowerSol_def (G : SimpleGraph V) (Ω : Finset V) (ω : V → V → ℝ) (μ : V → ℝ)
    (bc : BoundaryCondition) (T : ℝ) (f : V → ℝ → ℝ → ℝ) (g : V → ℝ → ℝ) (ψ : V → ℝ)
    (u u' : V → ℝ → ℝ) :
    IsParabolicIBVLowerSol G Ω ω μ bc T f g ψ u u' =
      (IsParabolicC1 Ω (Set.Icc 0 T) u u' ∧
        IsParabolicC0 (subgraphClosure G Ω) (Set.Icc 0 T) u ∧
        (∀ x ∈ Ω, ∀ t ∈ Set.Ioc 0 T,
          u' x t - laplacianOmega G Ω ω μ (fun y ↦ u y t) x ≤ f x t (u x t)) ∧
        (∀ z ∈ vertexBoundary G Ω, ∀ t ∈ Set.Ioc 0 T,
          boundaryOp bc Ω ω μ (fun y ↦ u y t) z ≤ g z t) ∧
        (∀ x ∈ Ω, u x 0 ≤ ψ x)) := rfl

@[simp, grind =]
lemma isParabolicIBVLowerSol_iff (G : SimpleGraph V) (Ω : Finset V) (ω : V → V → ℝ) (μ : V → ℝ)
    (bc : BoundaryCondition) (T : ℝ) (f : V → ℝ → ℝ → ℝ) (g : V → ℝ → ℝ) (ψ : V → ℝ)
    (u u' : V → ℝ → ℝ) :
    IsParabolicIBVLowerSol G Ω ω μ bc T f g ψ u u' ↔
      IsParabolicC1 Ω (Set.Icc 0 T) u u' ∧
        IsParabolicC0 (subgraphClosure G Ω) (Set.Icc 0 T) u ∧
        (∀ x ∈ Ω, ∀ t ∈ Set.Ioc 0 T,
          u' x t - laplacianOmega G Ω ω μ (fun y ↦ u y t) x ≤ f x t (u x t)) ∧
        (∀ z ∈ vertexBoundary G Ω, ∀ t ∈ Set.Ioc 0 T,
          boundaryOp bc Ω ω μ (fun y ↦ u y t) z ≤ g z t) ∧
        (∀ x ∈ Ω, u x 0 ≤ ψ x) := Iff.rfl

/-- A classical solution on $\bar{\Omega} \times [0, T]$ of the semilinear parabolic
initial-boundary value problem $u_t - \Delta_\Omega u = f(x, t, u)$ in $\Omega \times (0, T]$,
$\mathcal{B}[u] = g$ on $\partial\Omega \times (0, T]$, $u(\cdot, 0) = \psi$ on $\Omega$. -/
def IsParabolicIBVSol (G : SimpleGraph V) (Ω : Finset V) (ω : V → V → ℝ) (μ : V → ℝ)
    (bc : BoundaryCondition) (T : ℝ) (f : V → ℝ → ℝ → ℝ) (g : V → ℝ → ℝ) (ψ : V → ℝ)
    (u u' : V → ℝ → ℝ) : Prop :=
  IsParabolicC1 Ω (Set.Icc 0 T) u u' ∧ IsParabolicC0 (subgraphClosure G Ω) (Set.Icc 0 T) u ∧
    (∀ x ∈ Ω, ∀ t ∈ Set.Ioc 0 T,
      u' x t - laplacianOmega G Ω ω μ (fun y ↦ u y t) x = f x t (u x t)) ∧
    (∀ z ∈ vertexBoundary G Ω, ∀ t ∈ Set.Ioc 0 T,
      boundaryOp bc Ω ω μ (fun y ↦ u y t) z = g z t) ∧
    (∀ x ∈ Ω, u x 0 = ψ x)

lemma isParabolicIBVSol_def (G : SimpleGraph V) (Ω : Finset V) (ω : V → V → ℝ) (μ : V → ℝ)
    (bc : BoundaryCondition) (T : ℝ) (f : V → ℝ → ℝ → ℝ) (g : V → ℝ → ℝ) (ψ : V → ℝ)
    (u u' : V → ℝ → ℝ) :
    IsParabolicIBVSol G Ω ω μ bc T f g ψ u u' =
      (IsParabolicC1 Ω (Set.Icc 0 T) u u' ∧
        IsParabolicC0 (subgraphClosure G Ω) (Set.Icc 0 T) u ∧
        (∀ x ∈ Ω, ∀ t ∈ Set.Ioc 0 T,
          u' x t - laplacianOmega G Ω ω μ (fun y ↦ u y t) x = f x t (u x t)) ∧
        (∀ z ∈ vertexBoundary G Ω, ∀ t ∈ Set.Ioc 0 T,
          boundaryOp bc Ω ω μ (fun y ↦ u y t) z = g z t) ∧
        (∀ x ∈ Ω, u x 0 = ψ x)) := rfl

@[simp, grind =]
lemma isParabolicIBVSol_iff (G : SimpleGraph V) (Ω : Finset V) (ω : V → V → ℝ) (μ : V → ℝ)
    (bc : BoundaryCondition) (T : ℝ) (f : V → ℝ → ℝ → ℝ) (g : V → ℝ → ℝ) (ψ : V → ℝ)
    (u u' : V → ℝ → ℝ) :
    IsParabolicIBVSol G Ω ω μ bc T f g ψ u u' ↔
      IsParabolicC1 Ω (Set.Icc 0 T) u u' ∧
        IsParabolicC0 (subgraphClosure G Ω) (Set.Icc 0 T) u ∧
        (∀ x ∈ Ω, ∀ t ∈ Set.Ioc 0 T,
          u' x t - laplacianOmega G Ω ω μ (fun y ↦ u y t) x = f x t (u x t)) ∧
        (∀ z ∈ vertexBoundary G Ω, ∀ t ∈ Set.Ioc 0 T,
          boundaryOp bc Ω ω μ (fun y ↦ u y t) z = g z t) ∧
        (∀ x ∈ Ω, u x 0 = ψ x) := Iff.rfl

lemma IsParabolicIBVSol.isUpperSol {bc : BoundaryCondition} {T : ℝ} {f : V → ℝ → ℝ → ℝ}
    {g : V → ℝ → ℝ} {ψ : V → ℝ} {u u' : V → ℝ → ℝ}
    (hu : IsParabolicIBVSol G Ω ω μ bc T f g ψ u u') :
    IsParabolicIBVUpperSol G Ω ω μ bc T f g ψ u u' :=
  ⟨hu.1, hu.2.1, fun x hx t ht ↦ (hu.2.2.1 x hx t ht).ge,
    fun z hz t ht ↦ (hu.2.2.2.1 z hz t ht).ge, fun x hx ↦ (hu.2.2.2.2 x hx).ge⟩

lemma IsParabolicIBVSol.isLowerSol {bc : BoundaryCondition} {T : ℝ} {f : V → ℝ → ℝ → ℝ}
    {g : V → ℝ → ℝ} {ψ : V → ℝ} {u u' : V → ℝ → ℝ}
    (hu : IsParabolicIBVSol G Ω ω μ bc T f g ψ u u') :
    IsParabolicIBVLowerSol G Ω ω μ bc T f g ψ u u' :=
  ⟨hu.1, hu.2.1, fun x hx t ht ↦ (hu.2.2.1 x hx t ht).le,
    fun z hz t ht ↦ (hu.2.2.2.1 z hz t ht).le, fun x hx ↦ (hu.2.2.2.2 x hx).le⟩

lemma IsParabolicIBVUpperSol.mono_T {bc : BoundaryCondition} {T₁ T₂ : ℝ} (h12 : T₁ ≤ T₂)
    {f : V → ℝ → ℝ → ℝ} {g : V → ℝ → ℝ} {ψ : V → ℝ} {u u' : V → ℝ → ℝ}
    (hu : IsParabolicIBVUpperSol G Ω ω μ bc T₂ f g ψ u u') :
    IsParabolicIBVUpperSol G Ω ω μ bc T₁ f g ψ u u' :=
  ⟨hu.1.mono Finset.Subset.rfl (Set.Icc_subset_Icc_right h12),
    hu.2.1.mono Finset.Subset.rfl (Set.Icc_subset_Icc_right h12),
    fun x hx t ht ↦ hu.2.2.1 x hx t (Set.Ioc_subset_Ioc_right h12 ht),
    fun z hz t ht ↦ hu.2.2.2.1 z hz t (Set.Ioc_subset_Ioc_right h12 ht), hu.2.2.2.2⟩

lemma IsParabolicIBVLowerSol.mono_T {bc : BoundaryCondition} {T₁ T₂ : ℝ} (h12 : T₁ ≤ T₂)
    {f : V → ℝ → ℝ → ℝ} {g : V → ℝ → ℝ} {ψ : V → ℝ} {u u' : V → ℝ → ℝ}
    (hu : IsParabolicIBVLowerSol G Ω ω μ bc T₂ f g ψ u u') :
    IsParabolicIBVLowerSol G Ω ω μ bc T₁ f g ψ u u' :=
  ⟨hu.1.mono Finset.Subset.rfl (Set.Icc_subset_Icc_right h12),
    hu.2.1.mono Finset.Subset.rfl (Set.Icc_subset_Icc_right h12),
    fun x hx t ht ↦ hu.2.2.1 x hx t (Set.Ioc_subset_Ioc_right h12 ht),
    fun z hz t ht ↦ hu.2.2.2.1 z hz t (Set.Ioc_subset_Ioc_right h12 ht), hu.2.2.2.2⟩

lemma IsParabolicIBVSol.mono_T {bc : BoundaryCondition} {T₁ T₂ : ℝ} (h12 : T₁ ≤ T₂)
    {f : V → ℝ → ℝ → ℝ} {g : V → ℝ → ℝ} {ψ : V → ℝ} {u u' : V → ℝ → ℝ}
    (hu : IsParabolicIBVSol G Ω ω μ bc T₂ f g ψ u u') :
    IsParabolicIBVSol G Ω ω μ bc T₁ f g ψ u u' :=
  ⟨hu.1.mono Finset.Subset.rfl (Set.Icc_subset_Icc_right h12),
    hu.2.1.mono Finset.Subset.rfl (Set.Icc_subset_Icc_right h12),
    fun x hx t ht ↦ hu.2.2.1 x hx t (Set.Ioc_subset_Ioc_right h12 ht),
    fun z hz t ht ↦ hu.2.2.2.1 z hz t (Set.Ioc_subset_Ioc_right h12 ht), hu.2.2.2.2⟩

/-- A global upper solution on $\bar{\Omega} \times [0, \infty)$ of the semilinear parabolic
initial-boundary value problem. -/
def IsGlobalParabolicIBVUpperSol (G : SimpleGraph V) (Ω : Finset V) (ω : V → V → ℝ) (μ : V → ℝ)
    (bc : BoundaryCondition) (f : V → ℝ → ℝ → ℝ) (g : V → ℝ → ℝ) (ψ : V → ℝ)
    (u u' : V → ℝ → ℝ) : Prop :=
  IsParabolicC1 Ω (Set.Ici 0) u u' ∧ IsParabolicC0 (subgraphClosure G Ω) (Set.Ici 0) u ∧
    (∀ x ∈ Ω, ∀ t : ℝ, 0 < t →
      f x t (u x t) ≤ u' x t - laplacianOmega G Ω ω μ (fun y ↦ u y t) x) ∧
    (∀ z ∈ vertexBoundary G Ω, ∀ t : ℝ, 0 < t →
      g z t ≤ boundaryOp bc Ω ω μ (fun y ↦ u y t) z) ∧
    (∀ x ∈ Ω, ψ x ≤ u x 0)

lemma isGlobalParabolicIBVUpperSol_def (G : SimpleGraph V) (Ω : Finset V) (ω : V → V → ℝ)
    (μ : V → ℝ) (bc : BoundaryCondition) (f : V → ℝ → ℝ → ℝ) (g : V → ℝ → ℝ) (ψ : V → ℝ)
    (u u' : V → ℝ → ℝ) :
    IsGlobalParabolicIBVUpperSol G Ω ω μ bc f g ψ u u' =
      (IsParabolicC1 Ω (Set.Ici 0) u u' ∧
        IsParabolicC0 (subgraphClosure G Ω) (Set.Ici 0) u ∧
        (∀ x ∈ Ω, ∀ t : ℝ, 0 < t →
          f x t (u x t) ≤ u' x t - laplacianOmega G Ω ω μ (fun y ↦ u y t) x) ∧
        (∀ z ∈ vertexBoundary G Ω, ∀ t : ℝ, 0 < t →
          g z t ≤ boundaryOp bc Ω ω μ (fun y ↦ u y t) z) ∧
        (∀ x ∈ Ω, ψ x ≤ u x 0)) := rfl

@[simp, grind =]
lemma isGlobalParabolicIBVUpperSol_iff (G : SimpleGraph V) (Ω : Finset V) (ω : V → V → ℝ)
    (μ : V → ℝ) (bc : BoundaryCondition) (f : V → ℝ → ℝ → ℝ) (g : V → ℝ → ℝ) (ψ : V → ℝ)
    (u u' : V → ℝ → ℝ) :
    IsGlobalParabolicIBVUpperSol G Ω ω μ bc f g ψ u u' ↔
      IsParabolicC1 Ω (Set.Ici 0) u u' ∧
        IsParabolicC0 (subgraphClosure G Ω) (Set.Ici 0) u ∧
        (∀ x ∈ Ω, ∀ t : ℝ, 0 < t →
          f x t (u x t) ≤ u' x t - laplacianOmega G Ω ω μ (fun y ↦ u y t) x) ∧
        (∀ z ∈ vertexBoundary G Ω, ∀ t : ℝ, 0 < t →
          g z t ≤ boundaryOp bc Ω ω μ (fun y ↦ u y t) z) ∧
        (∀ x ∈ Ω, ψ x ≤ u x 0) := Iff.rfl

/-- A global lower solution on $\bar{\Omega} \times [0, \infty)$ of the semilinear parabolic
initial-boundary value problem. -/
def IsGlobalParabolicIBVLowerSol (G : SimpleGraph V) (Ω : Finset V) (ω : V → V → ℝ) (μ : V → ℝ)
    (bc : BoundaryCondition) (f : V → ℝ → ℝ → ℝ) (g : V → ℝ → ℝ) (ψ : V → ℝ)
    (u u' : V → ℝ → ℝ) : Prop :=
  IsParabolicC1 Ω (Set.Ici 0) u u' ∧ IsParabolicC0 (subgraphClosure G Ω) (Set.Ici 0) u ∧
    (∀ x ∈ Ω, ∀ t : ℝ, 0 < t →
      u' x t - laplacianOmega G Ω ω μ (fun y ↦ u y t) x ≤ f x t (u x t)) ∧
    (∀ z ∈ vertexBoundary G Ω, ∀ t : ℝ, 0 < t →
      boundaryOp bc Ω ω μ (fun y ↦ u y t) z ≤ g z t) ∧
    (∀ x ∈ Ω, u x 0 ≤ ψ x)

lemma isGlobalParabolicIBVLowerSol_def (G : SimpleGraph V) (Ω : Finset V) (ω : V → V → ℝ)
    (μ : V → ℝ) (bc : BoundaryCondition) (f : V → ℝ → ℝ → ℝ) (g : V → ℝ → ℝ) (ψ : V → ℝ)
    (u u' : V → ℝ → ℝ) :
    IsGlobalParabolicIBVLowerSol G Ω ω μ bc f g ψ u u' =
      (IsParabolicC1 Ω (Set.Ici 0) u u' ∧
        IsParabolicC0 (subgraphClosure G Ω) (Set.Ici 0) u ∧
        (∀ x ∈ Ω, ∀ t : ℝ, 0 < t →
          u' x t - laplacianOmega G Ω ω μ (fun y ↦ u y t) x ≤ f x t (u x t)) ∧
        (∀ z ∈ vertexBoundary G Ω, ∀ t : ℝ, 0 < t →
          boundaryOp bc Ω ω μ (fun y ↦ u y t) z ≤ g z t) ∧
        (∀ x ∈ Ω, u x 0 ≤ ψ x)) := rfl

@[simp, grind =]
lemma isGlobalParabolicIBVLowerSol_iff (G : SimpleGraph V) (Ω : Finset V) (ω : V → V → ℝ)
    (μ : V → ℝ) (bc : BoundaryCondition) (f : V → ℝ → ℝ → ℝ) (g : V → ℝ → ℝ) (ψ : V → ℝ)
    (u u' : V → ℝ → ℝ) :
    IsGlobalParabolicIBVLowerSol G Ω ω μ bc f g ψ u u' ↔
      IsParabolicC1 Ω (Set.Ici 0) u u' ∧
        IsParabolicC0 (subgraphClosure G Ω) (Set.Ici 0) u ∧
        (∀ x ∈ Ω, ∀ t : ℝ, 0 < t →
          u' x t - laplacianOmega G Ω ω μ (fun y ↦ u y t) x ≤ f x t (u x t)) ∧
        (∀ z ∈ vertexBoundary G Ω, ∀ t : ℝ, 0 < t →
          boundaryOp bc Ω ω μ (fun y ↦ u y t) z ≤ g z t) ∧
        (∀ x ∈ Ω, u x 0 ≤ ψ x) := Iff.rfl

/-- A global classical solution on $\bar{\Omega} \times [0, \infty)$ of the semilinear parabolic
initial-boundary value problem. -/
def IsGlobalParabolicIBVSol (G : SimpleGraph V) (Ω : Finset V) (ω : V → V → ℝ) (μ : V → ℝ)
    (bc : BoundaryCondition) (f : V → ℝ → ℝ → ℝ) (g : V → ℝ → ℝ) (ψ : V → ℝ)
    (u u' : V → ℝ → ℝ) : Prop :=
  IsParabolicC1 Ω (Set.Ici 0) u u' ∧ IsParabolicC0 (subgraphClosure G Ω) (Set.Ici 0) u ∧
    (∀ x ∈ Ω, ∀ t : ℝ, 0 < t →
      u' x t - laplacianOmega G Ω ω μ (fun y ↦ u y t) x = f x t (u x t)) ∧
    (∀ z ∈ vertexBoundary G Ω, ∀ t : ℝ, 0 < t →
      boundaryOp bc Ω ω μ (fun y ↦ u y t) z = g z t) ∧
    (∀ x ∈ Ω, u x 0 = ψ x)

lemma isGlobalParabolicIBVSol_def (G : SimpleGraph V) (Ω : Finset V) (ω : V → V → ℝ)
    (μ : V → ℝ) (bc : BoundaryCondition) (f : V → ℝ → ℝ → ℝ) (g : V → ℝ → ℝ) (ψ : V → ℝ)
    (u u' : V → ℝ → ℝ) :
    IsGlobalParabolicIBVSol G Ω ω μ bc f g ψ u u' =
      (IsParabolicC1 Ω (Set.Ici 0) u u' ∧
        IsParabolicC0 (subgraphClosure G Ω) (Set.Ici 0) u ∧
        (∀ x ∈ Ω, ∀ t : ℝ, 0 < t →
          u' x t - laplacianOmega G Ω ω μ (fun y ↦ u y t) x = f x t (u x t)) ∧
        (∀ z ∈ vertexBoundary G Ω, ∀ t : ℝ, 0 < t →
          boundaryOp bc Ω ω μ (fun y ↦ u y t) z = g z t) ∧
        (∀ x ∈ Ω, u x 0 = ψ x)) := rfl

@[simp, grind =]
lemma isGlobalParabolicIBVSol_iff (G : SimpleGraph V) (Ω : Finset V) (ω : V → V → ℝ)
    (μ : V → ℝ) (bc : BoundaryCondition) (f : V → ℝ → ℝ → ℝ) (g : V → ℝ → ℝ) (ψ : V → ℝ)
    (u u' : V → ℝ → ℝ) :
    IsGlobalParabolicIBVSol G Ω ω μ bc f g ψ u u' ↔
      IsParabolicC1 Ω (Set.Ici 0) u u' ∧
        IsParabolicC0 (subgraphClosure G Ω) (Set.Ici 0) u ∧
        (∀ x ∈ Ω, ∀ t : ℝ, 0 < t →
          u' x t - laplacianOmega G Ω ω μ (fun y ↦ u y t) x = f x t (u x t)) ∧
        (∀ z ∈ vertexBoundary G Ω, ∀ t : ℝ, 0 < t →
          boundaryOp bc Ω ω μ (fun y ↦ u y t) z = g z t) ∧
        (∀ x ∈ Ω, u x 0 = ψ x) := Iff.rfl

lemma IsGlobalParabolicIBVSol.isUpperSol {bc : BoundaryCondition} {f : V → ℝ → ℝ → ℝ}
    {g : V → ℝ → ℝ} {ψ : V → ℝ} {u u' : V → ℝ → ℝ}
    (hu : IsGlobalParabolicIBVSol G Ω ω μ bc f g ψ u u') :
    IsGlobalParabolicIBVUpperSol G Ω ω μ bc f g ψ u u' :=
  ⟨hu.1, hu.2.1, fun x hx t ht ↦ (hu.2.2.1 x hx t ht).ge,
    fun z hz t ht ↦ (hu.2.2.2.1 z hz t ht).ge, fun x hx ↦ (hu.2.2.2.2 x hx).ge⟩

lemma IsGlobalParabolicIBVSol.isLowerSol {bc : BoundaryCondition} {f : V → ℝ → ℝ → ℝ}
    {g : V → ℝ → ℝ} {ψ : V → ℝ} {u u' : V → ℝ → ℝ}
    (hu : IsGlobalParabolicIBVSol G Ω ω μ bc f g ψ u u') :
    IsGlobalParabolicIBVLowerSol G Ω ω μ bc f g ψ u u' :=
  ⟨hu.1, hu.2.1, fun x hx t ht ↦ (hu.2.2.1 x hx t ht).le,
    fun z hz t ht ↦ (hu.2.2.2.1 z hz t ht).le, fun x hx ↦ (hu.2.2.2.2 x hx).le⟩

lemma IsGlobalParabolicIBVUpperSol.toFinite {bc : BoundaryCondition} {f : V → ℝ → ℝ → ℝ}
    {g : V → ℝ → ℝ} {ψ : V → ℝ} {u u' : V → ℝ → ℝ}
    (hu : IsGlobalParabolicIBVUpperSol G Ω ω μ bc f g ψ u u') (T : ℝ) :
    IsParabolicIBVUpperSol G Ω ω μ bc T f g ψ u u' :=
  ⟨hu.1.mono Finset.Subset.rfl Set.Icc_subset_Ici_self,
    hu.2.1.mono Finset.Subset.rfl Set.Icc_subset_Ici_self,
    fun x hx t ht ↦ hu.2.2.1 x hx t ht.1,
    fun z hz t ht ↦ hu.2.2.2.1 z hz t ht.1, hu.2.2.2.2⟩

lemma IsGlobalParabolicIBVLowerSol.toFinite {bc : BoundaryCondition} {f : V → ℝ → ℝ → ℝ}
    {g : V → ℝ → ℝ} {ψ : V → ℝ} {u u' : V → ℝ → ℝ}
    (hu : IsGlobalParabolicIBVLowerSol G Ω ω μ bc f g ψ u u') (T : ℝ) :
    IsParabolicIBVLowerSol G Ω ω μ bc T f g ψ u u' :=
  ⟨hu.1.mono Finset.Subset.rfl Set.Icc_subset_Ici_self,
    hu.2.1.mono Finset.Subset.rfl Set.Icc_subset_Ici_self,
    fun x hx t ht ↦ hu.2.2.1 x hx t ht.1,
    fun z hz t ht ↦ hu.2.2.2.1 z hz t ht.1, hu.2.2.2.2⟩

lemma IsGlobalParabolicIBVSol.toFinite {bc : BoundaryCondition} {f : V → ℝ → ℝ → ℝ}
    {g : V → ℝ → ℝ} {ψ : V → ℝ} {u u' : V → ℝ → ℝ}
    (hu : IsGlobalParabolicIBVSol G Ω ω μ bc f g ψ u u') (T : ℝ) :
    IsParabolicIBVSol G Ω ω μ bc T f g ψ u u' :=
  ⟨hu.1.mono Finset.Subset.rfl Set.Icc_subset_Ici_self,
    hu.2.1.mono Finset.Subset.rfl Set.Icc_subset_Ici_self,
    fun x hx t ht ↦ hu.2.2.1 x hx t ht.1,
    fun z hz t ht ↦ hu.2.2.2.1 z hz t ht.1, hu.2.2.2.2⟩

end ParabolicIBVDefs

/-! ### Compactness Bounds Helper -/

section BoundsHelper

variable {V : Type*}

/-- Any two space-time continuous functions on a finite vertex set $S \times [0, T]$ take values
in a common compact interval $[\sigma, \omega_{\mathrm{hi}}]$. -/
theorem exists_parabolic_bounds {S : Finset V} {T : ℝ} {u v : V → ℝ → ℝ}
    (hu : IsParabolicC0 S (Set.Icc 0 T) u) (hv : IsParabolicC0 S (Set.Icc 0 T) v) :
    ∃ σ ω_hi : ℝ,
      (∀ x ∈ S, ∀ t ∈ Set.Icc 0 T, u x t ∈ Set.Icc σ ω_hi) ∧
      (∀ x ∈ S, ∀ t ∈ Set.Icc 0 T, v x t ∈ Set.Icc σ ω_hi) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨0, 0, fun _ hx ↦ (Finset.notMem_empty _ hx).elim,
      fun _ hx ↦ (Finset.notMem_empty _ hx).elim⟩
  | @insert a S _ ih =>
    obtain ⟨σ₀, ω₀, hu₀, hv₀⟩ := ih (hu.mono (Finset.subset_insert a S) Set.Subset.rfl)
      (hv.mono (Finset.subset_insert a S) Set.Subset.rfl)
    obtain ⟨a_lo, ha_lo⟩ := isCompact_Icc.bddBelow_image (hu a (Finset.mem_insert_self a S))
    obtain ⟨a_hi, ha_hi⟩ := isCompact_Icc.bddAbove_image (hu a (Finset.mem_insert_self a S))
    obtain ⟨b_lo, hb_lo⟩ := isCompact_Icc.bddBelow_image (hv a (Finset.mem_insert_self a S))
    obtain ⟨b_hi, hb_hi⟩ := isCompact_Icc.bddAbove_image (hv a (Finset.mem_insert_self a S))
    refine ⟨min σ₀ (min a_lo b_lo), max ω₀ (max a_hi b_hi), fun x hx t ht ↦ ?_,
      fun x hx t ht ↦ ?_⟩
    · rcases Finset.mem_insert.mp hx with rfl | hxS
      · exact ⟨(min_le_right _ _).trans ((min_le_left _ _).trans (ha_lo ⟨t, ht, rfl⟩)),
          (ha_hi ⟨t, ht, rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _))⟩
      · exact ⟨(min_le_left _ _).trans (hu₀ x hxS t ht).1,
          (hu₀ x hxS t ht).2.trans (le_max_left _ _)⟩
    · rcases Finset.mem_insert.mp hx with rfl | hxS
      · exact ⟨(min_le_right _ _).trans ((min_le_right _ _).trans (hb_lo ⟨t, ht, rfl⟩)),
          (hb_hi ⟨t, ht, rfl⟩).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
      · exact ⟨(min_le_left _ _).trans (hv₀ x hxS t ht).1,
          (hv₀ x hxS t ht).2.trans (le_max_left _ _)⟩

private lemma isParabolicL1_of_C0_Icc {S : Finset V} {T : ℝ} (hT : 0 ≤ T) {h : V → ℝ → ℝ}
    (hh : IsParabolicC0 S (Set.Icc 0 T) h) : IsParabolicL1 S 0 T h := fun x hx ↦
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hT).mp
    ((Set.uIcc_of_le hT ▸ hh x hx).intervalIntegrable)

private lemma continuousOn_of_lipschitz_Icc {T C : ℝ} (hC : 0 ≤ C) {φ : ℝ → ℝ}
    (hlip : ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T, |φ t₂ - φ t₁| ≤ C * |t₂ - t₁|) :
    ContinuousOn φ (Set.Icc 0 T) := by
  rw [Metric.continuousOn_iff]
  intro t ht ε hε
  refine ⟨ε / (C + 1), div_pos hε (by linarith), fun s hs hst ↦ ?_⟩
  rw [Real.dist_eq] at hst ⊢
  calc |φ s - φ t| ≤ C * |s - t| := hlip t ht s hs
    _ ≤ (C + 1) * |s - t| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hst (by linarith)
    _ = ε := mul_div_cancel₀ ε (by linarith)

private lemma tendsto_sum {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun k ↦ ∑ i ∈ s, f i k) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert_self x s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {I : Set ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) I) : ContinuousOn (fun t ↦ ∑ i ∈ s, f i t) I := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert_self x s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

end BoundsHelper

/-! ### Ordering, Monotone Iteration, and Global Gluing -/

section ParabolicIBVMonotone

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {Ω : Finset V}
  {ω : V → V → ℝ} {μ : V → ℝ}

private lemma boundaryOp_congr {bc : BoundaryCondition} {u v : V → ℝ} {z : V}
    (hz : z ∈ vertexBoundary G Ω) (huv : ∀ y ∈ subgraphClosure G Ω, u y = v y) :
    boundaryOp bc Ω ω μ u z = boundaryOp bc Ω ω μ v z := by
  cases bc
  · exact huv z (vertexBoundary_subset_subgraphClosure G Ω hz)
  · simp only [boundaryOp_neumann, normalDeriv_def]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    rw [huv z (vertexBoundary_subset_subgraphClosure G Ω hz),
      huv y (subset_subgraphClosure G Ω hy)]

/-- Ordering of upper and lower solutions for the parabolic initial-boundary value problem:
if $f$ is Lipschitz in $u$ on $[\sigma, \omega_{\mathrm{hi}}]$ containing the values of
$\underline{u}$ and $\bar{u}$ on $\Omega \times [0, T]$, then $\underline{u} \le \bar{u}$ on
$\bar{\Omega} \times [0, T]$; if moreover $\underline{u}(\cdot, 0) \not\equiv \bar{u}(\cdot, 0)$
on $\Omega$, then $\underline{u} < \bar{u}$ strictly on $\Omega \times (0, T]$ (and on
$\bar{\Omega} \times (0, T]$ under Neumann boundary conditions). -/
theorem parabolic_ibv_ordering
    (hG : IsWeightedGraph G ω μ) (hΩ : IsSubgraphDomain G Ω)
    {T : ℝ} (hT : 0 < T) {bc : BoundaryCondition}
    {f : V → ℝ → ℝ → ℝ} {g : V → ℝ → ℝ} {ψ : V → ℝ}
    {u_up u_up' u_low u_low' : V → ℝ → ℝ}
    (hup : IsParabolicIBVUpperSol G Ω ω μ bc T f g ψ u_up u_up')
    (hlow : IsParabolicIBVLowerSol G Ω ω μ bc T f g ψ u_low u_low')
    {σ ω_hi : ℝ}
    (hbnd_up : ∀ x ∈ Ω, ∀ t ∈ Set.Icc 0 T, u_up x t ∈ Set.Icc σ ω_hi)
    (hbnd_low : ∀ x ∈ Ω, ∀ t ∈ Set.Icc 0 T, u_low x t ∈ Set.Icc σ ω_hi)
    (hlip : ∃ M : ℝ, 0 < M ∧ ∀ x ∈ Ω, ∀ t ∈ Set.Ioc 0 T,
      ∀ r₁ ∈ Set.Icc σ ω_hi, ∀ r₂ ∈ Set.Icc σ ω_hi, |f x t r₁ - f x t r₂| ≤ M * |r₁ - r₂|) :
    (∀ x ∈ subgraphClosure G Ω, ∀ t ∈ Set.Icc 0 T, u_low x t ≤ u_up x t) ∧
      ((∃ x ∈ Ω, u_up x 0 ≠ u_low x 0) →
        (∀ x ∈ Ω, ∀ t ∈ Set.Ioc 0 T, u_low x t < u_up x t) ∧
        (bc = .neumann →
          ∀ x ∈ subgraphClosure G Ω, ∀ t ∈ Set.Ioc 0 T, u_low x t < u_up x t)) := by
  classical
  obtain ⟨M, hM, hMlip⟩ := hlip
  let w : V → ℝ → ℝ := u_up - u_low
  let w' : V → ℝ → ℝ := u_up' - u_low'
  let c_hat : V → ℝ → ℝ := fun x t ↦ if u_low x t ≤ u_up x t then M else -M
  have hw1 : IsParabolicC1 Ω (Set.Ioc 0 T) w w' :=
    (hup.1.sub hlow.1).mono Finset.Subset.rfl Set.Ioc_subset_Icc_self
  have hw0 : IsParabolicC0 (subgraphClosure G Ω) (Set.Icc 0 T) w := hup.2.1.sub hlow.2.1
  have hwpde : ∀ x ∈ Ω, ∀ t ∈ Set.Ioc 0 T,
      w' x t - laplacianOmega G Ω ω μ (fun y ↦ w y t) x + c_hat x t * w x t ≥ 0 := by
    intro x hx t ht
    have htIcc : t ∈ Set.Icc 0 T := Set.Ioc_subset_Icc_self ht
    have hdiff_lap : laplacianOmega G Ω ω μ (fun y ↦ w y t) x =
        laplacianOmega G Ω ω μ (fun y ↦ u_up y t) x -
          laplacianOmega G Ω ω μ (fun y ↦ u_low y t) x :=
      laplacianOmega_sub (fun y ↦ u_up y t) (fun y ↦ u_low y t) x
    have hlip_pt : |f x t (u_up x t) - f x t (u_low x t)| ≤ M * |u_up x t - u_low x t| :=
      hMlip x hx t ht (u_up x t) (hbnd_up x hx t htIcc) (u_low x t) (hbnd_low x hx t htIcc)
    have hcw : c_hat x t * w x t = M * |u_up x t - u_low x t| := by
      dsimp only [c_hat, w, Pi.sub_apply]
      split_ifs with hle
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      · rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge hle))]; ring
    have hup_p := hup.2.2.1 x hx t ht
    have hlow_p := hlow.2.2.1 x hx t ht
    have hneg_le : -(f x t (u_up x t) - f x t (u_low x t)) ≤ M * |u_up x t - u_low x t| :=
      (neg_le_abs _).trans hlip_pt
    change 0 ≤ (u_up' x t - u_low' x t) - laplacianOmega G Ω ω μ (fun y ↦ w y t) x +
      c_hat x t * w x t
    rw [hdiff_lap, hcw]
    linarith
  have hwbdry : ∀ z ∈ vertexBoundary G Ω, ∀ t ∈ Set.Ioc 0 T,
      0 ≤ boundaryOp bc Ω ω μ (fun y ↦ w y t) z := fun z hz t ht ↦ by
    have hsub : boundaryOp bc Ω ω μ (fun y ↦ w y t) z =
        boundaryOp bc Ω ω μ (fun y ↦ u_up y t) z - boundaryOp bc Ω ω μ (fun y ↦ u_low y t) z :=
      boundaryOp_sub bc (fun y ↦ u_up y t) (fun y ↦ u_low y t) z
    rw [hsub]
    linarith [hup.2.2.2.1 z hz t ht, hlow.2.2.2.1 z hz t ht]
  have hwinit : ∀ x ∈ Ω, 0 ≤ w x 0 := fun x hx ↦
    sub_nonneg.mpr ((hlow.2.2.2.2 x hx).trans (hup.2.2.2.2 x hx))
  have hc_abs : ∀ x ∈ Ω, ∀ t ∈ Set.Ioc 0 T, |c_hat x t| ≤ M := fun x _ t _ ↦ by
    dsimp only [c_hat]; split_ifs <;> simp [abs_of_pos hM]
  have hw_nonneg : ∀ x ∈ subgraphClosure G Ω, ∀ t ∈ Set.Icc 0 T, 0 ≤ w x t :=
    parabolic_ibv_weak_max_principle_boundary_Ioc hG hΩ hT (bc := bc) (k := fun x t ↦ -c_hat x t)
      hw1 hw0 (fun x hx t ht ↦ by linarith [hwpde x hx t ht]) hwinit hwbdry
      ⟨M, fun x hx t ht ↦ by linarith [(abs_le.mp (hc_abs x hx t ht)).1]⟩
  refine ⟨fun x hx t ht ↦ sub_nonneg.mp (hw_nonneg x hx t ht), fun ⟨x₀, hx₀, hne⟩ ↦ ?_⟩
  have hpos0 : ∃ x ∈ Ω, 0 < w x 0 :=
    ⟨x₀, hx₀, lt_of_le_of_ne (hwinit x₀ hx₀) (Ne.symm (sub_ne_zero.mpr hne))⟩
  obtain ⟨hstr_Ω, hstr_N⟩ := parabolic_ibv_strong_max_principle hG hΩ hT (bc := bc) hw1 hw0 hwpde
    hwbdry hwinit hpos0 ⟨M, hc_abs⟩
  exact ⟨fun x hx t ht ↦ sub_pos.mp (hstr_Ω x hx t ht),
    fun hbc x hx t ht ↦ sub_pos.mp (hstr_N hbc x hx t ht)⟩

/-- Monotone iterative method for the semilinear parabolic initial-boundary value problem on
$\bar{\Omega} \times [0, T]$: given an upper solution $\bar{u}$, a lower solution $\underline{u}$,
continuous boundary data $g$, and a source term $f(x, \cdot, \cdot)$ that is continuous and
Lipschitz in $u$ on $[0, T] \times [\underline{\eta}, \bar{\eta}]$ containing the ranges of
$\underline{u}$ and $\bar{u}$ on $\bar{\Omega} \times [0, T]$, there exists a unique classical
solution $u \in C^1(\Omega \times [0, T]) \cap C^0(\bar{\Omega} \times [0, T])$ satisfying
$\underline{u} \le u \le \bar{u}$ on $\bar{\Omega} \times [0, T]$. -/
theorem parabolic_ibv_monotone_method
    (hG : IsWeightedGraph G ω μ) (hΩ : IsSubgraphDomain G Ω)
    {T : ℝ} (hT : 0 < T) {bc : BoundaryCondition}
    {f : V → ℝ → ℝ → ℝ} {g : V → ℝ → ℝ} {ψ : V → ℝ}
    {u_up u_up' u_low u_low' : V → ℝ → ℝ}
    (hup : IsParabolicIBVUpperSol G Ω ω μ bc T f g ψ u_up u_up')
    (hlow : IsParabolicIBVLowerSol G Ω ω μ bc T f g ψ u_low u_low')
    (hg : IsParabolicC0 (vertexBoundary G Ω) (Set.Icc 0 T) g)
    {η_low η_up : ℝ}
    (hbnd_up : ∀ x ∈ subgraphClosure G Ω, ∀ t ∈ Set.Icc 0 T, u_up x t ∈ Set.Icc η_low η_up)
    (hbnd_low : ∀ x ∈ subgraphClosure G Ω, ∀ t ∈ Set.Icc 0 T, u_low x t ∈ Set.Icc η_low η_up)
    (hf_cont : ∀ x ∈ Ω, ContinuousOn (fun p : ℝ × ℝ ↦ f x p.1 p.2)
      (Set.Icc 0 T ×ˢ Set.Icc η_low η_up))
    (hf_lip : ∃ M : ℝ, 0 < M ∧ ∀ x ∈ Ω, ∀ t ∈ Set.Ioc 0 T,
      ∀ r₁ ∈ Set.Icc η_low η_up, ∀ r₂ ∈ Set.Icc η_low η_up,
        |f x t r₁ - f x t r₂| ≤ M * |r₁ - r₂|) :
    ∃ u u' : V → ℝ → ℝ,
      IsParabolicIBVSol G Ω ω μ bc T f g ψ u u' ∧
      (∀ x ∈ subgraphClosure G Ω, ∀ t ∈ Set.Icc 0 T, u_low x t ≤ u x t ∧ u x t ≤ u_up x t) ∧
      ∀ v v' : V → ℝ → ℝ, IsParabolicIBVSol G Ω ω μ bc T f g ψ v v' →
        (∀ x ∈ subgraphClosure G Ω, ∀ t ∈ Set.Icc 0 T, u_low x t ≤ v x t ∧ v x t ≤ u_up x t) →
        ∀ x ∈ subgraphClosure G Ω, ∀ t ∈ Set.Icc 0 T, v x t = u x t := by
  obtain ⟨M, hM, hMlip⟩ := hf_lip
  have hord : ∀ x ∈ subgraphClosure G Ω, ∀ t ∈ Set.Icc 0 T, u_low x t ≤ u_up x t :=
    (parabolic_ibv_ordering hG hΩ hT hup hlow
      (fun x hx t ht ↦ hbnd_up x (subset_subgraphClosure G Ω hx) t ht)
      (fun x hx t ht ↦ hbnd_low x (subset_subgraphClosure G Ω hx) t ht) ⟨M, hM, hMlip⟩).1
  have hmono_f : ∀ x ∈ Ω, ∀ t ∈ Set.Ioc 0 T, ∀ r₁ ∈ Set.Icc η_low η_up, ∀ r₂ ∈ Set.Icc η_low η_up,
      r₁ ≤ r₂ → f x t r₁ + M * r₁ ≤ f x t r₂ + M * r₂ := by
    intro x hx t ht r₁ hr₁ r₂ hr₂ h12
    have hlip_r := hMlip x hx t ht r₁ hr₁ r₂ hr₂
    rw [abs_of_nonpos (sub_nonpos.mpr h12)] at hlip_r
    linarith [(abs_le.mp hlip_r).2]
  let forcing : (V → ℝ → ℝ) → V → ℝ → ℝ := fun v x t ↦ f x t (v x t) + M * v x t
  let stepSol : (V → ℝ → ℝ) → V → ℝ → ℝ :=
    fun v ↦ linearParabolicIBVSol G Ω ω μ bc M ψ g (forcing v)
  let stepDeriv : (V → ℝ → ℝ) → V → ℝ → ℝ :=
    fun v ↦ linearParabolicIBVSolDeriv G Ω ω μ bc M ψ g (forcing v)
  have hgL1 : IsParabolicL1 (vertexBoundary G Ω) 0 T g := isParabolicL1_of_C0_Icc hT.le hg
  have hstep_reg : ∀ {v : V → ℝ → ℝ}, IsParabolicC0 (subgraphClosure G Ω) (Set.Icc 0 T) v →
      (∀ x ∈ subgraphClosure G Ω, ∀ t ∈ Set.Icc 0 T, u_low x t ≤ v x t ∧ v x t ≤ u_up x t) →
      IsParabolicC1 Ω (Set.Icc 0 T) (stepSol v) (stepDeriv v) ∧
        IsParabolicC0 (subgraphClosure G Ω) (Set.Icc 0 T) (stepSol v) := by
    intro v hvC0 hv_bnd
    have hforcingC0 : IsParabolicC0 Ω (Set.Icc 0 T) (forcing v) := fun x hx ↦ by
      have hvx : ContinuousOn (v x) (Set.Icc 0 T) := hvC0 x (subset_subgraphClosure G Ω hx)
      have hmaps : Set.MapsTo (fun t ↦ (t, v x t)) (Set.Icc 0 T)
          (Set.Icc 0 T ×ˢ Set.Icc η_low η_up) := fun t ht ↦
        ⟨ht, (hbnd_low x (subset_subgraphClosure G Ω hx) t ht).1.trans
            (hv_bnd x (subset_subgraphClosure G Ω hx) t ht).1,
          (hv_bnd x (subset_subgraphClosure G Ω hx) t ht).2.trans
            (hbnd_up x (subset_subgraphClosure G Ω hx) t ht).2⟩
      exact ((hf_cont x hx).comp (continuousOn_id.prodMk hvx) hmaps).add
        (continuousOn_const.mul hvx)
    exact ⟨linearParabolicIBVSol_isParabolicC1_Icc hT bc M ψ hg hforcingC0,
      linearParabolicIBVSol_isParabolicC0_closure hT.le Set.Subset.rfl bc M ψ hg hgL1
        (isParabolicL1_of_C0_Icc hT.le hforcingC0)⟩
  have hstep_le_up : ∀ x ∈ subgraphClosure G Ω, ∀ t ∈ Set.Icc 0 T,
      stepSol u_up x t ≤ u_up x t := by
    obtain ⟨hC1, hC0⟩ := hstep_reg hup.2.1 (fun x hx t ht ↦ ⟨hord x hx t ht, le_rfl⟩)
    exact parabolic_ibv_weak_max_principle_boundary_Ioc_le hG hΩ hT (bc := bc) (k := fun _ _ ↦ -M)
      (hC1.mono Finset.Subset.rfl Set.Ioc_subset_Icc_self)
      (hup.1.mono Finset.Subset.rfl Set.Ioc_subset_Icc_self) hC0 hup.2.1
      (fun x hx t ht ↦ by
        have hpde := linearParabolicIBVSol_pde hG hΩ bc M ψ g (forcing u_up) hx t
        have hup_p := hup.2.2.1 x hx t ht
        dsimp only [stepSol, stepDeriv, forcing] at hpde ⊢
        linarith)
      (fun x hx ↦ by
        dsimp only [stepSol]
        rw [linearParabolicIBVSol_initial hG hΩ bc M ψ g (forcing u_up) hx]
        exact hup.2.2.2.2 x hx)
      (fun z hz t ht ↦ by
        dsimp only [stepSol]
        rw [linearParabolicIBVSol_boundary hG bc M ψ g (forcing u_up) hz t]
        exact hup.2.2.2.1 z hz t ht)
      ⟨-M, fun _ _ _ _ ↦ le_rfl⟩
  have hlow_le_step : ∀ {v : V → ℝ → ℝ}, IsParabolicC0 (subgraphClosure G Ω) (Set.Icc 0 T) v →
      (∀ x ∈ subgraphClosure G Ω, ∀ t ∈ Set.Icc 0 T, u_low x t ≤ v x t ∧ v x t ≤ u_up x t) →
      ∀ x ∈ subgraphClosure G Ω, ∀ t ∈ Set.Icc 0 T, u_low x t ≤ stepSol v x t := by
    intro v hvC0 hv_bnd
    obtain ⟨hC1, hC0⟩ := hstep_reg hvC0 hv_bnd
    exact parabolic_ibv_weak_max_principle_boundary_Ioc_le hG hΩ hT (bc := bc) (k := fun _ _ ↦ -M)
      (hlow.1.mono Finset.Subset.rfl Set.Ioc_subset_Icc_self)
      (hC1.mono Finset.Subset.rfl Set.Ioc_subset_Icc_self) hlow.2.1 hC0
      (fun x hx t ht ↦ by
        have hxcl := subset_subgraphClosure G Ω hx
        have htIcc := Set.Ioc_subset_Icc_self ht
        have hpde := linearParabolicIBVSol_pde hG hΩ bc M ψ g (forcing v) hx t
        have hlow_p := hlow.2.2.1 x hx t ht
        have hv_mem : v x t ∈ Set.Icc η_low η_up :=
          ⟨(hbnd_low x hxcl t htIcc).1.trans (hv_bnd x hxcl t htIcc).1,
            (hv_bnd x hxcl t htIcc).2.trans (hbnd_up x hxcl t htIcc).2⟩
        have hf_le := hmono_f x hx t ht (u_low x t) (hbnd_low x hxcl t htIcc) (v x t) hv_mem
          (hv_bnd x hxcl t htIcc).1
        dsimp only [stepSol, stepDeriv, forcing] at hpde ⊢
        linarith)
      (fun x hx ↦ by
        dsimp only [stepSol]
        rw [linearParabolicIBVSol_initial hG hΩ bc M ψ g (forcing v) hx]
        exact hlow.2.2.2.2 x hx)
      (fun z hz t ht ↦ by
        dsimp only [stepSol]
        rw [linearParabolicIBVSol_boundary hG bc M ψ g (forcing v) hz t]
        exact hlow.2.2.2.1 z hz t ht)
      ⟨-M, fun _ _ _ _ ↦ le_rfl⟩
  have hstep_mono : ∀ {v₁ v₂ : V → ℝ → ℝ},
      IsParabolicC0 (subgraphClosure G Ω) (Set.Icc 0 T) v₁ →
      IsParabolicC0 (subgraphClosure G Ω) (Set.Icc 0 T) v₂ →
      (∀ x ∈ subgraphClosure G Ω, ∀ t ∈ Set.Icc 0 T, u_low x t ≤ v₁ x t ∧ v₁ x t ≤ u_up x t) →
      (∀ x ∈ subgraphClosure G Ω, ∀ t ∈ Set.Icc 0 T, u_low x t ≤ v₂ x t ∧ v₂ x t ≤ u_up x t) →
      (∀ x ∈ subgraphClosure G Ω, ∀ t ∈ Set.Icc 0 T, v₁ x t ≤ v₂ x t) →
      ∀ x ∈ subgraphClosure G Ω, ∀ t ∈ Set.Icc 0 T, stepSol v₁ x t ≤ stepSol v₂ x t := by
    intro v₁ v₂ hv₁C0 hv₂C0 hv₁_bnd hv₂_bnd h12
    obtain ⟨hC1₁, hC0₁⟩ := hstep_reg hv₁C0 hv₁_bnd
    obtain ⟨hC1₂, hC0₂⟩ := hstep_reg hv₂C0 hv₂_bnd
    exact parabolic_ibv_weak_max_principle_boundary_Ioc_le hG hΩ hT (bc := bc) (k := fun _ _ ↦ -M)
      (hC1₁.mono Finset.Subset.rfl Set.Ioc_subset_Icc_self)
      (hC1₂.mono Finset.Subset.rfl Set.Ioc_subset_Icc_self) hC0₁ hC0₂
      (fun x hx t ht ↦ by
        have hxcl := subset_subgraphClosure G Ω hx
        have htIcc := Set.Ioc_subset_Icc_self ht
        have hpde₁ := linearParabolicIBVSol_pde hG hΩ bc M ψ g (forcing v₁) hx t
        have hpde₂ := linearParabolicIBVSol_pde hG hΩ bc M ψ g (forcing v₂) hx t
        have hv₁_mem : v₁ x t ∈ Set.Icc η_low η_up :=
          ⟨(hbnd_low x hxcl t htIcc).1.trans (hv₁_bnd x hxcl t htIcc).1,
            (hv₁_bnd x hxcl t htIcc).2.trans (hbnd_up x hxcl t htIcc).2⟩
        have hv₂_mem : v₂ x t ∈ Set.Icc η_low η_up :=
          ⟨(hbnd_low x hxcl t htIcc).1.trans (hv₂_bnd x hxcl t htIcc).1,
            (hv₂_bnd x hxcl t htIcc).2.trans (hbnd_up x hxcl t htIcc).2⟩
        have hf_le := hmono_f x hx t ht (v₁ x t) hv₁_mem (v₂ x t) hv₂_mem (h12 x hxcl t htIcc)
        dsimp only [stepSol, stepDeriv, forcing] at hpde₁ hpde₂ ⊢
        linarith)
      (fun x hx ↦ by
        dsimp only [stepSol]
        rw [linearParabolicIBVSol_initial hG hΩ bc M ψ g (forcing v₁) hx,
          linearParabolicIBVSol_initial hG hΩ bc M ψ g (forcing v₂) hx])
      (fun z hz t _ ↦ by
        dsimp only [stepSol]
        rw [linearParabolicIBVSol_boundary hG bc M ψ g (forcing v₁) hz t,
          linearParabolicIBVSol_boundary hG bc M ψ g (forcing v₂) hz t])
      ⟨-M, fun _ _ _ _ ↦ le_rfl⟩
  let uSeq : ℕ → V → ℝ → ℝ := Nat.rec u_up fun _ v ↦ stepSol v
  let uSeq' : ℕ → V → ℝ → ℝ
    | 0 => u_up'
    | k + 1 => stepDeriv (uSeq k)
  have hseq : ∀ k : ℕ,
      IsParabolicC1 Ω (Set.Icc 0 T) (uSeq k) (uSeq' k) ∧
      IsParabolicC0 (subgraphClosure G Ω) (Set.Icc 0 T) (uSeq k) ∧
      (∀ x ∈ subgraphClosure G Ω, ∀ t ∈ Set.Icc 0 T, u_low x t ≤ uSeq k x t) ∧
      (∀ x ∈ subgraphClosure G Ω, ∀ t ∈ Set.Icc 0 T, uSeq (k + 1) x t ≤ uSeq k x t) ∧
      (∀ x ∈ subgraphClosure G Ω, ∀ t ∈ Set.Icc 0 T, uSeq k x t ≤ u_up x t) := by
    intro k
    induction k with
    | zero => exact ⟨hup.1, hup.2.1, hord, hstep_le_up, fun _ _ _ _ ↦ le_rfl⟩
    | succ k ih =>
      obtain ⟨_, hC0k, hlow_k, hdec_k, hup_k⟩ := ih
      have hbnd_k : ∀ x ∈ subgraphClosure G Ω, ∀ t ∈ Set.Icc 0 T,
          u_low x t ≤ uSeq k x t ∧ uSeq k x t ≤ u_up x t :=
        fun x hx t ht ↦ ⟨hlow_k x hx t ht, hup_k x hx t ht⟩
      obtain ⟨hC1_next, hC0_next⟩ := hstep_reg hC0k hbnd_k
      have hlow_next : ∀ x ∈ subgraphClosure G Ω, ∀ t ∈ Set.Icc 0 T,
          u_low x t ≤ uSeq (k + 1) x t :=
        hlow_le_step hC0k hbnd_k
      have hup_next : ∀ x ∈ subgraphClosure G Ω, ∀ t ∈ Set.Icc 0 T,
          uSeq (k + 1) x t ≤ u_up x t :=
        fun x hx t ht ↦ (hdec_k x hx t ht).trans (hup_k x hx t ht)
      have hdec_next : ∀ x ∈ subgraphClosure G Ω, ∀ t ∈ Set.Icc 0 T,
          uSeq (k + 2) x t ≤ uSeq (k + 1) x t :=
        hstep_mono hC0_next hC0k (fun x hx t ht ↦ ⟨hlow_next x hx t ht, hup_next x hx t ht⟩)
          hbnd_k hdec_k
      exact ⟨hC1_next, hC0_next, hlow_next, hdec_next, hup_next⟩
  let u : V → ℝ → ℝ := fun x t ↦ ⨅ k : ℕ, uSeq k x t
  have hu_tendsto : ∀ x ∈ subgraphClosure G Ω, ∀ t ∈ Set.Icc 0 T,
      Tendsto (fun k ↦ uSeq k x t) atTop (𝓝 (u x t)) := fun x hx t ht ↦
    tendsto_atTop_ciInf (antitone_nat_of_succ_le fun k ↦ (hseq k).2.2.2.1 x hx t ht)
      ⟨u_low x t, by rintro _ ⟨k, rfl⟩; exact (hseq k).2.2.1 x hx t ht⟩
  have hu_bnd : ∀ x ∈ subgraphClosure G Ω, ∀ t ∈ Set.Icc 0 T,
      u_low x t ≤ u x t ∧ u x t ≤ u_up x t := fun x hx t ht ↦
    ⟨ge_of_tendsto (hu_tendsto x hx t ht)
        (Eventually.of_forall fun k ↦ (hseq k).2.2.1 x hx t ht),
      le_of_tendsto (hu_tendsto x hx t ht)
        (Eventually.of_forall fun k ↦ (hseq k).2.2.2.2 x hx t ht)⟩
  have hu_mem : ∀ x ∈ subgraphClosure G Ω, ∀ t ∈ Set.Icc 0 T, u x t ∈ Set.Icc η_low η_up :=
    fun x hx t ht ↦ ⟨(hbnd_low x hx t ht).1.trans (hu_bnd x hx t ht).1,
      (hu_bnd x hx t ht).2.trans (hbnd_up x hx t ht).2⟩
  have hseq_mem : ∀ k, ∀ x ∈ subgraphClosure G Ω, ∀ t ∈ Set.Icc 0 T,
      uSeq k x t ∈ Set.Icc η_low η_up := fun k x hx t ht ↦
    ⟨(hbnd_low x hx t ht).1.trans ((hseq k).2.2.1 x hx t ht),
      ((hseq k).2.2.2.2 x hx t ht).trans (hbnd_up x hx t ht).2⟩
  have hu_init : ∀ x ∈ Ω, u x 0 = ψ x := fun x hx ↦ by
    have h1 := (hu_tendsto x (subset_subgraphClosure G Ω hx) 0 ⟨le_rfl, hT.le⟩).comp
      (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun k : ℕ ↦ uSeq (k + 1) x 0) atTop (𝓝 (ψ x)) := by
      simp_rw [show ∀ k : ℕ, uSeq (k + 1) x 0 = ψ x from
        fun k ↦ linearParabolicIBVSol_initial hG hΩ bc M ψ g (forcing (uSeq k)) hx]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique h1 h2
  have hu_bdry : ∀ z ∈ vertexBoundary G Ω, ∀ t ∈ Set.Icc 0 T,
      boundaryOp bc Ω ω μ (fun y ↦ u y t) z = g z t := fun z hz t ht ↦ by
    have hconst : Tendsto (fun k : ℕ ↦ boundaryOp bc Ω ω μ (fun y ↦ uSeq (k + 1) y t) z)
        atTop (𝓝 (g z t)) := by
      simp_rw [show ∀ k : ℕ, boundaryOp bc Ω ω μ (fun y ↦ uSeq (k + 1) y t) z = g z t from
        fun k ↦ linearParabolicIBVSol_boundary hG bc M ψ g (forcing (uSeq k)) hz t]
      exact tendsto_const_nhds
    have hlim : Tendsto (fun k : ℕ ↦ boundaryOp bc Ω ω μ (fun y ↦ uSeq (k + 1) y t) z)
        atTop (𝓝 (boundaryOp bc Ω ω μ (fun y ↦ u y t) z)) := by
      cases bc
      · exact (hu_tendsto z (vertexBoundary_subset_subgraphClosure G Ω hz) t ht).comp
          (tendsto_add_atTop_nat 1)
      · simp only [boundaryOp_neumann, normalDeriv_def]
        exact tendsto_sum Ω fun y hy ↦
          (((hu_tendsto z (vertexBoundary_subset_subgraphClosure G Ω hz) t ht).comp
              (tendsto_add_atTop_nat 1)).sub
            ((hu_tendsto y (subset_subgraphClosure G Ω hy) t ht).comp
              (tendsto_add_atTop_nat 1))).mul_const _
    exact tendsto_nhds_unique hlim hconst
  let u' : V → ℝ → ℝ := fun x t ↦ laplacianOmega G Ω ω μ (fun y ↦ u y t) x + f x t (u x t)
  have hu_int_and_C0 : ∀ x ∈ Ω,
      (∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T, t₁ ≤ t₂ →
        u x t₂ - u x t₁ = ∫ s in t₁..t₂, u' x s) ∧
      ContinuousOn (u x) (Set.Icc 0 T) := by
    intro x hx
    have hxcl := subset_subgraphClosure G Ω hx
    let F_seq : ℕ → ℝ → ℝ := fun k s ↦
      laplacianOmega G Ω ω μ (fun y ↦ uSeq (k + 1) y s) x - M * uSeq (k + 1) x s +
        f x s (uSeq k x s) + M * uSeq k x s
    have hF_eq : ∀ k s, uSeq' (k + 1) x s = F_seq k s := fun k s ↦ by
      have hpde := linearParabolicIBVSol_pde hG hΩ bc M ψ g (forcing (uSeq k)) hx s
      dsimp only [uSeq', stepDeriv, forcing, F_seq] at hpde ⊢
      linarith
    obtain ⟨C_f, hC_f⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image (hf_cont x hx).norm
    let B : ℝ := max |η_low| |η_up|
    have hB_nonneg : 0 ≤ B := le_trans (abs_nonneg _) (le_max_left _ _)
    have hmem_abs : ∀ r ∈ Set.Icc η_low η_up, |r| ≤ B := fun r hr ↦
      abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le η_low).trans hr.1),
        hr.2.trans ((le_abs_self η_up).trans (le_max_right _ _))⟩
    let C_lap : ℝ := ∑ y ∈ subgraphClosure G Ω, 2 * B * |ω y x / μ x|
    have hC_lap_nonneg : 0 ≤ C_lap :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    let C : ℝ := C_lap + 2 * M * B + max C_f 0
    have hC_nonneg : 0 ≤ C := by positivity
    have hF_bound : ∀ k, ∀ s ∈ Set.Icc 0 T, ‖F_seq k s‖ ≤ C := fun k s hs ↦ by
      have hlap_le : |laplacianOmega G Ω ω μ (fun y ↦ uSeq (k + 1) y s) x| ≤ C_lap := by
        rw [laplacianOmega_def]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y hy ↦ ?_)
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        calc |uSeq (k + 1) y s - uSeq (k + 1) x s|
            ≤ |uSeq (k + 1) y s| + |uSeq (k + 1) x s| := abs_sub _ _
          _ ≤ B + B := add_le_add (hmem_abs _ (hseq_mem (k + 1) y hy s hs))
              (hmem_abs _ (hseq_mem (k + 1) x hxcl s hs))
          _ = 2 * B := by ring
      have hf_le : |f x s (uSeq k x s)| ≤ max C_f 0 :=
        (le_trans (hC_f ⟨(s, uSeq k x s), ⟨hs, hseq_mem k x hxcl s hs⟩, rfl⟩) (le_max_left _ _))
      have hM1 : |M * uSeq (k + 1) x s| ≤ M * B := by
        rw [abs_mul, abs_of_pos hM]
        exact mul_le_mul_of_nonneg_left (hmem_abs _ (hseq_mem (k + 1) x hxcl s hs)) hM.le
      have hM0 : |M * uSeq k x s| ≤ M * B := by
        rw [abs_mul, abs_of_pos hM]
        exact mul_le_mul_of_nonneg_left (hmem_abs _ (hseq_mem k x hxcl s hs)) hM.le
      rw [Real.norm_eq_abs]
      have htri : |F_seq k s| ≤ |laplacianOmega G Ω ω μ (fun y ↦ uSeq (k + 1) y s) x| +
          |M * uSeq (k + 1) x s| + |f x s (uSeq k x s)| + |M * uSeq k x s| := by
        dsimp only [F_seq]
        calc |laplacianOmega G Ω ω μ (fun y ↦ uSeq (k + 1) y s) x - M * uSeq (k + 1) x s +
                f x s (uSeq k x s) + M * uSeq k x s|
            ≤ |laplacianOmega G Ω ω μ (fun y ↦ uSeq (k + 1) y s) x - M * uSeq (k + 1) x s +
                f x s (uSeq k x s)| + |M * uSeq k x s| := abs_add_le _ _
          _ ≤ (|laplacianOmega G Ω ω μ (fun y ↦ uSeq (k + 1) y s) x - M * uSeq (k + 1) x s| +
                |f x s (uSeq k x s)|) + |M * uSeq k x s| := by gcongr; exact abs_add_le _ _
          _ ≤ (|laplacianOmega G Ω ω μ (fun y ↦ uSeq (k + 1) y s) x| + |M * uSeq (k + 1) x s|) +
                |f x s (uSeq k x s)| + |M * uSeq k x s| := by gcongr; exact abs_sub _ _
      linarith
    have hF_lim : ∀ s ∈ Set.Icc 0 T, Tendsto (fun k ↦ F_seq k s) atTop (𝓝 (u' x s)) := by
      intro s hs
      have hlap_lim : Tendsto (fun k ↦ laplacianOmega G Ω ω μ (fun y ↦ uSeq (k + 1) y s) x)
          atTop (𝓝 (laplacianOmega G Ω ω μ (fun y ↦ u y s) x)) := by
        simp only [laplacianOmega_def]
        exact tendsto_sum (subgraphClosure G Ω) fun y hy ↦
          (((hu_tendsto y hy s hs).comp (tendsto_add_atTop_nat 1)).sub
            ((hu_tendsto x hxcl s hs).comp (tendsto_add_atTop_nat 1))).mul_const _
      have hf_lim : Tendsto (fun k ↦ f x s (uSeq k x s)) atTop (𝓝 (f x s (u x s))) := by
        have hp : Tendsto (fun k ↦ (s, uSeq k x s)) atTop
            (𝓝[Set.Icc 0 T ×ˢ Set.Icc η_low η_up] (s, u x s)) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (tendsto_const_nhds.prodMk_nhds (hu_tendsto x hxcl s hs))
            (Eventually.of_forall fun k ↦ ⟨hs, hseq_mem k x hxcl s hs⟩)
        exact (hf_cont x hx (s, u x s) ⟨hs, hu_mem x hxcl s hs⟩).tendsto.comp hp
      have hsum := ((hlap_lim.sub (((hu_tendsto x hxcl s hs).comp
          (tendsto_add_atTop_nat 1)).const_mul M)).add hf_lim).add
        ((hu_tendsto x hxcl s hs).const_mul M)
      have halg : laplacianOmega G Ω ω μ (fun y ↦ u y s) x - M * u x s + f x s (u x s) +
          M * u x s = u' x s := by dsimp only [u']; ring
      exact halg ▸ hsum
    have hu'_bound : ∀ s ∈ Set.Icc 0 T, ‖u' x s‖ ≤ C := fun s hs ↦
      le_of_tendsto (hF_lim s hs).norm (Eventually.of_forall fun k ↦ hF_bound k s hs)
    have hint : ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T, t₁ ≤ t₂ →
        u x t₂ - u x t₁ = ∫ s in t₁..t₂, u' x s := by
      intro t₁ ht₁ t₂ ht₂ h12
      have huIcc_sub : Set.uIcc t₁ t₂ ⊆ Set.Icc 0 T := by
        rw [Set.uIcc_of_le h12]
        exact Set.Icc_subset_Icc ht₁.1 ht₂.2
      have hftc : ∀ k : ℕ, ∫ s in t₁..t₂, F_seq k s = uSeq (k + 1) x t₂ - uSeq (k + 1) x t₁ := by
        intro k
        have hC1 := (hseq (k + 1)).1
        have hC0 := (hseq (k + 1)).2.1
        have hFcont : ContinuousOn (F_seq k) (Set.Icc 0 T) :=
          (hC1.continuousOn_deriv hx).congr fun s _ ↦ (hF_eq k s).symm
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h12
          ((hC0 x hxcl).mono (Set.Icc_subset_Icc ht₁.1 ht₂.2))
          (fun s hs ↦ by
            have hs0 : 0 < s := lt_of_le_of_lt ht₁.1 hs.1
            have hsT : s < T := lt_of_lt_of_le hs.2 ht₂.2
            rw [← hF_eq k s]
            exact (hC1.hasDerivWithinAt hx ⟨hs0.le, hsT.le⟩).hasDerivAt (Icc_mem_nhds hs0 hsT))
          ((hFcont.mono huIcc_sub).intervalIntegrable)
      have hlhs : Tendsto (fun k ↦ ∫ s in t₁..t₂, F_seq k s) atTop
          (𝓝 (∫ s in t₁..t₂, u' x s)) :=
        intervalIntegral.tendsto_integral_filter_of_dominated_convergence (bound := fun _ ↦ C)
          (Eventually.of_forall fun k ↦
            (((hseq (k + 1)).1.continuousOn_deriv hx).congr fun s _ ↦ (hF_eq k s).symm).mono
              (Set.uIoc_subset_uIcc.trans huIcc_sub) |>.aestronglyMeasurable measurableSet_uIoc)
          (Eventually.of_forall fun k ↦ Eventually.of_forall fun s hs ↦
            hF_bound k s (huIcc_sub (Set.uIoc_subset_uIcc hs)))
          intervalIntegrable_const
          (Eventually.of_forall fun s hs ↦ hF_lim s (huIcc_sub (Set.uIoc_subset_uIcc hs)))
      have hrhs : Tendsto (fun k ↦ ∫ s in t₁..t₂, F_seq k s) atTop (𝓝 (u x t₂ - u x t₁)) := by
        simp_rw [hftc]
        exact ((hu_tendsto x hxcl t₂ ht₂).comp (tendsto_add_atTop_nat 1)).sub
          ((hu_tendsto x hxcl t₁ ht₁).comp (tendsto_add_atTop_nat 1))
      exact tendsto_nhds_unique hrhs hlhs
    have hcont : ContinuousOn (u x) (Set.Icc 0 T) := by
      refine continuousOn_of_lipschitz_Icc hC_nonneg fun t₁ ht₁ t₂ ht₂ ↦ ?_
      rcases le_total t₁ t₂ with h12 | h21
      · rw [hint t₁ ht₁ t₂ ht₂ h12, ← Real.norm_eq_abs]
        exact intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦
          hu'_bound s (by
            rw [Set.uIoc_of_le h12] at hs
            exact ⟨ht₁.1.trans hs.1.le, hs.2.trans ht₂.2⟩)
      · rw [abs_sub_comm, hint t₂ ht₂ t₁ ht₁ h21, ← Real.norm_eq_abs, abs_sub_comm]
        exact intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦
          hu'_bound s (by
            rw [Set.uIoc_of_le h21] at hs
            exact ⟨ht₂.1.trans hs.1.le, hs.2.trans ht₁.2⟩)
    exact ⟨hint, hcont⟩
  have hu_C0 : IsParabolicC0 (subgraphClosure G Ω) (Set.Icc 0 T) u := by
    intro x hx
    rcases (mem_subgraphClosure_iff G Ω x).mp hx with hxΩ | hxB
    · exact (hu_int_and_C0 x hxΩ).2
    · cases bc
      · exact (hg x hxB).congr fun t ht ↦ hu_bdry x hxB t ht
      · have hfn : Set.EqOn (u x)
            (fun t ↦ (∑ y ∈ Ω, ω x y * u y t + μ x * g x t) / boundaryDeg Ω ω x)
            (Set.Icc 0 T) := fun t ht ↦ by
          have heq := eq_neumannLift_of_normalDeriv_eq hG (fun w hw ↦ hu_bdry w hw t ht) hx
          rwa [neumannLift_of_mem_boundary _ _ hxB] at heq
        have hcont_rhs : ContinuousOn
            (fun t ↦ (∑ y ∈ Ω, ω x y * u y t + μ x * g x t) / boundaryDeg Ω ω x)
            (Set.Icc 0 T) :=
          ((continuousOn_sum Ω fun y hy ↦
              continuousOn_const.mul (hu_int_and_C0 y hy).2).add
            (continuousOn_const.mul (hg x hxB))).div_const _
        exact hcont_rhs.congr hfn
  have hu'_C0 : ∀ x ∈ Ω, ContinuousOn (u' x) (Set.Icc 0 T) := fun x hx ↦ by
    have hlap : ContinuousOn (fun t ↦ laplacianOmega G Ω ω μ (fun y ↦ u y t) x)
        (Set.Icc 0 T) := by
      simp only [laplacianOmega_def]
      exact continuousOn_sum (subgraphClosure G Ω) fun y hy ↦
        ((hu_C0 y hy).sub (hu_C0 x (subset_subgraphClosure G Ω hx))).mul continuousOn_const
    have hf : ContinuousOn (fun t ↦ f x t (u x t)) (Set.Icc 0 T) :=
      (hf_cont x hx).comp (continuousOn_id.prodMk (hu_C0 x (subset_subgraphClosure G Ω hx)))
        fun t ht ↦ ⟨ht, hu_mem x (subset_subgraphClosure G Ω hx) t ht⟩
    exact hlap.add hf
  have hu_C1 : IsParabolicC1 Ω (Set.Icc 0 T) u u' := by
    refine ⟨fun x hx t ht ↦ ?_, hu'_C0⟩
    have : Fact (t ∈ Set.Icc 0 T) := ⟨ht⟩
    have hsub : Set.uIcc (0 : ℝ) t ⊆ Set.uIcc 0 T := by
      rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le hT.le]
      exact Set.Icc_subset_Icc_right ht.2
    have hderiv_int : HasDerivWithinAt (fun s ↦ ∫ τ in (0 : ℝ)..s, u' x τ) (u' x t)
        (Set.Icc 0 T) t :=
      intervalIntegral.integral_hasDerivWithinAt_right
        (((Set.uIcc_of_le hT.le ▸ hu'_C0 x hx).intervalIntegrable).mono_set hsub)
        ((hu'_C0 x hx).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
        (hu'_C0 x hx t ht)
    have hrepr : ∀ s ∈ Set.Icc 0 T, u x s = u x 0 + ∫ τ in (0 : ℝ)..s, u' x τ := fun s hs ↦ by
      linarith [(hu_int_and_C0 x hx).1 0 ⟨le_rfl, hT.le⟩ s hs hs.1]
    exact (hderiv_int.const_add (u x 0)).congr hrepr (hrepr t ht)
  have hu_sol : IsParabolicIBVSol G Ω ω μ bc T f g ψ u u' :=
    ⟨hu_C1, hu_C0, fun x _ t _ ↦ by dsimp only [u']; ring,
      fun z hz t ht ↦ hu_bdry z hz t (Set.Ioc_subset_Icc_self ht), hu_init⟩
  refine ⟨u, u', hu_sol, hu_bnd, fun v v' hv_sol hv_bnd ↦ ?_⟩
  have hv_mem : ∀ x ∈ Ω, ∀ t ∈ Set.Icc 0 T, v x t ∈ Set.Icc η_low η_up := fun x hx t ht ↦
    ⟨(hbnd_low x (subset_subgraphClosure G Ω hx) t ht).1.trans
        (hv_bnd x (subset_subgraphClosure G Ω hx) t ht).1,
      (hv_bnd x (subset_subgraphClosure G Ω hx) t ht).2.trans
        (hbnd_up x (subset_subgraphClosure G Ω hx) t ht).2⟩
  have hle₁ := (parabolic_ibv_ordering hG hΩ hT hu_sol.isUpperSol hv_sol.isLowerSol
    (fun x hx t ht ↦ hu_mem x (subset_subgraphClosure G Ω hx) t ht) hv_mem ⟨M, hM, hMlip⟩).1
  have hle₂ := (parabolic_ibv_ordering hG hΩ hT hv_sol.isUpperSol hu_sol.isLowerSol
    hv_mem (fun x hx t ht ↦ hu_mem x (subset_subgraphClosure G Ω hx) t ht) ⟨M, hM, hMlip⟩).1
  exact fun x hx t ht ↦ le_antisymm (hle₁ x hx t ht) (hle₂ x hx t ht)

/-- Global existence and uniqueness on $\bar{\Omega} \times [0, \infty)$ for the semilinear
parabolic initial-boundary value problem via finite-horizon monotone iteration and gluing. -/
theorem parabolic_ibv_global_exists_unique_of_bounds
    (hG : IsWeightedGraph G ω μ) (hΩ : IsSubgraphDomain G Ω)
    {bc : BoundaryCondition} {f : V → ℝ → ℝ → ℝ} {g : V → ℝ → ℝ} {ψ : V → ℝ}
    {u_up u_up' u_low u_low' : V → ℝ → ℝ}
    (hup : IsGlobalParabolicIBVUpperSol G Ω ω μ bc f g ψ u_up u_up')
    (hlow : IsGlobalParabolicIBVLowerSol G Ω ω μ bc f g ψ u_low u_low')
    (hg : IsParabolicC0 (vertexBoundary G Ω) (Set.Ici 0) g)
    {η_low η_up : ℝ}
    (hbnd_up : ∀ x ∈ subgraphClosure G Ω, ∀ t : ℝ, 0 ≤ t → u_up x t ∈ Set.Icc η_low η_up)
    (hbnd_low : ∀ x ∈ subgraphClosure G Ω, ∀ t : ℝ, 0 ≤ t → u_low x t ∈ Set.Icc η_low η_up)
    (hf_cont : ∀ x ∈ Ω, ContinuousOn (fun p : ℝ × ℝ ↦ f x p.1 p.2)
      (Set.Ici 0 ×ˢ Set.Icc η_low η_up))
    (hf_lip : ∀ T : ℝ, 0 < T → ∃ M : ℝ, 0 < M ∧ ∀ x ∈ Ω, ∀ t ∈ Set.Ioc 0 T,
      ∀ r₁ ∈ Set.Icc η_low η_up, ∀ r₂ ∈ Set.Icc η_low η_up,
        |f x t r₁ - f x t r₂| ≤ M * |r₁ - r₂|) :
    ∃ u u' : V → ℝ → ℝ,
      IsGlobalParabolicIBVSol G Ω ω μ bc f g ψ u u' ∧
      (∀ x ∈ subgraphClosure G Ω, ∀ t : ℝ, 0 ≤ t → u_low x t ≤ u x t ∧ u x t ≤ u_up x t) ∧
      ∀ v v' : V → ℝ → ℝ, IsGlobalParabolicIBVSol G Ω ω μ bc f g ψ v v' →
        (∀ x ∈ subgraphClosure G Ω, ∀ t : ℝ, 0 ≤ t → u_low x t ≤ v x t ∧ v x t ≤ u_up x t) →
        ∀ x ∈ subgraphClosure G Ω, ∀ t : ℝ, 0 ≤ t → v x t = u x t := by
  have hloc : ∀ n : ℕ, ∃ u u' : V → ℝ → ℝ,
      IsParabolicIBVSol G Ω ω μ bc ((n : ℝ) + 1) f g ψ u u' ∧
      (∀ x ∈ subgraphClosure G Ω, ∀ t ∈ Set.Icc 0 ((n : ℝ) + 1),
        u_low x t ≤ u x t ∧ u x t ≤ u_up x t) ∧
      ∀ v v' : V → ℝ → ℝ, IsParabolicIBVSol G Ω ω μ bc ((n : ℝ) + 1) f g ψ v v' →
        (∀ x ∈ subgraphClosure G Ω, ∀ t ∈ Set.Icc 0 ((n : ℝ) + 1),
          u_low x t ≤ v x t ∧ v x t ≤ u_up x t) →
        ∀ x ∈ subgraphClosure G Ω, ∀ t ∈ Set.Icc 0 ((n : ℝ) + 1), v x t = u x t := fun n ↦
    parabolic_ibv_monotone_method hG hΩ (Nat.cast_add_one_pos n)
      (hup.toFinite _) (hlow.toFinite _)
      (hg.mono Finset.Subset.rfl Set.Icc_subset_Ici_self)
      (fun x hx t ht ↦ hbnd_up x hx t ht.1)
      (fun x hx t ht ↦ hbnd_low x hx t ht.1)
      (fun x hx ↦ (hf_cont x hx).mono (Set.prod_mono Set.Icc_subset_Ici_self Set.Subset.rfl))
      (hf_lip _ (Nat.cast_add_one_pos n))
  choose u_loc u_loc' hsol hbnd huniq using hloc
  have hcompat_le : ∀ {m n : ℕ}, m ≤ n →
      ∀ x ∈ subgraphClosure G Ω, ∀ t ∈ Set.Icc 0 ((m : ℝ) + 1),
        u_loc n x t = u_loc m x t := fun {m n} hmn ↦ by
    have hcast : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
    exact huniq m (u_loc n) (u_loc' n) ((hsol n).mono_T hcast)
      (fun x hx t ht ↦ hbnd n x hx t (Set.Icc_subset_Icc_right hcast ht))
  have hcompat : ∀ m n : ℕ, ∀ x ∈ subgraphClosure G Ω,
      ∀ t : ℝ, 0 ≤ t → t ≤ (m : ℝ) + 1 → t ≤ (n : ℝ) + 1 → u_loc m x t = u_loc n x t := by
    intro m n x hx t ht0 htm htn
    rcases le_total m n with hmn | hnm
    · exact (hcompat_le hmn x hx t ⟨ht0, htm⟩).symm
    · exact hcompat_le hnm x hx t ⟨ht0, htn⟩
  have hcompat_deriv : ∀ m n : ℕ, ∀ x ∈ Ω,
      ∀ t : ℝ, 0 ≤ t → t ≤ (m : ℝ) + 1 → t ≤ (n : ℝ) + 1 → u_loc' m x t = u_loc' n x t := by
    intro m n x hx t ht0 htm htn
    have hderiv_le : ∀ {a b : ℕ}, a ≤ b → ∀ s ∈ Set.Icc 0 ((a : ℝ) + 1),
        u_loc' b x s = u_loc' a x s := by
      intro a b hab s hs
      have hcast : (a : ℝ) + 1 ≤ (b : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hab 1
      have hd_b : HasDerivWithinAt (u_loc b x) (u_loc' b x s) (Set.Icc 0 ((a : ℝ) + 1)) s :=
        ((hsol b).1.hasDerivWithinAt hx (Set.Icc_subset_Icc_right hcast hs)).mono
          (Set.Icc_subset_Icc_right hcast)
      have hd_a : HasDerivWithinAt (u_loc a x) (u_loc' a x s) (Set.Icc 0 ((a : ℝ) + 1)) s :=
        (hsol a).1.hasDerivWithinAt hx hs
      have hd_a' : HasDerivWithinAt (u_loc b x) (u_loc' a x s) (Set.Icc 0 ((a : ℝ) + 1)) s :=
        hd_a.congr (fun τ hτ ↦ hcompat_le hab x (subset_subgraphClosure G Ω hx) τ hτ)
          (hcompat_le hab x (subset_subgraphClosure G Ω hx) s hs)
      have hu := uniqueDiffOn_Icc (Nat.cast_add_one_pos a) s hs
      exact (hd_b.derivWithin hu).symm.trans (hd_a'.derivWithin hu)
    rcases le_total m n with hmn | hnm
    · exact (hderiv_le hmn t ⟨ht0, htm⟩).symm
    · exact hderiv_le hnm t ⟨ht0, htn⟩
  let u : V → ℝ → ℝ := fun x t ↦ u_loc (Nat.floor t) x t
  let u' : V → ℝ → ℝ := fun x t ↦ u_loc' (Nat.floor t) x t
  have hu_eq : ∀ n : ℕ, ∀ x ∈ subgraphClosure G Ω, ∀ t ∈ Set.Icc 0 ((n : ℝ) + 1),
      u x t = u_loc n x t := fun n x hx t ht ↦
    hcompat (Nat.floor t) n x hx t ht.1 (Nat.lt_floor_add_one t).le ht.2
  have hu'_eq : ∀ n : ℕ, ∀ x ∈ Ω, ∀ t ∈ Set.Icc 0 ((n : ℝ) + 1),
      u' x t = u_loc' n x t := fun n x hx t ht ↦
    hcompat_deriv (Nat.floor t) n x hx t ht.1 (Nat.lt_floor_add_one t).le ht.2
  have hmem_nhds : ∀ {t : ℝ}, 0 ≤ t →
      Set.Icc 0 ((Nat.floor t : ℝ) + 1) ∈ 𝓝[Set.Ici 0] t := fun {t} _ ↦
    Filter.mem_of_superset
      (Filter.inter_mem self_mem_nhdsWithin
        (nhdsWithin_le_nhds (Iio_mem_nhds (Nat.lt_floor_add_one t))))
      fun s hs ↦ ⟨hs.1, hs.2.le⟩
  have hu_C0 : IsParabolicC0 (subgraphClosure G Ω) (Set.Ici 0) u := fun x hx t ht ↦ by
    let k := Nat.floor t
    have ht_mem : t ∈ Set.Icc 0 ((k : ℝ) + 1) := ⟨ht, (Nat.lt_floor_add_one t).le⟩
    have hcont_k : ContinuousWithinAt (u_loc k x) (Set.Ici 0) t :=
      ((hsol k).2.1 x hx t ht_mem).mono_of_mem_nhdsWithin (hmem_nhds ht)
    exact hcont_k.congr_of_eventuallyEq
      (Filter.eventually_of_mem (hmem_nhds ht) fun s hs ↦ hu_eq k x hx s hs)
      (hu_eq k x hx t ht_mem)
  have hu_C1 : IsParabolicC1 Ω (Set.Ici 0) u u' := by
    refine ⟨fun x hx t ht ↦ ?_, fun x hx t ht ↦ ?_⟩
    · let k := Nat.floor t
      have ht_mem : t ∈ Set.Icc 0 ((k : ℝ) + 1) := ⟨ht, (Nat.lt_floor_add_one t).le⟩
      have hd_k : HasDerivWithinAt (u_loc k x) (u_loc' k x t) (Set.Ici 0) t :=
        ((hsol k).1.hasDerivWithinAt hx ht_mem).mono_of_mem_nhdsWithin (hmem_nhds ht)
      exact hd_k.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hmem_nhds ht) fun s hs ↦
          hu_eq k x (subset_subgraphClosure G Ω hx) s hs)
        (hu_eq k x (subset_subgraphClosure G Ω hx) t ht_mem)
    · let k := Nat.floor t
      have ht_mem : t ∈ Set.Icc 0 ((k : ℝ) + 1) := ⟨ht, (Nat.lt_floor_add_one t).le⟩
      have hcont_k : ContinuousWithinAt (u_loc' k x) (Set.Ici 0) t :=
        ((hsol k).1.continuousOn_deriv hx t ht_mem).mono_of_mem_nhdsWithin (hmem_nhds ht)
      exact hcont_k.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hmem_nhds ht) fun s hs ↦ hu'_eq k x hx s hs)
        (hu'_eq k x hx t ht_mem)
  have hu_pde : ∀ x ∈ Ω, ∀ t : ℝ, 0 < t →
      u' x t - laplacianOmega G Ω ω μ (fun y ↦ u y t) x = f x t (u x t) := fun x hx t ht ↦ by
    let k := Nat.floor t
    have ht_Ioc : t ∈ Set.Ioc 0 ((k : ℝ) + 1) := ⟨ht, (Nat.lt_floor_add_one t).le⟩
    have hlap : laplacianOmega G Ω ω μ (fun y ↦ u y t) x =
        laplacianOmega G Ω ω μ (fun y ↦ u_loc k y t) x :=
      laplacianOmega_congr (subset_subgraphClosure G Ω hx) fun y hy ↦
        hu_eq k y hy t (Set.Ioc_subset_Icc_self ht_Ioc)
    rw [hlap]
    exact (hsol k).2.2.1 x hx t ht_Ioc
  have hu_bdry : ∀ z ∈ vertexBoundary G Ω, ∀ t : ℝ, 0 < t →
      boundaryOp bc Ω ω μ (fun y ↦ u y t) z = g z t := fun z hz t ht ↦ by
    let k := Nat.floor t
    have ht_Ioc : t ∈ Set.Ioc 0 ((k : ℝ) + 1) := ⟨ht, (Nat.lt_floor_add_one t).le⟩
    rw [boundaryOp_congr hz fun y hy ↦ hu_eq k y hy t (Set.Ioc_subset_Icc_self ht_Ioc)]
    exact (hsol k).2.2.2.1 z hz t ht_Ioc
  have hu_init : ∀ x ∈ Ω, u x 0 = ψ x := fun x hx ↦ by
    simpa only [u, Nat.floor_zero] using (hsol 0).2.2.2.2 x hx
  refine ⟨u, u', ⟨hu_C1, hu_C0, hu_pde, hu_bdry, hu_init⟩, fun x hx t ht ↦ ?_,
    fun v v' hv_sol hv_bnd x hx t ht ↦ ?_⟩
  · exact hbnd (Nat.floor t) x hx t ⟨ht, (Nat.lt_floor_add_one t).le⟩
  · let k := Nat.floor t
    have ht_mem : t ∈ Set.Icc 0 ((k : ℝ) + 1) := ⟨ht, (Nat.lt_floor_add_one t).le⟩
    exact huniq k v v' (hv_sol.toFinite _) (fun y hy s hs ↦ hv_bnd y hy s hs.1) x hx t ht_mem

end ParabolicIBVMonotone

end Papers.arxiv_2208_06637
