/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanyang Hu, Chengxia Lei, "Lotka-Volterra
   competition models on finite graphs", arXiv:2209.13327, https://arxiv.org/abs/2209.13327.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.WeightedGraph.DirichletSpectrum
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Fin.VecNotation

/-!
# Definitions for Lotka–Volterra Competition Models on Finite Graphs

This module defines the vector orderings, finite weighted graph domains (with and without
boundary), discrete parabolic and boundary operators, mixed quasimonotone and Lipschitz
nonlinearities, coupled upper and lower solutions, and the two-species Lotka–Volterra parabolic
and steady-state systems from Hu and Lei (`arXiv:2209.13327`).

## Main declarations

- **Vector orderings and order intervals**: `vecLe`, `vecLt`, `inOrderInterval`, `minVec`,
  `maxVec`.
- **Graph domains and operators**: `WholeGraphData`, `BoundaryGraphData`, `BoundaryKind`,
  `wholeLaplacian`, `interiorLaplacian`, `boundaryOp`, `parabolicBoundaryVal`,
  `parabolicWholeVal`.
- **Regularity and general parabolic problems**: `IsTimeC1On`, `IsParabolicBoundarySol`,
  `IsParabolicWholeSol`.
- **Mixed quasimonotonicity and coupled upper/lower solutions**: `coupleVec`,
  `IsMixedQuasimonotone`, `IsFieldLipschitzOn`, `IsCoupledUpperLowerBoundary`,
  `IsCoupledUpperLowerWhole`.
- **Lotka–Volterra systems and coexistence equilibrium**: `lvReaction`, `IsLVBoundarySol`,
  `IsLVWholeSol`, `IsLVBoundarySteadyState`, `IsLVWholeSteadyState`, `lvDet`, `lvXi`, `lvEta`.

## Source correspondence

Corresponds to `sy1019.tex` (`arXiv:2209.13327`):
- Section 1 (`\eqref{41}`, `\eqref{20220904-3}`, `\eqref{1,4}`, `\eqref{1,5}`, `\eqref{s}`,
  `\eqref{ss}`, `\eqref{20220924}`).
- Section 2 (`Definition 2.1` at lines 287–289, `\eqref{pk}`, `\eqref{2.3}`, `\eqref{42}`,
  `\eqref{pk2}`).
- Section 3 (`Definition 3.1` at lines 457–459, `\eqref{1}`, `Definition \ref{32}`,
  `Definition \ref{3}`, `\eqref{14}`, `Definition \ref{34}`).

## Formalization notes

In `sy1019.tex` (`arXiv:2209.13327v1`, lines 182–188, 226–254,
584–590), solutions are required to be continuous up to `t = 0` on `\bar{Ω}_T` while satisfying
the boundary condition `B_k u_k = g_k` on `\partial Ω × [0, T]` (so `B_k φ_k = g_k(\cdot, 0)` on
`\partial Ω` is necessary); `IsBoundaryCompatible` captures this compatibility predicate, and
`GlobalWellPosedness.counterexample_dirichlet_without_compat` constructs an explicit counterexample
when `u₀` fails `B₀ u₀ = 0` on `\partial Ω`.
-/

@[expose] public section

namespace Papers.arxiv_2209_13327

open Set

/-! ### Vector Orderings and Order Intervals (Section 2, Definition 2.1) -/

section VectorOrder

variable {m : ℕ}

/-- Componentwise weak ordering `u ≤ v` on `Fin m → ℝ`. -/
def vecLe (u v : Fin m → ℝ) : Prop := ∀ k : Fin m, u k ≤ v k

/-- Componentwise strict ordering `u < v` on `Fin m → ℝ`. -/
def vecLt (u v : Fin m → ℝ) : Prop := ∀ k : Fin m, u k < v k

/-- Componentwise order interval `u ∈ ⟨w, z⟩`, meaning `w k ≤ u k ≤ z k` for all `k`. -/
def inOrderInterval (u w z : Fin m → ℝ) : Prop := ∀ k : Fin m, w k ≤ u k ∧ u k ≤ z k

/-- Componentwise minimum `min {u k, v k}` (`\underline{\psi}` in Definition `\ref{32}`). -/
def minVec (u v : Fin m → ℝ) : Fin m → ℝ := fun k ↦ min (u k) (v k)

/-- Componentwise maximum `max {u k, v k}` (`\overline{\psi}` in Definition `\ref{32}`). -/
def maxVec (u v : Fin m → ℝ) : Fin m → ℝ := fun k ↦ max (u k) (v k)

theorem vecLe_def (u v : Fin m → ℝ) : vecLe u v = ∀ k : Fin m, u k ≤ v k := rfl
@[simp, grind =] theorem vecLe_iff {u v : Fin m → ℝ} : vecLe u v ↔ ∀ k : Fin m, u k ≤ v k :=
  Iff.rfl

theorem vecLt_def (u v : Fin m → ℝ) : vecLt u v = ∀ k : Fin m, u k < v k := rfl
@[simp, grind =] theorem vecLt_iff {u v : Fin m → ℝ} : vecLt u v ↔ ∀ k : Fin m, u k < v k :=
  Iff.rfl

theorem inOrderInterval_def (u w z : Fin m → ℝ) :
    inOrderInterval u w z = ∀ k : Fin m, w k ≤ u k ∧ u k ≤ z k := rfl
@[simp, grind =] theorem inOrderInterval_iff {u w z : Fin m → ℝ} :
    inOrderInterval u w z ↔ ∀ k : Fin m, w k ≤ u k ∧ u k ≤ z k := Iff.rfl

theorem minVec_def (u v : Fin m → ℝ) : minVec u v = fun k ↦ min (u k) (v k) := rfl
@[simp, grind =] theorem minVec_apply (u v : Fin m → ℝ) (k : Fin m) :
    minVec u v k = min (u k) (v k) := rfl

theorem maxVec_def (u v : Fin m → ℝ) : maxVec u v = fun k ↦ max (u k) (v k) := rfl
@[simp, grind =] theorem maxVec_apply (u v : Fin m → ℝ) (k : Fin m) :
    maxVec u v k = max (u k) (v k) := rfl

theorem vecLe_refl (u : Fin m → ℝ) : vecLe u u := fun _ ↦ le_rfl

theorem vecLe_trans {u v w : Fin m → ℝ} (huv : vecLe u v) (hvw : vecLe v w) : vecLe u w :=
  fun k ↦ (huv k).trans (hvw k)

theorem vecLe_antisymm {u v : Fin m → ℝ} (huv : vecLe u v) (hvu : vecLe v u) : u = v :=
  funext fun k ↦ le_antisymm (huv k) (hvu k)

theorem vecLt_le {u v : Fin m → ℝ} (h : vecLt u v) : vecLe u v := fun k ↦ (h k).le

theorem inOrderInterval_iff_vecLe {u w z : Fin m → ℝ} :
    inOrderInterval u w z ↔ vecLe w u ∧ vecLe u z :=
  ⟨fun h ↦ ⟨fun k ↦ (h k).1, fun k ↦ (h k).2⟩, fun ⟨h1, h2⟩ k ↦ ⟨h1 k, h2 k⟩⟩

theorem mem_orderInterval_minVec_maxVec_left (u v : Fin m → ℝ) :
    inOrderInterval u (minVec u v) (maxVec u v) :=
  fun _ ↦ ⟨min_le_left _ _, le_max_left _ _⟩

theorem mem_orderInterval_minVec_maxVec_right (u v : Fin m → ℝ) :
    inOrderInterval v (minVec u v) (maxVec u v) :=
  fun _ ↦ ⟨min_le_right _ _, le_max_right _ _⟩

theorem minVec_eq_right_of_vecLe {u v : Fin m → ℝ} (h : vecLe v u) : minVec u v = v := by
  ext k; exact min_eq_right (h k)

theorem maxVec_eq_left_of_vecLe {u v : Fin m → ℝ} (h : vecLe v u) : maxVec u v = u := by
  ext k; exact max_eq_left (h k)

end VectorOrder

/-! ### Finite Weighted Graph Domains and Operators -/

section GraphDomains

/-- Data of a finite connected weighted graph `G = (V, E)` carrying `m` symmetric positive weights,
positive vertex measures, and positive diffusion constants. -/
structure WholeGraphData (V : Type*) [Fintype V] (m : ℕ) where
  /-- Edge weights `ω^k : V → V → ℝ`. -/
  weight : Fin m → V → V → ℝ
  /-- Vertex measures `μ^k : V → ℝ`. -/
  meas : Fin m → V → ℝ
  /-- Diffusion coefficients `d_k > 0`. -/
  diff : Fin m → ℝ
  /-- Each weight satisfies `WeightedGraph.IsGraphWeight`. -/
  isWeight : ∀ k, WeightedGraph.IsGraphWeight (weight k)
  /-- Vertex measures are strictly positive. -/
  meas_pos : ∀ k x, 0 < meas k x
  /-- Diffusion coefficients are strictly positive. -/
  diff_pos : ∀ k, 0 < diff k
  /-- Support graph of each weight is connected. -/
  connected : ∀ k, (WeightedGraph.supportGraph (weight k) (isWeight k)).Connected

/-- Data of a finite graph-with-boundary `\bar{Ω}` having nonempty interior `Ω`, nonempty boundary
`∂Ω = Ωᶜ`, `m` symmetric weights, positive measures, positive diffusion constants, connected
interior subgraph, and every boundary vertex adjacent to `Ω`. -/
structure BoundaryGraphData (W : Type*) [Fintype W] (m : ℕ) where
  /-- Interior vertex set `Ω ⊆ W`. -/
  interior : Finset W
  /-- The interior `Ω` is nonempty. -/
  interior_nonempty : interior.Nonempty
  /-- The boundary `∂Ω = Ωᶜ` is nonempty. -/
  boundary_nonempty : ∃ z : W, z ∉ interior
  /-- Edge weights `ω^k : W → W → ℝ`. -/
  weight : Fin m → W → W → ℝ
  /-- Vertex measures `μ^k : W → ℝ`. -/
  meas : Fin m → W → ℝ
  /-- Diffusion coefficients `d_k > 0`. -/
  diff : Fin m → ℝ
  /-- Each weight satisfies `WeightedGraph.IsGraphWeight`. -/
  isWeight : ∀ k, WeightedGraph.IsGraphWeight (weight k)
  /-- Vertex measures are strictly positive. -/
  meas_pos : ∀ k x, 0 < meas k x
  /-- Diffusion coefficients are strictly positive. -/
  diff_pos : ∀ k, 0 < diff k
  /-- Every boundary vertex is adjacent to at least one interior vertex. -/
  boundary_adj : ∀ k, ∀ z ∉ interior, ∃ y ∈ interior, 0 < weight k z y
  /-- Induced subgraph on the interior `Ω` is connected for each weight. -/
  interior_connected : ∀ k,
    ((WeightedGraph.supportGraph (weight k) (isWeight k)).induce (interior : Set W)).Connected

/-- Boundary condition type on `∂Ω`: interior-summed Neumann `(1.4)`, full-graph-summed Neumann
`(2.3)`, or Dirichlet `(1.5)` / `(2.4)`. -/
inductive BoundaryKind : Type
  | neumannInt
  | neumannFull
  | dirichlet
  deriving DecidableEq

/-- The graph Laplacian `Δ_{V_k} u(x)` on a finite graph without boundary. -/
noncomputable def wholeLaplacian {V : Type*} [Fintype V] {m : ℕ}
    (D : WholeGraphData V m) (k : Fin m) (u : V → ℝ) (x : V) : ℝ :=
  -WeightedGraph.measureLaplacian (D.weight k) (D.meas k) u x

/-- The graph Laplacian `Δ_{Ω_k} u(x)` on a graph with boundary. -/
noncomputable def interiorLaplacian {W : Type*} [Fintype W] {m : ℕ}
    (D : BoundaryGraphData W m) (k : Fin m) (u : W → ℝ) (x : W) : ℝ :=
  -WeightedGraph.measureLaplacian (D.weight k) (D.meas k) u x

/-- The boundary operator `B_k u(x)` evaluated at `x ∈ ∂Ω` according to `bk`. -/
noncomputable def boundaryOp {W : Type*} [Fintype W] {m : ℕ}
    (D : BoundaryGraphData W m) (bk : Fin m → BoundaryKind) (k : Fin m) (u : W → ℝ)
    (x : W) : ℝ :=
  match bk k with
  | .neumannInt => ∑ y ∈ D.interior, (u x - u y) * (D.weight k y x / D.meas k x)
  | .neumannFull => ∑ y : W, (u x - u y) * (D.weight k y x / D.meas k x)
  | .dirichlet => u x

theorem wholeLaplacian_def {V : Type*} [Fintype V] {m : ℕ}
    (D : WholeGraphData V m) (k : Fin m) (u : V → ℝ) (x : V) :
    wholeLaplacian D k u x = -WeightedGraph.measureLaplacian (D.weight k) (D.meas k) u x := rfl

@[simp, grind =] theorem wholeLaplacian_apply {V : Type*} [Fintype V] {m : ℕ}
    (D : WholeGraphData V m) (k : Fin m) (u : V → ℝ) (x : V) :
    wholeLaplacian D k u x = ∑ y : V, (u y - u x) * (D.weight k y x / D.meas k x) := by
  rw [wholeLaplacian_def, WeightedGraph.measureLaplacian_eq_inv_mul_sum,
    Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [(D.isWeight k).symm y x]; ring

theorem interiorLaplacian_def {W : Type*} [Fintype W] {m : ℕ}
    (D : BoundaryGraphData W m) (k : Fin m) (u : W → ℝ) (x : W) :
    interiorLaplacian D k u x = -WeightedGraph.measureLaplacian (D.weight k) (D.meas k) u x := rfl

@[simp, grind =] theorem interiorLaplacian_apply {W : Type*} [Fintype W] {m : ℕ}
    (D : BoundaryGraphData W m) (k : Fin m) (u : W → ℝ) (x : W) :
    interiorLaplacian D k u x = ∑ y : W, (u y - u x) * (D.weight k y x / D.meas k x) := by
  rw [interiorLaplacian_def, WeightedGraph.measureLaplacian_eq_inv_mul_sum,
    Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [(D.isWeight k).symm y x]; ring

theorem boundaryOp_def {W : Type*} [Fintype W] {m : ℕ}
    (D : BoundaryGraphData W m) (bk : Fin m → BoundaryKind) (k : Fin m) (u : W → ℝ) (x : W) :
    boundaryOp D bk k u x =
      match bk k with
      | .neumannInt => ∑ y ∈ D.interior, (u x - u y) * (D.weight k y x / D.meas k x)
      | .neumannFull => ∑ y : W, (u x - u y) * (D.weight k y x / D.meas k x)
      | .dirichlet => u x := rfl

@[simp, grind =] theorem boundaryOp_neumannInt {W : Type*} [Fintype W] {m : ℕ}
    (D : BoundaryGraphData W m) {bk : Fin m → BoundaryKind} {k : Fin m}
    (hbk : bk k = .neumannInt) (u : W → ℝ) (x : W) :
    boundaryOp D bk k u x = ∑ y ∈ D.interior, (u x - u y) * (D.weight k y x / D.meas k x) := by
  simp [boundaryOp_def, hbk]

@[simp, grind =] theorem boundaryOp_neumannFull {W : Type*} [Fintype W] {m : ℕ}
    (D : BoundaryGraphData W m) {bk : Fin m → BoundaryKind} {k : Fin m}
    (hbk : bk k = .neumannFull) (u : W → ℝ) (x : W) :
    boundaryOp D bk k u x = ∑ y : W, (u x - u y) * (D.weight k y x / D.meas k x) := by
  simp [boundaryOp_def, hbk]

@[simp, grind =] theorem boundaryOp_dirichlet {W : Type*} [Fintype W] {m : ℕ}
    (D : BoundaryGraphData W m) {bk : Fin m → BoundaryKind} {k : Fin m}
    (hbk : bk k = .dirichlet) (u : W → ℝ) (x : W) :
    boundaryOp D bk k u x = u x := by
  simp [boundaryOp_def, hbk]

theorem boundaryOp_neumannFull_eq_neumannInt {W : Type*} [Fintype W] {m : ℕ}
    (D : BoundaryGraphData W m)
    (hdisj : ∀ k, ∀ x ∉ D.interior, ∀ y ∉ D.interior, D.weight k x y = 0)
    (k : Fin m) (u : W → ℝ) {x : W} (hx : x ∉ D.interior) :
    boundaryOp D (fun _ ↦ .neumannFull) k u x =
      boundaryOp D (fun _ ↦ .neumannInt) k u x := by
  rw [boundaryOp_neumannFull D (rfl : (fun _ : Fin m ↦ BoundaryKind.neumannFull) k = .neumannFull),
    boundaryOp_neumannInt D (rfl : (fun _ : Fin m ↦ BoundaryKind.neumannInt) k = .neumannInt)]
  exact (Finset.sum_subset (Finset.subset_univ D.interior) fun y _ hy ↦ by
    rw [hdisj k y hy x hx, zero_div, mul_zero]).symm

theorem boundaryOp_const_neumann {W : Type*} [Fintype W] {m : ℕ}
    (D : BoundaryGraphData W m) {bk : Fin m → BoundaryKind} {k : Fin m}
    (hbk : bk k = .neumannInt ∨ bk k = .neumannFull) (c : ℝ) (x : W) :
    boundaryOp D bk k (fun _ ↦ c) x = 0 := by
  rcases hbk with h | h <;> simp [h]

theorem boundaryOp_add {W : Type*} [Fintype W] {m : ℕ}
    (D : BoundaryGraphData W m) (bk : Fin m → BoundaryKind) (k : Fin m)
    (u v : W → ℝ) (x : W) :
    boundaryOp D bk k (u + v) x = boundaryOp D bk k u x + boundaryOp D bk k v x := by
  cases h : bk k
  · simp only [boundaryOp_neumannInt D h, Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · simp only [boundaryOp_neumannFull D h, Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · simp [h]

theorem boundaryOp_sub {W : Type*} [Fintype W] {m : ℕ}
    (D : BoundaryGraphData W m) (bk : Fin m → BoundaryKind) (k : Fin m)
    (u v : W → ℝ) (x : W) :
    boundaryOp D bk k (u - v) x = boundaryOp D bk k u x - boundaryOp D bk k v x := by
  cases h : bk k
  · simp only [boundaryOp_neumannInt D h, Pi.sub_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · simp only [boundaryOp_neumannFull D h, Pi.sub_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · simp [h]

theorem boundaryOp_neg {W : Type*} [Fintype W] {m : ℕ}
    (D : BoundaryGraphData W m) (bk : Fin m → BoundaryKind) (k : Fin m)
    (u : W → ℝ) (x : W) :
    boundaryOp D bk k (-u) x = -boundaryOp D bk k u x := by
  cases h : bk k
  · simp only [boundaryOp_neumannInt D h, Pi.neg_apply, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · simp only [boundaryOp_neumannFull D h, Pi.neg_apply, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · simp [h]

theorem boundaryOp_smul {W : Type*} [Fintype W] {m : ℕ}
    (D : BoundaryGraphData W m) (bk : Fin m → BoundaryKind) (k : Fin m)
    (c : ℝ) (u : W → ℝ) (x : W) :
    boundaryOp D bk k (c • u) x = c * boundaryOp D bk k u x := by
  cases h : bk k
  · simp only [boundaryOp_neumannInt D h, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · simp only [boundaryOp_neumannFull D h, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · simp [h]

/-- On a connected `BoundaryGraphData`, the full graph support is connected as well. -/
theorem BoundaryGraphData.support_connected {W : Type*} [Fintype W] {m : ℕ}
    (D : BoundaryGraphData W m) (k : Fin m) :
    (WeightedGraph.supportGraph (D.weight k) (D.isWeight k)).Connected := by
  obtain ⟨w₀, _⟩ := D.interior_nonempty
  have : Nonempty W := ⟨w₀⟩
  refine ⟨fun x y ↦ ?_⟩
  have hreach_int : ∀ a : W, ∃ b ∈ D.interior,
      (WeightedGraph.supportGraph (D.weight k) (D.isWeight k)).Reachable a b := fun a ↦ by
    by_cases ha : a ∈ D.interior
    · exact ⟨a, ha, .refl a⟩
    · obtain ⟨b, hb, hpos⟩ := D.boundary_adj k a ha
      exact ⟨b, hb, ((WeightedGraph.supportGraph_adj _ _ a b).mpr hpos).reachable⟩
  obtain ⟨ax, hax, hrax⟩ := hreach_int x
  obtain ⟨by_, hby, hrby⟩ := hreach_int y
  obtain ⟨w⟩ := (D.interior_connected k) ⟨ax, hax⟩ ⟨by_, hby⟩
  exact hrax.trans ((w.map (SimpleGraph.Embedding.induce _).toHom).reachable.trans hrby.symm)

end GraphDomains

/-! ### Parabolic Operators, Regularity, and General Systems -/

section ParabolicSystems

/-- Time-regularity condition `u ∈ C¹(S × (0, T]) ∩ C(V × [0, T])`: continuous in `t` on `[0, T]`
for every `x : V`, and differentiable with continuous derivative on `(0, T]` for every `x ∈ S`
(for `t ∈ Ioc 0 T` using `HasDerivWithinAt` on `Ioc 0 T` or `Ioi 0`, matching classical derivative
on `(0, T)` and left-derivative at `T`). -/
def IsTimeC1On {V : Type*} (S : Set V) (T : ℝ) (u : V → ℝ → ℝ) : Prop :=
  (∀ x : V, ContinuousOn (u x) (Icc 0 T)) ∧
    ∃ u' : V → ℝ → ℝ, (∀ x ∈ S, ContinuousOn (u' x) (Ioc 0 T)) ∧
      ∀ x ∈ S, ∀ t ∈ Ioc 0 T, HasDerivWithinAt (u x) (u' x t) (Icc 0 T) t

theorem isTimeC1On_def {V : Type*} (S : Set V) (T : ℝ) (u : V → ℝ → ℝ) :
    IsTimeC1On S T u =
      ((∀ x : V, ContinuousOn (u x) (Icc 0 T)) ∧
        ∃ u' : V → ℝ → ℝ, (∀ x ∈ S, ContinuousOn (u' x) (Ioc 0 T)) ∧
          ∀ x ∈ S, ∀ t ∈ Ioc 0 T, HasDerivWithinAt (u x) (u' x t) (Icc 0 T) t) := rfl

@[simp, grind =] theorem isTimeC1On_iff {V : Type*} {S : Set V} {T : ℝ} {u : V → ℝ → ℝ} :
    IsTimeC1On S T u ↔
      (∀ x : V, ContinuousOn (u x) (Icc 0 T)) ∧
        ∃ u' : V → ℝ → ℝ, (∀ x ∈ S, ContinuousOn (u' x) (Ioc 0 T)) ∧
          ∀ x ∈ S, ∀ t ∈ Ioc 0 T, HasDerivWithinAt (u x) (u' x t) (Icc 0 T) t := Iff.rfl

/-- Time-regularity on `[0, ∞)`: continuous on `[0, ∞)` at every vertex and `C¹` on `(0, ∞)` at
every vertex of `S`. -/
def IsTimeC1Ici {V : Type*} (S : Set V) (u : V → ℝ → ℝ) : Prop :=
  (∀ x : V, ContinuousOn (u x) (Ici 0)) ∧
    ∃ u' : V → ℝ → ℝ, (∀ x ∈ S, ContinuousOn (u' x) (Ioi 0)) ∧
      ∀ x ∈ S, ∀ t ∈ Ioi 0, HasDerivAt (u x) (u' x t) t

theorem isTimeC1Ici_def {V : Type*} (S : Set V) (u : V → ℝ → ℝ) :
    IsTimeC1Ici S u =
      ((∀ x : V, ContinuousOn (u x) (Ici 0)) ∧
        ∃ u' : V → ℝ → ℝ, (∀ x ∈ S, ContinuousOn (u' x) (Ioi 0)) ∧
          ∀ x ∈ S, ∀ t ∈ Ioi 0, HasDerivAt (u x) (u' x t) t) := rfl

@[simp, grind =] theorem isTimeC1Ici_iff {V : Type*} {S : Set V} {u : V → ℝ → ℝ} :
    IsTimeC1Ici S u ↔
      (∀ x : V, ContinuousOn (u x) (Ici 0)) ∧
        ∃ u' : V → ℝ → ℝ, (∀ x ∈ S, ContinuousOn (u' x) (Ioi 0)) ∧
          ∀ x ∈ S, ∀ t ∈ Ioi 0, HasDerivAt (u x) (u' x t) t := Iff.rfl

/-- Parabolic operator `(P_k u)(x, t) = u_t(x, t) - d_k Δ_{Ω_k} u(x, t)` evaluated with
given time-derivative value `ut`. -/
noncomputable def parabolicBoundaryVal {W : Type*} [Fintype W] {m : ℕ}
    (D : BoundaryGraphData W m) (k : Fin m) (ut : ℝ) (u_slice : W → ℝ) (x : W) : ℝ :=
  ut - D.diff k * interiorLaplacian D k u_slice x

/-- Parabolic operator `(\tilde{P}_k u)(x, t) = u_t(x, t) - \tilde{d}_k Δ_{V_k} u(x, t)`. -/
noncomputable def parabolicWholeVal {V : Type*} [Fintype V] {m : ℕ}
    (D : WholeGraphData V m) (k : Fin m) (ut : ℝ) (u_slice : V → ℝ) (x : V) : ℝ :=
  ut - D.diff k * wholeLaplacian D k u_slice x

@[simp, grind =] theorem parabolicBoundaryVal_apply {W : Type*} [Fintype W] {m : ℕ}
    (D : BoundaryGraphData W m) (k : Fin m) (ut : ℝ) (u_slice : W → ℝ) (x : W) :
    parabolicBoundaryVal D k ut u_slice x =
      ut - D.diff k * interiorLaplacian D k u_slice x := rfl

@[simp, grind =] theorem parabolicWholeVal_apply {V : Type*} [Fintype V] {m : ℕ}
    (D : WholeGraphData V m) (k : Fin m) (ut : ℝ) (u_slice : V → ℝ) (x : V) :
    parabolicWholeVal D k ut u_slice x = ut - D.diff k * wholeLaplacian D k u_slice x := rfl

/-- Solution predicate for the boundary parabolic system `\eqref{1}` on `[0, T]`. -/
def IsParabolicBoundarySol {W : Type*} [Fintype W] {m : ℕ}
    (D : BoundaryGraphData W m) (bk : Fin m → BoundaryKind)
    (F : Fin m → W → ℝ → (Fin m → ℝ) → ℝ)
    (g : Fin m → W → ℝ → ℝ) (φ : Fin m → W → ℝ) (T : ℝ)
    (u : Fin m → W → ℝ → ℝ) : Prop :=
  (∀ k, IsTimeC1On (D.interior : Set W) T (u k)) ∧
    ∀ k, ∃ u' : W → ℝ → ℝ,
      (∀ x ∈ D.interior, ContinuousOn (u' x) (Ioc 0 T)) ∧
      (∀ x ∈ D.interior, ∀ t ∈ Ioc 0 T,
        HasDerivWithinAt (u k x) (u' x t) (Icc 0 T) t ∧
        parabolicBoundaryVal D k (u' x t) (fun y ↦ u k y t) x =
          F k x t (fun l ↦ u l x t)) ∧
      (∀ x ∉ D.interior, ∀ t ∈ Icc 0 T,
        boundaryOp D bk k (fun y ↦ u k y t) x = g k x t) ∧
      (∀ x : W, u k x 0 = φ k x)

/-- Solution predicate for the whole-graph parabolic system `\eqref{14}` on `[0, T]`. -/
def IsParabolicWholeSol {V : Type*} [Fintype V] {m : ℕ}
    (D : WholeGraphData V m) (F : Fin m → V → ℝ → (Fin m → ℝ) → ℝ)
    (φ : Fin m → V → ℝ) (T : ℝ) (u : Fin m → V → ℝ → ℝ) : Prop :=
  (∀ k, IsTimeC1On Set.univ T (u k)) ∧
    ∀ k, ∃ u' : V → ℝ → ℝ,
      (∀ x : V, ContinuousOn (u' x) (Ioc 0 T)) ∧
      (∀ x : V, ∀ t ∈ Ioc 0 T,
        HasDerivWithinAt (u k x) (u' x t) (Icc 0 T) t ∧
        parabolicWholeVal D k (u' x t) (fun y ↦ u k y t) x =
          F k x t (fun l ↦ u l x t)) ∧
      (∀ x : V, u k x 0 = φ k x)

end ParabolicSystems

/-! ### Mixed Quasimonotonicity and Coupled Upper-Lower Solutions (Section 3) -/

section MonotoneDefs

variable {m : ℕ}

/-- Split vector evaluation `(u_k, [u]_{i_k}, [v]_{d_k})` in Definition `\ref{3}`:
at index `j`, takes `u j` if `j = k` or `j ∈ inc k`, and `v j` otherwise (`j ∈ dec k`). -/
def coupleVec (inc : Fin m → Finset (Fin m)) (k : Fin m) (u v : Fin m → ℝ) : Fin m → ℝ :=
  fun j ↦ if j = k ∨ j ∈ inc k then u j else v j

theorem coupleVec_def (inc : Fin m → Finset (Fin m)) (k : Fin m) (u v : Fin m → ℝ) :
    coupleVec inc k u v = fun j ↦ if j = k ∨ j ∈ inc k then u j else v j := rfl

@[simp, grind =] theorem coupleVec_apply (inc : Fin m → Finset (Fin m)) (k : Fin m)
    (u v : Fin m → ℝ) (j : Fin m) :
    coupleVec inc k u v j = if j = k ∨ j ∈ inc k then u j else v j := rfl

@[simp] theorem coupleVec_self (inc : Fin m → Finset (Fin m)) (k : Fin m) (u : Fin m → ℝ) :
    coupleVec inc k u u = u := by
  ext j; simp

theorem coupleVec_diag (inc : Fin m → Finset (Fin m)) (k : Fin m) (u v : Fin m → ℝ) :
    coupleVec inc k u v k = u k := by simp

/-- Mixed quasimonotonicity of `F` in an order interval `⟨W(x, t), Z(x, t)⟩` on `S × I`
(Definition 3.1): `inc k` specifies the components `j ≠ k` in which `F k` is nondecreasing;
on all remaining components `j ≠ k`, `F k` is nonincreasing. -/
def IsMixedQuasimonotone {V : Type*} (S : Set V) (I : Set ℝ)
    (F : Fin m → V → ℝ → (Fin m → ℝ) → ℝ) (inc : Fin m → Finset (Fin m))
    (W Z : Fin m → V → ℝ → ℝ) : Prop :=
  (∀ k, k ∉ inc k) ∧
  ∀ k, ∀ x ∈ S, ∀ t ∈ I, ∀ u v : Fin m → ℝ,
    inOrderInterval u (fun l ↦ W l x t) (fun l ↦ Z l x t) →
    inOrderInterval v (fun l ↦ W l x t) (fun l ↦ Z l x t) →
    ∀ j : Fin m, (∀ l ≠ j, u l = v l) → u j ≤ v j →
      (j ∈ inc k → F k x t u ≤ F k x t v) ∧
      (j ≠ k ∧ j ∉ inc k → F k x t v ≤ F k x t u)

/-- Lipschitz condition `\eqref{s462}` / `\eqref{s46}` for `F` on `S × I` within `⟨W, Z⟩`. -/
def IsFieldLipschitzOn {V : Type*} (S : Set V) (I : Set ℝ)
    (F : Fin m → V → ℝ → (Fin m → ℝ) → ℝ)
    (W Z : Fin m → V → ℝ → ℝ) (M : ℝ) : Prop :=
  0 < M ∧ ∀ k, ∀ x ∈ S, ∀ t ∈ I, ∀ u v : Fin m → ℝ,
    inOrderInterval u (fun l ↦ W l x t) (fun l ↦ Z l x t) →
    inOrderInterval v (fun l ↦ W l x t) (fun l ↦ Z l x t) →
    |F k x t u - F k x t v| ≤ M * ∑ l : Fin m, |u l - v l|

/-- Pair of coupled upper and lower solutions `(uBar, uUnder)` of `\eqref{1}` on `[0, T]`
(Definition `\ref{3}`). -/
def IsCoupledUpperLowerBoundary {W : Type*} [Fintype W]
    (D : BoundaryGraphData W m) (bk : Fin m → BoundaryKind)
    (F : Fin m → W → ℝ → (Fin m → ℝ) → ℝ) (inc : Fin m → Finset (Fin m))
    (g : Fin m → W → ℝ → ℝ) (φ : Fin m → W → ℝ) (T : ℝ)
    (uBar uUnder : Fin m → W → ℝ → ℝ) : Prop :=
  IsMixedQuasimonotone (D.interior : Set W) (Ioc 0 T) F inc
    (fun k x t ↦ min (uBar k x t) (uUnder k x t))
    (fun k x t ↦ max (uBar k x t) (uUnder k x t)) ∧
  (∀ k, IsTimeC1On (D.interior : Set W) T (uBar k)) ∧
  (∀ k, IsTimeC1On (D.interior : Set W) T (uUnder k)) ∧
  (∀ k, ∃ uBar' uUnder' : W → ℝ → ℝ,
    (∀ x ∈ D.interior, ∀ t ∈ Ioc 0 T,
      HasDerivWithinAt (uBar k x) (uBar' x t) (Icc 0 T) t ∧
      HasDerivWithinAt (uUnder k x) (uUnder' x t) (Icc 0 T) t ∧
      F k x t (coupleVec inc k (fun l ↦ uBar l x t) (fun l ↦ uUnder l x t)) ≤
        parabolicBoundaryVal D k (uBar' x t) (fun y ↦ uBar k y t) x ∧
      parabolicBoundaryVal D k (uUnder' x t) (fun y ↦ uUnder k y t) x ≤
        F k x t (coupleVec inc k (fun l ↦ uUnder l x t) (fun l ↦ uBar l x t)))) ∧
  (∀ k, ∀ x ∉ D.interior, ∀ t ∈ Icc 0 T,
    boundaryOp D bk k (fun y ↦ uUnder k y t) x ≤ g k x t ∧
    g k x t ≤ boundaryOp D bk k (fun y ↦ uBar k y t) x) ∧
  (∀ k, ∀ x : W, uUnder k x 0 ≤ φ k x ∧ φ k x ≤ uBar k x 0)

/-- Pair of coupled upper and lower solutions `(uBar, uUnder)` of `\eqref{14}` on `[0, T]`
(Definition `\ref{34}`). -/
def IsCoupledUpperLowerWhole {V : Type*} [Fintype V]
    (D : WholeGraphData V m) (F : Fin m → V → ℝ → (Fin m → ℝ) → ℝ)
    (inc : Fin m → Finset (Fin m)) (φ : Fin m → V → ℝ) (T : ℝ)
    (uBar uUnder : Fin m → V → ℝ → ℝ) : Prop :=
  IsMixedQuasimonotone Set.univ (Ioc 0 T) F inc
    (fun k x t ↦ min (uBar k x t) (uUnder k x t))
    (fun k x t ↦ max (uBar k x t) (uUnder k x t)) ∧
  (∀ k, IsTimeC1On Set.univ T (uBar k)) ∧
  (∀ k, IsTimeC1On Set.univ T (uUnder k)) ∧
  (∀ k, ∃ uBar' uUnder' : V → ℝ → ℝ,
    (∀ x : V, ∀ t ∈ Ioc 0 T,
      HasDerivWithinAt (uBar k x) (uBar' x t) (Icc 0 T) t ∧
      HasDerivWithinAt (uUnder k x) (uUnder' x t) (Icc 0 T) t ∧
      F k x t (coupleVec inc k (fun l ↦ uBar l x t) (fun l ↦ uUnder l x t)) ≤
        parabolicWholeVal D k (uBar' x t) (fun y ↦ uBar k y t) x ∧
      parabolicWholeVal D k (uUnder' x t) (fun y ↦ uUnder k y t) x ≤
        F k x t (coupleVec inc k (fun l ↦ uUnder l x t) (fun l ↦ uBar l x t)))) ∧
  (∀ k, ∀ x : V, uUnder k x 0 ≤ φ k x ∧ φ k x ≤ uBar k x 0)

end MonotoneDefs

/-! ### Lotka–Volterra Competition Models (Section 1) -/

section LotkaVolterraDefs

/-- Parameters `(a₁, b₁, c₁, a₂, b₂, c₂)` of the two-species Lotka–Volterra competition model. -/
structure LVParams : Type where
  /-- Intrinsic growth rate `a₁ > 0` of species `u`. -/
  a₁ : ℝ
  /-- Intraspecific competition coefficient `b₁ > 0` of species `u`. -/
  b₁ : ℝ
  /-- Interspecific competition coefficient `c₁ > 0` of species `v` on `u`. -/
  c₁ : ℝ
  /-- Intrinsic growth rate `a₂ > 0` of species `v`. -/
  a₂ : ℝ
  /-- Interspecific competition coefficient `b₂ > 0` of species `u` on `v`. -/
  b₂ : ℝ
  /-- Intraspecific competition coefficient `c₂ > 0` of species `v`. -/
  c₂ : ℝ
  ha₁ : 0 < a₁
  hb₁ : 0 < b₁
  hc₁ : 0 < c₁
  ha₂ : 0 < a₂
  hb₂ : 0 < b₂
  hc₂ : 0 < c₂

/-- Reaction vector `(u(a₁ - b₁ u - c₁ v), v(a₂ - b₂ u - c₂ v))` for two competing species. -/
def lvReaction {α : Type*} (p : LVParams) (k : Fin 2) (_x : α) (_t : ℝ) (z : Fin 2 → ℝ) : ℝ :=
  if k = 0 then z 0 * (p.a₁ - p.b₁ * z 0 - p.c₁ * z 1)
  else z 1 * (p.a₂ - p.b₂ * z 0 - p.c₂ * z 1)

theorem lvReaction_def {α : Type*} (p : LVParams) (k : Fin 2) (x : α) (t : ℝ) (z : Fin 2 → ℝ) :
    lvReaction p k x t z =
      if k = 0 then z 0 * (p.a₁ - p.b₁ * z 0 - p.c₁ * z 1)
      else z 1 * (p.a₂ - p.b₂ * z 0 - p.c₂ * z 1) := rfl

@[simp, grind =] theorem lvReaction_zero {α : Type*} (p : LVParams) (x : α) (t : ℝ)
    (z : Fin 2 → ℝ) :
    lvReaction p 0 x t z = z 0 * (p.a₁ - p.b₁ * z 0 - p.c₁ * z 1) := rfl

@[simp, grind =] theorem lvReaction_one {α : Type*} (p : LVParams) (x : α) (t : ℝ)
    (z : Fin 2 → ℝ) :
    lvReaction p 1 x t z = z 1 * (p.a₂ - p.b₂ * z 0 - p.c₂ * z 1) := rfl

/-- Determinant `\Delta = b_1 c_2 - b_2 c_1` in `\eqref{20220924}`. -/
def lvDet (p : LVParams) : ℝ := p.b₁ * p.c₂ - p.b₂ * p.c₁

/-- Equilibrium coordinate `\xi = (a_1 c_2 - a_2 c_1) / \Delta` in `\eqref{20220924}`. -/
noncomputable def lvXi (p : LVParams) : ℝ := (p.a₁ * p.c₂ - p.a₂ * p.c₁) / lvDet p

/-- Equilibrium coordinate `\eta = (a_2 b_1 - a_1 b_2) / \Delta` in `\eqref{20220924}`. -/
noncomputable def lvEta (p : LVParams) : ℝ := (p.a₂ * p.b₁ - p.a₁ * p.b₂) / lvDet p

theorem lvDet_def (p : LVParams) : lvDet p = p.b₁ * p.c₂ - p.b₂ * p.c₁ := rfl
theorem lvXi_def (p : LVParams) : lvXi p = (p.a₁ * p.c₂ - p.a₂ * p.c₁) / lvDet p := rfl
theorem lvEta_def (p : LVParams) : lvEta p = (p.a₂ * p.b₁ - p.a₁ * p.b₂) / lvDet p := rfl

/-- Global-in-time solution predicate for the Lotka–Volterra boundary problem `\eqref{20220904-3}`
on `\bar{Ω} × [0, ∞)` with boundary kind `bk`. -/
def IsLVBoundarySol {W : Type*} [Fintype W] (D : BoundaryGraphData W 2)
    (bk : BoundaryKind) (p : LVParams) (u₀ v₀ : W → ℝ) (u v : W → ℝ → ℝ) : Prop :=
  IsTimeC1Ici (D.interior : Set W) u ∧
  IsTimeC1Ici (D.interior : Set W) v ∧
  (∀ x ∈ D.interior, ∀ t ∈ Ioi 0,
    HasDerivAt (u x)
      (D.diff 0 * interiorLaplacian D 0 (fun y ↦ u y t) x +
        u x t * (p.a₁ - p.b₁ * u x t - p.c₁ * v x t)) t ∧
    HasDerivAt (v x)
      (D.diff 1 * interiorLaplacian D 1 (fun y ↦ v y t) x +
        v x t * (p.a₂ - p.b₂ * u x t - p.c₂ * v x t)) t) ∧
  (∀ x ∉ D.interior, ∀ t ∈ Ici 0,
    boundaryOp D (fun _ ↦ bk) 0 (fun y ↦ u y t) x = 0 ∧
    boundaryOp D (fun _ ↦ bk) 1 (fun y ↦ v y t) x = 0) ∧
  (∀ x : W, u x 0 = u₀ x ∧ v x 0 = v₀ x)

/-- Global-in-time solution predicate for the whole-graph Lotka–Volterra problem `\eqref{41}`
on `V × [0, ∞)`. -/
def IsLVWholeSol {V : Type*} [Fintype V] (D : WholeGraphData V 2)
    (p : LVParams) (u₀ v₀ : V → ℝ) (u v : V → ℝ → ℝ) : Prop :=
  IsTimeC1Ici Set.univ u ∧
  IsTimeC1Ici Set.univ v ∧
  (∀ x : V, ∀ t ∈ Ioi 0,
    HasDerivAt (u x)
      (D.diff 0 * wholeLaplacian D 0 (fun y ↦ u y t) x +
        u x t * (p.a₁ - p.b₁ * u x t - p.c₁ * v x t)) t ∧
    HasDerivAt (v x)
      (D.diff 1 * wholeLaplacian D 1 (fun y ↦ v y t) x +
        v x t * (p.a₂ - p.b₂ * u x t - p.c₂ * v x t)) t) ∧
  (∀ x : V, u x 0 = u₀ x ∧ v x 0 = v₀ x)

/-- Steady-state solution predicate for the boundary problem `\eqref{ss}`. -/
def IsLVBoundarySteadyState {W : Type*} [Fintype W] (D : BoundaryGraphData W 2)
    (bk : BoundaryKind) (p : LVParams) (u v : W → ℝ) : Prop :=
  (∀ x ∈ D.interior,
    -D.diff 0 * interiorLaplacian D 0 u x = u x * (p.a₁ - p.b₁ * u x - p.c₁ * v x) ∧
    -D.diff 1 * interiorLaplacian D 1 v x = v x * (p.a₂ - p.b₂ * u x - p.c₂ * v x)) ∧
  ∀ x ∉ D.interior,
    boundaryOp D (fun _ ↦ bk) 0 u x = 0 ∧ boundaryOp D (fun _ ↦ bk) 1 v x = 0

/-- Steady-state solution predicate for the whole-graph problem `\eqref{s}`. -/
def IsLVWholeSteadyState {V : Type*} [Fintype V] (D : WholeGraphData V 2)
    (p : LVParams) (u v : V → ℝ) : Prop :=
  ∀ x : V,
    -D.diff 0 * wholeLaplacian D 0 u x = u x * (p.a₁ - p.b₁ * u x - p.c₁ * v x) ∧
    -D.diff 1 * wholeLaplacian D 1 v x = v x * (p.a₂ - p.b₂ * u x - p.c₂ * v x)

/-- Compatibility of initial data `(u₀, v₀)` with boundary condition `bk` on `∂Ω`. -/
def IsBoundaryCompatible {W : Type*} [Fintype W] {m : ℕ} (D : BoundaryGraphData W m)
    (bk : Fin m → BoundaryKind) (g₀ : Fin m → W → ℝ) (φ : Fin m → W → ℝ) : Prop :=
  ∀ k, ∀ x ∉ D.interior, boundaryOp D bk k (φ k) x = g₀ k x

end LotkaVolterraDefs

end Papers.arxiv_2209_13327
