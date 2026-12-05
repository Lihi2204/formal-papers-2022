module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yuanyang Hu and Chengxia Lei, "Monotone methods for semilinear parabolic and elliptic equations on
graphs", arXiv:2208.06637 (2022-08-13), https://arxiv.org/abs/2208.06637. Original paper copyright
(c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.WeightedGraph.FormalOperator
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Graph Operators, Subgraph Domains, and Sobolev Spaces (`arxiv-2208.06637`)

Foundational definitions and discrete calculus for finite connected weighted graphs $G = (V, E)$,
subgraph domains $\Omega \subseteq V$ with boundary $\partial \Omega$ and closure
$\bar{\Omega} = \Omega \cup \partial \Omega$, Laplacians $\Delta_V, \Delta_\Omega$, outward normal
derivative $\frac{\partial}{\partial_\Omega n}$, gradient forms $\Gamma, \Gamma_{\bar{\Omega}}$,
drift pairing $\vec{b} \cdot \nabla u$, Neumann Kron reduction, discrete Sobolev Hilbert spaces
$H^1(V)$ and $H_0^1(\bar{\Omega})$, and parabolic regularity spaces $C^0, C^1, L^1$.

## Main declarations

- **Graphs & domains**: `IsWeightedGraph`, `IsWeightedGraph.isGraphWeight`,
  `IsWeightedGraph.supportGraph_eq`, `vertexBoundary`, `subgraphClosure`, `IsSubgraphDomain`.
- **Operators**: `laplacianV`, `laplacianOmega`, `normalDeriv`, `gradForm`, `gradFormOmega`,
  `gradNorm`, `gradNormOmega`, `gradDot`, `graphIntegral`, `BoundaryCondition`, `boundaryOp`.
- **Green, Cauchy–Schwarz, extrema**: `gradForm_sq_le`, `abs_gradDot_le`,
  `graphIntegral_mul_laplacianV_eq_neg_gradForm`, `graphIntegral_mul_laplacianV_symm`,
  `green_first_omega`, `green_second_omega`, `graphIntegral_mul_laplacianOmega_symm_of_boundary`,
  `laplacianV_nonneg_of_isMin`, `laplacianOmega_nonneg_of_isMin`, `normalDeriv_neg_of_lt_min`,
  `gradDot_nonneg_of_isMin`.
- **Neumann Kron reduction**: `boundaryDeg`, `boundaryDeg_pos`, `neumannWeight`,
  `neumannSupportGraph`, `isWeightedGraph_neumannSupportGraph`, `neumannLift`,
  `normalDeriv_neumannLift`, `laplacianOmega_neumannLift`, `eq_neumannLift_of_normalDeriv_eq`.
- **Sobolev & regularity**: `H1GraphSpace`, `H01SubgraphSpace`, `IsParabolicC0`, `IsParabolicC1`,
  `IsParabolicL1`.

## Source correspondence

Section 2.1, Section 3.2–3.3, and Section 4.2 of
`sx1f.tex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_06637

open SimpleGraph
open scoped InnerProductSpace

/-! ### Finite Connected Weighted Graphs and Subgraph Domains -/

section WeightedGraphs

variable {V : Type*} {G : SimpleGraph V} {ω : V → V → ℝ} {μ : V → ℝ}

/-- A connected simple graph `G` with symmetric nonnegative edge weights `ω` supported on edges of
`G` and strictly positive vertex measure `μ`. -/
def IsWeightedGraph (G : SimpleGraph V) (ω : V → V → ℝ) (μ : V → ℝ) : Prop :=
  G.Connected ∧ (∀ x y, 0 ≤ ω x y) ∧ (∀ x y, ω x y = ω y x) ∧
    (∀ x y, 0 < ω x y ↔ G.Adj x y) ∧ (∀ x, 0 < μ x)

lemma isWeightedGraph_def (G : SimpleGraph V) (ω : V → V → ℝ) (μ : V → ℝ) :
    IsWeightedGraph G ω μ = (G.Connected ∧ (∀ x y, 0 ≤ ω x y) ∧ (∀ x y, ω x y = ω y x) ∧
      (∀ x y, 0 < ω x y ↔ G.Adj x y) ∧ (∀ x, 0 < μ x)) := rfl
@[simp, grind =] lemma isWeightedGraph_iff (G : SimpleGraph V) (ω : V → V → ℝ) (μ : V → ℝ) :
    IsWeightedGraph G ω μ ↔ G.Connected ∧ (∀ x y, 0 ≤ ω x y) ∧ (∀ x y, ω x y = ω y x) ∧
      (∀ x y, 0 < ω x y ↔ G.Adj x y) ∧ (∀ x, 0 < μ x) := Iff.rfl
lemma IsWeightedGraph.connected (h : IsWeightedGraph G ω μ) : G.Connected := h.1
lemma IsWeightedGraph.nonneg (h : IsWeightedGraph G ω μ) (x y : V) : 0 ≤ ω x y := h.2.1 x y
lemma IsWeightedGraph.symm (h : IsWeightedGraph G ω μ) (x y : V) : ω x y = ω y x := h.2.2.1 x y
lemma IsWeightedGraph.pos_iff (h : IsWeightedGraph G ω μ) (x y : V) :
    0 < ω x y ↔ G.Adj x y := h.2.2.2.1 x y
lemma IsWeightedGraph.pos_of_adj (h : IsWeightedGraph G ω μ) {x y : V} (hadj : G.Adj x y) :
    0 < ω x y := (h.pos_iff x y).mpr hadj
lemma IsWeightedGraph.adj_of_pos (h : IsWeightedGraph G ω μ) {x y : V} (hpos : 0 < ω x y) :
    G.Adj x y := (h.pos_iff x y).mp hpos
lemma IsWeightedGraph.diag_zero (h : IsWeightedGraph G ω μ) (x : V) : ω x x = 0 :=
  le_antisymm (not_lt.mp fun hp ↦ G.loopless.irrefl x (h.adj_of_pos hp)) (h.nonneg x x)
lemma IsWeightedGraph.zero_of_not_adj (h : IsWeightedGraph G ω μ) {x y : V} (hn : ¬ G.Adj x y) :
    ω x y = 0 := le_antisymm (not_lt.mp fun hp ↦ hn (h.adj_of_pos hp)) (h.nonneg x y)
lemma IsWeightedGraph.mu_pos (h : IsWeightedGraph G ω μ) (x : V) : 0 < μ x := h.2.2.2.2 x

/-- Bridge from `IsWeightedGraph` on a finite vertex type to `WeightedGraph.IsGraphWeight`. -/
lemma IsWeightedGraph.isGraphWeight [Finite V] (h : IsWeightedGraph G ω μ) :
    _root_.WeightedGraph.IsGraphWeight ω := by
  have : Fintype V := Fintype.ofFinite V
  exact (_root_.WeightedGraph.isGraphWeight_iff ω).mpr ⟨h.nonneg, h.symm, h.diag_zero,
    fun _ ↦ summable_of_ne_finset_zero (s := Finset.univ) fun y hy ↦ (hy (Finset.mem_univ y)).elim⟩

/-- On a finite vertex type, the support graph of the edge weight `ω` recovers `G`. -/
theorem IsWeightedGraph.supportGraph_eq [Finite V] (h : IsWeightedGraph G ω μ) :
    _root_.WeightedGraph.supportGraph ω h.isGraphWeight = G := by
  ext x y; rw [_root_.WeightedGraph.supportGraph_adj, h.pos_iff]

variable [Fintype V]

/-- The vertex boundary $\partial \Omega$ of `Ω`: vertices outside `Ω` adjacent to `Ω`. -/
noncomputable def vertexBoundary (G : SimpleGraph V) (Ω : Finset V) : Finset V := by
  classical exact Finset.univ.filter (fun z ↦ z ∉ Ω ∧ ∃ y ∈ Ω, G.Adj z y)

lemma vertexBoundary_def (G : SimpleGraph V) (Ω : Finset V) : vertexBoundary G Ω =
    (by classical exact Finset.univ.filter (fun z ↦ z ∉ Ω ∧ ∃ y ∈ Ω, G.Adj z y)) := rfl
@[simp, grind =] lemma mem_vertexBoundary_iff (G : SimpleGraph V) (Ω : Finset V) (z : V) :
    z ∈ vertexBoundary G Ω ↔ z ∉ Ω ∧ ∃ y ∈ Ω, G.Adj z y := by classical simp [vertexBoundary_def]

/-- The subgraph closure $\bar{\Omega} = \Omega \cup \partial \Omega$. -/
noncomputable def subgraphClosure (G : SimpleGraph V) (Ω : Finset V) : Finset V := by
  classical exact Ω ∪ vertexBoundary G Ω

lemma subgraphClosure_def (G : SimpleGraph V) (Ω : Finset V) :
    subgraphClosure G Ω = (by classical exact Ω ∪ vertexBoundary G Ω) := rfl
@[simp, grind =] lemma mem_subgraphClosure_iff (G : SimpleGraph V) (Ω : Finset V) (x : V) :
    x ∈ subgraphClosure G Ω ↔ x ∈ Ω ∨ x ∈ vertexBoundary G Ω := by
  classical simp [subgraphClosure_def]
lemma subset_subgraphClosure (G : SimpleGraph V) (Ω : Finset V) :
    Ω ⊆ subgraphClosure G Ω := fun _ hx ↦ (mem_subgraphClosure_iff G Ω _).mpr (Or.inl hx)
lemma vertexBoundary_subset_subgraphClosure (G : SimpleGraph V) (Ω : Finset V) :
    vertexBoundary G Ω ⊆ subgraphClosure G Ω := fun _ hz ↦
  (mem_subgraphClosure_iff G Ω _).mpr (Or.inr hz)
lemma disjoint_vertexBoundary (G : SimpleGraph V) (Ω : Finset V) :
    Disjoint Ω (vertexBoundary G Ω) :=
  Finset.disjoint_left.mpr fun _ hx hz ↦ ((mem_vertexBoundary_iff G Ω _).mp hz).1 hx
lemma mem_subgraphClosure_of_adj {Ω : Finset V} {x y : V} (hx : x ∈ Ω) (hadj : G.Adj x y) :
    y ∈ subgraphClosure G Ω := by
  rw [mem_subgraphClosure_iff, mem_vertexBoundary_iff]
  by_cases hy : y ∈ Ω <;> [exact Or.inl hy; exact Or.inr ⟨hy, x, hx, hadj.symm⟩]

/-- A nonempty induced connected subgraph domain `Ω` with nonempty vertex boundary `∂Ω`. -/
def IsSubgraphDomain (G : SimpleGraph V) (Ω : Finset V) : Prop :=
  (vertexBoundary G Ω).Nonempty ∧ (G.induce (Ω : Set V)).Connected

lemma isSubgraphDomain_def (G : SimpleGraph V) (Ω : Finset V) : IsSubgraphDomain G Ω =
    ((vertexBoundary G Ω).Nonempty ∧ (G.induce (Ω : Set V)).Connected) := rfl
@[simp, grind =] lemma isSubgraphDomain_iff (G : SimpleGraph V) (Ω : Finset V) :
    IsSubgraphDomain G Ω ↔ (vertexBoundary G Ω).Nonempty ∧ (G.induce (Ω : Set V)).Connected :=
  Iff.rfl
lemma IsSubgraphDomain.boundary_nonempty {Ω : Finset V} (h : IsSubgraphDomain G Ω) :
    (vertexBoundary G Ω).Nonempty := h.1
lemma IsSubgraphDomain.connected {Ω : Finset V} (h : IsSubgraphDomain G Ω) :
    (G.induce (Ω : Set V)).Connected := h.2
lemma IsSubgraphDomain.nonempty {Ω : Finset V} (h : IsSubgraphDomain G Ω) : Ω.Nonempty :=
  let ⟨x⟩ := h.connected.nonempty; ⟨x.1, x.2⟩
lemma IsSubgraphDomain.closure_nonempty {Ω : Finset V} (h : IsSubgraphDomain G Ω) :
    (subgraphClosure G Ω).Nonempty := h.nonempty.mono (subset_subgraphClosure G Ω)

end WeightedGraphs

/-! ### Discrete Operators and Boundary Conditions -/

section SumHelpers

variable {V : Type*}

private lemma sum_diff_mul_add (s : Finset V) (c u v : V → ℝ) (x : V) :
    ∑ y ∈ s, ((u + v) y - (u + v) x) * c y =
      ∑ y ∈ s, (u y - u x) * c y + ∑ y ∈ s, (v y - v x) * c y := by
  rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by simp; ring
private lemma sum_diff_mul_neg (s : Finset V) (c u : V → ℝ) (x : V) :
    ∑ y ∈ s, ((-u) y - (-u) x) * c y = -∑ y ∈ s, (u y - u x) * c y := by
  rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by simp; ring
private lemma sum_diff_mul_smul (s : Finset V) (c : V → ℝ) (r : ℝ) (u : V → ℝ) (x : V) :
    ∑ y ∈ s, ((r • u) y - (r • u) x) * c y = r * ∑ y ∈ s, (u y - u x) * c y := by
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp; ring
private lemma sum_bilin_add_left (s : Finset V) (a : ℝ) (w : V → ℝ) (u₁ u₂ v : V → ℝ) (x : V) :
    a * ∑ y ∈ s, w y * ((u₁ + u₂) y - (u₁ + u₂) x) * (v y - v x) =
      a * ∑ y ∈ s, w y * (u₁ y - u₁ x) * (v y - v x) +
        a * ∑ y ∈ s, w y * (u₂ y - u₂ x) * (v y - v x) := by
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by simp; ring
private lemma sum_bilin_neg_left (s : Finset V) (a : ℝ) (w : V → ℝ) (u v : V → ℝ) (x : V) :
    a * ∑ y ∈ s, w y * ((-u) y - (-u) x) * (v y - v x) =
      -(a * ∑ y ∈ s, w y * (u y - u x) * (v y - v x)) := by
  rw [← mul_neg, ← Finset.sum_neg_distrib]; congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by simp; ring
private lemma sum_bilin_smul_left (s : Finset V) (a : ℝ) (w : V → ℝ) (c : ℝ) (u v : V → ℝ)
    (x : V) : a * ∑ y ∈ s, w y * ((c • u) y - (c • u) x) * (v y - v x) =
      c * (a * ∑ y ∈ s, w y * (u y - u x) * (v y - v x)) := by
  rw [← mul_assoc, mul_comm c a, mul_assoc]; congr 1; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp; ring

end SumHelpers

section LocalOperators

variable {V : Type*} {Ω : Finset V} {ω : V → V → ℝ} {μ : V → ℝ}

/-- The outward normal derivative $\frac{\partial u}{\partial_\Omega n}(z) = \sum_{y \in \Omega}
(u(z) - u(y)) \frac{\omega_{zy}}{\mu(z)}$. -/
noncomputable def normalDeriv (Ω : Finset V) (ω : V → V → ℝ) (μ : V → ℝ) (u : V → ℝ)
    (z : V) : ℝ := ∑ y ∈ Ω, (u z - u y) * (ω z y / μ z)

lemma normalDeriv_def (Ω : Finset V) (ω : V → V → ℝ) (μ : V → ℝ) (u : V → ℝ) (z : V) :
    normalDeriv Ω ω μ u z = ∑ y ∈ Ω, (u z - u y) * (ω z y / μ z) := rfl
@[simp, grind =] lemma normalDeriv_zero (z : V) : normalDeriv Ω ω μ 0 z = 0 := by
  simp [normalDeriv_def]
@[simp] lemma normalDeriv_const (c : ℝ) (z : V) : normalDeriv Ω ω μ (fun _ ↦ c) z = 0 := by
  simp [normalDeriv_def]
lemma normalDeriv_add (u v : V → ℝ) (z : V) :
    normalDeriv Ω ω μ (u + v) z = normalDeriv Ω ω μ u z + normalDeriv Ω ω μ v z := by
  simp only [normalDeriv_def, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
lemma normalDeriv_neg (u : V → ℝ) (z : V) : normalDeriv Ω ω μ (-u) z = -normalDeriv Ω ω μ u z := by
  simp only [normalDeriv_def, Pi.neg_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
lemma normalDeriv_sub (u v : V → ℝ) (z : V) :
    normalDeriv Ω ω μ (u - v) z = normalDeriv Ω ω μ u z - normalDeriv Ω ω μ v z := by
  rw [sub_eq_add_neg, normalDeriv_add, normalDeriv_neg, sub_eq_add_neg]
lemma normalDeriv_smul (c : ℝ) (u : V → ℝ) (z : V) :
    normalDeriv Ω ω μ (c • u) z = c * normalDeriv Ω ω μ u z := by
  simp only [normalDeriv_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The discrete integral $\int_S u\, d\mu = \sum_{x \in S} \mu(x) u(x)$. -/
def graphIntegral (μ : V → ℝ) (S : Finset V) (u : V → ℝ) : ℝ := ∑ x ∈ S, μ x * u x

lemma graphIntegral_def (μ : V → ℝ) (S : Finset V) (u : V → ℝ) :
    graphIntegral μ S u = ∑ x ∈ S, μ x * u x := rfl
@[simp, grind =] lemma graphIntegral_empty (u : V → ℝ) : graphIntegral μ ∅ u = 0 := by
  simp [graphIntegral_def]
@[simp, grind =] lemma graphIntegral_zero (S : Finset V) : graphIntegral μ S 0 = 0 := by
  simp [graphIntegral_def]
lemma graphIntegral_add (S : Finset V) (u v : V → ℝ) :
    graphIntegral μ S (u + v) = graphIntegral μ S u + graphIntegral μ S v := by
  simp only [graphIntegral_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]
lemma graphIntegral_neg (S : Finset V) (u : V → ℝ) :
    graphIntegral μ S (-u) = -graphIntegral μ S u := by
  simp only [graphIntegral_def, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
lemma graphIntegral_sub (S : Finset V) (u v : V → ℝ) :
    graphIntegral μ S (u - v) = graphIntegral μ S u - graphIntegral μ S v := by
  rw [sub_eq_add_neg, graphIntegral_add, graphIntegral_neg, sub_eq_add_neg]
lemma graphIntegral_smul (S : Finset V) (c : ℝ) (u : V → ℝ) :
    graphIntegral μ S (c • u) = c * graphIntegral μ S u := by
  simp only [graphIntegral_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
lemma graphIntegral_nonneg {S : Finset V} {u : V → ℝ} (hμ : ∀ x ∈ S, 0 ≤ μ x)
    (hu : ∀ x ∈ S, 0 ≤ u x) : 0 ≤ graphIntegral μ S u :=
  Finset.sum_nonneg fun x hx ↦ mul_nonneg (hμ x hx) (hu x hx)
lemma graphIntegral_congr {S : Finset V} {u v : V → ℝ} (huv : ∀ x ∈ S, u x = v x) :
    graphIntegral μ S u = graphIntegral μ S v := Finset.sum_congr rfl fun x hx ↦ by rw [huv x hx]
lemma graphIntegral_eq_zero_iff {S : Finset V} {u : V → ℝ} (hμ : ∀ x ∈ S, 0 < μ x)
    (hu : ∀ x ∈ S, 0 ≤ u x) : graphIntegral μ S u = 0 ↔ ∀ x ∈ S, u x = 0 := by
  rw [graphIntegral_def, Finset.sum_eq_zero_iff_of_nonneg fun x hx ↦
    mul_nonneg (hμ x hx).le (hu x hx)]
  exact ⟨fun h x hx ↦ (mul_eq_zero.mp (h x hx)).resolve_left (hμ x hx).ne',
    fun h x hx ↦ by rw [h x hx, mul_zero]⟩

/-- Boundary condition selector: Dirichlet (`u`) or Neumann (`normalDeriv`). -/
inductive BoundaryCondition | dirichlet | neumann deriving DecidableEq

/-- The boundary operator $\mathcal{B}[u](z)$ at $z \in \partial \Omega$. -/
noncomputable def boundaryOp (bc : BoundaryCondition) (Ω : Finset V) (ω : V → V → ℝ)
    (μ : V → ℝ) (u : V → ℝ) (z : V) : ℝ :=
  match bc with | .dirichlet => u z | .neumann => normalDeriv Ω ω μ u z

lemma boundaryOp_def (bc : BoundaryCondition) (Ω : Finset V) (ω : V → V → ℝ) (μ : V → ℝ)
    (u : V → ℝ) (z : V) : boundaryOp bc Ω ω μ u z =
      match bc with | .dirichlet => u z | .neumann => normalDeriv Ω ω μ u z := rfl
@[simp, grind =] lemma boundaryOp_dirichlet (u : V → ℝ) (z : V) :
    boundaryOp .dirichlet Ω ω μ u z = u z := rfl
@[simp, grind =] lemma boundaryOp_neumann (u : V → ℝ) (z : V) :
    boundaryOp .neumann Ω ω μ u z = normalDeriv Ω ω μ u z := rfl
@[simp, grind =] lemma boundaryOp_zero (bc : BoundaryCondition) (z : V) :
    boundaryOp bc Ω ω μ 0 z = 0 := by cases bc <;> simp
lemma boundaryOp_add (bc : BoundaryCondition) (u v : V → ℝ) (z : V) :
    boundaryOp bc Ω ω μ (u + v) z = boundaryOp bc Ω ω μ u z + boundaryOp bc Ω ω μ v z := by
  cases bc <;> [simp [Pi.add_apply]; exact normalDeriv_add u v z]
lemma boundaryOp_neg (bc : BoundaryCondition) (u : V → ℝ) (z : V) :
    boundaryOp bc Ω ω μ (-u) z = -boundaryOp bc Ω ω μ u z := by
  cases bc <;> [simp [Pi.neg_apply]; exact normalDeriv_neg u z]
lemma boundaryOp_sub (bc : BoundaryCondition) (u v : V → ℝ) (z : V) :
    boundaryOp bc Ω ω μ (u - v) z = boundaryOp bc Ω ω μ u z - boundaryOp bc Ω ω μ v z := by
  rw [sub_eq_add_neg, boundaryOp_add, boundaryOp_neg, sub_eq_add_neg]
lemma boundaryOp_smul (bc : BoundaryCondition) (c : ℝ) (u : V → ℝ) (z : V) :
    boundaryOp bc Ω ω μ (c • u) z = c * boundaryOp bc Ω ω μ u z := by
  cases bc <;> [simp [Pi.smul_apply, smul_eq_mul]; exact normalDeriv_smul c u z]

end LocalOperators

section GlobalOperators

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {Ω : Finset V} {ω : V → V → ℝ} {μ : V → ℝ}

/-- The global $\omega$-Laplacian $\Delta_V u(x) = \sum_{y \in V} (u(y) - u(x))
\frac{\omega_{yx}}{\mu(x)}$. -/
noncomputable def laplacianV (ω : V → V → ℝ) (μ : V → ℝ) (u : V → ℝ) (x : V) : ℝ :=
  ∑ y : V, (u y - u x) * (ω y x / μ x)

lemma laplacianV_def (ω : V → V → ℝ) (μ : V → ℝ) (u : V → ℝ) (x : V) :
    laplacianV ω μ u x = ∑ y : V, (u y - u x) * (ω y x / μ x) := rfl
@[simp, grind =] lemma laplacianV_zero (x : V) : laplacianV ω μ 0 x = 0 := by simp [laplacianV_def]
@[simp] lemma laplacianV_const (c : ℝ) (x : V) : laplacianV ω μ (fun _ ↦ c) x = 0 := by
  simp [laplacianV_def]
lemma laplacianV_add (u v : V → ℝ) (x : V) :
    laplacianV ω μ (u + v) x = laplacianV ω μ u x + laplacianV ω μ v x :=
  sum_diff_mul_add Finset.univ (fun y ↦ ω y x / μ x) u v x
lemma laplacianV_neg (u : V → ℝ) (x : V) : laplacianV ω μ (-u) x = -laplacianV ω μ u x :=
  sum_diff_mul_neg Finset.univ (fun y ↦ ω y x / μ x) u x
lemma laplacianV_sub (u v : V → ℝ) (x : V) :
    laplacianV ω μ (u - v) x = laplacianV ω μ u x - laplacianV ω μ v x := by
  rw [sub_eq_add_neg, laplacianV_add, laplacianV_neg, sub_eq_add_neg]
lemma laplacianV_smul (c : ℝ) (u : V → ℝ) (x : V) :
    laplacianV ω μ (c • u) x = c * laplacianV ω μ u x :=
  sum_diff_mul_smul Finset.univ (fun y ↦ ω y x / μ x) c u x

/-- The subgraph $\omega$-Laplacian $\Delta_\Omega u(x) = \sum_{y \in \bar{\Omega}}
(u(y) - u(x)) \frac{\omega_{yx}}{\mu(x)}$. -/
noncomputable def laplacianOmega (G : SimpleGraph V) (Ω : Finset V) (ω : V → V → ℝ)
    (μ : V → ℝ) (u : V → ℝ) (x : V) : ℝ :=
  ∑ y ∈ subgraphClosure G Ω, (u y - u x) * (ω y x / μ x)

lemma laplacianOmega_def (G : SimpleGraph V) (Ω : Finset V) (ω : V → V → ℝ) (μ : V → ℝ)
    (u : V → ℝ) (x : V) :
    laplacianOmega G Ω ω μ u x = ∑ y ∈ subgraphClosure G Ω, (u y - u x) * (ω y x / μ x) := rfl
@[simp, grind =] lemma laplacianOmega_zero (x : V) : laplacianOmega G Ω ω μ 0 x = 0 := by
  simp [laplacianOmega_def]
@[simp] lemma laplacianOmega_const (c : ℝ) (x : V) :
    laplacianOmega G Ω ω μ (fun _ ↦ c) x = 0 := by simp [laplacianOmega_def]
lemma laplacianOmega_add (u v : V → ℝ) (x : V) :
    laplacianOmega G Ω ω μ (u + v) x = laplacianOmega G Ω ω μ u x + laplacianOmega G Ω ω μ v x :=
  sum_diff_mul_add (subgraphClosure G Ω) (fun y ↦ ω y x / μ x) u v x
lemma laplacianOmega_neg (u : V → ℝ) (x : V) :
    laplacianOmega G Ω ω μ (-u) x = -laplacianOmega G Ω ω μ u x :=
  sum_diff_mul_neg (subgraphClosure G Ω) (fun y ↦ ω y x / μ x) u x
lemma laplacianOmega_sub (u v : V → ℝ) (x : V) :
    laplacianOmega G Ω ω μ (u - v) x = laplacianOmega G Ω ω μ u x - laplacianOmega G Ω ω μ v x := by
  rw [sub_eq_add_neg, laplacianOmega_add, laplacianOmega_neg, sub_eq_add_neg]
lemma laplacianOmega_smul (c : ℝ) (u : V → ℝ) (x : V) :
    laplacianOmega G Ω ω μ (c • u) x = c * laplacianOmega G Ω ω μ u x :=
  sum_diff_mul_smul (subgraphClosure G Ω) (fun y ↦ ω y x / μ x) c u x
lemma laplacianOmega_congr {u v : V → ℝ} {x : V} (hx : x ∈ subgraphClosure G Ω)
    (huv : ∀ y ∈ subgraphClosure G Ω, u y = v y) :
    laplacianOmega G Ω ω μ u x = laplacianOmega G Ω ω μ v x :=
  Finset.sum_congr rfl fun y hy ↦ by rw [huv y hy, huv x hx]

/-- On interior vertices `x ∈ Ω`, `laplacianOmega` agrees with `laplacianV`. -/
theorem laplacianOmega_eq_laplacianV (hG : IsWeightedGraph G ω μ) (u : V → ℝ) {x : V}
    (hx : x ∈ Ω) : laplacianOmega G Ω ω μ u x = laplacianV ω μ u x := by
  rw [laplacianOmega_def, laplacianV_def]
  refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy ↦ ?_
  rw [hG.symm y x, hG.zero_of_not_adj (fun h ↦ hy (mem_subgraphClosure_of_adj hx h)),
    zero_div, mul_zero]

/-- The discrete gradient form $\Gamma(u, v)(x) = \frac{1}{2 \mu(x)} \sum_{y \in V}
\omega_{xy} (u(y) - u(x))(v(y) - v(x))$. -/
noncomputable def gradForm (ω : V → V → ℝ) (μ : V → ℝ) (u v : V → ℝ) (x : V) : ℝ :=
  (1 / (2 * μ x)) * ∑ y : V, ω x y * (u y - u x) * (v y - v x)

lemma gradForm_def (ω : V → V → ℝ) (μ : V → ℝ) (u v : V → ℝ) (x : V) :
    gradForm ω μ u v x = (1 / (2 * μ x)) * ∑ y : V, ω x y * (u y - u x) * (v y - v x) := rfl
lemma gradForm_symm (u v : V → ℝ) (x : V) : gradForm ω μ u v x = gradForm ω μ v u x := by
  simp only [gradForm_def]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
@[simp, grind =] lemma gradForm_zero_left (v : V → ℝ) (x : V) : gradForm ω μ 0 v x = 0 := by
  simp [gradForm_def]
@[simp, grind =] lemma gradForm_zero_right (u : V → ℝ) (x : V) : gradForm ω μ u 0 x = 0 := by
  simp [gradForm_def]
lemma gradForm_add_left (u₁ u₂ v : V → ℝ) (x : V) :
    gradForm ω μ (u₁ + u₂) v x = gradForm ω μ u₁ v x + gradForm ω μ u₂ v x :=
  sum_bilin_add_left Finset.univ (1 / (2 * μ x)) (ω x) u₁ u₂ v x
lemma gradForm_add_right (u v₁ v₂ : V → ℝ) (x : V) :
    gradForm ω μ u (v₁ + v₂) x = gradForm ω μ u v₁ x + gradForm ω μ u v₂ x := by
  rw [gradForm_symm, gradForm_add_left, gradForm_symm u v₁, gradForm_symm u v₂]
lemma gradForm_neg_left (u v : V → ℝ) (x : V) : gradForm ω μ (-u) v x = -gradForm ω μ u v x :=
  sum_bilin_neg_left Finset.univ (1 / (2 * μ x)) (ω x) u v x
lemma gradForm_sub_left (u₁ u₂ v : V → ℝ) (x : V) :
    gradForm ω μ (u₁ - u₂) v x = gradForm ω μ u₁ v x - gradForm ω μ u₂ v x := by
  rw [sub_eq_add_neg, gradForm_add_left, gradForm_neg_left, sub_eq_add_neg]
lemma gradForm_smul_left (c : ℝ) (u v : V → ℝ) (x : V) :
    gradForm ω μ (c • u) v x = c * gradForm ω μ u v x :=
  sum_bilin_smul_left Finset.univ (1 / (2 * μ x)) (ω x) c u v x
lemma gradForm_smul_right (c : ℝ) (u v : V → ℝ) (x : V) :
    gradForm ω μ u (c • v) x = c * gradForm ω μ u v x := by
  rw [gradForm_symm, gradForm_smul_left, gradForm_symm]
lemma gradForm_nonneg (hG : IsWeightedGraph G ω μ) (u : V → ℝ) (x : V) :
    0 ≤ gradForm ω μ u u x := by
  rw [gradForm_def]
  refine mul_nonneg (by positivity [hG.mu_pos x]) (Finset.sum_nonneg fun y _ ↦ ?_)
  rw [show ω x y * (u y - u x) * (u y - u x) = ω x y * (u y - u x) ^ 2 by ring]
  exact mul_nonneg (hG.nonneg x y) (sq_nonneg _)

/-- The domain-restricted gradient form $\Gamma_{\bar{\Omega}}(u, v)(x)$, summing over edges
incident to `Ω`. -/
noncomputable def gradFormOmega (G : SimpleGraph V) (Ω : Finset V) (ω : V → V → ℝ)
    (μ : V → ℝ) (u v : V → ℝ) (x : V) : ℝ := by
  classical exact (1 / (2 * μ x)) * ∑ y ∈ subgraphClosure G Ω,
    (if x ∈ Ω ∨ y ∈ Ω then ω x y else 0) * (u y - u x) * (v y - v x)

lemma gradFormOmega_def (G : SimpleGraph V) (Ω : Finset V) (ω : V → V → ℝ) (μ : V → ℝ)
    (u v : V → ℝ) (x : V) : gradFormOmega G Ω ω μ u v x = (by
      classical exact (1 / (2 * μ x)) * ∑ y ∈ subgraphClosure G Ω,
        (if x ∈ Ω ∨ y ∈ Ω then ω x y else 0) * (u y - u x) * (v y - v x)) := rfl
lemma gradFormOmega_symm (u v : V → ℝ) (x : V) :
    gradFormOmega G Ω ω μ u v x = gradFormOmega G Ω ω μ v u x := by
  classical simp only [gradFormOmega_def]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
@[simp, grind =] lemma gradFormOmega_zero_left (v : V → ℝ) (x : V) :
    gradFormOmega G Ω ω μ 0 v x = 0 := by classical simp [gradFormOmega_def]
@[simp, grind =] lemma gradFormOmega_zero_right (u : V → ℝ) (x : V) :
    gradFormOmega G Ω ω μ u 0 x = 0 := by classical simp [gradFormOmega_def]
lemma gradFormOmega_add_left (u₁ u₂ v : V → ℝ) (x : V) : gradFormOmega G Ω ω μ (u₁ + u₂) v x =
    gradFormOmega G Ω ω μ u₁ v x + gradFormOmega G Ω ω μ u₂ v x := by
  classical
  exact sum_bilin_add_left (subgraphClosure G Ω) (1 / (2 * μ x))
    (fun y ↦ if x ∈ Ω ∨ y ∈ Ω then ω x y else 0) u₁ u₂ v x
lemma gradFormOmega_add_right (u v₁ v₂ : V → ℝ) (x : V) : gradFormOmega G Ω ω μ u (v₁ + v₂) x =
    gradFormOmega G Ω ω μ u v₁ x + gradFormOmega G Ω ω μ u v₂ x := by
  rw [gradFormOmega_symm, gradFormOmega_add_left, gradFormOmega_symm u v₁, gradFormOmega_symm u v₂]
lemma gradFormOmega_neg_left (u v : V → ℝ) (x : V) :
    gradFormOmega G Ω ω μ (-u) v x = -gradFormOmega G Ω ω μ u v x := by
  classical
  exact sum_bilin_neg_left (subgraphClosure G Ω) (1 / (2 * μ x))
    (fun y ↦ if x ∈ Ω ∨ y ∈ Ω then ω x y else 0) u v x
lemma gradFormOmega_sub_left (u₁ u₂ v : V → ℝ) (x : V) : gradFormOmega G Ω ω μ (u₁ - u₂) v x =
    gradFormOmega G Ω ω μ u₁ v x - gradFormOmega G Ω ω μ u₂ v x := by
  rw [sub_eq_add_neg, gradFormOmega_add_left, gradFormOmega_neg_left, sub_eq_add_neg]
lemma gradFormOmega_smul_left (c : ℝ) (u v : V → ℝ) (x : V) :
    gradFormOmega G Ω ω μ (c • u) v x = c * gradFormOmega G Ω ω μ u v x := by
  classical
  exact sum_bilin_smul_left (subgraphClosure G Ω) (1 / (2 * μ x))
    (fun y ↦ if x ∈ Ω ∨ y ∈ Ω then ω x y else 0) c u v x
lemma gradFormOmega_smul_right (c : ℝ) (u v : V → ℝ) (x : V) :
    gradFormOmega G Ω ω μ u (c • v) x = c * gradFormOmega G Ω ω μ u v x := by
  rw [gradFormOmega_symm, gradFormOmega_smul_left, gradFormOmega_symm]
lemma gradFormOmega_nonneg (hG : IsWeightedGraph G ω μ) (u : V → ℝ) (x : V) :
    0 ≤ gradFormOmega G Ω ω μ u u x := by
  classical
  rw [gradFormOmega_def]
  refine mul_nonneg (by positivity [hG.mu_pos x]) (Finset.sum_nonneg fun y _ ↦ ?_)
  rw [show (if x ∈ Ω ∨ y ∈ Ω then ω x y else 0) * (u y - u x) * (u y - u x) =
    (if x ∈ Ω ∨ y ∈ Ω then ω x y else 0) * (u y - u x) ^ 2 by ring]
  exact mul_nonneg (by split_ifs <;> [exact hG.nonneg x y; exact le_rfl]) (sq_nonneg _)
lemma gradForm_eq_gradFormOmega_of_mem (hG : IsWeightedGraph G ω μ) (u v : V → ℝ) {x : V}
    (hx : x ∈ Ω) : gradForm ω μ u v x = gradFormOmega G Ω ω μ u v x := by
  classical rw [gradForm_def, gradFormOmega_def]; congr 1
  have hsub : ∑ y ∈ subgraphClosure G Ω, ω x y * (u y - u x) * (v y - v x) =
      ∑ y : V, ω x y * (u y - u x) * (v y - v x) :=
    Finset.sum_subset (Finset.subset_univ _) fun y _ hy ↦ by
      rw [hG.zero_of_not_adj (fun h ↦ hy (mem_subgraphClosure_of_adj hx h)), zero_mul, zero_mul]
  rw [← hsub]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [hx]

/-- When `u` vanishes outside `Ω`, `gradForm` agrees with `gradFormOmega` everywhere on `V`. -/
theorem gradForm_eq_gradFormOmega_of_zero_boundary (hG : IsWeightedGraph G ω μ) {u : V → ℝ}
    (hu : ∀ z, z ∉ Ω → u z = 0) (v : V → ℝ) (x : V) :
    gradForm ω μ u v x = gradFormOmega G Ω ω μ u v x := by
  classical
  by_cases hx : x ∈ Ω
  · exact gradForm_eq_gradFormOmega_of_mem hG u v hx
  · rw [gradForm_def, gradFormOmega_def]; congr 1
    have hsub : ∑ y ∈ subgraphClosure G Ω, ω x y * (u y - u x) * (v y - v x) =
        ∑ y : V, ω x y * (u y - u x) * (v y - v x) :=
      Finset.sum_subset (Finset.subset_univ _) fun y _ hy ↦ by
        simp [hu y (fun h ↦ hy (subset_subgraphClosure G Ω h)), hu x hx]
    rw [← hsub]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hyΩ : y ∈ Ω
    · simp [hx, hyΩ]
    · simp [hx, hyΩ, hu y hyΩ, hu x hx]

/-- The gradient length $|\nabla u|(x) = \sqrt{\Gamma(u, u)(x)}$. -/
noncomputable def gradNorm (ω : V → V → ℝ) (μ : V → ℝ) (u : V → ℝ) (x : V) : ℝ :=
  Real.sqrt (gradForm ω μ u u x)

lemma gradNorm_def (ω : V → V → ℝ) (μ : V → ℝ) (u : V → ℝ) (x : V) :
    gradNorm ω μ u x = Real.sqrt (gradForm ω μ u u x) := rfl
lemma gradNorm_nonneg (u : V → ℝ) (x : V) : 0 ≤ gradNorm ω μ u x := Real.sqrt_nonneg _
lemma sq_gradNorm (hG : IsWeightedGraph G ω μ) (u : V → ℝ) (x : V) :
    gradNorm ω μ u x ^ 2 = gradForm ω μ u u x := Real.sq_sqrt (gradForm_nonneg hG u x)
@[simp, grind =] lemma gradNorm_zero (x : V) : gradNorm ω μ 0 x = 0 := by simp [gradNorm_def]
lemma gradNorm_smul (c : ℝ) (u : V → ℝ) (x : V) :
    gradNorm ω μ (c • u) x = |c| * gradNorm ω μ u x := by
  rw [gradNorm_def, gradForm_smul_left, gradForm_smul_right, ← mul_assoc, ← sq,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, gradNorm_def]

/-- The domain-restricted gradient length $|\nabla_{\bar{\Omega}} u|(x) =
\sqrt{\Gamma_{\bar{\Omega}}(u, u)(x)}$. -/
noncomputable def gradNormOmega (G : SimpleGraph V) (Ω : Finset V) (ω : V → V → ℝ) (μ : V → ℝ)
    (u : V → ℝ) (x : V) : ℝ := Real.sqrt (gradFormOmega G Ω ω μ u u x)

lemma gradNormOmega_def (G : SimpleGraph V) (Ω : Finset V) (ω : V → V → ℝ) (μ : V → ℝ)
    (u : V → ℝ) (x : V) :
    gradNormOmega G Ω ω μ u x = Real.sqrt (gradFormOmega G Ω ω μ u u x) := rfl
lemma gradNormOmega_nonneg (u : V → ℝ) (x : V) : 0 ≤ gradNormOmega G Ω ω μ u x := Real.sqrt_nonneg _
lemma sq_gradNormOmega (hG : IsWeightedGraph G ω μ) (u : V → ℝ) (x : V) :
    gradNormOmega G Ω ω μ u x ^ 2 = gradFormOmega G Ω ω μ u u x :=
  Real.sq_sqrt (gradFormOmega_nonneg hG u x)
@[simp, grind =] lemma gradNormOmega_zero (x : V) : gradNormOmega G Ω ω μ 0 x = 0 := by
  simp [gradNormOmega_def]
lemma gradNormOmega_smul (c : ℝ) (u : V → ℝ) (x : V) :
    gradNormOmega G Ω ω μ (c • u) x = |c| * gradNormOmega G Ω ω μ u x := by
  rw [gradNormOmega_def, gradFormOmega_smul_left, gradFormOmega_smul_right, ← mul_assoc, ← sq,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, gradNormOmega_def]

/-- The drift pairing $\vec{b} \cdot \nabla u(x) = \sum_{y \in V} b(y) (u(y) - u(x))
\sqrt{\frac{\omega_{xy}}{2 \mu(x)}}$. -/
noncomputable def gradDot (ω : V → V → ℝ) (μ : V → ℝ) (b u : V → ℝ) (x : V) : ℝ :=
  ∑ y : V, b y * (u y - u x) * Real.sqrt (ω x y / (2 * μ x))

lemma gradDot_def (ω : V → V → ℝ) (μ : V → ℝ) (b u : V → ℝ) (x : V) :
    gradDot ω μ b u x = ∑ y : V, b y * (u y - u x) * Real.sqrt (ω x y / (2 * μ x)) := rfl
@[simp, grind =] lemma gradDot_zero_left (u : V → ℝ) (x : V) : gradDot ω μ 0 u x = 0 := by
  simp [gradDot_def]
@[simp, grind =] lemma gradDot_zero_right (b : V → ℝ) (x : V) : gradDot ω μ b 0 x = 0 := by
  simp [gradDot_def]
@[simp] lemma gradDot_const_right (b : V → ℝ) (c : ℝ) (x : V) :
    gradDot ω μ b (fun _ ↦ c) x = 0 := by simp [gradDot_def]
lemma gradDot_add_right (b u v : V → ℝ) (x : V) :
    gradDot ω μ b (u + v) x = gradDot ω μ b u x + gradDot ω μ b v x := by
  simp only [gradDot_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp; ring
lemma gradDot_neg_right (b u : V → ℝ) (x : V) : gradDot ω μ b (-u) x = -gradDot ω μ b u x := by
  simp only [gradDot_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp; ring
lemma gradDot_sub_right (b u v : V → ℝ) (x : V) :
    gradDot ω μ b (u - v) x = gradDot ω μ b u x - gradDot ω μ b v x := by
  rw [sub_eq_add_neg, gradDot_add_right, gradDot_neg_right, sub_eq_add_neg]
lemma gradDot_smul_right (b : V → ℝ) (c : ℝ) (u : V → ℝ) (x : V) :
    gradDot ω μ b (c • u) x = c * gradDot ω μ b u x := by
  simp only [gradDot_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp; ring

end GlobalOperators

/-! ### Cauchy–Schwarz, Green's Identities, and Extremum Lemmas -/

section GreenAndExtrema

variable {V : Type*} {G : SimpleGraph V} {ω : V → V → ℝ} {μ : V → ℝ}

private lemma weighted_sum_mul_sq_le (s : Finset V) (w : V → ℝ) (hw : ∀ y ∈ s, 0 ≤ w y)
    (m : ℝ) (hm : 0 ≤ m) (u v : V → ℝ) (x : V) :
    ((1 / (2 * m)) * ∑ y ∈ s, w y * (u y - u x) * (v y - v x)) ^ 2 ≤
      ((1 / (2 * m)) * ∑ y ∈ s, w y * (u y - u x) * (u y - u x)) *
        ((1 / (2 * m)) * ∑ y ∈ s, w y * (v y - v x) * (v y - v x)) := by
  let a : V → ℝ := fun y ↦ Real.sqrt (w y / (2 * m)) * (u y - u x)
  let b : V → ℝ := fun y ↦ Real.sqrt (w y / (2 * m)) * (v y - v x)
  have ht : ∀ f g : V → ℝ, ∑ y ∈ s, (Real.sqrt (w y / (2 * m)) * (f y - f x)) *
        (Real.sqrt (w y / (2 * m)) * (g y - g x)) =
      (1 / (2 * m)) * ∑ y ∈ s, w y * (f y - f x) * (g y - g x) := fun f g ↦ by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hsq : Real.sqrt (w y / (2 * m)) ^ 2 = w y / (2 * m) :=
      Real.sq_sqrt (div_nonneg (hw y hy) (by positivity))
    calc (Real.sqrt (w y / (2 * m)) * (f y - f x)) * (Real.sqrt (w y / (2 * m)) * (g y - g x))
        = Real.sqrt (w y / (2 * m)) ^ 2 * ((f y - f x) * (g y - g x)) := by ring
      _ = 1 / (2 * m) * (w y * (f y - f x) * (g y - g x)) := by rw [hsq]; ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s a b
  simpa only [a, b, pow_two, ht u v, ht u u, ht v v] using hcs

private lemma sum_symm_diff_mul_eq (s : Finset V) (c : V → V → ℝ)
    (hc : ∀ x y, c x y = c y x) (u v : V → ℝ) :
    (1 / 2 : ℝ) * ∑ x ∈ s, ∑ y ∈ s, c x y * (u y - u x) * (v y - v x) =
      -∑ x ∈ s, ∑ y ∈ s, c x y * (u y - u x) * v x := by
  have hswap : ∑ x ∈ s, ∑ y ∈ s, c x y * (u y - u x) * v y =
      -∑ x ∈ s, ∑ y ∈ s, c x y * (u y - u x) * v x := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun y _ ↦ by rw [hc x y]; ring
  have hsplit : ∑ x ∈ s, ∑ y ∈ s, c x y * (u y - u x) * (v y - v x) =
      (∑ x ∈ s, ∑ y ∈ s, c x y * (u y - u x) * v y) -
        ∑ x ∈ s, ∑ y ∈ s, c x y * (u y - u x) * v x := by
    simp only [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

/-- If $u(z) \le u(y)$ for all $y \in \Omega$, then
$\frac{\partial u}{\partial_\Omega n}(z) \le 0$. -/
theorem normalDeriv_nonpos_of_le_min (hG : IsWeightedGraph G ω μ) {Ω : Finset V} {u : V → ℝ}
    {z : V} (hle : ∀ y ∈ Ω, u z ≤ u y) : normalDeriv Ω ω μ u z ≤ 0 :=
  Finset.sum_nonpos fun y hy ↦ mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hle y hy))
    (div_nonneg (hG.nonneg z y) (hG.mu_pos z).le)

/-- If $u(y) \le u(z)$ for all $y \in \Omega$, then
$\frac{\partial u}{\partial_\Omega n}(z) \ge 0$. -/
theorem normalDeriv_nonneg_of_max_le (hG : IsWeightedGraph G ω μ) {Ω : Finset V} {u : V → ℝ}
    {z : V} (hle : ∀ y ∈ Ω, u y ≤ u z) : 0 ≤ normalDeriv Ω ω μ u z :=
  Finset.sum_nonneg fun y hy ↦ mul_nonneg (sub_nonneg.mpr (hle y hy))
    (div_nonneg (hG.nonneg z y) (hG.mu_pos z).le)

/-- If $u(z) \le u(y)$ on $\Omega$ and $\frac{\partial u}{\partial_\Omega n}(z) \ge 0$, then
`u` agrees with `u z` at every neighbor $y \in \Omega$ of $z$. -/
theorem eq_of_adj_of_normalDeriv_nonneg_of_le (hG : IsWeightedGraph G ω μ) {Ω : Finset V}
    {u : V → ℝ} {z : V} (hle : ∀ y ∈ Ω, u z ≤ u y) (hnd : 0 ≤ normalDeriv Ω ω μ u z)
    {y : V} (hy : y ∈ Ω) (hadj : G.Adj z y) : u y = u z := by
  have hzero : normalDeriv Ω ω μ u z = 0 := le_antisymm (normalDeriv_nonpos_of_le_min hG hle) hnd
  rw [normalDeriv_def, ← neg_eq_zero, ← Finset.sum_neg_distrib,
    Finset.sum_eq_zero_iff_of_nonneg fun w hw ↦ neg_nonneg.mpr
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hle w hw))
        (div_nonneg (hG.nonneg z w) (hG.mu_pos z).le))] at hzero
  exact (sub_eq_zero.mp ((mul_eq_zero.mp (neg_eq_zero.mp (hzero y hy))).resolve_right
    (div_pos (hG.pos_of_adj hadj) (hG.mu_pos z)).ne')).symm

variable [Fintype V]

/-- Cauchy–Schwarz inequality for `gradForm`. -/
theorem gradForm_sq_le (hG : IsWeightedGraph G ω μ) (u v : V → ℝ) (x : V) :
    gradForm ω μ u v x ^ 2 ≤ gradForm ω μ u u x * gradForm ω μ v v x :=
  weighted_sum_mul_sq_le Finset.univ (ω x) (fun y _ ↦ hG.nonneg x y) (μ x)
    (hG.mu_pos x).le u v x

/-- Absolute-value Cauchy–Schwarz bound $|\Gamma(u, v)(x)| \le |\nabla u|(x)\,|\nabla v|(x)$. -/
theorem abs_gradForm_le (hG : IsWeightedGraph G ω μ) (u v : V → ℝ) (x : V) :
    |gradForm ω μ u v x| ≤ gradNorm ω μ u x * gradNorm ω μ v x := by
  rw [← Real.sqrt_sq_eq_abs, gradNorm_def, gradNorm_def, ← Real.sqrt_mul (gradForm_nonneg hG u x)]
  exact Real.sqrt_le_sqrt (gradForm_sq_le hG u v x)

/-- Cauchy–Schwarz inequality for `gradFormOmega`. -/
theorem gradFormOmega_sq_le (hG : IsWeightedGraph G ω μ) (Ω : Finset V) (u v : V → ℝ) (x : V) :
    gradFormOmega G Ω ω μ u v x ^ 2 ≤
      gradFormOmega G Ω ω μ u u x * gradFormOmega G Ω ω μ v v x := by
  classical
  exact weighted_sum_mul_sq_le (subgraphClosure G Ω)
    (fun y ↦ if x ∈ Ω ∨ y ∈ Ω then ω x y else 0)
    (fun y _ ↦ by split_ifs <;> [exact hG.nonneg x y; exact le_rfl])
    (μ x) (hG.mu_pos x).le u v x

/-- Absolute-value Cauchy–Schwarz bound for `gradFormOmega`. -/
theorem abs_gradFormOmega_le (hG : IsWeightedGraph G ω μ) (Ω : Finset V) (u v : V → ℝ) (x : V) :
    |gradFormOmega G Ω ω μ u v x| ≤ gradNormOmega G Ω ω μ u x * gradNormOmega G Ω ω μ v x := by
  rw [← Real.sqrt_sq_eq_abs, gradNormOmega_def, gradNormOmega_def,
    ← Real.sqrt_mul (gradFormOmega_nonneg hG u x)]
  exact Real.sqrt_le_sqrt (gradFormOmega_sq_le hG Ω u v x)

/-- Cauchy–Schwarz bound for `gradDot`:
$|\vec{b} \cdot \nabla u(x)| \le \sqrt{\sum_{y \in V} b(y)^2}\, |\nabla u|(x)$. -/
theorem abs_gradDot_le (hG : IsWeightedGraph G ω μ) (b u : V → ℝ) (x : V) :
    |gradDot ω μ b u x| ≤ Real.sqrt (∑ y : V, b y ^ 2) * gradNorm ω μ u x := by
  let a : V → ℝ := fun y ↦ (u y - u x) * Real.sqrt (ω x y / (2 * μ x))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V) b a
  have hdot : ∑ y : V, b y * a y = gradDot ω μ b u x :=
    Finset.sum_congr rfl fun y _ ↦ by dsimp only [a]; ring
  have ha : ∑ y : V, a y ^ 2 = gradForm ω μ u u x := by
    rw [gradForm_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    calc a y ^ 2 = (u y - u x) ^ 2 * Real.sqrt (ω x y / (2 * μ x)) ^ 2 := by dsimp only [a]; ring
      _ = 1 / (2 * μ x) * (ω x y * (u y - u x) * (u y - u x)) := by
          rw [Real.sq_sqrt (div_nonneg (hG.nonneg x y) (by positivity [hG.mu_pos x]))]; ring
  rw [hdot, ha] at hcs
  calc |gradDot ω μ b u x| = Real.sqrt (gradDot ω μ b u x ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt ((∑ y : V, b y ^ 2) * gradForm ω μ u u x) := Real.sqrt_le_sqrt hcs
    _ = Real.sqrt (∑ y : V, b y ^ 2) * gradNorm ω μ u x := by
        rw [Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), gradNorm_def]

/-- Global discrete Green's first identity:
$\int_V v \Delta_V u\,d\mu = -\int_V \Gamma(u, v)\,d\mu$. -/
theorem graphIntegral_mul_laplacianV_eq_neg_gradForm (hG : IsWeightedGraph G ω μ) (u v : V → ℝ) :
    graphIntegral μ Finset.univ (fun x ↦ v x * laplacianV ω μ u x) =
      -graphIntegral μ Finset.univ (gradForm ω μ u v) := by
  have hlhs : graphIntegral μ Finset.univ (fun x ↦ v x * laplacianV ω μ u x) =
      ∑ x : V, ∑ y : V, ω x y * (u y - u x) * v x := Finset.sum_congr rfl fun x _ ↦ by
    simp only [laplacianV_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hμ : μ x ≠ 0 := (hG.mu_pos x).ne'; rw [hG.symm y x]; field_simp
  have hrhs : graphIntegral μ Finset.univ (gradForm ω μ u v) =
      (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, ω x y * (u y - u x) * (v y - v x) := by
    rw [graphIntegral_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hμ : μ x ≠ 0 := (hG.mu_pos x).ne'; rw [gradForm_def]; field_simp
  rw [hlhs, hrhs, sum_symm_diff_mul_eq Finset.univ ω hG.symm u v, neg_neg]

/-- Symmetry of the global graph Laplacian:
$\int_V u \Delta_V v\,d\mu = \int_V v \Delta_V u\,d\mu$. -/
theorem graphIntegral_mul_laplacianV_symm (hG : IsWeightedGraph G ω μ) (u v : V → ℝ) :
    graphIntegral μ Finset.univ (fun x ↦ u x * laplacianV ω μ v x) =
      graphIntegral μ Finset.univ (fun x ↦ v x * laplacianV ω μ u x) := by
  rw [graphIntegral_mul_laplacianV_eq_neg_gradForm hG v u,
    graphIntegral_mul_laplacianV_eq_neg_gradForm hG u v]
  congr 1; exact graphIntegral_congr fun x _ ↦ gradForm_symm v u x

/-- Subgraph discrete Green's first identity:
$\int_{\bar{\Omega}} \Gamma_{\bar{\Omega}}(u, v)\,d\mu = -\int_\Omega v \Delta_\Omega u\,d\mu +
\int_{\partial \Omega} v \frac{\partial u}{\partial_\Omega n}\,d\mu$. -/
theorem green_first_omega (hG : IsWeightedGraph G ω μ) (Ω : Finset V) (u v : V → ℝ) :
    graphIntegral μ (subgraphClosure G Ω) (gradFormOmega G Ω ω μ u v) =
      -graphIntegral μ Ω (fun x ↦ v x * laplacianOmega G Ω ω μ u x) +
        graphIntegral μ (vertexBoundary G Ω) (fun z ↦ v z * normalDeriv Ω ω μ u z) := by
  classical
  let c : V → V → ℝ := fun x y ↦ if x ∈ Ω ∨ y ∈ Ω then ω x y else 0
  have hc : ∀ x y, c x y = c y x := fun x y ↦ by simp only [c, or_comm, hG.symm x y]
  have hlhs : graphIntegral μ (subgraphClosure G Ω) (gradFormOmega G Ω ω μ u v) =
      (1 / 2 : ℝ) * ∑ x ∈ subgraphClosure G Ω, ∑ y ∈ subgraphClosure G Ω,
        c x y * (u y - u x) * (v y - v x) := by
    rw [graphIntegral_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hμ : μ x ≠ 0 := (hG.mu_pos x).ne'; rw [gradFormOmega_def]; dsimp only [c]; field_simp
  have hΩ : ∑ x ∈ Ω, ∑ y ∈ Ω ∪ vertexBoundary G Ω, c x y * (u y - u x) * v x =
      graphIntegral μ Ω (fun x ↦ v x * laplacianOmega G Ω ω μ u x) :=
    Finset.sum_congr rfl fun x hx ↦ by
      simp only [laplacianOmega_def, subgraphClosure_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hμ : μ x ≠ 0 := (hG.mu_pos x).ne'; have hcx : c x y = ω x y := by dsimp [c]; simp [hx]
      rw [hcx, hG.symm y x]; field_simp
  have hBdry : ∑ z ∈ vertexBoundary G Ω, ∑ y ∈ Ω ∪ vertexBoundary G Ω,
        c z y * (u y - u z) * v z =
      -graphIntegral μ (vertexBoundary G Ω) (fun z ↦ v z * normalDeriv Ω ω μ u z) := by
    rw [graphIntegral_def, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun z hz ↦ ?_
    have hzΩ : z ∉ Ω := ((mem_vertexBoundary_iff G Ω z).mp hz).1
    have hμ : μ z ≠ 0 := (hG.mu_pos z).ne'
    have hzero : ∑ y ∈ vertexBoundary G Ω, c z y * (u y - u z) * v z = 0 :=
      Finset.sum_eq_zero fun y hy ↦ by
        have hcy : c z y = 0 := by dsimp [c]; simp [hzΩ, ((mem_vertexBoundary_iff G Ω y).mp hy).1]
        rw [hcy, zero_mul, zero_mul]
    rw [Finset.sum_union (disjoint_vertexBoundary G Ω), hzero, add_zero, normalDeriv_def,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hcy : c z y = ω z y := by dsimp [c]; simp [hy]
    rw [hcy]; field_simp; ring
  rw [hlhs, sum_symm_diff_mul_eq (subgraphClosure G Ω) c hc u v, subgraphClosure_def,
    Finset.sum_union (disjoint_vertexBoundary G Ω), hΩ, hBdry]; ring

/-- Subgraph discrete Green's second identity. -/
theorem green_second_omega (hG : IsWeightedGraph G ω μ) (Ω : Finset V) (u v : V → ℝ) :
    graphIntegral μ Ω (fun x ↦ u x * laplacianOmega G Ω ω μ v x -
        v x * laplacianOmega G Ω ω μ u x) =
      graphIntegral μ (vertexBoundary G Ω) (fun z ↦ u z * normalDeriv Ω ω μ v z -
        v z * normalDeriv Ω ω μ u z) := by
  have h1 := green_first_omega hG Ω u v; have h2 := green_first_omega hG Ω v u
  have hsymm : graphIntegral μ (subgraphClosure G Ω) (gradFormOmega G Ω ω μ u v) =
      graphIntegral μ (subgraphClosure G Ω) (gradFormOmega G Ω ω μ v u) :=
    graphIntegral_congr fun x _ ↦ gradFormOmega_symm u v x
  rw [show (fun x ↦ u x * laplacianOmega G Ω ω μ v x - v x * laplacianOmega G Ω ω μ u x) =
    (fun x ↦ u x * laplacianOmega G Ω ω μ v x) - (fun x ↦ v x * laplacianOmega G Ω ω μ u x)
    from rfl, graphIntegral_sub, show (fun z ↦ u z * normalDeriv Ω ω μ v z -
    v z * normalDeriv Ω ω μ u z) = (fun z ↦ u z * normalDeriv Ω ω μ v z) -
    (fun z ↦ v z * normalDeriv Ω ω μ u z) from rfl, graphIntegral_sub]
  linarith

/-- Symmetry of the subgraph Laplacian under homogeneous Dirichlet or Neumann boundary
conditions. -/
theorem graphIntegral_mul_laplacianOmega_symm_of_boundary (hG : IsWeightedGraph G ω μ)
    (Ω : Finset V) (bc : BoundaryCondition) {u v : V → ℝ}
    (hu : ∀ z ∈ vertexBoundary G Ω, boundaryOp bc Ω ω μ u z = 0)
    (hv : ∀ z ∈ vertexBoundary G Ω, boundaryOp bc Ω ω μ v z = 0) :
    graphIntegral μ Ω (fun x ↦ u x * laplacianOmega G Ω ω μ v x) =
      graphIntegral μ Ω (fun x ↦ v x * laplacianOmega G Ω ω μ u x) := by
  have h2 := green_second_omega hG Ω u v
  rw [show (fun x ↦ u x * laplacianOmega G Ω ω μ v x - v x * laplacianOmega G Ω ω μ u x) =
    (fun x ↦ u x * laplacianOmega G Ω ω μ v x) - (fun x ↦ v x * laplacianOmega G Ω ω μ u x)
    from rfl, graphIntegral_sub] at h2
  have hb : graphIntegral μ (vertexBoundary G Ω) (fun z ↦ u z * normalDeriv Ω ω μ v z -
      v z * normalDeriv Ω ω μ u z) = 0 := by
    refine (graphIntegral_congr fun z hz ↦ ?_).trans (graphIntegral_zero (μ := μ) _)
    have hu' := hu z hz; have hv' := hv z hz
    cases bc
    · simp only [boundaryOp_dirichlet] at hu' hv'; simp [hu', hv']
    · simp only [boundaryOp_neumann] at hu' hv'; simp [hu', hv']
  linarith

/-- At a global minimum vertex `x`, $\Delta_V u(x) \ge 0$. -/
theorem laplacianV_nonneg_of_isMin (hG : IsWeightedGraph G ω μ) {u : V → ℝ} {x : V}
    (hmin : ∀ y : V, u x ≤ u y) : 0 ≤ laplacianV ω μ u x :=
  Finset.sum_nonneg fun y _ ↦
    mul_nonneg (sub_nonneg.mpr (hmin y)) (div_nonneg (hG.nonneg y x) (hG.mu_pos x).le)

/-- At a global maximum vertex `x`, $\Delta_V u(x) \le 0$. -/
theorem laplacianV_nonpos_of_isMax (hG : IsWeightedGraph G ω μ) {u : V → ℝ} {x : V}
    (hmax : ∀ y : V, u y ≤ u x) : laplacianV ω μ u x ≤ 0 :=
  Finset.sum_nonpos fun y _ ↦ mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hmax y))
    (div_nonneg (hG.nonneg y x) (hG.mu_pos x).le)

/-- If `x` minimizes `u` on `V` and $\Delta_V u(x) \le 0$, then `u` agrees with `u x` at all
neighbors of `x`. -/
theorem eq_of_adj_of_laplacianV_le_zero_of_isMin (hG : IsWeightedGraph G ω μ) {u : V → ℝ}
    {x : V} (hmin : ∀ y : V, u x ≤ u y) (hlap : laplacianV ω μ u x ≤ 0) {y : V}
    (hadj : G.Adj x y) : u y = u x := by
  have hzero : laplacianV ω μ u x = 0 := le_antisymm hlap (laplacianV_nonneg_of_isMin hG hmin)
  rw [laplacianV_def, Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦
    mul_nonneg (sub_nonneg.mpr (hmin z)) (div_nonneg (hG.nonneg z x) (hG.mu_pos x).le)] at hzero
  exact sub_eq_zero.mp ((mul_eq_zero.mp (hzero y (Finset.mem_univ y))).resolve_right
    (div_pos (hG.pos_of_adj hadj.symm) (hG.mu_pos x)).ne')

/-- At a minimum over $\bar{\Omega}$, $\Delta_\Omega u(x) \ge 0$. -/
theorem laplacianOmega_nonneg_of_isMin (hG : IsWeightedGraph G ω μ) {Ω : Finset V} {u : V → ℝ}
    {x : V} (hmin : ∀ y ∈ subgraphClosure G Ω, u x ≤ u y) : 0 ≤ laplacianOmega G Ω ω μ u x :=
  Finset.sum_nonneg fun y hy ↦
    mul_nonneg (sub_nonneg.mpr (hmin y hy)) (div_nonneg (hG.nonneg y x) (hG.mu_pos x).le)

/-- At a maximum over $\bar{\Omega}$, $\Delta_\Omega u(x) \le 0$. -/
theorem laplacianOmega_nonpos_of_isMax (hG : IsWeightedGraph G ω μ) {Ω : Finset V} {u : V → ℝ}
    {x : V} (hmax : ∀ y ∈ subgraphClosure G Ω, u y ≤ u x) : laplacianOmega G Ω ω μ u x ≤ 0 :=
  Finset.sum_nonpos fun y hy ↦ mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hmax y hy))
    (div_nonneg (hG.nonneg y x) (hG.mu_pos x).le)

/-- If `x` minimizes `u` on $\bar{\Omega}$ and $\Delta_\Omega u(x) \le 0$, then `u` agrees with
`u x` at all neighbors of `x` in $\bar{\Omega}$. -/
theorem eq_of_adj_of_laplacianOmega_le_zero_of_isMin (hG : IsWeightedGraph G ω μ) {Ω : Finset V}
    {u : V → ℝ} {x : V} (hmin : ∀ y ∈ subgraphClosure G Ω, u x ≤ u y)
    (hlap : laplacianOmega G Ω ω μ u x ≤ 0) {y : V} (hy : y ∈ subgraphClosure G Ω)
    (hadj : G.Adj x y) : u y = u x := by
  have hzero : laplacianOmega G Ω ω μ u x = 0 :=
    le_antisymm hlap (laplacianOmega_nonneg_of_isMin hG hmin)
  rw [laplacianOmega_def, Finset.sum_eq_zero_iff_of_nonneg fun z hz ↦
    mul_nonneg (sub_nonneg.mpr (hmin z hz)) (div_nonneg (hG.nonneg z x) (hG.mu_pos x).le)]
    at hzero
  exact sub_eq_zero.mp ((mul_eq_zero.mp (hzero y hy)).resolve_right
    (div_pos (hG.pos_of_adj hadj.symm) (hG.mu_pos x)).ne')

/-- If $z \in \partial \Omega$ and $u(z) < u(y)$ for all $y \in \Omega$, then
$\frac{\partial u}{\partial_\Omega n}(z) < 0$. -/
theorem normalDeriv_neg_of_lt_min (hG : IsWeightedGraph G ω μ) {Ω : Finset V} {u : V → ℝ}
    {z : V} (hz : z ∈ vertexBoundary G Ω) (hlt : ∀ y ∈ Ω, u z < u y) :
    normalDeriv Ω ω μ u z < 0 := by
  obtain ⟨_, y₀, hy₀, hadj⟩ := (mem_vertexBoundary_iff G Ω z).mp hz
  exact Finset.sum_neg' (fun y hy ↦ mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hlt y hy).le)
    (div_nonneg (hG.nonneg z y) (hG.mu_pos z).le))
    ⟨y₀, hy₀, mul_neg_of_neg_of_pos (sub_neg.mpr (hlt y₀ hy₀))
      (div_pos (hG.pos_of_adj hadj) (hG.mu_pos z))⟩

/-- If $z \in \partial \Omega$ and $u(y) < u(z)$ for all $y \in \Omega$, then
$\frac{\partial u}{\partial_\Omega n}(z) > 0$. -/
theorem normalDeriv_pos_of_max_lt (hG : IsWeightedGraph G ω μ) {Ω : Finset V} {u : V → ℝ}
    {z : V} (hz : z ∈ vertexBoundary G Ω) (hlt : ∀ y ∈ Ω, u y < u z) :
    0 < normalDeriv Ω ω μ u z := by
  obtain ⟨_, y₀, hy₀, hadj⟩ := (mem_vertexBoundary_iff G Ω z).mp hz
  exact Finset.sum_pos' (fun y hy ↦ mul_nonneg (sub_nonneg.mpr (hlt y hy).le)
    (div_nonneg (hG.nonneg z y) (hG.mu_pos z).le))
    ⟨y₀, hy₀, mul_pos (sub_pos.mpr (hlt y₀ hy₀)) (div_pos (hG.pos_of_adj hadj) (hG.mu_pos z))⟩

/-- At a global minimum `x` with $b \ge 0$, $\vec{b} \cdot \nabla u(x) \ge 0$. -/
theorem gradDot_nonneg_of_isMin {b u : V → ℝ} (hb : ∀ y : V, 0 ≤ b y) {x : V}
    (hmin : ∀ y : V, u x ≤ u y) : 0 ≤ gradDot ω μ b u x :=
  Finset.sum_nonneg fun y _ ↦
    mul_nonneg (mul_nonneg (hb y) (sub_nonneg.mpr (hmin y))) (Real.sqrt_nonneg _)

/-- At $x \in \Omega$ minimizing `u` on $\bar{\Omega}$ with $b \ge 0$ on $\bar{\Omega}$,
$\vec{b} \cdot \nabla u(x) \ge 0$. -/
theorem gradDot_nonneg_of_isMin_closure (hG : IsWeightedGraph G ω μ) {Ω : Finset V}
    {b u : V → ℝ} {x : V} (hx : x ∈ Ω) (hb : ∀ y ∈ subgraphClosure G Ω, 0 ≤ b y)
    (hmin : ∀ y ∈ subgraphClosure G Ω, u x ≤ u y) : 0 ≤ gradDot ω μ b u x := by
  refine Finset.sum_nonneg fun y _ ↦ ?_
  by_cases hy : y ∈ subgraphClosure G Ω
  · exact mul_nonneg (mul_nonneg (hb y hy) (sub_nonneg.mpr (hmin y hy))) (Real.sqrt_nonneg _)
  · rw [hG.zero_of_not_adj (fun h ↦ hy (mem_subgraphClosure_of_adj hx h)),
      zero_div, Real.sqrt_zero, mul_zero]

/-- At a global maximum `x` with $b \ge 0$, $\vec{b} \cdot \nabla u(x) \le 0$. -/
theorem gradDot_nonpos_of_isMax {b u : V → ℝ} (hb : ∀ y : V, 0 ≤ b y) {x : V}
    (hmax : ∀ y : V, u y ≤ u x) : gradDot ω μ b u x ≤ 0 :=
  Finset.sum_nonpos fun y _ ↦ mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (hb y) (sub_nonpos.mpr (hmax y))) (Real.sqrt_nonneg _)

end GreenAndExtrema

/-! ### Schur-Complement / Kron Reduction for Neumann Boundary Conditions -/

section NeumannReduction

variable {V : Type*} {G : SimpleGraph V} {ω : V → V → ℝ} {μ : V → ℝ}

/-- The interior boundary degree $\sum_{y \in \Omega} \omega_{zy}$ of a vertex $z$. -/
def boundaryDeg (Ω : Finset V) (ω : V → V → ℝ) (z : V) : ℝ := ∑ y ∈ Ω, ω z y

lemma boundaryDeg_def (Ω : Finset V) (ω : V → V → ℝ) (z : V) :
    boundaryDeg Ω ω z = ∑ y ∈ Ω, ω z y := rfl

variable [Fintype V]

/-- Every boundary vertex $z \in \partial \Omega$ has strictly positive interior boundary degree. -/
theorem boundaryDeg_pos (hG : IsWeightedGraph G ω μ) {Ω : Finset V} {z : V}
    (hz : z ∈ vertexBoundary G Ω) : 0 < boundaryDeg Ω ω z := by
  obtain ⟨_, y, hy, hadj⟩ := (mem_vertexBoundary_iff G Ω z).mp hz
  exact Finset.sum_pos' (fun w _ ↦ hG.nonneg z w) ⟨y, hy, hG.pos_of_adj hadj⟩

/-- The Schur-complement / Kron-reduced edge weight on `Ω` eliminating $\partial \Omega$. -/
noncomputable def neumannWeight (G : SimpleGraph V) (Ω : Finset V) (ω : V → V → ℝ)
    (x y : V) : ℝ := by
  classical exact (if x = y then 0 else
    ω x y + ∑ z ∈ vertexBoundary G Ω, ω x z * ω z y / boundaryDeg Ω ω z)

lemma neumannWeight_def (G : SimpleGraph V) (Ω : Finset V) (ω : V → V → ℝ) (x y : V) :
    neumannWeight G Ω ω x y = (by classical exact (if x = y then 0 else
      ω x y + ∑ z ∈ vertexBoundary G Ω, ω x z * ω z y / boundaryDeg Ω ω z)) := rfl
lemma neumannWeight_nonneg (hG : IsWeightedGraph G ω μ) (Ω : Finset V) (x y : V) :
    0 ≤ neumannWeight G Ω ω x y := by
  classical rw [neumannWeight_def]; split_ifs
  · exact le_rfl
  · exact add_nonneg (hG.nonneg x y) (Finset.sum_nonneg fun z hz ↦
      div_nonneg (mul_nonneg (hG.nonneg x z) (hG.nonneg z y)) (boundaryDeg_pos hG hz).le)
lemma neumannWeight_symm (hG : IsWeightedGraph G ω μ) (Ω : Finset V) (x y : V) :
    neumannWeight G Ω ω x y = neumannWeight G Ω ω y x := by
  classical rw [neumannWeight_def, neumannWeight_def]
  by_cases h : x = y
  · subst h; simp
  · simp only [h, Ne.symm h, ↓reduceIte, hG.symm x y]
    congr 1; exact Finset.sum_congr rfl fun z _ ↦ by simp only [hG.symm x z, hG.symm y z, mul_comm]
lemma neumannWeight_diag (G : SimpleGraph V) (Ω : Finset V) (ω : V → V → ℝ) (x : V) :
    neumannWeight G Ω ω x x = 0 := by classical simp [neumannWeight_def]

/-- The support graph on `{x // x ∈ Ω}` for `neumannWeight`. -/
def neumannSupportGraph (G : SimpleGraph V) (Ω : Finset V) : SimpleGraph {x // x ∈ Ω} where
  Adj a b := a ≠ b ∧ (G.Adj a.1 b.1 ∨ ∃ z ∈ vertexBoundary G Ω, G.Adj a.1 z ∧ G.Adj z b.1)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.elim (fun hadj ↦ Or.inl hadj.symm)
    fun ⟨z, hz, h1, h2⟩ ↦ Or.inr ⟨z, hz, h2.symm, h1.symm⟩⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

@[simp, grind =] lemma neumannSupportGraph_adj (G : SimpleGraph V) (Ω : Finset V)
    (a b : {x // x ∈ Ω}) : (neumannSupportGraph G Ω).Adj a b ↔
      a ≠ b ∧ (G.Adj a.1 b.1 ∨ ∃ z ∈ vertexBoundary G Ω, G.Adj a.1 z ∧ G.Adj z b.1) := Iff.rfl

/-- The Kron-reduced weight `neumannWeight` makes `neumannSupportGraph G Ω` a connected weighted
graph on `Ω`. -/
theorem isWeightedGraph_neumannSupportGraph (hG : IsWeightedGraph G ω μ) {Ω : Finset V}
    (hΩ : IsSubgraphDomain G Ω) :
    IsWeightedGraph (neumannSupportGraph G Ω) (fun a b : {x // x ∈ Ω} ↦ neumannWeight G Ω ω a.1 b.1)
      (fun a : {x // x ∈ Ω} ↦ μ a.1) := by
  classical
  refine (isWeightedGraph_iff _ _ _).mpr ⟨?_, fun a b ↦ neumannWeight_nonneg hG Ω a.1 b.1,
    fun a b ↦ neumannWeight_symm hG Ω a.1 b.1, fun a b ↦ ?_, fun a ↦ hG.mu_pos a.1⟩
  · let incl : G.induce (Ω : Set V) →g neumannSupportGraph G Ω :=
      { toFun := id
        map_rel' := fun {a b} hadj ↦
          ⟨fun h : a = b ↦ (G.induce (Ω : Set V)).loopless.irrefl a (h ▸ hadj), Or.inl hadj⟩ }
    exact @Connected.mk _ _ (hΩ.connected.preconnected.map incl Function.surjective_id)
      hΩ.connected.nonempty
  · rw [neumannWeight_def, neumannSupportGraph_adj]
    by_cases hab : a = b
    · subst hab; simp
    · have hne : a.1 ≠ b.1 := fun h ↦ hab (Subtype.ext h)
      simp only [hab, hne, ↓reduceIte, ne_eq, not_false_eq_true, true_and]
      have hterm_nn : ∀ z ∈ vertexBoundary G Ω, 0 ≤ ω a.1 z * ω z b.1 / boundaryDeg Ω ω z :=
        fun z hz ↦ div_nonneg (mul_nonneg (hG.nonneg a.1 z) (hG.nonneg z b.1))
          (boundaryDeg_pos hG hz).le
      constructor
      · intro hpos
        rcases lt_or_eq_of_le (hG.nonneg a.1 b.1) with hadj | h0
        · exact Or.inl (hG.adj_of_pos hadj)
        · have hsum_pos : 0 < ∑ z ∈ vertexBoundary G Ω,
              ω a.1 z * ω z b.1 / boundaryDeg Ω ω z := by linarith
          have hex : ∃ z ∈ vertexBoundary G Ω, 0 < ω a.1 z * ω z b.1 / boundaryDeg Ω ω z := by
            by_contra hle; push Not at hle; linarith [Finset.sum_nonpos hle]
          obtain ⟨z, hz, hz_pos⟩ := hex
          have hmul : 0 < ω a.1 z * ω z b.1 :=
            (div_pos_iff_of_pos_right (boundaryDeg_pos hG hz)).mp hz_pos
          exact Or.inr ⟨z, hz, hG.adj_of_pos (pos_of_mul_pos_left hmul (hG.nonneg z b.1)),
            hG.adj_of_pos (pos_of_mul_pos_right hmul (hG.nonneg a.1 z))⟩
      · rintro (hadj | ⟨z, hz, h1, h2⟩)
        · linarith [hG.pos_of_adj hadj, Finset.sum_nonneg hterm_nn]
        · linarith [Finset.sum_pos' hterm_nn ⟨z, hz, div_pos (mul_pos (hG.pos_of_adj h1)
            (hG.pos_of_adj h2)) (boundaryDeg_pos hG hz)⟩, hG.nonneg a.1 b.1]

/-- The harmonic-Neumann extension of `u` from `Ω` to $\bar{\Omega}$ solving
$\frac{\partial (\mathrm{neumannLift})}{\partial_\Omega n}(z) = g(z)$ on $\partial \Omega$. -/
noncomputable def neumannLift (G : SimpleGraph V) (Ω : Finset V) (ω : V → V → ℝ) (μ : V → ℝ)
    (u g : V → ℝ) (x : V) : ℝ := by
  classical exact (if x ∈ Ω then u x else if x ∈ vertexBoundary G Ω then
    (∑ y ∈ Ω, ω x y * u y + μ x * g x) / boundaryDeg Ω ω x else 0)

lemma neumannLift_def (G : SimpleGraph V) (Ω : Finset V) (ω : V → V → ℝ) (μ : V → ℝ)
    (u g : V → ℝ) (x : V) : neumannLift G Ω ω μ u g x = (by
      classical exact (if x ∈ Ω then u x else if x ∈ vertexBoundary G Ω then
        (∑ y ∈ Ω, ω x y * u y + μ x * g x) / boundaryDeg Ω ω x else 0)) := rfl
lemma neumannLift_of_mem {Ω : Finset V} (u g : V → ℝ) {x : V} (hx : x ∈ Ω) :
    neumannLift G Ω ω μ u g x = u x := by classical simp [neumannLift_def, hx]
lemma neumannLift_of_mem_boundary {Ω : Finset V} (u g : V → ℝ) {z : V}
    (hz : z ∈ vertexBoundary G Ω) : neumannLift G Ω ω μ u g z =
      (∑ y ∈ Ω, ω z y * u y + μ z * g z) / boundaryDeg Ω ω z := by
  classical simp [neumannLift_def, ((mem_vertexBoundary_iff G Ω z).mp hz).1, hz]

/-- On $z \in \partial \Omega$, the lifted function satisfies
$\frac{\partial}{\partial_\Omega n}(\mathrm{neumannLift}) = g(z)$. -/
theorem normalDeriv_neumannLift (hG : IsWeightedGraph G ω μ) (Ω : Finset V) (u g : V → ℝ)
    {z : V} (hz : z ∈ vertexBoundary G Ω) :
    normalDeriv Ω ω μ (neumannLift G Ω ω μ u g) z = g z := by
  have hdeg : boundaryDeg Ω ω z ≠ 0 := (boundaryDeg_pos hG hz).ne'
  have hμ : μ z ≠ 0 := (hG.mu_pos z).ne'
  rw [normalDeriv_def, Finset.sum_congr rfl fun y hy ↦ by
    rw [neumannLift_of_mem u g hy, neumannLift_of_mem_boundary u g hz]]
  have hsimp : ∑ y ∈ Ω, ((∑ w ∈ Ω, ω z w * u w + μ z * g z) / boundaryDeg Ω ω z - u y) *
        (ω z y / μ z) =
      ((∑ w ∈ Ω, ω z w * u w + μ z * g z) / boundaryDeg Ω ω z * boundaryDeg Ω ω z -
        ∑ y ∈ Ω, ω z y * u y) / μ z := by
    rw [boundaryDeg_def, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsimp, div_mul_cancel₀ _ hdeg]; field_simp; ring

/-- On interior vertices $x \in \Omega$, $\Delta_\Omega(\mathrm{neumannLift})$ equals the
Kron-reduced Laplacian on `Ω` plus the boundary-flux source term. -/
theorem laplacianOmega_neumannLift (hG : IsWeightedGraph G ω μ) (Ω : Finset V) (u g : V → ℝ)
    {x : V} (hx : x ∈ Ω) :
    laplacianOmega G Ω ω μ (neumannLift G Ω ω μ u g) x =
      laplacianV (fun a b : {p // p ∈ Ω} ↦ neumannWeight G Ω ω a.1 b.1)
        (fun a : {p // p ∈ Ω} ↦ μ a.1) (fun a : {p // p ∈ Ω} ↦ u a.1) ⟨x, hx⟩ +
        (1 / μ x) * ∑ z ∈ vertexBoundary G Ω, ω z x * μ z * g z / boundaryDeg Ω ω z := by
  classical
  rw [laplacianOmega_def, subgraphClosure_def, Finset.sum_union (disjoint_vertexBoundary G Ω)]
  have hΩ : ∑ y ∈ Ω, (neumannLift G Ω ω μ u g y - neumannLift G Ω ω μ u g x) * (ω y x / μ x) =
      ∑ y ∈ Ω, (u y - u x) * (ω y x / μ x) := Finset.sum_congr rfl fun y hy ↦ by
    rw [neumannLift_of_mem u g hy, neumannLift_of_mem u g hx]
  have hBdry : ∑ z ∈ vertexBoundary G Ω,
        (neumannLift G Ω ω μ u g z - neumannLift G Ω ω μ u g x) * (ω z x / μ x) =
      (∑ z ∈ vertexBoundary G Ω, ∑ y ∈ Ω,
          (u y - u x) * (ω x z * ω z y / boundaryDeg Ω ω z / μ x)) +
        (1 / μ x) * ∑ z ∈ vertexBoundary G Ω, ω z x * μ z * g z / boundaryDeg Ω ω z := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun z hz ↦ ?_
    have hdeg : boundaryDeg Ω ω z ≠ 0 := (boundaryDeg_pos hG hz).ne'
    have hμ : μ x ≠ 0 := (hG.mu_pos x).ne'
    rw [neumannLift_of_mem_boundary u g hz, neumannLift_of_mem u g hx]
    have hsub : (∑ y ∈ Ω, ω z y * u y + μ z * g z) / boundaryDeg Ω ω z - u x =
        (∑ y ∈ Ω, ω z y * (u y - u x) + μ z * g z) / boundaryDeg Ω ω z := by
      have hux : u x * boundaryDeg Ω ω z = ∑ y ∈ Ω, ω z y * u x := by
        rw [boundaryDeg_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      have hdiff : ∑ y ∈ Ω, ω z y * u y - ∑ y ∈ Ω, ω z y * u x =
          ∑ y ∈ Ω, ω z y * (u y - u x) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      field_simp; linarith
    rw [hsub, add_div, add_mul, Finset.sum_div, Finset.sum_mul]; congr 1
    · exact Finset.sum_congr rfl fun _ _ ↦ by rw [hG.symm x z]; ring
    · field_simp
  rw [hΩ, hBdry, Finset.sum_comm]
  have hkron : ∑ y ∈ Ω, (u y - u x) * (ω y x / μ x) + ∑ y ∈ Ω, ∑ z ∈ vertexBoundary G Ω,
          (u y - u x) * (ω x z * ω z y / boundaryDeg Ω ω z / μ x) =
      laplacianV (fun a b : {p // p ∈ Ω} ↦ neumannWeight G Ω ω a.1 b.1)
        (fun a : {p // p ∈ Ω} ↦ μ a.1) (fun a : {p // p ∈ Ω} ↦ u a.1) ⟨x, hx⟩ := by
    rw [← Finset.sum_add_distrib, laplacianV_def, ← Finset.sum_coe_sort Ω]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [neumannWeight_def]; by_cases hax : a.1 = x
    · simp [hax]
    · simp only [hax, ↓reduceIte]
      have hsym : ∑ z ∈ vertexBoundary G Ω, ω x z * ω z a.1 / boundaryDeg Ω ω z =
          ∑ z ∈ vertexBoundary G Ω, ω a.1 z * ω z x / boundaryDeg Ω ω z :=
        Finset.sum_congr rfl fun z _ ↦ by simp only [hG.symm x z, hG.symm a.1 z, mul_comm]
      rw [hG.symm a.1 x, ← Finset.mul_sum, ← mul_add, ← Finset.sum_div, ← add_div, hsym]
  linarith [hkron]

/-- Any function $v$ with $\frac{\partial v}{\partial_\Omega n} = g$ on $\partial \Omega$
coincides on $\bar{\Omega}$ with `neumannLift G Ω ω μ v g`. -/
theorem eq_neumannLift_of_normalDeriv_eq (hG : IsWeightedGraph G ω μ) {Ω : Finset V}
    {v g : V → ℝ} (hg : ∀ z ∈ vertexBoundary G Ω, normalDeriv Ω ω μ v z = g z)
    {x : V} (hx : x ∈ subgraphClosure G Ω) : v x = neumannLift G Ω ω μ v g x := by
  by_cases hxΩ : x ∈ Ω
  · rw [neumannLift_of_mem v g hxΩ]
  · have hxBdry : x ∈ vertexBoundary G Ω := ((mem_subgraphClosure_iff G Ω x).mp hx).resolve_left hxΩ
    have hnd := hg x hxBdry; have hμ : μ x ≠ 0 := (hG.mu_pos x).ne'
    have hdeg : boundaryDeg Ω ω x ≠ 0 := (boundaryDeg_pos hG hxBdry).ne'
    have hsum : normalDeriv Ω ω μ v x =
        (v x * boundaryDeg Ω ω x - ∑ y ∈ Ω, ω x y * v y) / μ x := by
      rw [normalDeriv_def, boundaryDeg_def, Finset.mul_sum, ← Finset.sum_sub_distrib,
        Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum, div_eq_iff hμ] at hnd
    rw [neumannLift_of_mem_boundary v g hxBdry, eq_div_iff hdeg]; linarith

end NeumannReduction

/-! ### Discrete Sobolev Hilbert Spaces $H^1(V)$ and $H_0^1(\bar{\Omega})$ -/

section SobolevSpaces

/-- The discrete Sobolev space $H^1(V)$ on `(G, ω, μ)` with inner product
$\int_V (\Gamma(u, v) + u v)\,d\mu$. -/
@[ext]
structure H1GraphSpace {V : Type*} [Fintype V] (G : SimpleGraph V) (ω : V → V → ℝ)
    (μ : V → ℝ) (hG : IsWeightedGraph G ω μ) where
  /-- Underlying vertex function $u : V \to \mathbb{R}$. -/
  toFun : V → ℝ

section H1Instance
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {ω : V → V → ℝ} {μ : V → ℝ}
  {hG : IsWeightedGraph G ω μ}
/-- `FunLike` coercion viewing elements of `H1GraphSpace` as functions `V → ℝ`. -/
instance instFunLikeH1GraphSpace : FunLike (H1GraphSpace G ω μ hG) V ℝ where
  coe u := u.toFun; coe_injective _ _ h := H1GraphSpace.ext h
/-- Zero function in `H1GraphSpace`. -/
instance : Zero (H1GraphSpace G ω μ hG) := ⟨⟨0⟩⟩
/-- Pointwise addition in `H1GraphSpace`. -/
instance : Add (H1GraphSpace G ω μ hG) := ⟨fun u v ↦ ⟨u.toFun + v.toFun⟩⟩
/-- Pointwise negation in `H1GraphSpace`. -/
instance : Neg (H1GraphSpace G ω μ hG) := ⟨fun u ↦ ⟨-u.toFun⟩⟩
/-- Pointwise subtraction in `H1GraphSpace`. -/
instance : Sub (H1GraphSpace G ω μ hG) := ⟨fun u v ↦ ⟨u.toFun - v.toFun⟩⟩
/-- Natural-number scalar multiplication in `H1GraphSpace`. -/
instance : SMul ℕ (H1GraphSpace G ω μ hG) := ⟨fun n u ↦ ⟨n • u.toFun⟩⟩
/-- Integer scalar multiplication in `H1GraphSpace`. -/
instance : SMul ℤ (H1GraphSpace G ω μ hG) := ⟨fun n u ↦ ⟨n • u.toFun⟩⟩
/-- Real scalar multiplication in `H1GraphSpace`. -/
instance : SMul ℝ (H1GraphSpace G ω μ hG) := ⟨fun c u ↦ ⟨c • u.toFun⟩⟩
/-- Additive commutative group structure on `H1GraphSpace`. -/
instance instAddCommGroupH1GraphSpace : AddCommGroup (H1GraphSpace G ω μ hG) :=
  Function.Injective.addCommGroup DFunLike.coe DFunLike.coe_injective
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
/-- Real vector space structure on `H1GraphSpace`. -/
instance instModuleH1GraphSpace : Module ℝ (H1GraphSpace G ω μ hG) :=
  Function.Injective.module ℝ ⟨⟨DFunLike.coe, rfl⟩, fun _ _ ↦ rfl⟩
    DFunLike.coe_injective (fun _ _ ↦ rfl)
@[simp, grind =] lemma h1GraphSpace_zero_apply (x : V) : (0 : H1GraphSpace G ω μ hG) x = 0 := rfl
@[simp, grind =] lemma h1GraphSpace_add_apply (u v : H1GraphSpace G ω μ hG) (x : V) :
    (u + v) x = u x + v x := rfl
@[simp, grind =] lemma h1GraphSpace_neg_apply (u : H1GraphSpace G ω μ hG) (x : V) :
    (-u) x = -u x := rfl
@[simp, grind =] lemma h1GraphSpace_sub_apply (u v : H1GraphSpace G ω μ hG) (x : V) :
    (u - v) x = u x - v x := rfl
@[simp, grind =] lemma h1GraphSpace_smul_apply (c : ℝ) (u : H1GraphSpace G ω μ hG) (x : V) :
    (c • u) x = c * u x := rfl
/-- The `InnerProductSpace.Core` defining the $H^1(V)$ inner product. -/
@[instance_reducible]
noncomputable def h1GraphSpaceCore (G : SimpleGraph V) (ω : V → V → ℝ) (μ : V → ℝ)
    (hG : IsWeightedGraph G ω μ) : InnerProductSpace.Core ℝ (H1GraphSpace G ω μ hG) where
  inner u v := graphIntegral μ Finset.univ (fun x ↦ gradForm ω μ u v x + u x * v x)
  conj_inner_symm u v := by
    simp only [starRingEnd_apply, star_trivial]
    exact graphIntegral_congr fun x _ ↦ by rw [gradForm_symm, mul_comm (v x) (u x)]
  re_inner_nonneg u := by
    simp only [RCLike.re_to_real]
    exact graphIntegral_nonneg (fun x _ ↦ (hG.mu_pos x).le) fun x _ ↦
      add_nonneg (gradForm_nonneg hG u x) (mul_self_nonneg (u x))
  add_left u v w := by
    rw [← graphIntegral_add]; refine graphIntegral_congr fun x _ ↦ ?_
    change gradForm ω μ (⇑u + ⇑v) ⇑w x + (u + v) x * w x =
      gradForm ω μ ⇑u ⇑w x + u x * w x + (gradForm ω μ ⇑v ⇑w x + v x * w x)
    rw [gradForm_add_left, h1GraphSpace_add_apply]; ring
  smul_left u v c := by
    simp only [starRingEnd_apply, star_trivial, ← graphIntegral_smul]
    refine graphIntegral_congr fun x _ ↦ ?_
    change gradForm ω μ (c • ⇑u) ⇑v x + (c • u) x * v x = c • (gradForm ω μ ⇑u ⇑v x + u x * v x)
    rw [gradForm_smul_left, h1GraphSpace_smul_apply, smul_eq_mul]; ring
  definite u hu := by
    have hzero := (graphIntegral_eq_zero_iff (fun x _ ↦ hG.mu_pos x) fun x _ ↦
      add_nonneg (gradForm_nonneg hG u x) (mul_self_nonneg (u x))).mp hu
    ext x; have hx := hzero x (Finset.mem_univ x); change u x = 0
    exact mul_self_eq_zero.mp (le_antisymm
      (by linarith [gradForm_nonneg hG u x]) (mul_self_nonneg (u x)))
/-- Normed additive commutative group structure on `H1GraphSpace`. -/
noncomputable instance instNormedAddCommGroupH1GraphSpace :
    NormedAddCommGroup (H1GraphSpace G ω μ hG) := (h1GraphSpaceCore G ω μ hG).toNormedAddCommGroup
/-- Real inner product space structure on `H1GraphSpace`. -/
noncomputable instance instInnerProductSpaceH1GraphSpace :
    InnerProductSpace ℝ (H1GraphSpace G ω μ hG) :=
  InnerProductSpace.ofCore (h1GraphSpaceCore G ω μ hG).toCore
/-- Explicit formula for the $H^1(V)$ inner product. -/
theorem h1GraphSpace_inner_eq (u v : H1GraphSpace G ω μ hG) :
    ⟪u, v⟫_ℝ = graphIntegral μ Finset.univ (fun x ↦ gradForm ω μ u v x + u x * v x) := rfl
/-- Explicit formula for the squared $H^1(V)$ norm. -/
theorem h1GraphSpace_norm_sq_eq (u : H1GraphSpace G ω μ hG) :
    ‖u‖ ^ 2 = graphIntegral μ Finset.univ (fun x ↦ gradForm ω μ u u x + u x * u x) := by
  rw [← real_inner_self_eq_norm_sq, h1GraphSpace_inner_eq]
/-- Weak-form identity $\langle u, v \rangle_{H^1(V)} = \int_V v (-\Delta_V u + u)\,d\mu$. -/
theorem h1GraphSpace_inner_eq_laplacianV (u v : H1GraphSpace G ω μ hG) :
    ⟪u, v⟫_ℝ = graphIntegral μ Finset.univ (fun x ↦ v x * (-laplacianV ω μ u x + u x)) := by
  rw [h1GraphSpace_inner_eq, show (fun x ↦ gradForm ω μ u v x + u x * v x) =
    gradForm ω μ u v + (fun x ↦ u x * v x) from rfl, graphIntegral_add,
    ← neg_neg (graphIntegral μ Finset.univ (gradForm ω μ u v)),
    ← graphIntegral_mul_laplacianV_eq_neg_gradForm hG u v, ← graphIntegral_neg, ← graphIntegral_add]
  exact graphIntegral_congr fun x _ ↦ by simp only [Pi.add_apply, Pi.neg_apply]; ring
/-- The linear equivalence $H^1(V) \simeq_\mathbb{R} (V \to \mathbb{R})$. -/
def h1GraphSpaceLinearEquiv (G : SimpleGraph V) (ω : V → V → ℝ) (μ : V → ℝ)
    (hG : IsWeightedGraph G ω μ) : H1GraphSpace G ω μ hG ≃ₗ[ℝ] (V → ℝ) where
  toFun u := u; invFun f := ⟨f⟩; left_inv _ := rfl; right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl
@[simp, grind =] lemma h1GraphSpaceLinearEquiv_apply (u : H1GraphSpace G ω μ hG) (x : V) :
    h1GraphSpaceLinearEquiv G ω μ hG u x = u x := rfl
@[simp, grind =] lemma h1GraphSpaceLinearEquiv_symm_apply (f : V → ℝ) (x : V) :
    (h1GraphSpaceLinearEquiv G ω μ hG).symm f x = f x := rfl
/-- Finite-dimensionality of `H1GraphSpace` over `ℝ`. -/
instance instFiniteDimensionalH1GraphSpace : FiniteDimensional ℝ (H1GraphSpace G ω μ hG) :=
  (h1GraphSpaceLinearEquiv G ω μ hG).symm.finiteDimensional
/-- Completeness of `H1GraphSpace` as a finite-dimensional real inner product space. -/
noncomputable instance instCompleteSpaceH1GraphSpace : CompleteSpace (H1GraphSpace G ω μ hG) :=
  FiniteDimensional.completeSpace ℝ (H1GraphSpace G ω μ hG)
end H1Instance

/-- The discrete Sobolev space $H_0^1(\bar{\Omega})$ of functions vanishing outside `Ω`, with
inner product $\int_{\bar{\Omega}} (\Gamma_{\bar{\Omega}}(u, v) + u v)\,d\mu$. -/
@[ext]
structure H01SubgraphSpace {V : Type*} [Fintype V] (G : SimpleGraph V) (Ω : Finset V)
    (ω : V → V → ℝ) (μ : V → ℝ) (hG : IsWeightedGraph G ω μ)
    (hΩ : IsSubgraphDomain G Ω) where
  /-- Underlying vertex function $u : V \to \mathbb{R}$. -/
  toFun : V → ℝ
  /-- Vanishing condition outside `Ω` (in particular on `vertexBoundary G Ω`). -/
  zero_outside : ∀ x, x ∉ Ω → toFun x = 0

section H01Instance
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {Ω : Finset V} {ω : V → V → ℝ}
  {μ : V → ℝ} {hG : IsWeightedGraph G ω μ} {hΩ : IsSubgraphDomain G Ω}
/-- `FunLike` coercion viewing elements of `H01SubgraphSpace` as functions `V → ℝ`. -/
instance instFunLikeH01SubgraphSpace : FunLike (H01SubgraphSpace G Ω ω μ hG hΩ) V ℝ where
  coe u := u.toFun; coe_injective _ _ h := H01SubgraphSpace.ext h
lemma h01SubgraphSpace_eq_zero_of_notMem (u : H01SubgraphSpace G Ω ω μ hG hΩ) {x : V}
    (hx : x ∉ Ω) : u x = 0 := u.zero_outside x hx
lemma h01SubgraphSpace_boundary_eq_zero (u : H01SubgraphSpace G Ω ω μ hG hΩ) {z : V}
    (hz : z ∈ vertexBoundary G Ω) : u z = 0 :=
  u.zero_outside z ((mem_vertexBoundary_iff G Ω z).mp hz).1
/-- Zero function in `H01SubgraphSpace`. -/
instance : Zero (H01SubgraphSpace G Ω ω μ hG hΩ) := ⟨⟨0, fun _ _ ↦ rfl⟩⟩
/-- Pointwise addition in `H01SubgraphSpace`. -/
instance : Add (H01SubgraphSpace G Ω ω μ hG hΩ) :=
  ⟨fun u v ↦ ⟨u.toFun + v.toFun, fun x hx ↦ by simp [u.zero_outside x hx, v.zero_outside x hx]⟩⟩
/-- Pointwise negation in `H01SubgraphSpace`. -/
instance : Neg (H01SubgraphSpace G Ω ω μ hG hΩ) :=
  ⟨fun u ↦ ⟨-u.toFun, fun x hx ↦ by simp [u.zero_outside x hx]⟩⟩
/-- Pointwise subtraction in `H01SubgraphSpace`. -/
instance : Sub (H01SubgraphSpace G Ω ω μ hG hΩ) :=
  ⟨fun u v ↦ ⟨u.toFun - v.toFun, fun x hx ↦ by simp [u.zero_outside x hx, v.zero_outside x hx]⟩⟩
/-- Natural-number scalar multiplication in `H01SubgraphSpace`. -/
instance : SMul ℕ (H01SubgraphSpace G Ω ω μ hG hΩ) :=
  ⟨fun n u ↦ ⟨n • u.toFun, fun x hx ↦ by simp [u.zero_outside x hx]⟩⟩
/-- Integer scalar multiplication in `H01SubgraphSpace`. -/
instance : SMul ℤ (H01SubgraphSpace G Ω ω μ hG hΩ) :=
  ⟨fun n u ↦ ⟨n • u.toFun, fun x hx ↦ by simp [u.zero_outside x hx]⟩⟩
/-- Real scalar multiplication in `H01SubgraphSpace`. -/
instance : SMul ℝ (H01SubgraphSpace G Ω ω μ hG hΩ) :=
  ⟨fun c u ↦ ⟨c • u.toFun, fun x hx ↦ by simp [u.zero_outside x hx]⟩⟩
/-- Additive commutative group structure on `H01SubgraphSpace`. -/
instance instAddCommGroupH01SubgraphSpace : AddCommGroup (H01SubgraphSpace G Ω ω μ hG hΩ) :=
  Function.Injective.addCommGroup DFunLike.coe DFunLike.coe_injective
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
/-- Real vector space structure on `H01SubgraphSpace`. -/
instance instModuleH01SubgraphSpace : Module ℝ (H01SubgraphSpace G Ω ω μ hG hΩ) :=
  Function.Injective.module ℝ ⟨⟨DFunLike.coe, rfl⟩, fun _ _ ↦ rfl⟩
    DFunLike.coe_injective (fun _ _ ↦ rfl)
@[simp, grind =] lemma h01SubgraphSpace_zero_apply (x : V) :
    (0 : H01SubgraphSpace G Ω ω μ hG hΩ) x = 0 := rfl
@[simp, grind =] lemma h01SubgraphSpace_add_apply (u v : H01SubgraphSpace G Ω ω μ hG hΩ)
    (x : V) : (u + v) x = u x + v x := rfl
@[simp, grind =] lemma h01SubgraphSpace_neg_apply (u : H01SubgraphSpace G Ω ω μ hG hΩ)
    (x : V) : (-u) x = -u x := rfl
@[simp, grind =] lemma h01SubgraphSpace_sub_apply (u v : H01SubgraphSpace G Ω ω μ hG hΩ)
    (x : V) : (u - v) x = u x - v x := rfl
@[simp, grind =] lemma h01SubgraphSpace_smul_apply (c : ℝ) (u : H01SubgraphSpace G Ω ω μ hG hΩ)
    (x : V) : (c • u) x = c * u x := rfl
/-- The `InnerProductSpace.Core` defining the $H_0^1(\bar{\Omega})$ inner product. -/
@[instance_reducible]
noncomputable def h01SubgraphSpaceCore (G : SimpleGraph V) (Ω : Finset V) (ω : V → V → ℝ)
    (μ : V → ℝ) (hG : IsWeightedGraph G ω μ) (hΩ : IsSubgraphDomain G Ω) :
    InnerProductSpace.Core ℝ (H01SubgraphSpace G Ω ω μ hG hΩ) where
  inner u v :=
    graphIntegral μ (subgraphClosure G Ω) (fun x ↦ gradFormOmega G Ω ω μ u v x + u x * v x)
  conj_inner_symm u v := by
    simp only [starRingEnd_apply, star_trivial]
    exact graphIntegral_congr fun x _ ↦ by rw [gradFormOmega_symm, mul_comm (v x) (u x)]
  re_inner_nonneg u := by
    simp only [RCLike.re_to_real]
    exact graphIntegral_nonneg (fun x _ ↦ (hG.mu_pos x).le) fun x _ ↦
      add_nonneg (gradFormOmega_nonneg hG u x) (mul_self_nonneg (u x))
  add_left u v w := by
    rw [← graphIntegral_add]; refine graphIntegral_congr fun x _ ↦ ?_
    change gradFormOmega G Ω ω μ (⇑u + ⇑v) ⇑w x + (u + v) x * w x =
      gradFormOmega G Ω ω μ ⇑u ⇑w x + u x * w x + (gradFormOmega G Ω ω μ ⇑v ⇑w x + v x * w x)
    rw [gradFormOmega_add_left, h01SubgraphSpace_add_apply]; ring
  smul_left u v c := by
    simp only [starRingEnd_apply, star_trivial, ← graphIntegral_smul]
    refine graphIntegral_congr fun x _ ↦ ?_
    change gradFormOmega G Ω ω μ (c • ⇑u) ⇑v x + (c • u) x * v x =
      c • (gradFormOmega G Ω ω μ ⇑u ⇑v x + u x * v x)
    rw [gradFormOmega_smul_left, h01SubgraphSpace_smul_apply, smul_eq_mul]; ring
  definite u hu := by
    have hzero := (graphIntegral_eq_zero_iff (fun x _ ↦ hG.mu_pos x) fun x _ ↦
      add_nonneg (gradFormOmega_nonneg hG u x) (mul_self_nonneg (u x))).mp hu
    ext x; by_cases hx : x ∈ Ω
    · have hcx := hzero x (subset_subgraphClosure G Ω hx); change u x = 0
      exact mul_self_eq_zero.mp (le_antisymm
        (by linarith [gradFormOmega_nonneg (Ω := Ω) hG u x]) (mul_self_nonneg (u x)))
    · exact u.zero_outside x hx
/-- Normed additive commutative group structure on `H01SubgraphSpace`. -/
noncomputable instance instNormedAddCommGroupH01SubgraphSpace :
    NormedAddCommGroup (H01SubgraphSpace G Ω ω μ hG hΩ) :=
  (h01SubgraphSpaceCore G Ω ω μ hG hΩ).toNormedAddCommGroup
/-- Real inner product space structure on `H01SubgraphSpace`. -/
noncomputable instance instInnerProductSpaceH01SubgraphSpace :
    InnerProductSpace ℝ (H01SubgraphSpace G Ω ω μ hG hΩ) :=
  InnerProductSpace.ofCore (h01SubgraphSpaceCore G Ω ω μ hG hΩ).toCore
/-- Explicit formula for the $H_0^1(\bar{\Omega})$ inner product. -/
theorem h01SubgraphSpace_inner_eq (u v : H01SubgraphSpace G Ω ω μ hG hΩ) :
    ⟪u, v⟫_ℝ = graphIntegral μ (subgraphClosure G Ω)
      (fun x ↦ gradFormOmega G Ω ω μ u v x + u x * v x) := rfl
/-- Explicit formula for the squared $H_0^1(\bar{\Omega})$ norm. -/
theorem h01SubgraphSpace_norm_sq_eq (u : H01SubgraphSpace G Ω ω μ hG hΩ) :
    ‖u‖ ^ 2 = graphIntegral μ (subgraphClosure G Ω)
      (fun x ↦ gradFormOmega G Ω ω μ u u x + u x * u x) := by
  rw [← real_inner_self_eq_norm_sq, h01SubgraphSpace_inner_eq]
/-- Weak-form identity $\langle u, v \rangle_{H_0^1(\bar{\Omega})} =
\int_\Omega v (-\Delta_\Omega u + u)\,d\mu$. -/
theorem h01SubgraphSpace_inner_eq_laplacianOmega (u v : H01SubgraphSpace G Ω ω μ hG hΩ) :
    ⟪u, v⟫_ℝ = graphIntegral μ Ω (fun x ↦ v x * (-laplacianOmega G Ω ω μ u x + u x)) := by
  classical
  rw [h01SubgraphSpace_inner_eq, show (fun x ↦ gradFormOmega G Ω ω μ u v x + u x * v x) =
    gradFormOmega G Ω ω μ u v + (fun x ↦ u x * v x) from rfl, graphIntegral_add,
    green_first_omega hG Ω u v]
  have hBdry : graphIntegral μ (vertexBoundary G Ω) (fun z ↦ v z * normalDeriv Ω ω μ u z) = 0 := by
    rw [graphIntegral_def]
    exact Finset.sum_eq_zero fun z hz ↦ by
      rw [h01SubgraphSpace_boundary_eq_zero v hz, zero_mul, mul_zero]
  have huv : graphIntegral μ (subgraphClosure G Ω) (fun x ↦ u x * v x) =
      graphIntegral μ Ω (fun x ↦ u x * v x) := by
    rw [graphIntegral_def, subgraphClosure_def, Finset.sum_union (disjoint_vertexBoundary G Ω),
      graphIntegral_def]
    have h0 : ∑ z ∈ vertexBoundary G Ω, μ z * (u z * v z) = 0 := Finset.sum_eq_zero fun z hz ↦ by
      rw [h01SubgraphSpace_boundary_eq_zero u hz, zero_mul, mul_zero]
    rw [h0, add_zero]
  rw [hBdry, add_zero, huv, graphIntegral_def, graphIntegral_def, graphIntegral_def,
    ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Because $\Omega$ is connected and $\partial \Omega \ne \emptyset$, vanishing Dirichlet energy on
$H_0^1(\bar{\Omega})$ implies $u = 0$. -/
theorem h01SubgraphSpace_eq_zero_of_gradFormOmega_eq_zero
    {u : H01SubgraphSpace G Ω ω μ hG hΩ}
    (hu : graphIntegral μ (subgraphClosure G Ω) (gradFormOmega G Ω ω μ u u) = 0) : u = 0 := by
  classical
  have hzero := (graphIntegral_eq_zero_iff (fun x _ ↦ hG.mu_pos x)
    (fun x _ ↦ gradFormOmega_nonneg hG u x)).mp hu
  have hadj_eq : ∀ {x y : V}, x ∈ Ω → y ∈ subgraphClosure G Ω → G.Adj x y → u y = u x := by
    intro x y hx hy hadj
    have hgx := hzero x (subset_subgraphClosure G Ω hx); rw [gradFormOmega_def, mul_eq_zero] at hgx
    have hsum := hgx.resolve_left (by positivity [hG.mu_pos x])
    rw [Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦ by
      rw [show (if x ∈ Ω ∨ w ∈ Ω then ω x w else 0) * (u w - u x) * (u w - u x) =
        (if x ∈ Ω ∨ w ∈ Ω then ω x w else 0) * (u w - u x) ^ 2 by ring]
      exact mul_nonneg (by split_ifs <;> [exact hG.nonneg x w; exact le_rfl]) (sq_nonneg _)]
      at hsum
    have hy0 := hsum y hy; simp only [hx, true_or, ↓reduceIte, mul_assoc] at hy0
    exact sub_eq_zero.mp (mul_self_eq_zero.mp ((mul_eq_zero.mp hy0).resolve_left
      (hG.pos_of_adj hadj).ne'))
  obtain ⟨z₀, hz₀⟩ := hΩ.boundary_nonempty
  obtain ⟨_, y₀, hy₀, hadj₀⟩ := (mem_vertexBoundary_iff G Ω z₀).mp hz₀
  have hy₀_zero : u y₀ = 0 := by
    linarith [hadj_eq hy₀ (vertexBoundary_subset_subgraphClosure G Ω hz₀) hadj₀.symm,
      h01SubgraphSpace_boundary_eq_zero u hz₀]
  have hwalk_eq : ∀ {a b : {p // p ∈ Ω}}, (G.induce (Ω : Set V)).Walk a b → u a.1 = u b.1 := by
    intro a b w; induction w with
    | nil => rfl
    | @cons a c b hstep _ ih =>
      exact (hadj_eq a.2 (subset_subgraphClosure G Ω c.2) hstep).symm.trans ih
  ext x; by_cases hx : x ∈ Ω
  · obtain ⟨w⟩ := hΩ.connected.preconnected ⟨x, hx⟩ ⟨y₀, hy₀⟩
    change u x = (0 : H01SubgraphSpace G Ω ω μ hG hΩ) x
    rw [hwalk_eq w, hy₀_zero, h01SubgraphSpace_zero_apply]
  · exact h01SubgraphSpace_eq_zero_of_notMem u hx
/-- Auxiliary zero-extension of a function on `Ω` to `V`. -/
noncomputable def h01Extend (Ω : Finset V) (f : {x // x ∈ Ω} → ℝ) (x : V) : ℝ := by
  classical exact (if hx : x ∈ Ω then f ⟨x, hx⟩ else 0)
/-- The linear equivalence $H_0^1(\bar{\Omega}) \simeq_\mathbb{R} (\Omega \to \mathbb{R})$. -/
noncomputable def h01SubgraphSpaceLinearEquiv (G : SimpleGraph V) (Ω : Finset V) (ω : V → V → ℝ)
    (μ : V → ℝ) (hG : IsWeightedGraph G ω μ) (hΩ : IsSubgraphDomain G Ω) :
    H01SubgraphSpace G Ω ω μ hG hΩ ≃ₗ[ℝ] ({x // x ∈ Ω} → ℝ) where
  toFun u a := u a.1
  invFun f := ⟨h01Extend Ω f, fun x hx ↦ by classical simp [h01Extend, hx]⟩
  left_inv u := by
    classical ext x; change h01Extend Ω (fun a ↦ u a.1) x = u x
    dsimp [h01Extend]; split_ifs with hx
    · rfl
    · exact (u.zero_outside x hx).symm
  right_inv f := by
    classical ext a; change h01Extend Ω f a.1 = f a
    dsimp [h01Extend]; split_ifs with hx
    · rfl
    · exact absurd a.2 hx
  map_add' _ _ := rfl; map_smul' _ _ := rfl
@[simp, grind =] lemma h01SubgraphSpaceLinearEquiv_apply (u : H01SubgraphSpace G Ω ω μ hG hΩ)
    (a : {x // x ∈ Ω}) : h01SubgraphSpaceLinearEquiv G Ω ω μ hG hΩ u a = u a.1 := rfl
@[simp, grind =] lemma h01SubgraphSpaceLinearEquiv_symm_apply (f : {x // x ∈ Ω} → ℝ) {x : V}
    (hx : x ∈ Ω) : (h01SubgraphSpaceLinearEquiv G Ω ω μ hG hΩ).symm f x = f ⟨x, hx⟩ := by
  classical change h01Extend Ω f x = f ⟨x, hx⟩; dsimp [h01Extend]; split_ifs; rfl
/-- Finite-dimensionality of `H01SubgraphSpace` over `ℝ`. -/
instance instFiniteDimensionalH01SubgraphSpace :
    FiniteDimensional ℝ (H01SubgraphSpace G Ω ω μ hG hΩ) :=
  (h01SubgraphSpaceLinearEquiv G Ω ω μ hG hΩ).symm.finiteDimensional
/-- Completeness of `H01SubgraphSpace` as a finite-dimensional real inner product space. -/
noncomputable instance instCompleteSpaceH01SubgraphSpace :
    CompleteSpace (H01SubgraphSpace G Ω ω μ hG hΩ) :=
  FiniteDimensional.completeSpace ℝ (H01SubgraphSpace G Ω ω μ hG hΩ)
end H01Instance
end SobolevSpaces

/-! ### Time-Dependent Function Regularity -/
section ParabolicRegularity
variable {V : Type*} {S : Finset V} {I : Set ℝ} {a b : ℝ}
/-- Space-time continuity $C^0(S \times I)$. -/
def IsParabolicC0 (S : Finset V) (I : Set ℝ) (u : V → ℝ → ℝ) : Prop := ∀ x ∈ S, ContinuousOn (u x) I
lemma isParabolicC0_def (S : Finset V) (I : Set ℝ) (u : V → ℝ → ℝ) :
    IsParabolicC0 S I u = ∀ x ∈ S, ContinuousOn (u x) I := rfl
@[simp, grind =] lemma isParabolicC0_iff (S : Finset V) (I : Set ℝ) (u : V → ℝ → ℝ) :
    IsParabolicC0 S I u ↔ ∀ x ∈ S, ContinuousOn (u x) I := Iff.rfl
lemma IsParabolicC0.continuousOn {u : V → ℝ → ℝ} (hu : IsParabolicC0 S I u) {x : V} (hx : x ∈ S) :
    ContinuousOn (u x) I := hu x hx
lemma IsParabolicC0.mono {T : Finset V} {J : Set ℝ} {u : V → ℝ → ℝ} (hST : T ⊆ S) (hIJ : J ⊆ I)
    (hu : IsParabolicC0 S I u) : IsParabolicC0 T J u := fun x hx ↦ (hu x (hST hx)).mono hIJ
lemma isParabolicC0_zero : IsParabolicC0 S I 0 := fun _ _ ↦ continuousOn_const
lemma isParabolicC0_const (c : V → ℝ) : IsParabolicC0 S I (fun x _ ↦ c x) :=
  fun _ _ ↦ continuousOn_const
lemma IsParabolicC0.add {u v : V → ℝ → ℝ} (hu : IsParabolicC0 S I u) (hv : IsParabolicC0 S I v) :
    IsParabolicC0 S I (u + v) := fun x hx ↦ (hu x hx).add (hv x hx)
lemma IsParabolicC0.neg {u : V → ℝ → ℝ} (hu : IsParabolicC0 S I u) : IsParabolicC0 S I (-u) :=
  fun x hx ↦ (hu x hx).neg
lemma IsParabolicC0.sub {u v : V → ℝ → ℝ} (hu : IsParabolicC0 S I u) (hv : IsParabolicC0 S I v) :
    IsParabolicC0 S I (u - v) := fun x hx ↦ (hu x hx).sub (hv x hx)
lemma IsParabolicC0.smul (c : ℝ) {u : V → ℝ → ℝ} (hu : IsParabolicC0 S I u) :
    IsParabolicC0 S I (c • u) := fun x hx ↦ continuousOn_const.mul (hu x hx)
lemma IsParabolicC0.intervalIntegrable {u : V → ℝ → ℝ} (hu : IsParabolicC0 S (Set.uIcc a b) u)
    {x : V} (hx : x ∈ S) : IntervalIntegrable (u x) MeasureTheory.volume a b :=
  (hu x hx).intervalIntegrable
/-- Space-time continuous differentiability $C^1(S \times I)$ with prescribed time derivative
$u'$. -/
def IsParabolicC1 (S : Finset V) (I : Set ℝ) (u u' : V → ℝ → ℝ) : Prop :=
  (∀ x ∈ S, ∀ t ∈ I, HasDerivWithinAt (u x) (u' x t) I t) ∧ (∀ x ∈ S, ContinuousOn (u' x) I)
lemma isParabolicC1_def (S : Finset V) (I : Set ℝ) (u u' : V → ℝ → ℝ) : IsParabolicC1 S I u u' =
    ((∀ x ∈ S, ∀ t ∈ I, HasDerivWithinAt (u x) (u' x t) I t) ∧ (∀ x ∈ S, ContinuousOn (u' x) I)) :=
  rfl
@[simp, grind =] lemma isParabolicC1_iff (S : Finset V) (I : Set ℝ) (u u' : V → ℝ → ℝ) :
    IsParabolicC1 S I u u' ↔ (∀ x ∈ S, ∀ t ∈ I, HasDerivWithinAt (u x) (u' x t) I t) ∧
      (∀ x ∈ S, ContinuousOn (u' x) I) := Iff.rfl
lemma IsParabolicC1.hasDerivWithinAt {u u' : V → ℝ → ℝ} (hu : IsParabolicC1 S I u u') {x : V}
    (hx : x ∈ S) {t : ℝ} (ht : t ∈ I) : HasDerivWithinAt (u x) (u' x t) I t := hu.1 x hx t ht
lemma IsParabolicC1.continuousOn_deriv {u u' : V → ℝ → ℝ} (hu : IsParabolicC1 S I u u') {x : V}
    (hx : x ∈ S) : ContinuousOn (u' x) I := hu.2 x hx
lemma IsParabolicC1.isParabolicC0 {u u' : V → ℝ → ℝ} (hu : IsParabolicC1 S I u u') :
    IsParabolicC0 S I u := fun x hx t ht ↦ (hu.1 x hx t ht).continuousWithinAt
lemma IsParabolicC1.mono {T : Finset V} {J : Set ℝ} {u u' : V → ℝ → ℝ} (hST : T ⊆ S) (hIJ : J ⊆ I)
    (hu : IsParabolicC1 S I u u') : IsParabolicC1 T J u u' :=
  ⟨fun x hx t ht ↦ (hu.1 x (hST hx) t (hIJ ht)).mono hIJ, fun x hx ↦ (hu.2 x (hST hx)).mono hIJ⟩
lemma isParabolicC1_zero : IsParabolicC1 S I 0 0 :=
  ⟨fun _ _ _ _ ↦ hasDerivWithinAt_const _ _ _, fun _ _ ↦ continuousOn_const⟩
lemma isParabolicC1_const (c : V → ℝ) : IsParabolicC1 S I (fun x _ ↦ c x) 0 :=
  ⟨fun _ _ _ _ ↦ hasDerivWithinAt_const _ _ _, fun _ _ ↦ continuousOn_const⟩
lemma IsParabolicC1.add {u u' v v' : V → ℝ → ℝ} (hu : IsParabolicC1 S I u u')
    (hv : IsParabolicC1 S I v v') : IsParabolicC1 S I (u + v) (u' + v') :=
  ⟨fun x hx t ht ↦ (hu.1 x hx t ht).add (hv.1 x hx t ht), fun x hx ↦ (hu.2 x hx).add (hv.2 x hx)⟩
lemma IsParabolicC1.neg {u u' : V → ℝ → ℝ} (hu : IsParabolicC1 S I u u') :
    IsParabolicC1 S I (-u) (-u') :=
  ⟨fun x hx t ht ↦ (hu.1 x hx t ht).neg, fun x hx ↦ (hu.2 x hx).neg⟩
lemma IsParabolicC1.sub {u u' v v' : V → ℝ → ℝ} (hu : IsParabolicC1 S I u u')
    (hv : IsParabolicC1 S I v v') : IsParabolicC1 S I (u - v) (u' - v') :=
  ⟨fun x hx t ht ↦ (hu.1 x hx t ht).sub (hv.1 x hx t ht), fun x hx ↦ (hu.2 x hx).sub (hv.2 x hx)⟩
lemma IsParabolicC1.smul (c : ℝ) {u u' : V → ℝ → ℝ} (hu : IsParabolicC1 S I u u') :
    IsParabolicC1 S I (c • u) (c • u') :=
  ⟨fun x hx t ht ↦ (hu.1 x hx t ht).const_mul c, fun x hx ↦ continuousOn_const.mul (hu.2 x hx)⟩
lemma IsParabolicC1.intervalIntegrable_deriv {u u' : V → ℝ → ℝ}
    (hu : IsParabolicC1 S (Set.uIcc a b) u u') {x : V} (hx : x ∈ S) :
    IntervalIntegrable (u' x) MeasureTheory.volume a b := (hu.2 x hx).intervalIntegrable
/-- Space-time integrability $L^1(S \times (a, b))$. -/
def IsParabolicL1 (S : Finset V) (a b : ℝ) (f : V → ℝ → ℝ) : Prop :=
  ∀ x ∈ S, MeasureTheory.IntegrableOn (f x) (Set.Ioo a b) MeasureTheory.volume
lemma isParabolicL1_def (S : Finset V) (a b : ℝ) (f : V → ℝ → ℝ) : IsParabolicL1 S a b f =
    ∀ x ∈ S, MeasureTheory.IntegrableOn (f x) (Set.Ioo a b) MeasureTheory.volume := rfl
@[simp, grind =] lemma isParabolicL1_iff (S : Finset V) (a b : ℝ) (f : V → ℝ → ℝ) :
    IsParabolicL1 S a b f ↔
      ∀ x ∈ S, MeasureTheory.IntegrableOn (f x) (Set.Ioo a b) MeasureTheory.volume := Iff.rfl
lemma IsParabolicL1.integrableOn {f : V → ℝ → ℝ} (hf : IsParabolicL1 S a b f) {x : V}
    (hx : x ∈ S) : MeasureTheory.IntegrableOn (f x) (Set.Ioo a b) MeasureTheory.volume := hf x hx
lemma IsParabolicL1.mono {T : Finset V} {c d : ℝ} {f : V → ℝ → ℝ} (hST : T ⊆ S) (hac : a ≤ c)
    (hdb : d ≤ b) (hf : IsParabolicL1 S a b f) : IsParabolicL1 T c d f :=
  fun x hx ↦ (hf x (hST hx)).mono_set (Set.Ioo_subset_Ioo hac hdb)
lemma isParabolicL1_zero : IsParabolicL1 S a b 0 :=
  fun _ _ ↦ MeasureTheory.integrableOn_zero
lemma isParabolicL1_const (c : V → ℝ) : IsParabolicL1 S a b (fun x _ ↦ c x) :=
  fun _ _ ↦ MeasureTheory.integrableOn_const (hs := measure_Ioo_lt_top.ne)
lemma IsParabolicL1.add {f g : V → ℝ → ℝ} (hf : IsParabolicL1 S a b f)
    (hg : IsParabolicL1 S a b g) : IsParabolicL1 S a b (f + g) := fun x hx ↦ (hf x hx).add (hg x hx)
lemma IsParabolicL1.neg {f : V → ℝ → ℝ} (hf : IsParabolicL1 S a b f) : IsParabolicL1 S a b (-f) :=
  fun x hx ↦ (hf x hx).neg
lemma IsParabolicL1.sub {f g : V → ℝ → ℝ} (hf : IsParabolicL1 S a b f)
    (hg : IsParabolicL1 S a b g) : IsParabolicL1 S a b (f - g) := fun x hx ↦ (hf x hx).sub (hg x hx)
lemma IsParabolicL1.smul (c : ℝ) {f : V → ℝ → ℝ} (hf : IsParabolicL1 S a b f) :
    IsParabolicL1 S a b (c • f) := fun x hx ↦ (hf x hx).smul c
/-- Space-time $L^1$ integrability on `(a, b)` yields interval integrability on `a..b` when
`a ≤ b`. -/
theorem IsParabolicL1.intervalIntegrable (hab : a ≤ b) {f : V → ℝ → ℝ}
    (hf : IsParabolicL1 S a b f) {x : V} (hx : x ∈ S) :
    IntervalIntegrable (f x) MeasureTheory.volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr (hf x hx)
end ParabolicRegularity

/-! ### Non-Vacuity Witness on a Concrete Finite Connected Weighted Graph -/
section Witness
/-- Non-vacuity witness: the complete graph on `Fin 2` with unit weights and subdomain `{0}`
satisfies `IsWeightedGraph` and `IsSubgraphDomain`. -/
theorem exists_isWeightedGraph_isSubgraphDomain_fin2 :
    ∃ (G : SimpleGraph (Fin 2)) (Ω : Finset (Fin 2)) (ω : Fin 2 → Fin 2 → ℝ)
      (μ : Fin 2 → ℝ), IsWeightedGraph G ω μ ∧ IsSubgraphDomain G Ω := by
  let G : SimpleGraph (Fin 2) := ⊤; let Ω : Finset (Fin 2) := {0}
  let ω : Fin 2 → Fin 2 → ℝ := fun x y ↦ if x ≠ y then 1 else 0
  refine ⟨G, Ω, ω, fun _ ↦ 1, ⟨⟨fun u v ↦ ?_⟩, fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_,
      fun _ ↦ by norm_num⟩, ⟨⟨1, ?_⟩, @Connected.mk _ _ (fun u v ↦ ?_) ⟨⟨0, by simp [Ω]⟩⟩⟩⟩
  · by_cases h : u = v <;> [exact h ▸ Reachable.refl u; exact Adj.reachable (by simp [G, h])]
  · dsimp only [ω]; split_ifs <;> norm_num
  · dsimp only [ω]; simp [ne_comm]
  · dsimp only [G, ω]; by_cases h : x = y <;> simp [h]
  · rw [mem_vertexBoundary_iff]; exact ⟨by simp [Ω], 0, by simp [Ω], by simp [G]⟩
  · have hu : u.1 = 0 := by simpa [Ω] using u.2
    have hv : v.1 = 0 := by simpa [Ω] using v.2
    exact Subtype.ext (hu.trans hv.symm) ▸ Reachable.refl u
end Witness

end Papers.arxiv_2208_06637
