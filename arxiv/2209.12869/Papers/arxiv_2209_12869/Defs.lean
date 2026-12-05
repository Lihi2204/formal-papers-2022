module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sushovan Majhi, Carola Wenk, "Distance
   Measures for Geometric Graphs", arXiv:2209.12869, https://arxiv.org/abs/2209.12869. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Sym.Sym2
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Geometric Graphs and Edit Operations

This module formalizes the foundational definitions from Sections 2 and 2.1 of Sushovan Majhi and
Carola Wenk, *Distance Measures for Geometric Graphs* (`arXiv:2209.12869`,
`main.tex`):

- Geometric graphs in `ℝ^d` (`def:graph`, `main.tex:155-169`) and isolated-vertex-free geometric
  graphs `𝒢₀(ℝ^d)`.
- Allowed edit operations (Table 1, `main.tex:187-203`), edit paths (`def:path`,
  `main.tex:204-212`), edit-path cost (`def:edit-cost`, `main.tex:222-226`), geometric edit
  distance `ged` (`def:ged`, `main.tex:229-235`), and vertex/edge orbits (`main.tex:318-326`,
  `main.tex:394-402`).
-/

public section

namespace Papers.arxiv_2209_12869

/-! ### Euclidean points, edges, and segments -/

/-- A point in `d`-dimensional Euclidean space `ℝ^d`. -/
abbrev Point (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- The Euclidean length `|e|` of an undirected edge `e = {a, b}` in `ℝ^d`. -/
noncomputable def edgeLen {d : ℕ} (e : Sym2 (Point d)) : ℝ :=
  Sym2.lift ⟨fun a b ↦ dist a b, fun a b ↦ dist_comm a b⟩ e

/-- The length of `s(a, b)` is the Euclidean distance `dist a b`. -/
@[simp]
theorem edgeLen_mk {d : ℕ} (a b : Point d) : edgeLen s(a, b) = dist a b := by rfl

/-- Every edge has nonnegative Euclidean length. -/
theorem edgeLen_nonneg {d : ℕ} (e : Sym2 (Point d)) : 0 ≤ edgeLen e := by
  induction e using Sym2.ind with
  | _ a b => exact dist_nonneg (x := a) (y := b)

/-- The Euclidean length of an edge is zero iff it is a diagonal (self-loop). -/
theorem edgeLen_eq_zero_iff {d : ℕ} {e : Sym2 (Point d)} : edgeLen e = 0 ↔ e.IsDiag := by
  induction e using Sym2.ind with
  | _ a b => simp [edgeLen_mk, dist_eq_zero]

/-- The Euclidean length of an edge is strictly positive iff it is not a diagonal. -/
theorem edgeLen_pos_iff {d : ℕ} {e : Sym2 (Point d)} : 0 < edgeLen e ↔ ¬ e.IsDiag := by
  constructor
  · intro h hdiag
    have h0 := edgeLen_eq_zero_iff.mpr hdiag
    linarith
  · intro h
    have hne : edgeLen e ≠ 0 := mt edgeLen_eq_zero_iff.mp h
    exact lt_of_le_of_ne (edgeLen_nonneg e) hne.symm

/-- The closed Euclidean straight-line segment `\overline{ab}` of an edge `e = {a, b}`. -/
def edgeSegment {d : ℕ} (e : Sym2 (Point d)) : Set (Point d) :=
  Sym2.lift ⟨fun a b ↦ segment ℝ a b, fun a b ↦ segment_symm ℝ a b⟩ e

/-- The segment of `s(a, b)` is `segment ℝ a b`. -/
@[simp]
theorem edgeSegment_mk {d : ℕ} (a b : Point d) : edgeSegment s(a, b) = segment ℝ a b := by rfl

/-- Endpoints of an edge belong to its closed line segment. -/
theorem mem_edgeSegment_of_mem {d : ℕ} {e : Sym2 (Point d)} {v : Point d} (hv : v ∈ e) :
    v ∈ edgeSegment e := by
  induction e using Sym2.ind with
  | _ a b =>
    simp only [Sym2.mem_iff, edgeSegment_mk] at hv ⊢
    rcases hv with hv | hv
    · rw [hv]; exact left_mem_segment ℝ a b
    · rw [hv]; exact right_mem_segment ℝ a b

/-! ### Embedded graphs and geometric graphs -/

/-- A finite simple combinatorial graph whose vertices are points of `ℝ^d`, without requiring edge
segments to be non-crossing. Intermediate states along an edit path (`main.tex:213`) have this type.
-/
@[ext]
structure EmbeddedGraph (d : ℕ) where
  /-- Finite set of vertices embedded in `ℝ^d`. -/
  vertices : Finset (Point d)
  /-- Finite set of undirected edges between distinct vertices. -/
  edges : Finset (Sym2 (Point d))
  /-- No self-loops. -/
  loopless : ∀ e ∈ edges, ¬ e.IsDiag
  /-- Every endpoint of an edge belongs to `vertices`. -/
  edges_mem_vertices : ∀ e ∈ edges, ∀ v ∈ e, v ∈ vertices

/-- The empty embedded graph in `ℝ^d`. -/
def EmbeddedGraph.empty (d : ℕ) : EmbeddedGraph d where
  vertices := ∅
  edges := ∅
  loopless := by simp
  edges_mem_vertices := by simp

/-- The empty embedded graph has no vertices. -/
@[simp]
theorem EmbeddedGraph.empty_vertices (d : ℕ) : (EmbeddedGraph.empty d).vertices = ∅ := by rfl

/-- The empty embedded graph has no edges. -/
@[simp]
theorem EmbeddedGraph.empty_edges (d : ℕ) : (EmbeddedGraph.empty d).edges = ∅ := by rfl

/-- The volume `Vol(G)` of an embedded graph is the sum of its Euclidean edge lengths
(`main.tex:168`). -/
noncomputable def EmbeddedGraph.volume {d : ℕ} (G : EmbeddedGraph d) : ℝ :=
  ∑ e ∈ G.edges, edgeLen e

/-- Volume of an embedded graph equals the sum of its edge lengths. -/
theorem EmbeddedGraph.volume_eq_sum {d : ℕ} (G : EmbeddedGraph d) :
    G.volume = ∑ e ∈ G.edges, edgeLen e := by rfl

/-- The volume of an embedded graph is nonnegative. -/
theorem EmbeddedGraph.volume_nonneg {d : ℕ} (G : EmbeddedGraph d) : 0 ≤ G.volume :=
  Finset.sum_nonneg fun e _ ↦ edgeLen_nonneg e

/-- The finite set of edges of `G` incident to `v`. -/
noncomputable def EmbeddedGraph.incidentEdges {d : ℕ} (G : EmbeddedGraph d) (v : Point d) :
    Finset (Sym2 (Point d)) :=
  @Finset.filter _ (fun e ↦ v ∈ e) (Classical.decPred _) G.edges

/-- Membership characterization for `EmbeddedGraph.incidentEdges`. -/
@[simp]
theorem EmbeddedGraph.mem_incidentEdges {d : ℕ} {G : EmbeddedGraph d} {v : Point d}
    {e : Sym2 (Point d)} : e ∈ G.incidentEdges v ↔ e ∈ G.edges ∧ v ∈ e := by
  simp [EmbeddedGraph.incidentEdges]

/-- The degree of a vertex `v` in an embedded graph `G`. -/
noncomputable def EmbeddedGraph.degree {d : ℕ} (G : EmbeddedGraph d) (v : Point d) : ℕ :=
  (G.incidentEdges v).card

/-- Degree equals the cardinality of `incidentEdges`. -/
theorem EmbeddedGraph.degree_eq_card {d : ℕ} (G : EmbeddedGraph d) (v : Point d) :
    G.degree v = (G.incidentEdges v).card := by rfl

/-- The maximum vertex degree `Δ(G)` of an embedded graph `G`. -/
noncomputable def EmbeddedGraph.maxDegree {d : ℕ} (G : EmbeddedGraph d) : ℕ :=
  G.vertices.sup G.degree

/-- Every vertex's degree is bounded by the maximum degree of `G`. -/
theorem EmbeddedGraph.degree_le_maxDegree {d : ℕ} {G : EmbeddedGraph d} {v : Point d}
    (hv : v ∈ G.vertices) : G.degree v ≤ G.maxDegree :=
  Finset.le_sup (f := G.degree) hv

/-- **Definition 1 (Geometric Graph)** (`def:graph`, `main.tex:155-160`): a finite simple graph
embedded in `ℝ^d` whose Euclidean straight-line edge segments intersect only possibly at common
endpoints. -/
@[ext]
structure GeometricGraph (d : ℕ) extends EmbeddedGraph d where
  /-- Distinct edge segments intersect only possibly at shared endpoints. -/
  noncrossing : ∀ e₁ ∈ edges, ∀ e₂ ∈ edges, e₁ ≠ e₂ →
    edgeSegment e₁ ∩ edgeSegment e₂ ⊆ {x | x ∈ e₁ ∧ x ∈ e₂}

/-- The empty geometric graph in `ℝ^d`. -/
def GeometricGraph.empty (d : ℕ) : GeometricGraph d where
  toEmbeddedGraph := EmbeddedGraph.empty d
  noncrossing := by simp [EmbeddedGraph.empty]

/-- Coercion to `EmbeddedGraph` is injective on `GeometricGraph`. -/
theorem GeometricGraph.toEmbeddedGraph_injective (d : ℕ) :
    Function.Injective (GeometricGraph.toEmbeddedGraph (d := d)) := by
  intro G H h
  cases G; cases H
  simp only [GeometricGraph.mk.injEq]
  exact h

/-- A geometric graph has no isolated vertices (`𝒢₀(ℝ^d)`, `main.tex:162`). -/
@[expose] def GeometricGraph.HasNoIsolatedVertex {d : ℕ} (G : GeometricGraph d) : Prop :=
  ∀ v ∈ G.vertices, ∃ e ∈ G.edges, v ∈ e

/-- The space `𝒢₀(ℝ^d)` of geometric graphs without isolated vertices (`main.tex:162`). -/
@[ext]
structure GeometricGraphNoIsolated (d : ℕ) extends GeometricGraph d where
  /-- Every vertex is incident to at least one edge. -/
  noIsolated : ∀ v ∈ vertices, ∃ e ∈ edges, v ∈ e

/-- The volume `Vol(G)` of a geometric graph (`main.tex:168`). -/
noncomputable def GeometricGraph.volume {d : ℕ} (G : GeometricGraph d) : ℝ :=
  G.toEmbeddedGraph.volume

/-- The volume of a geometric graph equals the sum of its edge lengths. -/
theorem GeometricGraph.volume_eq_sum {d : ℕ} (G : GeometricGraph d) :
    G.volume = ∑ e ∈ G.edges, edgeLen e := by rfl

/-- The volume of a geometric graph is nonnegative. -/
theorem GeometricGraph.volume_nonneg {d : ℕ} (G : GeometricGraph d) : 0 ≤ G.volume :=
  G.toEmbeddedGraph.volume_nonneg

/-- The maximum degree `Δ(G)` of a geometric graph. -/
noncomputable def GeometricGraph.maxDegree {d : ℕ} (G : GeometricGraph d) : ℕ :=
  G.toEmbeddedGraph.maxDegree

/-- Every vertex's degree in a geometric graph is bounded by `G.maxDegree`. -/
theorem GeometricGraph.degree_le_maxDegree {d : ℕ} {G : GeometricGraph d} {v : Point d}
    (hv : v ∈ G.vertices) : G.toEmbeddedGraph.degree v ≤ G.maxDegree :=
  G.toEmbeddedGraph.degree_le_maxDegree hv

/-! ### Dummy vertex/edge conventions and vertex replacement -/

/-- Euclidean distance extended with the dummy vertex `none` (`ε_V`), where
`|a - ε_V| = |ε_V - a| = 0` (`main.tex:182`). -/
noncomputable def optDist {d : ℕ} : Option (Point d) → Option (Point d) → ℝ
  | some a, some b => dist a b
  | _, _ => 0

/-- `optDist` on two real vertices is Euclidean distance. -/
@[simp]
theorem optDist_some_some {d : ℕ} (a b : Point d) : optDist (some a) (some b) = dist a b := by
  rfl

/-- `optDist` with `none` on the left is zero. -/
@[simp]
theorem optDist_none_left {d : ℕ} (x : Option (Point d)) : optDist none x = 0 := by
  cases x <;> rfl

/-- `optDist` with `none` on the right is zero. -/
@[simp]
theorem optDist_none_right {d : ℕ} (x : Option (Point d)) : optDist x none = 0 := by
  cases x <;> rfl

/-- `optDist` is nonnegative. -/
theorem optDist_nonneg {d : ℕ} (x y : Option (Point d)) : 0 ≤ optDist x y := by
  cases x <;> cases y <;> simp [optDist, dist_nonneg]

/-- `optDist` is symmetric. -/
theorem optDist_comm {d : ℕ} (x y : Option (Point d)) : optDist x y = optDist y x := by
  cases x <;> cases y <;> simp [optDist, dist_comm]

/-- `optDist` of an element with itself is zero. -/
@[simp]
theorem optDist_self {d : ℕ} (x : Option (Point d)) : optDist x x = 0 := by
  cases x <;> simp [optDist]

/-- Edge length extended with the dummy edge `none` (`ε_E`), where `|ε_E| = 0` (`main.tex:182`). -/
noncomputable def optEdgeLen {d : ℕ} : Option (Sym2 (Point d)) → ℝ
  | some e => edgeLen e
  | none => 0

/-- `optEdgeLen` of a real edge is `edgeLen`. -/
@[simp]
theorem optEdgeLen_some {d : ℕ} (e : Sym2 (Point d)) : optEdgeLen (some e) = edgeLen e := by rfl

/-- `optEdgeLen` of the dummy edge `none` is zero. -/
@[simp]
theorem optEdgeLen_none {d : ℕ} : optEdgeLen (d := d) none = 0 := by rfl

/-- `optEdgeLen` is nonnegative. -/
theorem optEdgeLen_nonneg {d : ℕ} (e : Option (Sym2 (Point d))) : 0 ≤ optEdgeLen e := by
  cases e with
  | none => simp
  | some e => exact edgeLen_nonneg e

/-- Replace point `u` by `v`, leaving all other points fixed. -/
noncomputable def replacePt {d : ℕ} (u v x : Point d) : Point d :=
  by classical exact if x = u then v else x

/-- `replacePt u v u = v`. -/
@[simp]
theorem replacePt_self {d : ℕ} (u v : Point d) : replacePt u v u = v := by
  classical simp [replacePt]

/-- `replacePt u v x = x` when `x ≠ u`. -/
theorem replacePt_of_ne {d : ℕ} {u v x : Point d} (h : x ≠ u) : replacePt u v x = x := by
  classical simp [replacePt, h]

/-- `replacePt u u` is the identity. -/
@[simp]
theorem replacePt_same {d : ℕ} (u x : Point d) : replacePt u u x = x := by
  classical
  simp only [replacePt]
  split_ifs with h
  · exact h.symm
  · rfl

/-- Replacing `u` by `v` and then `v` by `u` recovers `x` whenever `x ≠ v ∨ x = u`. -/
theorem replacePt_inv {d : ℕ} {u v x : Point d} (hx : x ≠ v ∨ x = u) :
    replacePt v u (replacePt u v x) = x := by
  classical
  by_cases hxu : x = u
  · subst hxu; simp
  · have hxv : x ≠ v := hx.resolve_right hxu
    rw [replacePt_of_ne hxu, replacePt_of_ne hxv]

/-- `replacePt u v` is injective on any set avoiding `v` (except possibly `u`). -/
theorem replacePt_injOn {d : ℕ} {u v : Point d} {S : Set (Point d)} (hv : v ∉ S ∨ v = u) :
    Set.InjOn (replacePt u v) S := by
  intro x hx y hy hxy
  have hx' : x ≠ v ∨ x = u := by
    rcases hv with hv | hvu
    · exact Or.inl fun h ↦ hv (h ▸ hx)
    · rw [hvu]; exact (Classical.em (x = u)).symm
  have hy' : y ≠ v ∨ y = u := by
    rcases hv with hv | hvu
    · exact Or.inl fun h ↦ hv (h ▸ hy)
    · rw [hvu]; exact (Classical.em (y = u)).symm
  calc x = replacePt v u (replacePt u v x) := (replacePt_inv hx').symm
    _ = replacePt v u (replacePt u v y) := congrArg (replacePt v u) hxy
    _ = y := replacePt_inv hy'

/-- Replace vertex `u` by `v` inside an edge `e`. -/
noncomputable def replaceInEdge {d : ℕ} (u v : Point d) (e : Sym2 (Point d)) : Sym2 (Point d) :=
  e.map (replacePt u v)

/-- `replaceInEdge` on `s(a, b)`. -/
@[simp]
theorem replaceInEdge_mk {d : ℕ} (u v a b : Point d) :
    replaceInEdge u v s(a, b) = s(replacePt u v a, replacePt u v b) := by rfl

/-- `replaceInEdge u v` fixes edges not incident to `u`. -/
theorem replaceInEdge_of_not_mem {d : ℕ} {u v : Point d} {e : Sym2 (Point d)} (hu : u ∉ e) :
    replaceInEdge u v e = e := by
  induction e using Sym2.ind with
  | _ a b =>
    simp only [Sym2.mem_iff, not_or] at hu
    simp [replaceInEdge_mk, replacePt_of_ne (Ne.symm hu.1), replacePt_of_ne (Ne.symm hu.2)]

/-- `replaceInEdge u v` followed by `replaceInEdge v u` is the identity on edges avoiding `v`
(unless `v = u`). -/
theorem replaceInEdge_inv {d : ℕ} {u v : Point d} {e : Sym2 (Point d)}
    (hv : v ∉ e ∨ v = u) : replaceInEdge v u (replaceInEdge u v e) = e := by
  induction e using Sym2.ind with
  | _ a b =>
    simp only [Sym2.mem_iff, not_or] at hv
    have ha : a ≠ v ∨ a = u := by
      rcases hv with ⟨h1, _⟩ | hvu
      · exact Or.inl (Ne.symm h1)
      · rw [hvu]; exact (Classical.em (a = u)).symm
    have hb : b ≠ v ∨ b = u := by
      rcases hv with ⟨_, h2⟩ | hvu
      · exact Or.inl (Ne.symm h2)
      · rw [hvu]; exact (Classical.em (b = u)).symm
    simp [replaceInEdge_mk, replacePt_inv ha, replacePt_inv hb]

/-- Membership of `v` in `replaceInEdge u v e` when `v ∉ e ∨ v = u`. -/
theorem mem_replaceInEdge_iff_right {d : ℕ} {u v : Point d} {e : Sym2 (Point d)}
    (hv : v ∉ e ∨ v = u) : v ∈ replaceInEdge u v e ↔ u ∈ e := by
  induction e using Sym2.ind with
  | _ a b =>
    simp only [replaceInEdge_mk, Sym2.mem_iff, not_or] at hv ⊢
    constructor
    · intro h
      rcases h with h | h
      · by_cases hau : a = u
        · exact Or.inl hau.symm
        · rw [replacePt_of_ne hau] at h
          rcases hv with ⟨hva, _⟩ | hvu
          · exact absurd h hva
          · exact absurd (h.symm.trans hvu) hau
      · by_cases hbu : b = u
        · exact Or.inr hbu.symm
        · rw [replacePt_of_ne hbu] at h
          rcases hv with ⟨_, hvb⟩ | hvu
          · exact absurd h hvb
          · exact absurd (h.symm.trans hvu) hbu
    · intro h
      rcases h with h | h
      · rw [← h]; exact Or.inl (replacePt_self u v).symm
      · rw [← h]; exact Or.inr (replacePt_self u v).symm

/-- `replaceInEdge u v` preserves non-diagonality when `v ∉ e ∨ v = u`. -/
theorem replaceInEdge_not_isDiag {d : ℕ} {u v : Point d} {e : Sym2 (Point d)}
    (he : ¬ e.IsDiag) (hv : v ∉ e ∨ v = u) : ¬ (replaceInEdge u v e).IsDiag := by
  induction e using Sym2.ind with
  | _ a b =>
    simp only [Sym2.mk_isDiag_iff, replaceInEdge_mk, Sym2.mem_iff, not_or] at he hv ⊢
    intro h
    have hinj : Set.InjOn (replacePt u v) ({a, b} : Set (Point d)) := by
      apply replacePt_injOn
      rcases hv with ⟨h1, h2⟩ | hvu
      · left; simp [h1, h2]
      · right; exact hvu
    exact he (hinj (by simp) (by simp) h)

/-- Translating one endpoint changes edge length by at most the vertex displacement. -/
theorem abs_edgeLen_sub_replaceInEdge_le {d : ℕ} (u v : Point d) (e : Sym2 (Point d)) :
    |edgeLen e - edgeLen (replaceInEdge u v e)| ≤ dist u v := by
  induction e using Sym2.ind with
  | _ a b =>
    simp only [replaceInEdge_mk, edgeLen_mk]
    by_cases ha : a = u <;> by_cases hb : b = u
    · rw [ha, hb]; simp [dist_nonneg]
    · rw [ha, replacePt_self, replacePt_of_ne hb]
      exact abs_dist_sub_le (x := u) (y := v) (z := b)
    · rw [hb, replacePt_of_ne ha, replacePt_self]
      simpa only [dist_comm a] using abs_dist_sub_le (x := u) (y := v) (z := a)
    · rw [replacePt_of_ne ha, replacePt_of_ne hb, sub_self, abs_zero]
      exact dist_nonneg

/-! ### Edit operations, edit paths, costs, and GED (Table 1, Definitions 2–4) -/

/-- The five allowed elementary edit operations on an embedded graph in `ℝ^d`
(Table 1, `main.tex:187-203`). -/
inductive EditOp (d : ℕ) : Type
  /-- Delete an isolated vertex `u`. -/
  | delVertex (u : Point d)
  /-- Insert a new vertex at `u`. -/
  | insVertex (u : Point d)
  /-- Add a new edge `e` between existing vertices. -/
  | addEdge (e : Sym2 (Point d))
  /-- Delete an existing edge `e`. -/
  | delEdge (e : Sym2 (Point d))
  /-- Translate an existing vertex `u` to `v`. -/
  | translate (u v : Point d)

/-- The inverse operation `o⁻¹` of an edit operation `o` (`main.tex:184`). -/
def EditOp.inv {d : ℕ} : EditOp d → EditOp d
  | .delVertex u => .insVertex u
  | .insVertex u => .delVertex u
  | .addEdge e => .delEdge e
  | .delEdge e => .addEdge e
  | .translate u v => .translate v u

/-- Taking the inverse of an edit operation is an involution. -/
@[simp]
theorem EditOp.inv_inv {d : ℕ} (o : EditOp d) : o.inv.inv = o := by
  cases o <;> rfl

/-- `inv` on `delVertex`. -/
@[simp]
theorem EditOp.inv_delVertex {d : ℕ} (u : Point d) :
    (EditOp.delVertex u).inv = EditOp.insVertex u := by rfl

/-- `inv` on `insVertex`. -/
@[simp]
theorem EditOp.inv_insVertex {d : ℕ} (u : Point d) :
    (EditOp.insVertex u).inv = EditOp.delVertex u := by rfl

/-- `inv` on `addEdge`. -/
@[simp]
theorem EditOp.inv_addEdge {d : ℕ} (e : Sym2 (Point d)) :
    (EditOp.addEdge e).inv = EditOp.delEdge e := by rfl

/-- `inv` on `delEdge`. -/
@[simp]
theorem EditOp.inv_delEdge {d : ℕ} (e : Sym2 (Point d)) :
    (EditOp.delEdge e).inv = EditOp.addEdge e := by rfl

/-- `inv` on `translate`. -/
@[simp]
theorem EditOp.inv_translate {d : ℕ} (u v : Point d) :
    (EditOp.translate u v).inv = EditOp.translate v u := by rfl

/-- Legality predicate for applying an edit operation `o` to an embedded graph `G`
(Table 1 and Definition 2, `main.tex:193-211`). -/
def EditOp.IsLegal {d : ℕ} : EditOp d → EmbeddedGraph d → Prop
  | .delVertex u, G => u ∈ G.vertices ∧ ∀ e ∈ G.edges, u ∉ e
  | .insVertex u, G => u ∉ G.vertices
  | .addEdge e, G => ¬ e.IsDiag ∧ (∀ v ∈ e, v ∈ G.vertices) ∧ e ∉ G.edges
  | .delEdge e, G => e ∈ G.edges
  | .translate u v, G => u ∈ G.vertices ∧ (v ∉ G.vertices ∨ v = u)

/-- Legality characterization for `delVertex`. -/
theorem EditOp.isLegal_delVertex_iff {d : ℕ} (u : Point d) (G : EmbeddedGraph d) :
    (EditOp.delVertex u).IsLegal G ↔ u ∈ G.vertices ∧ ∀ e ∈ G.edges, u ∉ e := by rfl

/-- Legality characterization for `insVertex`. -/
theorem EditOp.isLegal_insVertex_iff {d : ℕ} (u : Point d) (G : EmbeddedGraph d) :
    (EditOp.insVertex u).IsLegal G ↔ u ∉ G.vertices := by rfl

/-- Legality characterization for `addEdge`. -/
theorem EditOp.isLegal_addEdge_iff {d : ℕ} (e : Sym2 (Point d)) (G : EmbeddedGraph d) :
    (EditOp.addEdge e).IsLegal G ↔ ¬ e.IsDiag ∧ (∀ v ∈ e, v ∈ G.vertices) ∧ e ∉ G.edges := by rfl

/-- Legality characterization for `delEdge`. -/
theorem EditOp.isLegal_delEdge_iff {d : ℕ} (e : Sym2 (Point d)) (G : EmbeddedGraph d) :
    (EditOp.delEdge e).IsLegal G ↔ e ∈ G.edges := by rfl

/-- Legality characterization for `translate`. -/
theorem EditOp.isLegal_translate_iff {d : ℕ} (u v : Point d) (G : EmbeddedGraph d) :
    (EditOp.translate u v).IsLegal G ↔ u ∈ G.vertices ∧ (v ∉ G.vertices ∨ v = u) := by rfl

/-- Apply a legal edit operation `o` to an embedded graph `G`. -/
noncomputable def EditOp.apply {d : ℕ} (o : EditOp d) (G : EmbeddedGraph d)
    (h : o.IsLegal G) : EmbeddedGraph d := by
  classical
  cases o with
  | delVertex u =>
    exact
      { vertices := G.vertices.erase u
        edges := G.edges
        loopless := G.loopless
        edges_mem_vertices := fun e he v hv ↦ by
          refine Finset.mem_erase.mpr ⟨?_, G.edges_mem_vertices e he v hv⟩
          rintro rfl
          exact h.2 e he hv }
  | insVertex u =>
    exact
      { vertices := insert u G.vertices
        edges := G.edges
        loopless := G.loopless
        edges_mem_vertices := fun e he v hv ↦
          Finset.mem_insert_of_mem (G.edges_mem_vertices e he v hv) }
  | addEdge e =>
    exact
      { vertices := G.vertices
        edges := insert e G.edges
        loopless := fun e' he' ↦ by
          rcases Finset.mem_insert.mp he' with rfl | he'
          · exact h.1
          · exact G.loopless e' he'
        edges_mem_vertices := fun e' he' v hv ↦ by
          rcases Finset.mem_insert.mp he' with rfl | he'
          · exact h.2.1 v hv
          · exact G.edges_mem_vertices e' he' v hv }
  | delEdge e =>
    exact
      { vertices := G.vertices
        edges := G.edges.erase e
        loopless := fun e' he' ↦ G.loopless e' (Finset.mem_of_mem_erase he')
        edges_mem_vertices := fun e' he' v hv ↦
          G.edges_mem_vertices e' (Finset.mem_of_mem_erase he') v hv }
  | translate u v =>
    exact
      { vertices := G.vertices.image (replacePt u v)
        edges := G.edges.image (replaceInEdge u v)
        loopless := fun e' he' ↦ by
          rcases Finset.mem_image.mp he' with ⟨e, he, rfl⟩
          refine replaceInEdge_not_isDiag (G.loopless e he) ?_
          rcases h.2 with hv | hvu
          · exact Or.inl fun hve ↦ hv (G.edges_mem_vertices e he v hve)
          · exact Or.inr hvu
        edges_mem_vertices := fun e' he' w hw ↦ by
          rcases Finset.mem_image.mp he' with ⟨e, he, rfl⟩
          induction e using Sym2.ind with
          | _ a b =>
            simp only [replaceInEdge_mk, Sym2.mem_iff] at hw
            rcases hw with hw | hw
            · rw [hw]; exact Finset.mem_image_of_mem _ (G.edges_mem_vertices _ he a (by simp))
            · rw [hw]; exact Finset.mem_image_of_mem _ (G.edges_mem_vertices _ he b (by simp)) }

/-- Vertex membership after `delVertex`. -/
theorem EditOp.mem_vertices_apply_delVertex {d : ℕ} {u x : Point d} {G : EmbeddedGraph d}
    (h : (EditOp.delVertex u).IsLegal G) :
    x ∈ ((EditOp.delVertex u).apply G h).vertices ↔ x ≠ u ∧ x ∈ G.vertices := by
  classical
  change x ∈ G.vertices.erase u ↔ x ≠ u ∧ x ∈ G.vertices
  exact Finset.mem_erase

/-- Edge membership after `delVertex`. -/
theorem EditOp.edges_apply_delVertex {d : ℕ} {u : Point d} {G : EmbeddedGraph d}
    (h : (EditOp.delVertex u).IsLegal G) :
    ((EditOp.delVertex u).apply G h).edges = G.edges := by rfl

/-- Vertex membership after `insVertex`. -/
theorem EditOp.mem_vertices_apply_insVertex {d : ℕ} {u x : Point d} {G : EmbeddedGraph d}
    (h : (EditOp.insVertex u).IsLegal G) :
    x ∈ ((EditOp.insVertex u).apply G h).vertices ↔ x = u ∨ x ∈ G.vertices := by
  classical
  change x ∈ insert u G.vertices ↔ x = u ∨ x ∈ G.vertices
  exact Finset.mem_insert

/-- Edge membership after `insVertex`. -/
theorem EditOp.edges_apply_insVertex {d : ℕ} {u : Point d} {G : EmbeddedGraph d}
    (h : (EditOp.insVertex u).IsLegal G) :
    ((EditOp.insVertex u).apply G h).edges = G.edges := by rfl

/-- Vertex set after `addEdge`. -/
theorem EditOp.vertices_apply_addEdge {d : ℕ} {e : Sym2 (Point d)} {G : EmbeddedGraph d}
    (h : (EditOp.addEdge e).IsLegal G) :
    ((EditOp.addEdge e).apply G h).vertices = G.vertices := by rfl

/-- Edge membership after `addEdge`. -/
theorem EditOp.mem_edges_apply_addEdge {d : ℕ} {e e' : Sym2 (Point d)} {G : EmbeddedGraph d}
    (h : (EditOp.addEdge e).IsLegal G) :
    e' ∈ ((EditOp.addEdge e).apply G h).edges ↔ e' = e ∨ e' ∈ G.edges := by
  classical
  change e' ∈ insert e G.edges ↔ e' = e ∨ e' ∈ G.edges
  exact Finset.mem_insert

/-- Vertex set after `delEdge`. -/
theorem EditOp.vertices_apply_delEdge {d : ℕ} {e : Sym2 (Point d)} {G : EmbeddedGraph d}
    (h : (EditOp.delEdge e).IsLegal G) :
    ((EditOp.delEdge e).apply G h).vertices = G.vertices := by rfl

/-- Edge membership after `delEdge`. -/
theorem EditOp.mem_edges_apply_delEdge {d : ℕ} {e e' : Sym2 (Point d)} {G : EmbeddedGraph d}
    (h : (EditOp.delEdge e).IsLegal G) :
    e' ∈ ((EditOp.delEdge e).apply G h).edges ↔ e' ≠ e ∧ e' ∈ G.edges := by
  classical
  change e' ∈ G.edges.erase e ↔ e' ≠ e ∧ e' ∈ G.edges
  exact Finset.mem_erase

/-- Vertex membership after `translate`. -/
theorem EditOp.mem_vertices_apply_translate {d : ℕ} {u v x : Point d} {G : EmbeddedGraph d}
    (h : (EditOp.translate u v).IsLegal G) :
    x ∈ ((EditOp.translate u v).apply G h).vertices ↔ ∃ y ∈ G.vertices, replacePt u v y = x := by
  classical
  change x ∈ G.vertices.image (replacePt u v) ↔ ∃ y ∈ G.vertices, replacePt u v y = x
  exact Finset.mem_image

/-- Edge membership after `translate`. -/
theorem EditOp.mem_edges_apply_translate {d : ℕ} {u v : Point d} {e' : Sym2 (Point d)}
    {G : EmbeddedGraph d} (h : (EditOp.translate u v).IsLegal G) :
    e' ∈ ((EditOp.translate u v).apply G h).edges ↔
      ∃ e ∈ G.edges, replaceInEdge u v e = e' := by
  classical
  change e' ∈ G.edges.image (replaceInEdge u v) ↔ ∃ e ∈ G.edges, replaceInEdge u v e = e'
  exact Finset.mem_image

/-- The inverse operation `o⁻¹` is legal on `o.apply G h`. -/
theorem EditOp.isLegal_inv {d : ℕ} {o : EditOp d} {G : EmbeddedGraph d} (h : o.IsLegal G) :
    o.inv.IsLegal (o.apply G h) := by
  classical
  cases o with
  | delVertex u =>
    change u ∉ G.vertices.erase u
    exact Finset.notMem_erase u G.vertices
  | insVertex u =>
    refine ⟨?_, ?_⟩
    · change u ∈ insert u G.vertices
      exact Finset.mem_insert_self u G.vertices
    · intro e he hue
      exact h (G.edges_mem_vertices e he u hue)
  | addEdge e =>
    change e ∈ insert e G.edges
    exact Finset.mem_insert_self e G.edges
  | delEdge e =>
    refine ⟨G.loopless e h, G.edges_mem_vertices e h, ?_⟩
    change e ∉ G.edges.erase e
    exact Finset.notMem_erase e G.edges
  | translate u v =>
    refine ⟨?_, ?_⟩
    · change v ∈ G.vertices.image (replacePt u v)
      exact Finset.mem_image.mpr ⟨u, h.1, replacePt_self u v⟩
    · by_cases hvu : v = u
      · exact Or.inr hvu.symm
      · left
        change u ∉ G.vertices.image (replacePt u v)
        intro hu'
        rcases Finset.mem_image.mp hu' with ⟨x, hx, hxu⟩
        by_cases hxu' : x = u
        · subst hxu'
          rw [replacePt_self] at hxu
          exact hvu hxu
        · rw [replacePt_of_ne hxu'] at hxu
          exact hxu' hxu

/-- Applying `o⁻¹` to `o.apply G h` recovers `G`. -/
theorem EditOp.apply_inv {d : ℕ} {o : EditOp d} {G : EmbeddedGraph d} (h : o.IsLegal G) :
    o.inv.apply (o.apply G h) (o.isLegal_inv h) = G := by
  classical
  cases o with
  | delVertex u =>
    ext x
    · change x ∈ insert u (G.vertices.erase u) ↔ x ∈ G.vertices
      rw [Finset.insert_erase h.1]
    · rfl
  | insVertex u =>
    ext x
    · change x ∈ (insert u G.vertices).erase u ↔ x ∈ G.vertices
      rw [Finset.erase_insert h]
    · rfl
  | addEdge e =>
    ext x
    · rfl
    · change x ∈ (insert e G.edges).erase e ↔ x ∈ G.edges
      rw [Finset.erase_insert h.2.2]
  | delEdge e =>
    ext x
    · rfl
    · change x ∈ insert e (G.edges.erase e) ↔ x ∈ G.edges
      rw [Finset.insert_erase h]
  | translate u v =>
    ext x
    · change x ∈ (G.vertices.image (replacePt u v)).image (replacePt v u) ↔ x ∈ G.vertices
      rw [Finset.image_image]
      constructor
      · intro hx
        rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
        have hy' : y ≠ v ∨ y = u := by
          rcases h.2 with hv | hvu
          · exact Or.inl fun h' ↦ hv (h' ▸ hy)
          · rw [hvu]; exact (Classical.em (y = u)).symm
        simpa [Function.comp, replacePt_inv hy'] using hy
      · intro hx
        have hx' : x ≠ v ∨ x = u := by
          rcases h.2 with hv | hvu
          · exact Or.inl fun h' ↦ hv (h' ▸ hx)
          · rw [hvu]; exact (Classical.em (x = u)).symm
        exact Finset.mem_image.mpr ⟨x, hx, by simp [Function.comp, replacePt_inv hx']⟩
    · change x ∈ (G.edges.image (replaceInEdge u v)).image (replaceInEdge v u) ↔ x ∈ G.edges
      rw [Finset.image_image]
      constructor
      · intro hx
        rcases Finset.mem_image.mp hx with ⟨e, he, rfl⟩
        have he' : v ∉ e ∨ v = u := by
          rcases h.2 with hv | hvu
          · exact Or.inl fun h' ↦ hv (G.edges_mem_vertices e he v h')
          · exact Or.inr hvu
        simpa [Function.comp, replaceInEdge_inv he'] using he
      · intro hx
        have hx' : v ∉ x ∨ v = u := by
          rcases h.2 with hv | hvu
          · exact Or.inl fun h' ↦ hv (G.edges_mem_vertices x hx v h')
          · exact Or.inr hvu
        exact Finset.mem_image.mpr ⟨x, hx, by simp [Function.comp, replaceInEdge_inv hx']⟩

/-- The cost of a single elementary edit operation `o` on `G` (Table 1, `main.tex:187-203`). -/
noncomputable def EditOp.cost {d : ℕ} (C_V C_E : ℝ) : EditOp d → EmbeddedGraph d → ℝ
  | .delVertex _, _ => 0
  | .insVertex _, _ => 0
  | .addEdge e, _ => C_E * edgeLen e
  | .delEdge e, _ => C_E * edgeLen e
  | .translate u v, G =>
      C_V * dist u v +
        ∑ e ∈ G.incidentEdges u, C_E * |edgeLen e - edgeLen (replaceInEdge u v e)|

/-- Cost of deleting an isolated vertex is zero. -/
@[simp]
theorem EditOp.cost_delVertex {d : ℕ} (C_V C_E : ℝ) (u : Point d) (G : EmbeddedGraph d) :
    (EditOp.delVertex u).cost C_V C_E G = 0 := by rfl

/-- Cost of inserting a vertex is zero. -/
@[simp]
theorem EditOp.cost_insVertex {d : ℕ} (C_V C_E : ℝ) (u : Point d) (G : EmbeddedGraph d) :
    (EditOp.insVertex u).cost C_V C_E G = 0 := by rfl

/-- Cost of adding an edge `e` is `C_E * |e|`. -/
@[simp]
theorem EditOp.cost_addEdge {d : ℕ} (C_V C_E : ℝ) (e : Sym2 (Point d)) (G : EmbeddedGraph d) :
    (EditOp.addEdge e).cost C_V C_E G = C_E * edgeLen e := by rfl

/-- Cost of deleting an edge `e` is `C_E * |e|`. -/
@[simp]
theorem EditOp.cost_delEdge {d : ℕ} (C_V C_E : ℝ) (e : Sym2 (Point d)) (G : EmbeddedGraph d) :
    (EditOp.delEdge e).cost C_V C_E G = C_E * edgeLen e := by rfl

/-- Cost formula for translating vertex `u` to `v`. -/
theorem EditOp.cost_translate {d : ℕ} (C_V C_E : ℝ) (u v : Point d) (G : EmbeddedGraph d) :
    (EditOp.translate u v).cost C_V C_E G =
      C_V * dist u v +
        ∑ e ∈ G.incidentEdges u, C_E * |edgeLen e - edgeLen (replaceInEdge u v e)| := by rfl

/-- Every elementary edit operation has nonnegative cost when `0 ≤ C_V` and `0 ≤ C_E`. -/
theorem EditOp.cost_nonneg {d : ℕ} {C_V C_E : ℝ} (hCV : 0 ≤ C_V) (hCE : 0 ≤ C_E)
    (o : EditOp d) (G : EmbeddedGraph d) : 0 ≤ o.cost C_V C_E G := by
  cases o with
  | delVertex _ => simp [EditOp.cost]
  | insVertex _ => simp [EditOp.cost]
  | addEdge e => exact mul_nonneg hCE (edgeLen_nonneg e)
  | delEdge e => exact mul_nonneg hCE (edgeLen_nonneg e)
  | translate u v =>
    refine add_nonneg (mul_nonneg hCV dist_nonneg) (Finset.sum_nonneg fun e _ ↦ ?_)
    exact mul_nonneg hCE (abs_nonneg _)

/-- Every legal edit operation has the same cost as its inverse applied to the resulting graph
(`main.tex:184-185`). -/
theorem EditOp.cost_inv_apply {d : ℕ} (C_V C_E : ℝ) {o : EditOp d} {G : EmbeddedGraph d}
    (h : o.IsLegal G) : o.inv.cost C_V C_E (o.apply G h) = o.cost C_V C_E G := by
  classical
  cases o with
  | delVertex _ => rfl
  | insVertex _ => rfl
  | addEdge _ => rfl
  | delEdge _ => rfl
  | translate u v =>
    simp only [EditOp.inv, EditOp.cost, dist_comm v u]
    congr 1
    have h_img : (EditOp.translate u v |>.apply G h).incidentEdges v =
        (G.incidentEdges u).image (replaceInEdge u v) := by
      ext e'
      simp only [EmbeddedGraph.mem_incidentEdges, Finset.mem_image]
      change (e' ∈ G.edges.image (replaceInEdge u v) ∧ v ∈ e') ↔
        ∃ e, (e ∈ G.edges ∧ u ∈ e) ∧ replaceInEdge u v e = e'
      rw [Finset.mem_image]
      constructor
      · rintro ⟨⟨e, he, rfl⟩, hve⟩
        have hv : v ∉ e ∨ v = u := by
          rcases h.2 with hv | hvu
          · exact Or.inl fun h' ↦ hv (G.edges_mem_vertices e he v h')
          · exact Or.inr hvu
        exact ⟨e, ⟨he, (mem_replaceInEdge_iff_right hv).mp hve⟩, rfl⟩
      · rintro ⟨e, ⟨he, hue⟩, rfl⟩
        have hv : v ∉ e ∨ v = u := by
          rcases h.2 with hv | hvu
          · exact Or.inl fun h' ↦ hv (G.edges_mem_vertices e he v h')
          · exact Or.inr hvu
        exact ⟨⟨e, he, rfl⟩, (mem_replaceInEdge_iff_right hv).mpr hue⟩
    rw [h_img, Finset.sum_image]
    · refine Finset.sum_congr rfl fun e he ↦ ?_
      have heG : e ∈ G.edges := (EmbeddedGraph.mem_incidentEdges.mp he).1
      have hv : v ∉ e ∨ v = u := by
        rcases h.2 with hv | hvu
        · exact Or.inl fun h' ↦ hv (G.edges_mem_vertices e heG v h')
        · exact Or.inr hvu
      rw [replaceInEdge_inv hv, abs_sub_comm]
    · intro e₁ he₁ e₂ he₂ heq
      have h1 : v ∉ e₁ ∨ v = u := by
        rcases h.2 with hv | hvu
        · exact Or.inl fun h' ↦
            hv (G.edges_mem_vertices e₁ (EmbeddedGraph.mem_incidentEdges.mp he₁).1 v h')
        · exact Or.inr hvu
      have h2 : v ∉ e₂ ∨ v = u := by
        rcases h.2 with hv | hvu
        · exact Or.inl fun h' ↦
            hv (G.edges_mem_vertices e₂ (EmbeddedGraph.mem_incidentEdges.mp he₂).1 v h')
        · exact Or.inr hvu
      calc e₁ = replaceInEdge v u (replaceInEdge u v e₁) := (replaceInEdge_inv h1).symm
        _ = replaceInEdge v u (replaceInEdge u v e₂) := congrArg (replaceInEdge v u) heq
        _ = e₂ := replaceInEdge_inv h2

/-- **Definition 2 (Edit Path)** (`def:path`, `main.tex:204-212`): a finite sequence of legal edit
operations transforming `G` into `H`. -/
inductive EditPath {d : ℕ} : EmbeddedGraph d → EmbeddedGraph d → Type
  /-- Empty edit path from `G` to itself. -/
  | nil (G : EmbeddedGraph d) : EditPath G G
  /-- Prepend a legal edit operation `o` to an edit path from `o.apply G h` to `H`. -/
  | cons {G H : EmbeddedGraph d} (o : EditOp d) (h : o.IsLegal G)
      (rest : EditPath (o.apply G h) H) : EditPath G H

/-- **Definition 3 (Cost of Edit Paths)** (`def:edit-cost`, `main.tex:222-226`): the sum of the
costs of all individual edit operations in an edit path `P`. -/
noncomputable def EditPath.cost {d : ℕ} (C_V C_E : ℝ) :
    {G H : EmbeddedGraph d} → EditPath G H → ℝ
  | _, _, .nil _ => 0
  | G, _, .cons o _ rest => o.cost C_V C_E G + rest.cost C_V C_E

/-- The empty edit path has zero cost. -/
@[simp]
theorem EditPath.cost_nil {d : ℕ} (C_V C_E : ℝ) (G : EmbeddedGraph d) :
    (EditPath.nil G).cost C_V C_E = 0 := by rfl

/-- Cost of a cons edit path splits as head cost plus tail cost. -/
@[simp]
theorem EditPath.cost_cons {d : ℕ} (C_V C_E : ℝ) {G H : EmbeddedGraph d}
    (o : EditOp d) (h : o.IsLegal G) (rest : EditPath (o.apply G h) H) :
    (EditPath.cons o h rest).cost C_V C_E = o.cost C_V C_E G + rest.cost C_V C_E := by rfl

/-- Every edit path has nonnegative cost when `0 ≤ C_V` and `0 ≤ C_E`. -/
theorem EditPath.cost_nonneg {d : ℕ} {C_V C_E : ℝ} (hCV : 0 ≤ C_V) (hCE : 0 ≤ C_E)
    {G H : EmbeddedGraph d} (P : EditPath G H) : 0 ≤ P.cost C_V C_E := by
  induction P with
  | nil _ => simp
  | cons o _ _ ih => exact add_nonneg (o.cost_nonneg hCV hCE _) ih

/-- **Definition 4 (Geometric Edit Distance, GED)** (`def:ged`, `main.tex:229-235`): the infimum
cost over all finite edit paths from `G` to `H`. -/
noncomputable def ged {d : ℕ} (C_V C_E : ℝ) (G H : GeometricGraph d) : ℝ :=
  sInf { c : ℝ | ∃ P : EditPath G.toEmbeddedGraph H.toEmbeddedGraph, P.cost C_V C_E = c }

/-- `ged` equals the `sInf` of costs of finite edit paths. -/
theorem ged_eq_sInf {d : ℕ} (C_V C_E : ℝ) (G H : GeometricGraph d) :
    ged C_V C_E G H =
      sInf { c : ℝ | ∃ P : EditPath G.toEmbeddedGraph H.toEmbeddedGraph, P.cost C_V C_E = c } := by
  rfl

/-! ### Vertex and edge orbits under an edit path (Definitions 5–6) -/

/-- One-step evolution of a tracked vertex (or `none = ε_V`) under an edit operation `o`. -/
noncomputable def EditOp.trackVertex {d : ℕ} : EditOp d → Option (Point d) → Option (Point d)
  | .delVertex u, some x => by classical exact if x = u then none else some x
  | .translate u v, some x => some (replacePt u v x)
  | _, x => x

/-- The dummy vertex `none` (`ε_V`) stays `none` under every edit operation. -/
@[simp]
theorem EditOp.trackVertex_none {d : ℕ} (o : EditOp d) : o.trackVertex none = none := by
  cases o <;> rfl

/-- `trackVertex` for `delVertex`. -/
theorem EditOp.trackVertex_delVertex {d : ℕ} (u x : Point d) :
    (EditOp.delVertex u).trackVertex (some x) =
      (by classical exact if x = u then none else some x) := by rfl

/-- `trackVertex` for `insVertex` fixes all tracked vertices. -/
@[simp]
theorem EditOp.trackVertex_insVertex {d : ℕ} (u : Point d) (x : Option (Point d)) :
    (EditOp.insVertex u).trackVertex x = x := by cases x <;> rfl

/-- `trackVertex` for `addEdge` fixes all tracked vertices. -/
@[simp]
theorem EditOp.trackVertex_addEdge {d : ℕ} (e : Sym2 (Point d)) (x : Option (Point d)) :
    (EditOp.addEdge e).trackVertex x = x := by cases x <;> rfl

/-- `trackVertex` for `delEdge` fixes all tracked vertices. -/
@[simp]
theorem EditOp.trackVertex_delEdge {d : ℕ} (e : Sym2 (Point d)) (x : Option (Point d)) :
    (EditOp.delEdge e).trackVertex x = x := by cases x <;> rfl

/-- `trackVertex` for `translate`. -/
@[simp]
theorem EditOp.trackVertex_translate {d : ℕ} (u v x : Point d) :
    (EditOp.translate u v).trackVertex (some x) = some (replacePt u v x) := by rfl

/-- One-step evolution of a tracked edge (or `none = ε_E`) under an edit operation `o`. -/
noncomputable def EditOp.trackEdge {d : ℕ} :
    EditOp d → Option (Sym2 (Point d)) → Option (Sym2 (Point d))
  | .delEdge e, some x => by classical exact if x = e then none else some x
  | .translate u v, some x => some (replaceInEdge u v x)
  | _, x => x

/-- The dummy edge `none` (`ε_E`) stays `none` under every edit operation. -/
@[simp]
theorem EditOp.trackEdge_none {d : ℕ} (o : EditOp d) : o.trackEdge none = none := by
  cases o <;> rfl

/-- `trackEdge` for `delVertex` fixes all tracked edges. -/
@[simp]
theorem EditOp.trackEdge_delVertex {d : ℕ} (u : Point d) (x : Option (Sym2 (Point d))) :
    (EditOp.delVertex u).trackEdge x = x := by cases x <;> rfl

/-- `trackEdge` for `insVertex` fixes all tracked edges. -/
@[simp]
theorem EditOp.trackEdge_insVertex {d : ℕ} (u : Point d) (x : Option (Sym2 (Point d))) :
    (EditOp.insVertex u).trackEdge x = x := by cases x <;> rfl

/-- `trackEdge` for `addEdge` fixes all tracked edges. -/
@[simp]
theorem EditOp.trackEdge_addEdge {d : ℕ} (e : Sym2 (Point d)) (x : Option (Sym2 (Point d))) :
    (EditOp.addEdge e).trackEdge x = x := by cases x <;> rfl

/-- `trackEdge` for `delEdge`. -/
theorem EditOp.trackEdge_delEdge {d : ℕ} (e x : Sym2 (Point d)) :
    (EditOp.delEdge e).trackEdge (some x) =
      (by classical exact if x = e then none else some x) := by rfl

/-- `trackEdge` for `translate`. -/
@[simp]
theorem EditOp.trackEdge_translate {d : ℕ} (u v : Point d) (x : Sym2 (Point d)) :
    (EditOp.translate u v).trackEdge (some x) = some (replaceInEdge u v x) := by rfl

/-- The end result `P(x)` of a tracked vertex `x` after edit path `P` (`main.tex:218`). -/
noncomputable def EditPath.vertexEnd {d : ℕ} :
    {G H : EmbeddedGraph d} → EditPath G H → Option (Point d) → Option (Point d)
  | _, _, .nil _, x => x
  | _, _, .cons o _ rest, x => rest.vertexEnd (o.trackVertex x)

/-- `vertexEnd` on `nil`. -/
@[simp]
theorem EditPath.vertexEnd_nil {d : ℕ} (G : EmbeddedGraph d) (x : Option (Point d)) :
    (EditPath.nil G).vertexEnd x = x := by rfl

/-- `vertexEnd` on `cons`. -/
@[simp]
theorem EditPath.vertexEnd_cons {d : ℕ} {G H : EmbeddedGraph d} (o : EditOp d)
    (h : o.IsLegal G) (rest : EditPath (o.apply G h) H) (x : Option (Point d)) :
    (EditPath.cons o h rest).vertexEnd x = rest.vertexEnd (o.trackVertex x) := by rfl

/-- The end result of the dummy vertex `none` under any edit path is `none`. -/
@[simp]
theorem EditPath.vertexEnd_none {d : ℕ} {G H : EmbeddedGraph d} (P : EditPath G H) :
    P.vertexEnd none = none := by
  induction P with
  | nil _ => rfl
  | cons o _ _ ih => simp [ih]

/-- The end result `P(e)` of a tracked edge `e` after edit path `P` (`main.tex:218`). -/
noncomputable def EditPath.edgeEnd {d : ℕ} :
    {G H : EmbeddedGraph d} → EditPath G H → Option (Sym2 (Point d)) → Option (Sym2 (Point d))
  | _, _, .nil _, x => x
  | _, _, .cons o _ rest, x => rest.edgeEnd (o.trackEdge x)

/-- `edgeEnd` on `nil`. -/
@[simp]
theorem EditPath.edgeEnd_nil {d : ℕ} (G : EmbeddedGraph d) (x : Option (Sym2 (Point d))) :
    (EditPath.nil G).edgeEnd x = x := by rfl

/-- `edgeEnd` on `cons`. -/
@[simp]
theorem EditPath.edgeEnd_cons {d : ℕ} {G H : EmbeddedGraph d} (o : EditOp d)
    (h : o.IsLegal G) (rest : EditPath (o.apply G h) H) (x : Option (Sym2 (Point d))) :
    (EditPath.cons o h rest).edgeEnd x = rest.edgeEnd (o.trackEdge x) := by rfl

/-- The end result of the dummy edge `none` under any edit path is `none`. -/
@[simp]
theorem EditPath.edgeEnd_none {d : ℕ} {G H : EmbeddedGraph d} (P : EditPath G H) :
    P.edgeEnd none = none := by
  induction P with
  | nil _ => rfl
  | cons o _ _ ih => simp [ih]

/-- **Definition 5 (Orbit of a Vertex)** (`main.tex:318-326`): the sequence `{u_i}_{i=0}^k`
tracking the evolution of a vertex along an edit path `P`. -/
noncomputable def EditPath.vertexOrbit {d : ℕ} :
    {G H : EmbeddedGraph d} → EditPath G H → Option (Point d) → List (Option (Point d))
  | _, _, .nil _, x => [x]
  | _, _, .cons o _ rest, x => x :: rest.vertexOrbit (o.trackVertex x)

/-- The cost `Cost_P(u) = C_V ∑ |u_i - u_{i-1}|` of a vertex orbit along `P` (`main.tex:324`). -/
noncomputable def EditPath.vertexOrbitCost {d : ℕ} (C_V : ℝ) :
    {G H : EmbeddedGraph d} → EditPath G H → Option (Point d) → ℝ
  | _, _, .nil _, _ => 0
  | _, _, .cons o _ rest, x =>
      C_V * optDist (o.trackVertex x) x + rest.vertexOrbitCost C_V (o.trackVertex x)

/-- `vertexOrbitCost` on `nil`. -/
@[simp]
theorem EditPath.vertexOrbitCost_nil {d : ℕ} (C_V : ℝ) (G : EmbeddedGraph d)
    (x : Option (Point d)) : (EditPath.nil G).vertexOrbitCost C_V x = 0 := by rfl

/-- `vertexOrbitCost` on `cons`. -/
@[simp]
theorem EditPath.vertexOrbitCost_cons {d : ℕ} (C_V : ℝ) {G H : EmbeddedGraph d}
    (o : EditOp d) (h : o.IsLegal G) (rest : EditPath (o.apply G h) H) (x : Option (Point d)) :
    (EditPath.cons o h rest).vertexOrbitCost C_V x =
      C_V * optDist (o.trackVertex x) x + rest.vertexOrbitCost C_V (o.trackVertex x) := by rfl

/-- The vertex orbit cost of the dummy vertex `none` is zero. -/
@[simp]
theorem EditPath.vertexOrbitCost_none {d : ℕ} (C_V : ℝ) {G H : EmbeddedGraph d}
    (P : EditPath G H) : P.vertexOrbitCost C_V none = 0 := by
  induction P with
  | nil _ => rfl
  | cons o _ _ ih => simp [ih]

/-- Every vertex orbit cost is nonnegative when `0 ≤ C_V`. -/
theorem EditPath.vertexOrbitCost_nonneg {d : ℕ} {C_V : ℝ} (hCV : 0 ≤ C_V)
    {G H : EmbeddedGraph d} (P : EditPath G H) (x : Option (Point d)) :
    0 ≤ P.vertexOrbitCost C_V x := by
  induction P generalizing x with
  | nil _ => simp
  | cons o _ _ ih =>
    exact add_nonneg (mul_nonneg hCV (optDist_nonneg _ _)) (ih _)

/-- **Definition 6 (Orbit of an Edge)** (`main.tex:394-402`): the sequence `{e_i}_{i=0}^k`
tracking the evolution of an edge along an edit path `P`. -/
noncomputable def EditPath.edgeOrbit {d : ℕ} :
    {G H : EmbeddedGraph d} → EditPath G H → Option (Sym2 (Point d)) →
      List (Option (Sym2 (Point d)))
  | _, _, .nil _, x => [x]
  | _, _, .cons o _ rest, x => x :: rest.edgeOrbit (o.trackEdge x)

/-- The cost `Cost_P(e) = C_E ∑ ||e_i| - |e_{i-1}||` of an edge orbit along `P` (`main.tex:400`). -/
noncomputable def EditPath.edgeOrbitCost {d : ℕ} (C_E : ℝ) :
    {G H : EmbeddedGraph d} → EditPath G H → Option (Sym2 (Point d)) → ℝ
  | _, _, .nil _, _ => 0
  | _, _, .cons o _ rest, x =>
      C_E * |optEdgeLen (o.trackEdge x) - optEdgeLen x| + rest.edgeOrbitCost C_E (o.trackEdge x)

/-- `edgeOrbitCost` on `nil`. -/
@[simp]
theorem EditPath.edgeOrbitCost_nil {d : ℕ} (C_E : ℝ) (G : EmbeddedGraph d)
    (x : Option (Sym2 (Point d))) : (EditPath.nil G).edgeOrbitCost C_E x = 0 := by rfl

/-- `edgeOrbitCost` on `cons`. -/
@[simp]
theorem EditPath.edgeOrbitCost_cons {d : ℕ} (C_E : ℝ) {G H : EmbeddedGraph d}
    (o : EditOp d) (h : o.IsLegal G) (rest : EditPath (o.apply G h) H)
    (x : Option (Sym2 (Point d))) :
    (EditPath.cons o h rest).edgeOrbitCost C_E x =
      C_E * |optEdgeLen (o.trackEdge x) - optEdgeLen x| +
        rest.edgeOrbitCost C_E (o.trackEdge x) := by rfl

/-- The edge orbit cost of the dummy edge `none` is zero. -/
@[simp]
theorem EditPath.edgeOrbitCost_none {d : ℕ} (C_E : ℝ) {G H : EmbeddedGraph d}
    (P : EditPath G H) : P.edgeOrbitCost C_E none = 0 := by
  induction P with
  | nil _ => rfl
  | cons o _ _ ih => simp [ih]

/-- Every edge orbit cost is nonnegative when `0 ≤ C_E`. -/
theorem EditPath.edgeOrbitCost_nonneg {d : ℕ} {C_E : ℝ} (hCE : 0 ≤ C_E)
    {G H : EmbeddedGraph d} (P : EditPath G H) (x : Option (Sym2 (Point d))) :
    0 ≤ P.edgeOrbitCost C_E x := by
  induction P generalizing x with
  | nil _ => simp
  | cons o _ _ ih =>
    exact add_nonneg (mul_nonneg hCE (abs_nonneg _)) (ih _)

end Papers.arxiv_2209_12869
