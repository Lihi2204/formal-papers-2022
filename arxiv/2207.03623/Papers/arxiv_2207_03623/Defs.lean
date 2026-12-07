module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hortensia Galeana-Sánchez, Carlos
   Vilchis-Alfaro, "Euler dynamic H-trails in edge-colored graphs", arXiv:2207.03623,
   https://arxiv.org/abs/2207.03623. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Graph.Simple
public import TauCeti.Combinatorics.Graph.Connectivity.Walk.Basic
public import PaperLib.Combinatorics.Graph.Eulerian

/-!
# Core Definitions: H-Trails, Transition Graphs, and Dynamic H-Trails

This module formalizes the foundational objects for edge-colored multigraphs and dynamic
`H`-trails from Galeana-Sánchez and Vilchis-Alfaro, "Euler dynamic H-trails in edge-colored
graphs": parallel edges, vertex transition graphs `G_u`, `H`-walks, `H`-trails, closed
`H`-walks/trails, properly colored closed walks, parallel blocks, dynamic `H`-walks and
dynamic `H`-trails, structural operations (`reverse`, `append`, `rotateConditionA`,
`rotateToVert`), and conversions with ordinary `Graph.Walk` trails.

## Main declarations

* `Parallel`: parallel-edge relation on a multigraph `G`.
* `transitionGraph`: the vertex transition simple graph `G_u` on `G.incidenceSet u`.
* `IsHWalk`, `IsHTrail`, `IsClosedHWalk`, `IsClosedHTrail`, `IsClosedEulerHTrail`,
  `IsClosedProperlyColoredWalk`: `H`-walks, `H`-trails, closed variants, and properly colored
  closed walks.
* `ParallelBlock`, `DynamicHWalk`: parallel edge blocks and dynamic `H`-walks, with predicates
  `DynamicHWalk.IsTrail`, `DynamicHWalk.IsEuler`, `DynamicHWalk.IsClosed`,
  `DynamicHWalk.IsSingleBlock`, and `HasClosedEulerDynamicHTrail`.
* `DynamicHWalk.reverse`, `DynamicHWalk.append`, `DynamicHWalk.rotateConditionA`,
  `DynamicHWalk.rotateToVert`, `DynamicHWalk.ofClosedHWalk`, `DynamicHWalk.toClosedHWalk`:
  structural operations and conversions.

## Source correspondence

Source: `main.tex` (arXiv:2207.03623v2):

* Section 1 and Section 2 (notation and definitions): `Parallel`, `transitionGraph`, `IsHWalk`,
  `IsHTrail`, `IsClosedHWalk`, `IsClosedHTrail`, `IsClosedEulerHTrail`, `ParallelBlock`,
  `DynamicHWalk`, `DynamicHWalk.IsTrail`, `DynamicHWalk.IsEuler`, `DynamicHWalk.IsClosed`,
  `HasClosedEulerDynamicHTrail`, `DynamicHWalk.rotateConditionA`, `DynamicHWalk.rotateToVert`.
* Section 3 (properly colored equivalence and walk correspondence): `IsClosedProperlyColoredWalk`,
  `isClosedProperlyColoredWalk_iff_isClosedHWalk`, `DynamicHWalk.ofClosedHWalk`,
  `DynamicHWalk.toClosedHWalk`.

## Formalization Notes

In Section 1 (`main.tex` line 73, `arXiv:2207.03623v2`), the wraparound condition for a closed
`H`-walk `(v₀, e₀, ..., e_{k-1}, v_k)` writes `c(e_{k-2})c(e_0) ∈ E(H)`, a typographical slip
for the last-to-first transition `c(e_{k-1})c(e_0) ∈ E(H)` (with `k ≥ 1`). `IsClosedHWalk`
formalizes the intended last-to-first condition used in line 268 and Section 3.
-/

@[expose] public section

open Graph Set
open scoped Graph

namespace Papers.arxiv_2207_03623

variable {α β γ δ : Type*}

/-! ### Parallel Edges -/

section ParallelEdges
variable {G : Graph α β} {e f g : β} {x y x' y' : α}

/-- Two edges `e` and `f` of `G` are parallel if they share the same pair of end vertices. -/
def Parallel (G : Graph α β) (e f : β) : Prop := ∃ x y : α, G.IsLink e x y ∧ G.IsLink f x y
theorem parallel_def (G : Graph α β) (e f : β) :
    Parallel G e f ↔ ∃ x y : α, G.IsLink e x y ∧ G.IsLink f x y := Iff.rfl
theorem Parallel.symm (h : Parallel G e f) : Parallel G f e := let ⟨x, y, a, b⟩ := h; ⟨x, y, b, a⟩
theorem parallel_comm (G : Graph α β) (e f : β) : Parallel G e f ↔ Parallel G f e :=
  ⟨Parallel.symm, Parallel.symm⟩
theorem parallel_self_of_mem {e : β} (he : e ∈ E(G)) : Parallel G e e :=
  let ⟨x, y, h⟩ := G.exists_isLink_of_mem_edgeSet he; ⟨x, y, h, h⟩
@[simp] theorem parallel_self_iff (G : Graph α β) (e : β) : Parallel G e e ↔ e ∈ E(G) :=
  ⟨fun ⟨_, _, h, _⟩ ↦ h.edge_mem, parallel_self_of_mem⟩
theorem Parallel.edge_mem_left (h : Parallel G e f) : e ∈ E(G) :=
  h.choose_spec.choose_spec.1.edge_mem
theorem Parallel.edge_mem_right (h : Parallel G e f) : f ∈ E(G) :=
  h.choose_spec.choose_spec.2.edge_mem
theorem Parallel.eq_and_eq_or_eq_and_eq (h : Parallel G e f)
    (he : G.IsLink e x y) (hf : G.IsLink f x' y') :
    (x = x' ∧ y = y') ∨ (x = y' ∧ y = x') := by
  obtain ⟨u, v, he_uv, hf_uv⟩ := h
  rcases he.eq_and_eq_or_eq_and_eq he_uv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hf_uv.eq_and_eq_or_eq_and_eq hf
  · exact hf_uv.symm.eq_and_eq_or_eq_and_eq hf
theorem Parallel.isLink_iff (h : Parallel G e f) : G.IsLink e x y ↔ G.IsLink f x y := by
  obtain ⟨u, v, he, hf⟩ := h; rw [he.isLink_iff, hf.isLink_iff]
theorem Parallel.inc_iff (h : Parallel G e f) : G.Inc e x ↔ G.Inc f x := by
  simp only [Inc, h.isLink_iff]
theorem Parallel.trans (h₁ : Parallel G e f) (h₂ : Parallel G f g) : Parallel G e g := by
  obtain ⟨x, y, he, hf⟩ := h₁; exact ⟨x, y, he, h₂.isLink_iff.mp hf⟩

end ParallelEdges

/-! ### Transition Graph -/

section TransitionGraph

/-- The vertex transition graph `G_u` on `G.incidenceSet u`: two distinct incident edges `e` and
`g` at `u` are adjacent if and only if `c(e)` and `c(g)` are adjacent in `H`. -/
def transitionGraph (G : Graph α β) (H : Graph γ δ) (c : E(G) → V(H)) (u : α) :
    SimpleGraph (G.incidenceSet u) where
  Adj e g := e ≠ g ∧ H.Adj (c ⟨e.1, e.2.edge_mem⟩).1 (c ⟨g.1, g.2.edge_mem⟩).1
  symm := ⟨fun _ _ ⟨hne, hadj⟩ ↦ ⟨hne.symm, hadj.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

theorem transitionGraph_def (G : Graph α β) (H : Graph γ δ) (c : E(G) → V(H)) (u : α)
    (e g : G.incidenceSet u) : (transitionGraph G H c u).Adj e g ↔
      e ≠ g ∧ H.Adj (c ⟨e.1, e.2.edge_mem⟩).1 (c ⟨g.1, g.2.edge_mem⟩).1 := Iff.rfl
@[simp, grind =] theorem transitionGraph_adj (G : Graph α β) (H : Graph γ δ) (c : E(G) → V(H))
    (u : α) (e g : G.incidenceSet u) : (transitionGraph G H c u).Adj e g ↔
      e ≠ g ∧ H.Adj (c ⟨e.1, e.2.edge_mem⟩).1 (c ⟨g.1, g.2.edge_mem⟩).1 := Iff.rfl

end TransitionGraph

/-! ### H-Walks, H-Trails, and Properly Colored Closed Walks -/

section HWalks
variable {G : Graph α β} {H : Graph γ δ} {c : E(G) → V(H)} {u v w z : α}

/-- A walk `p` in `G` is an `H`-walk if consecutive edges have `H`-adjacent colors. -/
def IsHWalk (G : Graph α β) (H : Graph γ δ) (c : E(G) → V(H)) {u v : α} (p : G.Walk u v) : Prop :=
  p.edgesAttach.IsChain fun e f ↦ H.Adj (c e).1 (c f).1
theorem isHWalk_def (p : G.Walk u v) :
    IsHWalk G H c p ↔ p.edgesAttach.IsChain fun e f ↦ H.Adj (c e).1 (c f).1 := Iff.rfl
@[simp] theorem isHWalk_nil : IsHWalk G H c (.nil : G.Walk u u) := by simp [IsHWalk]
@[simp] theorem isHWalk_toWalk {e : β} (h : G.IsLink e u v) : IsHWalk G H c h.toWalk := by
  simp [IsHWalk, h.toWalk_eq_cons]
@[simp] theorem isHWalk_cons_nil {e : β} (h : G.IsLink e u v) :
    IsHWalk G H c (.cons e h .nil) := by simp [IsHWalk]
@[simp] theorem isHWalk_cons_cons {e f : β} (he : G.IsLink e u v) (hf : G.IsLink f v w)
    (p : G.Walk w z) : IsHWalk G H c (.cons e he (.cons f hf p)) ↔
      H.Adj (c ⟨e, he.edge_mem⟩).1 (c ⟨f, hf.edge_mem⟩).1 ∧ IsHWalk G H c (.cons f hf p) := by
  simp [IsHWalk]
@[simp] theorem isHWalk_copy {u' v' : α} (p : G.Walk u v) (hu : u = u') (hv : v = v') :
    IsHWalk G H c (p.copy hu hv) ↔ IsHWalk G H c p := by subst hu; subst hv; simp
private theorem edgesAttach_append (p : G.Walk u v) (q : G.Walk v w) :
    (p.append q).edgesAttach = p.edgesAttach ++ q.edgesAttach := by
  induction p with | nil => simp | cons _ _ _ ih => simp [ih]
private theorem edgesAttach_reverse (p : G.Walk u v) :
    p.reverse.edgesAttach = p.edgesAttach.reverse := by
  induction p with | nil => simp | cons _ h _ ih =>
    simp [Walk.reverse_cons, edgesAttach_append, h.symm.toWalk_eq_cons, ih]
theorem isHWalk_append (p : G.Walk u v) (q : G.Walk v w) :
    IsHWalk G H c (p.append q) ↔ IsHWalk G H c p ∧ IsHWalk G H c q ∧
      ∀ e ∈ p.edgesAttach.getLast?, ∀ f ∈ q.edgesAttach.head?, H.Adj (c e).1 (c f).1 := by
  rw [isHWalk_def, edgesAttach_append, List.isChain_append]
  simp only [isHWalk_def, Subtype.forall, Option.mem_def]
@[simp] theorem isHWalk_reverse (p : G.Walk u v) : IsHWalk G H c p.reverse ↔ IsHWalk G H c p := by
  simp only [IsHWalk, edgesAttach_reverse, List.isChain_reverse]
  exact List.IsChain.iff fun _ _ ↦ H.adj_comm _ _

/-- An `H`-trail is a trail in `G` that is also an `H`-walk. -/
def IsHTrail (G : Graph α β) (H : Graph γ δ) (c : E(G) → V(H)) {u v : α} (p : G.Walk u v) : Prop :=
  p.IsTrail ∧ IsHWalk G H c p
theorem isHTrail_def (p : G.Walk u v) : IsHTrail G H c p ↔ p.IsTrail ∧ IsHWalk G H c p := Iff.rfl
@[simp] theorem isHTrail_reverse (p : G.Walk u v) :
    IsHTrail G H c p.reverse ↔ IsHTrail G H c p := by simp [IsHTrail]
@[simp] theorem isHTrail_copy {u' v' : α} (p : G.Walk u v) (hu : u = u') (hv : v = v') :
    IsHTrail G H c (p.copy hu hv) ↔ IsHTrail G H c p := by subst hu; subst hv; simp

/-- A closed `H`-walk is a nonempty closed walk `p : G.Walk u u` which is an `H`-walk and whose
last edge and first edge have `H`-adjacent colors. -/
def IsClosedHWalk (G : Graph α β) (H : Graph γ δ) (c : E(G) → V(H)) {u : α}
    (p : G.Walk u u) : Prop :=
  p ≠ .nil ∧ IsHWalk G H c p ∧
    ∀ (hne : p.edgesAttach ≠ []),
      H.Adj (c (p.edgesAttach.getLast hne)).1 (c (p.edgesAttach.head hne)).1
theorem isClosedHWalk_def (p : G.Walk u u) : IsClosedHWalk G H c p ↔ p ≠ .nil ∧ IsHWalk G H c p ∧
    ∀ (hne : p.edgesAttach ≠ []),
      H.Adj (c (p.edgesAttach.getLast hne)).1 (c (p.edgesAttach.head hne)).1 := Iff.rfl
theorem isClosedHWalk_iff {p : G.Walk u u} : IsClosedHWalk G H c p ↔ ∃ hne : p.edgesAttach ≠ [],
    IsHWalk G H c p ∧ H.Adj (c (p.edgesAttach.getLast hne)).1 (c (p.edgesAttach.head hne)).1 :=
  ⟨fun ⟨_, hw, hadj⟩ ↦
    let hne' : p.edgesAttach ≠ [] := by cases p <;> simp_all
    ⟨hne', hw, hadj hne'⟩,
   fun ⟨hne', hw, hadj⟩ ↦ ⟨by rintro rfl; simp at hne', hw, fun _ ↦ hadj⟩⟩
@[simp] theorem isClosedHWalk_reverse (p : G.Walk u u) :
    IsClosedHWalk G H c p.reverse ↔ IsClosedHWalk G H c p := by
  have imp (q : G.Walk u u) (hq : IsClosedHWalk G H c q) : IsClosedHWalk G H c q.reverse := by
    refine ⟨fun hr ↦ hq.1 (by simpa using congrArg Walk.reverse hr),
      (isHWalk_reverse q).mpr hq.2.1, fun hne ↦ ?_⟩
    have hne' : q.edgesAttach ≠ [] := by simpa [edgesAttach_reverse] using hne
    have h1 : q.reverse.edgesAttach.getLast hne = q.edgesAttach.head hne' := by
      simp [edgesAttach_reverse, List.getLast_reverse]
    have h2 : q.reverse.edgesAttach.head hne = q.edgesAttach.getLast hne' := by
      simp [edgesAttach_reverse, List.head_reverse]
    rw [h1, h2]; exact (hq.2.2 hne').symm
  exact ⟨fun hr ↦ by simpa using imp p.reverse hr, imp p⟩
@[simp] theorem isClosedHWalk_copy {u' : α} (p : G.Walk u u) (hu : u = u') :
    IsClosedHWalk G H c (p.copy hu hu) ↔ IsClosedHWalk G H c p := by subst hu; simp

/-- A closed `H`-trail is a trail that is also a closed `H`-walk. -/
def IsClosedHTrail (G : Graph α β) (H : Graph γ δ) (c : E(G) → V(H)) {u : α}
    (p : G.Walk u u) : Prop := p.IsTrail ∧ IsClosedHWalk G H c p
theorem isClosedHTrail_def (p : G.Walk u u) :
    IsClosedHTrail G H c p ↔ p.IsTrail ∧ IsClosedHWalk G H c p := Iff.rfl
@[simp] theorem isClosedHTrail_reverse (p : G.Walk u u) :
    IsClosedHTrail G H c p.reverse ↔ IsClosedHTrail G H c p := by simp [IsClosedHTrail]

/-- A closed Euler `H`-trail is an Eulerian trail that is also a closed `H`-walk. -/
def IsClosedEulerHTrail (G : Graph α β) (H : Graph γ δ) (c : E(G) → V(H)) {u : α}
    (p : G.Walk u u) : Prop := p.IsEulerianTrail ∧ IsClosedHWalk G H c p
theorem isClosedEulerHTrail_def (p : G.Walk u u) :
    IsClosedEulerHTrail G H c p ↔ p.IsEulerianTrail ∧ IsClosedHWalk G H c p := Iff.rfl
@[simp] theorem isClosedEulerHTrail_reverse (p : G.Walk u u) :
    IsClosedEulerHTrail G H c p.reverse ↔ IsClosedEulerHTrail G H c p := by
  refine ⟨fun ⟨he, hc⟩ ↦ ⟨by simpa using he.reverse, (isClosedHWalk_reverse p).mp hc⟩,
    fun ⟨he, hc⟩ ↦ ⟨he.reverse, (isClosedHWalk_reverse p).mpr hc⟩⟩

/-- A closed walk `p : G.Walk u u` is properly colored with respect to `c : E(G) → C` if it is
nonempty and consecutive edges (including last to first) have distinct colors. -/
def IsClosedProperlyColoredWalk {C : Type*} (G : Graph α β) (c : E(G) → C) {u : α}
    (p : G.Walk u u) : Prop := p ≠ .nil ∧ p.edgesAttach.IsChain (fun e f ↦ c e ≠ c f) ∧
  ∀ (hne : p.edgesAttach ≠ []), c (p.edgesAttach.getLast hne) ≠ c (p.edgesAttach.head hne)
theorem isClosedProperlyColoredWalk_def {C : Type*} (G : Graph α β) (c : E(G) → C)
    (p : G.Walk u u) : IsClosedProperlyColoredWalk G c p ↔ p ≠ .nil ∧
      p.edgesAttach.IsChain (fun e f ↦ c e ≠ c f) ∧
      ∀ (hne : p.edgesAttach ≠ []), c (p.edgesAttach.getLast hne) ≠ c (p.edgesAttach.head hne) :=
  Iff.rfl

/-- A closed walk is properly colored iff it is a closed `H`-walk for `Graph.ofSimpleGraph ⊤`. -/
theorem isClosedProperlyColoredWalk_iff_isClosedHWalk {C : Type*} (G : Graph α β)
    (c : E(G) → C) {u : α} (p : G.Walk u u) : IsClosedProperlyColoredWalk G c p ↔
      IsClosedHWalk G (Graph.ofSimpleGraph (⊤ : SimpleGraph C)) (fun e ↦ ⟨c e, trivial⟩) p := by
  simp only [IsClosedProperlyColoredWalk, IsClosedHWalk, IsHWalk, Graph.ofSimpleGraph_adj_iff,
    SimpleGraph.top_adj, ne_eq]
/-- A closed trail is properly colored iff it is a closed `H`-trail for `Graph.ofSimpleGraph ⊤`. -/
theorem isClosedProperlyColoredTrail_iff {C : Type*} (G : Graph α β) (c : E(G) → C) {u : α}
    (p : G.Walk u u) : (p.IsTrail ∧ IsClosedProperlyColoredWalk G c p) ↔
      IsClosedHTrail G (Graph.ofSimpleGraph (⊤ : SimpleGraph C)) (fun e ↦ ⟨c e, trivial⟩) p := by
  rw [isClosedHTrail_def, isClosedProperlyColoredWalk_iff_isClosedHWalk]

end HWalks

/-! ### Parallel Blocks and Dynamic H-Walks -/

section ParallelBlocks

/-- A nonempty list of parallel edges traversed consecutively between `fst` and `snd`. -/
@[ext]
structure ParallelBlock (G : Graph α β) where
  /-- Initial vertex of the parallel block. -/
  fst : α
  /-- Terminal vertex of the parallel block. -/
  snd : α
  /-- Nonempty list of parallel edges from `fst` to `snd`. -/
  edges : List β
  /-- Every parallel block traverses at least one edge. -/
  edges_ne_nil : edges ≠ []
  /-- Every edge in the block links `fst` and `snd` in `G`. -/
  isLink_mem : ∀ e ∈ edges, G.IsLink e fst snd

namespace ParallelBlock
variable {G : Graph α β}

/-- The first edge traversed by a parallel block. -/
def headEdge (b : ParallelBlock G) : β := b.edges.head b.edges_ne_nil
theorem headEdge_def (b : ParallelBlock G) :
    b.headEdge = b.edges.head b.edges_ne_nil := rfl
/-- The last edge traversed by a parallel block. -/
def lastEdge (b : ParallelBlock G) : β := b.edges.getLast b.edges_ne_nil
theorem lastEdge_def (b : ParallelBlock G) :
    b.lastEdge = b.edges.getLast b.edges_ne_nil := rfl
theorem headEdge_mem_edges (b : ParallelBlock G) : b.headEdge ∈ b.edges := List.head_mem _
theorem lastEdge_mem_edges (b : ParallelBlock G) : b.lastEdge ∈ b.edges := List.getLast_mem _
theorem headEdge_isLink (b : ParallelBlock G) : G.IsLink b.headEdge b.fst b.snd :=
  b.isLink_mem _ b.headEdge_mem_edges
theorem lastEdge_isLink (b : ParallelBlock G) : G.IsLink b.lastEdge b.fst b.snd :=
  b.isLink_mem _ b.lastEdge_mem_edges
theorem headEdge_mem (b : ParallelBlock G) : b.headEdge ∈ E(G) := b.headEdge_isLink.edge_mem
theorem lastEdge_mem (b : ParallelBlock G) : b.lastEdge ∈ E(G) := b.lastEdge_isLink.edge_mem
theorem fst_mem (b : ParallelBlock G) : b.fst ∈ V(G) := b.headEdge_isLink.left_mem
theorem snd_mem (b : ParallelBlock G) : b.snd ∈ V(G) := b.headEdge_isLink.right_mem
theorem parallel_of_mem {b : ParallelBlock G} {e f : β}
    (he : e ∈ b.edges) (hf : f ∈ b.edges) : Parallel G e f :=
  ⟨b.fst, b.snd, b.isLink_mem e he, b.isLink_mem f hf⟩

/-- Construct a single-edge parallel block from an edge link. -/
def single {e : β} {u v : α} (h : G.IsLink e u v) : ParallelBlock G where
  fst := u; snd := v; edges := [e]; edges_ne_nil := by simp
  isLink_mem := fun _ hf ↦ by simpa [List.mem_singleton.mp hf] using h

@[simp] theorem single_fst {e : β} {u v : α} (h : G.IsLink e u v) : (single h).fst = u := rfl
@[simp] theorem single_snd {e : β} {u v : α} (h : G.IsLink e u v) : (single h).snd = v := rfl
@[simp] theorem single_edges {e : β} {u v : α} (h : G.IsLink e u v) : (single h).edges = [e] := rfl
@[simp] theorem single_headEdge {e : β} {u v : α} (h : G.IsLink e u v) :
    (single h).headEdge = e := rfl
@[simp] theorem single_lastEdge {e : β} {u v : α} (h : G.IsLink e u v) :
    (single h).lastEdge = e := rfl

/-- Reverse a parallel block, swapping endpoints and reversing its edge list. -/
def reverse (b : ParallelBlock G) : ParallelBlock G where
  fst := b.snd; snd := b.fst; edges := b.edges.reverse; edges_ne_nil := by simp [b.edges_ne_nil]
  isLink_mem := fun e he ↦ (b.isLink_mem e (by simpa using he)).symm

section
variable (b : ParallelBlock G)
@[simp] theorem reverse_fst : b.reverse.fst = b.snd := rfl
@[simp] theorem reverse_snd : b.reverse.snd = b.fst := rfl
@[simp] theorem reverse_edges : b.reverse.edges = b.edges.reverse := rfl
@[simp] theorem reverse_headEdge : b.reverse.headEdge = b.lastEdge := by
  simp [headEdge, lastEdge, List.head_reverse]
@[simp] theorem reverse_lastEdge : b.reverse.lastEdge = b.headEdge := by
  simp [headEdge, lastEdge, List.getLast_reverse]
@[simp] theorem reverse_reverse : b.reverse.reverse = b := by ext <;> simp

/-- Directed edge-triples (darts) `(b.fst, b.snd, e)` of a parallel block. -/
def darts : List (α × α × β) := b.edges.map fun e ↦ (b.fst, b.snd, e)
theorem darts_def : b.darts = b.edges.map fun e ↦ (b.fst, b.snd, e) := rfl
@[simp] theorem darts_ne_nil : b.darts ≠ [] := by simp [darts, b.edges_ne_nil]
@[simp] theorem map_darts_edge : b.darts.map (·.2.2) = b.edges := by simp [darts, Function.comp_def]
@[simp] theorem length_darts : b.darts.length = b.edges.length := by simp [darts]
@[simp] theorem darts_reverse :
    b.reverse.darts = (b.darts.map fun d ↦ (d.2.1, d.1, d.2.2)).reverse := by
  simp [darts, List.map_reverse]
end

theorem isLink_of_mem_darts {b : ParallelBlock G} {d : α × α × β} (hd : d ∈ b.darts) :
    G.IsLink d.2.2 d.1 d.2.1 := by
  simp only [darts, List.mem_map] at hd; obtain ⟨e, he, rfl⟩ := hd; exact b.isLink_mem e he

end ParallelBlock
end ParallelBlocks

section DynamicHWalks

/-- A dynamic `H`-walk in `G` is a nonempty chain of parallel blocks where consecutive blocks
meet at a vertex and their boundary edges have `H`-adjacent colors. -/
@[ext]
structure DynamicHWalk (G : Graph α β) (H : Graph γ δ) (c : E(G) → V(H)) where
  /-- Nonempty sequence of parallel blocks. -/
  blocks : List (ParallelBlock G)
  /-- A dynamic `H`-walk has at least one parallel block. -/
  blocks_ne_nil : blocks ≠ []
  /-- Consecutive blocks share their boundary vertex and transition along an edge of `H`. -/
  chain_adj : blocks.IsChain fun b₁ b₂ ↦ b₁.snd = b₂.fst ∧
    ∀ (h₁ : b₁.lastEdge ∈ E(G)) (h₂ : b₂.headEdge ∈ E(G)),
      H.Adj (c ⟨b₁.lastEdge, h₁⟩).1 (c ⟨b₂.headEdge, h₂⟩).1

namespace DynamicHWalk
variable {G : Graph α β} {H : Graph γ δ} {c : E(G) → V(H)}

/-- The first parallel block of a dynamic `H`-walk. -/
def headBlock (W : DynamicHWalk G H c) : ParallelBlock G := W.blocks.head W.blocks_ne_nil
theorem headBlock_def (W : DynamicHWalk G H c) :
    W.headBlock = W.blocks.head W.blocks_ne_nil := rfl
/-- The last parallel block of a dynamic `H`-walk. -/
def lastBlock (W : DynamicHWalk G H c) : ParallelBlock G := W.blocks.getLast W.blocks_ne_nil
theorem lastBlock_def (W : DynamicHWalk G H c) :
    W.lastBlock = W.blocks.getLast W.blocks_ne_nil := rfl
/-- The initial vertex of a dynamic `H`-walk. -/
def fst (W : DynamicHWalk G H c) : α := W.headBlock.fst
theorem fst_def (W : DynamicHWalk G H c) : W.fst = W.headBlock.fst := rfl
/-- The terminal vertex of a dynamic `H`-walk. -/
def snd (W : DynamicHWalk G H c) : α := W.lastBlock.snd
theorem snd_def (W : DynamicHWalk G H c) : W.snd = W.lastBlock.snd := rfl
/-- The concatenated list of edges traversed by a dynamic `H`-walk. -/
def edges (W : DynamicHWalk G H c) : List β := W.blocks.flatMap (·.edges)
theorem edges_def (W : DynamicHWalk G H c) : W.edges = W.blocks.flatMap (·.edges) := rfl
/-- The first edge traversed by a dynamic `H`-walk. -/
def firstEdge (W : DynamicHWalk G H c) : β := W.headBlock.headEdge
theorem firstEdge_def (W : DynamicHWalk G H c) : W.firstEdge = W.headBlock.headEdge := rfl
/-- The last edge traversed by a dynamic `H`-walk. -/
def lastEdge (W : DynamicHWalk G H c) : β := W.lastBlock.lastEdge
theorem lastEdge_def (W : DynamicHWalk G H c) : W.lastEdge = W.lastBlock.lastEdge := rfl

theorem edges_ne_nil (W : DynamicHWalk G H c) : W.edges ≠ [] := by
  rcases List.exists_cons_of_ne_nil W.blocks_ne_nil with ⟨b, _, h⟩; simp [edges, h, b.edges_ne_nil]
theorem edges_subset_edgeSet (W : DynamicHWalk G H c) : ∀ ⦃e : β⦄, e ∈ W.edges → e ∈ E(G) := by
  intro e he; simp only [edges, List.mem_flatMap] at he
  obtain ⟨b, _, heb⟩ := he; exact (b.isLink_mem e heb).edge_mem
theorem firstEdge_mem (W : DynamicHWalk G H c) : W.firstEdge ∈ E(G) := W.headBlock.headEdge_mem
theorem lastEdge_mem (W : DynamicHWalk G H c) : W.lastEdge ∈ E(G) := W.lastBlock.lastEdge_mem

theorem head_flatMap_of_ne_nil {X Y : Type*} (f : X → List Y) (l : List X)
    (hl : l ≠ []) (hf : ∀ x ∈ l, f x ≠ []) :
    (l.flatMap f).head (by rcases List.exists_cons_of_ne_nil hl with ⟨x, _, rfl⟩; simp [hf]) =
      (f (l.head hl)).head (hf _ (List.head_mem hl)) := by
  rcases List.exists_cons_of_ne_nil hl with ⟨x, _, rfl⟩
  simp only [List.flatMap_cons, List.head_cons]; exact List.head_append_of_ne_nil _

theorem getLast_flatMap_of_ne_nil {X Y : Type*} (f : X → List Y) (l : List X)
    (hl : l ≠ []) (hf : ∀ x ∈ l, f x ≠ []) :
    (l.flatMap f).getLast (by rcases List.exists_cons_of_ne_nil hl with ⟨x, _, rfl⟩; simp [hf]) =
      (f (l.getLast hl)).getLast (hf _ (List.getLast_mem hl)) := by
  induction l using List.reverseRecOn with
  | nil => exact (hl rfl).elim
  | append_singleton _ x _ => simp [List.flatMap_append, List.getLast_append_of_ne_nil, hf]

theorem firstEdge_eq_head_edges (W : DynamicHWalk G H c) :
    W.firstEdge = W.edges.head W.edges_ne_nil :=
  (head_flatMap_of_ne_nil (fun b : ParallelBlock G ↦ b.edges)
    W.blocks W.blocks_ne_nil fun b _ ↦ b.edges_ne_nil).symm
theorem lastEdge_eq_getLast_edges (W : DynamicHWalk G H c) :
    W.lastEdge = W.edges.getLast W.edges_ne_nil :=
  (getLast_flatMap_of_ne_nil (fun b : ParallelBlock G ↦ b.edges)
    W.blocks W.blocks_ne_nil fun b _ ↦ b.edges_ne_nil).symm
theorem firstEdge_mem_edges (W : DynamicHWalk G H c) : W.firstEdge ∈ W.edges :=
  W.firstEdge_eq_head_edges ▸ List.head_mem W.edges_ne_nil
theorem lastEdge_mem_edges (W : DynamicHWalk G H c) : W.lastEdge ∈ W.edges :=
  W.lastEdge_eq_getLast_edges ▸ List.getLast_mem W.edges_ne_nil

/-- Sequence of directed darts `(b.fst, b.snd, e)` of a dynamic `H`-walk. -/
def darts (W : DynamicHWalk G H c) : List (α × α × β) :=
  W.blocks.flatMap fun b ↦ b.edges.map (fun e ↦ (b.fst, b.snd, e))
theorem darts_def (W : DynamicHWalk G H c) :
    W.darts = W.blocks.flatMap fun b ↦ b.edges.map (fun e ↦ (b.fst, b.snd, e)) := rfl
theorem darts_eq_flatMap_darts (W : DynamicHWalk G H c) :
    W.darts = W.blocks.flatMap ParallelBlock.darts := rfl
theorem darts_ne_nil (W : DynamicHWalk G H c) : W.darts ≠ [] := by
  rcases List.exists_cons_of_ne_nil W.blocks_ne_nil with ⟨b, _, h⟩; simp [darts, h, b.edges_ne_nil]
@[simp] theorem map_darts_edge (W : DynamicHWalk G H c) : W.darts.map (·.2.2) = W.edges := by
  simp [darts, edges, List.map_flatMap, Function.comp_def]
@[simp] theorem length_darts (W : DynamicHWalk G H c) : W.darts.length = W.edges.length := by
  rw [← W.map_darts_edge, List.length_map]
theorem isLink_of_mem_darts (W : DynamicHWalk G H c) {d : α × α × β} (hd : d ∈ W.darts) :
    G.IsLink d.2.2 d.1 d.2.1 := by
  simp only [darts_eq_flatMap_darts, List.mem_flatMap] at hd
  obtain ⟨b, _, hdb⟩ := hd; exact b.isLink_of_mem_darts hdb

/-- A dynamic `H`-trail is a dynamic `H`-walk without repeated edges. -/
def IsTrail (W : DynamicHWalk G H c) : Prop := W.edges.Nodup
theorem isTrail_def (W : DynamicHWalk G H c) : W.IsTrail ↔ W.edges.Nodup := Iff.rfl

/-- An Euler dynamic `H`-trail is a dynamic `H`-trail traversing every edge of `G`. -/
def IsEuler (W : DynamicHWalk G H c) : Prop := W.IsTrail ∧ ∀ e ∈ E(G), e ∈ W.edges
theorem isEuler_def (W : DynamicHWalk G H c) :
    W.IsEuler ↔ W.IsTrail ∧ ∀ e ∈ E(G), e ∈ W.edges := Iff.rfl
theorem isEuler_iff_setOf_mem_edges_eq (W : DynamicHWalk G H c) :
    W.IsEuler ↔ W.IsTrail ∧ {e | e ∈ W.edges} = E(G) :=
  (isEuler_def W).trans (and_congr_right fun _ ↦
    ⟨fun h ↦ Subset.antisymm (fun _ he ↦ W.edges_subset_edgeSet he) h,
      fun h _ he ↦ by rwa [← h] at he⟩)

/-- A dynamic `H`-walk is closed if it has at least two edges and closes either (a) at its
outermost endpoints with `H`-adjacent boundary colors, or (b) by wrapping parallel end blocks at
`headBlock.snd = lastBlock.snd`. -/
def IsClosed (W : DynamicHWalk G H c) : Prop :=
  2 ≤ W.edges.length ∧ ((W.fst = W.snd ∧
      ∀ (h₁ : W.lastEdge ∈ E(G)) (h₂ : W.firstEdge ∈ E(G)),
        H.Adj (c ⟨W.lastEdge, h₁⟩).1 (c ⟨W.firstEdge, h₂⟩).1) ∨
    (W.headBlock.snd = W.lastBlock.snd ∧ Parallel G W.lastEdge W.firstEdge))
theorem isClosed_def (W : DynamicHWalk G H c) : W.IsClosed ↔
    2 ≤ W.edges.length ∧ ((W.fst = W.snd ∧
        ∀ (h₁ : W.lastEdge ∈ E(G)) (h₂ : W.firstEdge ∈ E(G)),
          H.Adj (c ⟨W.lastEdge, h₁⟩).1 (c ⟨W.firstEdge, h₂⟩).1) ∨
      (W.headBlock.snd = W.lastBlock.snd ∧ Parallel G W.lastEdge W.firstEdge)) := Iff.rfl

/-- A dynamic `H`-walk consists of a single parallel block. -/
def IsSingleBlock (W : DynamicHWalk G H c) : Prop := W.blocks.length = 1
theorem isSingleBlock_def (W : DynamicHWalk G H c) :
    W.IsSingleBlock ↔ W.blocks.length = 1 := Iff.rfl

/-- `G` admits a closed Euler dynamic `H`-trail with respect to `c`. -/
def _root_.Papers.arxiv_2207_03623.HasClosedEulerDynamicHTrail
    (G : Graph α β) (H : Graph γ δ) (c : E(G) → V(H)) : Prop :=
  ∃ W : DynamicHWalk G H c, W.IsEuler ∧ W.IsClosed
theorem _root_.Papers.arxiv_2207_03623.hasClosedEulerDynamicHTrail_def
    (G : Graph α β) (H : Graph γ δ) (c : E(G) → V(H)) :
    HasClosedEulerDynamicHTrail G H c ↔ ∃ W : DynamicHWalk G H c, W.IsEuler ∧ W.IsClosed := Iff.rfl

theorem isClosed_b_fst_eq (W : DynamicHWalk G H c)
    (hsnd : W.headBlock.snd = W.lastBlock.snd) (hpar : Parallel G W.lastEdge W.firstEdge) :
    W.lastBlock.fst = W.headBlock.fst := by
  rcases hpar.eq_and_eq_or_eq_and_eq W.lastBlock.lastEdge_isLink W.headBlock.headEdge_isLink with
    ⟨hll, _⟩ | ⟨hlr, hrl⟩
  · exact hll
  · exact hlr.trans (hsnd.trans hrl)

private theorem isChain_reverse_map {X Y : Type*} (f : X → Y) (R : X → X → Prop)
    (S : Y → Y → Prop) (hRS : ∀ a b, R a b → S (f b) (f a)) {l : List X}
    (hl : l.IsChain R) : (l.map f).reverse.IsChain S := by
  rw [← List.map_reverse, List.isChain_map, List.isChain_reverse]; exact hl.imp hRS

/-- Reverse a dynamic `H`-walk by reversing the order of its blocks and each block's edges. -/
def reverse (W : DynamicHWalk G H c) : DynamicHWalk G H c where
  blocks := (W.blocks.map ParallelBlock.reverse).reverse
  blocks_ne_nil := by simp [W.blocks_ne_nil]
  chain_adj := by
    refine isChain_reverse_map ParallelBlock.reverse _ _ (fun b₁ b₂ ⟨hs, hadj⟩ ↦ ?_) W.chain_adj
    refine ⟨hs.symm, fun h₁ h₂ ↦ ?_⟩
    simp only [ParallelBlock.reverse_lastEdge, ParallelBlock.reverse_headEdge] at h₁ h₂ ⊢
    exact (hadj h₂ h₁).symm

section
variable (W : DynamicHWalk G H c)
@[simp] theorem reverse_blocks :
    W.reverse.blocks = (W.blocks.map ParallelBlock.reverse).reverse := rfl
@[simp] theorem reverse_edges : W.reverse.edges = W.edges.reverse := by
  simp [edges, reverse, List.flatMap_reverse, List.flatMap_map, Function.comp_def]
@[simp] theorem reverse_headBlock : W.reverse.headBlock = W.lastBlock.reverse := by
  simp [headBlock, lastBlock, reverse, List.head_reverse, List.getLast_map]
@[simp] theorem reverse_lastBlock : W.reverse.lastBlock = W.headBlock.reverse := by
  simp [headBlock, lastBlock, reverse, List.getLast_reverse, List.head_map]
@[simp] theorem reverse_fst : W.reverse.fst = W.snd := by simp [fst, snd]
@[simp] theorem reverse_snd : W.reverse.snd = W.fst := by simp [fst, snd]
@[simp] theorem reverse_firstEdge :
    W.reverse.firstEdge = W.lastEdge := by simp [firstEdge, lastEdge]
@[simp] theorem reverse_lastEdge :
    W.reverse.lastEdge = W.firstEdge := by simp [firstEdge, lastEdge]
@[simp] theorem reverse_reverse : W.reverse.reverse = W := by
  ext1; simp [reverse, List.map_reverse, Function.comp_def]
@[simp] theorem darts_reverse :
    W.reverse.darts = (W.darts.map fun d ↦ (d.2.1, d.1, d.2.2)).reverse := by
  simp only [darts_eq_flatMap_darts, reverse_blocks, ← List.map_reverse, List.flatMap_map,
    List.flatMap_reverse, List.map_flatMap, Function.comp_def, ParallelBlock.darts_reverse]; simp
@[simp] theorem isTrail_reverse : W.reverse.IsTrail ↔ W.IsTrail := by simp [IsTrail]
@[simp] theorem isEuler_reverse : W.reverse.IsEuler ↔ W.IsEuler := by simp [IsEuler]
@[simp] theorem isSingleBlock_reverse : W.reverse.IsSingleBlock ↔ W.IsSingleBlock := by
  simp [IsSingleBlock]
@[simp] theorem isClosed_reverse : W.reverse.IsClosed ↔ W.IsClosed := by
  have imp (U : DynamicHWalk G H c) (hU : U.IsClosed) : U.reverse.IsClosed := by
    refine ⟨by simpa using hU.1, ?_⟩
    rcases hU.2 with ⟨hfst, hadj⟩ | ⟨hsnd, hpar⟩
    · refine Or.inl ⟨by simpa using hfst.symm, fun h₁ h₂ ↦ ?_⟩
      simp only [reverse_lastEdge, reverse_firstEdge] at h₁ h₂ ⊢; exact (hadj h₂ h₁).symm
    · exact Or.inr ⟨by simpa using isClosed_b_fst_eq U hsnd hpar, by simpa using hpar.symm⟩
  exact ⟨fun h ↦ by simpa using imp W.reverse h, imp W⟩
end

section Append
variable {W₁ W₂ : DynamicHWalk G H c} (hfst : W₁.snd = W₂.fst)
  (hadj : ∀ (h₁ : W₁.lastEdge ∈ E(G)) (h₂ : W₂.firstEdge ∈ E(G)),
    H.Adj (c ⟨W₁.lastEdge, h₁⟩).1 (c ⟨W₂.firstEdge, h₂⟩).1)

/-- Concatenate two dynamic `H`-walks across a matching vertex and `H`-adjacent edges. -/
def append (W₁ W₂ : DynamicHWalk G H c) (hfst : W₁.snd = W₂.fst)
    (hadj : ∀ (h₁ : W₁.lastEdge ∈ E(G)) (h₂ : W₂.firstEdge ∈ E(G)),
      H.Adj (c ⟨W₁.lastEdge, h₁⟩).1 (c ⟨W₂.firstEdge, h₂⟩).1) : DynamicHWalk G H c where
  blocks := W₁.blocks ++ W₂.blocks; blocks_ne_nil := by simp [W₁.blocks_ne_nil]
  chain_adj := by
    refine W₁.chain_adj.append W₂.chain_adj fun b₁ hb₁ b₂ hb₂ ↦ ?_
    rw [List.getLast?_eq_some_getLast W₁.blocks_ne_nil, Option.mem_some_iff] at hb₁
    rw [List.head?_eq_some_head W₂.blocks_ne_nil, Option.mem_some_iff] at hb₂
    subst b₁ b₂; exact ⟨hfst, hadj⟩

@[simp] theorem append_blocks : (W₁.append W₂ hfst hadj).blocks = W₁.blocks ++ W₂.blocks := rfl
@[simp] theorem edges_append : (W₁.append W₂ hfst hadj).edges = W₁.edges ++ W₂.edges := by
  simp [edges, List.flatMap_append]
@[simp] theorem darts_append : (W₁.append W₂ hfst hadj).darts = W₁.darts ++ W₂.darts := by
  simp [darts, List.flatMap_append]
@[simp] theorem append_headBlock : (W₁.append W₂ hfst hadj).headBlock = W₁.headBlock := by
  simp [headBlock, List.head_append_of_ne_nil W₁.blocks_ne_nil]
@[simp] theorem append_lastBlock : (W₁.append W₂ hfst hadj).lastBlock = W₂.lastBlock := by
  simp [lastBlock, W₂.blocks_ne_nil]
@[simp] theorem append_fst : (W₁.append W₂ hfst hadj).fst = W₁.fst := by simp [fst]
@[simp] theorem append_snd : (W₁.append W₂ hfst hadj).snd = W₂.snd := by simp [snd]
@[simp] theorem append_firstEdge :
    (W₁.append W₂ hfst hadj).firstEdge = W₁.firstEdge := by simp [firstEdge]
@[simp] theorem append_lastEdge :
    (W₁.append W₂ hfst hadj).lastEdge = W₂.lastEdge := by simp [lastEdge]
theorem isTrail_append :
    (W₁.append W₂ hfst hadj).IsTrail ↔ W₁.IsTrail ∧ W₂.IsTrail ∧ W₁.edges.Disjoint W₂.edges := by
  simp only [IsTrail, edges_append, List.nodup_append]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h a ha hb ↦ h a ha a hb rfl, fun h a ha b hb hab ↦ h (hab ▸ ha) hb⟩
theorem isClosed_append (h1 : W₁.fst = W₁.snd) (h2 : W₂.fst = W₂.snd)
    (hclose : ∀ (h₁ : W₂.lastEdge ∈ E(G)) (h₂ : W₁.firstEdge ∈ E(G)),
      H.Adj (c ⟨W₂.lastEdge, h₁⟩).1 (c ⟨W₁.firstEdge, h₂⟩).1) :
    (W₁.append W₂ hfst hadj).IsClosed := by
  have hl1 : 1 ≤ W₁.edges.length := List.length_pos_of_ne_nil W₁.edges_ne_nil
  have hl2 : 1 ≤ W₂.edges.length := List.length_pos_of_ne_nil W₂.edges_ne_nil
  refine ⟨by simp; omega, Or.inl ⟨by simpa using h1.trans (hfst.trans h2), by simpa using hclose⟩⟩
theorem append_blocks_length_one (h₁ : ∀ b ∈ W₁.blocks, b.edges.length = 1)
    (h₂ : ∀ b ∈ W₂.blocks, b.edges.length = 1) :
    ∀ b ∈ (W₁.append W₂ hfst hadj).blocks, b.edges.length = 1 := by
  intro b hb
  simp only [append_blocks, List.mem_append] at hb
  exact hb.elim (h₁ b) (h₂ b)
end Append

/-! #### Rotation to a Block Vertex -/

section Rotate

/-- Rotate a condition-(a) closed dynamic `H`-walk cyclically at a given block decomposition. -/
def rotateBlocksAt (W : DynamicHWalk G H c) (hfst : W.fst = W.snd)
    (hadj : ∀ (h₁ : W.lastEdge ∈ E(G)) (h₂ : W.firstEdge ∈ E(G)),
      H.Adj (c ⟨W.lastEdge, h₁⟩).1 (c ⟨W.firstEdge, h₂⟩).1)
    (s : { p : List (ParallelBlock G) × ParallelBlock G × List (ParallelBlock G) //
      W.blocks = p.1 ++ p.2.1 :: p.2.2 }) :
    { U : DynamicHWalk G H c // U.fst = s.1.2.1.fst ∧ U.snd = s.1.2.1.fst ∧
      (∀ (h₁ : U.lastEdge ∈ E(G)) (h₂ : U.firstEdge ∈ E(G)),
        H.Adj (c ⟨U.lastEdge, h₁⟩).1 (c ⟨U.firstEdge, h₂⟩).1) ∧
      U.darts.IsRotated W.darts ∧ ∀ b ∈ U.blocks, b ∈ W.blocks } :=
  let U : DynamicHWalk G H c :=
    { blocks := (s.1.2.1 :: s.1.2.2) ++ s.1.1, blocks_ne_nil := by simp
      chain_adj := by
        have hch := s.2 ▸ W.chain_adj
        refine (hch.right_of_append).append hch.left_of_append fun x hx y hy ↦ ?_
        rcases eq_or_ne s.1.1 [] with hl1 | hl1
        · simp [hl1] at hy
        · rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), Option.mem_some_iff] at hx
          rw [List.head?_eq_some_head hl1, Option.mem_some_iff] at hy
          have hlast : W.blocks.getLast W.blocks_ne_nil =
              (s.1.2.1 :: s.1.2.2).getLast (List.cons_ne_nil _ _) := by simp [s.2]
          have hhead : W.blocks.head W.blocks_ne_nil = s.1.1.head hl1 := by
            simp only [s.2, List.head_append_of_ne_nil hl1]
          have hx' : x = W.lastBlock := hx.symm.trans hlast.symm
          have hy' : y = W.headBlock := hy.symm.trans hhead.symm
          subst hx' hy'; exact ⟨hfst.symm, hadj⟩ }
  ⟨U, by simp [U, fst, headBlock], by
    rcases eq_or_ne s.1.1 [] with hl1 | hl1
    · have hW : W.blocks = s.1.2.1 :: s.1.2.2 := by simpa [hl1] using s.2
      exact (by simp [U, snd, lastBlock, hl1, hW] : U.snd = W.snd).trans
        (hfst.symm.trans (by simp [fst, headBlock, hW]))
    · have hrel := (s.2 ▸ W.chain_adj).rel_getLast_head_of_append hl1 (List.cons_ne_nil _ _)
      rw [snd, (by simp [U, lastBlock, hl1] : U.lastBlock = s.1.1.getLast hl1)]; exact hrel.1,
  by
    rcases eq_or_ne s.1.1 [] with hl1 | hl1
    · have hW : W.blocks = s.1.2.1 :: s.1.2.2 := by simpa [hl1] using s.2
      have hlb : U.lastBlock = W.lastBlock := by simp [U, lastBlock, hl1, hW]
      have hhb : U.headBlock = W.headBlock := by simp [U, headBlock, hW]
      intro h₁ h₂; simp only [lastEdge, firstEdge, hlb, hhb] at h₁ h₂ ⊢; exact hadj h₁ h₂
    · have hrel := (s.2 ▸ W.chain_adj).rel_getLast_head_of_append hl1 (List.cons_ne_nil _ _)
      have hlb : U.lastBlock = s.1.1.getLast hl1 := by simp [U, lastBlock, hl1]
      have hhb : U.headBlock = s.1.2.1 := by simp [U, headBlock]
      intro h₁ h₂; simp only [lastEdge, firstEdge, hlb, hhb] at h₁ h₂ ⊢; exact hrel.2 h₁ h₂,
  by
    have hdW : W.darts = s.1.1.flatMap ParallelBlock.darts ++
        (s.1.2.1 :: s.1.2.2).flatMap ParallelBlock.darts := by
      conv_lhs => rw [darts_eq_flatMap_darts, s.2, List.flatMap_append]
    have hdR : U.darts = (s.1.2.1 :: s.1.2.2).flatMap ParallelBlock.darts ++
        s.1.1.flatMap ParallelBlock.darts := by
      simp [U, darts_eq_flatMap_darts, List.flatMap_append]
    rw [hdW, hdR]; exact List.isRotated_append,
  by
    intro b hb; have hb' : b ∈ (s.1.2.1 :: s.1.2.2) ++ s.1.1 := hb; rw [s.2]
    simpa [List.mem_append, List.mem_cons, or_comm, or_left_comm, or_assoc] using hb'⟩

/-- Split the block list of a dynamic `H`-walk at a block starting at `x`. -/
noncomputable def splitBlockAt (W : DynamicHWalk G H c) (x : α) (hx : ∃ b ∈ W.blocks, b.fst = x) :
    { s : { p : List (ParallelBlock G) × ParallelBlock G × List (ParallelBlock G) //
      W.blocks = p.1 ++ p.2.1 :: p.2.2 } // s.1.2.1.fst = x } := by
  classical
  have hex : ∃ p : List (ParallelBlock G) × ParallelBlock G × List (ParallelBlock G),
      W.blocks = p.1 ++ p.2.1 :: p.2.2 ∧ p.2.1.fst = x :=
    let ⟨b, hb, hbx⟩ := hx; let ⟨l₁, l₂, hl⟩ := List.append_of_mem hb; ⟨⟨l₁, b, l₂⟩, hl, hbx⟩
  exact ⟨⟨Classical.choose hex, (Classical.choose_spec hex).1⟩, (Classical.choose_spec hex).2⟩

/-- Rotate a condition-(a) closed dynamic `H`-walk to begin and end at `x`. -/
noncomputable def rotateConditionA (W : DynamicHWalk G H c) (hfst : W.fst = W.snd)
    (hadj : ∀ (h₁ : W.lastEdge ∈ E(G)) (h₂ : W.firstEdge ∈ E(G)),
      H.Adj (c ⟨W.lastEdge, h₁⟩).1 (c ⟨W.firstEdge, h₂⟩).1)
    (x : α) (hx : ∃ b ∈ W.blocks, b.fst = x) : DynamicHWalk G H c :=
  (rotateBlocksAt W hfst hadj (splitBlockAt W x hx).1).1

section RotateCondA
variable (W : DynamicHWalk G H c) (hfst : W.fst = W.snd)
  (hadj : ∀ (h₁ : W.lastEdge ∈ E(G)) (h₂ : W.firstEdge ∈ E(G)),
    H.Adj (c ⟨W.lastEdge, h₁⟩).1 (c ⟨W.firstEdge, h₂⟩).1) (x : α) (hx : ∃ b ∈ W.blocks, b.fst = x)
theorem rotateConditionA_fst : (W.rotateConditionA hfst hadj x hx).fst = x :=
  (rotateBlocksAt W hfst hadj (splitBlockAt W x hx).1).2.1.trans (splitBlockAt W x hx).2
theorem rotateConditionA_snd : (W.rotateConditionA hfst hadj x hx).snd = x :=
  (rotateBlocksAt W hfst hadj (splitBlockAt W x hx).1).2.2.1.trans (splitBlockAt W x hx).2
theorem rotateConditionA_hadj :
    ∀ (h₁ : (W.rotateConditionA hfst hadj x hx).lastEdge ∈ E(G))
      (h₂ : (W.rotateConditionA hfst hadj x hx).firstEdge ∈ E(G)),
      H.Adj (c ⟨(W.rotateConditionA hfst hadj x hx).lastEdge, h₁⟩).1
        (c ⟨(W.rotateConditionA hfst hadj x hx).firstEdge, h₂⟩).1 :=
  (rotateBlocksAt W hfst hadj (splitBlockAt W x hx).1).2.2.2.1
theorem rotateConditionA_darts_isRotated :
    (W.rotateConditionA hfst hadj x hx).darts.IsRotated W.darts :=
  (rotateBlocksAt W hfst hadj (splitBlockAt W x hx).1).2.2.2.2.1
theorem rotateConditionA_edges_perm : (W.rotateConditionA hfst hadj x hx).edges.Perm W.edges :=
  (by simpa only [map_darts_edge] using
    (W.rotateConditionA_darts_isRotated hfst hadj x hx).map (·.2.2) :
      (W.rotateConditionA hfst hadj x hx).edges.IsRotated W.edges).perm
theorem rotateConditionA_isTrail_iff :
    (W.rotateConditionA hfst hadj x hx).IsTrail ↔ W.IsTrail :=
  (W.rotateConditionA_edges_perm hfst hadj x hx).nodup_iff
theorem rotateConditionA_isEuler_iff :
    (W.rotateConditionA hfst hadj x hx).IsEuler ↔ W.IsEuler := by
  have hperm := W.rotateConditionA_edges_perm hfst hadj x hx
  rw [IsEuler, IsEuler, IsTrail, IsTrail, hperm.nodup_iff]
  exact and_congr_right fun _ ↦ ⟨fun h _ he ↦ hperm.mem_iff.mp (h _ he),
    fun h _ he ↦ hperm.mem_iff.mpr (h _ he)⟩
theorem rotateConditionA_isClosed (hlen : 2 ≤ W.edges.length) :
    (W.rotateConditionA hfst hadj x hx).IsClosed :=
  ⟨(W.rotateConditionA_edges_perm hfst hadj x hx).length_eq ▸ hlen,
    Or.inl ⟨by rw [W.rotateConditionA_fst, W.rotateConditionA_snd],
      W.rotateConditionA_hadj hfst hadj x hx⟩⟩
theorem rotateConditionA_isClosed_iff :
    (W.rotateConditionA hfst hadj x hx).IsClosed ↔ W.IsClosed :=
  ⟨fun h ↦ ⟨(W.rotateConditionA_edges_perm hfst hadj x hx).length_eq.symm ▸ h.1,
    Or.inl ⟨hfst, hadj⟩⟩, fun h ↦ W.rotateConditionA_isClosed hfst hadj x hx h.1⟩
theorem rotateConditionA_blocks_length_one (hlen : ∀ b ∈ W.blocks, b.edges.length = 1) :
    ∀ b ∈ (W.rotateConditionA hfst hadj x hx).blocks, b.edges.length = 1 :=
  fun b hb ↦ hlen b ((rotateBlocksAt W hfst hadj (splitBlockAt W x hx).1).2.2.2.2.2 b hb)
end RotateCondA

/-- Decompose a non-single-block dynamic `H`-walk into its head, middle, and last blocks. -/
def endSplit (W : DynamicHWalk G H c) (hne1 : ¬ W.IsSingleBlock) :
    { t : ParallelBlock G × List (ParallelBlock G) × ParallelBlock G //
      W.blocks = t.1 :: (t.2.1 ++ [t.2.2]) ∧ t.1 = W.headBlock ∧ t.2.2 = W.lastBlock } := by
  rcases hblocks : W.blocks with _ | ⟨b0, rest⟩
  · exact (W.blocks_ne_nil hblocks).elim
  · match rest with
    | [] => exact (hne1 (by simp [IsSingleBlock, hblocks])).elim
    | b1 :: rest' =>
      have hrest : b1 :: rest' ≠ [] := List.cons_ne_nil _ _
      exact ⟨⟨b0, (b1 :: rest').dropLast, (b1 :: rest').getLast hrest⟩,
        by simp [List.dropLast_append_getLast hrest], by simp [headBlock, hblocks],
        by simp [lastBlock, hblocks, List.getLast_cons hrest]⟩

/-- Merge the last and first blocks of a condition-(b) closed non-single-block dynamic `H`-walk
into a condition-(a) closed dynamic `H`-walk. -/
def mergeEndBlocks (W : DynamicHWalk G H c) (hne1 : ¬ W.IsSingleBlock)
    (hsnd : W.headBlock.snd = W.lastBlock.snd) (hpar : Parallel G W.lastEdge W.firstEdge) :
    { U : DynamicHWalk G H c // U.fst = U.snd ∧
      (∀ (h₁ : U.lastEdge ∈ E(G)) (h₂ : U.firstEdge ∈ E(G)),
        H.Adj (c ⟨U.lastEdge, h₁⟩).1 (c ⟨U.firstEdge, h₂⟩).1) ∧ U.darts.IsRotated W.darts ∧
      ∀ {x}, (∃ b ∈ W.blocks, b.fst = x) → ∃ b ∈ U.blocks, b.fst = x } :=
  let sp := endSplit W hne1; let b0 := sp.1.1; let mid := sp.1.2.1; let bLast := sp.1.2.2
  have hW : W.blocks = b0 :: (mid ++ [bLast]) := sp.2.1
  have hfst_eq : bLast.fst = b0.fst := by
    dsimp [bLast, b0]; rw [sp.2.2.2, sp.2.2.1]; exact isClosed_b_fst_eq W hsnd hpar
  have hsnd_eq : bLast.snd = b0.snd := by
    dsimp [bLast, b0]; rw [sp.2.2.2, sp.2.2.1]; exact hsnd.symm
  let bMerged : ParallelBlock G :=
    { fst := bLast.fst, snd := bLast.snd, edges := bLast.edges ++ b0.edges
      edges_ne_nil := by simp [bLast.edges_ne_nil]
      isLink_mem := fun _ he ↦ (List.mem_append.mp he).elim (bLast.isLink_mem _) fun h ↦ by
        rw [hfst_eq, hsnd_eq]; exact b0.isLink_mem _ h }
  let R : ParallelBlock G → ParallelBlock G → Prop := fun b₁ b₂ ↦
    b₁.snd = b₂.fst ∧ ∀ (h₁ : b₁.lastEdge ∈ E(G)) (h₂ : b₂.headEdge ∈ E(G)),
      H.Adj (c ⟨b₁.lastEdge, h₁⟩).1 (c ⟨b₂.headEdge, h₂⟩).1
  have hch : List.IsChain R (b0 :: (mid ++ [bLast])) := hW ▸ W.chain_adj
  have hhead_eq : bMerged.headEdge = bLast.headEdge := by
    simp [bMerged, ParallelBlock.headEdge, List.head_append_of_ne_nil bLast.edges_ne_nil]
  have hlast_eq : bMerged.lastEdge = b0.lastEdge := by
    simp [bMerged, ParallelBlock.lastEdge, b0.edges_ne_nil]
  let U : DynamicHWalk G H c :=
    { blocks := bMerged :: mid, blocks_ne_nil := by simp
      chain_adj := by
        rcases eq_or_ne mid [] with hmid0 | hmid0
        · simp [hmid0]
        · refine (hch.tail.left_of_append).cons_of_ne_nil hmid0 ?_
          have hstep := (List.isChain_cons.mp hch).1
          simp only [List.head?_append_of_ne_nil _ hmid0, List.head?_eq_some_head hmid0,
            Option.mem_some_iff] at hstep
          have hr := hstep _ rfl; refine ⟨hsnd_eq.trans hr.1, fun h₁ h₂ ↦ ?_⟩
          simp only [hlast_eq]; exact hr.2 (hlast_eq ▸ h₁) h₂ }
  ⟨U, by
    rcases eq_or_ne mid [] with hmid0 | hmid0
    · have hrel := (List.isChain_cons_cons.mp
          (by simpa [hmid0] using hch : List.IsChain R [b0, bLast])).1
      simp [U, fst, snd, headBlock, lastBlock, hmid0, bMerged, hsnd_eq, hrel.1]
    · have hrel := hch.tail.rel_getLast_head_of_append hmid0 (by simp)
      simp only [List.head_cons] at hrel
      simp [U, fst, snd, headBlock, lastBlock, List.getLast_cons hmid0, bMerged, hrel.1],
  by
    intro h₁ h₂; rcases eq_or_ne mid [] with hmid0 | hmid0
    · have hrel := (List.isChain_cons_cons.mp
          (by simpa [hmid0] using hch : List.IsChain R [b0, bLast])).1
      simp only [U, firstEdge, lastEdge, headBlock, lastBlock, hmid0, List.head_cons,
        List.getLast_singleton, hhead_eq, hlast_eq] at h₁ h₂ ⊢; exact hrel.2 h₁ h₂
    · have hrel := hch.tail.rel_getLast_head_of_append hmid0 (by simp)
      simp only [List.head_cons] at hrel
      simp only [U, firstEdge, lastEdge, headBlock, lastBlock, List.head_cons,
        List.getLast_cons hmid0, hhead_eq] at h₁ h₂ ⊢; exact hrel.2 h₁ h₂,
  by
    have hdW : W.darts = b0.darts ++ (mid.flatMap ParallelBlock.darts ++ bLast.darts) := by
      simp [darts_eq_flatMap_darts, hW, List.flatMap_cons, List.flatMap_append]
    have hdU : U.darts = (bLast.darts ++ b0.darts) ++ mid.flatMap ParallelBlock.darts := by
      simp [U, darts_eq_flatMap_darts, List.flatMap_cons, bMerged, ParallelBlock.darts,
        List.map_append, hfst_eq, hsnd_eq]
    rw [hdU, hdW]
    exact List.isRotated_append.trans (by rw [← List.append_assoc]; exact List.isRotated_append),
  by
    intro _ ⟨b, hb, hbx⟩; rw [hW] at hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨bMerged, by simp [U], hfst_eq.trans hbx⟩
    · exact (List.mem_append.mp hb).elim (fun h ↦ ⟨b, by simp [U, h], hbx⟩) fun h ↦ by
        obtain rfl := List.mem_singleton.mp h; exact ⟨bMerged, by simp [U], hbx⟩⟩

/-- Rotate a closed non-single-block dynamic `H`-walk (merging a condition-(b) boundary if
necessary) to obtain a condition-(a) closed dynamic `H`-walk starting and ending at `x`. -/
noncomputable def rotateToVert (W : DynamicHWalk G H c) (hclosed : W.IsClosed)
    (hne1 : ¬ W.IsSingleBlock) (x : α) (hx : ∃ b ∈ W.blocks, b.fst = x) : DynamicHWalk G H c := by
  classical
  exact if h : W.fst = W.snd ∧ ∀ (h₁ : W.lastEdge ∈ E(G)) (h₂ : W.firstEdge ∈ E(G)),
      H.Adj (c ⟨W.lastEdge, h₁⟩).1 (c ⟨W.firstEdge, h₂⟩).1 then
    W.rotateConditionA h.1 h.2 x hx
  else
    let res := mergeEndBlocks W hne1 (hclosed.2.resolve_left h).1 (hclosed.2.resolve_left h).2
    res.1.rotateConditionA res.2.1 res.2.2.1 x (res.2.2.2.2 hx)

section RotateToVert
variable (W : DynamicHWalk G H c) (hclosed : W.IsClosed) (hne1 : ¬ W.IsSingleBlock)
  (x : α) (hx : ∃ b ∈ W.blocks, b.fst = x)

theorem rotateToVert_fst : (W.rotateToVert hclosed hne1 x hx).fst = x := by
  classical
  dsimp [rotateToVert]; split_ifs <;> exact rotateConditionA_fst _ _ _ _ _
theorem rotateToVert_snd : (W.rotateToVert hclosed hne1 x hx).snd = x := by
  classical
  dsimp [rotateToVert]; split_ifs <;> exact rotateConditionA_snd _ _ _ _ _
theorem rotateToVert_hadj :
    ∀ (h₁ : (W.rotateToVert hclosed hne1 x hx).lastEdge ∈ E(G))
      (h₂ : (W.rotateToVert hclosed hne1 x hx).firstEdge ∈ E(G)),
      H.Adj (c ⟨(W.rotateToVert hclosed hne1 x hx).lastEdge, h₁⟩).1
        (c ⟨(W.rotateToVert hclosed hne1 x hx).firstEdge, h₂⟩).1 := by
  classical
  dsimp [rotateToVert]; split_ifs <;> exact rotateConditionA_hadj _ _ _ _ _
theorem rotateToVert_darts_isRotated :
    (W.rotateToVert hclosed hne1 x hx).darts.IsRotated W.darts := by
  classical
  dsimp [rotateToVert]; split_ifs with h
  · exact W.rotateConditionA_darts_isRotated h.1 h.2 x hx
  · exact (rotateConditionA_darts_isRotated _ _ _ _ _).trans (mergeEndBlocks W hne1 _ _).2.2.2.1
theorem rotateToVert_edges_perm : (W.rotateToVert hclosed hne1 x hx).edges.Perm W.edges := by
  have hrot : (W.rotateToVert hclosed hne1 x hx).edges.IsRotated W.edges := by
    simpa only [map_darts_edge] using (W.rotateToVert_darts_isRotated hclosed hne1 x hx).map (·.2.2)
  exact hrot.perm
theorem rotateToVert_isTrail_iff : (W.rotateToVert hclosed hne1 x hx).IsTrail ↔ W.IsTrail :=
  (W.rotateToVert_edges_perm hclosed hne1 x hx).nodup_iff
theorem rotateToVert_isEuler_iff : (W.rotateToVert hclosed hne1 x hx).IsEuler ↔ W.IsEuler := by
  have hperm := W.rotateToVert_edges_perm hclosed hne1 x hx
  rw [IsEuler, IsEuler, IsTrail, IsTrail, hperm.nodup_iff]
  exact and_congr_right fun _ ↦ ⟨fun h _ he ↦ hperm.mem_iff.mp (h _ he),
    fun h _ he ↦ hperm.mem_iff.mpr (h _ he)⟩
theorem rotateToVert_isClosed : (W.rotateToVert hclosed hne1 x hx).IsClosed :=
  ⟨(W.rotateToVert_edges_perm hclosed hne1 x hx).length_eq ▸ hclosed.1,
    Or.inl ⟨by rw [W.rotateToVert_fst, W.rotateToVert_snd], W.rotateToVert_hadj hclosed hne1 x hx⟩⟩
theorem rotateToVert_blocks_length_one
    (hcondA : W.fst = W.snd ∧ ∀ (h₁ : W.lastEdge ∈ E(G)) (h₂ : W.firstEdge ∈ E(G)),
      H.Adj (c ⟨W.lastEdge, h₁⟩).1 (c ⟨W.firstEdge, h₂⟩).1)
    (hlen : ∀ b ∈ W.blocks, b.edges.length = 1) :
    ∀ b ∈ (W.rotateToVert hclosed hne1 x hx).blocks, b.edges.length = 1 := by
  classical
  dsimp [rotateToVert]; rw [dite_eq_left hcondA]
  exact W.rotateConditionA_blocks_length_one hcondA.1 hcondA.2 x hx hlen
end RotateToVert
end Rotate

/-! #### Correspondence with `Graph.Walk` without Lane Changes -/

section WalkConversion

/-- Convert a `Graph.Walk` into a list of single-edge parallel blocks. -/
def ofWalkBlocks {u v : α} : G.Walk u v → List (ParallelBlock G)
  | .nil => []
  | .cons _ h q => ParallelBlock.single h :: ofWalkBlocks q
theorem ofWalkBlocks_ne_nil {u v : α} {p : G.Walk u v} (hne : p.edges ≠ []) :
    ofWalkBlocks p ≠ [] := by cases p <;> simp_all [ofWalkBlocks]
theorem ofWalkBlocks_edges {u v : α} (p : G.Walk u v) :
    (ofWalkBlocks p).flatMap (·.edges) = p.edges := by induction p <;> simp [ofWalkBlocks, *]
theorem ofWalkBlocks_chain {u v : α} (p : G.Walk u v) (hp : IsHWalk G H c p) :
    (ofWalkBlocks p).IsChain fun b₁ b₂ ↦ b₁.snd = b₂.fst ∧
      ∀ (h₁ : b₁.lastEdge ∈ E(G)) (h₂ : b₂.headEdge ∈ E(G)),
        H.Adj (c ⟨b₁.lastEdge, h₁⟩).1 (c ⟨b₂.headEdge, h₂⟩).1 := by
  induction p with
  | nil => simp [ofWalkBlocks]
  | cons e h q ih => cases q with
    | nil => simp [ofWalkBlocks]
    | cons f hf q' =>
      have hp' := (isHWalk_cons_cons h hf q').mp hp
      exact (ih hp'.2).cons_of_ne_nil (ofWalkBlocks_ne_nil (by simp)) ⟨rfl, fun _ _ ↦ hp'.1⟩

/-- Convert a nonempty `H`-walk in `G` into a dynamic `H`-walk with one edge per block. -/
def ofWalk {u v : α} (p : G.Walk u v) (hne : p.edges ≠ []) (hp : IsHWalk G H c p) :
    DynamicHWalk G H c where
  blocks := ofWalkBlocks p
  blocks_ne_nil := ofWalkBlocks_ne_nil hne; chain_adj := ofWalkBlocks_chain p hp

theorem ofWalk_edges {u v : α} (p : G.Walk u v) (hne : p.edges ≠ []) (hp : IsHWalk G H c p) :
    (ofWalk p hne hp).edges = p.edges := ofWalkBlocks_edges p
theorem ofWalk_fst {u v : α} (p : G.Walk u v) (hne : p.edges ≠ []) (hp : IsHWalk G H c p) :
    (ofWalk p hne hp).fst = u := by
  cases p with
  | nil => exact (hne (by simp)).elim | cons _ _ _ => simp [ofWalk, fst, headBlock, ofWalkBlocks]
theorem ofWalk_snd {u v : α} (p : G.Walk u v) (hne : p.edges ≠ []) (hp : IsHWalk G H c p) :
    (ofWalk p hne hp).snd = v := by
  have aux : ∀ {x y : α} (q : G.Walk x y) (hq : ofWalkBlocks q ≠ []),
      ((ofWalkBlocks q).getLast hq).snd = y := by
    intro x y q hq; induction q with
    | nil => exact (hq rfl).elim
    | cons _ _ q' ih => cases q' with
      | nil => simp [ofWalkBlocks]
      | cons _ _ _ =>
        simpa [ofWalkBlocks, List.getLast_cons] using ih (ofWalkBlocks_ne_nil (by simp))
  exact aux p _
theorem ofWalk_blocks_length_one {u v : α} (p : G.Walk u v) (hne : p.edges ≠ [])
    (hp : IsHWalk G H c p) : ∀ b ∈ (ofWalk p hne hp).blocks, b.edges.length = 1 := by
  have aux : ∀ {x y : α} (q : G.Walk x y) b, b ∈ ofWalkBlocks q → b.edges.length = 1 := by
    intro x y q; induction q with | nil => simp [ofWalkBlocks] | cons _ _ _ ih =>
      intro b hb; rcases List.mem_cons.mp hb with rfl | hb <;> [simp; exact ih b hb]
  exact aux p
theorem ofWalk_firstEdge {u v : α} (p : G.Walk u v) (hne : p.edges ≠ []) (hp : IsHWalk G H c p) :
    ∃ hne' : p.edgesAttach ≠ [], (ofWalk p hne hp).firstEdge = (p.edgesAttach.head hne').1 := by
  cases p with | nil => exact (hne (by simp)).elim | cons _ _ _ =>
    exact ⟨by simp, by simp [ofWalk, firstEdge, headBlock, ofWalkBlocks]⟩
theorem ofWalk_lastEdge {u v : α} (p : G.Walk u v) (hne : p.edges ≠ []) (hp : IsHWalk G H c p) :
    ∃ hne' : p.edgesAttach ≠ [], (ofWalk p hne hp).lastEdge = (p.edgesAttach.getLast hne').1 := by
  have aux : ∀ {x y : α} (q : G.Walk x y) (hq : q.edges ≠ []), ∃ hne' : q.edgesAttach ≠ [],
      ((ofWalkBlocks q).getLast (ofWalkBlocks_ne_nil hq)).lastEdge =
        (q.edgesAttach.getLast hne').1 := by
    intro x y q hq; induction q with
    | nil => exact (hq (by simp)).elim
    | cons _ _ q' ih => cases q' with
      | nil => exact ⟨by simp, by simp [ofWalkBlocks]⟩
      | cons _ _ _ =>
        obtain ⟨_, heq⟩ := ih (by simp)
        exact ⟨by simp, by simpa [ofWalkBlocks, List.getLast_cons] using heq⟩
  exact aux p hne
theorem edges_ne_nil_of_ne_nil {u : α} {p : G.Walk u u} (h : p ≠ .nil) : p.edges ≠ [] := by
  cases p <;> simp_all

/-- Convert a closed `H`-walk in `G` into a dynamic `H`-walk with single-edge blocks. -/
def ofClosedHWalk {u : α} (p : G.Walk u u) (hp : IsClosedHWalk G H c p) : DynamicHWalk G H c :=
  ofWalk p (edges_ne_nil_of_ne_nil hp.1) hp.2.1
theorem ofClosedHWalk_edges {u : α} (p : G.Walk u u) (hp : IsClosedHWalk G H c p) :
    (ofClosedHWalk p hp).edges = p.edges := ofWalk_edges p _ hp.2.1
theorem ofClosedHWalk_fst {u : α} (p : G.Walk u u) (hp : IsClosedHWalk G H c p) :
    (ofClosedHWalk p hp).fst = u := ofWalk_fst p _ hp.2.1
theorem ofClosedHWalk_snd {u : α} (p : G.Walk u u) (hp : IsClosedHWalk G H c p) :
    (ofClosedHWalk p hp).snd = u := ofWalk_snd p _ hp.2.1
theorem ofClosedHWalk_hadj {u : α} (p : G.Walk u u) (hp : IsClosedHWalk G H c p) :
    ∀ (h₁ : (ofClosedHWalk p hp).lastEdge ∈ E(G))
      (h₂ : (ofClosedHWalk p hp).firstEdge ∈ E(G)),
      H.Adj (c ⟨(ofClosedHWalk p hp).lastEdge, h₁⟩).1
        (c ⟨(ofClosedHWalk p hp).firstEdge, h₂⟩).1 := by
  obtain ⟨hne1, hfirst⟩ := ofWalk_firstEdge p (edges_ne_nil_of_ne_nil hp.1) hp.2.1
  obtain ⟨hne2, hlast⟩ := ofWalk_lastEdge p (edges_ne_nil_of_ne_nil hp.1) hp.2.1
  intro h₁ h₂
  rw [show (⟨(ofClosedHWalk p hp).lastEdge, h₁⟩ : E(G)) = p.edgesAttach.getLast hne2 from
      Subtype.ext hlast,
    show (⟨(ofClosedHWalk p hp).firstEdge, h₂⟩ : E(G)) = p.edgesAttach.head hne1 from
      Subtype.ext hfirst]
  exact hp.2.2 hne2
theorem ofClosedHWalk_blocks_length_one {u : α} (p : G.Walk u u) (hp : IsClosedHWalk G H c p) :
    ∀ b ∈ (ofClosedHWalk p hp).blocks, b.edges.length = 1 := ofWalk_blocks_length_one p _ hp.2.1
theorem ofClosedHWalk_isTrail_iff {u : α} (p : G.Walk u u) (hp : IsClosedHWalk G H c p) :
    (ofClosedHWalk p hp).IsTrail ↔ p.IsTrail := by
  simp [IsTrail, Walk.isTrail_def, ofClosedHWalk_edges]
theorem ofClosedHWalk_isEuler_iff {u : α} (p : G.Walk u u) (hp : IsClosedHWalk G H c p) :
    (ofClosedHWalk p hp).IsEuler ↔ p.IsEulerianTrail := by
  simp [IsEuler, Walk.isEulerianTrail_def, ofClosedHWalk_isTrail_iff, ofClosedHWalk_edges]

theorem two_le_length_edges_of_fst_eq_snd [G.Loopless] (W : DynamicHWalk G H c)
    (hfst : W.fst = W.snd) : 2 ≤ W.edges.length := by
  by_contra hlt
  have hlen1 : W.edges.length = 1 := by have := List.length_pos_of_ne_nil W.edges_ne_nil; omega
  rcases hblocks : W.blocks with _ | ⟨b, rest⟩
  · exact W.blocks_ne_nil hblocks
  · have hrest : rest = [] := by
      rcases eq_or_ne rest [] with rfl | hne; · rfl
      · rcases List.exists_cons_of_ne_nil hne with ⟨b', _, rfl⟩
        have h1 := List.length_pos_of_ne_nil b.edges_ne_nil
        have h2 := List.length_pos_of_ne_nil b'.edges_ne_nil
        have : 2 ≤ W.edges.length := by simp [edges, hblocks, List.flatMap_cons]; omega
        omega
    have hloop : b.fst = b.snd := by
      simpa [fst, snd, headBlock, lastBlock, hblocks, hrest] using hfst
    exact G.not_isLoopAt b.headEdge b.fst (hloop ▸ b.headEdge_isLink)

theorem ofClosedHWalk_isClosed [G.Loopless] {u : α} (p : G.Walk u u)
    (hp : IsClosedHWalk G H c p) : (ofClosedHWalk p hp).IsClosed :=
  ⟨two_le_length_edges_of_fst_eq_snd _ (by rw [ofClosedHWalk_fst, ofClosedHWalk_snd]),
    Or.inl ⟨by rw [ofClosedHWalk_fst, ofClosedHWalk_snd], ofClosedHWalk_hadj p hp⟩⟩

/-- Convert a valid chain of single-edge parallel blocks into a `Graph.Walk`. -/
def blocksToWalk :
    ∀ (bs : List (ParallelBlock G)) (hne : bs ≠ [])
      (_hchain : bs.IsChain fun b₁ b₂ ↦ b₁.snd = b₂.fst ∧
        ∀ (h₁ : b₁.lastEdge ∈ E(G)) (h₂ : b₂.headEdge ∈ E(G)),
          H.Adj (c ⟨b₁.lastEdge, h₁⟩).1 (c ⟨b₂.headEdge, h₂⟩).1)
      (_hlen : ∀ b ∈ bs, b.edges.length = 1), G.Walk (bs.head hne).fst (bs.getLast hne).snd
  | [], hne, _, _ => (hne rfl).elim
  | [b], _, _, _ => b.headEdge_isLink.toWalk
  | b₁ :: b₂ :: rest, _, hchain, hlen =>
    have hrel := (List.isChain_cons_cons.mp hchain).1
    let q := blocksToWalk (b₂ :: rest) (List.cons_ne_nil _ _) (List.isChain_cons.mp hchain).2
      fun b hb ↦ hlen b (.tail _ hb)
    b₁.headEdge_isLink.toWalk.append (q.copy hrel.1.symm rfl)

private theorem edges_copy {u v u' v' : α} (q : G.Walk u v) (hu : u = u') (hv : v = v') :
    (q.copy hu hv).edges = q.edges := by subst hu; subst hv; simp
private theorem edgesAttach_copy {u v u' v' : α} (q : G.Walk u v) (hu : u = u') (hv : v = v') :
    (q.copy hu hv).edgesAttach = q.edgesAttach := by subst hu; subst hv; simp
theorem list_head_eq_of_eq {X : Type*} {l₁ l₂ : List X} (h : l₁ = l₂) (h1 : l₁ ≠ []) :
    l₁.head h1 = l₂.head (h ▸ h1) := by subst h; rfl
theorem list_getLast_eq_of_eq {X : Type*} {l₁ l₂ : List X} (h : l₁ = l₂) (h1 : l₁ ≠ []) :
    l₁.getLast h1 = l₂.getLast (h ▸ h1) := by subst h; rfl

private theorem blocksToWalk_edges :
    ∀ (bs : List (ParallelBlock G)) (hne : bs ≠ [])
      (hchain : bs.IsChain fun b₁ b₂ ↦ b₁.snd = b₂.fst ∧
        ∀ (h₁ : b₁.lastEdge ∈ E(G)) (h₂ : b₂.headEdge ∈ E(G)),
          H.Adj (c ⟨b₁.lastEdge, h₁⟩).1 (c ⟨b₂.headEdge, h₂⟩).1)
      (hlen : ∀ b ∈ bs, b.edges.length = 1),
      (blocksToWalk bs hne hchain hlen).edges = bs.flatMap (·.edges)
  | [], hne, _, _ => (hne rfl).elim
  | [b], _, _, hlen => by
    obtain ⟨_, he⟩ := List.length_eq_one_iff.mp (hlen b (by simp))
    simp [blocksToWalk, ParallelBlock.headEdge, he]
  | b₁ :: b₂ :: rest, _, hchain, hlen => by
    obtain ⟨_, he⟩ := List.length_eq_one_iff.mp (hlen b₁ (by simp))
    have ih := blocksToWalk_edges (b₂ :: rest) (List.cons_ne_nil _ _)
      (List.isChain_cons.mp hchain).2 fun b hb ↦ hlen b (.tail _ hb)
    dsimp [blocksToWalk]; rw [Walk.edges_append]; erw [edges_copy, ih]
    simp [ParallelBlock.headEdge, he]

private theorem blocksToWalk_isHWalk :
    ∀ (bs : List (ParallelBlock G)) (hne : bs ≠ [])
      (hchain : bs.IsChain fun b₁ b₂ ↦ b₁.snd = b₂.fst ∧
        ∀ (h₁ : b₁.lastEdge ∈ E(G)) (h₂ : b₂.headEdge ∈ E(G)),
          H.Adj (c ⟨b₁.lastEdge, h₁⟩).1 (c ⟨b₂.headEdge, h₂⟩).1)
      (hlen : ∀ b ∈ bs, b.edges.length = 1), IsHWalk G H c (blocksToWalk bs hne hchain hlen)
  | [], hne, _, _ => (hne rfl).elim
  | [b], _, _, _ => isHWalk_toWalk _
  | b₁ :: b₂ :: rest, _, hchain, hlen => by
    have hrel := (List.isChain_cons_cons.mp hchain).1
    have htail_len : ∀ b ∈ b₂ :: rest, b.edges.length = 1 := fun b hb ↦ hlen b (.tail _ hb)
    have ih := blocksToWalk_isHWalk (b₂ :: rest) (List.cons_ne_nil _ _)
      (List.isChain_cons.mp hchain).2 htail_len
    let q := blocksToWalk (b₂ :: rest) (List.cons_ne_nil _ _)
      (List.isChain_cons.mp hchain).2 htail_len
    have hed : q.edges = (b₂ :: rest).flatMap (·.edges) :=
      blocksToWalk_edges (b₂ :: rest) (List.cons_ne_nil _ _)
        (List.isChain_cons.mp hchain).2 htail_len
    obtain ⟨_, he₂⟩ := List.length_eq_one_iff.mp (hlen b₂ (by simp))
    have hq_edges_ne : q.edges ≠ [] := by rw [hed]; simp [he₂]
    have hq_edges : q.edgesAttach ≠ [] :=
      fun h ↦ hq_edges_ne (by rw [← Walk.edgesAttach_unattach q, h]; rfl)
    have hhead : (q.edgesAttach.head hq_edges).1 = b₂.headEdge := by
      have hmap : q.edgesAttach.map Subtype.val = q.edges := Walk.edgesAttach_unattach q
      rw [← (List.head_map _ : (q.edgesAttach.map Subtype.val).head
        (by rw [hmap]; exact hq_edges_ne) = _), list_head_eq_of_eq (hmap.trans hed)]
      simp [ParallelBlock.headEdge, he₂]
    have hb₁_last : b₁.lastEdge = b₁.headEdge := by
      obtain ⟨_, he₁⟩ := List.length_eq_one_iff.mp (hlen b₁ (by simp))
      simp [ParallelBlock.headEdge, ParallelBlock.lastEdge, he₁]
    dsimp [blocksToWalk]; rw [isHWalk_append]
    refine ⟨isHWalk_toWalk _, (isHWalk_copy _ _ _).mpr ih, fun e he f hf ↦ ?_⟩
    rw [show e = ⟨b₁.headEdge, b₁.headEdge_mem⟩ by
        simpa [b₁.headEdge_isLink.toWalk_eq_cons] using he.symm,
      show f = q.edgesAttach.head hq_edges by
        erw [edgesAttach_copy (blocksToWalk (b₂ :: rest) _ _ htail_len)] at hf
        change f ∈ q.edgesAttach.head? at hf
        rw [List.head?_eq_some_head hq_edges, Option.mem_some_iff] at hf; exact hf.symm,
      show q.edgesAttach.head hq_edges = ⟨b₂.headEdge, b₂.headEdge_mem⟩ from Subtype.ext hhead]
    simpa [hb₁_last] using hrel.2 b₁.lastEdge_mem b₂.headEdge_mem

/-- Convert a dynamic `H`-walk with single-edge blocks into a `Graph.Walk`. -/
def toWalk (W : DynamicHWalk G H c) (hlen : ∀ b ∈ W.blocks, b.edges.length = 1) :
    G.Walk W.fst W.snd := blocksToWalk W.blocks W.blocks_ne_nil W.chain_adj hlen
theorem toWalk_edges (W : DynamicHWalk G H c) (hlen : ∀ b ∈ W.blocks, b.edges.length = 1) :
    (W.toWalk hlen).edges = W.edges := blocksToWalk_edges W.blocks W.blocks_ne_nil W.chain_adj hlen
theorem toWalk_isHWalk (W : DynamicHWalk G H c) (hlen : ∀ b ∈ W.blocks, b.edges.length = 1) :
    IsHWalk G H c (W.toWalk hlen) := blocksToWalk_isHWalk W.blocks W.blocks_ne_nil W.chain_adj hlen

/-- Convert a condition-(a) closed dynamic `H`-walk with single-edge blocks into a closed
`H`-walk in `G`. -/
def toClosedHWalk (W : DynamicHWalk G H c) (hlen : ∀ b ∈ W.blocks, b.edges.length = 1)
    (hfst : W.fst = W.snd) : G.Walk W.fst W.fst := (W.toWalk hlen).copy rfl hfst.symm
theorem toClosedHWalk_edges (W : DynamicHWalk G H c)
    (hlen : ∀ b ∈ W.blocks, b.edges.length = 1) (hfst : W.fst = W.snd) :
    (W.toClosedHWalk hlen hfst).edges = W.edges := by simp [toClosedHWalk, toWalk_edges]

theorem toClosedHWalk_isClosedHWalk (W : DynamicHWalk G H c)
    (hlen : ∀ b ∈ W.blocks, b.edges.length = 1) (hfst : W.fst = W.snd)
    (hadj : ∀ (h₁ : W.lastEdge ∈ E(G)) (h₂ : W.firstEdge ∈ E(G)),
      H.Adj (c ⟨W.lastEdge, h₁⟩).1 (c ⟨W.firstEdge, h₂⟩).1) :
    IsClosedHWalk G H c (W.toClosedHWalk hlen hfst) := by
  have hne : W.toClosedHWalk hlen hfst ≠ .nil := fun h ↦ W.edges_ne_nil
    (by have he := congrArg Walk.edges h; rwa [toClosedHWalk_edges, Walk.edges_nil] at he)
  refine ⟨hne, (isHWalk_copy _ _ _).mpr (W.toWalk_isHWalk hlen), fun hne' ↦ ?_⟩
  have hmap : (W.toClosedHWalk hlen hfst).edgesAttach.map Subtype.val = W.edges := by
    rw [← toClosedHWalk_edges W hlen hfst]; exact Walk.edgesAttach_unattach _
  rw [show (W.toClosedHWalk hlen hfst).edgesAttach.getLast hne' = ⟨W.lastEdge, W.lastEdge_mem⟩ from
      Subtype.ext <| by rw [← (List.getLast_map _ : ((W.toClosedHWalk hlen hfst).edgesAttach.map
        Subtype.val).getLast (by rw [hmap]; exact W.edges_ne_nil) = _),
        list_getLast_eq_of_eq hmap]; exact W.lastEdge_eq_getLast_edges.symm,
    show (W.toClosedHWalk hlen hfst).edgesAttach.head hne' = ⟨W.firstEdge, W.firstEdge_mem⟩ from
      Subtype.ext <| by rw [← (List.head_map _ : ((W.toClosedHWalk hlen hfst).edgesAttach.map
        Subtype.val).head (by rw [hmap]; exact W.edges_ne_nil) = _),
        list_head_eq_of_eq hmap]; exact W.firstEdge_eq_head_edges.symm]
  exact hadj W.lastEdge_mem W.firstEdge_mem

theorem toClosedHWalk_isTrail_iff (W : DynamicHWalk G H c)
    (hlen : ∀ b ∈ W.blocks, b.edges.length = 1) (hfst : W.fst = W.snd) :
    (W.toClosedHWalk hlen hfst).IsTrail ↔ W.IsTrail := by
  simp [Walk.isTrail_def, IsTrail, toClosedHWalk_edges]
theorem toClosedHWalk_isEulerianTrail_iff (W : DynamicHWalk G H c)
    (hlen : ∀ b ∈ W.blocks, b.edges.length = 1) (hfst : W.fst = W.snd) :
    (W.toClosedHWalk hlen hfst).IsEulerianTrail ↔ W.IsEuler := by
  simp [Walk.isEulerianTrail_def, IsEuler, toClosedHWalk_isTrail_iff, toClosedHWalk_edges]

/-- In a loopless graph, existence of a closed `H`-trail corresponds 1-to-1 with existence of a
condition-(a) closed dynamic `H`-trail with single-edge blocks. -/
theorem exists_isClosedHTrail_iff [G.Loopless] :
    (∃ u ∈ V(G), ∃ p : G.Walk u u, IsClosedHTrail G H c p) ↔
      ∃ W : DynamicHWalk G H c, W.IsTrail ∧ W.IsClosed ∧ W.fst = W.snd ∧
        (∀ (h₁ : W.lastEdge ∈ E(G)) (h₂ : W.firstEdge ∈ E(G)),
          H.Adj (c ⟨W.lastEdge, h₁⟩).1 (c ⟨W.firstEdge, h₂⟩).1) ∧
        ∀ b ∈ W.blocks, b.edges.length = 1 :=
  ⟨fun ⟨_, _, p, htr, hcl⟩ ↦ ⟨ofClosedHWalk p hcl, (ofClosedHWalk_isTrail_iff p hcl).mpr htr,
    ofClosedHWalk_isClosed p hcl, by rw [ofClosedHWalk_fst, ofClosedHWalk_snd],
    ofClosedHWalk_hadj p hcl, ofClosedHWalk_blocks_length_one p hcl⟩,
   fun ⟨W, htr, _, hfst, hadj, hlen⟩ ↦ ⟨W.fst, W.headBlock.fst_mem, W.toClosedHWalk hlen hfst,
    (W.toClosedHWalk_isTrail_iff hlen hfst).mpr htr, W.toClosedHWalk_isClosedHWalk hlen hfst hadj⟩⟩

/-- In a loopless graph, existence of a closed Euler `H`-trail corresponds 1-to-1 with existence
of a condition-(a) closed Euler dynamic `H`-trail with single-edge blocks. -/
theorem exists_isClosedEulerHTrail_iff [G.Loopless] :
    (∃ u ∈ V(G), ∃ p : G.Walk u u, IsClosedEulerHTrail G H c p) ↔
      ∃ W : DynamicHWalk G H c, W.IsEuler ∧ W.IsClosed ∧ W.fst = W.snd ∧
        (∀ (h₁ : W.lastEdge ∈ E(G)) (h₂ : W.firstEdge ∈ E(G)),
          H.Adj (c ⟨W.lastEdge, h₁⟩).1 (c ⟨W.firstEdge, h₂⟩).1) ∧
        ∀ b ∈ W.blocks, b.edges.length = 1 :=
  ⟨fun ⟨_, _, p, heu, hcl⟩ ↦ ⟨ofClosedHWalk p hcl, (ofClosedHWalk_isEuler_iff p hcl).mpr heu,
    ofClosedHWalk_isClosed p hcl, by rw [ofClosedHWalk_fst, ofClosedHWalk_snd],
    ofClosedHWalk_hadj p hcl, ofClosedHWalk_blocks_length_one p hcl⟩,
   fun ⟨W, heu, _, hfst, hadj, hlen⟩ ↦ ⟨W.fst, W.headBlock.fst_mem, W.toClosedHWalk hlen hfst,
    (W.toClosedHWalk_isEulerianTrail_iff hlen hfst).mpr heu,
    W.toClosedHWalk_isClosedHWalk hlen hfst hadj⟩⟩

end WalkConversion
end DynamicHWalk
end DynamicHWalks

end Papers.arxiv_2207_03623
