module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Domagoj Vrgoč, "Evaluating regular path
   queries under the all-shortest paths semantics", arXiv:2204.11137,
   https://arxiv.org/abs/2204.11137. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Automata.NA.Basic
public import Cslib.Foundations.Semantics.LTS.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Computability.DFA
public import Mathlib.Computability.NFA
public import Mathlib.Computability.RegularExpressions
public import Mathlib.Data.Fintype.Card

import Cslib.Computability.Automata.DA.Basic
import Cslib.Computability.Languages.RegularLanguage
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Evaluating RPQs under All-Shortest Paths Semantics

Formalizes the foundational objects from Domagoj Vrgoč,
*"Evaluating regular path queries under the all-shortest paths semantics"* (`arXiv:2204.11137`,
`main.tex`, Sections 2–4):

- Directed graphs (`AdjGraph`, bridging to `Digraph`) and directed paths (`GPath`), reachability,
  shortest distances (`HasShortestGDist`), and shortest paths (`IsShortestGPath`).
- Edge-labelled graphs / graph databases (`GraphDB`, bridging to `Cslib.LTS`) and labelled paths
  (`LPath`, `LPathSeq`), path labels `λ(π)` (`LPath.label`), and shortest labelled paths.
- Regular path queries `q = (v, regex, ?x)` (`RPQ`, using `RegularExpression`) and their semantics
  `⟦q⟧_G` (`rpqEval`).
- Finite ε-free nondeterministic automata (`FinNFA`, bridging to `NFA` and
  `Cslib.Automata.NA.FinAcc`), unambiguity (`FinNFA.IsUnambiguous`), determinism, single accepting
  state, and conversion from `RegularExpression` to a finite deterministic `FinNFA`.
- The edge-labelled product graph `G_×` (`productGraph`), its edge-count bounds, and the
  path–run equivalence (`productPathEquiv`) underlying Algorithms 3–5 and Theorems 4–5.
-/

public section

namespace Papers.arxiv_2204_11137

open Cslib

/-! ## 1. Unlabelled Directed Graphs and Paths (§2 `main.tex:135`, §3 `main.tex:190-199`) -/

/-- A finite adjacency-list representation of a directed graph `G = (V, E)` with `E ⊆ V × V`.
Each vertex `u` has a duplicate-free list `adj u` of out-neighbours. -/
@[ext]
structure AdjGraph (V : Type*) where
  /-- Outgoing adjacency list of each vertex. -/
  adj : V → List V
  /-- Each adjacency list contains no duplicate out-neighbours. -/
  nodup : ∀ u, (adj u).Nodup

namespace AdjGraph

variable {V : Type*}

/-- The underlying `Mathlib` `Digraph V` induced by an adjacency-list graph `G`. -/
def toDigraph (G : AdjGraph V) : Digraph V where
  Adj u w := w ∈ G.adj u

@[simp]
theorem toDigraph_adj (G : AdjGraph V) (u w : V) :
    G.toDigraph.Adj u w ↔ w ∈ G.adj u := by
  rfl

/-- Total number of directed edges `|E| = ∑ u, (adj u).length`. -/
def edgeCount [Fintype V] (G : AdjGraph V) : ℕ :=
  ∑ u : V, (G.adj u).length

theorem edgeCount_eq_sum [Fintype V] (G : AdjGraph V) :
    G.edgeCount = ∑ u : V, (G.adj u).length := by
  rfl

end AdjGraph

/-- A directed path (walk) `n₁ … nₖ` in a digraph `G`, where consecutive vertices are joined
by directed edges in `G`. -/
inductive GPath {V : Type*} (G : Digraph V) : V → V → Type _
  | nil (u : V) : GPath G u u
  | cons {u w z : V} (h : G.Adj u w) (p : GPath G w z) : GPath G u z

namespace GPath

variable {V : Type*} {G : Digraph V}

/-- Edge length of a directed path (`0` for a single-node path). -/
def length : ∀ {u w : V}, GPath G u w → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons _ p => p.length + 1

@[simp]
theorem length_nil (u : V) : (GPath.nil (G := G) u).length = 0 := by
  rfl

@[simp]
theorem length_cons {u w z : V} (h : G.Adj u w) (p : GPath G w z) :
    (GPath.cons h p).length = p.length + 1 := by
  rfl

/-- Sequence of vertices visited by a directed path `n₁ … nₖ`. -/
def nodes : ∀ {u w : V}, GPath G u w → List V
  | _, _, .nil u => [u]
  | _, _, .cons (u := u) _ p => u :: p.nodes

@[simp]
theorem nodes_nil (u : V) : (GPath.nil (G := G) u).nodes = [u] := by
  rfl

@[simp]
theorem nodes_cons {u w z : V} (h : G.Adj u w) (p : GPath G w z) :
    (GPath.cons h p).nodes = u :: p.nodes := by
  rfl

theorem nodes_length {u w : V} (p : GPath G u w) : p.nodes.length = p.length + 1 := by
  induction p with
  | nil u => rfl
  | cons _ p ih => simp [nodes, length, ih]

theorem nodes_head {u w : V} (p : GPath G u w) : p.nodes.head? = some u := by
  cases p <;> rfl

theorem nodes_getLast {u w : V} (p : GPath G u w) : p.nodes.getLast? = some w := by
  induction p with
  | nil u => rfl
  | cons _ p ih =>
    cases p with
    | nil _ => rfl
    | cons _ _ =>
      simpa [nodes] using ih

/-- A directed path in a digraph `G` is uniquely determined by its vertex list. -/
theorem nodes_injective {u w : V} :
    Function.Injective (GPath.nodes (G := G) (u := u) (w := w)) := by
  intro p₁ p₂ h
  induction p₁ with
  | nil u =>
    cases p₂ with
    | nil _ => rfl
    | cons _ q =>
      simp only [nodes, List.cons.injEq] at h
      have hlen := congrArg List.length h.2
      simp [nodes_length] at hlen
  | cons h₁ p₁ ih =>
    cases p₂ with
    | nil _ =>
      simp only [nodes, List.cons.injEq] at h
      have hlen := congrArg List.length h.2
      simp [nodes_length] at hlen
    | cons h₂ p₂ =>
      simp only [nodes, List.cons.injEq] at h
      have hhead : p₁.nodes.head? = p₂.nodes.head? := congrArg List.head? h.2
      rw [nodes_head, nodes_head, Option.some.injEq] at hhead
      subst hhead
      congr 1
      exact ih h.2

/-- Concatenation of two directed paths. -/
def append : ∀ {u w z : V}, GPath G u w → GPath G w z → GPath G u z
  | _, _, _, .nil _, q => q
  | _, _, _, .cons h p, q => .cons h (p.append q)

@[simp]
theorem length_append {u w z : V} (p : GPath G u w) (q : GPath G w z) :
    (p.append q).length = p.length + q.length := by
  induction p with
  | nil _ => simp [append]
  | cons _ _ ih => simp [append, ih]; omega

/-- Appending a single directed edge `(w, z)` to the end of a path `u ↝ w`. -/
def snoc {u w z : V} (p : GPath G u w) (h : G.Adj w z) : GPath G u z :=
  p.append (.cons h (.nil z))

@[simp]
theorem length_snoc {u w z : V} (p : GPath G u w) (h : G.Adj w z) :
    (p.snoc h).length = p.length + 1 := by
  simp [snoc]

theorem nodes_snoc {u w z : V} (p : GPath G u w) (h : G.Adj w z) :
    (p.snoc h).nodes = p.nodes ++ [z] := by
  induction p with
  | nil _ => rfl
  | cons h₁ p ih =>
    simp only [snoc, append, nodes] at ih ⊢
    simpa [List.cons_append] using ih h

/-- Any directed path of positive length decomposes uniquely into a prefix path plus a last edge. -/
theorem exists_snoc_of_length_pos {u z : V} (p : GPath G u z) (hpos : 0 < p.length) :
    ∃ (w : V) (p' : GPath G u w) (h : G.Adj w z), p = p'.snoc h := by
  induction p with
  | nil _ => simp at hpos
  | cons h₁ q ih =>
    cases q with
    | nil w => exact ⟨_, .nil _, h₁, rfl⟩
    | cons h₂ r =>
      obtain ⟨w, p', hlast, hq⟩ := ih (by simp)
      refine ⟨w, .cons h₁ p', hlast, ?_⟩
      simpa [snoc, append] using congrArg (GPath.cons h₁) hq

end GPath

/-- Reachability from `u` to `w` in a digraph `G`. -/
def GReachable {V : Type*} (G : Digraph V) (u w : V) : Prop :=
  Nonempty (GPath G u w)

theorem gReachable_iff {V : Type*} {G : Digraph V} {u w : V} :
    GReachable G u w ↔ Nonempty (GPath G u w) := by
  rfl

/-- `d` is the exact shortest-path distance from `u` to `w` in `G`. -/
def HasShortestGDist {V : Type*} (G : Digraph V) (u w : V) (d : ℕ) : Prop :=
  (∃ p : GPath G u w, p.length = d) ∧ ∀ p : GPath G u w, d ≤ p.length

theorem hasShortestGDist_iff {V : Type*} {G : Digraph V} {u w : V} {d : ℕ} :
    HasShortestGDist G u w d ↔
      (∃ p : GPath G u w, p.length = d) ∧ ∀ p : GPath G u w, d ≤ p.length := by
  rfl

theorem HasShortestGDist.exists_path {V : Type*} {G : Digraph V} {u w : V} {d : ℕ}
    (h : HasShortestGDist G u w d) : ∃ p : GPath G u w, p.length = d :=
  h.1

theorem HasShortestGDist.le_length {V : Type*} {G : Digraph V} {u w : V} {d : ℕ}
    (h : HasShortestGDist G u w d) (p : GPath G u w) : d ≤ p.length :=
  h.2 p

/-- `p` is a shortest directed path from `u` to `w` in `G`. -/
def IsShortestGPath {V : Type*} (G : Digraph V) {u w : V} (p : GPath G u w) : Prop :=
  ∀ q : GPath G u w, p.length ≤ q.length

theorem isShortestGPath_iff {V : Type*} {G : Digraph V} {u w : V} {p : GPath G u w} :
    IsShortestGPath G p ↔ ∀ q : GPath G u w, p.length ≤ q.length := by
  rfl

theorem hasShortestGDist_unique {V : Type*} {G : Digraph V} {u w : V} {d₁ d₂ : ℕ}
    (h₁ : HasShortestGDist G u w d₁) (h₂ : HasShortestGDist G u w d₂) : d₁ = d₂ := by
  obtain ⟨⟨p₁, hp₁⟩, hle₁⟩ := h₁
  obtain ⟨⟨p₂, hp₂⟩, hle₂⟩ := h₂
  have h12 : d₁ ≤ d₂ := hp₂ ▸ hle₁ p₂
  have h21 : d₂ ≤ d₁ := hp₁ ▸ hle₂ p₁
  omega

theorem hasShortestGDist_self {V : Type*} (G : Digraph V) (v : V) :
    HasShortestGDist G v v 0 :=
  ⟨⟨.nil v, rfl⟩, fun _ ↦ Nat.zero_le _⟩

theorem hasShortestGDist_zero_iff {V : Type*} {G : Digraph V} {v w : V} :
    HasShortestGDist G v w 0 ↔ w = v := by
  constructor
  · rintro ⟨⟨p, hp⟩, _⟩
    cases p with
    | nil _ => rfl
    | cons _ _ => simp at hp
  · rintro rfl
    exact hasShortestGDist_self G w

theorem exists_hasShortestGDist_of_reachable {V : Type*} {G : Digraph V} {u w : V}
    (h : GReachable G u w) : ∃ d, HasShortestGDist G u w d := by
  classical
  have hex : ∃ d, ∃ p : GPath G u w, p.length = d :=
    let ⟨p⟩ := h
    ⟨p.length, p, rfl⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, fun p ↦ ?_⟩
  exact Nat.find_min' hex ⟨p, rfl⟩

theorem hasShortestGDist_of_isShortestGPath {V : Type*} {G : Digraph V} {u w : V}
    {p : GPath G u w} (hp : IsShortestGPath G p) : HasShortestGDist G u w p.length :=
  ⟨⟨p, rfl⟩, hp⟩

theorem isShortestGPath_iff_hasShortestGDist {V : Type*} {G : Digraph V} {u w : V}
    {p : GPath G u w} : IsShortestGPath G p ↔ HasShortestGDist G u w p.length :=
  ⟨hasShortestGDist_of_isShortestGPath, fun h ↦ h.2⟩

theorem hasShortestGDist_le_add_one_of_adj {V : Type*} {G : Digraph V} {v u w : V} {du dw : ℕ}
    (hu : HasShortestGDist G v u du) (hw : HasShortestGDist G v w dw) (h : G.Adj u w) :
    dw ≤ du + 1 := by
  obtain ⟨p, rfl⟩ := hu.1
  simpa using hw.2 (p.snoc h)

theorem isShortestGPath_snoc_of_dist {V : Type*} {G : Digraph V} {v u w : V} {d : ℕ}
    {p : GPath G v u} (hp : p.length = d) (hw : HasShortestGDist G v w (d + 1))
    (h : G.Adj u w) : IsShortestGPath G (p.snoc h) := by
  intro q
  simpa [hp] using hw.2 q

theorem hasShortestGDist_pred_of_snoc {V : Type*} {G : Digraph V} {v u w : V} {d : ℕ}
    {p : GPath G v u} (h : G.Adj u w) (hshort : IsShortestGPath G (p.snoc h))
    (hlen : p.length = d) : HasShortestGDist G v u d := by
  refine ⟨⟨p, hlen⟩, fun q ↦ ?_⟩
  have hle := hshort (q.snoc h)
  simp only [GPath.length_snoc, hlen] at hle
  omega

/-- A vertex list `l` represents a shortest directed path starting from `v` in `G`. -/
def IsShortestGPathNodes {V : Type*} (G : Digraph V) (v : V) (l : List V) : Prop :=
  ∃ (w : V) (p : GPath G v w), IsShortestGPath G p ∧ p.nodes = l

theorem isShortestGPathNodes_iff {V : Type*} {G : Digraph V} {v : V} {l : List V} :
    IsShortestGPathNodes G v l ↔
      ∃ (w : V) (p : GPath G v w), IsShortestGPath G p ∧ p.nodes = l := by
  rfl

/-- Output size `|O|` of a list of vertex-sequence paths: sum of vertex counts. -/
def gPathOutputSize {V : Type*} (paths : List (List V)) : ℕ :=
  (paths.map List.length).sum

theorem gPathOutputSize_eq_sum {V : Type*} (paths : List (List V)) :
    gPathOutputSize paths = (paths.map List.length).sum := by
  rfl

/-! ## 2. Edge-Labelled Graphs (Graph Databases) and Labelled Paths (§2 `main.tex:139-147`) -/

/-- A finite adjacency-list representation of an edge-labelled graph (graph database)
`G = (V, E)` over alphabet `α` with `E ⊆ V × α × V` (`main.tex:139-145`). -/
@[ext]
structure GraphDB (V : Type*) (α : Type*) where
  /-- Outgoing labelled edges `(a, w)` from each vertex `u`. -/
  adj : V → List (α × V)
  /-- No duplicate `(label, target)` entries in any vertex's outgoing edge list. -/
  nodup : ∀ u, (adj u).Nodup

namespace GraphDB

variable {V α : Type*}

/-- The underlying `Cslib.LTS V α` induced by a graph database `G`. -/
def toLTS (G : GraphDB V α) : LTS V α where
  Tr u a w := (a, w) ∈ G.adj u

@[simp]
theorem toLTS_tr (G : GraphDB V α) (u : V) (a : α) (w : V) :
    G.toLTS.Tr u a w ↔ (a, w) ∈ G.adj u := by
  rfl

/-- Total number of labelled edges `|E| = ∑ u, (adj u).length`. -/
def edgeCount [Fintype V] (G : GraphDB V α) : ℕ :=
  ∑ u : V, (G.adj u).length

theorem edgeCount_eq_sum [Fintype V] (G : GraphDB V α) :
    G.edgeCount = ∑ u : V, (G.adj u).length := by
  rfl

end GraphDB

/-- A labelled path `π = n₁ a₁ n₂ a₂ … aₖ nₖ₊₁` in an edge-labelled graph (`Cslib.LTS V α`). -/
inductive LPath {V α : Type*} (G : LTS V α) : V → V → Type _
  | nil (u : V) : LPath G u u
  | cons {u w z : V} (a : α) (h : G.Tr u a w) (p : LPath G w z) : LPath G u z

/-- Flat external representation of a labelled path `n₁ a₁ n₂ … aₖ nₖ₊₁` as its starting node
`n₁` together with the sequence of `(aᵢ, nᵢ₊₁)` steps. -/
@[ext]
structure LPathSeq (V : Type*) (α : Type*) where
  /-- Starting node `n₁`. -/
  start : V
  /-- Sequence of `(aᵢ, nᵢ₊₁)` labelled steps. -/
  steps : List (α × V)
deriving DecidableEq

namespace LPathSeq

variable {V α : Type*}

/-- Edge length `k` of a labelled path sequence. -/
def length (s : LPathSeq V α) : ℕ :=
  s.steps.length

/-- Output size (number of nodes `k + 1`) of a labelled path sequence. -/
def outputSize (s : LPathSeq V α) : ℕ :=
  s.steps.length + 1

/-- Label word `λ(π) = a₁ ⋯ aₖ` of a labelled path sequence. -/
def label (s : LPathSeq V α) : List α :=
  s.steps.map Prod.fst

/-- Ending node `nₖ₊₁` of a labelled path sequence. -/
def target (s : LPathSeq V α) : V :=
  (s.steps.getLast?.map Prod.snd).getD s.start

/-- Prepending a step `u —a→ s.start` onto a labelled path sequence. -/
def cons (u : V) (a : α) (s : LPathSeq V α) : LPathSeq V α :=
  ⟨u, (a, s.start) :: s.steps⟩

@[simp]
theorem cons_start (u : V) (a : α) (s : LPathSeq V α) : (s.cons u a).start = u := by
  rfl

@[simp]
theorem cons_steps (u : V) (a : α) (s : LPathSeq V α) :
    (s.cons u a).steps = (a, s.start) :: s.steps := by
  rfl

@[simp]
theorem length_cons (u : V) (a : α) (s : LPathSeq V α) :
    (s.cons u a).length = s.length + 1 := by
  rfl

@[simp]
theorem label_cons (u : V) (a : α) (s : LPathSeq V α) :
    (s.cons u a).label = a :: s.label := by
  rfl

theorem outputSize_eq (s : LPathSeq V α) : s.outputSize = s.length + 1 := by
  rfl

@[simp]
theorem length_mk (u : V) (steps : List (α × V)) :
    (⟨u, steps⟩ : LPathSeq V α).length = steps.length := by
  rfl

@[simp]
theorem outputSize_mk (u : V) (steps : List (α × V)) :
    (⟨u, steps⟩ : LPathSeq V α).outputSize = steps.length + 1 := by
  rfl

@[simp]
theorem label_mk (u : V) (steps : List (α × V)) :
    (⟨u, steps⟩ : LPathSeq V α).label = steps.map Prod.fst := by
  rfl

@[simp]
theorem target_mk (u : V) (steps : List (α × V)) :
    (⟨u, steps⟩ : LPathSeq V α).target = (steps.getLast?.map Prod.snd).getD u := by
  rfl

/-- Total output size `|O|` of a list of labelled path sequences. -/
def totalOutputSize (paths : List (LPathSeq V α)) : ℕ :=
  (paths.map LPathSeq.outputSize).sum

theorem totalOutputSize_eq_sum (paths : List (LPathSeq V α)) :
    totalOutputSize paths = (paths.map LPathSeq.outputSize).sum := by
  rfl

end LPathSeq

namespace LPath

variable {V α : Type*} {G : LTS V α}

/-- Edge length `k` of a labelled path. -/
def length : ∀ {u w : V}, LPath G u w → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons _ _ p => p.length + 1

@[simp]
theorem length_nil (u : V) : (LPath.nil (G := G) u).length = 0 := by
  rfl

@[simp]
theorem length_cons {u w z : V} (a : α) (h : G.Tr u a w) (p : LPath G w z) :
    (LPath.cons a h p).length = p.length + 1 := by
  rfl

/-- The label word `λ(π) = a₁ ⋯ aₖ` of a labelled path (`main.tex:147`). -/
@[expose]
def label {u w : V} : LPath G u w → List α
  | .nil _ => []
  | .cons a _ p => a :: p.label

@[simp]
theorem label_nil (u : V) : (LPath.nil (G := G) u).label = [] := by
  rfl

@[simp]
theorem label_cons {u w z : V} (a : α) (h : G.Tr u a w) (p : LPath G w z) :
    (LPath.cons a h p).label = a :: p.label := by
  rfl

theorem label_length {u w : V} (p : LPath G u w) : p.label.length = p.length := by
  induction p with
  | nil _ => rfl
  | cons _ _ _ ih => simp [label, length, ih]

/-- Flat sequence representation `n₁ a₁ n₂ … aₖ nₖ₊₁` of a labelled path. -/
def toSeq : ∀ {u w : V}, LPath G u w → LPathSeq V α
  | _, _, .nil u => ⟨u, []⟩
  | _, _, .cons (u := u) a _ p => p.toSeq.cons u a

@[simp]
theorem toSeq_nil (u : V) : (LPath.nil (G := G) u).toSeq = ⟨u, []⟩ := by
  rfl

@[simp]
theorem toSeq_cons {u w z : V} (a : α) (h : G.Tr u a w) (p : LPath G w z) :
    (LPath.cons a h p).toSeq = p.toSeq.cons u a := by
  rfl

@[simp]
theorem toSeq_start {u w : V} (p : LPath G u w) : p.toSeq.start = u := by
  cases p <;> rfl

@[simp]
theorem toSeq_length {u w : V} (p : LPath G u w) : p.toSeq.length = p.length := by
  induction p with
  | nil _ => rfl
  | cons _ _ _ ih => simp [toSeq, ih]

@[simp]
theorem toSeq_label {u w : V} (p : LPath G u w) : p.toSeq.label = p.label := by
  induction p with
  | nil _ => rfl
  | cons _ _ _ ih => simp [toSeq, ih]

theorem toSeq_target {u w : V} (p : LPath G u w) : p.toSeq.target = w := by
  induction p with
  | nil _ => rfl
  | cons a h q ih =>
    cases q with
    | nil _ => rfl
    | @cons _ w₂ _ b h₂ r =>
      have hne : ((b, w₂) :: r.toSeq.steps) ≠ [] := List.cons_ne_nil _ _
      simp only [toSeq, LPathSeq.cons, LPathSeq.target, List.getLast?_cons_cons, toSeq_start]
        at ih ⊢
      cases hlast : ((b, w₂) :: r.toSeq.steps).getLast? with
      | none => exact absurd (List.getLast?_eq_none_iff.mp hlast) hne
      | some e =>
        rw [hlast] at ih
        simpa using ih

/-- A labelled path is uniquely determined by its flat sequence `n₁ a₁ n₂ … aₖ nₖ₊₁`. -/
theorem toSeq_injective {u w : V} :
    Function.Injective (LPath.toSeq (G := G) (u := u) (w := w)) := by
  intro p₁ p₂ h
  induction p₁ with
  | nil u =>
    cases p₂ with
    | nil _ => rfl
    | cons _ _ _ => simp [toSeq, LPathSeq.cons] at h
  | cons a₁ h₁ p₁ ih =>
    cases p₂ with
    | nil _ => simp [toSeq, LPathSeq.cons] at h
    | cons a₂ h₂ p₂ =>
      simp only [toSeq, LPathSeq.cons, LPathSeq.mk.injEq, List.cons.injEq, Prod.mk.injEq] at h
      obtain ⟨_, ⟨ha, hmid⟩, hsteps⟩ := h
      rw [toSeq_start, toSeq_start] at hmid
      subst ha hmid
      congr 1
      apply ih
      exact LPathSeq.ext (by simp) hsteps

/-- Concatenation of two labelled paths. -/
def append : ∀ {u w z : V}, LPath G u w → LPath G w z → LPath G u z
  | _, _, _, .nil _, q => q
  | _, _, _, .cons a h p, q => .cons a h (p.append q)

@[simp]
theorem length_append {u w z : V} (p : LPath G u w) (q : LPath G w z) :
    (p.append q).length = p.length + q.length := by
  induction p with
  | nil _ => simp [append]
  | cons _ _ _ ih => simp [append, ih]; omega

@[simp]
theorem label_append {u w z : V} (p : LPath G u w) (q : LPath G w z) :
    (p.append q).label = p.label ++ q.label := by
  induction p with
  | nil _ => rfl
  | cons _ _ _ ih => simp [append, ih]

/-- Appending a single labelled edge `(w, a, z)` to the end of a path `u ↝ w`. -/
def snoc {u w z : V} (p : LPath G u w) (a : α) (h : G.Tr w a z) : LPath G u z :=
  p.append (.cons a h (.nil z))

@[simp]
theorem length_snoc {u w z : V} (p : LPath G u w) (a : α) (h : G.Tr w a z) :
    (p.snoc a h).length = p.length + 1 := by
  simp [snoc]

@[simp]
theorem label_snoc {u w z : V} (p : LPath G u w) (a : α) (h : G.Tr w a z) :
    (p.snoc a h).label = p.label ++ [a] := by
  simp [snoc]

theorem toSeq_snoc {u w z : V} (p : LPath G u w) (a : α) (h : G.Tr w a z) :
    (p.snoc a h).toSeq = ⟨u, p.toSeq.steps ++ [(a, z)]⟩ := by
  induction p with
  | nil _ => rfl
  | cons b h₁ q ih =>
    have hsteps := congrArg LPathSeq.steps (ih h)
    simp only [snoc, append, toSeq, LPathSeq.cons] at hsteps ⊢
    exact LPathSeq.ext rfl (by simp [hsteps])

/-- Any labelled path of positive length decomposes into a prefix path plus a last labelled edge. -/
theorem exists_snoc_of_length_pos {u z : V} (p : LPath G u z) (hpos : 0 < p.length) :
    ∃ (w : V) (p' : LPath G u w) (a : α) (h : G.Tr w a z), p = p'.snoc a h := by
  induction p with
  | nil _ => simp at hpos
  | cons b h₁ q ih =>
    cases q with
    | nil w => exact ⟨_, .nil _, b, h₁, rfl⟩
    | cons c h₂ r =>
      obtain ⟨w, p', a, hlast, hq⟩ := ih (by simp)
      refine ⟨w, .cons b h₁ p', a, hlast, ?_⟩
      simpa [snoc, append] using congrArg (LPath.cons b h₁) hq

/-- Existence of a labelled path with label `word` coincides with `Cslib.LTS.MTr`. -/
theorem exists_label_iff_mtr {u w : V} {word : List α} :
    (∃ p : LPath G u w, p.label = word) ↔ G.MTr u word w := by
  constructor
  · rintro ⟨p, rfl⟩
    induction p with
    | nil _ => exact .refl
    | cons _ h _ ih => exact .stepL h ih
  · intro h
    induction h with
    | refl => exact ⟨.nil _, rfl⟩
    | stepL htr _ ih =>
      obtain ⟨p, rfl⟩ := ih
      exact ⟨.cons _ htr p, rfl⟩

end LPath

/-- Reachability from `u` to `w` in an edge-labelled graph `G`. -/
def LReachable {V α : Type*} (G : LTS V α) (u w : V) : Prop :=
  Nonempty (LPath G u w)

theorem lReachable_iff {V α : Type*} {G : LTS V α} {u w : V} :
    LReachable G u w ↔ Nonempty (LPath G u w) := by
  rfl

/-- `d` is the exact shortest labelled-path distance from `u` to `w` in `G`. -/
def HasShortestLDist {V α : Type*} (G : LTS V α) (u w : V) (d : ℕ) : Prop :=
  (∃ p : LPath G u w, p.length = d) ∧ ∀ p : LPath G u w, d ≤ p.length

theorem hasShortestLDist_iff {V α : Type*} {G : LTS V α} {u w : V} {d : ℕ} :
    HasShortestLDist G u w d ↔
      (∃ p : LPath G u w, p.length = d) ∧ ∀ p : LPath G u w, d ≤ p.length := by
  rfl

theorem HasShortestLDist.exists_path {V α : Type*} {G : LTS V α} {u w : V} {d : ℕ}
    (h : HasShortestLDist G u w d) : ∃ p : LPath G u w, p.length = d :=
  h.1

theorem HasShortestLDist.le_length {V α : Type*} {G : LTS V α} {u w : V} {d : ℕ}
    (h : HasShortestLDist G u w d) (p : LPath G u w) : d ≤ p.length :=
  h.2 p

/-- `p` is a shortest labelled path from `u` to `w` in `G`. -/
def IsShortestLPath {V α : Type*} (G : LTS V α) {u w : V} (p : LPath G u w) : Prop :=
  ∀ q : LPath G u w, p.length ≤ q.length

theorem isShortestLPath_iff {V α : Type*} {G : LTS V α} {u w : V} {p : LPath G u w} :
    IsShortestLPath G p ↔ ∀ q : LPath G u w, p.length ≤ q.length := by
  rfl

theorem hasShortestLDist_unique {V α : Type*} {G : LTS V α} {u w : V} {d₁ d₂ : ℕ}
    (h₁ : HasShortestLDist G u w d₁) (h₂ : HasShortestLDist G u w d₂) : d₁ = d₂ := by
  obtain ⟨⟨p₁, hp₁⟩, hle₁⟩ := h₁
  obtain ⟨⟨p₂, hp₂⟩, hle₂⟩ := h₂
  have h12 : d₁ ≤ d₂ := hp₂ ▸ hle₁ p₂
  have h21 : d₂ ≤ d₁ := hp₁ ▸ hle₂ p₁
  omega

theorem hasShortestLDist_self {V α : Type*} (G : LTS V α) (v : V) :
    HasShortestLDist G v v 0 :=
  ⟨⟨.nil v, rfl⟩, fun _ ↦ Nat.zero_le _⟩

theorem hasShortestLDist_zero_iff {V α : Type*} {G : LTS V α} {v w : V} :
    HasShortestLDist G v w 0 ↔ w = v := by
  constructor
  · rintro ⟨⟨p, hp⟩, _⟩
    cases p with
    | nil _ => rfl
    | cons _ _ _ => simp at hp
  · rintro rfl
    exact hasShortestLDist_self G w

theorem exists_hasShortestLDist_of_reachable {V α : Type*} {G : LTS V α} {u w : V}
    (h : LReachable G u w) : ∃ d, HasShortestLDist G u w d := by
  classical
  have hex : ∃ d, ∃ p : LPath G u w, p.length = d :=
    let ⟨p⟩ := h
    ⟨p.length, p, rfl⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, fun p ↦ ?_⟩
  exact Nat.find_min' hex ⟨p, rfl⟩

theorem hasShortestLDist_of_isShortestLPath {V α : Type*} {G : LTS V α} {u w : V}
    {p : LPath G u w} (hp : IsShortestLPath G p) : HasShortestLDist G u w p.length :=
  ⟨⟨p, rfl⟩, hp⟩

theorem hasShortestLDist_le_add_one_of_tr {V α : Type*} {G : LTS V α} {v u w : V} {a : α}
    {du dw : ℕ} (hu : HasShortestLDist G v u du) (hw : HasShortestLDist G v w dw)
    (h : G.Tr u a w) : dw ≤ du + 1 := by
  obtain ⟨p, rfl⟩ := hu.1
  simpa using hw.2 (p.snoc a h)

theorem isShortestLPath_snoc_of_dist {V α : Type*} {G : LTS V α} {v u w : V} {a : α} {d : ℕ}
    {p : LPath G v u} (hp : p.length = d) (hw : HasShortestLDist G v w (d + 1))
    (h : G.Tr u a w) : IsShortestLPath G (p.snoc a h) := by
  intro q
  simpa [hp] using hw.2 q

theorem hasShortestLDist_pred_of_snoc {V α : Type*} {G : LTS V α} {v u w : V} {a : α} {d : ℕ}
    {p : LPath G v u} (h : G.Tr u a w) (hshort : IsShortestLPath G (p.snoc a h))
    (hlen : p.length = d) : HasShortestLDist G v u d := by
  refine ⟨⟨p, hlen⟩, fun q ↦ ?_⟩
  have hle := hshort (q.snoc a h)
  simp only [LPath.length_snoc, hlen] at hle
  omega

/-- A flat labelled path sequence `s` represents a shortest labelled path from `v` in `G`. -/
def IsShortestLPathSeq {V α : Type*} (G : LTS V α) (v : V) (s : LPathSeq V α) : Prop :=
  ∃ (w : V) (p : LPath G v w), IsShortestLPath G p ∧ p.toSeq = s

theorem isShortestLPathSeq_iff {V α : Type*} {G : LTS V α} {v : V} {s : LPathSeq V α} :
    IsShortestLPathSeq G v s ↔ ∃ (w : V) (p : LPath G v w), IsShortestLPath G p ∧ p.toSeq = s := by
  rfl

/-! ## 3. Regular Path Queries and Finite Automata (§2 `main.tex:149-152`, §4 `main.tex:350`) -/

/-- A single-source regular path query `q = (v, regex, ?x)` (`main.tex:150`). -/
@[ext]
structure RPQ (V : Type*) (α : Type*) where
  /-- Fixed starting node `v`. -/
  source : V
  /-- Regular expression over the edge alphabet `α`. -/
  regex : RegularExpression α

/-- Semantics `⟦q⟧_G` of an RPQ `q = (v, regex, ?x)` over an edge-labelled graph `G`:
all nodes `v'` reachable from `v` by a path `π` with `λ(π) ∈ L(regex)` (`main.tex:150`). -/
def rpqEval {V α : Type*} (G : LTS V α) (q : RPQ V α) : Set V :=
  { v' : V | ∃ p : LPath G q.source v', p.label ∈ q.regex.matches' }

theorem mem_rpqEval_iff {V α : Type*} {G : LTS V α} {q : RPQ V α} {v' : V} :
    v' ∈ rpqEval G q ↔ ∃ p : LPath G q.source v', p.label ∈ q.regex.matches' := by
  rfl

theorem mem_rpqEval_iff_exists_mtr {V α : Type*} {G : LTS V α} {q : RPQ V α} {v' : V} :
    v' ∈ rpqEval G q ↔ ∃ w ∈ q.regex.matches', G.MTr q.source w v' := by
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨p.label, hp, LPath.exists_label_iff_mtr.mp ⟨p, rfl⟩⟩
  · rintro ⟨w, hw, hmtr⟩
    obtain ⟨p, rfl⟩ := LPath.exists_label_iff_mtr.mpr hmtr
    exact ⟨p, hw⟩

/-- `d` is the shortest length of a path from `v` to `v'` in `G` whose label belongs to `L`. -/
def HasShortestMatchingDist {V α : Type*} (G : LTS V α) (L : Language α)
    (v v' : V) (d : ℕ) : Prop :=
  (∃ p : LPath G v v', p.label ∈ L ∧ p.length = d) ∧
    ∀ p : LPath G v v', p.label ∈ L → d ≤ p.length

theorem hasShortestMatchingDist_iff {V α : Type*} {G : LTS V α} {L : Language α}
    {v v' : V} {d : ℕ} :
    HasShortestMatchingDist G L v v' d ↔
      (∃ p : LPath G v v', p.label ∈ L ∧ p.length = d) ∧
        ∀ p : LPath G v v', p.label ∈ L → d ≤ p.length := by
  rfl

/-- `p` is a shortest path from `v` to `v'` in `G` whose label belongs to `L`. -/
def IsShortestMatchingPath {V α : Type*} (G : LTS V α) (L : Language α)
    {v v' : V} (p : LPath G v v') : Prop :=
  p.label ∈ L ∧ ∀ p' : LPath G v v', p'.label ∈ L → p.length ≤ p'.length

theorem isShortestMatchingPath_iff {V α : Type*} {G : LTS V α} {L : Language α}
    {v v' : V} {p : LPath G v v'} :
    IsShortestMatchingPath G L p ↔
      p.label ∈ L ∧ ∀ p' : LPath G v v', p'.label ∈ L → p.length ≤ p'.length := by
  rfl

/-- A flat sequence `s` represents a shortest `L`-matching path starting from `v` in `G`. -/
def IsShortestMatchingPathSeq {V α : Type*} (G : LTS V α) (L : Language α)
    (v : V) (s : LPathSeq V α) : Prop :=
  ∃ (v' : V) (p : LPath G v v'), IsShortestMatchingPath G L p ∧ p.toSeq = s

theorem isShortestMatchingPathSeq_iff {V α : Type*} {G : LTS V α} {L : Language α}
    {v : V} {s : LPathSeq V α} :
    IsShortestMatchingPathSeq G L v s ↔
      ∃ (v' : V) (p : LPath G v v'), IsShortestMatchingPath G L p ∧ p.toSeq = s := by
  rfl

theorem hasShortestMatchingDist_unique {V α : Type*} {G : LTS V α} {L : Language α}
    {v v' : V} {d₁ d₂ : ℕ} (h₁ : HasShortestMatchingDist G L v v' d₁)
    (h₂ : HasShortestMatchingDist G L v v' d₂) : d₁ = d₂ := by
  obtain ⟨⟨p₁, hp₁L, hp₁⟩, hle₁⟩ := h₁
  obtain ⟨⟨p₂, hp₂L, hp₂⟩, hle₂⟩ := h₂
  have h12 : d₁ ≤ d₂ := hp₂ ▸ hle₁ p₂ hp₂L
  have h21 : d₂ ≤ d₁ := hp₁ ▸ hle₂ p₁ hp₁L
  omega

/-- A finite ε-free nondeterministic finite automaton `(Q, α, δ, q₀, F)` with a single initial
state `start = q₀` and adjacency-list transition relation `trans` (`main.tex:350`). -/
@[ext]
structure FinNFA (Q : Type*) (α : Type*) where
  /-- Outgoing target states from state `q` on symbol `a`. -/
  trans : Q → α → List Q
  /-- No duplicate target states in any transition list. -/
  nodup : ∀ q a, (trans q a).Nodup
  /-- Single initial state `q₀`. -/
  start : Q
  /-- Accepting-state predicate (`true` iff accepting). -/
  isAccept : Q → Bool

namespace FinNFA

variable {Q α : Type*}

/-- View a `FinNFA` as a `Mathlib` `NFA α Q`. -/
def toMathlibNFA (A : FinNFA Q α) : NFA α Q where
  step q a := { q' | q' ∈ A.trans q a }
  start := {A.start}
  accept := { q | A.isAccept q = true }

@[simp]
theorem toMathlibNFA_step (A : FinNFA Q α) (q : Q) (a : α) (q' : Q) :
    q' ∈ A.toMathlibNFA.step q a ↔ q' ∈ A.trans q a := by
  rfl

@[simp]
theorem toMathlibNFA_start (A : FinNFA Q α) : A.toMathlibNFA.start = {A.start} := by
  rfl

@[simp]
theorem toMathlibNFA_accept (A : FinNFA Q α) :
    A.toMathlibNFA.accept = { q | A.isAccept q = true } := by
  rfl

/-- View a `FinNFA` as a `Cslib.Automata.NA.FinAcc Q α`. -/
def toCslibNA (A : FinNFA Q α) : Cslib.Automata.NA.FinAcc Q α where
  Tr q a q' := q' ∈ A.trans q a
  start := {A.start}
  accept := { q | A.isAccept q = true }

/-- The language accepted by `A`. -/
def accepts (A : FinNFA Q α) : Language α :=
  A.toMathlibNFA.accepts

theorem mem_accepts_iff_exists_path (A : FinNFA Q α) {w : List α} :
    w ∈ A.accepts ↔ ∃ qf, A.isAccept qf = true ∧ Nonempty (A.toMathlibNFA.Path A.start qf w) := by
  rw [accepts, NFA.accepts_iff_exists_path]
  simp [toMathlibNFA]

private theorem mtr_to_nfaPath {Q α : Type*} (A : FinNFA Q α) {s t : Q} {w : List α}
    (h : A.toCslibNA.MTr s w t) : Nonempty (A.toMathlibNFA.Path s t w) := by
  induction h with
  | refl => exact ⟨.nil _⟩
  | stepL htr _ ih =>
    obtain ⟨p⟩ := ih
    exact ⟨.cons _ _ _ _ _ htr p⟩

private theorem nfaPath_to_mtr {Q α : Type*} (A : FinNFA Q α) {s t : Q} {w : List α}
    (p : A.toMathlibNFA.Path s t w) : A.toCslibNA.MTr s w t := by
  induction p with
  | nil _ => exact .refl
  | cons _ _ _ _ _ htr _ ih => exact .stepL htr ih

theorem cslib_language_eq_accepts (A : FinNFA Q α) :
    Cslib.Automata.Acceptor.language A.toCslibNA = A.accepts := by
  ext w
  rw [mem_accepts_iff_exists_path]
  change (∃ s ∈ A.toCslibNA.start, ∃ t ∈ A.toCslibNA.accept, A.toCslibNA.MTr s w t) ↔ _
  simp only [toCslibNA, Set.mem_singleton_iff, Set.mem_ofPred_eq, exists_eq_left]
  constructor
  · rintro ⟨t, ht, hmtr⟩
    exact ⟨t, ht, mtr_to_nfaPath A hmtr⟩
  · rintro ⟨t, ht, ⟨p⟩⟩
    exact ⟨t, ht, nfaPath_to_mtr A p⟩

/-- An accepting run of `A` on a word `w`: an accepting state `qf` together with a concrete
`NFA.Path` from `A.start` to `qf` labelled by `w`. -/
@[expose]
def AcceptingRun (A : FinNFA Q α) (w : List α) : Type _ :=
  Σ qf : { q : Q // A.isAccept q = true }, A.toMathlibNFA.Path A.start qf.val w

/-- `A` is *unambiguous* if every word `w ∈ α*` has at most one accepting run (`main.tex:441`). -/
def IsUnambiguous (A : FinNFA Q α) : Prop :=
  ∀ w : List α, Subsingleton (A.AcceptingRun w)

theorem isUnambiguous_iff (A : FinNFA Q α) :
    A.IsUnambiguous ↔ ∀ w : List α, Subsingleton (A.AcceptingRun w) := by
  rfl

/-- `A` is *deterministic* if every `(q, a)` has at most one outgoing transition. -/
def IsDeterministic (A : FinNFA Q α) : Prop :=
  ∀ q a, (A.trans q a).length ≤ 1

theorem isDeterministic_iff (A : FinNFA Q α) :
    A.IsDeterministic ↔ ∀ q a, (A.trans q a).length ≤ 1 := by
  rfl

/-- `A` has a single accepting state `qF` (`main.tex:350`, `main.tex:444`). -/
def HasSingleAccept (A : FinNFA Q α) (qF : Q) : Prop :=
  ∀ q, A.isAccept q = true ↔ q = qF

theorem hasSingleAccept_iff (A : FinNFA Q α) (qF : Q) :
    A.HasSingleAccept qF ↔ ∀ q, A.isAccept q = true ↔ q = qF := by
  rfl

/-- Number of transitions `|δ| = ∑ q, ∑ a, (trans q a).length`. -/
def transCount [Fintype Q] [Fintype α] (A : FinNFA Q α) : ℕ :=
  ∑ q : Q, ∑ a : α, (A.trans q a).length

/-- Total size `|A| = |Q| + |δ|` of a finite automaton. -/
def size [Fintype Q] [Fintype α] (A : FinNFA Q α) : ℕ :=
  Fintype.card Q + A.transCount

theorem size_eq [Fintype Q] [Fintype α] (A : FinNFA Q α) :
    A.size = Fintype.card Q + A.transCount := by
  rfl

theorem isDeterministic_unique_step {A : FinNFA Q α} (hdet : A.IsDeterministic)
    {q q₁ q₂ : Q} {a : α} (h₁ : q₁ ∈ A.trans q a) (h₂ : q₂ ∈ A.trans q a) : q₁ = q₂ := by
  have hlen := hdet q a
  cases h : A.trans q a with
  | nil => simp [h] at h₁
  | cons x xs =>
    rw [h] at hlen h₁ h₂
    cases xs with
    | nil =>
      simp only [List.mem_singleton] at h₁ h₂
      exact h₁.trans h₂.symm
    | cons _ _ => simp at hlen

/-- In a deterministic `FinNFA`, any two paths from the same start state on the same word
have the same target state and are identical. -/
theorem path_unique_of_deterministic {A : FinNFA Q α} (hdet : A.IsDeterministic)
    {s t₁ t₂ : Q} {w : List α}
    (p₁ : A.toMathlibNFA.Path s t₁ w) (p₂ : A.toMathlibNFA.Path s t₂ w) :
    ∃ ht : t₁ = t₂, ht ▸ p₁ = p₂ := by
  induction p₁ generalizing t₂ with
  | nil s =>
    cases p₂ with
    | nil _ => exact ⟨rfl, rfl⟩
  | cons s' s t₁ a x h₁ p₁ ih =>
    cases p₂ with
    | cons s'' _ _ _ _ h₂ p₂ =>
      have hs : s' = s'' := isDeterministic_unique_step hdet h₁ h₂
      subst hs
      obtain ⟨ht, hp⟩ := ih p₂
      subst ht
      refine ⟨rfl, ?_⟩
      simp only at hp
      subst hp
      rfl

/-- Every deterministic `FinNFA` is unambiguous (`main.tex:451`). -/
theorem IsDeterministic.isUnambiguous {A : FinNFA Q α} (hdet : A.IsDeterministic) :
    A.IsUnambiguous := by
  intro w
  refine ⟨fun r₁ r₂ ↦ ?_⟩
  rcases r₁ with ⟨⟨q₁, hq₁⟩, p₁⟩
  rcases r₂ with ⟨⟨q₂, hq₂⟩, p₂⟩
  obtain ⟨ht, hp⟩ := path_unique_of_deterministic hdet p₁ p₂
  dsimp only at ht hp
  subst ht
  dsimp only at hp
  subst hp
  rfl

/-- Convert a `Mathlib` `DFA α Q` into a deterministic `FinNFA Q α`. -/
def ofDFA (D : DFA α Q) [DecidablePred (· ∈ D.accept)] : FinNFA Q α where
  trans q a := [D.step q a]
  nodup _ _ := List.nodup_singleton _
  start := D.start
  isAccept q := decide (q ∈ D.accept)

theorem ofDFA_isDeterministic (D : DFA α Q) [DecidablePred (· ∈ D.accept)] :
    (ofDFA D).IsDeterministic := by
  intro q a
  simp [ofDFA]

theorem ofDFA_isUnambiguous (D : DFA α Q) [DecidablePred (· ∈ D.accept)] :
    (ofDFA D).IsUnambiguous :=
  (ofDFA_isDeterministic D).isUnambiguous

theorem ofDFA_accepts (D : DFA α Q) [DecidablePred (· ∈ D.accept)] :
    (ofDFA D).accepts = D.accepts := by
  have hEq : (ofDFA D).toMathlibNFA = D.toNFA := by
    unfold ofDFA toMathlibNFA DFA.toNFA
    congr 1
    · funext q a
      ext q'
      simp
    · ext q
      simp
  rw [accepts, hEq, DFA.toNFA_correct]

/-- Every `RegularExpression α` has an equivalent finite deterministic (hence unambiguous)
`FinNFA Q α` (reusing `Cslib.Language.IsRegular.regex`). -/
theorem exists_finDFA_of_regex {α : Type} (r : RegularExpression α) :
    ∃ (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q) (A : FinNFA Q α),
      A.IsDeterministic ∧ A.IsUnambiguous ∧ A.accepts = r.matches' := by
  classical
  have hreg : _root_.Language.IsRegular r.matches' :=
    _root_.Cslib.Language.IsRegular.regex r
  obtain ⟨Q, hfin, D, hD⟩ := (_root_.Language.isRegular_iff.{0, 0}).mp hreg
  refine ⟨Q, hfin, inferInstance, ofDFA D, ofDFA_isDeterministic D, ofDFA_isUnambiguous D, ?_⟩
  rw [ofDFA_accepts, hD]

end FinNFA

/-! ## 4. The Product Graph `G_×` and Path–Run Bijection (§4 `main.tex:350`, `main.tex:443-448`) -/

/-- The edge-labelled product graph `G_× = (V × Q, E_×)` of a graph database `G` and an
automaton `A` (`main.tex:350`). -/
def productGraph {V Q α : Type*} (G : GraphDB V α) (A : FinNFA Q α) : GraphDB (V × Q) α where
  adj x := (G.adj x.1).flatMap fun e ↦ (A.trans x.2 e.1).map fun q' ↦ (e.1, (e.2, q'))
  nodup x := by
    rw [List.nodup_flatMap]
    refine ⟨fun e _ ↦ ?_, ?_⟩
    · refine (A.nodup x.2 e.1).map ?_
      intro q₁ q₂ h
      simpa using h
    · refine (G.nodup x.1).imp ?_
      intro e₁ e₂ hne z hz₁ hz₂
      simp only [List.mem_map] at hz₁ hz₂
      obtain ⟨q₁, _, rfl⟩ := hz₁
      obtain ⟨q₂, _, hEq⟩ := hz₂
      simp only [Prod.mk.injEq] at hEq
      exact hne (Prod.ext hEq.1.symm hEq.2.1.symm)

theorem productGraph_tr_iff {V Q α : Type*} (G : GraphDB V α) (A : FinNFA Q α)
    (u u' : V) (q q' : Q) (a : α) :
    (productGraph G A).toLTS.Tr (u, q) a (u', q') ↔ G.toLTS.Tr u a u' ∧ q' ∈ A.trans q a := by
  simp only [GraphDB.toLTS_tr, productGraph, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨⟨a₁, u₁⟩, hG, q₁, hA, hEq⟩
    simp only [Prod.mk.injEq] at hEq
    rcases hEq with ⟨rfl, rfl, rfl⟩
    exact ⟨hG, hA⟩
  · rintro ⟨hG, hA⟩
    exact ⟨(a, u'), hG, q', hA, rfl⟩

/-- Edge-count bound for the product graph of an arbitrary finite NFA:
`|E_×| ≤ |E| · |δ|`. -/
theorem productGraph_edgeCount_le {V Q α : Type*} [Fintype V] [Fintype Q] [Fintype α]
    (G : GraphDB V α) (A : FinNFA Q α) :
    (productGraph G A).edgeCount ≤ G.edgeCount * A.transCount := by
  rw [GraphDB.edgeCount_eq_sum, GraphDB.edgeCount_eq_sum, FinNFA.transCount]
  rw [Fintype.sum_prod_type]
  calc
    ∑ u : V, ∑ q : Q, ((productGraph G A).adj (u, q)).length
        = ∑ u : V, ∑ q : Q, ((G.adj u).map fun e ↦ (A.trans q e.1).length).sum := by
          refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
          simp [productGraph, List.length_flatMap]
    _ = ∑ u : V, ((G.adj u).map fun e ↦ ∑ q : Q, (A.trans q e.1).length).sum := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          induction G.adj u with
          | nil => simp
          | cons e es ih =>
            simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
    _ ≤ ∑ u : V, ((G.adj u).map fun _ ↦ ∑ q : Q, ∑ a : α, (A.trans q a).length).sum := by
          refine Finset.sum_le_sum fun u _ ↦ ?_
          induction G.adj u with
          | nil => simp
          | cons e es ih =>
            simp only [List.map_cons, List.sum_cons]
            refine Nat.add_le_add ?_ ih
            refine Finset.sum_le_sum fun q _ ↦ ?_
            exact Finset.single_le_sum (f := fun a ↦ (A.trans q a).length)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ e.1)
    _ = ∑ u : V, (G.adj u).length * (∑ q : Q, ∑ a : α, (A.trans q a).length) := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          simp [List.sum_replicate, smul_eq_mul]
    _ = (∑ u : V, (G.adj u).length) * (∑ q : Q, ∑ a : α, (A.trans q a).length) := by
          rw [Finset.sum_mul]

/-- Sharper edge-count bound for a deterministic automaton (independent of `|α|`):
`|E_×| ≤ |E| · |Q|`. -/
theorem productGraph_edgeCount_le_of_deterministic {V Q α : Type*} [Fintype V] [Fintype Q]
    (G : GraphDB V α) (A : FinNFA Q α) (hdet : A.IsDeterministic) :
    (productGraph G A).edgeCount ≤ G.edgeCount * Fintype.card Q := by
  rw [GraphDB.edgeCount_eq_sum, GraphDB.edgeCount_eq_sum, Fintype.sum_prod_type]
  calc
    ∑ u : V, ∑ q : Q, ((productGraph G A).adj (u, q)).length
        ≤ ∑ u : V, ∑ _q : Q, (G.adj u).length := by
          refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun q _ ↦ ?_
          simp only [productGraph, List.length_flatMap]
          calc
            ((G.adj u).map fun e ↦ ((A.trans q e.1).map fun q' ↦ (e.1, (e.2, q'))).length).sum
                = ((G.adj u).map fun e ↦ (A.trans q e.1).length).sum := by
                  simp
            _ ≤ ((G.adj u).map fun _ ↦ 1).sum := by
                  induction G.adj u with
                  | nil => simp
                  | cons e es ih =>
                    simp only [List.map_cons, List.sum_cons]
                    exact Nat.add_le_add (hdet q e.1) ih
            _ = (G.adj u).length := by simp
    _ = ∑ u : V, Fintype.card Q * (G.adj u).length := by
          simp
    _ = (∑ u : V, (G.adj u).length) * Fintype.card Q := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun u _ ↦ Nat.mul_comm _ _

/-- Project a labelled path in `G_×` onto its underlying labelled path in `G`. -/
def projectProductPath {V Q α : Type*} {G : GraphDB V α} {A : FinNFA Q α} :
    ∀ {x y : V × Q}, LPath (productGraph G A).toLTS x y → LPath G.toLTS x.1 y.1
  | _, _, .nil x => .nil x.1
  | _, _, .cons a h p =>
    .cons a ((productGraph_tr_iff G A _ _ _ _ a).mp h).1 (projectProductPath p)

/-- Extract the automaton run `NFA.Path` from a labelled path in `G_×`. -/
def productPathRun {V Q α : Type*} {G : GraphDB V α} {A : FinNFA Q α} :
    ∀ {x y : V × Q} (p : LPath (productGraph G A).toLTS x y),
      A.toMathlibNFA.Path x.2 y.2 (projectProductPath p).label
  | _, _, .nil x => .nil x.2
  | _, _, .cons a h p =>
    .cons _ _ _ a _ ((productGraph_tr_iff G A _ _ _ _ a).mp h).2 (productPathRun p)

/-- Combine a labelled path `π` in `G` and a matching run `ρ` of `A` on `λ(π)` into a
labelled path in `G_×`. -/
def liftProductPath {V Q α : Type*} {G : GraphDB V α} {A : FinNFA Q α} :
    ∀ {u w : V} {q₀ q₁ : Q} (p : LPath G.toLTS u w),
      A.toMathlibNFA.Path q₀ q₁ p.label → LPath (productGraph G A).toLTS (u, q₀) (w, q₁)
  | _, _, _, _, .nil u => fun r ↦ by
      cases r with
      | nil _ => exact .nil (u, _)
  | _, _, _, _, .cons a hG p => fun r ↦ by
      cases r with
      | cons _ _ _ _ _ hA r' =>
        exact .cons a ((productGraph_tr_iff G A _ _ _ _ a).mpr ⟨hG, hA⟩) (liftProductPath p r')

@[simp]
theorem projectProductPath_length {V Q α : Type*} {G : GraphDB V α} {A : FinNFA Q α}
    {x y : V × Q} (p : LPath (productGraph G A).toLTS x y) :
    (projectProductPath p).length = p.length := by
  induction p with
  | nil _ => rfl
  | cons _ _ _ ih => simp [projectProductPath, ih]

@[simp]
theorem projectProductPath_label {V Q α : Type*} {G : GraphDB V α} {A : FinNFA Q α}
    {x y : V × Q} (p : LPath (productGraph G A).toLTS x y) :
    (projectProductPath p).label = p.label := by
  induction p with
  | nil _ => rfl
  | cons _ _ _ ih => simp [projectProductPath, ih]

/-- Project a flat labelled path sequence in `G_×` to a flat labelled path sequence in `G`. -/
def projectLPathSeq {V Q α : Type*} (s : LPathSeq (V × Q) α) : LPathSeq V α where
  start := s.start.1
  steps := s.steps.map fun e ↦ (e.1, e.2.1)

@[simp]
theorem projectLPathSeq_start {V Q α : Type*} (s : LPathSeq (V × Q) α) :
    (projectLPathSeq s).start = s.start.1 := by
  rfl

@[simp]
theorem projectLPathSeq_steps {V Q α : Type*} (s : LPathSeq (V × Q) α) :
    (projectLPathSeq s).steps = s.steps.map fun e ↦ (e.1, e.2.1) := by
  rfl

@[simp]
theorem projectLPathSeq_length {V Q α : Type*} (s : LPathSeq (V × Q) α) :
    (projectLPathSeq s).length = s.length := by
  simp [projectLPathSeq, LPathSeq.length]

@[simp]
theorem projectLPathSeq_outputSize {V Q α : Type*} (s : LPathSeq (V × Q) α) :
    (projectLPathSeq s).outputSize = s.outputSize := by
  simp [projectLPathSeq, LPathSeq.outputSize]

theorem projectProductPath_toSeq {V Q α : Type*} {G : GraphDB V α} {A : FinNFA Q α}
    {x y : V × Q} (p : LPath (productGraph G A).toLTS x y) :
    (projectProductPath p).toSeq = projectLPathSeq p.toSeq := by
  induction p with
  | nil _ => rfl
  | cons a h q ih =>
    simp only [projectProductPath, LPath.toSeq, LPathSeq.cons, projectLPathSeq] at ih ⊢
    have hsp := congrArg LPathSeq.steps ih
    simp only at hsp
    exact LPathSeq.ext rfl (by simp [hsp])

@[simp]
theorem lift_projectProductPath {V Q α : Type*} {G : GraphDB V α} {A : FinNFA Q α}
    {x y : V × Q} (p : LPath (productGraph G A).toLTS x y) :
    liftProductPath (projectProductPath p) (productPathRun p) = p := by
  induction p with
  | nil x =>
    cases x
    rfl
  | cons a h q ih =>
    simp only [projectProductPath, productPathRun, liftProductPath]
    exact congrArg (LPath.cons a h) ih

theorem project_liftProductPath {V Q α : Type*} {G : GraphDB V α} {A : FinNFA Q α}
    {u w : V} {q₀ q₁ : Q} (p : LPath G.toLTS u w) (r : A.toMathlibNFA.Path q₀ q₁ p.label) :
    projectProductPath (liftProductPath p r) = p := by
  induction p generalizing q₀ with
  | nil _ =>
    cases r with
    | nil _ => rfl
  | cons a hG q ih =>
    cases r with
    | cons _ _ _ _ _ hA r' =>
      simp only [liftProductPath]
      exact congrArg (LPath.cons a hG) (ih r')

theorem run_liftProductPath {V Q α : Type*} {G : GraphDB V α} {A : FinNFA Q α}
    {u w : V} {q₀ q₁ : Q} (p : LPath G.toLTS u w) (r : A.toMathlibNFA.Path q₀ q₁ p.label) :
    (⟨projectProductPath (liftProductPath p r), productPathRun (liftProductPath p r)⟩ :
      Σ p' : LPath G.toLTS u w, A.toMathlibNFA.Path q₀ q₁ p'.label) = ⟨p, r⟩ := by
  induction p generalizing q₀ with
  | nil _ =>
    cases r with
    | nil _ => rfl
  | @cons _ w₂ z₂ a hG q ih =>
    cases r with
    | @cons t _ _ _ _ hA r' =>
      have hsub := ih r'
      have hcongr : ∀ {p₁ p₂ : LPath G.toLTS w₂ z₂}
          {r₁ : A.toMathlibNFA.Path t q₁ p₁.label} {r₂ : A.toMathlibNFA.Path t q₁ p₂.label},
          (⟨p₁, r₁⟩ : Σ p' : LPath G.toLTS w₂ z₂, A.toMathlibNFA.Path t q₁ p'.label) = ⟨p₂, r₂⟩ →
          (⟨LPath.cons a hG p₁, NFA.Path.cons t q₀ q₁ a p₁.label hA r₁⟩ :
            Σ p' : LPath G.toLTS _ z₂, A.toMathlibNFA.Path q₀ q₁ p'.label) =
          ⟨LPath.cons a hG p₂, NFA.Path.cons t q₀ q₁ a p₂.label hA r₂⟩ := by
        intro p₁ p₂ r₁ r₂ h
        cases h
        rfl
      exact hcongr hsub

/-- Equivalence between labelled paths in `G_×` from `(u, q₀)` to `(w, q₁)` and pairs `(π, ρ)`
of a labelled path `π` in `G` from `u` to `w` with an automaton run `ρ` of `A` on `λ(π)`. -/
def productPathEquiv {V Q α : Type*} (G : GraphDB V α) (A : FinNFA Q α)
    (u w : V) (q₀ q₁ : Q) :
    LPath (productGraph G A).toLTS (u, q₀) (w, q₁) ≃
      Σ p : LPath G.toLTS u w, A.toMathlibNFA.Path q₀ q₁ p.label where
  toFun p := ⟨projectProductPath p, productPathRun p⟩
  invFun pr := liftProductPath pr.1 pr.2
  left_inv p := lift_projectProductPath p
  right_inv pr := run_liftProductPath pr.1 pr.2

/-- When `A` is unambiguous, two accepting product paths with the same underlying graph path `π`
must end in the same accepting state and be equal as paths in `G_×`. -/
theorem productPath_eq_of_project_eq {V Q α : Type*} {G : GraphDB V α} {A : FinNFA Q α}
    (hunamb : A.IsUnambiguous) {v v' : V} {q₁ q₂ : Q}
    (hq₁ : A.isAccept q₁ = true) (hq₂ : A.isAccept q₂ = true)
    (p₁ : LPath (productGraph G A).toLTS (v, A.start) (v', q₁))
    (p₂ : LPath (productGraph G A).toLTS (v, A.start) (v', q₂))
    (hproj : projectProductPath p₁ = projectProductPath p₂) :
    ∃ hq : q₁ = q₂, hq ▸ p₁ = p₂ := by
  have hw : (projectProductPath p₂).label = (projectProductPath p₁).label :=
    congrArg LPath.label hproj.symm
  let r₁ : A.AcceptingRun (projectProductPath p₁).label := ⟨⟨q₁, hq₁⟩, productPathRun p₁⟩
  let r₂ : A.AcceptingRun (projectProductPath p₁).label := ⟨⟨q₂, hq₂⟩, hw ▸ productPathRun p₂⟩
  have hreq : r₁ = r₂ := (hunamb _).elim r₁ r₂
  have hq : q₁ = q₂ := congrArg (fun r ↦ r.1.val) hreq
  subst hq
  refine ⟨rfl, ?_⟩
  apply (productPathEquiv G A v v' A.start q₁).injective
  change (⟨projectProductPath p₁, productPathRun p₁⟩ :
      Σ p : LPath G.toLTS v v', A.toMathlibNFA.Path A.start q₁ p.label) =
    ⟨projectProductPath p₂, productPathRun p₂⟩
  refine Sigma.ext hproj ?_
  have hrun : productPathRun p₁ = hw ▸ productPathRun p₂ :=
    eq_of_heq (Sigma.mk.inj_iff.mp hreq).2
  change HEq (productPathRun p₁) (productPathRun p₂)
  rw [hrun]
  exact eqRec_heq hw (productPathRun p₂)

/-- Reachability of `(v', qF)` in `G_×` matches `v' ∈ ⟦q⟧_G` when `A` has single accepting state
`qF` and recognizes `q.regex`. -/
theorem reachable_product_iff_mem_rpqEval {V Q α : Type*} {G : GraphDB V α} {A : FinNFA Q α}
    {q : RPQ V α} {qF : Q} (hacc : A.accepts = q.regex.matches')
    (hsingle : A.HasSingleAccept qF) (v' : V) :
    LReachable (productGraph G A).toLTS (q.source, A.start) (v', qF) ↔ v' ∈ rpqEval G.toLTS q := by
  constructor
  · rintro ⟨p⟩
    refine ⟨projectProductPath p, ?_⟩
    rw [← hacc, FinNFA.mem_accepts_iff_exists_path]
    exact ⟨qF, (hsingle qF).mpr rfl, ⟨productPathRun p⟩⟩
  · rintro ⟨p, hp⟩
    rw [← hacc, FinNFA.mem_accepts_iff_exists_path] at hp
    obtain ⟨qf, hqf, ⟨r⟩⟩ := hp
    have hEq : qf = qF := (hsingle qf).mp hqf
    subst hEq
    exact ⟨liftProductPath p r⟩

/-- Shortest distance to `(v', qF)` in `G_×` coincides with shortest matching-path distance in `G`
when `A` has single accepting state `qF`. -/
theorem hasShortestLDist_product_iff_matching {V Q α : Type*} {G : GraphDB V α}
    {A : FinNFA Q α} {qF : Q} (hsingle : A.HasSingleAccept qF) (v v' : V) (d : ℕ) :
    HasShortestLDist (productGraph G A).toLTS (v, A.start) (v', qF) d ↔
      HasShortestMatchingDist G.toLTS A.accepts v v' d := by
  constructor
  · rintro ⟨⟨p, hp⟩, hmin⟩
    refine ⟨⟨projectProductPath p, ?_, by simpa using hp⟩, fun π hπ ↦ ?_⟩
    · rw [FinNFA.mem_accepts_iff_exists_path]
      exact ⟨qF, (hsingle qF).mpr rfl, ⟨productPathRun p⟩⟩
    · rw [FinNFA.mem_accepts_iff_exists_path] at hπ
      obtain ⟨qf, hqf, ⟨r⟩⟩ := hπ
      have hEq : qf = qF := (hsingle qf).mp hqf
      subst hEq
      have hlen : (liftProductPath π r).length = π.length := by
        rw [← projectProductPath_length, project_liftProductPath]
      simpa [hlen] using hmin (liftProductPath π r)
  · rintro ⟨⟨π, hπ, hlen⟩, hmin⟩
    rw [FinNFA.mem_accepts_iff_exists_path] at hπ
    obtain ⟨qf, hqf, ⟨r⟩⟩ := hπ
    have hEq : qf = qF := (hsingle qf).mp hqf
    subst hEq
    refine ⟨⟨liftProductPath π r, ?_⟩, fun p ↦ ?_⟩
    · rw [← projectProductPath_length, project_liftProductPath, hlen]
    · have hp : (projectProductPath p).label ∈ A.accepts := by
        rw [FinNFA.mem_accepts_iff_exists_path]
        exact ⟨qf, hqf, ⟨productPathRun p⟩⟩
      simpa using hmin (projectProductPath p) hp

end Papers.arxiv_2204_11137

end
