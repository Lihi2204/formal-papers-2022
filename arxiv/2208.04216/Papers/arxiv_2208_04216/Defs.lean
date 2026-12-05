module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramtin Afshar, Michael T. Goodrich, "Exact
   Learning of Multitrees and Almost-Trees Using Path Queries", arXiv:2208.04216,
   https://arxiv.org/abs/2208.04216. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.Query.FreeM
public import Cslib.Foundations.Relation.Defs
public import CslibFrontier.Foundations.Combinatorics.Digraph.Arborescence
public import CslibFrontier.Foundations.Combinatorics.Digraph.Connectivity
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Finset.Card
public import Mathlib.Basic.Real.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.TakeDrop
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Exact Learning of Multitrees and Almost-Trees Using Path Queries

This module defines the graph-theoretic carriers and query-complexity models used throughout the
formalization of Afshar and Goodrich, *"Exact Learning of Multitrees and Almost-Trees Using Path
Queries"* (`arXiv:2208.04216`).

## Main definitions

- **Directed graphs & DAGs**: `reverseDigraph`, `singleEdge`, `IsDAG`, `inNeighbors`,
  `outNeighbors`, `inDegree`, `outDegree`, `MaxDegreeLe`, `IsRoot`, `IsRootedDAG`, `ancestors`,
  `strictAncestors`, `descendants`, `strictDescendants`, `children`, `parents`.
- **Graph families**: `IsArborescence`, `IsMultitree`, `IsTransitiveEdge`, `HasNoTransitiveEdge`,
  `dagHeight`, `IsAlmostTree`, `HasBoundedPathsFromRoot`, `HasBoundedRootPaths`.
- **Separators**: `pathQuery`, `pathCount`, `IsEvenSeparator`, `IsRepairedEvenSeparator`,
  `IsNearSeparator`.
- **Undirected separator queries**: `sepQuery`.
- **Query models**: `PathQuery`, `pathOracle`, `SepQuery`, `sepOracle`, `ParQueryAlg` (with
  `eval`, `numQueries`, `numRounds`, `bind`, `parList`, `toFreeM`), and `RandParAlg`.
-/

public section

namespace Papers.arxiv_2208_04216

section GraphDefs

variable {V : Type*}

/-- Reverse all directed edges of a digraph. -/
@[expose] def reverseDigraph (G : Digraph V) : Digraph V where
  Adj u v := G.Adj v u

@[simp] theorem reverseDigraph_adj (G : Digraph V) (u v : V) :
    (reverseDigraph G).Adj u v ↔ G.Adj v u := Iff.rfl

@[simp] theorem reverseDigraph_reverse (G : Digraph V) :
    reverseDigraph (reverseDigraph G) = G := rfl

/-- The digraph containing a single directed edge `(s, t)`. -/
@[expose] def singleEdge (s t : V) : Digraph V where
  Adj u v := u = s ∧ v = t

@[simp] theorem singleEdge_adj (s t u v : V) :
    (singleEdge s t).Adj u v ↔ u = s ∧ v = t := Iff.rfl

/-- Restriction of a digraph `G` to a subset of vertices `S : Finset V` as a digraph on `S`. -/
@[expose] def inducedDigraph (G : Digraph V) (S : Finset V) : Digraph S where
  Adj u v := G.Adj u.1 v.1

@[simp] theorem inducedDigraph_adj (G : Digraph V) (S : Finset V) (u v : S) :
    (inducedDigraph G S).Adj u v ↔ G.Adj u.1 v.1 := Iff.rfl

/-- A directed graph is a DAG (directed acyclic graph) when its adjacency relation is acyclic,
reusing `Relation.Acyclic` from `Cslib.Foundations.Relation.Defs`. -/
abbrev IsDAG (G : Digraph V) : Prop :=
  Relation.Acyclic G.Adj

/-- The undirected underlying simple graph of a digraph (forgetting edge orientations and removing
self-loops). -/
@[expose] def toSimpleGraph (G : Digraph V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (G.Adj u v ∨ G.Adj v u)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

@[simp] theorem toSimpleGraph_adj (G : Digraph V) (u v : V) :
    (toSimpleGraph G).Adj u v ↔ u ≠ v ∧ (G.Adj u v ∨ G.Adj v u) := Iff.rfl

/-- Set of parents (in-neighbors) of `v` in `G`. -/
noncomputable def parents [Fintype V] (G : Digraph V) (v : V) : Finset V := by
  classical exact Finset.univ.filter fun u => G.Adj u v

/-- Set of children (out-neighbors) of `v` in `G`. -/
noncomputable def children [Fintype V] (G : Digraph V) (v : V) : Finset V := by
  classical exact Finset.univ.filter fun u => G.Adj v u

@[simp] theorem mem_parents [Fintype V] {G : Digraph V} {u v : V} :
    u ∈ parents G v ↔ G.Adj u v := by
  classical simp [parents]

@[simp] theorem mem_children [Fintype V] {G : Digraph V} {u v : V} :
    u ∈ children G v ↔ G.Adj v u := by
  classical simp [children]

/-- In-degree `d_i(v)` of vertex `v` in a finite digraph `G`. -/
@[expose] noncomputable def inDegree [Fintype V] (G : Digraph V) (v : V) : ℕ :=
  (parents G v).card

/-- Characterization of `inDegree` as the cardinality of `parents G v`. -/
theorem inDegree_eq_card_parents [Fintype V] (G : Digraph V) (v : V) :
    inDegree G v = (parents G v).card := rfl

/-- Out-degree `d_o(v)` of vertex `v` in a finite digraph `G`. -/
@[expose] noncomputable def outDegree [Fintype V] (G : Digraph V) (v : V) : ℕ :=
  (children G v).card

/-- Characterization of `outDegree` as the cardinality of `children G v`. -/
theorem outDegree_eq_card_children [Fintype V] (G : Digraph V) (v : V) :
    outDegree G v = (children G v).card := rfl

/-- Maximum total degree `d_i(v) + d_o(v) ≤ d` for every vertex `v`. -/
@[expose] def MaxDegreeLe [Fintype V] (G : Digraph V) (d : ℕ) : Prop :=
  ∀ v : V, inDegree G v + outDegree G v ≤ d

/-- A vertex `r` is a root of `G` when it has in-degree `0` (equivalently, no incoming edges). -/
@[expose] def IsRoot (G : Digraph V) (r : V) : Prop :=
  ∀ u : V, ¬G.Adj u r

/-- A vertex fails to be a root if and only if it has an incoming edge. -/
theorem not_isRoot_iff_exists_adj {G : Digraph V} {r : V} :
    ¬IsRoot G r ↔ ∃ u : V, G.Adj u r := by
  simp [IsRoot]

theorem isRoot_iff_inDegree_eq_zero [Fintype V] {G : Digraph V} {r : V} :
    IsRoot G r ↔ inDegree G r = 0 := by
  simp [IsRoot, inDegree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]

/-- The set of all roots (in-degree `0` vertices) of a finite digraph `G`. -/
noncomputable def rootSet [Fintype V] (G : Digraph V) : Finset V := by
  classical exact Finset.univ.filter fun v => IsRoot G v

@[simp] theorem mem_rootSet [Fintype V] {G : Digraph V} {v : V} :
    v ∈ rootSet G ↔ IsRoot G v := by
  classical simp [rootSet]

/-- A rooted DAG with unique root `r` (Section 2, `main.tex:240-243`). -/
structure IsRootedDAG (G : Digraph V) (r : V) : Prop where
  /-- `G` is acyclic. -/
  isDAG : IsDAG G
  /-- `r` is the unique root of `G`. -/
  root_unique : ∀ v : V, IsRoot G v ↔ v = r

/-- Reflexive ancestor set `A(v)` of `v`: all vertices with a directed path to `v`. -/
noncomputable def ancestors [Fintype V] (G : Digraph V) (v : V) : Finset V := by
  classical exact Finset.univ.filter fun u => Relation.ReflTransGen G.Adj u v

/-- Proper ancestor set `A(v) \ {v}` of `v`: all vertices with a nonempty directed path to `v`. -/
noncomputable def strictAncestors [Fintype V] (G : Digraph V) (v : V) : Finset V := by
  classical exact Finset.univ.filter fun u => Relation.TransGen G.Adj u v

/-- Reflexive descendant set `D(v)` of `v`: all vertices reachable by a directed path from `v`. -/
noncomputable def descendants [Fintype V] (G : Digraph V) (v : V) : Finset V := by
  classical exact Finset.univ.filter fun u => Relation.ReflTransGen G.Adj v u

/-- Proper descendant set `D(v) \ {v}` of `v`. -/
noncomputable def strictDescendants [Fintype V] (G : Digraph V) (v : V) : Finset V := by
  classical exact Finset.univ.filter fun u => Relation.TransGen G.Adj v u

@[simp] theorem mem_ancestors [Fintype V] {G : Digraph V} {u v : V} :
    u ∈ ancestors G v ↔ Relation.ReflTransGen G.Adj u v := by
  classical simp [ancestors]

@[simp] theorem mem_strictAncestors [Fintype V] {G : Digraph V} {u v : V} :
    u ∈ strictAncestors G v ↔ Relation.TransGen G.Adj u v := by
  classical simp [strictAncestors]

@[simp] theorem mem_descendants [Fintype V] {G : Digraph V} {u v : V} :
    u ∈ descendants G v ↔ Relation.ReflTransGen G.Adj v u := by
  classical simp [descendants]

@[simp] theorem mem_strictDescendants [Fintype V] {G : Digraph V} {u v : V} :
    u ∈ strictDescendants G v ↔ Relation.TransGen G.Adj v u := by
  classical simp [strictDescendants]

/-- Path query `path(u, v)` in `G` (Definition at `main.tex:283-285`): returns `true` iff there is
a directed path from `u` to `v`. -/
noncomputable def pathQuery (G : Digraph V) (u v : V) : Bool := by
  classical exact decide (Relation.ReflTransGen G.Adj u v)

@[simp] theorem pathQuery_eq_true {G : Digraph V} {u v : V} :
    pathQuery G u v = true ↔ Relation.ReflTransGen G.Adj u v := by
  classical simp [pathQuery]

@[simp] theorem pathQuery_eq_false {G : Digraph V} {u v : V} :
    pathQuery G u v = false ↔ ¬Relation.ReflTransGen G.Adj u v := by
  classical simp [pathQuery]

/-- Two path queries return the same Boolean value iff the corresponding reachability propositions
are equivalent. -/
theorem pathQuery_eq_iff {W : Type*} {G₁ : Digraph V} {G₂ : Digraph W} {u₁ v₁ : V} {u₂ v₂ : W} :
    pathQuery G₁ u₁ v₁ = pathQuery G₂ u₂ v₂ ↔
      (Relation.ReflTransGen G₁.Adj u₁ v₁ ↔ Relation.ReflTransGen G₂.Adj u₂ v₂) := by
  rw [Bool.eq_iff_iff, pathQuery_eq_true, pathQuery_eq_true]

/-- Count query `count(s, X) = ∑_{x ∈ X} path(s, x)` (Definition at `main.tex:284`). -/
noncomputable def pathCount (G : Digraph V) (s : V) (X : Finset V) : ℕ :=
  ∑ x ∈ X, if pathQuery G s x then 1 else 0

theorem pathCount_eq_card_filter (G : Digraph V) (s : V) (X : Finset V) :
    pathCount G s X = (X.filter fun x => pathQuery G s x = true).card := by
  rw [pathCount, Finset.card_filter]

theorem pathCount_eq_card_inter_descendants [Fintype V] [DecidableEq V]
    (G : Digraph V) (s : V) (X : Finset V) :
    pathCount G s X = (descendants G s ∩ X).card := by
  rw [pathCount_eq_card_filter]
  congr 1
  ext x
  simp [Finset.mem_inter, and_comm]

theorem pathCount_univ [Fintype V] (G : Digraph V) (s : V) :
    pathCount G s Finset.univ = (descendants G s).card := by
  classical
  rw [pathCount_eq_card_inter_descendants, Finset.inter_univ]

/-- An arborescence (out-tree) rooted at `r` (Definition at `main.tex:246-248`): a rooted DAG with
root `r` having a unique directed path from `r` to every vertex `v`. -/
structure IsArborescence (G : Digraph V) (r : V) : Prop extends IsRootedDAG G r where
  /-- There is a unique directed path from `r` to every vertex `v`. -/
  unique_dipath : ∀ v : V, ∃! p : List V, G.IsDipath r v p

/-- A multitree (Definition at `main.tex:252-254`): a DAG with at most one directed path between
any pair of vertices. -/
structure IsMultitree (G : Digraph V) : Prop where
  /-- `G` is acyclic. -/
  isDAG : IsDAG G
  /-- Between any two vertices there is at most one directed path. -/
  atMostOne_dipath : ∀ u v : V, ∀ p q : List V, G.IsDipath u v p → G.IsDipath u v q → p = q

/-- A transitive edge `(u, v)` in `G` (Definition at `main.tex:298-300`): an edge `(u, v) ∈ E` for
which there is a directed path from `u` to `v` of edge-length at least `2` (`p.length ≥ 3`). -/
@[expose] def IsTransitiveEdge (G : Digraph V) (u v : V) : Prop :=
  G.Adj u v ∧ ∃ p : List V, G.IsDipath u v p ∧ 2 < p.length

/-- `G` has no transitive edges (standing assumption for exact learnability, `main.tex:296`). -/
@[expose] def HasNoTransitiveEdge (G : Digraph V) : Prop :=
  ∀ u v : V, ¬IsTransitiveEdge G u v

/-- A DAG `G` has height at most `h` when every directed path has at most `h` edges
(`p.length ≤ h + 1`). -/
@[expose] def HeightLe (G : Digraph V) (h : ℕ) : Prop :=
  ∀ u v : V, ∀ p : List V, G.IsDipath u v p → p.length ≤ h + 1

/-- Exact height of a DAG `G` equals `h`: every directed path has at most `h` edges and some
directed path has exactly `h` edges. -/
@[expose] def HasHeight (G : Digraph V) (h : ℕ) : Prop :=
  HeightLe G h ∧ ∃ u v : V, ∃ p : List V, G.IsDipath u v p ∧ p.length = h + 1

/-- An almost-tree rooted at `r` (Definition `def:almost-tree`, `main.tex:305-308`, together with
the standing no-transitive-edges assumption at `main.tex:296`): a rooted DAG without transitive
edges formed as the union of a spanning arborescence `T` rooted at `r` and one additional cross
edge `(s, t)`. -/
structure IsAlmostTree (G : Digraph V) (r : V) : Prop where
  /-- `G` is acyclic. -/
  isDAG : IsDAG G
  /-- `G` has no transitive edges. -/
  noTransitive : HasNoTransitiveEdge G
  /-- `G` is the union of a spanning arborescence `T` rooted at `r` and one additional edge. -/
  exists_decomp : ∃ (T : Digraph V) (s t : V),
    IsArborescence T r ∧ ¬T.Adj s t ∧ G = T ⊔ singleEdge s t

/-- A rooted DAG `G` with root `r` has at most `c` directed (not necessarily disjoint) paths from
`r` to every vertex `v`. -/
@[expose] def HasBoundedPathsFromRoot (G : Digraph V) (r : V) (c : ℕ) : Prop :=
  ∀ v : V, ∃ P : Finset (List V), P.card ≤ c ∧ ∀ p : List V, G.IsDipath r v p → p ∈ P

/-- In a DAG `G`, there are at most `c` directed (not necessarily disjoint) paths in total from all
roots of `G` to vertex `v`. -/
@[expose] def HasBoundedRootPaths (G : Digraph V) (v : V) (c : ℕ) : Prop :=
  ∃ P : Finset (List V), P.card ≤ c ∧
    ∀ r : V, IsRoot G r → ∀ p : List V, G.IsDipath r v p → p ∈ P

/-- Even-separator (literal Definition `def:even-separator`, `main.tex:319-323`):
`|V| / d ≤ count(v, V) ≤ |V| (d - 1) / d`. -/
@[expose] def IsEvenSeparator [Fintype V] (G : Digraph V) (d : ℕ) (v : V) : Prop :=
  (Fintype.card V : ℝ) / (d : ℝ) ≤ (pathCount G v Finset.univ : ℝ) ∧
    (pathCount G v Finset.univ : ℝ) ≤ (Fintype.card V : ℝ) * ((d : ℝ) - 1) / (d : ℝ)

/-- Repaired even-separator (sharp bound for Theorem `theorem:has-separator` on all degree-`d`
rooted DAGs with `d ≥ 2` and `|V| ≥ 2`): `(|V| - 1) / d ≤ count(v, V) ≤ |V| (d - 1) / d`. -/
@[expose] def IsRepairedEvenSeparator [Fintype V] (G : Digraph V) (d : ℕ) (v : V) : Prop :=
  ((Fintype.card V : ℝ) - 1) / (d : ℝ) ≤ (pathCount G v Finset.univ : ℝ) ∧
    (pathCount G v Finset.univ : ℝ) ≤ (Fintype.card V : ℝ) * ((d : ℝ) - 1) / (d : ℝ)

/-- Near-separator (Definition `def:near-separator`, `main.tex:692-697`):
`|V| / (d + 2) ≤ |D(v)| ≤ |V| (d + 1) / (d + 2)`. -/
@[expose] def IsNearSeparator [Fintype V] (G : Digraph V) (d : ℕ) (v : V) : Prop :=
  (Fintype.card V : ℝ) / ((d : ℝ) + 2) ≤ (pathCount G v Finset.univ : ℝ) ∧
    (pathCount G v Finset.univ : ℝ) ≤ (Fintype.card V : ℝ) * ((d : ℝ) + 1) / ((d : ℝ) + 2)

/-- Equivalent two-sided bound characterization of `IsNearSeparator`. -/
theorem isNearSeparator_iff_bounds [Fintype V] {G : Digraph V} {d : ℕ} {v : V} :
    IsNearSeparator G d v ↔
      (Fintype.card V : ℝ) / ((d : ℝ) + 2) ≤ (pathCount G v Finset.univ : ℝ) ∧
        (pathCount G v Finset.univ : ℝ) ≤ (Fintype.card V : ℝ) * ((d : ℝ) + 1) / ((d : ℝ) + 2) :=
  Iff.rfl

/-- Every literal even-separator is a repaired even-separator. -/
theorem IsEvenSeparator.toRepaired [Fintype V] {G : Digraph V} {d : ℕ} {v : V}
    (hd : 0 < d) (h : IsEvenSeparator G d v) : IsRepairedEvenSeparator G d v := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  refine ⟨?_, h.2⟩
  have hle : ((Fintype.card V : ℝ) - 1) / d ≤ (Fintype.card V : ℝ) / d :=
    div_le_div_of_nonneg_right (by linarith) hd'.le
  exact hle.trans h.1

/-- Every literal even-separator is a near-separator (`main.tex:699`). -/
theorem IsEvenSeparator.toNear [Fintype V] {G : Digraph V} {d : ℕ} {v : V}
    (hd : 0 < d) (h : IsEvenSeparator G d v) : IsNearSeparator G d v := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd2 : (0 : ℝ) < (d : ℝ) + 2 := by linarith
  have hn : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  constructor
  · refine (div_le_div_of_nonneg_left hn hd' (by linarith)).trans h.1
  · refine h.2.trans ?_
    rw [div_le_div_iff₀ hd' hd2]
    nlinarith

/-- Every repaired even-separator is a near-separator whenever `|V| ≥ d + 2` and `d ≥ 1`. -/
theorem IsRepairedEvenSeparator.toNear [Fintype V] {G : Digraph V} {d : ℕ} {v : V}
    (hd : 0 < d) (hn : d + 2 ≤ Fintype.card V) (h : IsRepairedEvenSeparator G d v) :
    IsNearSeparator G d v := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd2 : (0 : ℝ) < (d : ℝ) + 2 := by linarith
  have hn' : (d : ℝ) + 2 ≤ Fintype.card V := by exact_mod_cast hn
  constructor
  · refine (?_ : (Fintype.card V : ℝ) / ((d : ℝ) + 2) ≤ ((Fintype.card V : ℝ) - 1) / d).trans h.1
    rw [div_le_div_iff₀ hd2 hd']
    nlinarith
  · refine h.2.trans ?_
    rw [div_le_div_iff₀ hd' hd2]
    nlinarith

/-- Separator query `sep(a, b, c)` on an undirected tree `T` (Definition at `main.tex:959-963`):
returns `true` iff `b` lies on every walk between `a` and `c` (equivalently, in a tree, `b` lies on
the unique simple path between `a` and `c`). -/
noncomputable def sepQuery (T : SimpleGraph V) (a b c : V) : Bool := by
  classical exact decide (∀ w : T.Walk a c, b ∈ w.support)

@[simp] theorem sepQuery_eq_true {T : SimpleGraph V} {a b c : V} :
    sepQuery T a b c = true ↔ ∀ w : T.Walk a c, b ∈ w.support := by
  classical simp [sepQuery]

@[simp] theorem sepQuery_eq_false {T : SimpleGraph V} {a b c : V} :
    sepQuery T a b c = false ↔ ¬∀ w : T.Walk a c, b ∈ w.support := by
  classical simp [sepQuery]

end GraphDefs

/-! ## Sequential and Parallel Query-Complexity Models -/

section QueryModels

/-- Sequential path-query signature for `Cslib.FreeM`. -/
inductive PathQuery (V : Type) : Type → Type where
  /-- Query whether there is a directed path from `u` to `v`. -/
  | ask (u v : V) : PathQuery V Bool

/-- Issue a single path query in `Cslib.FreeM`. -/
@[expose] def askPath {V : Type} (u v : V) : Cslib.FreeM (PathQuery V) Bool :=
  Cslib.FreeM.lift (.ask u v)

/-- The path-query oracle induced by a digraph `G`. -/
@[expose] noncomputable def pathOracle {V : Type} (G : Digraph V) :
    {ι : Type} → PathQuery V ι → ι
  | _, .ask u v => pathQuery G u v

@[simp] theorem eval_askPath {V : Type} (G : Digraph V) (u v : V) :
    Cslib.FreeM.eval (pathOracle G) (askPath u v) = pathQuery G u v := rfl

@[simp] theorem countQueries_askPath {V : Type} (G : Digraph V) (u v : V) :
    Cslib.FreeM.countQueries (pathOracle G) (askPath u v) = 1 :=
  Cslib.FreeM.countQueries_lift _ _

/-- Sequential separator-query signature for `Cslib.FreeM`. -/
inductive SepQuery (V : Type) : Type → Type where
  /-- Query whether vertex `b` separates `a` and `c` in the tree. -/
  | ask (a b c : V) : SepQuery V Bool

/-- Issue a single separator query in `Cslib.FreeM`. -/
@[expose] def askSep {V : Type} (a b c : V) : Cslib.FreeM (SepQuery V) Bool :=
  Cslib.FreeM.lift (.ask a b c)

/-- The separator-query oracle induced by an undirected graph `T`. -/
@[expose] noncomputable def sepOracle {V : Type} (T : SimpleGraph V) :
    {ι : Type} → SepQuery V ι → ι
  | _, .ask a b c => sepQuery T a b c

@[simp] theorem eval_askSep {V : Type} (T : SimpleGraph V) (a b c : V) :
    Cslib.FreeM.eval (sepOracle T) (askSep a b c) = sepQuery T a b c := rfl

@[simp] theorem countQueries_askSep {V : Type} (T : SimpleGraph V) (a b c : V) :
    Cslib.FreeM.countQueries (sepOracle T) (askSep a b c) = 1 :=
  Cslib.FreeM.countQueries_lift _ _

/-- Translate a path-query program into a separator-query program rooted at `r` by replacing each
`path(u, v)` with `sep(r, u, v)` (Algorithm 8, `main.tex:977-998`). -/
def pathToSep {V : Type} (r : V) {α : Type} :
    Cslib.FreeM (PathQuery V) α → Cslib.FreeM (SepQuery V) α :=
  Cslib.FreeM.liftM fun
    | .ask u v => askSep r u v

theorem eval_pathToSep {V : Type} (r : V) {α : Type} (G : Digraph V) (T : SimpleGraph V)
    (hsim : ∀ u v : V, sepQuery T r u v = pathQuery G u v)
    (p : Cslib.FreeM (PathQuery V) α) :
    Cslib.FreeM.eval (sepOracle T) (pathToSep r p) = Cslib.FreeM.eval (pathOracle G) p := by
  induction p with
  | pure a => rfl
  | lift_bind op cont ih =>
    cases op with
    | ask u v =>
      change Cslib.FreeM.eval (sepOracle T) (askSep r u v >>= fun b => pathToSep r (cont b)) = _
      rw [Cslib.FreeM.eval_bind, eval_askSep, hsim u v]
      exact ih (pathQuery G u v)

theorem countQueries_pathToSep {V : Type} (r : V) {α : Type} (G : Digraph V) (T : SimpleGraph V)
    (hsim : ∀ u v : V, sepQuery T r u v = pathQuery G u v)
    (p : Cslib.FreeM (PathQuery V) α) :
    Cslib.FreeM.countQueries (sepOracle T) (pathToSep r p) =
      Cslib.FreeM.countQueries (pathOracle G) p := by
  induction p with
  | pure a => rfl
  | lift_bind op cont ih =>
    cases op with
    | ask u v =>
      change Cslib.FreeM.countQueries (sepOracle T)
        (askSep r u v >>= fun b => pathToSep r (cont b)) = _
      rw [Cslib.FreeM.countQueries_bind, countQueries_askSep, eval_askSep, hsim u v]
      rw [ih (pathQuery G u v)]
      rfl

/-- Deterministic parallel-round Boolean query algorithm: in each round, a batch of queries is
issued simultaneously without intra-round adaptivity, and the continuation depends on the vector of
Boolean answers (`main.tex:146-150`). -/
inductive ParQueryAlg (q : Type*) (α : Type*) where
  /-- Terminate and return `a`. -/
  | ret (a : α)
  /-- Issue all queries in `batch` simultaneously in one parallel round, then continue with
  `cont`. -/
  | round (batch : List q) (cont : List Bool → ParQueryAlg q α)

namespace ParQueryAlg

variable {q α β : Type*}

/-- Evaluate a parallel-round query algorithm against a Boolean oracle. -/
def eval (oracle : q → Bool) : ParQueryAlg q α → α
  | .ret a => a
  | .round batch cont => eval oracle (cont (batch.map oracle))

/-- Total number of queries issued along the oracle-determined execution path (`Q(n)`). -/
def numQueries (oracle : q → Bool) : ParQueryAlg q α → ℕ
  | .ret _ => 0
  | .round batch cont => batch.length + numQueries oracle (cont (batch.map oracle))

/-- Total number of parallel rounds executed along the oracle-determined execution path (`R(n)`). -/
def numRounds (oracle : q → Bool) : ParQueryAlg q α → ℕ
  | .ret _ => 0
  | .round batch cont => 1 + numRounds oracle (cont (batch.map oracle))

@[simp] theorem eval_ret (oracle : q → Bool) (a : α) : eval oracle (.ret a) = a := by
  rw [eval]

@[simp] theorem eval_round (oracle : q → Bool) (batch : List q)
    (cont : List Bool → ParQueryAlg q α) :
    eval oracle (.round batch cont) = eval oracle (cont (batch.map oracle)) := by
  rw [eval]

@[simp] theorem numQueries_ret (oracle : q → Bool) (a : α) :
    numQueries oracle (.ret a) = 0 := by
  rw [numQueries]

@[simp] theorem numQueries_round (oracle : q → Bool) (batch : List q)
    (cont : List Bool → ParQueryAlg q α) :
    numQueries oracle (.round batch cont) =
      batch.length + numQueries oracle (cont (batch.map oracle)) := by
  rw [numQueries]

@[simp] theorem numRounds_ret (oracle : q → Bool) (a : α) :
    numRounds oracle (.ret a) = 0 := by
  rw [numRounds]

@[simp] theorem numRounds_round (oracle : q → Bool) (batch : List q)
    (cont : List Bool → ParQueryAlg q α) :
    numRounds oracle (.round batch cont) = 1 + numRounds oracle (cont (batch.map oracle)) := by
  rw [numRounds]

/-- Issue a single parallel round of queries `batch` and return the list of Boolean answers. -/
def queryBatch (batch : List q) : ParQueryAlg q (List Bool) :=
  .round batch .ret

@[simp] theorem eval_queryBatch (oracle : q → Bool) (batch : List q) :
    eval oracle (queryBatch batch) = batch.map oracle := by
  simp [queryBatch]

@[simp] theorem numQueries_queryBatch (oracle : q → Bool) (batch : List q) :
    numQueries oracle (queryBatch batch) = batch.length := by
  simp [queryBatch]

@[simp] theorem numRounds_queryBatch (oracle : q → Bool) (batch : List q) :
    numRounds oracle (queryBatch batch) = 1 := by
  simp [queryBatch]

/-- Sequential composition of parallel-round algorithms. -/
def bind : ParQueryAlg q α → (α → ParQueryAlg q β) → ParQueryAlg q β
  | .ret a, f => f a
  | .round batch cont, f => .round batch fun ans => bind (cont ans) f

/-- Map a pure post-processing function over the output without extra queries or rounds. -/
def map (f : α → β) : ParQueryAlg q α → ParQueryAlg q β
  | .ret a => .ret (f a)
  | .round batch cont => .round batch fun ans => map f (cont ans)

@[simp] theorem eval_bind (oracle : q → Bool) (p : ParQueryAlg q α) (f : α → ParQueryAlg q β) :
    eval oracle (p.bind f) = eval oracle (f (eval oracle p)) := by
  induction p with
  | ret a => rfl
  | round batch cont ih => exact ih (batch.map oracle)

@[simp] theorem numQueries_bind (oracle : q → Bool) (p : ParQueryAlg q α)
    (f : α → ParQueryAlg q β) :
    numQueries oracle (p.bind f) =
      numQueries oracle p + numQueries oracle (f (eval oracle p)) := by
  induction p with
  | ret a => simp [bind]
  | round batch cont ih =>
    simp only [bind, numQueries_round, eval_round, ih (batch.map oracle), Nat.add_assoc]

@[simp] theorem numRounds_bind (oracle : q → Bool) (p : ParQueryAlg q α)
    (f : α → ParQueryAlg q β) :
    numRounds oracle (p.bind f) =
      numRounds oracle p + numRounds oracle (f (eval oracle p)) := by
  induction p with
  | ret a => simp [bind]
  | round batch cont ih =>
    simp only [bind, numRounds_round, eval_round, ih (batch.map oracle), Nat.add_assoc]

@[simp] theorem eval_map (oracle : q → Bool) (f : α → β) (p : ParQueryAlg q α) :
    eval oracle (p.map f) = f (eval oracle p) := by
  induction p with
  | ret a => rfl
  | round batch cont ih => exact ih (batch.map oracle)

@[simp] theorem numQueries_map (oracle : q → Bool) (f : α → β) (p : ParQueryAlg q α) :
    numQueries oracle (p.map f) = numQueries oracle p := by
  induction p with
  | ret a => rfl
  | round batch cont ih =>
    simp only [map, numQueries_round, ih (batch.map oracle)]

@[simp] theorem numRounds_map (oracle : q → Bool) (f : α → β) (p : ParQueryAlg q α) :
    numRounds oracle (p.map f) = numRounds oracle p := by
  induction p with
  | ret a => rfl
  | round batch cont ih =>
    simp only [map, numRounds_round, ih (batch.map oracle)]

/-- Run two parallel-round query algorithms simultaneously in lockstep rounds. -/
def parTwo : ParQueryAlg q α → ParQueryAlg q β → ParQueryAlg q (α × β)
  | .ret a, .ret b => .ret (a, b)
  | .ret a, .round b₂ c₂ => .round b₂ fun ans => (c₂ ans).map fun b => (a, b)
  | .round b₁ c₁, .ret b => .round b₁ fun ans => (c₁ ans).map fun a => (a, b)
  | .round b₁ c₁, .round b₂ c₂ =>
      .round (b₁ ++ b₂) fun ans =>
        parTwo (c₁ (ans.take b₁.length)) (c₂ (ans.drop b₁.length))

theorem eval_parTwo (oracle : q → Bool) (p₁ : ParQueryAlg q α) (p₂ : ParQueryAlg q β) :
    eval oracle (parTwo p₁ p₂) = (eval oracle p₁, eval oracle p₂) := by
  induction p₁ generalizing p₂ with
  | ret a =>
    cases p₂ with
    | ret b => rfl
    | round b₂ c₂ => simp [parTwo]
  | round b₁ c₁ ih =>
    cases p₂ with
    | ret b => simp [parTwo]
    | round b₂ c₂ =>
      simp only [parTwo, eval_round, List.map_append]
      rw [List.take_left' (List.length_map oracle), List.drop_left' (List.length_map oracle)]
      exact ih (b₁.map oracle) (c₂ (b₂.map oracle))

theorem numQueries_parTwo (oracle : q → Bool) (p₁ : ParQueryAlg q α) (p₂ : ParQueryAlg q β) :
    numQueries oracle (parTwo p₁ p₂) = numQueries oracle p₁ + numQueries oracle p₂ := by
  induction p₁ generalizing p₂ with
  | ret a =>
    cases p₂ with
    | ret b => simp [parTwo]
    | round b₂ c₂ => simp [parTwo]
  | round b₁ c₁ ih =>
    cases p₂ with
    | ret b => simp [parTwo]
    | round b₂ c₂ =>
      simp only [parTwo, numQueries_round, List.length_append, List.map_append]
      rw [List.take_left' (List.length_map oracle), List.drop_left' (List.length_map oracle)]
      rw [ih (b₁.map oracle) (c₂ (b₂.map oracle))]
      omega

theorem numRounds_parTwo (oracle : q → Bool) (p₁ : ParQueryAlg q α) (p₂ : ParQueryAlg q β) :
    numRounds oracle (parTwo p₁ p₂) = max (numRounds oracle p₁) (numRounds oracle p₂) := by
  induction p₁ generalizing p₂ with
  | ret a =>
    cases p₂ with
    | ret b => simp [parTwo]
    | round b₂ c₂ => simp [parTwo]
  | round b₁ c₁ ih =>
    cases p₂ with
    | ret b => simp [parTwo]
    | round b₂ c₂ =>
      simp only [parTwo, numRounds_round, List.map_append]
      rw [List.take_left' (List.length_map oracle), List.drop_left' (List.length_map oracle)]
      rw [ih (b₁.map oracle) (c₂ (b₂.map oracle))]
      omega

/-- Run a list of parallel-round query algorithms simultaneously in lockstep rounds. -/
def parList : List (ParQueryAlg q α) → ParQueryAlg q (List α)
  | [] => .ret []
  | p :: ps => (parTwo p (parList ps)).map fun x => x.1 :: x.2

theorem eval_parList (oracle : q → Bool) (ps : List (ParQueryAlg q α)) :
    eval oracle (parList ps) = ps.map (eval oracle) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [parList, eval_parTwo, ih]

theorem numQueries_parList (oracle : q → Bool) (ps : List (ParQueryAlg q α)) :
    numQueries oracle (parList ps) = (ps.map (numQueries oracle)).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [parList, numQueries_parTwo, ih]

theorem numRounds_parList (oracle : q → Bool) (ps : List (ParQueryAlg q α)) :
    numRounds oracle (parList ps) = ps.foldr (fun p acc => max (numRounds oracle p) acc) 0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [parList, numRounds_parTwo, ih]

theorem numRounds_parList_le (oracle : q → Bool) (ps : List (ParQueryAlg q α)) {R : ℕ}
    (hR : ∀ p ∈ ps, numRounds oracle p ≤ R) :
    numRounds oracle (parList ps) ≤ R := by
  induction ps with
  | nil => simp [parList]
  | cons p ps ih =>
    simp only [parList, numRounds_map, numRounds_parTwo, max_le_iff]
    exact ⟨hR p List.mem_cons_self, ih fun q hq => hR q (List.mem_cons_of_mem p hq)⟩

/-- Query a batch of path queries sequentially in `Cslib.FreeM`. -/
def seqBatch {V : Type} : List (V × V) → Cslib.FreeM (PathQuery V) (List Bool)
  | [] => pure []
  | (u, v) :: rest => do
      let b ← askPath u v
      let bs ← seqBatch rest
      pure (b :: bs)

theorem eval_seqBatch {V : Type} (G : Digraph V) (batch : List (V × V)) :
    Cslib.FreeM.eval (pathOracle G) (seqBatch batch) =
      batch.map (fun e => pathQuery G e.1 e.2) := by
  induction batch with
  | nil => rfl
  | cons e rest ih =>
    rcases e with ⟨u, v⟩
    simp [seqBatch, ih]

theorem countQueries_seqBatch {V : Type} (G : Digraph V) (batch : List (V × V)) :
    Cslib.FreeM.countQueries (pathOracle G) (seqBatch batch) = batch.length := by
  induction batch with
  | nil => rfl
  | cons e rest ih =>
    rcases e with ⟨u, v⟩
    simp [seqBatch, ih]
    omega

/-- Sequentialize a parallel-round path-query algorithm into a `Cslib.FreeM (PathQuery V)` program
with identical output and identical total query count. -/
def toFreeM {V : Type} {α : Type} :
    ParQueryAlg (V × V) α → Cslib.FreeM (PathQuery V) α
  | .ret a => pure a
  | .round batch cont => seqBatch batch >>= fun ans => toFreeM (cont ans)

theorem eval_toFreeM {V : Type} {α : Type} (G : Digraph V) (p : ParQueryAlg (V × V) α) :
    Cslib.FreeM.eval (pathOracle G) (toFreeM p) =
      eval (fun e => pathQuery G e.1 e.2) p := by
  induction p with
  | ret a => rfl
  | round batch cont ih =>
    simp only [toFreeM, Cslib.FreeM.eval_bind, eval_seqBatch, eval_round]
    exact ih (batch.map fun e => pathQuery G e.1 e.2)

theorem countQueries_toFreeM {V : Type} {α : Type} (G : Digraph V) (p : ParQueryAlg (V × V) α) :
    Cslib.FreeM.countQueries (pathOracle G) (toFreeM p) =
      numQueries (fun e => pathQuery G e.1 e.2) p := by
  induction p with
  | ret a => rfl
  | round batch cont ih =>
    simp only [toFreeM, Cslib.FreeM.countQueries_bind, countQueries_seqBatch, eval_seqBatch,
      numQueries_round]
    rw [ih (batch.map fun e => pathQuery G e.1 e.2)]

end ParQueryAlg

/-- A randomized parallel-round query algorithm is a probability distribution (`PMF`) over
deterministic parallel-round query algorithms. -/
abbrev RandParAlg (q : Type*) (α : Type*) := PMF (ParQueryAlg q α)

/-- The pair-indexed path-query oracle for `ParQueryAlg (V × V)`. -/
@[expose] noncomputable def pairPathOracle {V : Type*} (G : Digraph V) : V × V → Bool :=
  fun e => pathQuery G e.1 e.2

/-- Evaluating `pairPathOracle G` on a vertex pair `(u, v)` returns `pathQuery G u v`. -/
theorem pairPathOracle_eq_pathQuery {V : Type*} (G : Digraph V) (p : V × V) :
    pairPathOracle G p = pathQuery G p.1 p.2 := rfl

/-- The inverse pair-indexed path-query oracle `inverse-path(u, v) = path(v, u)`
(`main.tex:584, 612`). -/
@[expose] noncomputable def invPairPathOracle {V : Type*} (G : Digraph V) : V × V → Bool :=
  fun e => pathQuery G e.2 e.1

theorem invPairPathOracle_eq_pairPathOracle_reverse {V : Type*} (G : Digraph V) :
    invPairPathOracle G = pairPathOracle (reverseDigraph G) := by
  funext ⟨u, v⟩
  simp only [invPairPathOracle, pairPathOracle, pathQuery]
  congr 1
  exact propext (Relation.reflTransGen_swap (r := G.Adj)).symm

end QueryModels

end Papers.arxiv_2208_04216
