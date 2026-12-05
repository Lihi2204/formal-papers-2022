module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valerie King, Alex Thomo, Quinton Yong,
   "Computing (1+epsilon)-Approximate Degeneracy in Sublinear Time", arXiv:2211.04627,
   https://arxiv.org/abs/2211.04627. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import PaperLib.Combinatorics.SimpleGraph.Degeneracy

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Numbers, Out-Core Edge Bounds, Incidence Lists, and Pinned Peeling

This module formalizes the graph-theoretic preliminaries of `arXiv:2211.04627` (Section 2
definitions, incident-list input model, Section 5.2 Lemmas `lem:outcore` and `lem:corenolabel`,
Section 6 lower starting threshold, and the deterministic pinned-peeling core properties
underlying Section 8 Lemma 13) on top of `PaperLib.Combinatorics.SimpleGraph.Degeneracy`.

## Main definitions

- `Papers.arxiv_2211_04627.IncidenceListGraph`,
  `Papers.arxiv_2211_04627.IncidenceListGraph.Represents`: the incident-list graph input model
  (Section 2), supporting degree queries and $i$-th neighbor queries.
- `Papers.arxiv_2211_04627.inducedDeg`: induced degree `d_H(v)` of a vertex `v` in `H : Finset V`.
- `Papers.arxiv_2211_04627.kCoreVerts`: vertex set of the `k`-core of a finite graph.
- `Papers.arxiv_2211_04627.coreNumber`: the core number `c(v)` of a vertex `v`.
- `Papers.arxiv_2211_04627.coreShell`: the `k`-shell `core(k) = {v | c(v) = k}`.
- `Papers.arxiv_2211_04627.outCoreEdges`: the set `outcore(k)` of undirected edges incident to
  `core(k)` whose other endpoint lies in `⋃_{i ≥ k} core(i)`.
- `Papers.arxiv_2211_04627.pinnedKCoreVerts`, `Papers.arxiv_2211_04627.pinnedCoreNumber`:
  deterministic peeling keeping a subset `P` of already-labelled vertices permanently pinned.

## Main results

- `Papers.arxiv_2211_04627.le_coreNumber_iff`: `k ≤ coreNumber G v ↔ v ∈ kCoreVerts G k`.
- `Papers.arxiv_2211_04627.degeneracy_eq_sup_coreNumber`: `G.degeneracy` equals the maximum core
  number (Section 2).
- `Papers.arxiv_2211_04627.card_outCoreEdges_le`: Lemma `lem:outcore`,
  `|outcore(k)| ≤ k * |core(k)|`.
- `Papers.arxiv_2211_04627.card_incidentEdges_coreNumber_le`: Lemma `lem:corenolabel`,
  number of edges incident to `{v | c(v) ≤ k}` is at most `k * |{v | c(v) ≤ k}|`.
- `Papers.arxiv_2211_04627.sum_degree_div_weight_le`: reciprocal core-weight sum bound
  `∑ v, deg(v) / w(v) ≤ 2 * α * |V|` for the `O(n log n)` `k`-core running-time analysis.
- `Papers.arxiv_2211_04627.degeneracy_le_of_card_degree_ge_le`: Section 6 $h$-index upper bound
  on degeneracy.
- `Papers.arxiv_2211_04627.pinnedCoreNumber_eq_of_le`,
  `Papers.arxiv_2211_04627.le_coreNumber_of_lt_pinnedCoreNumber`: exact preservation of low core
  numbers under pinned peeling (Section 8).
-/

public section

namespace Papers.arxiv_2211_04627

open Finset SimpleGraph

section IncidenceListModel

/-- **Incident-list graph input model (Section 2, `main.tex:145-150`)**: each node `v : Fin n`
has an arbitrarily ordered duplicate-free incidence list `neighbors v` of its neighbors.
Degree queries read `(neighbors v).length` and neighbor queries read `(neighbors v)[i]`. -/
@[ext]
structure IncidenceListGraph (n : ℕ) where
  /-- The incidence list of neighbors of each vertex `v : Fin n`. -/
  neighbors : Fin n → List (Fin n)

/-- Degree query in the incident-list model (query type 1, `main.tex:147`). -/
def IncidenceListGraph.degQuery {n : ℕ} (A : IncidenceListGraph n) (v : Fin n) : ℕ :=
  (A.neighbors v).length

/-- Neighbor query in the incident-list model (query type 2, `main.tex:148`): returns the `i`-th
neighbor in `v`'s incidence list. -/
def IncidenceListGraph.neighborQuery {n : ℕ} (A : IncidenceListGraph n) (v : Fin n)
    (i : Fin (A.degQuery v)) : Fin n :=
  (A.neighbors v)[i]

/-- An incidence-list representation `A` represents a simple graph `G` on `Fin n` if each
incidence list `A.neighbors v` is duplicate-free and contains precisely the neighbors of `v`
in `G`. -/
def IncidenceListGraph.Represents {n : ℕ} (A : IncidenceListGraph n)
    (G : SimpleGraph (Fin n)) : Prop :=
  ∀ u : Fin n, (A.neighbors u).Nodup ∧ ∀ v : Fin n, v ∈ A.neighbors u ↔ G.Adj u v

/-- Logical characterization of `IncidenceListGraph.Represents`. -/
theorem IncidenceListGraph.represents_iff {n : ℕ} {A : IncidenceListGraph n}
    {G : SimpleGraph (Fin n)} :
    A.Represents G ↔
      ∀ u : Fin n, (A.neighbors u).Nodup ∧ ∀ v : Fin n, v ∈ A.neighbors u ↔ G.Adj u v :=
  Iff.rfl

/-- Every incidence list of a valid representation is duplicate-free. -/
theorem IncidenceListGraph.Represents.nodup {n : ℕ} {A : IncidenceListGraph n}
    {G : SimpleGraph (Fin n)} (hA : A.Represents G) (u : Fin n) :
    (A.neighbors u).Nodup :=
  (hA u).1

/-- Membership in `A.neighbors u` matches adjacency in `G`. -/
theorem IncidenceListGraph.Represents.mem_neighbors_iff {n : ℕ} {A : IncidenceListGraph n}
    {G : SimpleGraph (Fin n)} (hA : A.Represents G) (u v : Fin n) :
    v ∈ A.neighbors u ↔ G.Adj u v :=
  (hA u).2 v

/-- Degree queries return the exact graph degree `G.degree u`. -/
theorem IncidenceListGraph.Represents.degQuery_eq_degree {n : ℕ} {A : IncidenceListGraph n}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hA : A.Represents G) (u : Fin n) :
    A.degQuery u = G.degree u := by
  have hfin : (A.neighbors u).toFinset = G.neighborFinset u := by
    ext v
    simp [hA.mem_neighbors_iff]
  rw [IncidenceListGraph.degQuery, ← List.toFinset_card_of_nodup (hA.nodup u), hfin,
    SimpleGraph.card_neighborFinset_eq_degree]

/-- Neighbor queries are injective on `Fin (A.degQuery u)` for any valid representation. -/
theorem IncidenceListGraph.Represents.neighborQuery_injective {n : ℕ} {A : IncidenceListGraph n}
    {G : SimpleGraph (Fin n)} (hA : A.Represents G) (u : Fin n) :
    Function.Injective (A.neighborQuery u) := by
  intro i j hij
  exact Fin.ext ((List.Nodup.getElem_inj_iff (hA.nodup u)).mp hij)

/-- Every neighbor query returns a vertex adjacent to `u` in `G`. -/
theorem IncidenceListGraph.Represents.adj_neighborQuery {n : ℕ} {A : IncidenceListGraph n}
    {G : SimpleGraph (Fin n)} (hA : A.Represents G) (u : Fin n) (i : Fin (A.degQuery u)) :
    G.Adj u (A.neighborQuery u i) :=
  (hA.mem_neighbors_iff u _).mp (List.getElem_mem _)

/-- Every finite simple graph `G` on `Fin n` admits a canonical incidence-list representation. -/
def IncidenceListGraph.ofSimpleGraph {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    IncidenceListGraph n where
  neighbors u := (List.finRange n).filter fun v ↦ decide (G.Adj u v)

/-- `IncidenceListGraph.ofSimpleGraph G` validly represents `G`. -/
theorem IncidenceListGraph.represents_ofSimpleGraph {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : (IncidenceListGraph.ofSimpleGraph G).Represents G := by
  intro u
  refine ⟨(List.nodup_finRange n).filter _, fun v ↦ ?_⟩
  simp [IncidenceListGraph.ofSimpleGraph]

/-- The sum of all degree queries equals twice the number of edges of `G`. -/
theorem IncidenceListGraph.Represents.sum_degQuery_eq_twice_edges {n : ℕ}
    {A : IncidenceListGraph n} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hA : A.Represents G) :
    ∑ v : Fin n, A.degQuery v = 2 * #G.edgeFinset := by
  have hdeg : ∑ v : Fin n, A.degQuery v = ∑ v : Fin n, G.degree v :=
    Finset.sum_congr rfl fun v _ ↦ hA.degQuery_eq_degree v
  rw [hdeg, G.sum_degrees_eq_twice_card_edges]

end IncidenceListModel

section InducedDeg

variable {V : Type*}

/-- The degree `d_H(v)` of a vertex `v` in the subgraph of `G` induced by `H : Finset V`,
defined as the number of neighbors of `v` lying in `H`. -/
def inducedDeg (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) (v : V) : ℕ :=
  #(H.filter (G.Adj v))

/-- Cardinality characterization of `inducedDeg`. -/
theorem inducedDeg_eq_card_filter (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) (v : V) :
    inducedDeg G H v = #(H.filter (G.Adj v)) := by
  rfl

/-- `inducedDeg G H v` is monotone in the subset `H`. -/
@[gcongr]
theorem inducedDeg_mono {G : SimpleGraph V} [DecidableRel G.Adj] {H₁ H₂ : Finset V}
    (hsub : H₁ ⊆ H₂) (v : V) : inducedDeg G H₁ v ≤ inducedDeg G H₂ v :=
  Finset.card_le_card (Finset.filter_subset_filter _ hsub)

/-- `inducedDeg G H v` is bounded above by the full degree `G.degree v`. -/
theorem inducedDeg_le_degree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) (v : V) : inducedDeg G H v ≤ G.degree v := by
  rw [inducedDeg, ← G.card_neighborFinset_eq_degree]
  refine Finset.card_le_card fun w hw ↦ ?_
  rw [Finset.mem_filter] at hw
  exact (G.mem_neighborFinset v w).mpr hw.2

/-- In the full vertex set `Finset.univ`, `inducedDeg` equals `G.degree`. -/
@[simp]
theorem inducedDeg_univ [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    inducedDeg G Finset.univ v = G.degree v := by
  rw [inducedDeg, ← G.card_neighborFinset_eq_degree]
  congr 1
  ext w
  simp [G.mem_neighborFinset]

/-- `inducedDeg` in the empty set is zero. -/
@[simp]
theorem inducedDeg_empty (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    inducedDeg G ∅ v = 0 := by
  simp [inducedDeg]

/-- The number of neighbor indices `i : Fin (A.degQuery v)` whose neighbor lies in `H` equals
`inducedDeg G H v`. -/
theorem card_filter_neighborQuery_mem {n : ℕ} {A : IncidenceListGraph n}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hA : A.Represents G)
    (H : Finset (Fin n)) (v : Fin n) :
    #(Finset.univ.filter fun i : Fin (A.degQuery v) ↦ A.neighborQuery v i ∈ H) =
      inducedDeg G H v := by
  rw [inducedDeg]
  refine Finset.card_bij (fun i _ ↦ A.neighborQuery v i) (fun i hi ↦ ?_)
    (fun _ _ _ _ h ↦ hA.neighborQuery_injective v h) ?_
  · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2, hA.adj_neighborQuery v i⟩
  · intro w hw
    rcases Finset.mem_filter.mp hw with ⟨hwH, hadj⟩
    have hmem : w ∈ A.neighbors v := (hA.mem_neighbors_iff v w).mpr hadj
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmem
    refine ⟨⟨idx, hidx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hget⟩
    change (A.neighbors v)[idx] ∈ H
    rwa [hget]

end InducedDeg

section PinnedStep

variable {V : Type*} [DecidableEq V]

/-- One step of `P`-pinned `k`-core peeling: vertices in `P` are always kept, and vertices outside
`P` are kept iff they have at least `k` neighbors in `S`. -/
def pinnedKCoreStep (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset V) (k : ℕ)
    (S : Finset V) : Finset V :=
  (S ∩ P) ∪ (S.filter fun v ↦ k ≤ inducedDeg G S v)

/-- Membership characterization for `pinnedKCoreStep`. -/
theorem mem_pinnedKCoreStep_iff {G : SimpleGraph V} [DecidableRel G.Adj] {P S : Finset V}
    {k : ℕ} {v : V} :
    v ∈ pinnedKCoreStep G P k S ↔ v ∈ S ∧ (v ∈ P ∨ k ≤ inducedDeg G S v) := by
  simp only [pinnedKCoreStep, Finset.mem_union, Finset.mem_inter, Finset.mem_filter]
  tauto

/-- `pinnedKCoreStep` shrinks `S`. -/
theorem pinnedKCoreStep_subset (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset V) (k : ℕ)
    (S : Finset V) : pinnedKCoreStep G P k S ⊆ S :=
  fun _ hv ↦ (mem_pinnedKCoreStep_iff.mp hv).1

/-- `pinnedKCoreStep` is monotone in `S`. -/
theorem pinnedKCoreStep_mono (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset V) (k : ℕ)
    {S T : Finset V} (hST : S ⊆ T) : pinnedKCoreStep G P k S ⊆ pinnedKCoreStep G P k T := by
  intro v hv
  rcases mem_pinnedKCoreStep_iff.mp hv with ⟨hvS, hvP | hdeg⟩
  · exact mem_pinnedKCoreStep_iff.mpr ⟨hST hvS, Or.inl hvP⟩
  · exact mem_pinnedKCoreStep_iff.mpr ⟨hST hvS, Or.inr (hdeg.trans (inducedDeg_mono hST v))⟩

/-- Fixed-point characterization of `pinnedKCoreStep`. -/
theorem pinnedKCoreStep_eq_self_iff {G : SimpleGraph V} [DecidableRel G.Adj] {P S : Finset V}
    {k : ℕ} :
    pinnedKCoreStep G P k S = S ↔ ∀ v ∈ S, v ∉ P → k ≤ inducedDeg G S v := by
  constructor
  · intro h v hvS hvP
    rw [← h] at hvS
    rcases (mem_pinnedKCoreStep_iff.mp hvS).2 with hmem | hdeg
    · exact absurd hmem hvP
    · exact hdeg
  · intro h
    ext v
    rw [mem_pinnedKCoreStep_iff]
    constructor
    · exact fun hv ↦ hv.1
    · intro hvS
      refine ⟨hvS, ?_⟩
      by_cases hvP : v ∈ P
      · exact Or.inl hvP
      · exact Or.inr (h v hvS hvP)

private lemma card_pinnedKCoreStep_lt_of_ne {G : SimpleGraph V} [DecidableRel G.Adj]
    {P S : Finset V} {k : ℕ} (hne : pinnedKCoreStep G P k S ≠ S) :
    #(pinnedKCoreStep G P k S) < #S :=
  Finset.card_lt_card ⟨pinnedKCoreStep_subset G P k S, fun hsub ↦
    hne (pinnedKCoreStep_eq_self_iff.mpr fun v hv hvP ↦ by
      rcases (mem_pinnedKCoreStep_iff.mp (hsub hv)).2 with hmem | hdeg
      · exact absurd hmem hvP
      · exact hdeg)⟩

private lemma iterate_pinnedKCoreStep_eq_of_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    {P S : Finset V} {k t₀ : ℕ}
    (hfix : pinnedKCoreStep G P k ((pinnedKCoreStep G P k)^[t₀] S) =
      (pinnedKCoreStep G P k)^[t₀] S) :
    ∀ d : ℕ, (pinnedKCoreStep G P k)^[t₀ + d] S = (pinnedKCoreStep G P k)^[t₀] S
  | 0 => rfl
  | d + 1 => by
    rw [← Nat.add_assoc, Function.iterate_succ_apply',
      iterate_pinnedKCoreStep_eq_of_eq hfix d, hfix]

end PinnedStep

section PinnedAndKCore

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The finset of undirected edges of `G` having at least one endpoint in `S`. -/
def incidentEdges (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e ↦ ∃ v ∈ S, v ∈ e

/-- Membership characterization for `incidentEdges`. -/
theorem mem_incidentEdges_iff {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
    {e : Sym2 V} : e ∈ incidentEdges G S ↔ e ∈ G.edgeFinset ∧ ∃ v ∈ S, v ∈ e :=
  Finset.mem_filter

/-- The vertex set surviving `P`-pinned `k`-core peeling from `Finset.univ`. -/
def pinnedKCoreVerts (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset V) (k : ℕ) : Finset V :=
  (pinnedKCoreStep G P k)^[Fintype.card V] Finset.univ

/-- Iterate characterization of `pinnedKCoreVerts`. -/
theorem pinnedKCoreVerts_eq_iterate (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset V)
    (k : ℕ) :
    pinnedKCoreVerts G P k = (pinnedKCoreStep G P k)^[Fintype.card V] Finset.univ := by
  rfl

/-- The vertex set of the `k`-core of `G` (maximal induced subgraph of minimum degree at least `k`),
defined as `pinnedKCoreVerts G ∅ k`. -/
def kCoreVerts (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : Finset V :=
  pinnedKCoreVerts G ∅ k

/-- `pinnedKCoreVerts G P k` is a fixed point of `pinnedKCoreStep G P k`. -/
theorem pinnedKCoreStep_pinnedKCoreVerts (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finset V) (k : ℕ) :
    pinnedKCoreStep G P k (pinnedKCoreVerts G P k) = pinnedKCoreVerts G P k := by
  by_contra hne
  have hchain : ∀ t ≤ Fintype.card V,
      #((pinnedKCoreStep G P k)^[t] Finset.univ) + t ≤ Fintype.card V := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      have ih' := ih (Nat.le_of_succ_le ht)
      have hne_t : pinnedKCoreStep G P k ((pinnedKCoreStep G P k)^[t] Finset.univ) ≠
          (pinnedKCoreStep G P k)^[t] Finset.univ := fun hfix ↦ by
        have heq := iterate_pinnedKCoreStep_eq_of_eq hfix (Fintype.card V - t)
        rw [Nat.add_sub_of_le (Nat.le_of_succ_le ht)] at heq
        exact hne (by rw [pinnedKCoreVerts, heq, hfix])
      have hlt := card_pinnedKCoreStep_lt_of_ne hne_t
      rw [Function.iterate_succ_apply']
      omega
  have hlast := hchain (Fintype.card V) le_rfl
  have hlt := card_pinnedKCoreStep_lt_of_ne hne
  rw [pinnedKCoreVerts] at hlt
  omega

/-- Every unpinned vertex surviving in `pinnedKCoreVerts G P k` has at least `k` neighbors inside
`pinnedKCoreVerts G P k`. -/
theorem le_inducedDeg_pinnedKCoreVerts (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finset V) (k : ℕ) {v : V} (hv : v ∈ pinnedKCoreVerts G P k) (hvP : v ∉ P) :
    k ≤ inducedDeg G (pinnedKCoreVerts G P k) v :=
  pinnedKCoreStep_eq_self_iff.mp (pinnedKCoreStep_pinnedKCoreVerts G P k) v hv hvP

/-- Maximality of `pinnedKCoreVerts G P k`: any finset `S` whose unpinned vertices all have
induced degree at least `k` in `S` is contained in `pinnedKCoreVerts G P k`. -/
theorem subset_pinnedKCoreVerts_of_minDegree {G : SimpleGraph V} [DecidableRel G.Adj]
    {P S : Finset V} {k : ℕ} (hmin : ∀ v ∈ S, v ∉ P → k ≤ inducedDeg G S v) :
    S ⊆ pinnedKCoreVerts G P k := by
  have hit : ∀ t : ℕ, S ⊆ (pinnedKCoreStep G P k)^[t] Finset.univ := fun t ↦ by
    induction t with
    | zero => exact Finset.subset_univ S
    | succ t ih =>
      rw [Function.iterate_succ_apply', ← pinnedKCoreStep_eq_self_iff.mpr hmin]
      exact pinnedKCoreStep_mono G P k ih
  exact hit (Fintype.card V)

/-- Every vertex in `kCoreVerts G k` has at least `k` neighbors inside `kCoreVerts G k`. -/
theorem le_inducedDeg_kCoreVerts (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) {v : V}
    (hv : v ∈ kCoreVerts G k) : k ≤ inducedDeg G (kCoreVerts G k) v :=
  le_inducedDeg_pinnedKCoreVerts G ∅ k hv (Finset.notMem_empty v)

/-- Maximality of `kCoreVerts G k`: every vertex finset `S` whose induced subgraph has minimum
degree at least `k` is contained in `kCoreVerts G k`. -/
theorem subset_kCoreVerts_of_minDegree {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} {S : Finset V} (hmin : ∀ v ∈ S, k ≤ inducedDeg G S v) :
    S ⊆ kCoreVerts G k :=
  subset_pinnedKCoreVerts_of_minDegree fun v hv _ ↦ hmin v hv

/-- The `0`-core equals `Finset.univ`. -/
@[simp]
theorem kCoreVerts_zero_eq_univ (G : SimpleGraph V) [DecidableRel G.Adj] :
    kCoreVerts G 0 = Finset.univ :=
  Finset.Subset.antisymm (Finset.subset_univ _)
    (subset_kCoreVerts_of_minDegree fun _ _ ↦ Nat.zero_le _)

/-- `pinnedKCoreVerts` always contains `P`. -/
theorem subset_pinnedKCoreVerts (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset V) (k : ℕ) :
    P ⊆ pinnedKCoreVerts G P k :=
  subset_pinnedKCoreVerts_of_minDegree fun _ hv hvP ↦ absurd hv hvP

/-- `pinnedKCoreVerts` always contains `kCoreVerts G k`. -/
theorem kCoreVerts_subset_pinnedKCoreVerts (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finset V) (k : ℕ) : kCoreVerts G k ⊆ pinnedKCoreVerts G P k :=
  subset_pinnedKCoreVerts_of_minDegree fun _ hv _ ↦ le_inducedDeg_kCoreVerts G k hv

/-- `pinnedKCoreVerts` is antitone in `k`. -/
theorem pinnedKCoreVerts_anti (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset V)
    {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) : pinnedKCoreVerts G P k₂ ⊆ pinnedKCoreVerts G P k₁ :=
  subset_pinnedKCoreVerts_of_minDegree fun _ hv hvP ↦
    h.trans (le_inducedDeg_pinnedKCoreVerts G P k₂ hv hvP)

/-- `kCoreVerts` is antitone in `k`. -/
theorem kCoreVerts_anti (G : SimpleGraph V) [DecidableRel G.Adj] {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    kCoreVerts G k₂ ⊆ kCoreVerts G k₁ :=
  pinnedKCoreVerts_anti G ∅ h

/-- Every vertex in `kCoreVerts G k` has degree at least `k` in `G`. -/
theorem le_degree_of_mem_kCoreVerts {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {v : V}
    (hv : v ∈ kCoreVerts G k) : k ≤ G.degree v :=
  (le_inducedDeg_kCoreVerts G k hv).trans (inducedDeg_le_degree G (kCoreVerts G k) v)

/-- Peeling edge bound: during `k`-core peeling of any graph `G`, the edges incident to removed
vertices `Finset.univ \ kCoreVerts G k` number at most
`(k - 1) * #(Finset.univ \ kCoreVerts G k)`. -/
private theorem card_incidentEdges_iterate_le (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    ∀ t : ℕ, #(incidentEdges G (Finset.univ \ (pinnedKCoreStep G ∅ k)^[t] Finset.univ)) ≤
      (k - 1) * #(Finset.univ \ (pinnedKCoreStep G ∅ k)^[t] Finset.univ)
  | 0 => by simp [incidentEdges]
  | t + 1 => by
    let S : Finset V := (pinnedKCoreStep G ∅ k)^[t] Finset.univ
    let S' : Finset V := pinnedKCoreStep G ∅ k S
    have hstep : (pinnedKCoreStep G ∅ k)^[t + 1] Finset.univ = S' :=
      Function.iterate_succ_apply' _ _ _
    rw [hstep]
    have hS'sub : S' ⊆ S := pinnedKCoreStep_subset G ∅ k S
    have hcompl_eq : Finset.univ \ S' = (Finset.univ \ S) ∪ (S \ S') := by
      ext v
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]
      by_cases hvS : v ∈ S <;> tauto
    have hdisj : Disjoint (Finset.univ \ S) (S \ S') :=
      Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ (Finset.mem_sdiff.mp h₁).2 (Finset.mem_sdiff.mp h₂).1
    have hcard_split :
        #(Finset.univ \ S') = #(Finset.univ \ S) + #(S \ S') := by
      rw [hcompl_eq, Finset.card_union_of_disjoint hdisj]
    let E₁ := incidentEdges G (Finset.univ \ S)
    let E₂ := (incidentEdges G (Finset.univ \ S')) \ E₁
    have hsub_union : incidentEdges G (Finset.univ \ S') ⊆ E₁ ∪ E₂ := fun e he ↦ by
      by_cases he₁ : e ∈ E₁
      · exact Finset.mem_union_left _ he₁
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨he, he₁⟩)
    have hE₂_bound : #E₂ ≤ (k - 1) * #(S \ S') := by
      let P : Finset ((v : V) × V) := (S \ S').sigma fun v ↦ S.filter (G.Adj v)
      have hcard_E₂_le_P : #E₂ ≤ #P := by
        refine Finset.card_le_card_of_surjOn (fun p ↦ s(p.1, p.2)) ?_
        intro e he
        rcases Finset.mem_sdiff.mp he with ⟨he', he₁⟩
        rcases mem_incidentEdges_iff.mp he' with ⟨heG, v, hvS', hve⟩
        have hvS : v ∈ S := by
          by_contra hvnot
          exact he₁ (mem_incidentEdges_iff.mpr ⟨heG, v, Finset.mem_sdiff.mpr
            ⟨Finset.mem_univ v, hvnot⟩, hve⟩)
        have hvnotS' : v ∉ S' := (Finset.mem_sdiff.mp hvS').2
        induction e with
        | h a b =>
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at heG
          rcases Sym2.mem_iff.mp hve with rfl | rfl
          · have hbS : b ∈ S := by
              by_contra hbnot
              exact he₁ (mem_incidentEdges_iff.mpr ⟨SimpleGraph.mem_edgeFinset.mpr heG, b,
                Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hbnot⟩, Sym2.mem_mk_right _ b⟩)
            exact ⟨⟨_, b⟩, Finset.mem_sigma.mpr ⟨Finset.mem_sdiff.mpr ⟨hvS, hvnotS'⟩,
              Finset.mem_filter.mpr ⟨hbS, heG⟩⟩, rfl⟩
          · have haS : a ∈ S := by
              by_contra hanot
              exact he₁ (mem_incidentEdges_iff.mpr ⟨SimpleGraph.mem_edgeFinset.mpr heG, a,
                Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, hanot⟩, Sym2.mem_mk_left a _⟩)
            exact ⟨⟨_, a⟩, Finset.mem_sigma.mpr ⟨Finset.mem_sdiff.mpr ⟨hvS, hvnotS'⟩,
              Finset.mem_filter.mpr ⟨haS, heG.symm⟩⟩, Sym2.eq_swap⟩
      have hP_le : #P ≤ (k - 1) * #(S \ S') := by
        rw [Finset.card_sigma]
        calc ∑ v ∈ S \ S', #(S.filter (G.Adj v))
            ≤ ∑ _ ∈ S \ S', (k - 1) := Finset.sum_le_sum fun v hv ↦ by
              have hnot : ¬ (k ≤ inducedDeg G S v) := fun hk ↦
                (Finset.mem_sdiff.mp hv).2
                  (mem_pinnedKCoreStep_iff.mpr ⟨(Finset.mem_sdiff.mp hv).1, Or.inr hk⟩)
              rw [inducedDeg] at hnot
              omega
          _ = (k - 1) * #(S \ S') := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      exact hcard_E₂_le_P.trans hP_le
    calc #(incidentEdges G (Finset.univ \ S'))
        ≤ #(E₁ ∪ E₂) := Finset.card_le_card hsub_union
      _ ≤ #E₁ + #E₂ := Finset.card_union_le _ _
      _ ≤ (k - 1) * #(Finset.univ \ S) + (k - 1) * #(S \ S') :=
          Nat.add_le_add (card_incidentEdges_iterate_le G k t) hE₂_bound
      _ = (k - 1) * #(Finset.univ \ S') := by rw [← Nat.mul_add, hcard_split]

/-- Peeling edge bound for the complement of `kCoreVerts G k`. -/
theorem card_incidentEdges_compl_kCoreVerts_le (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    #(incidentEdges G (Finset.univ \ kCoreVerts G k)) ≤
      (k - 1) * #(Finset.univ \ kCoreVerts G k) :=
  card_incidentEdges_iterate_le G k (Fintype.card V)

/-- Core levels for a vertex `v` are always nonempty (`0` is included). -/
private theorem coreLevels_nonempty (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    ((Finset.range (Fintype.card V + 1)).filter fun k ↦ v ∈ kCoreVerts G k).Nonempty :=
  ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _), by
    rw [kCoreVerts_zero_eq_univ]; exact Finset.mem_univ v⟩⟩

/-- The *core number* `c(v)` of a vertex `v` in a finite simple graph `G`: the largest `k : ℕ`
for which `v` lies in `kCoreVerts G k`. -/
def coreNumber (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : ℕ :=
  ((Finset.range (Fintype.card V + 1)).filter fun k ↦ v ∈ kCoreVerts G k).max'
    (coreLevels_nonempty G v)

/-- Every vertex lies in `kCoreVerts G (coreNumber G v)`. -/
theorem mem_kCoreVerts_coreNumber (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    v ∈ kCoreVerts G (coreNumber G v) :=
  (Finset.mem_filter.mp (Finset.max'_mem _ (coreLevels_nonempty G v))).2

/-- Characterization of core numbers: `k ≤ coreNumber G v` if and only if `v ∈ kCoreVerts G k`. -/
theorem le_coreNumber_iff (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} {v : V} :
    k ≤ coreNumber G v ↔ v ∈ kCoreVerts G k := by
  constructor
  · intro hk
    exact kCoreVerts_anti G hk (mem_kCoreVerts_coreNumber G v)
  · intro hv
    have hklt : k < Fintype.card V + 1 := by
      have hdeg := le_degree_of_mem_kCoreVerts hv
      have hlt := G.degree_lt_card_verts v
      omega
    exact Finset.le_max' _ k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hklt, hv⟩)

/-- The core number of a vertex is bounded above by its degree in `G`. -/
theorem coreNumber_le_degree (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    coreNumber G v ≤ G.degree v :=
  le_degree_of_mem_kCoreVerts (mem_kCoreVerts_coreNumber G v)

/-- The core number of a vertex is strictly less than `Fintype.card V`. -/
theorem coreNumber_lt_card (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    coreNumber G v < Fintype.card V :=
  lt_of_le_of_lt (coreNumber_le_degree G v) (G.degree_lt_card_verts v)

/-- If every vertex in a finset `S` has induced degree at least `k` inside `S`, then every vertex
in `S` has core number at least `k`. -/
theorem le_coreNumber_of_forall_inducedDeg {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {k : ℕ} (hS : ∀ v ∈ S, k ≤ inducedDeg G S v) {v : V} (hv : v ∈ S) :
    k ≤ coreNumber G v :=
  (le_coreNumber_iff G).mpr (subset_kCoreVerts_of_minDegree hS hv)

/-- Equivalence between degeneracy bound and emptiness of the `(d + 1)`-core:
`G.degeneracy ≤ d` if and only if `kCoreVerts G (d + 1) = ∅`. -/
theorem degeneracy_le_iff_kCoreVerts_succ_eq_empty (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) : G.degeneracy ≤ d ↔ kCoreVerts G (d + 1) = ∅ := by
  rw [G.degeneracy_le_iff_of_finite, G.isSubgraphDegenerate_iff_forall_induce]
  have hdeg_ind : ∀ (S : Finset V) (v : (S : Set V)),
      (G.induce (S : Set V)).degree v = inducedDeg G S v.1 := by
    intro S v
    classical
    rw [inducedDeg, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun w _ ↦ w.1) (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h) ?_
    · rw [SimpleGraph.mem_neighborFinset] at hw
      exact Finset.mem_filter.mpr ⟨w.2, hw⟩
    · intro w hw
      rcases Finset.mem_filter.mp hw with ⟨hwS, hadj⟩
      exact ⟨⟨w, hwS⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj, rfl⟩
  constructor
  · intro hdeg
    by_contra hne
    have hnonempty : (kCoreVerts G (d + 1)).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
    obtain ⟨v, hv⟩ := hdeg (kCoreVerts G (d + 1)) hnonempty
    rw [hdeg_ind] at hv
    have hle := le_inducedDeg_kCoreVerts G (d + 1) v.2
    omega
  · intro hempty S hSne
    by_contra hnot
    push Not at hnot
    have hmin : ∀ v ∈ S, d + 1 ≤ inducedDeg G S v := by
      intro v hv
      have hlt := hnot ⟨v, hv⟩
      rw [hdeg_ind] at hlt
      exact hlt
    have hsub : S ⊆ kCoreVerts G (d + 1) := subset_kCoreVerts_of_minDegree hmin
    rw [hempty] at hsub
    obtain ⟨v, hv⟩ := hSne
    exact Finset.notMem_empty v (hsub hv)

/-- Characterization of `G.degeneracy` via core numbers: `G.degeneracy ≤ d` if and only if every
vertex has core number at most `d`. -/
theorem degeneracy_le_iff_forall_coreNumber_le (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) :
    G.degeneracy ≤ d ↔ ∀ v : V, coreNumber G v ≤ d := by
  rw [degeneracy_le_iff_kCoreVerts_succ_eq_empty]
  constructor
  · intro hempty v
    by_contra hgt
    have hmem : v ∈ kCoreVerts G (d + 1) := (le_coreNumber_iff G).mp (by omega)
    rw [hempty] at hmem
    exact Finset.notMem_empty v hmem
  · intro hall
    ext v
    simp only [Finset.notMem_empty, iff_false]
    intro hv
    have := (le_coreNumber_iff G).mpr hv
    have := hall v
    omega

/-- **Preliminaries identity (Section 2, `main.tex:141`)**: the degeneracy of a finite simple graph
equals the maximum core number over all vertices. -/
theorem degeneracy_eq_sup_coreNumber (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.degeneracy = Finset.univ.sup (coreNumber G) := by
  refine le_antisymm ?_ ?_
  · rw [degeneracy_le_iff_forall_coreNumber_le]
    exact fun v ↦ Finset.le_sup (f := coreNumber G) (Finset.mem_univ v)
  · refine Finset.sup_le fun v _ ↦ ?_
    exact (degeneracy_le_iff_forall_coreNumber_le G G.degeneracy).mp le_rfl v

/-- Every vertex has core number at most `G.degeneracy`. -/
theorem coreNumber_le_degeneracy (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    coreNumber G v ≤ G.degeneracy :=
  (degeneracy_le_iff_forall_coreNumber_le G G.degeneracy).mp le_rfl v

/-- On a nonempty finite graph, there exists a vertex whose core number equals `G.degeneracy`. -/
theorem exists_coreNumber_eq_degeneracy [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ v : V, coreNumber G v = G.degeneracy := by
  obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (coreNumber G)
  exact ⟨v, by rw [degeneracy_eq_sup_coreNumber, hv]⟩

/-- On a nonempty finite graph, the `G.degeneracy`-core is nonempty. -/
theorem kCoreVerts_degeneracy_nonempty [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (kCoreVerts G G.degeneracy).Nonempty := by
  obtain ⟨v, hv⟩ := exists_coreNumber_eq_degeneracy G
  exact ⟨v, (le_coreNumber_iff G).mp hv.ge⟩

/-- Every endpoint of an edge in `G` has core number at least `1`. -/
theorem one_le_coreNumber_of_adj {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V}
    (hadj : G.Adj u v) : 1 ≤ coreNumber G u := by
  refine le_coreNumber_of_forall_inducedDeg (S := {u, v}) ?_ (Finset.mem_insert_self u {v})
  intro w hw
  rcases Finset.mem_insert.mp hw with rfl | hw'
  · exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr
      ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self v), hadj⟩⟩
  · rw [Finset.mem_singleton.mp hw']
    exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr
      ⟨Finset.mem_insert_self u {v}, hadj.symm⟩⟩

/-- **Key pinned-peeling preservation lemma**: if every pinned vertex `u ∈ P` has true core number
at least `k`, then `pinnedKCoreVerts G P k = kCoreVerts G k`. -/
theorem pinnedKCoreVerts_eq_kCoreVerts_of_forall_le (G : SimpleGraph V) [DecidableRel G.Adj]
    {P : Finset V} {k : ℕ} (hP : ∀ u ∈ P, k ≤ coreNumber G u) :
    pinnedKCoreVerts G P k = kCoreVerts G k := by
  refine Finset.Subset.antisymm ?_ (kCoreVerts_subset_pinnedKCoreVerts G P k)
  let M : Finset V := kCoreVerts G k ∪ pinnedKCoreVerts G P k
  have hM : M ⊆ kCoreVerts G k := by
    refine subset_kCoreVerts_of_minDegree fun v hv ↦ ?_
    rcases Finset.mem_union.mp hv with hvK | hvPin
    · exact (le_inducedDeg_kCoreVerts G k hvK).trans
        (inducedDeg_mono Finset.subset_union_left v)
    · by_cases hvP : v ∈ P
      · have hvk : v ∈ kCoreVerts G k := (le_coreNumber_iff G).mp (hP v hvP)
        exact (le_inducedDeg_kCoreVerts G k hvk).trans
          (inducedDeg_mono Finset.subset_union_left v)
      · exact (le_inducedDeg_pinnedKCoreVerts G P k hvPin hvP).trans
          (inducedDeg_mono Finset.subset_union_right v)
  exact Finset.subset_union_right.trans hM

private theorem pinnedCoreLevels_nonempty (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finset V) (v : V) :
    ((Finset.range (Fintype.card V + 1)).filter fun k ↦ v ∈ pinnedKCoreVerts G P k).Nonempty :=
  ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _),
    kCoreVerts_subset_pinnedKCoreVerts G P 0 (by
      rw [kCoreVerts_zero_eq_univ]; exact Finset.mem_univ v)⟩⟩

/-- The `P`-pinned peeling core number of a vertex `v`: the largest `k ≤ Fintype.card V` for
which `v ∈ pinnedKCoreVerts G P k`. -/
def pinnedCoreNumber (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset V) (v : V) : ℕ :=
  ((Finset.range (Fintype.card V + 1)).filter fun k ↦ v ∈ pinnedKCoreVerts G P k).max'
    (pinnedCoreLevels_nonempty G P v)

/-- Characterization of `pinnedCoreNumber` for `k ≤ Fintype.card V`. -/
theorem le_pinnedCoreNumber_iff (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset V)
    {k : ℕ} (hk : k ≤ Fintype.card V) {v : V} :
    k ≤ pinnedCoreNumber G P v ↔ v ∈ pinnedKCoreVerts G P k := by
  constructor
  · intro hle
    have hmem := (Finset.mem_filter.mp (Finset.max'_mem _ (pinnedCoreLevels_nonempty G P v))).2
    exact pinnedKCoreVerts_anti G P hle hmem
  · intro hv
    exact Finset.le_max' _ k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hv⟩)

/-- For any vertex `v`, `pinnedCoreNumber G P v ≤ Fintype.card V`. -/
theorem pinnedCoreNumber_le_card (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset V) (v : V) :
    pinnedCoreNumber G P v ≤ Fintype.card V := by
  have hlt := Finset.mem_range.mp
    (Finset.mem_filter.mp (Finset.max'_mem _ (pinnedCoreLevels_nonempty G P v))).1
  rw [pinnedCoreNumber]
  omega

/-- Pinning vertices never decreases any vertex's core number. -/
theorem coreNumber_le_pinnedCoreNumber (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finset V) (v : V) : coreNumber G v ≤ pinnedCoreNumber G P v :=
  (le_pinnedCoreNumber_iff G P (coreNumber_lt_card G v).le).mpr
    (kCoreVerts_subset_pinnedKCoreVerts G P _ (mem_kCoreVerts_coreNumber G v))

/-- With `P = ∅`, `pinnedCoreNumber` equals `coreNumber`. -/
theorem pinnedCoreNumber_empty (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    pinnedCoreNumber G ∅ v = coreNumber G v := by
  refine le_antisymm ?_ (coreNumber_le_pinnedCoreNumber G ∅ v)
  have hmem := (le_pinnedCoreNumber_iff G ∅ (pinnedCoreNumber_le_card G ∅ v)).mp le_rfl
  exact (le_coreNumber_iff G).mpr hmem

/-- **Exact low-core recovery under pinned peeling (Section 8.2, Lemma 13 part 1)**: if every
pinned vertex `u ∈ P` has true core number at least `t`, then every vertex `v` whose pinned core
number is at most `t` receives its exact true core number `coreNumber G v`. -/
theorem pinnedCoreNumber_eq_of_le (G : SimpleGraph V) [DecidableRel G.Adj]
    {P : Finset V} {t : ℝ} (hP : ∀ u ∈ P, t ≤ (coreNumber G u : ℝ))
    {v : V} (hv : (pinnedCoreNumber G P v : ℝ) ≤ t) :
    pinnedCoreNumber G P v = coreNumber G v := by
  refine le_antisymm ?_ (coreNumber_le_pinnedCoreNumber G P v)
  set k := pinnedCoreNumber G P v
  have hPk : ∀ u ∈ P, k ≤ coreNumber G u := fun u hu ↦ by
    have : (k : ℝ) ≤ (coreNumber G u : ℝ) := hv.trans (hP u hu)
    exact_mod_cast this
  have hmem : v ∈ pinnedKCoreVerts G P k :=
    (le_pinnedCoreNumber_iff G P (pinnedCoreNumber_le_card G P v)).mp le_rfl
  rw [pinnedKCoreVerts_eq_kCoreVerts_of_forall_le G hPk] at hmem
  exact (le_coreNumber_iff G).mpr hmem

/-- **High-core lower bound under pinned peeling (Section 8.2, Lemma 13 part 2)**: if every pinned
vertex `u ∈ P` has true core number at least `t`, then every vertex `v` whose pinned core number is
strictly greater than `t` has true core number at least `t`. -/
theorem le_coreNumber_of_lt_pinnedCoreNumber (G : SimpleGraph V) [DecidableRel G.Adj]
    {P : Finset V} {t : ℝ} (hP : ∀ u ∈ P, t ≤ (coreNumber G u : ℝ))
    {v : V} (hv : t < (pinnedCoreNumber G P v : ℝ)) :
    t ≤ (coreNumber G v : ℝ) := by
  let k : ℕ := Nat.ceil t
  have htk : t ≤ (k : ℝ) := Nat.le_ceil t
  have hk_le_pin : k ≤ pinnedCoreNumber G P v := Nat.ceil_le.mpr hv.le
  have hk_le_card : k ≤ Fintype.card V := hk_le_pin.trans (pinnedCoreNumber_le_card G P v)
  have hPk : ∀ u ∈ P, k ≤ coreNumber G u := fun u hu ↦ Nat.ceil_le.mpr (hP u hu)
  have hmem : v ∈ pinnedKCoreVerts G P k :=
    (le_pinnedCoreNumber_iff G P hk_le_card).mp hk_le_pin
  rw [pinnedKCoreVerts_eq_kCoreVerts_of_forall_le G hPk] at hmem
  have hk_le_c : k ≤ coreNumber G v := (le_coreNumber_iff G).mpr hmem
  exact htk.trans (Nat.cast_le.mpr hk_le_c)

end PinnedAndKCore

section HIndexBound

/-- **Section 6 (Lower Starting Threshold, $h$-index upper bound, `main.tex:423`)**: if at most
`d + 1` vertices have degree at least `d + 1`, then `G.degeneracy ≤ d`. -/
theorem degeneracy_le_of_card_degree_ge_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ}
    (h : #(Finset.univ.filter fun v ↦ d + 1 ≤ G.degree v) ≤ d + 1) :
    G.degeneracy ≤ d := by
  classical
  rw [degeneracy_le_iff_kCoreVerts_succ_eq_empty]
  by_contra hne
  obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  have hsub : kCoreVerts G (d + 1) ⊆ Finset.univ.filter fun w ↦ d + 1 ≤ G.degree w := by
    intro w hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, le_degree_of_mem_kCoreVerts hw⟩
  have hneigh_sub : (kCoreVerts G (d + 1)).filter (G.Adj v) ⊆
      (kCoreVerts G (d + 1)).erase v := by
    intro w hw
    rcases Finset.mem_filter.mp hw with ⟨hwk, hadj⟩
    exact Finset.mem_erase.mpr ⟨hadj.ne', hwk⟩
  have hcard1 : d + 1 ≤ #((kCoreVerts G (d + 1)).erase v) :=
    (le_inducedDeg_kCoreVerts G (d + 1) hv).trans (Finset.card_le_card hneigh_sub)
  have hcard2 : #((kCoreVerts G (d + 1)).erase v) + 1 = #(kCoreVerts G (d + 1)) :=
    Finset.card_erase_add_one hv
  have hcard3 : #(kCoreVerts G (d + 1)) ≤ #(Finset.univ.filter fun w ↦ d + 1 ≤ G.degree w) :=
    Finset.card_le_card hsub
  omega

end HIndexBound

section OutCoreLemmas

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The `k`-shell `core(k)` of `G`: the set of vertices with core number exactly `k`. -/
def coreShell (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : Finset V :=
  Finset.univ.filter fun v ↦ coreNumber G v = k

/-- The set `outcore(k)` of undirected edges of `G` having one endpoint in `core(k)` and the
other endpoint in `⋃_{i ≥ k} core(i)` (equivalently, edges whose minimum endpoint core number
equals `k`). -/
def outCoreEdges (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e ↦
    (∃ u ∈ coreShell G k, u ∈ e) ∧ ∀ w ∈ e, k ≤ coreNumber G w

/-- Membership characterization for `coreShell`. -/
theorem mem_coreShell_iff {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {v : V} :
    v ∈ coreShell G k ↔ coreNumber G v = k := by
  simp [coreShell]

/-- `coreShell G k` equals `kCoreVerts G k \ kCoreVerts G (k + 1)`. -/
theorem coreShell_eq_kCoreVerts_sdiff (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    coreShell G k = kCoreVerts G k \ kCoreVerts G (k + 1) := by
  ext v
  simp only [mem_coreShell_iff, Finset.mem_sdiff, ← le_coreNumber_iff G]
  omega

/-- The `(k + 1)`-core of the induced subgraph on `kCoreVerts G k` coincides with
`kCoreVerts G (k + 1)`. -/
private theorem kCoreVerts_induce_eq (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    (kCoreVerts (G.induce (kCoreVerts G k : Set V)) (k + 1)).map (Function.Embedding.subtype _) =
      kCoreVerts G (k + 1) := by
  refine Finset.Subset.antisymm ?_ ?_
  · refine subset_kCoreVerts_of_minDegree fun v hv ↦ ?_
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hv
    have hdeg := le_inducedDeg_kCoreVerts (G.induce (kCoreVerts G k : Set V)) (k + 1) hu
    refine hdeg.trans ?_
    refine Finset.card_le_card_of_injOn Subtype.val (fun w hw ↦ ?_)
      (fun _ _ _ _ h ↦ Subtype.ext h)
    rcases Finset.mem_filter.mp hw with ⟨hwmem, hadj⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨w, hwmem, rfl⟩, hadj⟩
  · intro v hv
    have hvk : v ∈ kCoreVerts G k := kCoreVerts_anti G (Nat.le_succ k) hv
    refine Finset.mem_map.mpr ⟨⟨v, hvk⟩, ?_, rfl⟩
    let S : Finset (kCoreVerts G k) :=
      Finset.univ.filter fun u ↦ u.1 ∈ kCoreVerts G (k + 1)
    have hsub : S ⊆ kCoreVerts (G.induce (kCoreVerts G k : Set V)) (k + 1) := by
      refine subset_kCoreVerts_of_minDegree fun u hu ↦ ?_
      have hu1 : u.1 ∈ kCoreVerts G (k + 1) := (Finset.mem_filter.mp hu).2
      have hdeg := le_inducedDeg_kCoreVerts G (k + 1) hu1
      refine hdeg.trans ?_
      refine Finset.card_le_card_of_surjOn Subtype.val ?_
      intro w hw
      rcases Finset.mem_filter.mp hw with ⟨hw1, hadj⟩
      have hwk : w ∈ kCoreVerts G k := kCoreVerts_anti G (Nat.le_succ k) hw1
      refine ⟨⟨w, hwk⟩, ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw1⟩, hadj⟩
    exact hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)

/-- **Lemma `lem:outcore` (Section 5.2, `main.tex:371-378`)**: the number of undirected edges in
`outcore(k)` is at most `k * |core(k)|`. -/
theorem card_outCoreEdges_le (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    #(outCoreEdges G k) ≤ k * #(coreShell G k) := by
  let S_compl : Finset (kCoreVerts G k) :=
    Finset.univ \ kCoreVerts (G.induce (kCoreVerts G k : Set V)) (k + 1)
  have hbound :=
    card_incidentEdges_compl_kCoreVerts_le (G.induce (kCoreVerts G k : Set V)) (k + 1)
  simp only [Nat.add_sub_cancel] at hbound
  have hcard_compl : S_compl.card = #(coreShell G k) := by
    rw [coreShell_eq_kCoreVerts_sdiff]
    have hmap := kCoreVerts_induce_eq G k
    refine Finset.card_bij (fun u _ ↦ u.1) (fun u hu ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h) ?_
    · rw [Finset.mem_sdiff] at hu ⊢
      refine ⟨u.2, fun hu1 ↦ hu.2 ?_⟩
      rw [← hmap] at hu1
      obtain ⟨w, hw, heq⟩ := Finset.mem_map.mp hu1
      exact Subtype.ext heq ▸ hw
    · intro v hv
      rw [Finset.mem_sdiff] at hv
      refine ⟨⟨v, hv.1⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem ↦ hv.2 ?_⟩, rfl⟩
      rw [← hmap]
      exact Finset.mem_map.mpr ⟨⟨v, hv.1⟩, hmem, rfl⟩
  have hcard_edges :
      #(outCoreEdges G k) ≤ #(incidentEdges (G.induce (kCoreVerts G k : Set V)) S_compl) := by
    have hmap := kCoreVerts_induce_eq G k
    refine Finset.card_le_card_of_surjOn (Sym2.map Subtype.val) ?_
    intro e he
    rcases Finset.mem_filter.mp he with ⟨heG, ⟨u, hu_shell, hue⟩, hall⟩
    induction e with
    | h a b =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at heG
      have hak : a ∈ kCoreVerts G k :=
        (le_coreNumber_iff G).mp (hall a (Sym2.mem_mk_left a b))
      have hbk : b ∈ kCoreVerts G k :=
        (le_coreNumber_iff G).mp (hall b (Sym2.mem_mk_right a b))
      have hu_not1 : u ∉ kCoreVerts G (k + 1) := by
        rw [coreShell_eq_kCoreVerts_sdiff, Finset.mem_sdiff] at hu_shell
        exact hu_shell.2
      have huk : u ∈ kCoreVerts G k := by
        rw [coreShell_eq_kCoreVerts_sdiff, Finset.mem_sdiff] at hu_shell
        exact hu_shell.1
      refine ⟨s(⟨a, hak⟩, ⟨b, hbk⟩), ?_, by simp⟩
      change s(⟨a, hak⟩, ⟨b, hbk⟩) ∈ incidentEdges (G.induce (kCoreVerts G k : Set V)) S_compl
      rw [mem_incidentEdges_iff]
      refine ⟨SimpleGraph.mem_edgeFinset.mpr heG, ⟨u, huk⟩, ?_, ?_⟩
      · refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem ↦ hu_not1 ?_⟩
        rw [← hmap]
        exact Finset.mem_map.mpr ⟨⟨u, huk⟩, hmem, rfl⟩
      · rcases Sym2.mem_iff.mp hue with rfl | rfl
        · exact Sym2.mem_mk_left _ _
        · exact Sym2.mem_mk_right _ _
  calc #(outCoreEdges G k)
      ≤ #(incidentEdges (G.induce (kCoreVerts G k : Set V)) S_compl) := hcard_edges
    _ ≤ k * S_compl.card := hbound
    _ = k * #(coreShell G k) := by rw [hcard_compl]

/-- **Lemma `lem:corenolabel` (Section 5.2, `main.tex:382-385`)**: the number of undirected edges
incident to nodes with core value at most `k` is at most `k * |{v | c(v) ≤ k}|`. -/
theorem card_incidentEdges_coreNumber_le (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    #(incidentEdges G (Finset.univ.filter fun v ↦ coreNumber G v ≤ k)) ≤
      k * #(Finset.univ.filter fun v ↦ coreNumber G v ≤ k) := by
  have heq : (Finset.univ.filter fun v ↦ coreNumber G v ≤ k) =
      Finset.univ \ kCoreVerts G (k + 1) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      ← le_coreNumber_iff G]
    omega
  rw [heq]
  simpa only [Nat.add_sub_cancel] using card_incidentEdges_compl_kCoreVerts_le G (k + 1)

/-- The edges of `G` partition into `outCoreEdges G k` for `1 ≤ k ≤ Fintype.card V`. -/
theorem edgeFinset_eq_biUnion_outCoreEdges (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.edgeFinset =
      (Finset.Icc 1 (Fintype.card V)).biUnion (outCoreEdges G) := by
  ext e
  constructor
  · intro he
    induction e with
    | h u v =>
      have hadj : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he
      let k := min (coreNumber G u) (coreNumber G v)
      have hk1 : 1 ≤ k := le_min (one_le_coreNumber_of_adj hadj)
        (one_le_coreNumber_of_adj hadj.symm)
      have hkle : k ≤ Fintype.card V :=
        (min_le_left _ _).trans (coreNumber_lt_card G u).le
      refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk1, hkle⟩, ?_⟩
      refine Finset.mem_filter.mpr ⟨he, ?_, ?_⟩
      · rcases min_cases (coreNumber G u) (coreNumber G v) with ⟨hmin, _⟩ | ⟨hmin, _⟩
        · exact ⟨u, mem_coreShell_iff.mpr hmin.symm, Sym2.mem_mk_left u v⟩
        · exact ⟨v, mem_coreShell_iff.mpr hmin.symm, Sym2.mem_mk_right u v⟩
      · intro w hw
        rcases Sym2.mem_iff.mp hw with rfl | rfl
        · exact min_le_left _ _
        · exact min_le_right _ _
  · intro he
    obtain ⟨k, _, hmem⟩ := Finset.mem_biUnion.mp he
    exact (Finset.mem_filter.mp hmem).1

/-- Distinct `outCoreEdges G k₁` and `outCoreEdges G k₂` are pairwise disjoint. -/
theorem disjoint_outCoreEdges (G : SimpleGraph V) [DecidableRel G.Adj] {k₁ k₂ : ℕ}
    (hne : k₁ ≠ k₂) : Disjoint (outCoreEdges G k₁) (outCoreEdges G k₂) := by
  refine Finset.disjoint_left.mpr fun e h₁ h₂ ↦ ?_
  rcases Finset.mem_filter.mp h₁ with ⟨_, ⟨u₁, hu₁, hu₁e⟩, hall₁⟩
  rcases Finset.mem_filter.mp h₂ with ⟨_, ⟨u₂, hu₂, hu₂e⟩, hall₂⟩
  have h1 : k₂ ≤ k₁ := mem_coreShell_iff.mp hu₁ ▸ hall₂ u₁ hu₁e
  have h2 : k₁ ≤ k₂ := mem_coreShell_iff.mp hu₂ ▸ hall₁ u₂ hu₂e
  exact hne (le_antisymm h2 h1)

/-- The fiber of darts over any undirected edge `s(a, b)` of `G` has cardinality `2`. -/
private theorem dart_fiber_eq_pair (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (hab : G.Adj a b) :
    Finset.univ.filter (fun d : G.Dart ↦ d.edge = s(a, b)) =
      {⟨(a, b), hab⟩, ⟨(b, a), hab.symm⟩} := by
  ext d
  rcases d with ⟨⟨x, y⟩, hxy⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, SimpleGraph.Dart.edge, Sym2.eq_iff, SimpleGraph.Dart.mk.injEq,
    Prod.mk.injEq]

/-- The sum of degrees of all vertices with core number at most `k` is at most
`2 * k * |{v | c(v) ≤ k}|` (used to bound the scanning time of Line 32 pinned peeling). -/
theorem sum_degree_coreNumber_le (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    ∑ v ∈ Finset.univ.filter (fun v ↦ coreNumber G v ≤ k), G.degree v ≤
      2 * k * #(Finset.univ.filter fun v ↦ coreNumber G v ≤ k) := by
  let S := Finset.univ.filter fun v ↦ coreNumber G v ≤ k
  let D : Finset G.Dart := Finset.univ.filter fun d : G.Dart ↦ d.edge ∈ incidentEdges G S
  have hsum_le : ∑ v ∈ S, G.degree v ≤ 2 * #(incidentEdges G S) := by
    have hdeg_card : ∑ v ∈ S, G.degree v =
        #(Finset.univ.filter fun d : G.Dart ↦ d.fst ∈ S) := by
      have hcard_sigma : ∑ v ∈ S, G.degree v = #(S.sigma fun v ↦ G.neighborFinset v) := by
        rw [Finset.card_sigma]
        exact Finset.sum_congr rfl fun v _ ↦ (G.card_neighborFinset_eq_degree v).symm
      rw [hcard_sigma]
      refine Finset.card_bij
        (fun p hp ↦ ⟨(p.1, p.2), (G.mem_neighborFinset _ _).mp (Finset.mem_sigma.mp hp).2⟩)
        (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_sigma.mp hp).1⟩) ?_ ?_
      · intro p₁ _ p₂ _ heq
        have h1 : p₁.1 = p₂.1 := congrArg (fun d : G.Dart ↦ d.fst) heq
        have h2 : p₁.2 = p₂.2 := congrArg (fun d : G.Dart ↦ d.snd) heq
        exact Sigma.ext h1 (heq_of_eq h2)
      · intro d hd
        exact ⟨⟨d.fst, d.snd⟩, Finset.mem_sigma.mpr
          ⟨(Finset.mem_filter.mp hd).2, (G.mem_neighborFinset _ _).mpr d.adj⟩, rfl⟩
    have h1 : #(Finset.univ.filter fun d : G.Dart ↦ d.fst ∈ S) ≤ #D := by
      refine Finset.card_le_card fun d hd ↦ ?_
      have hdS : d.fst ∈ S := (Finset.mem_filter.mp hd).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_incidentEdges_iff.mpr
        ⟨SimpleGraph.mem_edgeFinset.mpr d.edge_mem, d.fst, hdS, Sym2.mem_mk_left _ _⟩⟩
    have h2 : #D = 2 * #(incidentEdges G S) := by
      have hfib : #D = ∑ e ∈ incidentEdges G S,
          #(Finset.univ.filter fun d : G.Dart ↦ d.edge = e) := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext d
          simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
          exact ⟨fun hd ↦ ⟨d.edge, hd, rfl⟩, fun ⟨e, he, hde⟩ ↦ hde ▸ he⟩
        · intro e₁ _ e₂ _ hne
          refine Finset.disjoint_left.mpr fun d h₁ h₂ ↦ hne ?_
          rw [← (Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2]
      rw [hfib]
      have hpair : ∀ e ∈ incidentEdges G S,
          #(Finset.univ.filter fun d : G.Dart ↦ d.edge = e) = 2 := by
        intro e he
        have heG : e ∈ G.edgeFinset := (mem_incidentEdges_iff.mp he).1
        induction e with
        | h a b =>
          have hab : G.Adj a b := SimpleGraph.mem_edgeFinset.mp heG
          have hd_ne : (⟨(a, b), hab⟩ : G.Dart) ≠ ⟨(b, a), hab.symm⟩ := fun h ↦
            hab.ne (congrArg (fun d : G.Dart ↦ d.fst) h)
          rw [dart_fiber_eq_pair G hab, Finset.card_pair hd_ne]
      rw [Finset.sum_congr rfl hpair, Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  calc ∑ v ∈ S, G.degree v
      ≤ 2 * #(incidentEdges G S) := hsum_le
    _ ≤ 2 * (k * #S) := Nat.mul_le_mul_left 2 (card_incidentEdges_coreNumber_le G k)
    _ = 2 * k * #S := (Nat.mul_assoc 2 k #S).symm

/-- **Reciprocal core-weight degree sum bound** (key bridge for the `O(n log n)` $k$-core
decomposition running-time analysis in Section 8.3): if `w : V → ℝ` is positive and satisfies
`(coreNumber G v : ℝ) ≤ α * w v` for every vertex `v` with `α ≥ 0`, then
`∑ v, (G.degree v : ℝ) / w v ≤ 2 * α * Fintype.card V`. -/
theorem sum_degree_div_weight_le (G : SimpleGraph V) [DecidableRel G.Adj]
    {w : V → ℝ} {α : ℝ} (hα : 0 ≤ α) (hw_pos : ∀ v, 0 < w v)
    (hw : ∀ v, (coreNumber G v : ℝ) ≤ α * w v) :
    ∑ v : V, (G.degree v : ℝ) / w v ≤ 2 * α * (Fintype.card V : ℝ) := by
  have hedge_sum : ∑ v : V, (G.degree v : ℝ) / w v =
      ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ (w u)⁻¹ + (w v)⁻¹, fun _ _ ↦ add_comm _ _⟩ e := by
    have hdeg_eq : ∀ v : V, (G.degree v : ℝ) / w v =
        ∑ _u ∈ G.neighborFinset v, (w v)⁻¹ := by
      intro v
      rw [Finset.sum_const, nsmul_eq_mul, G.card_neighborFinset_eq_degree, div_eq_mul_inv]
    simp_rw [hdeg_eq]
    have htwice : 2 * ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v ↦ (w u)⁻¹ + (w v)⁻¹, fun _ _ ↦ add_comm _ _⟩ e =
        ∑ v : V, ∑ u ∈ G.neighborFinset v, ((w v)⁻¹ + (w u)⁻¹) := by
      have hsym : ∑ v : V, ∑ u ∈ G.neighborFinset v, ((w v)⁻¹ + (w u)⁻¹) =
          ∑ d : G.Dart, ((w d.fst)⁻¹ + (w d.snd)⁻¹) := by
        rw [← Finset.sum_sigma (s := Finset.univ) (t := fun v ↦ G.neighborFinset v)
          (f := fun p ↦ (w p.1)⁻¹ + (w p.2)⁻¹)]
        refine Finset.sum_bij
          (fun p hp ↦ ⟨(p.1, p.2), (G.mem_neighborFinset _ _).mp (Finset.mem_sigma.mp hp).2⟩)
          (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ (fun _ _ ↦ rfl)
        · intro p₁ _ p₂ _ heq
          have h1 : p₁.1 = p₂.1 := congrArg (fun d : G.Dart ↦ d.fst) heq
          have h2 : p₁.2 = p₂.2 := congrArg (fun d : G.Dart ↦ d.snd) heq
          exact Sigma.ext h1 (heq_of_eq h2)
        · intro d _
          exact ⟨⟨d.fst, d.snd⟩, Finset.mem_sigma.mpr
            ⟨Finset.mem_univ _, (G.mem_neighborFinset _ _).mpr d.adj⟩, rfl⟩
      rw [hsym]
      have hdart_edge : ∑ d : G.Dart, ((w d.fst)⁻¹ + (w d.snd)⁻¹) =
          ∑ e ∈ G.edgeFinset, ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.edge = e),
            ((w d.fst)⁻¹ + (w d.snd)⁻¹) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun d : G.Dart ↦ d.edge)
          (fun d _ ↦ SimpleGraph.mem_edgeFinset.mpr d.edge_mem)]
      rw [hdart_edge, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      induction e with
      | h a b =>
        have hab : G.Adj a b := SimpleGraph.mem_edgeFinset.mp he
        have hd_ne : (⟨(a, b), hab⟩ : G.Dart) ≠ ⟨(b, a), hab.symm⟩ := fun h ↦
          hab.ne (congrArg (fun d : G.Dart ↦ d.fst) h)
        rw [dart_fiber_eq_pair G hab, Finset.sum_pair hd_ne]
        simp only [Sym2.lift_mk]
        ring
    have hswap : ∑ v : V, ∑ u ∈ G.neighborFinset v, (w u)⁻¹ =
        ∑ v : V, ∑ _u ∈ G.neighborFinset v, (w v)⁻¹ := by
      rw [← Finset.sum_sigma (s := Finset.univ) (t := fun v ↦ G.neighborFinset v)
          (f := fun p ↦ (w p.2)⁻¹),
        ← Finset.sum_sigma (s := Finset.univ) (t := fun v ↦ G.neighborFinset v)
          (f := fun p ↦ (w p.1)⁻¹)]
      refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) (fun p hp ↦ ?_)
        (fun p₁ _ p₂ _ h ↦ Sigma.ext (congrArg Sigma.snd h) (heq_of_eq (congrArg Sigma.fst h)))
        (fun p hp ↦ ⟨⟨p.2, p.1⟩, ?_, rfl⟩) (fun _ _ ↦ rfl)
      · rcases Finset.mem_sigma.mp hp with ⟨_, hmem⟩
        exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
          (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp hmem).symm⟩
      · rcases Finset.mem_sigma.mp hp with ⟨_, hmem⟩
        exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
          (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp hmem).symm⟩
    have hsum_add : ∑ v : V, ∑ u ∈ G.neighborFinset v, ((w v)⁻¹ + (w u)⁻¹) =
        2 * ∑ v : V, ∑ _u ∈ G.neighborFinset v, (w v)⁻¹ := by
      simp_rw [Finset.sum_add_distrib]
      rw [hswap]
      ring
    linarith
  rw [hedge_sum, edgeFinset_eq_biUnion_outCoreEdges G, Finset.sum_biUnion
    (fun k₁ _ k₂ _ hne ↦ disjoint_outCoreEdges G hne)]
  calc ∑ k ∈ Finset.Icc 1 (Fintype.card V), ∑ e ∈ outCoreEdges G k,
          Sym2.lift ⟨fun u v ↦ (w u)⁻¹ + (w v)⁻¹, fun _ _ ↦ add_comm _ _⟩ e
      ≤ ∑ k ∈ Finset.Icc 1 (Fintype.card V), ∑ _e ∈ outCoreEdges G k, (2 * α / (k : ℝ)) := by
        refine Finset.sum_le_sum fun k hk ↦ Finset.sum_le_sum fun e he ↦ ?_
        have hkpos : (0 : ℝ) < (k : ℝ) := by
          have := (Finset.mem_Icc.mp hk).1
          positivity
        rcases Finset.mem_filter.mp he with ⟨_, _, hall⟩
        induction e with
        | h u v =>
          simp only [Sym2.lift_mk]
          have hku : (k : ℝ) ≤ α * w u :=
            (Nat.cast_le.mpr (hall u (Sym2.mem_mk_left u v))).trans (hw u)
          have hkv : (k : ℝ) ≤ α * w v :=
            (Nat.cast_le.mpr (hall v (Sym2.mem_mk_right u v))).trans (hw v)
          have hinv_u : (w u)⁻¹ ≤ α / (k : ℝ) := by
            rw [inv_eq_one_div, div_le_div_iff₀ (hw_pos u) hkpos]
            linarith
          have hinv_v : (w v)⁻¹ ≤ α / (k : ℝ) := by
            rw [inv_eq_one_div, div_le_div_iff₀ (hw_pos v) hkpos]
            linarith
          have h2 : 2 * α / (k : ℝ) = α / (k : ℝ) + α / (k : ℝ) := by ring
          linarith
    _ = ∑ k ∈ Finset.Icc 1 (Fintype.card V), (#(outCoreEdges G k) : ℝ) * (2 * α / (k : ℝ)) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ k ∈ Finset.Icc 1 (Fintype.card V), (2 * α) * (#(coreShell G k) : ℝ) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hkpos : (0 : ℝ) < (k : ℝ) := by
          have := (Finset.mem_Icc.mp hk).1
          positivity
        have hout : (#(outCoreEdges G k) : ℝ) ≤ (k : ℝ) * (#(coreShell G k) : ℝ) := by
          exact_mod_cast card_outCoreEdges_le G k
        calc (#(outCoreEdges G k) : ℝ) * (2 * α / (k : ℝ))
            ≤ ((k : ℝ) * (#(coreShell G k) : ℝ)) * (2 * α / (k : ℝ)) :=
              mul_le_mul_of_nonneg_right hout (by positivity)
          _ = (2 * α) * (#(coreShell G k) : ℝ) := by field_simp
    _ = 2 * α * ∑ k ∈ Finset.Icc 1 (Fintype.card V), (#(coreShell G k) : ℝ) := by
        rw [← Finset.mul_sum]
    _ ≤ 2 * α * (Fintype.card V : ℝ) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hdisj : (Finset.Icc 1 (Fintype.card V) : Set ℕ).PairwiseDisjoint (coreShell G) := by
          intro k₁ _ k₂ _ hne
          refine Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ hne ?_
          rw [← mem_coreShell_iff.mp hv₁, mem_coreShell_iff.mp hv₂]
        have hcard : ∑ k ∈ Finset.Icc 1 (Fintype.card V), #(coreShell G k) ≤ Fintype.card V := by
          rw [← Finset.card_biUnion hdisj]
          exact Finset.card_le_univ _
        exact_mod_cast hcard

end OutCoreLemmas

end Papers.arxiv_2211_04627
