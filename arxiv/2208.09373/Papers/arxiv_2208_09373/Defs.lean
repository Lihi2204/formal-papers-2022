module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeev Nutov, "An $2\sqrt{k}$-approximation
   algorithm for minimum power $k$ edge disjoint $st$ -paths", arXiv:2208.09373,
   https://arxiv.org/abs/2208.09373. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.MaxFlow.Basic
public import CslibFrontier.Algorithms.Lean.MaxFlow.Menger
public import CslibFrontier.Foundations.Combinatorics.Digraph.Connectivity
public import CslibFrontier.Foundations.Combinatorics.Multidigraph.Connectivity
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Minimum Power `k` Edge-Disjoint `st`-Paths

Foundational definitions and basic API for the Lean 4 formalization of Zeev Nutov,
*A $2\sqrt{2k}$-approximation algorithm for minimum power $k$ edge disjoint $st$-paths*
(`arXiv:2208.09373`, compiled `main.tex` Sections 1–3).

## Main definitions

* `edgeCost`, `nodePower`, `powerCost`: ordinary edge cost $c(G)$, node power
  $p_c(v) = \max\{c_e : e \in \delta_G(v)\}$ (with $\max \emptyset = 0$), and total power
  $p_c(G) = \sum_{v \in V} p_c(v)$ (`main.tex:61-65, 143-146`).
* `activatedGraph`: edges activated by a node power assignment (`main.tex:66-67`).
* `HasEdgeDisjointPaths`, `IsMinimallyEdgeConnected`: $k$-$st$-edge-connectivity and minimal
  $k$-$st$-edge-connectivity for undirected simple graphs (`main.tex:90, 149-151`).
* `DigraphHasArcDisjointPaths`, `DigraphIsMinimallyArcConnected`,
  `MultidigraphHasArcDisjointPaths`, `MultidigraphIsMinimallyArcConnected`,
  `NetworkHasPaths`, `NetworkIsMinimallyConnected`: directed simple-graph, multidigraph, and
  integral-capacity network counterparts (`main.tex:189-192, 315-377`).

## Main results

* `powerCost_le_two_mul_edgeCost`: the elementary bound $p_c(G) \le 2 c(G)$ (`main.tex:146`).
* `le_activatedGraph_nodePower`, `powerCost_le_sum_of_le_activatedGraph`: equivalence between
  subgraph power cost and minimum node power assignment (`main.tex:66-67`).
* `hasEdgeDisjointPaths_iff_isEdgeReachable`: Menger bridge via `CslibFrontier`.
* `exists_minimallyEdgeConnected_le`: every finite $k$-$st$-edge-connected simple graph contains
  a minimally $k$-$st$-edge-connected spanning subgraph.
-/

public section

namespace Papers.arxiv_2208_09373

open Finset
open Cslib.Algorithms.Lean.MaxFlow

section EdgeAndPowerCost

variable {V : Type*}

/-- The finite set of edges of a simple graph on a finite vertex type, independent of
decidability instances. -/
noncomputable def edgeFinsetOf [Finite V] (G : SimpleGraph V) : Finset (Sym2 V) :=
  (Set.toFinite G.edgeSet).toFinset

@[simp]
theorem mem_edgeFinsetOf [Finite V] {G : SimpleGraph V} {e : Sym2 V} :
    e ∈ edgeFinsetOf G ↔ e ∈ G.edgeSet :=
  Set.Finite.mem_toFinset _

theorem edgeFinsetOf_eq_edgeFinset [Finite V] (G : SimpleGraph V) [Fintype G.edgeSet] :
    edgeFinsetOf G = G.edgeFinset := by
  ext e
  simp

theorem edgeFinsetOf_mono [Finite V] {H G : SimpleGraph V} (h : H ≤ G) :
    edgeFinsetOf H ⊆ edgeFinsetOf G := by
  intro e he
  exact mem_edgeFinsetOf.mpr (SimpleGraph.edgeSet_mono h (mem_edgeFinsetOf.mp he))

theorem card_edgeFinsetOf_eq_ncard [Finite V] (G : SimpleGraph V) :
    (edgeFinsetOf G).card = G.edgeSet.ncard := by
  rw [edgeFinsetOf, Set.ncard_eq_toFinset_card G.edgeSet (Set.toFinite G.edgeSet)]

/-- The finite set of edges of `G` incident to `v`, independent of decidability instances. -/
noncomputable def incidenceFinsetOf [Finite V] (G : SimpleGraph V) (v : V) : Finset (Sym2 V) :=
  (Set.toFinite (G.incidenceSet v)).toFinset

@[simp]
theorem mem_incidenceFinsetOf [Finite V] {G : SimpleGraph V} {v : V} {e : Sym2 V} :
    e ∈ incidenceFinsetOf G v ↔ e ∈ G.incidenceSet v :=
  Set.Finite.mem_toFinset _

theorem incidenceFinsetOf_subset [Finite V] (G : SimpleGraph V) (v : V) :
    incidenceFinsetOf G v ⊆ edgeFinsetOf G := by
  intro e he
  exact mem_edgeFinsetOf.mpr ((mem_incidenceFinsetOf.mp he).1)

theorem incidenceFinsetOf_mono [Finite V] {H G : SimpleGraph V} (h : H ≤ G) (v : V) :
    incidenceFinsetOf H v ⊆ incidenceFinsetOf G v := by
  intro e he
  rw [mem_incidenceFinsetOf] at he ⊢
  exact ⟨SimpleGraph.edgeSet_mono h he.1, he.2⟩

/-- The set $E_U$ of edges of `G` with both endpoints in `U` (`main.tex:233`). -/
noncomputable def inducedEdges [Finite V] (G : SimpleGraph V) (U : Finset V) : Finset (Sym2 V) :=
  by classical exact (edgeFinsetOf G).filter fun e ↦ ∀ v ∈ e, v ∈ U

@[simp]
theorem mem_inducedEdges [Finite V] {G : SimpleGraph V} {U : Finset V} {e : Sym2 V} :
    e ∈ inducedEdges G U ↔ e ∈ G.edgeSet ∧ ∀ v ∈ e, v ∈ U := by
  classical
  simp [inducedEdges]

theorem inducedEdges_univ [Fintype V] (G : SimpleGraph V) :
    inducedEdges G Finset.univ = edgeFinsetOf G := by
  ext e
  simp

/-- The set of edges of `G` crossing the vertex cut `(S, V \ S)`. -/
noncomputable def undirectedCutEdges [Finite V] (G : SimpleGraph V) (S : Finset V) :
    Finset (Sym2 V) := by
  classical
  exact (edgeFinsetOf G).filter fun e ↦
    Sym2.lift ⟨fun x y ↦ (x ∈ S ∧ y ∉ S) ∨ (y ∈ S ∧ x ∉ S), fun _ _ ↦ propext or_comm⟩ e

@[simp]
theorem mem_undirectedCutEdges [Finite V] {G : SimpleGraph V} {S : Finset V} {x y : V} :
    s(x, y) ∈ undirectedCutEdges G S ↔
      G.Adj x y ∧ ((x ∈ S ∧ y ∉ S) ∨ (y ∈ S ∧ x ∉ S)) := by
  classical
  simp [undirectedCutEdges]

/-- Ordinary edge cost $c(G) = \sum_{e \in E(G)} c_e$ (`main.tex:144`). -/
noncomputable def edgeCost [Finite V] (G : SimpleGraph V) (c : Sym2 V → ℝ) : ℝ :=
  ∑ e ∈ edgeFinsetOf G, c e

theorem edgeCost_eq_sum [Finite V] (G : SimpleGraph V) (c : Sym2 V → ℝ) :
    edgeCost G c = ∑ e ∈ edgeFinsetOf G, c e := by rfl

theorem edgeCost_eq_sum_edgeFinset [Finite V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (c : Sym2 V → ℝ) :
    edgeCost G c = ∑ e ∈ G.edgeFinset, c e := by
  rw [edgeCost, edgeFinsetOf_eq_edgeFinset]

theorem edgeCost_nonneg [Finite V] {G : SimpleGraph V} {c : Sym2 V → ℝ}
    (hc : ∀ e ∈ G.edgeSet, 0 ≤ c e) :
    0 ≤ edgeCost G c :=
  Finset.sum_nonneg fun e he ↦ hc e (mem_edgeFinsetOf.mp he)

theorem edgeCost_mono [Finite V] {H G : SimpleGraph V} (h : H ≤ G) {c : Sym2 V → ℝ}
    (hc : ∀ e ∈ G.edgeSet, 0 ≤ c e) :
    edgeCost H c ≤ edgeCost G c :=
  Finset.sum_le_sum_of_subset_of_nonneg (edgeFinsetOf_mono h)
    fun e he _ ↦ hc e (mem_edgeFinsetOf.mp he)

theorem edgeCost_const_one [Finite V] (G : SimpleGraph V) :
    edgeCost G (fun _ ↦ 1) = (edgeFinsetOf G).card := by
  simp [edgeCost]

/-- Node power $p_c(v) = \max\{c_e : e \in \delta_G(v)\}$, taking value `0` when $\delta_G(v)$
is empty (`main.tex:64-65, 238`). -/
noncomputable def nodePower [Finite V] (G : SimpleGraph V) (c : Sym2 V → ℝ) (v : V) : ℝ :=
  if h : (incidenceFinsetOf G v).Nonempty then (incidenceFinsetOf G v).sup' h c else 0

theorem nodePower_of_empty [Finite V] {G : SimpleGraph V} {c : Sym2 V → ℝ} {v : V}
    (h : incidenceFinsetOf G v = ∅) :
    nodePower G c v = 0 := by
  simp [nodePower, h]

theorem nodePower_nonneg [Finite V] {G : SimpleGraph V} {c : Sym2 V → ℝ}
    (hc : ∀ e ∈ G.edgeSet, 0 ≤ c e) (v : V) :
    0 ≤ nodePower G c v := by
  unfold nodePower
  split_ifs with h
  · obtain ⟨e, he⟩ := h
    exact (hc e (mem_edgeFinsetOf.mp (incidenceFinsetOf_subset G v he))).trans
      (Finset.le_sup' c he)
  · exact le_rfl

theorem le_nodePower_of_mem_incidence [Finite V] {G : SimpleGraph V} {c : Sym2 V → ℝ}
    {v : V} {e : Sym2 V} (he : e ∈ G.incidenceSet v) :
    c e ≤ nodePower G c v := by
  have he' : e ∈ incidenceFinsetOf G v := mem_incidenceFinsetOf.mpr he
  have hne : (incidenceFinsetOf G v).Nonempty := ⟨e, he'⟩
  simp only [nodePower, hne, ↓reduceDIte]
  exact Finset.le_sup' c he'

theorem le_nodePower_of_adj [Finite V] {G : SimpleGraph V} {c : Sym2 V → ℝ}
    {u v : V} (h : G.Adj u v) :
    c s(u, v) ≤ nodePower G c u :=
  le_nodePower_of_mem_incidence ⟨h, Sym2.mem_mk_left u v⟩

theorem nodePower_le_of_forall [Finite V] {G : SimpleGraph V} {c : Sym2 V → ℝ}
    {v : V} {b : ℝ} (hb0 : 0 ≤ b) (hb : ∀ e ∈ G.incidenceSet v, c e ≤ b) :
    nodePower G c v ≤ b := by
  unfold nodePower
  split_ifs with h
  · exact Finset.sup'_le h c fun e he ↦ hb e (mem_incidenceFinsetOf.mp he)
  · exact hb0

theorem nodePower_mono [Finite V] {H G : SimpleGraph V} (h : H ≤ G) {c : Sym2 V → ℝ}
    (hc : ∀ e ∈ G.edgeSet, 0 ≤ c e) (v : V) :
    nodePower H c v ≤ nodePower G c v :=
  nodePower_le_of_forall (nodePower_nonneg hc v) fun _ he ↦
    le_nodePower_of_mem_incidence ⟨SimpleGraph.edgeSet_mono h he.1, he.2⟩

theorem nodePower_le_sum_incidence [Finite V] {G : SimpleGraph V} {c : Sym2 V → ℝ}
    (hc : ∀ e ∈ G.edgeSet, 0 ≤ c e) (v : V) :
    nodePower G c v ≤ ∑ e ∈ incidenceFinsetOf G v, c e :=
  nodePower_le_of_forall
    (Finset.sum_nonneg fun e he ↦ hc e (mem_edgeFinsetOf.mp (incidenceFinsetOf_subset G v he)))
    fun _ he ↦ Finset.single_le_sum
      (fun e' he' ↦ hc e' (mem_edgeFinsetOf.mp (incidenceFinsetOf_subset G v he')))
      (mem_incidenceFinsetOf.mpr he)

theorem nodePower_const_one_le [Finite V] (G : SimpleGraph V) (v : V) :
    nodePower G (fun _ ↦ 1) v ≤ 1 :=
  nodePower_le_of_forall zero_le_one fun _ _ ↦ le_rfl

/-- Total power cost $p_c(G) = \sum_{v \in V} \max\{c_e : e \in \delta_G(v)\}$
(`main.tex:64, 145`). -/
noncomputable def powerCost [Fintype V] (G : SimpleGraph V) (c : Sym2 V → ℝ) : ℝ :=
  ∑ v : V, nodePower G c v

theorem powerCost_eq_sum [Fintype V] (G : SimpleGraph V) (c : Sym2 V → ℝ) :
    powerCost G c = ∑ v : V, nodePower G c v := by rfl

theorem powerCost_nonneg [Fintype V] {G : SimpleGraph V} {c : Sym2 V → ℝ}
    (hc : ∀ e ∈ G.edgeSet, 0 ≤ c e) :
    0 ≤ powerCost G c :=
  Finset.sum_nonneg fun v _ ↦ nodePower_nonneg hc v

theorem powerCost_mono [Fintype V] {H G : SimpleGraph V} (h : H ≤ G) {c : Sym2 V → ℝ}
    (hc : ∀ e ∈ G.edgeSet, 0 ≤ c e) :
    powerCost H c ≤ powerCost G c :=
  Finset.sum_le_sum fun v _ ↦ nodePower_mono h hc v

theorem powerCost_const_one_le_card [Fintype V] (G : SimpleGraph V) :
    powerCost G (fun _ ↦ 1) ≤ Fintype.card V := by
  calc
    powerCost G (fun _ ↦ 1) = ∑ v : V, nodePower G (fun _ ↦ 1) v := rfl
    _ ≤ ∑ _v : V, (1 : ℝ) := Finset.sum_le_sum fun v _ ↦ nodePower_const_one_le G v
    _ = Fintype.card V := by simp

/-- The elementary upper bound $p_c(G) \le 2 c(G)$ (`main.tex:146`). -/
theorem powerCost_le_two_mul_edgeCost [Fintype V] (G : SimpleGraph V) {c : Sym2 V → ℝ}
    (hc : ∀ e ∈ G.edgeSet, 0 ≤ c e) :
    powerCost G c ≤ 2 * edgeCost G c := by
  classical
  have h1 : powerCost G c ≤ ∑ v : V, ∑ e ∈ incidenceFinsetOf G v, c e :=
    Finset.sum_le_sum fun v _ ↦ nodePower_le_sum_incidence hc v
  have h2 : (∑ v : V, ∑ e ∈ incidenceFinsetOf G v, c e) =
      ∑ e ∈ edgeFinsetOf G, ∑ v ∈ (Finset.univ : Finset V).filter (fun v ↦ v ∈ e), c e := by
    calc
      (∑ v : V, ∑ e ∈ incidenceFinsetOf G v, c e)
          = ∑ v : V, ∑ e ∈ edgeFinsetOf G, if v ∈ e then c e else 0 := by
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext e
            simp [SimpleGraph.incidenceSet]
      _ = ∑ e ∈ edgeFinsetOf G, ∑ v : V, if v ∈ e then c e else 0 := Finset.sum_comm
      _ = ∑ e ∈ edgeFinsetOf G,
            ∑ v ∈ (Finset.univ : Finset V).filter (fun v ↦ v ∈ e), c e := by
            refine Finset.sum_congr rfl fun e _ ↦ ?_
            rw [Finset.sum_filter]
  have h3 : (∑ e ∈ edgeFinsetOf G,
      ∑ v ∈ (Finset.univ : Finset V).filter (fun v ↦ v ∈ e), c e) = 2 * edgeCost G c := by
    rw [edgeCost, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have he' : e ∈ G.edgeSet := mem_edgeFinsetOf.mp he
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : x ≠ y := G.ne_of_adj he'
      have hfilt : (Finset.univ : Finset V).filter (fun v ↦ v ∈ s(x, y)) = {x, y} := by
        ext v
        simp [Sym2.mem_iff]
      rw [hfilt, Finset.sum_pair hxy]
      ring
  linarith

/-- Inequality $c(G) \le \sum_{xy \in E} \min\{p_c(x), p_c(y)\}$ (`main.tex:238`). -/
theorem edgeCost_le_sum_min_nodePower [Finite V] (G : SimpleGraph V) (c : Sym2 V → ℝ) :
    edgeCost G c ≤
      ∑ e ∈ edgeFinsetOf G,
        Sym2.lift ⟨fun x y ↦ min (nodePower G c x) (nodePower G c y),
          fun _ _ ↦ min_comm _ _⟩ e := by
  refine Finset.sum_le_sum fun e he ↦ ?_
  have he' : e ∈ G.edgeSet := mem_edgeFinsetOf.mp he
  induction e using Sym2.ind with
  | _ x y =>
    simp only [Sym2.lift_mk]
    exact le_min (le_nodePower_of_adj he')
      (by simpa only [Sym2.eq_swap] using le_nodePower_of_adj (G.symm.symm _ _ he'))

/-- The subgraph of `G` activated by a node power assignment `a : V → ℝ` (`main.tex:66-67`):
an edge $uv \in E(G)$ is activated iff $c_{uv} \le \min(a_u, a_v)$. -/
def activatedGraph (G : SimpleGraph V) (c : Sym2 V → ℝ) (a : V → ℝ) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ c s(u, v) ≤ min (a u) (a v)
  symm := ⟨fun _ _ h ↦ ⟨G.symm.symm _ _ h.1, by simpa only [Sym2.eq_swap, min_comm] using h.2⟩⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩

theorem activatedGraph_adj {G : SimpleGraph V} {c : Sym2 V → ℝ} {a : V → ℝ} {u v : V} :
    (activatedGraph G c a).Adj u v ↔ G.Adj u v ∧ c s(u, v) ≤ min (a u) (a v) :=
  Iff.rfl

theorem activatedGraph_le (G : SimpleGraph V) (c : Sym2 V → ℝ) (a : V → ℝ) :
    activatedGraph G c a ≤ G :=
  fun _ _ h ↦ h.1

/-- Assigning each vertex its incident max edge cost `nodePower H c` activates every edge of `H`
(`main.tex:66-67`). -/
theorem le_activatedGraph_nodePower [Finite V] {H G : SimpleGraph V} (h : H ≤ G)
    (c : Sym2 V → ℝ) :
    H ≤ activatedGraph G c (nodePower H c) := by
  intro u v huv
  refine ⟨h huv, le_min (le_nodePower_of_adj huv) ?_⟩
  simpa only [Sym2.eq_swap] using le_nodePower_of_adj (H.symm.symm _ _ huv)

/-- Any non-negative node assignment activating `H` has total value at least `powerCost H c`
(`main.tex:66-67`). -/
theorem powerCost_le_sum_of_le_activatedGraph [Fintype V] {H G : SimpleGraph V}
    {c : Sym2 V → ℝ} {a : V → ℝ} (ha : ∀ v, 0 ≤ a v)
    (hact : H ≤ activatedGraph G c a) :
    powerCost H c ≤ ∑ v : V, a v := by
  refine Finset.sum_le_sum fun v _ ↦ nodePower_le_of_forall (ha v) fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ x y =>
    have hxy := hact he.1
    rcases Sym2.mem_iff.mp he.2 with rfl | rfl
    · exact hxy.2.trans (min_le_left _ _)
    · exact hxy.2.trans (min_le_right _ _)

end EdgeAndPowerCost

section UndirectedConnectivity

variable {V : Type*}

/-- `G` is `$k$-$st$-edge-connected`: it contains `k` pairwise edge-disjoint simple `s`-`t` paths
(`main.tex:90, 97, 149-151`). -/
def HasEdgeDisjointPaths (G : SimpleGraph V) (s t : V) (k : ℕ) : Prop :=
  ∃ W : Fin k → G.Walk s t, (∀ i, (W i).IsPath) ∧
    Pairwise fun i j ↦ ∀ e ∈ (W i).edges, e ∉ (W j).edges

theorem hasEdgeDisjointPaths_iff {G : SimpleGraph V} {s t : V} {k : ℕ} :
    HasEdgeDisjointPaths G s t k ↔
      ∃ W : Fin k → G.Walk s t, (∀ i, (W i).IsPath) ∧
        Pairwise fun i j ↦ ∀ e ∈ (W i).edges, e ∉ (W j).edges :=
  Iff.rfl

theorem hasEdgeDisjointPaths_iff_isEdgeReachable [Finite V] (G : SimpleGraph V) (s t : V)
    (k : ℕ) :
    HasEdgeDisjointPaths G s t k ↔ G.IsEdgeReachable k s t :=
  (isEdgeReachable_iff_exists_edgeDisjoint G s t k).symm

theorem hasEdgeDisjointPaths_zero (G : SimpleGraph V) (s t : V) :
    HasEdgeDisjointPaths G s t 0 :=
  ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩

theorem hasEdgeDisjointPaths_of_eq (G : SimpleGraph V) (s : V) (k : ℕ) :
    HasEdgeDisjointPaths G s s k :=
  ⟨fun _ ↦ SimpleGraph.Walk.nil, fun _ ↦ SimpleGraph.Walk.IsPath.nil,
    fun _ _ _ _ he ↦ by simp at he⟩

theorem HasEdgeDisjointPaths.mono {H G : SimpleGraph V} (hHG : H ≤ G) {s t : V} {k : ℕ}
    (h : HasEdgeDisjointPaths H s t k) :
    HasEdgeDisjointPaths G s t k := by
  obtain ⟨W, hW, hdisj⟩ := h
  refine ⟨fun i ↦ (W i).mapLe hHG, fun i ↦ (hW i).mapLe hHG, fun i j hij e hei hej ↦ ?_⟩
  have hof : (SimpleGraph.Hom.ofLE hHG : V → V) = id := rfl
  simp only [SimpleGraph.Walk.mapLe, SimpleGraph.Walk.edges_map, hof, Sym2.map_id,
    List.map_id] at hei hej
  exact hdisj hij e hei hej

theorem HasEdgeDisjointPaths.anti {G : SimpleGraph V} {s t : V} {k l : ℕ}
    (hkl : k ≤ l) (h : HasEdgeDisjointPaths G s t l) :
    HasEdgeDisjointPaths G s t k := by
  obtain ⟨W, hW, hdisj⟩ := h
  exact ⟨fun i ↦ W (Fin.castLE hkl i), fun i ↦ hW _,
    fun _ _ hij ↦ hdisj ((Fin.castLE_injective hkl).ne hij)⟩

/-- Weak duality for undirected vertex cuts: if `G` contains `k` edge-disjoint `s`-`t` paths,
then at least `k` edges cross any `s`-`t` vertex cut `S`. -/
theorem HasEdgeDisjointPaths.card_le_cut [Finite V] {G : SimpleGraph V} {s t : V} {k : ℕ}
    (h : HasEdgeDisjointPaths G s t k) {S : Finset V} (hs : s ∈ S) (ht : t ∉ S) :
    k ≤ (undirectedCutEdges G S).card := by
  have hC : ¬ (G.deleteEdges (undirectedCutEdges G S : Set (Sym2 V))).Reachable s t := by
    refine SimpleGraph.not_reachable_deleteEdges_of_forall_adj (S := (S : Set V)) hs ht
      fun x hx y hxy hy ↦ ?_
    exact Finset.mem_coe.mpr (mem_undirectedCutEdges.mpr ⟨hxy, Or.inl ⟨hx, hy⟩⟩)
  obtain ⟨W, -, hdisj⟩ := h
  have hle := SimpleGraph.le_encard_of_edgeDisjoint_of_not_reachable W hdisj hC
  rw [Set.encard_coe_eq_coe_finsetCard] at hle
  exact_mod_cast hle

/-- `G` is minimally `$k$-$st$-edge-connected`: it contains `k` edge-disjoint `s`-`t` paths and
no proper spanning subgraph of `G` contains `k` edge-disjoint `s`-`t` paths
(`main.tex:149-151`). -/
def IsMinimallyEdgeConnected (G : SimpleGraph V) (s t : V) (k : ℕ) : Prop :=
  HasEdgeDisjointPaths G s t k ∧ ∀ H : SimpleGraph V, H < G → ¬ HasEdgeDisjointPaths H s t k

theorem isMinimallyEdgeConnected_iff {G : SimpleGraph V} {s t : V} {k : ℕ} :
    IsMinimallyEdgeConnected G s t k ↔
      HasEdgeDisjointPaths G s t k ∧
        ∀ H : SimpleGraph V, H < G → ¬ HasEdgeDisjointPaths H s t k :=
  Iff.rfl

theorem IsMinimallyEdgeConnected.hasPaths {G : SimpleGraph V} {s t : V} {k : ℕ}
    (h : IsMinimallyEdgeConnected G s t k) : HasEdgeDisjointPaths G s t k :=
  h.1

theorem IsMinimallyEdgeConnected.not_hasPaths_of_lt {G : SimpleGraph V} {s t : V} {k : ℕ}
    (h : IsMinimallyEdgeConnected G s t k) {H : SimpleGraph V} (hlt : H < G) :
    ¬ HasEdgeDisjointPaths H s t k :=
  h.2 H hlt

theorem isMinimallyEdgeConnected_iff_deleteEdge (G : SimpleGraph V) (s t : V) (k : ℕ) :
    IsMinimallyEdgeConnected G s t k ↔
      HasEdgeDisjointPaths G s t k ∧
        ∀ e ∈ G.edgeSet, ¬ HasEdgeDisjointPaths (G.deleteEdges {e}) s t k := by
  constructor
  · rintro ⟨hG, hmin⟩
    refine ⟨hG, fun e he ↦ hmin (G.deleteEdges {e}) ?_⟩
    refine lt_of_le_of_ne (SimpleGraph.deleteEdges_le _) fun heq ↦ ?_
    have hnot : e ∉ (G.deleteEdges {e}).edgeSet := by
      rw [SimpleGraph.edgeSet_deleteEdges]
      simp
    exact hnot (heq.symm ▸ he)
  · rintro ⟨hG, hdel⟩
    refine ⟨hG, fun H hlt hH ↦ ?_⟩
    have hnotle : ¬ G ≤ H := not_le_of_gt hlt
    obtain ⟨u, v, huvG, huvH⟩ : ∃ u v, G.Adj u v ∧ ¬ H.Adj u v := by
      by_contra hall
      push Not at hall
      exact hnotle fun u v huv ↦ hall u v huv
    have hle : H ≤ G.deleteEdges {s(u, v)} := by
      intro x y hxy
      rw [SimpleGraph.deleteEdges_adj]
      refine ⟨hlt.le hxy, ?_⟩
      intro heq
      rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp heq) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact huvH hxy
      · exact huvH (H.symm.symm _ _ hxy)
    exact hdel s(u, v) huvG (hH.mono hle)

/-- Every edge of a minimally `k`-`s`-`t`-edge-connected simple graph must belong to any
witnessing family of `k` edge-disjoint `s`-`t` paths. -/
theorem IsMinimallyEdgeConnected.mem_exists_walk_edges {G : SimpleGraph V} {s t : V} {k : ℕ}
    (hmin : IsMinimallyEdgeConnected G s t k) {W : Fin k → G.Walk s t}
    (hW : ∀ i, (W i).IsPath)
    (hdisj : Pairwise fun i j ↦ ∀ e ∈ (W i).edges, e ∉ (W j).edges)
    {e : Sym2 V} (he : e ∈ G.edgeSet) :
    ∃ i : Fin k, e ∈ (W i).edges := by
  by_contra hnone
  push Not at hnone
  have hdel := (isMinimallyEdgeConnected_iff_deleteEdge G s t k).mp hmin |>.2 e he
  let H := G.deleteEdges {e}
  have hmem : ∀ i, ∀ e' ∈ (W i).edges, e' ∈ H.edgeSet := by
    intro i e' he'
    rw [SimpleGraph.edgeSet_deleteEdges]
    refine ⟨(W i).edges_subset_edgeSet he', ?_⟩
    intro heq
    exact hnone i (Set.mem_singleton_iff.mp heq ▸ he')
  let W' : Fin k → H.Walk s t := fun i ↦
    (W i).transfer H fun e' he' ↦ hmem i e' he'
  refine hdel ⟨W', fun i ↦ (hW i).transfer _, fun i j hij e' hi hj ↦ ?_⟩
  rw [SimpleGraph.Walk.edges_transfer] at hi hj
  exact hdisj hij e' hi hj

theorem IsMinimallyEdgeConnected.eq_bot_of_eq {G : SimpleGraph V} {s : V} {k : ℕ}
    (hmin : IsMinimallyEdgeConnected G s s k) :
    G = ⊥ := by
  by_contra hne
  exact hmin.2 ⊥ (bot_lt_iff_ne_bot.mpr hne) (hasEdgeDisjointPaths_of_eq ⊥ s k)

/-- Every finite `k`-`s`-`t`-edge-connected simple graph contains a minimally
`k`-`s`-`t`-edge-connected spanning subgraph. -/
theorem exists_minimallyEdgeConnected_le [Finite V] {G : SimpleGraph V} {s t : V} {k : ℕ}
    (hG : HasEdgeDisjointPaths G s t k) :
    ∃ H : SimpleGraph V, H ≤ G ∧ IsMinimallyEdgeConnected H s t k := by
  suffices ∀ n : ℕ, ∀ G : SimpleGraph V, (edgeFinsetOf G).card = n →
      HasEdgeDisjointPaths G s t k →
      ∃ H : SimpleGraph V, H ≤ G ∧ IsMinimallyEdgeConnected H s t k from
    this (edgeFinsetOf G).card G rfl hG
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G hcard hG'
    by_cases hmin : IsMinimallyEdgeConnected G s t k
    · exact ⟨G, le_rfl, hmin⟩
    · have hnot : ¬ ∀ H : SimpleGraph V, H < G → ¬ HasEdgeDisjointPaths H s t k := by
        intro hall
        exact hmin ⟨hG', hall⟩
      push Not at hnot
      obtain ⟨H', hH'lt, hH'⟩ := hnot
      have hss : edgeFinsetOf H' ⊂ edgeFinsetOf G := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨edgeFinsetOf_mono hH'lt.le, fun heq ↦ ?_⟩
        apply hH'lt.ne
        ext u v
        have := Finset.ext_iff.mp heq s(u, v)
        simpa only [mem_edgeFinsetOf, SimpleGraph.mem_edgeSet] using this
      have hltCard : (edgeFinsetOf H').card < n := hcard ▸ Finset.card_lt_card hss
      obtain ⟨H, hHle, hHmin⟩ := ih _ hltCard H' rfl hH'
      exact ⟨H, hHle.trans hH'lt.le, hHmin⟩

end UndirectedConnectivity

section DirectedConnectivity

variable {V E : Type*}

/-- The finite set of directed arcs of `D : Digraph V`, independent of decidability instances. -/
noncomputable def digraphArcFinset [Finite V] (D : Digraph V) : Finset (V × V) :=
  (Set.toFinite {p : V × V | D.Adj p.1 p.2}).toFinset

@[simp]
theorem mem_digraphArcFinset [Finite V] {D : Digraph V} {p : V × V} :
    p ∈ digraphArcFinset D ↔ D.Adj p.1 p.2 :=
  Set.Finite.mem_toFinset _

/-- Directed arcs of `D` with both endpoints in `U` (`main.tex:428-432`). -/
noncomputable def digraphInducedArcs [Finite V] (D : Digraph V) (U : Finset V) :
    Finset (V × V) := by
  classical
  exact (digraphArcFinset D).filter fun p : V × V ↦ p.1 ∈ U ∧ p.2 ∈ U

@[simp]
theorem mem_digraphInducedArcs [Finite V] {D : Digraph V} {U : Finset V} {p : V × V} :
    p ∈ digraphInducedArcs D U ↔ D.Adj p.1 p.2 ∧ p.1 ∈ U ∧ p.2 ∈ U := by
  classical
  simp [digraphInducedArcs]

/-- Number of directed arcs of `D` leaving `R`: $d_D^{\sf out}(R)$ (`main.tex:318-319`). -/
noncomputable def digraphOutDeg [Fintype V] (D : Digraph V) (R : Finset V) : ℕ := by
  classical
  exact ((digraphArcFinset D).filter fun p : V × V ↦ p.1 ∈ R ∧ p.2 ∉ R).card

theorem digraphOutDeg_eq_card_filter [Fintype V] [DecidableEq V] (D : Digraph V) (R : Finset V) :
    digraphOutDeg D R = ((digraphArcFinset D).filter fun p : V × V ↦ p.1 ∈ R ∧ p.2 ∉ R).card := by
  classical
  unfold digraphOutDeg
  congr 1
  ext p
  simp

/-- Number of directed arcs of `D` entering `R`: $d_D^{\sf in}(R)$ (`main.tex:318-319`). -/
noncomputable def digraphInDeg [Fintype V] (D : Digraph V) (R : Finset V) : ℕ := by
  classical
  exact ((digraphArcFinset D).filter fun p : V × V ↦ p.1 ∉ R ∧ p.2 ∈ R).card

theorem digraphInDeg_eq_card_filter [Fintype V] [DecidableEq V] (D : Digraph V) (R : Finset V) :
    digraphInDeg D R = ((digraphArcFinset D).filter fun p : V × V ↦ p.1 ∉ R ∧ p.2 ∈ R).card := by
  classical
  unfold digraphInDeg
  congr 1
  ext p
  simp

theorem digraphOutDeg_eq_card_outArcs [Fintype V] [DecidableEq V] (D : Digraph V)
    [DecidableRel D.Adj] (R : Finset V) :
    digraphOutDeg D R = (D.outArcs R).card := by
  classical
  unfold digraphOutDeg
  congr 1
  ext p
  simp only [Finset.mem_filter, mem_digraphArcFinset, Digraph.mem_outArcs]
  tauto

/-- `D : Digraph V` contains `k` pairwise arc-disjoint simple directed `s`-`t` paths. -/
def DigraphHasArcDisjointPaths (D : Digraph V) (s t : V) (k : ℕ) : Prop :=
  ∃ P : Fin k → List V, (∀ i, D.IsDipath s t (P i)) ∧ Digraph.ArcDisjoint P

theorem digraphHasArcDisjointPaths_iff {D : Digraph V} {s t : V} {k : ℕ} :
    DigraphHasArcDisjointPaths D s t k ↔
      ∃ P : Fin k → List V, (∀ i, D.IsDipath s t (P i)) ∧ Digraph.ArcDisjoint P :=
  Iff.rfl

/-- `D : Digraph V` is minimally `k`-`s`-`t`-arc-connected: it contains `k` arc-disjoint `s`-`t`
dipaths, and deleting any proper nonempty set of arcs destroys this property. -/
def DigraphIsMinimallyArcConnected (D : Digraph V) (s t : V) (k : ℕ) : Prop :=
  DigraphHasArcDisjointPaths D s t k ∧
    ∀ D' : Digraph V, (∀ u v, D'.Adj u v → D.Adj u v) →
      (∃ u v, D.Adj u v ∧ ¬ D'.Adj u v) → ¬ DigraphHasArcDisjointPaths D' s t k

theorem digraphIsMinimallyArcConnected_iff {D : Digraph V} {s t : V} {k : ℕ} :
    DigraphIsMinimallyArcConnected D s t k ↔
      DigraphHasArcDisjointPaths D s t k ∧
        ∀ D' : Digraph V, (∀ u v, D'.Adj u v → D.Adj u v) →
          (∃ u v, D.Adj u v ∧ ¬ D'.Adj u v) → ¬ DigraphHasArcDisjointPaths D' s t k :=
  Iff.rfl

/-- A finite multidigraph `(src, tgt)` contains `k` pairwise arc-disjoint simple directed `s`-`t`
paths. -/
def MultidigraphHasArcDisjointPaths (src tgt : E → V) (s t : V) (k : ℕ) : Prop :=
  ∃ Q : Fin k → List E,
    (∀ i, Cslib.Multidigraph.IsDipath src tgt s t (Q i)) ∧
    Pairwise fun i j ↦ (Q i).Disjoint (Q j)

theorem multidigraphHasArcDisjointPaths_iff {src tgt : E → V} {s t : V} {k : ℕ} :
    MultidigraphHasArcDisjointPaths src tgt s t k ↔
      ∃ Q : Fin k → List E,
        (∀ i, Cslib.Multidigraph.IsDipath src tgt s t (Q i)) ∧
        Pairwise fun i j ↦ (Q i).Disjoint (Q j) :=
  Iff.rfl

/-- Number of arcs of multidigraph `(src, tgt)` leaving `R`. -/
noncomputable def multidigraphOutDeg [Fintype E] (src tgt : E → V) (R : Finset V) : ℕ :=
  by classical exact (Finset.univ.filter fun e : E ↦ src e ∈ R ∧ tgt e ∉ R).card

theorem multidigraphOutDeg_eq_card_filter [Fintype E] [DecidableEq V] (src tgt : E → V)
    (R : Finset V) :
    multidigraphOutDeg src tgt R =
      (Finset.univ.filter fun e : E ↦ src e ∈ R ∧ tgt e ∉ R).card := by
  classical
  unfold multidigraphOutDeg
  congr 1
  ext e
  simp

/-- Number of arcs of multidigraph `(src, tgt)` entering `R`. -/
noncomputable def multidigraphInDeg [Fintype E] (src tgt : E → V) (R : Finset V) : ℕ :=
  by classical exact (Finset.univ.filter fun e : E ↦ src e ∉ R ∧ tgt e ∈ R).card

theorem multidigraphInDeg_eq_card_filter [Fintype E] [DecidableEq V] (src tgt : E → V)
    (R : Finset V) :
    multidigraphInDeg src tgt R =
      (Finset.univ.filter fun e : E ↦ src e ∉ R ∧ tgt e ∈ R).card := by
  classical
  unfold multidigraphInDeg
  congr 1
  ext e
  simp

/-- A multidigraph `(src, tgt)` is minimally `k`-`s`-`t`-arc-connected if it has `k` arc-disjoint
`s`-`t` dipaths and deleting any single arc leaves fewer than `k` arc-disjoint `s`-`t` dipaths. -/
def MultidigraphIsMinimallyArcConnected (src tgt : E → V) (s t : V) (k : ℕ) : Prop :=
  MultidigraphHasArcDisjointPaths src tgt s t k ∧
    ∀ e₀ : E, ¬ MultidigraphHasArcDisjointPaths
      (fun e : {e : E // e ≠ e₀} ↦ src e.1) (fun e : {e : E // e ≠ e₀} ↦ tgt e.1) s t k

theorem multidigraphIsMinimallyArcConnected_iff {src tgt : E → V} {s t : V} {k : ℕ} :
    MultidigraphIsMinimallyArcConnected src tgt s t k ↔
      MultidigraphHasArcDisjointPaths src tgt s t k ∧
        ∀ e₀ : E, ¬ MultidigraphHasArcDisjointPaths
          (fun e : {e : E // e ≠ e₀} ↦ src e.1) (fun e : {e : E // e ≠ e₀} ↦ tgt e.1) s t k :=
  Iff.rfl

/-- Incoming arc capacity of a vertex set `R` in an integral-capacity network `N`:
$d_N^{\sf in}(R) = \sum_{u \notin R, v \in R} \mathrm{cap}(u, v)$. -/
def networkInCapacity [Fintype V] [DecidableEq V] (N : Network V) (R : Finset V) : ℕ :=
  ∑ u ∈ Finset.univ \ R, ∑ v ∈ R, N.cap u v

theorem networkInCapacity_eq_sum [Fintype V] [DecidableEq V] (N : Network V) (R : Finset V) :
    networkInCapacity N R = ∑ u ∈ Finset.univ \ R, ∑ v ∈ R, N.cap u v := by
  rfl

/-- An integral-capacity network `N` has `k` capacity-respecting simple `s`-`t` paths
(equivalently, every `s`-`t` cut has capacity at least `k`). -/
def NetworkHasPaths [DecidableEq V] (N : Network V) (k : ℕ) : Prop :=
  ∃ P : Fin k → List V, (∀ i, N.posCapDigraph.IsDipath N.s N.t (P i)) ∧
    ∀ u v, (Finset.univ.filter fun i ↦ (u, v) ∈ (P i).zip (P i).tail).card ≤ N.cap u v

theorem networkHasPaths_iff [DecidableEq V] {N : Network V} {k : ℕ} :
    NetworkHasPaths N k ↔
      ∃ P : Fin k → List V, (∀ i, N.posCapDigraph.IsDipath N.s N.t (P i)) ∧
        ∀ u v, (Finset.univ.filter fun i ↦ (u, v) ∈ (P i).zip (P i).tail).card ≤ N.cap u v := by
  rfl

/-- Decrement the capacity of a single ordered pair `(a, b)` in `N` by `1`. -/
@[expose] def networkDecCap [DecidableEq V] (N : Network V) (a b : V) : Network V where
  cap u v := if u = a ∧ v = b then N.cap u v - 1 else N.cap u v
  s := N.s
  t := N.t

@[simp]
theorem networkDecCap_cap [DecidableEq V] (N : Network V) (a b u v : V) :
    (networkDecCap N a b).cap u v = if u = a ∧ v = b then N.cap u v - 1 else N.cap u v :=
  rfl

@[simp]
theorem networkDecCap_s [DecidableEq V] (N : Network V) (a b : V) :
    (networkDecCap N a b).s = N.s :=
  rfl

@[simp]
theorem networkDecCap_t [DecidableEq V] (N : Network V) (a b : V) :
    (networkDecCap N a b).t = N.t :=
  rfl

theorem cutCapacity_networkDecCap [Fintype V] [DecidableEq V] (N : Network V) {a b : V}
    (hab : 0 < N.cap a b) (R : Finset V) :
    (networkDecCap N a b).cutCapacity R + (if a ∈ R ∧ b ∉ R then 1 else 0) = N.cutCapacity R := by
  unfold Network.cutCapacity networkDecCap
  dsimp only
  by_cases habR : a ∈ R ∧ b ∉ R
  · rw [ite_eq_left habR]
    have hb_sdiff : b ∈ Finset.univ \ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, habR.2⟩
    have hrow : (∑ v ∈ Finset.univ \ R,
        if a = a ∧ v = b then N.cap a v - 1 else N.cap a v) + 1 =
        ∑ v ∈ Finset.univ \ R, N.cap a v := by
      rw [← Finset.add_sum_erase _ _ hb_sdiff,
        ← Finset.add_sum_erase (Finset.univ \ R) (fun v ↦ N.cap a v) hb_sdiff]
      have hrest : ∑ v ∈ (Finset.univ \ R).erase b,
          (if a = a ∧ v = b then N.cap a v - 1 else N.cap a v) =
          ∑ v ∈ (Finset.univ \ R).erase b, N.cap a v :=
        Finset.sum_congr rfl fun v hv ↦ by simp [(Finset.mem_erase.mp hv).1]
      rw [hrest, ite_eq_left ⟨rfl, rfl⟩]
      omega
    rw [← Finset.add_sum_erase R _ habR.1,
      ← Finset.add_sum_erase R (fun u ↦ ∑ v ∈ Finset.univ \ R, N.cap u v) habR.1]
    have hother : ∑ u ∈ R.erase a, ∑ v ∈ Finset.univ \ R,
        (if u = a ∧ v = b then N.cap u v - 1 else N.cap u v) =
        ∑ u ∈ R.erase a, ∑ v ∈ Finset.univ \ R, N.cap u v :=
      Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v _ ↦ by
        simp [(Finset.mem_erase.mp hu).1]
    rw [hother]
    omega
  · rw [ite_eq_right habR, add_zero]
    refine Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v hv ↦ ?_
    have hne : ¬ (u = a ∧ v = b) := fun ⟨h1, h2⟩ ↦
      habR ⟨h1 ▸ hu, h2 ▸ (Finset.mem_sdiff.mp hv).2⟩
    simp [hne]

/-- An integral-capacity network `N` is minimally `k`-connected if it has `k` capacity-respecting
`s`-`t` paths and decrementing any positive-capacity arc `(a, b)` by `1` destroys this
property. -/
def NetworkIsMinimallyConnected [DecidableEq V] (N : Network V) (k : ℕ) : Prop :=
  NetworkHasPaths N k ∧
    ∀ a b : V, 0 < N.cap a b → ¬ NetworkHasPaths (networkDecCap N a b) k

theorem networkIsMinimallyConnected_iff [DecidableEq V] {N : Network V} {k : ℕ} :
    NetworkIsMinimallyConnected N k ↔
      NetworkHasPaths N k ∧
        ∀ a b : V, 0 < N.cap a b → ¬ NetworkHasPaths (networkDecCap N a b) k :=
  Iff.rfl

theorem networkHasPaths_iff_forall_isCut [Fintype V] [DecidableEq V] (N : Network V) (k : ℕ) :
    NetworkHasPaths N k ↔ ∀ S : Finset V, N.IsCut S → k ≤ N.cutCapacity S :=
  exists_arcCap_iff_forall_isCut N k

end DirectedConnectivity

end Papers.arxiv_2208_09373
