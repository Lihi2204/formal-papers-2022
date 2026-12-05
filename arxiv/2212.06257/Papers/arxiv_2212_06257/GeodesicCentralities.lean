module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Böttcher, Mason A. Porter, "Complex
   networks with complex weights", arXiv:2212.06257 (v1), https://arxiv.org/abs/2212.06257, DOI:
   https://doi.org/10.1103/PhysRevE.109.024314. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_06257.Defs

/-!
# Geodesic Betweenness and Closeness Centralities

Formalization of Section VII (, Eqs. (27)–(28) and Fig. 5 table) of
Böttcher and Porter, *Complex networks with complex weights* (`arXiv:2212.06257v1`).

## Main declarations

- `geodesicBetweenness_nonneg`, `geodesicCloseness_nonneg`: nonnegativity of normalized geodesic
  betweenness (`3 ≤ N`) and connected-graph closeness (`2 ≤ N`) centralities.
- `geodesicCloseness_pos_and_le_one_of_connected`, `geodesicCloseness_nonneg_le_one`: strict
  positivity on connected graphs (`2 ≤ N`) and `[0, 1]` normalization bounds on arbitrary finite
  simple graphs.
- `k2DisjK1Graph`, `geodesicCloseness_k2DisjK1_zero`, `geodesicCloseness_k2DisjK1_two`:
  disconnected `K_2 ⊔ K_1` witness confirming `geodesicCloseness` vanishes on nodes with
  unreachable vertices.
- `shortestPathCount_self`, `shortestPathThroughCount_self_of_ne`, `shortestPathCount_adj`,
  `shortestPathThroughCount_adj_of_ne`: general shortest-walk counting identities for
  `SimpleGraph.shortestPathCount` and `SimpleGraph.shortestPathThroughCount`.
- `threeNodeStarGraph`, `threeNodeStar_walk_length_two_1_2`, `threeNodeStar_walk_length_two_2_1`:
  unweighted 3-node star graph (hub `0`, leaves `1` and `2`, Fig. 5) and uniqueness of its
  length-2 leaf-to-leaf shortest walks passing through hub `0`.
- `geodesicBetweenness_threeNodeStar_zero`, `geodesicBetweenness_threeNodeStar_one`,
  `geodesicBetweenness_threeNodeStar_two`, `geodesicCloseness_threeNodeStar_zero`,
  `geodesicCloseness_threeNodeStar_one`, `geodesicCloseness_threeNodeStar_two`: exact geodesic
  betweenness `(1, 0, 0)` and closeness `(1, 2/3, 2/3)` of the 3-node network (Fig. 5 table).

## Source correspondence

- `cplx-weights.tex`, Section VII (,
  Eqs. (27)–(28) and Fig. 5 table, lines 557–598).

## Formalization notes

None in Section VII geodesic centralities; all results hold under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_2212_06257

open scoped BigOperators

public section

section GeodesicCentralities

variable {V : Type*}

/-- Normalized geodesic betweenness centrality is nonnegative when `3 ≤ Fintype.card V`. -/
theorem geodesicBetweenness_nonneg [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (i : V) (hcard : 3 ≤ Fintype.card V) :
    0 ≤ geodesicBetweenness G i := by
  rw [geodesicBetweenness_def]
  have hN : (3 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard
  have hden : 0 < ((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) - 2) := by nlinarith
  refine mul_nonneg (one_div_nonneg.mpr hden.le) ?_
  refine Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦ ?_
  split_ifs
  · exact le_rfl
  · positivity

/-- Geodesic closeness centrality is nonnegative on any connected graph with
`2 ≤ Fintype.card V`. -/
theorem geodesicCloseness_nonneg [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (i : V) (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    0 ≤ geodesicCloseness G i := by
  rw [geodesicCloseness_eq_of_reachable G i hcard (hG.preconnected i)]
  have hN : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard
  refine div_nonneg (by linarith) ?_
  exact Finset.sum_nonneg fun j _ ↦ Nat.cast_nonneg _

private lemma geodesicCloseness_pos_and_le_one_of_reachable [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (i : V) (hcard : 2 ≤ Fintype.card V)
    (hreach : ∀ j : V, G.Reachable i j) :
    0 < geodesicCloseness G i ∧ geodesicCloseness G i ≤ 1 := by
  have hN : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard
  have hnum : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by linarith
  have hcard_filt : ((Finset.univ.filter (· ≠ i)).card : ℝ) = (Fintype.card V : ℝ) - 1 := by
    rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one]
  have hle : (Fintype.card V : ℝ) - 1 ≤
      ∑ j ∈ Finset.univ.filter (· ≠ i), (G.dist i j : ℝ) := by
    calc
      (Fintype.card V : ℝ) - 1
        = ∑ _j ∈ Finset.univ.filter (· ≠ i), (1 : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard_filt]
      _ ≤ ∑ j ∈ Finset.univ.filter (· ≠ i), (G.dist i j : ℝ) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hne : i ≠ j := (Finset.mem_filter.mp hj).2.symm
            have hpos : 1 ≤ G.dist i j := Nat.succ_le_of_lt ((hreach j).pos_dist_of_ne hne)
            exact_mod_cast hpos
  have hden : 0 < ∑ j ∈ Finset.univ.filter (· ≠ i), (G.dist i j : ℝ) :=
    lt_of_lt_of_le hnum hle
  rw [geodesicCloseness_eq_of_reachable G i hcard hreach]
  exact ⟨div_pos hnum hden, (div_le_one hden).mpr hle⟩

/-- On any connected finite graph with `2 ≤ Fintype.card V`, geodesic closeness centrality lies
in `(0, 1]`. -/
theorem geodesicCloseness_pos_and_le_one_of_connected [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (i : V) (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    0 < geodesicCloseness G i ∧ geodesicCloseness G i ≤ 1 :=
  geodesicCloseness_pos_and_le_one_of_reachable G i hcard (hG.preconnected i)

/-- Geodesic closeness centrality always lies in `[0, 1]` on any finite simple graph. -/
theorem geodesicCloseness_nonneg_le_one [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (i : V) :
    0 ≤ geodesicCloseness G i ∧ geodesicCloseness G i ≤ 1 := by
  by_cases hcard : Fintype.card V ≤ 1
  · rw [geodesicCloseness_eq_zero_of_card_le_one G i hcard]
    norm_num
  · by_cases hreach : ∀ j : V, G.Reachable i j
    · have hpos := geodesicCloseness_pos_and_le_one_of_reachable G i (by omega) hreach
      exact ⟨hpos.1.le, hpos.2⟩
    · rw [geodesicCloseness_eq_zero_of_not_reachable G i hreach]
      norm_num

private lemma finsetWalkLength_self [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (j : V) :
    G.finsetWalkLength (G.dist j j) j j = {SimpleGraph.Walk.nil} := by
  rw [SimpleGraph.dist_self]
  ext p
  rw [SimpleGraph.mem_finsetWalkLength_iff, SimpleGraph.Walk.length_eq_zero_iff,
    ← SimpleGraph.Walk.eq_nil_iff_nil, Finset.mem_singleton]

/-- Between any vertex `j` and itself, the unique shortest walk is the empty walk `nil`. -/
theorem shortestPathCount_self [Fintype V] (G : SimpleGraph V) (j : V) :
    G.shortestPathCount j j = 1 := by
  classical
  rw [SimpleGraph.shortestPathCount_apply, finsetWalkLength_self, Finset.card_singleton]

/-- No shortest walk from `j` to `j` passes through a distinct vertex `i ≠ j`. -/
theorem shortestPathThroughCount_self_of_ne [Fintype V]
    (G : SimpleGraph V) {j i : V} (hji : j ≠ i) :
    G.shortestPathThroughCount j j i = 0 := by
  classical
  rw [SimpleGraph.shortestPathThroughCount_apply, finsetWalkLength_self, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  intro p hp
  rw [Finset.mem_singleton] at hp
  subst hp
  simp [SimpleGraph.Walk.support_nil, hji.symm]

private lemma finsetWalkLength_adj [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {j k : V} (hadj : G.Adj j k) :
    G.finsetWalkLength (G.dist j k) j k = {hadj.toWalk} := by
  rw [G.dist_eq_one_iff_adj.mpr hadj]
  ext p
  rw [SimpleGraph.mem_finsetWalkLength_iff, Finset.mem_singleton]
  constructor
  · intro hp
    exact SimpleGraph.Walk.eq_of_length_le_one hp.le (by simp [hadj.length_toWalk])
  · rintro rfl
    exact hadj.length_toWalk

/-- Between any two adjacent vertices `j` and `k`, there is a unique shortest walk. -/
theorem shortestPathCount_adj [Fintype V] (G : SimpleGraph V) {j k : V} (hadj : G.Adj j k) :
    G.shortestPathCount j k = 1 := by
  classical
  rw [SimpleGraph.shortestPathCount_apply, finsetWalkLength_adj G hadj, Finset.card_singleton]

/-- No shortest walk between adjacent vertices `j` and `k` passes through a vertex `i` distinct
from both `j` and `k`. -/
theorem shortestPathThroughCount_adj_of_ne [Fintype V]
    (G : SimpleGraph V) {j k i : V} (hadj : G.Adj j k) (hji : j ≠ i) (hki : k ≠ i) :
    G.shortestPathThroughCount j k i = 0 := by
  classical
  rw [SimpleGraph.shortestPathThroughCount_apply, finsetWalkLength_adj G hadj, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  intro p hp
  rw [Finset.mem_singleton] at hp
  subst hp
  simp [hadj.support_toWalk, hji.symm, hki.symm]

end GeodesicCentralities

section DisconnectedClosenessWitness

/-- Disconnected three-node graph `K_2 ⊔ K_1` with edge `0 ~ 1` and isolated vertex `2`. -/
def k2DisjK1Graph : SimpleGraph (Fin 3) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

@[simp]
theorem k2DisjK1Graph_adj (i j : Fin 3) :
    k2DisjK1Graph.Adj i j ↔ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) :=
  Iff.rfl

private lemma k2DisjK1Graph_ne_two_of_walk {u v : Fin 3}
    (p : k2DisjK1Graph.Walk u v) (hu : u ≠ 2) : v ≠ 2 := by
  induction p with
  | nil => exact hu
  | @cons _ b _ hadj _ ih =>
    apply ih
    rw [k2DisjK1Graph_adj] at hadj
    rcases hadj with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide

private lemma k2DisjK1Graph_not_reachable_zero_two :
    ¬ k2DisjK1Graph.Reachable 0 2 := by
  rintro ⟨p⟩
  exact absurd rfl (k2DisjK1Graph_ne_two_of_walk p (by decide))

/-- Vertex `0` of `k2DisjK1Graph` has closeness `0` because vertex `2` is unreachable (no `2 > 1`
or disconnected-distance artifact). -/
theorem geodesicCloseness_k2DisjK1_zero :
    geodesicCloseness k2DisjK1Graph 0 = 0 :=
  geodesicCloseness_eq_zero_of_not_reachable k2DisjK1Graph 0
    fun h ↦ k2DisjK1Graph_not_reachable_zero_two (h 2)

/-- Isolated vertex `2` of `k2DisjK1Graph` has closeness `0` (no `0 / 0` artifact). -/
theorem geodesicCloseness_k2DisjK1_two :
    geodesicCloseness k2DisjK1Graph 2 = 0 :=
  geodesicCloseness_eq_zero_of_not_reachable k2DisjK1Graph 2
    fun h ↦ k2DisjK1Graph_not_reachable_zero_two (h 0).symm

end DisconnectedClosenessWitness

section ThreeNodeStarNetwork

/-- Three-node star graph with hub `0` adjacent to leaves `1` and `2` (Fig. 5). -/
def threeNodeStarGraph : SimpleGraph (Fin 3) where
  Adj i j := (i = 0 ∧ (j = 1 ∨ j = 2)) ∨ ((i = 1 ∨ i = 2) ∧ j = 0)
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

@[simp]
theorem threeNodeStarGraph_adj (i j : Fin 3) :
    threeNodeStarGraph.Adj i j ↔
      (i = 0 ∧ (j = 1 ∨ j = 2)) ∨ ((i = 1 ∨ i = 2) ∧ j = 0) :=
  Iff.rfl

/-- Decidable adjacency relation for `threeNodeStarGraph`. -/
scoped instance instDecidableRelThreeNodeStarGraphAdj : DecidableRel threeNodeStarGraph.Adj :=
  fun i j ↦
    inferInstanceAs (Decidable ((i = 0 ∧ (j = 1 ∨ j = 2)) ∨ ((i = 1 ∨ i = 2) ∧ j = 0)))

private lemma threeNodeStarGraph_dist_zero_one : threeNodeStarGraph.dist 0 1 = 1 :=
  threeNodeStarGraph.dist_eq_one_iff_adj.mpr (by decide)

private lemma threeNodeStarGraph_dist_zero_two : threeNodeStarGraph.dist 0 2 = 1 :=
  threeNodeStarGraph.dist_eq_one_iff_adj.mpr (by decide)

private lemma threeNodeStarGraph_dist_one_zero : threeNodeStarGraph.dist 1 0 = 1 :=
  threeNodeStarGraph.dist_eq_one_iff_adj.mpr (by decide)

private lemma threeNodeStarGraph_dist_two_zero : threeNodeStarGraph.dist 2 0 = 1 :=
  threeNodeStarGraph.dist_eq_one_iff_adj.mpr (by decide)

private lemma threeNodeStarGraph_dist_one_two : threeNodeStarGraph.dist 1 2 = 2 := by
  have hadj10 : threeNodeStarGraph.Adj 1 0 := by decide
  have hadj02 : threeNodeStarGraph.Adj 0 2 := by decide
  have hle : threeNodeStarGraph.dist 1 2 ≤ 2 := by
    calc
      threeNodeStarGraph.dist 1 2
        ≤ threeNodeStarGraph.dist 1 0 + threeNodeStarGraph.dist 0 2 :=
          hadj10.reachable.dist_triangle_left 2
      _ = 1 + 1 := by
          rw [threeNodeStarGraph_dist_one_zero, threeNodeStarGraph_dist_zero_two]
  have hreach : threeNodeStarGraph.Reachable 1 2 := hadj10.reachable.trans hadj02.reachable
  have hne0 : threeNodeStarGraph.dist 1 2 ≠ 0 := by
    intro h0
    have heq : (1 : Fin 3) = 2 := hreach.dist_eq_zero_iff.mp h0
    exact absurd heq (by decide)
  have hne1 : threeNodeStarGraph.dist 1 2 ≠ 1 := by
    intro h1
    have hadj12 : threeNodeStarGraph.Adj 1 2 := SimpleGraph.dist_eq_one_iff_adj.mp h1
    exact absurd hadj12 (by decide)
  omega

private lemma threeNodeStarGraph_dist_two_one : threeNodeStarGraph.dist 2 1 = 2 := by
  rw [SimpleGraph.dist_comm, threeNodeStarGraph_dist_one_two]

private lemma threeNodeStarGraph_adj_leaf_eq_zero {a v : Fin 3}
    (ha : a = 1 ∨ a = 2) (h : threeNodeStarGraph.Adj a v) : v = 0 := by
  rcases ha with rfl | rfl <;> fin_cases v <;>
    first | rfl | exact absurd h (by decide)

private lemma threeNodeStar_walk_length_two_leaf {a b : Fin 3}
    (ha : a = 1 ∨ a = 2) (hab : a ≠ b)
    (hadja0 : threeNodeStarGraph.Adj a 0) (hadj0b : threeNodeStarGraph.Adj 0 b)
    {p : threeNodeStarGraph.Walk a b} (hp : p.length = 2) :
    p = SimpleGraph.Walk.cons hadja0 (SimpleGraph.Walk.cons hadj0b SimpleGraph.Walk.nil) := by
  cases p with
  | nil => exact absurd rfl hab
  | cons h1 q =>
    have hv : _ = (0 : Fin 3) := threeNodeStarGraph_adj_leaf_eq_zero ha h1
    subst hv
    have hq : q.length = 1 := by simpa using hp
    have hqeq : q = hadj0b.toWalk :=
      SimpleGraph.Walk.eq_of_length_le_one hq.le (by simp [hadj0b.length_toWalk])
    rw [hqeq]

/-- Every length-2 walk in `threeNodeStarGraph` from `1` to `2` passes through `0` and equals
`cons hadj10 (cons hadj02 nil)`. -/
theorem threeNodeStar_walk_length_two_1_2
    (hadj10 : threeNodeStarGraph.Adj 1 0) (hadj02 : threeNodeStarGraph.Adj 0 2)
    {p : threeNodeStarGraph.Walk 1 2} (hp : p.length = 2) :
    0 ∈ p.support ∧
      p = SimpleGraph.Walk.cons hadj10 (SimpleGraph.Walk.cons hadj02 SimpleGraph.Walk.nil) := by
  have hpeq :=
    threeNodeStar_walk_length_two_leaf (Or.inl rfl) (by decide) hadj10 hadj02 hp
  refine ⟨?_, hpeq⟩
  rw [hpeq]
  simp

/-- Every length-2 walk in `threeNodeStarGraph` from `2` to `1` passes through `0` and equals
`cons hadj20 (cons hadj01 nil)`. -/
theorem threeNodeStar_walk_length_two_2_1
    (hadj20 : threeNodeStarGraph.Adj 2 0) (hadj01 : threeNodeStarGraph.Adj 0 1)
    {p : threeNodeStarGraph.Walk 2 1} (hp : p.length = 2) :
    0 ∈ p.support ∧
      p = SimpleGraph.Walk.cons hadj20 (SimpleGraph.Walk.cons hadj01 SimpleGraph.Walk.nil) := by
  have hpeq :=
    threeNodeStar_walk_length_two_leaf (Or.inr rfl) (by decide) hadj20 hadj01 hp
  refine ⟨?_, hpeq⟩
  rw [hpeq]
  simp

private lemma threeNodeStar_finsetWalkLength_leaf {a b : Fin 3}
    (ha : a = 1 ∨ a = 2) (hab : a ≠ b)
    (hadja0 : threeNodeStarGraph.Adj a 0) (hadj0b : threeNodeStarGraph.Adj 0 b)
    (hdist : threeNodeStarGraph.dist a b = 2) :
    threeNodeStarGraph.finsetWalkLength (threeNodeStarGraph.dist a b) a b =
      {SimpleGraph.Walk.cons hadja0 (SimpleGraph.Walk.cons hadj0b SimpleGraph.Walk.nil)} := by
  rw [hdist]
  ext p
  rw [SimpleGraph.mem_finsetWalkLength_iff, Finset.mem_singleton]
  exact ⟨threeNodeStar_walk_length_two_leaf ha hab hadja0 hadj0b, by rintro rfl; rfl⟩

private lemma shortestPathCount_threeNodeStar_leaf {a b : Fin 3}
    (ha : a = 1 ∨ a = 2) (hab : a ≠ b)
    (hadja0 : threeNodeStarGraph.Adj a 0) (hadj0b : threeNodeStarGraph.Adj 0 b)
    (hdist : threeNodeStarGraph.dist a b = 2) :
    threeNodeStarGraph.shortestPathCount a b = 1 := by
  rw [SimpleGraph.shortestPathCount_apply,
    threeNodeStar_finsetWalkLength_leaf ha hab hadja0 hadj0b hdist, Finset.card_singleton]

private lemma shortestPathThroughCount_threeNodeStar_leaf_zero {a b : Fin 3}
    (ha : a = 1 ∨ a = 2) (hab : a ≠ b)
    (hadja0 : threeNodeStarGraph.Adj a 0) (hadj0b : threeNodeStarGraph.Adj 0 b)
    (hdist : threeNodeStarGraph.dist a b = 2) :
    threeNodeStarGraph.shortestPathThroughCount a b 0 = 1 := by
  rw [SimpleGraph.shortestPathThroughCount_apply,
    threeNodeStar_finsetWalkLength_leaf ha hab hadja0 hadj0b hdist,
    Finset.filter_singleton]
  simp

/-- Normalized geodesic betweenness centrality of hub node `0` in `threeNodeStarGraph` is `1`
(Fig. 5 table). -/
theorem geodesicBetweenness_threeNodeStar_zero :
    geodesicBetweenness threeNodeStarGraph 0 = 1 := by
  rw [geodesicBetweenness_def]
  have hfilt : Finset.univ.filter (· ≠ (0 : Fin 3)) = ({1, 2} : Finset (Fin 3)) := by decide
  have hadj10 : threeNodeStarGraph.Adj 1 0 := by decide
  have hadj02 : threeNodeStarGraph.Adj 0 2 := by decide
  have hadj20 : threeNodeStarGraph.Adj 2 0 := by decide
  have hadj01 : threeNodeStarGraph.Adj 0 1 := by decide
  have hc12 := shortestPathCount_threeNodeStar_leaf (Or.inl rfl) (by decide)
    hadj10 hadj02 threeNodeStarGraph_dist_one_two
  have hc21 := shortestPathCount_threeNodeStar_leaf (Or.inr rfl) (by decide)
    hadj20 hadj01 threeNodeStarGraph_dist_two_one
  have ht12 := shortestPathThroughCount_threeNodeStar_leaf_zero (Or.inl rfl) (by decide)
    hadj10 hadj02 threeNodeStarGraph_dist_one_two
  have ht21 := shortestPathThroughCount_threeNodeStar_leaf_zero (Or.inr rfl) (by decide)
    hadj20 hadj01 threeNodeStarGraph_dist_two_one
  rw [hfilt]
  simp [shortestPathCount_self,
    shortestPathThroughCount_self_of_ne threeNodeStarGraph (by decide : (1 : Fin 3) ≠ 0),
    shortestPathThroughCount_self_of_ne threeNodeStarGraph (by decide : (2 : Fin 3) ≠ 0),
    hc12, hc21, ht12, ht21]
  norm_num

private lemma geodesicBetweenness_threeNodeStar_leaf {i : Fin 3} (j : Fin 3)
    (h0j : threeNodeStarGraph.Adj 0 j) (hj0 : threeNodeStarGraph.Adj j 0)
    (h0i : (0 : Fin 3) ≠ i) (hji : j ≠ i)
    (hfilt : Finset.univ.filter (· ≠ i) = ({0, j} : Finset (Fin 3))) :
    geodesicBetweenness threeNodeStarGraph i = 0 := by
  rw [geodesicBetweenness_def, hfilt]
  simp [shortestPathCount_self,
    shortestPathThroughCount_self_of_ne threeNodeStarGraph h0i,
    shortestPathThroughCount_self_of_ne threeNodeStarGraph hji,
    shortestPathCount_adj threeNodeStarGraph h0j,
    shortestPathCount_adj threeNodeStarGraph hj0,
    shortestPathThroughCount_adj_of_ne threeNodeStarGraph h0j h0i hji,
    shortestPathThroughCount_adj_of_ne threeNodeStarGraph hj0 hji h0i]

/-- Normalized geodesic betweenness centrality of leaf node `1` in `threeNodeStarGraph` is `0`
(Fig. 5 table). -/
theorem geodesicBetweenness_threeNodeStar_one :
    geodesicBetweenness threeNodeStarGraph 1 = 0 :=
  geodesicBetweenness_threeNodeStar_leaf (2 : Fin 3) (by decide) (by decide) (by decide)
    (by decide) (by decide)

/-- Normalized geodesic betweenness centrality of leaf node `2` in `threeNodeStarGraph` is `0`
(Fig. 5 table). -/
theorem geodesicBetweenness_threeNodeStar_two :
    geodesicBetweenness threeNodeStarGraph 2 = 0 :=
  geodesicBetweenness_threeNodeStar_leaf (1 : Fin 3) (by decide) (by decide) (by decide)
    (by decide) (by decide)

private lemma threeNodeStarGraph_reachable_zero (v : Fin 3) :
    threeNodeStarGraph.Reachable 0 v := by
  fin_cases v
  · exact SimpleGraph.Reachable.refl 0
  · exact SimpleGraph.Adj.reachable (by decide)
  · exact SimpleGraph.Adj.reachable (by decide)

private lemma threeNodeStarGraph_reachable (i j : Fin 3) :
    threeNodeStarGraph.Reachable i j :=
  (threeNodeStarGraph_reachable_zero i).symm.trans (threeNodeStarGraph_reachable_zero j)

private lemma geodesicCloseness_threeNodeStar_of_filter {i a b : Fin 3} (hab : a ≠ b)
    (hfilt : Finset.univ.filter (· ≠ i) = ({a, b} : Finset (Fin 3)))
    {da db : ℕ} (ha : threeNodeStarGraph.dist i a = da)
    (hb : threeNodeStarGraph.dist i b = db) :
    geodesicCloseness threeNodeStarGraph i = 2 / ((da : ℝ) + (db : ℝ)) := by
  have hcard : 2 ≤ Fintype.card (Fin 3) := by decide
  rw [geodesicCloseness_eq_of_reachable threeNodeStarGraph i hcard
    (threeNodeStarGraph_reachable i), hfilt, Finset.sum_pair hab, ha, hb]
  norm_num

/-- Geodesic closeness centrality of hub node `0` in `threeNodeStarGraph` is `1` (Fig. 5 table). -/
theorem geodesicCloseness_threeNodeStar_zero :
    geodesicCloseness threeNodeStarGraph 0 = 1 := by
  rw [geodesicCloseness_threeNodeStar_of_filter (by decide : (1 : Fin 3) ≠ 2) (by decide)
    threeNodeStarGraph_dist_zero_one threeNodeStarGraph_dist_zero_two]
  norm_num

/-- Geodesic closeness centrality of leaf node `1` in `threeNodeStarGraph` is `2 / 3`
(Fig. 5 table). -/
theorem geodesicCloseness_threeNodeStar_one :
    geodesicCloseness threeNodeStarGraph 1 = 2 / 3 := by
  rw [geodesicCloseness_threeNodeStar_of_filter (by decide : (0 : Fin 3) ≠ 2) (by decide)
    threeNodeStarGraph_dist_one_zero threeNodeStarGraph_dist_one_two]
  norm_num

/-- Geodesic closeness centrality of leaf node `2` in `threeNodeStarGraph` is `2 / 3`
(Fig. 5 table). -/
theorem geodesicCloseness_threeNodeStar_two :
    geodesicCloseness threeNodeStarGraph 2 = 2 / 3 := by
  rw [geodesicCloseness_threeNodeStar_of_filter (by decide : (0 : Fin 3) ≠ 1) (by decide)
    threeNodeStarGraph_dist_two_zero threeNodeStarGraph_dist_two_one]
  norm_num

end ThreeNodeStarNetwork

end

end Papers.arxiv_2212_06257
