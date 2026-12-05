module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Apostolos I. Rikos, Gabriele Oliva,
   Christoforos N. Hadjicostis, Karl H. Johansson, "Distributed Finite Time k-means Clustering
   with Quantized Communucation and Transmission Stopping", arXiv:2207.08232 (v1),
   https://arxiv.org/abs/2207.08232. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_08232.Defs

/-!
# Round-Robin Outgoing-Arc Scheduling and Synchronous Max/Min-Consensus

This module formalizes Sections II and III of Apostolos I. Rikos, Gabriele Oliva,
Christoforos N. Hadjicostis, and Karl H. Johansson, *"Distributed Finite Time $k$-means Clustering
with Quantized Communucation and Transmission Stopping"* (`arXiv:2207.08232v1`) under standard Lean
axioms:

1. **Section II — Graph-theoretic properties and round-robin node operation**:
   degree positivity (`outDegree_pos_of_isStronglyConnected`,
   `inDegree_pos_of_isStronglyConnected`), loopless degree and arc-count upper bounds
   (`outDegree_le_card_sub_one_of_isLoopless`, `inDegree_le_card_sub_one_of_isLoopless`,
   `arcCount_le_card_mul_sub_one_of_isLoopless`), strongly connected arc-count lower bounds
   (`card_le_arcCount_of_isStronglyConnected`), diameter bounds
   (`diam_pos_of_isStronglyConnected`, `diam_le_card_sub_one_of_isStronglyConnected`), general
   round-robin outgoing-arc schedule properties (`exists_roundRobinOrder`,
   `RoundRobinOrder.adj_target`, `RoundRobinOrder.target_periodic`,
   `RoundRobinOrder.exists_step_target_eq`), and the concrete directed 3-cycle instance
   (`isLoopless_cycleFinThree`, `arcCount_cycleFinThree`, `outDegree_cycleFinThree`,
   `cycleFinThreeOrder`, `cycleFinThreeOrder_target`).
2. **Section III — Synchronous $\max$- and $\min$-consensus and distributed stopping**:
   one-step monotonicity and closed in-neighborhood bounds
   (`le_maxConsensusStep_of_mem_closedInNeighborhood`, `le_maxConsensusStep_self`,
   `le_maxConsensusStep_of_adj`, `maxConsensusStep_le_iff`, `minConsensusStep_le_self`,
   `minConsensusStep_le_of_adj`, `le_minConsensusStep_iff`), propagation along directed walks
   (`le_maxConsensusIter_of_arrowWalk`, `minConsensusIter_le_of_arrowWalk`) and directed distance
   (`le_maxConsensusIter_of_dist_le`, `minConsensusIter_le_of_dist_le`), finite-time convergence in
   at most `G.diam` steps on strongly connected digraphs (`maxConsensusIter_eq_sup_of_diam_le`,
   `minConsensusIter_eq_inf_of_diam_le`), and vector $\max$/$\min$-consensus stopping equivalence
   (`vecMaxConsensusIter_eq_vecMinConsensusIter_iff`).

## Main declarations

- `Papers.arxiv_2207_08232.outDegree_pos_of_isStronglyConnected`,
  `Papers.arxiv_2207_08232.inDegree_pos_of_isStronglyConnected`,
  `Papers.arxiv_2207_08232.outDegree_le_card_sub_one_of_isLoopless`,
  `Papers.arxiv_2207_08232.inDegree_le_card_sub_one_of_isLoopless`,
  `Papers.arxiv_2207_08232.arcCount_le_card_mul_sub_one_of_isLoopless`,
  `Papers.arxiv_2207_08232.card_le_arcCount_of_isStronglyConnected`,
  `Papers.arxiv_2207_08232.diam_pos_of_isStronglyConnected`,
  `Papers.arxiv_2207_08232.diam_le_card_sub_one_of_isStronglyConnected`
- `Papers.arxiv_2207_08232.exists_roundRobinOrder`,
  `Papers.arxiv_2207_08232.RoundRobinOrder.adj_target`,
  `Papers.arxiv_2207_08232.RoundRobinOrder.target_periodic`,
  `Papers.arxiv_2207_08232.RoundRobinOrder.exists_step_target_eq`,
  `Papers.arxiv_2207_08232.cycleFinThreeOrder`,
  `Papers.arxiv_2207_08232.cycleFinThreeOrder_target`
- `Papers.arxiv_2207_08232.le_maxConsensusIter_of_arrowWalk`,
  `Papers.arxiv_2207_08232.le_maxConsensusIter_of_dist_le`,
  `Papers.arxiv_2207_08232.maxConsensusIter_eq_sup_of_diam_le`,
  `Papers.arxiv_2207_08232.minConsensusIter_le_of_arrowWalk`,
  `Papers.arxiv_2207_08232.minConsensusIter_le_of_dist_le`,
  `Papers.arxiv_2207_08232.minConsensusIter_eq_inf_of_diam_le`,
  `Papers.arxiv_2207_08232.vecMaxConsensusIter_eq_vecMinConsensusIter_iff`

## Source correspondence

- `Paper.tex`:
  - Section II:
    `outDegree_pos_of_isStronglyConnected`, `inDegree_pos_of_isStronglyConnected`,
    `outDegree_le_card_sub_one_of_isLoopless`, `inDegree_le_card_sub_one_of_isLoopless`,
    `arcCount_le_card_mul_sub_one_of_isLoopless`, `card_le_arcCount_of_isStronglyConnected`,
    `diam_pos_of_isStronglyConnected`, `diam_le_card_sub_one_of_isStronglyConnected`,
    `exists_roundRobinOrder`, `RoundRobinOrder.adj_target`, `RoundRobinOrder.target_periodic`,
    `RoundRobinOrder.exists_step_target_eq`, `isLoopless_cycleFinThree`, `arcCount_cycleFinThree`,
    `outDegree_cycleFinThree`, `cycleFinThreeOrder`, `cycleFinThreeOrder_target`.
  - Section III (, Eq. (1)):
    `le_maxConsensusStep_of_mem_closedInNeighborhood`, `le_maxConsensusStep_self`,
    `le_maxConsensusStep_of_adj`, `maxConsensusStep_le_iff`, `maxConsensusIter_mono_steps`,
    `le_maxConsensusIter_of_arrowWalk`, `le_maxConsensusIter_of_dist_le`,
    `maxConsensusIter_le_sup`, `maxConsensusIter_eq_sup_of_diam_le`, `minConsensusStep_le_self`,
    `minConsensusStep_le_of_adj`, `le_minConsensusStep_iff`, `minConsensusIter_le_of_arrowWalk`,
    `minConsensusIter_le_of_dist_le`, `minConsensusIter_eq_inf_of_diam_le`,
    `vecMaxConsensusIter_eq_vecMinConsensusIter_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_08232

open Finset Function Relation Set

/-! ### Section II: Graph-Theoretic Properties and Round-Robin Node Operation -/

section Preliminaries
variable {V : Type*}

/-- In a strongly connected digraph on a finite nontrivial vertex type, every node `j` has at least
one outgoing arc to a distinct node, and hence positive out-degree `0 < G.outDegree j`. -/
theorem outDegree_pos_of_isStronglyConnected [Fintype V] [Nontrivial V] {G : Digraph V}
    (hSC : G.IsStronglyConnected) (j : V) : 0 < G.outDegree j := by
  obtain ⟨v, hv⟩ := exists_ne j
  have hreach : ReflTransGen G.Adj j v := hSC j v
  obtain ⟨w, hadj, -⟩ := TransGen.head'_iff.mp
    ((reflTransGen_iff_eq_or_transGen.mp hreach).resolve_left hv)
  exact Digraph.outDegree_pos_iff.mpr ⟨w, hadj⟩

/-- In a strongly connected digraph on a finite nontrivial vertex type, every node `j` has positive
in-degree `0 < G.inDegree j`. -/
theorem inDegree_pos_of_isStronglyConnected [Fintype V] [Nontrivial V] {G : Digraph V}
    (hSC : G.IsStronglyConnected) (j : V) : 0 < G.inDegree j := by
  rw [← G.outDegree_reverse]
  exact outDegree_pos_of_isStronglyConnected hSC.reverse j

/-- In a loopless finite digraph, the out-degree of every node is at most `Fintype.card V - 1`. -/
theorem outDegree_le_card_sub_one_of_isLoopless [Fintype V] {G : Digraph V}
    (hL : G.IsLoopless) (j : V) : G.outDegree j ≤ Fintype.card V - 1 := by
  classical
  rw [G.outDegree_eq_card_filter j]
  have hsub : Finset.univ.filter (fun w ↦ G.Adj j w) ⊆ Finset.univ.erase j := by
    intro w hw
    rw [Finset.mem_filter] at hw
    exact Finset.mem_erase.mpr ⟨(hL.ne_of_adj hw.2).symm, hw.1⟩
  exact (Finset.card_le_card hsub).trans (by simp [Finset.card_erase_of_mem])

/-- In a loopless finite digraph, the in-degree of every node is at most `Fintype.card V - 1`. -/
theorem inDegree_le_card_sub_one_of_isLoopless [Fintype V] {G : Digraph V}
    (hL : G.IsLoopless) (j : V) : G.inDegree j ≤ Fintype.card V - 1 := by
  rw [← G.outDegree_reverse]
  exact outDegree_le_card_sub_one_of_isLoopless (G.isLoopless_reverse_iff.mpr hL) j

/-- In a loopless finite digraph, the total number of directed arcs is at most
`Fintype.card V * (Fintype.card V - 1)`. -/
theorem arcCount_le_card_mul_sub_one_of_isLoopless [Fintype V] {G : Digraph V}
    (hL : G.IsLoopless) : G.arcCount ≤ Fintype.card V * (Fintype.card V - 1) := by
  rw [← G.sum_outDegree_eq_arcCount]
  calc
    ∑ j : V, G.outDegree j ≤ Finset.univ.card • (Fintype.card V - 1) :=
      Finset.sum_le_card_nsmul Finset.univ (fun j ↦ G.outDegree j) (Fintype.card V - 1)
        fun j _ ↦ outDegree_le_card_sub_one_of_isLoopless hL j
    _ = Fintype.card V * (Fintype.card V - 1) := by simp

/-- In a strongly connected digraph on a finite nontrivial vertex type, the number of directed arcs
is at least `Fintype.card V` and at least `2`. -/
theorem card_le_arcCount_of_isStronglyConnected [Fintype V] [Nontrivial V] {G : Digraph V}
    (hSC : G.IsStronglyConnected) : Fintype.card V ≤ G.arcCount ∧ 2 ≤ G.arcCount := by
  have hcard : Fintype.card V ≤ G.arcCount := by
    rw [← G.sum_outDegree_eq_arcCount]
    calc
      Fintype.card V = Finset.univ.card • 1 := by simp
      _ ≤ ∑ j : V, G.outDegree j :=
        Finset.card_nsmul_le_sum Finset.univ (fun j ↦ G.outDegree j) 1
          fun j _ ↦ outDegree_pos_of_isStronglyConnected hSC j
  exact ⟨hcard, Fintype.one_lt_card.trans_le hcard⟩

/-- In a strongly connected digraph on a finite nontrivial vertex type, the diameter is at least
`1`. -/
theorem diam_pos_of_isStronglyConnected [Finite V] [Nontrivial V] {G : Digraph V}
    (hSC : G.IsStronglyConnected) : 1 ≤ G.diam := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  exact (hSC.dist_pos_of_ne huv).trans_le (hSC.dist_le_diam u v)

/-- In a finite strongly connected digraph, the diameter is at most `Fintype.card V - 1`. -/
theorem diam_le_card_sub_one_of_isStronglyConnected [Fintype V] {G : Digraph V}
    (hSC : G.IsStronglyConnected) : G.diam ≤ Fintype.card V - 1 := by
  rcases isEmpty_or_nonempty V with hE | hNE
  · simp [Digraph.diam_def, Digraph.ediam_def]
  · obtain ⟨u, hu⟩ := hSC.exists_ecc_eq_diam
    have hsum := hSC.sum_ncard_distLayer_eq_card u
    have hle : G.ecc u + 1 ≤ ∑ i ∈ Finset.range (G.ecc u + 1), (G.distLayer u i).ncard := by
      calc
        G.ecc u + 1 = (Finset.range (G.ecc u + 1)).card • 1 := by simp
        _ ≤ ∑ i ∈ Finset.range (G.ecc u + 1), (G.distLayer u i).ncard := by
          refine Finset.card_nsmul_le_sum (Finset.range (G.ecc u + 1))
            (fun i ↦ (G.distLayer u i).ncard) 1 fun i hi ↦ ?_
          rw [Finset.mem_range, Nat.lt_succ_iff] at hi
          exact (Set.ncard_pos (Set.toFinite _)).mpr (hSC.distLayer_nonempty_of_le_ecc hi)
    rw [hsum, hu] at hle
    omega

/-- Every digraph on a finite vertex type admits a round-robin outgoing-arc ordering. -/
theorem exists_roundRobinOrder [Fintype V] (G : Digraph V) : Nonempty (RoundRobinOrder G) := by
  classical
  refine ⟨⟨fun j ↦ Fintype.equivFinOfCardEq ?_⟩⟩
  rw [← Set.toFinset_card, ← Set.ncard_eq_toFinset_card', G.outDegree_def]

/-- When `0 < G.outDegree j`, the round-robin target `P.target j tr` is an out-neighbor of `j`. -/
theorem RoundRobinOrder.adj_target [Fintype V] {G : Digraph V}
    (P : RoundRobinOrder G) {j : V} (h : 0 < G.outDegree j) (tr : ℕ) :
    G.Adj j (P.target j tr) := by
  rw [RoundRobinOrder.target_of_pos P h tr]
  exact ((P.order j).symm ⟨tr % G.outDegree j, Nat.mod_lt tr h⟩).2

/-- The round-robin target selection at node `j` is periodic with period `G.outDegree j`. -/
@[simp] theorem RoundRobinOrder.target_periodic [Fintype V] {G : Digraph V}
    (P : RoundRobinOrder G) (j : V) (tr : ℕ) :
    P.target j (tr + G.outDegree j) = P.target j tr := by
  simp only [RoundRobinOrder.target_def, Nat.add_mod_right]

/-- Within every cycle of `G.outDegree j` consecutive transmissions starting from any counter
`tr₀ : ℕ`, node `j` transmits to each of its out-neighbors `l` (`G.Adj j l`). -/
theorem RoundRobinOrder.exists_step_target_eq [Fintype V] {G : Digraph V}
    (P : RoundRobinOrder G) {j l : V} (hadj : G.Adj j l) (tr₀ : ℕ) :
    ∃ t < G.outDegree j, P.target j (tr₀ + t) = l := by
  have hpos : 0 < G.outDegree j := Digraph.outDegree_pos_iff.mpr ⟨l, hadj⟩
  let k : Fin (G.outDegree j) := P.order j ⟨l, hadj⟩
  let d := G.outDegree j
  let t := (k.1 + d - tr₀ % d) % d
  have ht : t < d := Nat.mod_lt _ hpos
  refine ⟨t, ht, ?_⟩
  have hmod : (tr₀ + t) % d = k.1 := by
    have hrem : tr₀ % d < d := Nat.mod_lt tr₀ hpos
    have hadd : tr₀ % d + (k.1 + d - tr₀ % d) = k.1 + d := by omega
    calc
      (tr₀ + t) % d = (tr₀ % d + t % d) % d := Nat.add_mod tr₀ t d
      _ = (tr₀ % d % d + (k.1 + d - tr₀ % d) % d) % d := by
        rw [Nat.mod_eq_of_lt hrem, Nat.mod_mod]
      _ = (tr₀ % d + (k.1 + d - tr₀ % d)) % d := (Nat.add_mod (tr₀ % d) _ d).symm
      _ = (k.1 + d) % d := by rw [hadd]
      _ = k.1 % d := Nat.add_mod_right k.1 d
      _ = k.1 := Nat.mod_eq_of_lt k.2
  rw [RoundRobinOrder.target_of_pos P hpos (tr₀ + t)]
  have hfin : (⟨(tr₀ + t) % G.outDegree j, Nat.mod_lt (tr₀ + t) hpos⟩ : Fin (G.outDegree j)) = k :=
    Fin.ext hmod
  rw [hfin]
  exact congrArg Subtype.val ((P.order j).symm_apply_apply ⟨l, hadj⟩)

private lemma cycleFinThree_adj_iff_eq_add_one (j w : Fin 3) :
    Digraph.cycleFinThree.Adj j w ↔ w = j + 1 := by
  rw [Digraph.cycleFinThree_adj]
  fin_cases j <;> fin_cases w <;> simp

/-- The directed 3-cycle `Digraph.cycleFinThree` (`0 → 1 → 2 → 0`) is loopless. -/
theorem isLoopless_cycleFinThree : Digraph.cycleFinThree.IsLoopless := by
  rw [Digraph.isLoopless_iff]
  intro v
  fin_cases v <;> simp [Digraph.cycleFinThree_adj]

/-- The directed 3-cycle `Digraph.cycleFinThree` has `3` directed arcs. -/
theorem arcCount_cycleFinThree : Digraph.cycleFinThree.arcCount = 3 := by
  classical
  rw [Digraph.cycleFinThree.arcCount_eq_card_filter]
  have hset :
      Finset.univ.filter (fun p : Fin 3 × Fin 3 ↦ Digraph.cycleFinThree.Adj p.1 p.2) =
        {(0, 1), (1, 2), (2, 0)} := by
    ext ⟨u, v⟩
    fin_cases u <;> fin_cases v <;> simp [Digraph.cycleFinThree_adj]
  rw [hset]
  decide

/-- Every vertex of `Digraph.cycleFinThree` has out-degree `1`. -/
theorem outDegree_cycleFinThree (j : Fin 3) : Digraph.cycleFinThree.outDegree j = 1 := by
  classical
  rw [Digraph.cycleFinThree.outDegree_eq_card_filter j]
  have hset : Finset.univ.filter (fun w : Fin 3 ↦ Digraph.cycleFinThree.Adj j w) = {j + 1} := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      cycleFinThree_adj_iff_eq_add_one]
  rw [hset, Finset.card_singleton]

/-- Canonical round-robin outgoing-arc ordering on the directed 3-cycle `Digraph.cycleFinThree`. -/
noncomputable def cycleFinThreeOrder : RoundRobinOrder Digraph.cycleFinThree :=
  Classical.choice (exists_roundRobinOrder Digraph.cycleFinThree)

/-- Every transmission at vertex `j` of `Digraph.cycleFinThree` under `cycleFinThreeOrder` targets
its unique out-neighbor `j + 1`. -/
@[simp] theorem cycleFinThreeOrder_target (j : Fin 3) (tr : ℕ) :
    cycleFinThreeOrder.target j tr = j + 1 := by
  have hpos : 0 < Digraph.cycleFinThree.outDegree j := by
    rw [outDegree_cycleFinThree]
    omega
  exact (cycleFinThree_adj_iff_eq_add_one j _).mp (cycleFinThreeOrder.adj_target hpos tr)

end Preliminaries

/-! ### Section III: Synchronous Max- and Min-Consensus and Distributed Stopping -/

section Consensus
variable {V α : Type*} [Fintype V] [LinearOrder α]

/-- Any node `i` in `G.closedInNeighborhood j` is bounded above by `maxConsensusStep G x j`. -/
theorem le_maxConsensusStep_of_mem_closedInNeighborhood (G : Digraph V) (x : V → α) {i j : V}
    (hi : i ∈ G.closedInNeighborhood j) : x i ≤ maxConsensusStep G x j := by
  rw [maxConsensusStep_def]
  exact Finset.le_sup' x ((mem_closedInNeighborFinset_iff G i j).mpr hi)

/-- At each `max`-consensus step, a node's value never decreases (`x j ≤ maxConsensusStep G x j`).
-/
theorem le_maxConsensusStep_self (G : Digraph V) (x : V → α) (j : V) :
    x j ≤ maxConsensusStep G x j := by
  exact le_maxConsensusStep_of_mem_closedInNeighborhood G x (G.self_mem_closedInNeighborhood j)

/-- If `G.Adj i j` (so `i` is an in-neighbor of `j`), then `x i ≤ maxConsensusStep G x j`. -/
theorem le_maxConsensusStep_of_adj (G : Digraph V) (x : V → α) {i j : V} (h : G.Adj i j) :
    x i ≤ maxConsensusStep G x j := by
  exact le_maxConsensusStep_of_mem_closedInNeighborhood G x (G.mem_closedInNeighborhood_of_adj h)

/-- Upper-bound characterization of `maxConsensusStep`. -/
theorem maxConsensusStep_le_iff (G : Digraph V) (x : V → α) (j : V) (b : α) :
    maxConsensusStep G x j ≤ b ↔ ∀ i ∈ G.closedInNeighborhood j, x i ≤ b := by
  rw [maxConsensusStep_def, Finset.sup'_le_iff]
  exact forall_congr' fun i ↦ by rw [mem_closedInNeighborFinset_iff]

/-- At any node `j`, `maxConsensusIter G μ x₀ j` is non-decreasing in the step count `μ`. -/
theorem maxConsensusIter_mono_steps (G : Digraph V) {μ₁ μ₂ : ℕ} (h : μ₁ ≤ μ₂)
    (x₀ : V → α) (j : V) :
    maxConsensusIter G μ₁ x₀ j ≤ maxConsensusIter G μ₂ x₀ j := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih =>
    exact ih.trans (by rw [maxConsensusIter_succ]; exact le_maxConsensusStep_self G _ j)

/-- Along any directed walk `p : TauCeti.ArrowWalk G.AdjHom i j` of length `p.length ≤ μ`, the
initial value `x₀ i` propagates to node `j` within `μ` steps of `max`-consensus. -/
theorem le_maxConsensusIter_of_arrowWalk (G : Digraph V) {i j : V}
    (p : TauCeti.ArrowWalk G.AdjHom i j) {μ : ℕ} (hμ : p.length ≤ μ) (x₀ : V → α) :
    x₀ i ≤ maxConsensusIter G μ x₀ j := by
  have hwalk : ∀ {v : V} (q : TauCeti.ArrowWalk G.AdjHom i v),
      x₀ i ≤ maxConsensusIter G q.length x₀ v := by
    intro v q
    induction q with
    | nil =>
      change x₀ i ≤ maxConsensusIter G 0 x₀ i
      rw [maxConsensusIter_zero]
    | @cons u w q e ih =>
      change x₀ i ≤ maxConsensusIter G (TauCeti.ArrowWalk.length q + 1) x₀ w
      rw [maxConsensusIter_succ]
      exact ih.trans (le_maxConsensusStep_of_adj G _ e.down)
  exact (hwalk p).trans (maxConsensusIter_mono_steps G hμ x₀ j)

/-- In a strongly connected digraph `G`, `G.dist i j ≤ μ` implies
`x₀ i ≤ maxConsensusIter G μ x₀ j`. -/
theorem le_maxConsensusIter_of_dist_le {G : Digraph V} (hSC : G.IsStronglyConnected) {i j : V}
    {μ : ℕ} (h : G.dist i j ≤ μ) (x₀ : V → α) :
    x₀ i ≤ maxConsensusIter G μ x₀ j := by
  obtain ⟨p, hp⟩ := hSC.dist_le_iff_exists_arrowWalk.mp h
  exact le_maxConsensusIter_of_arrowWalk G p hp x₀

/-- Every iterate of `maxConsensusIter` is bounded above by the global network maximum. -/
theorem maxConsensusIter_le_sup [Nonempty V] (G : Digraph V) (μ : ℕ) (x₀ : V → α) (j : V) :
    maxConsensusIter G μ x₀ j ≤ Finset.univ.sup' Finset.univ_nonempty x₀ := by
  induction μ generalizing j with
  | zero =>
    rw [maxConsensusIter_zero]
    exact Finset.le_sup' x₀ (Finset.mem_univ j)
  | succ μ ih =>
    rw [maxConsensusIter_succ, maxConsensusStep_le_iff]
    exact fun i _ ↦ ih i

/-- **Finite-time convergence of synchronous `max`-consensus**: on a finite nonempty strongly
connected digraph `G`, for every `s ≥ G.diam` and every node `j : V`, `maxConsensusIter G s x₀ j`
equals the exact network maximum `Finset.univ.sup' Finset.univ_nonempty x₀`. -/
theorem maxConsensusIter_eq_sup_of_diam_le [Nonempty V] {G : Digraph V}
    (hSC : G.IsStronglyConnected) {s : ℕ} (hs : G.diam ≤ s) (x₀ : V → α) (j : V) :
    maxConsensusIter G s x₀ j = Finset.univ.sup' Finset.univ_nonempty x₀ := by
  refine le_antisymm (maxConsensusIter_le_sup G s x₀ j) ?_
  rw [Finset.sup'_le_iff]
  intro i _
  exact le_maxConsensusIter_of_dist_le hSC ((hSC.dist_le_diam i j).trans hs) x₀

private lemma minConsensusStep_eq_dual (G : Digraph V) (x : V → α) (j : V) :
    minConsensusStep G x j =
      OrderDual.ofDual (maxConsensusStep (α := αᵒᵈ) G (fun i ↦ OrderDual.toDual (x i)) j) := by
  rw [minConsensusStep_def, maxConsensusStep_def]
  rfl

private lemma minConsensusIter_eq_dual (G : Digraph V) (μ : ℕ) (x₀ : V → α) (j : V) :
    minConsensusIter G μ x₀ j =
      OrderDual.ofDual
        (maxConsensusIter (α := αᵒᵈ) G μ (fun i ↦ OrderDual.toDual (x₀ i)) j) := by
  induction μ generalizing j with
  | zero =>
    rw [minConsensusIter_zero, maxConsensusIter_zero]
    rfl
  | succ μ ih =>
    rw [minConsensusIter_succ, maxConsensusIter_succ, minConsensusStep_eq_dual]
    congr 1
    rw [maxConsensusStep_def, maxConsensusStep_def]
    refine Finset.sup'_congr (closedInNeighborFinset_nonempty G j) rfl fun i _ ↦ ?_
    rw [ih i, OrderDual.toDual_ofDual]

/-- At each `min`-consensus step, a node's value never increases (`minConsensusStep G x j ≤ x j`).
-/
theorem minConsensusStep_le_self (G : Digraph V) (x : V → α) (j : V) :
    minConsensusStep G x j ≤ x j := by
  rw [minConsensusStep_eq_dual]
  exact le_maxConsensusStep_self (α := αᵒᵈ) G (fun i ↦ OrderDual.toDual (x i)) j

/-- If `G.Adj i j` (so `i` is an in-neighbor of `j`), then `minConsensusStep G x j ≤ x i`. -/
theorem minConsensusStep_le_of_adj (G : Digraph V) (x : V → α) {i j : V} (h : G.Adj i j) :
    minConsensusStep G x j ≤ x i := by
  rw [minConsensusStep_eq_dual]
  exact le_maxConsensusStep_of_adj (α := αᵒᵈ) G (fun k ↦ OrderDual.toDual (x k)) h

/-- Lower-bound characterization of `minConsensusStep`. -/
theorem le_minConsensusStep_iff (G : Digraph V) (x : V → α) (j : V) (b : α) :
    b ≤ minConsensusStep G x j ↔ ∀ i ∈ G.closedInNeighborhood j, b ≤ x i := by
  rw [minConsensusStep_eq_dual]
  exact maxConsensusStep_le_iff (α := αᵒᵈ) G (fun i ↦ OrderDual.toDual (x i)) j
    (OrderDual.toDual b)

/-- Along any directed walk `p : TauCeti.ArrowWalk G.AdjHom i j` of length `p.length ≤ μ`,
`minConsensusIter G μ x₀ j ≤ x₀ i`. -/
theorem minConsensusIter_le_of_arrowWalk (G : Digraph V) {i j : V}
    (p : TauCeti.ArrowWalk G.AdjHom i j) {μ : ℕ} (hμ : p.length ≤ μ) (x₀ : V → α) :
    minConsensusIter G μ x₀ j ≤ x₀ i := by
  rw [minConsensusIter_eq_dual]
  exact le_maxConsensusIter_of_arrowWalk (α := αᵒᵈ) G p hμ (fun k ↦ OrderDual.toDual (x₀ k))

/-- In a strongly connected digraph `G`, `G.dist i j ≤ μ` implies
`minConsensusIter G μ x₀ j ≤ x₀ i`. -/
theorem minConsensusIter_le_of_dist_le {G : Digraph V} (hSC : G.IsStronglyConnected) {i j : V}
    {μ : ℕ} (h : G.dist i j ≤ μ) (x₀ : V → α) :
    minConsensusIter G μ x₀ j ≤ x₀ i := by
  rw [minConsensusIter_eq_dual]
  exact le_maxConsensusIter_of_dist_le (α := αᵒᵈ) hSC h (fun k ↦ OrderDual.toDual (x₀ k))

/-- **Finite-time convergence of synchronous `min`-consensus**: on a finite nonempty strongly
connected digraph `G`, for every `s ≥ G.diam` and every node `j : V`, `minConsensusIter G s x₀ j`
equals the exact network minimum `Finset.univ.inf' Finset.univ_nonempty x₀`. -/
theorem minConsensusIter_eq_inf_of_diam_le [Nonempty V] {G : Digraph V}
    (hSC : G.IsStronglyConnected) {s : ℕ} (hs : G.diam ≤ s) (x₀ : V → α) (j : V) :
    minConsensusIter G s x₀ j = Finset.univ.inf' Finset.univ_nonempty x₀ := by
  rw [minConsensusIter_eq_dual,
    maxConsensusIter_eq_sup_of_diam_le (α := αᵒᵈ) hSC hs (fun k ↦ OrderDual.toDual (x₀ k)) j]
  rfl

/-- **Distributed stopping characterization**: on a strongly connected finite digraph `G`, after
`s ≥ G.diam` synchronous consensus steps, the componentwise maximum and minimum vectors at node `j`
coincide if and only if all nodes hold identical vectors (`∀ i₁ i₂ : V, x₀ i₁ = x₀ i₂`). -/
theorem vecMaxConsensusIter_eq_vecMinConsensusIter_iff {d : ℕ} {G : Digraph V}
    (hSC : G.IsStronglyConnected) {s : ℕ} (hs : G.diam ≤ s)
    (x₀ : V → Fin d → α) (j : V) :
    vecMaxConsensusIter G s x₀ j = vecMinConsensusIter G s x₀ j ↔
      ∀ i₁ i₂ : V, x₀ i₁ = x₀ i₂ := by
  have : Nonempty V := ⟨j⟩
  constructor
  · intro h i₁ i₂
    ext a
    have ha := congrFun h a
    rw [vecMaxConsensusIter_apply, vecMinConsensusIter_apply,
      maxConsensusIter_eq_sup_of_diam_le hSC hs, minConsensusIter_eq_inf_of_diam_le hSC hs] at ha
    have hle₁ : x₀ i₁ a ≤ x₀ i₂ a :=
      (Finset.le_sup' (fun i ↦ x₀ i a) (Finset.mem_univ i₁)).trans
        (ha.le.trans (Finset.inf'_le (fun i ↦ x₀ i a) (Finset.mem_univ i₂)))
    have hle₂ : x₀ i₂ a ≤ x₀ i₁ a :=
      (Finset.le_sup' (fun i ↦ x₀ i a) (Finset.mem_univ i₂)).trans
        (ha.le.trans (Finset.inf'_le (fun i ↦ x₀ i a) (Finset.mem_univ i₁)))
    exact le_antisymm hle₁ hle₂
  · intro h
    ext a
    rw [vecMaxConsensusIter_apply, vecMinConsensusIter_apply,
      maxConsensusIter_eq_sup_of_diam_le hSC hs, minConsensusIter_eq_inf_of_diam_le hSC hs]
    have hsup : Finset.univ.sup' Finset.univ_nonempty (fun i ↦ x₀ i a) = x₀ j a := by
      refine le_antisymm ?_ (Finset.le_sup' (fun i ↦ x₀ i a) (Finset.mem_univ j))
      rw [Finset.sup'_le_iff]
      intro i _
      rw [h i j]
    have hinf : Finset.univ.inf' Finset.univ_nonempty (fun i ↦ x₀ i a) = x₀ j a := by
      refine le_antisymm (Finset.inf'_le (fun i ↦ x₀ i a) (Finset.mem_univ j)) ?_
      rw [Finset.le_inf'_iff]
      intro i _
      rw [h i j]
    exact hsup.trans hinf.symm

end Consensus

end Papers.arxiv_2207_08232
