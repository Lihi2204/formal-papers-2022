module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Hessert and Sudipta Mallik,
   "The Inverse of the Incidence Matrix of a Unicyclic Graph", arXiv:2201.02580 (v1),
   https://arxiv.org/abs/2201.02580. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_02580.CycleForest
public import Papers.arxiv_2201_02580.Preliminaries

import PaperLib.Combinatorics.SimpleGraph.RootedTree
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Candidate Moore–Penrose Inverse and Parity Lemmas for Even Unicyclic Graphs

This module formalizes the candidate matrix `H` (`unicyclicPinvCandidate`), endpoint opposite-parity
lemmas, cycle-edge endpoint independence, and parity and
weighted-sum identities for even unicyclic graphs from Section 2 of Ryan
Hessert and Sudipta Mallik, *"The Inverse of the Incidence Matrix of a Unicyclic Graph"*
(`arXiv:2201.02580v1`, `main.tex` lines 114–125 and 187–286).

## Main declarations

* `Papers.arxiv_2201_02580.neg_one_pow_eq_neg_of_odd_add`,
  `Papers.arxiv_2201_02580.colorSign_mul_cancel`,
  `Papers.arxiv_2201_02580.neg_one_pow_dist_eq_colorSign`,
  `Papers.arxiv_2201_02580.coloringBool_of_isBipartite`:
  bipartite sign factorization helpers.
* `Papers.arxiv_2201_02580.four_le_unicyclicCycle_length`,
  `Papers.arxiv_2201_02580.four_le_card`,
  `Papers.arxiv_2201_02580.edgeDist_eq_dist_of_mem_nonCycleCompVerts`,
  `Papers.arxiv_2201_02580.edgeDist_eq_dist_of_mem_cycleCompVerts`,
  `Papers.arxiv_2201_02580.neg_one_pow_edgeDist_succ_of_adj_nonCycle`,
  `Papers.arxiv_2201_02580.neg_one_pow_edgeDist_eq_of_adj_nonCycle`,
  `Papers.arxiv_2201_02580.neg_one_pow_edgeDist_succ_of_adj_cycle`,
  `Papers.arxiv_2201_02580.neg_one_pow_edgeDist_eq_of_adj_cycle`,
  `Papers.arxiv_2201_02580.sum_deleteEdge_dist_endpoints_real`:
  cycle-length and vertex-count lower bounds, bridge edge-distance sign laws, and real cycle
  endpoint distance sum.
* `Papers.arxiv_2201_02580.deleteEdge_dist_closestCycleVertex_opposite_parity`,
  `Papers.arxiv_2201_02580.odd_add_deleteEdge_dist`,
  `Papers.arxiv_2201_02580.deleteEdge_dist_opposite_parity`:
  opposite-parity lemmas.
* `Papers.arxiv_2201_02580.unicyclicPinvCycleNumerator_indep`,
  `Papers.arxiv_2201_02580.unicyclicPinvCandidate_cycleEntry_indep`:
  endpoint independence of the cycle-edge entry.
* `Papers.arxiv_2201_02580.unicyclicPinvCandidate`,
  `Papers.arxiv_2201_02580.unicyclicPinvCandidate_def`,
  `Papers.arxiv_2201_02580.unicyclicPinvCandidate_apply`,
  `Papers.arxiv_2201_02580.unicyclicPinvCandidate_apply_of_notMem_of_mem_nonCycleCompVerts`,
  `Papers.arxiv_2201_02580.unicyclicPinvCandidate_apply_of_notMem_of_mem_cycleCompVerts`,
  `Papers.arxiv_2201_02580.unicyclicPinvCandidate_apply_of_mem`:
  candidate Moore–Penrose inverse matrix `H` (`\eqref{m^+ formula}`) and its entrywise rules.
* `Papers.arxiv_2201_02580.parity1_nonCycle_nonCycle_of_mem_nonCycleCompVerts`,
  `Papers.arxiv_2201_02580.parity1_nonCycle_nonCycle_of_mem_cycleCompVerts`,
  `Papers.arxiv_2201_02580.parity1_nonCycle_nonCycle`,
  `Papers.arxiv_2201_02580.parity1_nonCycle_cycle_of_mem_nonCycleCompVerts`,
  `Papers.arxiv_2201_02580.parity1_nonCycle_cycle_of_mem_cycleCompVerts`,
  `Papers.arxiv_2201_02580.parity1_nonCycle_cycle`,
  `Papers.arxiv_2201_02580.parity1_cycle`,
  `Papers.arxiv_2201_02580.parity1_weighted_sum`:
  parity sign laws and weighted branch-distance identity.

## Source correspondence

* `main.tex` (Section 2, lines 114–125 and 187–286):
  - Equation (`\eqref{m^+ formula}`): `unicyclicPinvCandidate`.
  - Proposition (, lines 189–194): `unicyclicPinvCycleNumerator_indep`,
    `unicyclicPinvCandidate_cycleEntry_indep`, and `unicyclicPinvCandidate_apply_of_mem`.
  - Lemma (, lines 197–217):
    `deleteEdge_dist_closestCycleVertex_opposite_parity`, `odd_add_deleteEdge_dist`,
    and `deleteEdge_dist_opposite_parity`.
  - Lemma (, lines 241–286):
    `parity1_nonCycle_nonCycle`, `parity1_nonCycle_cycle`, `parity1_cycle`,
    and `parity1_weighted_sum`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_02580

open SimpleGraph
open scoped Matrix

/-! ### 1. Bipartite Sign and Bridge Distance Relations -/

section BipartiteAndBridge

/-- If `a + b` is odd, then `(-1 : ℝ) ^ a = -(-1 : ℝ) ^ b`. -/
theorem neg_one_pow_eq_neg_of_odd_add {a b : ℕ} (h : Odd (a + b)) :
    (-1 : ℝ) ^ a = -(-1 : ℝ) ^ b := by
  have hmul : (-1 : ℝ) ^ a * (-1 : ℝ) ^ b = -1 := by
    rw [← pow_add]
    exact h.neg_one_pow
  rcases Nat.even_or_odd b with hb | hb <;>
    [rw [hb.neg_one_pow] at hmul ⊢; rw [hb.neg_one_pow] at hmul ⊢] <;> linarith

/-- Sign-cancellation product across an intermediate vertex `y` under a `Bool` coloring. -/
theorem colorSign_mul_cancel {V : Type*} {G : SimpleGraph V} (c : G.Coloring Bool) (x y z : V) :
    ((if c x then (1 : ℝ) else -1) * (if c y then 1 else -1)) *
        ((if c y then 1 else -1) * (if c z then 1 else -1)) =
      (if c x then (1 : ℝ) else -1) * (if c z then 1 else -1) := by
  cases c x <;> cases c y <;> cases c z <;> norm_num

/-- In a connected graph equipped with a `Bool` coloring, `(-1 : ℝ) ^ H.dist x y` factors as the
product of the color signs at `x` and `y`. -/
theorem neg_one_pow_dist_eq_colorSign {V : Type*} {H : SimpleGraph V}
    (hConn : H.Connected) (c : H.Coloring Bool) (x y : V) :
    (-1 : ℝ) ^ H.dist x y = (if c x then (1 : ℝ) else -1) * (if c y then 1 else -1) := by
  rw [← distSignMatrix_apply, distSignMatrix_apply_of_isBipartite hConn c x y]
  cases c x <;> cases c y <;> norm_num

/-- Every bipartite graph admits a `Bool`-valued proper coloring. -/
theorem coloringBool_of_isBipartite {V : Type*} {G : SimpleGraph V}
    (hBip : G.IsBipartite) : Nonempty (G.Coloring Bool) := by
  obtain ⟨c₂⟩ := hBip
  exact ⟨G.recolorOfEquiv finTwoEquiv c₂⟩

variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]

/-- The unique cycle of an even unicyclic graph has length at least `4`. -/
theorem four_le_unicyclicCycle_length (hU : G.IsUnicyclic) (hBip : G.IsBipartite) :
    4 ≤ (unicyclicCycle hU).length := by
  obtain ⟨k, hk⟩ := (isBipartite_iff_even_unicyclicCycle_length hU).mp hBip
  have h3 := three_le_unicyclicCycle_length hU
  omega

/-- Every even unicyclic graph has at least `4` vertices. -/
theorem four_le_card (hU : G.IsUnicyclic) (hBip : G.IsBipartite) : 4 ≤ Fintype.card V :=
  (four_le_unicyclicCycle_length hU hBip).trans (unicyclicCycle hU).length_le_card

/-- For a bridge `e = s(r, s)` outside the cycle with `r ∈ G \ e[C]` and `s ∈ G \ e(C)`, every
vertex `j ∈ G \ e(C)` satisfies `G.edgeDist j e = G.dist s j`. -/
theorem edgeDist_eq_dist_of_mem_nonCycleCompVerts (hU : G.IsUnicyclic) {e : Sym2 V}
    {r s j : V} (he : e = s(r, s)) (hadj : G.Adj r s) (hr : r ∈ cycleCompVerts hU e)
    (hs : s ∈ nonCycleCompVerts hU e) (hj : j ∈ nonCycleCompVerts hU e) :
    G.edgeDist j e = G.dist s j := by
  subst he
  have hdist := dist_cross_bridge hU hadj hr hs hr hj
  rw [dist_self, zero_add] at hdist
  rw [edgeDist_mk, G.dist_comm (u := j) (v := r), G.dist_comm (u := j) (v := s), hdist]
  exact min_eq_right (by omega)

/-- For a bridge `e = s(r, s)` outside the cycle with `r ∈ G \ e[C]` and `s ∈ G \ e(C)`, every
vertex `j ∈ G \ e[C]` satisfies `G.edgeDist j e = G.dist r j`. -/
theorem edgeDist_eq_dist_of_mem_cycleCompVerts (hU : G.IsUnicyclic) {e : Sym2 V}
    {r s j : V} (he : e = s(r, s)) (hadj : G.Adj r s) (hr : r ∈ cycleCompVerts hU e)
    (hs : s ∈ nonCycleCompVerts hU e) (hj : j ∈ cycleCompVerts hU e) :
    G.edgeDist j e = G.dist r j := by
  subst he
  have hdist := dist_cross_bridge hU hadj hr hs hj hs
  rw [dist_self, add_zero] at hdist
  rw [edgeDist_mk, hdist, min_eq_left (by omega), G.dist_comm (u := j) (v := r)]

/-- Bridge sign flip across a non-cycle edge `s(i, u)` directed from `i ∈ G \ e(C)` toward
`u ∈ G \ e[C]` when `j ∈ G \ e[C]`. -/
theorem neg_one_pow_edgeDist_succ_of_adj_nonCycle (hU : G.IsUnicyclic)
    {i u j : V} (hadj : G.Adj i u) (hi : i ∈ nonCycleCompVerts hU s(i, u))
    (hu : u ∈ cycleCompVerts hU s(i, u)) (hj : j ∈ cycleCompVerts hU s(i, u)) :
    (-1 : ℝ) ^ G.edgeDist j s(i, u) = -(-1 : ℝ) ^ G.dist i j := by
  have hdist := dist_cross_bridge hU hadj.symm (by rwa [Sym2.eq_swap])
    (by rwa [Sym2.eq_swap]) (by rwa [Sym2.eq_swap]) (by rwa [Sym2.eq_swap])
  rw [dist_self, add_zero, G.dist_comm (u := j) (v := i), G.dist_comm (u := j) (v := u)] at hdist
  rw [edgeDist_mk, G.dist_comm (u := j) (v := i), G.dist_comm (u := j) (v := u), hdist,
    min_eq_right (by omega), pow_succ']
  ring

/-- Bridge sign preservation across a non-cycle edge `s(i, u)` directed from `i ∈ G \ e(C)` toward
`u ∈ G \ e[C]` when `j ∈ G \ e(C)`. -/
theorem neg_one_pow_edgeDist_eq_of_adj_nonCycle (hU : G.IsUnicyclic)
    {i u j : V} (hadj : G.Adj i u) (hi : i ∈ nonCycleCompVerts hU s(i, u))
    (hu : u ∈ cycleCompVerts hU s(i, u)) (hj : j ∈ nonCycleCompVerts hU s(i, u)) :
    (-1 : ℝ) ^ G.edgeDist j s(i, u) = (-1 : ℝ) ^ G.dist i j := by
  have hdist := dist_cross_bridge hU hadj.symm (by rwa [Sym2.eq_swap])
    (by rwa [Sym2.eq_swap]) (by rwa [Sym2.eq_swap]) (by rwa [Sym2.eq_swap])
  rw [dist_self, zero_add] at hdist
  rw [edgeDist_mk, G.dist_comm (u := j) (v := i), G.dist_comm (u := j) (v := u), hdist,
    min_eq_left (by omega)]

/-- Bridge sign flip across a non-cycle edge `s(i, v)` directed from `i ∈ G \ e[C]` toward
`v ∈ G \ e(C)` when `j ∈ G \ e(C)`. -/
theorem neg_one_pow_edgeDist_succ_of_adj_cycle (hU : G.IsUnicyclic)
    {i v j : V} (hadj : G.Adj i v) (hi : i ∈ cycleCompVerts hU s(i, v))
    (hv : v ∈ nonCycleCompVerts hU s(i, v)) (hj : j ∈ nonCycleCompVerts hU s(i, v)) :
    (-1 : ℝ) ^ G.edgeDist j s(i, v) = -(-1 : ℝ) ^ G.dist i j := by
  have hdist := dist_cross_bridge hU hadj hi hv hi hj
  rw [dist_self, zero_add] at hdist
  rw [edgeDist_mk, G.dist_comm (u := j) (v := i), G.dist_comm (u := j) (v := v), hdist,
    min_eq_right (by omega), add_comm 1 (G.dist v j), pow_succ']
  ring

/-- Bridge sign preservation across a non-cycle edge `s(i, v)` directed from `i ∈ G \ e[C]` toward
`v ∈ G \ e(C)` when `j ∈ G \ e[C]`. -/
theorem neg_one_pow_edgeDist_eq_of_adj_cycle (hU : G.IsUnicyclic)
    {i v j : V} (hadj : G.Adj i v) (hi : i ∈ cycleCompVerts hU s(i, v))
    (hv : v ∈ nonCycleCompVerts hU s(i, v)) (hj : j ∈ cycleCompVerts hU s(i, v)) :
    (-1 : ℝ) ^ G.edgeDist j s(i, v) = (-1 : ℝ) ^ G.dist i j := by
  have hdist := dist_cross_bridge hU hadj hi hv hj hv
  rw [dist_self, add_zero] at hdist
  rw [edgeDist_mk, hdist, min_eq_left (by omega), G.dist_comm (u := j) (v := i)]

/-- Real-valued form of `sum_dist_cycle_endpoints_deleteEdge` expressing
`d_{G \ s(r, s)}(s, t)` as `|C| - 1 - d_{G \ s(r, s)}(r, t)`. -/
theorem sum_deleteEdge_dist_endpoints_real (hU : G.IsUnicyclic) {r s t : V}
    (he : s(r, s) ∈ (unicyclicCycle hU).edges) (ht : t ∈ unicyclicCycleVerts hU) :
    ((G.deleteEdges {s(r, s)}).dist s t : ℝ) =
      ((unicyclicCycle hU).length : ℝ) - 1 - ((G.deleteEdges {s(r, s)}).dist r t : ℝ) := by
  have h3 := three_le_unicyclicCycle_length hU
  have h0 : (((G.deleteEdges {s(r, s)}).dist r t + (G.deleteEdges {s(r, s)}).dist s t : ℕ) : ℝ) =
      (((unicyclicCycle hU).length - 1 : ℕ) : ℝ) := by
    exact_mod_cast sum_dist_cycle_endpoints_deleteEdge hU he ht
  rw [Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ (unicyclicCycle hU).length), Nat.cast_one] at h0
  linarith

end BipartiteAndBridge

/-! ### 2. Opposite-Parity Lemmas and Endpoint Independence -/

section ParityAndIndep

variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]

/-- Distances from `r` and `s` to `closestCycleVertex hU j` in `G.deleteEdges {s(r, s)}` have
opposite parities for any cycle edge `s(r, s)`. -/
theorem deleteEdge_dist_closestCycleVertex_opposite_parity (hU : G.IsUnicyclic)
    (hBip : G.IsBipartite) {r s : V} (he : s(r, s) ∈ (unicyclicCycle hU).edges) (j : V) :
    Odd ((G.deleteEdges {s(r, s)}).dist r (closestCycleVertex hU j) +
      (G.deleteEdges {s(r, s)}).dist s (closestCycleVertex hU j)) := by
  rw [sum_dist_cycle_endpoints_deleteEdge hU he (closestCycleVertex_mem hU j)]
  obtain ⟨k, hk⟩ := (isBipartite_iff_even_unicyclicCycle_length hU).mp hBip
  have h3 := three_le_unicyclicCycle_length hU
  exact ⟨k - 1, by omega⟩

/-- Distances from `r` and `s` to `j` in `G.deleteEdges {s(r, s)}` sum to an odd number. -/
theorem odd_add_deleteEdge_dist (hU : G.IsUnicyclic) (hBip : G.IsBipartite) {r s : V}
    (he : s(r, s) ∈ (unicyclicCycle hU).edges) (j : V) :
    Odd ((G.deleteEdges {s(r, s)}).dist r j + (G.deleteEdges {s(r, s)}).dist s j) := by
  rw [deleteEdge_dist_eq_add_dist_closestCycleVertex hU he
      (mem_unicyclicCycleVerts_of_mem_edges hU he (Sym2.mem_mk_left r s)) j,
    deleteEdge_dist_eq_add_dist_closestCycleVertex hU he
      (mem_unicyclicCycleVerts_of_mem_edges hU he (Sym2.mem_mk_right r s)) j]
  obtain ⟨k, hk⟩ := deleteEdge_dist_closestCycleVertex_opposite_parity hU hBip he j
  exact ⟨k + G.dist j (closestCycleVertex hU j), by omega⟩

/-- `(-1) ^ d_{G \ s(r, s)}(r, j) = -(-1) ^ d_{G \ s(r, s)}(s, j)` for any cycle edge
`s(r, s)`. -/
theorem deleteEdge_dist_opposite_parity (hU : G.IsUnicyclic) (hBip : G.IsBipartite) {r s : V}
    (he : s(r, s) ∈ (unicyclicCycle hU).edges) (j : V) :
    (-1 : ℝ) ^ (G.deleteEdges {s(r, s)}).dist r j =
      -(-1 : ℝ) ^ (G.deleteEdges {s(r, s)}).dist s j :=
  neg_one_pow_eq_neg_of_odd_add (odd_add_deleteEdge_dist hU hBip he j)

/-- Proposition  in unscaled numerator form: for any cycle edge `s(r, s)` of
an even unicyclic graph `G` and any vertex `j`, the numerator of `h_{i, j}` is independent of
whether endpoint `r` or `s` is chosen. -/
theorem unicyclicPinvCycleNumerator_indep (hU : G.IsUnicyclic) (hBip : G.IsBipartite)
    {r s : V} (he : s(r, s) ∈ (unicyclicCycle hU).edges) (j : V) :
    (-1 : ℝ) ^ (G.deleteEdges {s(r, s)}).dist r j *
      (-(Fintype.card V : ℝ) *
        ((G.deleteEdges {s(r, s)}).dist r (closestCycleVertex hU j) : ℝ) +
        ∑ t ∈ unicyclicCycleVerts hU,
          (branchSize hU t : ℝ) * ((G.deleteEdges {s(r, s)}).dist r t : ℝ)) =
    (-1 : ℝ) ^ (G.deleteEdges {s(r, s)}).dist s j *
      (-(Fintype.card V : ℝ) *
        ((G.deleteEdges {s(r, s)}).dist s (closestCycleVertex hU j) : ℝ) +
        ∑ t ∈ unicyclicCycleVerts hU,
          (branchSize hU t : ℝ) * ((G.deleteEdges {s(r, s)}).dist s t : ℝ)) := by
  have hsum_n : ∑ t ∈ unicyclicCycleVerts hU, (branchSize hU t : ℝ) = (Fintype.card V : ℝ) := by
    exact_mod_cast sum_branchSize_eq_card hU
  have hsum_s : ∑ t ∈ unicyclicCycleVerts hU,
      (branchSize hU t : ℝ) * ((G.deleteEdges {s(r, s)}).dist s t : ℝ) =
      (((unicyclicCycle hU).length : ℝ) - 1) * (Fintype.card V : ℝ) -
        ∑ t ∈ unicyclicCycleVerts hU,
          (branchSize hU t : ℝ) * ((G.deleteEdges {s(r, s)}).dist r t : ℝ) := by
    rw [Finset.sum_congr rfl fun t ht ↦ by rw [sum_deleteEdge_dist_endpoints_real hU he ht],
      show ∑ t ∈ unicyclicCycleVerts hU, (branchSize hU t : ℝ) * (((unicyclicCycle hU).length : ℝ) -
        1 - ((G.deleteEdges {s(r, s)}).dist r t : ℝ)) = ∑ t ∈ unicyclicCycleVerts hU,
        ((branchSize hU t : ℝ) * (((unicyclicCycle hU).length : ℝ) - 1) -
          (branchSize hU t : ℝ) * ((G.deleteEdges {s(r, s)}).dist r t : ℝ)) from
        Finset.sum_congr rfl fun t _ ↦ by ring,
      Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_n, mul_comm]
  rw [deleteEdge_dist_opposite_parity hU hBip he j,
    sum_deleteEdge_dist_endpoints_real hU he (closestCycleVertex_mem hU j), hsum_s]
  ring

/-- Endpoint independence for cycle-edge entries of `unicyclicPinvCandidate`. -/
theorem unicyclicPinvCandidate_cycleEntry_indep (hU : G.IsUnicyclic) (hBip : G.IsBipartite)
    {r s : V} (he : s(r, s) ∈ (unicyclicCycle hU).edges) (j : V) :
    ((-1 : ℝ) ^ (G.deleteEdges {s(r, s)}).dist r j *
      (-(Fintype.card V : ℝ) *
        ((G.deleteEdges {s(r, s)}).dist r (closestCycleVertex hU j) : ℝ) +
        ∑ t ∈ unicyclicCycleVerts hU,
          (branchSize hU t : ℝ) * ((G.deleteEdges {s(r, s)}).dist r t : ℝ))) /
        ((Fintype.card V : ℝ) * ((unicyclicCycle hU).length : ℝ)) =
    ((-1 : ℝ) ^ (G.deleteEdges {s(r, s)}).dist s j *
      (-(Fintype.card V : ℝ) *
        ((G.deleteEdges {s(r, s)}).dist s (closestCycleVertex hU j) : ℝ) +
        ∑ t ∈ unicyclicCycleVerts hU,
          (branchSize hU t : ℝ) * ((G.deleteEdges {s(r, s)}).dist s t : ℝ))) /
        ((Fintype.card V : ℝ) * ((unicyclicCycle hU).length : ℝ)) := by
  rw [unicyclicPinvCycleNumerator_indep hU hBip he j]

end ParityAndIndep

/-! ### 3. Candidate Moore–Penrose Inverse Matrix `H` -/

section CandidateDef

variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- The candidate Moore–Penrose inverse matrix `H : Matrix G.edgeFinset V ℝ` of the vertex-edge
incidence matrix of an even unicyclic graph `G` (`\eqref{m^+ formula}`). -/
noncomputable def unicyclicPinvCandidate (hU : G.IsUnicyclic) : Matrix G.edgeFinset V ℝ :=
  Matrix.of fun e j ↦
    if e.1 ∈ (unicyclicCycle hU).edges then
      ((-1 : ℝ) ^ (G.deleteEdges {e.1}).dist e.1.out.1 j *
        (-(Fintype.card V : ℝ) *
          ((G.deleteEdges {e.1}).dist e.1.out.1 (closestCycleVertex hU j) : ℝ) +
          ∑ t ∈ unicyclicCycleVerts hU,
            (branchSize hU t : ℝ) * ((G.deleteEdges {e.1}).dist e.1.out.1 t : ℝ))) /
        ((Fintype.card V : ℝ) * ((unicyclicCycle hU).length : ℝ))
    else if j ∈ nonCycleCompVerts hU e.1 then
      (-1 : ℝ) ^ G.edgeDist j e.1 * ((cycleCompVerts hU e.1).card : ℝ) / (Fintype.card V : ℝ)
    else
      (-1 : ℝ) ^ G.edgeDist j e.1 * ((nonCycleCompVerts hU e.1).card : ℝ) / (Fintype.card V : ℝ)

/-- Definitional unfolding of `unicyclicPinvCandidate`. -/
theorem unicyclicPinvCandidate_def (hU : G.IsUnicyclic) :
    unicyclicPinvCandidate hU = Matrix.of fun e j ↦
      if e.1 ∈ (unicyclicCycle hU).edges then
        ((-1 : ℝ) ^ (G.deleteEdges {e.1}).dist e.1.out.1 j *
          (-(Fintype.card V : ℝ) *
            ((G.deleteEdges {e.1}).dist e.1.out.1 (closestCycleVertex hU j) : ℝ) +
            ∑ t ∈ unicyclicCycleVerts hU,
              (branchSize hU t : ℝ) * ((G.deleteEdges {e.1}).dist e.1.out.1 t : ℝ))) /
          ((Fintype.card V : ℝ) * ((unicyclicCycle hU).length : ℝ))
      else if j ∈ nonCycleCompVerts hU e.1 then
        (-1 : ℝ) ^ G.edgeDist j e.1 * ((cycleCompVerts hU e.1).card : ℝ) / (Fintype.card V : ℝ)
      else
        (-1 : ℝ) ^ G.edgeDist j e.1 * ((nonCycleCompVerts hU e.1).card : ℝ) /
          (Fintype.card V : ℝ) := by
  unfold unicyclicPinvCandidate
  rfl

/-- Entrywise evaluation of `unicyclicPinvCandidate`. -/
@[simp, grind =]
theorem unicyclicPinvCandidate_apply (hU : G.IsUnicyclic) (e : G.edgeFinset) (j : V) :
    unicyclicPinvCandidate hU e j =
      if e.1 ∈ (unicyclicCycle hU).edges then
        ((-1 : ℝ) ^ (G.deleteEdges {e.1}).dist e.1.out.1 j *
          (-(Fintype.card V : ℝ) *
            ((G.deleteEdges {e.1}).dist e.1.out.1 (closestCycleVertex hU j) : ℝ) +
            ∑ t ∈ unicyclicCycleVerts hU,
              (branchSize hU t : ℝ) * ((G.deleteEdges {e.1}).dist e.1.out.1 t : ℝ))) /
          ((Fintype.card V : ℝ) * ((unicyclicCycle hU).length : ℝ))
      else if j ∈ nonCycleCompVerts hU e.1 then
        (-1 : ℝ) ^ G.edgeDist j e.1 * ((cycleCompVerts hU e.1).card : ℝ) / (Fintype.card V : ℝ)
      else
        (-1 : ℝ) ^ G.edgeDist j e.1 * ((nonCycleCompVerts hU e.1).card : ℝ) /
          (Fintype.card V : ℝ) := by
  unfold unicyclicPinvCandidate
  rfl

/-- Non-cycle evaluation of `unicyclicPinvCandidate hU e j` for `j ∈ nonCycleCompVerts hU e.1`. -/
theorem unicyclicPinvCandidate_apply_of_notMem_of_mem_nonCycleCompVerts (hU : G.IsUnicyclic)
    {e : G.edgeFinset} (he : e.1 ∉ (unicyclicCycle hU).edges)
    {j : V} (hj : j ∈ nonCycleCompVerts hU e.1) :
    unicyclicPinvCandidate hU e j =
      (-1 : ℝ) ^ G.edgeDist j e.1 * ((cycleCompVerts hU e.1).card : ℝ) / (Fintype.card V : ℝ) := by
  simp [he, hj]

/-- Non-cycle evaluation of `unicyclicPinvCandidate hU e j` for `j ∈ cycleCompVerts hU e.1`. -/
theorem unicyclicPinvCandidate_apply_of_notMem_of_mem_cycleCompVerts (hU : G.IsUnicyclic)
    {e : G.edgeFinset} (he : e.1 ∉ (unicyclicCycle hU).edges)
    {j : V} (hj : j ∈ cycleCompVerts hU e.1) :
    unicyclicPinvCandidate hU e j =
      (-1 : ℝ) ^ G.edgeDist j e.1 * ((nonCycleCompVerts hU e.1).card : ℝ) /
        (Fintype.card V : ℝ) := by
  have hnot : j ∉ nonCycleCompVerts hU e.1 := fun hmem ↦ (mem_nonCycleCompVerts_iff hU).mp hmem hj
  simp [he, hnot]

/-- Cycle-edge evaluation of `unicyclicPinvCandidate hU e j` at any endpoint `r ∈ e.1`. -/
theorem unicyclicPinvCandidate_apply_of_mem (hU : G.IsUnicyclic) (hBip : G.IsBipartite)
    {e : G.edgeFinset} (he : e.1 ∈ (unicyclicCycle hU).edges) {r : V} (hr : r ∈ e.1) (j : V) :
    unicyclicPinvCandidate hU e j =
      ((-1 : ℝ) ^ (G.deleteEdges {e.1}).dist r j *
        (-(Fintype.card V : ℝ) *
          ((G.deleteEdges {e.1}).dist r (closestCycleVertex hU j) : ℝ) +
          ∑ t ∈ unicyclicCycleVerts hU,
            (branchSize hU t : ℝ) * ((G.deleteEdges {e.1}).dist r t : ℝ))) /
        ((Fintype.card V : ℝ) * ((unicyclicCycle hU).length : ℝ)) := by
  simp only [unicyclicPinvCandidate_apply, he, ↓reduceIte]
  have hout := e.1.mk_fst_out_snd_out
  rw [← hout, Sym2.mem_iff] at hr
  rcases hr with rfl | rfl
  · rfl
  · have he' : s(e.1.out.1, e.1.out.2) ∈ (unicyclicCycle hU).edges := by rwa [hout]
    simpa [hout] using unicyclicPinvCandidate_cycleEntry_indep hU hBip he' j

end CandidateDef

/-! ### 4. Parity Sign Laws and Weighted Branch Sum -/

section ParityOne

variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]

private lemma parity1_nonCycle_aux (hU : G.IsUnicyclic) (hBip : G.IsBipartite) {e : Sym2 V}
    (he : e ∈ G.edgeSet) (hnot : e ∉ (unicyclicCycle hU).edges) :
    ∃ r s : V, ∃ c : G.Coloring Bool,
      (∀ v ∈ nonCycleCompVerts hU e,
        (-1 : ℝ) ^ G.edgeDist v e = (if c s then (1 : ℝ) else -1) * (if c v then 1 else -1)) ∧
      (∀ v ∈ cycleCompVerts hU e,
        (-1 : ℝ) ^ G.edgeDist v e = (if c r then (1 : ℝ) else -1) * (if c v then 1 else -1)) ∧
      (if c r then (1 : ℝ) else -1) = -(if c s then (1 : ℝ) else -1) := by
  obtain ⟨c⟩ := coloringBool_of_isBipartite hBip
  obtain ⟨r, s, heq, hadj, hr, hs⟩ := exists_split_endpoints_of_notMem hU he hnot
  refine ⟨r, s, c, fun v hv ↦ ?_, fun v hv ↦ ?_, ?_⟩
  · rw [edgeDist_eq_dist_of_mem_nonCycleCompVerts hU heq hadj hr hs hv]
    exact neg_one_pow_dist_eq_colorSign hU.1 c s v
  · rw [edgeDist_eq_dist_of_mem_cycleCompVerts hU heq hadj hr hs hv]
    exact neg_one_pow_dist_eq_colorSign hU.1 c r v
  · have hne : c r ≠ c s := c.valid hadj
    cases hcr : c r <;> cases hcs : c s <;> simp_all

/-- For a non-cycle edge `e` and `j, k ∈ G \ e(C)`,
`(-1) ^ (d(e, k) + d(k, j)) = (-1) ^ d(e, j)`. -/
theorem parity1_nonCycle_nonCycle_of_mem_nonCycleCompVerts (hU : G.IsUnicyclic)
    (hBip : G.IsBipartite) {e : Sym2 V} (he : e ∈ G.edgeSet) (hnot : e ∉ (unicyclicCycle hU).edges)
    {j k : V} (hj : j ∈ nonCycleCompVerts hU e) (hk : k ∈ nonCycleCompVerts hU e) :
    (-1 : ℝ) ^ (G.edgeDist k e + G.dist k j) = (-1 : ℝ) ^ G.edgeDist j e := by
  obtain ⟨_, s, c, hnon, _, _⟩ := parity1_nonCycle_aux hU hBip he hnot
  rw [pow_add, hnon k hk, hnon j hj, neg_one_pow_dist_eq_colorSign hU.1 c k j]
  exact colorSign_mul_cancel c s k j

/-- For a non-cycle edge `e`, `j ∈ G \ e(C)`, and `k ∈ G \ e[C]`,
`(-1) ^ (d(e, k) + d(k, j)) = -(-1) ^ d(e, j)`. -/
theorem parity1_nonCycle_nonCycle_of_mem_cycleCompVerts (hU : G.IsUnicyclic)
    (hBip : G.IsBipartite) {e : Sym2 V} (he : e ∈ G.edgeSet) (hnot : e ∉ (unicyclicCycle hU).edges)
    {j k : V} (hj : j ∈ nonCycleCompVerts hU e) (hk : k ∈ cycleCompVerts hU e) :
    (-1 : ℝ) ^ (G.edgeDist k e + G.dist k j) = -(-1 : ℝ) ^ G.edgeDist j e := by
  obtain ⟨_, s, c, hnon, hcyc, hrs⟩ := parity1_nonCycle_aux hU hBip he hnot
  rw [pow_add, hcyc k hk, hnon j hj, neg_one_pow_dist_eq_colorSign hU.1 c k j, hrs]
  linarith [colorSign_mul_cancel c s k j]

/-- Combined parity sign laws for a non-cycle edge `e` and `j ∈ nonCycleCompVerts hU e`. -/
theorem parity1_nonCycle_nonCycle (hU : G.IsUnicyclic) (hBip : G.IsBipartite)
    {e : Sym2 V} (he : e ∈ G.edgeSet) (hnot : e ∉ (unicyclicCycle hU).edges)
    {j : V} (hj : j ∈ nonCycleCompVerts hU e) :
    (∀ k ∈ nonCycleCompVerts hU e,
      (-1 : ℝ) ^ (G.edgeDist k e + G.dist k j) = (-1 : ℝ) ^ G.edgeDist j e) ∧
    (∀ k ∈ cycleCompVerts hU e,
      (-1 : ℝ) ^ (G.edgeDist k e + G.dist k j) = -(-1 : ℝ) ^ G.edgeDist j e) :=
  ⟨fun _ hk ↦ parity1_nonCycle_nonCycle_of_mem_nonCycleCompVerts hU hBip he hnot hj hk,
   fun _ hk ↦ parity1_nonCycle_nonCycle_of_mem_cycleCompVerts hU hBip he hnot hj hk⟩

/-- For a non-cycle edge `e`, `j ∈ G \ e[C]`, and `k ∈ G \ e(C)`,
`(-1) ^ (d(e, k) + d(k, j)) = -(-1) ^ d(e, j)`. -/
theorem parity1_nonCycle_cycle_of_mem_nonCycleCompVerts (hU : G.IsUnicyclic)
    (hBip : G.IsBipartite) {e : Sym2 V} (he : e ∈ G.edgeSet) (hnot : e ∉ (unicyclicCycle hU).edges)
    {j k : V} (hj : j ∈ cycleCompVerts hU e) (hk : k ∈ nonCycleCompVerts hU e) :
    (-1 : ℝ) ^ (G.edgeDist k e + G.dist k j) = -(-1 : ℝ) ^ G.edgeDist j e := by
  obtain ⟨_, s, c, hnon, hcyc, hrs⟩ := parity1_nonCycle_aux hU hBip he hnot
  rw [pow_add, hnon k hk, hcyc j hj, neg_one_pow_dist_eq_colorSign hU.1 c k j, hrs]
  linarith [colorSign_mul_cancel c s k j]

/-- For a non-cycle edge `e` and `j, k ∈ G \ e[C]`,
`(-1) ^ (d(e, k) + d(k, j)) = (-1) ^ d(e, j)`. -/
theorem parity1_nonCycle_cycle_of_mem_cycleCompVerts (hU : G.IsUnicyclic)
    (hBip : G.IsBipartite) {e : Sym2 V} (he : e ∈ G.edgeSet) (hnot : e ∉ (unicyclicCycle hU).edges)
    {j k : V} (hj : j ∈ cycleCompVerts hU e) (hk : k ∈ cycleCompVerts hU e) :
    (-1 : ℝ) ^ (G.edgeDist k e + G.dist k j) = (-1 : ℝ) ^ G.edgeDist j e := by
  obtain ⟨r, _, c, _, hcyc, _⟩ := parity1_nonCycle_aux hU hBip he hnot
  rw [pow_add, hcyc k hk, hcyc j hj, neg_one_pow_dist_eq_colorSign hU.1 c k j]
  exact colorSign_mul_cancel c r k j

/-- Combined parity sign laws for a non-cycle edge `e` and `j ∈ cycleCompVerts hU e`. -/
theorem parity1_nonCycle_cycle (hU : G.IsUnicyclic) (hBip : G.IsBipartite)
    {e : Sym2 V} (he : e ∈ G.edgeSet) (hnot : e ∉ (unicyclicCycle hU).edges)
    {j : V} (hj : j ∈ cycleCompVerts hU e) :
    (∀ k ∈ nonCycleCompVerts hU e,
      (-1 : ℝ) ^ (G.edgeDist k e + G.dist k j) = -(-1 : ℝ) ^ G.edgeDist j e) ∧
    (∀ k ∈ cycleCompVerts hU e,
      (-1 : ℝ) ^ (G.edgeDist k e + G.dist k j) = (-1 : ℝ) ^ G.edgeDist j e) :=
  ⟨fun _ hk ↦ parity1_nonCycle_cycle_of_mem_nonCycleCompVerts hU hBip he hnot hj hk,
   fun _ hk ↦ parity1_nonCycle_cycle_of_mem_cycleCompVerts hU hBip he hnot hj hk⟩

/-- `(-1) ^ (d_{G \ s(r, s)}(r, k) + d(k, j)) = (-1) ^ d_{G \ s(r, s)}(r, j)` for any cycle
edge `s(r, s)`. -/
theorem parity1_cycle (hU : G.IsUnicyclic) (hBip : G.IsBipartite) {r s : V}
    (he : s(r, s) ∈ (unicyclicCycle hU).edges) (j k : V) :
    (-1 : ℝ) ^ ((G.deleteEdges {s(r, s)}).dist r k + G.dist k j) =
      (-1 : ℝ) ^ (G.deleteEdges {s(r, s)}).dist r j := by
  obtain ⟨c⟩ := coloringBool_of_isBipartite hBip
  have hT := hU.deleteEdge_isTree_of_mem he
  let cT : (G.deleteEdges {s(r, s)}).Coloring Bool :=
    Coloring.mk c fun hadj ↦ c.valid (deleteEdges_le {s(r, s)} hadj)
  rw [pow_add, neg_one_pow_dist_eq_colorSign hT.connected cT r k,
    neg_one_pow_dist_eq_colorSign hU.1 c k j,
    neg_one_pow_dist_eq_colorSign hT.connected cT r j]
  exact colorSign_mul_cancel c r k j

/-- Weighted branch-distance identity `∑ n_t * d_{G \ e}(r, t) = ∑ d_{G \ e}(r, k^*)`. -/
theorem parity1_weighted_sum (hU : G.IsUnicyclic) (e : Sym2 V) (r : V) :
    ∑ t ∈ unicyclicCycleVerts hU, (branchSize hU t : ℝ) * ((G.deleteEdges {e}).dist r t : ℝ) =
      ∑ k : V, ((G.deleteEdges {e}).dist r (closestCycleVertex hU k) : ℝ) :=
  sum_branchSize_mul_dist_eq hU e r

end ParityOne

end Papers.arxiv_2201_02580
