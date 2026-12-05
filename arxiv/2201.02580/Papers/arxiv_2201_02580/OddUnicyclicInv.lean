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

import PaperLib.Combinatorics.SimpleGraph.OddGirth
import PaperLib.Combinatorics.SimpleGraph.RootedTree

/-!
# Inverse of the Incidence Matrix of an Odd Unicyclic Graph

This module formalizes the combinatorial formula for the inverse and Moore–Penrose pseudoinverse
of the vertex-edge incidence matrix of an odd unicyclic graph from Section 1 of Ryan Hessert and
Sudipta Mallik, *"The Inverse of the Incidence Matrix of a Unicyclic Graph"* (`arXiv:2201.02580v1`,
`main.tex` lines 91–106).

## Main declarations

* `Papers.arxiv_2201_02580.oddUnicyclicInvCandidate`,
  `Papers.arxiv_2201_02580.oddUnicyclicInvCandidate_def`,
  `Papers.arxiv_2201_02580.oddUnicyclicInvCandidate_apply`,
  `Papers.arxiv_2201_02580.oddUnicyclicInvCandidate_apply_of_mem`,
  `Papers.arxiv_2201_02580.oddUnicyclicInvCandidate_apply_of_notMem_of_mem_cycleCompVerts`,
  `Papers.arxiv_2201_02580.oddUnicyclicInvCandidate_apply_of_notMem_of_notMem_cycleCompVerts`:
  the `|E(G)| × |V|` combinatorial inverse candidate matrix for a unicyclic graph `G` and its
  entrywise evaluation formulas.
* `Papers.arxiv_2201_02580.oddUnicyclicInvCandidate_mul_edgeIncMatrix`,
  `Papers.arxiv_2201_02580.edgeIncMatrix_mul_oddUnicyclicInvCandidate`:
  proof that the combinatorial candidate is the two-sided inverse of `G.edgeIncMatrix ℝ` when `G`
  is unicyclic and non-bipartite.
* `Papers.arxiv_2201_02580.pinv_edgeIncMatrix_of_odd_unicyclic`,
  `Papers.arxiv_2201_02580.inv_edgeIncMatrix_reindex_of_odd_unicyclic`,
  `Papers.arxiv_2201_02580.isUnit_edgeIncMatrix_reindex_iff_odd_unicyclicCycle_length`,
  `Papers.arxiv_2201_02580.pinv_edgeIncMatrix_completeGraph_fin_three`:
  identification of `(G.edgeIncMatrix ℝ).pinv` and of the nonsingular inverse under any
  edge-to-vertex reindexing `σ : G.edgeFinset ≃ V`, cycle-parity invertibility characterization,
  and a `K₃` witness.

## Source correspondence

* `main.tex` (Section 1, lines 91–106):
  - Invertibility observation (lines 91–93):
    `isUnit_edgeIncMatrix_reindex_iff_odd_unicyclicCycle_length`.
  - Combinatorial inverse formula (Theorem, lines 97–106):
    `oddUnicyclicInvCandidate`, `oddUnicyclicInvCandidate_mul_edgeIncMatrix`,
    `edgeIncMatrix_mul_oddUnicyclicInvCandidate`, `pinv_edgeIncMatrix_of_odd_unicyclic`,
    `inv_edgeIncMatrix_reindex_of_odd_unicyclic`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_02580

open SimpleGraph
open scoped Matrix

/-! ### 1. Combinatorial Inverse Candidate for Odd Unicyclic Graphs -/

section CandidateDef

variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- Combinatorial candidate inverse `A` of the vertex-edge incidence matrix of a unicyclic graph
`G`: its `(e, j)`-entry is `(-1) ^ d(e, j) / 2` when `e` lies on `unicyclicCycle hU`, `0` when
`e` lies off the cycle and `j` lies in the cycle component `cycleCompVerts hU e.1`, and
`(-1) ^ d(e, j)` otherwise. -/
noncomputable def oddUnicyclicInvCandidate (hU : G.IsUnicyclic) : Matrix G.edgeFinset V ℝ :=
  Matrix.of fun e j ↦
    if e.1 ∈ (unicyclicCycle hU).edges then
      (-1 : ℝ) ^ G.edgeDist j e.1 / 2
    else if j ∈ cycleCompVerts hU e.1 then
      0
    else
      (-1 : ℝ) ^ G.edgeDist j e.1

/-- Definitional unfolding of `oddUnicyclicInvCandidate`. -/
theorem oddUnicyclicInvCandidate_def (hU : G.IsUnicyclic) :
    oddUnicyclicInvCandidate hU =
      Matrix.of fun e j ↦
        if e.1 ∈ (unicyclicCycle hU).edges then
          (-1 : ℝ) ^ G.edgeDist j e.1 / 2
        else if j ∈ cycleCompVerts hU e.1 then
          0
        else
          (-1 : ℝ) ^ G.edgeDist j e.1 := by
  unfold oddUnicyclicInvCandidate
  rfl

/-- Entrywise evaluation of `oddUnicyclicInvCandidate`. -/
@[simp, grind =]
theorem oddUnicyclicInvCandidate_apply (hU : G.IsUnicyclic) (e : G.edgeFinset) (j : V) :
    oddUnicyclicInvCandidate hU e j =
      if e.1 ∈ (unicyclicCycle hU).edges then
        (-1 : ℝ) ^ G.edgeDist j e.1 / 2
      else if j ∈ cycleCompVerts hU e.1 then
        0
      else
        (-1 : ℝ) ^ G.edgeDist j e.1 := by
  unfold oddUnicyclicInvCandidate
  rfl

/-- Entrywise evaluation of `oddUnicyclicInvCandidate` on a cycle edge. -/
theorem oddUnicyclicInvCandidate_apply_of_mem (hU : G.IsUnicyclic) {e : G.edgeFinset}
    (he : e.1 ∈ (unicyclicCycle hU).edges) (j : V) :
    oddUnicyclicInvCandidate hU e j = (-1 : ℝ) ^ G.edgeDist j e.1 / 2 := by
  simp [he]

/-- Entrywise evaluation of `oddUnicyclicInvCandidate` on an edge outside the cycle and a vertex
in the cycle component `cycleCompVerts hU e.1`. -/
theorem oddUnicyclicInvCandidate_apply_of_notMem_of_mem_cycleCompVerts (hU : G.IsUnicyclic)
    {e : G.edgeFinset} (he : e.1 ∉ (unicyclicCycle hU).edges) {j : V}
    (hj : j ∈ cycleCompVerts hU e.1) :
    oddUnicyclicInvCandidate hU e j = 0 := by
  simp [he, hj]

/-- Entrywise evaluation of `oddUnicyclicInvCandidate` on an edge outside the cycle and a vertex
outside the cycle component `cycleCompVerts hU e.1`. -/
theorem oddUnicyclicInvCandidate_apply_of_notMem_of_notMem_cycleCompVerts (hU : G.IsUnicyclic)
    {e : G.edgeFinset} (he : e.1 ∉ (unicyclicCycle hU).edges) {j : V}
    (hj : j ∉ cycleCompVerts hU e.1) :
    oddUnicyclicInvCandidate hU e j = (-1 : ℝ) ^ G.edgeDist j e.1 := by
  simp [he, hj]

end CandidateDef

/-! ### 2. Distance-Parity Helpers Across Non-Cycle and Cycle Edges -/

section Helpers

variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]

private lemma neg_one_pow_add_neg_one_pow_eq_zero {a b : ℕ}
    (h : a = b + 1 ∨ b = a + 1) : (-1 : ℝ) ^ a + (-1 : ℝ) ^ b = 0 := by
  rcases h with rfl | rfl <;> · rw [pow_succ]; ring

private lemma neg_one_pow_div_two_add_eq_zero {a b : ℕ}
    (h : a = b + 1 ∨ b = a + 1) : (-1 : ℝ) ^ a / 2 + (-1 : ℝ) ^ b / 2 = 0 := by
  rw [← add_div, neg_one_pow_add_neg_one_pow_eq_zero h, zero_div]

private lemma edgeDist_eq_dist_of_mem_nonCycleCompVerts (hU : G.IsUnicyclic) {r₀ s₀ v : V}
    (hadj : G.Adj r₀ s₀) (hr₀ : r₀ ∈ cycleCompVerts hU s(r₀, s₀))
    (hs₀ : s₀ ∈ nonCycleCompVerts hU s(r₀, s₀))
    (hv : v ∈ nonCycleCompVerts hU s(r₀, s₀)) :
    G.edgeDist v s(r₀, s₀) = G.dist s₀ v := by
  have hcross := dist_cross_bridge hU hadj hr₀ hs₀ hr₀ hv
  rw [dist_self, zero_add] at hcross
  rw [edgeDist_mk, G.dist_comm (u := v) (v := r₀), G.dist_comm (u := v) (v := s₀), hcross]
  exact min_eq_right (by omega)

private lemma dist_eq_unicyclicForest_dist_of_mem_nonCycleCompVerts (hU : G.IsUnicyclic)
    {e : Sym2 V} (he : e ∈ G.edgeSet) (hnot : e ∉ (unicyclicCycle hU).edges) {u v : V}
    (hu : u ∈ nonCycleCompVerts hU e) (hv : v ∈ nonCycleCompVerts hU e) :
    (unicyclicForest hU).Reachable u v ∧ G.dist u v = (unicyclicForest hU).dist u v := by
  have hreach_del : (G.deleteEdges {e}).Reachable u v :=
    reachable_deleteEdges_of_mem_nonCycleCompVerts hU he hnot hu hv
  obtain ⟨p, _, hplen⟩ := hreach_del.exists_path_of_dist
  have hp_not_cyc : ∀ e' ∈ p.edges, e' ∉ ((unicyclicCycle hU).edges : Set (Sym2 V)) := by
    intro e' he' he'_cyc
    induction e' using Sym2.ind with
    | _ x y =>
      have hx_non := mem_nonCycleCompVerts_of_mem_support hU hu p
        (p.fst_mem_support_of_mem_edges he')
      have hx_cyc := unicyclicCycleVerts_subset_cycleCompVerts hU e
        (mem_unicyclicCycleVerts_of_mem_edges hU he'_cyc (Sym2.mem_mk_left x y))
      exact Finset.disjoint_left.mp (disjoint_cycleCompVerts_nonCycleCompVerts hU e)
        hx_cyc hx_non
  let pG : G.Walk u v := p.mapLe (deleteEdges_le {e})
  have hpG_not : ∀ e' ∈ pG.edges, e' ∉ ((unicyclicCycle hU).edges : Set (Sym2 V)) := by
    intro e' he'
    exact hp_not_cyc e' (by simpa [pG] using he')
  let pF_del : (G.deleteEdges (unicyclicCycle hU).edges).Walk u v :=
    pG.toDeleteEdges ((unicyclicCycle hU).edges : Set (Sym2 V)) hpG_not
  have hreach_F : (unicyclicForest hU).Reachable u v := by
    rw [unicyclicForest_def]
    exact ⟨pF_del⟩
  refine ⟨hreach_F, le_antisymm (hreach_F.dist_anti (unicyclicForest_le hU)) ?_⟩
  have hd : (unicyclicForest hU).dist u v ≤ pF_del.length := by
    rw [unicyclicForest_def]
    exact dist_le pF_del
  have hpf_len : pF_del.length = p.length := by
    simp [pF_del, pG]
  rw [hpf_len, hplen, ← dist_eq_deleteEdges_dist_of_mem_nonCycleCompVerts hU he hnot hu hv] at hd
  exact hd

private lemma dist_adj_diff_one_of_mem_nonCycleCompVerts (hU : G.IsUnicyclic) {e : Sym2 V}
    (he : e ∈ G.edgeSet) (hnot : e ∉ (unicyclicCycle hU).edges) {s₀ r s : V}
    (hadj : G.Adj r s) (hs₀ : s₀ ∈ nonCycleCompVerts hU e)
    (hr : r ∈ nonCycleCompVerts hU e) (hs : s ∈ nonCycleCompVerts hU e) :
    G.dist s₀ r = G.dist s₀ s + 1 ∨ G.dist s₀ s = G.dist s₀ r + 1 := by
  have hrs_not : s(r, s) ∉ (unicyclicCycle hU).edges := fun hmem ↦
    Finset.disjoint_left.mp (disjoint_cycleCompVerts_nonCycleCompVerts hU e)
      (unicyclicCycleVerts_subset_cycleCompVerts hU e
        (mem_unicyclicCycleVerts_of_mem_edges hU hmem (Sym2.mem_mk_left r s)))
      hr
  have hadjF : (unicyclicForest hU).Adj r s := (unicyclicForest_adj hU).mpr ⟨hadj, hrs_not⟩
  obtain ⟨hreach_r, hdist_r⟩ :=
    dist_eq_unicyclicForest_dist_of_mem_nonCycleCompVerts hU he hnot hs₀ hr
  obtain ⟨_, hdist_s⟩ :=
    dist_eq_unicyclicForest_dist_of_mem_nonCycleCompVerts hU he hnot hs₀ hs
  rw [hdist_r, hdist_s]
  exact (unicyclicForest_isAcyclic hU).dist_eq_dist_add_one_of_adj_of_reachable s₀ hadjF hreach_r

private lemma edgeDist_eq_min_deleteEdge_dist (hU : G.IsUnicyclic) {rᵢ sᵢ : V}
    (he : s(rᵢ, sᵢ) ∈ (unicyclicCycle hU).edges) (v : V) :
    G.edgeDist v s(rᵢ, sᵢ) =
      min ((G.deleteEdges {s(rᵢ, sᵢ)}).dist rᵢ v) ((G.deleteEdges {s(rᵢ, sᵢ)}).dist sᵢ v) := by
  have hT : (G.deleteEdges {s(rᵢ, sᵢ)}).IsTree := hU.deleteEdge_isTree_of_mem he
  rw [edgeDist_mk, G.dist_comm (u := v) (v := rᵢ), G.dist_comm (u := v) (v := sᵢ)]
  refine le_antisymm ?_ ?_
  · exact min_le_min ((hT.connected rᵢ v).dist_anti (deleteEdges_le _))
      ((hT.connected sᵢ v).dist_anti (deleteEdges_le _))
  · have hle_of : ∀ a b : V, s(a, b) = s(rᵢ, sᵢ) →
        min ((G.deleteEdges {s(rᵢ, sᵢ)}).dist a v) ((G.deleteEdges {s(rᵢ, sᵢ)}).dist b v) ≤
          G.dist a v := by
      intro a b hab
      obtain ⟨p, hp, hplen⟩ := hU.1.exists_path_of_dist a v
      by_cases hmem : s(a, b) ∈ p.edges
      · cases p with
        | nil => simp at hmem
        | @cons _ w _ hadj q =>
          have hbw : b = w := by
            have := hp.eq_snd_of_mem_edges hmem
            simpa using this
          subst hbw
          have hnot_q : s(a, b) ∉ q.edges := ((Walk.isTrail_cons hadj q).mp hp.isTrail).2
          have hnot_q' : s(rᵢ, sᵢ) ∉ q.edges := hab ▸ hnot_q
          let qT : (G.deleteEdges {s(rᵢ, sᵢ)}).Walk b v := q.toDeleteEdge s(rᵢ, sᵢ) hnot_q'
          have hdist_b : (G.deleteEdges {s(rᵢ, sᵢ)}).dist b v ≤ G.dist a v := by
            have hd := dist_le qT
            rw [Walk.length_transfer] at hd
            rw [← hplen, Walk.length_cons]
            omega
          exact min_le_of_right_le hdist_b
      · have hnot' : s(rᵢ, sᵢ) ∉ p.edges := hab ▸ hmem
        let pT : (G.deleteEdges {s(rᵢ, sᵢ)}).Walk a v := p.toDeleteEdge s(rᵢ, sᵢ) hnot'
        have hdist_a : (G.deleteEdges {s(rᵢ, sᵢ)}).dist a v ≤ G.dist a v := by
          have hd := dist_le pT
          rw [Walk.length_transfer, hplen] at hd
          exact hd
        exact min_le_of_left_le hdist_a
    exact le_min (hle_of rᵢ sᵢ rfl) (by rw [min_comm]; exact hle_of sᵢ rᵢ Sym2.eq_swap)

private lemma edgeDist_cycle_eq_add_closestCycleVertex (hU : G.IsUnicyclic) {rᵢ sᵢ : V}
    (he : s(rᵢ, sᵢ) ∈ (unicyclicCycle hU).edges) (j : V) :
    G.edgeDist j s(rᵢ, sᵢ) =
      min ((G.deleteEdges {s(rᵢ, sᵢ)}).dist rᵢ (closestCycleVertex hU j))
          ((G.deleteEdges {s(rᵢ, sᵢ)}).dist sᵢ (closestCycleVertex hU j)) +
        G.dist j (closestCycleVertex hU j) := by
  have hrᵢ : rᵢ ∈ unicyclicCycleVerts hU :=
    mem_unicyclicCycleVerts_of_mem_edges hU he (Sym2.mem_mk_left rᵢ sᵢ)
  have hsᵢ : sᵢ ∈ unicyclicCycleVerts hU :=
    mem_unicyclicCycleVerts_of_mem_edges hU he (Sym2.mem_mk_right rᵢ sᵢ)
  rw [edgeDist_eq_min_deleteEdge_dist hU he j,
    deleteEdge_dist_eq_add_dist_closestCycleVertex hU he hrᵢ j,
    deleteEdge_dist_eq_add_dist_closestCycleVertex hU he hsᵢ j]
  simp only [Nat.min_def]
  split_ifs <;> omega

private lemma edgeDist_cycle_adj_diff_one_of_notMem (hU : G.IsUnicyclic) {rᵢ sᵢ r s : V}
    (hei : s(rᵢ, sᵢ) ∈ (unicyclicCycle hU).edges) (hadj : G.Adj r s)
    (hnot : s(r, s) ∉ (unicyclicCycle hU).edges) :
    G.edgeDist r s(rᵢ, sᵢ) = G.edgeDist s s(rᵢ, sᵢ) + 1 ∨
      G.edgeDist s s(rᵢ, sᵢ) = G.edgeDist r s(rᵢ, sᵢ) + 1 := by
  have hT : (G.deleteEdges {s(rᵢ, sᵢ)}).IsTree := hU.deleteEdge_isTree_of_mem hei
  have hne : s(r, s) ≠ s(rᵢ, sᵢ) := fun h ↦ hnot (h ▸ hei)
  have hadjT : (G.deleteEdges {s(rᵢ, sᵢ)}).Adj r s := deleteEdges_adj.mpr ⟨hadj, hne⟩
  have hcl : closestCycleVertex hU r = closestCycleVertex hU s :=
    closestCycleVertex_eq_of_adj_of_notMem hU hadj hnot
  have hdiff := hT.dist_eq_dist_add_one_of_adj (closestCycleVertex hU r) hadjT
  rw [dist_comm (u := closestCycleVertex hU r) (v := r),
    deleteEdge_dist_closestCycleVertex_eq hU hei r,
    hcl, dist_comm (u := closestCycleVertex hU s) (v := s),
    deleteEdge_dist_closestCycleVertex_eq hU hei s] at hdiff
  rw [edgeDist_cycle_eq_add_closestCycleVertex hU hei r,
    edgeDist_cycle_eq_add_closestCycleVertex hU hei s, ← hcl]
  rw [← hcl] at hdiff
  omega

private lemma edgeDist_cycle_adj_diff_one_of_mem (hU : G.IsUnicyclic) (hnb : ¬G.IsBipartite)
    {rᵢ sᵢ r s : V} (hei : s(rᵢ, sᵢ) ∈ (unicyclicCycle hU).edges)
    (hej : s(r, s) ∈ (unicyclicCycle hU).edges) (hne : s(r, s) ≠ s(rᵢ, sᵢ))
    (hadj : G.Adj r s) :
    G.edgeDist r s(rᵢ, sᵢ) = G.edgeDist s s(rᵢ, sᵢ) + 1 ∨
      G.edgeDist s s(rᵢ, sᵢ) = G.edgeDist r s(rᵢ, sᵢ) + 1 := by
  have hr : r ∈ unicyclicCycleVerts hU :=
    mem_unicyclicCycleVerts_of_mem_edges hU hej (Sym2.mem_mk_left r s)
  have hs : s ∈ unicyclicCycleVerts hU :=
    mem_unicyclicCycleVerts_of_mem_edges hU hej (Sym2.mem_mk_right r s)
  have hT : (G.deleteEdges {s(rᵢ, sᵢ)}).IsTree := hU.deleteEdge_isTree_of_mem hei
  have hadjT : (G.deleteEdges {s(rᵢ, sᵢ)}).Adj r s := deleteEdges_adj.mpr ⟨hadj, hne⟩
  have hsum_r := sum_dist_cycle_endpoints_deleteEdge hU hei hr
  have hsum_s := sum_dist_cycle_endpoints_deleteEdge hU hei hs
  have hdiff := hT.dist_eq_dist_add_one_of_adj rᵢ hadjT
  have hodd : Odd (unicyclicCycle hU).length :=
    (not_isBipartite_iff_odd_unicyclicCycle_length hU).mp hnb
  obtain ⟨k, hk⟩ := hodd
  rw [edgeDist_eq_min_deleteEdge_dist hU hei r, edgeDist_eq_min_deleteEdge_dist hU hei s]
  simp only [Nat.min_def]
  split_ifs <;> omega

end Helpers

/-! ### 3. Odd Unicyclic Inverse Theorem and `K₃` Witness -/

section MainTheorems

variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- For an odd unicyclic graph `G` (unicyclic and non-bipartite), multiplying the combinatorial
inverse candidate `oddUnicyclicInvCandidate hU` on the right by `G.edgeIncMatrix ℝ` yields the
identity matrix. -/
theorem oddUnicyclicInvCandidate_mul_edgeIncMatrix
    (hU : G.IsUnicyclic) (hnb : ¬G.IsBipartite) :
    oddUnicyclicInvCandidate hU * G.edgeIncMatrix ℝ = 1 := by
  ext eᵢ eⱼ
  rcases eⱼ with ⟨ej_val, hej_mem⟩
  induction ej_val using Sym2.ind with
  | _ r s =>
    have hadj : G.Adj r s := by simpa using G.mem_edgeFinset.mp hej_mem
    rw [mul_edgeIncMatrix_apply (oddUnicyclicInvCandidate hU) eᵢ (rfl :
      (⟨s(r, s), hej_mem⟩ : G.edgeFinset).1 = s(r, s)), Matrix.one_apply]
    by_cases hei_cyc : eᵢ.1 ∈ (unicyclicCycle hU).edges
    · rw [oddUnicyclicInvCandidate_apply_of_mem hU hei_cyc r,
        oddUnicyclicInvCandidate_apply_of_mem hU hei_cyc s]
      by_cases hij : eᵢ = ⟨s(r, s), hej_mem⟩
      · subst hij
        have hdr : G.edgeDist r s(r, s) = 0 :=
          hU.1.edgeDist_eq_zero_iff.mpr (Sym2.mem_mk_left r s)
        have hds : G.edgeDist s s(r, s) = 0 :=
          hU.1.edgeDist_eq_zero_iff.mpr (Sym2.mem_mk_right r s)
        simp only [↓reduceIte, hdr, hds, pow_zero]
        norm_num
      · have hne : s(r, s) ≠ eᵢ.1 := fun h ↦ hij (Subtype.ext h.symm)
        simp only [hij, ↓reduceIte]
        rcases eᵢ with ⟨ei_val, hei_mem⟩
        induction ei_val using Sym2.ind with
        | _ rᵢ sᵢ =>
          change s(rᵢ, sᵢ) ∈ (unicyclicCycle hU).edges at hei_cyc
          change s(r, s) ≠ s(rᵢ, sᵢ) at hne
          by_cases hej_cyc : s(r, s) ∈ (unicyclicCycle hU).edges
          · exact neg_one_pow_div_two_add_eq_zero
              (edgeDist_cycle_adj_diff_one_of_mem hU hnb hei_cyc hej_cyc hne hadj)
          · exact neg_one_pow_div_two_add_eq_zero
              (edgeDist_cycle_adj_diff_one_of_notMem hU hei_cyc hadj hej_cyc)
    · by_cases hij : eᵢ = ⟨s(r, s), hej_mem⟩
      · subst hij
        have hnot_rs : s(r, s) ∉ (unicyclicCycle hU).edges := hei_cyc
        have hdr : G.edgeDist r s(r, s) = 0 :=
          hU.1.edgeDist_eq_zero_iff.mpr (Sym2.mem_mk_left r s)
        have hds : G.edgeDist s s(r, s) = 0 :=
          hU.1.edgeDist_eq_zero_iff.mpr (Sym2.mem_mk_right r s)
        simp only [↓reduceIte]
        rcases endpoints_split_of_notMem hU hadj hnot_rs with ⟨hr, hs⟩ | ⟨hr, hs⟩
        · have hs' : s ∉ cycleCompVerts hU s(r, s) := (mem_nonCycleCompVerts_iff hU).mp hs
          rw [oddUnicyclicInvCandidate_apply_of_notMem_of_mem_cycleCompVerts hU
              (e := ⟨s(r, s), hej_mem⟩) hei_cyc hr,
            oddUnicyclicInvCandidate_apply_of_notMem_of_notMem_cycleCompVerts hU
              (e := ⟨s(r, s), hej_mem⟩) hei_cyc hs',
            hds, pow_zero, zero_add]
        · have hr' : r ∉ cycleCompVerts hU s(r, s) := (mem_nonCycleCompVerts_iff hU).mp hr
          rw [oddUnicyclicInvCandidate_apply_of_notMem_of_notMem_cycleCompVerts hU
              (e := ⟨s(r, s), hej_mem⟩) hei_cyc hr',
            oddUnicyclicInvCandidate_apply_of_notMem_of_mem_cycleCompVerts hU
              (e := ⟨s(r, s), hej_mem⟩) hei_cyc hs,
            hdr, pow_zero, add_zero]
      · have hne : s(r, s) ≠ eᵢ.1 := fun h ↦ hij (Subtype.ext h.symm)
        simp only [hij, ↓reduceIte]
        have hr_iff : r ∈ cycleCompVerts hU eᵢ.1 ↔ s ∈ cycleCompVerts hU eᵢ.1 :=
          adj_mem_cycleCompVerts_iff_of_ne hU hadj hne
        by_cases hr : r ∈ cycleCompVerts hU eᵢ.1
        · have hs := hr_iff.mp hr
          rw [oddUnicyclicInvCandidate_apply_of_notMem_of_mem_cycleCompVerts hU hei_cyc hr,
            oddUnicyclicInvCandidate_apply_of_notMem_of_mem_cycleCompVerts hU hei_cyc hs,
            add_zero]
        · have hs : s ∉ cycleCompVerts hU eᵢ.1 := mt hr_iff.mpr hr
          rw [oddUnicyclicInvCandidate_apply_of_notMem_of_notMem_cycleCompVerts hU hei_cyc hr,
            oddUnicyclicInvCandidate_apply_of_notMem_of_notMem_cycleCompVerts hU hei_cyc hs]
          have hr_non : r ∈ nonCycleCompVerts hU eᵢ.1 := (mem_nonCycleCompVerts_iff hU).mpr hr
          have hs_non : s ∈ nonCycleCompVerts hU eᵢ.1 := (mem_nonCycleCompVerts_iff hU).mpr hs
          have hei_edge : eᵢ.1 ∈ G.edgeSet := G.mem_edgeFinset.mp eᵢ.2
          obtain ⟨r₀, s₀, he_eq, hadj₀, hr₀, hs₀⟩ :=
            exists_split_endpoints_of_notMem hU hei_edge hei_cyc
          have hs₀' : s₀ ∈ nonCycleCompVerts hU eᵢ.1 := he_eq ▸ hs₀
          rw [he_eq] at hr₀ hs₀ hr_non hs_non
          have hdr := edgeDist_eq_dist_of_mem_nonCycleCompVerts hU hadj₀ hr₀ hs₀ hr_non
          have hds := edgeDist_eq_dist_of_mem_nonCycleCompVerts hU hadj₀ hr₀ hs₀ hs_non
          rw [← he_eq] at hdr hds hr_non hs_non
          rw [hdr, hds]
          exact neg_one_pow_add_neg_one_pow_eq_zero
            (dist_adj_diff_one_of_mem_nonCycleCompVerts hU hei_edge hei_cyc hadj hs₀' hr_non
              hs_non)

/-- For an odd unicyclic graph `G`, multiplying `G.edgeIncMatrix ℝ` on the right by
`oddUnicyclicInvCandidate hU` yields the identity matrix. -/
theorem edgeIncMatrix_mul_oddUnicyclicInvCandidate
    (hU : G.IsUnicyclic) (hnb : ¬G.IsBipartite) :
    G.edgeIncMatrix ℝ * oddUnicyclicInvCandidate hU = 1 := by
  have hcard : Fintype.card G.edgeFinset = Fintype.card V := by
    rw [Fintype.card_coe, hU.2]
  exact (Matrix.mul_eq_one_comm_of_card_eq G.edgeFinset V ℝ hcard).mp
    (oddUnicyclicInvCandidate_mul_edgeIncMatrix hU hnb)

/-- For an odd unicyclic graph `G`, the Moore–Penrose pseudoinverse of `G.edgeIncMatrix ℝ`
equals `oddUnicyclicInvCandidate hU`. -/
theorem pinv_edgeIncMatrix_of_odd_unicyclic
    (hU : G.IsUnicyclic) (hnb : ¬G.IsBipartite) :
    (G.edgeIncMatrix ℝ).pinv = oddUnicyclicInvCandidate hU := by
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  have hAM := oddUnicyclicInvCandidate_mul_edgeIncMatrix hU hnb
  have hMA := edgeIncMatrix_mul_oddUnicyclicInvCandidate hU hnb
  rw [Matrix.isMoorePenroseInverse_iff, hMA, hAM, Matrix.one_mul, Matrix.one_mul]
  exact ⟨rfl, rfl, Matrix.isHermitian_one, Matrix.isHermitian_one⟩

/-- For an odd unicyclic graph `G` and any edge-to-vertex bijection `σ : G.edgeFinset ≃ V`, the
nonsingular inverse of the reindexed incidence matrix `(G.edgeIncMatrix ℝ).reindex
(Equiv.refl V) σ` equals `(oddUnicyclicInvCandidate hU).reindex σ (Equiv.refl V)`. -/
theorem inv_edgeIncMatrix_reindex_of_odd_unicyclic
    (hU : G.IsUnicyclic) (hnb : ¬G.IsBipartite) (σ : G.edgeFinset ≃ V) :
    ((G.edgeIncMatrix ℝ).reindex (Equiv.refl V) σ)⁻¹ =
      (oddUnicyclicInvCandidate hU).reindex σ (Equiv.refl V) := by
  refine Matrix.inv_eq_right_inv ?_
  simp only [Matrix.reindex_apply, Equiv.refl_symm]
  rw [Matrix.submatrix_mul_equiv, edgeIncMatrix_mul_oddUnicyclicInvCandidate hU hnb,
    Matrix.submatrix_one_equiv]

/-- For a unicyclic graph `G` and any edge-to-vertex bijection `σ : G.edgeFinset ≃ V`, the
reindexed square incidence matrix `(G.edgeIncMatrix ℝ).reindex (Equiv.refl V) σ` is invertible
if and only if its unique cycle has odd length. -/
theorem isUnit_edgeIncMatrix_reindex_iff_odd_unicyclicCycle_length
    (hU : G.IsUnicyclic) (σ : G.edgeFinset ≃ V) :
    IsUnit ((G.edgeIncMatrix ℝ).reindex (Equiv.refl V) σ) ↔
      Odd (unicyclicCycle hU).length :=
  (isUnit_edgeIncMatrix_reindex_iff_not_isBipartite hU σ).trans
    (not_isBipartite_iff_odd_unicyclicCycle_length hU)

end MainTheorems

section Witness

/-- Concrete witness on the triangle `completeGraph (Fin 3)`: its vertex-edge incidence matrix
has Moore–Penrose inverse equal to `oddUnicyclicInvCandidate isUnicyclic_completeGraph_fin_three`,
confirming joint non-vacuity of the unicyclic and non-bipartite hypotheses. -/
theorem pinv_edgeIncMatrix_completeGraph_fin_three :
    ((completeGraph (Fin 3)).edgeIncMatrix ℝ).pinv =
      oddUnicyclicInvCandidate isUnicyclic_completeGraph_fin_three := by
  refine pinv_edgeIncMatrix_of_odd_unicyclic isUnicyclic_completeGraph_fin_three ?_
  rintro ⟨c⟩
  have h01 : c 0 ≠ c 1 := c.valid (by decide)
  have h12 : c 1 ≠ c 2 := c.valid (by decide)
  have h02 : c 0 ≠ c 2 := c.valid (by decide)
  have h : ∀ a b d : Fin 2, a ≠ b → b ≠ d → a ≠ d → False := by decide
  exact h (c 0) (c 1) (c 2) h01 h12 h02

end Witness

end Papers.arxiv_2201_02580
