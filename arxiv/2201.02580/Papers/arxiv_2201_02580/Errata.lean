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

public import PaperLib.Combinatorics.SpectralGraph.SignlessLaplacian
public import Papers.arxiv_2201_02580.ExampleFigureOne

import PaperLib.NumericalAnalysis.LinearAlgebra.NumericalRank

/-!
# Proof-Step Counterexamples, Repaired Identities, and Signless Laplacian Pseudoinverses

This module formalizes compiling counterexamples and repaired statements for three localized
proof-step and prose discrepancies in Ryan Hessert and Sudipta Mallik, *"The Inverse of the
Incidence Matrix of a Unicyclic Graph"* (`arXiv:2201.02580v1`,
`main.tex` lines 438, 504–512, and 550–551), together with the
Section 3 Moore–Penrose pseudoinverse identities for the signless Laplacian `Q = M * Mᴴ =
G.signlessLapMatrix ℝ` and signless edge-Laplacian `S = Mᴴ * M`.

## Main declarations

* **First edge on a shortest path to the cycle (`d(e_{p_1}, j)`)**:
  `Papers.arxiv_2201_02580.erratum_line438_counterexample`,
  `Papers.arxiv_2201_02580.edgeDist_first_edge_shortest_path_to_cycle`.
* **Subgraph index in cycle-edge off-diagonal entry sum (`d_{G \ e_j}` vs. `d_{G \ e_i}`)**:
  `Papers.arxiv_2201_02580.erratum_lines504_512_counterexample`,
  `Papers.arxiv_2201_02580.unicyclicPinvCandidate_add_endpoints_of_cycle_edges`.
* **Section 3 signless Laplacian and signless edge-Laplacian pseudoinverses**:
  `Papers.arxiv_2201_02580.edgeIncMatrix_mul_conjTranspose_eq_signlessLapMatrix`,
  `Papers.arxiv_2201_02580.erratum_line550_counterexample`,
  `Papers.arxiv_2201_02580.edgeIncMatrix_mul_conjTranspose_ne_mul_pinv`,
  `Papers.arxiv_2201_02580.conjTranspose_mul_edgeIncMatrix_ne_pinv_mul`,
  `Papers.arxiv_2201_02580.pinv_mul_conjTranspose_edgeIncMatrix`,
  `Papers.arxiv_2201_02580.pinv_conjTranspose_mul_edgeIncMatrix`,
  `Papers.arxiv_2201_02580.pinv_signlessLaplacian_of_even_unicyclic`,
  `Papers.arxiv_2201_02580.pinv_signlessLapMatrix_of_even_unicyclic`,
  `Papers.arxiv_2201_02580.pinv_signlessEdgeLaplacian_of_even_unicyclic`.

## Source correspondence

* `main.tex`:
  - Section 2, Theorem 2.5 part (b) Case 3 (line 438):
    `erratum_line438_counterexample`, `edgeDist_first_edge_shortest_path_to_cycle`.
  - Section 2, Theorem 2.6 Case 2 Subcase (b) (lines 504–512):
    `erratum_lines504_512_counterexample`,
    `unicyclicPinvCandidate_add_endpoints_of_cycle_edges`.
  - Section 3 (*Open Problems*, lines 550–551):
    `edgeIncMatrix_mul_conjTranspose_eq_signlessLapMatrix`, `erratum_line550_counterexample`,
    `edgeIncMatrix_mul_conjTranspose_ne_mul_pinv`,
    `conjTranspose_mul_edgeIncMatrix_ne_pinv_mul`, `pinv_mul_conjTranspose_edgeIncMatrix`,
    `pinv_conjTranspose_mul_edgeIncMatrix`, `pinv_signlessLaplacian_of_even_unicyclic`,
    `pinv_signlessLapMatrix_of_even_unicyclic`, `pinv_signlessEdgeLaplacian_of_even_unicyclic`.
-/

public section

namespace Papers.arxiv_2201_02580

open SimpleGraph
open scoped Matrix

/-! ### 1. First Edge on a Shortest Path to the Cycle (`d(e_{p_1}, j)`) -/

section ErratumLine438

/-- Counterexample on `figOneGraph` showing that for a non-cycle vertex `i = 0`, a cycle vertex
`j = 4`, and the first edge `s(0, 1)` on a shortest `i`–`j` path, `edgeDist 4 s(0, 1) = 1 =
dist 0 4 - 1`, whereas `1 + dist 0 4 = 3 ≠ edgeDist 4 s(0, 1)`. -/
theorem erratum_line438_counterexample :
    (0 : Fin 9) ∉ unicyclicCycleVerts figOneGraph_isUnicyclic ∧
      (4 : Fin 9) ∈ unicyclicCycleVerts figOneGraph_isUnicyclic ∧
      figOneGraph.Adj 0 1 ∧
      figOneGraph.dist 1 4 + 1 = figOneGraph.dist 0 4 ∧
      figOneGraph.edgeDist 4 s(0, 1) = 1 ∧
      1 + figOneGraph.dist 0 4 = 3 ∧
      figOneGraph.edgeDist 4 s(0, 1) ≠ 1 + figOneGraph.dist 0 4 := by
  have hi : (0 : Fin 9) ∉ unicyclicCycleVerts figOneGraph_isUnicyclic := by
    rw [figOneGraph_unicyclicCycleVerts]
    decide
  have hj : (4 : Fin 9) ∈ unicyclicCycleVerts figOneGraph_isUnicyclic := by
    rw [figOneGraph_unicyclicCycleVerts]
    decide
  have hadj : figOneGraph.Adj 0 1 := by
    rw [figOneGraph_adj, figOneEdge_def]
    decide
  have hd04 : figOneGraph.dist 0 4 = 2 := by
    rw [figOneGraph_dist_eq 0 4, figOneDist_def]
    decide
  have hd14 : figOneGraph.dist 1 4 = 1 := by
    rw [figOneGraph_dist_eq 1 4, figOneDist_def]
    decide
  have hd40 : figOneGraph.dist 4 0 = 2 := by
    rw [figOneGraph_dist_eq 4 0, figOneDist_def]
    decide
  have hd41 : figOneGraph.dist 4 1 = 1 := by
    rw [figOneGraph_dist_eq 4 1, figOneDist_def]
    decide
  have hed : figOneGraph.edgeDist 4 s(0, 1) = 1 := by
    rw [edgeDist_mk, hd40, hd41]
    decide
  exact ⟨hi, hj, hadj, by omega, hed, by omega, by omega⟩

/-- In any finite unicyclic graph `G`, if `i ∉ unicyclicCycleVerts hU`,
`j ∈ unicyclicCycleVerts hU`, and `s(i, u)` is the first edge on a shortest `i`–`j` path
(`G.Adj i u` and `G.dist u j + 1 = G.dist i j`), then `1 ≤ G.dist i j`,
`G.edgeDist j s(i, u) = G.dist i j - 1` (with parity sign
`(-1) ^ d(s(i, u), j) = -(-1) ^ d(i, j)`), and every other incident edge `s(i, w)` (`w ≠ u`)
satisfies `G.edgeDist j s(i, w) = G.dist i j`. -/
theorem edgeDist_first_edge_shortest_path_to_cycle {V : Type*} {G : SimpleGraph V}
    [Fintype V] [DecidableRel G.Adj] (hU : G.IsUnicyclic)
    {i j u : V} (hi : i ∉ unicyclicCycleVerts hU) (hj : j ∈ unicyclicCycleVerts hU)
    (hu_adj : G.Adj i u) (hu_short : G.dist u j + 1 = G.dist i j) :
    1 ≤ G.dist i j ∧ G.edgeDist j s(i, u) = G.dist i j - 1 ∧
      (-1 : ℝ) ^ G.edgeDist j s(i, u) = -(-1 : ℝ) ^ G.dist i j ∧
      ∀ w : V, G.Adj i w → w ≠ u → G.edgeDist j s(i, w) = G.dist i j := by
  have hed_u : G.edgeDist j s(i, u) = G.dist u j := by
    rw [edgeDist_mk, G.dist_comm (u := j) (v := i), G.dist_comm (u := j) (v := u)]
    omega
  have hpow : (-1 : ℝ) ^ G.edgeDist j s(i, u) = -(-1 : ℝ) ^ G.dist i j := by
    rw [hed_u, ← hu_short, pow_succ]
    ring
  refine ⟨by omega, by omega, hpow, fun w hw_adj hwu ↦ ?_⟩
  have hw_not_cyc : s(i, w) ∉ (unicyclicCycle hU).edges := fun hmem ↦
    hi (mem_unicyclicCycleVerts_of_mem_edges hU hmem (Sym2.mem_mk_left i w))
  have hj_cyc : j ∈ cycleCompVerts hU s(i, w) :=
    unicyclicCycleVerts_subset_cycleCompVerts hU s(i, w) hj
  have hsplit : i ∈ cycleCompVerts hU s(i, w) ∧ w ∈ nonCycleCompVerts hU s(i, w) := by
    rcases endpoints_split_of_notMem hU hw_adj hw_not_cyc with h | ⟨hi_non, hw_cyc⟩
    · exact h
    · exfalso
      have hne_edge : s(i, u) ≠ s(i, w) := fun heq ↦
        (Sym2.eq_iff.mp heq).elim (fun h ↦ hwu h.2.symm) (fun h ↦ hw_adj.ne h.1)
      have hu_non : u ∈ nonCycleCompVerts hU s(i, w) :=
        (adj_mem_nonCycleCompVerts_iff_of_ne hU hu_adj hne_edge).mp hi_non
      have hw_cyc' : w ∈ cycleCompVerts hU s(w, i) := by rwa [Sym2.eq_swap]
      have hi_non' : i ∈ nonCycleCompVerts hU s(w, i) := by rwa [Sym2.eq_swap]
      have hj_cyc' : j ∈ cycleCompVerts hU s(w, i) := by rwa [Sym2.eq_swap]
      have hu_non' : u ∈ nonCycleCompVerts hU s(w, i) := by rwa [Sym2.eq_swap]
      have hji := dist_cross_bridge hU hw_adj.symm hw_cyc' hi_non' hj_cyc' hi_non'
      have hju := dist_cross_bridge hU hw_adj.symm hw_cyc' hi_non' hj_cyc' hu_non'
      rw [dist_self, add_zero, G.dist_comm (u := j) (v := i)] at hji
      rw [dist_eq_one_iff_adj.mpr hu_adj, G.dist_comm (u := j) (v := u)] at hju
      omega
  have hjw := dist_cross_bridge hU hw_adj hsplit.1 hsplit.2 hj_cyc hsplit.2
  rw [dist_self, add_zero] at hjw
  rw [edgeDist_mk, hjw, min_eq_left (by omega), G.dist_comm (u := j) (v := i)]

end ErratumLine438

/-! ### 2. Subgraph Index in Cycle-Edge Off-Diagonal Entry Sum (`d_{G \ e_j}` vs. `d_{G \ e_i}`) -/

section ErratumLines504To512

private def figOneDelE6Dist : Fin 9 → Fin 9 → ℕ :=
  ![![0, 1, 2, 4, 2, 5, 5, 5, 3], ![1, 0, 1, 3, 1, 4, 4, 4, 2], ![2, 1, 0, 4, 2, 5, 5, 5, 3],
    ![4, 3, 4, 0, 2, 1, 1, 1, 1], ![2, 1, 2, 2, 0, 3, 3, 3, 1], ![5, 4, 5, 1, 3, 0, 2, 2, 2],
    ![5, 4, 5, 1, 3, 2, 0, 2, 2], ![5, 4, 5, 1, 3, 2, 2, 0, 2], ![3, 2, 3, 1, 1, 2, 2, 2, 0]]

private def figOneDelE7Dist : Fin 9 → Fin 9 → ℕ :=
  ![![0, 1, 2, 4, 2, 5, 3, 5, 3], ![1, 0, 1, 3, 1, 4, 2, 4, 2], ![2, 1, 0, 4, 2, 5, 3, 5, 3],
    ![4, 3, 4, 0, 2, 1, 1, 1, 3], ![2, 1, 2, 2, 0, 3, 1, 3, 1], ![5, 4, 5, 1, 3, 0, 2, 2, 4],
    ![3, 2, 3, 1, 1, 2, 0, 2, 2], ![5, 4, 5, 1, 3, 2, 2, 0, 4], ![3, 2, 3, 3, 1, 4, 2, 4, 0]]

private lemma figOneDelE6_dist_eq (u v : Fin 9) :
    (figOneGraph.deleteEdges {s(4, 6)}).dist u v = figOneDelE6Dist u v := by
  refine (connected_and_dist_eq_of_table (by decide) ?_ ?_).2 u v <;>
    · simp only [deleteEdges_adj, Set.mem_singleton_iff, figOneGraph_adj, figOneEdge_def]
      intro z
      fin_cases z <;> decide

private lemma figOneDelE7_dist_eq (u v : Fin 9) :
    (figOneGraph.deleteEdges {s(3, 8)}).dist u v = figOneDelE7Dist u v := by
  refine (connected_and_dist_eq_of_table (by decide) ?_ ?_).2 u v <;>
    · simp only [deleteEdges_adj, Set.mem_singleton_iff, figOneGraph_adj, figOneEdge_def]
      intro z
      fin_cases z <;> decide

/-- Counterexample on `figOneGraph` comparing branch-weighted cycle sums for distinct cycle edges
`e₆ = s(4, 6)` and `e₇ = s(3, 8)` at `rᵢ = 4`, `rⱼ = 3`, `sⱼ = 8`: the branch-weighted distance sum
in `G \ {e₆}` equals `10` whereas in `G \ {e₇}` it equals `8 ≠ 10`, so substituting the `G \ {e₇}`
sum into the cycle-entry formula yields `-10 / 36` instead of `h_{6, 4} = -8 / 36`. -/
theorem erratum_lines504_512_counterexample :
    (figOneEdgeEquiv 5).1 ∈ (unicyclicCycle figOneGraph_isUnicyclic).edges ∧
      (figOneEdgeEquiv 6).1 ∈ (unicyclicCycle figOneGraph_isUnicyclic).edges ∧
      figOneEdgeEquiv 5 ≠ figOneEdgeEquiv 6 ∧
      edgeEdgeDist figOneGraph s(4, 6) s(3, 8) = 1 ∧
      (figOneGraph.deleteEdges {s(4, 6)}).dist 4 8 = 1 ∧
      (figOneGraph.deleteEdges {s(4, 6)}).dist 4 3 = 2 ∧
      (∑ t ∈ unicyclicCycleVerts figOneGraph_isUnicyclic,
        (branchSize figOneGraph_isUnicyclic t : ℝ) *
          ((figOneGraph.deleteEdges {s(4, 6)}).dist 4 t : ℝ)) = 10 ∧
      (∑ t ∈ unicyclicCycleVerts figOneGraph_isUnicyclic,
        (branchSize figOneGraph_isUnicyclic t : ℝ) *
          ((figOneGraph.deleteEdges {s(3, 8)}).dist 4 t : ℝ)) = 8 ∧
      unicyclicPinvCandidate figOneGraph_isUnicyclic (figOneEdgeEquiv 5) 3 = -8 / 36 ∧
      ((-1 : ℝ) ^ (figOneGraph.deleteEdges {s(4, 6)}).dist 4 3 *
        (-(Fintype.card (Fin 9) : ℝ) *
          ((figOneGraph.deleteEdges {s(4, 6)}).dist 4
            (closestCycleVertex figOneGraph_isUnicyclic 3) : ℝ) +
          ∑ t ∈ unicyclicCycleVerts figOneGraph_isUnicyclic,
            (branchSize figOneGraph_isUnicyclic t : ℝ) *
              ((figOneGraph.deleteEdges {s(3, 8)}).dist 4 t : ℝ))) /
        ((Fintype.card (Fin 9) : ℝ) *
          ((unicyclicCycle figOneGraph_isUnicyclic).length : ℝ)) ≠
        unicyclicPinvCandidate figOneGraph_isUnicyclic (figOneEdgeEquiv 5) 3 := by
  rcases figOneGraph_branchSize with ⟨hb3, hb4, hb6, hb8⟩
  have he6 : (figOneEdgeEquiv 5).1 ∈ (unicyclicCycle figOneGraph_isUnicyclic).edges := by
    rw [figOneGraph_unicyclicCycle_edges, coe_figOneEdgeEquiv, figOneEdge_def]
    decide
  have he7 : (figOneEdgeEquiv 6).1 ∈ (unicyclicCycle figOneGraph_isUnicyclic).edges := by
    rw [figOneGraph_unicyclicCycle_edges, coe_figOneEdgeEquiv, figOneEdge_def]
    decide
  have hne : figOneEdgeEquiv 5 ≠ figOneEdgeEquiv 6 := by
    intro h
    exact absurd (figOneEdgeEquiv.injective h) (by decide)
  have hedist : edgeEdgeDist figOneGraph s(4, 6) s(3, 8) = 1 := by
    simp only [edgeEdgeDist_mk, edgeDist_mk, figOneGraph_dist_eq, figOneDist_def]
    decide
  have hd48 : (figOneGraph.deleteEdges {s(4, 6)}).dist 4 8 = 1 := by
    rw [figOneDelE6_dist_eq 4 8]
    decide
  have hd43 : (figOneGraph.deleteEdges {s(4, 6)}).dist 4 3 = 2 := by
    rw [figOneDelE6_dist_eq 4 3]
    decide
  have hsum6 : (∑ t ∈ unicyclicCycleVerts figOneGraph_isUnicyclic,
      (branchSize figOneGraph_isUnicyclic t : ℝ) *
        ((figOneGraph.deleteEdges {s(4, 6)}).dist 4 t : ℝ)) = 10 := by
    rw [figOneGraph_unicyclicCycleVerts, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      hb3, hb4, hb6, hb8, figOneDelE6_dist_eq 4 3, figOneDelE6_dist_eq 4 4,
      figOneDelE6_dist_eq 4 6, figOneDelE6_dist_eq 4 8]
    norm_num [figOneDelE6Dist]
  have hsum7 : (∑ t ∈ unicyclicCycleVerts figOneGraph_isUnicyclic,
      (branchSize figOneGraph_isUnicyclic t : ℝ) *
        ((figOneGraph.deleteEdges {s(3, 8)}).dist 4 t : ℝ)) = 8 := by
    rw [figOneGraph_unicyclicCycleVerts, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      hb3, hb4, hb6, hb8, figOneDelE7_dist_eq 4 3, figOneDelE7_dist_eq 4 4,
      figOneDelE7_dist_eq 4 6, figOneDelE7_dist_eq 4 8]
    norm_num [figOneDelE7Dist]
  have hh64 : unicyclicPinvCandidate figOneGraph_isUnicyclic (figOneEdgeEquiv 5) 3 = -8 / 36 := by
    have h := congrFun (congrFun figOneGraph_unicyclicPinvCandidate_eq 5) 3
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Equiv.refl_symm,
      Equiv.refl_apply, figOnePaperH_def, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul] at h
    norm_num at h ⊢
    exact h
  have hcl3 : closestCycleVertex figOneGraph_isUnicyclic 3 = 3 :=
    figOneGraph_closestCycleVertex 3
  refine ⟨he6, he7, hne, hedist, hd48, hd43, hsum6, hsum7, hh64, ?_⟩
  rw [hcl3, hd43, hsum7, figOneGraph_unicyclicCycle_length, hh64, Fintype.card_fin]
  norm_num

/-- For any even unicyclic graph `G`, cycle edge `eᵢ` with endpoint `rᵢ ∈ eᵢ.1`, and cycle vertices
`rⱼ, sⱼ` satisfying `(G.deleteEdges {eᵢ.1}).dist rᵢ sⱼ = d` and
`(G.deleteEdges {eᵢ.1}).dist rᵢ rⱼ = d + 1`, we have `closestCycleVertex hU rⱼ = rⱼ`,
`closestCycleVertex hU sⱼ = sⱼ`, both summands use the branch sum in `G.deleteEdges {eᵢ.1}`, and
their sum equals `(-1) ^ d / |C|`. -/
theorem unicyclicPinvCandidate_add_endpoints_of_cycle_edges {V : Type*} {G : SimpleGraph V}
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hU : G.IsUnicyclic) (hBip : G.IsBipartite)
    {eᵢ : G.edgeFinset} (heᵢ : eᵢ.1 ∈ (unicyclicCycle hU).edges)
    {rᵢ rⱼ sⱼ : V} (hrᵢ : rᵢ ∈ eᵢ.1)
    (hrⱼ : rⱼ ∈ unicyclicCycleVerts hU) (hsⱼ : sⱼ ∈ unicyclicCycleVerts hU)
    {d : ℕ} (hd_s : (G.deleteEdges {eᵢ.1}).dist rᵢ sⱼ = d)
    (hd_r : (G.deleteEdges {eᵢ.1}).dist rᵢ rⱼ = d + 1) :
    closestCycleVertex hU rⱼ = rⱼ ∧
      closestCycleVertex hU sⱼ = sⱼ ∧
      unicyclicPinvCandidate hU eᵢ rⱼ =
        ((-1 : ℝ) ^ (d + 1) * (-(Fintype.card V : ℝ) * ((d : ℝ) + 1) +
          ∑ t ∈ unicyclicCycleVerts hU,
            (branchSize hU t : ℝ) * ((G.deleteEdges {eᵢ.1}).dist rᵢ t : ℝ))) /
          ((Fintype.card V : ℝ) * ((unicyclicCycle hU).length : ℝ)) ∧
      unicyclicPinvCandidate hU eᵢ sⱼ =
        ((-1 : ℝ) ^ d * (-(Fintype.card V : ℝ) * (d : ℝ) +
          ∑ t ∈ unicyclicCycleVerts hU,
            (branchSize hU t : ℝ) * ((G.deleteEdges {eᵢ.1}).dist rᵢ t : ℝ))) /
          ((Fintype.card V : ℝ) * ((unicyclicCycle hU).length : ℝ)) ∧
      unicyclicPinvCandidate hU eᵢ rⱼ + unicyclicPinvCandidate hU eᵢ sⱼ =
        (-1 : ℝ) ^ d / ((unicyclicCycle hU).length : ℝ) := by
  have hcl_r : closestCycleVertex hU rⱼ = rⱼ := closestCycleVertex_eq_self hU hrⱼ
  have hcl_s : closestCycleVertex hU sⱼ = sⱼ := closestCycleVertex_eq_self hU hsⱼ
  have h_rj : unicyclicPinvCandidate hU eᵢ rⱼ =
      ((-1 : ℝ) ^ (d + 1) * (-(Fintype.card V : ℝ) * ((d : ℝ) + 1) +
        ∑ t ∈ unicyclicCycleVerts hU,
          (branchSize hU t : ℝ) * ((G.deleteEdges {eᵢ.1}).dist rᵢ t : ℝ))) /
        ((Fintype.card V : ℝ) * ((unicyclicCycle hU).length : ℝ)) := by
    rw [unicyclicPinvCandidate_apply_of_mem hU hBip heᵢ hrᵢ rⱼ, hcl_r, hd_r]
    push_cast
    rfl
  have h_sj : unicyclicPinvCandidate hU eᵢ sⱼ =
      ((-1 : ℝ) ^ d * (-(Fintype.card V : ℝ) * (d : ℝ) +
        ∑ t ∈ unicyclicCycleVerts hU,
          (branchSize hU t : ℝ) * ((G.deleteEdges {eᵢ.1}).dist rᵢ t : ℝ))) /
        ((Fintype.card V : ℝ) * ((unicyclicCycle hU).length : ℝ)) := by
    rw [unicyclicPinvCandidate_apply_of_mem hU hBip heᵢ hrᵢ sⱼ, hcl_s, hd_s]
  have h3c := three_le_unicyclicCycle_length hU
  have hc_ne : ((unicyclicCycle hU).length : ℝ) ≠ 0 := by positivity
  have hn_ne : (Fintype.card V : ℝ) ≠ 0 := by
    have hle := (unicyclicCycle hU).length_le_card
    have hpos : 0 < Fintype.card V := by omega
    exact Nat.cast_ne_zero.mpr hpos.ne'
  refine ⟨hcl_r, hcl_s, h_rj, h_sj, ?_⟩
  rw [h_rj, h_sj, pow_succ']
  field_simp [hn_ne, hc_ne]
  ring

end ErratumLines504To512

/-! ### 3. Section 3 Signless Laplacian and Signless Edge-Laplacian Pseudoinverses -/

section ErratumLine550

/-- For any finite simple graph `G` with `M = G.edgeIncMatrix ℝ`, `M * Mᴴ` equals the canonical
signless Laplacian `G.signlessLapMatrix ℝ = G.degMatrix ℝ + G.adjMatrix ℝ`. -/
theorem edgeIncMatrix_mul_conjTranspose_eq_signlessLapMatrix {V : Type*} (G : SimpleGraph V)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    G.edgeIncMatrix ℝ * (G.edgeIncMatrix ℝ)ᴴ = G.signlessLapMatrix ℝ := by
  ext u v
  rw [Matrix.mul_apply]
  have hterm : (∑ e : G.edgeFinset,
      G.edgeIncMatrix ℝ u e * (G.edgeIncMatrix ℝ)ᴴ e v) =
      ∑ e : G.edgeFinset, if u ∈ e.1 ∧ v ∈ e.1 then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Matrix.conjTranspose_apply, star_trivial, edgeIncMatrix_apply, edgeIncMatrix_apply]
    by_cases hu : u ∈ e.1 <;> by_cases hv : v ∈ e.1 <;> simp [hu, hv]
  rw [hterm]
  by_cases huv : u = v
  · subst huv
    simp only [and_self]
    rw [signlessLapMatrix_apply_eq, ← G.card_incidenceFinset_eq_degree, ← Finset.sum_filter,
      Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    refine Finset.card_bij (fun e _ ↦ e.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
    · intro e he
      rw [Finset.mem_filter] at he
      rw [incidenceFinset_eq_filter]
      exact Finset.mem_filter.mpr ⟨e.2, he.2⟩
    · intro e he
      rw [incidenceFinset_eq_filter, Finset.mem_filter] at he
      exact ⟨⟨e, he.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.2⟩, rfl⟩
  · rw [signlessLapMatrix_apply_ne G ℝ huv]
    have hcond : ∀ e : G.edgeFinset, (u ∈ e.1 ∧ v ∈ e.1) ↔ e.1 = s(u, v) := by
      intro e
      rw [Sym2.mem_and_mem_iff huv]
    simp_rw [hcond]
    by_cases hadj : G.Adj u v
    · have he : s(u, v) ∈ G.edgeFinset := G.mem_edgeFinset.mpr hadj
      simp only [hadj, ↓reduceIte]
      rw [Finset.sum_eq_single ⟨s(u, v), he⟩]
      · simp
      · intro e _ hne
        have hne' : e.1 ≠ s(u, v) := fun h ↦ hne (Subtype.ext h)
        simp [hne']
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    · simp only [hadj, ↓reduceIte]
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      have hne' : e.1 ≠ s(u, v) := fun h ↦ by
        have hm := G.mem_edgeFinset.mp e.2
        rw [h, mem_edgeSet] at hm
        exact hadj hm
      simp [hne']

/-- Counterexample on `figOneGraph` showing that `M * Mᴴ ≠ M * M⁺`, `Mᴴ * M ≠ M⁺ * M`, and their
Moore–Penrose inverses likewise differ (`(M * M⁺)⁺ ≠ (M * Mᴴ)⁺` and `(M⁺ * M)⁺ ≠ (Mᴴ * M)⁺`). -/
theorem erratum_line550_counterexample :
    figOnePaperM * figOnePaperMᴴ ≠ figOnePaperM * figOnePaperH ∧
      figOnePaperMᴴ * figOnePaperM ≠ figOnePaperH * figOnePaperM ∧
      (figOnePaperM * figOnePaperH).pinv ≠ (figOnePaperM * figOnePaperMᴴ).pinv ∧
      (figOnePaperH * figOnePaperM).pinv ≠ (figOnePaperMᴴ * figOnePaperM).pinv := by
  have hQ : figOnePaperM * figOnePaperMᴴ ≠ figOnePaperM * figOnePaperH := by
    intro heq
    have h00 := congrFun (congrFun heq 0) 0
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, Fin.sum_univ_succ,
      Fin.sum_univ_zero, figOnePaperM_def, figOnePaperH_def, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul] at h00
    norm_num at h00
  have hS : figOnePaperMᴴ * figOnePaperM ≠ figOnePaperH * figOnePaperM := by
    intro heq
    have h00 := congrFun (congrFun heq 0) 0
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, Fin.sum_univ_succ,
      Fin.sum_univ_zero, figOnePaperM_def, figOnePaperH_def, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul] at h00
    norm_num at h00
  refine ⟨hQ, hS, fun hpQ ↦ hQ ?_, fun hpS ↦ hS ?_⟩
  · have h := congrArg Matrix.pinv hpQ
    rwa [Matrix.pinv_pinv, Matrix.pinv_pinv, eq_comm] at h
  · have h := congrArg Matrix.pinv hpS
    rwa [Matrix.pinv_pinv, Matrix.pinv_pinv, eq_comm] at h

/-- On every even unicyclic graph `G`, the signless Laplacian `M * Mᴴ` differs from the range
projector `M * M.pinv`, and their Moore–Penrose inverses likewise differ. -/
theorem edgeIncMatrix_mul_conjTranspose_ne_mul_pinv {V : Type*} {G : SimpleGraph V}
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hU : G.IsUnicyclic) (hBip : G.IsBipartite) :
    G.edgeIncMatrix ℝ * (G.edgeIncMatrix ℝ)ᴴ ≠
        G.edgeIncMatrix ℝ * (G.edgeIncMatrix ℝ).pinv ∧
      (G.edgeIncMatrix ℝ * (G.edgeIncMatrix ℝ).pinv).pinv ≠
        (G.edgeIncMatrix ℝ * (G.edgeIncMatrix ℝ)ᴴ).pinv := by
  have hne : G.edgeIncMatrix ℝ * (G.edgeIncMatrix ℝ)ᴴ ≠
      G.edgeIncMatrix ℝ * (G.edgeIncMatrix ℝ).pinv := by
    intro heq
    have hlen : 0 < (unicyclicCycle hU).edges.card := by
      rw [← SimpleCycle.length_def]
      have h3 := three_le_unicyclicCycle_length hU
      omega
    obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp hlen
    have he₀_edge : e₀ ∈ G.edgeFinset :=
      G.mem_edgeFinset.mpr ((unicyclicCycle hU).edges_subset_edgeSet he₀)
    induction e₀ using Sym2.ind with
    | _ r s =>
      let e : G.edgeFinset := ⟨s(r, s), he₀_edge⟩
      have hdiag := congrFun (congrFun heq r) r
      have hge1 : (1 : ℝ) ≤ (G.edgeIncMatrix ℝ * (G.edgeIncMatrix ℝ)ᴴ) r r := by
        rw [Matrix.mul_apply]
        have h1 : (1 : ℝ) = G.edgeIncMatrix ℝ r e * (G.edgeIncMatrix ℝ)ᴴ e r := by
          simp [e, edgeIncMatrix_apply]
        rw [h1]
        refine Finset.single_le_sum (f := fun e' : G.edgeFinset ↦
            G.edgeIncMatrix ℝ r e' * (G.edgeIncMatrix ℝ)ᴴ e' r)
          (fun e' _ ↦ ?_) (Finset.mem_univ e)
        simp only [Matrix.conjTranspose_apply, star_trivial]
        exact mul_self_nonneg _
      have hlt1 : (G.edgeIncMatrix ℝ * (G.edgeIncMatrix ℝ).pinv) r r < 1 := by
        rw [edgeIncMatrix_mul_pinv_of_isBipartite hU.1 hBip, Matrix.sub_apply,
          Matrix.one_apply_eq, Matrix.smul_apply, distSignMatrix_apply, dist_self, pow_zero,
          smul_eq_mul, mul_one]
        have hcard : 0 < Fintype.card V := by
          have hle := (unicyclicCycle hU).length_le_card
          have h3 := three_le_unicyclicCycle_length hU
          omega
        have hpos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast hcard
        linarith [inv_pos.mpr hpos]
      linarith
  refine ⟨hne, fun hp ↦ hne ?_⟩
  have h := congrArg Matrix.pinv hp
  rwa [Matrix.pinv_pinv, Matrix.pinv_pinv, eq_comm] at h

/-- On every even unicyclic graph `G`, the signless edge-Laplacian `Mᴴ * M` differs from the
row-space projector `M.pinv * M`, and their Moore–Penrose inverses likewise differ. -/
theorem conjTranspose_mul_edgeIncMatrix_ne_pinv_mul {V : Type*} {G : SimpleGraph V}
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hU : G.IsUnicyclic) (hBip : G.IsBipartite) :
    (G.edgeIncMatrix ℝ)ᴴ * G.edgeIncMatrix ℝ ≠
        (G.edgeIncMatrix ℝ).pinv * G.edgeIncMatrix ℝ ∧
      ((G.edgeIncMatrix ℝ).pinv * G.edgeIncMatrix ℝ).pinv ≠
        ((G.edgeIncMatrix ℝ)ᴴ * G.edgeIncMatrix ℝ).pinv := by
  have hne : (G.edgeIncMatrix ℝ)ᴴ * G.edgeIncMatrix ℝ ≠
      (G.edgeIncMatrix ℝ).pinv * G.edgeIncMatrix ℝ := by
    intro heq
    have hlen : 0 < (unicyclicCycle hU).edges.card := by
      rw [← SimpleCycle.length_def]
      have h3 := three_le_unicyclicCycle_length hU
      omega
    obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp hlen
    have he₀_edge : e₀ ∈ G.edgeFinset :=
      G.mem_edgeFinset.mpr ((unicyclicCycle hU).edges_subset_edgeSet he₀)
    induction e₀ using Sym2.ind with
    | _ r s =>
      let e : G.edgeFinset := ⟨s(r, s), he₀_edge⟩
      have hdiag := congrFun (congrFun heq e) e
      have hlhs : ((G.edgeIncMatrix ℝ)ᴴ * G.edgeIncMatrix ℝ) e e = 2 := by
        rw [mul_edgeIncMatrix_apply _ e (r := r) (s := s) rfl]
        simp [e, edgeIncMatrix_apply]
        norm_num
      have hrhs := (pinv_mul_edgeIncMatrix_diag_eq_iff hU hBip e).mpr he₀
      have h3 := three_le_unicyclicCycle_length hU
      have hc_pos : (0 : ℝ) < ((unicyclicCycle hU).length : ℝ) := by positivity
      rw [hlhs, hrhs] at hdiag
      linarith [(eq_div_iff hc_pos.ne').mp hdiag]
  refine ⟨hne, fun hp ↦ hne ?_⟩
  have h := congrArg Matrix.pinv hp
  rwa [Matrix.pinv_pinv, Matrix.pinv_pinv, eq_comm] at h

/-- Signless-Laplacian pseudoinverse identity: for any finite simple graph `G` with
`M = G.edgeIncMatrix ℝ`, the signless Laplacian `Q = M * Mᴴ` satisfies
`(M * Mᴴ).pinv = Mᴴ.pinv * M.pinv` and `Mᴴ.pinv * M.pinv = M.pinvᴴ * M.pinv`. -/
theorem pinv_mul_conjTranspose_edgeIncMatrix {V : Type*} (G : SimpleGraph V)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    (G.edgeIncMatrix ℝ * (G.edgeIncMatrix ℝ)ᴴ).pinv =
        (G.edgeIncMatrix ℝ)ᴴ.pinv * (G.edgeIncMatrix ℝ).pinv ∧
      (G.edgeIncMatrix ℝ)ᴴ.pinv * (G.edgeIncMatrix ℝ).pinv =
        (G.edgeIncMatrix ℝ).pinvᴴ * (G.edgeIncMatrix ℝ).pinv := by
  rw [Matrix.pinv_conjTranspose]
  exact ⟨Matrix.pinv_self_mul_conjTranspose _, rfl⟩

/-- Signless-edge-Laplacian pseudoinverse identity: for any finite simple graph `G` with
`M = G.edgeIncMatrix ℝ`, the signless edge-Laplacian `S = Mᴴ * M` satisfies
`(Mᴴ * M).pinv = M.pinv * Mᴴ.pinv` and `M.pinv * Mᴴ.pinv = M.pinv * M.pinvᴴ`. -/
theorem pinv_conjTranspose_mul_edgeIncMatrix {V : Type*} (G : SimpleGraph V)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    ((G.edgeIncMatrix ℝ)ᴴ * G.edgeIncMatrix ℝ).pinv =
        (G.edgeIncMatrix ℝ).pinv * (G.edgeIncMatrix ℝ)ᴴ.pinv ∧
      (G.edgeIncMatrix ℝ).pinv * (G.edgeIncMatrix ℝ)ᴴ.pinv =
        (G.edgeIncMatrix ℝ).pinv * (G.edgeIncMatrix ℝ).pinvᴴ := by
  rw [Matrix.pinv_conjTranspose]
  exact ⟨Matrix.pinv_conjTranspose_mul_self _, rfl⟩

/-- On any even unicyclic graph `G`, the Moore–Penrose inverse of `M * Mᴴ` is
`(unicyclicPinvCandidate hU)ᴴ * unicyclicPinvCandidate hU`. -/
theorem pinv_signlessLaplacian_of_even_unicyclic {V : Type*} {G : SimpleGraph V}
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hU : G.IsUnicyclic) (hBip : G.IsBipartite) :
    (G.edgeIncMatrix ℝ * (G.edgeIncMatrix ℝ)ᴴ).pinv =
      (unicyclicPinvCandidate hU)ᴴ * unicyclicPinvCandidate hU := by
  rw [(pinv_mul_conjTranspose_edgeIncMatrix G).1,
    (pinv_mul_conjTranspose_edgeIncMatrix G).2,
    pinv_edgeIncMatrix_eq_unicyclicPinvCandidate hU hBip]

/-- On any even unicyclic graph `G`, the Moore–Penrose inverse of the canonical signless
Laplacian `G.signlessLapMatrix ℝ = G.degMatrix ℝ + G.adjMatrix ℝ` is
`(unicyclicPinvCandidate hU)ᴴ * unicyclicPinvCandidate hU`. -/
theorem pinv_signlessLapMatrix_of_even_unicyclic {V : Type*} {G : SimpleGraph V}
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hU : G.IsUnicyclic) (hBip : G.IsBipartite) :
    (G.signlessLapMatrix ℝ).pinv =
      (unicyclicPinvCandidate hU)ᴴ * unicyclicPinvCandidate hU := by
  rw [← edgeIncMatrix_mul_conjTranspose_eq_signlessLapMatrix]
  exact pinv_signlessLaplacian_of_even_unicyclic hU hBip

/-- On any even unicyclic graph `G`, the Moore–Penrose inverse of the signless edge-Laplacian
`S = Mᴴ * M` is `unicyclicPinvCandidate hU * (unicyclicPinvCandidate hU)ᴴ`. -/
theorem pinv_signlessEdgeLaplacian_of_even_unicyclic {V : Type*} {G : SimpleGraph V}
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hU : G.IsUnicyclic) (hBip : G.IsBipartite) :
    ((G.edgeIncMatrix ℝ)ᴴ * G.edgeIncMatrix ℝ).pinv =
      unicyclicPinvCandidate hU * (unicyclicPinvCandidate hU)ᴴ := by
  rw [(pinv_conjTranspose_mul_edgeIncMatrix G).1,
    (pinv_conjTranspose_mul_edgeIncMatrix G).2,
    pinv_edgeIncMatrix_eq_unicyclicPinvCandidate hU hBip]

end ErratumLine550

end Papers.arxiv_2201_02580
