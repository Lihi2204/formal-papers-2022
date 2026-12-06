/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karel Devriendt, Renaud Lambiotte,
   "Discrete curvature on graphs from the effective resistance", arXiv:2201.06385 (v3),
   https://arxiv.org/abs/2201.06385v3, DOI: https://doi.org/10.1088/2632-072x/ac730d. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ElectricalNetwork.Platonic
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import PaperLib.NumberTheory.PseudoCographsPolar.PseudoCograph
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import TauCeti.Combinatorics.SimpleGraph.PathGraph
public import Papers.arxiv_2201_06385.HeatAndVariance

/-!
# Examples, Automorphism Equivariance, Transitivity, and Platonic Graphs (`arXiv:2201.06385v3`)

Formalization of Section 3.1 (Examples 1–4: weighted trees, weighted paths, cycle graphs, and
complete-graph / `2`-path curvature regimes), Section 4.1 (positive constant resistance curvature
on all five Platonic graphs and negative constant curvature on higher-degree trees), and Appendix C
(automorphism equivariance of `Q`, `Q⁺`, `Ω`, `p`, and `κ`, Godsil–Royle Lemma 3.2.1 on
edge-transitive non-vertex-transitive graphs, and Property 7 on node- and link-transitive graphs)
from Devriendt & Lambiotte, *Discrete curvature on graphs from the effective resistance*
(`main_arXiv.tex`, `arXiv:2201.06385v3`), proved under standard Lean axioms.

## Main declarations

- **Weighted forests & trees**: `Papers.arxiv_2201_06385.relativeResistance_of_isAcyclic`,
  `Papers.arxiv_2201_06385.relativeResistance_of_isTree`,
  `Papers.arxiv_2201_06385.effectiveResistance_of_isTree`,
  `Papers.arxiv_2201_06385.nodeCurvature_of_isTree`,
  `Papers.arxiv_2201_06385.linkCurvature_of_isTree`,
  `Papers.arxiv_2201_06385.nodeCurvature_nonpos_of_isTree`,
  `Papers.arxiv_2201_06385.linkCurvature_nonpos_of_isTree`,
  `Papers.arxiv_2201_06385.curvatures_of_isTree_regular_gt_two`.
- **Weighted path graphs**: `Papers.arxiv_2201_06385.isTree_pathGraph_of_one_le`,
  `Papers.arxiv_2201_06385.nodeCurvature_pathGraph_end`,
  `Papers.arxiv_2201_06385.nodeCurvature_pathGraph_internal`,
  `Papers.arxiv_2201_06385.nodeCurvature_pathGraph`,
  `Papers.arxiv_2201_06385.linkCurvature_pathGraph`,
  `Papers.arxiv_2201_06385.linkCurvature_pathGraph_two`.
- **Automorphism equivariance & transitivity**:
  `Papers.arxiv_2201_06385.isAutomorphism_iff_permMatrix_conj_laplacianMatrix`,
  `Papers.arxiv_2201_06385.hermitianPseudoInverse_eq_shiftedLaplacian_inv_sub`,
  `Papers.arxiv_2201_06385.hermitianPseudoInverse_weightedResistorNetwork_const_aut`,
  `Papers.arxiv_2201_06385.effectiveResistance_weightedResistorNetwork_const_aut`,
  `Papers.arxiv_2201_06385.nodeCurvature_weightedResistorNetwork_const_aut`,
  `Papers.arxiv_2201_06385.linkCurvature_weightedResistorNetwork_const_aut`,
  `Papers.arxiv_2201_06385.hermitianPseudoInverse_diag_eq_of_isVertexTransitive`,
  `Papers.arxiv_2201_06385.nodeCurvature_eq_inv_card_of_isVertexTransitive`,
  `Papers.arxiv_2201_06385.nodeCurvature_mulCayley`,
  `Papers.arxiv_2201_06385.nodeCurvature_circulantGraph`,
  `Papers.arxiv_2201_06385.isBipartite_of_isEdgeTransitive_of_not_isVertexTransitive`,
  `Papers.arxiv_2201_06385.isVertexTransitive_of_isEdgeTransitive_of_not_isBipartite`,
  `Papers.arxiv_2201_06385.linkCurvature_of_isEdgeTransitive`,
  `Papers.arxiv_2201_06385.linkDensity`,
  `Papers.arxiv_2201_06385.linkCurvature_of_isVertexTransitive_of_isEdgeTransitive`.
- **Cycle, complete, hypercube, Platonic & bipartite graphs**:
  `Papers.arxiv_2201_06385.relativeResistance_cycleGraph`,
  `Papers.arxiv_2201_06385.nodeCurvature_cycleGraph`,
  `Papers.arxiv_2201_06385.linkCurvature_cycleGraph`,
  `Papers.arxiv_2201_06385.connected_top`,
  `Papers.arxiv_2201_06385.nodeCurvature_top`, `Papers.arxiv_2201_06385.linkCurvature_top`,
  `Papers.arxiv_2201_06385.nodeCurvature_hypercubeGraph`,
  `Papers.arxiv_2201_06385.linkCurvature_hypercubeGraph`,
  `Papers.arxiv_2201_06385.isVertexTransitive_octahedronGraph`,
  `Papers.arxiv_2201_06385.isVertexTransitive_dodecahedronGraph`,
  `Papers.arxiv_2201_06385.isVertexTransitive_icosahedronGraph`,
  `Papers.arxiv_2201_06385.platonic_graphs_positive_constant_curvature`,
  `Papers.arxiv_2201_06385.completeBipartiteGraph_two_three_curvature`.

## Source correspondence

`main_arXiv.tex`:
- §3.1 (`Examples`, L253–293): Examples 1–4.
- §4.1 (`Constant curvature graphs`, L339–347): Platonic solids and regular trees.
- App. C (`Resistance curvature and transitivity`, L752–791): Biggs Prop. 15.2, shifted
  Laplacian pseudoinverse equivariance, Godsil–Royle Lemma 3.2.1, and Property 7.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_06385

open ElectricalNetwork
open scoped Matrix

/-! ### 1. Weighted Forests and Tree Graphs (§3.1 Example 1 & §4.1) -/

section WeightedTrees

variable {V : Type*} [Fintype V]

/-- Every link in a finite acyclic graph with positive link weights has relative resistance `1`. -/
theorem relativeResistance_of_isAcyclic {G : SimpleGraph V} (hG : G.IsAcyclic)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) {i j : V} (hadj : G.Adj i j) :
    relativeResistance (weightedResistorNetwork G w) i j = 1 := by
  let N := weightedResistorNetwork G w
  have hsup : N.supportGraph = G := weightedResistorNetwork_supportGraph G hw
  have hadj' : N.supportGraph.Adj i j := by rwa [hsup]
  refine (relativeResistance_eq_one_iff_isBridge hadj').mpr ?_
  rw [hsup]; exact SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hG hadj

/-- Effective resistance across any link `{i, j}` in a finite acyclic graph with positive link
weights equals `(w s(i, j))⁻¹`. -/
theorem effectiveResistance_of_isAcyclic {G : SimpleGraph V} (hG : G.IsAcyclic)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) {i j : V} (hadj : G.Adj i j) :
    (weightedResistorNetwork G w).effectiveResistance i j = (w s(i, j))⁻¹ := by
  have hpos : 0 < w s(i, j) := hw s(i, j) (G.mem_edgeSet.mpr hadj)
  have hrel := relativeResistance_of_isAcyclic hG hw hadj
  rw [relativeResistance_def, weightedResistorNetwork_conductance_of_adj hadj hpos.le] at hrel
  exact eq_inv_of_mul_eq_one_right hrel

/-- Node resistance curvature in a finite acyclic graph with positive link weights equals
`1 - d_i / 2`. -/
theorem nodeCurvature_of_isAcyclic {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsAcyclic)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) (i : V) :
    nodeCurvature (weightedResistorNetwork G w) i = 1 - (G.degree i : ℝ) / 2 := by
  let _ : DecidableEq V := Classical.decEq V
  let _ : DecidableRel (weightedResistorNetwork G w).supportGraph.Adj := Classical.decRel _
  let N := weightedResistorNetwork G w
  have hsup : N.supportGraph = G := weightedResistorNetwork_supportGraph G hw
  rw [nodeCurvature_eq_sub_half_sum_neighborFinset N i]
  have hterm : ∀ j ∈ N.supportGraph.neighborFinset i, relativeResistance N i j = 1 := fun j hj ↦ by
    rw [SimpleGraph.mem_neighborFinset, hsup] at hj
    exact relativeResistance_of_isAcyclic hG hw hj
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one,
    ← combDegree_eq_card_neighborFinset N i, combDegree_def, hsup,
    show {j : V | G.Adj i j} = G.neighborSet i from rfl, G.ncard_neighborSet i]
  ring

/-- Link resistance curvature across any link `{i, j}` in a finite acyclic graph with positive link
weights equals `w s(i, j) * (4 - d_i - d_j)`. -/
theorem linkCurvature_of_isAcyclic {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsAcyclic)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) {i j : V} (hadj : G.Adj i j) :
    linkCurvature (weightedResistorNetwork G w) i j =
      w s(i, j) * (4 - (G.degree i : ℝ) - (G.degree j : ℝ)) := by
  have hpos : 0 < w s(i, j) := hw s(i, j) (G.mem_edgeSet.mpr hadj)
  have hadj' : (weightedResistorNetwork G w).supportGraph.Adj i j := by
    rwa [weightedResistorNetwork_supportGraph G hw]
  rw [linkCurvature_eq_of_adj hadj', nodeCurvature_of_isAcyclic hG hw i,
    nodeCurvature_of_isAcyclic hG hw j, effectiveResistance_of_isAcyclic hG hw hadj]
  field_simp [hpos.ne']; ring

/-- Every link in a finite weighted tree with positive link weights has relative resistance `1`. -/
theorem relativeResistance_of_isTree {G : SimpleGraph V} (hG : G.IsTree)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) {i j : V} (hadj : G.Adj i j) :
    relativeResistance (weightedResistorNetwork G w) i j = 1 :=
  relativeResistance_of_isAcyclic hG.isAcyclic hw hadj

/-- Effective resistance across any link `{i, j}` in a finite weighted tree with positive link
weights equals `(w s(i, j))⁻¹`. -/
theorem effectiveResistance_of_isTree {G : SimpleGraph V} (hG : G.IsTree)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) {i j : V} (hadj : G.Adj i j) :
    (weightedResistorNetwork G w).effectiveResistance i j = (w s(i, j))⁻¹ :=
  effectiveResistance_of_isAcyclic hG.isAcyclic hw hadj

/-- Node resistance curvature in a finite weighted tree with positive link weights equals
`1 - d_i / 2`. -/
theorem nodeCurvature_of_isTree {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) (i : V) :
    nodeCurvature (weightedResistorNetwork G w) i = 1 - (G.degree i : ℝ) / 2 :=
  nodeCurvature_of_isAcyclic hG.isAcyclic hw i

/-- Link resistance curvature across any link `{i, j}` in a finite weighted tree with positive link
weights equals `w s(i, j) * (4 - d_i - d_j)`. -/
theorem linkCurvature_of_isTree {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) {i j : V} (hadj : G.Adj i j) :
    linkCurvature (weightedResistorNetwork G w) i j =
      w s(i, j) * (4 - (G.degree i : ℝ) - (G.degree j : ℝ)) :=
  linkCurvature_of_isAcyclic hG.isAcyclic hw hadj

/-- Every leaf (`d_i = 1`) in a weighted tree with positive link weights has node curvature
`1 / 2`. -/
theorem nodeCurvature_eq_half_of_isTree_of_degree_eq_one {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsTree) {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) {i : V}
    (hd : G.degree i = 1) :
    nodeCurvature (weightedResistorNetwork G w) i = 1 / 2 := by
  rw [nodeCurvature_of_isTree hG hw i, hd]; norm_num

/-- Non-leaf nodes (`2 ≤ d_i`) in a weighted tree with positive link weights have nonpositive node
resistance curvature. -/
theorem nodeCurvature_nonpos_of_isTree {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) {i : V} (hd : 2 ≤ G.degree i) :
    nodeCurvature (weightedResistorNetwork G w) i ≤ 0 := by
  rw [nodeCurvature_of_isTree hG hw i]
  have hd' : (2 : ℝ) ≤ (G.degree i : ℝ) := by exact_mod_cast hd
  linarith

/-- Links between two non-leaf nodes (`2 ≤ d_i` and `2 ≤ d_j`) in a weighted tree with positive
link weights have nonpositive link resistance curvature. -/
theorem linkCurvature_nonpos_of_isTree {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) {i j : V} (hadj : G.Adj i j)
    (hdi : 2 ≤ G.degree i) (hdj : 2 ≤ G.degree j) :
    linkCurvature (weightedResistorNetwork G w) i j ≤ 0 := by
  rw [linkCurvature_of_isTree hG hw hadj]
  have hpos : 0 < w s(i, j) := hw s(i, j) (G.mem_edgeSet.mpr hadj)
  have hdi' : (2 : ℝ) ≤ (G.degree i : ℝ) := by exact_mod_cast hdi
  have hdj' : (2 : ℝ) ≤ (G.degree j : ℝ) := by exact_mod_cast hdj
  exact mul_nonpos_of_nonneg_of_nonpos hpos.le (by linarith)

/-- At internal tree links whose endpoints both have degree `d > 2` with uniform link weight
`c > 0`, node curvature equals `1 - d / 2 < 0` and link curvature equals `2 * c * (2 - d) < 0`. -/
theorem curvatures_of_isTree_regular_gt_two {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsTree) {c : ℝ} (hc : 0 < c) {d : ℕ} (hd : 2 < d) {i j : V} (hadj : G.Adj i j)
    (hdi : G.degree i = d) (hdj : G.degree j = d) :
    let N := weightedResistorNetwork G (fun _ ↦ c)
    nodeCurvature N i = 1 - (d : ℝ) / 2 ∧ nodeCurvature N i < 0 ∧
      linkCurvature N i j = 2 * c * (2 - (d : ℝ)) ∧ linkCurvature N i j < 0 := by
  dsimp only
  have hw : ∀ e ∈ G.edgeSet, 0 < (fun _ : Sym2 V ↦ c) e := fun _ _ ↦ hc
  have hd' : (2 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hp : nodeCurvature (weightedResistorNetwork G (fun _ ↦ c)) i = 1 - (d : ℝ) / 2 := by
    rw [nodeCurvature_of_isTree hG hw i, hdi]
  have hk : linkCurvature (weightedResistorNetwork G (fun _ ↦ c)) i j = 2 * c * (2 - (d : ℝ)) := by
    rw [linkCurvature_of_isTree hG hw hadj, hdi, hdj]; ring
  exact ⟨hp, by linarith, hk, by nlinarith⟩

end WeightedTrees

/-! ### 2. Weighted Path Graphs `SimpleGraph.pathGraph n` (§3.1 Example 2) -/

section PathGraphs

/-- For `1 ≤ n`, `SimpleGraph.pathGraph n` is a tree. -/
theorem isTree_pathGraph_of_one_le {n : ℕ} (hn : 1 ≤ n) : (SimpleGraph.pathGraph n).IsTree :=
  SimpleGraph.isTree_pathGraph.mpr (by omega)

private lemma degree_pathGraph_of_end {n : ℕ} (hn : 2 ≤ n) {i : Fin n}
    (hi : i.val = 0 ∨ i.val = n - 1) : (SimpleGraph.pathGraph n).degree i = 1 := by
  rw [← (SimpleGraph.pathGraph n).card_neighborFinset_eq_degree]
  rcases hi with hi0 | hin
  · have hnb : (SimpleGraph.pathGraph n).neighborFinset i = {⟨1, by omega⟩} := by
      ext j; simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj,
        Finset.mem_singleton, Fin.ext_iff]; omega
    rw [hnb, Finset.card_singleton]
  · have hnb : (SimpleGraph.pathGraph n).neighborFinset i = {⟨n - 2, by omega⟩} := by
      ext j; simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj,
        Finset.mem_singleton, Fin.ext_iff]; omega
    rw [hnb, Finset.card_singleton]

private lemma degree_pathGraph_of_internal {n : ℕ} {i : Fin n}
    (hi : 0 < i.val ∧ i.val < n - 1) : (SimpleGraph.pathGraph n).degree i = 2 := by
  rw [← (SimpleGraph.pathGraph n).card_neighborFinset_eq_degree]
  let a : Fin n := ⟨i.val - 1, by omega⟩
  let b : Fin n := ⟨i.val + 1, by omega⟩
  have hab : a ≠ b := fun h ↦ by have hv := congrArg Fin.val h; dsimp [a, b] at hv; omega
  have hnb : (SimpleGraph.pathGraph n).neighborFinset i = {a, b} := by
    ext j; simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff, a, b]; omega
  rw [hnb, Finset.card_pair hab]

/-- At either endpoint of `SimpleGraph.pathGraph n` (`2 ≤ n`) with positive link weights, the node
resistance curvature equals `1 / 2`. -/
theorem nodeCurvature_pathGraph_end {n : ℕ} (hn : 2 ≤ n) {w : Sym2 (Fin n) → ℝ}
    (hw : ∀ e ∈ (SimpleGraph.pathGraph n).edgeSet, 0 < w e) {i : Fin n}
    (hi : i.val = 0 ∨ i.val = n - 1) :
    nodeCurvature (weightedResistorNetwork (SimpleGraph.pathGraph n) w) i = 1 / 2 := by
  rw [nodeCurvature_of_isTree (isTree_pathGraph_of_one_le (by omega)) hw i,
    degree_pathGraph_of_end hn hi]; norm_num

/-- At every internal vertex of `SimpleGraph.pathGraph n` with positive link weights, the node
resistance curvature equals `0`. -/
theorem nodeCurvature_pathGraph_internal {n : ℕ} (hn : 2 ≤ n) {w : Sym2 (Fin n) → ℝ}
    (hw : ∀ e ∈ (SimpleGraph.pathGraph n).edgeSet, 0 < w e) {i : Fin n}
    (hi : 0 < i.val ∧ i.val < n - 1) :
    nodeCurvature (weightedResistorNetwork (SimpleGraph.pathGraph n) w) i = 0 := by
  rw [nodeCurvature_of_isTree (isTree_pathGraph_of_one_le (by omega)) hw i,
    degree_pathGraph_of_internal hi]; norm_num

/-- Piecewise node resistance curvature formula on `SimpleGraph.pathGraph n` (`2 ≤ n`): `1 / 2` at
the two endpoints and `0` at all internal vertices. -/
theorem nodeCurvature_pathGraph {n : ℕ} (hn : 2 ≤ n) {w : Sym2 (Fin n) → ℝ}
    (hw : ∀ e ∈ (SimpleGraph.pathGraph n).edgeSet, 0 < w e) (i : Fin n) :
    nodeCurvature (weightedResistorNetwork (SimpleGraph.pathGraph n) w) i =
      if i.val = 0 ∨ i.val = n - 1 then 1 / 2 else 0 := by
  split_ifs with hi
  · exact nodeCurvature_pathGraph_end hn hw hi
  · exact nodeCurvature_pathGraph_internal hn hw ⟨by omega, by omega⟩

/-- Piecewise link resistance curvature formula on `SimpleGraph.pathGraph n` (`3 ≤ n`): `w s(i, j)`
on the two end links and `0` on all interior links. -/
theorem linkCurvature_pathGraph {n : ℕ} (hn : 3 ≤ n) {w : Sym2 (Fin n) → ℝ}
    (hw : ∀ e ∈ (SimpleGraph.pathGraph n).edgeSet, 0 < w e) {i j : Fin n}
    (hadj : (SimpleGraph.pathGraph n).Adj i j) :
    linkCurvature (weightedResistorNetwork (SimpleGraph.pathGraph n) w) i j =
      if i.val = 0 ∨ i.val = n - 1 ∨ j.val = 0 ∨ j.val = n - 1 then w s(i, j) else 0 := by
  rw [linkCurvature_of_isTree (isTree_pathGraph_of_one_le (by omega)) hw hadj]
  have hadj_val := SimpleGraph.pathGraph_adj.mp hadj
  split_ifs with hend
  · rcases hend with hi0 | hin | hj0 | hjn
    · rw [degree_pathGraph_of_end (by omega) (Or.inl hi0),
        degree_pathGraph_of_internal ⟨by omega, by omega⟩]; norm_num
    · rw [degree_pathGraph_of_end (by omega) (Or.inr hin),
        degree_pathGraph_of_internal ⟨by omega, by omega⟩]; norm_num
    · rw [degree_pathGraph_of_internal ⟨by omega, by omega⟩,
        degree_pathGraph_of_end (by omega) (Or.inl hj0)]; norm_num
    · rw [degree_pathGraph_of_internal ⟨by omega, by omega⟩,
        degree_pathGraph_of_end (by omega) (Or.inr hjn)]; norm_num
  · rw [degree_pathGraph_of_internal ⟨by omega, by omega⟩,
      degree_pathGraph_of_internal ⟨by omega, by omega⟩]; norm_num

/-- On the `2`-node path graph `SimpleGraph.pathGraph 2` with positive link weight, the unique link
has link resistance curvature `2 * w s(0, 1)`. -/
theorem linkCurvature_pathGraph_two {w : Sym2 (Fin 2) → ℝ}
    (hw : ∀ e ∈ (SimpleGraph.pathGraph 2).edgeSet, 0 < w e) :
    linkCurvature (weightedResistorNetwork (SimpleGraph.pathGraph 2) w) 0 1 = 2 * w s(0, 1) := by
  have hadj : (SimpleGraph.pathGraph 2).Adj 0 1 := by decide
  rw [linkCurvature_of_isTree (isTree_pathGraph_of_one_le (by decide)) hw hadj,
    degree_pathGraph_of_end (by decide) (Or.inl rfl : (0 : Fin 2).val = 0 ∨ _),
    degree_pathGraph_of_end (by decide) (Or.inr rfl : (1 : Fin 2).val = 0 ∨ _)]
  ring

end PathGraphs

/-! ### 3. Automorphism and Matrix Equivariance (Appendix C) -/

section AutomorphismEquivariance

variable {V : Type*}

private lemma isHermitian_submatrix_equiv (e : V ≃ V) {A : Matrix V V ℝ} (hA : A.IsHermitian) :
    (A.submatrix e e).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hA ⊢
  ext i j
  simpa only [Matrix.transpose_apply, Matrix.submatrix_apply] using
    congrFun (congrFun hA (e i)) (e j)

/-- Pushing a resistor network forward along a conductance-preserving bijection fixes it. -/
theorem map_eq_self_of_conductance_invariant {N : ResistorNetwork V} (e : V ≃ V)
    (he : ∀ x y : V, N.conductance (e x) (e y) = N.conductance x y) : N.map e = N := by
  ext x y
  rw [ResistorNetwork.map_conductance, ← he (e.symm x) (e.symm y), e.apply_symm_apply,
    e.apply_symm_apply]

private lemma conductance_weightedResistorNetwork_const_aut {G : SimpleGraph V} (σ : G ≃g G)
    (c : ℝ) (x y : V) :
    (weightedResistorNetwork G (fun _ ↦ c)).conductance (σ x) (σ y) =
      (weightedResistorNetwork G (fun _ ↦ c)).conductance x y := by
  rw [weightedResistorNetwork_def, weightedResistorNetwork_def]
  by_cases h : G.Adj x y
  · simp [h, σ.map_rel_iff.mpr h]
  · simp [h, show ¬ G.Adj (σ x) (σ y) from fun ha ↦ h (σ.map_rel_iff.mp ha)]

section FiniteEquivariance

variable [Fintype V]

private lemma permMatrix_conj_eq_submatrix [DecidableEq V] (e : Equiv.Perm V) (M : Matrix V V ℝ) :
    e.permMatrix ℝ * M * (e.permMatrix ℝ)ᵀ = M.submatrix e e := by
  ext i j; simp [Matrix.mul_apply, PEquiv.toMatrix_apply, Equiv.symm_apply_eq]

private lemma submatrix_equiv_mul (e : V ≃ V) (A B : Matrix V V ℝ) :
    (A * B).submatrix e e = A.submatrix e e * B.submatrix e e := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  exact (Fintype.sum_equiv e (fun k ↦ A (e i) (e k) * B (e k) (e j))
    (fun k ↦ A (e i) k * B k (e j)) fun _ ↦ rfl).symm

/-- Reindexing any real symmetric matrix along a bijection `e : V ≃ V` commutes with
`Matrix.hermitianPseudoInverse`. -/
theorem hermitianPseudoInverse_submatrix_equiv [DecidableEq V] (e : V ≃ V) {A : Matrix V V ℝ}
    (hA : A.IsHermitian) :
    (A.submatrix e e).hermitianPseudoInverse = A.hermitianPseudoInverse.submatrix e e := by
  symm
  refine Matrix.eq_hermitianPseudoInverse_of_penrose (isHermitian_submatrix_equiv e hA)
    ?_ ?_ ?_ ?_
  · rw [← submatrix_equiv_mul, ← submatrix_equiv_mul, Matrix.mul_hermitianPseudoInverse_mul hA]
  · rw [← submatrix_equiv_mul, ← submatrix_equiv_mul, Matrix.hermitianPseudoInverse_mul_self_mul]
  · rw [← submatrix_equiv_mul]
    exact isHermitian_submatrix_equiv e (Matrix.isHermitian_mul_hermitianPseudoInverse A)
  · rw [← submatrix_equiv_mul]
    exact isHermitian_submatrix_equiv e (Matrix.isHermitian_hermitianPseudoInverse_mul A)

/-- Shifted-Laplacian pseudoinverse formula on connected networks:
`Q⁺ = (Q + n⁻¹ J)⁻¹ - n⁻¹ J`. -/
theorem hermitianPseudoInverse_eq_shiftedLaplacian_inv_sub [DecidableEq V]
    {N : ResistorNetwork V} (hconn : N.Connected) :
    let n : ℝ := (Fintype.card V : ℝ)
    N.laplacianMatrix.hermitianPseudoInverse =
      (N.laplacianMatrix + n⁻¹ • allOnesMatrix V)⁻¹ - n⁻¹ • allOnesMatrix V := by
  intro n
  have : Nonempty V := hconn.nonempty
  have hn : n ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  have hinv := N.shiftedLaplacian_inv_eq_hermitianPseudoInverse_add hconn (inv_ne_zero hn)
  rw [N.shiftedLaplacian_def, show (n⁻¹ * n ^ 2)⁻¹ = n⁻¹ by field_simp [hn]] at hinv
  exact eq_sub_of_add_eq hinv.symm

/-- Conductance-preserving bijections preserve the Laplacian matrix under simultaneous row and
column reindexing. -/
theorem laplacianMatrix_submatrix_of_conductance_invariant [DecidableEq V]
    {N : ResistorNetwork V} (e : V ≃ V)
    (he : ∀ x y : V, N.conductance (e x) (e y) = N.conductance x y) :
    N.laplacianMatrix.submatrix e e = N.laplacianMatrix := by
  ext i j; rw [Matrix.submatrix_apply]
  by_cases hij : i = j
  · subst hij; rw [N.laplacianMatrix_apply_diag, N.laplacianMatrix_apply_diag]
    exact (Fintype.sum_equiv e (fun k ↦ N.conductance (e i) (e k))
      (fun k ↦ N.conductance (e i) k) fun _ ↦ rfl).symm.trans
        (Finset.sum_congr rfl fun k _ ↦ he i k)
  · rw [N.laplacianMatrix_apply_ne (e.injective.ne hij), N.laplacianMatrix_apply_ne hij, he i j]

/-- Conductance-preserving bijections preserve `N.laplacianMatrix.hermitianPseudoInverse`. -/
theorem hermitianPseudoInverse_laplacianMatrix_of_conductance_invariant [DecidableEq V]
    {N : ResistorNetwork V} (e : V ≃ V)
    (he : ∀ x y : V, N.conductance (e x) (e y) = N.conductance x y) (i j : V) :
    N.laplacianMatrix.hermitianPseudoInverse (e i) (e j) =
      N.laplacianMatrix.hermitianPseudoInverse i j := by
  have hsub := hermitianPseudoInverse_submatrix_equiv e N.isHermitian_laplacianMatrix
  rw [laplacianMatrix_submatrix_of_conductance_invariant e he] at hsub
  exact (congrFun (congrFun hsub i) j).symm

/-- Conductance-preserving bijections preserve effective resistance. -/
theorem effectiveResistance_of_conductance_invariant {N : ResistorNetwork V} (e : V ≃ V)
    (he : ∀ x y : V, N.conductance (e x) (e y) = N.conductance x y) (i j : V) :
    N.effectiveResistance (e i) (e j) = N.effectiveResistance i j := by
  have h := N.effectiveResistance_map e i j
  rwa [map_eq_self_of_conductance_invariant e he] at h

/-- Conductance-preserving bijections preserve the resistance matrix `Ω`. -/
theorem resistanceMatrix_submatrix_of_conductance_invariant {N : ResistorNetwork V} (e : V ≃ V)
    (he : ∀ x y : V, N.conductance (e x) (e y) = N.conductance x y) :
    (resistanceMatrix N).submatrix e e = resistanceMatrix N := by
  ext i j
  simp only [Matrix.submatrix_apply, resistanceMatrix_apply]
  exact effectiveResistance_of_conductance_invariant e he i j

/-- Conductance-preserving bijections preserve relative resistance. -/
theorem relativeResistance_of_conductance_invariant {N : ResistorNetwork V} (e : V ≃ V)
    (he : ∀ x y : V, N.conductance (e x) (e y) = N.conductance x y) (i j : V) :
    relativeResistance N (e i) (e j) = relativeResistance N i j := by
  rw [relativeResistance_def, relativeResistance_def, he i j,
    effectiveResistance_of_conductance_invariant e he i j]

/-- Conductance-preserving bijections preserve node resistance curvature. -/
theorem nodeCurvature_of_conductance_invariant {N : ResistorNetwork V} (e : V ≃ V)
    (he : ∀ x y : V, N.conductance (e x) (e y) = N.conductance x y) (i : V) :
    nodeCurvature N (e i) = nodeCurvature N i := by
  rw [nodeCurvature_def, nodeCurvature_def]; congr 2
  exact (Fintype.sum_equiv e (fun j ↦ relativeResistance N (e i) (e j))
    (fun j ↦ relativeResistance N (e i) j) fun _ ↦ rfl).symm.trans
      (Finset.sum_congr rfl fun j _ ↦ relativeResistance_of_conductance_invariant e he i j)

/-- Conductance-preserving bijections preserve link resistance curvature. -/
theorem linkCurvature_of_conductance_invariant {N : ResistorNetwork V} (e : V ≃ V)
    (he : ∀ x y : V, N.conductance (e x) (e y) = N.conductance x y) (i j : V) :
    linkCurvature N (e i) (e j) = linkCurvature N i j := by
  have hadj_iff : N.supportGraph.Adj (e i) (e j) ↔ N.supportGraph.Adj i j := by
    rw [ResistorNetwork.supportGraph_adj, ResistorNetwork.supportGraph_adj, he i j]
  by_cases hadj : N.supportGraph.Adj i j
  · rw [linkCurvature_eq_of_adj (hadj_iff.mpr hadj), linkCurvature_eq_of_adj hadj,
      nodeCurvature_of_conductance_invariant e he i, nodeCurvature_of_conductance_invariant e he j,
      effectiveResistance_of_conductance_invariant e he i j]
  · rw [linkCurvature_eq_zero_of_not_adj (fun h ↦ hadj (hadj_iff.mp h)),
      linkCurvature_eq_zero_of_not_adj hadj]

/-- A vertex permutation `e : Equiv.Perm V` preserves adjacency of `G` if and only if its
permutation matrix `e.permMatrix ℝ` leaves the uniform-weight Laplacian `Q` invariant
(`P Q Pᵀ = Q`). -/
theorem isAutomorphism_iff_permMatrix_conj_laplacianMatrix [DecidableEq V] {G : SimpleGraph V}
    {c : ℝ} (hc : 0 < c) (e : Equiv.Perm V) :
    let N := weightedResistorNetwork G (fun _ ↦ c)
    (∀ i j : V, G.Adj (e i) (e j) ↔ G.Adj i j) ↔
      e.permMatrix ℝ * N.laplacianMatrix * (e.permMatrix ℝ)ᵀ = N.laplacianMatrix := by
  intro N
  have hsup : N.supportGraph = G := weightedResistorNetwork_supportGraph G (fun _ _ ↦ hc)
  rw [permMatrix_conj_eq_submatrix]
  refine ⟨fun he ↦ laplacianMatrix_submatrix_of_conductance_invariant e fun x y ↦ ?_,
    fun hmat i j ↦ ?_⟩
  · rw [weightedResistorNetwork_def, weightedResistorNetwork_def]
    by_cases h : G.Adj x y
    · simp [h, (he x y).mpr h]
    · simp [h, show ¬ G.Adj (e x) (e y) from fun h' ↦ h ((he x y).mp h')]
  · by_cases hij : i = j
    · subst hij; simp
    · have hentry := congrFun (congrFun hmat i) j
      simp only [Matrix.submatrix_apply] at hentry
      rw [N.laplacianMatrix_apply_ne (e.injective.ne hij), N.laplacianMatrix_apply_ne hij,
        neg_inj] at hentry
      rw [← hsup, ResistorNetwork.supportGraph_adj, ResistorNetwork.supportGraph_adj, hentry]

/-- Graph automorphisms preserve the uniform-weight Laplacian matrix under reindexing. -/
theorem laplacianMatrix_weightedResistorNetwork_const_aut [DecidableEq V] {G : SimpleGraph V}
    (σ : G ≃g G) (c : ℝ) :
    (weightedResistorNetwork G (fun _ ↦ c)).laplacianMatrix.submatrix σ σ =
      (weightedResistorNetwork G (fun _ ↦ c)).laplacianMatrix :=
  laplacianMatrix_submatrix_of_conductance_invariant σ.toEquiv
    (conductance_weightedResistorNetwork_const_aut σ c)

/-- Graph automorphisms preserve `hermitianPseudoInverse` of the uniform-weight Laplacian. -/
theorem hermitianPseudoInverse_weightedResistorNetwork_const_aut [DecidableEq V]
    {G : SimpleGraph V} (σ : G ≃g G) (c : ℝ) (i j : V) :
    (weightedResistorNetwork G (fun _ ↦ c)).laplacianMatrix.hermitianPseudoInverse (σ i) (σ j) =
      (weightedResistorNetwork G (fun _ ↦ c)).laplacianMatrix.hermitianPseudoInverse i j :=
  hermitianPseudoInverse_laplacianMatrix_of_conductance_invariant σ.toEquiv
    (conductance_weightedResistorNetwork_const_aut σ c) i j

/-- Graph automorphisms preserve effective resistance on uniform-weight graphs. -/
theorem effectiveResistance_weightedResistorNetwork_const_aut {G : SimpleGraph V}
    (σ : G ≃g G) (c : ℝ) (i j : V) :
    (weightedResistorNetwork G (fun _ ↦ c)).effectiveResistance (σ i) (σ j) =
      (weightedResistorNetwork G (fun _ ↦ c)).effectiveResistance i j :=
  effectiveResistance_of_conductance_invariant σ.toEquiv
    (conductance_weightedResistorNetwork_const_aut σ c) i j

/-- Graph automorphisms preserve the resistance matrix `Ω` on uniform-weight graphs. -/
theorem resistanceMatrix_weightedResistorNetwork_const_aut {G : SimpleGraph V}
    (σ : G ≃g G) (c : ℝ) :
    (resistanceMatrix (weightedResistorNetwork G (fun _ ↦ c))).submatrix σ σ =
      resistanceMatrix (weightedResistorNetwork G (fun _ ↦ c)) :=
  resistanceMatrix_submatrix_of_conductance_invariant σ.toEquiv
    (conductance_weightedResistorNetwork_const_aut σ c)

/-- Graph automorphisms preserve relative resistance on uniform-weight graphs. -/
theorem relativeResistance_weightedResistorNetwork_const_aut {G : SimpleGraph V}
    (σ : G ≃g G) (c : ℝ) (i j : V) :
    relativeResistance (weightedResistorNetwork G (fun _ ↦ c)) (σ i) (σ j) =
      relativeResistance (weightedResistorNetwork G (fun _ ↦ c)) i j :=
  relativeResistance_of_conductance_invariant σ.toEquiv
    (conductance_weightedResistorNetwork_const_aut σ c) i j

/-- Graph automorphisms preserve node resistance curvature on uniform-weight graphs. -/
theorem nodeCurvature_weightedResistorNetwork_const_aut {G : SimpleGraph V}
    (σ : G ≃g G) (c : ℝ) (i : V) :
    nodeCurvature (weightedResistorNetwork G (fun _ ↦ c)) (σ i) =
      nodeCurvature (weightedResistorNetwork G (fun _ ↦ c)) i :=
  nodeCurvature_of_conductance_invariant σ.toEquiv
    (conductance_weightedResistorNetwork_const_aut σ c) i

/-- Graph automorphisms preserve link resistance curvature on uniform-weight graphs. -/
theorem linkCurvature_weightedResistorNetwork_const_aut {G : SimpleGraph V}
    (σ : G ≃g G) (c : ℝ) (i j : V) :
    linkCurvature (weightedResistorNetwork G (fun _ ↦ c)) (σ i) (σ j) =
      linkCurvature (weightedResistorNetwork G (fun _ ↦ c)) i j :=
  linkCurvature_of_conductance_invariant σ.toEquiv
    (conductance_weightedResistorNetwork_const_aut σ c) i j

end FiniteEquivariance

end AutomorphismEquivariance

/-! ### 4. Node/Link Transitivity, Godsil–Royle Bipartite Orbits, & Property 7 (Appendix C) -/

section TransitiveGraphs

/-- On any vertex-transitive graph with uniform link weights, the pseudoinverse Laplacian `Q⁺` has
constant diagonal. -/
theorem hermitianPseudoInverse_diag_eq_of_isVertexTransitive {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} (hvt : G.IsVertexTransitive) (c : ℝ) (i j : V) :
    let N := weightedResistorNetwork G (fun _ ↦ c)
    N.laplacianMatrix.hermitianPseudoInverse i i =
      N.laplacianMatrix.hermitianPseudoInverse j j := by
  obtain ⟨σ, rfl⟩ := hvt i j
  exact (hermitianPseudoInverse_weightedResistorNetwork_const_aut σ c i i).symm

/-- On any vertex-transitive graph with uniform link weights, node resistance curvature is constant
across all vertices. -/
theorem nodeCurvature_eq_of_isVertexTransitive {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hvt : G.IsVertexTransitive) (c : ℝ) (i j : V) :
    nodeCurvature (weightedResistorNetwork G (fun _ ↦ c)) i =
      nodeCurvature (weightedResistorNetwork G (fun _ ↦ c)) j := by
  obtain ⟨σ, rfl⟩ := hvt i j
  exact (nodeCurvature_weightedResistorNetwork_const_aut σ c i).symm

/-- Every finite connected vertex-transitive graph on `V` with constant positive link weight
`c > 0` has constant node resistance curvature `1 / |V|`. -/
theorem nodeCurvature_eq_inv_card_of_isVertexTransitive {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (hvt : G.IsVertexTransitive) {c : ℝ} (hc : 0 < c)
    (i : V) :
    nodeCurvature (weightedResistorNetwork G (fun _ ↦ c)) i = 1 / (Fintype.card V : ℝ) := by
  let N := weightedResistorNetwork G (fun _ ↦ c)
  have hNconn : N.Connected := (weightedResistorNetwork_connected_iff G (fun _ _ ↦ hc)).mpr hconn
  have hsum : ∑ j : V, nodeCurvature N j = 1 := sum_nodeCurvature_of_connected hNconn
  have hconst : ∀ j : V, nodeCurvature N j = nodeCurvature N i :=
    fun j ↦ nodeCurvature_eq_of_isVertexTransitive hvt c j i
  simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have : Nonempty V := hconn.nonempty
  have hcard : (Fintype.card V : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  field_simp [hcard]; linarith

/-- Every connected finite Cayley graph `SimpleGraph.mulCayley s` with uniform positive link weight
has constant node resistance curvature `1 / |M|`. -/
theorem nodeCurvature_mulCayley {M : Type*} [Group M] [Fintype M] {s : Set M}
    (hconn : (SimpleGraph.mulCayley s).Connected) {c : ℝ} (hc : 0 < c) (g : M) :
    nodeCurvature (weightedResistorNetwork (SimpleGraph.mulCayley s) (fun _ ↦ c)) g =
      1 / (Fintype.card M : ℝ) :=
  nodeCurvature_eq_inv_card_of_isVertexTransitive hconn (SimpleGraph.mulCayley_isVertexTransitive s)
    hc g

/-- Every connected finite circulant graph `SimpleGraph.circulantGraph s` with uniform positive
link weight has constant node resistance curvature `1 / |A|`. -/
theorem nodeCurvature_circulantGraph {A : Type*} [AddGroup A] [Fintype A] {s : Set A}
    (hconn : (SimpleGraph.circulantGraph s).Connected) {c : ℝ} (hc : 0 < c) (a : A) :
    nodeCurvature (weightedResistorNetwork (SimpleGraph.circulantGraph s) (fun _ ↦ c)) a =
      1 / (Fintype.card A : ℝ) :=
  nodeCurvature_eq_inv_card_of_isVertexTransitive hconn
    (SimpleGraph.circulantGraph_isVertexTransitive s) hc a

/-- If `G` has no isolated vertices, is edge-transitive, and is not vertex-transitive, then for any
edge `G.Adj u₀ v₀`, the two `Aut(G)`-orbits of `u₀` and `v₀` form a bipartition
`G.IsBipartiteWith O₁ O₂` covering `V` on each part of which `Aut(G)` acts transitively. -/
theorem exists_isBipartiteWith_orbits_of_isEdgeTransitive_of_not_isVertexTransitive
    {V : Type*} {G : SimpleGraph V} (hno_iso : ∀ v : V, ∃ w : V, G.Adj v w)
    (het : G.IsEdgeTransitive) (hnvt : ¬ G.IsVertexTransitive) {u₀ v₀ : V}
    (hadj₀ : G.Adj u₀ v₀) :
    let O₁ : Set V := {x | ∃ σ : G ≃g G, σ u₀ = x}
    let O₂ : Set V := {x | ∃ σ : G ≃g G, σ v₀ = x}
    G.IsBipartiteWith O₁ O₂ ∧ O₁ ∪ O₂ = Set.univ ∧ u₀ ∈ O₁ ∧ v₀ ∈ O₂ ∧
      (∀ x ∈ O₁, ∀ y ∈ O₁, ∃ σ : G ≃g G, σ x = y) ∧
      (∀ x ∈ O₂, ∀ y ∈ O₂, ∃ σ : G ≃g G, σ x = y) := by
  intro O₁ O₂
  have htr₁ : ∀ x ∈ O₁, ∀ y ∈ O₁, ∃ σ : G ≃g G, σ x = y := by
    rintro x ⟨σ₁, rfl⟩ y ⟨σ₂, rfl⟩; exact ⟨σ₁.symm.trans σ₂, by simp⟩
  have htr₂ : ∀ x ∈ O₂, ∀ y ∈ O₂, ∃ σ : G ≃g G, σ x = y := by
    rintro x ⟨σ₁, rfl⟩ y ⟨σ₂, rfl⟩; exact ⟨σ₁.symm.trans σ₂, by simp⟩
  have hcov : O₁ ∪ O₂ = Set.univ := Set.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ by
    obtain ⟨y, hxy⟩ := hno_iso x; obtain ⟨σ, hσ⟩ := het hadj₀ hxy
    exact (Sym2.eq_iff.mp hσ).elim (fun ⟨hx, _⟩ ↦ Or.inl ⟨σ, hx⟩) fun ⟨_, hx⟩ ↦ Or.inr ⟨σ, hx⟩⟩
  have hdisj : Disjoint O₁ O₂ := Set.disjoint_left.mpr fun z ⟨σ₁, hσ₁⟩ ⟨σ₂, hσ₂⟩ ↦ hnvt <| by
    rw [SimpleGraph.isVertexTransitive_iff]
    let τ₀ : G ≃g G := σ₁.trans σ₂.symm
    have hτ₀ : τ₀ u₀ = v₀ := by
      change σ₂.symm (σ₁ u₀) = v₀; rw [hσ₁, ← hσ₂, RelIso.symm_apply_apply]
    have hsub : O₂ ⊆ O₁ := by
      rintro w ⟨σ, rfl⟩; exact ⟨τ₀.trans σ, by change σ (τ₀ u₀) = σ v₀; rw [hτ₀]⟩
    have huniv : O₁ = Set.univ := by rw [← Set.union_eq_self_of_subset_right hsub, hcov]
    exact fun a b ↦ htr₁ a (huniv ▸ trivial) b (huniv ▸ trivial)
  refine ⟨⟨hdisj, fun x y hxy ↦ ?_⟩, hcov, ⟨.refl, rfl⟩, ⟨.refl, rfl⟩, htr₁, htr₂⟩
  obtain ⟨σ, hσ⟩ := het hadj₀ hxy
  exact (Sym2.eq_iff.mp hσ).elim (fun ⟨hx, hy⟩ ↦ Or.inl ⟨⟨σ, hx⟩, ⟨σ, hy⟩⟩)
    fun ⟨hy, hx⟩ ↦ Or.inr ⟨⟨σ, hx⟩, ⟨σ, hy⟩⟩

/-- Any graph without isolated vertices that is edge-transitive and not vertex-transitive is
bipartite. -/
theorem isBipartite_of_isEdgeTransitive_of_not_isVertexTransitive {V : Type*} {G : SimpleGraph V}
    (hno_iso : ∀ v : V, ∃ w : V, G.Adj v w) (het : G.IsEdgeTransitive)
    (hnvt : ¬ G.IsVertexTransitive) : G.IsBipartite := by
  by_cases hne : Nonempty V
  · obtain ⟨u₀⟩ := hne; obtain ⟨v₀, hadj₀⟩ := hno_iso u₀
    exact (exists_isBipartiteWith_orbits_of_isEdgeTransitive_of_not_isVertexTransitive
      hno_iso het hnvt hadj₀).1.isBipartite
  · rw [not_nonempty_iff] at hne; exact absurd (fun u ↦ hne.elim u) hnvt

/-- Any connected finite edge-transitive graph on at least `2` vertices that is not bipartite is
vertex-transitive. -/
theorem isVertexTransitive_of_isEdgeTransitive_of_not_isBipartite {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V)
    (het : G.IsEdgeTransitive) (hnbip : ¬ G.IsBipartite) : G.IsVertexTransitive := by
  by_contra hnvt
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  refine hnbip (isBipartite_of_isEdgeTransitive_of_not_isVertexTransitive (fun v ↦ ?_) het hnvt)
  obtain ⟨u, huv⟩ := exists_ne v; obtain ⟨p⟩ := hconn.preconnected v u
  cases p with | nil => exact absurd rfl huv.symm | cons hadj _ => exact ⟨_, hadj⟩

private lemma weightedResistorNetwork_const_eq_resistorNetwork {V : Type*} (G : SimpleGraph V)
    {c : ℝ} (hc : 0 < c) : weightedResistorNetwork G (fun _ ↦ c) = G.resistorNetwork c⁻¹ := by
  ext x y
  by_cases h : G.Adj x y
  · rw [weightedResistorNetwork_conductance_of_adj h hc.le,
      SimpleGraph.resistorNetwork_conductance_of_adj (inv_pos.mpr hc) h, inv_inv]
  · rw [weightedResistorNetwork_conductance_of_not_adj G _ h,
      SimpleGraph.resistorNetwork_conductance_of_not_adj c⁻¹ h]

/-- Effective resistance across any link in a connected finite edge-transitive graph with uniform
positive link weight `c > 0` equals `(|V| - 1) / (c * m)`. -/
theorem effectiveResistance_of_isEdgeTransitive {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (het : G.IsEdgeTransitive) {c : ℝ} (hc : 0 < c) {i j : V}
    (hadj : G.Adj i j) :
    (weightedResistorNetwork G (fun _ ↦ c)).effectiveResistance i j =
      ((Fintype.card V : ℝ) - 1) /
        (c * (linkCount (weightedResistorNetwork G (fun _ ↦ c)) : ℝ)) := by
  set N := weightedResistorNetwork G (fun _ ↦ c)
  have hsup : N.supportGraph = G := weightedResistorNetwork_supportGraph G (fun _ _ ↦ hc)
  have hN : N = G.resistorNetwork c⁻¹ := weightedResistorNetwork_const_eq_resistorNetwork G hc
  have hR := het.effectiveResistance_eq hconn (inv_pos.mpr hc) hadj
  rw [SimpleGraph.effectiveResistance_def, ← hN, ← hsup, ← linkCount_def] at hR
  rw [hR]; ring

/-- Relative resistance of every link in a connected finite edge-transitive graph with uniform
positive link weight `c > 0` equals `(|V| - 1) / m`. -/
theorem relativeResistance_of_isEdgeTransitive {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (het : G.IsEdgeTransitive) {c : ℝ} (hc : 0 < c) {i j : V}
    (hadj : G.Adj i j) :
    relativeResistance (weightedResistorNetwork G (fun _ ↦ c)) i j =
      ((Fintype.card V : ℝ) - 1) / (linkCount (weightedResistorNetwork G (fun _ ↦ c)) : ℝ) := by
  rw [relativeResistance_def, weightedResistorNetwork_conductance_of_adj hadj hc.le,
    effectiveResistance_of_isEdgeTransitive hconn het hc hadj]
  field_simp [hc.ne']

/-- Node resistance curvature at any vertex `i` of a connected finite edge-transitive graph with
uniform positive link weight `c > 0` equals `1 - d_i * (|V| - 1) / (2 * m)`. -/
theorem nodeCurvature_of_isEdgeTransitive {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (het : G.IsEdgeTransitive)
    {c : ℝ} (hc : 0 < c) (i : V) :
    nodeCurvature (weightedResistorNetwork G (fun _ ↦ c)) i =
      1 - (G.degree i : ℝ) * ((Fintype.card V : ℝ) - 1) /
        (2 * (linkCount (weightedResistorNetwork G (fun _ ↦ c)) : ℝ)) := by
  let _ : DecidableEq V := Classical.decEq V
  let _ : DecidableRel (weightedResistorNetwork G (fun _ ↦ c)).supportGraph.Adj :=
    Classical.decRel _
  set N := weightedResistorNetwork G (fun _ ↦ c)
  have hsup : N.supportGraph = G := weightedResistorNetwork_supportGraph G (fun _ _ ↦ hc)
  rw [nodeCurvature_eq_sub_half_sum_neighborFinset N i]
  have hterm : ∀ j ∈ N.supportGraph.neighborFinset i,
      relativeResistance N i j = ((Fintype.card V : ℝ) - 1) / (linkCount N : ℝ) := fun j hj ↦ by
    rw [SimpleGraph.mem_neighborFinset, hsup] at hj
    exact relativeResistance_of_isEdgeTransitive hconn het hc hj
  obtain ⟨k, hki⟩ := exists_ne i
  obtain ⟨p⟩ := hconn.preconnected i k
  have ⟨j₀, hj₀⟩ : ∃ j, G.Adj i j := by
    cases p with | nil => exact absurd rfl hki | cons hadj _ => exact ⟨_, hadj⟩
  have hm_pos : 0 < linkCount N := by
    rw [linkCount_def, hsup, ← Set.fintypeCard_eq_ncard, G.card_edgeSet]
    exact Finset.card_pos.mpr ⟨s(i, j₀), G.mem_edgeFinset.mpr hj₀⟩
  have hm_ne : (linkCount N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm_pos).ne'
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
    ← combDegree_eq_card_neighborFinset N i, combDegree_def, hsup,
    show {j : V | G.Adj i j} = G.neighborSet i from rfl, G.ncard_neighborSet i]
  field_simp [hm_ne]

/-- On any connected finite edge-transitive graph with uniform positive link weight `c > 0`, every
link `{i, j}` has link resistance curvature `4 * c * m / (|V| - 1) - c * (d_i + d_j)`. -/
theorem linkCurvature_of_isEdgeTransitive {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (het : G.IsEdgeTransitive) {c : ℝ} (hc : 0 < c)
    {i j : V} (hadj : G.Adj i j) :
    linkCurvature (weightedResistorNetwork G (fun _ ↦ c)) i j =
      4 * c * (linkCount (weightedResistorNetwork G (fun _ ↦ c)) : ℝ) /
        ((Fintype.card V : ℝ) - 1) - c * ((G.degree i : ℝ) + (G.degree j : ℝ)) := by
  have : Nontrivial V := ⟨⟨i, j, hadj.ne⟩⟩
  have hsup : (weightedResistorNetwork G (fun _ ↦ c)).supportGraph = G :=
    weightedResistorNetwork_supportGraph G (fun _ _ ↦ hc)
  have hadj' : (weightedResistorNetwork G (fun _ ↦ c)).supportGraph.Adj i j := by rwa [hsup]
  have hcard : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨i, j, hadj.ne⟩
  have hn1 : (Fintype.card V : ℝ) - 1 ≠ 0 := by
    have h2 : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard
    linarith
  have hm_pos : 0 < linkCount (weightedResistorNetwork G (fun _ ↦ c)) := by
    rw [linkCount_def, hsup, ← Set.fintypeCard_eq_ncard, G.card_edgeSet]
    exact Finset.card_pos.mpr ⟨s(i, j), G.mem_edgeFinset.mpr hadj⟩
  have hm_ne : (linkCount (weightedResistorNetwork G (fun _ ↦ c)) : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr hm_pos).ne'
  rw [linkCurvature_eq_of_adj hadj', nodeCurvature_of_isEdgeTransitive hconn het hc i,
    nodeCurvature_of_isEdgeTransitive hconn het hc j,
    effectiveResistance_of_isEdgeTransitive hconn het hc hadj]
  field_simp [hc.ne', hn1, hm_ne]; ring

/-- Constancy of link resistance curvature across all active links of an edge-transitive graph with
uniform link weight. -/
theorem linkCurvature_eq_of_isEdgeTransitive {V : Type*} [Fintype V] {G : SimpleGraph V}
    (het : G.IsEdgeTransitive) (c : ℝ) {i₁ j₁ i₂ j₂ : V} (h₁ : G.Adj i₁ j₁)
    (h₂ : G.Adj i₂ j₂) :
    linkCurvature (weightedResistorNetwork G (fun _ ↦ c)) i₁ j₁ =
      linkCurvature (weightedResistorNetwork G (fun _ ↦ c)) i₂ j₂ := by
  obtain ⟨σ, hσ⟩ := het h₁ h₂
  have heq := linkCurvature_weightedResistorNetwork_const_aut σ c i₁ j₁
  rcases Sym2.eq_iff.mp hσ with ⟨h_i, h_j⟩ | ⟨h_i, h_j⟩
  · rw [← h_i, ← h_j]; exact heq.symm
  · rw [← h_j, ← h_i, linkCurvature_symm _ (σ j₁) (σ i₁)]; exact heq.symm

/-- Bipartite orbit formulas for connected edge-transitive non-vertex-transitive graphs: on the two
`Aut(G)`-orbits `O₁` and `O₂` of an edge `G.Adj u₀ v₀`, vertex degrees are constant (`r₁`, `r₂`),
`m = |O₁| * r₁ = |O₂| * r₂`, and node curvatures equal `1 - (|V| - 1) / (2 |O₁|)` and
`1 - (|V| - 1) / (2 |O₂|)`. -/
theorem bipartite_orbit_curvatures_of_isEdgeTransitive_of_not_isVertexTransitive
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (het : G.IsEdgeTransitive) (hnvt : ¬ G.IsVertexTransitive)
    {c : ℝ} (hc : 0 < c) {u₀ v₀ : V} (hadj₀ : G.Adj u₀ v₀) :
    let O₁ : Set V := {x | ∃ σ : G ≃g G, σ u₀ = x}
    let O₂ : Set V := {x | ∃ σ : G ≃g G, σ v₀ = x}
    let N := weightedResistorNetwork G (fun _ ↦ c)
    (∀ x ∈ O₁, G.degree x = G.degree u₀) ∧ (∀ y ∈ O₂, G.degree y = G.degree v₀) ∧
      linkCount N = O₁.ncard * G.degree u₀ ∧ linkCount N = O₂.ncard * G.degree v₀ ∧
      (∀ x ∈ O₁, nodeCurvature N x = 1 - ((Fintype.card V : ℝ) - 1) / (2 * (O₁.ncard : ℝ))) ∧
      (∀ y ∈ O₂, nodeCurvature N y = 1 - ((Fintype.card V : ℝ) - 1) / (2 * (O₂.ncard : ℝ))) := by
  let _ : DecidableEq V := Classical.decEq V
  have : Nontrivial V := ⟨⟨u₀, v₀, hadj₀.ne⟩⟩
  dsimp only
  set O₁ : Set V := {x | ∃ σ : G ≃g G, σ u₀ = x}
  set O₂ : Set V := {x | ∃ σ : G ≃g G, σ v₀ = x}
  let _ : Fintype O₁ := Fintype.ofFinite O₁
  let _ : Fintype O₂ := Fintype.ofFinite O₂
  set N := weightedResistorNetwork G (fun _ ↦ c)
  have hno_iso : ∀ v : V, ∃ w : V, G.Adj v w := fun v ↦ by
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp
      (Fintype.one_lt_card_iff.mpr ⟨u₀, v₀, hadj₀.ne⟩)
    obtain ⟨u, huv⟩ := exists_ne v; obtain ⟨p⟩ := hconn.preconnected v u
    cases p with | nil => exact absurd rfl huv.symm | cons hadj _ => exact ⟨_, hadj⟩
  obtain ⟨hbip, _, hu₀, hv₀, _, _⟩ :=
    exists_isBipartiteWith_orbits_of_isEdgeTransitive_of_not_isVertexTransitive
      hno_iso het hnvt hadj₀
  have hbip_fin : G.IsBipartiteWith (O₁.toFinset : Set V) (O₂.toFinset : Set V) := by
    simpa only [Set.coe_toFinset] using hbip
  have hdeg₁ : ∀ x ∈ O₁, G.degree x = G.degree u₀ := by rintro x ⟨σ, rfl⟩; exact σ.degree_eq u₀
  have hdeg₂ : ∀ y ∈ O₂, G.degree y = G.degree v₀ := by rintro y ⟨σ, rfl⟩; exact σ.degree_eq v₀
  have hsup : N.supportGraph = G := weightedResistorNetwork_supportGraph G (fun _ _ ↦ hc)
  have hm_eq : linkCount N = G.edgeFinset.card := by
    rw [linkCount_def, hsup, ← Set.fintypeCard_eq_ncard, G.card_edgeSet]
  have hm₁ : linkCount N = O₁.ncard * G.degree u₀ := by
    rw [hm_eq, ← SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges hbip_fin,
      Finset.sum_congr rfl fun x hx ↦ hdeg₁ x (Set.mem_toFinset.mp hx), Finset.sum_const,
      smul_eq_mul, ← Set.ncard_eq_toFinset_card']
  have hm₂ : linkCount N = O₂.ncard * G.degree v₀ := by
    rw [hm_eq, ← SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges' hbip_fin,
      Finset.sum_congr rfl fun y hy ↦ hdeg₂ y (Set.mem_toFinset.mp hy), Finset.sum_const,
      smul_eq_mul, ← Set.ncard_eq_toFinset_card']
  have hd_u₀ : (G.degree u₀ : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr ((G.degree_pos_iff_exists_adj u₀).mpr ⟨v₀, hadj₀⟩)).ne'
  have hd_v₀ : (G.degree v₀ : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr ((G.degree_pos_iff_exists_adj v₀).mpr ⟨u₀, hadj₀.symm⟩)).ne'
  have hO₁ : (O₁.ncard : ℝ) ≠ 0 := by
    rw [Set.ncard_eq_toFinset_card']
    exact (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨u₀, Set.mem_toFinset.mpr hu₀⟩)).ne'
  have hO₂ : (O₂.ncard : ℝ) ≠ 0 := by
    rw [Set.ncard_eq_toFinset_card']
    exact (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨v₀, Set.mem_toFinset.mpr hv₀⟩)).ne'
  refine ⟨hdeg₁, hdeg₂, hm₁, hm₂, fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · rw [nodeCurvature_of_isEdgeTransitive hconn het hc x, hdeg₁ x hx, hm₁]
    push_cast; field_simp [hd_u₀, hO₁]
  · rw [nodeCurvature_of_isEdgeTransitive hconn het hc y, hdeg₂ y hy, hm₂]
    push_cast; field_simp [hd_v₀, hO₂]

/-- Link density `ρ(G) = m / (|V|.choose 2)` of a finite simple graph `G`. -/
noncomputable def linkDensity {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  (G.edgeSet.ncard : ℝ) / (Nat.choose (Fintype.card V) 2 : ℝ)

theorem linkDensity_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    linkDensity G = (G.edgeSet.ncard : ℝ) / (Nat.choose (Fintype.card V) 2 : ℝ) := by
  unfold linkDensity; rfl

theorem linkDensity_eq_card_edgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    linkDensity G = (G.edgeFinset.card : ℝ) / (Nat.choose (Fintype.card V) 2 : ℝ) := by
  rw [linkDensity_def, ← Set.fintypeCard_eq_ncard, G.card_edgeSet]

private lemma cast_choose_two_eq (n : ℕ) :
    (Nat.choose n 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  rw [Nat.choose_two_right]
  rcases n with _ | m
  · simp
  · have h2 : 2 ∣ (m + 1) * m := by
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (2 * k + 1), by ring⟩
      · exact ⟨(k + 1) * (2 * k + 1), by ring⟩
    simp only [Nat.add_sub_cancel]; rw [Nat.cast_div h2 (by norm_num)]; push_cast; ring

/-- On any connected finite graph `G` that is both vertex-transitive and edge-transitive with
uniform positive link weight `c > 0`, every vertex has `nodeCurvature = 1 / |V|` and every link
`{i, j}` has `linkCurvature = 2 * c * linkDensity G = 2 * d_i * c / (|V| - 1)`. -/
theorem linkCurvature_of_isVertexTransitive_of_isEdgeTransitive {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hvt : G.IsVertexTransitive)
    (het : G.IsEdgeTransitive) {c : ℝ} (hc : 0 < c) {i j : V} (hadj : G.Adj i j) :
    let N := weightedResistorNetwork G (fun _ ↦ c)
    nodeCurvature N i = 1 / (Fintype.card V : ℝ) ∧
      linkCurvature N i j = 2 * c * linkDensity G ∧
      linkCurvature N i j = 2 * (G.degree i : ℝ) * c / ((Fintype.card V : ℝ) - 1) := by
  dsimp only
  have hp_i := nodeCurvature_eq_inv_card_of_isVertexTransitive hconn hvt hc i
  have hp_j := nodeCurvature_eq_inv_card_of_isVertexTransitive hconn hvt hc j
  have hsup : (weightedResistorNetwork G (fun _ ↦ c)).supportGraph = G :=
    weightedResistorNetwork_supportGraph G (fun _ _ ↦ hc)
  have hadj' : (weightedResistorNetwork G (fun _ ↦ c)).supportGraph.Adj i j := by rwa [hsup]
  have hcard : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast Fintype.one_lt_card_iff.mpr ⟨i, j, hadj.ne⟩
  have hn_ne : (Fintype.card V : ℝ) ≠ 0 := by linarith
  have hn1_ne : (Fintype.card V : ℝ) - 1 ≠ 0 := by linarith
  have hm_eq :
      (linkCount (weightedResistorNetwork G (fun _ ↦ c)) : ℝ) = (G.edgeFinset.card : ℝ) := by
    rw [linkCount_def, hsup, ← Set.fintypeCard_eq_ncard, G.card_edgeSet]
  have hm_ne : (G.edgeFinset.card : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨s(i, j), G.mem_edgeFinset.mpr hadj⟩)).ne'
  have hk_dens :
      linkCurvature (weightedResistorNetwork G (fun _ ↦ c)) i j = 2 * c * linkDensity G := by
    rw [linkCurvature_eq_of_adj hadj', hp_i, hp_j,
      effectiveResistance_of_isEdgeTransitive hconn het hc hadj, hm_eq,
      linkDensity_eq_card_edgeFinset, cast_choose_two_eq]
    field_simp [hc.ne', hn_ne, hn1_ne, hm_ne]; ring
  have hreg : ∀ v : V, G.degree v = G.degree i := fun v ↦ by
    obtain ⟨σ, rfl⟩ := hvt i v; exact σ.degree_eq i
  have hhand : 2 * (G.edgeFinset.card : ℝ) = (Fintype.card V : ℝ) * (G.degree i : ℝ) := by
    have h1 := G.sum_degrees_eq_twice_card_edges
    simp only [hreg, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h1
    exact_mod_cast h1.symm
  have hk_deg : linkCurvature (weightedResistorNetwork G (fun _ ↦ c)) i j =
      2 * (G.degree i : ℝ) * c / ((Fintype.card V : ℝ) - 1) := by
    rw [hk_dens, linkDensity_eq_card_edgeFinset, cast_choose_two_eq,
      show (G.edgeFinset.card : ℝ) = (Fintype.card V : ℝ) * (G.degree i : ℝ) / 2 by linarith]
    field_simp [hn_ne, hn1_ne]
  exact ⟨hp_i, hk_dens, hk_deg⟩

end TransitiveGraphs

/-! ### 5. Cycle, Complete, Hypercube, All 5 Platonic Graphs, & Bipartite Witness (§3.1 & §4.1) -/

section SymmetricExamplesAndPlatonic

/-- For `3 ≤ n`, `SimpleGraph.cycleGraph n` is connected. -/
theorem connected_cycleGraph_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    (SimpleGraph.cycleGraph n).Connected := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn
  rw [show n = (m + 2) + 1 by omega]
  exact SimpleGraph.connected_cycleGraph_add_one

private def cycleAddAut (k : ℕ) (a : Fin (k + 2)) :
    SimpleGraph.cycleGraph (k + 2) ≃g SimpleGraph.cycleGraph (k + 2) where
  toEquiv := Equiv.addRight a
  map_rel_iff' {u v} := by
    change (SimpleGraph.cycleGraph (k + 2)).Adj (u + a) (v + a) ↔ _
    simp only [SimpleGraph.cycleGraph_adj, add_sub_add_right_eq_sub]

/-- For `3 ≤ n`, `SimpleGraph.cycleGraph n` is vertex-transitive. -/
theorem isVertexTransitive_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (SimpleGraph.cycleGraph n).IsVertexTransitive := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 3 + m = (m + 1) + 2 by omega, SimpleGraph.isVertexTransitive_iff]
  exact fun u v ↦ ⟨cycleAddAut (m + 1) (v - u), add_sub_cancel u v⟩

/-- For `3 ≤ n`, `SimpleGraph.cycleGraph n` is edge-transitive. -/
theorem isEdgeTransitive_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (SimpleGraph.cycleGraph n).IsEdgeTransitive := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 3 + m = (m + 1) + 2 by omega, SimpleGraph.isEdgeTransitive_iff]
  have hrep : ∀ u v : Fin ((m + 1) + 2), (SimpleGraph.cycleGraph ((m + 1) + 2)).Adj u v →
      ∃ σ : SimpleGraph.cycleGraph ((m + 1) + 2) ≃g SimpleGraph.cycleGraph ((m + 1) + 2),
        s(σ u, σ v) = s(0, 1) := fun u v huv ↦ by
    rcases SimpleGraph.cycleGraph_adj.mp huv with h1 | h1
    · refine ⟨cycleAddAut (m + 1) (-v), ?_⟩
      change s(u + -v, v + -v) = s(0, 1); rw [← sub_eq_add_neg, h1, add_neg_cancel, Sym2.eq_swap]
    · refine ⟨cycleAddAut (m + 1) (-u), ?_⟩
      change s(u + -u, v + -u) = s(0, 1); rw [add_neg_cancel, ← sub_eq_add_neg, h1]
  intro u₁ v₁ u₂ v₂ h₁ h₂
  obtain ⟨σ₁, hσ₁⟩ := hrep u₁ v₁ h₁; obtain ⟨σ₂, hσ₂⟩ := hrep u₂ v₂ h₂
  refine ⟨σ₁.trans σ₂.symm, ?_⟩
  change Sym2.map σ₂.symm s(σ₁ u₁, σ₁ v₁) = s(u₂, v₂); rw [hσ₁, ← hσ₂]; simp

private lemma degree_cycleGraph_of_three_le {n : ℕ} (hn : 3 ≤ n) (v : Fin n) :
    (SimpleGraph.cycleGraph n).degree v = 2 := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn
  have hn' : n = m + 3 := by omega
  subst hn'; exact SimpleGraph.cycleGraph_degree_three_le

/-- Relative resistance of every link in `SimpleGraph.cycleGraph n` (`3 ≤ n`) with uniform positive
link weight `c > 0` equals `(n - 1) / n`. -/
theorem relativeResistance_cycleGraph {n : ℕ} (hn : 3 ≤ n) {c : ℝ} (hc : 0 < c) {i j : Fin n}
    (hadj : (SimpleGraph.cycleGraph n).Adj i j) :
    relativeResistance (weightedResistorNetwork (SimpleGraph.cycleGraph n) (fun _ ↦ c)) i j =
      ((n : ℝ) - 1) / (n : ℝ) := by
  set N := weightedResistorNetwork (SimpleGraph.cycleGraph n) (fun _ ↦ c)
  rw [relativeResistance_of_isEdgeTransitive (connected_cycleGraph_of_three_le hn)
      (isEdgeTransitive_cycleGraph hn) hc hadj]
  have hsup : N.supportGraph = SimpleGraph.cycleGraph n :=
    weightedResistorNetwork_supportGraph _ (fun _ _ ↦ hc)
  have hm : linkCount N = n := by
    rw [linkCount_def, hsup, ← Set.fintypeCard_eq_ncard, (SimpleGraph.cycleGraph n).card_edgeSet]
    have h2 := (SimpleGraph.cycleGraph n).sum_degrees_eq_twice_card_edges
    simp only [degree_cycleGraph_of_three_le hn, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul] at h2
    omega
  rw [Fintype.card_fin, hm]

/-- Node resistance curvature of every vertex in `SimpleGraph.cycleGraph n` (`3 ≤ n`) with uniform
positive link weight `c > 0` equals `1 / n`. -/
theorem nodeCurvature_cycleGraph {n : ℕ} (hn : 3 ≤ n) {c : ℝ} (hc : 0 < c) (i : Fin n) :
    nodeCurvature (weightedResistorNetwork (SimpleGraph.cycleGraph n) (fun _ ↦ c)) i =
      1 / (n : ℝ) := by
  rw [nodeCurvature_eq_inv_card_of_isVertexTransitive (connected_cycleGraph_of_three_le hn)
      (isVertexTransitive_cycleGraph hn) hc i, Fintype.card_fin]

/-- Link resistance curvature of every link in `SimpleGraph.cycleGraph n` (`3 ≤ n`) with uniform
positive link weight `c > 0` equals `4 * c / (n - 1)`. -/
theorem linkCurvature_cycleGraph {n : ℕ} (hn : 3 ≤ n) {c : ℝ} (hc : 0 < c) {i j : Fin n}
    (hadj : (SimpleGraph.cycleGraph n).Adj i j) :
    linkCurvature (weightedResistorNetwork (SimpleGraph.cycleGraph n) (fun _ ↦ c)) i j =
      4 * c / ((n : ℝ) - 1) := by
  have h := (linkCurvature_of_isVertexTransitive_of_isEdgeTransitive
    (connected_cycleGraph_of_three_le hn) (isVertexTransitive_cycleGraph hn)
    (isEdgeTransitive_cycleGraph hn) hc hadj).2.2
  rw [Fintype.card_fin, degree_cycleGraph_of_three_le hn i] at h
  rw [h]; ring

/-- The complete graph `(⊤ : SimpleGraph V)` is vertex-transitive. -/
theorem isVertexTransitive_top (V : Type*) : (⊤ : SimpleGraph V).IsVertexTransitive := by
  classical
  exact SimpleGraph.isVertexTransitive_iff.mpr fun u v ↦
    ⟨{ toEquiv := Equiv.swap u v, map_rel_iff' := (Equiv.swap u v).injective.ne_iff },
      Equiv.swap_apply_left u v⟩

/-- The complete graph `(⊤ : SimpleGraph V)` is edge-transitive. -/
theorem isEdgeTransitive_top (V : Type*) : (⊤ : SimpleGraph V).IsEdgeTransitive := by
  classical
  rw [SimpleGraph.isEdgeTransitive_iff]
  intro u₁ v₁ u₂ v₂ h₁ h₂
  let σ₁ : Equiv.Perm V := Equiv.swap u₁ u₂
  let σ : Equiv.Perm V := Equiv.swap (σ₁ v₁) v₂ * σ₁
  have hσu : σ u₁ = u₂ := by
    change Equiv.swap (σ₁ v₁) v₂ (σ₁ u₁) = u₂
    have hu : σ₁ u₁ = u₂ := Equiv.swap_apply_left u₁ u₂
    rw [hu, Equiv.swap_apply_of_ne_of_ne (by rw [← hu]; exact σ₁.injective.ne h₁) h₂]
  refine ⟨{ toEquiv := σ, map_rel_iff' := σ.injective.ne_iff }, ?_⟩
  change s(σ u₁, σ v₁) = s(u₂, v₂)
  rw [hσu, show σ v₁ = v₂ from Equiv.swap_apply_left (σ₁ v₁) v₂]

/-- On `[Nonempty V]`, the complete graph `(⊤ : SimpleGraph V)` is connected. -/
theorem connected_top (V : Type*) [Nonempty V] : (⊤ : SimpleGraph V).Connected :=
  SimpleGraph.Connected.mk fun u v ↦ by
    by_cases huv : u = v <;> [subst huv; exact SimpleGraph.Adj.reachable huv]; exact .rfl

/-- Link density of `(⊤ : SimpleGraph V)` on `2 ≤ |V|` vertices equals `1`. -/
theorem linkDensity_top {V : Type*} [Fintype V] (hcard : 2 ≤ Fintype.card V) :
    linkDensity (⊤ : SimpleGraph V) = 1 := by
  classical
  rw [linkDensity_eq_card_edgeFinset, SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
  exact div_self (Nat.cast_pos.mpr (Nat.choose_pos hcard)).ne'

/-- Node resistance curvature on `(⊤ : SimpleGraph V)` (`[Nonempty V]`, `c > 0`) equals `1 / |V|`.
-/
theorem nodeCurvature_top {V : Type*} [Fintype V] [Nonempty V] {c : ℝ} (hc : 0 < c) (i : V) :
    nodeCurvature (weightedResistorNetwork (⊤ : SimpleGraph V) (fun _ ↦ c)) i =
      1 / (Fintype.card V : ℝ) :=
  nodeCurvature_eq_inv_card_of_isVertexTransitive (connected_top V) (isVertexTransitive_top V) hc i

/-- Link resistance curvature on `(⊤ : SimpleGraph V)` (`c > 0`) across any `i ≠ j` equals `2 * c`
(hence `2` at unit conductance `c = 1`). -/
theorem linkCurvature_top {V : Type*} [Fintype V] {c : ℝ} (hc : 0 < c) {i j : V} (hij : i ≠ j) :
    linkCurvature (weightedResistorNetwork (⊤ : SimpleGraph V) (fun _ ↦ c)) i j = 2 * c := by
  classical
  have : Nonempty V := ⟨i⟩
  have hcard : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨i, j, hij⟩
  have h := (linkCurvature_of_isVertexTransitive_of_isEdgeTransitive (connected_top V)
    (isVertexTransitive_top V) (isEdgeTransitive_top V) hc (hij : (⊤ : SimpleGraph V).Adj i j)).2.1
  rw [h, linkDensity_top hcard, mul_one]

private def hypercubeXorAut {d : ℕ} (mask : Fin d → Bool) :
    SimpleGraph.hypercubeGraph d ≃g SimpleGraph.hypercubeGraph d where
  toFun x i := xor (x i) (mask i)
  invFun x i := xor (x i) (mask i)
  left_inv x := by funext i; dsimp only; cases x i <;> cases mask i <;> rfl
  right_inv x := by funext i; dsimp only; cases x i <;> cases mask i <;> rfl
  map_rel_iff' {x y} := by
    simp only [Equiv.coe_fn_mk, SimpleGraph.hypercubeGraph_adj]
    have hxor : ∀ a b m : Bool, (xor a m = xor b m) ↔ a = b := by
      intro a b m; cases a <;> cases b <;> cases m <;> decide
    simp only [ne_eq, hxor]

private def hypercubePermAut {d : ℕ} (π : Equiv.Perm (Fin d)) :
    SimpleGraph.hypercubeGraph d ≃g SimpleGraph.hypercubeGraph d where
  toFun x i := x (π.symm i)
  invFun x i := x (π i)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp
  map_rel_iff' {x y} := by
    simp only [Equiv.coe_fn_mk, SimpleGraph.hypercubeGraph_adj]
    refine ⟨fun ⟨i, hne, hall⟩ ↦ ⟨π.symm i, hne, fun j hj ↦ ?_⟩,
      fun ⟨i, hne, hall⟩ ↦ ⟨π i, by simpa using hne, fun j hj ↦ hall (π.symm j) ?_⟩⟩
    · simpa using hall (π j) fun h ↦ hj (by rw [← h, π.symm_apply_apply])
    · exact fun h ↦ hj (by rw [← h, π.apply_symm_apply])

/-- Every `d`-dimensional hypercube graph `SimpleGraph.hypercubeGraph d` is vertex-transitive. -/
theorem isVertexTransitive_hypercubeGraph (d : ℕ) :
    (SimpleGraph.hypercubeGraph d).IsVertexTransitive := by
  rw [SimpleGraph.isVertexTransitive_iff]
  intro u v
  refine ⟨hypercubeXorAut (fun i ↦ xor (u i) (v i)), funext fun i ↦ ?_⟩
  change xor (u i) (xor (u i) (v i)) = v i; cases u i <;> cases v i <;> rfl

/-- Every `d`-dimensional hypercube graph `SimpleGraph.hypercubeGraph d` is edge-transitive. -/
theorem isEdgeTransitive_hypercubeGraph (d : ℕ) :
    (SimpleGraph.hypercubeGraph d).IsEdgeTransitive := by
  rw [SimpleGraph.isEdgeTransitive_iff]
  intro u₁ v₁ u₂ v₂ h₁ h₂
  have hself : ∀ b : Bool, xor b b = false := fun b ↦ by cases b <;> rfl
  have h₀₁ : (SimpleGraph.hypercubeGraph d).Adj (fun _ ↦ false) (hypercubeXorAut u₁ v₁) := by
    have h := (hypercubeXorAut u₁).map_rel_iff.mpr h₁
    rwa [show hypercubeXorAut u₁ u₁ = fun _ ↦ false from funext fun i ↦ hself (u₁ i)] at h
  have h₀₂ : (SimpleGraph.hypercubeGraph d).Adj (fun _ ↦ false) (hypercubeXorAut u₂ v₂) := by
    have h := (hypercubeXorAut u₂).map_rel_iff.mpr h₂
    rwa [show hypercubeXorAut u₂ u₂ = fun _ ↦ false from funext fun i ↦ hself (u₂ i)] at h
  obtain ⟨k₁, hk₁⟩ := SimpleGraph.hypercubeGraph_adj_iff_exists_update_not.mp h₀₁
  obtain ⟨k₂, hk₂⟩ := SimpleGraph.hypercubeGraph_adj_iff_exists_update_not.mp h₀₂
  let σ := ((hypercubeXorAut u₁).trans (hypercubePermAut (Equiv.swap k₁ k₂))).trans
    (hypercubeXorAut u₂)
  refine ⟨σ, ?_⟩
  have hσu : σ u₁ = u₂ := funext fun i ↦ by
    change xor ((fun j ↦ xor (u₁ j) (u₁ j)) ((Equiv.swap k₁ k₂).symm i)) (u₂ i) = u₂ i
    simp only [hself]; cases u₂ i <;> rfl
  have hσv : σ v₁ = v₂ := by
    have hperm : hypercubePermAut (Equiv.swap k₁ k₂) (hypercubeXorAut u₁ v₁) =
        hypercubeXorAut u₂ v₂ := by
      rw [hk₁, hk₂]; funext i
      change Function.update (fun _ : Fin d ↦ false) k₁ true ((Equiv.swap k₁ k₂).symm i) =
        Function.update (fun _ : Fin d ↦ false) k₂ true i
      rw [Equiv.symm_swap]
      by_cases hi : i = k₂
      · subst hi; simp
      · have hne : Equiv.swap k₁ k₂ i ≠ k₁ := fun h ↦
          hi (by simpa using congrArg (Equiv.swap k₁ k₂) h)
        rw [Function.update_of_ne hne, Function.update_of_ne hi]
    change hypercubeXorAut u₂ (hypercubePermAut (Equiv.swap k₁ k₂) (hypercubeXorAut u₁ v₁)) = v₂
    rw [hperm]; exact (hypercubeXorAut u₂).left_inv v₂
  change s(σ u₁, σ v₁) = s(u₂, v₂); rw [hσu, hσv]

/-- Node resistance curvature on `SimpleGraph.hypercubeGraph d` (`c > 0`) equals `1 / 2 ^ d`. -/
theorem nodeCurvature_hypercubeGraph (d : ℕ) {c : ℝ} (hc : 0 < c) (v : Fin d → Bool) :
    nodeCurvature (weightedResistorNetwork (SimpleGraph.hypercubeGraph d) (fun _ ↦ c)) v =
      1 / (2 ^ d : ℝ) := by
  rw [nodeCurvature_eq_inv_card_of_isVertexTransitive (SimpleGraph.connected_hypercubeGraph d)
      (isVertexTransitive_hypercubeGraph d) hc v]
  simp [Fintype.card_pi]

/-- Link resistance curvature across any link of `SimpleGraph.hypercubeGraph d` (`1 ≤ d`, `c > 0`)
equals `2 * d * c / (2 ^ d - 1)`. -/
theorem linkCurvature_hypercubeGraph {d : ℕ} (hd : 1 ≤ d) {c : ℝ} (hc : 0 < c)
    {u v : Fin d → Bool} (hadj : (SimpleGraph.hypercubeGraph d).Adj u v) :
    linkCurvature (weightedResistorNetwork (SimpleGraph.hypercubeGraph d) (fun _ ↦ c)) u v =
      2 * (d : ℝ) * c / ((2 ^ d : ℝ) - 1) := by
  have _ := hd
  have h := (linkCurvature_of_isVertexTransitive_of_isEdgeTransitive
    (SimpleGraph.connected_hypercubeGraph d) (isVertexTransitive_hypercubeGraph d)
    (isEdgeTransitive_hypercubeGraph d) hc hadj).2.2
  rw [SimpleGraph.degree_hypercubeGraph] at h
  simpa [Fintype.card_pi] using h

private lemma fin2_no_odd3 (a b c : Fin 2) (h1 : a ≠ b) (h2 : b ≠ c) (h3 : c ≠ a) : False := by
  have := Fin.val_ne_of_ne h1; have := Fin.val_ne_of_ne h2; have := Fin.val_ne_of_ne h3; omega

private lemma fin2_no_odd5 (x₀ x₁ x₂ x₃ x₄ : Fin 2) (h0 : x₀ ≠ x₁) (h1 : x₁ ≠ x₂)
    (h2 : x₂ ≠ x₃) (h3 : x₃ ≠ x₄) (h4 : x₄ ≠ x₀) : False := by
  have := Fin.val_ne_of_ne h0; have := Fin.val_ne_of_ne h1; have := Fin.val_ne_of_ne h2
  have := Fin.val_ne_of_ne h3; have := Fin.val_ne_of_ne h4; omega

private lemma not_isBipartite_of_triangle {V : Type*} {G : SimpleGraph V} {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) : ¬ G.IsBipartite := fun ⟨col⟩ ↦
  fin2_no_odd3 (col a) (col b) (col c) (col.valid hab) (col.valid hbc) (col.valid hca)

private lemma not_isBipartite_of_pentagon {V : Type*} {G : SimpleGraph V} {v₀ v₁ v₂ v₃ v₄ : V}
    (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃) (h34 : G.Adj v₃ v₄)
    (h40 : G.Adj v₄ v₀) : ¬ G.IsBipartite := fun ⟨col⟩ ↦
  fin2_no_odd5 (col v₀) (col v₁) (col v₂) (col v₃) (col v₄)
    (col.valid h01) (col.valid h12) (col.valid h23) (col.valid h34) (col.valid h40)

/-- `SimpleGraph.octahedronGraph` is not bipartite. -/
theorem not_isBipartite_octahedronGraph : ¬ SimpleGraph.octahedronGraph.IsBipartite :=
  not_isBipartite_of_triangle (a := (0 : Fin 6)) (b := 1) (c := 2)
    (by decide) (by decide) (by decide)

/-- `SimpleGraph.octahedronGraph` is vertex-transitive. -/
theorem isVertexTransitive_octahedronGraph : SimpleGraph.octahedronGraph.IsVertexTransitive :=
  isVertexTransitive_of_isEdgeTransitive_of_not_isBipartite
    SimpleGraph.connected_octahedronGraph (by decide) SimpleGraph.isEdgeTransitive_octahedronGraph
    not_isBipartite_octahedronGraph

/-- `SimpleGraph.dodecahedronGraph` is not bipartite. -/
theorem not_isBipartite_dodecahedronGraph : ¬ SimpleGraph.dodecahedronGraph.IsBipartite :=
  not_isBipartite_of_pentagon (v₀ := (0 : Fin 20)) (v₁ := 1) (v₂ := 2) (v₃ := 12) (v₄ := 10)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- `SimpleGraph.dodecahedronGraph` is vertex-transitive. -/
theorem isVertexTransitive_dodecahedronGraph : SimpleGraph.dodecahedronGraph.IsVertexTransitive :=
  isVertexTransitive_of_isEdgeTransitive_of_not_isBipartite
    SimpleGraph.connected_dodecahedronGraph (by decide)
    SimpleGraph.isEdgeTransitive_dodecahedronGraph not_isBipartite_dodecahedronGraph

/-- `SimpleGraph.icosahedronGraph` is not bipartite. -/
theorem not_isBipartite_icosahedronGraph : ¬ SimpleGraph.icosahedronGraph.IsBipartite :=
  not_isBipartite_of_triangle (a := (10 : Fin 12)) (b := 0) (c := 1)
    (by decide) (by decide) (by decide)

/-- `SimpleGraph.icosahedronGraph` is vertex-transitive. -/
theorem isVertexTransitive_icosahedronGraph : SimpleGraph.icosahedronGraph.IsVertexTransitive :=
  isVertexTransitive_of_isEdgeTransitive_of_not_isBipartite
    SimpleGraph.connected_icosahedronGraph (by decide)
    SimpleGraph.isEdgeTransitive_icosahedronGraph not_isBipartite_icosahedronGraph

private lemma linkDensity_of_isRegularOfDegree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) (hcard : 2 ≤ Fintype.card V) :
    linkDensity G = (d : ℝ) / ((Fintype.card V : ℝ) - 1) := by
  rw [linkDensity_eq_card_edgeFinset, cast_choose_two_eq]
  have hhand := G.sum_degrees_eq_twice_card_edges
  simp only [hreg.degree_eq, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hhand
  have hm : 2 * (G.edgeFinset.card : ℝ) = (Fintype.card V : ℝ) * (d : ℝ) := by
    exact_mod_cast hhand.symm
  have h2 : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard
  have hn_ne : (Fintype.card V : ℝ) ≠ 0 := by linarith
  have hn1_ne : (Fintype.card V : ℝ) - 1 ≠ 0 := by linarith
  rw [show (G.edgeFinset.card : ℝ) = (Fintype.card V : ℝ) * (d : ℝ) / 2 by linarith]
  field_simp [hn_ne, hn1_ne]

/-- Link density of the cube `SimpleGraph.hypercubeGraph 3` equals `3 / 7`. -/
theorem linkDensity_cube : linkDensity (SimpleGraph.hypercubeGraph 3) = 3 / 7 := by
  rw [linkDensity_of_isRegularOfDegree (SimpleGraph.isRegularOfDegree_hypercubeGraph 3)
    (by simp [Fintype.card_pi])]
  simp [Fintype.card_pi]; norm_num

/-- Link density of `SimpleGraph.octahedronGraph` equals `4 / 5`. -/
theorem linkDensity_octahedronGraph : linkDensity SimpleGraph.octahedronGraph = 4 / 5 := by
  rw [linkDensity_of_isRegularOfDegree SimpleGraph.isRegularOfDegree_octahedronGraph (by decide)]
  norm_num

/-- Link density of `SimpleGraph.dodecahedronGraph` equals `3 / 19`. -/
theorem linkDensity_dodecahedronGraph : linkDensity SimpleGraph.dodecahedronGraph = 3 / 19 := by
  rw [linkDensity_of_isRegularOfDegree SimpleGraph.isRegularOfDegree_dodecahedronGraph (by decide)]
  norm_num

/-- Link density of `SimpleGraph.icosahedronGraph` equals `5 / 11`. -/
theorem linkDensity_icosahedronGraph : linkDensity SimpleGraph.icosahedronGraph = 5 / 11 := by
  rw [linkDensity_of_isRegularOfDegree SimpleGraph.isRegularOfDegree_icosahedronGraph (by decide)]
  norm_num

/-- For uniform positive link weight `c > 0`, all five Platonic graphs (`⊤ : SimpleGraph (Fin 4)`,
`hypercubeGraph 3`, `octahedronGraph`, `dodecahedronGraph`, and `icosahedronGraph`) have strictly
positive constant node curvature `1 / n` and strictly positive constant link curvature
`2 * c * linkDensity G` (`2 c`, `(6 / 7) c`, `(8 / 5) c`, `(6 / 19) c`, and `(10 / 11) c`). -/
theorem platonic_graphs_positive_constant_curvature {c : ℝ} (hc : 0 < c) :
    let N_tet := weightedResistorNetwork (⊤ : SimpleGraph (Fin 4)) (fun _ ↦ c)
    let N_cub := weightedResistorNetwork (SimpleGraph.hypercubeGraph 3) (fun _ ↦ c)
    let N_oct := weightedResistorNetwork SimpleGraph.octahedronGraph (fun _ ↦ c)
    let N_dod := weightedResistorNetwork SimpleGraph.dodecahedronGraph (fun _ ↦ c)
    let N_ico := weightedResistorNetwork SimpleGraph.icosahedronGraph (fun _ ↦ c)
    ((∀ i : Fin 4, nodeCurvature N_tet i = 1 / 4 ∧ 0 < nodeCurvature N_tet i) ∧
      ∀ i j : Fin 4, (⊤ : SimpleGraph (Fin 4)).Adj i j →
        linkCurvature N_tet i j = 2 * c * linkDensity (⊤ : SimpleGraph (Fin 4)) ∧
        linkCurvature N_tet i j = 2 * c ∧ 0 < linkCurvature N_tet i j) ∧
    ((∀ v : Fin 3 → Bool, nodeCurvature N_cub v = 1 / 8 ∧ 0 < nodeCurvature N_cub v) ∧
      ∀ u v : Fin 3 → Bool, (SimpleGraph.hypercubeGraph 3).Adj u v →
        linkCurvature N_cub u v = 2 * c * linkDensity (SimpleGraph.hypercubeGraph 3) ∧
        linkCurvature N_cub u v = (6 / 7 : ℝ) * c ∧ 0 < linkCurvature N_cub u v) ∧
    ((∀ i : Fin 6, nodeCurvature N_oct i = 1 / 6 ∧ 0 < nodeCurvature N_oct i) ∧
      ∀ i j : Fin 6, SimpleGraph.octahedronGraph.Adj i j →
        linkCurvature N_oct i j = 2 * c * linkDensity SimpleGraph.octahedronGraph ∧
        linkCurvature N_oct i j = (8 / 5 : ℝ) * c ∧ 0 < linkCurvature N_oct i j) ∧
    ((∀ i : Fin 20, nodeCurvature N_dod i = 1 / 20 ∧ 0 < nodeCurvature N_dod i) ∧
      ∀ i j : Fin 20, SimpleGraph.dodecahedronGraph.Adj i j →
        linkCurvature N_dod i j = 2 * c * linkDensity SimpleGraph.dodecahedronGraph ∧
        linkCurvature N_dod i j = (6 / 19 : ℝ) * c ∧ 0 < linkCurvature N_dod i j) ∧
    ((∀ i : Fin 12, nodeCurvature N_ico i = 1 / 12 ∧ 0 < nodeCurvature N_ico i) ∧
      ∀ i j : Fin 12, SimpleGraph.icosahedronGraph.Adj i j →
        linkCurvature N_ico i j = 2 * c * linkDensity SimpleGraph.icosahedronGraph ∧
        linkCurvature N_ico i j = (10 / 11 : ℝ) * c ∧ 0 < linkCurvature N_ico i j) := by
  dsimp only
  refine ⟨⟨fun i ↦ ?_, fun i j hadj ↦ ?_⟩, ⟨fun v ↦ ?_, fun u v hadj ↦ ?_⟩,
    ⟨fun i ↦ ?_, fun i j hadj ↦ ?_⟩, ⟨fun i ↦ ?_, fun i j hadj ↦ ?_⟩,
    ⟨fun i ↦ ?_, fun i j hadj ↦ ?_⟩⟩
  · have hp : nodeCurvature (weightedResistorNetwork (⊤ : SimpleGraph (Fin 4)) (fun _ ↦ c)) i =
        1 / 4 := by rw [nodeCurvature_top hc i]; norm_num
    exact ⟨hp, by linarith⟩
  · have hk := linkCurvature_top hc hadj
    exact ⟨by rw [hk, linkDensity_top (by decide), mul_one], hk, by linarith⟩
  · have hp : nodeCurvature (weightedResistorNetwork (SimpleGraph.hypercubeGraph 3) (fun _ ↦ c))
        v = 1 / 8 := by rw [nodeCurvature_hypercubeGraph 3 hc v]; norm_num
    exact ⟨hp, by linarith⟩
  · have h := linkCurvature_of_isVertexTransitive_of_isEdgeTransitive
      (SimpleGraph.connected_hypercubeGraph 3) (isVertexTransitive_hypercubeGraph 3)
      (isEdgeTransitive_hypercubeGraph 3) hc hadj
    dsimp only at h
    have hk : linkCurvature (weightedResistorNetwork (SimpleGraph.hypercubeGraph 3) (fun _ ↦ c))
        u v = (6 / 7 : ℝ) * c := by rw [h.2.1, linkDensity_cube]; ring
    exact ⟨h.2.1, hk, by linarith⟩
  · have hp : nodeCurvature (weightedResistorNetwork SimpleGraph.octahedronGraph (fun _ ↦ c)) i =
        1 / 6 := by
      rw [nodeCurvature_eq_inv_card_of_isVertexTransitive SimpleGraph.connected_octahedronGraph
        isVertexTransitive_octahedronGraph hc i]; norm_num
    exact ⟨hp, by linarith⟩
  · have h := linkCurvature_of_isVertexTransitive_of_isEdgeTransitive
      SimpleGraph.connected_octahedronGraph isVertexTransitive_octahedronGraph
      SimpleGraph.isEdgeTransitive_octahedronGraph hc hadj
    dsimp only at h
    have hk : linkCurvature (weightedResistorNetwork SimpleGraph.octahedronGraph (fun _ ↦ c))
        i j = (8 / 5 : ℝ) * c := by rw [h.2.1, linkDensity_octahedronGraph]; ring
    exact ⟨h.2.1, hk, by linarith⟩
  · have hp : nodeCurvature (weightedResistorNetwork SimpleGraph.dodecahedronGraph (fun _ ↦ c)) i =
        1 / 20 := by
      rw [nodeCurvature_eq_inv_card_of_isVertexTransitive SimpleGraph.connected_dodecahedronGraph
        isVertexTransitive_dodecahedronGraph hc i]; norm_num
    exact ⟨hp, by linarith⟩
  · have h := linkCurvature_of_isVertexTransitive_of_isEdgeTransitive
      SimpleGraph.connected_dodecahedronGraph isVertexTransitive_dodecahedronGraph
      SimpleGraph.isEdgeTransitive_dodecahedronGraph hc hadj
    dsimp only at h
    have hk : linkCurvature (weightedResistorNetwork SimpleGraph.dodecahedronGraph (fun _ ↦ c))
        i j = (6 / 19 : ℝ) * c := by rw [h.2.1, linkDensity_dodecahedronGraph]; ring
    exact ⟨h.2.1, hk, by linarith⟩
  · have hp : nodeCurvature (weightedResistorNetwork SimpleGraph.icosahedronGraph (fun _ ↦ c)) i =
        1 / 12 := by
      rw [nodeCurvature_eq_inv_card_of_isVertexTransitive SimpleGraph.connected_icosahedronGraph
        isVertexTransitive_icosahedronGraph hc i]; norm_num
    exact ⟨hp, by linarith⟩
  · have h := linkCurvature_of_isVertexTransitive_of_isEdgeTransitive
      SimpleGraph.connected_icosahedronGraph isVertexTransitive_icosahedronGraph
      SimpleGraph.isEdgeTransitive_icosahedronGraph hc hadj
    dsimp only at h
    have hk : linkCurvature (weightedResistorNetwork SimpleGraph.icosahedronGraph (fun _ ↦ c))
        i j = (10 / 11 : ℝ) * c := by rw [h.2.1, linkDensity_icosahedronGraph]; ring
    exact ⟨h.2.1, hk, by linarith⟩

/-- Every complete bipartite graph `completeBipartiteGraph W₁ W₂` is edge-transitive. -/
theorem isEdgeTransitive_completeBipartiteGraph (W₁ W₂ : Type*) :
    (completeBipartiteGraph W₁ W₂).IsEdgeTransitive := by
  classical
  rw [SimpleGraph.isEdgeTransitive_iff]
  have hnorm : ∀ u v : W₁ ⊕ W₂, (completeBipartiteGraph W₁ W₂).Adj u v →
      ∃ (a : W₁) (b : W₂), s(u, v) = s(.inl a, .inr b) := by
    rintro (a | b) (a' | b') hadj
    · simp at hadj
    · exact ⟨a, b', rfl⟩
    · exact ⟨a', b, Sym2.eq_swap⟩
    · simp at hadj
  intro u₁ v₁ u₂ v₂ h₁ h₂
  obtain ⟨a₁, b₁, hs₁⟩ := hnorm u₁ v₁ h₁; obtain ⟨a₂, b₂, hs₂⟩ := hnorm u₂ v₂ h₂
  let σ := SimpleGraph.completeBipartiteGraphCongr (Equiv.swap a₁ a₂) (Equiv.swap b₁ b₂)
  refine ⟨σ, ?_⟩
  change Sym2.map σ s(u₁, v₁) = s(u₂, v₂); rw [hs₁, hs₂]
  change s(σ (.inl a₁), σ (.inr b₁)) = s(.inl a₂, .inr b₂); simp [σ]

/-- `completeBipartiteGraph (Fin 2) (Fin 3)` (`K_{2, 3}`) is connected, bipartite, and
edge-transitive, is not vertex-transitive, and for uniform positive link weight `c > 0` has two
distinct node curvatures (`0` on `Fin 2` and `1 / 3` on `Fin 3`) while every link has constant link
curvature equal to `c`. -/
theorem completeBipartiteGraph_two_three_curvature {c : ℝ} (hc : 0 < c) :
    let G := completeBipartiteGraph (Fin 2) (Fin 3)
    let N := weightedResistorNetwork G (fun _ ↦ c)
    G.Connected ∧ G.IsBipartite ∧ G.IsEdgeTransitive ∧ ¬ G.IsVertexTransitive ∧
      (∀ a : Fin 2, nodeCurvature N (.inl a) = 0) ∧
      (∀ b : Fin 3, nodeCurvature N (.inr b) = 1 / 3) ∧
      (∀ u v : Fin 2 ⊕ Fin 3, G.Adj u v → linkCurvature N u v = c) := by
  classical
  dsimp only
  set G := completeBipartiteGraph (Fin 2) (Fin 3)
  set N := weightedResistorNetwork G (fun _ ↦ c)
  have hconn : G.Connected := SimpleGraph.Connected.mk fun u v ↦ by
    have hr : ∀ x : Fin 2 ⊕ Fin 3, G.Reachable x (.inl 0) := by
      rintro (a | b)
      · exact (show G.Adj (.inl a) (.inr 0) by simp [G]).reachable.trans
          (show G.Adj (.inr 0) (.inl 0) by simp [G]).reachable
      · exact (show G.Adj (.inr b) (.inl 0) by simp [G]).reachable
    exact (hr u).trans (hr v).symm
  have hbip : G.IsBipartite := SimpleGraph.IsBipartite.completeBipartiteGraph (Fin 2) (Fin 3)
  have het : G.IsEdgeTransitive := isEdgeTransitive_completeBipartiteGraph (Fin 2) (Fin 3)
  have hdeg_l : ∀ a : Fin 2, G.degree (.inl a) = 3 := fun a ↦ by
    rw [← G.card_neighborFinset_eq_degree]
    have hnb : G.neighborFinset (.inl a) = Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext (x | y) <;> simp [G]
    rw [hnb, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hdeg_r : ∀ b : Fin 3, G.degree (.inr b) = 2 := fun b ↦ by
    rw [← G.card_neighborFinset_eq_degree]
    have hnb : G.neighborFinset (.inr b) = Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
      ext (x | y) <;> simp [G]
    rw [hnb, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hnvt : ¬ G.IsVertexTransitive := fun hvt ↦ by
    obtain ⟨σ, hσ⟩ := hvt (.inl 0) (.inr 0)
    have hnc : (G.neighborSet (σ (.inl 0))).ncard = (G.neighborSet (.inl 0)).ncard := by
      rw [G.ncard_neighborSet, G.ncard_neighborSet]; exact σ.degree_eq (.inl 0)
    rw [hσ, G.ncard_neighborSet, G.ncard_neighborSet, hdeg_l 0, hdeg_r 0] at hnc
    omega
  have hsup : N.supportGraph = G := weightedResistorNetwork_supportGraph G (fun _ _ ↦ hc)
  have hm : linkCount N = 6 := by
    rw [linkCount_eq_card_edgeFinset N, hsup]
    have h2 := G.sum_degrees_eq_twice_card_edges
    rw [Fintype.sum_sum_type] at h2
    simp only [hdeg_l, hdeg_r, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at h2
    omega
  have hcard : Fintype.card (Fin 2 ⊕ Fin 3) = 5 := by simp
  have hp_l : ∀ a : Fin 2, nodeCurvature N (.inl a) = 0 := fun a ↦ by
    rw [nodeCurvature_of_isEdgeTransitive hconn het hc (.inl a), hdeg_l a, hm, hcard]; norm_num
  have hp_r : ∀ b : Fin 3, nodeCurvature N (.inr b) = 1 / 3 := fun b ↦ by
    rw [nodeCurvature_of_isEdgeTransitive hconn het hc (.inr b), hdeg_r b, hm, hcard]; norm_num
  have hk : ∀ u v : Fin 2 ⊕ Fin 3, G.Adj u v → linkCurvature N u v = c := fun u v hadj ↦ by
    have hdeg_sum : (G.degree u : ℝ) + (G.degree v : ℝ) = 5 := by
      rcases u with a | b <;> rcases v with a' | b'
      · simp [G] at hadj
      · rw [hdeg_l a, hdeg_r b']; norm_num
      · rw [hdeg_r b, hdeg_l a']; norm_num
      · simp [G] at hadj
    rw [linkCurvature_of_isEdgeTransitive hconn het hc hadj, hm, hcard, hdeg_sum]; ring
  exact ⟨hconn, hbip, het, hnvt, hp_l, hp_r, hk⟩

end SymmetricExamplesAndPlatonic

attribute [nolint defsWithUnderscore] linkDensity

end Papers.arxiv_2201_06385

end
