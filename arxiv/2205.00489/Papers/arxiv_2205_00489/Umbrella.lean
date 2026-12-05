module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dominique Désérable, "Arrowhead and Diamond Diameters", arXiv:2205.00489 (v1),
https://arxiv.org/abs/2205.00489. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2205_00489.AntipodalCycles
public import Papers.arxiv_2205_00489.Antipodals
public import Papers.arxiv_2205_00489.Defs
public import Papers.arxiv_2205_00489.NonOriented
public import Papers.arxiv_2205_00489.Oriented
public import Papers.arxiv_2205_00489.OrientedDiamond
public import Papers.arxiv_2205_00489.Structure

/-!
# Arrowhead and Diamond Diameters (`arXiv:2205.00489v1`)

Complete, `sorry`-free Lean 4 formalization of Dominique Désérable,
*Arrowhead and Diamond Diameters* (`arXiv:2205.00489v1`,
`ADD_arXiv.tex`), proved entirely under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

All graphs and digraphs are realized on genuine canonical `Mathlib`, `TauCeti`, and `PaperLib`
carriers (`SimpleGraph.addCayley`, `SimpleGraph.diam`, `SimpleGraph.IsVertexTransitive`, `Digraph`,
`Digraph.cayley`, `Digraph.dist`, `Digraph.distLayer`, `Digraph.diam`, `ZMod.mulCastHom`) over the
finite abelian group $G_n = \mathbb{Z}_{2^n} \times \mathbb{Z}_{2^n}$. All paper declarations live
strictly inside `namespace Papers.arxiv_2205_00489`.

## Main declarations

- **Core Cayley definitions (`Defs`)**:
  - `Vertex`, `s1`, `s2`, `s3`, `t1`, `t2`, `t3`,
    `arrowheadGenPos`, `arrowheadGenNeg`, `arrowheadGen`, `diamondGenPos`, `diamondGenNeg`,
    `diamondGen`, `arrowheadDigraph`, `diamondDigraph`, `arrowheadGraph`, `diamondGraph`,
    `torusGraph`, `dilationHom`, `dilationSubgroup`, `dilationArrowheadGenPos`,
    `dilationDiamondGenPos`, `dilationArrowheadGen`, `dilationArrowheadDigraph`,
    `dilationDiamondDigraph`, `dilationTorusGraph`, `torusAntipodals`, `arrowheadAntipodals`,
    `diamondAntipodals`.
- **Symmetries, degrees, and recursive dilation embeddings (`Structure`)**:
  - `card_vertex`, `sqrt_card_vertex`, `vertex_eq_smul_s2_add_smul_s3`,
    `diamondGen_eq_arrowheadGen`, `diamondGraph_eq_arrowheadGraph`, `diamondGraphIsoArrowheadGraph`,
    `isVertexTransitive_arrowheadDigraph`, `isVertexTransitive_diamondDigraph`,
    `isVertexTransitive_torusGraph`, `outDegree_arrowheadDigraph`, `inDegree_arrowheadDigraph`,
    `outDegree_diamondDigraph`, `inDegree_diamondDigraph`, `arcCount_arrowheadDigraph`,
    `arcCount_diamondDigraph`, `degree_torusGraph`, `card_edgeFinset_torusGraph`,
    `dilationSubgroup_zero`, `dilationSubgroup_self`, `image_dilationHom_arrowheadGenPos`,
    `image_dilationHom_diamondGenPos`, `image_dilationHom_arrowheadGen`,
    `dilationArrowheadDigraphIso`, `dilationDiamondDigraphIso`, `dilationTorusGraphIso`,
    `closure_dilationArrowheadGenPos`, `closure_nsmul_arrowheadGenPos`,
    `closure_nsmul_diamondGenPos`, `closure_nsmul_arrowheadGen`.
- **Non-oriented distance and diameter of $\mathcal{T}_n$ (`NonOriented`)**:
  - `torusGraph_connected`, `dist_torusGraph_eq_formula`, `dist_torusGraph_of_le`,
    `diam_torusGraph_eq_seq`, `diam_torusGraph_zero`, `diam_torusGraph_odd`,
    `diam_torusGraph_even`, `diam_torusGraph_add_pred`, `diam_torusGraph_sub_two`,
    `three_mul_diam_torusGraph_odd`, `three_mul_diam_torusGraph_even`, `diam_torusGraph_real_odd`,
    `diam_torusGraph_real_even`.
- **Antipodal $3$-cycles and coordinates in $\mathcal{T}_n$ (`AntipodalCycles`)**:
  - `omegaTriple`, `omegaA`, `omegaB`, `omegaC`, `omegaSet`, `omegaSet1`, `omegaSet2`,
    `omegaBarA`, `omegaBarB`, `omegaBarC`, `omegaBarSet`, `omegaBarSet1`, `omegaBarSet2`,
    `omegaTriple_succ_odd`, `omegaTriple_succ_even`, `omegaSet_zero`, `omegaSet_one`,
    `omegaSet2_eq_dilation_omegaSet1`, `omega_isThreeCycle`, `omegaA_eq_odd`, `omegaB_eq_odd`,
    `omegaC_eq_odd`, `omegaA_eq_even`, `omegaB_eq_even`, `omegaC_eq_even`, `omegaBarB_eq_odd`,
    `omegaBarC_eq_even`, `omegaBarA_eq_swap`, `omegaBarB_eq_swap`, `omegaBarC_eq_swap`,
    `omegaBarSet_eq_swap_image`, `omegaBarSet_eq_neg_image`, `omegaSet_fst_lt_snd`,
    `omegaBarSet_one_eq`, `ncard_omegaSet`, `ncard_omegaBarSet`, `disjoint_omegaSet_omegaBarSet`,
    `ncard_omegaSet_union_omegaBarSet`.
- **Antipodal classification and enumeration in $\mathcal{T}_n$ (`Antipodals`)**:
  - `omegaBarSet1_two_eq`, `torusAntipodals_eq_odd`, `torusAntipodals_eq_even`,
    `omegaSet_subset_torusAntipodals`, `omegaSet1_subset_torusAntipodals_of_even`,
    `disjoint_omegaSet_omegaSet1`, `ncard_omegaSet1`, `ncard_omegaBarSet1`,
    `ncard_torusAntipodals_zero`, `ncard_torusAntipodals_one`, `ncard_torusAntipodals_two`,
    `ncard_torusAntipodals_odd_of_gt_two`, `ncard_torusAntipodals_even_of_gt_two`.
- **Oriented diameter and antipodals of $\overrightarrow{\mathcal{AT}}_n$ (`Oriented`)**:
  - `isStronglyConnected_arrowheadDigraph`, `dist_arrowheadDigraph_eq_formula`,
    `dist_arrowheadDigraph_of_le`, `diam_arrowheadDigraph_zero`, `diam_arrowheadDigraph_succ`,
    `diam_arrowheadDigraph`, `diam_arrowheadDigraph_real`, `arrowheadAntipodals_eq`,
    `omegaSet_subset_arrowheadAntipodals`, `ncard_arrowheadAntipodals_zero`,
    `ncard_arrowheadAntipodals_one`, `ncard_arrowheadAntipodals_of_gt_one`.
- **Oriented diameter and antipodals of $\overrightarrow{\mathcal{DT}}_n$ (`OrientedDiamond`)**:
  - `isStronglyConnected_diamondDigraph`, `dist_diamondDigraph`, `ncard_diamondDistLayer`,
    `ncard_diamondDistLayer_set`, `diam_diamondDigraph`, `diam_diamondDigraph_real`,
    `ncard_diamondAntipodals_zero`, `ncard_diamondAntipodals`, `ncard_diamondAntipodals_pow`,
    `ncard_diamondAntipodals_real`.

## Source correspondence

- `ADD_arXiv.tex` (`arXiv:2205.00489v1`):
  - Section 2: `Defs`, `Structure`.
  - Section 3.1: `NonOriented`.
  - Section 3.2: `AntipodalCycles`, `Antipodals`.
  - Section 4.1: `Oriented`.
  - Section 4.2: `OrientedDiamond`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_00489

/-- Non-degenerate intended-domain verification on levels $n = 2$ (even, $N = 16$) and
$n = 3$ (odd, $N = 64$): connectivity, strong connectivity, vertex-transitivity, exact diameters,
and exact antipodal cardinalities for $\mathcal{T}_n$, $\overrightarrow{\mathcal{AT}}_n$, and
$\overrightarrow{\mathcal{DT}}_n$. -/
theorem nonDegenerate_torus_arrowhead_diamond_witness :
    (torusGraph 2).Connected ∧ (torusGraph 2).IsVertexTransitive ∧
    (torusGraph 2).diam = 2 ∧ (torusAntipodals 2).ncard = 9 ∧
    (torusGraph 3).Connected ∧ (torusGraph 3).diam = 5 ∧ (torusAntipodals 3).ncard = 6 ∧
    (arrowheadDigraph 2).IsStronglyConnected ∧ (arrowheadDigraph 2).diam = 3 ∧
    (arrowheadAntipodals 2).ncard = 6 ∧ (arrowheadDigraph 3).diam = 7 ∧
    (arrowheadAntipodals 3).ncard = 6 ∧
    (diamondDigraph 2).IsStronglyConnected ∧ (diamondDigraph 2).diam = 3 ∧
    (diamondAntipodals 2).ncard = 7 ∧ (diamondDigraph 3).diam = 7 ∧
    (diamondAntipodals 3).ncard = 15 := by
  have hT1 : (torusGraph 1).diam = 1 := by
    rw [diam_torusGraph_odd (by decide), Nat.sub_self, diam_torusGraph_zero]
  have hT2 : (torusGraph 2).diam = 2 := by
    rw [diam_torusGraph_even (by decide) (by decide), show 2 - 1 = 1 from rfl, hT1]
  have hT3 : (torusGraph 3).diam = 5 := by
    rw [diam_torusGraph_odd (by decide), show 3 - 1 = 2 from rfl, hT2]
  refine ⟨torusGraph_connected 2, isVertexTransitive_torusGraph 2, hT2, ncard_torusAntipodals_two,
    torusGraph_connected 3, hT3, ncard_torusAntipodals_odd_of_gt_two (by decide) (by decide),
    isStronglyConnected_arrowheadDigraph 2, ?_, ncard_arrowheadAntipodals_of_gt_one (by decide),
    ?_, ncard_arrowheadAntipodals_of_gt_one (by decide),
    isStronglyConnected_diamondDigraph 2, ?_, ?_, ?_, ?_⟩ <;>
    simp [diam_arrowheadDigraph, diam_diamondDigraph, ncard_diamondAntipodals]

end Papers.arxiv_2205_00489
