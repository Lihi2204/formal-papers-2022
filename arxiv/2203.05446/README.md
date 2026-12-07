# Algorithms for the Maximum Eulerian Cycle Decomposition Problem (`arXiv:2203.05446`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, exact integer linear programming
and column-generation formulations, pricing and heuristic algorithms, instance-generation
procedures, and worked examples from:

> Pedro O. Pinheiro, Alexsandro Oliveira Alexandrino, Andre R. Oliveira, Cid C. de Souza, and
> Zanoni Dias, *Algorithms for the Maximum Eulerian Cycle Decomposition Problem*,
> `arXiv:2203.05446` (SBPO 2021).

All theorems are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`s, zero custom axioms, and zero megatheorem dependencies.

## Scope

This formalization covers all mathematical definitions, formulations, algorithms, complexity and
correctness properties, and worked examples in Sections 2–5 (`main.tex`,
lines 284–558). The experimental runtime and solution-quality benchmarks reported in Section 5.1
(`main.tex:549-805`, Tables 1–3 and Figure 2) are empirical computational measurements of solver
implementations rather than mathematical theorems and are therefore outside formalization scope.

## Modules

- [`Papers/arxiv_2203_05446.lean`](Papers/arxiv_2203_05446/): Top-level re-export module for
  `Papers.arxiv_2203_05446`.
- [`Papers/arxiv_2203_05446/Defs.lean`](Papers/arxiv_2203_05446/Defs.lean): Section 2 (`main.tex:284-414`) — Eulerian
  circuits (`HasEulerianCircuit`), simple cycles (`CycleOf`), cycle packings and decompositions
  (`IsCyclePacking`, `IsCycleDecomposition`), `maxECD`, Veblen's decomposition theorem, Euler's
  characterization, and the `\lfloor |E| / 3 \rfloor` upper bound.
- [`Papers/arxiv_2203_05446/ILPModel.lean`](Papers/arxiv_2203_05446/ILPModel.lean): Section 3 (`main.tex:415-488`) —
  primal ILP (1)–(3) and LP relaxation, equivalence between optimal ILP packings and maximum cycle
  decompositions, dual LP (4)–(6), weak and strong LP duality, column-generation optimality,
  Algorithm 1 (`MINIMUM-CYCLE`), and branch-and-bound forbidden-cycle pricing via altered copies
  `G_{z_1, ..., z_k}`.
- [`Papers/arxiv_2203_05446/Heuristics.lean`](Papers/arxiv_2203_05446/Heuristics.lean): Section 2 fundamental cycles and
  Section 4 (`main.tex:410-413, 490-519, 558`) — BFS trees, fundamental cycles, triangle-detection
  property, BFS minimum-cycle optimality through a root, Algorithm 2 (`GREEDY`) with correctness
  and `O(|E|²)` BFS-edge work bound, and `ILP-Heuristic` with `GREEDY` post-processing.
- [`Papers/arxiv_2203_05446/InstanceGen.lean`](Papers/arxiv_2203_05446/InstanceGen.lean): Section 5 (`main.tex:526-545`) —
  Algorithm 3 (`randomEvenDegreeSeq`) for random even degree sequences summing to `2m` and the
  connectedness-restoring 2-switch procedure (`twoSwitch`, `connectEvenGraph`).
- [`Papers/arxiv_2203_05446/Examples.lean`](Papers/arxiv_2203_05446/Examples.lean): Worked examples and non-degenerate
  joint witnesses — Figure 1 (`\label{fig:example}`, `main.tex:299-408`, proving `maxECD = 4`),
  concrete Algorithm 1 and forbidden-cycle pricing witnesses on Figure 1, an octahedron
  `K_{2,2,2}` witness demonstrating that the restricted ILP optimum in `ILP-Heuristic` need not
  cover all edges (`main.tex:518`) while post-processing strictly improves it to `maxECD = 4`, and
  concrete witnesses for Algorithm 3 and 2-switch connectedness restoration.

## Upstream Libraries Reused

- **`Mathlib`**: `SimpleGraph`, `SimpleGraph.Walk`, `SimpleGraph.Walk.IsCycle`,
  `SimpleGraph.Walk.IsEulerian`, `SimpleGraph.Connected`, `SimpleGraph.ConnectedComponent`,
  `SimpleGraph.degree`, `SimpleGraph.edgeFinset`, `Sym2`, `WithTop ℝ`, `Finset`, `Fintype`.
- **`TauCeti`**: `TauCeti.Combinatorics.SimpleGraph.Acyclic`
  (`SimpleGraph.isAcyclic_of_forall_adj_le_eq`, `SimpleGraph.IsAcyclic.exists_degree_le_one`).
- **`CslibFrontier`**: `CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming`
  (`Matrix.dotProduct_le_dotProduct_of_nonneg_of_mulVec_le`,
  `Matrix.exists_isGreatest_isLeast_dotProduct_of_nonneg`) for LP weak and strong duality.
- **`PaperLib`**: `PaperLib.Combinatorics.StructuralDecomposition.ProductStructure.BFSTree`
  (`SimpleGraph.IsBFSTree`) and `PaperLib.Combinatorics.SimpleGraph.RootedTree`
  (`SimpleGraph.IsTree.uniquePath`, `SimpleGraph.IsTree.IsChild`, `SimpleGraph.IsTree.sector`,
  `SimpleGraph.IsTree.disjoint_sector_of_isChild_ne`).

## Source-to-Lean Mapping

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2203_05446` |
| :--- | :--- |
| §2 Eulerian graph & circuit (`main.tex:286-290`) | `HasEulerianCircuit`, `hasEulerianCircuit_iff_isEulerian`, `HasEulerianCircuit.even_degree`, `hasEulerianCircuit_of_connected_even_degree` |
| §2 Simple cycles & decompositions (`main.tex:291-297`) | `IsCycleEdgeSet`, `CycleOf`, `IsCyclePacking`, `IsCycleDecomposition`, `maxECD`, `exists_cycleDecomposition_of_eulerian`, `exists_maxCycleDecomposition_of_eulerian`, `maxECD_le_card_edgeFinset_div_three` |
| Figure 1 (`\label{fig:example}`, `main.tex:299-408`) | `fig1Graph`, `fig1Graph_hasEulerianCircuit`, `fig1DecompTwo`, `fig1DecompTwo_isCycleDecomposition`, `fig1DecompFour`, `fig1DecompFour_isCycleDecomposition`, `fig1Graph_maxECD` |
| §2 Fundamental cycles of BFS tree (`main.tex:410-413`) | `exists_isBFSTree_of_connected`, `fundamentalCycleWalk`, `fundamentalCycleOf`, `IsFundamentalCycle` |
| §3 Primal ILP (1)–(3) (`\label{pli-obj}`–`\label{pli-int}`, `main.tex:418-433`) | `cycleIncidenceMatrix`, `ilpObj`, `IsLPFeasible`, `IsILPFeasible`, `IsILPOptimal`, `isILPFeasible_packingIndicator_iff`, `isCycleDecomposition_of_isILPOptimal`, `exists_isILPOptimal_eq_maxECD` |
| §3 Dual LP (4)–(6) & column generation (`\label{pli-dual-obj}`–`\label{pli-dual-no-negative}`, `main.tex:441-461`) | `dualObj`, `IsDualFeasible`, `lp_weak_duality`, `lp_strong_duality`, `dualEdgeWeight`, `cycleWeight`, `minCycleWeight`, `dual_violated_iff_minCycleWeight_lt_one`, `columnGeneration_optimal_of_one_le_minCycleWeight` |
| §3 Algorithm 1 `MINIMUM-CYCLE` (`\label{alg:minimum_cycle}`, `main.tex:463, 467-487`) | `walkWeight`, `distDP`, `edgeMinCycleWeight`, `minimumCycleWeightAlg`, `edgeMinCycleWeight_eq_inf_containing`, `minimumCycleWeightAlg_eq_minCycleWeight`, `minimumCycleAlg_exists_witness`, `fig1Graph_minimumCycleWeightAlg_unit` |
| §3 Forbidden-cycle pricing copies `G_{z_1,...,z_k}` (`main.tex:465`) | `ForbiddenChoice`, `forbiddenCopyWeight`, `forbiddenPricing_eq_minCycleWeight_sdiff`, `forbiddenPricing_exists_witness`, `fig1Graph_forbiddenPricing_triangles` |
| §4 BFS shortest cycle through root & triangles (`main.tex:494, 507, 558`) | `CycleThrough`, `triangle_isFundamentalCycle_of_isBFSTree`, `bfs_min_fundamentalCycle_eq_minCycle_through_root`, `exists_bfs_min_cycle_of_even_degree_pos` |
| §4 Algorithm 2 `GREEDY` (`\label{alg:greedy}`, `main.tex:498-512`) | `GreedySelector`, `canonicalGreedySelector`, `bfsComponentWork`, `greedyRun`, `greedyDecomp`, `greedyWork`, `greedyRun_spec`, `greedyDecomp_isCycleDecomposition_of_eulerian`, `fig1Graph_greedy_witness` |
| §4 `ILP-Heuristic` & post-processing (`main.tex:514-518`) | `IsRestrictedILPFeasible`, `IsRestrictedILPOptimal`, `exists_isRestrictedILPOptimal`, `restrictedILPOptimal_ge_best`, `ilpHeuristicPostProcess`, `ilpHeuristicPostProcess_spec`, `card_lt_ilpHeuristicPostProcess_of_not_decomp`, `ilpHeuristicPostProcess_ge_best`, `octahedron_restrictedILP_noncovering_witness` |
| §5 Algorithm 3 random even degree sequence (`\label{alg:random_sequence}`, `main.tex:526-542`) | `randomEvenDegreeSeq`, `randomEvenDegreeSeq_even`, `two_le_randomEvenDegreeSeq`, `exists_pos_two_mul_randomEvenDegreeSeq`, `sum_randomEvenDegreeSeq`, `fig1_randomEvenDegreeSeq_witness` |
| §5 Connectedness-restoring 2-switch (`main.tex:544`) | `twoSwitch`, `twoSwitch_degree_eq`, `twoSwitch_card_edgeFinset_eq`, `twoSwitch_reachable_iff`, `twoSwitch_natCard_connectedComponent_add_one`, `TwoSwitchSelector`, `canonicalTwoSwitchSelector`, `connectEvenGraph`, `connectEvenGraph_spec`, `twoTriangles_twoSwitch_connected_witness`, `twoTriangles_connectEvenGraph_witness` |

## Source & Attribution

- **Title**: *Algorithms for the Maximum Eulerian Cycle Decomposition Problem*
- **Author(s)**: Pedro O. Pinheiro, Alexsandro Oliveira Alexandrino, Andre R. Oliveira, Cid C. de Souza, Zanoni Dias
- **Copyright**: Copyright © 2022 Pedro O. Pinheiro, Alexsandro Oliveira Alexandrino, Andre R. Oliveira, Cid C. de Souza, Zanoni Dias (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.05446 (`arXiv:2203.05446v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
