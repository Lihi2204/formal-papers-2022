# Cores of Games via Total Dual Integrality, with Applications to Perfect Graphs and Polymatroids

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This package formalizes Vijay V. Vazirani, *Cores of Games via Total Dual Integrality, with Applications to Perfect Graphs and Polymatroids* (`arXiv:2209.04903`), in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero megatheorems.

## Source & Attribution

- **Title**: *Cores of Games via Total Dual Integrality, with Applications to Perfect Graphs and Polymatroids*
- **Author(s)**: Vijay V. Vazirani
- **Copyright**: Copyright © 2022 Vijay V. Vazirani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.04903 (`arXiv:2209.04903v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Paper Section | Contents |
| --- | --- | --- |
| `Papers.arxiv_2209_04903` | Umbrella | Re-exports all four modules |
| `Papers.arxiv_2209_04903.TUMAndTDI` | Sections 1–2 | TUM, Hoffman–Kruskal integrality, TDI, Edmonds–Giles integrality, nucleolus |
| `Papers.arxiv_2209_04903.AssignmentGame` | Section 3 | Assignment game, TUM of bipartite incidence matrix, Birkhoff–von Neumann, Shapley–Shubik, Deng et al. framework |
| `Papers.arxiv_2209_04903.PerfectGraphGame` | Section 4 | Perfect graphs, Weak Perfect Graph Theorem, weighted clique cover duality, stable set LP TDI, Theorem 3, Corollary 1, clique game |
| `Papers.arxiv_2209_04903.MatroidGame` | Section 5 | Matroid rank submodularity, Edmonds greedy primal–dual, polymatroid TDI & integrality, Theorem 4, Corollary 2 |

## Coverage & Fidelity Map

All declarations live in `namespace Papers.arxiv_2209_04903`.

| Paper Item | Source Location | Lean Declaration(s) |
| --- | --- | --- |
| Definition 1 (`def.totally-unimodular`) & vertex integrality | `main.tex:422-425` | `IsTotallyUnimodular`, `IsTotallyUnimodular.integral_extremePoints` |
| Definition 2 (`def.TDI`) & Edmonds–Giles integrality | `main.tex:428-435` | `IsTDI`, `IsTDINonneg`, `IsTDI.integral_extremePoints`, `tdi_rational_rhs_nonintegral_vertex_counterexample` |
| Definition 3 (`def.nucleolus`) | `main.tex:462-465` | `CooperativeGame`, `properSatisfactionVector`, `IsNucleolus`, `nucleolus`, `isNucleolus_iff_lexMax_properSatisfaction`, `existsUnique_nucleolus`, `nucleolus_inCore_of_nonemptyCore` |
| Definitions 4–7 (`sec.coalition`, `def.worth`, `def.imputation`, `def.core`) | `main.tex:504-524` | `AssignmentGame`, `AssignmentGame.worth`, `AssignmentGame.grandWorth`, `AssignmentGame.IsImputation`, `AssignmentGame.InCore` |
| Theorem 1 (`thm.SS`) & convexity / nonemptiness | `main.tex:548-555` | `AssignmentGame.inCore_iff_isDualOptimal`, `AssignmentGame.core_nonempty`, `AssignmentGame.convex_core` |
| Theorem 2 (`thm.Birkhoff`) & TUM of bipartite incidence | `main.tex:555-560` | `AssignmentGame.incidenceMatrix_isTotallyUnimodular`, `AssignmentGame.extremePoints_matchingPolytope`, `AssignmentGame.extremePoints_doublyStochastic_eq_permMatrix` |
| Subsection 3.1 (`sec.Deng`, Deng et al. 1999) | `main.tex:563-590` | `PackingGame`, `PackingGame.inCore_iff_isDualOptimal`, `deng_row_restriction_counterexample` |
| Definitions 8–10 (`def.omega-chi`, `def.perfect`, `def.stable-set`) & WPGT | `main.tex:615-633` | `cliqueNumber`, `chromaticNumber`, `IsPerfectGraph`, `isPerfectGraph_compl_iff`, `IsStableSet`, `stableSetWorthOn`, `stableSetWorth` |
| Stable set LP (`eq.stable-primal`, `eq.stable-dual`), TDI & vertex integrality | `main.tex:645-670` | `stableSetPolytope`, `IsStableDualFeasible`, `IsStableDualOptimal`, `IsPerfectGraph.exists_nat_cliqueCover_eq_max_stableSet`, `IsPerfectGraph.stableSetLP_isTDI`, `IsPerfectGraph.extremePoints_stableSetPolytope` |
| Definition 11 (`def.stable-core`), Theorem 3 (`thm.stable`), Corollary 1 (`cor.stable`) | `main.tex:685-734` | `stableSatisfaction`, `stableInducedAlloc`, `stableSatisfactionOn`, `stableInducedAlloc_sum_containing`, `InStableSetCore`, `inStableSetCore_iff_isStableDualOptimal`, `inStableSetCore_iff_isStableDualOptimal_rat`, `stableSetCore_nonempty` |
| Remark 1 (`rem.complement`, clique game) | `main.tex:636-640` | `cliqueGameWorth`, `InCliqueGameCore`, `IsCliqueDualOptimal`, `inCliqueGameCore_iff_isCliqueDualOptimal`, `cliqueGameCore_nonempty` |
| Definition 12 (`def.matroid-game`), rank submodularity, Edmonds greedy & polymatroid TDI | `main.tex:746-775` | `matroid_rk_submodular`, `matroidWorthOn`, `matroidWorth`, `polymatroid`, `exists_greedy_primal_dual`, `matroidLP_isTDI`, `extremePoints_polymatroid` |
| Definition 13 (`def.matroid-core`), Theorem 4 (`thm.matroid`), Corollary 2 (`cor.matroid`) | `main.tex:786-840` | `matroidSatisfaction`, `matroidInducedAlloc`, `matroidSatisfactionOn`, `matroidInducedAlloc_sum_containing`, `InMatroidCore`, `isMatroidDualOptimal_imp_inMatroidCore`, `inMatroidCore_iff_isMatroidDualOptimal`, `inMatroidCore_iff_isMatroidDualOptimal_of_loopless`, `matroidCore_nonempty` |

### Non-Degenerate Witnesses

Each main game family includes an unconditional non-degenerate witness verified in Lean:
- `assignmentGame_nondegenerate_witness`: asymmetric `2 × 2` assignment game with distinct positive weights (`grandWorth = 10`).
- `stableSetGame_cycleGraph_four_witness`: 4-cycle `cycleGraph 4` (non-complete, non-chordal perfect graph) with distinct positive weights (`stableSetWorth = 7`).
- `matroidGame_unif_two_three_witness`: loopless uniform matroid `U_{2,3}` on `Fin 3` with distinct positive weights (`matroidWorth = 8`).

### Upstream Libraries Reused

- **Mathlib**: `Matrix.IsTotallyUnimodular`, `Matrix.IsTotallyUnimodular.fromRows_unitlike`, `extremePoints_doublyStochastic`, `closure_convexHull_extremePoints`, `SimpleGraph.cliqueNum`, `SimpleGraph.chromaticNumber`, `SimpleGraph.IsIndepSet`, `Matroid`, `Tuple.sortDesc`.
- **TauCeti**: `Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero`.
- **CslibFrontier**: `Matrix.exists_isGreatest_isLeast_dotProduct`, `Matrix.exists_isGreatest_isLeast_dotProduct_of_nonneg`, `Cslib.GameTheory.CooperativeGame`, `IsNucleolus`, `nucleolus`, `existsUnique_nucleolus`, `nucleolus_inCore_of_nonemptyCore`.
- **PaperLib**: `SimpleGraph.IsPerfect`, `SimpleGraph.cliqueReplication`, `IsPerfect.cliqueReplication`, `IsPerfect.compl_of_weakPerfect`, `isPerfect_compl_iff_of_weakPerfect`, `isPerfect_addTrueTwin_cycleGraph_four`, `Matroid.rk`, `Matroid.rk_submod`.

## Formalization Notes

During formalization of `arXiv:2209.04903`, three points in the source text required sharpening so that the formal statements hold as stated. For each point, we commit a compiling counterexample theorem showing why the literal wording fails, together with the repaired theorem used downstream.

1. **Integral right-hand side in Definition 2 (`\label{def.TDI}`, `main.tex:430-433`, `arXiv:2209.04903`)**:
   Definition 2 takes both `A` and `b` to have arbitrary rational entries and concludes that if `A x ≤ b` is TDI then the vertices of `{x | A x ≤ b}` are integral. As also noted informally right below the definition (`main.tex:436`, "for specific choices of an integral vector `b`"), integrality of vertices requires `b` to be integral (Edmonds–Giles 1977). The theorem `Papers.arxiv_2209_04903.tdi_rational_rhs_nonintegral_vertex_counterexample` exhibits the 1-dimensional TDI system `1 · x ≤ 1/2`, whose unique extreme point is `x = 1/2 ∉ ℤ`. The sharp repaired statement `Papers.arxiv_2209_04903.IsTDI.integral_extremePoints` assumes `b : m → ℤ` and is used to establish vertex integrality in Sections 4 and 5.

2. **Sub-coalition constraints in Subsection 3.1 (`\label{sec.Deng}`, `main.tex:577`, `arXiv:2209.04903`)**:
   The informal recap of Deng, Ibaraki, and Nagamochi (1999) describes the worth of a sub-coalition `T' ⊆ T` as replacing `A` by the row-restricted matrix `A'` picking only rows in `T'`. Literally dropping rows outside `T'` relaxes the packing constraints for absent agents, allowing objects that require absent agents to be selected at full weight. The theorem `Papers.arxiv_2209_04903.deng_row_restriction_counterexample` exhibits the 2-agent, 1-object game (`A = !![1; 1]`, `w = ![1]`): row-dropping gives worth `1` to both singletons `{0}` and `{1}` and to `{0, 1}`, yielding an empty core even though the LP relaxation is integral and has a dual optimal solution. Following Deng et al. (1999), `Papers.arxiv_2209_04903.PackingGame.worth` enforces `A x ≤ 1_{T'}` (so objects involving agents outside `T'` cannot be selected) with `col_nonempty`, yielding the characterization `Papers.arxiv_2209_04903.PackingGame.inCore_iff_isDualOptimal`.

3. **Rank-weighted satisfaction and positive-weight loops in Section 5 (`\label{def.matroid-core}`, `main.tex:795, 802, 817-833`, `arXiv:2209.04903`)**:
   - **Rank weights in satisfaction**: Equations (`main.tex:795, 802`) write `satisfaction(U) = ∑_{S ⊆ U} y_S` and `satisfaction(T) = ∑_{S' ⊆ T} z_{S'}` without the matroid rank factors `r(S)` and `r(S')` (whereas the dual LP `\label{eq.matroid-dual}` at `main.tex:770` minimizes `∑_{S ⊆ U} r(S) · y_S`, which is what the proof at `main.tex:822, 826` invokes via LP duality). The theorem `Papers.arxiv_2209_04903.matroid_literal_unweighted_sat_counterexample` shows on the loopless uniform matroid `U_{2,2}` with unit weights `w ≡ 1` that both directions of Theorem 4 fail under the literal unweighted sums (`y₁(U) = 1` is dual optimal but has unweighted sum `1 ≠ 2 = worth(U)`, while `y₂(U) = 2` satisfies the literal core inequalities but has dual objective `4 > 2`). Defining `matroidSatisfaction` and `matroidSatisfactionOn` with the rank weights `r(S)` and `r(S')` restores the LP-duality identity used in the proof.
   - **Positive-weight loops**: Even under rank-weighted satisfaction, the `(⇒)` direction (`main.tex:831`) uses `w_e = worth({e}) ≤ satisfaction({e}) = r({e}) ∑_{S ∋ e} y_S`, which requires `r({e}) = 1` whenever `w_e > 0`. The theorem `Papers.arxiv_2209_04903.matroid_loop_counterexample` exhibits the 1-element loopy matroid `Matroid.loopyOn Set.univ` on `Fin 1` with `w ≡ 1`, where `y ≡ 0` lies in the rank-weighted core (`worth(T) = 0 = satisfaction(T)` for all `T`) yet violates the dual covering constraint `w_0 ≤ ∑_{S ∋ 0} y_S`.
   - **Repaired theorems**: The `(⇐)` direction `Papers.arxiv_2209_04903.isMatroidDualOptimal_imp_inMatroidCore` and Corollary 2 (`Papers.arxiv_2209_04903.matroidCore_nonempty`) hold unconditionally for every finite matroid and weight function; the full equivalence `Papers.arxiv_2209_04903.inMatroidCore_iff_isMatroidDualOptimal` holds under the exact condition `∀ e, M.IsLoop e → w e = 0`, with loopless specialization `Papers.arxiv_2209_04903.inMatroidCore_iff_isMatroidDualOptimal_of_loopless`.
