# Formalization of `arXiv:2209.00042v4`: Minimum Flow Decomposition in Graphs with Cycles using Integer Linear Programming

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Minimum Flow Decomposition in Graphs with Cycles using Integer Linear Programming*
- **Author(s)**: Fernando H. C. Dias, Lucia Williams, Brendan Mumey, Alexandru I. Tomescu
- **Copyright**: Copyright © 2022 Fernando H. C. Dias, Lucia Williams, Brendan Mumey, Alexandru I. Tomescu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.00042 (`arXiv:2209.00042v4`); arXiv cs.DS (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview

This directory formalizes the mathematical definitions, structural lemmas, integer linear programming (ILP) models, exact-`k` variants, algorithmic correctness results, and running examples (Figures 1–6) of Dias, Williams, Mumey, and Tomescu (`arXiv:2209.00042v4`, `main.tex`).

- **Canonical shared carriers**: Built directly on `TauCeti.Digraph`, `TauCeti.ArrowWalk`, `TauCeti.Assignment`, `TauCeti.excessAt`, `TauCeti.Flow`, `TauCeti.exists_pathCycleDecomposition`, `PaperLib.Combinatorics.Digraph.{Acyclic,Basic,Components,Connectivity,Eulerian}`, and `PaperLib.Optimization.IsBinary`.
- **Source discrepancies repaired and witnessed**: Nine repairable mathematical and ILP specification discrepancies in `main.tex` are both sharply repaired in the main equivalence theorems (`hasFDPC_iff_exists_repairedModPC`, `hasExactFDPC_iff_exists_exactRepairedModPC`, `tarjanAux_isStronglyConnected_iff`, `algoTrail_termination_and_correctness`, `hasFDT_iff_exists_repairedModPW`, `hasFDW_iff_exists_repairedModPWII`) and refuted in their literal un-repaired forms by concrete `FlowNetwork` counterexamples in [`ErrataCounterexamples.lean`](Papers/arxiv_2209_00042/ErrataCounterexamples.lean); see `## Formalization Notes` below for exact citations and theorem names.
- **Non-theorem empirical sections**: Sections 4 and 5 of `main.tex` report empirical CPLEX runtime evaluations on biological and transportation datasets and future-work discussion; they contain no mathematical theorems to formalize.

---

## Module Map

Root entry point: [`../arxiv-2209.00042.lean`](Papers/arxiv_2209_00042/) (exports all 18 concrete modules below under `namespace Papers.arxiv_2209_00042`).

| Module | Source Scope | Main Formalized Content |
| :--- | :--- | :--- |
| [`Network.lean`](Papers/arxiv_2209_00042/Network.lean) | §2, Remark 1 | `FlowNetwork`, `FlowNetwork.toFlow`, `IsTrail`, `FlowDecomposition`, `HasFDPC`, `HasFDT`, `HasFDW`, `HasExactFDPC`, `HasExactFDT`, `HasExactFDW`, `minFDPC`/`minFDT`/`minFDW`, `doubling_search_interval`, `exists_fdpc_le_card_edges`, `SatisfiesProdLin` |
| [`FinDigraph.lean`](Papers/arxiv_2209_00042/FinDigraph.lean) | Computable builders | `finDigraph`, `isFinWalkVertices`, `mkFinWalk`, `mkFinFlowNetwork` |
| [`WalkDecomposition.lean`](Papers/arxiv_2209_00042/WalkDecomposition.lean) | §2.2 walk bound | `exists_fdw_le_card_edges` (`≤ \|E\|` walk decomposition), cycle-splicing helpers, `exists_arrowWalk_of_unit_balance_of_reachable` |
| [`SequentialPath.lean`](Papers/arxiv_2209_00042/SequentialPath.lean) | §3.1 | `SatisfiesSequentialPath`, `satisfiesSequentialPath_iff_isPath` |
| [`PathCycleElement.lean`](Papers/arxiv_2209_00042/PathCycleElement.lean) | §3.1 (–) | `SatisfiesPathCycleElement`, `satisfiesPathCycleElement_iff_zero_or_isPath_or_isCycle` |
| [`PathCycleILP.lean`](Papers/arxiv_2209_00042/PathCycleILP.lean) | §3.1, App. A | `SatisfiesRepairedModPC`, `hasFDPC_iff_exists_repairedModPC`, `SatisfiesExactRepairedModPC`, `hasExactFDPC_iff_exists_exactRepairedModPC`, `PaperPC_ExactK_Literal`, `hasFDPC_iff_exists_paperPC_exactK_literal`, literal predicates |
| [`TrailEliminationSubgraphs.lean`](Papers/arxiv_2209_00042/TrailEliminationSubgraphs.lean) | §3.2 (, Remark 3) | `edgeSetDigraph`, `ActiveSCCOutEdge`, `exists_trail_of_edgeSet_iff`, `SCSubgraph`, `SatisfiesTrailElimImp`, `SatisfiesTrailElimDisj`, `SatisfiesSubTrail`, `exists_satisfiesSubTrail_iff` |
| [`TrailTarjanAndCuts.lean`](Papers/arxiv_2209_00042/TrailTarjanAndCuts.lean) | §3.2 (Remark 4, ) | `tarjanAuxDigraph`, `activeTerminalSet`, `tarjanAux_isStronglyConnected_iff`, `tarjanAux_isStronglyConnected_iff_exists_trail`, `SatisfiesTrailCons`, `IsViolatingSCSubgraph`, `exists_violating_scSubgraph_of_not_trail` |
| [`TrailEliminationILP.lean`](Papers/arxiv_2209_00042/TrailEliminationILP.lean) | §3.2, App. B | `SatisfiesRepairedModPT`, `algoTrail`, `algoTrail_termination_and_correctness`, `hasFDT_iff_forall_repairedModPT`, `SatisfiesExactRepairedModPT`, `hasExactFDT_iff_forall_repairedModPT`, `PaperModPT_WithFlowBigM` |
| [`WalkReachabilityRaw.lean`](Papers/arxiv_2209_00042/WalkReachabilityRaw.lean) | §3.3 (Lemmas 2–3) | `exists_arrowWalk_iff_unit_balance_of_reachable`, `SatisfiesWalkReachRaw`, `satisfiesWalkReachRaw_iff_zero_or_walk`, `satisfiesWalkReachRaw_iff_walk_of_out_eq_one` |
| [`WalkReachabilityLin.lean`](Papers/arxiv_2209_00042/WalkReachabilityLin.lean) | §3.3 (Remarks 6–7, ) | `SatisfiesSignedProdLin`, `satisfiesSignedProdLin_iff_eq_mul`, `SatisfiesRepairedWalkReachLin`, `satisfiesRepairedWalkReachLin_iff_raw`, `exists_pow2_prod_linearization` |
| [`WalkReachabilityILP.lean`](Papers/arxiv_2209_00042/WalkReachabilityILP.lean) | §3.3, App. C–D | `SatisfiesRepairedModPW`, `hasFDT_iff_exists_repairedModPW`, `SatisfiesRepairedModPWII`, `hasFDW_iff_exists_repairedModPWII` |
| [`WalkReachabilityExactK.lean`](Papers/arxiv_2209_00042/WalkReachabilityExactK.lean) | §3.3 (Remark 8, App. C–D) | `SatisfiesExactRepairedModPW`, `SatisfiesExactRepairedModPWII`, `hasExactFDT_iff_exists_exactRepairedModPW`, `hasExactFDW_iff_exists_exactRepairedModPWII` |
| [`WalkReachabilityLiteral.lean`](Papers/arxiv_2209_00042/WalkReachabilityLiteral.lean) | §3.3, App. C–D (literal forms) | `PaperPW_OmitNInReach1`, `PaperPW_OmitMInEq3`, `PaperPW_CardEdgesInEq2a`, `PaperPW_PosD`, `PaperLiteralModPW`, `PaperLiteralModPWII` |
| [`Figures.lean`](Papers/arxiv_2209_00042/Figures.lean) | Fig. 1 | `fig1Net`, `fig1_hasFDPC_4`, `fig1_minFDPC_eq_4`, `fig1_hasFDT_3`, `fig1_minFDT_eq_3`, `fig1_hasFDW_2`, `fig1_minFDW_eq_2` |
| [`FiguresTrace.lean`](Papers/arxiv_2209_00042/FiguresTrace.lean) | Figs. 2–4 | `fig2Net`, `fig2_hasFDPC_2`, `fig2_hasFDW_1`, `fig2_no_fdt`, `fig3_left_*`, `fig3_right_*`, `fig4Net`, `fig4_W1_balanced_and_violating`, `fig4_W2_trail_and_tarjan_sc` |
| [`FiguresAlgoReach.lean`](Papers/arxiv_2209_00042/FiguresAlgoReach.lean) | Figs. 5–6 & model witnesses | `fig5Net`, `fig5_hasFDT_4`, `fig5_iter1_spec`, `fig5_iter2_spec`, `fig5_iter3_spec`, `fig6_reachability_witness`, `fig1_*_witness` |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2209_00042/ErrataCounterexamples.lean) | Discrepancy 1–9 witnesses | Concrete counterexamples on `fig8Net`, `fig2Net`, `fourVertexNet`, `twoNodeNet`, `fig5Net`, `path3Net`, `loop4Net` for all 9 items in `## Formalization Notes` |

---

## Claim-to-Theorem Correspondence

- **Section 2 (Preliminaries, Definitions 1–4, Size Bounds & Product Linearization, `main.tex:160–289`)**:
  - `FlowNetwork`, `FlowNetwork.toFlow`, `FlowDecomposition`, `HasFDPC`/`HasFDT`/`HasFDW`, `minFDPC`/`minFDT`/`minFDW`.
  - Universal `≤ |E|` size bounds for `k`-FDPC (`exists_fdpc_le_card_edges`) and `k`-FDW (`exists_fdw_le_card_edges`), plus the doubling-search bracket theorem (`doubling_search_interval`).
  - Non-existence of trail decompositions (`fig2_no_fdt` alongside `fig2_hasFDPC_2` and `fig2_hasFDW_1`) and strict optimum separation on Figure 1 (`fig1_minFDW_eq_2`, `fig1_minFDT_eq_3`, `fig1_minFDPC_eq_4`).
  - Remark 1 product linearization (`SatisfiesProdLin`, `satisfiesProdLin_iff_eq_mul`, `exists_satisfiesProdLin_iff`) and counterexample to `M = f_{uv}` (`errata_prodLin_flow_infeasible`).
- **Section 3.1 & Appendix A (`k`-FDPC, Model 1 , `main.tex:294–348, 804–824`)**:
  - Sequential path formulation (`satisfiesSequentialPath_iff_isPath`) and single path-or-cycle characterization (`satisfiesPathCycleElement_iff_zero_or_isPath_or_isCycle`), verified on Figure 3 (`fig3_left_*`, `fig3_right_*`).
  - Repaired Model 1 soundness and completeness (`hasFDPC_iff_exists_repairedModPC`) and exact-`k` characterization (`hasExactFDPC_iff_exists_exactRepairedModPC`), non-vacuity witnesses (`fig1_repairedModPC_witness`, `fig1_exactRepairedModPC_witness`), and literal counterexamples (`errata_modPC_withoutOutBound_k2_feasible`, `errata_literalModPC_infeasible`, `errata_modPC_withFlowBigM_infeasible`, `errata_exactK_pc_literal_feasible_2`).
- **Section 3.2 & Appendix B (`k`-FDT, Algorithm 1 , Model 2 , `main.tex:350–512, 827–847`)**:
  - Lemma 1 (`exists_trail_of_edgeSet_iff`), Figure 4 trace (`fig4_W1_balanced_and_violating`, `fig4_W2_trail_and_tarjan_sc`), Remark 3 cut linearization (`exists_satisfiesSubTrail_iff`).
  - Remark 4 SCC equivalence on `activeTerminalSet` (`tarjanAux_isStronglyConnected_iff`, `tarjanAux_isStronglyConnected_iff_exists_trail`) and isolation counterexample on full `V` (`errata_tarjan_unvisited_not_sc`).
  - Finite termination and exact correctness of Algorithm 1 (`algoTrail_termination_and_correctness`), global and exact-`k` Model 2 equivalences (`hasFDT_iff_forall_repairedModPT`, `hasExactFDT_iff_forall_repairedModPT`), non-vacuity witnesses (`fig1_repairedModPT_witness`, `fig1_exactRepairedModPT_witness`), Figure 5 three-iteration trace (`fig5_iter1_spec`, `fig5_iter2_spec`, `fig5_iter3_spec`, `fig5_hasFDT_4`), and literal `M = f_{uv}` counterexample (`errata_modPT_withFlowBigM_infeasible`).
- **Section 3.3 & Appendices C–D (`k`-FDT & `k`-FDW via Reachability, Models 3–4 , , `main.tex:514–661, 849–913`)**:
  - Lemma 2 (`exists_arrowWalk_iff_unit_balance_of_reachable`) and Lemma 3 (`satisfiesWalkReachRaw_iff_zero_or_walk`, `satisfiesWalkReachRaw_iff_walk_of_out_eq_one`).
  - Linearized reachability equivalence (`satisfiesRepairedWalkReachLin_iff_raw`), Figure 6 witness (`fig6_reachability_witness`), and Remark 7 power-of-two expansion (`exists_pow2_prod_linearization`).
  - Repaired Model 3 (`hasFDT_iff_exists_repairedModPW`), repaired Model 4 (`hasFDW_iff_exists_repairedModPWII`), exact-`k` Remark 8 variants (`hasExactFDT_iff_exists_exactRepairedModPW`, `hasExactFDW_iff_exists_exactRepairedModPWII`), non-vacuity witnesses (`fig1_repairedModPW_witness`, `fig1_exactRepairedModPW_witness`, `fig1_repairedModPWII_witness`, `fig1_exactRepairedModPWII_witness`), and literal un-repaired counterexamples (`errata_omitNInReach1_infeasible`, `errata_omitMInEq3_infeasible`, `errata_cardEdgesInEq2a_infeasible`, `errata_posD_fig5_infeasible`, `errata_posD_modPW_fourVertex_infeasible`, `errata_literalModPW_path3_infeasible`, `errata_literalModPWII_loop4_infeasible`, `errata_literalModPW_fourVertex_infeasible`).

---

## Formalization Notes

During formalization of `main.tex` (`arXiv:2209.00042v4`), nine local formulation discrepancies in the ILP constraints and auxiliary-graph characterization were identified, sharply repaired in the main equivalence theorems, and documented with explicit counterexample theorems proved under standard Lean axioms in [`ErrataCounterexamples.lean`](Papers/arxiv_2209_00042/ErrataCounterexamples.lean):

### 1. Omitted vertex out-degree bound (`\eqref{eq:pc:s_cons}`) in `mod:pc` (`main.tex:337, 810`)

- **Source text**: `main.tex:337` states that adding `\eqref{eq:paths+cycles-together}` (`\sum_v x_{svi} + \sum_v c_{vi} \leq 1`) makes the vertex out-degree bound `\eqref{eq:pc:s_cons}` (`\sum_{(u,v) \in E} x_{uvi} \leq 1` for every `u \in V`) automatically satisfied, and Appendix A (`mod:pc`, `main.tex:810`) omits `\eqref{eq:pc:s_cons}`.
- **Observation**: In a cycle-bearing element (`c_{ai} = 1`, `x_{svi} = 0`), flow conservation allows a vertex `a` with `c_{ai} = 1` (or any vertex visited by two edge-disjoint cycles sharing `a`) to have out-degree `2` when `d_{ai} \leq d_{ui}` is relaxed at `c_{ai} = 1`, yielding a figure-eight multi-cycle union in a single slot.
- **Formalized counterexamples**:
  - `Papers.arxiv_2209_00042.fig8Net_not_hasFDPC_2` proves the 5-vertex network `fig8Net` admits no 2-FDPC (`minFDPC ≥ 3`: one `s`–`t` path and two cycles).
  - `Papers.arxiv_2209_00042.errata_pc_withoutOutBound_single` proves `fig8ElemX` satisfies `PaperPC_WithoutOutBound` while violating `SatisfiesPathCycleElement`.
  - `Papers.arxiv_2209_00042.errata_modPC_withoutOutBound_k2_feasible` proves the full `k = 2` Model 1 system without `\eqref{eq:pc:s_cons}` is feasible on `fig8Net`.
- **Sharp repair**: Retain `\eqref{eq:pc:s_cons}` in `Papers.arxiv_2209_00042.SatisfiesPathCycleElement` and `Papers.arxiv_2209_00042.SatisfiesRepairedModPC`, proved sound and complete in `Papers.arxiv_2209_00042.hasFDPC_iff_exists_repairedModPC`.

### 2. Omission of `- c_{vi}` in the sequential inequality of Model 1 (`mod:pc`, `main.tex:816`)

- **Source text**: Appendix A (`mod:pc`, `main.tex:816`) writes `d_{vi} \geq d_{ui} + 1 + (n - 1)(x_{uvi} - 1)` (the acyclic constraint `\eqref{eq:taccari-sequential}`) rather than `\eqref{eq:sequential+cycle}` (`d_{vi} \geq d_{ui} + 1 + (n - 1)(x_{uvi} - 1 - c_{vi})`).
- **Observation**: Omitting `- c_{vi}` forces `d_{vi} > d_{ui}` along every selected edge `(u, v)`, making every directed cycle infeasible.
- **Formalized counterexamples**:
  - `Papers.arxiv_2209_00042.fig2_hasFDPC_2` proves `fig2Net` admits a 2-FDPC.
  - `Papers.arxiv_2209_00042.errata_modPC_noMinusC_infeasible` and `Papers.arxiv_2209_00042.errata_literalModPC_infeasible` prove both `PaperModPC_NoMinusC fig2Net k` and `PaperLiteralModPC fig2Net k` are infeasible for every `k : ℕ`.
- **Sharp repair**: Restore `- c_{vi}` as in `\eqref{eq:sequential+cycle}` (`Papers.arxiv_2209_00042.SatisfiesRepairedModPC`, `Papers.arxiv_2209_00042.hasFDPC_iff_exists_repairedModPC`).

### 3. Big-`M = f_{uv}` in product linearization (`rem:lin`, `mod:pc`, `mod:pt`, `mod:pw`, `main.tex:287, 813, 815, 836, 838, 858, 860`)

- **Source text**: Remark 1 (`main.tex:287`) states that the tightest big-`M` in `\eqref{eq:flow_lin_b}`–`\eqref{eq:flow_lin_d}` is `M = f_{uv}`, and Appendices A–C (`mod:pc` at `main.tex:813, 815`, `mod:pt` at `main.tex:836, 838`, `mod:pw` at `main.tex:858, 860`) instantiate `M = f_{uv}` in `\pi_{uvi} \leq f_{uv} x_{uvi}` and `\pi_{uvi} \geq w_i - (1 - x_{uvi}) f_{uv}`.
- **Observation**: In `\eqref{eq:flow_lin_d}`, setting `x_{uvi} = 0` yields `\pi_{uvi} \geq w_i - M`. Whenever component `i` carries weight `w_i > f_{uv}` along another edge while skipping `(u, v)`, taking `M = f_{uv}` forces `0 \geq \pi_{uvi} \geq w_i - f_{uv} > 0`.
- **Formalized counterexamples**:
  - `Papers.arxiv_2209_00042.errata_prodLin_flow_infeasible` shows no `0 ≤ π` satisfies `SatisfiesProdLin 1 0 2 π`.
  - `Papers.arxiv_2209_00042.fourVertex_hasFDT_2` and `Papers.arxiv_2209_00042.fourVertex_hasFDPC_2` witness a 2-FDT and 2-FDPC on the 4-vertex parallel-branch network `fourVertexNet` (flows `1` and `2`), while `Papers.arxiv_2209_00042.errata_modPC_withFlowBigM_infeasible` and `Papers.arxiv_2209_00042.errata_modPT_withFlowBigM_infeasible` prove Models 1 and 2 with `M = f_{uv}` are infeasible at `k = 2`.
- **Sharp repair**: Any `M \geq \max_{(u,v) \in E} f_{uv}` (in particular `M = N.maxEdgeFlow`) suffices and preserves completeness (`Papers.arxiv_2209_00042.SatisfiesProdLin`, `Papers.arxiv_2209_00042.exists_satisfiesProdLin_iff`).

### 4. Exact-`k` equality `\eqref{eq:paths+cycles-together2}` permits empty components (`main.tex:345`)

- **Source text**: Remark 2 (`main.tex:341–347`) states that changing `\eqref{eq:paths+cycles-together}` from `\leq 1` to `\sum_{v \in V} x_{svi} + \sum_{v \in V} c_{vi} = 1` (`\eqref{eq:paths+cycles-together2}`, `main.tex:345`) yields a formulation with *exactly* `k` elements.
- **Observation**: Because the cycle-start indicator `c_{vi}` is unconstrained when `x_i = 0`, an unused slot (`x_{e,i} = 0` for all `e`) can set `c_{si} = 1` (or `c_{vi} = 1` for some `v`), so `PaperPC_ExactK_Literal` remains equivalent to `HasFDPC N k` (`≤ k`) rather than `HasExactFDPC N k`.
- **Formalized equivalence & counterexamples**:
  - `Papers.arxiv_2209_00042.hasFDPC_iff_exists_paperPC_exactK_literal` proves `PaperPC_ExactK_Literal N k` characterizes `HasFDPC N k`.
  - `Papers.arxiv_2209_00042.twoNodeNet_not_hasExactFDPC_2` proves the 2-vertex single-edge network `twoNodeNet` has no exact 2-FDPC, while `Papers.arxiv_2209_00042.errata_exactK_pc_literal_feasible_2` proves `PaperPC_ExactK_Literal twoNodeNet 2` is satisfiable.
- **Sharp repair**: Require every component to be edge-nonempty (e.g., `c_{vi} \leq \sum_u x_{uvi}` or `1 \leq \sum_e x_{ei}`) alongside `\eqref{eq:paths+cycles-together2}` (`Papers.arxiv_2209_00042.SatisfiesExactRepairedModPC`, `Papers.arxiv_2209_00042.hasExactFDPC_iff_exists_exactRepairedModPC`).

### 5. Unvisited vertices in Tarjan auxiliary graph `G'` (Remark 4, `main.tex:441`)

- **Source text**: Remark 4 (`main.tex:441`) states that the graph `G'` formed on `V` by adding all selected edges `(u, v)` (`x_{uvi} = 1`) together with `(t, s)` has a single strongly connected component if and only if the cut-check in Algorithm 1 fails to find a violating SCC.
- **Observation**: Whenever a valid `s`–`t` trail `W` leaves some vertex `z \in V \setminus \{s, t\}` unvisited (incident to no edge of `W`), `z` is isolated in `G'` and forms a second SCC `{z}` even when `W` has no violating SCC.
- **Formalized counterexamples**:
  - `Papers.arxiv_2209_00042.not_isStronglyConnected_tarjanAux_of_exists_notMem_activeTerminalSet` proves this generally for any unvisited non-terminal vertex `z`.
  - `Papers.arxiv_2209_00042.errata_tarjan_unvisited_not_sc` exhibits the Figure 5 Iteration 3 trail `fig5W3` (which skips vertex `a = 1`): `tarjanAuxDigraph` induced on `activeTerminalSet` is strongly connected (`fig5_iter3_spec`), whereas unrestricted `tarjanAuxDigraph` on `Fin 10` is not strongly connected.
- **Sharp repair**: Induce `tarjanAuxDigraph` on `activeTerminalSet` (vertices incident to `W` together with `{s, t}`), matching Lemma 1 exactly (`Papers.arxiv_2209_00042.tarjanAux_isStronglyConnected_iff`, `Papers.arxiv_2209_00042.tarjanAux_isStronglyConnected_iff_exists_trail`).

### 6. Omitted factor `n = |V|` in the linearized reachability constraint (`reach1`, `main.tex:601, 861, 894`)

- **Source text**: Section 3.3 (`main.tex:601`), Appendix C (`mod:pw`, `main.tex:861`), and Appendix D (`mod:pw_II`, `main.tex:894`) linearize the second condition of `\eqref{reach1}` (`\sum_{(u,v) \in E} x_{uvi} = 0 \to d_{vi} = 0`) as `\sum_{(u,v) \in E} x_{uvi} \geq d_{vi}` for every `v \in V \setminus \{s\}`.
- **Observation**: Since `d_{si} = 1` and selected spanning-tree arcs enforce `d_{vi} \geq d_{ui} + 1`, every visited vertex `v \neq s` requires `d_{vi} \geq 2`; on a simple `s`–`t` path where `\sum_u x_{uvi} = 1`, `\sum_{(u,v) \in E} x_{uvi} \geq d_{vi}` forces `d_{vi} \leq 1`, rendering nontrivial instances infeasible.
- **Formalized counterexamples**:
  - `Papers.arxiv_2209_00042.path3Net_hasFDT_1` shows `path3Net` (`0 → 1 → 2`) admits a 1-FDT.
  - `Papers.arxiv_2209_00042.errata_omitNInReach1_infeasible` and `Papers.arxiv_2209_00042.errata_literalModPW_path3_infeasible` prove `PaperPW_OmitNInReach1` and `PaperLiteralModPW` are infeasible on `path3Net`.
- **Sharp repair**: Scale the incoming sum by `n = |V|` (`n \sum_{(u,v) \in E} x_{uvi} \geq d_{vi}`), which holds whenever `d_{vi} \leq n` and vanishes when `\sum_u x_{uvi} = 0` (`Papers.arxiv_2209_00042.SatisfiesRepairedWalkReachLin`, `Papers.arxiv_2209_00042.satisfiesRepairedWalkReachLin_iff_raw`).

### 7. Omitted big-`M` factor `M_in` in `\eqref{eq:walks-lin-3}` (`main.tex:607, 863, 896`)

- **Source text**: `\eqref{eq:walks-lin-3}` (`main.tex:607`), Appendix C (`mod:pw`, `main.tex:863`), and Appendix D (`mod:pw_II`, `main.tex:896`) write `\sum_{(u,v) \in E} x_{uvi} \leq \sum_{(u,v) \in E} \phi_{uvi}`.
- **Observation**: Since `\sum_{(u,v) \in E} y_{uvi} \leq 1` and `d_{vi} - d_{ui} \leq n`, the right-hand side `\sum_{(u,v) \in E} \phi_{uvi}` is at most `n`, which is strictly smaller than the incoming walk multiplicity `\sum_{(u,v) \in E} x_{uvi}` whenever a walk traverses edges incident to `v` more than `n` times.
- **Formalized counterexamples**:
  - `Papers.arxiv_2209_00042.loop4Net_hasFDW_1` proves `loop4Net` (`n = 4`, `|E| = 4`, incoming flow at vertex `1` equal to `6`) admits a 1-FDW.
  - `Papers.arxiv_2209_00042.errata_omitMInEq3_infeasible` and `Papers.arxiv_2209_00042.errata_literalModPWII_loop4_infeasible` prove `PaperPW_OmitMInEq3` and `PaperLiteralModPWII` are infeasible on `loop4Net`.
- **Sharp repair**: Multiply `\sum_{(u,v) \in E} \phi_{uvi}` by a valid incoming-multiplicity upper bound `M_in` (`|E|` for `k`-FDT, `totalEdgeFlow` for `k`-FDW) (`Papers.arxiv_2209_00042.SatisfiesRepairedWalkReachLin`).

### 8. Edge-count bound `|E|` in `\eqref{eq:walks-lin-2a}` for general walks (`main.tex:613, 897`)

- **Source text**: `\eqref{eq:walks-lin-2a}` (`main.tex:613`) and Appendix D (`mod:pw_II`, `main.tex:897`) state `\sum_{(u,v) \in E} x_{uvi} \leq |E| \sum_{(u,v) \in E} y_{uvi}` for both trails and walks (assuming `\sum_{(u,v) \in E} x_{uvi} \leq |E|` at `main.tex:610`).
- **Observation**: For binary `x_{uvi} \in \{0, 1\}` (`mod:pw`), `\sum_{(u,v) \in E} x_{uvi} \leq |E|` holds; for integer `x_{uvi} \in \mathbb{Z}^+ \cup \{0\}` (`mod:pw_II`), a walk can pass through edges up to `f_{uv}` times, so `\sum_{(u,v) \in E} x_{uvi}` can exceed `|E|`.
- **Formalized counterexamples**:
  - `Papers.arxiv_2209_00042.loop4Net_hasFDW_1` (`|E| = 4 < 6 = \text{in}(1)`), `Papers.arxiv_2209_00042.errata_cardEdgesInEq2a_infeasible`, and `Papers.arxiv_2209_00042.errata_literalModPWII_loop4_infeasible` prove Model 4 with coefficient `|E|` is infeasible on `loop4Net`.
- **Sharp repair**: Replace `|E|` in `\eqref{eq:walks-lin-2a}` for `k`-FDW with `M_in = N.totalEdgeFlow` (or any global upper bound on incoming edge multiplicity) (`Papers.arxiv_2209_00042.SatisfiesRepairedModPWII`, `Papers.arxiv_2209_00042.hasFDW_iff_exists_repairedModPWII`).

### 9. Positive domain `d_{vi} \in \mathbb{Z}^+` in Appendix C (`mod:pw`, `main.tex:874`)

- **Source text**: Appendix C (`mod:pw`, `main.tex:874`) declares `d_{vi} \in \mathbb{Z}^+` for all `v \in V`, whereas Section 3.3 prose (`main.tex:554`) specifies `d_{vi} = 0` for unselected vertices and Appendix D (`mod:pw_II`, `main.tex:906`) writes `d_{vi} \in \mathbb{Z}^+ \cup \{0\}`.
- **Observation**: Condition `\eqref{reach1}` (`n \sum_{(u,v) \in E} x_{uvi} \geq d_{vi}`, and likewise the literal `\sum_{(u,v) \in E} x_{uvi} \geq d_{vi}`) forces `d_{vi} = 0` at every unvisited non-source vertex `v \neq s`, contradicting `1 \leq d_{vi}` whenever any decomposition component omits a vertex (including Figure 6, where `fig6D 1 = 0` at unvisited vertex `a = 1`).
- **Formalized counterexamples**:
  - `Papers.arxiv_2209_00042.fig6_reachability_witness` verifies `fig6D 1 = 0` on Figure 6, and `Papers.arxiv_2209_00042.errata_posD_fig5_infeasible` proves `PaperPW_PosD` is infeasible for `fig5X3_nat`.
  - `Papers.arxiv_2209_00042.errata_posD_modPW_fourVertex_infeasible` and `Papers.arxiv_2209_00042.errata_literalModPW_fourVertex_infeasible` prove `1 \leq d_{vi}` renders both repaired and literal Model 3 infeasible at `k = 2` on `fourVertexNet`.
- **Sharp repair**: Take `d_{vi} \in \mathbb{Z}^+ \cup \{0\}` (`ℕ`) matching `main.tex:554, 906` (`Papers.arxiv_2209_00042.SatisfiesRepairedModPW`, `Papers.arxiv_2209_00042.hasFDT_iff_exists_repairedModPW`).

### Minor Typographical and Notational Clarifications

The following typographical slips in `main.tex` are resolved consistently with the surrounding text and figures:

- **`main.tex:224` (Figure 2 text)**: Writes `$f(u,t) = 1$` instead of `$f(a,t) = 1$` (`fig2Flow 1 4 = 1`) and `(a,d),(d,c)` instead of `(a,b),(b,c)` as drawn in `img/cycle_ex.pdf`.
- **`main.tex:322` (Figure 3 caption)**: Writes `$c_{vi} = 1$ for all $v \in V \setminus \{a\}$, and $c_{ai} = 1$` instead of `$c_{vi} = 0$ for all $v \in V \setminus \{a\}$, and $c_{ai} = 1$` (`fig3RightC`); additionally, the Figure 3 diagram displays `d_{ui}` starting at `0` while Model 1 declares `d_{vi} \in \mathbb{Z}^+`. [`FiguresTrace.lean`](Papers/arxiv_2209_00042/FiguresTrace.lean) proves both the literal diagram values (`fig3_left_literal_seq`, `fig3_right_literal_seq`) and the `1`-shifted positive assignments (`fig3_left_satisfies_pathCycleElement`, `fig3_right_satisfies_pathCycleElement`).
- **`main.tex:378` (Lemma 1 proof)**: Writes `\sum_{(u,t) \in E} W(u,t) - \sum_{(t,u) \in E} W(s,u) = 1` instead of `\sum_{(u,t) \in E} W(u,t) - \sum_{(t,u) \in E} W(t,u) = 1`.
- **`main.tex:404, 412` (Section 3.2)**: Line `404` references `\Cref{lem:walks-reachability}` twice instead of `\Cref{lem:trails-outgoing-edge}`, and line `412` names the parameterized trail ILP `$k$-FDC($\mathcal{C}$)` instead of `$k$-FDT($\mathcal{C}$)`.
- **`main.tex:620` (Remark 6)**: Introduces `d_{uvi} = d_{vi} - d_{ui}` in prose whereas `\eqref{eq:walk_rep_2}`–`\eqref{eq:walk_rep_4}` (`main.tex:624–627`) and Appendices C–D (`main.tex:867–870, 900–903`) denote the linearized product variable by `\phi_{uvi}`.
- **`main.tex:660` (Remark 8)**: Writes "where $y_{uvi}$ and $x_{uvi}$ behaves as integer variables" instead of "$w_i$ and $x_{uvi}$ behave as integer variables".
