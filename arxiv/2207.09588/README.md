# Formalization of `arXiv:2207.09588v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dimitri Bertsekas, *New Auction Algorithms for Path Planning, Network Transport, and Reinforcement Learning* (`arXiv:2207.09588v1`).

All definitions, intermediate lemmas, propositions, worked examples, algorithmic invariants, termination/divergence theorems, suboptimality bounds, DAG scaling results, and network-transport / bipartite-matching reductions in the compiled source `Auction_Path_Planning.tex` (through `\end` at line 904) are formalized in `namespace Papers.arxiv_2207_09588` with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and no custom or external theorem axioms.

## Source & Attribution

- **Title**: *New Auction Algorithms for Path Planning, Network Transport, and Reinforcement Learning*
- **Author(s)**: Dimitri Bertsekas
- **Copyright**: Copyright © 2022 Dimitri Bertsekas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.09588 (`arXiv:2207.09588v1`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Source Notes

- **Compiled TeX scope**: Formalized against `Auction_Path_Planning.tex` (`arXiv:2207.09588v1`) through line 904 (`\end`), excluding `\old{...}` blocks (defined as no-ops in `TEXSHOP_macros_new.tex:116`, including earlier ASP drafts and trailing notes at lines 909–964).
- **Algorithmic / prose-only sections**: Sections 1 (Introduction), 3.4 (Connections with Reinforcement Learning Methods), 4.3 (Distributed Implementations), 4.4 (Algorithms Based on Transformations to Equivalent Matching or Assignment Problems, whose Section 5.1 specialization is formalized directly), and 6 (Concluding Remarks) are expository and contain no formal theorem statements; Section 4.1 (multiple origins / multiple destinations), Section 4.2 (forward/reverse path construction duality), Section 4.5 (multiple node price rises and second-best values), and Sections 5.1–5.3 (unweighted, linearly weighted, and separable convex network transport plus matching) are all formalized via explicit Lean definitions and theorems.
- **Canonical carriers**: Built directly on shared `Mathlib`, `TauCeti`, and `PaperLib` carriers, including `Digraph`, `Digraph.IsLoopless`, `Digraph.IsAcyclic`, `TauCeti.ArrowWalk`, `Quiver.IsConservativeWeight`, `Quiver.shortestPathDist`, `TauCeti.Flow`, `TauCeti.BoundedFlow`, `TauCeti.ResidualHom`, `TauCeti.residualCapacity`, `TauCeti.Flow.augmentWalk`, `TauCeti.Flow.klein_isMinCost_tfae`, `SimpleGraph.Subgraph.IsPerfectMatching`, `TauCeti.IsEdgeSupportedCoupling`, and `BipartiteAssignment.IsPerfectMatching`.

## Module Map

| Module | Paper Coverage | Main Declarations (`Papers.arxiv_2207_09588.*`) |
| :--- | :--- | :--- |
| [Defs.lean](Papers/arxiv_2207_09588/Defs.lean) | Sec. 2.1, 3, 3.2 (Eq. 3.4), 3.3 | `IsDownhill`, `IsLevel`, `IsUphill`, `IsLevelOrDownhill`, `arcDiscrepancy`, `walkWeight`, `NonnegCycleWeights`, `DownhillPathProperty`, `ModDownhillPathProperty`, `EpsCS`, `IsMinSucc`, `AuctionIterate`, `AWPCStep`, `APCStep`, `ModAWPCStep`, `IsAWPCRun`, `IsAPCRun`, `IsModAWPCRun`, `exists_isAWPCRun`, `exists_isModAWPCRun` |
| [Invariants.lean](Papers/arxiv_2207_09588/Invariants.lean) | Sec. 2.1, 3, 3.3 | `TopClosed`, `AWPCInvariant`, `AWPCStep.price_mono`, `AWPCStep.invariant_preserve`, `AWPCStep.contract_price_add_le`, `ModAWPCStep.epsCS_preserve`, `ModAWPCStep.price_mono`, `IsAWPCRun.invariant`, `IsModAWPCRun.invariant` |
| [Termination.lean](Papers/arxiv_2207_09588/Termination.lean) | Sec. 2.2 (Prop. 2.1), 3, 3.3 | `divergentNodes`, `awpc_terminates`, `awpc_diverges`, `awpc_terminates_iff`, `apc_terminates`, `apc_diverges`, `apc_terminates_iff`, `modAWPC_terminates`, `modAWPC_diverges`, `modAWPC_terminates_iff` |
| [OptimalityAndScaling.lean](Papers/arxiv_2207_09588/OptimalityAndScaling.lean) | Sec. 3.2 (Eqs. 3.2–3.5), 3.3, 3.3.1 (Eqs. 3.6–3.7), 4.1, 4.2, 4.5 | `shortestDistTo_bellman_exists`, `shortestDistTo_bellman_isGLB`, `walkWeight_le_price_diff`, `suboptimality_discrepancy_bound`, `suboptimality_simple_path_bound`, `EpsCS.suboptimality_bound`, `modAWPC_eps_optimal_of_term`, `modAWPC_optimal_of_small_eps`, `sec32_zeroCycle_and_priceDiff_erratum`, `awpc_init_shortestDist_posCycles`, `dagScalePrices*`, `dagBackwardScale_eq_dagScalePrices`, `multiOrigin_splice`, `reverse_auction_duality`, `bestOut_update_eq_min_secondBestVal`, `MultiContractStep.preserve`, `multiContractStep_witness` |
| [Examples.lean](Papers/arxiv_2207_09588/Examples.lean) | Fig. 3.1, Ex. 3.1 (Fig. 3.2), Ex. 3.2 (Fig. 3.3), Sec. 3.3, Fig. 3.5 | `fig31_trace_le_25`, `fig31_trace_gt_3`, `fig31_gt3_price_erratum`, `fig31_gt3_price_erratum_witness`, `fig31_erratum_mid_eps`, `fig31_erratum_mid_eps_witness`, `fig31_table_trajectory_iff`, `fig31_optimal_path_iff`, `ex31_table_first_8`, `ex31_iter9_gt`, `ex31_iter9_lt_erratum`, `ex31_iter9_erratum_witness`, `ex32_large_eps`, `ex32_small_eps`, `ex32_non_projection_counterexample`, `fig35_init_one_cs`, `fig35_init_half_cs_violations`, `fig35_steps_eq_final`, `fig35_final_half_cs` |
| [NetworkTransport.lean](Papers/arxiv_2207_09588/NetworkTransport.lean) | Sec. 4.1 (multi-dest), 5.1 (Eqs. 5.1–5.3) | `MultiDestState`, `MultiDestStep`, `multiDest_first_hit`, `multiDest_terminates`, `multiDest_fin3_witness`, `IsFixedFlow`, `isFixedFlow_equations`, `withTopCapTrunc`, `exists_fixedFlow_withTop_iff`, `reducedDigraph`, `positiveReachable_iff_nonempty_reducedWalk`, `fixedFlow_apc_step_dichotomy`, `fixedFlow_apc_multi_terminates` |
| [WeightedTransport.lean](Papers/arxiv_2207_09588/WeightedTransport.lean) | Sec. 5.2, 5.3 | `residualMinWeight`, `nonnegCycleWeights_residualMinWeight`, `FlowEpsCS`, `flowEpsCS_zero_iff_isComplementarySlack`, `FlowEpsCS.dual_gap_bound`, `FlowEpsCS.suboptimality_bound`, `FlowEpsCSWithTop.augmentWalk_preserve`, `minCostFlow_modAWPC_step`, `minCostFlow_small_eps_exact_step`, `minCostFlow_small_eps_multi_terminates`, `minCostFlow_small_eps_witness`, `separableCost`, `IsSeparableMinCost`, `SeparableEpsCS`, `SeparableEpsCS.of_convex_deriv`, `SeparableEpsCS.suboptimality_bound`, `SeparableEpsCS.isSeparableMinCost_of_zero` |
| [BipartiteMatching.lean](Papers/arxiv_2207_09588/BipartiteMatching.lean) | Sec. 5.1 (`n × n` matching) | `bipartiteFlowDigraph`, `bipartiteFlowCap`, `bipartiteSimpleGraph`, `bipartite_isPerfectMatching_iff_subgraph`, `bipartite_isPerfectMatching_iff_coupling`, `bipartiteFlow_fixedFlow_iff_isPerfectMatching`, `bipartiteFlow_apc_n_phases` |
| [MatchingExample.lean](Papers/arxiv_2207_09588/MatchingExample.lean) | Ex. 5.1, Fig. 5.1 (`matching.eps`) | `ex51Rel`, `ex51Graph`, `ex51Graph_adj_equiv`, `ex51Flow1`, `ex51Flow2`, `ex51_reduced_adj_iff`, `ex51_reduced_simple_paths`, `ex51_phase1_illustrative_apc`, `ex51_phase2_illustrative_apc`, `ex51_apc_augments_to_perfect_matching`, `ex51_matchings_subgraph_and_coupling`, `ex51_bipartiteFlow_apc_3_phases` |

Root aggregator: [Papers/arxiv_2207_09588.lean](Papers/arxiv_2207_09588/).

## Formalization Notes

Five minor statement discrepancies in worked examples and remarks of `Auction_Path_Planning.tex` (`arXiv:2207.09588v1`)—covering Figure 3.1 (`ε ≤ 2.5` vs `ε ≤ 3`, and `p₁ = ε` vs `1 + ε` when `ε > 3`), Example 3.1 (`2ε > L` vs `3 + 4ε > L` at iteration 9 and table cell typo), Section 3.2 (initialization `p₀ = d^*` with `ε > 0`, repaired under positive cycle weights), and Figure 3.5 (omitted `0.5`-CS violation `(6, t)` and step `(4)` node typo)—are proved via concrete counterexamples and sharp repairs under standard Lean axioms and documented in [Formalization Notes](#formalization-notes).

All notes below pertain to the compiled source `Auction_Path_Planning.tex` (`arXiv:2207.09588v1`, through `\end` at line 904; `\old{...}` blocks are defined as no-ops in `TEXSHOP_macros_new.tex:116` and excluded). Every counterexample and sharp repair theorem below is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

---

### 1. Figure 3.1 (`Auction_Path_Planning.tex:314`): Parameter Threshold for the 6-Step Table Trajectory

- **Compiled statement (`Auction_Path_Planning.tex:314`)**: The caption states that the 6-step table trajectory holds for `ε ≤ 3`, and that if `ε > 3` the algorithm finds `(s, 1, t)` in 2 iterations.
- **Discrepancy**: For `2.5 < ε ≤ 3`, at iteration 4 (`P = (s, 2)` with `p = (2 + ε, 3 + ε, 0, 0)`), the extension threshold at node `2` compares `p_s = 2 + ε` against `a_{s2} + a_{2t} + p_t = 2 + 2.5 + 0 = 4.5`. Since `2 + ε > 4.5`, AWPC case (c1) triggers an extension to `t` rather than a contraction to `s`, terminating at step 4 on the suboptimal path `(s, 2, t)` of length `4.5 > 4`. Thus the 6-step table trajectory holds if and only if `0 < ε ≤ 2.5`, and the shortest path `(s, 1, t)` is obtained if and only if `ε ≤ 2.5` or `ε > 3`.
- **Lean theorems (`Papers/arxiv_2207_09588/Examples.lean`)**:
  - `Papers.arxiv_2207_09588.fig31_trace_le_25` (exact 6-step trace for `0 < ε ≤ 5 / 2`)
  - `Papers.arxiv_2207_09588.fig31_erratum_mid_eps` (4-step suboptimal `(s, 2, t)` trace for `5 / 2 < ε ≤ 3`)
  - `Papers.arxiv_2207_09588.fig31_erratum_mid_eps_witness` (concrete witness at `ε = 11 / 4`)
  - `Papers.arxiv_2207_09588.fig31_table_trajectory_iff` and `Papers.arxiv_2207_09588.fig31_optimal_path_iff`

### 2. Figure 3.1 (`Auction_Path_Planning.tex:317–318`): Final Price Vector for `ε > 3`

- **Compiled statement (`Auction_Path_Planning.tex:317–318`)**: For `ε > 3`, the caption reports the final price vector as `(p_s, p_1, p_2, p_t) = (1 + ε, 1 + ε, 0, 0)` and describes `(s, 1)` as balanced (level).
- **Discrepancy**: When AWPC case (c1) extends from node `1` to `t`, it updates `p_1 := p_s - a_{s1} = (1 + ε) - 1 = ε`. Hence the actual final price vector is `(1 + ε, ε, 0, 0)` (which indeed makes `(s, 1)` level, whereas on the printed `(1 + ε, 1 + ε, 0, 0)` vector arc `(s, 1)` satisfies `1 + ε < 1 + (1 + ε)` and is strictly uphill).
- **Lean theorems (`Papers/arxiv_2207_09588/Examples.lean`)**:
  - `Papers.arxiv_2207_09588.fig31_trace_gt_3` (exact final prices `(1 + ε, ε, 0, 0)`)
  - `Papers.arxiv_2207_09588.fig31_gt3_price_erratum` and `Papers.arxiv_2207_09588.fig31_gt3_price_erratum_witness` (`ε = 4`)

### 3. Example 3.1 / Figure 3.2 (`Auction_Path_Planning.tex:375, 387`): Iteration-9 Threshold and Table Cell

- **Compiled statement (`Auction_Path_Planning.tex:387`)**: The example prose states that when `3 + 4ε > L`, the algorithm moves to `t` at iteration 9 (the second visit to node `2`). Additionally, line 375 of the table prints `Extension to 2 otherwise` when `P = (s, 1, 2)`.
- **Discrepancy**: As correctly written in the table row at line 373, prior to iteration 9 the state is `P = (s, 1, 2)` with `(p_s, p_1, p_2, p_3, p_t) = (5ε, 5ε, 3ε, 2ε, 0)`, so `a_{2,3} + p_3 = 2ε` vs `a_{2,t} + p_t = L`. Thus iteration 9 extends to `t` when `2ε > L` and extends to node `3` (not `2`) when `2ε < L`, even if `3 + 4ε > L` (for example `L = 3, ε = 1`, where `3 + 4ε = 7 > 3` yet `2ε = 2 < 3`).
- **Lean theorems (`Papers/arxiv_2207_09588/Examples.lean`)**:
  - `Papers.arxiv_2207_09588.ex31_table_first_8` (exact iterations 1–8 for `0 < ε` and `2ε < L`)
  - `Papers.arxiv_2207_09588.ex31_iter9_gt` (extension to `t` at step 9 when `L < 2ε`)
  - `Papers.arxiv_2207_09588.ex31_iter9_lt_erratum` and `Papers.arxiv_2207_09588.ex31_iter9_erratum_witness` (`L = 3, ε = 1`, proving step 9 reaches node `3 ≠ t`)

### 4. Section 3.2 (`Auction_Path_Planning.tex:415–416`): Initialization `p₀ = d^*` with `ε > 0`

- **Compiled statement (`Auction_Path_Planning.tex:415–416`)**: After defining shortest distances `d^*` satisfying Bellman's equation, the text states that choosing `p_i = d^*_i` for all `i` yields a shortest path from any origin `i` to `t` via pure extensions over level arcs without contractions, with `p_s - p_t = L_P`.
- **Discrepancy and sharp repair**: Under the standing assumptions `ε > 0` and nonnegative cycle weights (`NonnegCycleWeights`):
  1. AWPC rule (a) at the first iteration sets `p_s := max(p_s, a_{sj} + p_j + ε) = d^*_s + ε`, while `p_t` remains `d^*_t = 0`, so every terminating run satisfies `L_P + ε ≤ p_s - p_t` rather than `p_s - p_t = L_P`.
  2. In the presence of a zero-weight cycle (`a(1, 2) = a(2, 1) = 0`), a shortest-distance tie allows case (c1) to extend into the cycle and subsequently contract before extending to `t`.
  3. **Sharp repair**: Assuming all directed cycles have strictly positive weight (`∀ u c, 0 < c.length → 0 < walkWeight a c`), `s ≠ t`, and `t` is reachable from `s`, every AWPC run initialized at `p₀ = d^*` terminates in `0 < m < card V` pure extensions at a shortest path `P` with `p_s = L_P + ε` and `p_t = 0`.
- **Lean theorems (`Papers/arxiv_2207_09588/OptimalityAndScaling.lean`)**:
  - `Papers.arxiv_2207_09588.sec32_zeroCycle_and_priceDiff_erratum` (4-vertex counterexample proving both `walkWeight + ε ≤ ps - pt` and existence of a contraction before termination)
  - `Papers.arxiv_2207_09588.awpc_init_shortestDist_posCycles` (sharp positive-cycle repair)

### 5. Figure 3.5 (`Auction_Path_Planning.tex:489–493`): `0.5`-CS Violating Arcs and Step (4) Typo

- **Compiled statement (`Auction_Path_Planning.tex:489`)**: The caption states that for `ε = 1` and `ε' = 0.5`, arcs `(1, 4)`, `(3, 6)`, `(3, 7)`, and `(7, t)` violate `0.5`-CS, and writes that `0.5`-CS is restored by raising prices at end nodes `t, 6, 7, and 1` (in that order), while step `(4)` on line 493 writes `Set p_4 = 1 ↑ 1.5`.
- **Discrepancy**:
  1. Arc `(6, t)` also violates `0.5`-CS initially (`p_6 = 1.2 > 1 + (-0.5) + 0.5 = 1.0`), making 5 violating arcs rather than 4 (consistent with step `(2)`, which updates `p_t = 0 ↑ 0.2` via `(6, t)` after `p_6` rises to `1.7`).
  2. The updated node in step `(4)` is node `4` (`p_4 = 1 ↑ 1.5`), not `1`, as step `(4)` at line 493 already writes.
- **Lean theorems (`Papers/arxiv_2207_09588/Examples.lean`)**:
  - `Papers.arxiv_2207_09588.fig35_init_one_cs` (verifies `1`-CS)
  - `Papers.arxiv_2207_09588.fig35_init_half_cs_violations` (exact 5-arc characterization `[(1, 4), (3, 6), (3, 7), (6, 10), (7, 10)]` and refutation of `EpsCS` at `1 / 2`)
  - `Papers.arxiv_2207_09588.fig35_steps_eq_final` and `Papers.arxiv_2207_09588.fig35_final_half_cs`

---

*Minor typographical note*: Figure 5.1 caption (`Auction_Path_Planning.tex:741`) omits a closing parenthesis in `(2,2',(3,3')`; mathematical content is unaffected and formalized in `Papers/arxiv_2207_09588/MatchingExample.lean`.
