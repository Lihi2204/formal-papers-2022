# Network Bandwidth Allocation Problem For Cloud Computing

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the Network Bandwidth Allocation (`NBA`) optimization model, structural
allocation-tree results, cloud computing scenario specializations (`CDN-BA`, `LVDN-BA`, `RTCN-BA`,
`Cloud-WAN-BA`), and total-unimodularity integrality theorem from *Network Bandwidth Allocation
Problem For Cloud Computing* (`arXiv:2203.06725v1`).

## Formalization Notes

Statement discrepancies and clarified hypotheses identified while formalizing Changpeng Yang,
Jintao You, Xiaoming Yuan, and Pengxiang Zhao, *Network Bandwidth Allocation Problem For Cloud
Computing* (`arXiv:2203.06725v1`, 2022-03-13), together with compiling Lean counterexamples
satisfying all standing and local assumptions of the paper and the sharp amended statements proved
in `Papers.arxiv_2203_06725.AllocationTrees`, `Papers.arxiv_2203_06725.CloudScenarios`, and
`Papers.arxiv_2203_06725.CloudWanUnimodularity`:

1. **Observation 1 (Section 3.1, `main.tex:245–292`; Eqs. (9) and (10))**:
   - *Discrepancy*: The compiled statement asserts that for an optimal (or equivalent/improved)
     bandwidth allocation plan for source `s ∈ S^{(t)}`, `(9)` `∑_i f^{(t)}_{s i s} = 0` and `(10)`
     `∑_i f^{(t)}_{s i j} ≤ 1` for all `j ∈ V \ {s}` hold, with the proof deleting a single
     arbitrary incoming arc `(i_k, j)` when `∑_i f^{(t)}_{s i j} ≥ 2`. Neither claim holds from the
     stated constraints `(4)`–`(8)` alone:
     1. Without assuming that active nodes are reachable from source `s` (or excluding flows on
        components/cycles containing `s`), cycles entering `s` satisfy all constraints and can be
        optimal or even forced by `E^{(t)}`, violating `(9)`.
     2. Under 95th-percentile billing (`p = 20`), dropping peak slots can leave a plan with
        destination in-degree `2` at optimal cost `0`, violating `(10)` as a property of arbitrary
        optimal plans; moreover, deleting a single incoming edge `(i_k, j)` in isolation can
        leave intermediary node `i_k ∉ D^{(t)}_s` with incoming flow exceeding outgoing flow,
        breaking `(8)`.
   - *Counterexamples*:
     - `Papers.arxiv_2203_06725.exists_optimal_nba_violating_zeroSourceInDegree`: on `V = Fin 3`,
       `p = 1`, complete loopless `E^{(0)}`, `S^{(0)} = {0}`, `D^{(0)}_0 = {1, 2}`, all unit
       weights/prices `1` and capacities `10`, the directed 3-cycle `0 → 1 → 2 → 0` is both
       `IsNbaOptimal` and `IsNbaIpOptimal` (`nbaTotalCost = 3`) while `∑ i, f 0 0 i 0 = 1 ≠ 0`.
     - `Papers.arxiv_2203_06725.exists_unique_optimal_nba_violating_zeroSourceInDegree`: on
       `V = Fin 4`, `p = 1`, `E^{(0)} = {(0,1), (1,0), (2,3)}`, `S^{(0)} = {0}`, `D^{(0)}_0 = {3}`,
       a feasible plan exists (`IsNbaIpFeasible`) and every `IsNbaFeasible` (hence every optimal and
       IP-optimal) plan has `f 0 0 1 0 = 1`, showing `(9)` fails even existentially without
       reachability.
     - `Papers.arxiv_2203_06725.exists_optimal_nba_violating_atMostOneInDegree`: on `V = Fin 3`,
       `p = 20`, `S^{(0)} = {0}`, `D^{(0)}_0 = {2}`, `S^{(t)} = ∅` for `t > 0`, the plan with
       slot-`0` arcs `{(0,1), (1,2), (0,2)}` is `IsNbaOptimal` (`nbaTotalCost = 0`) with
       `∑ i, f 0 0 i 2 = 2 > 1`, and deleting `(1, 2)` breaks flow conservation at node `1`
       (`¬ IsNbaFeasible`).
   - *Adjusted formulations*:
     - `Papers.arxiv_2203_06725.exists_nbaIpFeasible_subplan_of_isNbaFeasible` proves
       unconditionally (without reachability hypotheses) that every `IsNbaFeasible` plan dominates a
       subplan `f' ≤ f` satisfying `IsNbaIpFeasible`, `∑ i, f' t s i j ≤ 1` (`HasAtMostOneInDegree`),
       and `nbaTotalCost u w f' ≤ nbaTotalCost u w f`, establishing equality of the Section 3.1 and
       Section 3.2 optimal objectives (`nbaIpOptimal_cost_eq_nbaOptimal_cost`).
     - `Papers.arxiv_2203_06725.exists_rootedTree_subplan_of_routesDestsFromSource` proves that
       whenever `f` routes every active source `s` to its nonempty destination set `D^{(t)}_s`, a
       subplan `f' ≤ f` exists satisfying `IsNbaIpFeasible`, both `(9)` (`HasZeroSourceInDegree`)
       and `(10)` (`HasAtMostOneInDegree`), active source-reachability (`IsSourceReachablePlan`),
       and `nbaTotalCost u w f' ≤ nbaTotalCost u w f`.

2. **Proposition 1 and Proposition 2 (Section 3.2, `main.tex:308–341`)**:
   - *Discrepancy*: Both propositions state that for an arbitrary bandwidth allocation plan, the
     active allocation digraph `G_s^{(t)} = (V_s^{(t)}, E_s^{(t)})` has no cycle (in `G_s^{(t)}`
     or its underlying undirected graph) and is therefore a directed tree. Even for an
     `IsNbaIpOptimal` plan satisfying both `(9)` and `(10)`, the constraints allow isolated directed
     cycles or disconnected forest components disjoint from source `s`.
   - *Counterexamples*:
     - `Papers.arxiv_2203_06725.exists_optimal_nbaIp_cycle_despite_inDegree_bounds`: on
       `V = Fin 5`, `p = 20`, `S^{(0)} = {0}`, `D^{(0)}_0 = {4}`, complete loopless `E^{(0)}`, the
       plan with slot-`0` arcs `{(0,4), (1,2), (2,3), (3,1)}` is `IsNbaIpOptimal` (`nbaTotalCost = 0`)
       and satisfies both `HasZeroSourceInDegree` and `HasAtMostOneInDegree`, yet `nbaActiveDigraph`
       contains the 3-cycle `1 → 2 → 3 → 1`.
     - `Papers.arxiv_2203_06725.exists_unique_optimal_nbaIp_disconnected_despite_inDegree_bounds`:
       on `V = Fin 4`, `p = 1`, `E^{(0)} = {(0,1), (2,3)}`, `S^{(0)} = {0}`, `D^{(0)}_0 = {1, 3}`,
       every `IsNbaIpFeasible` (hence unique `IsNbaIpOptimal`) plan satisfies both
       `HasZeroSourceInDegree` and `HasAtMostOneInDegree` and forms a rooted forest, yet its active
       underlying undirected graph is disconnected (`¬ IsRootedTree`).
   - *Adjusted formulations*:
     - Under `IsBinaryPlan`, `HasZeroSourceInDegree`, `HasAtMostOneInDegree`, and
       `IsSourceReachablePlan`, `Papers.arxiv_2203_06725.isRootedForest_nbaActiveDigraph` and
       `isAcyclic_toSimpleGraphInclusive_nbaActiveDigraph` prove that `nbaActiveDigraph f t s` is
       an acyclic rooted forest (with acyclic underlying simple graph), and adding `1 ≤ ∑ j, f t s s j`
       yields `isRootedTree_nbaActiveDigraph` and `isTree_toSimpleGraphInclusive_nbaActiveDigraph`.

3. **Content Delivery Network recursive egress operator `R` and Remark 1 (Section 4.1, `main.tex:409–426, 445–448`)**:
   - `main.tex:409–418` introduces the recursive egress estimator `R` informally ("estimated layer by
     layer") and writes out its explicit weighted-sum formula when a server's children are edge
     servers (`main.tex:411–413`). The formalization concretely defines `R` as
     `Papers.arxiv_2203_06725.cdnRecursiveEgress` (bottom-up dynamic programming over `G` up to
     `Fintype.card V`), proves the general recursive unfolding `cdnRecursiveEgress_of_not_isSink` on
     acyclic digraphs, and recovers the exact two-layer sum formula in
     `cdnRecursiveEgress_of_children_isSink` / `cdnServerEgress_of_children_isSink`.
   - CDN Remark 1 (`main.tex:445–448`, `one_le_outDegree_root_cdnDeliverySubdigraph`) explicitly
     assumes `[Nontrivial V]` (excluding a 1-server tree where the root is itself an edge server
     with zero server-to-server arcs) and `(customers t).Nonempty` (excluding empty customer sets
     where `cdnDeliverySubdigraph` has no arcs).

4. **LVDN/RTCN role disjointness and Remark 3 two-stage decomposition (Sections 4.2–4.3, `main.tex:503–504, 559–561, 590–592`)**:
   - `main.tex:503–504, 590–592` separate servers, producers/participants, and viewers using
     disjoint positive-integer ranges; over an abstract node type `U`, these standing role
     assumptions appear explicitly as `Disjoint servers (producers t)`,
     `Disjoint servers (viewers t s)`, and `∀ A ∈ groups t, A ⊆ participants t`
     (`isRtcnFeasible_iff_isLvdnFeasible`).
   - Because `lvdnAvail` permits arbitrary distinct-node pairs in `V^{(t)}` (`main.tex:506`),
     decomposing an arbitrary `IsLvdnFeasible` plan `f` into Step 1 access links and Step 2
     server-to-server routing (`exists_twoStageDecomposition_of_isLvdnFeasible`, Remark 3 at
     `main.tex:559–561`) explicitly assumes the 3-tier arc-architecture hypothesis `harch`
     restricting active arcs to producer-to-server, server-to-server, and server-to-viewer links
     (ruling out auxiliary server-to-producer arcs that would alter the reduced server flow
     balance).

5. **Cloud-WAN-BA lower-bound parameterization (Section 4.4, `main.tex:695, 727`)**:
   - `IsCloudWanFeasible` directly encodes `f^{(t)}_{ij} ∈ ℤ⁺` (`1 ≤ f t i j`) as written in
     `main.tex:695, 727`, while `isCloudWanFeasible_iff_isCloudWanNonnegFeasible_sub_one` and
     `cloudWanRelaxationPolytope ℓ d c` also parameterize the lower bound `ℓ : ℤ` to cover both the
     positive-integer relaxation (`ℓ = 1`) and its shifted nonnegative counterpart (`ℓ = 0`).

## Source & Attribution

- **Title**: *Network Bandwidth Allocation Problem For Cloud Computing*
- **Author(s)**: Changpeng Yang, Jintao You, Xiaoming Yuan, Pengxiang Zhao
- **Copyright**: Copyright © 2022 Changpeng Yang, Jintao You, Xiaoming Yuan, Pengxiang Zhao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.06725 (`arXiv:2203.06725v1`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized statements and proofs in this package are verified **under standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, zero extra axioms, and zero open
conjectures.

- **Exact formalized scope**: Covers every formal mathematical model, observation, proposition, and
  remark in the compiled preprint (`arXiv:2203.06725v1`, `main.tex`
  Sections 1–5):
  - 95th-percentile ISP billing (`percentile95`) via finite order statistics (`TauCeti.orderStatistic`)
    at sorted index `p - 1 - p / 20`, including non-convexity (`not_convexOn_percentile95`) and
    monotonicity under arc deletion;
  - Initial NBA and integer programming formulations (`IsNbaFeasible`, `IsNbaOptimal`,
    `IsNbaIpFeasible`, `IsNbaIpOptimal`) and finite attainment;
  - Amended versions of Observation 1 and Propositions 1–2 (plus compiling counterexamples
    documenting missing source-reachability and joint-deletion hypotheses; see `## Formalization Notes`);
  - Complete formulations, finite attainment, tree/billing reductions, and non-degenerate finite
    witnesses for `CDN-BA`, `LVDN-BA`, `RTCN-BA`, and `Cloud-WAN-BA`;
  - Full proof of Proposition 3 (Schrijver's integrality theorem for basic solutions of totally
    unimodular integer systems), total unimodularity of the `Cloud-WAN-BA` constraint and slack
    matrices, and extreme-point integrality / integer-hull exactness of `cloudWanRelaxationPolytope`.
- **Omitted non-formal prose**: Background literature surveys (Section 2) and empirical/heuristic
  solver outlook remarks (Section 5, e.g., GNNs and commercial solvers) contain no formal
  definitions or theorems.

## Module Structure

| Source section | Lean module | Key formalized content |
|:--- |:--- |:--- |
| Sections 1–2, 3.1–3.2 | `Papers/arxiv_2203_06725/BandwidthModel.lean` | `percentile95`, `IsNbaFeasible`, `IsNbaIpFeasible`, `nbaPlanDigraph`, `nbaActiveDigraph`, multicast benchmark |
| Section 3.1–3.2 (Obs. 1, Props. 1–2) | `Papers/arxiv_2203_06725/AllocationTrees.lean` | Subplan reductions, IP objective equivalence, `IsRootedForest`/`IsRootedTree` proofs, counterexamples |
| Sections 4.1–4.3 | `Papers/arxiv_2203_06725/CloudScenarios.lean` | `CDN-BA` (`cdnRecursiveEgress`, Remarks 1–2), `LVDN-BA` (billing reduction, Remark 3), `RTCN-BA` (peer equivalence) |
| Sections 4.1–4.3 (Witnesses) | `Papers/arxiv_2203_06725/ScenarioWitnesses.lean` | Non-degenerate finite witnesses for `CDN-BA`, `LVDN-BA`, and `RTCN-BA` |
| Section 4.4 (Prop. 3) | `Papers/arxiv_2203_06725/CloudWanUnimodularity.lean` | `Cloud-WAN-BA`, basic-solution TU integrality, `cloudWanSlackMatrix` TU, relaxation integer hull, `Fin 2` benchmark |
| Discrepancies & repairs | `## Formalization Notes` | Statement discrepancies, counterexamples, and clarified hypotheses across Sections 3–4 |
