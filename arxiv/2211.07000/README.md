# Online Correlation Clustering for Dynamic Complete Signed Graphs (`arXiv:2211.07000`)

Lean 4 (`v4.36.0`) formalization of Ali Shakiba, *"Online Correlation Clustering for Dynamic Complete Signed Graphs"* (`arXiv:2211.07000`, 2022).

All sound definitions, structural edge-flip lemmas and propositions, sparsified-graph locality results, offline and local-update Word-RAM complexity theorems, and vertex addition/deletion complexity theorems from `arXiv:2211.07000` are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Two key clustering-maintenance claims (`lem:flip:sign:prune:state:space` and `thm:cluster:maintain:flip:sign`) are refuted on a concrete 12-vertex signed graph satisfying all standing hypotheses, and the two downstream theorems that strictly depend on them (`thm:result:flip:sign:complexity` and `thm:result`) are omitted rather than formalized conditionally (see [Refuted Key Results](#refuted-key-results) and [Formalization Notes](#formalization-notes)).

## Source & Attribution

- **Title**: *Online Correlation Clustering for Dynamic Complete Signed Graphs*
- **Author(s)**: Ali Shakiba
- **Copyright**: Copyright © 2022 Ali Shakiba (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.07000 (`arXiv:2211.07000`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

- **`lem:flip:sign:prune:state:space`** (`main.tex:474-477`, `arXiv:2211.07000`): Disproved by `Papers.arxiv_2211_07000.disproof_lem_flip_sign_prune_state_space` and `Papers.arxiv_2211_07000.not_lem_flip_sign_prune_state_space` on the 12-vertex graph `counterexampleGraph` at $\varepsilon = 9/20$ (standing-hypothesis non-vacuity witness: `Papers.arxiv_2211_07000.counterexample_standing_hypotheses`, verifying `0 < ε`, `ε < 1`, and positive degree `≥ 5` at every vertex). A pre-flip cluster $C \subseteq V \setminus S$ can still merge with a vertex $x \in S$ across a boundary edge $\{x, w\}$ ($x \in S$, $w \in C$) whose $\varepsilon$-agreement already held before the flip when $x$ transitions from $\varepsilon$-light to $\varepsilon$-heavy.
- **`thm:cluster:maintain:flip:sign`** (`main.tex:491-494`, `arXiv:2211.07000`): Disproved in both flip directions by `Papers.arxiv_2211_07000.disproof_thm_cluster_maintain_flip_sign_neg_to_pos`, `Papers.arxiv_2211_07000.disproof_thm_cluster_maintain_flip_sign_pos_to_neg`, and `Papers.arxiv_2211_07000.disproof_thm_cluster_maintain_flip_sign` on `counterexampleGraph` (and its post-flip graph) at $\varepsilon = 9/20$. On a $-$ to $+$ flip, `MaintainClusteringAfterFlipSign` copies clusters disjoint from $S$ verbatim and misses boundary merges between $S$ and $V \setminus S$; on a $+$ to $-$ flip, splitting only deletes lost intra-$S$ edges and misses lost boundary edges between $S$ and $V \setminus S$.

Downstream results not formalized (depend on refuted `lem:flip:sign:prune:state:space` and `thm:cluster:maintain:flip:sign`): `thm:result:flip:sign:complexity` (`main.tex:197-200`, which combines `thm:flip:edge:time:complexity:updating:g:plus` and `thm:cluster:maintain:flip:sign` in `FlipSign`, Algorithm 5) and `thm:result` (`main.tex:82-90`, which asserts exact equivalence of `OnlineCorrelationClustering`, Algorithm 2, with `Baseline` across all operations including `FlipSign`). All sound component complexity theorems of `thm:result` (`thm:offline:corr:clustering:complexity:time:space`, `thm:flip:edge:time:complexity:updating:g:plus`, and `thm:result:vertex:add:del:complexity`) are formalized and proved unconditionally below.

## Formalization Notes

1. **Omitted endpoint exclusion $w \notin \{u, v\}$ in three $-$ to $+$ non-neighbor statements (`arXiv:2211.07000`, `main.tex:222, 242-246, 531`):**
   - `lem:case:n:to:p:delta` part (5) (`main.tex:531`), `lem:case:n:to:p:eps:agreement` part (4) (`main.tex:222`), and `prop:eps:agreement:status:n:to:p:rest` (`main.tex:242-246`) quantify over $w \notin N_{G^+_{t-1}}(u) \cup N_{G^+_{t-1}}(v)$ and an edge $\{x, w\} \in E^+_t$ without excluding $w \in \{u, v\}$. When $\{u, v\}$ flips from $-$ to $+$, taking $w = u$ and $x = v$ satisfies $w \notin N_{G^+_{t-1}}(u) \cup N_{G^+_{t-1}}(v)$ (since $G^+$ is loopless and $\{u, v\} \notin E^+_{t-1}$), yet $\{x, w\} = \{u, v\}$ is a newly created positive edge whose symmetric-difference count and $\varepsilon$-agreement status change.
   - Compiling counterexamples under all standing hypotheses: `Papers.arxiv_2211_07000.disproof_lem_case_n_to_p_delta_part5`, `Papers.arxiv_2211_07000.disproof_lem_case_n_to_p_eps_agreement_part4`, and `Papers.arxiv_2211_07000.disproof_prop_eps_agreement_status_n_to_p_rest`.
   - Sharp repairs under the intended exclusion $w \notin S = N_{G^+_{t-1}}(u) \cup N_{G^+_{t-1}}(v) \cup \{u, v\}$: `Papers.arxiv_2211_07000.lem_case_n_to_p_delta_5_repaired`, `Papers.arxiv_2211_07000.lem_case_n_to_p_eps_agreement_4_repaired`, and `Papers.arxiv_2211_07000.prop_eps_agreement_status_n_to_p_rest_repaired`. Note that the corresponding $+$ to $-$ statements (`lem:case:p:to:n:delta` (4), `lem:case:p:to:n:eps:agreement` (4), `prop:eps:agreement:status:p:to:n:rest`) hold literally as stated because $\{u, v\} \in E^+_{t-1}$ already implies $u, v \in N_{G^+_{t-1}}(u) \cup N_{G^+_{t-1}}(v)$.

2. **Pseudocode and Table 1 boundary discrepancies in `UpdateG+NegativeToPositive` (Alg. 3, `main.tex:374-378, 388`), `UpdateG+PositiveToNegative` (Alg. 6, `main.tex:644-653`), and Table 1 (`main.tex:270-272`):**
   - Algorithm 3 line 388 checks $\le \varepsilon$ instead of strict $< \varepsilon$ as in Definition 1 (`eq:eps:agreement`, `main.tex:114`), which disagrees on exact boundary instances (`Papers.arxiv_2211_07000.disproof_alg3_line388_boundary`).
   - Algorithm 3 lines 374–378 evaluate the pre-flip degree-comparison guards of `lem:case:n:to:p:eps:agreement` (2)/(3) on post-flip degrees $H^+$ after `deg(u)` has already increased by 1, misrouting the equality case $\deg_{G^+}(x) = \deg_{G^+}(w)$ (`Papers.arxiv_2211_07000.disproof_alg3_postflip_guard`).
   - Algorithm 6 lines 644–653 and Table 1 (`main.tex:270-272`) place the $+$ to $-$ non-increasing case (`lem:case:p:to:n:eps:agreement` (2), $w \notin N_{G^+}(y)$ and $\deg(x) \le \deg(w)$) inside the `f.Agree = True` branch rather than the `f.Agree = False` branch, which can miss edges that gain $\varepsilon$-agreement (`Papers.arxiv_2211_07000.disproof_alg6_missed_lemma2`).
   - The verified Word-RAM procedure `Papers.arxiv_2211_07000.updateLightnessAfterFlipProg` avoids these branch omissions by directly invoking `verifyEdgeProg` (Algorithm 4) with strict $< \varepsilon$ on every incident edge of $u$ and $v$ in $H^+[S]$ while staying within the same $O((\deg_{G^+}(u) + \deg_{G^+}(v))^2)$ time and $O(\deg_{G^+}(u) + \deg_{G^+}(v))$ working-memory bounds.

3. **Boundary merges in clustering maintenance (`arXiv:2211.07000`, `main.tex:463-494`):**
   - `lem:flip:sign:change:sparsified:graph` (`main.tex:463-472`) holds faithfully (`Papers.arxiv_2211_07000.lem_flip_sign_change_sparsified_graph`): only edges with at least one endpoint in $S$ can change membership in $\widetilde{G^+}$. Moreover, boundary edges with one endpoint in $S$ and one endpoint in $V \setminus S$ genuinely can appear or disappear (`Papers.arxiv_2211_07000.lem_flip_sign_change_sparsified_graph_sharp`).
   - Consequently, pruning clusters disjoint from $S$ (`lem:flip:sign:prune:state:space`, `main.tex:474-477`) and `MaintainClusteringAfterFlipSign` (`thm:cluster:maintain:flip:sign`, `main.tex:491-494`) fail at such boundary edges on the 12-vertex witness satisfying all standing hypotheses (`Papers.arxiv_2211_07000.counterexample_standing_hypotheses`), as established by `Papers.arxiv_2211_07000.disproof_lem_flip_sign_prune_state_space`, `Papers.arxiv_2211_07000.not_lem_flip_sign_prune_state_space`, `Papers.arxiv_2211_07000.disproof_thm_cluster_maintain_flip_sign_neg_to_pos`, `Papers.arxiv_2211_07000.disproof_thm_cluster_maintain_flip_sign_pos_to_neg`, and `Papers.arxiv_2211_07000.disproof_thm_cluster_maintain_flip_sign`. A sound 2-hop pruning replacement (clusters disjoint from $S \cup N_{G^+}(S)$ remain unchanged) is proved in `Papers.arxiv_2211_07000.lem_flip_sign_prune_two_hop`.

## Modules & Main Results

Root entry point: `Papers/arxiv_2211_07000.lean` (exports all eight submodules under `namespace Papers.arxiv_2211_07000`).

| Source item (`main.tex`) | Lean declaration(s) | Status |
| :--- | :--- | :--- |
| Complete signed graph, Eq. (1) cost (`main.tex:102-109`) | `CompleteSignedGraph`, `CompleteSignedGraph.negGraph`, `correlationClusteringCost` (`Defs.lean`) | Formalized |
| Def. 1 / Eq. (2) $\varepsilon$-agreement (`main.tex:110-117`) | `nonAgreement`, `IsEpsAgreement`, `agreeCount` (`Defs.lean`) | Formalized |
| Def. 2 / Eq. (3) $\varepsilon$-light / heavy (`main.tex:120-127`) | `IsEpsLight`, `IsEpsHeavy`, `isEpsLight_iff_div_lt`, `isEpsLight_iff_pos_deg_and_div_lt` (`Defs.lean`) | Formalized |
| Alg. 1 `CorrelationClustering` (`main.tex:130-143`) | `sparsifiedGraph`, `offlineClustering` (`Defs.lean`); `offlineCCProg` (`ComplexityOffline.lean`) | Formalized |
| `thm:offline:corr:clustering:complexity:time:space` (`main.tex:187-190`) | `thm_offline_corr_clustering_complexity_time_space` (`ComplexityOffline.lean`), `exists_csr_state` (`CSRSubroutines.lean`) | Proved |
| `lem:case:n:to:p:delta` (1)–(5) (`main.tex:523-534`) | `lem_case_n_to_p_delta_1..4`, `disproof_lem_case_n_to_p_delta_part5`, `lem_case_n_to_p_delta_5_repaired` (`EdgeFlipAnalysis.lean`) | Proved (part 5 repaired) |
| `lem:case:n:to:p:eps:agreement` (1)–(4) (`main.tex:210-224`) | `lem_case_n_to_p_eps_agreement_1..3c`, `disproof_lem_case_n_to_p_eps_agreement_part4`, `lem_case_n_to_p_eps_agreement_4_repaired` (`EdgeFlipAnalysis.lean`) | Proved (part 4 repaired) |
| `prop:eps:agreement:status:n:to:p:neigh` (`main.tex:226-241`) | `prop_eps_agreement_status_n_to_p_neigh_1a..2b` (`EdgeFlipAnalysis.lean`) | Proved |
| `prop:eps:agreement:status:n:to:p:rest` (`main.tex:242-246`) | `disproof_prop_eps_agreement_status_n_to_p_rest`, `prop_eps_agreement_status_n_to_p_rest_repaired` (`EdgeFlipAnalysis.lean`) | Repaired |
| `lem:case:p:to:n:delta` (1)–(4) (`main.tex:570-580`) | `lem_case_p_to_n_delta_1..4` (`EdgeFlipAnalysis.lean`) | Proved |
| `lem:case:p:to:n:eps:agreement` (1)–(4) (`main.tex:277-291`) | `lem_case_p_to_n_eps_agreement_1..4` (`EdgeFlipAnalysis.lean`) | Proved |
| `prop:eps:agreement:status:p:to:n:neigh` (`main.tex:293-308`) | `prop_eps_agreement_status_p_to_n_neigh_1a..2b` (`EdgeFlipAnalysis.lean`) | Proved |
| `prop:eps:agreement:status:p:to:n:rest` (`main.tex:309-312`) | `prop_eps_agreement_status_p_to_n_rest` (`EdgeFlipAnalysis.lean`) | Proved |
| `cor:agreecount:not:changing:non:neighbors` (`main.tex:315-318`) | `cor_agreecount_not_changing_non_neighbors` (`EdgeFlipAnalysis.lean`) | Proved |
| `thm:lightness:edge:flip` (`main.tex:328-336`) | `thm_lightness_edge_flip_iff`, `_light`, `_heavy`, `_part3_light_to_heavy`, `_part3_heavy_to_light` (`EdgeFlipAnalysis.lean`) | Proved |
| `thm:flip:edge:time:complexity:updating:g:plus` (`main.tex:346-349`) | `verifyEdgeProg`, `updateLightnessAfterFlipProg` (`LocalFlipSubroutines.lean`); `thm_flip_edge_time_complexity_updating_g_plus`, `exists_localFlipState` (`ComplexityLightnessUpdate.lean`) | Proved |
| Def. 3 $\varepsilon$-critical edge / vertex (`main.tex:441-459`) | `IsEpsCriticalEdge`, `IsEpsCriticalVertex` (`Defs.lean`); `exists_epsCriticalEdge_not_cutEdge`, `exists_epsCriticalVertex_not_cutVertex` (`SparsifiedAndRefutations.lean`) | Formalized |
| `lem:flip:sign:change:sparsified:graph` (`main.tex:463-472`) | `lem_flip_sign_change_sparsified_graph`, `_unchanged`, `_sharp`, `lem_flip_sign_prune_two_hop` (`SparsifiedAndRefutations.lean`) | Proved |
| `lem:flip:sign:prune:state:space` (`main.tex:474-477`) | `disproof_lem_flip_sign_prune_state_space`, `not_lem_flip_sign_prune_state_space` (`SparsifiedAndRefutations.lean`) | Refuted |
| `thm:cluster:maintain:flip:sign` (`main.tex:491-494`) | `maintainClusteringAfterFlipSign`, `disproof_thm_cluster_maintain_flip_sign_neg_to_pos`, `_pos_to_neg`, `disproof_thm_cluster_maintain_flip_sign` (`SparsifiedAndRefutations.lean`) | Refuted |
| `thm:result:flip:sign:complexity` (`main.tex:197-200`) | *(depends on refuted `thm:cluster:maintain:flip:sign`; see `## Refuted Key Results`)* | Downstream of refuted |
| `thm:result` (`main.tex:82-90`) | *(depends on refuted `thm:cluster:maintain:flip:sign`; see `## Refuted Key Results`)* | Downstream of refuted |
| `thm:result:vertex:add:del:complexity` (`main.tex:506-509`) | `offlineClustering_addIsolatedVertex`, `offlineClustering_deleteIsolatedVertex`, `thm_result_vertex_add_complexity`, `thm_result_vertex_del_complexity`, `exists_dynamicVertexState` (`VertexAddDelete.lean`) | Proved |

### Upstream Declarations Reused

- **`Mathlib`**: `SimpleGraph`, `SimpleGraph.neighborFinset`, `SimpleGraph.degree`, `SimpleGraph.edgeFinset`, `SimpleGraph.Reachable`, `SimpleGraph.Walk`, `SimpleGraph.sum_degrees_eq_twice_card_edges`, `Sym2`, `Finset`.
- **`CslibFrontier`**: `Cslib.DataStructure.Memory.Prog`, `Cslib.DataStructure.Memory.State`, `Cslib.DataStructure.Memory.spec`, `Cslib.WordRAM.Realization.memoryCost`, `Cslib.Algorithms.WordRAM.DFS.CSRAt`, `Cslib.Algorithms.WordRAM.DFS.csrOffset` (and frame/cost lemmas from `CslibFrontier.Computability.WordRAM.Realization.ProgFrame`).
