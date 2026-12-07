# Phase Transition in Count Approximation by Count-Min Sketch with Conservative Updates

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 (`v4.36.0`) formalization of Éric Fusy and Gregory Kucherov,
*"Phase transition in count approximation by Count-Min sketch with conservative updates"*
(`arXiv:2203.15496`, DOI `10.1007/978-3-031-30448-4_17`), proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorems.

## Source & Attribution

- **Title**: *Phase transition in count approximation by Count-Min sketch with conservative updates*
- **Author(s)**: Éric Fusy, Gregory Kucherov
- **Copyright**: Copyright © 2022 Éric Fusy, Gregory Kucherov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.15496 (`arXiv:2203.15496v2`); DOI: https://doi.org/10.1007/978-3-031-30448-4_17
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Libraries Used

- **Mathlib**: `SimpleGraph`, `SimpleGraph.IsTree`, `Finset`, `Filter.Tendsto`, `Real.exp`,
  `Real.log`, `ENat`, `Nat.choose`, `tsum`, and real analysis.
- **TauCeti**: `TauCeti.UniformHypergraph` (`TauCeti.Combinatorics.Hypergraph.Basic`).
- **Cslib** & **CslibFrontier**:
  - `CslibFrontier.DataStructure.CountMin.Basic` (`Cslib.DataStructure.CountMin.CountMinSketch`)
  - `CslibFrontier.DataStructure.CountMin.Probability` (`Cslib.DataStructure.CountMin.dens_estimate_error_le`, `Cslib.Probability.PMF.uniformOfFintype`)
  - `CslibFrontier.DataStructure.CountMin.LinearHash` (`Cslib.DataStructure.CountMin.indexedHash`, `isTwoUniversal_indexedHash`, used in the Theorem 1 non-vacuity witness)
- **PaperLib**:
  - `PaperLib.Combinatorics.Hypergraph.MultiHypergraph` (`MultiHypergraph`, `SimpleGraph.toMultiHypergraph`, `MultiHypergraph.IsConnected`, `MultiHypergraph.degree`, `MultiHypergraph.IsSubhypergraph`, `MultiHypergraph.stripStep`, `MultiHypergraph.kCore`)
  - `PaperLib.Combinatorics.Hypergraph.Cut`
  - `PaperLib.Combinatorics.SimpleGraph.CayleyDegree` (Cayley's formula `s^(s-2)` for labeled trees)

## Module Overview

All declarations live inside `namespace Papers.arxiv_2203_15496` and are re-exported by
[`Papers/arxiv_2203_15496.lean`](Papers/arxiv_2203_15496/).

| Module | Contents |
| :--- | :--- |
| `Defs.lean` | Theorem 1 (`countMin_cormode_muthukrishnan`), single-array CM/CU comparison, marked & unmarked hypergraph CU-process, Lemma 1, Lemma 8, finite probability models (`N`-uniform, `N`-balanced, Erdős–Rényi hypergraphs `H^k_{n,m}`), and regular Count-Min balanced counters. |
| `Concentration.lean` | Doob–Hoeffding maximal inequality for occurrence counts (`doob_hoeffding_occCount`, `doob_hoeffding_uniformModel`), fiber-splitting bijection, balanced-event probability lower bound, and `N`-uniform to `N`-balanced transfer. |
| `SubsequenceLaws.lean` | Induced subsequence distribution of the `N`-balanced model (`balancedModelProb_filter_eq`), binomial Chebyshev concentration (`binomial_chebyshev_finsetProb`), and `N`-uniform subsequence transfer (`uniform_filterSeq_transfer`). |
| `PeelingAndTrees.lean` | Marked hypergraph peeling levels and peelability, Lemma 3 (`dv_event_implies_marked`, `dv_event_implies_graph`), Lemma 5 (`marked_peelable_concentration`, `marked_peelable_counter_tendsto_{uniform,balanced}`), Lemma 2 (`tree_counter_concentration`), and Lemma 4 (`tree_{balanced,uniform}_relError_tendsto`). |
| `DescendantHypergraph.lean` | Hypergraph distance balls `B_H(v, r)`, descendant set `D_v`, descendant marked hypergraph `H_v`, Lemma 6 (`descendantHypergraph_peelable`, `descendantHypergraph_connected`), and Remark 1 (`descendantSet_subset_ball`, `descendantHypergraph_verts_subset_ball`). |
| `DualComplete.lean` | Complete `r`-uniform hypergraph `K_{n,r}` and its dual `K'_{n,r}` (`K'_n` for `r = 2`), Lemma 10 (`dualCompleteUniform_minEdges_and_step`, `dualComplete_minEdges_and_step`), and Theorem 4 (`dualComplete_counter_and_relError_{uniform,balanced}`, `dualCompleteUniform_counter_and_relError_{uniform,balanced}`). |
| `CombinatorialLimits.lean` | Hypergraph binomial-ratio limits, Abel's binomial identity (`abel_binomial_identity`), rooted/unrooted tree generating functions, subcritical tree edge fraction, and supercritical tree excess positivity. |
| `RandomGraphAsymptotics.lean` | Isolated tree components in `G_{n, ⌊λn⌋}`, first/second factorial moments and concentration (`treeCompCount_tendsto_in_prob`), subcritical bounded-tree edge coverage (`erGraph_subcritical_edge_in_bounded_tree`), and supercritical linear cyclic excess (`erGraph_supercritical_cyclic_excess`). |
| `RandomHypergraphPeeling.lean` | Peelability threshold `λ_k` (`peelabilityThreshold`), peeling survival recursion (`peelSurvProb_tendsto_zero`), and bounded Galton–Watson hypertrees (`BoundedHypertree`, `exists_R_D_gwDie_gt`). |
| `OrderedEmbeddings.lean` | Strictly `<`-ordered embeddings of `BoundedHypertree` into `Fin n` and exact symmetry-factor counting (`card_validEmb_mul_symFactor`). |
| `RandomHypergraphBounds.lean` | Lemma 7 (`molloy_peeling_level_bounded`), expected neighborhood ball size (`expect_ball_card_le`), uniform ball-size tail (`ball_card_tail_le`), and Cauchy–Schwarz degree-bias transfer (`prob_randomEdgeVertex_le_sqrt`). |
| `Relabeling.lean` | Relabeling invariance of marked CU-processes, uniform `N_0` bounds over bounded-size peelable marked hypergraphs, and ambient-free subhypergraph CU relative-error bounds (`subhypergraph_{balanced,uniform}_relError_le`). |
| `SubcriticalRegime.lean` | Theorem 2 (`subcritical_relError_balanced`, `subcritical_relError_uniform`) for all `k ≥ 2` and `0 < λ < λ_k`. |
| `PhaseTransition.lean` | Lemma 9 (`sum_relError_ge_half_excess`, `simpleGraph_sum_relError_ge_half_excess`), Theorem 3 (`supercritical_avgRelError_balanced_det`, `supercritical_avgRelError_balanced`), Section 4.1 regular Count-Min limit (`cm_balanced_relError_eq_min_deg_sub_one`, `cm_random_edge_nonzero_error_tendsto`), and joint non-vacuity witnesses (`nonvacuity_theorem1`–`4`). |

## Correspondence with Source Paper (`arXiv:2203.15496`)

Every compiled mathematical theorem, lemma, remark, and analytical comparison in
`main.tex` is formalized in `namespace Papers.arxiv_2203_15496`:

| Paper item (`main.tex` lines) | Lean declaration(s) in `Papers.arxiv_2203_15496` | Notes |
| :--- | :--- | :--- |
| Theorem 1 (`\label{countmin}`, 159–162) | `countMin_cormode_muthukrishnan` | Cormode–Muthukrishnan `(ε, δ)` guarantee via `CslibFrontier`. |
| Section 2 CU vs CM bounds (168–176) | `cuArrayRun_le_cmArrayRun`, `cuArrayEstimate_le_cmArrayEstimate`, `count_le_cuArrayEstimate` | Exact single-array conservative update monotonicity and overestimation bounds. |
| Lemma 1 (`\label{lem:observation}`, 240–247) | `exists_inc_edge_counter_eq`, `graph_no_strict_local_max` | Every non-isolated vertex matches an incident edge counter; no strict local maximum for `k = 2`. |
| Theorem 2 (`\label{theo:subcriti}`, 269–272) | `subcritical_relError_balanced`, `subcritical_relError_uniform` | Subcritical `R_e^{(N)} = o(1)` w.h.p. as `n, N → ∞` for all `k ≥ 2` and `0 < λ < λ_k`. |
| Section 4.1 regular CM remark (275–279) | `cm_balanced_counter_eq_mul_deg`, `cm_balanced_relError_eq_min_deg_sub_one`, `cm_random_edge_nonzero_error_tendsto` | Exact regular CM error `min_i deg(v_i) - 1` and convergence of `P(R̃_e > 0)` to `(1 - e^{-kλ})^k`. |
| Theorem 3 (`\label{theo:supercrit}`, 290–293) | `supercritical_avgRelError_balanced_det`, `supercritical_avgRelError_balanced` | Supercritical `err_N(G_{n, ⌊λn⌋}) ≥ f(λ) > 0` w.h.p. for `k = 2`, `λ > 1/2`, all `N ≥ 1`. |
| Lemma 2 (`\label{prop:cv}`, 524–530) | `tree_counter_concentration` | Sub-Gaussian maximal concentration `max_{t ≤ Nm} |c_v(t) - t/m|` on any finite tree. |
| Lemma 3 (`\label{lem:dv}`, 562–566) | `dv_event_implies_marked`, `dv_event_implies_graph` | Deterministic trajectory event implication for inductive peeling-level concentration. |
| Lemma 4 (`\label{prop:tree_N_uniform}`, 588–590) | `tree_balanced_relError_tendsto`, `tree_uniform_relError_tendsto` | `R_e^{(N)} = o(1)` w.h.p. as `N → ∞` on any fixed tree in both models. |
| Lemma 5 (`\label{prop:cvH}`, 639–648) | `marked_peelable_concentration`, `marked_peelable_counter_tendsto_uniform`, `marked_peelable_counter_tendsto_balanced` | Sub-Gaussian maximal concentration and `c_v^{(N)} / N → 1` on connected peelable marked hypergraphs. |
| Lemma 6 (`\label{lem:Hv}`, 652–656) | `descendantHypergraph_peelable`, `descendantHypergraph_connected` | Descendant marked hypergraph `H_v` is peelable and connected. |
| Remark 1 (`\label{rk:shell_ball}`, 663–667) | `descendantSet_subset_ball`, `descendantHypergraph_verts_subset_ball` | `D_v ⊆ B_H(v, i)` and `V(H_v) ⊆ B_H(v, i + 1)` when `v` has peeling level `i`. |
| Lemma 7 (`\label{lem:I}`, 669–672) | `molloy_peeling_level_bounded` | Self-contained proof of Molloy's bounded peeling-level theorem for `k ≥ 3`, `0 < λ < λ_k`. |
| Lemma 8 (`\label{lem:monoton}`, 674–681) | `cu_monotone_subhypergraph` | Subhypergraph monotonicity `c_v ≤ c'_v` on `W` via marked-vertex upper dominance. |
| Lemma 9 (`\label{lem:excess}`, 711–714) | `sum_relError_ge_half_excess`, `simpleGraph_sum_relError_ge_half_excess` | Deterministic lower bound `∑_{e ∈ E} R_e^{(N)} ≥ (|E| - |V|) / 2` in the `N`-balanced model. |
| Lemma 10 (`\label{lem:complete}`, 760–766) | `dualCompleteUniform_minEdges_and_step`, `dualComplete_minEdges_and_step` | Minimum-edge cardinality `≥ r` (`≥ 2` for `K'_n`) and exact step-by-step increment law. |
| Theorem 4 (`\label{theo:dual_complete}`, 782–785, 805–810) | `dualComplete_counter_and_relError_uniform`, `dualComplete_counter_and_relError_balanced`, `dualCompleteUniform_counter_and_relError_uniform`, `dualCompleteUniform_counter_and_relError_balanced` | Convergence of `c_v^{(N)}/N → n/(n - r + 1)` and `R_e^{(N)} → (r - 1)/(n - r + 1)` on `K'_{n,r}` (and `K'_n` for `r = 2`) in both models. |

Sections 4.2 and 7 of the paper are simulation studies (non-uniform Zipf experiments and empirical
histograms) containing no formal mathematical claims; the paper's open conjectures (supercritical
lower bound for `k ≥ 3` and general `err_N → 0` convergence in the subcritical regime) are noted
in the paper as open and are not axiomatized.

## Implementation Notes

- **Zero-occurrence guard in the `N`-uniform model**: in `tree_uniform_relError_tendsto`,
  `dualCompleteUniform_counter_and_relError_uniform`, and `subcritical_relError_uniform`, the
  high-probability event explicitly conjoins `0 < occCount seq (N * |E|) e` with the relative-error
  bound, ensuring `relError = (c_e - o_e) / o_e` never depends on Lean's `x / 0 = 0` totalization.
- **Degree-bias transfer (`main.tex:699`)**: when selecting a uniformly random vertex `v` of a
  uniformly random edge `e` in `H^k_{n, ⌊λn⌋}`, the marginal distribution of `v` is uniform on
  `Fin n`, while the joint pair `(H, v)` weights each vertex proportionally to `deg_H(v) / (kM)`.
  We formalize this transfer unconditionally via Cauchy–Schwarz (`prob_randomEdgeVertex_le_sqrt`),
  bounding the edge-endpoint failure probability by `√(n/(kM) + 1) · √P_{(H,v)}(A)`.
- **Unconditional self-contained external ingredients**: both Lemma 7 (Molloy's bounded peeling
  level for `k ≥ 3`, `0 < λ < λ_k`) and the supercritical linear cyclic excess bound for `k = 2`,
  `λ > 1/2` (via deleting isolated trees of size `≤ K` and applying Abel's tree generating-function
  identity together with second-moment concentration) are proved directly from first principles
  under standard Lean axioms, without introducing any megatheorems.
- **Joint non-vacuity witnesses**: `PhaseTransition.lean` provides unconditional non-degenerate
  witnesses (`nonvacuity_theorem1` through `nonvacuity_theorem4`) instantiating Theorems 1–4 on
  concrete objects (a 2-universal `indexedHash` family from `CslibFrontier`, `k = 2, λ = 1/4`,
  `k = 3, λ = λ_3 / 2`, `λ = 1 > 1/2`, and `K'_3`).
