# Distributed Subgraph Finding: Progress and Challenges (`arXiv:2203.06597`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the self-contained mathematical definitions, problem
hierarchies, distributed algorithms, upper bounds, lower bounds, communication barriers,
combinatorial bounds, and open-problem statements presented in Keren Censor-Hillel,
*Distributed Subgraph Finding: Progress and Challenges* (`arXiv:2203.06597v3`, December 2022 revision).

## Source & Attribution

- **Title**: *Distributed Subgraph Finding: Progress and Challenges*
- **Author(s)**: Keren Censor-Hillel
- **Copyright**: Copyright © 2022 Keren Censor-Hillel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.06597v3 (`arXiv:2203.06597v3`, December 2022 revision)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

Because `arXiv:2203.06597` is a survey article, its prose contains both self-contained mathematical
constructions/proofs and high-level citations of external papers whose proofs are explicitly marked
as beyond the scope of the survey (e.g., matrix multiplication, expander decompositions, and quantum
algorithms). This formalization proves **100% of the self-contained mathematical definitions,
algorithms, proofs, lower bounds, barriers, and combinatorial separations** presented in
`main.tex` (`arXiv:2203.06597v3`) unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), and states all **7 numbered Open Problems** (compiled as
Open Problems 2.1–4.2, named `OpenProblem1_*`–`OpenProblem7_*` in Lean) as transparent `Prop`
definitions without axioms. External results that the survey only cites without proof are not
re-proved or axiomatized.

All declarations live in `namespace Papers.arxiv_2203_06597` and are exported by
`Papers/arxiv_2203_06597.lean`.

## Module Overview

| Module | Contents | Source (`main.tex`) |
| :--- | :--- | :--- |
| `Papers/arxiv_2203_06597/Defs.lean` | `LOCAL`, `CONGEST`, `BROADCAST CONGEST`, `CLIQUE`, `BROADCAST CLIQUE` models; `Cslib` broadcast bridge; `CONGEST → CLIQUE` simulation; subgraph finding variants & hierarchy; diamond-graph induced vs. non-induced `C₄` separation | §1 (`L51-74`), §2.2 (`L154`), §4 (`L236`), §5 (`L249-251`) |
| `Papers/arxiv_2203_06597/Locality.lean` | `LOCAL` `O(diam H)` neighborhood-gathering membership listing; matching `Ω(diam H)` path-detection lower bound; naive `O(Δ)`-round `O(log n)`-bit triangle membership listing in `BROADCAST CONGEST`, `CONGEST`, and `CLIQUE` | §1 (`L56-58`), §2 (`L78`) |
| `Papers/arxiv_2203_06597/CongestedClique.lean` | Dolev–Lenzen–Peled 2-round / `2k`-round deterministic `CLIQUE` routing (via Kőnig's bipartite multigraph edge coloring in `TauCeti`); deterministic `CLIQUE` `O(n^{1/3} / log n)` triangle listing and `O_p(n^{1 - 2/p} / log n)` `p`-vertex subgraph & `p`-clique listing | §2.1 (`L85-87`), §3 (`L177-178`), §4 (`L209`) |
| `Papers/arxiv_2203_06597/FourCycleUpper.lean` | Drucker–Kuhn–Oshman deterministic `BROADCAST CONGEST` `4`-cycle detection in `4⌊√n⌋ + 5` rounds with `⌈log₂(n+1)⌉`-bit messages (threshold `T = 2(⌊√n⌋ + 1)` and pigeonhole heavy-neighbor lemma) | §4 (`L220`) |
| `Papers/arxiv_2203_06597/FourCycleLower.lean` | Explicit Erdős `C₄`-free affine-plane graph (`2p²` vertices, `p³` edges); matching Kővári–Sós–Turán upper bound (`Cslib.kovari_sos_turan`); Alice–Bob Set Disjointness reduction (`disjointnessGraph`) + `main.tex:222` counterexample; deterministic and public-coin randomized `Ω(√N / B)` `CONGEST` lower bounds via `Cslib.Communication` | §4 (`L222`) |
| `Papers/arxiv_2203_06597/BarriersAndVariants.lean` | 2-party vertex-bipartition triangle detection barrier (`≤ 2` bits); graph arboricity (`A ≤ Δ`, `|E(G)| ≤ A(|V|-1)`) and star-graph separation (`A = 1`, `Δ = m`); formal statements of Open Problems 2.1–4.2 (`OpenProblem1_*`–`OpenProblem7_*`); non-degenerate joint non-vacuity witnesses | §2.1 (`L100-105`, `L115` fn. 2), §2.2 (`L160-172`), §3 (`L188-202`), §4 (`L213-216`, `L224`, `L231-234`) |

## Main Formalized Theorems & Definitions

| Source location (`main.tex`) | Lean declaration (`Papers.arxiv_2203_06597.*`) | Summary |
| :--- | :--- | :--- |
| §1 (`L56-65`, `L111`) | `NetworkProtocol`, `BroadcastNetworkProtocol`, `RoundBoundedProtocol`, `congestRandomizedCost`, `cliqueRandomizedCost` | Unified synchronous distributed models and `Cslib.RandomizedCost` interface |
| §1 (`L56-65`) | `BroadcastNetworkProtocol.ofCslibBroadcast_runCongest` | Exact execution bridge to `Cslib.Distributed.LocalGraph.BroadcastProtocol` |
| §2.2 (`L154`) | `NetworkProtocol.simulateInClique_runClique` | Every `CONGEST` protocol runs identically in `CLIQUE` with 0 overhead |
| §1 (`L67-71`), §5 (`L236`, `L249-251`) | `SolvesDetection`, `SolvesMembershipDetection`, `SolvesListing`, `SolvesMembershipListing`, `SolvesCliqueListing`, `SolvesInducedDetection`, `IsEpsFarFromFree`, `SolvesFreenessTesting` | Canonical subgraph finding specifications and full hierarchy theorems (`toSolvesListing`, `toSolvesDetection`, `toSolvesMembershipDetection`, `toSolvesCliqueListing`, `toSolvesFreenessTesting`) |
| §4 (`L236`) | `cycleGraph_four_isContained_diamondGraph`, `not_cycleGraph_four_isIndContained_diamondGraph` | `diamondGraph` contains `C₄` as a subgraph but not as an induced subgraph |
| §1 (`L56-58`) | `gatherNeighborhood_sound`, `gatherNeighborhood_complete`, `localMembershipListing_solves` | `LOCAL` `k`-round membership listing for any subgraph `H` of diameter `≤ k` |
| §1 (`L56`) | `stateCongest_eq_of_ball_eq`, `local_detection_lower_bound_pathGraph` | Any `r`-round `LOCAL` protocol depends only on `r`-balls; detecting `pathGraph (2k+3)` requires `≥ k` rounds |
| §2 (`L78`) | `naiveTriangleListing_solves_congest`, `naiveTriangleListing_solves_clique` | Naive `O(Δ)`-round triangle membership listing with `⌈log₂(n+1)⌉`-bit messages |
| §2.1 (`L87`) | `exists_relaySchedule`, `dlp_batched_routing`, `dlp_two_round_routing` | Deterministic 2-round routing (for `≤ n` sends/receives per node) and `2k`-round batched routing via Kőnig's edge coloring |
| §2.1 (`L85-87`), §3 (`L177-178`), §4 (`L209`) | `dlp_subgraphListing_solves`, `dlp_cliqueListing_solves`, `dlp_triangleListing_clique_bound`, `dlp_subgraphListing_clique_bound` | Deterministic `CLIQUE` listing in `O(n^{1/3} / log n)` rounds for triangles and `O_p(n^{1 - 2/p} / log n)` rounds for any `p`-vertex subgraph `H` |
| §4 (`L220`) | `fourCycle_of_many_heavy_neighbors`, `fourCycleCongest_solves`, `fourCycleCongest_rounds_eq`, `fourCycle_congest_det_upper` | Deterministic `BROADCAST CONGEST` `4`-cycle detection in `4⌊√n⌋ + 5` rounds with `⌈log₂(n+1)⌉`-bit messages |
| §4 (`L222`) | `erdosC4FreeGraph_free_c4`, `erdosC4FreeGraph_card_edges`, `c4Free_card_edges_upper_bound` | Explicit `C₄`-free affine-plane graph on `2p²` vertices with `p³` edges and matching Kővári–Sós–Turán upper bound |
| §4 (`L222`) | `disjointnessGraph_contains_c4_iff`, `not_disjointnessGraph_contains_c4_iff_disjoint` | Exact `C₄` characterization of the Alice–Bob reduction graph (`disjointness x y = false`) and counterexample to the literal prose negation slip |
| §4 (`L222`) | `simulateCongestDisjointness_depth_le`, `simulateCongestDisjointness_run`, `fourCycle_congest_det_lower_bound`, `fourCycle_congest_rand_lower_bound` | Deterministic (`Nat.sqrt N ≤ 8 R B`) and public-coin randomized (`p³ ≤ 2¹⁶ (4 R p² B + 2) + 2¹²`) `Ω(√N / B)` `CONGEST` lower bounds for `4`-cycle detection |
| §4 (`L224`) | `triangle_two_vertices_in_one_side`, `triangle_all_edges_incident_to_owner`, `triangle_detection_two_party_ecomplexity_le_two` | 2-party vertex-partition barrier: deterministic 2-party triangle detection takes `≤ 2` bits on every vertex bipartition and graph construction |
| §2.1 (`L115` fn. 2) | `graphArboricity_le_maxDegree`, `card_edgeFinset_le_arboricity_mul`, `starGraph_maxDegree`, `starGraph_arboricity` | Arboricity bounds `A ≤ Δ` and `|E(G)| ≤ A(|V|-1)`, and separation `Δ = m` vs. `A = 1` on `starGraph m` |
| Open Problem 2.1 (§2.1, `L100-103`) | `OpenProblem1_TriangleDetectionCliqueFaster`, `OpenProblem1_TriangleDetectionCliqueSuperConstantLowerBound` | Randomized `CLIQUE` triangle detection faster than `O(n^{0.158})` and super-constant lower bound |
| Open Problem 2.2 (§2.2, `L160-163`) | `OpenProblem2_OptimalDetTriangleListingCongest` | Optimal `Õ(n^{1/3})`-round deterministic `CONGEST` triangle listing |
| Open Problem 2.3 (§2.2, `L169-172`) | `OpenProblem3_SubPolynomialTriangleDetectionCongest` | Sub-polynomial (`O(n^α)` for all `α > 0`) `CONGEST` triangle detection |
| Open Problem 3.1 (§3, `L188-191`) | `OpenProblem4_CliqueDetectionCliqueConstant` | Constant-round randomized `p`-clique detection in `CLIQUE` for `p ≥ 4` |
| Open Problem 3.2 (§3, `L199-202`) | `OpenProblem5_CliqueDetectionCongestSqrt` | `Õ(n^{1/2})`-round randomized `p`-clique detection in `CONGEST` for `p > 4` |
| Open Problem 4.1 (§4, `L213-216`) | `OpenProblem6_OddCycleConstantRoundClique` | Constant-round randomized odd `p`-cycle detection in `CLIQUE` for odd `p ≥ 3` |
| Open Problem 4.2 (§4, `L231-234`) | `OpenProblem7_EvenCycleOptimalCongest` | `Õ(n^{1/2})`-round randomized even `p`-cycle detection in `CONGEST` for even `p ≥ 6` |
| Witnesses | `witness_erdosC4FreeGraph_prime3`, `witness_disjointnessGraph_c4_and_triangle_barrier`, `witness_starGraph_separation`, `witness_fourCycleCongestProtocol` | Non-degenerate joint non-vacuity witnesses on concrete graphs |

## Formalization Notes

- **Negation slip in the `4`-cycle Set Disjointness reduction (`main.tex:222`, `arXiv:2203.06597`)**:
  In Section 4 (`main.tex:222`), the reduction from 2-party Set Disjointness to `4`-cycle detection
  writes *"Now, it is easy to see that the combined graph contains a 4-cycle if and only if the
  input strings $x,y$ are disjoint, as the only 4-cycles that can occur are those that have two
  edges from the perfect matching, and two edges that represent the same index in the bit strings
  of the players."* As the explanatory clause itself indicates, two edges representing the same
  index appear in both Alice's and Bob's subgraphs precisely when $x_i = y_i = 1$, i.e., when $x$
  and $y$ are **not** disjoint (`Cslib.Communication.disjointness x y = false`). The literal
  statement without "not" fails on any nonempty `C₄`-free base graph with disjoint inputs (e.g.,
  `K₂` with `x = y = (false)`), witnessed unconditionally under standard Lean axioms by
  `Papers.arxiv_2203_06597.not_disjointnessGraph_contains_c4_iff_disjoint`. The corrected
  equivalence is proved in `Papers.arxiv_2203_06597.disjointnessGraph_contains_c4_iff`, and both
  downstream lower bounds (`Papers.arxiv_2203_06597.fourCycle_congest_det_lower_bound` and
  `Papers.arxiv_2203_06597.fourCycle_congest_rand_lower_bound`) hold cleanly by negating the
  simulated `4`-cycle detection output.
