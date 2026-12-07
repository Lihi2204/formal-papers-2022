# Complexity-Theoretic Limitations on Quantum Algorithms for Topological Data Analysis

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Alexander Schmidhuber and Seth Lloyd,
*Complexity-Theoretic Limitations on Quantum Algorithms for Topological Data Analysis*
(`arXiv:2209.14286`, DOI `10.1103/PRXQuantum.4.040349`).

All definitions, intermediate constructions, complexity-theoretic reductions, and headline theorems
reside in `namespace Papers.arxiv_2209_14286` and are exported via `Papers/arxiv_2209_14286.lean`.

## Source & Attribution

- **Title**: *Complexity-Theoretic Limitations on Quantum Algorithms for Topological Data Analysis*
- **Author(s)**: Alexander Schmidhuber, Seth Lloyd
- **Copyright**: Copyright © 2022 Alexander Schmidhuber, Seth Lloyd (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.14286 (`arXiv:2209.14286v2`); DOI: https://doi.org/10.1103/PRXQuantum.4.040349
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

| Module | Summary |
| --- | --- |
| `Papers/arxiv_2209_14286/SimplicialHomology.lean` | Clique complexes `Cl(G)`, simplex counts `|S_k|`, Euler characteristic `χ`, simplicial Betti numbers `β_k`, vertex-order invariance, and Theorem 3 (Euler-Poincaré). |
| `Papers/arxiv_2209_14286/HodgeDirac.lean` | Chain Hilbert spaces `ℋ_k`, combinatorial Hodge Laplacian `Δ_k`, discrete Hodge theorem (`dim ker Δ_k = β_k`), self-adjoint Dirac operator `B` (`B² = Δ`), and `n`-sparsity bounds (Section 2). |
| `Papers/arxiv_2209_14286/ChainComplexTools.lean` | Finite chain complexes, short exact sequences, and Betti-number long exact sequence bounds. |
| `Papers/arxiv_2209_14286/AugmentedHomology.lean` | Augmented simplicial chain complexes `C̃_*`, reduced Betti numbers `β̃_k`, cone acyclicity, relative homology, and Mayer-Vietoris sequences. |
| `Papers/arxiv_2209_14286/CombinatorialHomology.lean` | Disjoint union additivity, graph-isomorphism invariance, induced independence complexes `I(F[S])`, simplicial-vertex splitting, vertex-cover vanishing, and Section 6 `k`-skeleton Betti numbers. |
| `Papers/arxiv_2209_14286/AlexanderDuality.lean` | Combinatorial Alexander Duality `β̃_{k-1}(K) = β̃_{n-k-2}(A_K)` and the co-bipartite suspension isomorphism `β̃_m(Cl(H̄)) = β̃_{m-1}(A_G)` (Section 4). |
| `Papers/arxiv_2209_14286/BettiHardness.lean` | `#SAT`-to-clique-complex graph `G(φ)`, universal Euler-characteristic identity `χ(Cl(G(φ))) = 1 - (-1)^n #SAT(φ)`, and Theorem 1(a) (`#P`-hardness of **Betti**, Section 3). |
| `Papers/arxiv_2209_14286/CliqueDenseBetti.lean` | Quadratic clique padding `paddedSatCliqueGraph` (`ζ_k ≥ 1/2`) and Theorem 1(b) (`#P`-hardness of clique-dense **Betti**, Section 3). |
| `Papers/arxiv_2209_14286/CliqueDensity.lean` | Figure 1 concrete verification, exact edge-count and `(3, 4)`-SAT edge-density formulas, complement-matching clique-density decay, and universal linear-degree homology vanishing (Section 3 & Notes). |
| `Papers/arxiv_2209_14286/CoChordalHomology.lean` | 7-vertex parity-split chordal gadget, vertex-cover counting formula, and Theorem 2(a) (NP-hardness of **Homology** and co-chordal **Homology**, Section 4). |
| `Papers/arxiv_2209_14286/CliqueDenseHomology.lean` | Co-bipartite edge-density formula, isolated-vertex padding, Theorem 2(b) (NP-hardness of clique-dense **Homology**, `ζ_k ≥ 1/64`), multiplicative approximation hardness, boundary counterexamples, and non-vacuity witnesses. |

## Paper-to-Lean Theorem Map

All declarations live in `namespace Papers.arxiv_2209_14286`.

| Paper Result (`main.tex`, `arXiv:2209.14286`) | Lean Declaration |
| --- | --- |
| Discrete Hodge theorem `dim ker Δ_k = β_k` (§2.B, `main.tex:248,264`) | `finrank_ker_hodgeLaplacian_eq_bettiNumber` |
| Dirac operator `B† = B`, `B² = Δ`, `ker B = ker Δ` (§2.C, `main.tex:284-292`) | `isSelfAdjoint_diracOperator`, `diracOperator_sq_eq_totalHodgeLaplacian`, `ker_diracOperator_eq_ker_totalHodgeLaplacian` |
| `n`-sparsity of `∂_k` and `B` (§2.C, `main.tex:292`) | `boundary_col_sparsity`, `boundary_row_sparsity`, `dirac_sparsity` |
| Clique-density predicate `ζ_k ≥ 1 / (C (N+1)^d)` (§2.C, `main.tex:309`) | `IsCliqueDenseAt` |
| **Theorem 3** — Euler-Poincaré formula `χ(S) = ∑ (-1)^k β_k` (§3, `main.tex:349-357`) | `euler_poincare` |
| Figure 1 worked example `φ = (X₁ ∨ ¬X₂) ∧ (¬X₁ ∨ X₂)` (§3, `main.tex:367`) | `figure1_simplexCounts`, `figure1_eulerChar`, `figure1_sharpSAT` |
| `#SAT` Euler-characteristic identity `χ(Cl(G(φ))) = 1 - (-1)^n #SAT(φ)` (§3, `main.tex:385`) | `eulerChar_satCliqueGraph` |
| **Theorem 1(a)** — **Betti** is `#P`-hard (§3, `main.tex:339`) | `betti_countingTuringHard` |
| Exact edge count & `(3, 4)`-SAT edge density `γ = (1/2)(1 - 165/(169n)) > (1/2)(1 - 1/n)` (§3, `main.tex:406-409`) | `satCliqueGraph_edgeCount`, `satCliqueGraph_edgeDensity_eq`, `satCliqueGraph_edgeDensity_gt` |
| **Theorem 1(b)** — Clique-dense **Betti** (`IsCliqueDenseAt 2 0`) is `#P`-hard (§3, `main.tex:339`) | `cliqueDenseBetti_countingTuringHard` |
| **Theorem 2(a)** — **Homology** and co-chordal **Homology** are NP-hard (§4, `main.tex:425,429`) | `homology_npHard`, `coChordalHomology_npHard` |
| Combinatorial Alexander Duality `β̃_{k-1}(K) = β̃_{n-k-2}(A_K)` (§4, `main.tex:436`) | `reducedBettiNumber_alexanderDual` |
| Maximal faces of `A_G` are complements of non-edges (§4, `main.tex:439`) | `mem_alexanderDual_cliqueComplex_iff`, `isMaximal_alexanderDual_cliqueComplex_iff` |
| Co-bipartite suspension `β̃_m(Cl(H̄)) = β̃_{m-1}(A_G)` (§4, `main.tex:442`) | `reducedBettiNumber_alexanderCoBipartite` |
| Combined homology equivalence `β_k(Cl(G)) = β_{n-k-2}(Cl(H̄))` (`1 ≤ k ≤ n - 3`) (§4, `main.tex:445`) | `reducedBettiNumber_eq_alexanderCoBipartite`, `simplicialBettiNumber_eq_alexanderCoBipartite` |
| Co-bipartite edge density `γ = (1/2)(1 - (5N - 4n)/N²) > (1/2)(1 - 5/N)` (§4, `main.tex:452`) | `alexanderCoBipartiteGraph_edgeCount`, `alexanderCoBipartiteGraph_edgeDensity_eq`, `alexanderCoBipartiteGraph_edgeDensity_gt` |
| **Theorem 2(b)** — Clique-dense **Homology** (`IsCliqueDenseAt 64 0`) is NP-hard (§4, `main.tex:425`) | `cliqueDenseHomology_npHard` |
| Multiplicative approximation hardness (`0 ≤ ε < 1`) (§1, `main.tex:192`) | `mulApprox_pos_iff`, `mulApprox_betti_npHard`, `mulApprox_cliqueDenseBetti_npHard` |
| `k`-skeleton Betti number `β_k(skel_k Δ^n) = choose n (k + 1)` (§6, `main.tex:540`) | `simplicialBettiNumber_kSkeletonSimplex` |
| Unconditional non-degenerate non-vacuity witnesses | `nonvacuity_cliqueDenseBetti`, `nonvacuity_coChordalHomology`, `nonvacuity_cliqueDenseHomology` |

## Upstream Libraries Reused

- **Mathlib**: `SimpleGraph`, `SimpleGraph.IsClique`, `AbstractSimplicialComplex`,
  `InnerProductSpace`, `ContinuousLinearMap.adjoint`, `Module.finrank`, `Finsupp`, `Finset`.
- **TauCeti**: `TauCeti.orderedSimplicialChainComplex`, `TauCeti.bettiNumber`,
  `TauCeti.orderedSimplicialHomology_finrank_eq_bettiNumber`,
  `ContinuousLinearMap.hodgeLaplacian`, `ContinuousLinearMap.ker_hodgeLaplacian_eq_inter`.
- **CslibFrontier**: `CookLevin.SharpSAT_sharpPHard`, `SharpSAT`, `CNF`, `Graph`,
  `IndependentSet`, `IndependentSet_npHard`, `NPHard`, `CountingTuringHard`,
  `ComputableInPolyTime`, `PolyTimeOracleProgram`, `encGraph`, `encCNF`,
  `encIndependentSetInstance`.
- **PaperLib**: `SimpleGraph.IsChordal`, `SimpleGraph.isChordal_iff_exists_isPerfectElimination`,
  `SimpleGraph.isPerfectElimination_iff`, `SimpleGraph.Iso.isChordal_iff`.

## Formalization Notes

During formalization of `arXiv:2209.14286`, three subtle points in the source exposition were
analyzed and addressed with complete proofs:

1. **Clique density in the linear-degree regime (`main.tex:410-413,454-457`, `arXiv:2209.14286`)**:
   In Sections 3 and 4, the source invokes a Turán edge-density heuristic to argue that the
   unpadded constructions `G(φ)` and `H̄` are clique-dense (`ζ_k ≥ 1 / poly(N)`) even at linear
   simplex dimension `k = Θ(N)`. In fact, whenever a graph `G` on `N` vertices has a matching of
   `t` pairwise disjoint non-edges in its complement `Gᶜ`, a generating-function bound gives
   `ζ_k(Cl(G)) ≤ (N + 1) (1 - ((k + 1) / N)²)^t` (`cliqueDensity_le_of_complMatching`).
   - For the unpadded `(3, 4)`-SAT graph `G(φ)` (`N = 3n + s`, `3s = 4n`), the `n` disjoint
     literal non-edges `{t_i, f_i}` force exponential decay at `k = n - 1`:
     `ζ_{n-1}(Cl(G(φ))) ≤ (N + 1) (160 / 169)^n` (`satCliqueGraph_cliqueDensity_exp_decay`).
   - More generally, for *every* linear regime `c N ≤ k + 1 < N` (`c > 0`) and *every* polynomial
     clique-density bound `C (N + 1)^d`, there exists `N₀` such that **every** clique-dense graph
     on `N ≥ N₀` vertices has `β_k(Cl(G); ℂ) = 0` (`bettiNumber_eq_zero_of_linear_cliqueDense`),
     because a maximal complement matching must have size `≤ k / 2`, yielding a vertex cover of
     `Gᶜ` of size `≤ k` (`simplicialBettiNumber_cliqueComplex_eq_zero_of_vertexCover`).
   - Both headline complexity theorems hold unconditionally in the exact `ζ_k ≥ 1 / poly(N)`
     definition (`main.tex:309`) with sublinear `k = O(√N)`:
     - **Theorem 1(b)** (`cliqueDenseBetti_countingTuringHard`) is proved by adding a disjoint
       clique of `2 (N + 1)²` vertices (`paddedSatCliqueGraph`), which shifts `β_0` by `+1`,
       preserves all `β_k` (`k ≥ 1`), and achieves constant clique density `ζ_k ≥ 1/2`
       (`IsCliqueDenseAt 2 0`) for every queried `k < N`.
     - **Theorem 2(b)** (`cliqueDenseHomology_npHard`) is proved by padding each co-chordal
       instance `G₀` on `n₀` vertices with `5 n₀ + 12` isolated vertices (`padIsolatedGraph`),
       preserving co-chordality and `β_k` (`k ≥ 1`), before forming the Alexander co-bipartite
       graph `coBipGraphOf (padIsolatedGraph G₀)`. The resulting right clique has size
       `m₁ ≥ (5 n₀ + 12)(5 n₀ + 11) / 2 ≥ 2 (n₀ + 2) n₁`, yielding `ζ_{n₁ - k - 2} ≥ (1/2)^6 = 1/64`
       (`IsCliqueDenseAt 64 0`).

2. **Reduced vs. unreduced Betti numbers at boundary degrees (`main.tex:445,447`, `arXiv:2209.14286`)**:
   The combined Alexander duality and co-bipartite suspension identity
   `β̃_k(Cl(G)) = β̃_{n - k - 2}(Cl(H̄))` holds unconditionally in reduced homology for all
   `0 ≤ k ≤ n - 2` (`reducedBettiNumber_eq_alexanderCoBipartite`), and therefore yields the
   unreduced identity `β_k(Cl(G)) = β_{n - k - 2}(Cl(H̄))` for all interior degrees
   `1 ≤ k ≤ n - 3` (`simplicialBettiNumber_eq_alexanderCoBipartite`). At the two boundary
   indices `k = 0` and `k = n - 2`, reduced and unreduced `0`-th Betti numbers differ by `1`:
   `β_0(Cl(G)) = β_{n - 2}(Cl(H̄)) + 1` (`simplicialBettiNumber_zero_alexanderCoBipartite`) and
   `β_{n - 2}(Cl(G)) + 1 = β_0(Cl(H̄))` (`simplicialBettiNumber_sub_two_alexanderCoBipartite`),
   witnessed explicitly on the 3-vertex edgeless graph (`alexanderCoBipartite_unreduced_counterexample_zero`,
   `alexanderCoBipartite_unreduced_counterexample_top`). Because the NP-hardness reduction queries
   only interior degrees `1 ≤ k ≤ n₁ - 3`, Theorem 2(b) is unaffected.

3. **Figure 1 and Section 3 pairing exposition (`main.tex:367,377,393`, `arXiv:2209.14286`)**:
   - In the Figure 1 caption (`main.tex:377`), one maximal 3-clique is printed as `{c_2, f_2, f_1}`
     (whereas `{f_1, f_2, c_2}` contains the non-edge `{f_1, c_2}` from `¬X₁ ∈ C_2`; the actual
     triangle is `{c_2, t_1, f_2}`). The stated simplex counts `(8, 18, 10, 1)`, Euler
     characteristic `χ = -1`, and `#SAT = 2` are all exact and formally verified in
     `figure1_simplexCounts`, `figure1_eulerChar`, and `figure1_sharpSAT`.
   - In Claim (ii) (`main.tex:393`), the prose pairs non-satisfying cliques via a clause vertex
     `c_j`, whereas for cliques missing an entire variable pair `{t_i, f_i}` the pairing uses
     the placeholder vertex `p_i`. Our proof of `eulerChar_satCliqueGraph` constructs a canonical
     minimum-vertex involution over the unified auxiliary set `{p_1, …, p_n, c_1, …, c_s}`,
     covering all non-satisfying cliques uniformly.
