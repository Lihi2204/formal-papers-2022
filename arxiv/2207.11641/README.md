# Clustered Cell-Free Networking: A Graph Partitioning Approach

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Clustered Cell-Free Networking: A Graph Partitioning Approach* (`arXiv:2207.11641v1`, `Clustered_cell_free_networking.tex`).

## Formalization Notes

The notes below record statement discrepancies identified between the compiled LaTeX source (`Clustered_cell_free_networking.tex`, `arXiv:2207.11641v1`) and the formalized mathematics, together with the verified counterexamples and adjusted formulations proved under standard Lean axioms in `Papers/arxiv_2207_11641/`.

### 1. Non-Equivalence of $\mathcal{P}3$ and $\mathcal{P}4$ Without Best-Beam Alignment

- **Source location**: Section III.B.1 (between Fig. 2 and Eq. (30)) and Appendix A ("Derivation of (30)–(32)").
- **Statement in source**: The paper states that the bipartite $M$-way mincut optimization problem $\mathcal{P}3$ (Eqs. (24)–(27)) is equivalent to the reduced meganode graph partitioning problem $\mathcal{P}4$ (Eqs. (30)–(32)).
- **Note**: Appendix A constructs the bipartite partition $C_m = \bigcup_{\tilde{v}_i \in \tilde{\mathcal{C}}_m} \tilde{v}_i$ from a meganode partition $\tilde{\mathcal{M}}$ of $\tilde{G}$ and proves $\mathrm{cut}(C_m) = \mathrm{cut}(\tilde{\mathcal{C}}_m)$, which faithfully establishes the upper bound $\mathcal{P}3 \le \mathcal{P}4$ (`Papers.arxiv_2207_11641.optimalP3Cut_le_optimalP4Cut`). However, the converse inequality does not hold in general: $\mathcal{P}3$ only requires each subnetwork to contain at least one beam ($C_m \cap B \ne \emptyset$, `IsBeamPartition`) and does not require a user $u_k$ to lie in the same subnetwork as its best beam $b_{n_k^*}$. Consequently, an optimal partition of $\mathcal{P}3$ can isolate a beam vertex into a beam-only subnetwork while placing users assigned to that beam in another subnetwork, achieving a strictly smaller sumcut than every meganode partition in $\mathcal{P}4$.
- **Counterexample (`Papers.arxiv_2207_11641.exists_counterexample_P3_strict_lt_P4`)**: Using $K = 3$ users, $N = 3$ beams, $M = 2$ subnetworks, $P_t = 1$, $\sigma^2 = 1/10$, strictly positive complex channel gains $g$ yielding normalized weights
  - $w_0 = (1, 4/5, 4/5)$, $w_1 = (1/100, 1, 9/10)$, $w_2 = (1/100, 9/10, 1)$
  with `bestBeam = id`, placing beam $0$ alone in subnetwork $0$ and $\{b_1, b_2, u_0, u_1, u_2\}$ in subnetwork $1$ yields sumcut $2(1 + 1/100 + 1/100) = 51/25 = 2.04$, whereas every proper meganode $2$-partition of $\tilde{G}$ has sumcut at least $81/25 = 3.24$. Thus `optimalP3Cut < optimalP4Cut` under all standing assumptions.
- **Adjusted formulation (`Papers.arxiv_2207_11641.optimalP3AlignedCut_eq_optimalP4Cut`)**: Restricting $\mathcal{P}3$ to best-beam-aligned partitions (`IsBestBeamAligned bestBeam label`, requiring `label (.inl u) = label (.inr (bestBeam u))` for every user $u$) gives an exact bijection `alignedProperCutEquiv` with proper $M$-cuts of $\tilde{G}$ and exact objective equality `optimalP3AlignedCut = optimalP4Cut`, while preserving Theorem 1 (`mincut_monotone_P3Aligned`) and all downstream outer-loop bounds (`maxSubnetworksP5Reduced_le_maxSubnetworksP5`).

## Source & Attribution

- **Title**: *Clustered Cell-Free Networking: A Graph Partitioning Approach*
- **Author(s)**: Junyuan Wang, Lin Dai, Lu Yang, Bo Bai
- **Copyright**: Copyright © 2022 Junyuan Wang, Lin Dai, Lu Yang, Bo Bai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.11641 (`arXiv:2207.11641v1`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, optimization problems ($\mathcal{P}1$–$\mathcal{P}5$), analytical inequalities, graph reductions, spectral Laplacian identities, Theorem 1, Algorithm 1 outer-loop binary search correctness and logarithmic complexity bound, and Section IV channel specializations are proved with zero `sorry`s under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2207_11641`.

Scope notes:
- **Non-equivalence of $\mathcal{P}3$ and $\mathcal{P}4$ in Appendix A (`## Formalization Notes`)**: The paper claims in Section III.B.1 and Appendix A that the bipartite $M$-way mincut problem $\mathcal{P}3$ is equivalent to the reduced meganode mincut problem $\mathcal{P}4$. In general, $\mathcal{P}3 \le \mathcal{P}4$ (`optimalP3Cut_le_optimalP4Cut`), and the strict inequality $\mathcal{P}3 < \mathcal{P}4$ can hold (`exists_counterexample_P3_strict_lt_P4`) because $\mathcal{P}3$ permits separating a user from its best beam. Restricting $\mathcal{P}3$ to best-beam-aligned partitions (`IsBestBeamAligned`) repairs the equivalence (`optimalP3AlignedCut_eq_optimalP4Cut`). See `## Formalization Notes`.
- **Meganode partition convention in $\mathcal{P}4$**: In line with Appendix A's deduction that every cluster satisfies $C_m \cap B \ne \emptyset$, an $M$-partition $\tilde{\mathcal{M}}_{|M}$ of $\tilde{G}$ is modeled via `SimpleGraph.optimalMinCut` over proper $M$-cuts (`SimpleGraph.IsProperCut`, requiring each of the $M$ clusters to be nonempty).
- **Inner-loop spectral clustering and Section IV simulations**: Algorithm 1 pairs an exact outer-loop binary search over $M$ with a spectral embedding + $k$-means heuristic for $\mathcal{P}4$. We formalize the exact graph Laplacian, spectral embedding matrix $\mathbf{Y}$, orthonormal-column and trace identities, and cluster recovery map (`spectralEmbedding`, `recoveredPartition`), together with exact correctness and the $\lceil \log_2 N \rceil$ iteration bound (`rcNetDecompBinarySearch_steps_le`) for the outer binary search over any antitone feasibility oracle (and exact $\mathcal{P}5$ optimality when $M = 1$ is feasible). Empirical Monte Carlo simulation plots in Section IV are out of scope, while the underlying analytical weight formulas and DFT beamforming gain limit ($N_l = 1$ and $L = 1$) are formalized in full.

## Module Map

- [`Papers/arxiv_2207_11641.lean`](Papers/arxiv_2207_11641/): Root export module importing all four submodules.
- [`Papers/arxiv_2207_11641/Defs.lean`](Papers/arxiv_2207_11641/Defs.lean): Bipartite network graph (`completeBipartiteGraph`), block weighted adjacency matrix, `bipartiteCut` and sumcut double-counting identities, beam-constrained $M$-partitions, SINR and rate definitions ($\mathcal{P}1$–$\mathcal{P}3$), meganode contraction ($\tilde{G}$, `reducedWeightMatrix`, $\mathcal{P}4$), and best-beam-aligned partitions.
- [`Papers/arxiv_2207_11641/RateReformulation.lean`](Papers/arxiv_2207_11641/RateReformulation.lean): Strict convexity of $x \mapsto \log_2(1 + 1/x)$, Jensen rate lower bound $R^{lb}(\mathcal{M}) \le R(\mathcal{M})$, cut-threshold reformulation and $\mathcal{P}2 \implies \mathcal{P}1$ (`maxSubnetworksP2_le_maxSubnetworksP1`), $R_{th} \le 0$ regime, and Section IV channel specializations ($N_l = 1$, $L = 1$, DFT beam gain and aligned limit).
- [`Papers/arxiv_2207_11641/GraphReductionAndSpectral.lean`](Papers/arxiv_2207_11641/GraphReductionAndSpectral.lean): Appendix A meganode lifting and cut identity (`bipartiteCut_liftCutLabel_eq_reducedCut`), inequality $\mathcal{P}3 \le \mathcal{P}4$, counterexample `exists_counterexample_P3_strict_lt_P4`, sharp repaired equivalence `optimalP3AlignedCut_eq_optimalP4Cut`, Fig. 2 toy-example verification (`toyExample_reducedWeightMatrix`), reduced graph Laplacian (`SimpleGraph.edgeWeightLapMatrix` symmetry, PSDness, kernel, quadratic form, cut indicator), spectral embedding $\mathbf{Y}$ (`spectralEmbedding_orthonormal_cols`, `spectralEmbedding_trace_eq_sum_smallest_eigenvalues`), and cluster recovery (`recoveredPartition`).
- [`Papers/arxiv_2207_11641/MincutMonotoneAndAlgorithm.lean`](Papers/arxiv_2207_11641/MincutMonotoneAndAlgorithm.lean): Cut subadditivity (`bipartiteCut_disjoint_union_le`, `reducedCut_disjoint_union_le`), Theorem 1 (`mincut_monotone_P3`, `mincut_monotone_P4`, `mincut_monotone_P3Aligned`), outer-loop equivalence $\mathcal{P}5 = \mathcal{P}2$ (`maxSubnetworksP5_eq_maxSubnetworksP2`), Algorithm 1 binary search correctness and `Nat.clog 2 N` step bound (`rcNetDecompBinarySearch_correct`, `rcNetDecompBinarySearch_steps_le`, `rcNetDecomp_exact_eq_maxSubnetworksP5`), vertex-count reduction $N < K + N$, and joint multi-AP/multi-user non-vacuity witness (`joint_nonvacuity_witness`).

## Key Declarations

| Paper Item | Lean Declaration (`Papers.arxiv_2207_11641.*`) |
|:--- |:--- |
| Eq. (1)–(3) Graph, $\mathbf{A}$, partitions | `totalBeams`, `bipartiteAdjMatrix`, `bipartiteCut`, `IsBeamPartition`, `IsIndexedPartition` |
| Problem $\mathcal{P}1$, SINR, $R(\mathcal{M})$ | `userSINR`, `userRate`, `perUserRate`, `IsP1Feasible`, `maxSubnetworksP1` |
| Eq. (13), (18) Jensen bound $R^{lb}(\mathcal{M})$ | `convexOn_logb_two_one_add_inv`, `perUserRateLowerBound_le_perUserRate`, `perUserRateLowerBound_eq_cut` |
| Problem $\mathcal{P}2$, $\mathcal{P}2 \implies \mathcal{P}1$ | `IsP2Feasible`, `isP2Feasible_imp_isP1Feasible`, `maxSubnetworksP2_le_maxSubnetworksP1` |
| Meganode graph $\tilde{G}$, $\mathcal{P}3$, $\mathcal{P}4$ | `meganodeUsers`, `reducedWeightMatrix`, `reducedCut`, `optimalP3Cut`, `optimalP4Cut` |
| Appendix A ($\mathcal{P}3$ vs. $\mathcal{P}4$) | `optimalP3Cut_le_optimalP4Cut`, `exists_counterexample_P3_strict_lt_P4`, `optimalP3AlignedCut_eq_optimalP4Cut` |
| Fig. 2 toy example | `toyExample_reducedWeightMatrix` |
| Eq. (33)–(38) Laplacian & embedding | `reducedLaplacian_eq_edgeWeightLapMatrix`, `reducedLaplacian_indicator_eq_reducedCut`, `spectralEmbedding_orthonormal_cols`, `spectralEmbedding_trace_eq_sum_smallest_eigenvalues`, `recoveredPartition` |
| Problem $\mathcal{P}5$ | `IsP5Feasible`, `maxSubnetworksP5`, `maxSubnetworksP5_eq_maxSubnetworksP2` |
| Theorem 1 (mincut monotonicity) | `mincut_monotone_P3`, `mincut_monotone_P4`, `mincut_monotone_P3Aligned` |
| Algorithm 1 (RC-NetDecomp) & complexity | `rcNetDecompBinarySearch_correct`, `rcNetDecompBinarySearch_steps_le`, `rcNetDecomp_exact_eq_maxSubnetworksP5`, `reducedGraph_card_lt_bipartite` |
| Section IV specializations ($N_l=1, L=1$) | `normalizedWeight_singleBeamPerAP`, `minDist_of_isBestBeam_singleBeamPerAP`, `normalizedWeight_singleAP`, `dftBeamGain`, `tendsto_dftBeamGain_of_aligned` |
| End-to-end non-vacuity | `joint_nonvacuity_witness` |
