# Linear Clustering Process on Networks (`arXiv:2209.11617v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Ivan Jokić and Piet Van Mieghem, *Linear Clustering
Process on Networks* (`arXiv:2209.11617v1`), proved entirely under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axiom
declarations.

## Source & Attribution

- **Title**: *Linear Clustering Process on Networks*
- **Author(s)**: Ivan Jokić, Piet Van Mieghem
- **Copyright**: Copyright © 2022 Ivan Jokić, Piet Van Mieghem (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.11617 (`arXiv:2209.11617v1`); arXiv cs.SI (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Status

All compiled definitions, theorems, properties, algorithms, and derivations in
`20220923_Linear_Clustering_Process_ArXiv.tex` (`arXiv:2209.11617v1`)
are formalized under standard Lean axioms, including:

- **Neighborhood identities & LCP formulation** (Sections 2–3.2, Appendix C.1): vertex neighborhood
  decompositions, matrix form of the discrete-time Linear Clustering Process (Theorem 1,
  `lcpStep_eq_lcpOperator_mulVec`, `lcpTrajectory_eq_pow_mulVec`), and equivalence with the
  negative weighted out-Laplacian `-(lcpWeightMatrix G α δ).outLaplacian`.
- **Nonnegativity, parameter bounds & spectral convergence** (Sections 3.3–3.4, Appendices C.2–C.3):
  repaired Property 1 (`lcpOperator_mem_rowStochastic_of_triangle`), repaired Property 3
  (`prop_alpha_delta_of_triangle`), repaired Property 2 (`prop_M_eigenvalues_strict` and
  `prop_M_eigenvalues_of_strict_triangle`), coordinate-shift invariance, repaired spectral
  expansion (`lcpTrajectory_spectral_expansion`), and exponential convergence to `y_2`
  (`tendsto_lcpTrajectory_scaled` and `tendsto_lcpTrajectory_scaled_of_strict_triangle`).
- **Modularity, SSBM & clustering algorithms** (Sections 2.1–2.2, 4, Appendix A.1–A.2):
  network modularity `modularity`, finite-`N` SSBM expected degree and sparse limit
  (`integral_ssbmDegree`, `tendsto_integral_ssbmDegree_sparse`) together with the Decelle et al.
  detectability threshold condition (`ssbmAboveDetectabilityThreshold`), repaired spectral
  relabeling conjugation (`modularity_eq_relabeled`), threshold clustering, repaired recursive
  Algorithm 1 (`estimateClusters`, `modularity_split_eq_prefix_add_suffix`), known-cluster-count
  recursion (`estimateClustersAtDepth`, `mergeAdjacentClusters`), Louvain modularity gain and
  Stage 2 coarsening invariance (`weightedModularity_louvainCoarsen_eq`), and Newman's spectral
  bisection and modularity matrix update.
- **Non-backtracking theory, link scaling, complexity & continuous-time LCP** (Sections 4.4, 5,
  6.1, Appendices A.3 & B): general Ihara–Bass determinant identity
  (`SimpleGraph.charpoly_nonBacktrackingMatrix_eq`) and spectral containment for simple graphs in
  `PaperLib.Combinatorics.SpectralGraph.IharaBass`, state-space equations for `B*` and `W*`
  (`LCP_c`), row-stochasticity under inter-community link scaling, Algorithm 2 (`A ⊙ A^2`)
  equivalence with Hadamard square, trace-cube / triangle count `6 × #triangles` / `2 d_max L`
  bounds, deflated LCP operators, and continuous-time ODE differentiability and convergence
  (`hasDerivAt_lcpContinuousTrajectory`, `tendsto_lcpContinuousTrajectory`).
- **Discrepancy notes & non-vacuity**: Statement discrepancies in the source preprint are
  documented in [Formalization Notes](#formalization-notes) with compiling counterexamples on connected finite simple
  graphs (`P_3`, `C_4`, `K_2`, `K_3`) and joint intended-domain witnesses (`P_3` and diamond
  `K_4 - e`). Figures plotting empirical Monte Carlo SSBM cluster-recovery experiments
  (Sections 3.4, 4, 5, and 6, Figures 2–10) and Krzakala et al.'s empirical spectral clustering
  hypothesis (Appendix A.3) are empirical observations rather than formal mathematical theorems.

## Module Map

| Module | Summary |
| :--- | :--- |
| [`Papers/arxiv_2209_11617.lean`](Papers/arxiv_2209_11617/) | Root paper umbrella module re-exporting all seven paper modules |
| [`Defs.lean`](Papers/arxiv_2209_11617/Defs.lean) | Neighborhood identities, `lcpWeightMatrix`, `lcpGenerator`, `lcpOperator`, `lcpStep`, `lcpTrajectory` |
| [`DiscreteLCP.lean`](Papers/arxiv_2209_11617/DiscreteLCP.lean) | Appendix C.1 Hadamard identities, Theorem 1, repaired Property 1, repaired Property 3 |
| [`SpectralConvergence.lean`](Papers/arxiv_2209_11617/SpectralConvergence.lean) | Repaired Property 2, shift invariance, spectral expansion, and exponential convergence |
| [`ModularityAndClustering.lean`](Papers/arxiv_2209_11617/ModularityAndClustering.lean) | Modularity, SSBM expected degree & limit, relabeling, repaired Algorithm 1, Louvain & Newman |
| [`NonBacktrackingAndScaling.lean`](Papers/arxiv_2209_11617/NonBacktrackingAndScaling.lean) | Known-cluster `LCP_n`, `B*`/`W*` (`LCP_c`), link scaling, Stage 2 Louvain invariance |
| [`ComplexityAndContinuousLCP.lean`](Papers/arxiv_2209_11617/ComplexityAndContinuousLCP.lean) | Algorithm 2 (`A ⊙ A^2`), triangle complexity, deflated operators, continuous-time LCP ODE |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2209_11617/ErrataCounterexamples.lean) | Joint intended-domain witnesses and compiling counterexamples for all source discrepancies |
| [`PaperLib/Combinatorics/SpectralGraph/IharaBass.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SpectralGraph/IharaBass.lean) | Paper-independent Ihara–Bass determinant formula and non-backtracking spectral containment |

## Formalization Notes

Statement discrepancies identified in the compiled LaTeX source of Ivan Jokić and Piet Van Mieghem,
*Linear Clustering Process on Networks*, `arXiv:2209.11617v1`
(`20220923_Linear_Clustering_Process_ArXiv.tex`), together with
the compiling counterexamples and repaired statements proved under **standard Lean axioms** in
`Papers.arxiv_2209_11617`.

1. **Property 1 (Section 3.3)**:
   - *Source claim*: States unconditionally that `I + W - diag(W u)` is entrywise nonnegative.
   - *Counterexamples*:
     - On `P_3` with `α = 0, δ = 1`, `M 0 1 < 0` (`erratum_prop1_neg_entry`).
     - On `P_3` with `α = 2, δ = 0`, `M 1 1 < 0` (`erratum_prop1_neg_diag`).
     - Even when `(α, δ)` satisfies Property 3's uncoupled box bounds (`α = 0, δ = 4/5` on `P_3`),
       `M 0 1 < 0` (`erratum_prop1_under_prop3_bounds`).
   - *Repair*: Proved in `lcpOperator_nonneg_of_triangle` and `lcpOperator_mem_rowStochastic_of_triangle`
     (`DiscreteLCP.lean`) under the linear feasibility triangle `0 ≤ α`, `0 ≤ δ`,
     `δ * (d_max - 1) ≤ α`, and `α + (δ / 2) * (1 - d_min / d_max) ≤ 1` (with `∀ i, 0 < G.degree i`).

2. **Property 2 (Section 3.3) and Generator Spectrum**:
   - *Source claim*: States that `u` is the principal eigenvector of `M = I + W - diag(W u)` with
     simple eigenvalue `1` and all other eigenvalues strictly less than `1` in magnitude, and claims
     `-1 < β_j < 0` for `j > 1` on `L_W = W - diag(W u)`.
   - *Counterexamples*:
     - When `W` has zero entries on a connected graph (`C_4` with `α = δ = 1`), `W = 0` and
       `M = I`, so `1` has multiplicity `4` (`erratum_prop2_disconnected_support`).
     - When `M` is nonnegative with connected support `K_2` (`α = 1, δ = 0`) and zero diagonal,
       `M` has eigenvalue `-1` (`|μ_1| = 1`) and `L_W` has eigenvalue `-2` (`erratum_prop2_bipartite_zero_diag`).
     - Even on non-bipartite `K_3` (`α = 1, δ = 0`) where `M ≥ 0` and `W` has connected
       non-bipartite support, `L_W` has eigenvalue `-3 / 2 < -1` (`erratum_generator_below_neg_one`).
   - *Repair*: Proved in `prop_M_eigenvalues_strict`, `prop_L_eigenvalues_strict`, and
     `prop_M_eigenvalues_of_strict_triangle` (`SpectralConvergence.lean`) under entrywise
     nonnegativity `0 ≤ M i j`, connected support `W.supportSimpleGraph.Connected`, and aperiodicity
     `(∃ i, 0 < M i i) ∨ ¬W.supportSimpleGraph.IsBipartite` (in particular on the strict interior of
     the linear feasibility triangle on a connected graph with `2 ≤ |V|`).

3. **Property 3 (Eqs. (17)–(18), Section 3.4)**:
   - *Source claim*: Asserts both directions around `0 ≤ α ≤ (d_max - 1) / (d_max - (1 + d_min/d_max)/2) ≤ 1`
     and `0 ≤ δ ≤ (d_max - (1 + d_min/d_max)/2)⁻¹`.
   - *Counterexamples*:
     - On regular graphs of degree `1` (`K_2`, `d_min = d_max = 1`), the common denominator
       `d_max - (1 + d_min / d_max) / 2` vanishes (`erratum_prop3_denom_zero`).
     - On non-regular `P_3` (`d_min = 1, d_max = 2`), `M` is row-stochastic at `α = 1, δ = 0`, yet
       `α = 1` exceeds `(d_max - 1) / (d_max - (1 + d_min / d_max) / 2) = 4 / 5` (`erratum_prop3_alpha_exceeds_vertex`).
     - On `C_4`, `M` is row-stochastic at `α = δ = 2`, exceeding both `1` and `(d_max - (1 + d_min/d_max)/2)⁻¹ = 1`
       (`erratum_prop3_delta_exceeds_bound`).
     - As noted in Note 1, the box bounds alone do not imply `M ≥ 0` (`erratum_prop1_under_prop3_bounds`).
   - *Repair*: Proved in `prop_alpha_bounds`, `prop_delta_bounds`, `prop_alpha_vertex_le_one`, and
     `prop_alpha_delta_of_triangle` (`DiscreteLCP.lean`) as consequences of the linear feasibility
     triangle when `1 ≤ d_min` and `1 < d_max`.

4. **Spectral Expansion Projection Normalization (Eqs. (15)–(16), Section 3.3)**:
   - *Source claim*: Subtracts `((uᵀ x[0]) / √N) u` on the left-hand side of the spectral expansion.
   - *Counterexample*: Because `y_1 = u / √N` is unit-normalized, `(y_1ᵀ x[0]) y_1 = ((uᵀ x[0]) / N) u`.
     On `K_2` with `α = 1/2, δ = 0, x[0] = u`, subtracting `(uᵀ x[0] / √2) u` violates the
     expansion at `k = 0` (`erratum_spectral_expansion_sqrt_N`).
   - *Repair*: Proved with `(uᵀ x[0] / N) u` in `lcpTrajectory_spectral_expansion` and
     `tendsto_lcpTrajectory_scaled` (`SpectralConvergence.lean`).

5. **Relabeling Permutation Matrix Order (Eqs. (20) and (22), Section 4)**:
   - *Source claim*: Writes `ŷ_2 = R y_2` and `d̂ = R d` alongside `Â = Rᵀ A R` and
     `Ĉ = Rᵀ C R`.
   - *Counterexample*: For a permutation matrix `R` with `(R v)_i = v_{σ⁻¹ i}`, `(R A Rᵀ) u = R (A u) = R d`,
     whereas `(Rᵀ A R) u` and `Rᵀ C R` fail both the degree relation and modularity invariance on `P_3`
     under a 3-cycle (`erratum_relabeling_transpose_order`).
   - *Repair*: Proved with `R * A * Rᵀ` and `R * C * Rᵀ` in `permMatrixOfRelabel_conj` and
     `modularity_eq_relabeled` (`ModularityAndClustering.lean`).

6. **Algorithm 1 Suffix Threshold and Border Sum (Section 4.2)**:
   - *Source claim*: Maximizes `(p + q)_r = p_r + q_r` and passes threshold `q_r` to the upper
     subproblem (`{r+1, ..., N}`).
   - *Counterexample*: On `K_2` at `r = 0`, `p_0 + q_0` double-counts vertex `0` and fails to equal
     the partition modularity, while `q_0 ≠ q_1` (`erratum_alg1_suffix_index`).
   - *Repair*: Proved with `p_r + q_{r+1}` and threshold `q_{r+1}` in
     `modularity_split_eq_prefix_add_suffix` and `estimateClusters` (`ModularityAndClustering.lean`).

7. **Appendix C.1 Intermediate Node-Level Formula**:
   - *Source note*: Drops `+1` after `|N_j ∩ N_i|` and `-2` inside `|N_j \ N_i| + |N_i \ N_j|` in
     the opening node-level display of Appendix C.1, though the subsequent derivation restores them
     and Theorem 1 itself is true.
   - *Counterexample*: On `K_2` with `α = 1, δ = 0, x = [0, 1]ᵀ`, the truncated display evaluates
     to `0` while `x_0[1] - x_0[0] = 1` (`erratum_appendixA_omitted_constants`).

8. **Deflated Generator (Section 6.1.2) & Continuous-Time LCP Bounds / Steady State (Appendix B)**:
   - *Source claims*:
     - Section 6.1.2 writes `β_1 = 1` for `L_W = W - diag(W u)` and forms `L_W - (1/N) u uᵀ`.
     - Appendix B asserts strict open bounds `(-(d_i + d_j - 2)/(2 d_i d_j), τ / d_i)` for
       continuous-time weights `w_{ij}`, and while it conditions steady-state convergence of
       `H = A ∘ W - diag((A ∘ W) u)` on the largest eigenvalue of `H` having nonpositive real part,
       it does not specify parameter conditions on `τ` (such as `τ > d_max - 1`) ensuring that this
       spectral condition holds.
   - *Counterexamples*:
     - `L_W u = 0`, so `(L_W - (1/N) u uᵀ) u = -u`, whose eigenvalue `-1` can exceed `|β_2|` in
       magnitude (`erratum_deflated_generator_largest_eig` on `P_3` at `α = 1/4, δ = 0`).
     - The interval endpoints `τ / d_i` and `-((d_i + d_j)/2 - 1)/(d_i d_j)` are attained on `K_3`
       (`τ = 1`) and `C_4` (`τ = 0`) (`erratum_continuous_endpoints_attained`), and at `τ = 0` on
       `P_3` the generator `H` has a strictly positive eigenvalue (`erratum_continuous_positive_eigenvalue`).
   - *Repair*: Closed bounds `lcpContinuousWeightMatrix_bounds_of_adj`, deflated operator
     `lcpDeflatedOperator` on `M` (`ComplexityAndContinuousLCP.lean`), and continuous-time spectral
     negativity and convergence `tendsto_lcpContinuousTrajectory` under `G.Connected`, `2 ≤ |V|`,
     and `G.maxDegree - 1 < τ`.
