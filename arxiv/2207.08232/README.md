# Formalization of `arXiv:2207.08232v1`

Formalization in Lean 4 of Apostolos I. Rikos, Gabriele Oliva, Christoforos N. Hadjicostis, and Karl H. Johansson, *"Distributed Finite Time $k$-means Clustering with Quantized Communucation and Transmission Stopping"* (`arXiv:2207.08232v1`), proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, zero custom axioms, and zero open-conjecture hypotheses. All sound definitions, unconditional finite-time convergence results for Algorithms 1, 2, and 2.A, and small-network $n m^2$ bounds ($n = 2$ and `Digraph.cycleFinThree`) are proved unconditionally; however, the claimed polynomial convergence-time bounds in Problem **P1**, Theorem 1 ($\mathcal{S}_t \le n m^2$), and Theorem 2 ($C_t \le T (D + n m^2)$) are **refuted** under all standing hypotheses by an exponential $\ge 3^{L-1}$ lower bound (conditional proofs assuming the false bound are omitted — see [Refuted Key Results](#refuted-key-results) and `## Formalization Notes`).

## Formalization Notes

The notes below record six mathematical and algorithmic discrepancies found while formalizing Apostolos I. Rikos, Gabriele Oliva, Christoforos N. Hadjicostis, and Karl H. Johansson, *"Distributed Finite Time $k$-means Clustering with Quantized Communucation and Transmission Stopping"* (`arXiv:2207.08232v1`, `Paper.tex`). Each item below is paired with a compiling Lean 4 counterexample satisfying all standing assumptions of the preprint, together with the amended formulation proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Setup 1: Componentwise vs. Lexicographic Leading-Mass Comparison

- **Source location (`arXiv:2207.08232v1`)**: Section V-A, *Setup 1* (, , `Paper.tex:824–835`).
- **Note**: The first displayed inequality selects nodes maximizing the scalar mass count `z_{j'}[\mu_1] \ge z_i[\mu_1]`, and the second displayed inequality requires that among these `z`-maximizing nodes there exists a node `v_j` satisfying `y_{j(\mathrm{dim}_j)}[\mu_1] \ge y_{j'(\mathrm{dim}_j)}[\mu_1]` simultaneously in every coordinate `\mathrm{dim}_j \in \{1, \dots, d\}`. When `d \ge 2`, the componentwise order on `\mathbb{Z}^d` is only partial, so no componentwise dominating node need exist even though Conditions C3–C5 of Algorithm 1 compare `y`-vectors lexicographically.
- **Counterexample (`Papers.arxiv_2207_08232.not_hasComponentwiseLeadingMass_counterexample` in `QuantizedConsensus.lean`)**: On `Digraph.cycleFinThree` (`n = 3 > 2`, strongly connected and loopless) in dimension `d = 2` with `cycleFinThreeInitialY = ![![1, 0], ![0, 1], ![0, 0]]`, every node receives post-reception mass count `z = 1` at `\mu = 0`, yet nodes `1` and `2` receive incomparable vectors `(1, 0)` and `(0, 1)`, so `HasComponentwiseLeadingMass` fails.
- **Formalization**: When `d \le 1`, componentwise and lexicographic leading-mass conditions agree (`hasComponentwiseLeadingMass_iff_hasLexLeadingMass_of_subsingleton`). In general dimension `d`, `HasLexLeadingMass` (maximizing `(z, y)` in `eventTriggerPass`) always holds (`exists_hasLexLeadingMass`), guarantees firing (`leadingMass_eventTriggerPass`), and suffices for exact convergence (`alg1Run_achievesExactQuantizedAverageConsensus`).

---

### 2. Algorithm 1: Event-Trigger Branches C2 and C5 Resetting `pass_j`

- **Source location (`arXiv:2207.08232v1`)**: Section V-A, *Algorithm 1* (, Iteration Steps 2–4, `Paper.tex:780–795`).
- **Note**: Iteration Step 2 sets `\mathrm{pass}_j = 1`, `\mathrm{dim}_j = 1`, while branches C2 (`z_j[\mu+1] < z_j^s[\mu]`) and C5 (`z_j[\mu+1] = z_j^s[\mu]` and `y_{j(\mathrm{dim}_j)}[\mu+1] < y_{j(\mathrm{dim}_j)}^s[\mu]`) state `\mathrm{dim}_j = 0, \text{break}` without updating `\mathrm{pass}_j = 0`, and Step 4 executes whenever `\mathrm{pass}_j = 1`. Taken literally, `\mathrm{pass}_j` remains `1` when C2 or C5 triggers, so a node with empty reception (`z_j[\mu+1] = 0 < z_j^s[\mu]`) overwrites `z_j^s[\mu+1] = 0`, causing division by zero in `q_j^s[\mu+1]`.
- **Counterexample (`Papers.arxiv_2207_08232.literal_c2_c5_pass_bug_counterexample` in `QuantizedConsensus.lean`)**: On `Digraph.cycleFinThree` starting from `cycleFinThreeInitialY`, at step `\mu = 1` node `1` receives `alg1PostReceiveZ = 0 < 1 = st₁.zState 1` (triggering C2); keeping `\mathrm{pass}_1 = 1` produces `literalC2C5NextZState 1 0 1 = 0`.
- **Formalization**: Interpreting `\mathrm{dim}_j = 0` in C2/C5 as resetting `\mathrm{pass}_j = 0` gives `alg1Fires`, requiring `0 < alg1PostReceiveZ` together with `eventTriggerPass`, which preserves `1 \le (alg1Run G rr y₀ μ).zState j` globally (`alg1Run_zState_pos`).

---

### 3. Algorithm 2.A: Cluster-Indicator vs. Unit Denominator Initialization

- **Source location (`arXiv:2207.08232v1`)**: Section V-B, *Algorithm 2* (, Iteration Step 1(b), `Paper.tex:940`) and *Algorithm 2.A* (, Iteration Steps (e)–(f), `Paper.tex:964`, `Paper.tex:968–976`).
- **Note**: Algorithm 2 sets `x_j^{cl}[\mu] = x_j` when node `v_j` belongs to cluster `cl` and `0` otherwise, and Algorithm 2.A invokes Algorithm 1 across all `n` nodes with unit initial weights `z_j[1] = 1`. Under unit weights, Algorithm 1 converges to the network-wide mean `(\sum_{j \in C_{cl}} x_j) / n` rather than the cluster centroid `(\sum_{j \in C_{cl}} x_j) / |C_{cl}|` whenever `|C_{cl}| < n`.
- **Counterexample (`Papers.arxiv_2207_08232.alg2a_unit_denominator_counterexample` in `DistributedKMeans.lean`)**: On `Digraph.cycleFinThree` (`n = 3 > 2`, `k = 2`) with `xℤ = ![![2], ![6], ![12]]` and `assign = ![0, 0, 1]`, unit-weight averaging yields `8/3 ≠ 4` for cluster `0`, `4 ≠ 12` for cluster `1`, and a strictly larger `distanceObjective` than `refinementCentroid`.
- **Formalization**: `alg2aClusterRun` initializes Algorithm 1 with cluster-indicator denominators `clusterInitialZ assign cl j` (`1` if `assign j = cl`, `0` otherwise), guarded against empty clusters via `D'`-step `max`-consensus (`alg2LocalCentroid`), matching `refinementCentroid` (`exactWeightedAverage_clusterInitial_eq_refinementCentroid`).

---

### 4. Algorithm 2.A: Literal `\min`-Consensus Neighbor Subscript `m_j^{cl}`

- **Source location (`arXiv:2207.08232v1`)**: Section V-B, *Algorithm 2.A* (, Iteration Step (d), `Paper.tex:967`; see also Step (a) at `Paper.tex:964`).
- **Note**: Iteration Step (d) writes `m_j^{cl} = \min_{v_i \in \mathcal{N}_j^- \cup \{v_j\}} m_j^{cl}`, using subscript `j` instead of neighbor index `i`. Taken literally, `m_j^{cl}` remains constant equal to node `j`'s initial value and never propagates the network minimum while `M_j^{cl}` converges to the network maximum. (Step (a) also writes `x_j^{cl}[\mu'] / z_j^{cl}[\mu']` with `z_j[\mu'] = 1` instead of comparing running state fractions `q_j^{s, cl}[\mu']`.)
- **Counterexample (`Papers.arxiv_2207_08232.alg2a_literal_min_subscript_counterexample` in `DistributedKMeans.lean`)**: On `Digraph.cycleFinThree` (`D = 2`) with `m₀ = ![0, 1, 2]`, `literalMinUpdate` leaves node `2` fixed at `2 = maxConsensusIter`, while true `minConsensusIter` is `0 ≠ 2`.
- **Formalization**: `minConsensusStep` and `vecMinConsensusIter` take the minimum over `i ∈ G.closedInNeighborhood j`, making `vecMaxConsensusIter = vecMinConsensusIter` after `D'` steps equivalent to network-wide agreement (`alg2aDistributedStoppingHolds_iff`).

---

### 5. Algorithm 2.A: Concurrent `D`-Periodic Stopping vs. Figure 2 Sequential Flowchart

- **Source location (`arXiv:2207.08232v1`)**: Section V-B, *Algorithm 2.A* (, `Paper.tex:960–978`) versus Algorithm 2 prose Steps 1–2 (`Paper.tex:900–908`) and Figure 2 (, `figures/operation_flowchart.pdf`).
- **Note**: Executing distributed stopping concurrently every `D` steps on running snapshots `q_j^{s, cl}[\mu']` can falsely indicate convergence whenever every node transiently shares an intermediate fraction while unmerged mass packets remain buffered in `zBuf`/`yBuf`. In contrast, Figure 2 executes quantized average consensus for all `k` clusters prior to the `D`-step distributed stopping protocol.
- **Counterexample (`Papers.arxiv_2207_08232.alg2a_premature_stopping_counterexample` in `DistributedKMeans.lean`)**: On `Digraph.cycleFinThree` (`n = 3 > 2`, `D = 2`) with `y₀ = ![![0], ![-10], ![-10]]`, at step `\mu = 4` every node holds `qState j 0 = -10` so `vecMaxConsensusIter = vecMinConsensusIter` holds everywhere, even though node `0`'s buffer still holds `zBuf 0 = 1`, `yBuf 0 = ![0]` and the true average `-20 / 3 ≠ -10` is only reached at step `\mu = 7`.
- **Formalization**: Following Figure 2's sequential composition (`alg2a_output_eq_refinementCentroid`, `thm_cluster_convergence`), consensus completes before the `D'`-step distributed stopping verification, ensuring soundness and simultaneous stopping across all nodes.

---

### 6. Problem P1 & Theorems 1–2: Polynomial `n m²` and Network-Size Step Bounds

- **Source location (`arXiv:2207.08232v1`)**: Section IV, *Problem P1* (`Paper.tex:544–555`), Section V-A, *Theorem 1* (, `Paper.tex:840–843`), and Section V-B, *Theorem 2* (, `Paper.tex:986–1015`).
- **Note**: Problem **P1** requests convergence time bounded above by a polynomial function of the communication network, Theorem 1 asserts that under Setup 1 Algorithm 1 reaches exact quantized average consensus within `\mathcal{S}_t \le n m^2` steps on any strongly connected digraph, and Theorem 2 relies on this bound to assert total cluster convergence time `C_t \le T (D + n m^2)`. Because round-robin scheduling and C1–C5 resets can repeatedly force a dominant packet back to the root of a directed spine before advancing one step along the spine, Algorithm 1 exhibits a genuine exponential `\Omega(3^L)` lower bound (`\ge 3^{L-1}` steps on `n = L + 3` nodes and `m = 3L + 3` arcs for every `L \ge 4`), exceeding `n m^2` for all `L \ge 10` and exceeding every polynomial `C (n + m)^p` for sufficiently large `L`, even in scalar dimension `d = 1` (where `HasComponentwiseLeadingMass` holds unconditionally at every step). For small graphs (`n = 2, m = 2` and `Digraph.cycleFinThree` with `n = 3, m = 3`), the `n m^2` bound does hold (`SmallNetworkBounds.lean`).
- **Counterexamples & universal negations (`Papers/arxiv_2207_08232/ExponentialLowerBound.lean`)**:
  - `Papers.arxiv_2207_08232.alg1_exponential_lower_bound`: For every `L \ge 4`, Algorithm 1 on `resetSpineDigraph L` (`n = L + 3`, `m = 3L + 3`) with `resetSpineOrder L` and `resetSpineInitY L` fails to converge within `3^{L-1} - 1` steps.
  - `Papers.arxiv_2207_08232.thm1_nm_sq_bound_counterexample` and `Papers.arxiv_2207_08232.not_thm1_nm_sq_bound`: At `L = 10` (`n = 13 > 2`, `m = 33`, `n m^2 = 14,157 < 19,683 = 3^9`), `resetSpineDigraph 10` is strongly connected and loopless, `HasComponentwiseLeadingMass` holds at every step (`d = 1`), yet Algorithm 1 fails to converge within `14,157` steps, giving a counterexample to Theorem 1's universal `n m^2` claim.
  - `Papers.arxiv_2207_08232.not_alg1_poly_step_bound`: For every `C, p : ℕ`, there exists a strongly connected loopless digraph with `n > 2` and `d = 1` satisfying `HasComponentwiseLeadingMass` at every step on which Algorithm 1 fails to converge within `C (n + m)^p` steps, giving a counterexample to Problem **P1**'s polynomial-bound claim.
  - `Papers.arxiv_2207_08232.thm2_kmeans_nm_sq_bound_counterexample` and `Papers.arxiv_2207_08232.not_thm2_nm_sq_bound`: On `resetSpineDigraph 10` (`D \le 12`, `k = 2 < 13`) with quantized observations `![100]` at node `10` and `![1]` elsewhere and quantized initial centroids `![0, 100]`, the outer $k$-means loop terminates at `T = alg2FirstStopStep x c₀ = 1` with a locally optimal solution to Problem **P1**, yet cluster `0` fails to reach exact consensus at node `10` within `D + 14,157` steps, forcing `C_t > T (D' + n m^2)` and giving a counterexample to Theorem 2's universal `T (D' + n m^2)` claim.
- **Formalization**: Unconditional finite-time convergence (without the polynomial `n m^2` upper bound) holds for arbitrary finite strongly connected digraphs and arbitrary round-robin schedules for both Algorithm 1 (`alg1WeightedRun_achievesExactWeightedQuantizedConsensus`, `alg1Run_achievesExactQuantizedAverageConsensus` in `ConsensusConvergence.lean`) and Algorithm 2 (`thm_cluster_convergence_of_diamBound` for any `D' ≥ G.diam` and `thm_cluster_convergence` for `D' = G.diam` in `DistributedKMeans.lean`, proving `T \le k^n`, simultaneous `D'`-step stopping, `C_t \le T (D' + \max_{t < T} S_t)`, and Problem **P1** local optimality).

## Source & Attribution

- **Title**: *Distributed Finite Time k-means Clustering with Quantized Communucation and Transmission Stopping*
- **Author(s)**: Apostolos I. Rikos, Gabriele Oliva, Christoforos N. Hadjicostis, Karl H. Johansson
- **Copyright**: Copyright © 2022 Apostolos I. Rikos, Gabriele Oliva, Christoforos N. Hadjicostis, Karl H. Johansson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.08232 (`arXiv:2207.08232v1`); arXiv eess.SY (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

- **Axiom footprint**: Standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`), verified across all declarations exported by `Papers.arxiv_2207_08232`.
- **Mathematical scope**: Covers Sections II–V (definitions, Assumptions 1–2, Remarks 1–2, Problem **P1**, synchronous $\max$/$\min$-consensus, Algorithm 1, Setup 1, Theorem 1, Algorithm 2, Algorithm 2.A, Figure 2 sequential operation, and Theorem 2) from `Paper.tex` (`arXiv:2207.08232v1`).
- **Source discrepancies & repairs**: Six discrepancies between the literal preprint text (`arXiv:2207.08232v1`) and the implemented mathematics—most notably an exponential $\Omega(3^{L-1})$ lower bound refuting the polynomial $n m^2$ step bounds claimed in Theorems 1 and 2 and the polynomial convergence-time claim in Problem **P1**—are documented with compiling counterexamples, universal negations, and repaired unconditional finite-time convergence theorems in `## Formalization Notes`. Theorem 1's $n m^2$ bound is proved unconditionally for all 2-node strongly connected loopless digraphs and for `Digraph.cycleFinThree`.
- **Empirical evaluations (Section VI)**: Numerical Monte Carlo trials over random 100-node and 1000-node networks (Figures 3–5 and Table I) are empirical simulation plots rather than mathematical claims; `intended_domain_kmeans_witness` in `DistributedKMeans.lean` formally verifies an end-to-end finite-time $k$-means clustering execution on `Digraph.cycleFinThree` ($n = 3$, $m = 3$, $D = 2$, $d = 2$, $k = 2$).

## Refuted Key Results

Under all standing and local hypotheses of `arXiv:2207.08232v1`, the polynomial convergence-time bounds claimed in the preprint are refuted under standard Lean axioms (see `## Formalization Notes` for full details and repairs):

- **Theorem 1 (, `Paper.tex:840–843`, `arXiv:2207.08232v1`) — polynomial $n m^2$ step bound**: Disproved by `Papers.arxiv_2207_08232.alg1_exponential_lower_bound` (exponential $\ge 3^{L-1}$ lower bound on `resetSpineDigraph L`, $n = L + 3$, $m = 3L + 3$, for all $L \ge 4$), `Papers.arxiv_2207_08232.thm1_nm_sq_bound_counterexample` (explicit $L = 10$ counterexample with $n = 13 > 2$, $m = 33$, $d = 1$, $n m^2 = 14157 < 3^9$ satisfying `HasComponentwiseLeadingMass` at every step), and `Papers.arxiv_2207_08232.not_thm1_nm_sq_bound` (direct universal negation). Unconditional finite-time convergence without the $n m^2$ bound is proved in `Papers.arxiv_2207_08232.alg1Run_achievesExactQuantizedAverageConsensus`.
- **Problem P1 (`Paper.tex:544–555`, `arXiv:2207.08232v1`) — arbitrary polynomial network-size bound**: Disproved by `Papers.arxiv_2207_08232.not_alg1_poly_step_bound` (for every $C, p \in \mathbb{N}$, there exists a strongly connected loopless digraph with $n > 2$, $d = 1$ satisfying Setup 1 at every step on which Algorithm 1 fails to converge within $C (n + m)^p$ steps).
- **Theorem 2 (, `Paper.tex:986–1015`, `arXiv:2207.08232v1`) — polynomial $T (D + n m^2)$ step bound**: Disproved by `Papers.arxiv_2207_08232.thm2_kmeans_nm_sq_bound_counterexample` and `Papers.arxiv_2207_08232.not_thm2_nm_sq_bound` (on `resetSpineDigraph 10` with $k = 2 < 13$, $d = 1$, quantized observations and initial centroids, $T = 1$, yet $C_t > T (D' + n m^2)$). Unconditional finite-time convergence to a locally optimal solution of Problem **P1** with $T \le k^n$ and $C_t \le T (D' + \max_{t < T} S_t)$ is proved in `Papers.arxiv_2207_08232.thm_cluster_convergence_of_diamBound` and `Papers.arxiv_2207_08232.thm_cluster_convergence`.
**Downstream results not formalized (depend on refuted Theorem 1 polynomial $n m^2$ bound)**: The polynomial bound $C_t \le T (D + n m^2)$ in Theorem 2 (, `Paper.tex:986–1015`) and the polynomial convergence-time requirement in Problem **P1** (`Paper.tex:554`) are refuted directly (`Papers.arxiv_2207_08232.not_thm2_nm_sq_bound`, `Papers.arxiv_2207_08232.not_alg1_poly_step_bound`) rather than proved conditionally; zero wrappers assuming the false bound are included.

## Canonical Upstream Reuse

- Directed graphs, strong connectivity, looplessness, out-/in-degrees, arc counts, directed walks, directed distance, network diameter, and `Digraph.cycleFinThree` from `PaperLib.Combinatorics.Digraph.Metric` and `TauCeti`.
- Voronoi clusters and within-cluster sum of squares (`IsClusterPartition`, `voronoiCluster`, `clusterWCSS`, `partitionWCSS`, `Finset.centroid`) from `PaperLib.Statistics.Clustering.KMeans`.
- Euclidean space `EuclideanSpace ℝ (Fin d)` and lexicographic ordering `toLex` (`Lex`) from `Mathlib`.

## Module Map

All declarations live inside `namespace Papers.arxiv_2207_08232`.

- [`Papers/arxiv_2207_08232.lean`](Papers/arxiv_2207_08232/): Umbrella module importing and re-exporting all 11 formalization leaves below.
- [`Defs.lean`](Papers/arxiv_2207_08232/Defs.lean): Round-robin schedules (`RoundRobinOrder`), synchronous $\max$/$\min$-consensus operators, quantized Euclidean embedding (`quantizedToEuclidean`), binary association matrices and Problem **P1** objective (`kmeansObjective`, `distanceObjective`, `refinementCentroid`, `IsLocallyOptimalKMeansSolution`), and Algorithm 1 state/transition definitions (`QuantizedConsensusState`, `eventTriggerPass`, `alg1WeightedRun`, `alg1Run`).
- [`MaxMinConsensus.lean`](Papers/arxiv_2207_08232/MaxMinConsensus.lean): Section II digraph degree/arc/diameter bounds, round-robin periodicity (`exists_roundRobinOrder`, `cycleFinThreeOrder`), and Section III $\max$/$\min$-consensus convergence within `G.diam` steps plus distributed vector stopping (`vecMaxConsensusIter_eq_vecMinConsensusIter_iff`).
- [`KMeansOptimality.lean`](Papers/arxiv_2207_08232/KMeansOptimality.lean): Section IV quantized embedding injectivity, association-matrix/assignment bijection, nearest-centroid assignment optimality, integer-ratio empirical centroids (`refinementCentroid_quantized_coord_eq_div`), Lloyd one-step descent, and Problem **P1** block-coordinate local optimality (`isLocallyOptimalKMeansSolution_of_fixedPoint`).
- [`QuantizedConsensus.lean`](Papers/arxiv_2207_08232/QuantizedConsensus.lean): Section V-A Algorithm 1 mass conservation (`alg1WeightedRun_totalZ_eq`, `alg1WeightedRun_totalY_eq`), lexicographic state monotonicity, denominator positivity (`alg1Run_zState_pos`), support consistency, Setup 1 leading-mass analysis (`HasComponentwiseLeadingMass`, `HasLexLeadingMass`), and Section V-A counterexamples (`not_hasComponentwiseLeadingMass_counterexample`, `literal_c2_c5_pass_bug_counterexample`).
- [`ConsensusConvergence.lean`](Papers/arxiv_2207_08232/ConsensusConvergence.lean): Fiberwise packet evolution, active-packet cardinality decay (`card_alg1ActiveFinset_step_le`), leading-mass persistence, and unconditional finite-time exact quantized average consensus (`alg1WeightedRun_achievesExactWeightedQuantizedConsensus`, `alg1Run_achievesExactQuantizedAverageConsensus`) on arbitrary finite strongly connected digraphs.
- [`SmallNetworkBounds.lean`](Papers/arxiv_2207_08232/SmallNetworkBounds.lean): Unconditional $n m^2$ convergence proofs for Algorithm 1 on every 2-node strongly connected loopless digraph (`convergesWithinSteps_fin_two_all`) and on `Digraph.cycleFinThree` (`weightedConvergesWithinSteps_cycleFinThree_all`, `convergesWithinSteps_cycleFinThree_all`, `convergesWithinSteps_cycleFinThree_of_order`).
- [`ResetSpineDigraph.lean`](Papers/arxiv_2207_08232/ResetSpineDigraph.lean): Parametric reset-spine digraph family `resetSpineDigraph L`, explicit round-robin ordering `resetSpineOrder L`, exponential step recurrences (`spineFromZeroSteps`, `reachSpineSteps`), and step-field reduction helpers.
- [`ResetSpineTransport.lean`](Papers/arxiv_2207_08232/ResetSpineTransport.lean): Symbolic single-packet invariant `SinglePacketAt` and inductive exponential transport lemmas (`spineFromZeroSteps_transport`, `reachSpineSteps_from_10`).
- [`ResetSpineBootstrap.lean`](Papers/arxiv_2207_08232/ResetSpineBootstrap.lean): Bootstrap phase trace (`0 → 2 → 5 → 10`) and invariance of target node `L` up to `reachSpineSteps (L - 2)` (`weighted_zState_final_unchanged_le_reachSpineSteps`).
- [`ExponentialLowerBound.lean`](Papers/arxiv_2207_08232/ExponentialLowerBound.lean): Exponential lower bound $3^{L-1}$ for Algorithm 1 (`alg1_exponential_lower_bound`), super-polynomial refutation of Problem **P1** (`not_alg1_poly_step_bound`), and explicit $L = 10$ counterexamples and universal negations refuting the $n m^2$ step bounds in Theorem 1 (`thm1_nm_sq_bound_counterexample`, `not_thm1_nm_sq_bound`) and Theorem 2 (`thm2_kmeans_nm_sq_bound_counterexample`, `not_thm2_nm_sq_bound`).
- [`DistributedKMeans.lean`](Papers/arxiv_2207_08232/DistributedKMeans.lean): Section V-B diameter/cluster-count assumptions, leader broadcast convergence (`leaderBroadcast_converges_in_diam`), Algorithm 2 and Algorithm 2.A labeled weighted consensus and stopping, Algorithm 2.A discrepancy counterexamples (`alg2a_unit_denominator_counterexample`, `alg2a_literal_min_subscript_counterexample`, `alg2a_premature_stopping_counterexample`), outer-loop WCSS descent and $T \le k^n$ termination (`alg2FirstStopStep`, `exists_alg2StoppingCondition_le_card_pow`), amended Theorem 2 (`thm_cluster_convergence_of_diamBound`, `thm_cluster_convergence`), and Section VI simulation witness (`intended_domain_kmeans_witness`).

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2207_08232'
lake exe axioms --module 'Papers.arxiv_2207_08232'
```
