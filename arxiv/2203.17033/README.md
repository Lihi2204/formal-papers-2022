# Formalization of *An optimization model with stochastic variables for flexible production logistics planning* (`arXiv:2203.17033v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of the mathematical optimization models, chance-constrained and Sample Average Approximation (`SAA`) reformulations, Gaussian travel-time laws, and experimental route schedules from `arXiv:2203.17033v1`.

## Formalization Notes

**Source**: Yongkuk Jeong, Gianpiero Canessa, Erik Flores-García, Tarun Kumar Agrawal, and Magnus Wiktorsson, *"An optimization model with stochastic variables for flexible production logistics planning"*, `arXiv:2203.17033v1` (`2022-03-31`, https://arxiv.org/abs/2203.17033), compiled from `main.tex`.

Below we record four statement and indexing discrepancies in the compiled `.tex` of `arXiv:2203.17033v1`, each paired with a compiling Lean 4 counterexample on the paper's actual optimization/probabilistic carriers and a proved amended statement, followed by routine typographical notes handled quietly during formalization.

---

### 1. Fixed Delivery Index `1 + n` vs. Paired Delivery Index `i + n` in Eqs. (3) and (14)

- **Source location (`arXiv:2203.17033v1`)**: Section 4.1, Eq. (3) (`main.tex` line 157) and Section 4.2, Eq. (14) (`main.tex` line 193).
- **Note**: Both equations write
  $$\sum_{j \in V} x_{k,(i,j)} - \sum_{j \in V : (j,t) \in E} x_{k,(1+n,j)} = 0, \qquad \forall i \in P,\ \forall k \in K,$$
  indexing the delivery node as the fixed node $1 + n$ (task 1's delivery node) rather than the paired delivery node $i + n$ associated with pickup $i \in P = \{1, \dots, n\}$ (compare Eq. (8) on line 162, which writes $w_{k,i} + d_{(i,i+n)} \le w_{k,i+n}$). As explained on line 167, constraints (2)–(3) are intended to guarantee that each pickup–delivery pair is visited by the same vehicle, whereas fixing $1 + n$ equates every pickup indicator on vehicle $k$ to vehicle $k$'s indicator at delivery node $1 + n$, which fails on multi-vehicle schedules including the paper's own Table 1 deterministic solution (`main.tex` lines 216–227).
- **Lean counterexample**: `Papers.arxiv_2203_17033.not_literal_c2_table1Chains` in `Papers/arxiv_2203_17033/SampleAverageAndExperiments.lean` proves that the paper's 5-MHE, 6-task Table 1 route schedule `chainFlow table1Chains` satisfies repaired `IsDMRoutingFeasible` yet violates the literal `1 + n` (`deliveryIdx 0`) equation on MHE 1 (`k = 0`) and task 3 (`i = 2`, pickup `3`, delivery `9`), because MHE 1 serves `(3, 9)` and `(5, 11)` while MHE 2 serves `(1, 7)`.
- **Formalized statement**: `Papers.arxiv_2203_17033.IsDMRoutingFeasible` in `Papers/arxiv_2203_17033/DeterministicModel.lean` pairs each `pickupIdx i` with `deliveryIdx i`, and `Papers.arxiv_2203_17033.IsDMRoutingFeasible.existsUnique_vehicle_pickup` proves that every pickup–delivery pair `(pickupIdx i, deliveryIdx i)` is served by a unique vehicle.

---

### 2. Dummy Summation Index `j` in Terminal Arrival Constraints, Eqs. (5) and (16)

- **Source location (`arXiv:2203.17033v1`)**: Section 4.1, Eq. (5) (`main.tex` line 159) and Section 4.2, Eq. (16) (`main.tex` line 195).
- **Note**: Both equations write
  $$\sum_{j \in V} x_{k,(i,2n+1)} = 1, \qquad \forall k \in K,$$
  summing over $j \in V$ while the summand $x_{k,(i,2n+1)}$ depends on an unbound predecessor index $i$ rather than $j$. Because $|V| = 2n + 2 \ge 2$ for every $n \in \mathbb{N}$, summing a constant binary value $x_{k,(i,2n+1)} \in \{0, 1\}$ over $j \in V$ yields $(2n + 2) x_{k,(i,2n+1)} \in \{0, 2n + 2\}$, which can never equal $1$. As stated on line 167, constraint (5) is intended to ensure that every vehicle finishes at terminal node $2n + 1$, i.e., $\sum_{i \in V} x_{k,(i,2n+1)} = 1$.
- **Lean counterexample**: `Papers.arxiv_2203_17033.not_exists_binary_literal_c4` in `Papers/arxiv_2203_17033/SampleAverageAndExperiments.lean` proves that for every $n \in \mathbb{N}$, vehicle $k$, predecessor $i$, and binary variable `IsBinary (x k i (terminalIdx n))`, $\sum_{j \in \mathrm{Fin}(2n+2)} x_{k,i,2n+1} \ne 1$.
- **Formalized statement**: `Papers.arxiv_2203_17033.IsDMRoutingFeasible` sums over predecessor nodes `∑ i : Fin (2 * n + 2), x k i (terminalIdx n) = 1`, which is satisfied by every chain flow (`Papers.arxiv_2203_17033.isDMRoutingFeasible_chainFlow`) including Table 1 and Table 2 (`Papers.arxiv_2203_17033.table1_and_table2_routing_properties`).

---

### 3. Lower Time-Window Relaxation $a_i z_\omega \le w_{k,i,\omega}$ on Line 201 of `SPM(d)`

- **Source location (`arXiv:2203.17033v1`)**: Section 4.2, `SPM(d)` time-window constraint (Eq. (20), `main.tex` line 201) and parameter specification (`main.tex` line 207).
- **Note**: Line 207 introduces five Big-$M$ constants $M_1, \dots, M_5$ and binary indicator variables $z_\omega \in \{0, 1\}$ selecting which scenarios $\omega \in \Omega$ are ignored ($z_\omega = 0$ when scenario $\omega$ is enforced, $z_\omega = 1$ when scenario $\omega$ is ignored). However, line 201 prints
  $$a_i z_\omega \le w_{k,i,\omega} \le b_i + M_4 z_\omega, \qquad \forall i \in V,\ \forall k \in K,\ \omega \in \Omega,$$
  omitting $M_5$ and multiplying $a_i$ by $z_\omega$ rather than $1 - z_\omega$ (or subtracting $M_5 z_\omega$). When a node has a strictly positive earliest service time $a_i > 0$ (such as Task 1's window $[10, 30]$ in Section 3.2, line 129), setting $z_\omega = 0$ on a non-ignored scenario reduces $a_i z_\omega \le w_{k,i,\omega}$ to $0 \le w_{k,i,\omega}$, permitting $0 \le w_{k,i,\omega} < a_i$ in violation of the chance-constrained time window $a_i \le w_{k,i,\omega}$ (lines 183–185), while setting $z_\omega = 1$ on an ignored scenario enforces $a_i \le w_{k,i,\omega}$ instead of relaxing it.
- **Lean counterexample**: `Papers.arxiv_2203_17033.exists_literal_lower_window_violation` in `Papers/arxiv_2203_17033/SampleAverageAndExperiments.lean` constructs a complete `1`-task, `1`-vehicle, `2`-scenario PDPTW instance with strictly positive off-diagonal travel times $d_\omega(u, v) > 0$ ($u \ne v$), positive scenario probabilities $p = (1/2, 1/2)$ summing to $1$, reliability parameter $\alpha = 1/2$ ($0 \le \alpha < 1$), $[a_{\mathrm{pickup}(0)}, b_{\mathrm{pickup}(0)}] = [10, 30]$, `IsDMRoutingFeasible x`, `HasValidDepotArcs x`, and binary $z = (0, 1)$ satisfying **all** literal `SPM(d)` constraints (Eqs. (13)–(23) with $a_i z_\omega \le w_{k,i,\omega} \le b_i + M_4 z_\omega$) while giving a counterexample to `IsCCPDPTWFeasible` on `scenarioProbMeasure p`.
- **Formalized statement**: `Papers.arxiv_2203_17033.IsSPMTimingFeasible` and `Papers.arxiv_2203_17033.IsSPMFeasible` in `Papers/arxiv_2203_17033/StochasticModel.lean` restore the $M_5$ Big-$M$ relaxation `a i - M₅ * z ω ≤ w k i ω ≤ b i + M₄ * z ω` (with parameter-free variant `a i * (1 - z ω) ≤ w k i ω` for $a_i \ge 0$ in `Papers.arxiv_2203_17033.IsSPMZeroLowerFeasible` and `IsSPMZeroLowerFeasible.toIsSPMFeasible`), establishing exact equivalence with the chance-constrained formulation in `Papers.arxiv_2203_17033.exists_wz_isSPMFeasible_iff_exists_isCCPDPTWFeasible` and `Papers.arxiv_2203_17033.spmOptVal_eq_ccOptVal`.

---

### 4. Negative-Draw Probability and Mean Under Truncated/Clipped `N(1, 0.25)` Travel-Time Multipliers (Section 5, Line 214)

- **Source location (`arXiv:2203.17033v1`)**: Section 5 (`Experimental results`, `main.tex` line 214).
- **Note**: Line 214 models uncertain arc travel times via a normal multiplier with mean $1$ and variance $0.25$ ($\sigma = 0.5$):
  $$\tilde{d}_e \sim \max\{N(1, 0.25), 0\}\, d_e,$$
  stating that *"With these parameter, the probability of obtaining a negative speed was less than 2%, however those results where discarded. Therefore, we can see that $\mathbb{E}[\tilde{d}_e] = d_e, \forall e \in E$, except we control the variance by adjusting the min and max parameter."*
  1. For $U \sim N(1, 0.25)$ (variance $\sigma^2 = 0.25$, standard deviation $\sigma = 0.5$), $\mathbb{P}(U < 0) = \Phi((0 - 1)/0.5) = \Phi(-2) = Q(2) \approx 0.0227501$, which is approximately $2.28\%$ (slightly above $2\%$, though below $2.3\%$).
  2. For every arc with $d_e > 0$, one-sided clamping $\max(U, 0)\, d_e$ has expectation $(1 - Q(2) + 0.5\,\phi(2))\, d_e > d_e$, and one-sided conditioning on $U \ge 0$ ("those results where discarded") has expectation $(1 + 0.5\,\phi(2)/(1 - Q(2)))\, d_e > d_e$; exact mean preservation $\mathbb{E}[\tilde{d}_e] = d_e$ holds instead when truncation is applied symmetrically on $[0, 2]$ around the mean $1$ (matching the concluding clause *"adjusting the min and max parameter"*).
- **Lean counterexamples**: In `Papers/arxiv_2203_17033/SampleAverageAndExperiments.lean`:
  - `Papers.arxiv_2203_17033.gaussianReal_one_quarter_neg_prob_eq_gaussianQ_two`, `Papers.arxiv_2203_17033.gaussianQ_two_enclosure`, and `Papers.arxiv_2203_17033.not_gaussianReal_one_quarter_neg_prob_lt_two_percent` prove `(gaussianReal 1 (1 / 4)).real (Set.Iio 0) = gaussianQ 2`, `22 / 1000 < gaussianQ 2 < 23 / 1000`, and `¬ (gaussianReal 1 (1 / 4)).real (Set.Iio 0) < 2 / 100`.
  - `Papers.arxiv_2203_17033.integral_clippedNormal_gt_self` and `Papers.arxiv_2203_17033.integral_posTruncatedNormal_gt_self` prove that both `clippedNormalLaw m v de` and `posTruncatedNormalLaw m v de` have expectation strictly greater than `m * de` whenever `v ≠ 0` and `0 < de`.
- **Amended statements**: `Papers.arxiv_2203_17033.gaussianQ_two_enclosure` certifies the tight bound $Q(2) \in (0.022, 0.023)$, `Papers.arxiv_2203_17033.integral_clippedNormal_eq` and `Papers.arxiv_2203_17033.integral_posTruncatedNormal_eq` give exact closed-form expectations for both one-sided constructions, and `Papers.arxiv_2203_17033.integral_symmTruncatedNormal_eq_self` proves `∫ x, x ∂(symmTruncatedNormalLaw m v de) = m * de` for symmetric truncation on $[0, 2m]$ (`0 < m`, `v ≠ 0`).

---

### Minor Typographical Notes (Handled Directly in Definitions)

The following routine notation slips do not form standalone mathematical claims and are resolved directly in the Lean definitions:

- **Unbound arc variable `t` in $(j, t) \in E$** (`main.tex` lines 157, 160, 193, 196): On the complete graph $G(V, E)$ (line 146), the filter $(j, t) \in E$ contains an unbound symbol $t$ and is redundant; sums range over `Fin (2 * n + 2)` (with optional no-self-loop and depot-direction conditions separated cleanly into `HasValidDepotArcs`).
- **Node count and service-node symbol `N`** (`main.tex` lines 146, 161, 191, 198): Line 146 refers to $n$ tasks as "a total of $n$ nodes" while defining $V = \{0, 1, \dots, 2n + 1\}$, and writes $i \in N$ for the service-node set $P \cup D$ (`serviceNodes n`, cardinality $2n$ via `card_serviceNodes`); line 191 writes $\min_{x, w, c}$ where the binary scenario-exclusion variable in Eqs. (18)–(21), (23) is $z$.
- **Recourse index $\omega$ in Eq. (11) and `alpha` typo on line 188** (`main.tex` lines 177–188): After line 177 introduces scenario-dependent service times $w_{k,i,\omega}$, Eq. (11) omits the $\omega$ subscript on $w_{k,i}$; `StochasticModel.lean` formalizes both the recourse chance constraint (`IsCCPDPTWFeasible`) and the non-anticipative specialization (`IsStaticCCPDPTWFeasible`, `IsStaticCCPDPTWFeasible.toCCPDPTWFeasible`).
- **Cardinality bars in uniform SAA weights** (`main.tex` line 209): Prints $p_\omega = \frac{1}{\hat{\Omega}}$ for $\frac{1}{|\hat{\Omega}|}$, formalized as `saaUniformWeights m = fun _ : Fin m ↦ (m : ℝ)⁻¹` (guarded by `0 < m` in `saaUniformWeights_sum`).

## Source & Attribution

- **Title**: *An optimization model with stochastic variables for flexible production logistics planning*
- **Authors / Creators**: Yongkuk Jeong, Gianpiero Canessa, Erik Flores-García, Tarun Kumar Agrawal, and Magnus Wiktorsson (KTH Royal Institute of Technology)
- **Source**: `arXiv:2203.17033v1` (`2022-03-31`), https://arxiv.org/abs/2203.17033
- **Copyright**: Copyright © 2022 Yongkuk Jeong, Gianpiero Canessa, Erik Flores-García, Tarun Kumar Agrawal, and Magnus Wiktorsson, retained under the license below.
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — canonical summary https://creativecommons.org/licenses/by/4.0/ and full legal code https://creativecommons.org/licenses/by/4.0/legalcode.
- **Disclaimer of Warranties**: The source work is licensed "as-is" and without warranties of any kind, as set out in Section 5 (Disclaimer of Warranties and Limitation of Liability) of CC BY 4.0.
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2203_17033.lean` and `Papers/arxiv_2203_17033/*.lean`, together with this `README.md`, constitute an AI-generated formalization adapted from the `arXiv:2203.17033v1` LaTeX preprint, including explicit index and Big-$M$ statement repairs documented in `## Formalization Notes`.
- **Non-Endorsement**: Neither the original authors, KTH Royal Institute of Technology, nor arXiv endorse this adapted formalization or its authors' use of the source work.

---

## Mathematical Scope & Verification Status

All proofs in `Papers.arxiv_2203_17033` are verified in Lean 4 (`v4.36.0`) with standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only, with zero `sorry`s, zero custom axioms, and zero open-conjecture hypotheses.

- **Formalized content (Sections 4.1, 4.2, and 5)**:
  - **Section 4.1 (`Modified PDPTW`, `DM(d)`)**: Complete network indexing on $V = \{0, \dots, 2n + 1\}$ (`Fin (2 * n + 2)`), deterministic routing and timing constraints, optimal objective value `dmOptVal` and finite attainment, unique vehicle assignment for each pickup–delivery task pair, pure arc-flow transport, bidirectional equivalence with duplicate-free per-vehicle service chains, monotonicity in Big-$M$ and travel times, and a concrete 2-vehicle non-degenerate witness.
  - **Section 4.2 (`Stochastic modified PDPTW`, `SPM(d)` & `SAA`)**: Two-stage joint chance-constrained PDPTW (`IsCCPDPTWFeasible`, alongside static non-anticipative `IsStaticCCPDPTWFeasible`), finite-scenario Big-$M$ MILP `SPM(d)` (`IsSPMFeasible` and parameter-free lower-window `IsSPMZeroLowerFeasible`), exact equivalence between `SPM(d)` and the finite-scenario chance-constrained problem (`exists_wz_isSPMFeasible_iff_exists_isCCPDPTWFeasible`, `spmOptVal_eq_ccOptVal`), robust $\alpha = 0$ characterization and worst-case supremum lifting (`isSPMFeasible_zero_alpha_iff`, `IsDMFeasible.toSPMFeasible_zero_alpha_of_le`), uniform-weight Sample Average Approximation (`IsSAASPMFeasible`, `saaSpmOptVal`), canonical Bellman–Ford earliest-arrival recourse (`canonicalRecourse`, `isCCPDPTWFeasible_canonicalRecourse_iff`), and finite-sample Hoeffding concentration bounds (`saa_static_route_violation_prob_le`, `saa_uniform_feasibility_prob_le`).
  - **Section 5 (`Experimental results`)**: Deterministic travel-time kinematics $d_e = c_e / v$ (`detTravelTime`, $v = 1.5$ m/s), probability laws for clamped $\max(N(1, 0.25), 0)\, d_e$, discarded-negative $N(1, 0.25) \mid_{U \ge 0}\, d_e$, and symmetric $[0, 2]$-truncated $N(1, 0.25)$, exact tail identity $\mathbb{P}(U < 0) = Q(2)$ with certified enclosure $0.022 < Q(2) < 0.023$, exact expectation formulas and strict upward-bias / mean-preservation theorems, and full routing feasibility verification of the 5-MHE, 6-task schedules in Table 1 and Table 2 (`table1_and_table2_routing_properties`).
- **Scope boundary**:
  - Sections 1–3 and Section 6 consist of qualitative industrial context, literature survey, and concluding discussion without mathematical theorems.
  - In Section 5, the manuscript does not tabulate the exact pairwise layout arc lengths $c_e$ or the full numerical table of task time windows $[a_i, b_i]$ used in the authors' 1,000-trial Monte Carlo test script, so the empirical `% Failure` columns and the `320`-meter total distance figure in Tables 1–2 are not numerically re-simulated; instead, the exact Table 1 and Table 2 5-MHE node chains, kinematics $d_e = c_e / v$, and truncated-normal probability/expectation claims are proved symbolically.

---

## Section-to-Module Mapping

| Source section (`arXiv:2203.17033v1`) | Module | Key declarations |
|:--- |:--- |:--- |
| Umbrella re-export | `Papers/arxiv_2203_17033.lean` | Re-exports all three submodules |
| Section 4.1: Modified PDPTW (Eqs. (1)–(10), lines 140–168) | `Papers/arxiv_2203_17033/DeterministicModel.lean` | `sourceIdx`, `terminalIdx`, `pickupIdx`, `deliveryIdx`, `serviceNodes`, `nodeToAug`, `IsDMRoutingFeasible`, `IsDMTimingFeasible`, `IsDMFeasible`, `dmOptVal`, `IsDMOptimal`, `IsDMRoutingFeasible.existsUnique_vehicle_pickup`, `IsDMFeasible.exists_vehicle_chains`, `isDMFeasible_chainFlow`, `exists_isDMOptimal_of_nonempty`, `exists_nontrivial_dm_two_vehicle_witness` |
| Section 4.2: Stochastic modified PDPTW (Eqs. (11)–(23), lines 169–208) | `Papers/arxiv_2203_17033/StochasticModel.lean` | `ccTimingEvent`, `IsCCPDPTWFeasible`, `isCCPDPTWFeasible_iff_isMeasureJCCFeasible`, `IsStaticCCPDPTWFeasible`, `ccOptVal`, `IsSPMFeasible`, `IsSPMZeroLowerFeasible`, `spmOptVal`, `IsSPMOptimal`, `exists_isSPMOptimal_of_nonempty`, `scenarioProbMeasure`, `exists_wz_isSPMFeasible_iff_exists_isCCPDPTWFeasible`, `spmOptVal_eq_ccOptVal`, `isSPMFeasible_zero_alpha_iff`, `IsDMFeasible.toSPMFeasible_zero_alpha_of_le`, `exists_nontrivial_spm_three_scenario_witness` |
| Section 4.2 (`SAA`, line 209) & Section 5 (Tables 1 and 2, lines 211–245) | `Papers/arxiv_2203_17033/SampleAverageAndExperiments.lean` | `saaUniformWeights`, `IsSAASPMFeasible`, `saaSpmOptVal`, `exists_isSAASPMOptimal_of_nonempty`, `saa_exists_wz_iff_isSampleJCCFeasible`, `canonicalRecourse`, `isCCPDPTWFeasible_canonicalRecourse_iff`, `saa_static_route_violation_prob_le`, `saa_uniform_feasibility_prob_le`, `detTravelTime`, `clippedNormalLaw`, `posTruncatedNormalLaw`, `symmTruncatedNormalLaw`, `gaussianReal_one_quarter_neg_prob_eq_gaussianQ_two`, `gaussianQ_two_enclosure`, `integral_clippedNormal_eq`, `integral_posTruncatedNormal_eq`, `integral_symmTruncatedNormal_eq_self`, `table1Chains`, `table2Chains`, `table1_and_table2_routing_properties` |

Statement discrepancies and formalization repairs are documented in `## Formalization Notes`.
