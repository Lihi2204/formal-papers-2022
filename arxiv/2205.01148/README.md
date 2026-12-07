# Random Multi-Hooking Networks (`arXiv:2205.01148v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Random multi-hooking networks* by Kiran R. Bhutani, Ravi Kalpathy, and Hosam Mahmoud (`arXiv:2205.01148v1`). All declarations reside in `namespace Papers.arxiv_2205_01148` and are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record minor mathematical statement discrepancies identified while formalizing Kiran R. Bhutani, Ravi Kalpathy, and Hosam Mahmoud, *Random multi-hooking networks* (`arXiv:2205.01148v1`, `main.tex`). For each item, the codebase includes both a compiling counterexample on the intended multigraph and sequence carriers satisfying all standing assumptions and the amended statement proved under standard Lean axioms.

### 1. Section 5.3 (`main.tex`, lines 864–875): Constant Building Sequence Average Depth Formula

- **Compiled statement**: For a constant building sequence $k_n = k \ge 1$, lines 865–875 write $\tau_i = (\tau_0 - 1) i + \tau_0$ and deduce
  $$\mathbb{E}[D_n] = \frac{T_0 k}{\tau_0 - 1} H_n\!\left(\frac{\tau_0}{\tau_0 - 1}\right) + D_0 \sim \frac{T_0 k}{\tau_0 - 1} \ln n.$$
- **Note**: By equation `\ref{Eq:taun2}` (`main.tex`, line 378), $\tau_i = (\tau_0 - 1)\sum_{m=0}^{i-1} k_m + \tau_0 = (\tau_0 - 1) k i + \tau_0$. Factoring $(\tau_0 - 1) k$ from the denominator cancels the factor of $k$ in the numerator $\sum_{i=1}^n \frac{k}{\tau_i}$, so the displayed formulas coincide with the true values when $k = 1$ but carry an extra factor of $k$ whenever $k \ge 2$.
- **Counterexamples**: On the 2-vertex complete seed $G_0 = K_2$ (`k2Seed`, $\tau_0 = 2$, $T_0 = 1$, $D_0 = 1/2$) with constant building sequence $k_n = 2 \le \tau_0$ and $n = 1$, the actual expected depth is $\mathbb{E}[D_1] = 1$, whereas the displayed formula gives $2 \cdot \frac{1}{3} + \frac{1}{2} = \frac{7}{6}$ (`Papers.arxiv_2205_01148.expected_randomNode_depth_k2Seed_const_two_one_ne` in `DistanceProfile.lean`; see also `sum_Icc_const_div_hookingOrder_two_ne` in `HarmonicAsymptotics.lean`). Asymptotically as $n \to \infty$, $\mathbb{E}[D_n] \sim \ln n$ rather than $2 \ln n$ (`Papers.arxiv_2205_01148.not_isEquivalent_expected_randomNode_depth_k2Seed_const_two` in `DistanceProfile.lean`).
- **Amended statements**: `Papers.arxiv_2205_01148.expected_randomNode_depth_const` and `Papers.arxiv_2205_01148.isEquivalent_expected_randomNode_depth_const` in `DistanceProfile.lean` prove
  $$\mathbb{E}[D_n] = \frac{T_0}{\tau_0 - 1} H_n\!\left(\frac{\tau_0}{(\tau_0 - 1) k}\right) + D_0 \sim \frac{T_0}{\tau_0 - 1} \ln n$$
  for every $1 \le k \le \tau_0$.

### 2. Section 4.1, Remark 4.3 (`main.tex`, line 470): Proportional-Age Phase Constant Term on Recursive Trees

- **Compiled statement**: For the recursive tree grown from $K_2$ ($\tau_0 = 2$, $\delta = 1$, $h^* = 1$, $k_n = 1$), line 461 establishes the exact identity $\mathbb{E}[X_{j:n}] = H_{n+1} - H_{j+1} + 1$, and line 470 writes $\mathbb{E}[X_{j:n}] \sim \ln(1 / \rho)$ when $j \sim \rho n$ with $0 < \rho < 1$.
- **Note**: In the proportional-age regime $j(n) \sim \rho n$ ($0 < \rho < 1$), the harmonic difference $H_{n+1} - H_{j(n)+1}$ converges to the finite constant $\ln(1 / \rho)$, so the $+1$ term from the initial seed degree $\delta = 1$ does not become negligible: $\mathbb{E}[X_{j(n):n}] \to \ln(1 / \rho) + 1 \ne \ln(1 / \rho)$, and the ratio $\mathbb{E}[X_{j(n):n}] / \ln(1 / \rho)$ does not tend to $1$.
- **Counterexample**: On `k2Seed` with $k_n = 1$ and $j(n) = \lfloor n / 2 \rfloor \sim \frac{1}{2} n$ ($\rho = 1/2$), $\mathbb{E}[X_{j(n):n}] \to \ln 2 + 1$ and is not asymptotically equivalent to $\ln 2$ (`Papers.arxiv_2205_01148.tendsto_expected_cohortVert_deg_k2Seed_div_two` and `Papers.arxiv_2205_01148.not_isEquivalent_expected_cohortVert_deg_k2Seed_div_two` in `DegreeProfile.lean`; see also `not_isEquivalent_harmonic_sub_add_one_log_one_div` in `HarmonicAsymptotics.lean`).
- **Formalized statement**: `Papers.arxiv_2205_01148.tendsto_expected_cohortVert_deg_k2Seed_proportional` in `DegreeProfile.lean` proves $\mathbb{E}[X_{j(n):n}] \to \ln(1 / \rho) + 1$ for every $0 < \rho < 1$ and $j(n) \sim \rho n$.

### 3. Section 4.3, Remark 4.8 (`main.tex`, lines 685–687): Take-All Proportion at $n = 0$

- **Compiled statement**: Remark 4.8 states that in the take-all case ($k_i = \tau_i$), the limiting value $(X_0 - \mathbb{I}_{A_0}) / \tau_0$ of Theorem 4.3 is the actual value of $\mathbb{E}[X_n / \tau_n]$ for each $n \ge 0$, because only the last term in the sum survives.
- **Note**: For every $n \ge 1$, the empty-product $i = n$ term survives while the initial-condition product $\prod_{j=1}^n (1 - k_{j-1}/\tau_{j-1})$ vanishes since $1 - \tau_0 / \tau_0 = 0$, giving $\mathbb{E}[X_n / \tau_n] = (X_0 - \mathbb{I}_{A_0}) / \tau_0$. At $n = 0$, however, the sum $\sum_{i=1}^0$ is empty and the empty product equals $1$, so $\mathbb{E}[X_0 / \tau_0] = X_0 / \tau_0$, which differs from $(X_0 - \mathbb{I}_{A_0}) / \tau_0$ whenever the hook vertex $h$ has minimum degree $d^*$ ($\mathbb{I}_{A_0} = 1$).
- **Counterexample**: On `k2Seed` at $n = 0$ under `takeAllSeq`, $\mathbb{E}[X_0 / \tau_0] = 1 \ne 1/2 = (X_0 - \mathbb{I}_{A_0}) / \tau_0$ (`Papers.arxiv_2205_01148.expected_minDeg_proportion_takeAllSeq_k2Seed_zero_ne` in `DegreeProfile.lean`).
- **Amended statements**: `Papers.arxiv_2205_01148.expected_minDeg_proportion_takeAllSeq_eq_of_one_le` and `Papers.arxiv_2205_01148.expected_minDeg_proportion_takeAllSeq_zero_eq_iff` in `DegreeProfile.lean` establish equality for all $n \ge 1$ and characterize $n = 0$ via $\deg_{G_0}(h) \ne d^*$.

### 4. Section 2.1 (`main.tex`, line 147) and Section 3.2 (`main.tex`, lines 392–399): Constant-Sequence Bound $k \le \tau_0$ and Division by $a$ in $\gamma$

- **Compiled statements**:
  1. Section 2.1 (line 147) remarks that a constant sequence $k_n = k \in \mathbb{N}$ ($k \ge 1$) is a building sequence with $a = 0$ and $b = \tau_0 / k$.
  2. Section 3.2 (lines 392–399) defines $\gamma := (\tau_0 - 1)/a + b$ as the real limit of $\tau_n / k_{n-1}$ and writes $\tau_{n-1} / \tau_n \to 1 - (\tau_0 - 1)/\gamma$.
- **Discrepancies**:
  1. Condition `(R1)` at $n = 0$ requires $k_0 \le \tau_0 + (\tau_0 - 1)\sum_{i=0}^{-1} k_i = \tau_0$, so a constant sequence $k_n = k$ satisfies `(R1)` if and only if $k \le \tau_0$.
  2. When $a = 0$ (which Section 2.1 explicitly includes, e.g., $k_n = 1$ or $k_n = n + 1$), $(\tau_0 - 1)/a$ divides by zero and $\tau_n / k_{n-1} \to +\infty$ rather than converging in $\mathbb{R}$, although the reciprocal limits $k_{n-1} / \tau_n \to 0$ and $\tau_{n-1} / \tau_n \to 1$ hold unconditionally after clearing $a$.
- **Counterexamples**:
  1. For $\tau_0 = 2$ and $k = 3 > \tau_0$, `Papers.arxiv_2205_01148.not_isBuildingSequence_const_of_lt` (`BuildingSequence.lean`) proves `¬ IsBuildingSequence τ₀ (fun _ ↦ k) 0 (τ₀ / k)` whenever $\tau_0 < k$.
  2. For $\tau_0 = 2$ and $k_n = 1$ ($a = 0$, $b = 2$), `Papers.arxiv_2205_01148.not_exists_tendsto_hookingOrder_div_pred_seq_const_one` (`TrajectoryMetrics.lean`) proves that $\tau_n / k_{n-1}$ admits no finite real limit $\gamma \in \mathbb{R}$.
- **Amended statements**: `isBuildingSequence_const_iff` (`BuildingSequence.lean`) characterizes constant building sequences by $1 \le k \le \tau_0$; `IsBuildingSequence.tendsto_seq_div_hookingOrder_succ`, `tendsto_hookingOrder_div_succ`, and `tendsto_seq_div_hookingOrder` (`BuildingSequence.lean`) prove the cleared-denominator limits unconditionally for all $a \in [0, 1]$, while `tendsto_hookingOrder_div_pred_seq_of_pos` (`BuildingSequence.lean`) and `tendsto_hookingOrder_div_pred_seq_atTop_of_eq_zero` (`TrajectoryMetrics.lean`) establish the finite limit $\gamma$ for $a > 0$ and divergence to $+\infty$ for $a = 0$.

## Source & Attribution

- **Title**: *Random multi-hooking networks*
- **Author(s)**: Kiran R. Bhutani, Ravi Kalpathy, Hosam Mahmoud
- **Copyright**: Copyright © 2022 Kiran R. Bhutani, Ravi Kalpathy, Hosam Mahmoud (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.01148 (`arXiv:2205.01148v1`, version `arXiv:2205.01148v1`); arXiv math.PR (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Canonical carriers**:
  - Multigraphs allowing self-loops and parallel edges are modeled on `Mathlib.Combinatorics.Graph.Basic` (`Graph α β`) with multigraph vertex degrees and handshaking via `Graph.degree` (`PaperLib.Combinatorics.Graph.Degree`), and shortest-path distances, vertex eccentricities, and graph diameter defined via the underlying simple graph `Graph.toSimpleGraph` (`Mathlib.Combinatorics.Graph.Simple`, `Mathlib.Combinatorics.SimpleGraph.Diam`).
  - Uniform without-replacement latch sampling and the resulting conditional degree-count transitions use `ProbabilityTheory.uniformOn` (`Mathlib.Probability.UniformOn`) and `TauCeti.Probability.hypergeometricMeasure` (`TauCeti.Probability.Distributions.Hypergeometric.Basic`).
  - Asymptotic expansions and harmonic evaluations use `Asymptotics.IsLittleO`, `Asymptotics.IsBigO`, `Asymptotics.IsEquivalent`, and `harmonic` (`Mathlib.NumberTheory.Harmonic.EulerMascheroni`).
- **Coverage**: Formalizes Sections 2–7 of `arXiv:2205.01148v1`, including the building-sequence regularity theory, the multigraph multi-hooking process and uniform trajectory measure, all six numbered theorems, Lemma 5.1, Corollaries 5.1–5.2, Remarks 4.1–4.8, 5.1–5.3, 6.1, and 7.1, the four-stage Figure 1 multigraph realization ($G_0, G_1, G_2, G_3$) with all 16 benchmark values, and Section 7 Footnote 2. Minor statement discrepancies in the preprint are documented with counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

| Module | Sections in `arXiv:2205.01148v1` | Key Formalized Content |
|:--- |:--- |:--- |
| `Papers.arxiv_2205_01148.BuildingSequence` | Sections 2.1, 3.1, 3.2, 4.2 | Network order `hookingOrder`, regularity predicate `IsBuildingSequence` (`(R1)`–`(R3)`), asymptotic order-ratio limits across $a \in [0, 1]$, and constant, linear, and take-all (`takeAllSeq`) building sequences. |
| `Papers.arxiv_2205_01148.HarmonicAsymptotics` | Sections 4.1, 5.2, 5.3 | Windowed and prefix Cesàro `IsLittleO` lemmas, shifted harmonic numbers `genHarmonic` ($H_n(x) \sim \ln n$), and four-regime harmonic difference asymptotics. |
| `Papers.arxiv_2205_01148.MultigraphHooking` | Sections 3, 4, 5, 6, 7 | Multigraph degree observables (`degCount`, `minDeg` via `Graph.degree`), `nodeDepth`, `totalPathLength`, `avgDepth`, `natEccent`, `graphDiam`, `hookStep`, `hookingGraph`, and `fig1Seed`. |
| `Papers.arxiv_2205_01148.HookStepMetric` | Sections 5.1, 6.1, 7 | Connectivity preservation, 4-block shortest-path distance formulas across `hookStep`, and one-step recurrences for total path length, eccentricity (Theorem 6.1, Remark 6.1), and diameter (Theorem 7.1, Remark 7.1). |
| `Papers.arxiv_2205_01148.RandomHookingModel` | Sections 3, 4.1–4.3, 5.1–5.2 | Trajectory space `HookingState`, uniform measure `hookingMeasure`, uniform vertex-selection law `randomNodeMeasure`, hypergeometric latch transition (`map_latchDegInter_uniformOn_latchSample`), cohort tracking `CohortNode` / `cohortVert`, one-step expectation recurrences, and `k2Seed`. |
| `Papers.arxiv_2205_01148.DegreeProfile` | Section 4 (4.1, 4.2, 4.3) | Linear recurrence solver, tracked node-degree expectation and Cesàro expansion (Theorem 4.1, Remarks 4.1–4.3), overall average degree limit $2\eta / (\tau_0 - 1)$ (Theorem 4.2, Remark 4.4), and smallest-degree count and proportion limit $(X_0 - \mathbb{I}_{A_0}) / \tau_0$ (Theorem 4.3, Remarks 4.5–4.8). |
| `Papers.arxiv_2205_01148.DistanceProfile` | Section 5 (5.1, 5.2, 5.3) | Indexed-latch expected depth sum (Lemma 5.1), exact expected total path length (Theorem 5.1), exact and asymptotic average depth (Corollaries 5.1–5.2, Remark 5.1), and constant, recursive-tree, and take-all specializations (Section 5.3, Remarks 5.2–5.3). |
| `Papers.arxiv_2205_01148.TrajectoryMetrics` | Sections 3 (Fig. 1), 3.2, 6, 7 | Divergence of $\tau_n / k_{n-1}$ when $a = 0$, unified `fuseVertex` and `HookingState` eccentricity and diameter theorems, and Figure 1 multigraphs `fig1Graph 0..3` (`fig1State3`) with all 16 metric benchmarks and Footnote 2. |
