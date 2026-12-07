# Discretization of the Wave Equation on a Metric Graph (`arXiv:2210.09274`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sergei A. Avdonin, Aleksander S. Mikhaylov, Victor S. Mikhaylov, and Abdon E. Choque-Rivero, *Discretization of the wave equation on a metric graph* (`arXiv:2210.09274`).

## Formalization Notes

In the course of formalizing Sergei A. Avdonin, Aleksander S. Mikhaylov, Victor S. Mikhaylov, and Abdon E. Choque-Rivero, *Discretization of the wave equation on a metric graph* (`arXiv:2210.09274`, `wileyNJD-AMA.tex`), three minor index/threshold discrepancies were identified in Section 5. Each discrepancy is documented below together with its amended statement and compiling Lean counterexample.

### 1. Short-time causal threshold for the right-controlled interval wave (Section 5.1)

- **Source location**: Section 5.1, unnumbered display immediately following equation  (`wileyNJD-AMA.tex`, lines 577–581, `arXiv:2210.09274`).
- **Note**: For $T < N$, the right-controlled discrete wave $u^{g+}_{j,t}$ (with $u_{0,t} = 0$ and $u_{N,t} = g_t$) is written as
  $$u^{g+}_{j,t} = \begin{cases} 0, & 0 < t < j, \\ g_{t - N + j}, & j \le t, \end{cases}$$
  repeating the threshold $t < j$ of the left-controlled solution $u^{f-}_{j,t}$. Because the control $g_t$ enters at $x = N$ at distance $N - j$ from grid site $j$, the wave arrives at site $j$ after $N - j$ steps rather than $j$ steps.
- **Counterexample**: For $N = 3$, $g_0 = 1$, $g_t = 0$ ($t \ne 0$), $j = 2$, and $t = 1 < N$, the unshifted branch $t < j$ evaluates to $0$, whereas the exact solution (and the general series ) satisfies $u^{g+}_{2,1} = g_0 = 1$. Formalized in `Papers.arxiv_2210_09274.erratum_rightBoundaryWave_shortTime` (`IntervalWave.lean`).
- **Formalized statement**: For $0 \le t < N$ and $0 \le j \le N$,
  $$u^{g+}_{j,t} = \begin{cases} 0, & 0 \le t < N - j, \\ g_{t - N + j}, & N - j \le t < N. \end{cases}$$
  Proved in `Papers.arxiv_2210_09274.rightBoundaryWave_shortTime` (`IntervalWave.lean`).

### 2. Reflection-free time horizon for the 3-star central vertex formula (Section 5.2)

- **Source location**: Section 5.2, equation  and the sentence immediately following it (`wileyNJD-AMA.tex`, lines 618–621, `arXiv:2210.09274`).
- **Note**: The explicit central-vertex formula
  $$g_t = \frac{2}{3}\bigl(f^1_{t - N_1} + f^2_{t - N_2}\bigr)$$
  is stated to hold for $t < N_1 + N_2 + N_3 + \min\{N_1, N_2, N_3\} - \max\{N_1, N_2, N_3\}$. However, an incident signal from $v_1$ or $v_2$ reaches the central vertex at time $\min\{N_1, N_2\}$ and its reflection off the shortest outer boundary returns to the central vertex $2\min\{N_1, N_2, N_3\}$ steps later, at time $\min\{N_1, N_2\} + 2\min\{N_1, N_2, N_3\}$. Whenever the shorter controlled edge is strictly shorter than the second-shortest edge, this return time is strictly smaller than the bound written in the preprint.
- **Counterexample**: Take $N_1 = 1$, $N_2 = 3$, $N_3 = 4$, $f^1_0 = 1$, $f^1_t = 0$ ($t \ne 0$), and $f^2 \equiv 0$. The preprint's threshold gives $1 + 3 + 4 + 1 - 4 = 5$, predicting $g_3 = \frac{2}{3}(f^1_2 + f^2_2) = 0$ at $t = 3 < 5$, whereas the true solution has $g_1 = \frac{2}{3}$, $g_2 = 0$, and $g_3 = \frac{2}{9} \ne 0$. Formalized in `Papers.arxiv_2210_09274.erratum_threeStarCenterTrace_bound` (`ThreeStarControl.lean`).
- **Formalized statement**: The identity $g_t = \frac{2}{3}(f^1_{t - N_1} + f^2_{t - N_2})$ holds for all
  $$t < \min\{N_1, N_2\} + 2\min\{N_1, N_2, N_3\}$$
  (which agrees with $3N$ in the equal-length case $N_1 = N_2 = N_3 = N$). Proved in `Papers.arxiv_2210_09274.threeStarCenterTrace_eq_two_thirds` (`ThreeStarControl.lean`).

### 3. Index shift in the explicit equal-length 3-star shape controls (Section 5.3)

- **Source location**: Section 5.3, unnumbered displays for $f^1_j$ and $f^2_j$ in the equal-length case $N_1 = N_2 = N_3 = N$ (`wileyNJD-AMA.tex`, lines 663–677, `arXiv:2210.09274`).
- **Note**: At optimal control time $T = 2N$, the preprint sets $f^1_j = \frac{3}{2}\varphi^3_{j+1}$ for $j = 0, \dots, N-1$ and $f^1_j = \varphi^1_{2N - j - 1} + \frac{1}{2}\varphi^3_{2N - j - 1}$, $f^2_j = \varphi^2_{2N - j - 1} - \varphi^3_{2N - j - 1}$ for $j = N, \dots, 2N - 1$. Due to a $+1$ index shift in the target profile $\varphi^i$, evaluating the forward solution at $t = 2N$ shifts spatial indices by $-1$ (producing $u^3_{k, 2N} = \varphi^3_{k+1}$ for $1 \le k \le N-1$ and $u^i_{N, 2N} = \frac{2}{3}(\varphi^1_{N-1} + \varphi^2_{N-1} - \frac{1}{2}\varphi^3_{N-1})$).
- **Counterexample**: Take $N = 2$ and $\varphi^1_1 = 1$ with all other target values $\varphi^i_j = 0$. Under the unshifted controls, the forward state at $T = 4$ satisfies $u^1_{1,4} = 0 \ne 1 = \varphi^1_1$ and $u^1_{2,4} = \frac{2}{3} \ne 0 = \varphi^1_2$. Formalized in `Papers.arxiv_2210_09274.erratum_equalStarExplicitControl` (`ThreeStarControl.lean`).
- **Formalized statement**: Extending $\varphi^i_0 = 0$ and assuming vertex compatibility $\varphi^1_N = \varphi^2_N = \varphi^3_N$, setting
  $$f^1_j = \begin{cases} \frac{3}{2}\varphi^3_j, & j = 0, \dots, N - 1, \\ \varphi^1_{2N - j} + \frac{1}{2}\varphi^3_{2N - j}, & j = N, \dots, 2N, \end{cases} \qquad f^2_j = \begin{cases} 0, & j = 0, \dots, N - 1, \\ \varphi^2_{2N - j} - \varphi^3_{2N - j}, & j = N, \dots, 2N, \end{cases}$$
  yields $u^i_{k, 2N} = \varphi^i_k$ for all $i \in \{1, 2, 3\}$ and $k \in \{1, \dots, N\}$. Proved in `Papers.arxiv_2210_09274.equalStarExplicitControl_solves` (`ThreeStarControl.lean`).

## Source & Attribution

- **Title**: *Discretization of the wave equation on a metric graph*
- **Author(s)**: Sergei A. Avdonin, Aleksander S. Mikhaylov, Victor S. Mikhaylov, Abdon E. Choque-Rivero
- **Copyright**: Copyright © 2022 Sergei A. Avdonin, Aleksander S. Mikhaylov, Victor S. Mikhaylov, Abdon E. Choque-Rivero (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.09274 (`arXiv:2210.09274v1`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical sections (Sections 2–5) of `arXiv:2210.09274` (`wileyNJD-AMA.tex`) unconditionally in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Continuous metric graph wave equation & Hamilton's principle** (Section 2): variational derivation of the edgewise 1D wave equation and vertex Kirchhoff condition (including point-mass vertex generalizations), together with a concrete $C^3$ witness on a symmetric 3-star metric graph.
2. **Discrete graph wave equation & nodal matching mass** (Section 3 & Conclusion 4.1): exact discrete space-time summation by parts, variational characterization of interior and vertex difference equations with arbitrary vertex masses $m_k$, specializations $m_k = 0$, $m_k = -1$, and the reflection-matching mass $m_k = (p_k - 2)/2$ (including degree-$2$ vertex reduction), and the general discrete graph wave system.
3. **Transmission and reflection on star graphs** (Section 4): exact D'Alembert transmission ($2/k$) and reflection ($-(k-2)/k$) coefficients on continuous metric star graphs $S_k$, complete verification of all entries ($t = -1, \dots, 6$) in the three discrete 3-star numerical tables, and single-cycle non-dispersive pulse scattering on general discrete $k$-stars.
4. **Direct and shape control problems on intervals and 3-star graphs** (Section 5): D'Alembert reflection series $u^{f-}$ and $u^{g+}$ on finite intervals, forward solution and central vertex trace on 3-star graphs, repaired explicit boundary controls for equal-length 3-stars, and exact boundary shape controllability at optimal time $T = \min\{\max\{N_1 + N_3, N_2\}, \max\{N_1, N_2 + N_3\}\}$ for general unequal-length 3-star graphs.

Three minor formula/threshold discrepancies in Section 5 of the preprint are documented with compiling Lean counterexamples and amended statements in `## Formalization Notes`.

## Module Map

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Umbrella export | [`Papers/arxiv_2210_09274.lean`](Papers/arxiv_2210_09274/) | Re-exports all modules below |
| Section 2 (Continuous metric graph wave model & energies) | [`ContinuousGraphWave.lean`](Papers/arxiv_2210_09274/ContinuousGraphWave.lean) | `ContinuousGraphWaveField`, `IsVertexContinuous`, `outgoingSpatialDeriv`, `IsContinuousWaveSolution`, `IsContinuousWaveSolutionWithMass`, `continuousAction`, `continuousFirstVariation` |
| Section 2 (Variational derivation & Remark 2.1) | [`ContinuousGraphWaveVariational.lean`](Papers/arxiv_2210_09274/ContinuousGraphWaveVariational.lean) | `continuousFirstVariation_eq`, `isContinuousWaveSolutionWithMass_of_stationaryAction`, `isContinuousWaveSolution_of_stationaryAction` |
| Section 2 (Intended-domain continuous witness) | [`ContinuousGraphWaveExamples.lean`](Papers/arxiv_2210_09274/ContinuousGraphWaveExamples.lean) | `star3ContinuousGraph`, `star3WaveField`, `isContinuousWaveSolution_star3WaveField`, `star3WaveField_nontrivial_flux` |
| Section 3 & Conclusion 4.1 (Discrete variational derivation & nodal masses) | [`DiscreteGraphWave.lean`](Papers/arxiv_2210_09274/DiscreteGraphWave.lean) | `DiscreteGraphWaveField`, `discreteFirstVariation_eq`, `stationaryDiscreteAction_iff`, `kirchhoff_m_zero_iff`, `kirchhoff_m_neg_one_iff`, `kirchhoff_m_matching_iff`, `kirchhoff_m_matching_deg_two_iff`, `IsDiscreteGraphWaveSolution` |
| Section 4 (Star-graph scattering & Tables 1–3) | [`StarScattering.lean`](Papers/arxiv_2210_09274/StarScattering.lean) | `starMetricGraph`, `continuousStarScattering_solves`, `table1Wave_entries`, `table2Wave_entries`, `table3Wave_entries`, `discreteStarPulseWave_isSolution` |
| Section 5.1 (Finite-interval reflection series) | [`IntervalWave.lean`](Papers/arxiv_2210_09274/IntervalWave.lean) | `IsIntervalWaveSolution`, `intervalWaveSolution_unique`, `leftBoundaryWave`, `rightBoundaryWave`, `leftBoundaryWave_isIntervalWaveSolution`, `rightBoundaryWave_isIntervalWaveSolution`, `leftBoundaryWave_shortTime`, `rightBoundaryWave_shortTime` |
| Sections 5.2–5.3 (3-star forward problem & shape control) | [`ThreeStarControl.lean`](Papers/arxiv_2210_09274/ThreeStarControl.lean) | `IsThreeStarWaveSolution`, `threeStarWaveSolution_unique`, `threeStarCenterTrace`, `threeStarWave`, `threeStarWave_isSolution`, `threeStarCenterTrace_eq_two_thirds`, `optimalControlTime`, `equalStarExplicitControl_solves`, `exists_threeStarShapeControl` |
