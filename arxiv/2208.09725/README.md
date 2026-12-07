# On Robustness in Nonconvex Optimization with Application to Defense Planning

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Johannes O. Royset, *On Robustness in Nonconvex Optimization with Application to Defense Planning* (`arXiv:2208.09725`).

## Formalization Notes

None. See `## Formalization Notes`.

## Source & Attribution

- **Title**: On Robustness in Nonconvex Optimization with Application to Defense Planning
- **Author**: Johannes O. Royset
- **Source**: `arXiv:2208.09725v2` (<https://arxiv.org/abs/2208.09725>, submitted 2022-08-20; LaTeX source `Royset_elastic_rev_arxiv.tex`)
- **Copyright & License**: Original paper copyright © 2022 Johannes O. Royset, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0, <https://creativecommons.org/licenses/by/4.0/>; legal code at <https://creativecommons.org/licenses/by/4.0/legalcode>), provided without warranties.
- **Adaptation Notice**: This Lean 4 formalization is an AI-generated adapted work translating and proving the mathematical definitions, propositions, theorems, corollaries, and model instantiations of `arXiv:2208.09725` in Lean 4. No endorsement by the original author is implied.

## Overview & Scope

All mathematical definitions, intermediate variational-analytic lemmas, Theorem 2.1, Corollary 2.2, the Section 2 coercive level-boundedness extension, and the analytical model formulations in Section 3 (Subsections 3.1–3.3) are formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Empirical numerical solver experiments (Pyomo/Bonmin, cbc, and CPLEX runs reported in Tables 1–3) are outside the scope of symbolic theorem proving; the analytical models and non-vacuity instantiations of Theorem 2.1 and Corollary 2.2 on all three defense planning models are proved in `Applications.lean`.

## Module Map

| Module | Role |
|:--- |:--- |
| [`Papers.arxiv_2208_09725`](Papers/arxiv_2208_09725/) | Root umbrella re-exporting all formalization modules |
| [`Papers.arxiv_2208_09725.Defs`](Papers/arxiv_2208_09725/Defs.lean) | Block parameter spaces, block norms, uncertainty sets $U(u, \delta)$, nominal and robust objectives, min-value functions $p(u, \delta)$ and $q(\delta)$, local Lipschitz modulus $\mathrm{lip} f(\bar x)$, active indices $I_k(x)$, and sensitivity bounds |
| [`Papers.arxiv_2208_09725.EnvelopeCalculus`](Papers/arxiv_2208_09725/EnvelopeCalculus.lean) | Minimax interchange (`robustInnerObj_eq_psi`), local Lipschitz continuity of $\psi$, continuity of nominal and robust objectives, compactness of minimizers $M$, and upper semicontinuity of $I_k(x)$ |
| [`Papers.arxiv_2208_09725.ModulusSensitivity`](Papers/arxiv_2208_09725/ModulusSensitivity.lean) | Local Lipschitz continuity of parametric infima, modulus bound via limiting subgradients, Euclidean $\sqrt{2}$ and $1$ norm simplifications, and marginal radius subdifferential projection |
| [`Papers.arxiv_2208_09725.ParametricSubdiff`](Papers/arxiv_2208_09725/ParametricSubdiff.lean) | Parametric min-value subdifferential rule and normal-cone sum and product decoupling |
| [`Papers.arxiv_2208_09725.SubgradientCalculus`](Papers/arxiv_2208_09725/SubgradientCalculus.lean) | Compact $C^1$ Danskin subdifferential inclusion and exact active-index multiplier representations for $\partial \psi_k$ and $\partial p(\bar u, 0)$ |
| [`Papers.arxiv_2208_09725.SensitivityTheorem`](Papers/arxiv_2208_09725/SensitivityTheorem.lean) | Theorem 2.1 (`sensitivity_theorem`), Corollary 2.2 (`radius_sensitivity_corollary`), and the Section 2 coercive extension (`sensitivity_theorem_of_coercive`) |
| [`Papers.arxiv_2208_09725.Applications`](Papers/arxiv_2208_09725/Applications.lean) | Section 3 defense planning models (Search for Lost Aircraft, Technology Investment, Missile Load Planner) and non-vacuity instantiations of Theorem 2.1 and Corollary 2.2 |

## Main Results

| Source Reference | Lean Declaration | Summary |
|:--- |:--- |:--- |
| Section 2, `\eqref{eqn:modelclass}`–`\eqref{eqn:modelclassRobust}` | `nominalObj`, `robustInnerObj`, `minValueFun`, `radiusMinValueFun` | Nominal problem, uncertainty-set supremum, and parametric min-value functions $p(u, \delta)$ and $q(\delta)$ |
| Section 4, p. 9 | `robustInnerObj_eq_psi` | Minimax interchange moving $\sup_{v \in U(u, \delta)}$ inside $\sum_{k=1}^s \max_{i=1,\dots,r_k}$ |
| Theorem 2.1 (, part 1–2) | `localLipschitzModulus_minValueFun_le`, `sensitivity_theorem` | Local Lipschitz continuity of $p$ at $(\bar u, 0)$, general norm bound on $\mathrm{lip} p(\bar u, 0)$, and $\sqrt{2}$ Euclidean simplification |
| Theorem 2.1 (, part 3) | `exists_multipliers_of_mem_innerLimitingSubdiff_minValueFun`, `sensitivity_theorem` | Exact active-index convex multiplier representation $(g, \gamma) \in \partial p(\bar u, 0)$ |
| Section 2, p. 4 (coercive extension) | `sensitivity_theorem_of_coercive` | Reduction from closed coercive $X$ to compact $X' = X \cap \overline{B}(0, R)$ preserving $M$, local Lipschitz continuity, and modulus bound |
| Corollary 2.2 | `radius_sensitivity_corollary` | Local Lipschitz continuity of $q(\delta) = p(\bar u, \delta)$ at $0$, general norm bound on $\mathrm{lip} q(0)$, and Euclidean simplification |
| Subsection 3.1 (Search for Lost Aircraft) | `searchPriorProbs`, `searchFeasibleSet`, `searchBlockObj`, `partialGrad1_searchBlockObj`, `search_sensitivity_and_radius_bound` | Mixed-binary nonlinear search model, closed-form partial gradient, and Theorem 2.1 / Corollary 2.2 instantiation |
| Subsection 3.2 (Technology Investment) | `techGapPenalty`, `techGapPenalty_eq_zero_of_mem_Icc`, `techFeasibleSet`, `tech_radius_sensitivity` | Five-piece gap penalty vanishing on $[0, 5]$, mixed-binary investment set, and Corollary 2.2 instantiation |
| Subsection 3.3 (Missile Load Planner) | `missileBlockObj`, `partialGrad1_missileBlockObj`, `missile_radius_sensitivity` | Two-item ($r_k = 2$) shortfall block objective, closed-form partial gradient, and Corollary 2.2 instantiation |
