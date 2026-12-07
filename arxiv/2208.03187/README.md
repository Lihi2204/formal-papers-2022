# External field and critical exponents in controlling dynamics on complex networks

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hillel Sanhedrai and Shlomo Havlin, *External field and critical exponents in controlling dynamics on complex networks* (`arXiv:2208.03187v1`, `ArticleExternal.tex`, DOI `10.1088/1367-2630/acb45a`).

## Scope

All analytical results in `ArticleExternal.tex` (`arXiv:2208.03187v1`) — the Barzel–Barabási network dynamics with pinned nodes, neighbor-weighted order parameter and degree-weighted mean-field reduction, Hahn leading-order expansion framework, free and forced critical-threshold trichotomies, equilibrium critical exponents ($\beta$, $\delta$, $\gamma$), susceptibility $\chi = \left.\partial\bar{\mathbf{x}}/\partial\rho\right|_{\rho=0}$ and Widom's identity $\beta(\delta - 1) = \gamma$, transient critical exponents ($\varphi$, $\phi$, $\theta$), critical relaxation trichotomy ($m > 1$, $m = 1$, $m < 1$), vertical and horizontal relaxation-time divergence asymptotics, and all Table 1 exponent evaluations and universality-class comparisons for SIS epidemic, Michaelis–Menten regulatory (including the non-divergent susceptibility regime $a = 1/2$), and BLSS opinion dynamics — are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Numerical Monte Carlo simulations on Erdős–Rényi networks illustrated in Figures 2 and 3 are empirical checks of the proved formulas rather than mathematical theorems.

## Module Map

- [`Papers/arxiv_2208_03187.lean`](Papers/arxiv_2208_03187/) — Umbrella module re-exporting all formalization components.
- [`Papers/arxiv_2208_03187/NetworkMeanField.lean`](Papers/arxiv_2208_03187/NetworkMeanField.lean) — Finite `SimpleGraph` degree moments ($\langle k \rangle$, $\langle k^2 \rangle$, $\kappa$, $\mathcal{S} = \omega\kappa$), Barzel–Barabási dynamics, pinned-node control partition, order parameter $\bar{\mathbf{x}}$, exact degree-weighted mean-field reduction, and steady-state connectivity curves.
- [`Papers/arxiv_2208_03187/HahnFramework.lean`](Papers/arxiv_2208_03187/HahnFramework.lean) — Two-term generalized power-series (Hahn) leading-order expansions, derivative expansions, `IsContinuousControlSystem`, and free/forced threshold trichotomies.
- [`Papers/arxiv_2208_03187/EquilibriumExponents.lean`](Papers/arxiv_2208_03187/EquilibriumExponents.lean) — Equilibrium critical exponents $\beta$, $\delta$, $\gamma$ (–, –), implicit susceptibility $\chi$, scaling asymptotics, and Widom's identity $\beta(\delta - 1) = \gamma$.
- [`Papers/arxiv_2208_03187/TransientExponents.lean`](Papers/arxiv_2208_03187/TransientExponents.lean) — Transient critical exponents $\varphi$, $\phi$, $\theta$ (–, –), critical relaxation trichotomy ($m > 1$, $m = 1$, $m < 1$), linearized relaxation time $\tau(\mathcal{S}, \rho)$, vertical/horizontal divergence laws, and six-exponent scaling identities.
- [`Papers/arxiv_2208_03187/EpidemicAndRegulatory.lean`](Papers/arxiv_2208_03187/EpidemicAndRegulatory.lean) — SIS epidemic and Michaelis–Menten regulatory models, including the $a = 1/2$ ($\gamma = 0$) finite-susceptibility limit.
- [`Papers/arxiv_2208_03187/OpinionAndTable.lean`](Papers/arxiv_2208_03187/OpinionAndTable.lean) — BLSS opinion dynamics, universality-class separation from Michaelis–Menten dynamics, and combined Table 1 verification across all three models.

## Formalization Notes

Verified against `ArticleExternal.tex` (`arXiv:2208.03187v1`).

None.

## Source & Attribution

- **Title**: *External field and critical exponents in controlling dynamics on complex networks*
- **Author(s)**: Hillel Sanhedrai, Shlomo Havlin
- **Copyright**: Copyright © 2022 Hillel Sanhedrai, Shlomo Havlin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.03187 (`arXiv:2208.03187v1`); DOI: https://doi.org/10.1088/1367-2630/acb45a; arXiv physics.soc-ph (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
