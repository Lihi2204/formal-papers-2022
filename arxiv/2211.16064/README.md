# Locating the source of forced oscillations in transmission power grids

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical derivations for the System Agnostic Localization of Oscillations (SALO) and SALO-relaxed algorithms from Robin Delabays, Andrey Y. Lokhov, Melvyn Tyloo, and Marc Vuffray, *Locating the source of forced oscillations in transmission power grids* (`arXiv:2211.16064v2`, *Phys. Rev. X Energy* 2, 023009, 2023).

## Formalization Notes

### 1. Missing Factor of $2$ in the Relaxed Objective Radical (Eqs. (6), (27), (28))

- **Source location**: `final-arxiv.tex`, *Methods* Eq. (6) and *Supplementary Information* Section S3 Eqs. (27) and (28) in `arXiv:2211.16064v2`.
- **Note**: In the single-source phase-marginalized objective (Eq. (5)) and in the modulus-squared expansion (Eq. (26)), the expression inside the square root is
  $$\mathrm{Tr}\!\left(\bm{A}_{l,\cdot}^\top \bm{A}_{l,\cdot} F(k)\right) - 2 f_l(k) \bm{A}_{l,\cdot}^\top + g_l(k) = \left|[\widetilde{\bm{\Delta}}(k)]_l - [\bm{A}\widetilde{\bm{X}}(k)]_l\right|^2.$$
  In Eqs. (6), (27), and (28), the linear cross-term inside the square root is written $- f_l(k)\bm{A}_{l,\cdot}$ without the factor of $2$ (and in Eq. (6) the sum index $l$ is mixed with $\gamma_i$). Without the factor of $2$, the equivalence claimed in Eq. (27) between the one-hot constrained objective ($\|\bm{\gamma}\|_0 = 1$, i.e., $\bm{\gamma} = \gamma \bm{e}_l$) and $L_{\mathrm{SALO}}(\bm{A}, \gamma, l, k)$ does not hold whenever $\gamma \ne 0$ and $f_l(k) \bm{A}_{l,\cdot}^\top \ne 0$.
- **Counterexample**: Take $N = 1$, $d = 1$, $k = 0$, $X_0 = (1)$, $\Delta_0 = (1)$, $A = (1)$, and one-hot forcing $\bm{\gamma} = (1)$ ($\gamma = 1$, $l = 0$). Then $\Sigma_0 = (1)$, $\Sigma_1 = (1)$, $F(0) = (1)$, $f_0(0) = (1)$, and $g_0(0) = 1$. The true squared residual is $1 - 2(1)(1) + 1 = 0$, giving $L_{\mathrm{SALO}}(A, 1, 0, 0) = 1 - 2 + \frac{1}{2} - 0 = -\frac{1}{2}$, whereas the unscaled expression without the factor of $2$ evaluates to $1 - 2 + \frac{1}{2} - 2\sqrt{1 - 1 + 1} = -\frac{5}{2} \ne -\frac{1}{2}$. Formalized in `Papers.arxiv_2211_16064.errata_unscaled_saloRelaxed_counterexample` (`Papers/arxiv_2211_16064/Derivation.lean`).
- **Formalization**: Restoring the factor of $2$ in $- 2 f_l(k) \bm{A}_{l,\cdot}^\top$ inside `Papers.arxiv_2211_16064.saloRelaxedObjective` preserves nonnegativity of every radicand and restores the exact one-hot reduction `Papers.arxiv_2211_16064.saloRelaxedObjective_single_eq_saloObjective`.

## Source & Attribution

- **Title**: *Locating the source of forced oscillations in transmission power grids*
- **Author(s)**: Robin Delabays, Andrey Y. Lokhov, Melvyn Tyloo, Marc Vuffray
- **Copyright**: Copyright © 2022 Robin Delabays, Andrey Y. Lokhov, Melvyn Tyloo, Marc Vuffray (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.16064 (`arXiv:2211.16064v2`); DOI: https://doi.org/10.1103/PRXEnergy.2.023009; Phys. Rev. X Energy 2, 023009 (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions and theorems are formalized in `namespace Papers.arxiv_2211_16064` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Formalized**:
  - Equivalence between the second-order linearized swing equations and the first-order block state-space formulation (Appendix S1, Eqs. (7)–(9)), including identification of the unit-susceptance weighted Laplacian with `-SimpleGraph.lapMatrix` and exact block decomposition of the three-node resonance benchmark matrix (Appendix S2, Eq. (10)).
  - Discrete-time shifted-cosine mean-square orthogonality (Appendix S3, Eqs. (15), (18)–(21)) for non-half-integer frequency bins $N \nmid 2k$ and Nyquist frequencies $0 < k < N/2$.
  - Empirical covariance trace expansion of the linear dynamics residual (Appendix S3, Eqs. (14), (17)) and discrete Fourier transform identification of the sinusoidal forcing cross-term (Appendix S3, Eqs. (12)–(13), (16)).
  - Nonnegativity of the frequency-domain residual quadratic form and exact analytical minimization over the forcing phase $\phi \in \mathbb{R}$ yielding $L_{\mathrm{SALO}}(A, \gamma, l, k)$ (Methods, Eqs. (4)–(5); Appendix S3, Eqs. (22)–(26)), together with the closed-form optimal forcing amplitude $\gamma^*$.
  - Equivalence of the spatially relaxed objective $L_{\mathrm{SALOr}}(A, \bm{\gamma}, k)$ on one-hot amplitude vectors with $L_{\mathrm{SALO}}$ (Methods, Eq. (6); Appendix S3, Eqs. (27)–(28)) after restoring the factor of $2$ in the linear cross-term (see `## Formalization Notes`).
- **Not formalized**: Numerical experiments, interior-point solver benchmarks (Ipopt/JuMP), synthetic grid simulations (120-node UK grid, IEEE 57-bus, Watts-Strogatz scaling), and empirical PMU/FNET data analyses.

## Module Map

- [`Papers/arxiv_2211_16064.lean`](Papers/arxiv_2211_16064/): Top-level module re-exporting all paper definitions and theorems.
- [`Papers/arxiv_2211_16064/Defs.lean`](Papers/arxiv_2211_16064/Defs.lean): Weighted grid Laplacian, swing state-space matrix and vector field, discrete Fourier transform statistics ($\Sigma_0, \Sigma_1, F(k), f_l(k), g_l(k)$), naive negative log-likelihood, $L_{\mathrm{SALO}}$, $L_{\mathrm{SALOr}}$, and the three-node test matrix.
- [`Papers/arxiv_2211_16064/SwingDynamics.lean`](Papers/arxiv_2211_16064/SwingDynamics.lean): Second-order to first-order swing equation equivalence, connection to `SimpleGraph.lapMatrix`, and three-node test matrix decomposition.
- [`Papers/arxiv_2211_16064/Derivation.lean`](Papers/arxiv_2211_16064/Derivation.lean): Discrete cosine orthogonality, trace identities, exact phase marginalization, optimal amplitude, one-hot equivalence, and the formalization notes counterexample.
- `## Formalization Notes`: Formalization notes on statement discrepancies in `arXiv:2211.16064v2`.
