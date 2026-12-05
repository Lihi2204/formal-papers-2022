# Privacy-Preserving Decentralized Inference with Graph Neural Networks in Wireless Networks

Lean 4 formalization of Mengyuan Lee, Guanding Yu, and Huaiyu Dai, *Privacy-Preserving Decentralized Inference with Graph Neural Networks in Wireless Networks* (`arXiv:2208.06963v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Privacy-Preserving Decentralized Inference with Graph Neural Networks in Wireless Networks*
- **Author(s)**: Mengyuan Lee, Guanding Yu, Huaiyu Dai
- **Copyright**: Copyright © 2022 Mengyuan Lee, Guanding Yu, Huaiyu Dai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.06963 (`arXiv:2208.06963v1`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Boundaries

All formal mathematical definitions, propositions, theorems, algorithms, and derivations in `main.tex` (`arXiv:2208.06963v1`) are proved under standard Lean axioms without `sorry` or extra axioms:

- **Formalized mathematical content (`Sections 2–6`, `Section 7.1`, `Appendices A–C`)**:
  - `Papers/arxiv_2208_06963/Defs.lean`: $K$-layer sum-aggregation GNNs, client-level node-feature adjacency, slow-fading wireless multiple-access model, AirComp signaling waveforms, SNR, achieved privacy budget, and feasibility constraints.
  - `Papers/arxiv_2208_06963/GaussianLDP.lean`: square-root-logarithm calibration instantiating the canonical isotropic multivariate Gaussian mechanism (`PaperLib.InformationTheory.DifferentialPrivacy.MultivariateGaussianMechanism`) on $\mathcal{N}(\mu, \sigma^2 I)$ (`Definition 2`).
  - `Papers/arxiv_2208_06963/SignalingLDP.lean`: optimal amplitude alignment for subsequent layers ($k \ge 2$), exact multivariate Gaussian law of the first-iteration AirComp received signal, sharp $2C_v$ client-level $\ell_2$-sensitivity bound (`Appendix A`), and `Theorem 1` client-level $(\varepsilon_v, \delta)$- and $(\varepsilon_v^*, \delta)$-LDP guarantees.
  - `Papers/arxiv_2208_06963/OptimalSignaling.lean`: equivalence of the original and reformulated AirComp optimization problems, critical privacy thresholds $\epsilon_v^{(0)}$ and $\epsilon_v^{(1)}$, `Appendix B` set characterization $\Phi_v$, continuity and maximality of the aligned amplitude $C_v$, termination and correctness of the Water-Filling Alike algorithm (`Algorithm 1`), and global optimality of `(optimalAlpha, optimalBeta, optimalAircompSNR)`.
  - `Papers/arxiv_2208_06963/TradeoffAndTraining.lean`: SNR-privacy trade-off function `Definition 3`, continuity, monotonicity, exact operational characterization of achievable pairs, partition into privacy-limited and SNR-limited regions (`Section 4.3`, `Fig. 3`), modified forward pass of the privacy-guaranteed training algorithm with unbiased recovery and covariance laws (`Section 5`, `Fig. 4`), and the D2D sum-rate maximization graphical model (`Section 7.1`, `Fig. 5`) with a concrete 3-node non-vacuity witness.
  - `Papers/arxiv_2208_06963/OrthogonalComparison.lean`: orthogonal non-AirComp signaling model, `Theorem 2` (`Appendix C`), unbiased post-processing sum estimator, optimal orthogonal allocation and global optimality, sharp AirComp SNR comparison (`|N(v)| \ge 2` vs. degree-1 equality), and the non-AirComp training forward pass (`Section 6`).
- **Empirical / non-theorem sections outside formal proof scope**:
  - Sections 7.2–7.6 (`Simulation Setup` and Python 3.9 empirical benchmarks on synthetic 10-node D2D layouts, Tables I–II, and Figs. 6–8) describe experimental software runs and plotted numerical averages rather than formal theorems, and are not executed as empirical simulations. The backward gradient descent / convergence-of-SGD heuristic (`Section 5`) is noted informally in the paper without a formal theorem statement.

## Standing Mathematical Conventions

- **Gaussian mechanism regime**: In accordance with `Definition 2` (`main.tex:198`, Dwork–Roth Gaussian mechanism), `Theorem 1` and `Theorem 2` explicitly include the standard small-budget condition $\varepsilon_v \le 1$ (and $\varepsilon_v^* \le 1$ in target-budget corollaries) alongside $\delta \in (0, 1)$.
- **Nonempty neighborhoods**: Receiver nodes $v$ in AirComp alignment and SNR optimization theorems assume $(G.\mathrm{neighborFinset}\; v).\mathrm{Nonempty}$ so that $\min_{u \in N(v)} |g_{uv}|^2 P_u$ and signal alignment are well-defined.

## Formalization Notes

### Strict AirComp Advantage Inequality at Degree 1 (`Section 6.2`, `main.tex:648`)

- **Source location**: `main.tex`, Section VI-B, line 648 (`arXiv:2208.06963v1`).
- **Source statement**: Comparing the AirComp SNR-privacy trade-off function `(21)` with the orthogonal non-AirComp trade-off function `(29)`, the paper states: *"we find that $\rho_v^{\max}>\hat{\rho}_v^{\max}$ always holds."*
- **Mathematical observation**: When node $v$ has a single neighbor ($|N(v)| = 1$), say $N(v) = \{u_0\}$, the orthogonal post-processed sum has only one summand, so $\hat{\rho}_v^{\max} = \hat{\rho}_{u_0 v}^{\max} = \min\bigl(|g_{u_0 v}|^2 P_{u_0} / \sigma_v^2,\; (\varepsilon_v^*)^2 / (8 \ln(1.25 / \delta))\bigr) = \rho_v^{\max}$. Thus exact equality $\rho_v^{\max} = \hat{\rho}_v^{\max}$ holds when $|N(v)| = 1$, while strict inequality $\rho_v^{\max} > \hat{\rho}_v^{\max}$ holds whenever $|N(v)| \ge 2$.
- **Lean counterexample**: `Papers.arxiv_2208_06963.exists_card_eq_one_orthoOptimalAggSNR_eq_optimalAircompSNR` in `Papers/arxiv_2208_06963/OrthogonalComparison.lean` constructs a concrete 2-node connected network on `SimpleGraph (Fin 2)` ($K_2$, with unit channel gains, transmit powers, noise variances, target budget $\varepsilon_v^* = 1$, and $\delta = 1/4$) satisfying all standing hypotheses of `WirelessNetwork` and `(G.neighborFinset 0).card = 1`, and proves `orthoOptimalAggSNR net 0 = optimalAircompSNR net 0 hv`.
- **Repaired theorems**:
  - `Papers.arxiv_2208_06963.orthoOptimalAggSNR_le_optimalAircompSNR` proves the non-strict bound $\hat{\rho}_v^{\max} \le \rho_v^{\max}$ for every nonempty neighborhood $|N(v)| \ge 1$.
  - `Papers.arxiv_2208_06963.orthoOptimalAggSNR_eq_optimalAircompSNR_of_card_eq_one` proves exact equality when $|N(v)| = 1$.
  - `Papers.arxiv_2208_06963.orthoOptimalAggSNR_lt_optimalAircompSNR` proves the strict advantage $\hat{\rho}_v^{\max} < \rho_v^{\max}$ whenever $|N(v)| \ge 2$ (and `orthoTradeoffFn_lt_min` proves the strict trade-off curve gap $\hat{\rho}_v^{\max}(\epsilon) < \rho_v^{\max}(\epsilon)$ for all $\epsilon > 0$).

## Verification

On the frozen commit, the formalization passes scoped `lake build`, `runLinter --no-build`, `module-system`, and repository static/statement checks.
