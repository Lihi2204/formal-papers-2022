# Privacy-Preserving Decentralized Inference with Graph Neural Networks in Wireless Networks

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mengyuan Lee, Guanding Yu, and Huaiyu Dai, *Privacy-Preserving Decentralized Inference with Graph Neural Networks in Wireless Networks* (`arXiv:2208.06963v2`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Privacy-Preserving Decentralized Inference with Graph Neural Networks in Wireless Networks*
- **Author(s)**: Mengyuan Lee, Guanding Yu, Huaiyu Dai
- **Copyright**: Copyright © 2022 Mengyuan Lee, Guanding Yu, Huaiyu Dai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.06963 (`arXiv:2208.06963v2`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Boundaries

All formal mathematical definitions, propositions, theorems, algorithms, and derivations in `main.tex` (`arXiv:2208.06963v2`) are proved under standard Lean axioms without `sorry` or extra axioms:

- **Formalized mathematical content (`Sections 2–6`, `Section 7.1`, `Appendices A–C`)**:
  - `Papers/arxiv_2208_06963/Defs.lean`: general directed/undirected graph model (`Digraph V`, `inNeighborFinset`, `simpleGraphToDigraph`), $K$-layer sum-aggregation GNNs, client-level node-feature adjacency, slow-fading wireless multiple-access model, AirComp signaling waveforms, SNR, achieved privacy budget, and feasibility constraints.
  - `Papers/arxiv_2208_06963/GaussianLDP.lean`: square-root-logarithm calibration instantiating the canonical isotropic multivariate Gaussian mechanism (`PaperLib.InformationTheory.DifferentialPrivacy.MultivariateGaussianMechanism`) on $\mathcal{N}(\mu, \sigma^2 I)$ (`Definition 2`).
  - `Papers/arxiv_2208_06963/SignalingLDP.lean`: optimal amplitude alignment for subsequent layers ($k \ge 2$), exact multivariate Gaussian law of the first-iteration AirComp received signal, sharp $2C_v$ client-level $\ell_2$-sensitivity bound (`Appendix A`), `Theorem 1` client-level $(\varepsilon_v, \delta)$- and $(\varepsilon_v^*, \delta)$-LDP guarantees, and necessity witness `not_theorem1_aircomp_clientLDP_of_gt_one` showing the guarantee fails when $\varepsilon_v > 1$.
  - `Papers/arxiv_2208_06963/OptimalSignaling.lean`: equivalence of the original and reformulated AirComp optimization problems, critical privacy thresholds $\epsilon_v^{(0)}$ and $\epsilon_v^{(1)}$, `Appendix B` set characterization $\Phi_v$, continuity and maximality of the aligned amplitude $C_v$, termination and correctness of the Water-Filling Alike algorithm (`Algorithm 1`), and global optimality of `(optimalAlpha, optimalBeta, optimalAircompSNR)`.
  - `Papers/arxiv_2208_06963/TradeoffAndTraining.lean`: SNR-privacy trade-off function `Definition 3`, continuity, monotonicity, exact operational characterization of achievable pairs, partition into privacy-limited and SNR-limited regions (`Section 4.3`, `Fig. 3`), modified forward pass of the privacy-guaranteed training algorithm with unbiased recovery and covariance laws (`Section 5`, `Fig. 4`), and the D2D sum-rate maximization graphical model (`Section 7.1`, `Fig. 5`, `d2dInterferenceGraph_eq_simpleGraphToDigraph`) with a concrete 3-node non-vacuity witness.
  - `Papers/arxiv_2208_06963/OrthogonalComparison.lean`: orthogonal non-AirComp signaling model, `Theorem 2` (`Appendix C`) with necessity witness `not_theorem2_ortho_clientLDP_of_gt_one`, unbiased post-processing sum estimator, optimal orthogonal allocation and global optimality, sharp AirComp SNR and trade-off curve comparisons (`|N(v)| \ge 2` vs. degree-1 equality, `orthoTradeoffFn_*_aircompTradeoffFn*`), undirected and asymmetric directed-graph non-vacuity witnesses (`exists_intended_directed_aircomp_advantage`), and the non-AirComp training forward pass (`Section 6`).
- **Empirical / non-theorem sections outside formal proof scope**:
  - Sections 7.2–7.6 (`Simulation Setup` and Python 3.9 empirical benchmarks on synthetic 10-node D2D layouts, Tables I–II, and Figs. 6–8) describe experimental software runs and plotted numerical averages rather than formal theorems, and are not executed as empirical simulations. The backward gradient descent / convergence-of-SGD heuristic (`Section 5`) is noted informally in the paper without a formal theorem statement.

## Standing Mathematical Conventions

- **Gaussian mechanism regime**: In accordance with `Definition 2` (`main.tex:198`, Dwork–Roth Gaussian mechanism), `WirelessNetwork` enforces $\delta \in (0, 1]$ (`hδ_pos : 0 < δ`, `hδ_le : δ ≤ 1`), and `Theorem 1` (`theorem1_aircomp_clientLDP`) and `Theorem 2` (`theorem2_ortho_clientLDP`) explicitly include the small-budget hypothesis $\varepsilon_v \le 1$ / $\epsilon_{uv} \le 1$ (and $\varepsilon_v^* \le 1$ in target-budget corollaries). Sharpness witnesses `not_theorem1_aircomp_clientLDP_of_gt_one` and `not_theorem2_ortho_clientLDP_of_gt_one` demonstrate that both $(\varepsilon, \delta)$-LDP guarantees fail when $\varepsilon > 1$.
- **Directed and undirected graphs & nonempty neighborhoods**: Matching `main.tex:213` (footnote extending the formulation to directed graphs with directed edge features $e_{vu}$), `WirelessNetwork` and `WirelessGNN` are parameterized over `G : Digraph V` with receiver incoming neighborhood `inNeighborFinset G v`, while `simpleGraphToDigraph` embeds any `SimpleGraph V` with `inNeighborFinset (simpleGraphToDigraph G) v = G.neighborFinset v`. Receiver nodes $v$ in AirComp alignment and SNR optimization theorems assume `(inNeighborFinset G v).Nonempty` so that $\min_{u \in N(v)} |g_{uv}|^2 P_u$ (`minNeighborPower`) and `(11)`–`(13)` are well-defined.
- **Uniform hidden-state dimension**: `WirelessGNN` uses a uniform hidden-state dimension `dHidden` across all $K$ layers matching the uniform channel/artificial noise dimension $d$ in `main.tex`.

## Formalization Notes

### Strict AirComp Advantage Inequality at Degree 1 (`Section 6.2`, `main.tex:648`)

- **Source location**: `main.tex`, Section VI-B, line 648 (`arXiv:2208.06963v2`).
- **Source statement**: Comparing the AirComp SNR-privacy trade-off function `(21)` with the orthogonal non-AirComp trade-off function `(29)`, the paper states: *"we find that $\rho_v^{\max}>\hat{\rho}_v^{\max}$ always holds."*
- **Mathematical observation**: When node $v$ has a single incoming neighbor ($|N(v)| = 1$), say $N(v) = \{u_0\}$, the orthogonal post-processed sum has only one summand, so $\hat{\rho}_v^{\max} = \hat{\rho}_{u_0 v}^{\max} = \min\bigl(|g_{u_0 v}|^2 P_{u_0} / \sigma_v^2,\; (\varepsilon_v^*)^2 / (8 \ln(1.25 / \delta))\bigr) = \rho_v^{\max}$. Thus exact equality $\rho_v^{\max} = \hat{\rho}_v^{\max}$ (and $\hat{\rho}_v^{\max}(\epsilon) = \rho_v^{\max}(\epsilon)$ for all $\epsilon > 0$) holds when $|N(v)| = 1$, while strict inequality $\rho_v^{\max} > \hat{\rho}_v^{\max}$ holds whenever $|N(v)| \ge 2$.
- **Lean counterexamples**: `Papers.arxiv_2208_06963.exists_card_eq_one_orthoOptimalAggSNR_eq_optimalAircompSNR` and `Papers.arxiv_2208_06963.exists_card_eq_one_orthoTradeoffFn_eq_aircompTradeoffFn` in `Papers/arxiv_2208_06963/OrthogonalComparison.lean` construct a concrete 2-node connected network on `Digraph (Fin 2)` (via `simpleGraphToDigraph (⊤ : SimpleGraph (Fin 2))`, with unit channel gains, transmit powers, noise variances, target budget $\varepsilon_v^* = 1$, and $\delta = 1/4$) satisfying all standing hypotheses of `WirelessNetwork` and `(inNeighborFinset G 0).card = 1`, proving `orthoOptimalAggSNR net 0 = optimalAircompSNR net 0 hv` and `∀ {ε : ℝ}, 0 < ε → orthoTradeoffFn net 0 ε = aircompTradeoffFn net 0 hv ε`.
- **Repaired theorems**:
  - `Papers.arxiv_2208_06963.orthoOptimalAggSNR_le_optimalAircompSNR` and `orthoTradeoffFn_le_aircompTradeoffFn` prove the non-strict bounds $\hat{\rho}_v^{\max} \le \rho_v^{\max}$ and $\hat{\rho}_v^{\max}(\epsilon) \le \rho_v^{\max}(\epsilon)$ for every nonempty neighborhood $|N(v)| \ge 1$.
  - `Papers.arxiv_2208_06963.orthoOptimalAggSNR_eq_optimalAircompSNR_of_card_eq_one` and `orthoTradeoffFn_eq_aircompTradeoffFn_of_card_eq_one` prove exact equality when $|N(v)| = 1$.
  - `Papers.arxiv_2208_06963.orthoOptimalAggSNR_lt_optimalAircompSNR`, `orthoTradeoffFn_lt_aircompTradeoffFn`, and `orthoTradeoffFn_lt_min` prove the strict advantage $\hat{\rho}_v^{\max} < \rho_v^{\max}$ and $\hat{\rho}_v^{\max}(\epsilon) < \rho_v^{\max}(\epsilon)$ whenever $|N(v)| \ge 2$.

## Verification

On the frozen commit, the formalization passes scoped `lake build`, `runLinter --no-build`, `module-system`, and repository static/statement checks.
