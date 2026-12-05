# Covariance Steering of Discrete-Time Linear Systems with Mixed Multiplicative and Additive Noise

Formalization in Lean 4 of Isin M. Balci and Efstathios Bakolas, *"Covariance Steering of Discrete-Time Linear Systems with Mixed Multiplicative and Additive Noise"* (`arXiv:2210.01743`, submitted 2022-10-04).

## Source & Attribution

- **Title**: *Covariance Steering of Discrete-Time Linear Systems with Mixed Multiplicative and Additive Noise*
- **Author(s)**: Isin M. Balci, Efstathios Bakolas
- **Copyright**: Copyright © 2022 Isin M. Balci, Efstathios Bakolas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.01743 (`arXiv:2210.01743`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

All formalized definitions, intermediate lemmas, propositions, non-vacuity witnesses, and examples are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Section II (`s:problem-formulation`) — Problem Setup and Formulation**:
  - Discrete-time linear stochastic dynamics (`eq:system-dynamics`) with state and control multiplicative noise channels and additive disturbance (`LinearStochasticDynamics`, `stochStateTraj`).
  - Quadratic running cost (`eq:cost-function`, `quadraticRunningCost`), Exact Covariance Steering Problem (`problem:exact-problem-definition`, `IsAffineExactFeasible`, `IsAffineExactOptimal`), and Relaxed Covariance Steering Problem (`problem:relaxed-problem-definition`, `IsAffineRelaxedFeasible`, `IsAffineRelaxedOptimal`).
- **Section III (`s:main-results`) — Main Results**:
  - Deterministic affine state-feedback policies (`eq:state-feedback-control-policy`, `AffineFeedbackPolicy`), recursive mean and covariance propagation (`eq:mean-system-dynamics`, `eq:covariance-system-dynamics`, `meanTraj`, `covTraj`), and measure-theoretic second-moment cost equivalence (`eq:quadratic-cost-transformations`, `eq:calJdefinition`, `integral_quadraticRunningCost_eq_affineExpectedCost`).
  - **Subsection III-A (`ss:relaxedCS`) — Relaxed Covariance Steering**: Schur-complement LMI equivalences (`eq:relaxed-nonlinear-equalities`, `fromBlocks_M_L_cov_posSemidef_iff`, `fromBlocks_vecOuter_posSemidef_iff`), equivalence between the affine policy nonlinear program (`eq:finite-dim-NLP-relaxed`) and the lifted equality formulation (`eq:finite-dim-nlp-relaxed-new`), **Proposition 1** (`prop:lossless-sdp-relaxed`, `proposition1_lossless_sdp_relaxed`) proving that every optimal solution of the relaxed SDP (`eq:relaxed-finite-dim-opt-problem`) satisfies all three nonlinear equalities with zero gap and recovers an optimal affine policy (establishing positive semidefiniteness and LMI feasibility of the perturbed trajectory directly via congruence without extra covariance invertibility hypotheses), and intended-domain non-vacuity (`proposition1_nonvacuous`).
  - **Subsection III-B (`ss:exactCS`) — Exact Covariance Steering**: Stage-2 exact covariance steering SDP (`eq:covariance-relaxed-problem`, `IsStepTwoSDPFeasible`, `IsStepTwoSDPOptimal`), realization of stage-2 solutions by randomized affine state-feedback policies (`eq:randomized-state-feedback`, `stepTwoToRandomizedPolicy`, `randomizedCovTraj_stepTwoToRandomizedPolicy_eq`), exact rational verification of **Example 1** (`example:loose-inequality`, `exampleLoose_stepTwo_feasible_and_strict_slack`), strict one-step Schur-complement cost reduction (`oneStep_sdp_strict_cost_reduction`, `oneStep_sdp_slack_reduction`) via whitening, singular value decomposition, and spectral trace maximization, **Proposition 2** (`prop:proposition2`, `proposition2_tight_when_no_control_mult_noise`) proving universal tightness $\mathbf{M}_k^\star = L_k^\star (\Sigma_k^\star)^{-1} (L_k^\star)^{\mathrm{T}}$ for every optimal stage-2 SDP solution and direct deterministic affine policy recovery when control multiplicative noise vanishes ($\bar{B}_{k,\ell} = 0$) and $A_k$ is invertible, and intended-domain non-vacuity (`proposition2_nonvacuous`).
- **Section IV (`s:numerical-experiments`) — Numerical Model**:
  - Intended-domain non-vacuity and matrix positivity verification on the 4-state, 2-input UAV double-integrator model (`uavDoubleIntegratorPlant`, `uavBoundary`, `uavA_isUnit`, `uavCov₀_and_uavCovd_posDef`).

## Module Index

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section II & III (`eq:system-dynamics`–`eq:relaxed-finite-dim-opt-problem`) | `Papers/arxiv-2210.01743/Defs.lean` | `LinearStochasticDynamics`, `QuadraticCostWeights`, `CovarianceBoundary`, `AffineFeedbackPolicy`, `RandomizedAffinePolicy`, `meanTraj`, `covTraj`, `integral_quadraticRunningCost_eq_affineExpectedCost`, `IsRelaxedSDPFeasible` |
| Section III-A (`prop:lossless-sdp-relaxed`) | `Papers/arxiv-2210.01743/RelaxedCS.lean` | `fromBlocks_M_L_cov_posSemidef_iff`, `fromBlocks_vecOuter_posSemidef_iff`, `IsAffineRelaxedFeasible.affineToLiftedPoint_feasible`, `proposition1_lossless_sdp_relaxed`, `proposition1_nonvacuous` |
| Section III-B & IV (`example:loose-inequality`, `prop:proposition2`) | `Papers/arxiv-2210.01743/ExactCS.lean` | `IsStepTwoSDPFeasible`, `stepTwoToRandomizedPolicy`, `exampleLoose_stepTwo_feasible_and_strict_slack`, `oneStep_sdp_strict_cost_reduction`, `proposition2_tight_when_no_control_mult_noise`, `proposition2_nonvacuous`, `uavDoubleIntegratorPlant` |
| Umbrella Export | `Papers/arxiv-2210.01743.lean` | Re-exports `Defs`, `RelaxedCS`, and `ExactCS` |

## Formalization Notes

- **Explicit positive-definiteness hypotheses in Proposition 1 (`proposition1_lossless_sdp_relaxed`)**: Problem 2 (`problem:relaxed-problem-definition`) in the source manuscript only assumes $Q_k \succeq 0$, whereas the proof of Proposition 1 (`prop:lossless-sdp-relaxed`) requires $Q_k \succ 0$ (without $Q_k \succ 0$, $\mathbf{X}_k$ can retain strict slack when $Q_k = 0$ and $\bar{A}_{k,\ell} = 0$) as well as invertibility of the covariance matrices $\Sigma_k$. The formalization makes both hypotheses explicit via `hQpos : ∀ k : Fin N, (weights.Q k).PosDef` and `hcovpos : ∀ t : Fin (N + 1), (sol.cov t).PosDef`, while establishing positive semidefiniteness and LMI feasibility of the perturbed covariances directly by congruence (`posSemidef_fromBlocks_cong_add`) without any additional invertibility assumption on the perturbed trajectory.
- **Explicit positive-definiteness of stage-2 covariances (`IsStepTwoSDPFeasible`)**: The stage-2 exact covariance steering SDP (`eq:covariance-relaxed-problem`) and Proposition 2 (`prop:proposition2`) invert $\Sigma_k$ to recover $K_k = L_k \Sigma_k^{-1}$, which requires $\Sigma_k \succ 0$ at every stage (in particular when $W_k = 0$). `IsStepTwoSDPFeasible` makes `(dec.cov t).PosDef` explicit for all $t \in \{0, \dots, N\}$.
- **Exact rational values for Example 1 (`example:loose-inequality`)**: The paper reports rounded MOSEK solver values ($\mathbf{M}_0 = 0.149$, $L_0 = [-0.0181, -0.008]$) for Example 1. Solving the exact covariance assignment equation $\Sigma_1 = \Sigma_{\mathrm{d}}$ for the given rational plant matrices yields the unique exact rational values `exampleLooseOptimalL0` ($[-\frac{28310145497}{1102338260640}, -\frac{1746984461}{183723043440}]$) and `exampleLooseOptimalM0` ($\frac{400451}{3196944}$), which satisfy strict Schur-complement slack $\mathbf{M}_0^\star - L_0^\star \Sigma_0^{-1} (L_0^\star)^{\mathrm{T}} > 0$ and confirm that no deterministic affine policy is feasible (`exampleLoose_unique_stepTwo_feasible`, `exampleLoose_stepTwo_feasible_and_strict_slack`).
