# On the Regret of $\mathcal{H}_{\infty}$ Control (`arXiv:2203.16237`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Aren Karapetyan, Andrea Iannelli, and John Lygeros, *On the Regret of
$\mathcal{H}_{\infty}$ Control* (`arXiv:2203.16237`, compiled source
`main.tex`, submitted 2022-03-30; `H_inf_regret_cdc/main.tex` is an
identical uncompiled duplicate).

## Formalization Notes

Formalization notes on statement discrepancies observed in Aren Karapetyan, Andrea Iannelli, and
John Lygeros, *On the Regret of $\mathcal{H}_{\infty}$ Control* (`arXiv:2203.16237`, compiled
source `main.tex`). All counterexamples below are formally verified on
the paper's own Section V scalar system ($A = B = Q = R = Q_T = 1$, $x_0 = 4$, $T = 100$) in
`Papers/arxiv_2203_16237/Errata.lean`.

### 1. Sign of the Infinite-Horizon Offline LQR Feedback Gain (`main.tex:319`)

- **Source statement**: In `eq:optimal_offline_infinite` (`main.tex:316`), the infinite-horizon
  offline optimal controller is written $u_t^\star = -K x_t - (R + B^\top P B)^{-1} B^\top
  \sum_{i=0}^\infty (F^\top)^i P w_{t+i}$, and `main.tex:319` defines
  $$K = -(R + B^\top P B)^{-1} B^\top P A, \qquad F := A - B K, \qquad \rho(F) < 1.$$
- **Note**: With the leading negative sign in $K$, the closed-loop matrix becomes
  $F_{\mathrm{err}} = A + B(R + B^\top P B)^{-1} B^\top P A$, which in general fails both Schur
  stability ($\rho(F_{\mathrm{err}}) < 1$) and the Lyapunov identity $P = F^\top P F + Q + K^\top R K$
  (`main.tex:321`). By comparison, the finite-horizon formula at `main.tex:456` writes the gain
  without the minus sign, $K_t = (R + B^\top P_{t+1} B)^{-1} B^\top P_{t+1} A$.
- **Counterexample (`Errata.lean`)**: `erratum_main319_negative_lqrGain_not_schurStable` shows on
  the Section V scalar system ($A = B = Q = R = 1$, stabilizing DARE solution
  $P = \varphi I_1$ with $\varphi = (1+\sqrt{5})/2$) that $K_{\mathrm{err}} = -(\varphi/(1+\varphi)) I_1$
  gives $F_{\mathrm{err}} = \varphi I_1$, which is not Schur stable ($\rho(F_{\mathrm{err}}) = \varphi > 1$)
  and satisfies $F_{\mathrm{err}}^\top P F_{\mathrm{err}} + Q + K_{\mathrm{err}}^\top R K_{\mathrm{err}} \ne P$.
- **Resolution**: Defining $K = (R + B^\top P B)^{-1} B^\top P A$ (`Matrix.lqrGain A B R P`) makes
  $A - B K$ Schur stable and satisfies the Lyapunov equation (`main.tex:321`).

### 2. Disturbance Argument in the Infinite-Horizon $g_i$ Matrix Identity (`main.tex:400`)

- **Source statement**: In the proof of Theorem 1, `main.tex:367` defines
  $g_i := 2 G_i^{\Delta w \top} H G_i^{w^\star}$, and `main.tex:400` writes
  $$\sum_{i=0}^{T-1} g_i = 2 \Delta w^\top L_g^\top (H \otimes I_{nT}) L_g w.$$
- **Note**: The right-hand factor in `main.tex:400` is written as the realized disturbance $w$
  rather than the worst-case disturbance $w^\star$. While the subsequent bound at `main.tex:405`
  uses $\|w^\star\| = 1$ and remains valid for the true sum of $g_i$, the identity at `main.tex:400`
  itself fails whenever $L_g w \ne L_g w^\star$.
- **Counterexample (`Errata.lean`)**: `erratum_main400_g_sum_rhs_eq_zero_ne_lhs` constructs an
  admissible $(\bar{\gamma}, M)$ with $\bar{\gamma} \in [7/4, 2]$ on the Section V scalar system and
  takes $w = 0 \in \bar{\mathcal{L}}_2$ (`UnitBallL2 0`). For $w = 0$, the right-hand side
  expression with $L_g w$ vanishes identically (both in the infinite series and at $T = 1$), whereas
  the true sum $\sum_{i=0}^\infty g_i$ (and its $T = 1$ truncation) is strictly negative.
- **Resolution**: Replace the trailing factor $L_g w$ in `main.tex:400` by $L_g w^\star$, matching
  `main.tex:367` and the Cauchy–Schwarz estimate in `InfiniteHorizonRegret.lean`.

### 3. Disturbance Argument in the Finite-Horizon $g_i$ Matrix Identity (`main.tex:502`)

- **Source statement**: In the proof of Theorem 2, `main.tex:472` defines
  $g_i := 2 \underline{G}_i^{\Delta w \top} H_i \underline{G}_i^{w^\star}$, and `main.tex:502` writes
  $$\sum_{i=0}^{T-1} g_i = 2 \Delta w^\top L_g^{f\top} H^d L_g^f w.$$
- **Note**: As in `main.tex:400`, the trailing factor in `main.tex:502` is printed as $w$
  instead of $w^\star$.
- **Counterexample (`Errata.lean`)**: `erratum_main502_finite_g_sum_rhs_eq_zero_ne_lhs` establishes
  on the Section V scalar system at $T = 100$ with $w = 0 \in \bar{\mathcal{L}}_2$ (`UnitBallL2 0`)
  and an admissible level $\bar{\gamma} \in [7/4, 2]$ that the true sum
  $\sum_{i=0}^{99} 2 \underline{G}_i^{\Delta w \top} H_i \underline{G}_i^{w^\star}$ is strictly
  negative while the $L_g^f w$ expression vanishes identically.
- **Resolution**: Replace $L_g^f w$ in `main.tex:502` by $L_g^f w^\star$, matching `main.tex:472`
  and `FiniteHorizonRegret.lean`.

## Source & Attribution

- **Title**: *On the Regret of $\mathcal{H}_{\infty}$ Control*
- **Author(s)**: Aren Karapetyan, Andrea Iannelli, John Lygeros
- **Copyright**: Copyright © 2022 Aren Karapetyan, Andrea Iannelli, John Lygeros (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.16237 (`arXiv:2203.16237v2`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Theoretical coverage**: All five mathematical results in `main.tex`—Lemma 1, Lemma 2, Theorem 1,
  Theorem 2, and Proposition 1 together with the strict bound comparison—are formalized on canonical
  `Matrix`, `lp`, `EuclideanSpace`, `PaperLib.Analysis.Matrix`,
  `PaperLib.Optimization.Control`, `PaperLib.Probability.Queueing`, and
  `TauCeti.Analysis.Matrix` carriers inside `namespace Papers.arxiv_2203_16237`.
- **Assumptions made explicit**:
  - **Theorem 1** (`hinf_infiniteHorizon_regret_bound`, `hinf_infiniteHorizon_regret_bound_of_stabilizable`)
    assumes stabilizability of $(A, B)$, detectability of $(A, C)$ with $Q = C^\top C$, $R \succ 0$,
    $Q_T \succeq 0$, an admissible stationary $\mathcal{H}_\infty$ pair $(\bar{\gamma}, M)$ with
    $\|w^\star\| = 1$, $\|x_0\| \le X$, and $\|w\| \le 1$, proving uniform regret constants
    $(k_1, k_2)$ across all admissible $x_0$ and $w$.
  - **Theorem 2** (`hinf_finiteHorizon_regret_bound`, `hinf_finiteHorizon_regret_bound_of_unitBallL2`)
    explicitly requires $Q \succ 0$ and $Q_T \succeq Q$ (together with uniform Loewner bounds
    $P_t, P_t^\infty \preceq \bar{P}'$ and $H_i \preceq \bar{H}$, $\|x_0\| \le X$, and an
    admissible attenuation level $\bar{\gamma}$ with $\|w^\star\|_T = 1$) so that
    $\bar{\tau} = \sqrt{\lambda_{\max}(\bar{P}') / \lambda_{\min}(Q)} \ge 1$ and
    $\bar{\eta} = \sqrt{1 - 1/\bar{\tau}^2} \in [0, 1)$ are well-defined.
  - **Proposition 1** (`ce_infiniteHorizon_regret_bound`) is stated on `infDynamicRegret` for any
    Gelfand exponential decay envelope $\|(A - BK)^k\| \le c \lambda^k$ ($c > 1$, $\lambda \in (0, 1)$,
    proved to exist in `exists_gelfand_pow_bound`), and `ce_regret_bound_lt_hinf_regret_bound`
    establishes strict inequality $k_2^{\mathrm{CE}} \delta^2 < k_1 \delta + k_2 \delta^2$ under
    $\delta > 0$ and $\max(\|P^\infty\|, \|P\|) > 0$.
- **Numerical simulation boundary**: Figure 1 (`fig:numerics`, `H_inf_regret_cdc/main_plot.pdf`)
  in Section V depicts empirical random-noise simulations rather than a formal theorem and is not
  formalized; all mathematical claims of the Section V scalar example ($A = B = Q = R = Q_T = 1$,
  $x_0 = 4$, $T = 100$)—including intermediate-value existence of admissible $\bar{\gamma} \in [7/4, 2]$
  and concrete instantiations of Theorems 1–2 and Proposition 1—are proved in `Examples.lean`.
- **Source discrepancies**: Three algebraic sign/variable slips in `main.tex` (`main.tex:319`,
  `main.tex:400`, `main.tex:502`) are documented in `## Formalization Notes` with
  compiling counterexamples on the Section V scalar system in `Papers/arxiv_2203_16237/Errata.lean`.

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration(s) | Module |
|:--- |:--- |:--- |
| Sec. II–III.A definitions (`eq:model`, `eq:cost_T`, `eq:gamma_set`, `eq:M_t`, `eq:x0_set`) | `disturbedTrajectory`, `finiteHorizonCost`, `infHorizonCost`, `IsHInfAdmissibleFinite`, `IsHInfStabilizingARE`, `IsHInfAdmissibleInitFinite`, `IsHInfAdmissibleInitInf` | `Defs.lean` |
| Lemma 1 (, L265–268) | `lyapunov_iteration_converges`, `tendsto_lyapunovIter_of_posSemidef` | `SpectralAndLyapunov.lean` |
| Sec. III.A finite/infinite game & $w^\star$ (`eq:control_strategy`, `eq:disturbance_policy_ol`, `eq:w_worst_inf`) | `finDynamicRegret_hinf_worstDisturbance`, `infDynamicRegret_hinf_worstDisturbance` | `HInftyGame.lean`, `HInftyInfiniteGame.lean` |
| Lemma 2 (, `eq:cost_to_go_infty`, L280–312) | `costToGo_timeFeedback_eq_quadratic`, `infFeedbackCostToGo_staticFeedback_eq_quadratic`, `infHorizonCost_staticFeedback_eq_quadratic`, `infFeedbackCostToGo_hinf_eq_quadratic` | `CostToGo.lean`, `CostToGoInf.lean` |
| Offline optimal LQR (`eq:optimal_offline_infinite`, L314–326, L447–464) | `finOfflineOptimalCost_eq_offlineOptimalControl`, `infHorizonCost_offlineOptimalControl_eq_quadratic` | `FiniteOfflineLQR.lean`, `InfiniteOfflineLQR.lean` |
| Theorem 1 (, L342–416) | `hinf_infiniteHorizon_regret_bound`, `hinf_infiniteHorizon_regret_bound_of_stabilizable` | `InfiniteHorizonRegret.lean` |
| Theorem 2 (, L423–518) | `hinf_finiteHorizon_regret_bound`, `hinf_finiteHorizon_regret_bound_of_unitBallL2` | `FiniteHorizonRegret.lean` |
| Proposition 1 & comparison (Sec. IV, L535–570) | `ce_infDynamicRegret_eq_infHorizonCost_sub`, `ce_infiniteHorizon_regret_eq`, `ce_infiniteHorizon_regret_bound`, `ce_regret_bound_lt_hinf_regret_bound` | `CEController.lean` |
| Section V scalar system & joint witness (L572–579) | `sectionV_scalar_dare`, `sectionV_scalar_hinf_inf_admissible`, `sectionV_scalar_hinf_finite_admissible`, `sectionV_theorem1_regret_bound`, `sectionV_theorem2_regret_bound`, `sectionV_proposition1_ce_bound_and_comparison` | `Examples.lean` |
| Counterexamples (`main.tex:319`, `400`, `502`) | `erratum_main319_negative_lqrGain_not_schurStable`, `erratum_main400_g_sum_rhs_eq_zero_ne_lhs`, `erratum_main502_finite_g_sum_rhs_eq_zero_ne_lhs` | `Errata.lean` |

## Module Structure

- `Papers/arxiv_2203_16237.lean`: Umbrella module re-exporting all 15 submodules.
- `Papers/arxiv_2203_16237/Defs.lean`: Dynamics, policies, $\ell_2$ spaces, costs, regret, generalized $\mathcal{H}_\infty$ Riccati operators, and regret constants.
- `Papers/arxiv_2203_16237/SpectralAndLyapunov.lean`: `Matrix.realSpectralRadius` Gelfand decay bounds, Lemma 1 Lyapunov convergence, and finite $\ell_2$ Cauchy–Schwarz estimates.
- `Papers/arxiv_2203_16237/HInftyRiccati.lean`: Nonsingularity and symmetry of $\Lambda(\gamma, M)^{-1}$, Riccati positive semidefiniteness, and closed-loop Schur stability of $A - B K^\infty$.
- `Papers/arxiv_2203_16237/HInftyGame.lean`: Finite-horizon soft-constrained completion of squares, saddle-point optimality at $w^\star$, and $\mathcal{R}_T(u^\infty, w^\star) = 0$.
- `Papers/arxiv_2203_16237/HInftyInfiniteGame.lean`: Infinite-horizon $w^\star \in \mathcal{L}_2$ and $\mathcal{R}(u^\infty, w^\star) = 0$.
- `Papers/arxiv_2203_16237/CostToGo.lean`: State transition algebra and finite-horizon extended quadratic cost-to-go for time-varying linear feedback.
- `Papers/arxiv_2203_16237/CostToGoInf.lean`: Dominated convergence to the infinite-horizon extended quadratic cost-to-go (`infFeedbackCostToGo`, Eq. (20) recurrences, and $\mathcal{H}_\infty$ Lemma 2).
- `Papers/arxiv_2203_16237/FiniteOfflineLQR.lean`: Finite-horizon Lyapunov exponential stability and offline optimal LQR controller and cost-to-go.
- `Papers/arxiv_2203_16237/FiniteHorizonRegret.lean`: Seven-term regret expansion, block-Toeplitz $\ell_2$ bounds, and Theorem 2.
- `Papers/arxiv_2203_16237/InfiniteOfflineLQR.lean`: Infinite-horizon offline optimal LQR controller, trajectory convergence, and quadratic cost-to-go.
- `Papers/arxiv_2203_16237/InfiniteHorizonRegretCost.lean`: Convergence of finite-horizon optimal offline costs and static-feedback regret limit identity.
- `Papers/arxiv_2203_16237/InfiniteHorizonRegret.lean`: Infinite-horizon seven-term regret expansion and Theorem 1.
- `Papers/arxiv_2203_16237/CEController.lean`: Certainty-equivalent controller stability, `infDynamicRegret` exact formula, Proposition 1, and strict comparison against $\mathcal{H}_\infty$.
- `Papers/arxiv_2203_16237/Examples.lean`: Section V scalar system witnessing all standing assumptions and theorem instantiations.
- `Papers/arxiv_2203_16237/Errata.lean`: Compiling counterexamples to the source discrepancies in `## Formalization Notes`.
