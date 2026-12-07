# `arXiv:2206.09390v1`: Deterministic Finite-Memory Bias Estimation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Formalization target: Tomer Berg, Or Ordentlich, and Ofer Shayevitz, *Deterministic Finite-Memory Bias Estimation*, `arXiv:2206.09390v1` (`estimation_colt.tex`).

Two mathematical/typographical discrepancies in compiled `arXiv:2206.09390v1` affect displayed bounds under the paper's stated assumptions and are documented and formally refuted below; all remaining results (including Theorem 1 and Corollary 1) hold under standard Lean axioms once corrected.

### 1. Erratum in Displayed Exponent of Lemma 7 (`lem:close_hyp`, Appendix A, line 560 & proof lines 610–615)

- **Location**: `estimation_colt.tex`, Appendix A, Lemma 7 (`lem:close_hyp`, displayed bound at line 560, proof at lines 610–615).
- **Source claim vs. error**:
  1. Line 560 displays the exponent numerator factor
     $$\frac{1}{K} H_b(p) - \frac{1}{K^2} \log p,$$
     whereas the paper's own derivation at line 613 (`eq:bin_ent`) yields
     $$\delta H_b(p) - \delta^2 \log_2(1 - p) = \frac{1}{K} H_b(p) - \frac{1}{K^2} \log_2(1 - p)$$
     (from `-(1/K) p log p - (1/K)(1 - p + 1/K) log(1 - p)`). Since $-\log_2 p < -\log_2(1 - p)$ for $p > 1/2$, the displayed expression underestimates the derived numerator whenever $p > 1/2$.
  2. Line 560 and line 613 also omit the base-conversion factor $1/\ln 2$ when passing from natural-log inequalities $\frac{x}{x+1} \le \ln(1+x) \le x$ (line 615) to base-2 logarithms (in $r_2(p,q) = r_{\mathrm{nat}}(p,q)/\ln 2$, both the numerator factor $1 - \frac{1}{Kp}$ and the denominator linear term $\frac{1}{K}(1 - 2(p - \frac{1}{K}))$ carry $1/\ln 2$, equivalently replacing $\log_2(p(1-p))$ by $\ln(p(1-p))$ in the denominator).
- **Formal counterexample & adjusted formulation**:
  - `Papers.arxiv_2206_09390.lem_close_hyp_displayed_counterexample` (`Papers/arxiv_2206_09390/MainResults.lean`) exhibits $K = 2^{30}$, $p = 2/K$, $q = 1/K$, $N = 2^{44}$ satisfying all hypotheses of Lemma 7 ($3 \le K$, $\frac{2}{K} \le p \le 1 - \frac{1}{K}$, $q = p - \frac{1}{K}$, $N \ge 3 + \lceil 6 K \log_2(2/p_{\min}) \rceil$), and formally proves that the displayed right-hand side of line 560 is strictly smaller than $\max\{p_1(p), p_0(q)\}$ as well as strictly smaller than $p_0(\theta)$ or $p_1(\theta)$ for an explicit parameter $\theta \in (0, 1)$ inside the open composite hypotheses.
  - `Papers.arxiv_2206_09390.errorExponent_ge`, `Papers.arxiv_2206_09390.errorExponent_div_log_two_ge`, `Papers.arxiv_2206_09390.runs_close_hyp_bound`, and `Papers.arxiv_2206_09390.six_mul_K_mul_errorExponent_ge_one_all` (`Papers/arxiv_2206_09390/ErrorExponent.lean`) prove the amended exponent and `RUNS(N, p, q)` error-probability bounds across the entire range $\frac{2}{K} \le p \le 1 - \frac{1}{K}$ and $N \ge 3 + \lceil 6 K \log_2(2/p_{\min}) \rceil$, establishing $6 K \cdot r_{\mathrm{nat}}(p, p - 1/K) \ge 1$.

### 2. Erratum in State Count Bound `eq:Ssum` (Section 2 line 347 & Appendix B line 653)

- **Location**: `estimation_colt.tex`, Section 2 `eq:Ssum` (line 347) and Appendix B `eq:log_bound2b` (lines 651–653).
- **Source claim vs. error**:
  - Line 347 and line 653 claim
    $$\sum_{k=1}^K N_k \le 6(K+2)^2 \log_2\!\left(\frac{2e}{\varepsilon}\right)$$
    for general $K$ and $\varepsilon \in (0, 1/2)$, citing $n! \ge (n/e)^n$ inside base-2 logarithms. Because $\sum_{k=1}^{K/2} \log_2 \frac{k}{K+2} = \frac{1}{\ln 2}\ln\!\bigl(\dots\bigr)$ carries an extra $1/\ln 2$ factor when applying $\ln(n!) \ge n\ln(n/e)$, the resulting $6K(K+2)/\ln 2$ term contributes an additional factor of $e$ (requiring $\frac{2e^2}{\varepsilon}$ rather than $\frac{2e}{\varepsilon}$ inside the base-2 logarithm). Without that extra factor of $e$, the displayed inequality itself is false for valid parameters $\varepsilon \in (0, 1/2)$.
- **Formal counterexample & adjusted formulation**:
  - `Papers.arxiv_2206_09390.eq_Ssum_displayed_counterexample` (`Papers/arxiv_2206_09390/MainResults.lean`) exhibits $K = 14$ and $\varepsilon = 4/9 \in (0, 1/2)$ where
    $$6(K+2)^2 \log_2\!\left(\frac{2e}{\varepsilon}\right) < 6144 < 6186 \le \sum_{k=1}^K N_k.$$
  - `Papers.arxiv_2206_09390.sum_blockStates_le` (`Papers/arxiv_2206_09390/BlockParams.lean`) and `Papers.arxiv_2206_09390.card_nestedState_le` (`Papers/arxiv_2206_09390/NestedMachine.lean`) prove the repaired universal bound
    $$\sum_{k=1}^K N_k \le 6(K + 2)^2 \log_2\!\left(\frac{2e^2}{\varepsilon}\right)$$
    for all $K \ge 2$ and $\varepsilon \in (0, 1/2)$.

## Source & Attribution

- **Title**: *Deterministic Finite-Memory Bias Estimation*
- **Author(s)**: Tomer Berg, Or Ordentlich, Ofer Shayevitz
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2206.09390 (`arXiv:2206.09390v1`); arXiv cs.IT (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

Formalization in Lean 4 of Tomer Berg, Or Ordentlich, and Ofer Shayevitz, *Deterministic Finite-Memory Bias Estimation* (`arXiv:2206.09390v1`, `estimation_colt.tex`), proving the paper's definitions, lemmas, constructions, Theorem 1, and Corollary 1 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), together with formal counterexamples and adjusted formulations for two displayed-formula discrepancies documented in [Formalization Notes](#formalization-notes):

- **Theorem 1** (`thm:good_det`, `isBigO_minimaxRisk`, `minimaxRisk_le_const_div`): $R(S) = O(1/S)$ via the nested `RUNS(N_k, p_k, q_k)` hypothesis-testing Markov machine.
- **Corollary 1** (`isTheta_minimaxRisk`): $R(S) = \Theta(1/S)$, combining Theorem 1 with the Leighton–Rivest lower bound $R(S) \ge \frac{1}{256 S}$ (`minimaxRisk_ge_inv`), disproving the $\Theta(\log S / S)$ conjecture.

## Module Map

All declarations live strictly in `namespace Papers.arxiv_2206_09390`:

| Module | Contents | Source Reference |
| --- | --- | --- |
| `Papers/arxiv_2206_09390/Defs.lean` | `EstimationProcedure`, `transitionMatrix`, `cesaroRiskAt`, `asymptoticRisk`, `asymptoticRisk_congr`, `minimaxRisk`, cut-flow balance (`stationaryProcess_flow_eq`, `stationaryProcess_flow_compl_eq`, `sum_flow_eq_of_isStationaryMeasure`), `NestedMarkovSystem` (`stationary_block_prob_eq`), periodic orbit Cesàro convergence (`tendsto_cesaro_periodic_orbit`) | Sec. 1 (`eq:init`–`eq:MSE`), Sec. 2 (Lemma 1 `lem:Qn_stat`, `eq:MSEnestMark`), Sec. 3 (Lemma 5 `lem:flow`) |
| `Papers/arxiv_2206_09390/RunsMachine.lean` | `RUNS(N, p, q)` initial state (`runsStartRatio`, `runsStartReal`, `runsStartState`), transitions (`RunsOutcome`, `runsTransition`, `runsAbsorbingUpdate`), closed-form exit probabilities (`runsExitLeftProb`, `runsExitRightProb`), absorbing harmonic verification | Sec. 2 (`eq:start_state`, Fig. 2), App. A (`eq:567`, `eq:572`, `eq:optimal_s`) |
| `Papers/arxiv_2206_09390/RunsExcursion.lean` | Excursion visit weights (`runsVisitWeight`), boundary exit step probabilities (`runsLeftExitStepProb`, `runsRightExitStepProb`), expected exit time identities (`runsExpectedExitTime`), coupling monotonicity (`runsExitRightProb_monotone`, `runsExitLeftProb_antitone`) | Sec. 3 (Lemma 4 `lem:wait_time`), App. A (Lemma 6 `lem:monotone`) |
| `Papers/arxiv_2206_09390/ErrorExponent.lean` | `binEntropy2`, `pMin`, `errorExponent`, `closeHypRepairedExponent`, `minStatesForEps`, `blockStates`, `blockStart`, repaired close-hypothesis exponent and exit-probability bounds (`errorExponent_ge`, `errorExponent_div_log_two_ge`, `runs_close_hyp_bound`, `six_mul_K_mul_errorExponent_ge_one_all`), `RUNS` sample-complexity bound (`runs_error_bound_of_N_ge`) | Sec. 2 (Lemma 2 `lem:N_eps`, `eq:NepK`), App. A (Lemma 7 `lem:close_hyp`, Lemma 2 `lem:N_eps`) |
| `Papers/arxiv_2206_09390/BlockParams.lean` | Block initial-state monotonicity (`blockStart_antitone`, `blockRightRun_mono`) and repaired total state-count bound (`sum_blockStates_le`) | Sec. 2 (`eq:Ssum`), Sec. 3 (Lemma 4 `lem:wait_time`, line 509), App. B (`eq:Ssum`) |
| `Papers/arxiv_2206_09390/CesaroLimit.lean` | Finite-horizon and asymptotic Cesàro risk convergence (`tendsto_cesaroRiskAt`), reachable subspace (`ReachState`), and $\delta$-restart perturbation continuity (`tendsto_restartRisk_nhdsWithin_zero`) | Sec. 1 (unichain/Cesàro risk convergence, fn. 1; lines 114, 135–140) |
| `Papers/arxiv_2206_09390/LowerBound.lean` | Leighton–Rivest deterministic lower bound (`minimaxRisk_ge_inv`, `minimaxRisk_ge_inv_sq`, `exists_asymptoticRisk_ge_inv`) proved from restarted Markov chain, Fisher-information, and Cauchy–Schwarz bounds | Sec. 1 (lines 114, 135–140) |
| `Papers/arxiv_2206_09390/NestedSystem.lean` | Mini-chain block parameters (`blockHighParam`, `blockLowParam`, `blockEst`, `blockLen`, `blockInit`), `RUNS` drift bounds (`block_drift_right`, `block_drift_left`), holding-time comparison (`blockExpectedHoldTime_ge_left`, `blockExpectedHoldTime_ge_right`), tridiagonal sampled chain (`sampledChainP`, `sampledChainStat`, exponential decay `sampledChainStat_decay_left`/`right`) | Sec. 2 (Fig. 1), Sec. 3 (Lemma 3 `lem:trans_prob`, Lemma 4 `lem:wait_time`), App. C (`eq:664`) |
| `Papers/arxiv_2206_09390/NestedMachine.lean` | Full $K$-block state space (`NestedState`), repaired state-count bound (`card_nestedState_le`), `nestedProcedure`, nested block partition (`nestedSystem`), and unichain ergodicity (`isUnichain_nestedProcedure`) | Sec. 2 (`eq:Ssum`, Fig. 1–2) |
| `Papers/arxiv_2206_09390/NestedChain.lean` | Exact nested risk identity (`asymptoticRisk_nestedProcedure_eq`), `nestedRiskConst`, and uniform risk upper bounds $R_\theta \le C(\varepsilon)/(K+2)^2$ on the interior and boundary intervals of $(0, 1)$ | Sec. 2 (`eq:MSEnestMark`, `eq:exp_bound`–`eq:sum_identity`), App. C |
| `Papers/arxiv_2206_09390/NestedEndpoints.lean` | Endpoint periodic-orbit risk bounds at $\theta \in \{0, 1\}$ (`asymptoticRisk_nestedProcedure_zero`, `asymptoticRisk_nestedProcedure_one`) and global uniform risk bound across all $\theta \in [0, 1]$ (`asymptoticRisk_nestedProcedure_le_all`) | Sec. 1 (line 168), Sec. 2 & App. C |
| `Papers/arxiv_2206_09390/MainResults.lean` | State-budget padding (`embedProcedure`, `asymptoticRisk_embedProcedure`), **Theorem 1** (`minimaxRisk_le_const_div`, `isBigO_minimaxRisk`), **Corollary 1** (`isTheta_minimaxRisk`), and formal counterexamples (`lem_close_hyp_displayed_counterexample`, `eq_Ssum_displayed_counterexample`) | Sec. 1 (Theorem 1 `thm:good_det`, Corollary 1), App. A (Lemma 7 `lem:close_hyp`), App. B (`eq:Ssum`) |
| `Papers/arxiv_2206_09390.lean` | Root entry module importing and re-exporting all 12 submodules above | — |

## Scope

- **Formalization notes**: Two displayed-formula discrepancies in `arXiv:2206.09390v1` (Lemma 7 `lem:close_hyp` line 560 and `eq:Ssum` lines 347 & 653) are documented with formal counterexamples (`lem_close_hyp_displayed_counterexample` at $K = 2^{30}, p = 2/K, q = 1/K, N = 2^{44}$ and `eq_Ssum_displayed_counterexample` at $K = 14, \varepsilon = 4/9$) and sharp amended bounds in [Formalization Notes](#formalization-notes).
