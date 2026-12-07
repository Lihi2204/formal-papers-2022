# Asymptotic welfare performance of Boston assignment algorithms

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Geoffrey Pritchard and Mark C. Wilson, *"Asymptotic welfare performance of Boston assignment algorithms"* (`arXiv:2205.15418v1`).

## Source & Attribution

- **Title**: *Asymptotic welfare performance of Boston assignment algorithms*
- **Author(s)**: Geoffrey Pritchard, Mark C. Wilson
- **Copyright**: Copyright © 2022 Geoffrey Pritchard, Mark C. Wilson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.15418 (`arXiv:2205.15418v1`); arXiv econ.TH (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized scope**: All compiled definitions, stochastic-process lemmas, mechanisms, limiting ODE/recurrence systems, group and individual asymptotics, utilitarian welfare theorems, stochastic-dominance couplings, order-bias theorems, and summary tables (Tables 1, 2, 3, and 4) in Sections 2–7 of `arxiv.tex` (`arXiv:2205.15418v1`). The six figures in `arxiv.tex` (`fig:Boston_agent_numbers`, `fig:naive_exit_round`, `fig:adaptive_pref_obtained`, `fig:adaptive_round_2_last`, `fig:welf comp`, `fig:bias comp`) illustrate the closed-form limiting curves formalized here and contain no separate mathematical claims.
- **Source discrepancies & repairs**: Five statement/typographical discrepancies identified in `arXiv:2205.15418v1` (Lemma 4.5 printed recurrence, Remark 4.9 omitted factor $y$ in the bivariate generating function equation, Theorem 6.2 omitted mass-conservation and total-count hypotheses, Theorem 7.5 omitted bounds $k < n$ and $2 \le n$, and the Naive Boston $k = 3$ exponent typo in Tables 3 and 4) are documented with compiling counterexamples in [Formalization Notes](#formalization-notes), [`ErrataCounterexamples.lean`](Papers/arxiv_2205_15418/ErrataCounterexamples.lean), [`UrnDistributions.lean`](Papers/arxiv_2205_15418/UrnDistributions.lean), [`Welfare.lean`](Papers/arxiv_2205_15418/Welfare.lean), and [`OrderBias.lean`](Papers/arxiv_2205_15418/OrderBias.lean).

## Module Map

| File | Mathematical content |
| :--- | :--- |
| [`../arxiv-2205.15418.lean`](Papers/arxiv_2205_15418/) | Root export importing all 16 formalization modules |
| [`FirstClaimBidding.lean`](Papers/arxiv_2205_15418/FirstClaimBidding.lean) | Section 2.2: First-claim uniform bidding lemmas on finite horizons (`lem_A`, `lem_Aprime`) and infinite agent sequences (`lem_A_inf`, `lem_Aprime_inf`) |
| [`ConvergenceInProb.lean`](Papers/arxiv_2205_15418/ConvergenceInProb.lean) | Section 2.2: Convergence in probability, continuous mapping, bounded convergence, variance/conditional-variance criteria (`lem:C`, `lem:CC`) |
| [`PreferencesAndSD.lean`](Papers/arxiv_2205_15418/PreferencesAndSD.lean) | Sections 2.1–2.2: `Profile`, Impartial Culture measure `icMeasure`, relative positions (`defn:theta`), and Serial Dictatorship (`sdMatch`, `sdPrefRank`, `sdObtainedCount`) |
| [`BostonMechanisms.lean`](Papers/arxiv_2205_15418/BostonMechanisms.lean) | Section 2.1: Round-by-round executions and structural invariants of Naive Boston (`nb*`) and Adaptive Boston (`ab*`) |
| [`UrnDistributions.lean`](Papers/arxiv_2205_15418/UrnDistributions.lean) | Section 4: Recursive urn distribution, geometric convolutions (`lem:G_distn`, repaired), weak convergence, three-term recurrence (`lem:three_term_recurrence`), unit mass and repaired bivariate generating function (`rem:sum_urs`) |
| [`UrnProcess.lean`](Papers/arxiv_2205_15418/UrnProcess.lean) | Section 4: Auxiliary without-replacement urn-drawing process $H(n_1, \dots, n_r)$ on `Equiv.Perm (Fin n₁)` and non-tautological proof of Lemma 4.4 (`lem:H_distn`) |
| [`LimitFunctions.lean`](Papers/arxiv_2205_15418/LimitFunctions.lean) | Sections 3–4: Deterministic sequence $\omega_r$ (`lem:wr_asymptotics`), Naive Boston functions $z_r, f_r, z'_r, q_s$ (`thm:naive_zr`, Table 1 `t:naive_limits`, `thm:zbounds`, `rem:naive_qs`), and Adaptive Boston functions $y_r, g_r, y'_r, q_s$ (`thm:adaptive_yr`, `rem:adaptive_sum_qs`) |
| [`NaiveBoston.lean`](Papers/arxiv_2205_15418/NaiveBoston.lean) | Section 3: Naive Boston group and individual asymptotics (`thm:naive_asym_agent_numbers`, `cor:naive_obtained`, `thm:naive_individual_asymptotics`) |
| [`AdaptivePreHistory.lean`](Papers/arxiv_2205_15418/AdaptivePreHistory.lean) | Section 4: Pre-round-$r$ conditioning for Adaptive Boston |
| [`AdaptiveSimpleModel.lean`](Papers/arxiv_2205_15418/AdaptiveSimpleModel.lean) | Section 4: Simple-bidding-model conditioning and exact conditional urn laws (`eq:adaptive_bidding_M`) |
| [`AdaptiveBoston.lean`](Papers/arxiv_2205_15418/AdaptiveBoston.lean) | Section 4: Adaptive Boston Table 2 checks (`t:adaptive_limits`), group and individual asymptotics (`thm:adaptive_asym_agent_numbers`, `cor:F_cvginprob`, `thm:adaptive_asymptotics`, `cor:adaptive_obtained`, `thm:adaptive_individual_asymptotics`) |
| [`SerialDictatorship.lean`](Papers/arxiv_2205_15418/SerialDictatorship.lean) | Section 5: Serial Dictatorship exact probabilities (`thm:SD_matching_probabilities`), group convergence (`cor:SD_obtained`), and individual asymptotics (`thm:SD_individual_asymptotics`) |
| [`StochasticDominance.lean`](Papers/arxiv_2205_15418/StochasticDominance.lean) | Sections 6–7.1: Positional scoring rules (`def:scoring_rule`), expected rank distributions, order bias, and consecutive-agent exchange coupling (`thm:last_agent_is_worst_off`) |
| [`Welfare.lean`](Papers/arxiv_2205_15418/Welfare.lean) | Section 6: Repaired asymptotic utilitarian welfare theorem (`thm:welfare_asymptotics`), $k$-approval and Borda corollaries (`cor:welfare_asymptotics_k_approval`, `cor:welfare_asymptotics_Borda`, `cor:welfare_asymptotics_compare_borda`), Naive Boston vs. Serial Dictatorship comparison, and Table 3 values (`t:app_limits`) |
| [`OrderBias.lean`](Papers/arxiv_2205_15418/OrderBias.lean) | Section 7: Exact and asymptotic order bias for Serial Dictatorship, Naive Boston, and Adaptive Boston (`thm:sd_bias_app_exact`, `cor:sd_bias_app_asymp`, `thm:na_boston bias`, `thm:adaptive_kapproval_bias`, `thm:boston_borda_bias`) and Table 4 values |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2205_15418/ErrataCounterexamples.lean) | Compiling counterexamples for Lemma 4.5, Remark 4.9, Theorem 6.2, and Theorem 7.5 |
| [Formalization Notes](#formalization-notes) | Notes on compiled source discrepancies and formal repairs |

## Formalization Notes

Reference source: Geoffrey Pritchard and Mark C. Wilson, *"Asymptotic welfare performance of Boston assignment algorithms"*, `arXiv:2205.15418v1` (`arxiv.tex`).

1. **Lemma 4.5 (, `arxiv.tex:836–841`) — repeated parameter tuple in printed recurrence**
   - **Printed claim**: The recurrence for the geometric convolution probability writes $u(s; p_1, \dots, p_r) = \sum_{t=r-1}^{s-1} u(t; p_1, \dots, p_r) p_r (1 - p_r)^{s-t-1}$, repeating $(p_1, \dots, p_r)$ inside the sum instead of $(p_1, \dots, p_{r-1})$ (whereas the proof at `arxiv.tex:844` uses $r - 1$ parameters).
   - **Counterexample**: [`errata_lem_G_distn_counterexample`](Papers/arxiv_2205_15418/ErrataCounterexamples.lean) shows that for `ps = [1 / 2, 1 / 2]` and `s = 2`, the true probability `geomConvProb [1 / 2, 1 / 2] 2 = 1 / 4`, whereas the printed right-hand side evaluates to `0`.
   - **Repair**: [`geomConvProb_recurrence`](Papers/arxiv_2205_15418/UrnDistributions.lean) states and proves the corrected recurrence using `ps.dropLast` ($p_1, \dots, p_{r-1}$).

2. **Remark 4.9 (, `arxiv.tex:905–913`) — omitted factor $y$ in bivariate generating function equation**
   - **Printed claim**: Writes $F(x, y)(1 - y) = x y + F(x/e, y)(x - e)$ for $F(x, y) = \sum_{r,s} u_{rs} x^r y^s$.
   - **Counterexample**: [`errata_rem_sum_urs_counterexample`](Papers/arxiv_2205_15418/ErrataCounterexamples.lean) evaluates at $x = 1/2, y = 1/2$, where $F(1/(2e), 1/2) > 0$ and $1/2 - e < 0$, proving $\frac{1}{4} + F(1/(2e), 1/2)(1/2 - e) < F(1/2, 1/2)(1 - 1/2)$ (and comparing $[x^1 y^1]$ yields $1 \ne 0$).
   - **Repair**: [`adaptiveUGF_functional_eq`](Papers/arxiv_2205_15418/UrnDistributions.lean) proves the exact equation $F(x, y)(1 - y) = x y + y (x - e) F(x/e, y)$ for $\lvert x \rvert < 1$ and $\lvert y \rvert \le 1$, together with [`adaptiveUGF_div_exp_one_right`](Papers/arxiv_2205_15418/UrnDistributions.lean) at $y = 1$.

3. **Theorem 6.2 (, `arxiv.tex:1248–1261`) — omitted mass conservation and total-count convergence**
   - **Printed claim**: Assumes only $\frac{1}{n} S_n(s, \theta) \to_p \int_0^\theta q_s(\phi)\,d\phi$ for each $s \ge 1$, $\sum_{s=1}^\infty q_s(\theta) = 1$, and $\sigma_n(s) \to \lambda_s$, concluding $\frac{1}{n} W_n(\theta) \to_p \sum_{s=1}^\infty \lambda_s \int_0^\theta q_s(\phi)\,d\phi$. The proof (`arxiv.tex:1287–1291`) additionally uses total-count conservation $\frac{1}{n}\sum_{s=1}^n S_n(s, \theta) \to_p \theta$, mass conservation $\sum_{s=1}^\infty \int_0^\theta q_s(\phi)\,d\phi = \theta$, and nonnegativity of rank counts $S_n(s, \theta)$.
   - **Counterexample**: [`errata_welfare_asymptotics_counterexample`](Papers/arxiv_2205_15418/ErrataCounterexamples.lean) constructs a genuine bijective assignment mechanism [`hybridMatch`](Papers/arxiv_2205_15418/ErrataCounterexamples.lean) on `Profile n` (agents in $[0, n/2)$ take their best available item; agents in $[n/2, n)$ take their worst available item), with `θ = 1`, unit scoring rule $\sigma_n(s) = 1$, and continuous nonnegative densities [`hybridCounterQ`](Papers/arxiv_2205_15418/ErrataCounterexamples.lean) satisfying $\sum_{s=1}^\infty q_s(1) = 1$ and $\frac{1}{n} S_n(s, 1) \to_p \int_0^1 q_s(\phi)\,d\phi$ for every $s \ge 1$, yet $\frac{1}{n} W_n(1) = 1 \not\to_p \frac{1}{2} = \sum_{s=1}^\infty \int_0^1 q_s(\phi)\,d\phi$.
   - **Repair**: [`tendstoInProb_welfare_asymptotics`](Papers/arxiv_2205_15418/Welfare.lean) adds nonnegativity `0 ≤ S n s ω`, total-count convergence `(1 / n) * ∑_{s=1}^n S n s →_p θ`, and mass conservation `HasSum (fun s ↦ ∫ φ in 0..θ, q (s + 1) φ) θ` (all verified for Naive Boston, Adaptive Boston, and Serial Dictatorship).

4. **Theorem 7.5 (, `arxiv.tex:1466–1480`) — omitted bounds `k < n` and `2 ≤ n`**
   - **Printed claim**: States for all $k \ge 1$ and $n \ge 1$ that the $k$-approval order bias of Serial Dictatorship is $1 - \frac{k}{n}$ and the Borda order bias is $\frac{1}{2}$.
   - **Counterexamples**: [`errata_sd_bias_kApproval_counterexample`](Papers/arxiv_2205_15418/ErrataCounterexamples.lean) exhibits `n = 2, k = 3` (where `k ≥ n`, so every agent obtains score `1`, `u(1) - u(n) = 0`, and `orderBias = 0 ≠ -1 / 2`), and [`errata_sd_bias_borda_counterexample`](Papers/arxiv_2205_15418/ErrataCounterexamples.lean) exhibits `n = 1` (where both `n - 1 = 0` and `u(1) - u(1) = 0`, so `orderBias = 0 ≠ 1 / 2`).
   - **Repair**: [`orderBias_sd_kApprovalScore`](Papers/arxiv_2205_15418/OrderBias.lean) requires `1 ≤ k` and `k < n`, and [`orderBias_sd_bordaScore`](Papers/arxiv_2205_15418/OrderBias.lean) requires `2 ≤ n`.

5. **Tables 3 and 4 (, `arxiv.tex:1341`, and Table 4, `arxiv.tex:1555`) — omitted factor in Naive Boston `k = 3` closed form**
   - **Printed expressions**: In the Naive Boston $k = 3$ column, Table 3 writes $1 - e^{-1} e^{-e^{-1}} e^{-e^{-e^{-1}}} \approx 0.803$ and Table 4 writes $(1 - e^{-1})(1 - e^{-1} e^{-e^{-1}})(1 - e^{-1} e^{-e^{-1}} e^{-e^{-e^{-1}}}) \approx 0.378$, omitting the factor $e^{-1}$ inside the third exponential $\exp(-\omega_3) = \exp(-e^{-1} e^{-e^{-1}})$ of $\omega_4$. The decimal approximations `0.803` and `0.378` match the exact $\omega_4$ expressions `1 - omegaSeq 4` and `naiveZPrime 4 1`.
   - **Formal verification**: [`errata_table3_nb_three_ne`](Papers/arxiv_2205_15418/Welfare.lean) and [`errata_table4_nb_three_ne`](Papers/arxiv_2205_15418/OrderBias.lean) prove strict inequalities separating the exact limits `1 - omegaSeq 4` and `naiveZPrime 4 1` (formalized in [`nb_kApproval_limit_three`](Papers/arxiv_2205_15418/Welfare.lean) and [`nb_kApproval_bias_limit_three`](Papers/arxiv_2205_15418/OrderBias.lean)) from the printed expressions.
