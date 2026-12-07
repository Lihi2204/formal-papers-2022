# Optimal Admission Control for Multiclass Queues with Time-Varying Arrival Rates via State Abstraction (`arXiv:2203.08019v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Optimal Admission Control for Multiclass Queues with Time-Varying Arrival Rates via State Abstraction*
- **Author(s)**: Marc Rigter, Danial Dervovic, Parisa Hassanzadeh, Jason Long, Parisa Zehtabi, Daniele Magazzeni
- **Copyright**: Copyright © 2022 Marc Rigter, Danial Dervovic, Parisa Hassanzadeh, Jason Long, Parisa Zehtabi, Daniele Magazzeni (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.08019 (`arXiv:2203.08019v1`); arXiv cs.LG (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all compiled mathematical models, equations, lemmas, propositions, algorithms, and approximation/abstraction bounds of `arXiv:2203.08019v1` inside `namespace Papers.arxiv_2203_08019`, built on canonical shared carriers from `Mathlib`, `TauCeti`, and `PaperLib`, and verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

- **Repaired edge-case guards & proof corrections**: Full-buffer capacity guards (`totalBusy n < Nserv`), fiber-availability compatibility, and minor appendix indexing/transition typos identified during formalization are proved with sharp repairs alongside explicit counterexamples in [Formalization Notes](#formalization-notes). In particular, Proposition 4 is proved unconditionally under standard Lean axioms via an exact Duhamel departure-semigroup identity and discrete Grönwall bound, bypassing two false monotonicity inequalities asserted in `tex/proof_prop4.tex:56, 436` (which are formally refuted in `ContinuousApproximation.lean`).
- **Empirical / numerical implementation sections**: The Python implementation, k-means clustering runs, and empirical simulation benchmarks in `tex/experiments.tex` and `tex/supplementary.tex:404-501` are numerical evaluations outside the formal theorem scope; the `Synthetic Small` domain specification (`tex/experiments.tex:67-69` and `figures/small_sinusoid_arrivals.png`) is instantiated and proved jointly non-vacuous in `syntheticSmall_valid`.

## Module Map

| Module | Role |
| :--- | :--- |
| [`Papers.arxiv_2203_08019`](Papers/arxiv_2203_08019/) | Top-level entry point re-exporting all paper modules |
| [`Model.lean`](Papers/arxiv_2203_08019/Model.lean) | `AdmissionAction`, `ServerAllocation`, `finProb` (via `expMeasure`), `staReward`, `arrivalOptionPMF`, `departurePMF` (via `mmInfBinomialPMF` / `binomial`), stochastic monotonicity |
| [`Bellman.lean`](Papers/arxiv_2203_08019/Bellman.lean) | `staQRej`, `staQAcc`, `staOptVal`, `staOptQVal`, Bellman optimality equations, `staPolicyVal_le_staOptVal`, `staQRej_antitone`, `syntheticSmall_valid` |
| [`SolutionAlgorithm.lean`](Papers/arxiv_2203_08019/SolutionAlgorithm.lean) | `critPrice`, repaired Propositions 1–3, `meanShortage` (via `callPriceMeasure`), Algorithm 1, boundary counterexamples |
| [`ContinuousModel.lean`](Papers/arxiv_2203_08019/ContinuousModel.lean) | Continuous-time HJB operator `contHJBDrift`, global Picard existence & Grönwall uniqueness of `contQRej`, `contCritPrice`, repaired Lemma 1, Duhamel identity |
| [`ContinuousApproximation.lean`](Papers/arxiv_2203_08019/ContinuousApproximation.lean) | Proposition 4 uniform $O(\Delta t)$ bounds & limits for values and critical prices, plus `proof_prop4` monotonicity counterexamples |
| [`StationarySemiMDP.lean`](Papers/arxiv_2203_08019/StationarySemiMDP.lean) | General Semi-MDP & Schweitzer ACOE equivalence, uniformized stationary queue generator, unichain finite-threshold MDP (`IsUnichainMDP`), `stationaryBellmanOp`, MPI, `stationaryFeatureVec` |
| [`OrderStatistics.lean`](Papers/arxiv_2203_08019/OrderStatistics.lean) | Order-statistic feature vectors `v_n^{os}` (`TauCeti.orderStatistic`) and almost-sure Monte Carlo strong-law convergence |
| [`StateAbstraction.lean`](Papers/arxiv_2203_08019/StateAbstraction.lean) | Repaired Proposition 5, Abstract STA-HMDP, repaired Proposition 6, Algorithm 2, and Abel–Hershkowitz–Littman suboptimality bounds |
| [`PaperLib/Probability/Control/StateAbstraction.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/Control/StateAbstraction.lean) | Reusable paper-independent weighted MDP state abstraction and finite-horizon/discounted Abel–Hershkowitz–Littman suboptimality bounds |

## Paper-to-Lean Correspondence

| Compiled Source Item | Location | Lean Declaration(s) (`Papers.arxiv_2203_08019.*`) |
| :--- | :--- | :--- |
| Problem 1 | `tex/problem_description.tex:2-6` | `ServerAllocation`, `finProb`, `contQRej`, `contOptVal`, `syntheticSmall_valid` |
| Assumption 1 | `tex/methods_formulation.tex:4-7` | `staFeasibleActions`, `arrivalOptionPMF`, `priceMeasure` |
| Reward & STA-HMDP Transitions | `tex/methods_formulation.tex:38-99` | `staReward`, `departurePMF`, `serverFinProb_eq_mmInfBinomialPMF`, `serverFinProb_eq_binomial_real` |
| Bellman Equations | `tex/mdp_prelims.tex:25-34`, `tex/methods_algorithm.tex:13-16` | `staOptVal_eq_sup`, `staQAcc_some`, `staQRej_eq`, `staPolicyVal_le_staOptVal`, `staQRej_antitone` |
| Proposition 1 & Critical Price Definition | `tex/methods_algorithm.tex:20-41` | `critPrice`, `staQAcc_eq_critPrice_form`, `staOptVal_eq_piecewiseLinear`, `prop1_pwl_vf_unguarded_counterexample` |
| Proposition 2 | `tex/methods_algorithm.tex:49-60` | `staThresholdPolicy`, `staPolicyVal_staThresholdPolicy_eq_staOptVal`, `prop2_thr_pol_unguarded_counterexample` |
| Proposition 3 & Mean Shortage | `tex/methods_algorithm.tex:66-86`, `tex/supplementary.tex:100-159` | `meanShortage`, `meanShortage_eq_callPriceMeasure`, `meanShortage_eq_setIntegral_sub`, `staQRej_eq_meanShortage`, `prop3_unguarded_counterexample` |
| Algorithm 1 | `tex/methods_algorithm.tex:96-113` | `alg1Step`, `alg1Iterate`, `alg1Iterate_eq` |
| Lemma 1 & Continuous-Time Critical Price | `tex/proof_prop4.tex:10-31` | `contCritPrice`, `contOptVal`, `contOptVal_eq_piecewiseLinear` |
| Proposition 4 | `tex/methods_algorithm.tex:118-132`, `tex/proof_prop4.tex:39-589` | `exists_contQRej_sub_staQRej_bound`, `exists_contCritPrice_sub_critPrice_bound`, `exists_contOptVal_sub_staOptVal_bound`, `tendsto_abs_contOptVal_sub_staOptVal`, `tendsto_abs_contCritPrice_sub_critPrice`, `proof_prop4_qRej_le_counterexample`, `proof_prop4_pcrit_le_counterexample` |
| Schweitzer Semi-MDP & Stationary MPI | `tex/methods_aggregation.tex:63-67`, `tex/supplementary.tex:236-316` | `schweitzerReward`, `schweitzerKernel`, `schweitzer_satisfiesACOE_iff`, `isUnichainMDP_stationaryThresholdKernel`, `stationaryBellmanOp`, `stationaryModPolicyIter`, `stationaryCritPrice`, `stationaryFeatureVec` |
| Order-Statistic Feature Vector & MC Estimator | `tex/methods_aggregation.tex:68-74`, `tex/supplementary.tex:317-337` | `freeThresholdTime`, `orderStatFeatureVec`, `mcOrderStatEstimate`, `tendsto_mcOrderStatEstimate_infinitePi_ae`, `tendsto_mcOrderStatEstimate_ae` |
| Proposition 5 | `tex/methods_aggregation.tex:36-43`, `tex/supplementary.tex:162-187` | `prop5_q_close_of_qRej_and_critPrice`, `prop5_full_buffer_counterexample` |
| Abel–Hershkowitz–Littman Bound | `tex/methods_aggregation.tex:4-31` | `ProbabilityTheory.fhOptValue_sub_liftedGreedy_const_le`, `absFhOptValue_sub_liftedGreedy_le`, `staOptVal_sub_liftedAbstractGreedy_le` |
| Abstract STA-HMDP, Proposition 6, Algorithm 2 | `tex/methods_aggregation.tex:76-106`, `tex/supplementary.tex:189-231, 340-400` | `absCanAccept`, `absDeparturePMF`, `absStaQRej`, `absStaCritPrice`, `absStaThresholdPolicy`, `prop6_absThreshold_optimal`, `prop6_unguarded_counterexample`, `alg2Iterate_eq` |

## Formalization Notes

All items below concern compiled text in `arXiv:2203.08019v1`. Each discrepancy is formally demonstrated under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on instances satisfying the paper's standing assumptions, alongside the sharp repaired statements proved in `Papers/arxiv_2203_08019/`.

### 1. Omitted Full-Buffer Capacity Guard in Propositions 1–3, Lemma 1, Proposition 6, and Algorithms 1–2

- **Source locations**: `tex/methods_algorithm.tex:25-33` (Proposition 1), `tex/methods_algorithm.tex:52-59` (Proposition 2), `tex/methods_algorithm.tex:72-82` (Proposition 3), `tex/proof_prop4.tex:10-22` (Lemma 1), `tex/methods_aggregation.tex:88-95` (Proposition 6), `tex/supplementary.tex:189-231, 349` (Abstract STA-HMDP value recursion).
- **Discrepancy**: Earlier in `tex/methods_formulation.tex:37`, the paper states that the acceptance action `\mathtt{acc}` is admissible only when `\mathbf{x}[k^+] \neq \bot` and `\sum_{k \in K} n_k < N_{serv}`. However, the displayed statements and algorithms in `tex/methods_algorithm.tex`, `tex/proof_prop4.tex`, `tex/methods_aggregation.tex`, and `tex/supplementary.tex` omit this capacity guard.
  - At a full server state (`totalBusy n = Nserv`), `acceptAllocation n k = n`, so `p^*_{cr}(\mathbf{n}, k, t) = 0`. Thus for any `p ≥ 0` and `t < t_H`, the unguarded formula in Proposition 1 adds `\Pr(\mathtt{fin}(k) \mid t) \cdot p > 0` instead of returning `Q_{\pi^*}(\mathbf{n}, \mathtt{rej}, t)`, Proposition 2 returns the infeasible action `\mathtt{acc}`, and Proposition 3 adds a nonzero mean-shortage bonus at full-buffer states `n'`. The same omission occurs in continuous time (Lemma 1) and in the abstract model when no representative in `\psi^{-1}(n_A)` has a free server (`absCanAccept`).
  - Additionally, `tex/supplementary.tex:349` (the abstract $Q$-value recursion in the supplementary material) writes `\widehat{p}^*_{cr}(\widehat{\mathbf{x}}'[\mathbf{n}], \widehat{\mathbf{x}}'[k^+], t_{i+1})` instead of `\widehat{p}^*_{cr}(\widehat{\mathbf{x}}'[n_A], \widehat{\mathbf{x}}'[k^+], t_{i+1})`.
- **Counterexamples & Repairs**:
  - `Papers.arxiv_2203_08019.prop1_pwl_vf_unguarded_counterexample` (`SolutionAlgorithm.lean`), repaired in `Papers.arxiv_2203_08019.staOptVal_eq_piecewiseLinear`.
  - `Papers.arxiv_2203_08019.prop2_thr_pol_unguarded_counterexample` (`SolutionAlgorithm.lean`), repaired in `Papers.arxiv_2203_08019.staThresholdPolicy` and `Papers.arxiv_2203_08019.staPolicyVal_staThresholdPolicy_eq_staOptVal`.
  - `Papers.arxiv_2203_08019.prop3_unguarded_counterexample` (`SolutionAlgorithm.lean`), repaired in `Papers.arxiv_2203_08019.staQRej_eq_meanShortage`, `Papers.arxiv_2203_08019.staQRej_eq_meanShortage_finProbOpt`, and `Papers.arxiv_2203_08019.alg1Iterate_eq`.
  - Lemma 1 repaired in `Papers.arxiv_2203_08019.contOptVal` and `Papers.arxiv_2203_08019.contOptVal_eq_piecewiseLinear` (`ContinuousModel.lean`).
  - `Papers.arxiv_2203_08019.prop6_unguarded_counterexample` (`StateAbstraction.lean`), repaired in `Papers.arxiv_2203_08019.prop6_absThreshold_optimal`, `Papers.arxiv_2203_08019.absStaQRej_eq_meanShortage`, and `Papers.arxiv_2203_08019.alg2Iterate_eq`.

### 2. Omitted Availability Compatibility Condition in Proposition 5

- **Source locations**: `tex/methods_aggregation.tex:36-43`, `tex/supplementary.tex:162-187` (Proposition 5).
- **Discrepancy**: Proposition 5 assumes `\mathbf{x}_1[k^+] = \mathbf{x}_2[k^+]`, `\mathbf{x}_1[p] = \mathbf{x}_2[p]`, `|Q_{\pi^*}(\mathbf{x}_1[\mathbf{n}], \mathtt{rej}, t) - Q_{\pi^*}(\mathbf{x}_2[\mathbf{n}], \mathtt{rej}, t)| ≤ \varepsilon / 2`, and `\forall k^+, |p^*_{cr}(\mathbf{x}_1[\mathbf{n}], k^+, t) - p^*_{cr}(\mathbf{x}_2[\mathbf{n}], k^+, t)| ≤ \varepsilon / 2`, and concludes `|Q_{\pi^*}(\mathbf{x}_1, a, t) - Q_{\pi^*}(\mathbf{x}_2, a, t)| ≤ \varepsilon` for all `a ∈ A`. When one state is at full server capacity (`totalBusy n₁ = Nserv`) and the other has a free server (`totalBusy n₂ < Nserv`), the proof substitutes Eq. (47) (`staQAcc_eq_critPrice_form`) at both states; however, `Q_{\pi^*}(\mathbf{x}_1, \mathtt{acc}, t)` has no immediate acceptance reward and equals `Q_{\pi^*}(\mathbf{x}_1[\mathbf{n}], \mathtt{rej}, t)`, whereas `Q_{\pi^*}(\mathbf{x}_2, \mathtt{acc}, t)` adds `\mathbf{x}_2[p] \cdot \Pr(\mathtt{fin}(k^+) \mid t)`, making the difference unbounded in `p` even when `staQRej` and `critPrice` agree identically.
- **Counterexample & Repair**:
  - `Papers.arxiv_2203_08019.prop5_full_buffer_counterexample` (`StateAbstraction.lean`: `Nserv = 1`, `n₁ = 1`, `n₂ = 0`, `H = 1`, `i = 0`, `tH = 1`, `p = 10`, `\varepsilon = 1`).
  - Repaired in `Papers.arxiv_2203_08019.prop5_q_close_of_qRej_and_critPrice` (`StateAbstraction.lean`) by adding the matching-availability hypothesis `ServerAllocation.totalBusy n₁ < Nserv ↔ ServerAllocation.totalBusy n₂ < Nserv`.

### 3. False Dominance Inequalities in the Proof of Proposition 4

- **Source locations**: `tex/proof_prop4.tex:56` and `tex/proof_prop4.tex:436`.
- **Discrepancy**: In the proof of Proposition 4, `tex/proof_prop4.tex:56` asserts `\overline{Q}_{\pi^*}(\mathbf{n}, \mathtt{rej}, t) \ge Q_{\pi^*}(\mathbf{n}, \mathtt{rej}, t)` unconditionally, and `tex/proof_prop4.tex:436` asserts `p^*_{cr}(\mathbf{n}, k, t_{i+1}) \le \overline{p}^*_{cr}(\mathbf{n}, k, t_{i+1})`. Because the STA-HMDP freezes arrival rates `\Lambda_k(t_i)` at the left endpoint of `[t_i, t_{i+1}]`, whenever `\Lambda_k` is decreasing on `[t_i, t_{i+1}]` the discrete formulation can assign strictly greater arrival probability than the continuous-time inhomogeneous Poisson integral `\int_{t_i}^{t_{i+1}} \Lambda_k(\tau)\,\mathrm{d}\tau`, causing both `Q_{\pi^*} > \overline{Q}_{\pi^*}` and `p^*_{cr} > \overline{p}^*_{cr}` under all Problem 1 hypotheses.
- **Counterexamples & Unconditional Proof**:
  - `Papers.arxiv_2203_08019.proof_prop4_qRej_le_counterexample` (`ContinuousApproximation.lean`: `Nserv = 1`, `tH = 1`, `H = 3`, `i = 1`, `\Lambda(t) = \frac{1}{2}\max(1/2 - t, 0)`).
  - `Papers.arxiv_2203_08019.proof_prop4_pcrit_le_counterexample` (`ContinuousApproximation.lean`, same Problem 1 instance).
  - Proposition 4 itself remains true and is proved directly without either inequality via the Duhamel departure-semigroup identity (`contQRej_duhamel`) and discrete Grönwall error recursion in `Papers.arxiv_2203_08019.exists_contQRej_sub_staQRej_bound`, `Papers.arxiv_2203_08019.exists_contCritPrice_sub_critPrice_bound`, `Papers.arxiv_2203_08019.exists_contOptVal_sub_staOptVal_bound`, `Papers.arxiv_2203_08019.tendsto_abs_contOptVal_sub_staOptVal`, and `Papers.arxiv_2203_08019.tendsto_abs_contCritPrice_sub_critPrice`.

### 4. Minor Indexing and Transition Notes in the Stationary Semi-MDP Appendix

- **Source locations**: `tex/supplementary.tex:267` (Schweitzer transformation), `tex/supplementary.tex:284-290` (stationary Semi-MDP transition kernel), and `tex/supplementary.tex:313` (stationary feature vector).
- **Discrepancy**:
  - `tex/supplementary.tex:284-290` (the stationary Semi-MDP transition kernel) omits the `acceptAllocation` (`\mathbf{x}^{\mathtt{acc}}`) occupancy increment in the arrival branch when `a = \mathtt{acc}` and omits the `0 < \mathbf{x}[n_k]` guard in the departure branch; both are included in `Papers.arxiv_2203_08019.stationaryQueueGenerator` and `Papers.arxiv_2203_08019.stationaryThresholdKernel` (`StationarySemiMDP.lean`).
  - `tex/supplementary.tex:267` (the Schweitzer transformation step) requires strict `\eta < y(\mathbf{x}, a)`, whereas `0 < \eta \le y(\mathbf{x}, a)` suffices (`Papers.arxiv_2203_08019.isMDPTransitionKernel_schweitzerKernel`).
  - `tex/supplementary.tex:313` prints `k_2` for the last coordinate of `v_{\mathbf{n}}^{ss}` where `k_{|K|}` is intended (`Papers.arxiv_2203_08019.stationaryFeatureVec`).
