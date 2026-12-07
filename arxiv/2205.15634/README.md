# A Kermack–McKendrick Model with Age of Infection Starting from Single or Multiple Cohorts

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record two statement discrepancies encountered while formalizing
*A Kermack-McKendrick model with age of infection starting from a single or multiple cohorts of
infected patients* by Jacques Demongeot, Quentin Griette, Yvon Maday, and Pierre Magal
(`arXiv:2205.15634v2`, `DGMM-Juin-02-2022.tex`). For each item we
record the compiled source location, the mathematical discrepancy under the paper's standing
assumptions, the compiling counterexample on canonical real-analytic carriers, and the repaired
theorems proved under standard Lean axioms inside `namespace Papers.arxiv_2205_15634`.

---

### 1. Global Half-Line Uniform Convergence in Lemma 4.1 at $\nu = 0$

* **Source location**: `arXiv:2205.15634v2`, Section 4.2, Lemma 4.1 (`DGMM-Juin-02-2022.tex`, lines
  614–661), under the standing parameter domain of Section 2 (equation (2.2), line 411:
  $S_0 \ge 0$, $\nu \ge 0$) and Assumption 2.1 (lines 424–430).
* **Note**: Lemma 4.1 states that if Assumption 2.1 holds and $a \mapsto \beta(a)$
  is continuous on $[0, \infty)$, then
  $$f_\kappa(t) = I_0 e^{-\nu(t - t_0)} \int_0^{+\infty} \beta(a + (t - t_0)) \kappa e^{-\kappa a}\,da$$
  converges to $I_0 e^{-\nu(t - t_0)} \beta(t - t_0)$ uniformly in $t \ge t_0$:
  $$\lim_{\kappa \to +\infty} \sup_{t \ge t_0} \bigl\lvert f_\kappa(t) - I_0 e^{-\nu(t - t_0)} \beta(t - t_0)\bigr\rvert = 0.$$
  In the proof (line 634), a threshold $t_1 > t_0$ is chosen so that
  $I_0 e^{-\nu(t - t_0)} \sup_{a \ge 0} \beta(a) \le \varepsilon / 4$ for all $t \ge t_1$. That
  tail decay step holds when $\nu > 0$, whereas at the boundary value $\nu = 0$ permitted by
  Section 2 (line 411) the factor $e^{-\nu(t - t_0)} = 1$ does not decay as $t \to +\infty$. When
  $\nu = 0$ and $I_0 \ne 0$, a continuous $[0, 1]$-valued profile $\beta$ whose oscillations become
  steeper as $a \to +\infty$ need not satisfy uniform convergence on $[t_0, \infty)$.
* **Counterexample under all standing assumptions** (`Papers/arxiv_2205_15634/CohortLimit.lean`):
  `Papers.arxiv_2205_15634.narrowingTentInfectiousness` is globally continuous on $\mathbb{R}$,
  takes values in $[0, 1]$
  (`Papers.arxiv_2205_15634.isAdmissibleInfectiousness_narrowingTentInfectiousness`), vanishes at
  every integer $n \in \mathbb{N}$, and equals $1$ on $[n + 1/(n + 2), n + 1/2]$. At $\nu = 0$,
  evaluating at $t = t_0 + \lceil \kappa \rceil$ yields
  $\lvert f_\kappa(t) - I_0 \beta(t - t_0)\rvert \ge \lvert I_0\rvert (e^{-1} - e^{-2}) > 0$ for all
  $\kappa \ge 4$:
  - `Papers.arxiv_2205_15634.not_tendstoUniformlyOn_expCohortLoad_Ici_zero_nu`
  - `Papers.arxiv_2205_15634.not_tendsto_sSup_expCohortLoad_sub_zero_nu`
  - `Papers.arxiv_2205_15634.counterexample_lemma4_1_zero_nu` (instantiating $t_0 = 0$,
    $S_0 = 1 > 0$, $I_0 = 1 > 0$, $\nu = 0 \ge 0$, and constant admissible transmission
    $\tau \equiv 1$).
* **Amended statements** (`Papers/arxiv_2205_15634/CohortLimit.lean` and
  `Papers/arxiv_2205_15634/CohortVolterra.lean`):
  - **Compact intervals (all $\nu \in \mathbb{R}$, sufficient for Theorem 4.2 for all $\nu \ge 0$)**:
    `Papers.arxiv_2205_15634.tendstoUniformlyOn_expCohortLoad_Icc` proves uniform convergence of
    $f_\kappa$ on every compact interval $[t_0, T]$ without assuming $\nu > 0$, from which Theorem
    4.2 (`Papers.arxiv_2205_15634.tendstoUniformlyOn_singleCohort_of_expCohort`) follows under the
    exact standing assumptions $S_0 \ge 0$, $I_0 \ge 0$, and $\nu \ge 0$.
  - **Global half-line $[t_0, \infty)$ under $\nu > 0$**:
    `Papers.arxiv_2205_15634.tendstoUniformlyOn_expCohortLoad_Ici` and
    `Papers.arxiv_2205_15634.tendsto_sSup_expCohortLoad_sub` establish global uniform convergence
    on $[t_0, \infty)$ when $\nu > 0$.
  - **Global half-line $[t_0, \infty)$ under uniform continuity of $\beta$ ($\nu \ge 0$)**:
    `Papers.arxiv_2205_15634.tendstoUniformlyOn_expCohortLoad_Ici_of_uniformContinuousOn`
    establishes global uniform convergence on $[t_0, \infty)$ for all $\nu \ge 0$ when $\beta$ is
    uniformly continuous on $[0, \infty)$.

---

### 2. Delayed Exponential-Decay Inversion Formula in Subsection 5.1.2

* **Source location**: `arXiv:2205.15634v2`, Section 5, Subsection 5.1.2 (*Exponential decay with
  latency*, `DGMM-Juin-02-2022.tex`, lines 873–926), relative to the inverse Volterra equation
  (5.2) (line 851).
* **Note**: For $t_1 > t_0$, $a_1 = t_1 - t_0 > 0$, and delayed incidence flow
  $$N(t) = \begin{cases} I_0 \chi_1 e^{-\chi_2(t - t_0)}, & t \ge t_1, \\ 0, & t_0 \le t < t_1, \end{cases}$$
  equation (5.2) requires
  $$R_0(a) = \frac{N(a + t_0)}{I_0} - \frac{1}{I_0} \int_0^a R_0(\sigma) N(a - \sigma + t_0)\,d\sigma, \qquad a \ge 0.$$
  Because $N(a - \sigma + t_0) = 0$ whenever $a - \sigma + t_0 < t_1$ (that is, $\sigma > a - a_1$),
  and $R_0(\sigma) = 0$ on $[0, a_1)$, the convolution integral vanishes on $[a_1, 2 a_1)$ and runs
  over $[a_1, a - a_1]$ for $a \ge 2 a_1$. On line 889, the upper limit of integration is written
  as $a$ rather than $\max(a_1, a - a_1)$, turning the delay Volterra equation into an ordinary
  Volterra equation on $[a_1, \infty)$ and yielding the displayed formula (5.4) (lines 915–925)
  $$R_0(a) = \begin{cases} 0, & 0 \le a \le a_1, \\ \chi_1 e^{\chi_1 a_1} e^{-(\chi_1 + \chi_2) a}, & a > a_1. \end{cases}$$
  On the first active latency window $[a_1, 2 a_1)$, every solution of (5.2) must equal
  $\chi_1 e^{-\chi_2 a}$, which differs from $\chi_1 e^{\chi_1 a_1} e^{-(\chi_1 + \chi_2) a}$ at
  every $a \in (a_1, 2 a_1)$ whenever $I_0 \ne 0$ and $\chi_1 \ne 0$.
* **Counterexample under positive parameters** (`Papers/arxiv_2205_15634/InverseReproduction.lean`):
  - `Papers.arxiv_2205_15634.eq_exp_on_Ico_of_isInverseReproductionSolution_delayed` shows that
    every solution of (5.2) for `delayedExpDecayFlow` equals $\chi_1 e^{-\chi_2 a}$ on
    $[a_1, 2 a_1)$.
  - `Papers.arxiv_2205_15634.not_isInverseReproductionSolution_paperClaimedDelayedReproduction`
    proves that `paperClaimedDelayedReproduction` fails (5.2) for all $t_0 < t_1$, $I_0 \ne 0$,
    $\chi_1 \ne 0$, and $\chi_2 \in \mathbb{R}$.
  - `Papers.arxiv_2205_15634.counterexample_paperClaimedDelayedReproduction_unit` instantiates
    strictly positive parameters $t_0 = 0$, $t_1 = 1$, $I_0 = 1$, $\chi_1 = 1$, $\chi_2 = 1$.
* **Repaired closed-form solution and uniqueness** (`Papers/arxiv_2205_15634/InverseReproduction.lean`):
  - `Papers.arxiv_2205_15634.delayedExpReproduction` defines the method-of-steps finite sum
    $$R_0(a) = \begin{cases} 0, & a < a_1, \\ \displaystyle e^{-\chi_2 a} \sum_{m = 0}^{\lfloor a / a_1 \rfloor - 1} \frac{(-\chi_1)^m \chi_1}{m!} (a - (m + 1) a_1)^m, & a \ge a_1, \end{cases}$$
    which is continuous on $[a_1, \infty)$
    (`Papers.arxiv_2205_15634.continuousOn_delayedExpReproduction_Ici`), equals
    $\chi_1 e^{-\chi_2 a}$ on $[a_1, 2 a_1)$
    (`Papers.arxiv_2205_15634.delayedExpReproduction_of_mem_Ico_two`), and equals
    $e^{-\chi_2 a} (\chi_1 - \chi_1^2 (a - 2 a_1))$ on $[2 a_1, 3 a_1)$
    (`Papers.arxiv_2205_15634.delayedExpReproduction_of_mem_Ico_three`).
  - `Papers.arxiv_2205_15634.isInverseReproductionSolution_delayedExpReproduction` and
    `Papers.arxiv_2205_15634.eq_delayedExpReproduction_of_isInverseReproductionSolution` prove
    that `delayedExpReproduction` is the unique solution of (5.2) on $[0, \infty)$ for every
    $t_0 < t_1$, $I_0 \ne 0$, and $\chi_1, \chi_2 \in \mathbb{R}$.

## Source & Attribution

- **Title**: *A Kermack-McKendrick model with age of infection starting from a single or multiple cohorts of infected patients*
- **Author(s)**: Jacques Demongeot, Quentin Griette, Yvon Maday, Pierre Magal
- **Copyright**: Copyright © 2022–2023 Jacques Demongeot, Quentin Griette, Yvon Maday, Pierre Magal (2022 arXiv preprint; 2023 published version; retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.15634 (`arXiv:2205.15634`, formalized version `arXiv:2205.15634v2` in `DGMM-Juin-02-2022.tex`, June 2022); DOI: https://doi.org/10.1098/rspa.2022.0381; Proceedings of the Royal Society A (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope and Foundations

Every declaration in `Papers.arxiv_2205_15634` (`Papers/arxiv_2205_15634.lean`) is proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), using zero external axioms and
zero unproven conjecture hypotheses.

* **Formalized mathematical theory**:
  - **Continuous-time renewal, generation series, and Euler–Lotka non-identifiability (Sections 1
    and 4.3)**: forward single-cohort renewal equation `(1.1)`/`(4.5)`/`(4.6)`, inverse Volterra
    equation `(1.2)`/`(5.2)`, iterated half-line convolution Neumann series, $n$-th generation
    outbreak total $\int_0^\infty R_0^{*(n)}(t)\,dt = R_0^n$ (Proposition 4.4), subcritical total
    outbreak size $I_0 R_0 / (1 - R_0)$, finite-horizon tail equation `(1.4)`, and normalized
    Euler–Lotka kernels `(1.5)` demonstrating non-identifiability of $R_0(a)$ and $R_0$ when
    initial cohort data are omitted.
  - **Age-structured PDE, nonlinear Volterra well-posedness, and cumulative reported cases
    (Sections 2 and 3)**: characteristic formulation of the age-structured Kermack–McKendrick
    system `(2.1)`–`(2.2)` under Assumption 2.1, reduction to the nonlinear Volterra equation
    `(2.6)`–`(2.9)`, exponential representation and positivity of $S(t)$, global Picard existence,
    Grönwall uniqueness and load-perturbation stability, total-infected balance ODE, and recovery
    of $I_0$ `(3.3)` and $N(t)$ `(3.4)` from cumulative reported cases $\mathrm{CR}(t)$.
  - **Single- and multi-cohort Dirac limits (Section 4.1–4.2)**: early-stage constant-$(\tau, S_0)$
    equation `(4.1)`, exponential-density approximation $I_0 \kappa e^{-\kappa a}$ of a Dirac mass
    at $a = 0$ (mass, mean $1/\kappa$, standard deviation $1/\kappa$, interval integrals, and weak
    convergence to `MeasureTheory.Measure.dirac 0`), Lemma 4.1 uniform convergence repairs and
    $\nu = 0$ counterexample, single-cohort Volterra convergence on compact intervals (Theorem
    4.2), population totals (Remark 4.3), and multi-cohort nonlinear Volterra well-posedness for
    finite combinations of Dirac measures $\sum_{j=1}^n I_0^j \delta_{a_j}$.
  - **Nonlinear inverse reproduction kernel and explicit decay solutions (Section 5)**: nonlinear
    inverse Volterra equation `(5.1)`, global existence and uniqueness of continuous $\Gamma$,
    exact round-trip identifiability of $\Gamma$ and $\beta$, finite-horizon tail relation, pure
    exponential-decay solution $\chi_1 e^{-(\chi_1 + \chi_2) a}$ `(5.3)` (Subsection 5.1.1), and
    method-of-steps closed-form solution for delayed exponential decay (Subsection 5.1.2, repairing
    `(5.4)`).
  - **Discrete day-by-day model and cohort-underestimation negativity (Sections 1, 6, 7, and 9)**:
    discrete susceptible balance `(6.1)`, multi-cohort and single-cohort nonlinear day-by-day
    Volterra equations `(6.2)`–`(6.3)`, linear equations `(1.6)`/`(6.4)` and `(1.7)`/`(6.5)`,
    explicit early-day unrolling, unique recursive reconstruction of $R_0(a)$, and day-2 negativity
    when the initial cohort size $I_0$ is underestimated.
  - **Benchmark infectiousness profiles, reconstruction invariance, and Euler–Volterra scheme
    (Sections 7, 8, and Appendices A–B)**: shifted-gamma `(7.1)` and biphasic `(7.2)` profiles with
    calibrated transmission rates for $S_0 = 10^7$, $\nu = 1/9$, $R_0 = 1.1$; forward-reconstruction
    invariance with respect to assumed $I_0$; expected secondary cases under exponentially
    distributed infectious duration; end-to-end single-cohort benchmark instantiations; and global
    solvability plus $O(\Delta t)$ uniform convergence on $[t_0, T]$ of the delayed-step
    Euler–Volterra scheme `(A.1)`–`(A.2)`.
* **Numerical and empirical illustrations**:
  - Empirical plots for the 2003 Singapore SARS-CoV-1 cluster in Section 8 and finite-population
    Monte Carlo trajectories of the Individual-Based Model in Section 7 and Appendix B are
    numerical/empirical illustrations rather than formal theorems; their underlying deterministic
    models, calibration identities, cohort-size reconstruction invariance, Euler–Volterra scheme,
    and first-generation exponential-duration expectation identity are formalized.

## Module Mapping

All declarations reside in `namespace Papers.arxiv_2205_15634`.

| Module | Paper sections | Key declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2205_15634/AgeStructuredPDE.lean` | Section 2 (`(2.1)`–`(2.7)`, Assumption 2.1) | `IsAdmissibleTransmission`, `IsAdmissibleInfectiousness`, `reproductionKernel`, `characteristicDensity`, `IsCharacteristicPDESolution`, `IsVolterraEpidemicSolution` |
| `Papers/arxiv_2205_15634/VolterraWellPosedness.lean` | Sections 2–3 (`(2.6)`–`(2.9)`, `(3.1)`–`(3.4)`) | `IsVolterraEpidemicSolution.susceptible_eq_exp`, `IsVolterraEpidemicSolution.abs_sub_le_of_load_sub_le`, `exists_isVolterraEpidemicSolution`, `initialInfected_eq_reportedRate_div`, `flow_eq_reportedRate_add_deriv_div_of_hasDerivAt` |
| `Papers/arxiv_2205_15634/RenewalAndIdentifiability.lean` | Sections 1, 4.3, 5.1, 7.1 (`(1.1)`–`(1.2)`, `(4.4)`–`(4.6)`, Prop. 4.4) | `dailyReproduction`, `basicReproductionNumber`, `IsLinearRenewalSolution`, `IsInverseReproductionSolution`, `generationNeumannFlow`, `integral_halfLineConvIter_eq_basicReproductionNumber_pow` |
| `Papers/arxiv_2205_15634/EulerLotkaTail.lean` | Section 1 (`(1.3)`–`(1.5)`) | `renewal_tail_eq_of_support_le`, `exp_satisfies_tail_renewal_iff_lotka`, `normalizedLotkaKernel`, `exists_distinct_lotka_kernels_same_exponential_tail` |
| `Papers/arxiv_2205_15634/CohortLimit.lean` | Section 4.1–4.2 (`(4.1)`, Lemma 4.1) | `IsEarlyStageVolterraSolution`, `expCohortDensity`, `tendsto_integral_expCohortDensity_dirac`, `expCohortLoad`, `tendstoUniformlyOn_expCohortLoad_Icc`, `tendstoUniformlyOn_expCohortLoad_Ici`, `counterexample_lemma4_1_zero_nu` |
| `Papers/arxiv_2205_15634/CohortVolterra.lean` | Section 4.2 (`(4.3)`, Thm. 4.2, Rem. 4.3, multi-cohort) | `IsSingleCohortVolterraSolution`, `tendstoUniformlyOn_singleCohort_of_expCohort`, `singleCohortTotalInfected`, `singleCohortTotalContagious`, `multiCohortMeasure`, `exists_isMultiCohortVolterraSolution` |
| `Papers/arxiv_2205_15634/InverseReproduction.lean` | Section 5 (`(5.1)`–`(5.4)`, Subsections 5.1.1–5.1.2) | `IsNonlinearInverseKernelSolution`, `exists_continuousOn_nonlinearInverseKernelSolution`, `reproductionKernel_unique_of_singleCohortVolterra`, `expDecayReproduction`, `delayedExpReproduction`, `isInverseReproductionSolution_delayedExpReproduction` |
| `Papers/arxiv_2205_15634/DiscreteDayByDay.lean` | Sections 1, 6, 7, 9 (`(1.6)`–`(1.7)`, `(6.1)`–`(6.5)`) | `discreteSusceptible`, `IsDiscreteEpidemicSolution`, `discreteEpidemicFlow`, `IsDiscreteSingleCohortLinear`, `discreteReconstructedR0`, `existsUnique_isDiscreteReproductionSolution`, `IsDiscreteSingleCohortLinear.exists_reconstructedR0_two_neg` |
| `Papers/arxiv_2205_15634/InfectiousnessProfiles.lean` | Sections 7, 8, Appendix B (`(7.1)`–`(7.2)`, Fig. 42, IBM expectation) | `shiftedGammaInfectiousness`, `example1Infectiousness`, `biphasicInfectiousness`, `example2Infectiousness`, `generationNeumannFlow_eq_of_inverseReproduction`, `expected_secondary_cases_exp_duration`, `example1_singleCohort_pipeline`, `example2_singleCohort_pipeline` |
| `Papers/arxiv_2205_15634/EulerVolterraScheme.lean` | Appendix A (`(A.1)`–`(A.2)`) | `IsEulerVolterraApproximation`, `exists_isEulerVolterraApproximation`, `exists_eulerVolterra_error_bound`, `tendstoUniformlyOn_eulerVolterra` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2205_15634
```
