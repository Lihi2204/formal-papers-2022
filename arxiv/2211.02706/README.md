# Formalization of *Quasi-limiting estimates for periodic absorbed Markov chains* (`arXiv:2211.02706`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of:

- **Title**: *Quasi-limiting estimates for periodic absorbed Markov chains*
- **Authors**: Nicolas Champagnat, Denis Villemonais
- **Source**: `arXiv:2211.02706v1` (`note_periodic_2022_10_21.tex`)

All definitions, propositions, theorems, corollaries, and remarks in Sections 2–6 of the paper are
formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
built on canonical `Mathlib` (`ProbabilityTheory.Kernel`, `MeasureTheory.Measure`,
`MeasureTheory.tvDist`) and `TauCeti` (`TauCeti.Probability.markovChainLaw`,
`TauCeti.Probability.IsMarkovChain`) carriers.

Eight local mathematical discrepancies in the compiled source statements (in Theorems 3.1, 3.2,
5.1(iii), Remark 4, and Corollary 4.1(2)) are documented in [Formalization Notes](#formalization-notes), together
with concrete counterexample theorems and sharp repaired formulations proved under standard Lean
axioms. In Corollary 6.2 (`note_periodic_2022_10_21.tex:843`), the limit index printed as
`N \to 0` is formalized as `N \to +\infty` matching the proof (Eq. (6.4), line 919).

## Module Map

- [`Papers/arxiv-2211.02706.lean`](Papers/arxiv_2211_02706/): Top-level umbrella module exporting
  all declarations in `namespace Papers.arxiv_2211_02706`.
- [`Defs.lean`](Papers/arxiv_2211_02706/Defs.lean): Sub-Markov kernels and semigroups (`IsSubMarkovKernel`, `semigrpOp`,
  `measureAct`, `measureSemigrpPair`, `qStepOp`), canonical absorbed Markov chain on `Option E`
  (`extKernel`, `PathSpace`, `tauPartial`, `probX`, `probMeasure`), periodic state-space partitions
  (`IsPeriodicSubMarkov`, Eq. (2.1)), quasi-stationary distributions (`IsQSD`,
  `IsQSDOnA0`), and the aperiodic `Q`-estimate (`HasAperiodicQEstimate`, Eq. (2.4)).
- [`QuasiStationary.lean`](Papers/arxiv_2211_02706/QuasiStationary.lean): Section 2 — Proposition 2.1
  (`prop_one_to_one_QSD_forward`, `prop_one_to_one_QSD_converse`, `periodicQSD`) and
  Proposition 2.2 (`prop_non_uniqueness_QSD`, `convexCombQSD`).
- [`PeriodicSemigroup.lean`](Papers/arxiv_2211_02706/PeriodicSemigroup.lean): Section 2/3 — Lyapunov bound
  Eq. (2.5) (`HasAperiodicQEstimate.qStepOp_one_V_le`), eigenfunction/QSD
  properties of `η` and `ν`, non-emptiness of `\mathcal{B}_V`, and Theorem 3.1
  (`thm_eta_periodic_sharp`, `thm_eta_periodic_div_alpha`, `thm_eta_periodic`,
  `thm_eta_periodic_measure`).
- [`QuasiLimiting.lean`](Papers/arxiv_2211_02706/QuasiLimiting.lean): Section 3 — Lyapunov function `φ₂` and Remark 3
  (`rem_main_phi2`), Theorem 3.2 (`thm_QLD_periodic_large_n`, `thm_QLD_periodic`), and Remark 4
  (`periodicLimitMeasure`, `rem_QLD_characterization`).
- [`QuasiLimitingConvergence.lean`](Papers/arxiv_2211_02706/QuasiLimitingConvergence.lean): Section 3 — conditional law
  `condLaw`, total-variation convergence along periodic residue classes (`thm_QLD_tv_tendsto`), and
  the Remark 4 total-variation convergence characterization (`rem_QLD_tv_convergence_iff`).
- [`SpectralGap.lean`](Papers/arxiv_2211_02706/SpectralGap.lean): Section 4 — complexified semigroup `hatSemigrpOp`,
  space `\hat{\mathcal{B}}_V` (`memHatBV`), Corollary 4.1 Parts 1–3
  (`cor_periodic_spectral_gap_part1`, `cor_periodic_spectral_gap_part2`,
  `cor_periodic_spectral_gap_part2_of_real_nonneg`, `cor_periodic_spectral_gap_part3`), and the
  `Fin 2` counterexample for unrepaired Part 2 (`cor_periodic_spectral_gap_part2_counterexample`).
- [`QProcess.lean`](Papers/arxiv_2211_02706/QProcess.lean): Section 5 — Theorem 5.1 (i)–(iii): Doob `h`-transform kernel
  `qProcKernel` and semigroup (`thm_Q_process_semigroup`), penalization martingale limit
  (`thm_Q_process_penalization_tendsto`), exponential contraction
  (`thm_Q_process_exponential_contraction`, `thm_Q_process_unrescaled_factor_counterexample`),
  total variation convergence (`thm_Q_process_tv_tendsto`), and unique invariant probability
  measure (`thm_Q_process_unique_invariant`).
- [`QProcessLaw.lean`](Papers/arxiv_2211_02706/QProcessLaw.lean): Section 5 — martingale Radon–Nikodym identity
  Eq. (5.5) on `Filtration.piLE k` (`thm_Q_process_martingale_law`) and unified
  Theorem 5.1 (i) bridging `qProbX`, `IsMarkovChain`, `posEtaSet` support, and penalization
  convergence (`thm_Q_process_existence`).
- [`QuasiErgodicBasic.lean`](Papers/arxiv_2211_02706/QuasiErgodicBasic.lean): Section 6 — Remark 5 (`quasiErgodicPair`,
  `rem_QED_is_prob`, `isProbabilityMeasure_quasiErgodicMeasure`, `integral_quasiErgodicMeasure`),
  cyclic shift identity (`sum_etaStep_measureSemigrpPair_eq`), trajectory expectation bridge
  (`setIntegral_empiricalAvg_div_eq_condEmpiricalExpectation`), and Section 6 semigroup estimates.
- [`QuasiErgodic.lean`](Papers/arxiv_2211_02706/QuasiErgodic.lean): Section 6 — pointwise numerator bound
  (`pointwise_qed_numerator_bound`) and Theorem 6.1 (`thm_QED_periodic`).
- [`QuasiErgodicConvergence.lean`](Papers/arxiv_2211_02706/QuasiErgodicConvergence.lean): Section 6 — conditional `L^2`
  convergence (`condEmpiricalSqDiff`, `tendsto_condEmpiricalSqDiff_zero`) and Corollary 6.2
  (`cor_QED_periodic`).
- [`Counterexamples.lean`](Papers/arxiv_2211_02706/Counterexamples.lean): Joint non-vacuity witness on a `2`-periodic
  absorbed chain on `Fin 2` (`nonvacuity_hasAperiodicQEstimate_fin2`) and concrete counterexamples
  for the discrepancies in Theorem 3.1, Theorem 3.2 (including `n = 0`), Remark 4, and
  Theorem 5.1(iii) (invariant formula, `n = 0`, and the one-sided bound on `h`).

## Result Correspondence

| Paper Reference (`note_periodic_2022_10_21.tex`) | Lean 4 Declaration (`Papers.arxiv_2211_02706.*`) |
| --- | --- |
| Proposition 2.1 (L286–300) | `prop_one_to_one_QSD_forward`, `prop_one_to_one_QSD_converse` |
| Proposition 2.2 (L324–332) | `prop_non_uniqueness_QSD` |
| Eq. (2.5) (L353–355) | `HasAperiodicQEstimate.qStepOp_one_V_le` |
| Theorem 3.1 (L370–383) | `thm_eta_periodic_sharp`, `thm_eta_periodic_div_alpha`, `thm_eta_periodic` |
| Theorem 3.2 (L411–441) | `thm_QLD_periodic`, `thm_QLD_periodic_large_n`, `thm_QLD_tv_tendsto` |
| Remark 3 (L443–451) | `rem_main_phi2`, `thm_QLD_periodic` |
| Remark 4 (L559–601) | `rem_QLD_characterization`, `rem_QLD_tv_convergence_iff` |
| Corollary 4.1 (L618–634) | `cor_periodic_spectral_gap_part1`, `cor_periodic_spectral_gap_part2`, `cor_periodic_spectral_gap_part3` |
| Theorem 5.1 (i) (Eq. (5.5), L686–696) | `thm_Q_process_existence`, `thm_Q_process_martingale_law`, `thm_Q_process_penalization_tendsto`, `HasAperiodicQEstimate.isMarkovChain_qProbX` |
| Theorem 5.1 (ii) (Eq. (5.1), L697–707) | `thm_Q_process_semigroup` |
| Theorem 5.1 (iii) (Eqs. (5.2)–(5.4), L708–729) | `thm_Q_process_exponential_contraction`, `thm_Q_process_tv_tendsto`, `thm_Q_process_unique_invariant` |
| Theorem 6.1 (L808–822) | `thm_QED_periodic` |
| Remark 5 (L824–829) | `rem_QED_is_prob`, `isProbabilityMeasure_quasiErgodicMeasure` |
| Corollary 6.2 (L836–846) | `tendsto_condEmpiricalSqDiff_zero`, `cor_QED_periodic` |

## Source & Attribution

- **Title**: *Quasi-limiting estimates for periodic absorbed Markov chains*
- **Author(s)**: Nicolas Champagnat, Denis Villemonais
- **Copyright**: Copyright © 2022 Nicolas Champagnat, Denis Villemonais (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.02706 (`arXiv:2211.02706`); arXiv math.PR (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

All line references below refer to the compiled source file
`note_periodic_2022_10_21.tex` (`arXiv:2211.02706`). Each
discrepancy is minor and locally repairable; every downstream result in the paper holds under the
repaired statements and is formalized under standard Lean axioms.

### 1. Theorem 3.1 (Eq. (3.1), lines 376–382): missing `\alpha^{-1}` factor in the explicit constant `C'_Q`

- **Source statement**: Display Eq. (3.1) asserts the bound
  `C'_Q \alpha^n P_{t - k} V(x)` for all `n \ge 1` with the explicit constant
  `C'_Q = C_Q \theta_0^{-2t} (\|\eta/V\|_\infty \nu(V) + C_Q \alpha)^2`, whereas the proof
  (line 394) invokes Eq. (2.4) at step `n - 1`, yielding `C'_Q \alpha^{n - 1} P_{t - k} V(x)`.
- **Counterexample**: `Papers.arxiv_2211_02706.thm_eta_periodic_explicit_const_counterexample`
  constructs a `5`-state `2`-periodic Markov chain (`\theta_0 = 1`, `C_Q = 2`, `\alpha = 1/10`,
  `\|\eta/V\|_\infty = 1`, `\nu(V) = 1`) satisfying `HasAperiodicQEstimate` and a function
  `f \in \mathcal{B}_V` such that at `n = 1`, `j = 0`, `k = 1`, `x = 2 \in A_1`, the left-hand side
  equals `1` while `C'_Q \alpha^1 P_1 V(2) = 36 / 125 < 1`.
- **Repaired statements**: `Papers.arxiv_2211_02706.thm_eta_periodic_sharp` proves the sharp
  bound `C'_Q \alpha^{n - 1} P_{t - k} V(x)`; `Papers.arxiv_2211_02706.thm_eta_periodic_div_alpha`
  proves `(C'_Q / \alpha) \alpha^n P_{t - k} V(x)`; and `Papers.arxiv_2211_02706.thm_eta_periodic`
  proves the existential statement (`\exists C \ge 0` with `C \alpha^n P_{t - k} V(x)`) stated at
  line 372.

### 2. Theorem 3.2 (line 413): interval for `\bar{\alpha}` is `(\alpha, 1)`, not `(0, \alpha)`

- **Source statement**: Line 413 states `\bar{\alpha} \in (0, \alpha)`, whereas the proof
  (lines 454–457 and 556) selects `\theta_2 \in (0, \theta_0)` with
  `(\theta_0 / \theta_2)^t \alpha < 1` and sets `\bar{\alpha} = \alpha (\theta_0 / \theta_2)^t`,
  which satisfies `\bar{\alpha} \in (\alpha, 1)`.
- **Counterexample**: `Papers.arxiv_2211_02706.thm_QLD_periodic_alpha_bar_lt_alpha_counterexample`
  shows that on the `1`-periodic `2`-state Markov chain `P(x) = \frac{3}{4} \delta_x + \frac{1}{4} \delta_{1 - x}`
  (`\theta_0 = 1`, `C_Q = 1`, `\alpha = 1/2`), `HasAperiodicQEstimate` holds, yet no `C \ge 0`,
  `\bar{\alpha} \in (0, 1/2)`, and nonzero `\varphi_2 : E \to [0, 1]` can satisfy Eq. (3.2)
  for all probability measures `\mu`, `f \in \mathcal{B}_V`, and `n \ge 1`.
- **Repaired statement**: `Papers.arxiv_2211_02706.thm_QLD_periodic` proves Eq. (3.2)
  with `\bar{\alpha} \in (\alpha, 1)`.

### 3. Remark 4 (line 599): exponent sign `\theta_0^{-i}` vs. `\theta_0^i`

- **Source statement**: Line 599 concludes that the conditional distributions converge to a QSD if
  and only if `\theta_0^{-i} \mu|_{A_i} P_{t - i} \eta` is independent of `i \in \{0, \dots, t - 1\}`.
  Earlier in the same remark (lines 585 and 596), the calculation yields
  `\mu|_{A_i} P_{t - i} \eta = a \theta_0^{-i}`, which means `\theta_0^i \mu|_{A_i} P_{t - i} \eta`
  (equivalently `\mu|_{A_i}(\eta_{t - i}) = \theta_0^{-(t - i)} \mu|_{A_i} P_{t - i} \eta`) is
  independent of `i`.
- **Counterexample**: `Papers.arxiv_2211_02706.rem_QLD_sign_counterexample` shows on a
  `2`-periodic absorbed Markov chain on `Fin 2` with `\theta_0 = 1/2` that for
  `\mu = \frac{1}{2}(\delta_0 + \delta_1)`, the periodic limiting measures are independent of `j`,
  yet `\theta_0^{-0} \mu|_{A_0} P_2 \eta = 1/8 \neq 1/2 = \theta_0^{-1} \mu|_{A_1} P_1 \eta`.
- **Repaired statements**: `Papers.arxiv_2211_02706.rem_QLD_characterization` proves the algebraic
  equivalence using `\theta_0^i \mu|_{A_i} P_{t - i} \eta` and `\mu|_{A_i}(\eta_{t - i})`, and
  `Papers.arxiv_2211_02706.rem_QLD_tv_convergence_iff` proves the full total-variation
  convergence equivalence for the conditional distributions `condLaw P m \mu` to a QSD.

### 4. Corollary 4.1, Part 2 (Eq. (4.1), lines 624–630): `t`-th roots of `\theta_0^t` in the periodic peripheral spectrum

- **Source statement**: Part 2 asserts that any eigenfunction `h \in \hat{\mathcal{B}}_V` of
  `\hat{P}_1` with eigenvalue `\theta \in \mathbb{C}`, `h(\partial) = 0`, and `\nu P_i h \neq 0`
  for some `i` must satisfy `\theta = \theta_0` and
  `h|_E = \nu(h) \sum_{i = 0}^{t - 1} \theta_0^{-i} P_i \eta`. For `t \ge 2`, every `t`-th root of
  `\theta_0^t` (`\theta^t = \theta_0^t`, `|\theta| = \theta_0`) occurs in the spectrum with
  eigenfunction `h|_E = \nu(h) \sum_{i = 0}^{t - 1} \theta^{-i} P_i \eta`.
- **Counterexample**: `Papers.arxiv_2211_02706.cor_periodic_spectral_gap_part2_counterexample`
  shows on the deterministic `2`-cycle on `Fin 2` (`t = 2`, `\theta_0 = 1`) that the alternating
  function `h(\partial) = 0`, `h(0) = 1`, `h(1) = -1` belongs to `\hat{\mathcal{B}}_V`, has
  `\nu P_0(h|_E) = 1 \neq 0`, and satisfies `\hat{P}_1 h = (-1) h` with `\theta = -1 \neq 1 = \theta_0`.
- **Repaired statements**: `Papers.arxiv_2211_02706.cor_periodic_spectral_gap_part2` proves
  `\theta^t = \theta_0^t`, `|\theta| = \theta_0`, `\nu(h|_E) \neq 0`, and
  `h|_E = \nu(h|_E) \sum_{i = 0}^{t - 1} \theta^{-i} P_i \eta`;
  `Papers.arxiv_2211_02706.cor_periodic_spectral_gap_part2_of_real_nonneg` recovers the literal
  `\theta = \theta_0` formula when `\theta \in [0, +\infty)`.

### 5. Theorem 5.1 (iii) (Eq. (5.2), lines 708–713 & 794–797): missing `\theta_0^{-i}` rescaling in the invariant distribution of the `Q`-process

- **Source statement**: Display Eq. (5.2) writes the unique invariant probability
  measure of the `Q`-process as
  `\frac{1 - \theta_0}{1 - \theta_0^t} \sum_{i = 0}^{t - 1} \nu P_i(\cdot \, \eta_{t - i})`.
  Because `\nu P_i(\cdot \, \eta_{t - i})` has total mass `\theta_0^i` and is mapped by
  `\widetilde{P}_1` to `\theta_0^{-1} \nu P_{i + 1}(\cdot \, \eta_{t - i - 1})`, the unrescaled sum
  fails to be invariant whenever `t \ge 2` and `0 < \theta_0 < 1` (and the prefactor
  `(1 - \theta_0) / (1 - \theta_0^t)` is indeterminate at `\theta_0 = 1`).
- **Counterexample**: `Papers.arxiv_2211_02706.thm_Q_process_inv_formula_counterexample` shows on
  the `2`-periodic absorbed chain on `Fin 2` (`t = 2`, `\theta_0 = 1/2`) that Eq. (5.2)
  evaluates to `\frac{2}{3} \delta_0 + \frac{1}{3} \delta_1`, which is not invariant under
  `\widetilde{P}_1` (its image assigns mass `1/3` to `{0}`).
- **Repaired statement**: `Papers.arxiv_2211_02706.thm_Q_process_unique_invariant` proves that
  the rescaled uniform average
  `\nu_{\mathrm{QE}} = \frac{1}{t} \sum_{i = 0}^{t - 1} \theta_0^{-i} \nu P_i(\cdot \, \eta_{t - i})
  = \frac{\theta_0^{-t}}{t} \sum_{i = 0}^{t - 1} \nu P_i(\cdot \, P_{t - i} \eta)`
  (`quasiErgodicMeasure`) is the unique invariant probability measure of the `Q`-process on `E'` for
  all `\theta_0 \in (0, 1]`.

### 6. Theorem 5.1 (iii) (Eqs. (5.3) & (5.4), lines 718–729): normalization factor `\theta_0^{t - i}` vs. `\theta_0^{-(i + j)}`

- **Source statement**: Displays Eq. (5.3) and Eq. (5.4) write the
  limiting term as `\sum_{i = 0}^{t - 1} \theta_0^{t - i} \mu'(A_i) \nu P_{i + j}(h \eta_{2t - i - j})`.
  Since `\nu P_{i + j}(\eta_{2t - i - j}) = \theta_0^{i + j}`, the probability-measure normalization
  factor is `\theta_0^{-(i + j)}` (not `\theta_0^{t - i}`).
- **Counterexample**: `Papers.arxiv_2211_02706.thm_Q_process_unrescaled_factor_counterexample`
  proves that whenever `0 < \theta_0 < 1`, for every probability measure `\mu'` concentrated on `E'`
  and `h \equiv 1`, `\mu' \widetilde{P}_{nt + j} 1 = 1` whereas the unrescaled sum in
  Eq. (5.3) equals `\theta_0^{t + j} \neq 1`.
- **Repaired statements**: `Papers.arxiv_2211_02706.thm_Q_process_exponential_contraction` and
  `Papers.arxiv_2211_02706.thm_Q_process_tv_tendsto` prove the exponential contraction and total
  variation convergence with the normalized weights `\theta_0^{-(i + j)}` (and
  `thm_Q_process_exponential_contraction_of_theta0_eq_one` recovers the literal formula at
  `\theta_0 = 1`).

### 7. Theorem 3.2 (lines 157, 415, 426–440) and Theorem 5.1 (iii) (Eq. (5.3), lines 714–722): step index `n \ge 1` required instead of `n \in \mathbb{Z}_+` / `n \ge 0`

- **Source statement**: Theorem 3.2 quantifies over all `n \in \mathbb{Z}_+` (where
  `\mathbb{Z}_+ := \{0, 1, \dots\}` at line 157) in both Eq. (3.2) and Eq. (3.4),
  and Theorem 5.1 (iii) quantifies over all `n \ge 0` in Eq. (5.3) (line 714). However,
  membership in `\mathcal{B}_V` only constrains `|P_k f(x)| \le V(x)` for `x \in A_0`, leaving `f`
  unconstrained on states in `A_1, \dots, A_{t - 1}` unreachable from `A_0`. At `n = 0, j = 0`, the
  left-hand sides evaluate `P_0 f = f` directly on `\mu` (or `\mu'`) without passing through `A_0`,
  whereas the right-hand sides are independent of `f` (or `h`).
- **Counterexamples**: On the `3`-state `2`-periodic Markov chain `threeStateKernel` (`A_0 = \{0\}`,
  `A_1 = \{1, 2\}`, `P(0) = \delta_1`, `P(1) = P(2) = \delta_0`, `\theta_0 = 1`, `C_Q = 0`,
  `\alpha = 1/2`, `V = \eta = 1_{\{0\}}`, `\nu = \delta_0`, `E' = \mathrm{Fin}\, 3`), taking
  `\mu = \mu' = \delta_2` and `f_M = h_M = M \cdot 1_{\{2\}}` satisfies all standing hypotheses,
  Eq. (3.3) at `n = 0` (`C'_Q = 0`), and the two-sided bound on `h_M`, yet yields
  left-hand side `|M| \to \infty` at `n = 0, j = 0`:
  - `Papers.arxiv_2211_02706.thm_QLD_periodic_zero_step_counterexample` refutes both
    Eq. (3.2) and Eq. (3.4) at `n = 0`.
  - `Papers.arxiv_2211_02706.thm_Q_process_zero_step_counterexample` refutes Eq. (5.3)
    at `n = 0` even at `\theta_0 = 1` and with absolute values.
- **Repaired statements**: `Papers.arxiv_2211_02706.thm_QLD_periodic`,
  `Papers.arxiv_2211_02706.thm_QLD_periodic_large_n`,
  `Papers.arxiv_2211_02706.thm_Q_process_exponential_contraction`, and
  `Papers.arxiv_2211_02706.thm_Q_process_exponential_contraction_of_theta0_eq_one` prove the
  corresponding inequalities for all `n \ge 1`.

### 8. Theorem 5.1 (iii) (Eq. (5.3), lines 716–717): missing absolute value in `P_k(h \eta_{t - k})(x) \le V(x)`

- **Source statement**: Line 717 assumes only the one-sided inequality `P_k(h \eta_{t - k})(x) \le V(x)`
  for all `k \in \{0, \dots, t - 1\}` and `x \in A_0`, whereas the proof (line 775) applies
  Theorem 3.1 to `h \cdot H \in \mathcal{B}_V`, which requires the two-sided bound
  `|P_k(1_{A_k} h \eta_{t - k})(x)| \le V(x)`.
- **Counterexample**: `Papers.arxiv_2211_02706.thm_Q_process_one_sided_bound_counterexample` shows
  on `lazyTwoKernel` (`t = 1`, `\theta_0 = 1`, `C_Q = 1`, `\alpha = 1/2`, `V = \eta \equiv 1`) that
  `h_M = -M \cdot 1_{\{0\}}` (`M > 0`) satisfies the literal one-sided bound `P_0(h_M \eta_1) \le V`,
  yet at `n = 1, j = 0, \mu' = \delta_0`, the left-hand side of Eq. (5.3) equals `M / 4`
  while the right-hand side is independent of `M`.
- **Repaired statements**: `Papers.arxiv_2211_02706.thm_Q_process_exponential_contraction` and
  `Papers.arxiv_2211_02706.thm_Q_process_exponential_contraction_of_theta0_eq_one` assume the
  two-sided bound `|P_k(1_{A_k} h \eta_{t - k})(x)| \le V(x)`.
