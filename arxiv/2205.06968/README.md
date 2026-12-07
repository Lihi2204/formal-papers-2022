# `arxiv-2205.06968`: No-Regret Learning for Repeated Non-Cooperative Games with Lossy Bandits

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, module system) formalization of Wenting Liu, Jinlong Lei, Peng Yi, and
Yiguang Hong, *No-regret learning for repeated non-cooperative games with lossy bandits*,
`arXiv:2205.06968v1` (2022).

## Source & Attribution

- **Title**: *No-regret learning for repeated non-cooperative games with lossy bandits*
- **Author(s)**: Wenting Liu, Jinlong Lei, Peng Yi, Yiguang Hong
- **Copyright**: Copyright © 2022 Wenting Liu, Jinlong Lei, Peng Yi, Yiguang Hong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.06968 (`arXiv:2205.06968v1`); arXiv cs.LG (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Coverage

- **Axioms and verification**: Every declaration across `Papers.arxiv_2205_06968` and the supporting
  reusable library module `PaperLib.Optimization.FirstOrder.SphericalSmoothing` is proved strictly
  under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no
  extra axioms.
- **Coverage and repaired statements**: Every formalizable mathematical definition, algorithm
  operator, assumption, intermediate lemma, proposition, theorem, corollary, and remark in
  `0514_auto_bandit.tex` (`arXiv:2205.06968v1`, Sections 1–5) is
  formalized on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers. Three mathematical
  statement discrepancies (the `√N` vs. `pivotLipFactor A r` safety-ball bias factor across
  Lemma 5, Lemma 6, Theorem 1, and Corollary 1; the reversed Jensen interchange in the proof of
  Theorem 1; and the critical $\beta = 1/6$ division-by-zero rate in Theorem 3), together with
  minor typographical clarifications, are formally refuted by standard-Lean-axioms counterexamples
  and proved in sharp repaired form; see `## Formalization Notes` below for complete details.
- **Non-theorem sections and intended-domain witnesses**: Section 6 (`The Application to Fog
  Computing`, lines 1985–2261) presents numerical simulation curves (`Figures 2–11`), and Section 7
  (`Conclusion`, lines 2262–2287) is summary prose. In addition to formalizing Sections 1–5,
  `NoiseSpaceAndWitnesses.lean` constructs a canonical `Measure.infinitePi` probability space
  inhabiting `IsLossyBanditNoise` and an explicit 2-player, 2-dimensional asymmetric Fog-Computing
  Cournot concave game jointly satisfying all standing assumptions of Theorems 1–4 and
  Corollary 1 from a non-equilibrium initialization.

## Module Architecture

### Reusable Library Module (`PaperLib`)

- `PaperLib/Optimization/FirstOrder/SphericalSmoothing.lean`:
  - `TauCeti.Probability.uniformSphereMeasure`, `TauCeti.Probability.uniformBallMeasure`,
    `NonsmoothOptimization.ballSmoothedFun`, `Optimization.sphericalGradEst`: normalized uniform
    unit-sphere and unit-ball probability laws, ball-smoothed objective, and one-point spherical
    gradient estimator on any finite-dimensional real inner product space.
  - `Optimization.integral_sphericalGradEst_eq_integral_gradient`,
    `Optimization.hasFDerivAt_ballSmoothedFun`,
    `Optimization.gradient_ballSmoothedFun_eq_integral_sphericalGradEst`: polar Stokes identity and
    differentiability of `NonsmoothOptimization.ballSmoothedFun`.
  - `Optimization.norm_integral_sphericalGradEst_sub_gradient_le`,
    `Optimization.integral_norm_sphericalGradEst_sq_le`: first-order smoothing bias and
    spherical second-moment bounds, plus 2D quadratic unbiasedness and variance-blowup witnesses.

### Paper Modules (`Papers/arxiv_2205_06968/`)

- `SequenceRates.lean`: Integral-test power-sum inequalities and Chung's 1-indexed contraction
  sequence rate lemmas (`chung_sequence_bound`, `chung_sequence_isBigO`, `chungDenom`).
- `HarmonicRecurrence.lean`: Subcritical ($0 < \beta < 1/6$) and critical ($\beta = 1/6$)
  harmonic product-sum recurrence bounds (`subcritical_harmonic_recurrence_bound`,
  `critical_harmonic_recurrence_bound`).
- `EmpiricalStepSize.lean`: Empirical update-count step sizes (`updateCount`, `empiricalStepSize`,
  `empiricalStepError`) and law-of-the-iterated-logarithm concentration bounds for Lemma 8
  (`empiricalStepSize_ae_eventually_bounds`, `lemma7_empiricalStepSize_bounds`,
  `preStepEmpirical_ae_eventually_bounds`).
- `Defs.lean`: Concave game spaces (`ActionSpace`, `ProfileSpace`, `partialGrad`, `pseudoGrad`),
  `OGD-lb` operators (`projActionSet`, `perturbDir`, `shrunkAction`, `appliedAction`,
  `spsaGradEst`, `ogdLbStep`, `ogdLbTrajectory`, `ogdLbApplied`), regret metrics (`cumRegret`,
  `pseudoRegret`, `IsNoRegret`, `IsExpectedNoRegret`), assumptions (`IsConcaveLipschitzGame`,
  `ogdLbFiltration`, `IsLossyBanditNoise`, `IsStrictlyMonotoneGame`, `IsStronglyMonotoneGame`,
  `IsConvergentStepSchedule`), and Remark 2 / Nash equilibrium variational inequality
  characterizations (`isNashEquilibriumOn_iff_variationalInequality`,
  `existsUnique_nashEquilibrium_of_strictlyMonotone`).
- `SpsaEstimator.lean`: Adaptedness, feasibility, and $L^2(\mathbb{P})$ integrability of `OGD-lb`
  iterates and Lemma 5 (`spsaNoise`, `spsaBias`, `smoothedGameUtility`,
  `integral_spsaGradEst_eq_integral_partialGrad`, `gradient_smoothedGameUtility_eq`,
  `condExp_spsaGradEst_ae_eq_integral`, `norm_spsaBias_shrunk_le`, `norm_spsaBias_le`,
  `condExp_norm_spsaNoise_sq_le`, `integral_norm_spsaNoise_sq_le`).
- `DriftInequality.lean`: Coordinatewise and weighted Lyapunov potentials (`playerSqDist`,
  `weightedSqDist`) and Lemma 6 conditional drift inequalities (`playerSqDist_ogdLbStep_le`,
  `condExp_playerSqDist_le`, `condExp_weightedSqDist_le_pre_monotone`,
  `condExp_weightedSqDist_le_of_strictlyMonotone`, and indicator-retained variants).
- `RegretAnalysis.lean`: Theorem 1 (`theorem1_pseudoRegret_bound`,
  `theorem1_expected_cumRegret_bound`), Corollary 1 (`corollary1_pseudoRegret_bound`,
  `corollary1_expected_cumRegret_bound`, `corollary1_expected_no_regret_posPart`,
  `corollary1_expected_no_regret_of_nonneg`, `corollary1_expected_no_regret_of_tendsto_profile`),
  and Remark 1 asymptotic and $b = 3/4, c = 1/4$ regret bounds.
- `ConvergenceAnalysis.lean`: Robbins–Siegmund Lyapunov convergence backbone, Theorem 2
  (`theorem2_ae_tendsto_nashEquilibrium`), Theorem 3 (`theorem3_mean_squared_rate_ne` for
  $\beta \ne 1/6$ and repaired `theorem3_mean_squared_rate_critical` at $\beta = 1/6$), and
  Theorem 4 (`theorem4_unknown_prob_ae_tendsto_nashEquilibrium`).
- `NoiseSpaceAndWitnesses.lean`: Canonical `Measure.infinitePi` probability space constructor
  (`LossyBanditSampleSpace`, `lossyBanditMeasure`, `isLossyBanditNoise_canonical`) and non-vacuity
  witnesses for Theorems 1–4 and Corollary 1 on an asymmetric 2-player 2D Fog-Computing Cournot
  game (`fogGame_witness_theorem1_and_corollary1`, `fogGame_witness_theorem2_theorem3_theorem4`,
  `not_isNashEquilibrium_fogInitProfile`).
- `BiasAndDriftErrata.lean`: Counterexamples refuting the literal $\sqrt{N}$ bias bound of
  Lemma 5 (`spsaBias_literal_sqrtN_counterexample`) and literal $\sqrt{N}$ drift bound of Lemma 6
  (`lemma6_literal_sqrtN_counterexample`).
- `RegretAndRateErrata.lean`: Counterexamples refuting the Jensen reversal in the proof of
  Theorem 1 (`theorem1_proof_jensen_reversal_counterexample`) and the literal $\sqrt{N}$ regret
  bounds of Theorem 1 and Corollary 1 (`theorem1_and_corollary1_literal_sqrtN_counterexample`).
- `CriticalRateErratum.lean`: Counterexample refuting the un-corrected $\mathcal{O}(k^{-1/3})$
  mean-squared rate at critical strong monotonicity $\beta = 1/6$ in Theorem 3
  (`theorem3_critical_beta_counterexample`).

## Source-to-Lean Correspondence

| Source Item (`0514_auto_bandit.tex`) | Lean Declaration(s) in `Papers.arxiv_2205_06968` |
| :--- | :--- |
| Section 2, Assumption 1 (`ass-lip`, L523–544) | `IsConcaveLipschitzGame`, `partialGrad`, `actionDiam`, `utilityBound`, `gradInnerBound` |
| Section 2.2, Regret & no-regret (L575–587) | `cumRegret`, `pseudoRegret`, `IsNoRegret`, `IsExpectedNoRegret` |
| Section 3.2, Algorithm 1 `OGD-lb` (`alg1`, L697–768) | `perturbDir`, `shrunkAction`, `appliedAction`, `spsaGradEst`, `ogdLbStep`, `ogdLbTrajectory`, `ogdLbApplied` |
| Section 3.2, Assumption 2 (`ass-zi-ii`, L779–786) | `ogdLbFiltration`, `IsLossyBanditNoise` (+ `isLossyBanditNoise_canonical`) |
| Theorem 1 (`regret`, L808–833) | `theorem1_pseudoRegret_bound`, `theorem1_expected_cumRegret_bound` (repaired; counterexamples in `RegretAndRateErrata.lean`) |
| Corollary 1 (`no-regret`, L849–865) | `corollary1_pseudoRegret_bound`, `corollary1_expected_cumRegret_bound`, `corollary1_expected_no_regret_posPart`, `corollary1_expected_no_regret_of_nonneg`, `corollary1_expected_no_regret_of_tendsto_profile` |
| Remark 1 (L868–884) | `corollary1_expected_cumRegret_eventually_le`, `corollary1_expected_cumRegret_posPart_isBigO`, `corollary1_expected_cumRegret_three_quarters_eventually_le`, `corollary1_expected_cumRegret_posPart_three_quarters` |
| Definition 1 (`defn2`, L893–900) | `GameTheory.IsNashEquilibriumOn` (via `PaperLib.Optimization.GameTheory.Basic`) |
| Assumption 3 (`defn-monotone`, L916–925) | `IsStrictlyMonotoneGame` |
| Remark 2 / VI (`rem-vi`, Eq. (6), L927–942) | `isNashEquilibriumOn_iff_variationalInequality`, `existsUnique_nashEquilibrium_of_strictlyMonotone` |
| Assumption 4 (`ass-stepsize`, L952–966) | `IsConvergentStepSchedule` |
| Theorem 2 (`the-con`, L972–980) | `theorem2_ae_tendsto_nashEquilibrium` |
| Assumption 5 (`strongly`, L1002–1010) | `IsStronglyMonotoneGame` |
| Theorem 3 (`the2`, L1012–1021) | `theorem3_mean_squared_rate_ne` ($\beta \ne 1/6$), `theorem3_mean_squared_rate_critical` ($\beta = 1/6$, repaired; counterexample `theorem3_critical_beta_counterexample`) |
| Theorem 4 (`the-con-pi`, Eq. (7), L1040–1055) | `theorem4_unknown_prob_ae_tendsto_nashEquilibrium` |
| Lemma 5 (`spsa`, Eqs. (11)–(12), L1090–1119) | `smoothedGameUtility`, `condExp_spsaGradEst_ae_eq_integral`, `gradient_smoothedGameUtility_eq`, `norm_spsaBias_shrunk_le`, `norm_spsaBias_le`, `condExp_norm_spsaNoise_sq_le`, `integral_norm_spsaNoise_sq_le` (counterexample `spsaBias_literal_sqrtN_counterexample`) |
| Remark 3 (L1121–1128) | Bias-variance tradeoff formalized via `norm_spsaBias_le` ($\mathcal{O}(\delta_k)$) and `condExp_norm_spsaNoise_sq_le` / `integral_norm_spsaNoise_sq_le` ($\mathcal{O}(\delta_k^{-2})$) |
| Lemma 6 (`lemma-convergence`, L1136–1171) | `playerSqDist`, `weightedSqDist`, `condExp_weightedSqDist_le_pre_monotone`, `condExp_weightedSqDist_le_of_strictlyMonotone` (counterexample `lemma6_literal_sqrtN_counterexample`) |
| Lemma 7 (Chung's lemma; source label `an`, L1662–1672) | `chungDenom`, `chung_sequence_bound`, `chung_sequence_isBigO` |
| Lemma 8 (source label `lemma7`, L1835–1854) | `updateCount`, `empiricalStepSize`, `empiricalStepError`, `empiricalStepSize_ae_eventually_bounds`, `empiricalStepSize_ae_forall_eps_eventually_le`, `lemma7_empiricalStepSize_bounds` |

## Formalization Notes

This section records statement discrepancies identified between the compiled LaTeX source
(`0514_auto_bandit.tex`, `arXiv:2205.06968v1`, by Wenting Liu,
Jinlong Lei, Peng Yi, and Yiguang Hong) and their rigorous Lean 4 formalization in
`Papers.arxiv_2205_06968`, together with compiling standard-Lean-axioms counterexamples and
sharp repairs. All line numbers below refer to `0514_auto_bandit.tex` (`arXiv:2205.06968v1`).

### 1. Safety-Ball Pivot Shift in SPSA Bias Constant (`√N` vs. `κ_{A,r}`)

- **Source locations (`0514_auto_bandit.tex`)**:
  - Lemma 5 (Eq. (12), lines 1090–1119, specifically line 1115): states
    $\|\zeta_{i,k}\| \le L_i \sqrt{N} \delta_k$ for the bias
    $\zeta_{i,k} = \mathbb{E}[\hat{g}_{i,k} \mid \mathcal{F}_k] - g_i(a_k)$ (Eq. (10),
    lines 1085–1086).
  - Lemma 6 (lines 1136–1171, lines 1147–1155 and proof lines
    1279–1434): carries $B_i L_i \sqrt{N} \delta_k$ into the conditional Lyapunov drift inequality.
  - Theorem 1 (lines 808–833, line 823 and proof lines 1448–1527): carries
    $\sum_{k=1}^K B_i L_i \sqrt{N} \delta_k$ into the regret upper bound.
  - Corollary 1 (lines 849–865, lines 859, 862 and proof lines 1565, 1590,
    1593): carries $B_i L_i \sqrt{N} \delta_1$ into the polynomial regret bound.
  - The same $\sqrt{N}$ factor also appears in the proof steps of Theorems 2, 3, and 4 (lines
    1616, 1694, 1711, 1722, 1940, 1944), where it changes only intermediate constants without
    altering the asymptotic convergence statements or non-critical convergence rates.
- **Mathematical discrepancy**: By Eq. (3) (lines 705–708) and the Stokes smoothing identity
  Eq. (11) (lines 1097–1099), $\mathbb{E}[\hat{g}_{i,k} \mid \mathcal{F}_k]$ equals the
  ball-averaged partial gradient centered at the *shrunk pivot*
  $a_{j,k}^{\delta_k} = a_{j,k} - r_j^{-1}\delta_k (a_{j,k} - c_j)$ rather than at $a_k$.
  Relative to $a_k^{\delta_k}$, the bound $L_i \sqrt{N} \delta_k$ holds
  (`Papers.arxiv_2205_06968.norm_spsaBias_shrunk_le`). Relative to $a_k$ as defined in
  Eq. (10), each coordinate $j$ of a ball-perturbed profile deviates from $a_{j,k}$ by up to
  $(1 + r_j^{-1}\|a_{j,k} - c_j\|) \delta_k \le (1 + B_j / r_j) \delta_k$. Consequently, the
  sharp bias bound has factor $\kappa_{\mathcal{A},r} = \sqrt{\sum_{j=1}^N (1 + B_j / r_j)^2}$
  (`pivotLipFactor A r`, always $\ge 3\sqrt{N} > \sqrt{N}$ since $B_j \ge 2r_j$). (Lemma 5 cites
  Bravo et al., NeurIPS 2018, Lemma 4, where the shrunk-pivot offset is
  either evaluated at the shrunk point or absorbed into the geometry constant.)
- **Formal counterexamples (standard Lean axioms)**:
  - `Papers.arxiv_2205_06968.spsaBias_literal_sqrtN_counterexample`
    (`BiasAndDriftErrata.lean`): 1-player 1D concave Lipschitz game on $\mathcal{A}_0 = [-2, 2]$
    with $c_0 = 0$, $r_0 = 1$, $u_0(x) = -x_0^2 / 2$, $L_0 = 1$, $a_1 = 2$, $\delta_1 = 1/2$,
    where $\|\zeta_{0,1}\| = 1 > 1/2 = L_0 \sqrt{1} \delta_1$ almost surely.
  - `Papers.arxiv_2205_06968.lemma6_literal_sqrtN_counterexample`
    (`BiasAndDriftErrata.lean`): 2-player 1D strongly (hence strictly) monotone concave Lipschitz
    game ($\mathcal{A}_0 = [-2, 2]$, $\mathcal{A}_1 = [-1000, 1000]$, $c = (0,0)$, $r = (1,1)$,
    $u_0(x) = -x_0^2 + \frac{1}{10}x_0 x_1$, $u_1(x) = -\frac{1}{100}x_1^2$, $a_1 = (-1, 1000)$,
    $a' = (1, 1000)$, $\gamma_1 = 10^{-8}$, $\delta_1 = 1/2$, $p = (1,1)$, $w = 1$), refuting the
    literal $\sqrt{2}$ Lemma 6 conditional drift inequality for every valid bound $C$.
  - `Papers.arxiv_2205_06968.theorem1_and_corollary1_literal_sqrtN_counterexample`
    (`RegretAndRateErrata.lean`): 2-player 1D concave Lipschitz game on $\mathcal{A}_0 = [-1, 1]$,
    $\mathcal{A}_1 = [-10, 10]$ with $c = (0,0)$, $r = (1,1)$, $u_0(x) = \max(0, x_1 - 71/8)x_0$,
    $u_1 \equiv 0$, $a_1 = (-1, 10)$, $b = 3/4$, $c = 1/4$, $\delta_1 = 1/2$, $K = 256$, $p = (1,1)$,
    where both pseudo-regret and expected cumulative regret equal $576 > 477$, exceeding the
    literal $\sqrt{2}$ bounds of Corollary 1 and Theorem 1 for every $w \in \mathbb{R}$.
- **Sharp repair**: Replacing $\sqrt{N}$ by `pivotLipFactor A r` repairs Lemma 5
  (`norm_spsaBias_le`), Lemma 6 (`condExp_weightedSqDist_le_pre_monotone`,
  `condExp_weightedSqDist_le_of_strictlyMonotone`), Theorem 1 (`theorem1_pseudoRegret_bound`,
  `theorem1_expected_cumRegret_bound`), and Corollary 1 (`corollary1_pseudoRegret_bound`,
  `corollary1_expected_cumRegret_bound`), preserving all asymptotic no-regret and convergence
  conclusions since `pivotLipFactor A r` is independent of the time horizon $K$.

### 2. Reversal of Jensen's Inequality Between `𝔼` and `max` in the Proof of Theorem 1

- **Source location (`0514_auto_bandit.tex`, Section 5.2, Proof of Theorem 1)**:
  lines 1550–1552 claim that combining Eq. (25) ($\max_{a'_i} \mathbb{E}[\dots] \le
  \text{RHS}$) with Eq. (27) ($\mathbb{E}[\mathcal{R}eg^{(i)}(K)] \le
  \mathbb{E}[\max_{a'_i} \dots]$) yields Theorem 1 *"by using Jensen's inequality to interchange
  the max and $\mathbb{E}$ operations"*.
- **Mathematical discrepancy**: Because $x \mapsto \max_{a'_i \in \mathcal{A}_i} x(a'_i)$ is
  convex, Jensen's inequality runs in the opposite direction:
  $\max_{a'_i} \mathbb{E}[\dots] \le \mathbb{E}[\max_{a'_i} \dots]$. Hence Eq. (25)
  bounds only fixed-comparator expected *pseudo-regret*, whereas $\mathbb{E}[\mathcal{R}eg^{(i)}(K)]$
  incurs an additional stochastic fluctuation term from the random comparator $a'_i(\omega)$.
- **Formal counterexample (standard Lean axioms)**:
  - `Papers.arxiv_2205_06968.theorem1_proof_jensen_reversal_counterexample`
    (`RegretAndRateErrata.lean`): 2-player 1D bilinear/quadratic concave Lipschitz game on
    $\mathcal{A}_0 = \mathcal{A}_1 = [-1, 1]$ with $u_0(x) = x_0 x_1$, $u_1(x) = -x_1^2/2$,
    $a_1 = (0,0)$, $p = (1,1)$, $\gamma = 1$, $\delta = 1/2$, $K = 2$, showing
    $\text{pseudoRegret} = 1/8 < 3/8 = \mathbb{E}[\mathcal{R}eg^{(0)}(2)]$ and the exact same
    strict gap $1/8 < 3/8$ for linearized gradient regret
    $\max_{a'_0}\mathbb{E}[\sum \langle g_0, a'_0 - a_{0,k}\rangle] <
    \mathbb{E}[\max_{a'_0}\sum \langle g_0, a'_0 - a_{0,k}\rangle]$.
- **Sharp repair**:
  - `theorem1_pseudoRegret_bound` and `corollary1_pseudoRegret_bound` (`RegretAnalysis.lean`)
    prove the 3-term bound (with `pivotLipFactor A r`) for expected fixed-comparator pseudo-regret.
  - `theorem1_expected_cumRegret_bound` and `corollary1_expected_cumRegret_bound` prove the full
    expected cumulative regret bound by adding a ghost-iterate martingale-difference $L^2(\mathbb{P})$
    fluctuation term
    $B_i (G_i / \sqrt{p_i}) \sqrt{\sum_{k=1}^K \delta_k^{-2}} \le
    B_i (G_i / (\sqrt{p_i}\delta_1)) K^{1/2 + c}$. Since $\frac{1}{2} + c = \frac{b + (1 - b + 2c)}{2}
    \le \max\{b, 1 - b + 2c\}$, this preserves the Remark 1 asymptotic exponent
    $\max\{b, 1-c, 1-b+2c\}$ and the expected no-regret property
    (`corollary1_expected_cumRegret_eventually_le`, `corollary1_expected_cumRegret_posPart_isBigO`,
    `corollary1_expected_no_regret_posPart`, `corollary1_expected_no_regret_of_nonneg`,
    `corollary1_expected_no_regret_of_tendsto_profile`, and the $b = 3/4, c = 1/4$ specializations).
  - Note also on Remark 1 (lines 870–871): in general non-monotone multi-player games,
    $\mathbb{E}[\mathcal{R}eg^{(i)}(K)]$ can be negative of order $-\Omega(K)$ (making a two-sided
    $|\mathbb{E}[\mathcal{R}eg^{(i)}(K)]| = \mathcal{O}(K^\alpha)$ false), so the formalization
    establishes both the one-sided eventual upper bound $\mathbb{E}[\mathcal{R}eg^{(i)}(K)] \le
    C K^\alpha$ and two-sided `IsBigO` for $\max(0, \mathbb{E}[\mathcal{R}eg^{(i)}(K)])$ (and the
    exact two-sided no-regret limit $\mathbb{E}[\mathcal{R}eg^{(i)}(K)]/K \to 0$ when regret is
    eventually nonnegative or when iterates converge almost surely).

### 3. Critical Boundary `β = 1/6` in Theorem 3

- **Source locations (`0514_auto_bandit.tex`)**: Theorem 3 (lines 1012–1021,
  specifically line 1019, and Case 1 of its proof lines 1718–1728, line 1724; also abstract line
  169 and introduction line 438) asserts $\mathbb{E}[\|\hat{a}_k - a^*\|^2] =
  \mathcal{O}(k^{-2\min\{\beta, 1/6\}})$ for all $\beta > 0$, including $\beta = 1/6$.
- **Mathematical discrepancy**: In Case 1 ($\beta \ge 1/6$, line 1718), Lemma 7 (Chung's lemma,
  lines 1662–1672) is invoked with $p = 1$, $P = 2\beta$, and $q = 1/3$, violating Lemma 7's
  strict hypothesis $P > q$ when $p = 1$ (line 1667) and dividing by $2\beta - 1/3 = 0$ at line
  1724.
- **Formal counterexample (standard Lean axioms)**:
  - `Papers.arxiv_2205_06968.theorem3_critical_beta_counterexample` (`CriticalRateErratum.lean`):
    1-player 1D $(1/6)$-strongly monotone concave Lipschitz game ($\mathcal{A}_0 = [-2, 2]$,
    $c_0 = 0$, $r_0 = 2$, $u_0(x) = \frac{1}{3} - \frac{1}{12}\|x_0\|^2$, $L_0 = 1/6$, unique
    Nash equilibrium $a^* = 0$, $a_1 = 0$, $p_0 = 1$, $\gamma_k = 1/k$, $\delta_k =
    \frac{1}{2}k^{-1/3}$), proving $k^{1/3}\mathbb{E}[\|\hat{a}_k - 0\|^2] \to +\infty$ and
    refuting $\mathcal{O}(k^{-1/3})$ at $\beta = 1/6$.
- **Sharp repair**:
  - For every $\beta > 0$ with $\beta \ne 1/6$, Theorem 3 holds verbatim with rate
    $\mathcal{O}(k^{-2\min\{\beta, 1/6\}})$ (`theorem3_mean_squared_rate_ne`).
  - At the critical modulus $\beta = 1/6$, `theorem3_mean_squared_rate_critical` proves the sharp
    logarithmically corrected rate $\mathcal{O}(k^{-1/3} \ln k)$.

### 4. Minor Typographical and Notation Formalization Notes

- **Exponent variable in Corollary 1 (lines 858, 1564, 1589)**: the leading
  term $\frac{B_i^2}{2} k^b$ has lowercase $k^b$ instead of the horizon $K^b$; formalized with
  $K^b$ in `corollary1_pseudoRegret_bound` and `corollary1_expected_cumRegret_bound`.
- **Missing exponent in Eq. (43) (Proof of Theorem 4, line 1947)**: `Term 3` prints
  $G_i p_i^{q-1} / (2\delta_k^2)$ instead of $G_i^2 p_i^{q-1} / (2\delta_k^2)$ from Lemma 6;
  `theorem4_unknown_prob_ae_tendsto_nashEquilibrium` keeps the true $G_i^2$ factor.
- **Parameter range in Theorem 4 (Eq. (7), lines 1040–1055)**: the simultaneous summability
  conditions $\sum_{k=1}^\infty k^{-q}\delta_k < \infty$ and
  $\sum_{k=1}^\infty k^{-2q}\delta_k^{-2} < \infty$ in Eq. (7) are jointly satisfiable only for
  $q > 3/4$ (by Hölder's inequality, $k^{-4q/3} = (k^{-q}\delta_k)^{2/3}(k^{-2q}\delta_k^{-2})^{1/3}$
  must be summable, requiring $4q/3 > 1$). Thus $q \in (1/2, 3/4]$ is vacuous under the
  hypotheses of Theorem 4, while $q \in (3/4, 1]$ is non-vacuous, as witnessed at $q = 1$ in
  `fogGame_witness_theorem2_theorem3_theorem4`.
- **Generalization of $w > 0$ in Theorem 1 (line 813) and almost-sure formulation in Lemma 8
  (lines 1835–1862)**: `theorem1_pseudoRegret_bound` and
  `theorem1_expected_cumRegret_bound` hold for arbitrary $w \in \mathbb{R}$, and `EmpiricalStepSize.lean`
  formalizes Lemma 8 both pathwise on a single conull event (`empiricalStepSize_ae_eventually_bounds`),
  with universal $\varepsilon > 0$ outside the null set (`empiricalStepSize_ae_forall_eps_eventually_le`),
  and in the paper's existential-$\varepsilon$ form (`lemma7_empiricalStepSize_bounds`). Note that
  the Lean identifier `lemma7_empiricalStepSize_bounds` mirrors the source TeX label `lemma7` even
  though the statement compiles as Lemma 8 in the paper (while compiled Lemma 7 is Chung's sequence
  lemma, labeled `an` in the source).
