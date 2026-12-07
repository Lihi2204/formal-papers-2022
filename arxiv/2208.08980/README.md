# Formalization of `arXiv:2208.08980v1`: Stabilizing Multiple Equilibria and Cycles with Noisy Prediction-Based Control

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Elena Braverman and Alexandra Rodkina, *Stabilizing multiple equilibria and
cycles with noisy prediction-based control* (`arXiv:2208.08980v1`, DOI `10.3934/dcdsb.2021281`,
compiled from `2_DCDS-B_201105_for_arXiv.tex`).

## Formalization Notes

All counterexamples, repairs, and downstream proofs listed below are formalized in Lean 4 under
`namespace Papers.arxiv_2208_08980` (exported by the Lake library target `'Papers.arxiv_2208_08980'`)
strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) relative to the
compiled LaTeX source `2_DCDS-B_201105_for_arXiv.tex` (`arXiv:2208.08980v1`,
DOI `10.3934/dcdsb.2021281`).

---

### 1. Unguarded Unbounded Domain When $K_4 < \infty$ (Lemma 2.6, lines 311--322; Theorem 2.10, lines 450--454; Theorem 2.12, lines 508--511)

- **Source statement**: Assumption 1 allows $K_4 \le \infty$, whereas condition (2.3) (line 318)
  quantifies over $(K_3 + \delta, \infty)$ and the conclusion of Lemma 2.6 (line 320) claims
  convergence for every $x_0 > 0$ with $x_0 \neq K_2$. The same unbounded-domain oversight affects
  Theorem 2.10 (lines 450--454) and Theorem 2.12 (lines 508--511), both of which state
  $x_0 \in (K_0, \infty)$ under Assumption 1 without requiring $K_4 = \infty$.
- **Counterexample (`Papers/arxiv_2208_08980/FirstTrap.lean`)**: When $K_4 < \infty$,
  Assumption 1 imposes no upper bound $g(x) \le x$ above $K_4$. The continuous piecewise-linear
  map `Papers.arxiv_2208_08980.erratum1Map` satisfies `IsFourEquilibriaMap` on $[0, 4)$
  (`isFourEquilibriaMap_erratum1Map`) together with both unguarded no-overshoot inequalities on
  $(0, 1)$ and $(3, \infty)$ for all $\alpha \in (\underline{\alpha}_0, 1)$, yet every trajectory
  starting at $x_0 = 5 > K_0$ with $\alpha_n \in [\alpha_*, \alpha^*]$ diverges to $+\infty$
  (`Papers.arxiv_2208_08980.erratum1_fourEquilibria_printed_unbounded_domain_false`).
- **Formalization**: Restrict initial states and the right-hand condition (2.3) to
  `upperIoo K₀ K₄` and `upperIoo (K₃ + δ) K₄` (which reduce verbatim to $(K_0, \infty)$ and
  $(K_3 + \delta, \infty)$ when $K_4 = \top$). This domain restriction is applied uniformly to:
  - Lemma 2.6: `IsFourEquilibriaMap.tendsto_isFixedPt_of_or_cond` and
    `IsFourEquilibriaMap.tendsto_K₁_or_K₃_of_or_cond` (`FirstTrap.lean`).
  - Theorem 2.10: `IsFourEquilibriaMap.tendsto_isFixedPt_of_gt_underAlpha` and
    `IsFourEquilibriaMap.tendsto_K₁_or_K₃_of_gt_underAlpha` (`AlphaEstimation.lean`), with
    `IsFourEquilibriaMap.tendsto_isFixedPt_of_gt_underAlpha_top` recovering $(K_0, \infty)$ when
    $K_4 = \top$.
  - Theorem 2.12: `IsFourEquilibriaMap.prob_tendsto_isFixedPt_eq_one_of_stochPBC`
    (`FourEquilibriaStoch.lean`), with
    `IsFourEquilibriaMap.prob_tendsto_isFixedPt_eq_one_of_stochPBC_top` recovering $(K_0, \infty)$
    when $K_4 = \top$.

---

### 2. Over-Strong Strict Inequalities in Lemma 2.7 (lines 395--413)

- **Source statement**: Under Assumption 1 and (2.4):
  - Part (i) (line 400) writes strict inequalities $G(\beta, x) < c_{k-1}(\beta)$ for
    $x \in (d_k(\beta), K_1 - \delta)$ and $G(\beta, x) > d_k(\beta)$ for
    $x \in (K_3 + \delta, c_k(\beta))$ whenever $1 \le k < k_0(\beta)$.
  - Part (iv) (line 407) writes open endpoints $\hat{c}(\beta) \in (K_3 + \delta, \bar{\kappa}]$
    and $\hat{d}(\beta) \in [\underline{\kappa}, K_1 - \delta)$.
  - Part (vi) (line 411) writes strict parameter monotonicity $d_k(\tilde{\beta}_2) >
    d_k(\tilde{\beta}_1)$ and $c_k(\tilde{\beta}_1) > c_k(\tilde{\beta}_2)$ for every
    $k \in \mathbb{N}$ and $\tilde{\beta}_1 > \tilde{\beta}_2 > \underline{\alpha}_0$.
- **Counterexample (`Papers/arxiv_2208_08980/AlphaEstimation.lean`)**: The continuous map
  `Papers.arxiv_2208_08980.erratum2Map` satisfies both `IsFourEquilibriaMap`
  (`isFourEquilibriaMap_erratum2Map`) and `HasTwoSidedOvershoot` (`hasTwoSidedOvershoot_erratum2Map`)
  and simultaneously refutes all three unguarded strict claims
  (`Papers.arxiv_2208_08980.erratum2_propseqcd_strict_claims_false`):
  1. At $\beta = 2 / 3$ with $1 < k_0(\beta)$, an interior plateau point $x = 55 / 2 \in
     (d_1(\beta), K_1 - \delta)$ satisfies $G(\beta, x) = c_0(\beta)$.
  2. For $\beta_2 = 98 / 100 < \beta_1 = 99 / 100$, the sequences stop immediately, giving
     $\hat{d}(\beta_1) = K_1 - \delta$, $\hat{c}(\beta_1) = K_3 + \delta$,
     $d_1(\beta_1) = d_1(\beta_2)$, and $c_1(\beta_1) = c_1(\beta_2)$.
- **Repair (`Papers/arxiv_2208_08980/AttractingSets.lean`)**:
  - Part (i) holds with non-strict inequalities (`pbcMap_le_cSeq_pred`, `dSeq_le_pbcMap`), while
    equality at the computed endpoints holds (`pbcMap_dSeq_succ_eq`, `pbcMap_cSeq_succ_eq`).
  - Part (iv) holds on the closed intervals $[\underline{\kappa}, K_1 - \delta]$ and
    $[K_3 + \delta, \bar{\kappa}]$ (`dLim_mem_Icc`, `cLim_mem_Icc`).
  - Part (vi) holds non-strictly for all $k \in \mathbb{N}$, and strictly prior to stopping
    ($1 \le k < k_0(\tilde{\beta}_2)$ with nontrivial initial step) in
    `dSeq_lt_and_cSeq_gt_of_lt_kZero` and `dLim_le_and_cLim_ge_of_kZero_eq_top_base`.

---

### 3. Misprinted Interval Subscripts in Lemma 3.1 (lines 639--646)

- **Source statement**:
  - Part (ii)(b) (line 640) states that for $x_0 \in (K_{2i+1}, K_{2i+2})$ with $i \in I^+$,
    the trajectory converges either to $K_{2i+1}$ or to an equilibrium in $(K_{2i}, K_{2i+1})$.
  - Part (ii)(c) (line 645) states that if $i \in I^+$ and $i + 1 \in I^-$, any trajectory
    starting in $(K_{2i}, K_{2i+2})$ converges to $\{K_{2i+1}, K_{2i+3}\} \cup (K_{2i+1}, K_{2i+2})
    \cup (K_{2i+2}, K_{2i+3})$ monotonically.
- **Counterexamples (`Papers/arxiv_2208_08980/ArbitraryEquilibria.lean`)**: Using the explicit
  continuous admissible map `Papers.arxiv_2208_08980.erratum3Map` ($j_0 = 4, 0 \in I^+,
  1 \in I^-$):
  - `Papers.arxiv_2208_08980.erratum_lem_comb_iib_counterexample`: starting from
    $x_0 = 7 / 4 \in (K_1, K_2)$, iterates converge strictly decreasingly to an interior fixed
    point $3 / 2 \in (K_1, K_2)$, which is neither $K_1$ nor in $(K_0, K_1)$.
  - `Papers.arxiv_2208_08980.erratum_lem_comb_iic_counterexample`: starting from
    $x_0 = 1 / 2 \in (K_0, K_2)$, the trajectory is neither monotone nor antitone and escapes
    rightward to $K_4 = 4 \notin \{K_1, K_3\} \cup (K_1, K_2) \cup (K_2, K_3)$.
- **Formalization**: Part (ii)(b) places interior limit points in $(K_{2i+1}, K_{2i+2})$
  (`tendsto_segIoo_of_mem_iPlusSet`), and part (ii)(c) applies to initial states in
  $[K_{2i+1}, K_{2i+3}]$ (`mapsTo_Icc_of_iPlus_iMinus`, `tendsto_Icc_of_iPlus_iMinus`).

---

### 4. Overshoot onto Even Equilibria and Odd Finite Terminal Equilibrium (Theorem 3.2, lines 666--670; Lemma 6.1, lines 1403--1409; Subsection 6.3.3, lines 1419--1423)

- **Source statement**: Lemma 6.1 asserts for every $\alpha_* \in (\beta_1, 1)$ and
  $x_0 \in (K_0, K_{2(m+r)})$ that the trajectory converges either to $K_{2i+1}$ ($i \in I$) or to
  an interior equilibrium in $(K_p, K_{p+1})$. Theorem 3.2 (lines 666--670) and
  Subsection 6.3.3 (line 1422) state convergence to $K_{2i+1}$ ($i \in I = \{0, \dots, \lfloor
  j_0 / 2 \rfloor - 1\}$) or an interior equilibrium in $(K_p, K_{p+1})$ for all $x_0 \neq K_{2j}$
  while setting $\alpha_* > \max\{\alpha^{(1)}, \beta_1(s) : s < s_0\}$.
- **Counterexamples**:
  1. **Even-equilibrium overshoot (`Papers/arxiv_2208_08980/BlockDeterministic.lean`)**:
     `Papers.arxiv_2208_08980.erratum4Map` is a circulation block ($m = 0, r = 2, j_0 = 4$)
     with zero interior equilibria in any $(K_p, K_{p+1})$ and $\mathrm{globalDetAlpha} \le 2 / 3$,
     yet for $\alpha_* = 7 / 10 \in (\mathrm{globalDetAlpha}, 1) \subseteq (\beta_1, 1)$ and
     non-equilibrium initial state $x_0 = 20 / 43 \in (K_0, K_1)$, the trajectory hits
     $x_1 = K_2 = 2$ and stays there
     (`Papers.arxiv_2208_08980.erratum4_even_equilibrium_overshoot_counterexample`).
  2. **Odd finite terminal equilibrium (`Papers/arxiv_2208_08980/BlockDetErrata.lean`)**:
     When $j_0$ is odd and $K_{j_0} < \infty$ (with left Lipschitz regularity per Assumption 4),
     $K_{j_0}$ itself is an odd-indexed attractor omitted from $\{K_{2i+1} : i \in I\}$. The
     continuous admissible map `Papers.arxiv_2208_08980.erratumOddTerminalMap`
     ($j_0 = 3, K = (0, 1, 2), K_3 = 3$) has zero interior equilibria in any $(K_p, K_{p+1})$, yet
     for every $\alpha_* \in (\bar{L}/(\bar{L} + 1), 1)$ and $x_0 = 5 / 2 \in (K_0, K_3) \setminus
     \{K_2\}$, trajectories converge to $K_3 = 3 \notin \{K_{2i+1} : i \in I\}$
     (`Papers.arxiv_2208_08980.erratum_thm_det_odd_finite_Ktop_counterexample`).
- **Repair (`Papers/arxiv_2208_08980/BlockDeterministic.lean`)**: `tendsto_of_gt_blockBetaOne` and
  `tendsto_of_gt_globalDetAlpha` record the finite-time hit of $K_{2j}$ and the odd terminal case
  $K_{j_0}$; choosing $\alpha_*$ closer to $1$ depending on the finitely many even grid points
  avoids all $K_{2j}$ for $x_0 \neq K_{2j}$ (`exists_alphaStar_tendsto_arbEquilibria`).

---

### 5. Appendix 6.3.4 Threshold, Invariance & Remark Discrepancies (`Papers/arxiv_2208_08980/BlockStochErrata.lean`)

Five related statement discrepancies occur in Appendix 6.3.4 (equations for $(\tau, \theta)$,
the auxiliary inclusion remark, the definition of $\beta_3$, the case-analysis remark, the
stochastic boundary remark, and lines 1564--1567):

1. **5a (Definition of $\theta$ in (6.10), line 1452)**: The index $\theta:= \sup\{s > m + 1:
   K_{2s+1} \le \bar{\kappa}(\beta_0)\}$ uses strict inequality $s > m + 1$, which is empty
   whenever $r = 2$ (since $s < m + r = m + 2$).
   - **Counterexample**: `Papers.arxiv_2208_08980.erratum_tautheta_strict_gt_counterexample` on
     `erratumBlockMap` ($m = 0, r = 2$).
   - **Formalization**: Use $m + 1 \le s < m + r$ in `blockTheta` (`BlockCircIndices.lean`), preserving
     `blockTheta_spec` for all $r \ge 2$.
2. **5b (Auxiliary inclusion remark in §6.3.4, lines 1495--1505)**: On $(\underline{\beta}_2,
   \bar{\beta}_2)$, the inclusion equation claims $c_k(\beta) \in (K_{2\theta+1}, K_{2\theta+2})$
   for all $k \in \mathbb{N}$ (and even $k \ge 1$). In fact $c_1(\beta) = K_{2\theta+1}$ can hold
   when $G(\beta, y) \ge d_1(\beta)$ throughout $[K_{2\theta+1}, \mathrm{blockUpperCap}]$.
   - **Counterexample**: `Papers.arxiv_2208_08980.erratum_rem_aux3_cSeq_one_counterexample` on
     `erratumBlockMap`.
   - **Formalization**: `blockUpper_mem_segIoo_of_mem_beta2Window` (`BlockStochWindow.lean`) establishes
     open membership under $k_0(\beta) = \top$ (where $c_k$ strictly advances, covering the
     threshold proof for $\beta_3$).
3. **5c (Definition of $\beta_3$ in §6.3.4, line 1529)**: The paper claims that the definitions of
   $\beta_{21}$, the nonempty-window condition, and the auxiliary inclusion imply $\beta_3$ is well
   defined (i.e., the set defining $\beta_3$ is nonempty). However, `beta3Set` can be empty under
   all standing hypotheses of Assumption 6 and the $(\beta_{22}, \beta_{24})$ window assumption.
   - **Counterexample**: `Papers.arxiv_2208_08980.erratum_beta3Set_empty_counterexample` on
     `erratumBlockMap`.
   - **Formalization**: Require `(beta3Set g m r K Ktop Lminus Lplus).Nonempty` explicitly in
     `exists_isAdmissibleBlockNoiseControl_iff` and the active-noise stabilization theorems
     (`BlockStochastic.lean`, `BlockStochWitness.lean`).
4. **5d (Case-analysis remark in §6.3.4, lines 1508--1510, and Theorem 6.2 proof, lines 1564--1567)**:
   The unguarded claims that for $\beta \in (\underline{\beta}_2, \bar{\beta}_2)$,
   $\inf_{x \in (K_{2m+3}, K_{2(m+r)})} G(\beta, x) > K_{2\tau}$ and trajectories from
   $(K_{2\theta+1}, K_{2(m+r)})$ cannot drop below $K_{2\tau}$ (even on
   $(K_{2\theta+2}, K_{2(m+r)})$) can fail when $m \ge 1$ or $r \ge 3$.
   - **Counterexample**: `Papers.arxiv_2208_08980.erratum_rem_cases_inf_below_two_tau_counterexample`
     on the $m = 1, r = 3$ block `erratumCasesMap`.
   - **Formalization**: Theorem 6.2 itself remains valid without those unguarded bounds;
     `BlockStochastic.lean` establishes it via forward invariance of $(K_0, M_{\mathrm{top}}]$ and
     $[M_{\mathrm{bot}}, M_{\mathrm{top}}]$ using `mapsTo_innerTrap_Icc` (`BlockStochWindow.lean`).
5. **5e (Stochastic boundary remark in §6.3.4, lines 1512--1517)**: The remark claims that whenever
   $\max_{x \in [K_{2m}, K_{2m+1}]} g(x) \le K_{2m+4}$ and
   $\min_{x \in [K_{2m+3}, K_{2m+4}]} g(x) \ge K_{2m}$, one has $\beta_{21} = \beta_{23} = \beta_0$.
   For $m \ge 1$, the lower circulation index $\tau \le m$ can be strictly smaller than $m$, causing
   the supremum over $[K_{2\tau+1}, K_{2m+1}]$ in the $\beta_{21}$ condition to exceed
   $K_{2(m+r)}$ near $\beta_0$ and forcing $\beta_{21} > \beta_0$.
   - **Counterexample**: `Papers.arxiv_2208_08980.erratum_rem_stoch_m_pos_counterexample` on
     `erratumStochRemMap` ($m = 1, r = 2$), which satisfies `IsStochCirculationBlock`,
     `HasBlockCirculation`, and both range bounds on $[K_2, K_3]$ and $[K_5, K_6]$, yet has
     $\tau = 0 \neq 1$ and $\beta_{21}, \underline{\beta}_2 \ge 11 / 20 > 1 / 2 = \beta_0$.
   - **Repair (`Papers/arxiv_2208_08980/BlockStochWindow.lean`)**: Holds unconditionally in the
     paper's cited base case $m = 0, r = 2$ (`beta21_eq_and_beta23_eq_blockBetaZero_of_m0_r2`,
     where $\tau = 0, \theta = 1$ are automatic), and for general $m, r$ under the boundary-index
     hypotheses $\tau = m$ and $\theta = m + 1$ (`beta21_eq_and_beta23_eq_blockBetaZero`).

---

### 6. Numerical & Threshold Discrepancies in Example 1 (lines 700--718)

- **Source statement**: For $g = (f_{2.7})^2$ (`r = 27 / 10`), Example 1 states:
  1. $g(1/r) \approx 0.142$ (line 701);
  2. the minimum $x_{\min, 0.249}$ of $G(0.249, \cdot)$ on $(K_1, K_2)$ is $\approx 0.3387$
     (line 705);
  3. $\beta = 0.249$ belongs to the right-hand side of (2.2) for some $\delta > 0$
     and satisfies $\beta > \underline{\alpha}$ (lines 703, 714--718).
- **Disproof (`Papers/arxiv_2208_08980/RickerSquared.lean`)**:
  `Papers.arxiv_2208_08980.ricker27_errata_false_claims` proves all three claims false:
  1. $g(10 / 27) < 13 / 100$ (actual value $\approx 0.1265$);
  2. $\frac{\partial}{\partial x} G(249 / 1000, 3387 / 10000) > 0$, so $0.3387$ is not a critical
     point of $G(0.249, \cdot)$;
  3. For every admissible $(L, \delta)$ satisfying `IsFourEquilibriaMap` for $g$, the value
     $249 / 1000$ does not belong to `firstTrapSet` and satisfies
     $249 / 1000 < \underline{\alpha}_0 \le \underline{\alpha}$.
- **Repair (`Papers/arxiv_2208_08980/RickerSquared.lean`)**: Using $L = 17 / 10$ and $\delta = 0$,
  `ricker27_isFourEquilibriaMap`, `ricker27_isStochCirculationBlock`, `ricker27_underAlpha_eq`
  ($\underline{\alpha}_0 = \underline{\alpha} = 17 / 27$), and `ricker27_tendsto_isFixedPt_of_gt`
  establish deterministic stabilization and the `m = 0, r = 2` circulation-block structure for
  $(f_{2.7})^2$.

---

### 7. Derivative Bound & Sharp-Lipschitz Classification in Example 2 (lines 742--753)

- **Source statement**: For $g = (f_{3.5})^3$ (`r = 7 / 2`), Example 2 states:
  1. $|g'(K_{2i+1})| \le 15.62 = L$ and $L_{2i+1}^+ \le 15.62$ for $i = 0, \dots, 3$ (lines
     745--746);
  2. all intervals $(K_p, K_{p+1})$ ($p = 1, \dots, 7$) belong to the non-circulating block
     $\tilde{\mathcal{V}}$ (lines 748--750).
- **Disproof (`Papers/arxiv_2208_08980/RickerCubed.lean`)**:
  `Papers.arxiv_2208_08980.ricker35Cube_errata_false_claims` (combining
  `ricker35Cube_deriv_one`, `ricker35Cube_not_rightLip_one_le_1562_100`,
  `ricker35Cube_leftLip_K7`, and `ricker35Cube_rightLip_K7_gt_465_100`) establishes:
  1. At $K_5 = 1$, $g'(1) = (-5 / 2)^3 = -125 / 8 = -15.625$, so
     $|g'(1)| = 125 / 8 > 1562 / 100$ and no valid right Lipschitz constant on $(1, K_6)$ can
     satisfy $L_5^+ \le 1562 / 100$;
  2. At $K_7 \approx 2.8543$, the sharp left Lipschitz constant on $(K_6, K_7)$ satisfies
     $L_7^- \le 455 / 100$, whereas at $x = 3 > K_7$ the secant slope satisfies
     $(K_7 - g(3)) / (3 - K_7) > 465 / 100$. Consequently, under sharp one-sided Lipschitz
     constants, $L_7^- < L_7^+$ and therefore $3 \in I^-$ (`3 ∉ iPlusSet`), placing $g$ in a
     single circulation block with $m = 2, r = 2$ rather than pure $I^+$.
- **Repair (`Papers/arxiv_2208_08980/RickerCubed.lean`)**: With the exact constant $L = 125 / 8$,
  $L / (L + 1) = 125 / 133 < 94 / 100$:
  - Under sharp constants (`ricker35Lminus`, `ricker35Lplus`), `isCirculationBlock_ricker35Cube`
    ($m = 2, r = 2$) gives exact thresholds `blockBetaZero = blockBetaOne = 125 / 133 < 94 / 100`,
    and `ricker35Cube_tendsto_of_ge_94_100` proves global convergence for every control sequence
    in $[\alpha_*, \alpha^*] \subset [94 / 100, 1)$;
  - Under the uniform upper-bound choice $L_{2i+1}^+ = 125 / 8, L_{2i+1}^- = \top$
    (`isAdmissibleArbEquilibria_ricker35Cube_uniform`), $I^+ = \{0, 1, 2, 3\}$, $I^- = \emptyset$,
    `numCircBlocks = 0`, and `ricker35Cube_tendsto_odd_of_mem_rightBasin` establishes monotone
    stability on every right-hand basin $(K_{2i+1}, K_{2i+2})$ for $\alpha_n \ge 94 / 100$.

---

### Conventions & Numerical Notes

- **Control indexing ((1.2))**: The paper writes $x_{n+1} = g(x_n) -
  \alpha_{n+1}(g(x_n) - x_n)$ ($n \in \mathbb{N}_0$); `IsPBCSolution` and `pbcTraj` use
  zero-based control indexing $x_{n+1} = g(x_n) - \alpha_n (g(x_n) - x_n)$, so `α n` represents
  $\alpha_{n+1}$.
- **Transition-index fallback ((6.3) / (6.4), lines 1260--1277)**: When
  $\{j > i : j \in I^\mp\}$ is empty, `nextMinusIdx` and `nextPlusIdx` default to $\lfloor j_0 /
  2 \rfloor$ (`j₀ / 2`), ensuring every terminal block has positive length
  (`IntervalClassification.lean`).
- **Approximate decimal period-2 cycle in Example 3 (lines 818--823)**: For $\beta =
  29 / 50$ ($0.58$) in (4.1), the text approximates the inner period-2 cycle as
  $\{0.9749, 1.2755\}$; the exact rational coordinates proved in
  `two_cycles_infDerivExampleMap_at_29_div_50` (`Examples.lean`) are $\{39 / 40, 51 / 40\} =
  \{0.975, 1.275\}$, and the exact bifurcation threshold proved in `InfDerivExtras.lean` is
  $\beta_1 = 1 - 7\sqrt{2}/25 \in (604 / 1000, 6041 / 10000)$ (`blockBetaOne_infDerivExampleMap`,
  `blockBetaOne_infDerivExampleMap_bounds`).

## Source & Attribution

- **Title**: *Stabilizing multiple equilibria and cycles with noisy prediction-based control*
- **Author(s)**: Elena Braverman, Alexandra Rodkina
- **Copyright**: Copyright © 2022 Elena Braverman, Alexandra Rodkina (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.08980 (`arXiv:2208.08980v1`); DOI: https://doi.org/10.3934/dcdsb.2021281; Discrete Contin. Dyn. Syst. Ser. B, Vol. 27 (2022), no. 10, 5419-5446
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

- All declarations reside strictly inside `namespace Papers.arxiv_2208_08980` (exported by the Lake
  target `'Papers.arxiv_2208_08980'`) and are proved under **standard Lean axioms** (`propext`,
  `Classical.choice`, `Quot.sound`), with zero custom axioms and zero `sorry`s.
- Probability foundations reuse `PaperLib.Probability.Independence.IIDSample`
  (`ProbabilityTheory.IsIIDSample`) alongside `Mathlib`.
- All compiled theoretical definitions, assumptions, lemmas, propositions, theorems, remarks, and
  analytical examples (Example 1, Example 2, Example 3) are
  formalized across the 25 modules exported by `Papers/arxiv-2208.08980.lean`. Statement and
  numerical discrepancies in the preprint are documented with amended theorems and formalized
  counterexamples in `## Formalization Notes`.
- Empirical numerical simulation plots and visual bifurcation diagrams in Section 4
  (Fig. 3, Fig. 4, Fig. 6) are
  numerical illustrations rather than formal theorems; all analytical equilibrium, Lipschitz,
  threshold, period-2 cycle, and stabilization results for Example 1,
  Example 2, and Example 3 are formalized in `RickerSquared.lean`,
  `RickerCubedBounds.lean`, `RickerCubedEquilibria.lean`, `RickerCubed.lean`, `Examples.lean`, and
  `InfDerivExtras.lean`.

---

## Module Organization

Root entry point: `Papers/arxiv-2208.08980.lean`.

| Module | Sections / Labels Covered | Key Declarations |
|:--- |:--- |:--- |
| `Defs.lean` | §2.1 ((1.2), Assumption 1, Lemma 2.1, (2.1), Lemma 2.2) | `pbcMap`, `IsPBCSolution`, `pbcTraj`, `upperIco`, `upperIoo`, `IsFourEquilibriaMap`, `isFixedPt_of_tendsto_isPBCSolution`, `tendsto_sink_of_forall_mem_Ioo` |
| `FirstTrap.lean` | §2.2 & §6.1 (Lemma 2.3, (2.2), Lemma 2.4, Lemma 2.5, Remark 1, (2.3), Lemma 2.6, Note 1) | `firstTrapSet`, `alphaZero`, `nonempty_firstTrapSet`, `tendsto_K₁_of_mem_Ioo_firstTrap`, `tendsto_isFixedPt_of_or_cond`, `erratum1Map`, `erratum1_fourEquilibria_printed_unbounded_domain_false` |
| `AttractingSets.lean` | §2.3 & §6.1 ((2.4)--(2.9), Lemma 2.7) | `gMax`, `gMaxMin`, `HasTwoSidedOvershoot`, `lowerKappa`, `upperKappa`, `dSeq`, `cSeq`, `kZero`, `dLim`, `cLim`, `two_cycle_dLim_cLim_of_kZero_eq_top` |
| `FourEquilibriaDet.lean` | §2.3 & §6.1 (Lemma 2.8, (2.10), Lemma 2.9) | `underAlpha`, `IsFourEquilibriaMap.tendsto_isFixedPt_of_mem_Ioo_dLim_cLim`, `alphaZero_eq_underAlpha_iff_forall_kZero_lt_top` |
| `AlphaEstimation.lean` | §2.3 & §6.2 (Theorem 2.10, Remark 2, §6.2 $\underline{\alpha}_1$, Note 2) | `tendsto_isFixedPt_of_gt_underAlpha`, `underAlphaOne`, `underAlpha_le_underAlphaOne`, `tendsto_isFixedPt_of_gt_underAlphaOne`, `erratum2Map`, `erratum2_propseqcd_strict_claims_false` |
| `NoiseBorelCantelli.lean` | §2.4 (Assumption 2, (2.11), Lemma 2.11) | `IsBoundedIIDNoise`, `IsStochPBCSolution`, `stochPBCTraj`, `exists_moment_consecutive_ge`, `rademacherProductMeasure`, `clampedRademacherSeq`, `not_exists_moment_consecutive_ge_comonotonic_rademacher` |
| `FourEquilibriaStoch.lean` | §2.4 & §6.1 ((2.12), Theorem 2.12, Note 1) | `IsAdmissibleFourEqNoiseControl`, `prob_tendsto_isFixedPt_eq_one_of_stochPBC`, `stochWitnessMap`, `exists_fourEquilibriaStoch_witness` |
| `ArbitraryEquilibria.lean` | §3 ((3.1), Assumption 3, (3.3), Assumption 4, (3.4), (3.5), (3.6), Lemma 3.1, Note 3) | `IsArbEquilibriaMap`, `IsAdmissibleArbEquilibria`, `barL`, `iPlusSet`, `iMinusSet`, `tendsto_Ioo_of_mem_iMinusSet`, `tendsto_segIoo_of_mem_iPlusSet`, `erratum3Map`, `erratum_lem_comb_iib_counterexample`, `erratum_lem_comb_iic_counterexample` |
| `IntervalClassification.lean` | §6.3.1 ((6.3), (6.4), (6.5), (6.6)) | `nextMinusIdx`, `nextPlusIdx`, `blockBound`, `numCircBlocks`, `firstStageAlpha`, `mem_block_partition`, `tendsto_prefix_block`, `tendsto_tail_block` |
| `BlockEndpoints.lean` | §6.3.2 ((6.7), Assumption 5, (6.8), (6.9)) | `IsCirculationBlock`, `blockBetaZero`, `blockGMax`, `blockLowerKappa`, `blockUpperKappa`, `blockDSeq`, `blockCSeq`, `blockKZero`, `blockBetaOne` |
| `BlockAttracting.lean` | §6.3.2 (Remark 5) | `blockDCSeq_monotone_and_tendsto`, `mapsTo_blockDCSeq_and_lim`, `isPeriodicPt_two_of_blockKZero_eq_top`, `blockBetaOne_bounds`, `blockBetaZero_lt_blockBetaOne_iff`, `blockBetaOne_le_of_forall_kZero_lt_top` |
| `BlockDeterministic.lean` | §3 & §6.3.2--6.3.3 (Lemma 6.1, Theorem 3.2, Remark 4, Note 4) | `tendsto_of_gt_blockBetaOne`, `globalDetAlpha`, `exists_alphaStar_tendsto_arbEquilibria`, `IsInfiniteEquilibriaMap`, `erratum4Map`, `erratum4_even_equilibrium_overshoot_counterexample` |
| `BlockDetErrata.lean` | §3 (Theorem 3.2, Note 4 odd finite $K_{j_0}$) | `erratumOddTerminalMap`, `isAdmissibleArbEquilibria_erratumOddTerminalMap`, `erratum_thm_det_odd_finite_Ktop_counterexample` |
| `BlockCircIndices.lean` | §6.3.4 (Assumption 6, (6.10), Formalization note 5a) | `upperIcc`, `IsStochCirculationBlock`, `HasBlockCirculation`, `blockTau`, `blockTheta` |
| `BlockStochThresholds.lean` | §6.3.4 ($\beta_{21}$--$\beta_{24}$ & $\beta_3$ thresholds) | `beta21`..`beta24`, `underBeta2`, `barBeta2`, `HasActiveBeta2Window`, `beta3Set`, `beta3`, `rem_beta1234_bounds` |
| `BlockStochWindow.lean` | §6.3.4 (auxiliary inclusion, case-analysis, stochastic-boundary & $\beta_2/\beta_3$ remarks) | `blockLower_mem_Ioo_of_mem_beta2Window`, `mapsTo_innerTrap_Icc`, `beta21_eq_and_beta23_eq_blockBetaZero`, `beta21_eq_and_beta23_eq_blockBetaZero_of_m0_r2`, `beta3_bounds_of_nonempty`, `blockKZero_lt_top_of_gt_beta3` |
| `BlockStochErrata.lean` | §6.3.4 (Formalization notes 5a--5e) | `erratumBlockMap`, `erratum_tautheta_strict_gt_counterexample`, `erratum_rem_aux3_cSeq_one_counterexample`, `erratum_beta3Set_empty_counterexample`, `erratumCasesMap`, `erratum_rem_cases_inf_below_two_tau_counterexample`, `erratumStochRemMap`, `erratum_rem_stoch_m_pos_counterexample` |
| `BlockStochastic.lean` | §6.3.4 ($\beta_2/\beta_3$ remark, block noise control, Theorem 6.2) | `IsAdmissibleBlockNoiseControl`, `IsStochCirculationBlock.prob_tendsto_grid_eq_one_of_stochPBC`, `tendsto_grid_eq_of_underBeta2_eq_beta3` |
| `BlockStochWitness.lean` | §6.3.4 joint non-vacuity (Theorem 6.2) | `blockWitnessK`, `exists_isAdmissibleBlockNoiseControl_lt_beta3`, `exists_blockStoch_activeNoise_witness` |
| `Examples.lean` | §4 (Example 1, Example 2, Example 3, (4.1)) | `rickerMap`, `exists_fixedPts_rickerMap_sq_27_div_10`, `exists_fixedPts_rickerMap_sq_7_div_2`, `infDerivExampleMap`, `tendsto_slope_infDerivExampleMap_corners`, `two_cycles_infDerivExampleMap_at_29_div_50`, `blockKZero_eq_top_and_lt_blockBetaOne_infDerivExampleMap` |
| `RickerSquared.lean` | §4 & §6.3.4 (Example 1, stochastic boundary remark, Note 6) | `ricker27K₁`, `ricker27K₃`, `isFixedPt_ricker27_sq_iff`, `ricker27_isFourEquilibriaMap`, `ricker27_isStochCirculationBlock`, `ricker27_underAlpha_eq`, `ricker27_tendsto_isFixedPt_of_gt`, `ricker27_errata_false_claims` |
| `RickerCubedBounds.lean` | §4 (Example 2 analytic & derivative bounds) | `ricker35Deriv`, `hasDerivAt_ricker35Cube`, `ricker35Cube_deriv_eq_mul_div`, `strictAntiOn_ricker35_one_sub_mul`, `ricker35Cube_deriv_ge_on_one_107` |
| `RickerCubedEquilibria.lean` | §4 (Example 2 critical points, 7 fixed points, signs) | `ricker35C1`..`ricker35C7`, `ricker35K1`..`ricker35K7`, `isFixedPt_ricker35Cube_iff`, `ricker35Cube_gt_on_Ioo_0_K1`..`ricker35Cube_lt_on_Ioi_K7` |
| `RickerCubed.lean` | §4 (Example 2, Note 7) | `ricker35K`, `isArbEquilibriaMap_ricker35Cube`, `isCirculationBlock_ricker35Cube`, `ricker35Cube_blockBetaOne_eq`, `ricker35Cube_tendsto_of_ge_94_100`, `isAdmissibleArbEquilibria_ricker35Cube_uniform`, `ricker35Cube_leftLip_K1_gt_300`, `ricker35Cube_errata_false_claims` |
| `InfDerivExtras.lean` | §4 (Example 3, (4.1) exact $\beta_1$, 2-cycles & stochastic window) | `infDerivBetaCrit`, `two_cycle_infDerivExampleMap_at_betaCrit`, `exists_two_distinct_two_cycles_infDerivExampleMap`, `blockBetaOne_infDerivExampleMap`, `isStochCirculationBlock_infDerivExampleMap`, `infDeriv_beta2_and_activeWindow`, `infDeriv_beta3_and_activeNoise`, `infDerivExampleMap_prob_tendsto_eq_one_of_stochPBC` |

---

## Main Results & Intended-Domain Witnesses

- **Four-equilibria deterministic stabilization (Theorem 2.10, §6.2 $\underline{\alpha}_1$)**:
  `IsFourEquilibriaMap.tendsto_isFixedPt_of_gt_underAlpha` and
  `IsFourEquilibriaMap.tendsto_isFixedPt_of_gt_underAlphaOne` (`AlphaEstimation.lean`).
- **Four-equilibria stochastic stabilization (Theorem 2.12)**:
  `IsFourEquilibriaMap.prob_tendsto_isFixedPt_eq_one_of_stochPBC` (`FourEquilibriaStoch.lean`),
  instantiated jointly in the active-noise regime $\alpha < \underline{\alpha}$ by
  `exists_fourEquilibriaStoch_witness`.
- **Arbitrary-equilibria & infinite-grid deterministic stabilization (Theorem 3.2,
  Remark 4)**: `exists_alphaStar_tendsto_arbEquilibria` and
  `IsInfiniteEquilibriaMap.exists_alphaStar_tendsto_subinterval` (`BlockDeterministic.lean`).
- **Circulation-block stochastic stabilization (Theorem 6.2)**:
  `IsStochCirculationBlock.prob_tendsto_grid_eq_one_of_stochPBC` (`BlockStochastic.lean`),
  instantiated jointly in the active-noise regime $\underline{\beta}_2 < \beta_3$ with
  $\alpha < \beta_3$ by `exists_blockStoch_activeNoise_witness` (`BlockStochWitness.lean`) and on
  the Section 4 infinite-derivative example by `infDerivExampleMap_prob_tendsto_eq_one_of_stochPBC`
  (`InfDerivExtras.lean`).
- **Section 4 analytical examples (Example 1, Example 2, Example 3)**:
  complete fixed-point, one-sided Lipschitz, threshold, and stabilization analyses in
  `RickerSquared.lean`, `RickerCubed.lean`, `Examples.lean`, and `InfDerivExtras.lean`.

---

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2208_08980'
lake exe axioms --module 'Papers.arxiv_2208_08980'
```
