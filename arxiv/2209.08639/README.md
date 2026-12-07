# Formalization of `arXiv:2209.08639` — *Distributionally Robust Trading Strategies for Renewable Energy Producers*

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Paper**: Pierre Pinson, *Distributionally Robust Trading Strategies for Renewable Energy
  Producers* ([`arXiv:2209.08639v3`](https://arxiv.org/abs/2209.08639v3))
- **Root module**: `Papers/arxiv_2209_08639.lean` (`Papers.arxiv_2209_08639`)
- **Supporting probability infrastructure**: `PaperLib/Probability/Cdf/{Basic,Distortion}.lean`
  and `TauCeti/Probability/{Cdf,Quantile}.lean`
- **Axioms**: Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no
  `sorry` or custom axioms.

## Formalization Notes

The notes below record minor formula and prose discrepancies identified while formalizing Pierre
Pinson, *Distributionally Robust Trading Strategies for Renewable Energy Producers*
([`arXiv:2209.08639v3`](https://arxiv.org/abs/2209.08639v3)), together with machine-checked
counterexamples and the amended statements proved in Lean 4. None of these items alters the
paper's main analytical optimization formulas (Proposition 1, Theorem 1, Corollary 1, Theorem 2,
and Corollary 2) on the normalized opportunity cost $\mathcal{L}$.

---

### 1. Unmultiplied Penalty Equalities in Equations (3a)–(3b)

- **Location (`arXiv:2209.08639v3`)**: Section II-B, Definition 2, equations (3a)–(3b)
  (`main.tex`, lines 209–213).
- **Note**: Equation (1b) defines the two-price effective balancing price as
  $\tilde{\pi}_b = \pi_b$ when $(\omega - y) s_L > 0$ and $\tilde{\pi}_b = \pi_s$ when
  $(\omega - y) s_L \le 0$, with the prose at `main.tex` line 194 setting aside the zero-imbalance
  case $s_L = 0$. Equations (3a)–(3b) then write the overage and underage penalties as chained
  equalities
  $$\pi_o = (\pi_s - \tilde{\pi}_b) = (\pi_s - \pi_b)\,\mathbf{1}_{\{s_L \ge 0\}}, \qquad
    \pi_u = (\tilde{\pi}_b - \pi_s) = (\pi_b - \pi_s)\,\mathbf{1}_{\{s_L < 0\}}.$$
  Even under $s_L \neq 0$ and the market price inequalities (2a)–(2b), these unmultiplied equalities
  hold only when the producer's imbalance contributes to the system imbalance
  ($(\omega - y) s_L > 0$): whenever $s_L > 0$ and $\omega \le y$ (so $(\omega - y) s_L \le 0$),
  equation (1b) yields $\tilde{\pi}_b = \pi_s$ and $\pi_s - \tilde{\pi}_b = 0$, whereas
  $(\pi_s - \pi_b)\,\mathbf{1}_{\{s_L \ge 0\}} = \pi_s - \pi_b \neq 0$ whenever
  $\pi_s \neq \pi_b$. Symmetrically, whenever $s_L < 0$ and $y \le \omega$,
  $\tilde{\pi}_b - \pi_s = 0$ whereas $(\pi_b - \pi_s)\,\mathbf{1}_{\{s_L < 0\}} = \pi_b - \pi_s \neq 0$.
  The intended equivalence applies after multiplying by the positive-part deviations
  $(\omega - y)_+$ and $(y - \omega)_+$ in equation (8).
- **Lean counterexamples**: `Papers.arxiv_2209_08639.overagePenalty_pos_ne_sub_effectiveBalancingPrice`,
  `Papers.arxiv_2209_08639.underagePenalty_neg_ne_sub_effectiveBalancingPrice`, and
  `Papers.arxiv_2209_08639.exists_penalty_ne_sub_effectiveBalancingPrice` (exhibiting
  $s_L = 1, \pi_s = 10, \pi_b = 9, y = 3/5, \omega = 2/5$ and
  $s_L = -1, \pi_s = 10, \pi_b = 11, y = 2/5, \omega = 3/5$) in
  `Papers/arxiv_2209_08639/Market.lean`.
- **Amended statements**: `Papers.arxiv_2209_08639.neg_producerRevenue_eq` holds unconditionally
  for all real parameters using $\tilde{\pi}_b$, and
  `Papers.arxiv_2209_08639.neg_producerRevenue_eq_penalties` proves the exact reduction to
  $\pi_o (\omega - y)_+ + \pi_u (y - \omega)_+$ for every $s_L \neq 0$.

---

### 2. Typographical Exponent Placement in Upper Double-Power Operator (Equation (13a))

- **Location (`arXiv:2209.08639v3`)**: Section III-A, Definition 6, equation (13a)
  (`main.tex`, line 344).
- **Note**: Equation (13a) prints the upper double-power deformation operator as
  $$\overline{\mathcal{O}}_\rho(F_\omega) = \left(1 - \left(1 - F_\omega^{\frac{1}{1-\rho}}\right)\right)^{1-\rho}.$$
  Because $1 - (1 - u) = u$, the inner expression reduces algebraically to
  $F_\omega^{\frac{1}{1-\rho}}$, and raising to the power $1 - \rho$ yields $F_\omega$ identically
  for every $\rho \in [0, 1)$ and $F_\omega \ge 0$. Consequently, the literal expression in (13a)
  is independent of $\rho$ and does not converge to the Heaviside step function $H(0)$ as
  $\rho \to 1^-$ (as required by the robustness axiom of Definition 5 and illustrated in Figure 1).
  The intended survival-dual partner of $\underline{\mathcal{O}}_\rho(u) = 1 - (1 - u^{\frac{1}{1-\rho}})^{1-\rho}$
  places the exponent $\frac{1}{1-\rho}$ on $(1 - F_\omega)$:
  $$\overline{\mathcal{O}}_\rho(F_\omega) = \left(1 - (1 - F_\omega)^{\frac{1}{1-\rho}}\right)^{1-\rho}.$$
  Notably, the literal expression in (13a) coincides with the composition
  $\overline{\mathcal{O}}_\rho(\underline{\mathcal{O}}_\rho(F_\omega)) = F_\omega$, reflecting the
  fact that the repaired upper and lower double-power distortions are exact inverses on $[0, 1]$.
- **Lean counterexamples**: `Papers.arxiv_2209_08639.doublePowerUpperLiteral_eq_self` and
  `Papers.arxiv_2209_08639.not_tendsto_doublePowerUpperLiteral` in
  `Papers/arxiv_2209_08639/Deformation.lean`.
- **Formalized statement**: `Papers.arxiv_2209_08639.doublePowerUpper` and
  `Papers.arxiv_2209_08639.isDeformationOperatorPair_doublePower` in
  `Papers/arxiv_2209_08639/Deformation.lean`, together with the inverse laws
  `Papers.arxiv_2209_08639.doublePowerUpper_doublePowerLower` and
  `Papers.arxiv_2209_08639.doublePowerLower_doublePowerUpper`.

---

### 3. Reflection Duality vs. Pointwise Vertical Symmetry of Double-Power Deformations

- **Location (`arXiv:2209.08639v3`)**: Section III-A, prose immediately following Definition 6
  (`main.tex`, line 351).
- **Note**: The commentary after Definition 6 states that the double-power deformation
  operator satisfies $\overline{F}_\omega(x) - F_\omega(x) = F_\omega(x) - \underline{F}_\omega(x)$
  for all $x \in [0, 1]$ and
  $\underline{F}_\omega^{-1}(p) - F_\omega^{-1}(p) = F_\omega^{-1}(p) - \overline{F}_\omega^{-1}(p)$
  for all $p \in [0, 1]$. For $\rho \in (0, 1)$, pointwise vertical equidistance cannot hold
  simultaneously with unit-interval preservation near $F_\omega(x) \in \{0, 1\}$ (as visible in
  Figure 1): for instance, at $\rho = 1/2$ and $u = F_\omega(x) = 1/4$ (attained at $x = 1/4$ for
  the standard uniform CDF on $[0, 1]$),
  $$\overline{\mathcal{O}}_{1/2}(1/4) - 1/4 = \frac{\sqrt{7} - 1}{4}, \qquad
    1/4 - \underline{\mathcal{O}}_{1/2}(1/4) = \frac{\sqrt{15} - 3}{4},$$
  which are unequal. Instead, the double-power pair satisfies exact survival/reflection symmetry
  $\overline{\mathcal{O}}_\rho(1 - u) = 1 - \underline{\mathcal{O}}_\rho(u)$ for all $u$ (and hence
  vertical equidistance at the median level $u = 1/2$).
- **Lean counterexample**: `Papers.arxiv_2209_08639.doublePower_not_pointwise_symm` in
  `Papers/arxiv_2209_08639/Deformation.lean`.
- **Amended statements**: `Papers.arxiv_2209_08639.doublePower_reflection_symm`
  ($\overline{\mathcal{O}}_\rho(1 - u) = 1 - \underline{\mathcal{O}}_\rho(u)$) and
  `Papers.arxiv_2209_08639.doublePower_midpoint_symm`
  ($\overline{\mathcal{O}}_\rho(1/2) - 1/2 = 1/2 - \underline{\mathcal{O}}_\rho(1/2)$) in
  `Papers/arxiv_2209_08639/Deformation.lean`.

---

### 4. Sign of Forward-Revenue Shift in Remark 2 (`main.tex`, lines 394–395)

- **Location (`arXiv:2209.08639v3`)**: Section III-A, Remark 2 (`main.tex`, lines 394–395; cross-referenced
  in Remark 1, line 306).
- **Note**: Remark 2 defines the worst-case distribution $F^{\mathrm{ws}}$ for the
  normalized opportunity cost $\mathcal{L}$ over an FSD-ambiguity set $[\underline{F}_\omega, \overline{F}_\omega]$
  and remarks that one obtains the same worst-case distribution whether or not the forward-revenue
  term $-\pi_s \omega$ from equations (7)–(8) is retained, writing that shifting the right part of the
  distribution to the right (from $\hat{F}_\omega$ to $\underline{F}_\omega$) minimizes potential
  revenue $\pi_s \omega$ while maximizing overage costs. Because $\underline{F}_\omega \le \hat{F}_\omega$
  stochastically dominates $\hat{F}_\omega$, shifting probability mass to the right increases
  $\mathbb{E}[\omega]$ (and hence increases $\pi_s \mathbb{E}[\omega]$ when $\pi_s > 0$, decreasing
  $-\pi_s \mathbb{E}[\omega]$). When $0 < \pi_b < \pi_s$ in the long state, negated producer revenue
  $-\mathcal{R}(y, \omega, \pi_s, \pi_b)$ has negative slope $-\pi_b < 0$ for $\omega > y$, so maximizing
  expected negated revenue pushes probability mass toward $0$ ($\overline{F}_\omega$) everywhere rather
  than toward $1$ ($\underline{F}_\omega$) above the quantile.
- **Lean counterexamples**: `Papers.arxiv_2209_08639.integral_id_le_of_cdf_le` and
  `Papers.arxiv_2209_08639.worstCaseMeasure_not_max_neg_revenue` in
  `Papers/arxiv_2209_08639/DistributionallyRobust.lean` (exhibiting $\underline{F}_\omega = U[1/4, 1]$,
  $\overline{F}_\omega = U[0, 3/4]$, $\hat{\tau} = 1/2$, $\pi_s = 10$, and balancing prices
  $\pi_b \in \{9, 11\}$, where $\overline{F}_\omega$ yields strictly higher expected negated revenue
  at $y^*$ than $F^{\mathrm{ws}}$).
- **Formalized statement**: For the normalized opportunity cost $\mathcal{L}(y, \omega, \tau)$ in
  Definition 4 (`eq:DRnews1`) and Theorem 1 (`theo:DRBnewsvendor1`), $F^{\mathrm{ws}}$ is the exact
  worst-case distribution at $y^*$, proved in
  `Papers.arxiv_2209_08639.expectedBernoulliLoss_le_worstCaseMeasure_at_opt`,
  `Papers.arxiv_2209_08639.fsdWorstCaseLoss_at_opt`, and
  `Papers.arxiv_2209_08639.isMinOn_fsdWorstCaseLoss_yStarFsd` in
  `Papers/arxiv_2209_08639/FsdRobust.lean`.

## Source & Attribution

- **Title**: *Distributionally Robust Trading Strategies for Renewable Energy Producers*
- **Author(s)**: Pierre Pinson
- **Source**: [https://arxiv.org/abs/2209.08639](https://arxiv.org/abs/2209.08639) (formalized
  version: [`arXiv:2209.08639v3`](https://arxiv.org/abs/2209.08639v3), 2023-01-29)
- **Copyright**: Copyright © 2022 Pierre Pinson (retained by the original author(s) / copyright
  holder(s) under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/)
  ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 subject to its
  disclaimer of warranties and limitation of liability (Section 5 of
  [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2209_08639.lean` and
  `Papers/arxiv_2209_08639/*.lean`) and accompanying `README.md` files are a
  modified, adapted work generated autonomously by AI from the source preprint: informal
  definitions, propositions, theorems, corollaries, and proofs were translated into Lean 4
  declarations with machine-checked proofs (and formalization notes recorded in `## Formalization Notes`).
  Nothing in this formalization implies endorsement by, or affiliation with, the original author or
  copyright holders.

## Mathematical Scope

This formalization covers all analytical definitions, optimization models, closed-form theorems,
corollaries, appendix proofs, and evaluation formulas in `arXiv:2209.08639v3`:

1. **Two-price electricity market settlement & Bernoulli newsvendor model (`Market.lean`)**:
   Formalizes the two-price effective balancing price, producer revenue, overage/underage penalties,
   exact algebraic reduction to normalized opportunity cost, the price-taker independence reduction
   for `MeasureTheory.Measure` and `ProbabilityTheory.bernoulliMeasure`, density and Cavalieri CDF
   integral representations, convexity, Leibniz-rule differentiability at atom-free points, and
   Proposition 1 (`isMinOn_expectedBernoulliLoss_quantile`, `isMinOn_integral_bernoulliLoss_quantile`,
   and uniqueness under strict CDF monotonicity).
2. **CDF deformation operators & double-power distortions (`Deformation.lean`)**:
   Formalizes endpoint Heaviside CDFs, abstract upper/lower deformation operator pairs
   (`IsDeformationOperatorPair`) with general quantile convergence to $0$ and $1$ as $\rho \to 1^-$,
   and the repaired double-power distortion operators (`doublePowerUpper`, `doublePowerLower`)
   together with survival duality, inverse quantile laws, monotonicity in $\rho$, and robustness
   limits.
3. **FSD and Bernoulli ambiguity sets (`AmbiguitySets.lean`)**:
   Formalizes first-order stochastic dominance ambiguity sets (`fsdAmbiguitySet`), the piecewise
   worst-case cumulative distribution and Lebesgue–Stieltjes measure (`worstCaseCdf`,
   `worstCaseMeasure`), and both uniform (`uniformTauBall`) and level-adjusted
   (`levelAdjustedTauBall`) interval ambiguity sets for the Bernoulli success probability.
4. **Distributionally robust closed-form solutions & limiting cases
   (`FsdRobust.lean`, `BernoulliRobust.lean`)**:
   Proves Theorem 1 (`isMinOn_fsdWorstCaseLoss_yStarFsd`, including exact saddle-point attainment by
   `worstCaseMeasure` for arbitrary probability measures on $[0, 1]$ without density assumptions),
   Corollary 1 (`tendsto_yStarFsd_deformation`, `tendsto_doublePowerFsdSolution`), Theorem 2
   (`isMinOn_bernoulliWorstCaseLoss_yStarBernoulli` for general integrable laws and
   `isMinOn_bernoulliWorstCaseLoss_yStarBernoulli_of_support_Icc` for all
   $[\underline{\tau}, \overline{\tau}] \subseteq [0, 1]$ on $[0, 1]$-supported laws, plus
   uniqueness `eq_yStarBernoulli_of_isMinOn_bernoulliWorstCaseLoss`), and Corollary 2
   (`isMinOn_bernoulliWorstCaseLoss_robust` and finite-radius saturation for both uniform and
   level-adjusted balls).
5. **Evaluation metrics & `Beta(2, 6)` benchmark (`Evaluation.lean`,
   `DistributionallyRobust.lean`)**:
   Formalizes the simulation improvement ratio $\gamma$ (`improvementRatio`), oracle regret
   (`regret`), cumulative regret difference (`cumRegretDiff`), and advantage ratio
   (`advantageRatio`), and verifies the `Beta(2, 6)` benchmark law (`ProbabilityTheory.betaMeasure 2 6`)
   with exact expectation $1/4$, closed-form CDF $1 - (1 - x)^6 (1 + 6x)$, exact value $4547/8192$
   at $1/4$, and concrete witnesses inhabiting Proposition 1, Theorem 1, and all three Figure 2
   regimes of Theorem 2. Empirical Monte Carlo sampling ($N = 10^7$ random replicates in Section 4)
   and the proprietary 731-day French wind farm dataset in Section 5 are numerical experiments
   outside deductive scope.

## Paper-to-Lean Correspondence

| Paper Item (`arXiv:2209.08639v3`) | Primary Lean Module(s) | Key Declarations |
|:--- |:--- |:--- |
| Sec. II-B, Def. 1 (`eq:revenue`) | `Papers/arxiv_2209_08639/Market.lean` | `Papers.arxiv_2209_08639.effectiveBalancingPrice`, `Papers.arxiv_2209_08639.producerRevenue`, `Papers.arxiv_2209_08639.producerRevenue_zero_systemLength` |
| Sec. II-B, Def. 2 (`eq:overage`, `eq:underage`) & eqs. (4)–(9) (`eq:scaledopcost`) | `Papers/arxiv_2209_08639/Market.lean` | `Papers.arxiv_2209_08639.overagePenalty`, `Papers.arxiv_2209_08639.underagePenalty`, `Papers.arxiv_2209_08639.neg_producerRevenue_eq`, `Papers.arxiv_2209_08639.neg_producerRevenue_eq_penalties`, `Papers.arxiv_2209_08639.penaltyRatio`, `Papers.arxiv_2209_08639.scaledOpportunityCost`, `Papers.arxiv_2209_08639.scaledOpportunityCost_eq_bernoulliLoss` |
| Sec. II-B, Assumption 1 (A1–A2) & Def. 3 (`eq:Bernnews`, `eq:scaledopcost2`) | `Papers/arxiv_2209_08639/Market.lean` | `Papers.arxiv_2209_08639.bernoulliLoss`, `Papers.arxiv_2209_08639.expectedBernoulliLoss`, `Papers.arxiv_2209_08639.integral_bernoulliLoss_eq_expectedBernoulliLoss`, `Papers.arxiv_2209_08639.expectedBernoulliLoss_eq_integral_density`, `Papers.arxiv_2209_08639.expectedBernoulliLoss_eq_integral_cdf` |
| Sec. II-B, Proposition 1 (`prop:Bnewsvendor`) & App. A (`app:proofnewsvendor`) | `Papers/arxiv_2209_08639/Market.lean` | `Papers.arxiv_2209_08639.convexOn_expectedBernoulliLoss`, `Papers.arxiv_2209_08639.hasDerivAt_expectedBernoulliLoss`, `Papers.arxiv_2209_08639.isMinOn_expectedBernoulliLoss_iff`, `Papers.arxiv_2209_08639.isMinOn_expectedBernoulliLoss_quantile`, `Papers.arxiv_2209_08639.isMinOn_integral_bernoulliLoss_quantile`, `Papers.arxiv_2209_08639.eq_quantile_of_isMinOn_expectedBernoulliLoss` |
| Sec. III-A, Def. 5 (`def:deformationoperators`) & Def. 6 (double-power) | `Papers/arxiv_2209_08639/Deformation.lean` | `Papers.arxiv_2209_08639.heaviside`, `Papers.arxiv_2209_08639.IsDeformationOperatorPair`, `Papers.arxiv_2209_08639.doublePowerUpper`, `Papers.arxiv_2209_08639.doublePowerLower`, `Papers.arxiv_2209_08639.doublePowerUpperOp`, `Papers.arxiv_2209_08639.doublePowerLowerOp`, `Papers.arxiv_2209_08639.isDeformationOperatorPair_doublePower`, `Papers.arxiv_2209_08639.distortionQuantile_doublePowerUpper`, `Papers.arxiv_2209_08639.distortionQuantile_doublePowerLower`, `Papers.arxiv_2209_08639.genInvCdf_doublePowerUpperOp`, `Papers.arxiv_2209_08639.genInvCdf_doublePowerLowerOp` |
| Sec. III-A, Def. 4 (`eq:DRnews1`), Def. 7 (FSD set), Remark 2 | `Papers/arxiv_2209_08639/AmbiguitySets.lean`, `Papers/arxiv_2209_08639/FsdRobust.lean` | `Papers.arxiv_2209_08639.fsdAmbiguitySet`, `Papers.arxiv_2209_08639.worstCaseCdf`, `Papers.arxiv_2209_08639.worstCaseMeasure`, `Papers.arxiv_2209_08639.worstCaseMeasure_mem_fsdAmbiguitySet`, `Papers.arxiv_2209_08639.fsdWorstCaseLoss` |
| Sec. III-A, Theorem 1 (`theo:DRBnewsvendor1`, `eq:DROsol1`) | `Papers/arxiv_2209_08639/FsdRobust.lean` | `Papers.arxiv_2209_08639.yStarFsd`, `Papers.arxiv_2209_08639.expectedBernoulliLoss_le_worstCaseMeasure_at_opt`, `Papers.arxiv_2209_08639.fsdWorstCaseLoss_at_opt`, `Papers.arxiv_2209_08639.isMinOn_fsdWorstCaseLoss_yStarFsd`, `Papers.arxiv_2209_08639.doublePowerFsdSolution`, `Papers.arxiv_2209_08639.isMinOn_fsdWorstCaseLoss_doublePower` |
| Sec. III-A, Corollary 1 (`corr:robnewsvendor1`) & App. B (`app:proofrobustnewsvendor1`) | `Papers/arxiv_2209_08639/Deformation.lean`, `Papers/arxiv_2209_08639/FsdRobust.lean` | `Papers.arxiv_2209_08639.IsDeformationOperatorPair.apply_hi_eq_zero_of_lt`, `Papers.arxiv_2209_08639.IsDeformationOperatorPair.apply_lo_eq_one_of_le`, `Papers.arxiv_2209_08639.IsDeformationOperatorPair.tendsto_genInvCdf_hi`, `Papers.arxiv_2209_08639.IsDeformationOperatorPair.tendsto_genInvCdf_lo`, `Papers.arxiv_2209_08639.tendsto_yStarFsd_deformation`, `Papers.arxiv_2209_08639.tendsto_doublePowerFsdSolution`, `Papers.arxiv_2209_08639.genInvCdf_uniformUnit` |
| Sec. III-B, Def. 8 (uniform & level-adjusted balls) & Def. 9 (`eq:DRnews2`) | `Papers/arxiv_2209_08639/AmbiguitySets.lean`, `Papers/arxiv_2209_08639/BernoulliRobust.lean` | `Papers.arxiv_2209_08639.uniformTauBall`, `Papers.arxiv_2209_08639.levelAdjustedRadius`, `Papers.arxiv_2209_08639.levelAdjustedTauBall`, `Papers.arxiv_2209_08639.bernoulliWorstCaseLoss`, `Papers.arxiv_2209_08639.bernoulliWorstCaseLoss_eq_ite` |
| Sec. III-B, Theorem 2 (`theo:DRBnewsvendor2`, `eq:DROsol2`) & App. C (`app:proofDRnewsvendor2`) | `Papers/arxiv_2209_08639/BernoulliRobust.lean` | `Papers.arxiv_2209_08639.yStarBernoulli`, `Papers.arxiv_2209_08639.yStarBernoulli_eq_indicator_sum`, `Papers.arxiv_2209_08639.isMinOn_bernoulliWorstCaseLoss_yStarBernoulli`, `Papers.arxiv_2209_08639.isMinOn_bernoulliWorstCaseLoss_yStarBernoulli_of_support_Icc`, `Papers.arxiv_2209_08639.isMinOn_bernoulliWorstCaseLoss_uniformTauBall`, `Papers.arxiv_2209_08639.isMinOn_bernoulliWorstCaseLoss_levelAdjustedTauBall`, `Papers.arxiv_2209_08639.eq_yStarBernoulli_of_isMinOn_bernoulliWorstCaseLoss` |
| Sec. III-B, Corollary 2 (`corr:robnewsvendor2`) & App. D (`app:proofrobustnewsvendor2`) | `Papers/arxiv_2209_08639/BernoulliRobust.lean` | `Papers.arxiv_2209_08639.isMinOn_bernoulliWorstCaseLoss_robust`, `Papers.arxiv_2209_08639.yStarBernoulli_zero_one`, `Papers.arxiv_2209_08639.uniformTauBall_worstCase_eq_robust`, `Papers.arxiv_2209_08639.levelAdjustedTauBall_worstCase_eq_robust`, `Papers.arxiv_2209_08639.yStarBernoulli_uniformTauBall_zero`, `Papers.arxiv_2209_08639.yStarBernoulli_levelAdjustedTauBall_zero` |
| Sec. III-B (Fig. 2), Sec. IV & Sec. V (metrics & `Beta(2, 6)` benchmark) | `Papers/arxiv_2209_08639/Evaluation.lean`, `Papers/arxiv_2209_08639/DistributionallyRobust.lean` | `Papers.arxiv_2209_08639.improvementRatio`, `Papers.arxiv_2209_08639.regret`, `Papers.arxiv_2209_08639.cumRegretDiff`, `Papers.arxiv_2209_08639.advantageRatio`, `Papers.arxiv_2209_08639.integral_id_betaTwoSix`, `Papers.arxiv_2209_08639.cdf_betaTwoSix_quarter`, `Papers.arxiv_2209_08639.betaTwoSix_theo2_uniform_panelA_witness`, `Papers.arxiv_2209_08639.betaTwoSix_theo2_uniform_panelB_witness`, `Papers.arxiv_2209_08639.betaTwoSix_theo2_uniform_panelC_witness` |

## Building

```bash
lake build
```
