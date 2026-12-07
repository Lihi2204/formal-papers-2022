# Equitable Continuous Organizations with Self-Assessed Valuations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Equitable Continuous Organizations with Self-Assessed Valuations* (`arXiv:2203.10644v1`) by Howard Heaton and Sam Green, verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

1. **Appendix A.2, Lemma A.1(1) (`lemma: allocative-curve-formulas`, Equation (17), `arXiv:2203.10644v1`)**:
   - **Source location**: `arXiv_v1.tex`, lines 1246–1250 (statement) and lines 1295–1312 (proof Steps 1–2).
   - **Note**: For a linear bonding curve $p(s) = k s$ ($k > 0$), assessment $a \ge 0$, tax rate $\tau \in (0, 1)$, and share supply $s \ge 0$, Lemma A.1(1) states that for every burn transaction $x \in [-s, 0)$, the reward $|m| = -m$ satisfies
     $$|m| \ge \frac{\theta}{1 + \tau k s}\max\!\left(0,\; s|x| - \frac{x^2}{\max(2, 1 + \tau k s)}\right), \qquad \theta = (1 - \tau + \tau a)k.$$
     In Step 1–2 of the proof, the remainder of $\ln(1 + \xi)$ at $\xi = 0$ is expanded without the $(1 + \eta)^3$ denominator of the Lagrange remainder, leading to the inequality $m \le \theta\left[\frac{sx}{1 + \tau k s} + \frac{x^2}{(1 + \tau k s)^2}\right]$ for all $x \in [-s, 0)$. Setting $\xi = \frac{\tau k x}{1 + \tau k s} \in (-1, 0)$, this inequality is equivalent to $\ln(1 + \xi) \ge \xi - \xi^2$, which holds for $\xi \in [-1/2, 0]$ (indeed for $\xi \in [\xi^*, 0]$ where $\xi^* \approx -0.6838$) but fails as $\xi \to -1^+$ since $\ln(1 + \xi) \to -\infty$. Consequently, when $\tau k s > 1$ and $x$ approaches $-s$, the bound with $\max(2, 1 + \tau k s)$ overestimates $|m|$.
   - **Machine-checked counterexample**: `Papers.arxiv_2203_10644.lemma_A1_burn_bound_counterexample` in `Papers/arxiv_2203_10644/ErrataCounterexamples.lean` verifies that for $s = 1$, $a = 0$, $\tau = 9/10$, $k = 10$, and $x = -1 \in [-s, 0)$, all standing and local hypotheses of Lemma A.1(1) hold while
     $$|m| = \frac{1}{9}\left(1 - \frac{\ln 10}{9}\right) < \frac{7}{81} < \frac{9}{100} = \frac{\theta}{1 + \tau k s}\max\!\left(0,\; s|x| - \frac{x^2}{\max(2, 1 + \tau k s)}\right).$$
   - **Amended statements formalized**:
     - `Papers.arxiv_2203_10644.linear_allocative_burn_reward_unconditional_bound` (`Papers/arxiv_2203_10644/LinearBounds.lean`): proves the unconditional lower bound from Equation (25),
       $$|m| \ge \frac{\theta}{1 + \tau k s}\left(s|x| - \frac{x^2}{2}\right),$$
       for all $x \in [-s, 0)$, together with strict monotonicity as $x$ decreases on $[-s, 0]$ (`burn_unconditional_bound_antiOn`).
     - `Papers.arxiv_2203_10644.linear_allocative_burn_reward_sharp_bound` (`Papers/arxiv_2203_10644/LinearBounds.lean`): proves Equation (17) in the regime $\frac{\tau k |x|}{1 + \tau k s} \le \frac{1}{2}$ (which holds automatically for all $x \in [-s, 0)$ whenever $\tau k s \le 1$), together with monotonicity on $[-s, 0]$ (`burn_sharp_bound_antiOn`).

## Source & Attribution

- **Title**: *Equitable Continuous Organizations with Self-Assessed Valuations*
- **Author(s)**: Howard Heaton, Sam Green
- **Copyright**: Copyright © 2022 Howard Heaton, Sam Green (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.10644 (`arXiv:2203.10644`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

This formalization covers all mathematical definitions, equations, algorithms, comparative-statics properties, and analytical lemmas/theorems in `arXiv:2203.10644v1` (Sections 2–3 and Appendix A.1–A.2) under standard Lean axioms:

- **Bonding curves & efficiency (Section 2)**: Continuous, strictly increasing price curves $p : [0, \infty) \to \mathbb{R}$ with $p(0) = 0$ (`BondingCurve`), linear and power bonding curves (`linearBondingCurve`, `powerBondingCurve`), integral mint/burn pricing $m = \int_s^{s+x} p(\zeta)\,\mathrm{d}\zeta$ (`tradeAmount`), invertibility for divergent curves (`existsUnique_mint_of_tendsto_atTop`), $e$-investment efficiency (`IsInvestmentEfficient`), and $\varepsilon$-allocative efficiency (`IsAllocativeEfficient`).
- **Allocative curves & ECO mechanisms (Section 3 & Appendix A.1)**: Axiomatic allocative curves (`IsAllocativeCurve`), the tax-rate efficiency trade-off (`efficiency_of_allocative_curve`), the explicit allocative curve family $q(s; a, \tau, p) = \frac{(1 - \tau + \tau a)p(s)}{1 + \tau p(s)}$ (`allocativeCurveFn`, `allocativeCurve`, `allocativeCurveFn_isAllocativeCurve`), asymptotic limit $a + (1 - \tau)/\tau$ for linear base curves (`tendsto_allocativeCurve_linear_atTop`), comparative statics in assessment $a$ and tax rate $\tau$ (`allocativeCurveFn_strictMono_assessment`, `abs_allocativeCurveFn_sub_assessment`, `allocativeCurveFn_strictAnti_tax`), ECO mint/burn state transitions (`mintStep`, `burnStep`), investor utility maximization at $a = 0$ (`investor_utility_maximized_at_zero`), and sandwich-attack loss under price-lowering assessments (`sandwich_attack_loss`).
- **Linear bonding curve mint/burn bounds (Appendix A.2)**: Exact logarithmic trade formula (`linear_allocative_tradeAmount_eq_log`), lower bound on minted tokens (`linear_allocative_mint_lower_bound`), and repaired burn reward lower bounds with monotonicity (`linear_allocative_burn_reward_unconditional_bound`, `linear_allocative_burn_reward_sharp_bound`).

Empirical curation measurements from The Graph in Section 1 (Table 1) are observational blockchain statistics rather than mathematical theorems and are outside the formal scope. See `## Formalization Notes` for an analytical discrepancy in Appendix A.2, Lemma A.1(1) and its machine-checked counterexample.

## Module Mapping

| Source Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2 (Defs. 2.1–2.3, Eq. (1)) | `Papers/arxiv_2203_10644/BondingCurve.lean` | `BondingCurve`, `linearBondingCurve`, `powerBondingCurve`, `tradeAmount`, `IsInvestmentEfficient`, `IsAllocativeEfficient` |
| Section 3 & Appendix A.1 (Def. 3.1, Lem. 3.1, Thm. 3.1, Algs. 1–2, Figs. 1, 3–5) | `Papers/arxiv_2203_10644/AllocativeCurve.lean` | `IsAllocativeCurve`, `efficiency_of_allocative_curve`, `allocativeCurveFn`, `allocativeCurve`, `allocativeCurveFn_isAllocativeCurve`, `mintStep`, `burnStep`, `sandwich_attack_loss` |
| Appendix A.2 (Rem. A.1, Lem. A.1, Eqs. (17)–(29)) | `Papers/arxiv_2203_10644/LinearBounds.lean` | `linear_allocative_tradeAmount_eq_log`, `linear_allocative_mint_lower_bound`, `linear_allocative_burn_reward_unconditional_bound`, `linear_allocative_burn_reward_sharp_bound` |
| Appendix A.2 (Lem. A.1(1) counterexample) | `Papers/arxiv_2203_10644/ErrataCounterexamples.lean` | `lemma_A1_burn_bound_counterexample` |
| Root export module | `Papers/arxiv_2203_10644.lean` | Re-exports all modules in `Papers.arxiv_2203_10644` |
