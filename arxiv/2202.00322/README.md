# Formalization of *Analysis of an SIR--model with global and local infections*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Analysis of an SIR--model with global and local infections*
- **Author(s)**: Thomas Götz
- **Copyright**: Copyright © 2022 Thomas Götz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.00322 (`arXiv:2202.00322v1`); arXiv q-bio.PE (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This Lean 4 formalization covers all analytical definitions, Jacobian and spectral calculations, equilibrium classifications, critical transmission thresholds, high-transmission asymptotics, next-generation basic reproduction number formulas, and active-pair fraction bounds in `arXiv:2202.00322v1` (`goetz_sir_globallocal.tex`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2202_00322`.

- **Covered sections**:
  - **Section 2 & Section 3 preamble**: 4D pair-approximation SIR vector field (Eq. (1)), conservation identities, explicit $4 \times 4$ Jacobian matrix (Eq. (2)), Fréchet differentiability on $\{S \neq 0\}$, disease-free equilibrium $(1, 0, 2, 0)$, stationary state reduction $I(S), Y(S), X(S)$, and factorization $F_p(S) = \mu(1 - S) G_p(S)$.
  - **Subsection 3.1 ($p = 1$)**: Kermack–McKendrick subsystem reduction, endemic equilibrium $(S_1^*, I_1^*, X_1^*, Y_1^*)$ for $\beta > \tilde{\beta}_1 = \gamma + \mu$, uniqueness among endemic states, Hurwitz spectrum analysis (`globalEq_linearlyStable`), and nonlinear ODE local asymptotic stability via the Poincaré–Lyapunov theorem (`globalEq_asymptoticallyStable`).
  - **Subsection 3.2 ($p = 0$)**: Quadratic equilibrium polynomial $P_0(S)$, positive root formula $S_0^*$, critical transmission threshold $\tilde{\beta}_0 = 2(\gamma+2\mu)(\gamma+\mu)/(\gamma+3\mu)$, full equilibrium classification on $S \in (0, 1]$, high-transmission limits as $\beta \to \infty$, and disease-free Jacobian spectrum and linear stability threshold.
  - **Subsection 3.3 ($0 < p < 1$)**: Quintic equilibrium polynomial $P_p(S)$ (lines 267–272), degree $5$ and leading coefficient $\mu p^3 \beta^2 / ((1 - p)(\gamma+\mu)^3)$, critical transmission rate $\tilde{\beta}_p$ (lines 296–301), existence of an interior endemic equilibrium in $(0, 1)$ for $\beta > \tilde{\beta}_p$, subcritical uniqueness of the disease-free equilibrium on $S \in (0, 1]$ for $0 < \beta \le \tilde{\beta}_p$, limits of $\tilde{\beta}_p$ as $p \to 0^+$ and $p \to 1^-$, numerical threshold bracket $7/4 < \tilde{\beta}_{0.4} < 2$ at $(\gamma, \mu) = (1, 3/4)$, and disease-free Jacobian spectrum and linear stability threshold.
  - **Section 4**: Next-generation matrix splitting $\mathcal{F}_p - \mathcal{V}_p$, Jacobian matrices $F_p$ and $V_p$, inverse $V_p^{-1}$, next-generation matrix $M_p = F_p V_p^{-1}$, spectral radius $\mathcal{R}_{0,p} = \rho(M_p)$, factored formula, special cases $\mathcal{R}_{0,0} < \mathcal{R}_{0,1}$, and direct threshold equivalences $\mathcal{R}_{0,p} \gtreqless 1 \iff \beta \gtreqless \tilde{\beta}_p$.
  - **Section 6 (`Discussion and Conclusion`)**: Equilibrium active-pair ratio $\rho_p^* = \frac{1}{1-p}(S_1^* - p S_p^*)$, extremal equality $\rho_1^* = \rho_0^* = S_1^*$, proof that $G_0(S_1^*) < 0$ and $S_1^* < S_0^*$, implicit function theorem branch existence at $p = 0$ with $\left.\frac{d}{dp}\rho_p^*\right|_{p=0} = S_1^* - S_0^* < 0$, and existence of a positive mixed endemic equilibrium $S^* \in (S_1^*, 1)$ for $0 < p < 1$ and $\beta > \tilde{\beta}_p$ strictly reducing $\rho_p^* < \rho_0^* = \rho_1^*$.
- **Numerical simulations**: The Runge–Kutta–Fehlberg 5(4) ODE integration plots in Section 5 (Figures 7–9) are numerical illustrations rather than analytical theorems; the exact threshold inequality $7/4 < \tilde{\beta}_{0.4} < 2$ cited in Section 5 is proved analytically in `mixedThreshold_benchmark`.

## Module Map

- [`Papers/arxiv_2202_00322/ModelAndJacobian.lean`](Papers/arxiv_2202_00322/ModelAndJacobian.lean) — ODE vector field, $4 \times 4$ Jacobian, Fréchet differentiability, and equilibrium reduction.
- [`Papers/arxiv_2202_00322/GlobalAndLocalEquilibria.lean`](Papers/arxiv_2202_00322/GlobalAndLocalEquilibria.lean) — Global ($p = 1$) and local ($p = 0$) equilibria, thresholds, limits, disease-free spectrum, and nonlinear asymptotic stability of the global endemic equilibrium.
- [`Papers/arxiv_2202_00322/MixedEquilibria.lean`](Papers/arxiv_2202_00322/MixedEquilibria.lean) — Mixed ($0 < p < 1$) quintic polynomial, critical threshold $\tilde{\beta}_p$, endemic equilibrium existence, and disease-free spectrum.
- [`Papers/arxiv_2202_00322/BasicReproductionNumber.lean`](Papers/arxiv_2202_00322/BasicReproductionNumber.lean) — Next-generation matrix $M_p = F_p V_p^{-1}$, spectral radius $\mathcal{R}_{0,p}$, and threshold equivalence.
- [`Papers/arxiv_2202_00322/ActivePairsAndErrata.lean`](Papers/arxiv_2202_00322/ActivePairsAndErrata.lean) — Active-pair fraction $\rho_p^*$, derivative at $p = 0$, interior reduction, and Section 3.3 leading-coefficient counterexample.
- [Formalization Notes](#formalization-notes) — Statement discrepancies and formalization notes.

## Formalization Notes

1. **Leading coefficient of the quintic equilibrium polynomial $P_p(S)$ (Section 3.3, `goetz_sir_globallocal.tex`, lines 273–278)**
   - **Compiled statement**: In Section 3.3 of `arXiv:2202.00322v1`, the leading coefficient $a_5$ of $P_p(S)$ is written as
     $$a_5 = \frac{p\beta}{\gamma+\mu}\cdot \frac{1}{4}\cdot \frac{4\mu}{\gamma+\mu}\cdot \frac{p}{q} \cdot \frac{p\beta}{\gamma+\mu} = \frac{p^3\beta^2}{q(\gamma+\mu)^3} > 0\;.$$
   - **Discrepancy**: While the five-factor product on line 275 is exact and evaluates to $\frac{\mu p^3 \beta^2}{q(\gamma+\mu)^3}$, the simplified fraction on line 277 omits the factor $\mu$ in the numerator. The qualitative inequality $a_5 > 0$ remains valid for all $\beta, \gamma, \mu > 0$ and $p \in (0, 1)$, so all downstream root-existence arguments hold unchanged, but the simplified expression $\frac{p^3 \beta^2}{q(\gamma+\mu)^3}$ differs from $a_5$ whenever $\mu \neq 1$.
   - **Counterexample and repair**: At $(\beta, \gamma, \mu, p) = (3, 1, 1/2, 1/2)$ (which satisfies all standing positivity and interval assumptions), the true leading coefficient is $a_5 = 1/3$, whereas $\frac{p^3 \beta^2}{q(\gamma+\mu)^3} = 2/3$. This counterexample is formalized in `Papers.arxiv_2202_00322.errata_quinticLeadingCoeff_counterexample` (`Papers/arxiv_2202_00322/ActivePairsAndErrata.lean`), and the repaired formula $a_5 = \frac{\mu p^3 \beta^2}{(1 - p)(\gamma+\mu)^3}$ is proved in `Papers.arxiv_2202_00322.mixedQuinticP_leadingCoeff` (`Papers/arxiv_2202_00322/MixedEquilibria.lean`).
