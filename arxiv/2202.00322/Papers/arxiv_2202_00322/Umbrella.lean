module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Götz, "Analysis of an SIR--model
   with global and local infections", arXiv:2202.00322 (v1), https://arxiv.org/abs/2202.00322.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_00322.ModelAndJacobian
public import Papers.arxiv_2202_00322.GlobalAndLocalEquilibria
public import Papers.arxiv_2202_00322.MixedEquilibria
public import Papers.arxiv_2202_00322.BasicReproductionNumber
public import Papers.arxiv_2202_00322.ActivePairsAndErrata

/-!
# Formalization of "Analysis of an SIR--model with global and local infections"

This umbrella module re-exports the Lean 4 formalization of Thomas Götz, *"Analysis of an
SIR--model with global and local infections"* (`arXiv:2202.00322v1`), proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Modules

- `Papers.arxiv_2202_00322.ModelAndJacobian`: 4D pair-approximation SIR ODE vector field,
  explicit $4 \times 4$ Jacobian matrix, Fréchet differentiability on $\{S \neq 0\}$, stationary
  equilibrium reduction, factorization $F_p(S) = \mu(1 - S) G_p(S)$, and disease-free
  equilibrium $(1, 0, 2, 0)$.
- `Papers.arxiv_2202_00322.GlobalAndLocalEquilibria`: global regime ($p = 1$) Kermack–McKendrick
  reduction, endemic equilibrium and asymptotic stability for $\beta > \gamma + \mu$; local
  regime ($p = 0$) quadratic polynomial $P_0(S)$, positive root $S_0^*$, critical threshold
  $\tilde{\beta}_0$, high-transmission limits $\beta \to \infty$, and disease-free spectrum.
- `Papers.arxiv_2202_00322.MixedEquilibria`: mixed regime ($0 < p < 1$) quintic equilibrium
  polynomial $P_p(S)$, degree $5$ and leading coefficient
  $\mu p^3 \beta^2 / ((1 - p)(\gamma + \mu)^3)$, critical transmission rate $\tilde{\beta}_p$,
  interior endemic equilibrium existence for $\beta > \tilde{\beta}_p$, subcritical DFE uniqueness
  on $S \in (0, 1]$ for $0 < \beta \le \tilde{\beta}_p$, limits as $p \to 0^+$ and $p \to 1^-$,
  and disease-free spectrum.
- `Papers.arxiv_2202_00322.BasicReproductionNumber`: next-generation decomposition
  $\mathcal{F}_p - \mathcal{V}_p$, Jacobian matrices $F_p$ and $V_p$, inverse $V_p^{-1}$,
  next-generation matrix $M_p = F_p V_p^{-1}$, spectral radius $\mathcal{R}_{0,p} = \rho(M_p)$,
  special cases $\mathcal{R}_{0,0} < \mathcal{R}_{0,1}$, and direct threshold equivalences
  $\mathcal{R}_{0,p} \gtreqless 1 \iff \beta \gtreqless \tilde{\beta}_p$.
- `Papers.arxiv_2202_00322.ActivePairsAndErrata`: active pair fraction $\rho_p = Y / (4I)$,
  extremal equality $\rho_1^* = \rho_0^* = S_1^*$, proof that $G_0(S_1^*) < 0$ and $S_1^* < S_0^*$,
  implicit function theorem equilibrium branch at $p = 0$ with
  $\left.\frac{d}{dp}\rho_p^*\right|_{p=0} = S_1^* - S_0^* < 0$, existence of a positive mixed
  endemic equilibrium $S^* \in (S_1^*, 1)$ with $\rho_p^* < \rho_0^* = \rho_1^*$ for
  $0 < p < 1$, and a compiling counterexample for the Section 3.3 leading-coefficient typo.

## Formalization Notes

See `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2202_00322

end Papers.arxiv_2202_00322
