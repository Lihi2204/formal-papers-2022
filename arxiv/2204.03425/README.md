# Complete Flux Scheme for Variable Velocity Fields (`arXiv:2204.03425v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

> Hanz Martin Cheng and Jan ten Thije Boonkkamp, *"Complete flux scheme for variable velocity fields: coupling between the advection-diffusion equation and the Poisson equation for the velocity field"*, `arXiv:2204.03425v2` (`math.NA`, 2023-02-13; v1 submitted 2022-04-07).

## Scope

- **Section 2 & Section 3.1** (`IntegralFlux1D.lean`): the stationary 1D advection-diffusion equation coupled to the Poisson equation $-\varphi'' = s_{\mathrm{P}}$ with $V = -\varphi'$, uniform finite-volume conservation balance (`fv_balance_of_flux_deriv` and non-vacuity witness `fv_balance_of_flux_deriv_nonvacuous`), scaled local coordinate $\eta = (x - x_j)/\Delta x$, local Péclet function $\Lambda(\eta)$, integrating-factor identity, exact piecewise-constant integrated source (`integral_piecewiseSource1D_eq_hatSource1D`), and the exact integral representation of the homogeneous and inhomogeneous complete fluxes (Eqs. (7a)–(7c), with non-vacuity witness `complete_flux_exact_representation_nonvacuous`).
- **Section 3.2** (`PiecewiseConstant1D.lean`): the Bernoulli function $B(z)$, inhomogeneous weight function $W(z)$, positivity, symmetry $B(-z) = e^z B(z)$, strict antitonicity of $B$, limits $\lim_{z \to 0} B(z) = 1$ and $\lim_{z \to 0} W(z) = 1/8$, and exact integration of the complete flux for piecewise-constant velocity approximations (Eqs. (8a)–(8b)).
- **Section 3.3** (`PiecewiseLinear1D.lean`, `PiecewiseLinearFlux1D.lean`, `PiecewiseLinearAsymptotics1D.lean`): the piecewise-linear velocity approximation $V(\eta)$, velocity-gradient parameter $Q_{j+1/2}$, quadratic local Péclet polynomial $\Lambda(\eta)$, upwind-adjusted Péclet numbers $\mathrm{Pe}_{j+1/2}^{\pm}$ (Definition 3.1, Eqs. (14a)–(14b)), slope-limiter and mesh-size sign-preservation conditions (Lemma 3.2, Eqs. (15)–(17), including `slopeLimiterDefault_weak_sign`, `pecletUpwind_both_strict_sign_iff`, and `pecletUpwind_both_weak_sign_iff`), integration-by-parts identities (Eq. (19)), trapezoidal-rule and asymptotic upwind-adjusted discrete fluxes (Eqs. (21a)–(24b)), exact reduction to Eqs. (8a)–(8b) when $\alpha_j Q_{j+1/2} = 0$, modified weight $\widetilde{W}(z, q)$ and its singularity $|\widetilde{W}(z, q)| \to \infty$ as $z \to 0$ for $q \ne 0$, unconditional asymptotic convergence of all homogeneous and inhomogeneous flux coefficients as $\Delta x \to 0^+$ (Lemma 3.3 and Section 3.3.2 Lemma 3.4, wired directly to the flux functions with zero extra non-degeneracy assumptions), and upwind-versus-standard coefficient comparisons for both $V_{j+1/2} > 0$ and $V_{j+1/2} < 0$.
- **Section 3.4** (`CoupledPoisson1D.lean`): discrete Poisson velocity reconstruction $V_{j+1/2} = -(\varphi_{j+1} - \varphi_j)/\Delta x$, finite-volume Poisson balance, two-cell velocity-gradient reconstruction $(V_{j+3/2} - V_{j-1/2})/(2\Delta x) = s_{\mathrm{P},j+1/2}$, homogeneous, particular, and complete Poisson BVP potentials $\varphi_{\mathrm{h}}, \varphi_{\mathrm{p}}, \varphi_{\mathrm{C}}$, and the coupled piecewise-constant and piecewise-linear flux identities (Eqs. (26)–(32)).
- **Section 4 & Section 5** (`CompleteFlux2D.lean`): the 2D advection-diffusion flux $\mathbf{\Gamma}_c = \mu c \mathbf{V} - D \nabla c$, 2D Cartesian finite-volume conservation balance (`fv_balance_2D_rect_of_continuous`, deriving Fubini internally, with non-vacuity witness `fv_balance_2D_rect_nonvacuous`), midpoint edge approximation, cross-flux half-cell average identity, 2D piecewise-constant and piecewise-linear complete fluxes (Eqs. (33a)–(38b)), relative $L^2$ error norm, and analytical benchmark verification for Test Cases 1–3 (including strict positivity $V(x) > 0$ in Test Case 1, odd reflection symmetry of $s_{\mathrm{P}}$ and strict negativity $V(x) < 0$ on $[0, 1]$ for both $A = 10$ and $A = 1000$ in Test Case 2, and strict negativity $V_1(x, y), V_2(x, y) < 0$ in Test Case 3). Section 5's empirical floating-point convergence tables (Tables 1–6) are numerical solver experiments rather than mathematical claims.
- **Formalization notes**: Two discrepancies in `arXiv:2204.03425v2` (Lemma 3.2 / Eq. (15) on lines 234–238 and Eq. (23a) on line 359) are documented with machine-checked counterexamples, explicit disproofs, and sharp amended statements in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Paper Section | Contents |
| --- | --- | --- |
| [Papers/arxiv_2204_03425.lean](Papers/arxiv_2204_03425/) | All | Top-level umbrella exporting all submodules |
| [IntegralFlux1D.lean](Papers/arxiv_2204_03425/IntegralFlux1D.lean) | Sections 2, 3.1 | 1D coupled model, finite-volume balance, local Péclet $\Lambda$, integrating factor, exact flux integrals, non-vacuity witnesses |
| [PiecewiseConstant1D.lean](Papers/arxiv_2204_03425/PiecewiseConstant1D.lean) | Section 3.2 | Bernoulli function $B$, weight $W$, monotonicity, limits at $0$, piecewise-constant fluxes |
| [PiecewiseLinear1D.lean](Papers/arxiv_2204_03425/PiecewiseLinear1D.lean) | Section 3.3 | Piecewise-linear velocity, $Q_{j+1/2}$, $\mathrm{Pe}^{\pm}$, slope limiter, sign-preservation formalization note & adjusted formulations, IBP identities |
| [PiecewiseLinearFlux1D.lean](Papers/arxiv_2204_03425/PiecewiseLinearFlux1D.lean) | Sections 3.3.1, 3.3.2 | Discrete fluxes, $\alpha Q = 0$ reductions, $\widetilde{W}(z, q)$ & $z \to 0$ singularity, Eq. (23a) formalization note & repair, homogeneous asymptotics & monotonicity ($V > 0$ and $V < 0$) |
| [PiecewiseLinearAsymptotics1D.lean](Papers/arxiv_2204_03425/PiecewiseLinearAsymptotics1D.lean) | Section 3.3.2 | Lemma 3.4 unconditional asymptotic convergence ($\Delta x \to 0^+$) for all four inhomogeneous source coefficients & flux ratios |
| [CoupledPoisson1D.lean](Papers/arxiv_2204_03425/CoupledPoisson1D.lean) | Section 3.4 | Discrete Poisson velocity & gradient reconstruction, $\varphi_{\mathrm{h}}, \varphi_{\mathrm{p}}, \varphi_{\mathrm{C}}$, coupled flux theorems |
| [CompleteFlux2D.lean](Papers/arxiv_2204_03425/CompleteFlux2D.lean) | Sections 4, 5 | 2D Cartesian finite-volume balance (via Fubini), cross-fluxes, 2D complete fluxes, Test Cases 1–3 analytical properties |

## Formalization Notes

This document records mathematical discrepancies identified in the compiled LaTeX source (`CF_vel_final.tex`, `arXiv:2204.03425v2`) during Lean 4 formalization, together with machine-checked counterexamples on genuine physical parameters and sharp amended statements.

### 1. Single-sided sign-preservation biconditional in Lemma 3.2 (Eq. (15))

- **Source location**: `CF_vel_final.tex`, Section 3.3, lines 234–238 (Lemma 3.2, Eq. (15), `arXiv:2204.03425v2`).
- **Note**: The text states that for $\alpha_j \in [0, 1]$, $\mathrm{Pe}_{j+1/2}^+ = \mathrm{Pe}_{j+1/2} - \alpha_j Q_{j+1/2}$ (when $\mathrm{Pe}_{j+1/2} > 0$) and $\mathrm{Pe}_{j+1/2}^- = \mathrm{Pe}_{j+1/2} + \alpha_j Q_{j+1/2}$ (when $\mathrm{Pe}_{j+1/2} < 0$) have the same sign as $\mathrm{Pe}_{j+1/2}$ *if and only if*
  $$\alpha_j \le \left|\frac{\mathrm{Pe}_{j+1/2}}{Q_{j+1/2}}\right|.$$
  While the inequality is sufficient (strict inequality $\alpha_j < |\mathrm{Pe}_{j+1/2}/Q_{j+1/2}|$ guarantees strict sign preservation, and weak inequality $\alpha_j \le |\mathrm{Pe}_{j+1/2}/Q_{j+1/2}|$ guarantees weak sign preservation), the necessity direction fails when $\mathrm{Pe}_{j+1/2}$ and $Q_{j+1/2}$ have opposite signs. For example, if $\mathrm{Pe}_{j+1/2} > 0$ and $Q_{j+1/2} < 0$, then $\mathrm{Pe}_{j+1/2}^+ = \mathrm{Pe}_{j+1/2} - \alpha_j Q_{j+1/2} > 0$ holds for every $\alpha_j \in [0, 1]$ regardless of how small $|\mathrm{Pe}_{j+1/2}/Q_{j+1/2}|$ is.
- **Lean counterexample & disproof**: `Papers.arxiv_2204_03425.pecletUpwind_literal_iff_counterexample` in `Papers/arxiv_2204_03425/PiecewiseLinear1D.lean` instantiates the physical parameters $\mu = 1$, $D = 1$, $\Delta x = 1$, $V_{j+1/2} = 1 > 0$, $V_{x,j+1/2} = -4$, and $\alpha_j = 1 \in [0, 1]$, yielding $\mathrm{Pe}_{j+1/2} = 1 > 0$, $Q_{j+1/2} = -2 \ne 0$, and $\mathrm{Pe}_{j+1/2}^+ = 3 > 0$, while $\alpha_j = 1 > 1/2 = |\mathrm{Pe}_{j+1/2}/Q_{j+1/2}|$, giving a counterexample to both the strict (`pecletUpwind_literal_iff_disproof`) and weak (`pecletUpwind_literal_weak_iff_disproof`) single-sided biconditionals.
- **Formalized statement**:
  - Sufficient strict and weak sign preservation (`pecletUpwind_strict_sign_of_lt`, `pecletUpwind_weak_sign_of_le`): for $\alpha_j \ge 0$ and $Q_{j+1/2} \ne 0$, $\alpha_j < |\mathrm{Pe}_{j+1/2}/Q_{j+1/2}|$ guarantees strict sign preservation and $\alpha_j \le |\mathrm{Pe}_{j+1/2}/Q_{j+1/2}|$ guarantees weak sign preservation.
  - Sharp two-sided equivalences (`pecletUpwind_both_strict_sign_iff`, `pecletUpwind_both_weak_sign_iff`): for $\alpha_j \ge 0$ and $Q_{j+1/2} \ne 0$, *both* $\mathrm{Pe}_{j+1/2}^+$ and $\mathrm{Pe}_{j+1/2}^-$ share the strict sign of $\mathrm{Pe}_{j+1/2} \ne 0$ iff $\alpha_j < |\mathrm{Pe}_{j+1/2}/Q_{j+1/2}|$, and share the weak sign of $\mathrm{Pe}_{j+1/2}$ iff $\alpha_j \le |\mathrm{Pe}_{j+1/2}/Q_{j+1/2}|$.

### 2. Denominator sign in the discrete inhomogeneous flux Eq. (23a)

- **Source location**: `CF_vel_final.tex`, Section 3.3.2, line 359 (Eq. (23a), `arXiv:2204.03425v2`).
- **Note**: In Eq. (23a), the denominator of both fractions inside $f_{j+1/2}^{\mathrm{i},+}$ is written as
  $$\mathrm{Pe}_{j+1/2}^+\big((1 + \alpha_j Q_{j+1/2}) e^{-\mathrm{Pe}_{j+1/2}} - 1\big),$$
  which is the negative of the denominator $\mathrm{Pe}_{j+1/2}^+\big(1 - (1 + \alpha_j Q_{j+1/2}) e^{-\mathrm{Pe}_{j+1/2}}\big)$ obtained from the second integration-by-parts identity (lines 275–276 and Eq. (21b) on line 294). Because of this sign reversal in the denominator, the literal expression Eq. (23a) equals $-f_{j+1/2}^{\mathrm{i}}$ (the negative of Eq. (8b)) when $V_{x,j+1/2} = 0$ ($Q_{j+1/2} = 0$), contradicting line 369, and its asymptotic ratio with Eq. (24a) (line 375) as $\Delta x \to 0^+$ is $-1$ rather than $+1$.
- **Lean counterexample**: `Papers.arxiv_2204_03425.inhomFluxIbpPos1D_sign_counterexample` in `Papers/arxiv_2204_03425/PiecewiseLinearFlux1D.lean` evaluates Eq. (23a) at $\Delta x = 1$, $\mathrm{Pe}_{j+1/2} = 1$, $Q_{j+1/2} = 0$, $\alpha_j = 1$, $s_j = 1$, $s_{j+1} = 0$, proving that `inhomFluxIbpPos1D 1 1 0 1 1 0 = -inhomFluxStd1D 1 1 1 0` and differs from `inhomFluxStd1D 1 1 1 0` since $W(-1) > 0$.
- **Formalized statement**: Replacing the denominator in Eq. (23a) with $\mathrm{Pe}_{j+1/2}^+\big(1 - (1 + \alpha_j Q_{j+1/2}) e^{-\mathrm{Pe}_{j+1/2}}\big)$ (`inhomFluxIbpPos1DCorrected` in `Papers/arxiv_2204_03425/PiecewiseLinearFlux1D.lean`) restores exact reduction to Eq. (8b) whenever $\alpha_j Q_{j+1/2} = 0$ (`inhomFluxIbpPos1DCorrected_of_mul_eq_zero`) and exact asymptotic ratio $1$ with Eq. (24a) as $\Delta x \to 0^+$ (`tendsto_inhomFlux_pos_sj_coeff_ratio`).

## Source & Attribution

- **Title**: Complete flux scheme for variable velocity fields: coupling between the advection-diffusion equation and the Poisson equation for the velocity field
- **Authors**: Hanz Martin Cheng, Jan ten Thije Boonkkamp
- **Source**: [https://arxiv.org/abs/2204.03425](https://arxiv.org/abs/2204.03425) (`arXiv:2204.03425v2`, `math.NA`, 2023-02-13; v1 submitted 2022-04-07)
- **Copyright**: Copyright © 2022 the author(s), retained under the Creative Commons Attribution 4.0 International license.
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: The original work is provided without warranties of any kind under Section 5 (Disclaimer of Warranties and Limitation of Liability) of the CC BY 4.0 license.
- **Modification / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2204_03425.lean` and `Papers/arxiv_2204_03425/`, together with `README.md`, are an AI-generated formalization adapted from the source preprint `arXiv:2204.03425v2`.
- **Non-Endorsement Notice**: This formalization is an independent derivative work; no endorsement by the original authors is implied.
