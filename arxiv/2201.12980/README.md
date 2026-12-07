# Einstein's Brownian Motion Model for Chemotactic System and Traveling Band (`arXiv:2201.12980`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a `sorry`-free Lean 4 formalization (under standard Lean axioms: `propext`, `Classical.choice`, `Quot.sound`) of Rahnuma Islam and Akif Ibraguimov (Akif Ibragimov), *Einstein's Brownian motion model for chemotactic system and traveling band* (`arXiv:2201.12980`).

## Formalization Notes

Source audited: Rahnuma Islam and Akif Ibraguimov (Akif Ibragimov), *Einstein's Brownian motion model for chemotactic system and traveling band* (`chemotaxis.tex`, `arXiv:2201.12980`).

### 1. Reversed Asymptotic Endpoints in Discussion of Model `(5.8)`

- **Source location**: `chemotaxis.tex`, Section 6 ("Discussion"), line 707 (`arXiv:2201.12980`).
- **Note**: In Section 6 (line 707), the discussion text describes the organism concentration $u$ of the limited-substrate no-crowd model `(5.8)` as converging to $0$ as $\zeta \to -\infty$ and to a nonzero constant as $\zeta \to \infty$. For the exact closed-form traveling-wave solution `(5.14)` derived in Section 5 (Theorem 4, line 640), the two asymptotic endpoints are the reverse:
  $$\lim_{\zeta \to +\infty} u(\zeta) = 0, \qquad \lim_{\zeta \to -\infty} u(\zeta) = \frac{2\tau c^2 k^{-1}\mu^{-1}}{d} = \frac{\tau c^2}{k\beta} > 0.$$
- **Lean verification**: On the genuine closed-form profile `Papers.arxiv_2201_12980.Chemotaxis.limitedNoCrowdU` under all standing positive parameter assumptions ($\tau, \beta, \mu, k, c > 0$):
  - `Papers.arxiv_2201_12980.Chemotaxis.limitedNoCrowd_u_discrepancy` and `Papers.arxiv_2201_12980.Chemotaxis.not_tendsto_limitedNoCrowdU_atBot_zero` (`Papers/arxiv_2201_12980/LimitedSubstrate.lean`) prove that `limitedNoCrowdU τ β μ k c` converges to $\frac{\tau c^2}{k\beta} \ne 0$ as $\zeta \to -\infty$ (so it does not converge to $0$ as $\zeta \to -\infty$) and converges to $0$ as $\zeta \to +\infty$.
  - `Papers.arxiv_2201_12980.Chemotaxis.limitedNoCrowd_u_discrepancy_unit` exhibits the concrete unit-parameter witness $\tau = \beta = \mu = k = c = 1$ with $\lim_{\zeta \to -\infty} u(\zeta) = 1 \ne 0$ and $\lim_{\zeta \to +\infty} u(\zeta) = 0$.
- **Amended sharp asymptotic statements**: Proved in `Papers.arxiv_2201_12980.Chemotaxis.limitedNoCrowd_tendsto_u_atTop`, `Papers.arxiv_2201_12980.Chemotaxis.limitedNoCrowd_tendsto_u_atBot`, and `Papers.arxiv_2201_12980.Chemotaxis.limitedNoCrowd_tendsto_u_atBot_eq_div_d` (`Papers/arxiv_2201_12980/LimitedSubstrate.lean`).

## Source & Attribution

- **Title**: *Einstein's Brownian motion model for chemotactic system and traveling band*
- **Authors**: Rahnuma Islam and Akif Ibragimov (spelled Akif Ibraguimov in `chemotaxis.tex`)
- **Copyright**: Copyright © 2022 Rahnuma Islam and Akif Ibragimov, retained by the authors under the Creative Commons Attribution 4.0 International license
- **Source**: [`arXiv:2201.12980v1`](https://arxiv.org/abs/2201.12980) (`https://arxiv.org/abs/2201.12980`, `math.DS`, publication date `2022-01-30`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Both the source preprint and this adapted formalization are provided as-is, without warranties of any kind (see Section 5 of CC BY 4.0 at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2201_12980.lean`, `Papers/arxiv_2201_12980/*.lean`) and accompanying documentation (`README.md`) are an AI-generated formalization adapted from `chemotaxis.tex`, translating the definitions, PDE/ODE reductions, exact solutions, and asymptotic/extremal proofs into Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

The formalization covers all mathematical definitions, PDE/ODE derivations, closed-form traveling-band solutions, asymptotic limits, unimodal peak properties, logarithmic-Hessian estimates, sub-/super-solution inequalities, and plateau-monotonicity results across Sections 3–6 of `chemotaxis.tex`:

- **Section 3 (Einstein's jump-conservation model)**: Formalized both via exact second-order Taylor remainder bounds around $x$ and $x + \Delta_e$ and via a rigorous diffusive scaling limit as $\tau \to 0^+$ (with joint non-vacuity verified on the uniform jump density on $[-1, 1]$), turning the paper's small-$\tau$ asymptotic approximations into exact theorems.
- **Section 4.1 (Unlimited substrate without crowd effect)**: Proves both verification of the closed-form family and its full uniqueness/classification from the classical PDE + boundary conditions at $+\infty$, together with the unimodal peak analysis of Proposition 1.
- **Section 4.2 (Unlimited substrate with crowd effect)**: Computes the exact supremum $B = \frac{1}{d-1}\frac{\tau^2 c^2}{\mu^2}$ over all positive traveling-band baseline solutions, proves the global PDE sub- and super-solution inequalities for $(u_\pm, v_\pm)$ (both for $\alpha > 0$, arbitrary $\gamma \in \mathbb{R}$, and Remark 2's $\alpha < 0$ reversal), and verifies the baseline exponential envelopes for $t \ge 0$. An unproved coupled nonlinear comparison theorem between unknown solutions of the perturbed system `(4.8)` (`(4.20)–(4.21)`) and $(u_\pm, v_\pm)$ is not asserted.
- **Sections 5–6 (Limited substrate and discussion)**: Proves existence, uniqueness classification, strict monotonicity, and $\pm\infty$ limits for both limited-substrate models (`(5.1)` and `(5.8)`), plateau monotonicity in $\gamma_0$ and $d$, and the Section 6 asymptotic-limit check (see `## Formalization Notes`). Numerical plots and empirical tables from Section 6 are not formalized.

## Module Structure & Source Mapping

| Source Section | Module | Main Declarations |
|:--- |:--- |:--- |
| Section 3 (Einstein's jump-conservation model) | [`BrownianJump.lean`](Papers/arxiv_2201_12980/BrownianJump.lean) | `jumpMean`, `jumpVariance`, `einsteinConservationResidual`, `einsteinDiffusionResidual`, `hasDerivAt_iff_exists_caratheodory`, `abs_integral_jump_sub_taylor_uncentered_le`, `abs_integral_jump_sub_taylor_centered_le`, `scaledJumpKernel`, `tendsto_inv_mul_einsteinConservationResidual`, `uniformJumpPDF_scaling_witness` |
| Sections 4–5 (Operators & Traveling Band) | [`Operators.lean`](Papers/arxiv_2201_12980/Operators.lean) | `chemotacticDrift`, `crowdCoeff`, `chemotaxisCellOp`, `chemotaxisNoCrowdCellOp`, `unlimitedSubstrateOp`, `limitedSubstrateOp`, `IsSmoothPositiveField`, `IsClassicalUnlimitedChemotaxis`, `IsClassicalUnlimitedNoCrowd`, `IsClassicalLimitedChemotaxis`, `IsClassicalLimitedNoCrowd`, `travelingWave`, `IsTravelingBand`, PDE-to-ODE equivalences |
| Subsection 4.1 (Unlimited substrate without crowd effect) | [`UnlimitedNoCrowd.lean`](Papers/arxiv_2201_12980/UnlimitedNoCrowd.lean) | `chemotaxisRatio`, `unlimitedNoCrowdV`, `unlimitedNoCrowdU`, `unlimitedNoCrowd_isClassical`, `eq_unlimitedNoCrowd_of_isClassical`, `prop1V`, `prop1U`, `prop1_isClassical`, `deriv_prop1U_eq`, `prop1PeakPoint`, `prop1UMax`, `isMaxOn_prop1U_peak`, `not_monotone_prop1U`, `strictMono_prop1V` |
| Subsection 4.2 (Unlimited substrate with crowd effect) | [`UnlimitedCrowd.lean`](Papers/arxiv_2201_12980/UnlimitedCrowd.lean) | `crowdPerturbParam`, `logSubstrateHessianBound`, `lambdaMinus`, `lambdaPlus`, `deriv_deriv_log_prop1V_eq`, `sSup_abs_deriv_deriv_log_travelingWave_eq`, `chemotaxisCellOp_exp_mul`, `unlimitedSubstrateOp_exp_mul`, `thm_mod2_alpha_pos`, `thm_mod2`, `thm_mod2_remark_alpha_neg`, `thm_mod2_prop1` |
| Sections 5–6 (Limited substrate and discussion) | [`LimitedSubstrate.lean`](Papers/arxiv_2201_12980/LimitedSubstrate.lean) | `limitedC3`, `limitedCrowdU`, `limitedCrowdV`, `limitedCrowd_isClassical`, `limitedCrowd_ode_reduction`, `eq_limitedCrowd_of_isClassical`, `limitedNoCrowdU`, `limitedNoCrowdV`, `limitedNoCrowd_isClassical`, `limitedCrowd_atBot_strictAnti_quorum`, `limitedNoCrowd_atBot_strictAnti_ratio`, `limitedNoCrowd_u_discrepancy` |
| Umbrella | [`../arxiv_2201_12980.lean`](Papers/arxiv_2201_12980/) | Re-exports all five modules |

## Verification

Built and checked cleanly against Lean `v4.36.0` (`module` system) with zero `sorry`s, zero linter warnings, and standard axioms only:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system PaperLib Papers
lake exe axioms --module 'Papers.arxiv_2201_12980'
```
