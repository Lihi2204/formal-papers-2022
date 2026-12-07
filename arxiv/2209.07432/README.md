# Uncertainty Propagation for Nonlinear Dynamics: A Polynomial Optimization Approach

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Compiled from `root.tex` (`arXiv:2209.07432`, Proc. 2023 ACC, pp. 4142–4147). The formalization compiles under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`).

### 1. Rescaled van der Pol equation (`\label{e:vdp}`, `Sections/04-examples.tex:94–104`)

In `Sections/04-examples.tex:94–104`, the paper writes the rescaled van der Pol system as
$$
\frac{\mathrm{d}}{\mathrm{d} t} \begin{pmatrix} x_1 \\ x_2 \end{pmatrix}
= \begin{pmatrix} x_1 \\ (1 - 9 x_1^2) x_2 - x_1 \end{pmatrix},
$$
stating that it "was rescaled so its limit cycle lies in the unit box $[-1, 1]^2$", and reports numerical expectation bounds for $\mathbb{E}_{\mu_0}[x_1(T; \vec{x}_0)]$ and $\mathbb{E}_{\mu_0}[x_2(T; \vec{x}_0)]$ at $T \in \{1, 2, 3, 4, 5\}$ in `tab:vdp-res` (`Sections/04-examples.tex:28–68`) under the initial mean and covariance in `\label{e:vdp-data}`.

With the literal right-hand side $\mathrm{d} x_1 / \mathrm{d} t = x_1$ in `\label{e:vdp}` (`vdpLiteralField` in `Method.lean`), every trajectory satisfies $x_1(t; \vec{x}_0) = x_{01} e^t$ (`vdpLiteralField_first_coord`):

- **Limit-cycle / unit-box discrepancy**: The system `\label{e:vdp}` has no nontrivial periodic orbits (`vdpLiteralField_no_nontrivial_periodic`), and trajectories starting inside $[-1, 1]^2$ such as $(1, 0)$ exit $[-1, 1]^2$ (`vdpLiteralField_escapes_unit_box`).
- **Discrepancy with `tab:vdp-res`**: Evaluating the literal ODE on the discrete initial distribution `vdpTestMeasure` (which is supported on $\mathbb{R}^2$ and satisfies the exact moment equalities `\label{e:vdp-data}`, `initialMomentsEq_vdpTestMeasure`) yields $\mathbb{E}[x_1(T; \vec{x}_0)] = 0.1 e^T$ (`vdpLiteralField_expectation_first_coord`):
  - At $T = 1$, $0.1 e^1 < 0.2857$ (`vdpLiteralField_table_T1_lb_refuted`), contradicting the reported `LB = 0.2857` (and `0.2858`).
  - At $T = 2$, $0.2621 < 0.1 e^2$ (`vdpLiteralField_table_T2_ub_refuted`), contradicting the reported `UB = 0.2621` (and `0.2603`).

**Repair**: The intended rescaled van der Pol equation has first coordinate $x_2$ (`vdpRescaledField` in `Method.lean`), i.e., $\mathrm{d} x_1 / \mathrm{d} t = x_2$, $\mathrm{d} x_2 / \mathrm{d} t = (1 - 9 x_1^2) x_2 - x_1$. Global forward ODE well-posedness (`isUniqueForwardODE_vdpRescaledField`) and primal admissibility (`isPrimalEqAdmissible_vdpRescaledField`) are established for the repaired field alongside the literal system.

## Source & Attribution

- **Title**: *Uncertainty propagation for nonlinear dynamics: A polynomial optimization approach*
- **Author(s)**: Francesca Covella, Giovanni Fantuzzi
- **Copyright**: Copyright © 2022 Francesca Covella, Giovanni Fantuzzi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.07432 (`arXiv:2209.07432v2`); DOI: https://doi.org/10.23919/ACC55779.2023.10156169; Proc. 2023 American Control Conference, pp. 4142-4147
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This repository formalizes Francesca Covella and Giovanni Fantuzzi's paper *"Uncertainty propagation for nonlinear dynamics: A polynomial optimization approach"* (`arXiv:2209.07432`, compiled from `root.tex`) in Lean 4 under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`).

All formal definitions, auxiliary lemmas, measure-theoretic disintegration theorems, strong duality via Sion's minimax theorem, Archimedean sum-of-squares convergence via Putinar's Positivstellensatz, and example analyses live inside `namespace Papers.arxiv_2209_07432`.

## Scope

- **Theoretical results formalized**:
  - Lyapunov-like upper and lower bounds on time-`T` expectations (`lyapunov_upper_bound`, `lyapunov_upper_bound_eq`, `lower_bound_of_dual_neg`) and weak duality (`weak_duality`, `weak_duality_eq`).
  - Forward Liouville equation, integrated measure identity, converse disintegration (`liouville_characterization`), and exactness of the occupation measure relaxation (`max_expectation_measures`) under `ContDiff ℝ 1`, `IsUniqueForwardODE`, and compact trajectory-invariant `X`.
  - Strong duality `p⋆ = d⋆` (`strong_duality`) via `strong_duality_step1`, `strong_duality_step2` (applying `Sion.minimax'` over weak-\* compact probability/finite measures on `X₀`, `[0, T] × X`, and `X`), and `strong_duality_step3`.
  - Truncated quadratic-module sum-of-squares relaxations (`sos_upper_bound`, `sosOptimalValue_antitone`) and compact Archimedean convergence `p⋆ = d⋆ = lim_{ω → ∞} d_ω⋆` (`sos_convergence_compact`).
  - Global forward ODE well-posedness criterion under a one-sided quadratic inner-product growth bound (`isUniqueForwardODE_of_contDiff_inner_le`), applied to the van der Pol and chaotic Lorenz vector fields along with exact algebraic moment witnesses (`vdpTestMeasure`, `lorenzTestMeasure`).
- **Source scope note**: Section 4 presents numerical SDP computations (`YALMIP`/`MOSEK`) and `10⁶`-trajectory Monte Carlo comparisons (`tab:vdp-res`, `tab:lorenz`, `fig:vdp-res`, `fig:lorenz`); numerical solver execution is outside theorem-proving scope, while formal counterexamples and repairs for the literal equation `\label{e:vdp}` and `tab:vdp-res` are established in `Method.lean` and summarized in `## Formalization Notes`. See also `Papers/arxiv_2209_07432.lean` for a joint non-vacuity verification (`joint_nonvacuity_domain_witness`) on a concrete 1D compact Archimedean polynomial system.

## Module Map

| File | Scope & Key Declarations |
|:--- |:--- |
| [Papers/arxiv_2209_07432.lean](Papers/arxiv_2209_07432/Umbrella.lean) | Public umbrella importing all submodules and proving `joint_nonvacuity_domain_witness` |
| [Defs.lean](Papers/arxiv_2209_07432/Defs.lean) | `IsODESolution`, `IsUniqueForwardODE`, `odeFlow`, `lieDerivative`, `primalMaxExpectation`, `dualOptimalValue`, `semialgebraicSet`, `truncatedQuadraticModule`, `omegaGenerators`, `IsSOSAdmissible`, `sosOptimalValue` |
| [Method.lean](Papers/arxiv_2209_07432/Method.lean) | `lyapunov_upper_bound`, `weak_duality`, `primalMinExpectation`, `isUniqueForwardODE_of_contDiff_inner_le`, van der Pol counterexamples (`vdpLiteralField_*`, `vdpRescaledField`), Lorenz system (`lorenzField`, `lorenzTestMeasure`) |
| [SOS.lean](Papers/arxiv_2209_07432/SOS.lean) | `evalStatePoly_nonneg_of_mem_truncatedQuadraticModule`, `isArchimedeanQuadraticModule_omegaGenerators`, `sos_upper_bound`, `sosOptimalValue_antitone`, `exists_mvPolynomial_approx_lieDerivative`, `exists_isSOSAdmissible_lt_add`, `tendsto_sosOptimalValue_dualOptimalValue` |
| [LiouvilleSetup.lean](Papers/arxiv_2209_07432/LiouvilleSetup.lean) | `exists_cutoff_velocity_and_flow`, `pushforwardCurve`, `occupationMeasure`, `IsRelaxedMeasuresIdentity`, `primalMeasureMaxExpectation`, `isContinuityEquation_pushforwardCurve`, `measures_identity_of_pushforward`, `primalMaxExpectation_le_primalMeasureMaxExpectation` |
| [Liouville.lean](Papers/arxiv_2209_07432/Liouville.lean) | `liouville_characterization`, `pushforward_of_isRelaxedMeasuresIdentity`, `max_expectation_measures` |
| [StrongDuality.lean](Papers/arxiv_2209_07432/StrongDuality.lean) | `lagrangian`, `strong_duality_step1`, `strong_duality_step2`, `strong_duality_step3`, `strong_duality`, `sos_convergence_compact` |
