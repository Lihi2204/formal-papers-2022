# Extinction of Multiple Shocks in the Modular Burgers' Equation (`arXiv:2205.06467`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical results in *"Extinction of multiple shocks in the modular Burgers equation"* by Dmitry E. Pelinovsky and Björn de Rijk (`MBevaporation7.tex`, `arXiv:2205.06467`, submitted 2022-05-13, updated 2022-06-16, DOI `10.1007/s11071-022-07873-x`).

## Source & Attribution

- **Title**: *Extinction of multiple shocks in the modular Burgers equation*
- **Author(s)**: Dmitry E. Pelinovsky, Bjorn de Rijk
- **Copyright**: Copyright © 2022 Dmitry E. Pelinovsky, Bjorn de Rijk (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.06467 (`arXiv:2205.06467v2`, submitted 2022-05-13, updated 2022-06-16 per `formalization.yaml`; exact `vN` suffix omitted from offline metadata, while `initial.eps` `CreationDate: 2022-06-14` confirms the 2022-06-16 revision); DOI: https://doi.org/10.1007/s11071-022-07873-x; Springer Mathematics Journals (Rank #176)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live inside `namespace Papers.arxiv_2205_06467` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no additional axioms.

### Formalized analytical results
1. **Modular Burgers' PDE & Single-Interface Traveling Viscous Shocks (Section 1)**: pointwise PDE residual $\partial_t u = \partial_x |u| + \partial_{xx} u$, regional linear advection-diffusion reductions, spatial odd-reflection invariance, exact traveling viscous shock profile $U_c(x - ct)$ with speed $c = -(U_+ + U_-) / (U_+ - U_-)$ and $|c| < 1$, global $C^1(\mathbb{R})$ regularity, smoothness off the interface (with continuity of $U_c''$ off $\xi_0$ and discontinuity at $\xi_0$), strict monotonicity, asymptotic limits $U_\pm$, second-derivative jump $[U_c'']^+_-(\xi_0) = -2 |U_c'(\xi_0)|$, and full uniqueness/characterization (`viscousShock_unique`, `viscousShock_iff`, `viscousShock_unique_of_ne_zero`, `viscousShock_iff_of_ne_zero`).
2. **Inter-Interface Energy Estimates & Structural Obstructions (Section 2)**: equivalence between continuity of $\partial_t u$ across a sign-switching interface and the second-derivative jump condition $[u_{xx}]^+_- = -2 |u_x|$; moving-boundary mass balance $\frac{\mathrm{d}}{\mathrm{d}t}\int_{\xi_1(t)}^{\xi_2(t)} u\,\mathrm{d}x = u_x(t, \xi_2(t)) - u_x(t, \xi_1(t))$ (both positive and negative regimes, direct modular Burgers' form, and strict decrease `strictAntiOn_compactIntervalMass`); moving-boundary $L^2$-energy dissipation $\frac{\mathrm{d}}{\mathrm{d}t}\int_{\xi_1(t)}^{\xi_2(t)} u^2\,\mathrm{d}x = -2\int_{\xi_1(t)}^{\xi_2(t)} u_x^2\,\mathrm{d}x$ and strict decrease; nonexistence of multi-interface traveling viscous shocks (`not_exists_multiInterface_travelingShock`, `not_exists_multiInterface_travelingShock_ode`); impossibility of dynamically nucleating a compact nonzero region from zero initial energy (`no_dynamic_compact_region_formation`); and an explicit smooth solution witness (`dampedSineSolution`).
3. **Odd Three-Interface Boundary-Value Problem & Finite-Time Coalescence (Section 3, Subsection 3.1)**: odd three-interface sign profile (`odd_three_interfaces`), interface compatibility conditions at $x = 0$ and $x = \xi(t)$, parabolic Hopf boundary-point strict sign $u_x(\tau, 0) < 0$ (`odd_bvp_origin_deriv_neg` + witness), moving-interface ODE $\xi'(t) = -1 - u_{xx}(t, \xi(t)+0)/u_x(t, \xi(t)) = 1 - u_{xx}(t, \xi(t)-0)/u_x(t, \xi(t))$ (`interface_deriv_eq_of_odd_bvp` + witness), excess variable $z = 1 - u$ and its exact PDE $\partial_t z = -\partial_x |1 - z| + \partial_{xx} z$ (`ExcessProfile`), moving-boundary finite-$R$ Leibniz identity and locally uniform $R \to +\infty$ limit yielding $M'(t) = -1 - z_x(t, 0) \le -1$, integrated bound `\eqref{time-estimate}`, and end-to-end PDE finite-time interface coalescence with $t_0 \in (0, M(0))$ on both bounded horizon `[0, M(0)]` (`odd_bvp_finiteTime_coalescence_on_Icc`) and `[0, ∞)` (`odd_bvp_finiteTime_coalescence`, plus `finiteTime_coalescence_strict_witness`).
4. **Rescaled Coordinates, Ghost-Point Discretization & Initial Data (Subsections 3.2–3.3)**: moving-boundary coordinate transformation $y = x / \xi(t)$ for both the modular Burgers' PDE (`modularBurgersResidual_rescaled_neg_iff`, `modularBurgersResidual_rescaled_pos_iff`) and interface ODE (`rescaled_interface_deriv_eq_of_odd_bvp`), equivalence of rescaled and physical compact mass/energy integrals, unique solvability of the central-difference ghost-point linear system for $v_{N\pm 1}$ when $h \xi < 2$, discrete interface velocity/slope/curvature identities and jump consistency, unique determination of the quartic-Gaussian odd initial data $u_0(\alpha, x)$ for $\alpha > 0$, global $C^1$ regularity, exact three symmetric interfaces $\{-1, 0, 1\}$, initial interface velocity $2(\alpha - 1)$ derived from the PDE/interface ODE (`initialShockData_interface_vel_of_ode` + witness), and closed-form evaluation of the extinction-time upper bound $T(\alpha) = \int_0^\infty (1 - u_0(\alpha, x))\,\mathrm{d}x > 1$ using `TauCeti.Real.erfc`.
5. **Analytical Consistency of Extinction Scaling Laws (Subsection 3.4)**: conditional L'Hôpital/asymptotic-equivalence derivations of $\xi'(t) \sim -(t_0 - t)^{-1/2}$, $\xi(t) \sim \sqrt{t_0 - t}$, $|\mathcal{M}(t)| \sim (t_0 - t)^2$, and $\mathcal{E}(t) \sim \sqrt{(t_0 - t)^7}$ as $t \to t_0^-$ from the interface ODE `\eqref{dynamics-interface}` and compact mass/energy balance laws `\eqref{reduction-1}`–`\eqref{reduction-2}`, equivalence of physical and rescaled extinction limits (`tendsto_rescaledCompactMass_zero_iff`, `tendsto_rescaledCompactEnergy_zero_iff`), and unconditional non-vacuity witness (`scalingLaws_witness`).

### Scope boundaries and solution hypotheses
- **Evolutionary well-posedness and comparison principles**: Matching Subsection 3.1 of the paper (which invokes standard maximum/comparison principles without proving PDE existence), the evolutionary theorems take classical solution regularity, sign structure, nonnegativity and $(0, \infty)$-integrability of $z(t, \cdot)$, and locally uniform tail decay $z(s, R) + z_x(s, R) \to 0$ as explicit hypotheses on the solution $(u, \xi)$.
- **Numerical simulations and open scaling-law derivation**: The Crank–Nicolson/Heun finite-difference experiments and log-log regression fits reported in Subsections 3.3–3.4 (Figures 3.1–3.3 and approximate decimal fits) are empirical computations not re-executed in Lean. Consistent with Section 4 of the paper (which leaves unconditional derivation of the scaling laws from initial data as an open problem), `ScalingLaws.lean` proves analytical consistency of the scaling exponents given the leading-order asymptotics of $u_x$, $u_{xx}$, and dissipation $D(t)$ as $t \to t_0^-$.

## Module Structure

| Module | Paper Section / Labels | Main Formalized Results |
| :--- | :--- | :--- |
| `Papers/arxiv_2205_06467/ModularBurgers.lean` | Sec. 1, Sec. 3 | `modularBurgersResidual`, regional linear reductions, `spatialOddReflect`, odd-symmetry invariance |
| `Papers/arxiv_2205_06467/ViscousShock.lean` | Sec. 1 | `viscousShockSpeed`, `viscousShockProfile`, `viscousShockWave`, $C^1$ regularity, piecewise continuity of $U_c''$, jump law, PDE satisfaction |
| `Papers/arxiv_2205_06467/ViscousShockUniqueness.lean` | Sec. 1 | `viscousShock_unique`, `viscousShock_iff`, `viscousShock_unique_of_ne_zero`, `viscousShock_iff_of_ne_zero` |
| `Papers/arxiv_2205_06467/EnergyEstimates.lean` | Sec. 2 | `interface_deriv2_jump_iff_timeDeriv_eq`, `compactIntervalMass`, `compactIntervalEnergy`, moving-boundary mass/energy balance and strict monotonicity |
| `Papers/arxiv_2205_06467/MultiInterfaceObstruction.lean` | Sec. 2 | `not_exists_multiInterface_travelingShock`, `not_exists_multiInterface_travelingShock_ode`, `no_dynamic_compact_region_formation`, `dampedSineSolution` witness |
| `Papers/arxiv_2205_06467/OddInterfaceDynamics.lean` | Sec. 3 | `origin_deriv2_nhdsGT_eq_deriv`, `odd_bvp_origin_deriv_neg`, `odd_bvp_interface_deriv2_jump`, `interface_deriv_eq_of_odd_bvp`, `odd_three_interfaces`, witnesses |
| `Papers/arxiv_2205_06467/ExcessProfile.lean` | Subsec. 3.1 | `excessProfile`, `excessProfile_pde_eq_zero_iff`, regional reductions, `printedExcessResidual`, stationary-shock and BVP refutations (`exists_printedExcessResidual_ne_zero_of_odd_bvp`, `exists_printedExcessResidual_ne_zero_of_odd_bvp_full`, and 12-hypothesis witness) |
| `Papers/arxiv_2205_06467/Coalescence.lean` | Subsec. 3.1 | `excessMass`, `hasDerivAt_truncatedExcessMass`, `hasDerivAt_excessMass_of_tendstoLocallyUniformlyOn`, `time_estimate_ineq`, `odd_bvp_finiteTime_coalescence_on_Icc`, `odd_bvp_finiteTime_coalescence` |
| `Papers/arxiv_2205_06467/RescaledDiscretization.lean` | Subsecs. 3.2–3.4 | `rescaledProfile`, rescaled PDE/ODE equivalences, `ghostRight`/`ghostLeft`, `ghost_point_system_iff`, discrete interface formulas, `rescaledCompactMass`/`rescaledCompactEnergy` |
| `Papers/arxiv_2205_06467/InitialData.lean` | Subsecs. 3.2–3.3 (`\label{initial-data}`, $T(\alpha)$) | `init_quartic_coeffs_iff`, `initialShockData`, `contDiff_initialShockData`, `initial_interface_vel_pos`/`_neg`, `initialShockData_interface_vel_of_ode`, `extinctionTimeBound`, `integral_one_sub_initialShockData_eq` |
| `Papers/arxiv_2205_06467/ScalingLaws.lean` | Subsec. 3.4 | `isEquivalent_interface_extinction_of_odd_bvp`, `isEquivalent_compactIntervalMass_extinction_of_pde`, `isEquivalent_compactIntervalEnergy_extinction_of_pde`, rescaled counterparts, `scalingLaws_witness` |
| `Papers/arxiv_2205_06467.lean` | Umbrella export | Public re-export of all eleven modules |

## Formalization Notes

### Sign of the advection term in the displayed PDE for $z = 1 - u$ (`MBevaporation7.tex:235`, `arXiv:2205.06467`, updated 2022-06-16)

- **Compiled source location**: `MBevaporation7.tex`, Subsection 3.1, lines 234–235 (`arXiv:2205.06467`, updated 2022-06-16).
- **Discrepancy and repair**: Introducing $z(t, x) = 1 - u(t, x)$ for a solution $u$ of the modular Burgers' equation $\partial_t u = \partial_x |u| + \partial_{xx} u$, line 235 prints $\partial_t z = \partial_x |1 - z| + \partial_{xx} z$, omitting the minus sign on $\partial_x |1 - z|$. Differentiating $u = 1 - z$ yields the exact equivalent equation $\partial_t z = -\partial_x |1 - z| + \partial_{xx} z$. The subsequent regional reductions used in the Leibniz computation at lines 253–254 ($z_t = z_{xx} - z_x$ where $u < 0$, and $z_t = z_{xx} + z_x$ where $u > 0$) and the remaining coalescence derivation at lines 255–264 all follow from this corrected equation, so the discrepancy is localized to the display at line 235 and all downstream results remain valid and formalized.
- **Formal refutations and corrected equivalence (`Papers/arxiv_2205_06467/ExcessProfile.lean`)**:
  - `Papers.arxiv_2205_06467.printedExcessResidual_excessProfile_eq_of_pde` proves that for any solution $u$ of $\partial_t u = \partial_x |u| + \partial_{xx} u$ at $(t, x)$, the line-235 residual evaluates to $-2\,\partial_x |u(t, x)|$.
  - `Papers.arxiv_2205_06467.excessProfile_printed_pde_false_stationaryShock` refutes the line-235 displayed equation at every $(t, x)$ with $x \ne 0$ on the exact stationary viscous shock `viscousShockWave 1 (-1) 0`, which satisfies all standing regularity, oddness, PDE, positivity (`excessProfile_stationaryShock_pos`), and $(0, \infty)$-integrability (`integrableOn_excessProfile_stationaryShock`) hypotheses.
  - `Papers.arxiv_2205_06467.exists_printedExcessResidual_ne_zero_of_odd_bvp` and `Papers.arxiv_2205_06467.exists_printedExcessResidual_ne_zero_of_odd_bvp_full` refute the line-235 equation under the odd three-interface BVP hypotheses (with unconditional 12-hypothesis joint witness `exists_printedExcessResidual_ne_zero_of_odd_bvp_full_witness` instantiated from `initialShockData 1`), while `Papers.arxiv_2205_06467.excessProfile_pde_eq_zero_iff` proves the repaired equivalence $\partial_t u = \partial_x |u| + \partial_{xx} u \iff \partial_t z = -\partial_x |1 - z| + \partial_{xx} z$.

## Verification

Build the umbrella target and run linters:

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2205_06467'
```
