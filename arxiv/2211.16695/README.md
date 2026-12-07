# Formalization of `arXiv:2211.16695v1`: Decomposed Multi-Group Method for Frequency-Dependent Radiative Transfer Equations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A fully asymptotic preserving decomposed multi-group method for the frequency-dependent radiative transfer equations*
- **Author(s)**: Xiaojiang Zhang, Peng Song, Yi Shi, Min Tang
- **Copyright**: Copyright © 2022 Xiaojiang Zhang, Peng Song, Yi Shi, Min Tang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.16695 (`arXiv:2211.16695v1`); DOI: https://doi.org/10.1016/j.jcp.2023.112368; Elsevier Mathematics Journals
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

- **Formalized mathematical scope**: All definitions, structural identities, asymptotic expansions,
  diffusion limits, semi-discrete and fully discrete asymptotic-preserving schemes, boundary-condition
  reformulations, and Algorithm 1 consistency results in **Sections 2–6 and Appendix A** of
  `main.tex` (`arXiv:2211.16695v1`), together with non-vacuity
  witnesses for all core PDE/discrete systems and repaired versions of minor source discrepancies.
- **Source discrepancies & non-theorem sections**:
  - Lean-verified mathematical errata in eqs. `(3.2a)`, `(3.25a)`, `(4.10)–(4.12)` /
    `(5.4)–(5.6)` / `(6.12)–(6.14)`, `(5.7)`, and `(6.5)` are documented with explicit Lean
    counterexamples and sharp repairs in [Formalization Notes](#formalization-notes) Part I and
    [`Errata.lean`](Papers/arxiv_2211_16695/Errata.lean).
  - Pure LaTeX typographical and notation notes requiring no Lean counterexamples (eq. `(3.10)`
     at `main.tex:615,618`, the unnumbered display at `main.tex:1557` omitting
    `4π`, and `T^{n+1}` vs `T_r^{n+1}` in Sections 5.3 and 6.2–6.3) are documented in
    [Formalization Notes](#formalization-notes) Part II.
  - Section 3.3 Table 1 (`main.tex:789–808`, numerical quadrature values), Section 7
    (`main.tex:1609–1742`, numerical simulations and plots), and Section 8 (`main.tex:1743–1746`,
    conclusion prose) contain numerical benchmarks and discussion with no mathematical theorems.

---

## Module Map

All paper declarations live strictly inside `namespace Papers.arxiv_2211_16695`, re-exported via
[`Papers/arxiv_2211_16695.lean`](Papers/arxiv_2211_16695/), built on `Mathlib`, `TauCeti`, and
`PaperLib`:

| Module | Paper Coverage | Primary Contents |
| :--- | :--- | :--- |
| [`PaperLib/Analysis/KineticTransport/PlanckDistribution.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/KineticTransport/PlanckDistribution.lean) | Prelim / Sec. 2–3 | Dimensional & dimensionless Planck spectra, temperature derivatives, monotonicity, and Stefan–Boltzmann integrals |
| [`Defs.lean`](Papers/arxiv_2211_16695/Defs.lean) | Sec. 2–4, 6 | Canonical `Space3`/`Sphere3` carriers, 3D/1D angular moments, `FreqGrid`, group opacities, linear frequency reconstruction, PDE predicates |
| [`FreqCalculus.lean`](Papers/arxiv_2211_16695/FreqCalculus.lean) | Sec. 3–5 | `FreqGrid` group/tail integrals, parametric differentiation, uniform-limit calculus |
| [`MomentCalculus.lean`](Papers/arxiv_2211_16695/MomentCalculus.lean) | Sec. 2–5 | Spherical vector averages, second-moment divergence `(1/3) ∇·R`, directional gradient identities |
| [`ContinuousLimits.lean`](Papers/arxiv_2211_16695/ContinuousLimits.lean) | Sec. 2.1, App. A | Nondimensionalization `(2.1)→(2.2)→(2.4) (via 2.3)`, continuous energy balance, leading-order expansions `(2.5a)–(2.5c)` |
| [`GrayDiffusionLimits.lean`](Papers/arxiv_2211_16695/GrayDiffusionLimits.lean) | Sec. 2.2, App. A | Gray radiation diffusion limits `(2.6)` for Rosseland `(2.5a)`, scattering `(2.5b)`, and total `(2.5c)` scalings |
| [`UnifiedAndFDDL.lean`](Papers/arxiv_2211_16695/UnifiedAndFDDL.lean) | Sec. 2.2, App. A | Unified mean opacity `(2.7)`, unified intensity `(2.8)`, and continuous FDDL derivation `(2.10)` |
| [`ClassicalMultiGroup.lean`](Papers/arxiv_2211_16695/ClassicalMultiGroup.lean) | Sec. 3.1, 3.2.1 | Group-integrated FRTE, classical multi-group equivalence `(3.6)`, gray limit `(3.11)–(3.19)` |
| [`ClassicalMultiGroupFDDL.lean`](Papers/arxiv_2211_16695/ClassicalMultiGroupFDDL.lean) | Sec. 3.2.2, 3.3 | Classical multi-group FDDL limit `(3.20)–(3.23)` and repaired Planck-weighted FDDL `(3.24)–(3.25)` (`SolvesPlanckFDDL`) |
| [`DecomposedMultiGroup.lean`](Papers/arxiv_2211_16695/DecomposedMultiGroup.lean) | Sec. 4.1 | Zero-integral slopes, group conservation, exact collision operator `(4.6)–(4.7)`, piecewise/Rosseland/Planck weights |
| [`DecomposedMultiGroupLimits.lean`](Papers/arxiv_2211_16695/DecomposedMultiGroupLimits.lean) | Sec. 4.2.1 | Decomposed multi-group gray limit `(4.8)–(4.17)`, valid closures, opacity consistency |
| [`DecomposedMultiGroupFDDL.lean`](Papers/arxiv_2211_16695/DecomposedMultiGroupFDDL.lean) | Sec. 4.2.2 | Decomposed multi-group FDDL limit `(4.18)–(4.24)` |
| [`TimeDiscretization.lean`](Papers/arxiv_2211_16695/TimeDiscretization.lean) | Sec. 5.1 | Semi-discrete decomposed scheme `(5.1)`, macroscopic moments `(5.2)–(5.3)`, `Q`-update |
| [`TimeDiscretizationLimits.lean`](Papers/arxiv_2211_16695/TimeDiscretizationLimits.lean) | Sec. 5.2–5.3 | Semi-discrete gray `(5.4)–(5.12)` and FDDL `(5.13)–(5.17)` asymptotic-preserving limits |
| [`FullDiscretization.lean`](Papers/arxiv_2211_16695/FullDiscretization.lean) | Sec. 6.1–6.3 | 1D slab even-odd parity, staggered grid `(6.2)–(6.11)`, Algorithm 1, full-discrete gray/FDDL AP limits `(6.15)–(6.23)` |
| [`Errata.lean`](Papers/arxiv_2211_16695/Errata.lean) | Sec. 2–6 | Global Planck equilibrium uniqueness, source counterexamples/repairs, non-vacuity witnesses for all PDE systems |

---

## Main Theorems and Fidelity Summary

- **Continuous FRTE & Diffusion Limits (Sec. 2, App. A)**:
  - `nondimensionalize_frte`, `solvesDimensionlessFRTE_iff_solvesScaledFRTE`,
    `scaledFRTE_energy_conservation` (`ContinuousLimits.lean`)
  - `scaling25a_leading_orders`, `scaling25b_leading_orders`, `scaling25c_leading_order_zero`,
    `scaling25c_leading_order_one` (`ContinuousLimits.lean`)
  - `grayDiffusion_of_asymptotic_balance`, `scaling25a_grayDiffusion`, `scaling25b_grayDiffusion`,
    `scaling25c_grayDiffusion` (`GrayDiffusionLimits.lean`)
  - `unifiedMeanOpacityInv_tendsto_rosseland`, `unifiedMeanOpacityInv_tendsto_scattering`,
    `unifiedMeanOpacityInv_eq_total`, `unifiedIntensityApprox_tendsto_25a`,
    `unifiedIntensityApprox_tendsto_25b`, `unifiedIntensityApprox_eq_25c`, `fddl_leading_orders`,
    `fddl_limit` (`UnifiedAndFDDL.lean`)
- **Classical Multi-Group & Planck-Weighted FDDL (Sec. 3)**:
  - `group_integrated_frte`, `group_integrated_iff_solvesClassicalMultiGroup`,
    `classicalMultiGroup_chapmanEnskog_gray`, `classicalMultiGroup_gray_limit`,
    `classicalMultiGroup_gray_piecewise`, `classicalMultiGroup_gray_rosseland`,
    `classicalMultiGroup_gray_rosseland_noScatter` (`ClassicalMultiGroup.lean`)
  - `classicalMultiGroup_chapmanEnskog_fddl`, `classicalMultiGroup_fddl_limit`,
    `classicalMultiGroup_fddl_piecewise`, `rosselandAbsorb_fddl_tendsto`,
    `rosselandScatter_inv_fddl_tendsto` (`ClassicalMultiGroupFDDL.lean`)
  - `SolvesPlanckFDDL`, `planckFDDL_energy_conservation`, `planckWeights_fddl_consistency`,
    `planckFDDL_equilibrium_unique`, `nonvacuity_solvesPlanckFDDL` (`ClassicalMultiGroupFDDL.lean`)
- **Decomposed Multi-Group Method & Continuous-Time AP Limits (Sec. 4)**:
  - `groupInt_slopeRho_eq_zero`, `groupInt_slopeFlux_eq_zero`, `groupInt_reconstructedIntensity`,
    `angAvg_reconstructedIntensity`, `decomposed_collision_operator_eq`, `weightedAbsorb_one`,
    `weightedAbsorb_rosseland`, `weightedAbsorb_planck` (`DecomposedMultiGroup.lean`)
  - `decomposed_gray_system_eq`, `decomposed_gray_leading_orders`,
    `decomposed_gray_rho_tendsto_equalWeights`, `decomposed_gray_planckWeights_unique`,
    `decomposed_gray_energy_balance`, `decomposed_gray_KQ_tendsto`,
    `decomposed_gray_flux_tendsto`, `decomposed_gray_limit`,
    `decomposed_gray_opacity_consistent` (`DecomposedMultiGroupLimits.lean`)
  - `decomposed_fddl_system_eq`, `decomposed_fddl_zeroth_moment`, `decomposed_fddl_KQ_tendsto`,
    `decomposed_fddl_flux_tendsto`, `decomposed_fddl_limit`, `decomposed_fddl_piecewise_coeff`
    (`DecomposedMultiGroupFDDL.lean`)
- **Semi-Discrete Time Discretization & AP Limits (Sec. 5)**:
  - `semiDiscreteDecomposed_implies_macro`, `semiDiscreteMacro_simplified_moments`,
    `semiDiscrete_nonvacuity` (`TimeDiscretization.lean`)
  - `semiDiscrete_gray_eq5_4`, `semiDiscrete_gray_rho_tendsto_equalWeights`,
    `semiDiscrete_gray_planckWeights_unique`, `semiDiscrete_gray_energy_conservation`,
    `semiDiscrete_gray_KQ_next_tendsto`, `semiDiscrete_gray_flux_tendsto`,
    `semiDiscrete_gray_ap_limit` (`TimeDiscretizationLimits.lean`)
  - `semiDiscrete_fddl_KQ_next_tendsto`, `semiDiscrete_fddl_flux_tendsto`,
    `semiDiscrete_fddl_ap_limit` (`TimeDiscretizationLimits.lean`)
- **Fully Discrete 1D Slab Even-Odd AP Scheme (Sec. 6)**:
  - `solvesSlabDecomposedMultiGroup_iff_solvesSlabEvenOdd`,
    `solvesSlabMacro_of_solvesSlabEvenOdd`, `satisfiesEvenOddBC_iff_inverted`,
    `algorithm1_discrete_evenOdd_consistency`, `algorithm1_moment_preservation`,
    `fullyDiscrete_nonvacuity`, `fullyDiscrete_energy_conservation` (`FullDiscretization.lean`)
  - `fullyDiscrete_gray_eq6_15_eq6_16`, `fullyDiscrete_gray_eq6_17`, `fullyDiscrete_gray_ap`,
    `fullyDiscrete_fddl_eq6_19_eq6_20`, `fullyDiscrete_fddl_eq6_21`, `fullyDiscrete_fddl_ap`
    (`FullDiscretization.lean`)
- **Errata, Global Uniqueness & Non-Vacuity (`Errata.lean`)**:
  - `planckWeights_equilibrium_unique`, `erratum_eq3_2a_sign_error`,
    `erratum_eq3_25a_printed_energy_sign`, `erratum_eq3_25a_sign_error`,
    `erratum_eq4_10_general_weights_counterexample`, `erratum_eq4_11_to_eq4_12_counterexample`,
    `erratum_eq5_7_sign_theorem`, `erratum_eq5_7_counterexample`,
    `evenPart_eq_slabRho_add_evenPart_slabQ`, `erratum_eq6_5_missing_half`, and `nonvacuity_*` for
    all seven continuous/multi-group PDE predicates in `Defs.lean`.

## Formalization Notes

This document records mathematical discrepancies identified in the compiled LaTeX source
`main.tex` (`arXiv:2211.16695v1`, Xiaojiang Zhang, Peng Song, Yi Shi,
and Min Tang, *"A fully asymptotic preserving decomposed multi-group method for the
frequency-dependent radiative transfer equations"*). **Part I** documents Lean-verified mathematical
errata together with explicit counterexamples and repaired results formalized in
[`Papers/arxiv_2211_16695/Errata.lean`](Papers/arxiv_2211_16695/Errata.lean) and downstream modules. **Part II** records
pure LaTeX typographical and notation notes requiring no Lean counterexamples.

---

### Part I — Lean-Verified Mathematical Errata

### 1. Sign error in the group-integrated scattering term — Eq. `(3.2a)` (`main.tex:551`, )

- **Source statement**: Eq. `(3.2a)` prints
  $$\frac{1}{\mathcal{C}}\partial_t I_g + \Omega\cdot\nabla I_g = \int_{\nu_{g-1/2}}^{\nu_{g+1/2}} \mathscr{L}_a\sigma_a(B - I) - \mathscr{L}_s\sigma_s(\rho - I)\,d\nu$$
  with a minus sign before $\mathscr{L}_s\sigma_s(\rho - I)$.
- **Issue**: Integrating the dimensionless FRTE `(3.1)` (`main.tex:546`, ) over
  $(\nu_{g-1/2}, \nu_{g+1/2})$ yields $+\mathscr{L}_s\sigma_s(\rho - I)$. The subsequent expressions
  `(3.4)` (`main.tex:563`) and `(3.6a)` (`main.tex:574`) restore the positive sign.
- **Lean verification & repair**:
  - `Papers.arxiv_2211_16695.erratum_eq3_2a_sign_error` constructs an explicit angular intensity
    $I(\Omega, \nu) = 1 + \frac{1}{2}\langle \Omega, e_0\rangle$ on $[1, 2]$ with $\sigma_a = 0$,
    $\sigma_s = 1$, $\mathscr{L}_s = 1$, showing that at $\Omega = e_0$ the printed `(3.2a)` RHS
    equals $+1/2 \neq -1/2$ and reverses the angular dissipation sign
    $\langle (I - \rho)\,\mathrm{rhs}\rangle > 0$ instead of $< 0$.
  - `group_integrated_frte` (`ClassicalMultiGroup.lean`) and `SolvesClassicalMultiGroup`
    (`Defs.lean`) formalize the corrected positive scattering term.

### 2. Diffusion flux sign error in Planck-weighted multi-group FDDL — Eq. `(3.25a)` (`main.tex:765`, )

- **Source statement**: Eq. `(3.25a)` prints
  $$\partial_t \rho_g + \nabla\cdot\!\left(\frac{1}{3\sigma_{s,g}}\nabla \rho_g\right) = \sigma^e_{a,g} B_g - \sigma^a_{a,g}\rho_g.$$
- **Issue**: Both the continuous FDDL `(2.10)` (`main.tex:523`) and the classical multi-group FDDL
  `(3.23)` (`main.tex:719`, ) have $-\nabla\cdot(\frac{1}{3\sigma_{s,g}}\nabla\rho_g)$
  on the left-hand side. With the printed `+` sign, the coupled energy balance reverses the diffusion
  flux sign (`-(4π) ∑ ∇·((1/(3 σ_{s,g})) ∇ρ_g)` instead of `+(4π) ∑ ∇·(...)`).
- **Lean verification & repair**:
  - `Papers.arxiv_2211_16695.erratum_eq3_25a_printed_energy_sign` proves the reversed energy flux
    sign for any solution of the printed `+` equation.
  - `Papers.arxiv_2211_16695.erratum_eq3_25a_sign_error` exhibits a non-degenerate `FreqGrid 1`
    Planck-group witness (`0 < C_v`, strictly positive opacities and temperatures, `∂_t T ≠ 0`,
    `∂_t ρ₀ ≠ 0`, `0 < ∇·((1/(3 σ_{s,0})) ∇ρ₀)`) satisfying the repaired `- ∇·(...)` system and
    conservation law while violating the printed `+ ∇·(...)` PDE and its energy balance.
  - `SolvesPlanckFDDL` and `planckFDDL_energy_conservation` (`ClassicalMultiGroupFDDL.lean`)
    formalize the repaired system.

### 3. Equilibrium non-uniqueness for general normalized weights and summed scalar balance — Eqs. `(4.10)–(4.12)` (`main.tex:1087–1096`), `(5.4)–(5.6)` (`main.tex:1276–1285`), and `(6.12)–(6.14)` (`main.tex:1525–1534`)

- **Source statement**: In the gray diffusion limit ($\mathscr{L}_a = \mathscr{L}_s = 1/\varepsilon$),
  the leading-order balance $\sigma^1_{a,g}\rho_g = \sigma^2_{a,g} B_g$ (eqs. `(4.10)`, `(5.4)`,
  `(6.12)`) is summed over $g$ to the single scalar equation
  $\int_0^\infty \sigma_a \rho\,d\nu = \int_0^\infty \sigma_a B\,d\nu$ (`(4.11)` at `main.tex:1091–1093`,
  and similarly at `main.tex:1280–1282` and `main.tex:1529–1531`), from which the text concludes
  componentwise equality $\rho_g = B_g + \mathcal{O}(\varepsilon)$ (eqs. `(4.12)`, `(5.6)`, `(6.14)`).
- **Issue**:
  1. For arbitrary distinct normalized group weights $\omega_1 \neq \omega_2$ (each satisfying
     $\frac{1}{|I_g|}\int_{I_g} \omega_i\,d\nu = 1$), the equations $\sigma^1_{a,g}\rho_g = \sigma^2_{a,g} B_g$
     and $\sum_g \rho_g = \sum_g B_g$ do **not** imply $\rho_g = B_g$.
  2. Likewise, for $G \ge 2$, the scalar summed equation $\sum_g \int_{I_g} \sigma_a \rho_g\,d\nu = \sum_g \int_{I_g} \sigma_a B_g\,d\nu$
     together with $\sum_g \rho_g = \sum_g B_g$ does **not** force componentwise $\rho_g = B_g$.
- **Lean verification & sharp repairs**:
  - `Papers.arxiv_2211_16695.erratum_eq4_10_general_weights_counterexample` (`Errata.lean`) gives an
    explicit `FreqGrid 2` counterexample with strictly positive $\sigma_a, \omega_1, \omega_2, B, \rho$.
  - `Papers.arxiv_2211_16695.erratum_eq4_11_to_eq4_12_counterexample` (`Errata.lean`) gives an
    explicit `FreqGrid 3` counterexample to `(4.11) → (4.12)` for non-constant $\sigma_a$.
  - **Repair 1 (equal weights $\omega_1 = \omega_2$)**: `decomposed_gray_rho_tendsto_equalWeights`
    (`DecomposedMultiGroupLimits.lean`) and `semiDiscrete_gray_rho_tendsto_equalWeights`
    (`TimeDiscretizationLimits.lean`).
  - **Repair 2 (Planck weights via global monotonicity)**: `Papers.arxiv_2211_16695.planckWeights_equilibrium_unique`
    (`Errata.lean`), `decomposed_gray_planckWeights_unique` (`DecomposedMultiGroupLimits.lean`),
    `semiDiscrete_gray_planckWeights_unique` (`TimeDiscretizationLimits.lean`), and
    `planckFDDL_equilibrium_unique` (`ClassicalMultiGroupFDDL.lean`) prove $T_r = T$ and
    $\rho_g = B_g(T)$ for all $g$ when $\sum_g \rho_g = \sum_g B_g(T_r)$.

### 4. Missing minus sign in the semi-discrete gray balance — Eq. `(5.7)` (`main.tex:1289`, )

- **Source statement**: Eq. `(5.7)` prints
  $$4\pi \frac{\sum_{g=1}^G \rho_g^{n+1} - \sum_{g=1}^G \rho_g^n}{\Delta t} + C_v \frac{T^{n+1} - T^n}{\Delta t} = \frac{4\pi}{3\varepsilon}\sum_{g=1}^G (\nabla\cdot R_g^{n+1}).$$
- **Issue**: Summing the zeroth-moment equation `(5.2a)` (`main.tex:1258`) and material-temperature
  equation `(5.2c)` (`main.tex:1261`) with $\mathcal{C} = 1/\varepsilon$, $\mathcal{P}_0 = 1$, and
  $\mathscr{L}_a = 1/\varepsilon$ yields a negative sign on the right-hand side:
  $-\frac{4\pi}{3\varepsilon}\sum_{g=1}^G (\nabla\cdot R_g^{n+1})$.
- **Lean verification & repair**:
  - `Papers.arxiv_2211_16695.erratum_eq5_7_sign_theorem` proves the exact negative RHS, and
    `Papers.arxiv_2211_16695.erratum_eq5_7_counterexample` (`Errata.lean`) constructs an explicit
    $G = 1$ solution with $R^{n+1}(x) = x$ ($\nabla\cdot R^{n+1} = 3$) where $\mathrm{LHS} = -4\pi \neq +4\pi$.
  - `semiDiscrete_gray_energy_conservation` and `semiDiscrete_gray_ap_limit`
    (`TimeDiscretizationLimits.lean`) use the repaired minus sign together with the leading-order
    flux limit for $-\frac{1}{\varepsilon} R_g^{n+1}$ (`semiDiscrete_gray_flux_tendsto`).

### 5. Missing factor `1/2` in the even-parity residual — Eq. `(6.5)` (`main.tex:1387`, )

- **Source statement**: Eq. `(6.5)` prints
  $$E_g = \rho_g + (Q_g(\Omega) + Q_g(-\Omega)) := \rho_g + E_{Q_g}, \qquad O_g = \Omega\cdot R_g + \frac{1}{2}(Q_g(\Omega) - Q_g(-\Omega)) := \Omega\cdot R_g + O_{Q_g}.$$
- **Issue**: Since $E_g(\Omega) = \frac{1}{2}(I_g(\Omega) + I_g(-\Omega))$, substituting
  $I_g(\Omega) = \rho_g + \Omega R_g + Q_g(\Omega)$ gives $E_{Q_g}(\Omega) = \frac{1}{2}(Q_g(\Omega) + Q_g(-\Omega))$
  with the factor $\frac{1}{2}$.
- **Lean verification & repair**:
  - `Papers.arxiv_2211_16695.evenPart_eq_slabRho_add_evenPart_slabQ` proves
    $E_g(\Omega) = \rho_g + \mathrm{evenPart}(Q_g)(\Omega)$, and
    `Papers.arxiv_2211_16695.erratum_eq6_5_missing_half` (`Errata.lean`) exhibits
    $I_g(\Omega) = 3\Omega^2 - 1$ ($\rho_g = 0$, $R_g = 0$, $Q_g = I_g$), where
    $E_g(1) = 2 \neq 4 = \rho_g + Q_g(1) + Q_g(-1)$.
  - Formalized with the repaired `evenPart` projection throughout `FullDiscretization.lean`.

---

### Part II — Pure LaTeX Typographical and Notation Notes

The items below are pure typographical or notation slips in `main.tex` whose intended mathematical meaning is unambiguous from context; no Lean counterexample is required.

### 6. Integration limit and interval typos in Rosseland scattering — Eq. `(3.10)` (`main.tex:615`, , and `main.tex:618`)

- **Source statement**: The final denominator on `main.tex:615` writes the upper limit of
  integration as $\int_{\nu_{g-1/2}}^{\nu_a}$, and the prose sentence on `main.tex:618` writes
  the group interval as $(\nu_{g+1/2}, \nu_{g+1/2})$.
- **Intended meaning**: Both should read $\nu_{g+1/2}$ and $(\nu_{g-1/2}, \nu_{g+1/2})$, matching
  the middle steps in `(3.10)` (`main.tex:613–614`) and the unnumbered display in §3.2.2
  (`main.tex:733`). Formalized cleanly in `rosselandScatter` (`Defs.lean`) over
  `(grid.lo g, grid.hi g)`.

### 7. Omitted `4π` factor in unnumbered Planck sum identity (`main.tex:1557`)

- **Source statement**: The unnumbered display at `main.tex:1557` prints
  $4\pi \sum_{g=1}^G B^{n+1}_{g,i+1/2} = \int_0^\infty B(\nu, T^{n+1}_{i+1/2})\,d\nu = (T^{n+1}_{i+1/2})^4$,
  omitting the $4\pi$ factor inside the integral (compare `(3.16)` at `main.tex:661`).
- **Intended meaning**: $4\pi \sum_{g=1}^G B^{n+1}_{g,i+1/2} = 4\pi \int_0^\infty \widehat{B}(\nu, T^{n+1}_{i+1/2})\,d\nu = (T^{n+1}_{i+1/2})^4$.

### 8. Material vs. radiation temperature argument in $\partial_T B$ (Sections 5.3 and 6.2–6.3)

- **Source statement**: Sections 5.3 (`main.tex:1331` vs `main.tex:1337`) and 6.2–6.3
  (`main.tex:1546` vs `main.tex:1584`) alternate between evaluating $\partial_T B$ at the material
  temperature $T^{n+1}$ and the radiation temperature $T_r^{n+1}$.
- **Formalization convention**: `TimeDiscretizationLimits.lean` (`semiDiscrete_fddl_ap_limit`) and
  `FullDiscretization.lean` (`fullyDiscrete_fddl_*`) parameterize explicitly by `T_arg` to cover
  both temperature-evaluation conventions without ambiguity.
