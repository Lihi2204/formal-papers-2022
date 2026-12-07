# Study of Voltage Cycling Conditions on Pt Oxidation and Dissolution in Polymer Electrolyte Fuel Cells

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: V. A. Kovtunenko and L. Karpenko-Jereb
- **Publication**: *Journal of Power Sources*, Volume 493, 2021, 229693 (DOI: `10.1016/j.jpowsour.2021.229693`)
- **arXiv version formalized**: `arXiv:2201.09768v1` (`kjkR1.tex`)

## Formalization Notes

The notes below record two mathematical statement discrepancies encountered while formalizing
V. A. Kovtunenko and L. Karpenko-Jereb, *Study of voltage cycling conditions on Pt oxidation and
dissolution in polymer electrolyte fuel cells* (`arXiv:2201.09768v1`, compiled source
`kjkR1.tex`). Both items are verified on the paper's concrete
Table 1 catalyst parameters and paired with sharp amended statements proved in Lean with standard
axioms.

---

### 1. Temperature Dependence of the Platinum Oxidation Rate Across $V \in [0.9, 1.2]\,\mathrm{V}$

- **Source location**: `kjkR1.tex` (`arXiv:2201.09768v1`),
  Section 2, line 755 versus lines 769–771, in the analysis of Eq. `(4)`
  (lines 713–721) and Figure 2 (parameters fixed on lines
  739–748: $\theta = 0$, $V \in [0.9, 1.2]\,\mathrm{V}$, $T \in [323.15, 363.15]\,\mathrm{K}$, and
  Table 1 constants).
- **Note**: Line 755 states that *"The rate of the both reactions grow with increasing
  temperature"*, whereas lines 769–771 state that *"increasing the temperature $T$ follows growth
  of the dissolution reaction rate and decay of the oxidation reaction rate."* Under Eq. `(4)`,
  the forward Arrhenius–Butler–Volmer exponent of $r_{\mathrm{oxide}}(\theta, V)$ is proportional to
  $$\frac{1}{R T}\Bigl(-(H_{2,\mathrm{fit}} + \lambda \theta) + (1 - \beta_2)\bigl(n_2 F (V - U_{\mathrm{fit}}) - \omega \theta\bigr)\Bigr),$$
  which changes sign at the crossover potential
  $$V_{\mathrm{cross}}(\theta) = U_{\mathrm{fit}} + \frac{H_{2,\mathrm{fit}} + (\lambda + (1 - \beta_2)\omega)\theta}{(1 - \beta_2) n_2 F}.$$
  For the Table 1 parameters at $\theta = 0$, $V_{\mathrm{cross}}(0) = 0.8 + \frac{12000}{96485.3329}
  \approx 0.9244\,\mathrm{V}$ lies strictly inside the plotted voltage interval $[0.9, 1.2]\,\mathrm{V}$.
  Consequently, neither global growth in $T$ nor global decay in $T$ holds for $r_{\mathrm{oxide}}(0, V)$
  across the full interval $V \in [0.9, 1.2]\,\mathrm{V}$: below $V_{\mathrm{cross}}(0)$ (for
  example at $V = 0.9\,\mathrm{V}$) the oxidation rate strictly increases with temperature, whereas
  above $V_{\mathrm{cross}}(0)$ (for example at $V = 1.2\,\mathrm{V}$) it strictly decreases with
  temperature.
- **Lean counterexamples (`Papers/arxiv_2201_09768/ReactionKinetics.lean`)**:
  - `Papers.arxiv_2201_09768.PtDegradation.tableOneCatalyst_rOxide_lt_at_high_voltage`: on
    `tableOneCatalyst` at $\theta = 0$ and $V = 1.2\,\mathrm{V} \in [0.9, 1.2]\,\mathrm{V}$,
    $r_{\mathrm{oxide}}(363.15, 0, 1.2) < r_{\mathrm{oxide}}(323.15, 0, 1.2)$.
  - `Papers.arxiv_2201_09768.PtDegradation.tableOneCatalyst_rOxide_gt_at_low_voltage`: on
    `tableOneCatalyst` at $\theta = 0$ and $V = 0.9\,\mathrm{V} \in [0.9, 1.2]\,\mathrm{V}$,
    $r_{\mathrm{oxide}}(323.15, 0, 0.9) < r_{\mathrm{oxide}}(363.15, 0, 0.9)$.
- **Amended statements (`Papers/arxiv_2201_09768/ReactionKinetics.lean`)**:
  - `Papers.arxiv_2201_09768.PtDegradation.PtCatalyst.rOxideForward_strictMonoOn_temp_of_lt` and
    `Papers.arxiv_2201_09768.PtDegradation.PtCatalyst.rOxideForward_strictAntiOn_temp_of_gt`
    establish strict temperature growth for $V < V_{\mathrm{cross}}(\theta)$ and strict temperature
    decay for $V > V_{\mathrm{cross}}(\theta)$ on $(0, \infty)$ for every physical catalyst and
    $\theta < 2$ (with
    `Papers.arxiv_2201_09768.PtDegradation.tableOneCatalyst_oxideTempCrossVoltage_zero_bounds`
    enclosing $V_{\mathrm{cross}}(0) \in (0.924, 0.925)$).
  - `Papers.arxiv_2201_09768.PtDegradation.tableOneCatalyst_rDissol_strictMonoOn_temp` confirms
    that the net dissolution rate $r_{\mathrm{dissol}}$ strictly increases with temperature on
    $[323.15, 363.15]\,\mathrm{K}$ across the entire Figure 2 operating box
    ($c = 3 \times 10^{-10}$, $\theta = 0$,
    $d \in [2 \times 10^{-7}, 4 \times 10^{-7}]\,\mathrm{cm}$, $V \in [0.9, 1.2]\,\mathrm{V}$).

---

### 2. Radius Factor $(1 / 2)^3$ in the Normalized Platinum Mass Ratio

- **Source location**: `kjkR1.tex` (`arXiv:2201.09768v1`),
  Section 4, unnumbered displayed equation on line 1085, compared against Section 2
  (line 668) and initial condition `(5d)` (line 801; discrete form on line 838).
- **Note**: Section 2 (line 668) defines the initial spherical Pt nanoparticle volume in
  terms of the radius $d_{\mathrm{Pt}} / 2$ as
  $$V_{\mathrm{Pt}} = \frac{4}{3}\pi \left(\frac{d_{\mathrm{Pt}}}{2}\right)^3 = \frac{\pi}{6} d_{\mathrm{Pt}}^3,$$
  whereas Section 4 (line 1085) writes the normalized platinum mass ratio as
  $$m_{\mathrm{Pt}}^l = \frac{4}{3}\pi (d^l)^3 / V_{\mathrm{Pt}} \in [0, 1],$$
  omitting the division by $2$ inside $(d^l / 2)^3$. At the initial diameter $d^0 = d_{\mathrm{Pt}} > 0$
  prescribed by `(5d)` (with $d_{\mathrm{Pt}} = 3 \times 10^{-7}\,\mathrm{cm}$ in Table 1), the
  displayed quotient evaluates to $2^3 = 8 \notin [0, 1]$, whereas Figures 6 and 7 plot the
  radius-consistent normalized ratio starting at $m_{\mathrm{Pt}}^0 = 1$ and taking values in
  $[0, 1]$ for $0 \le d^l \le d_{\mathrm{Pt}}$.
- **Lean counterexamples (`Papers/arxiv_2201_09768/VoltageCycles.lean`)**:
  - `Papers.arxiv_2201_09768.PtDegradation.paperMassRatioRaw_initial_eq_eight` and
    `Papers.arxiv_2201_09768.PtDegradation.not_paperMassRatioRaw_initial_mem_Icc`: for every
    $d_{\mathrm{Pt}} > 0$, $\frac{4}{3}\pi d_{\mathrm{Pt}}^3 / V_{\mathrm{Pt}} = 8 \notin [0, 1]$.
  - `Papers.arxiv_2201_09768.PtDegradation.paperMassRatioRaw_table1_not_mem_Icc`: concrete
    specialization to the Table 1 initial diameter $d_{\mathrm{Pt}} = 3 \times 10^{-7}\,\mathrm{cm}$.
- **Amended statements (`Papers/arxiv_2201_09768/VoltageCycles.lean`)**:
  - `Papers.arxiv_2201_09768.PtDegradation.ptMassRatio` defines the radius-consistent ratio
    $\frac{4}{3}\pi (d / 2)^3 / V_{\mathrm{Pt}}$, with
    `Papers.arxiv_2201_09768.PtDegradation.ptMassRatio_eq_cube_div` proving
    `ptMassRatio dPt d = (d / dPt) ^ 3`,
    `Papers.arxiv_2201_09768.PtDegradation.ptMassRatio_self` proving $m_{\mathrm{Pt}} = 1$ at
    $d = d_{\mathrm{Pt}}$, `Papers.arxiv_2201_09768.PtDegradation.ptMassRatio_mem_Icc_iff` proving
    $m_{\mathrm{Pt}} \in [0, 1] \iff d \in [0, d_{\mathrm{Pt}}]$, and
    `Papers.arxiv_2201_09768.PtDegradation.meanPtMassRatio_mem_Icc` establishing the spatial-mean
    bound over $x \in [0, L]$.

## Source & Attribution

- **Title**: *Study of voltage cycling conditions on Pt oxidation and dissolution in polymer electrolyte fuel cells*
- **Author(s)**: V. A. Kovtunenko, L. Karpenko-Jereb
- **Copyright**: Copyright © 2022 V. A. Kovtunenko, L. Karpenko-Jereb (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.09768v1 (`arXiv:2201.09768v1`); DOI: https://doi.org/10.1016/j.jpowsour.2021.229693; Journal of Power Sources, Volume 493, 2021, 229693
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the mathematical definitions, electrochemical reaction kinetics, governing
reaction-diffusion PDE and non-diffusive ODE systems, analytical conservation laws and explicit
solutions, finite-difference IMEX2/RK4 numerical discretizations, and accelerated stress test (AST)
voltage cycling waveforms of `arXiv:2201.09768v1` in **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`). No custom axioms, megatheorems, or unproved conjecture
hypotheses are used.

Empirical floating-point simulation plots over multi-cycle runs and graphical linear-regression
slope estimates reported in Section 4 (Figures 3–7 and the fitted numerical loss slopes in Table 2)
are computer simulation outputs rather than analytical theorems and lie outside the scope of
deductive proof. All analytical quantities and algebraic/differential laws underlying Section 4
(Table 1 physical parameters, periodic $\Lambda$-, $\Pi$-, and $\angle$-shaped voltage waveforms,
exact cycle-averaged potentials, normalized platinum mass ratio, catalyst-layer diffusive mass-loss
balance, and linear failure-time extrapolation formulas) are formalized and proved.

## Section-to-Module Mapping

| Paper section (`arXiv:2201.09768v1`) | Lean module | Formalized content |
|:--- |:--- |:--- |
| Section 2 (Eqs. `(2)`–`(4)`) & Section 4 (Table 1) | `Papers/arxiv_2201_09768/ReactionKinetics.lean` | `PtCatalyst` parameter structure and concrete Table 1 instance `tableOneCatalyst` with physical positivity proof and nanoparticle volume/concentration bounds; physical state constraints `(2)`; oxide-modified surface tension $\gamma_0(\theta)$ with continuity on $[0, 1]$ and Frumkin–Langmuir derivative on $(0, 1)$; modified Butler–Volmer reaction rates $r_{\mathrm{dissol}}$ `(3)` and $r_{\mathrm{oxide}}$ `(4)`; Nernst/Gibbs–Thomson equilibria; strict monotonicity in voltage, concentration, and particle diameter; exact Arrhenius temperature-crossover analysis (see `## Formalization Notes`, Item 1). |
| Section 3 (Eqs. `(5a)`–`(5e)`) & Appendix A (Eqs. `(A.1)`–`(A.3)`) | `Papers/arxiv_2201_09768/ReactionDiffusionPDE.lean` | Coupled reaction-diffusion IBVP `(5a)`–`(5e)` with mixed Neumann–Dirichlet boundary conditions; local and global catalyst-layer platinum inventory balance proving strict conservation at $D_{\mathrm{Pt}} = 0$ and mass loss under outgoing membrane flux at $x = L$; equivalence of spatially homogeneous solutions with the non-diffusive ODE system `(A.1)`; exact first integral `(A.2)` $c(t) = c(0) + \frac{B_3}{3 \Omega}(d(0)^3 - d(t)^3)$; equivalent two-variable reductions to $(d, \theta)$ and $(c, \theta)$; logarithmic oxide ODE `(A.3)`, equilibrium oxide coverage $r_{\mathrm{oxide}} \equiv 0$, and full-oxide ($\theta \equiv 1$) passivation. |
| Section 3 (Eqs. `(6a)`–`(6d)`) | `Papers/arxiv_2201_09768/IMEXScheme.lean` | Ordered 1D spatial grids (`SpatialMesh`), uniform meshes ($N = 10$, $h = L / 10$), forward/backward/composed second-order finite differences $[D^- D^+]$ with quantitative $O(h^2)$ Taylor consistency; nodal diameter/coverage updates `(6b)`–`(6c)` and classical 4-stage RK4 Butcher tableau; tridiagonal M-matrix strict row diagonal dominance, unique solvability, $\ell_\infty$ contractivity, and discrete nonnegativity of the Stage-1 implicit diffusion step `(6a)` under mixed boundary conditions `(6d)`; sharp Ascher–Ruuth–Spiteri IMEX(1,2,2) order-2 characterization $w = 1 / 2$; small-step positivity bounds and explicit large-step negativity instability witnesses. |
| Section 4 (Table 2) & Section 6 | `Papers/arxiv_2201_09768/VoltageCycles.lean` | Periodic DOE $\Lambda$-shaped triangle (`hatVoltage`, `doeHatVoltage`), TTU $\Pi$-shaped square impulse (`impulseVoltage`, `ttuImpulseVoltage`), and Nissan $\angle$-shaped asymmetric sawtooth (`angleVoltage`, `nissanAngleVoltage`) AST voltage profiles and idle constant voltage; periodicity, continuity/discontinuity, Lebesgue integrability, and exact cycle-averaged potentials ($0.8$, $0.75$, and $0.775\,\mathrm{V}$); normalized nanoparticle mass ratio $m_{\mathrm{Pt}} = (d / d_{\mathrm{Pt}})^3 \in [0, 1]$ (see `## Formalization Notes`, Item 2); linear mass-loss failure-cycle and failure-time prognosis formulas. |
| Appendix B (Eqs. `(B.1)`–`(B.4)`) | `Papers/arxiv_2201_09768/AnalyticalSolution.lean` | Constant-geometry linear inhomogeneous dissolution Cauchy problem `(B.1)` under time-varying voltage $V(t)$; equivalence with the auxiliary integrating-factor system `(B.2)`; integrated factor `(B.3a)` and product equation `(B.3b)`; explicit variation-of-constants solution `(B.4)` with global classical existence and uniqueness for continuous $V(t)$, piecewise-continuous extension for impulse and sawtooth waveforms, closed-form constant-voltage relaxation to Nernst equilibrium, and specialization to `tableOneCatalyst` across the DOE, TTU, Nissan, and idle protocols. |
| Umbrella export | `Papers/arxiv-2201.09768.lean` | Re-exports all five modules above. |
