# Transmission Operators for the Non-Overlapping Schwarz Method in Rectangular Helmholtz Cavities

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical theory of:

- **Authors**: Nicolas Marsic, Christophe Geuzaine, and Herbert De Gersem
- **Title**: *Transmission operators for the non-overlapping Schwarz method for solving Helmholtz
  problems in rectangular cavities*
- **Source**: `arXiv:2205.06518v3` (*Computers & Mathematics with Applications*,
  DOI `10.1016/j.camwa.2023.02.019`)
- **Umbrella module**: `Papers.arxiv_2205_06518` (`Papers/arxiv_2205_06518.lean`)
- **Mathematical namespace**: `Papers.arxiv_2205_06518` (built on reusable Mittag-Leffler and Lambert–Padé
  cotangent/tangent approximation infrastructure in
  `PaperLib.NumericalAnalysis.Approximation.PadeCotangent`)

## Formalization Notes

**Paper**: Nicolas Marsic, Christophe Geuzaine, and Herbert De Gersem, *Transmission operators for
the non-overlapping Schwarz method for solving Helmholtz problems in rectangular cavities*,
`arXiv:2205.06518v3` (DOI `10.1016/j.camwa.2023.02.019`, compiled source `ddm.tex`).

All items below concern minor typographical or coordinate-normalization discrepancies in displayed
formulas of `arXiv:2205.06518v3`; none affect the main convergence, localization, or qualitative
conclusions of the paper. Each item is accompanied by a machine-checked Lean counterexample on
concrete parameters satisfying the paper's standing assumptions together with the amended theorem.

---

### 1. Interface Evaluation Point in `\eqref{eq:ddm:fourier:bnd:x0}` (Section 3.1 vs. Appendix A)

- **Compiled source location (`arXiv:2205.06518v3`)**: Section 3.1, equation
  `\eqref{eq:ddm:fourier:bnd:x0}` (`ddm.tex:383–386`), compared with Appendix A
  (`ddm.tex:2208–2220, 2285–2294`).
- **Note**: Equation `\eqref{eq:ddm:fourier:bnd:x0}` defines the mode amplitude as
  $P_i^n(s) = \widehat{p}_i^n(0, s)$, which coincides with the subdomain interface only for the
  symmetric split $t = 1/2$ ($\gamma(1/2) = 0$). For general $t \in (0, 1)$, the interface lies at
  $x = \gamma(t) = t\ell - \ell/2$, so $x = 0$ need not belong to both subdomains
  $\Omega_0 = [-\ell/2, \gamma(t)] \times [0, h]$ and $\Omega_1 = [\gamma(t), \ell/2] \times [0, h]$.
  Appendix A (`ddm.tex:2208–2220, 2285–2294`) consistently normalizes the subdomain mode profiles at
  $x = \gamma(t)$ so that $\widehat{p}_i^{n+1}(\gamma(t), s) = P_i^{n+1}(s)$.
- **Lean witness**:
  `Papers.arxiv_2205_06518.zero_notMem_subdomain0_and_modeProfile_at_zero_ne_interface_witness`
  (`Papers/arxiv_2205_06518/DirichletToNeumann.lean`), exhibiting $\ell = 4, t = 1/4$
  ($\gamma(t) = -1$) where $(0, 0) \notin \Omega_0$ and the normalized Appendix A mode profile
  satisfies $u_0(0) \neq u_0(\gamma(t))$.
- **Amended statements**: `Papers.arxiv_2205_06518.IsFourierModeSchwarzStep.interface_rel0`,
  `Papers.arxiv_2205_06518.IsFourierModeSchwarzStep.interface_rel1`, and
  `Papers.arxiv_2205_06518.IsFourierModeSchwarzStep.two_step_convFactorSq` evaluate interface mode amplitudes
  at `Papers.arxiv_2205_06518.interfacePos ℓ t` ($\gamma(t)$).

---

### 2. Propagation Constant in `\eqref{eq:fourier:rho:overlap:prop}` (Section 3.2 vs. Appendix B)

- **Compiled source location (`arXiv:2205.06518v3`)**: Section 3.2, equation
  `\eqref{eq:fourier:rho:overlap:prop}` and `\eqref{eq:alpha}` (`ddm.tex:460–470, 486–502`), compared
  with `\eqref{eq:close:lambda:dtn:overlap}` (`ddm.tex:508–519`) and Appendix B
  (`ddm.tex:2429–2454`).
- **Note**: Equation `\eqref{eq:alpha}` defines $\alpha(s) = -i\sqrt{k^2 - s^2}$ for
  propagating modes $s^2 < k^2$, while `\eqref{eq:fourier:rho:overlap:prop}` writes trigonometric
  factors $\alpha\cot(\alpha\ell'_{ji})$ and $\sin(\alpha\ell'_{ij})/\sin(\alpha\ell_{ij})$ in place
  of Appendix B's hyperbolic factors $\alpha\coth(\alpha\ell'_{ji})$ and
  $\sinh(\alpha\ell'_{ij})/\sinh(\alpha\ell_{ij})$. Because
  $(-i\beta)\cot(-i\beta L) = \beta\coth(\beta L)$ for $\beta = \sqrt{k^2 - s^2} > 0$, substituting
  $\alpha(s) = -i\beta$ literally into `\eqref{eq:fourier:rho:overlap:prop}` does not vanish at the
  optimal overlapping DtN symbol $\lambda_{ij}^{\mathrm{c,dtn,overlap}}(s) =
  \beta\cot(\beta\ell'_{ji})$ of `\eqref{eq:close:lambda:dtn:overlap}`.
- **Lean witness**: `Papers.arxiv_2205_06518.literal_overlapPropFormula_modeExponent_ne_zero_witness`
  (`Papers/arxiv_2205_06518/OverlappingConvergence.lean`), verifying on $\ell = \pi, t = 1/2,
  \delta = \pi/4, k = 1, s = 0$ that $\lambda_{01}^{\mathrm{c,dtn,overlap}}(s) -
  \alpha(s)\cot(\alpha(s)\ell'_{10}) \neq 0$.
- **Amended statements**: `Papers.arxiv_2205_06518.overlapConvFactorSq` uses the real transverse propagation
  constant $\beta = |\alpha(s)| = \sqrt{k^2 - s^2}$ in the trigonometric $s^2 < k^2$ branch, which
  agrees identically with Appendix B's hyperbolic formula
  (`Papers.arxiv_2205_06518.overlapConvFactorSq_eq_modeExponent_coth_sinh`), vanishes at
  `Papers.arxiv_2205_06518.overlapDtNSymbol01` / `Papers.arxiv_2205_06518.overlapDtNSymbol10`
  (`Papers.arxiv_2205_06518.overlapConvFactorSq_overlapDtNSymbol`), and governs the two-step overlapping
  Schwarz recurrence (`Papers.arxiv_2205_06518.IsOverlappingFourierModeSchwarzStep.two_step_overlapConvFactorSq`).

---

### 3. Even Convergent Index $2N$ vs. $N$ in `\eqref{eq:pade:cot}` (Section 4.3)

- **Compiled source location (`arXiv:2205.06518v3`)**: Section 4.3, equation `\eqref{eq:pade:cot}`
  (`ddm.tex:708–712`), compared with `\eqref{eq:closed:pade:euler:cot}` (`ddm.tex:666–676`) and
  Table 1 (`\label{tab:closed:pade}`, `ddm.tex:724–749`).
- **Note**: From the three-term recurrence `\eqref{eq:closed:pade:euler:cot}`, $A_m(z)$ and
  $B_m(z)$ are polynomials in $z^2$ with $\deg_{z^2} A_{2N} = \deg_{z^2} B_{2N} = N$, whereas for odd
  indices $2N + 1$ one has $\deg_{z^2} A_{2N+1} = N + 1 > N = \deg_{z^2} B_{2N+1}$ (for instance
  $A_1(z)/B_1(z) = 1 - z^2/3$). Equation `\eqref{eq:pade:cot}` writes $A_N(z)/B_N(z)$ on the
  left-hand side while its right-hand side is the proper-plus-constant $[N/N]$ partial-fraction
  expansion in $z^2$ (with constant term $(N + 1)(2N + 1)$ and Table 1 values matching the even
  convergents $A_{2N}(z)/B_{2N}(z)$).
- **Lean witnesses**: `Papers.arxiv_2205_06518.exists_real_ne_partialFractions_padeCotA_one` and
  `Papers.arxiv_2205_06518.not_exists_partialFractions_padeCotA_one`
  (`Papers/arxiv_2205_06518/LocalOperators.lean`, together with
  `Polynomial.not_exists_partialFractions_padeCot_one` in
  `PaperLib/NumericalAnalysis/Approximation/PadeCotangent/Poles.lean`), proving that for $N = 1$,
  $A_1(z)/B_1(z)$ admits no representation $C_0 + \sum_{i < M} \widetilde{A}_i / (z^2 -
  \widetilde{B}_i)$ over $\mathbb{R}$.
- **Formalized statement**: `Papers.arxiv_2205_06518.padeCotA_two_mul_div_padeCotB_two_mul` proves the exact
  partial-fraction identity for the even diagonal convergent $A_{2N}(z)/B_{2N}(z)$, matching Table 1
  (`Papers.arxiv_2205_06518.padeCotResidueNat_two_zero_bounds`,
  `Papers.arxiv_2205_06518.padeCotResidueNat_two_one_bounds`) and `\eqref{eq:closed:pade:symbol}`.

---

### 4. Complex Conjugation in the Propagating Branch of $\rho^2(s)$ (Section 6.2)

- **Compiled source location (`arXiv:2205.06518v3`)**: Section 6.2, unnumbered propagating-branch
  display (`ddm.tex:1197–1200`), compared with `\eqref{eq:fourier:rho}` (`ddm.tex:405–409`),
  `\eqref{eq:close:lambda:dtn}` (`ddm.tex:419–426`), and `\eqref{eq:open:lambda:dtn}`
  (`ddm.tex:1109–1115`).
- **Note**: Substituting $\lambda_{ij} = \lambda^{\mathrm{u,dtn}}(s) = -i\beta$ and
  $\lambda_{ij}^{\mathrm{c,dtn}}(s) = \beta\cot(\ell_{ji}\beta)$ ($\beta = \sqrt{k^2 - s^2} > 0$)
  into `\eqref{eq:fourier:rho}` and cancelling $-\beta$ gives
  $\rho^2(s) = \frac{i + \cot(\ell_{10}\beta)}{i - \cot(\ell_{01}\beta)}
  \frac{i + \cot(\ell_{01}\beta)}{i - \cot(\ell_{10}\beta)}$, which is the complex conjugate of the
  expression $\frac{i - \cot(\ell_{10}\beta)}{i + \cot(\ell_{01}\beta)}
  \frac{i - \cot(\ell_{01}\beta)}{i + \cot(\ell_{10}\beta)}$ printed on lines 1197–1200. Both share
  unit modulus $|\rho(s)| = 1$, so `\eqref{eq:open:rho}` is unaffected.
- **Lean witness**: `Papers.arxiv_2205_06518.unboundedInCavityConvFactorSq_ne_printed_propagating_witness`
  (`Papers/arxiv_2205_06518/UnboundedComparison.lean`), verifying on the non-resonant cavity
  $\ell = 2, h = 1, t = 1/2, k = \sqrt{37/36}\,\pi, s = \pi \in \mathbb{S}$ that all standing and
  subdomain Dirichlet non-resonance assumptions hold while $\rho^2(s)$ differs strictly from the
  unconjugated expression.
- **Amended statements**: `Papers.arxiv_2205_06518.unboundedInCavityConvFactorSq_of_lt`,
  `Papers.arxiv_2205_06518.unboundedInCavityConvFactorSq_eq_conj_printed_of_lt`, and
  `Papers.arxiv_2205_06518.unboundedInCavityConvRadius_of_lt`.

---

### 5. Transverse Coordinate $y$ and Horizontal Shift $\ell/2 - x$ in `\eqref{eq:pAna:rect}` (Section 7.1)

- **Compiled source location (`arXiv:2205.06518v3`)**: Section 7.1, equation `\eqref{eq:pAna:rect}`
  (`ddm.tex:1326–1330`), compared with `\eqref{eq:num:bc}` (`ddm.tex:1249–1256`) and Figure 1
  (`ddm.tex:207–215`).
- **Note**: Equation `\eqref{eq:pAna:rect}` prints
  $p_{\mathrm{CF}} = \sum_{m=1}^K \frac{\sin[k_x(m)(\ell - x)]}{\sin[k_x(m)\ell]} \sin[k_y(m)]$,
  which omits the transverse variable $y$ inside $\sin[k_y(m) y]$ and writes the $[0, \ell]$
  longitudinal coordinate $\ell - x$ rather than $\ell/2 - x$ on the centered cavity
  $\Omega = [-\ell/2, \ell/2] \times [0, h]$ (where $\Gamma_l$ is $x = -\ell/2$ and $\Gamma_r$ is
  $x = +\ell/2$). In addition, when $K$ exceeds the number of propagating modes (as in Section 7.1's
  benchmark $K = 50$ with $25$ propagating modes), modes with $k_y(m)^2 \ge k^2$ require complex
  longitudinal wavenumbers $k_x(m) = i\alpha(k_y(m))$ (with linear cutoff limit $(\ell/2 - x)/\ell$
  at $k_y(m)^2 = k^2$).
- **Lean witnesses**: `Papers.arxiv_2205_06518.closedForm_discrepancy_cavity_assumptions`,
  `Papers.arxiv_2205_06518.not_isExcitedCavitySolution_printed_witness`, and
  `Papers.arxiv_2205_06518.not_isExcitedCavitySolution_unshifted_witness`
  (`Papers/arxiv_2205_06518/AnalyticalValidation.lean`), proving on the non-resonant propagating
  cavity $\ell = 1, h = 1, k = \frac{5}{4}\pi, K = 1$ ($k_y(1) = \pi < k$, $\sin(k_x(1)\ell) \neq 0$)
  that neither the verbatim formula nor the $y$-restored $\ell - x$ formula satisfies
  `Papers.arxiv_2205_06518.IsExcitedCavitySolution`.
- **Amended statements**: `Papers.arxiv_2205_06518.closedFormCavitySol`,
  `Papers.arxiv_2205_06518.closedFormCavitySol_eq_sum_real_sin_of_lt`,
  `Papers.arxiv_2205_06518.isExcitedCavitySolution_closedFormCavitySol`, and
  `Papers.arxiv_2205_06518.eq_closedFormCavitySol_of_isExcitedCavitySolution`.

## Source & Attribution

- **Title**: *Transmission operators for the non-overlapping Schwarz method for solving Helmholtz problems in rectangular cavities*
- **Author(s)**: Nicolas Marsic, Christophe Geuzaine, Herbert De Gersem
- **Copyright**: Copyright © 2022 Nicolas Marsic, Christophe Geuzaine, Herbert De Gersem (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.06518 (`arXiv:2205.06518v3`); DOI: https://doi.org/10.1016/j.camwa.2023.02.019; *Computers & Mathematics with Applications*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every declaration in this directory and its supporting `PaperLib` modules is proved in **Lean with
standard axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero
`megatheorem` axioms.

- **Formalized in full (Sections 2–6, Appendices A–B, and the analytical/spectral content of
  Section 7)**:
  - Classical 2D Helmholtz boundary-value problem on $\Omega = [-\ell/2, \ell/2] \times [0, h]$,
    Dirichlet cavity spectrum, unconditional non-resonant uniqueness, parallel Robin–Schwarz
    iteration, substructured interface system $(\mathcal{I} - \mathcal{A})\mathbf{d} = \mathbf{b}$,
    and transverse sine-mode PDE-to-ODE equivalence.
  - Exact cavity Dirichlet-to-Neumann (DtN) Fourier symbol and pseudo-differential multiplier
    operators across propagating ($s^2 < k^2$), cutoff ($s^2 = k^2$), and evanescent ($s^2 > k^2$)
    regimes, non-overlapping and overlapping convergence-factor formulas, two-step nilpotency of the
    exact DtN map, evanescent overlap damping, and propagating overlap oscillation.
  - Local cavity transmission operators: zeroth-order Taylor (`oo0`), $N$-term truncated
    Mittag-Leffler (`ml(N)`), and $[N/N]$ diagonal Lambert–Padé (`pade(N)`) rational localizations
    (including Sturm pole interlacing, positive residues, Table 1 enclosures, auxiliary-field
    differential realizations along $\Sigma_{ij}$, and pole convergence
    $\lim_{N \to \infty} \sqrt{\widetilde{B}_i(N)} = (i + 1)\pi$), imaginary-shift and convex-mixed
    regularizations, and minimum auxiliary-unknown pole-count estimates.
  - General $D$-subdomain non-overlapping strip partitions, cumulative wall-distance identities, and
    hard-wall Neumann DtN / Mittag-Leffler / Lambert–Padé tangent operators.
  - Planar Sommerfeld radiation condition on $\mathbb{R}^2$, half-space DtN symbol and mode profile,
    exponential evanescent agreement with the cavity DtN map, piecewise cavity convergence radius of
    $\mathcal{S}^{\mathrm{u,dtn}}$, and unit convergence radius of the Després order-0 operator.
  - Inhomogeneous left-wall $K$-mode cavity BVP, unique closed-form reference solution, asymmetry of
    the cavity transmission operators on unequal partitions, continuous relative $L^2(\Omega)$ error
    functional, $2 \times 2$ substructured mode iteration/system matrices (spectrum, unit-disk and
    unit-circle localization, and non-normality $F F^H \neq F^H F$), and exact verification of the
    Section 7.1/7.4 benchmark ($25$ propagating modes and $N_{\min}^{\mathrm{pole}} = 44 > 8$).
- **Outside formal scope (empirical numerical benchmarks in Sections 7–9 and Appendix C)**:
  Finite-element (`GmshFEM`/`GmshDDM`) and `PETSc`/`MUMPS` `GMRES` convergence plots, wall-clock
  runtime tables, Gram–Schmidt floating-point sensitivity experiments on trapezoidal and
  obstacle-filled domains (Section 8), three-dimensional beamline cryostat acoustic simulations
  (Section 9), and the raw iteration-count tables in Appendix C.

Five minor formula and coordinate-normalization discrepancies in `arXiv:2205.06518v3`, together with
compiling Lean counterexamples and amended statements, are documented in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper section | Module | Principal Lean declarations (`Papers.arxiv_2205_06518.*`) |
|:--- |:--- |:--- |
| Section 2 & Section 3.1 (model BVP, Schwarz scheme, mode reduction) | `Papers/arxiv_2205_06518/ModelAndSchwarz.lean` | `cavityDomain`, `openCavity`, `helmholtzOp`, `IsHelmholtzCavitySolution`, `IsNonResonantWavenumber`, `eq_of_isHelmholtzCavitySolution`, `IsSchwarzStep`, `substructured_fixedPoint_iff`, `IsFourierModeSchwarzStep`, `isSchwarzStep_sineWaveMode_iff_isFourierModeSchwarzStep` |
| Section 3.1 & Appendix A (exact cavity DtN map & non-overlapping $\rho^2(s)$) | `Papers/arxiv_2205_06518/DirichletToNeumann.lean` | `sineSymbolOp`, `modeExponent`, `cavityDtNSymbol`, `cavityDtNOp01`, `cavityDtNOp10`, `schwarzConvFactorSq`, `IsFourierModeSchwarzStep.two_step_convFactorSq`, `IsSchwarzStep.eq_zero_of_two_step_cavityDtNOp_sineWaveMode` |
| Section 3.2 & Appendix B (overlapping Schwarz convergence) | `Papers/arxiv_2205_06518/OverlappingConvergence.lean` | `IsOverlappingFourierModeSchwarzStep`, `overlapDtNSymbol01`, `overlapDampingFactor`, `overlapConvFactorSq`, `IsOverlappingFourierModeSchwarzStep.two_step_overlapConvFactorSq`, `overlapDampingFactor_pos_and_lt_one_of_gt`, `exists_propagating_overlapDampingFactor_gt_one_witness` |
| Section 4 (local `oo0`, Mittag-Leffler, Padé, regularizations, $N_{\min}^{\mathrm{pole}}$) | `Papers/arxiv_2205_06518/LocalOperators.lean` (+ `PaperLib.NumericalAnalysis.Approximation.PadeCotangent`) | `tangentialLaplacian`, `cavityOO0Op`, `cavityMLSymbol`, `cavityMLOp_eq_of_auxModes`, `padeCotA_two_mul_div_padeCotB_two_mul`, `cavityPadeSymbol`, `tendsto_cavityPadeSymbol`, `tendsto_sqrt_padeCotPoleNat_mul_pi`, `regularizedSymbol`, `mixedSymbol`, `minPoleAuxTerms`, `mem_propagatingPoleFinset_iff` |
| Section 5 ($D$-subdomain partitions & Neumann walls) | `Papers/arxiv_2205_06518/Generalizations.lean` | `SubdomainPartition`, `uniformSubdomainPartition`, `uniformSubdomainPartition_eight_max_wallDist`, `neumannCavityDtNSymbol`, `IsNeumannFourierModeSchwarzStep.eq_zero_of_two_step_neumannCavityDtNSymbol`, `tendsto_neumannCavityMLSymbol`, `tendsto_neumannCavityPadeSymbol` |
| Section 6 (unbounded Sommerfeld DtN comparison) | `Papers/arxiv_2205_06518/UnboundedComparison.lean` | `HasSommerfeldRadiation`, `IsUnboundedHelmholtzSolution`, `unboundedDtNSymbol`, `tendsto_cavityDtNSymbol_sub_unboundedDtNSymbol_atTop`, `unboundedInCavityConvRadius_eq_ite`, `schwarzConvRadius_unboundedOO0Symbol` |
| Section 7 (excited BVP, $L^2$ error, $2 \times 2$ mode spectrum, benchmark counts) | `Papers/arxiv_2205_06518/AnalyticalValidation.lean` | `IsExcitedCavitySolution`, `closedFormCavitySol`, `eq_closedFormCavitySol_of_isExcitedCavitySolution`, `cavityTransmissionOp_asymmetry_witness`, `cavityRelativeL2Error_eq_zero_iff`, `modeIterMatrixA`, `modeSystemMatrixF`, `modeSystemMatrixF_mul_conjTranspose_ne_iff`, `card_filter_propagatingModes_of_benchmark`, `minPoleAuxTerms_uniformEight_maxWallDist_of_benchmark` |

## Verification Commands

From the repository root:

```bash
lake build --no-ansi -q PaperLib.NumericalAnalysis.Approximation.PadeCotangent 'Papers.arxiv_2205_06518'
lake exe runLinter --no-build PaperLib.NumericalAnalysis.Approximation.PadeCotangent 'Papers.arxiv_2205_06518'
lake exe axioms --module 'Papers.arxiv_2205_06518'
```
