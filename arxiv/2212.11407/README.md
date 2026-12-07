# Formalization of `arXiv:2212.11407v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Analysis of an Explicit, High-Order Semi-Lagrangian Nodal Method*
- **Author(s)**: Gustaaf B. Jacobs, Hareshram Natarajan, Pavel Popov, David A. Kopriva
- **Copyright**: Copyright © 2022 Gustaaf B. Jacobs, Hareshram Natarajan, Pavel Popov, David A. Kopriva (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.11407 (`arXiv:2212.11407v2`); arXiv math.NA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all continuous and discrete constructions, conservation laws,
least-squares projections, Modified Equation error expansions, critical zero-diffusion weights,
order-$P$ consistency and dispersion/diffusion analyses, matrix conditioning results, $P = 2$
eigenvalue/regime transitions, and Section 4 analytical sine-wave comparisons in
`arXiv:2212.11407v2`, strictly inside namespace
`Papers.arxiv_2212_11407` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
with zero `sorry`s and no custom axioms. Computational PDE benchmark plots in Section 4 (such as
numerical convergence tables and `L²` simulation error trajectories in Figures 6–11)
are outside the formal theorem scope; the analytical Section 4 sine benchmark, dispersion-to-diffusion
ratios, critical-$\omega$ instability, and Figure 5 continuous eigenvalue sweeps are formally verified.
Mathematical discrepancies identified in the preprint are documented with compiling counterexamples
and sharp repairs in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Source Coverage | Key Results |
| :--- | :--- | :--- |
| [Defs.lean](Papers/arxiv_2212_11407/Defs.lean) | Sec. 1–2 (`main.tex`) | Conservation laws, characteristic transport, element maps, Chebyshev–Gauss nodes (and Eq. (5) discrepancy), Lagrange projection, `(P + 3)`-point least-squares normal system (`posDef_slNormalMatrix`, `existsUnique_slBoundaryFitError_min`) |
| [ZerothOrder.lean](Papers/arxiv_2212_11407/ZerothOrder.lean) | Sec. 3.1 (`main.tex`) | `P = 0` scheme, conservation (`sum_slZeroPeriodicStep`), 4th-order Modified Equation (`abs_slZeroTruncationError_sub_modifiedEq_le`), Sec. 3.1.1 discrepancies, sharp `1 / √3` Von Neumann and periodic `ℓ²` stability (`slZero_vonNeumann_stable_iff`, `isPeriodicL2NonExpansive_slZeroPeriodicStep`) |
| [FirstOrderScheme.lean](Papers/arxiv_2212_11407/FirstOrderScheme.lean) | Sec. 3.2, 3.3.3 (`main.tex`, `upwind_generalspacing_2order.tex`, `lf_generalspacing_2order.tex`, `lf_generalspacing_Norder.tex`) | `P = 1` least-squares normal system (`slFirstFitError_le_forall_iff`), `slFirstPrintedC1`/`slFirstPrintedSymmetricE3` discrepancies, upwind & weighted Lax–Friedrichs stencils, Fourier eigenmode action (`slFirstUpwind_fourierMode_action`), sharp `α = 1 / 4` cell-Nyquist (`1 + √2`, `√2`) vs. full-spectrum (`2`, `4 / 3`) Von Neumann bounds |
| [GeneralOrder.lean](Papers/arxiv_2212_11407/GeneralOrder.lean) | Sec. 3.3 (`lf_generalspacing_Norder.tex`) | Square & advected Vandermonde operators, 3-element and periodic/zero-neighbor amplification matrices (`slPeriodicAmpMatrix_mulVec_const`) + Eq. (121)/(124) discrepancies, equidistant convergence (`abs_slGeneralCenterStep_truncationError_le`), exact `P = 2` and `P = 4` Modified Equations, Sec. 3.3.2 effective wavenumber (`slEffectiveWavenumber_even_im_and_odd_re`) |
| [FirstOrderModifiedEq.lean](Papers/arxiv_2212_11407/FirstOrderModifiedEq.lean) | Sec. 3.2.1–3.2.2, Sec. 4 (`upwind_generalspacing_2order.tex`, `lf_generalspacing_2order.tex`, `numericaltests.tex`) | `P = 1` upwind & LF 4th/5th-order Modified Equations, CFL consistency & dispersion/zero-diffusion discrepancies, critical `slFirstCriticalOmega` (`slFirstLFDiffCoeff_cfl_eq_zero_iff`), Sec. 4 asymptotic ratios, critical-`ω` 4th-derivative dissipation (`slFirstLFFourthCoeff_critical_chebyshev_neg`), and higher-order Von Neumann instability (`exists_one_lt_norm_slFirstAmplification_critical_quarter`) |
| [SpectralStability.lean](Papers/arxiv_2212_11407/SpectralStability.lean) | Sec. 3.2, 3.3.3, 4 (`lf_generalspacing_Norder.tex`, `numericaltests.tex`) | `P = 1` general-order bridge (`slGeneralCenterStep_one_upwind_eq_slFirstUpwindSampledStep`), normal-matrix scaling/PosDef/conditioning and diagonal-dominance counterexample (`slNormalMatrix_not_diagDominant_witness`), Vandermonde shift conditioning, joint sine-benchmark witness (`slBenchmark_sineWave_joint_consistency_and_stability`) |
| [EigenvalueStability.lean](Papers/arxiv_2212_11407/EigenvalueStability.lean) | Sec. 3.3.3 & Fig. 5 (`lf_generalspacing_Norder.tex`, `Lambda1.pdf`–`Lambda4.pdf`) | Exact `P = 2` periodic & zero-neighbor charpolys (`charpoly_slPeriodicAmpMatrix_two`, `charpoly_slZeroNeighborAmpMatrix_two_uniform`, `charpoly_slPrintedZeroNeighborAmpMatrix_two_uniform`), complex-conjugate unit-disk stability & `ω = 3` instability, Sec. 3.3.3 printed-formula & Eq. (121) discrepancies, discrete rational Figure 5 regime witnesses |
| [EigenvalueSweeps.lean](Papers/arxiv_2212_11407/EigenvalueSweeps.lean) | Sec. 3.3.3 & Fig. 5 (`lf_generalspacing_Norder.tex`, `Lambda1.pdf`–`Lambda4.pdf`) | Continuous-parameter `P = 2` eigenvalue sweeps over continuous `|Δt / Δx|` intervals: printed Figure 5 real-spectrum intervals, IVT branch-merging thresholds (`slPrintedZeroNeighborAmpMatrix_two_uniform_merge_exists`), and `r → 0⁺` limits across `ω ∈ [0, 3]`, plus `ω = 1` sweeps for printed complex-conjugate intervals and all repaired zero-neighbor matrices |

## Formalization Notes

This document records mathematical discrepancies identified in the compiled LaTeX source of
Gustaaf B. Jacobs, Hareshram Natarajan, Pavel Popov, and David A. Kopriva, *Analysis of an
Explicit, High-Order Semi-Lagrangian Nodal Method* (`arXiv:2212.11407v2`), together with compiling
counterexamples and sharp repairs formalized in `Papers.arxiv_2212_11407`.

1. **Section 2, Eq. (5) (`main.tex`, line 199)**:
   The $(P + 1)$ Chebyshev–Gauss quadrature nodes on $[0, 1]$ are printed with denominator $P$
   instead of $P + 1$. At $P = 1$, the printed formula `chebyshevGaussPrintedNode 1` evaluates to
   $1/2$ at both $m = 0$ and $m = 1$ (`not_injective_chebyshevGaussPrintedNode_one` in
   `Papers/arxiv_2212_11407/Defs.lean`). Replacing $P$ by $P + 1$ (`chebyshevGaussRefNode`)
   yields strictly increasing nodes in $(0, 1)$ for all $P$ (`strictMono_chebyshevGaussRefNode`)
   and matches the $P = 1$ spacing $\alpha = 1 / (2\sqrt{2})$ in Figure 3
   (`chebyshevGaussCenteredNode_one_zero`, `chebyshevGaussCenteredNode_one_one`).

2. **Section 3.1.1, Eq. (24) (`main.tex`, lines 355–372)**:
   For the $P = 0$ Lax–Friedrichs semi-Lagrangian scheme, the printed Modified Equation states
   diffusion coefficient $\frac{1}{3}\frac{\Delta x^2}{\Delta t} - \frac{1}{2}\Delta t\,a^2$
   (`slZeroPrintedDiffCoeff`, implying diffusion positivity for $\mathrm{cfl} \le \sqrt{2/3}$) and
   dispersion coefficient $\frac{1}{6}\Delta x^2 a + \frac{1}{6}\Delta t^2 a^3$
   (`slZeroPrintedDispCoeff`; similarly Remark 1 at line 344 informally writes $(\Delta x^2)/3$
   when subtracting $\frac{1}{3} Q_i^n$). Because
   $\frac{1}{6}(Q_{i-1}^n + 4 Q_i^n + Q_{i+1}^n) - Q_i^n = \frac{1}{6}(Q_{i-1}^n - 2 Q_i^n + Q_{i+1}^n)$
   (`slZero_avgStencil_sub_center`) and the centered difference enters with a minus sign, the exact
   coefficients are $\frac{1}{6}\frac{\Delta x^2}{\Delta t} - \frac{1}{2}\Delta t\,a^2$
   (`slZeroDiffCoeff`) and $-\frac{1}{6}\Delta x^2 a + \frac{1}{6}\Delta t^2 a^3$
   (`slZeroDispCoeff`), proved in `abs_slZeroTruncationError_sub_modifiedEq_le`
   (`Papers/arxiv_2212_11407/ZerothOrder.lean`). Counterexamples on $(x - t)^2$ and $(x - t)^3$
   include `slZeroTruncationError_quadratic_erratum_quarter`,
   `slZeroTruncationError_cubic_erratum_quarter`, and
   `slZeroTruncationError_quadratic_neg_at_three_fifths` (at $\mathrm{cfl} = 3/5 \le \sqrt{2/3}$,
   where `slZeroPrintedDiffCoeff > 0` while the residual is negative and the periodic step is
   $\ell^2$-unstable by `not_isPeriodicL2NonExpansive_slZeroPeriodicStep_three_fifths`). The sharp
   diffusion-positivity and Von Neumann stability condition is $\mathrm{cfl} \le 1/\sqrt{3}$
   (`slZeroDiffCoeff_cfl_nonneg_iff`, `slZero_vonNeumann_stable_iff`).

3. **Section 3.2 (`main.tex`, lines 444–447, 464–469)**:
   The printed $P = 1$ least-squares intercept formula writes $8 E_3 - E_3 E_4$ (`slFirstPrintedC1`)
   instead of $8 E_3 - E_4^2$ (`slFirstOptC1`), and the symmetric specialization prints
   $E_3 = \Delta x^2(1/2 + 2\alpha)$ (`slFirstPrintedSymmetricE3`) instead of
   $\Delta x^2(1 + 4\alpha^2)$ (`slFirstE3_symmetric`). Counterexamples:
   `slFirstPrintedC1_degenerate_shifted_one`, `slFirstPrintedC1_erratum_half`, and
   `slFirstPrintedSymmetricE3_erratum_quarter` (`Papers/arxiv_2212_11407/FirstOrderScheme.lean`).
   Sharp normal-system uniqueness and optimality are proved in `slFirstFitError_le_forall_iff`
   and `slFirstE3_symmetric`.

4. **Sections 3.2.1–3.2.2 (`upwind_generalspacing_2order.tex`, lines 52, 57–58; `lf_generalspacing_2order.tex`, lines 107, 117, 167)**:
   - Both the upwind and weighted Lax–Friedrichs $P = 1$ Modified Equations print
     $-\frac{1}{6} a^3 \Delta t^2$ (`slFirstLFPrintedDispCoeff`) instead of
     $+\frac{1}{6} a^3 \Delta t^2$ (`slFirstLFDispCoeff`, `slFirstUpwindDispCoeff`), refuted on
     $(x - \tau)^3$ in `slFirstLFTruncError_cubic_erratum` and repaired in
     `abs_slFirstLFTruncError_sub_modifiedEq_le` (`Papers/arxiv_2212_11407/FirstOrderModifiedEq.lean`).
   - `upwind_generalspacing_2order.tex` line 57 prints reversed signs
     $-2\,\mathrm{cfl}^2(\alpha - 1/2)^2 - \mathrm{cfl}(\alpha - 1/2)$ in the CFL-substituted
     diffusion numerator (`slFirstUpwindPrintedCflDiffFactor`), refuted on $(x - \tau)^2$ in
     `slFirstUpwindTruncError_quadratic_cfl_erratum` and repaired in
     `slFirstUpwindDiffCoeff_cfl` and `abs_slFirstUpwindTruncError_cfl_le`. In addition, line 58
     prints $-\frac{\mathrm{cfl}^2(1 - 2\alpha)^2}{24}$ instead of
     $+\frac{\mathrm{cfl}^2(1 - 2\alpha)^2}{24}$ and omits $\mathrm{cfl}$ in the denominator of
     $-\frac{\alpha^2}{6\,\mathrm{cfl}\,(1 - 2\alpha)}$ (`slFirstUpwindPrintedCflDispCoeff`),
     refuted on $(x - \tau)^3$ at $\alpha = 1/4, \mathrm{cfl} = 1/2$ in
     `slFirstUpwindTruncError_cubic_cfl_erratum` (divided residual $-3/64$ vs printed $+3/64$)
     and repaired in `slFirstUpwindDispCoeff_cfl`.
   - The zero-diffusion condition in Section 3.2.2 (`lf_generalspacing_2order.tex`, line 167) prints
     denominator $\alpha^2 - 1/2$ (`slFirstPrintedZeroDiffLHS`) instead of $(\alpha - 1/2)^2$. At
     Chebyshev nodes $\alpha = 1/(2\sqrt{2})$ and $\mathrm{cfl} = 1/10$, the printed formula gives
     $\omega = 206/3$ with `slFirstLFDiffCoeff > 0` (`slFirstLFDiffCoeff_printedZeroDiffRoot_pos`),
     whereas the exact critical weight `slFirstCriticalOmega` is
     $-598 - 400\sqrt{2} \approx -1163.685$ (`slFirstLFDiffCoeff_cfl_eq_zero_iff`,
     `slFirstCriticalOmega_chebyshev_one_tenth_mem_Ioo`), matching $\omega_{\mathrm{critical}} =
     -1163.68$ in Section 4.4.

5. **Section 3.3 (`lf_generalspacing_Norder.tex`, lines 129–316, 688–736)**:
   The printed element and periodic amplification matrices (`slPrintedPeriodicAmpMatrix`,
   `slPrintedZeroNeighborAmpMatrix`) carry an extraneous overall minus sign, average weight $a/2$
   instead of $1/2$ (omitting $a$ in the Lax–Friedrichs jump term), and swapped left/right face
   signs/coordinates. Counterexamples: `slPrintedPeriodicAmpMatrix_erratum_unit_speed`
   ($M_{\mathrm{per}}\mathbf{1} = -\mathbf{1}$ at $a = 1, \Delta t = 0$),
   `slPrintedPeriodicAmpMatrix_erratum_double_speed` ($M_{\mathrm{per}}\mathbf{1} = -\frac{5}{3}\mathbf{1}$
   at $P = 0, a = 2, \Delta t = 0$, in `Papers/arxiv_2212_11407/GeneralOrder.lean`), and
   `slLiteralPrintedZeroNeighborAmpMatrix_two_erratum` (giving eigenvalues $\{-1, -18/35, -3/5\}$
   at $P = 2, \alpha = 1/4, a = 1, \Delta t = 0$, in `Papers/arxiv_2212_11407/EigenvalueStability.lean`).
   Sharp repairs: `slPeriodicAmpMatrix_mulVec_const` ($M_{\mathrm{per}}\mathbf{1} = \mathbf{1}$),
   `charpoly_slPeriodicAmpMatrix_two`, `hasEigenvalue_one_slPeriodicAmpMatrix_two`, and
   `charpoly_slZeroNeighborAmpMatrix_two_dt_zero`.

6. **Section 3.3.3 (`lf_generalspacing_Norder.tex`, line 701)**:
   The discussion of the normal matrix $A$ states that $\Delta x$ powers sit in denominators,
   possibly causing loss of positive definiteness for small $\Delta x$, and describes $A$ as
   diagonally dominant. In fact $A_{r,m} = \Delta x^{r+m} A_{\mathrm{unit},r,m}$
   (`slNormalMatrix_scale`), $A$ is strictly positive definite for every $\Delta x \neq 0$
   (`posDef_slNormalMatrix_scaled`) while its condition number blows up as $\Delta x \to 0^+$ via
   $A_{0,0} / A_{P,P} \to +\infty$ (`tendsto_slNormalMatrix_diag_ratio_atTop`), and diagonal
   dominance already fails at $P = 2$, $\alpha = 1/4$, $\Delta x = 1$
   (`slNormalMatrix_not_diagDominant_witness` in `Papers/arxiv_2212_11407/SpectralStability.lean`).

7. **Section 3.3.3 (`lf_generalspacing_Norder.tex`, lines 709–716)**:
   For $P = 2$ periodic advection at $a = 1$, the printed eigenvalue formula
   $[-(\alpha^2 - 16\omega)/(\alpha^2 + 16), -1, -1]$ evaluates at $\alpha = 1/4, \omega = 1,
   \Delta t / \Delta x = 1/2$ to $255/257$, which is not in the spectrum of
   `slPrintedPeriodicAmpMatrix` (whose true non-unit eigenvalue is $-3/5$, proved in
   `charpoly_slPrintedPeriodicAmpMatrix_two` and
   `slPrintedPeriodicAmpMatrix_two_printedFormula_erratum` in
   `Papers/arxiv_2212_11407/EigenvalueStability.lean`). Moreover, the accompanying assertion that
   complex-conjugate eigenvalues imply instability is refuted for both the repaired periodic matrix
   (`slPeriodicAmpMatrix_two_complex_conjugate_yet_stable`, where $\alpha = 1/4, \omega = 1,
   \Delta t/\Delta x = 1/2$ yields non-real conjugate eigenvalues with $|\mu|^2 = 1/5$ and all
   eigenvalues in $|\mu| \le 1$, while real instability $|\mu| > 1$ occurs at $\omega = 3$ by
   `slPeriodicAmpMatrix_two_unstable_omega_three`) and the repaired zero-neighbor matrix
   (`slZeroNeighborAmpMatrix_two_complex_conjugate_yet_stable`).

8. **Section 3.3.1 (`lf_generalspacing_Norder.tex`, lines 48 and 417–419)**:
   The printed $P = 4$ Modified Equation prints the leading fifth-derivative coefficient with an
   overall positive sign (`slFourthOrderPrintedDispCoeff`, omitting $-a$), whereas the exact
   coefficient is `slFourthOrderDispCoeff` (`slGeneralCenterStep_P4_quintic_travelingWave` in
   `Papers/arxiv_2212_11407/GeneralOrder.lean`). Counterexample `slGeneralCenterStep_P4_quintic_erratum`
   on $q(x, t) = (x - t)^5$ at $a = 1, \Delta x = 1, \mathrm{cfl} = 1, \omega = 0$ evaluates the
   exact divided truncation residual to $70/81 > 0$, refuting
   $120 \cdot \mathrm{slFourthOrderPrintedDispCoeff} = -70/81 < 0$. (In the same section, line 48
   also prints $\xi_i^{P+1}$ instead of $\xi_i^P$ in the row basis $\mathbf{v}_i$.)

9. **Section 3.3.2 (`lf_generalspacing_Norder.tex`, lines 439, 445; Fig. 4 `DiffusionDispersionRelation_First9terms.jpg`)**:
   Substituting $\phi = e^{(r - i s) t} e^{i \kappa x}$ into $\partial_t \phi + a\,\partial_x \phi = 0$
   and the Modified Equation, lines 439 and 445 print $\{(r - i s t) + i \kappa\} \phi = 0$ and
   $\{(r - i s t) + i \kappa^\star\} \phi = 0$, spuriously multiplying $s$ by $t$ and omitting the
   wave speed $a$ on $i\kappa$ and $i\kappa^\star$. Counterexample `slFourierAnsatz_printedDispersion_erratum`
   (`Papers/arxiv_2212_11407/GeneralOrder.lean`) exhibits exact advection solutions at
   $(a = 1, r = 0, s = 1, \kappa = 1, t = 2)$ and $(a = 2, r = 0, s = 2, \kappa = 1, t = 0)$ where
   the printed bracket is nonzero; the exact residual $((r - i s) + i a \kappa)\,\phi$ and
   dispersion/diffusion extraction $-\mathrm{Re}(\kappa^\star) = -s/a$, $\mathrm{Im}(\kappa^\star) = r/a$
   are proved in `slFourierAnsatz_advection_residual`, `slFourierAnsatz_modifiedEq_residual`, and
   `slEffectiveWavenumber_re_im_of_dispersion`. In addition, Figure 4
   (`DiffusionDispersionRelation_First9terms.jpg`, line 467) swaps the `-Real(\kappa^\star)` and
   `Imag(\kappa^\star)` y-axis labels between panels (a) and (b) relative to lines 451–452.

10. **Section 3.3.3 (`lf_generalspacing_Norder.tex`, line 727)**:
    For the $P = 1$ ($\alpha = 1/4$) upwind and standard ($\omega = 1$) Lax–Friedrichs schemes,
    line 727 reports Von Neumann CFL stability limits $1 + \sqrt{2}$ and $\sqrt{2}$, respectively.
    Both limits hold sharply on the cell-Nyquist phase band $\phi = k\,\Delta x / 4 \in
    [-\pi/4, \pi/4]$ (`slFirstUpwind_vonNeumann_cellNyquist_iff` and
    `slFirstStdLF_vonNeumann_cellNyquist_iff` in `Papers/arxiv_2212_11407/FirstOrderScheme.lean`),
    whereas across all Fourier phases $\phi \in \mathbb{R}$ (verified via
    `slFirstUpwind_fourierMode_action`) the sharp stability intervals are $\mathrm{cfl} \in [0, 2]$
    and $|\mathrm{cfl}| \le 4/3$ (`slFirstUpwind_vonNeumann_allModes_iff`,
    `slFirstStdLF_vonNeumann_allModes_iff`). At the sub-cell Nyquist phase $\phi = \pi / 2$, the
    amplification norms equal $\sqrt{2} > 1$ and $3\sqrt{2}/4 > 1$
    (`norm_slFirstUpwindAmplification_one_add_sqrt_two_pi_div_two`,
    `norm_slFirstStdLFAmplification_sqrt_two_pi_div_two`), refuting full-spectrum stability at
    those thresholds (`not_forall_norm_slFirstUpwindAmplification_le_one_one_add_sqrt_two`,
    `not_forall_norm_slFirstStdLFAmplification_le_one_sqrt_two`).

11. **Section 3.3.3 & Figure 5 (`lf_generalspacing_Norder.tex`, lines 718–736; `Lambda1.pdf`–`Lambda4.pdf`)**:
    In addition to the discrete rational regime witnesses in `Papers/arxiv_2212_11407/EigenvalueStability.lean`,
    `Papers/arxiv_2212_11407/EigenvalueSweeps.lean` formalizes continuous-parameter curve sweeps
    across continuous $|\Delta t / \Delta x|$ intervals for both the Figure 5 matrix
    `slPrintedZeroNeighborAmpMatrix` and the repaired matrix `slZeroNeighborAmpMatrix`: for
    `slPrintedZeroNeighborAmpMatrix`, the real-spectrum intervals, IVT branch-merging thresholds,
    and $\Delta t / \Delta x \to 0^+$ lower-branch limits (`-1`) are proved over $\omega \in [0, 3]$
    (`slPrintedZeroNeighborAmpMatrix_two_uniform_real_interval`,
    `slPrintedZeroNeighborAmpMatrix_two_uniform_merge_exists`,
    `slPrintedZeroNeighborAmpMatrix_two_uniform_lowerBranch_tendsto_neg_one`, and Chebyshev
    counterparts `slPrintedZeroNeighborAmpMatrix_two_chebyshev_{real_interval,merge_exists,lowerBranch_tendsto_neg_one}`),
    whereas the post-merge complex-conjugate intervals
    (`slPrintedZeroNeighborAmpMatrix_two_uniform_complex_interval`,
    `slPrintedZeroNeighborAmpMatrix_two_chebyshev_complex_interval`) and all eight repaired-matrix
    sweeps (`slZeroNeighborAmpMatrix_two_uniform_*` and `slZeroNeighborAmpMatrix_two_chebyshev_*`,
    with $\Delta t / \Delta x \to 0^+$ unit-branch limit `1`) are proved at fixed $\omega = 1$.

12. **Section 4.4 (`numericaltests.tex`, line 89)**:
    At $\omega = \omega_{\mathrm{critical}}$ (`slFirstCriticalOmega`), `numericaltests.tex` line 89
    observes that the fourth-derivative Modified Equation coefficient $a_3$ (`slFirstLFFourthCoeff`)
    is negative and concludes: *"Thus the solution is mildly anti-diffusive and hence becomes weakly
    unstable."* In fact, for $q_t + a\,q_x = c_4\,q_{xxxx}$, substituting the Fourier mode
    $e^{(r - i s)t + i\kappa x}$ yields $(r - i s) + i a\kappa = c_4(i\kappa)^4 = +c_4\kappa^4$, so
    $r = c_4\kappa^4$; equivalently, in `slEffectiveWavenumber_even_im_and_odd_re`
    (`Papers/arxiv_2212_11407/GeneralOrder.lean`), $m = 4$ carries $(-1)^{4/2} = +1$. Thus $c_4 < 0$
    (`slFirstLFFourthCoeff_critical_quarter_neg`, `slFirstLFFourthCoeff_critical_chebyshev_neg`)
    gives $r < 0$, which is fourth-order **dissipative** (damping low wavenumbers), matching the
    strictly positive leading term $+\frac{310199}{40000}\sin^4\phi$ in
    `one_sub_norm_sq_slFirstAmplification_critical_quarter`
    (`Papers/arxiv_2212_11407/FirstOrderModifiedEq.lean`). The observed instability at
    $\omega = -198$ instead comes from the alternating higher-order negative terms
    ($-\frac{250539}{8000}\sin^6\phi$ and $-\frac{930699}{10000}\sin^{10}\phi$), witnessed at
    $\phi = \pi/2$ in `norm_slFirstAmplification_critical_quarter_pi_div_two` (`101/20 > 1`) and
    `exists_one_lt_norm_slFirstAmplification_critical_quarter`.

