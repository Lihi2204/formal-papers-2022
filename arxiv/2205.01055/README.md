# Formalization of `arxiv-2205.01055`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Title**: *Instabilities Appearing in Cosmological Effective Field theories: When and How?*  
**Authors**: Jean-Pierre Eckmann, Farbod Hassani, and Hatem Zaag  
**Source**: `main.tex` (`arXiv:2205.01055v2`)  
**Lean Umbrella**: `Papers.arxiv_2205_01055` (`Papers/arxiv_2205_01055.lean`, namespace `Papers.arxiv_2205_01055`)

## Source & Attribution

- **Title**: *Instabilities Appearing in Cosmological Effective Field theories: When and How?*
- **Author(s)**: Jean-Pierre Eckmann, Farbod Hassani, Hatem Zaag
- **Source**: [https://arxiv.org/abs/2205.01055](https://arxiv.org/abs/2205.01055) (`arXiv:2205.01055v2`, submitted 2022-05-02, updated 2023-02-21); DOI: [10.1088/1361-6544/ace769](https://doi.org/10.1088/1361-6544/ace769)
- **Copyright**: Copyright © 2022–2023 Jean-Pierre Eckmann, Farbod Hassani, Hatem Zaag (retained by the original author(s) / copyright holder(s) under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 subject to its disclaimer of warranties and limitation of liability (Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2205_01055.lean` and `Papers/arxiv_2205_01055/**/*.lean`) and accompanying `README.md` (`## Formalization Notes`) are a modified, adapted work generated autonomously by AI from the source preprint: informal definitions, lemmas, and theorems were translated into Lean 4 declarations with machine-checked proofs (and statement-level formalization divergences recorded under `## Formalization Notes` below). Nothing in this formalization implies endorsement by, or affiliation with, the original authors or copyright holders.

## Mathematical Summary

This directory contains a complete, `sorry`-free Lean 4 formalization of `arXiv:2205.01055v2` on the
$(1 + 1)$-dimensional nonlinear effective-field-theory wave equation
$$\partial_t^2 u(t, x) = \alpha (\partial_x u(t, x))^2 + \beta \partial_x^2 u(t, x).$$
The formalization establishes the local-in-time Cauchy theory, maximal lifespan-domain geometry,
and both mechanisms of finite-time singularity formation studied in the paper:

1. **Local Cauchy theory for $\beta = 0$ (Section 1, Eq. (1.1))**:
   Disproof that the compactly supported Fourier-transform space is preserved by the
   quadratic nonlinearity $(\partial_x u)^2$ (`ZeroBetaCauchy.lean`), strengthened via $L^2 \to L^\infty$
   and $L^2 \to L^4$ Bernstein inequalities to pure $L^2$-bounded and $L^2$-continuous classical
   solutions (`ZeroBetaBernstein.lean`), paired with a sharp repaired local-in-time contraction-mapping
   existence theorem in the exponentially weighted real-analytic Fourier–Wiener space
   (`ZeroBetaAnalyticSpace.lean`, `ZeroBetaAnalyticVolterra.lean`, `ZeroBetaAnalyticCauchy.lean`)
   instantiated explicitly on Lorentzian data.
2. **Localized V-type curvature blowup ($\beta = 0$, Section 1, Section 2, Appendix A)**:
   Complete analysis of the critical-point curvature ODE $\ddot{b}(t) = 2\alpha b(t)^2$ for
   $b(t) = \partial_x^2 u(t, 0)$, the elliptic blowup and turning integrals $t_+$ and $t_-$, the
   four-case dichotomy of Proposition 2.1 (with sharp $c \ne 0$ repair and exact global decay law
   when $c = 0$), exact quadratic attainment realizations, the universal scaling law
   $t_+(\alpha, g''(0)) = A / (\alpha^{1/3} g''(0)^{1/3})$ with certified bounds
   $2.53 < A < 2.56$ (`vTypeScalingConst_mem_Ioo_sharp`), and dominant critical-point selection
   across multiple extrema.
3. **Local Cauchy theory, backward-cone uniqueness, and maximal lifespan dichotomy ($\beta > 0$,
   Section 1, Appendix B)**:
   Counterexample showing raw $W^{1,\infty}(\mathbb{R}) \times L^\infty(\mathbb{R})$ tent data fails
   strong $C([0, t_0], W^{1,\infty} \times L^\infty)$ time continuity
   (`WaveTentCounterexample.lean`, `WaveRawW1InftyCauchy.lean`), local mild existence for raw
   $W^{1,\infty} \times L^\infty$ and $C_b^1 \times C_b$ data and sharp strong
   $W^{1,\infty} \times L^\infty$ continuity for $BUC^1 \times BUC$ data (`WaveCauchy.lean`),
   classical $C^2$ regularity upgrade for $C_b^2 \times C_b^1$ data (`WaveClassicalUpgrade.lean`),
   backward-light-cone uniqueness and finite speed of propagation (`WaveConeUniqueness.lean`),
   smooth cutoff localization and classical cone Duhamel representation (`WaveConeDuhamel.lean`),
   local upward slice extension (`WaveConeExtension.lean`), and maximal cone-union gluing yielding
   the global vs. $(1/\sqrt{\beta})$-Lipschitz lifespan-domain dichotomy
   (`WaveMaximalLifespan.lean`, building on the reusable cone-union geometry leaf
   `PaperLib/Analysis/PDE/Wave1D/ConeLifespan.lean`).
4. **Advancing-front M-type blowup ($\alpha > 0, \beta > 0$, Section 1, Section 3, Appendix B,
   Appendix C)**:
   Inhomogeneous 1D d'Alembert / Duhamel representation on `TauCeti.PDE.dAlembert`, nonlinear finite
   speed of propagation via backward-light-cone energy estimates, the characteristic slice bound of
   Lemma B.3, a four-stage ODE bootstrap retaining the exact $(t + X)$ denominator to yield an
   explicit computable upper bound `mTypeBlowupHorizon`, finite-time blowup for both classical
   (`MTypeBlowup.lean`) and mild $W^{1,\infty} \times L^\infty$ (`MildMTypeBlowup.lean`) slab and
   $(1/\sqrt{\beta})$-Lipschitz cone-lifespan solutions for all $\alpha > 0, \beta > 0$, finite-speed
   boundary-arrival bounds on $[-\pi, \pi]$, unified $(\alpha > 0, \beta \ge 0)$ finite-time
   blowup on smooth compactly supported $C_c^\infty((-1, 1))$ Gaussian-cutoff initial data, and
   specialization of both the maximal mild and classical dichotomies to arbitrary Theorem B.1 data
   and `compactGaussianBump`.

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2205_01055/Defs.lean` | Classical slab, global, and cone-lifespan PDE predicates, backward-light-cone characterization, $(\alpha, \beta)$ rescaling equivalences, explicit quadratic V-type blowup wave, elliptic integral invariants, non-vacuity witnesses, and Section 1 / Appendix B counterexamples. |
| `Papers/arxiv_2205_01055/MildWaveDefs.lean` | Mild backward-cone, slab, global, and cone-lifespan solution predicates (`IsNormalizedMildWaveSolOn`, `IsMildCosmologicalWaveSolBefore`, `IsMildGlobalCosmologicalWaveSol`, `IsMildConeLifespanWaveSol`), unconditional global mild witnesses (`isMildGlobalCosmologicalWaveSol_affine`, `isMildGlobalCosmologicalWaveSol_zero_alpha_cos_sin`), and $(\alpha, \beta)$ rescaling bridges. |
| `Papers/arxiv_2205_01055/ZeroBetaCauchy.lean` | Section 1 ($\beta = 0$) compact-Fourier-support counterexamples formulated directly via `MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ` (`compactFourier_sinc_scaled`, `not_compactFourier_deriv_sinc_sq`, `zero_beta_duhamel_escapes_compactFourier`, `no_compactFourier_L2_sol_of_sinc`, `no_compactFourier_classical_sol_of_sinc_of_L2_diff_sq_le`, `no_compactFourier_classical_sol_of_sinc_of_memLp_four`) and bridges to analytic Cauchy existence (`exists_hermitianL1_of_compactFourier`, `exists_analytic_zero_beta_cauchy_sol_of_compactFourier`, `exists_analytic_zero_beta_sol_of_sinc`). |
| `Papers/arxiv_2205_01055/ZeroBetaBernstein.lean` | Sharp $L^2 \to L^\infty$ and $L^2 \to L^4$ Bernstein inequalities for compactly Fourier-supported real functions (`abs_deriv_le_of_compactFourier`, `deriv_sq_le_of_compactFourier`, `integrable_deriv_pow_four_of_compactFourier`, `memLp_four_deriv_of_compactFourier`, `integral_deriv_pow_four_le_of_compactFourier`, `sinc_bernstein_witness`) and strengthened $\beta = 0$ compact-Fourier disproofs assuming only local $L^2$ boundedness or $t \to 0^+$ $L^2$-continuity (`no_compactFourier_classical_sol_of_sinc_of_L2_bound`, `no_compactFourier_classical_sol_of_sinc_of_locally_uniform_L2_bound`, `no_compactFourier_classical_sol_of_sinc_of_eLpNorm_bound`, `no_compactFourier_classical_sol_of_sinc_of_continuous_L2`). |
| `Papers/arxiv_2205_01055/ZeroBetaAnalyticSpace.lean` | Hermitian $L^1(\mathbb{R})$ subspace (`hermitianL1Submodule`), exponentially weighted real-analytic Fourier evaluation (`analyticFourierEval`, `realAnalyticFourierEval`), and spatial smoothness/product estimates. |
| `Papers/arxiv_2205_01055/ZeroBetaAnalyticVolterra.lean` | Time-shrinking analytic weight operator, Volterra Duhamel contraction in $C([0, T], L^1_{\mathrm{herm}}(\mathbb{R}))$, and Banach fixed-point existence (`exists_volterra_fixedPoint`). |
| `Papers/arxiv_2205_01055/ZeroBetaAnalyticCauchy.lean` | $C^\infty$ regularity tower and sharp local-in-time analytic Cauchy existence for $u_{tt} = \alpha u_x^2$ (`exists_analytic_zero_beta_cauchy_sol`) with explicit Lorentzian witness (`exists_analytic_zero_beta_sol_witness`). |
| `Papers/arxiv_2205_01055/CurvatureElliptic.lean` | Cubic radicand factorization, desingularization, and improper-integral convergence/divergence of `vTypeBlowupTime` and `vTypeTurningTime`. |
| `Papers/arxiv_2205_01055/CurvatureScaling.lean` | Positivity, tight rational bounds $2.53 < \mathrm{vTypeScalingConst} < 2.56$, and Remark 2.2 scaling law for `vTypeBlowupTime`. |
| `Papers/arxiv_2205_01055/CurvatureODE.lean` | Autonomous curvature ODE $\ddot{b} = 2\alpha b^2$ uniqueness, four-case maximal smooth trajectories, and spatially quadratic PDE solutions. |
| `Papers/arxiv_2205_01055/VTypeBlowup.lean` | Integral reformulation of $u_{tt} = \alpha u_x^2$, critical-point ODE reduction, Proposition 2.1(ii) counterexamples, Proposition 2.1(i)–(iv) curvature blowup/decay dichotomy, Remark 2.2 scaling, and multi-extrema lifespan bounds. |
| `Papers/arxiv_2205_01055/WaveLocalContraction.lean` | Bounded-continuous slab fixed-point contraction (`ContractingWith`) for the normalized $\beta = 1$ wave gradient equation and first-derivative Duhamel regularity. |
| `Papers/arxiv_2205_01055/WaveCauchy.lean` | Local-in-time mild existence on slabs for $C_b^1 \times C_b$ data (`exists_isNormalizedMildWaveSolOn_slab`, `exists_isMildCosmologicalWaveSolBefore`) and strong $C([0, t_0], W^{1,\infty} \times L^\infty)$ continuity for $BUC^1 \times BUC$ data (`continuousOn_w1p_lp_of_buc`, `continuousOn_w1p_lp_of_buc_general`). |
| `Papers/arxiv_2205_01055/WaveTentCounterexample.lean` | Raw $W^{1,\infty}(\mathbb{R})$ tent initial datum (`fTent`, `tentW1Infty`) and disproof of strong $W^{1,\infty}$ time-continuity at $t = 0$ (`not_continuousWithinAt_w1p_tent_data`). |
| `Papers/arxiv_2205_01055/WaveRawW1InftyCauchy.lean` | Local mild Duhamel fixed-point existence on raw $W^{1,\infty}(\mathbb{R}) \times L^\infty(\mathbb{R})$ data (`exists_raw_w1p_lp_mild_sol`) and explicit $W^{1,\infty}$ continuity failure for the actual raw-tent mild solution (`exists_raw_tent_mild_sol_not_continuousWithinAt`). |
| `Papers/arxiv_2205_01055/WaveClassicalUpgrade.lean` | Classical $C^2$ regularity upgrade on slabs for $C_b^2 \times C_b^1$ initial data (`isCosmologicalWaveSolBefore_of_cb2_cb1`). |
| `Papers/arxiv_2205_01055/WaveConeUniqueness.lean` | Backward-light-cone uniqueness (`eq_of_isNormalizedMildWaveSolOn_cone`) and nonlinear finite speed of propagation (`eq_zero_of_isNormalizedMildWaveSolOn_outside_cone`) for mild solutions. |
| `Papers/arxiv_2205_01055/WaveConeDuhamel.lean` | Smooth cutoff localization without global bounds (`exists_isNormalizedMildWaveSolOn_cone_of_locC1`, `exists_classicalConeSol_of_locC2C1`), `IsClassicalConeWaveSol` API, classical cone Duhamel representation, and classical backward-cone uniqueness. |
| `Papers/arxiv_2205_01055/WaveConeExtension.lean` | Time-shifted Duhamel identity and local upward slice extension from a backward light cone (`extends_isNormalizedMildWaveSolOn_cone_slice`). |
| `Papers/arxiv_2205_01055/WaveDuhamel.lean` | 1D Duhamel representation on `TauCeti.PDE.dAlembert`, nonlinear finite speed of propagation, free edge-moment slice identity, and Lemma B.3 (`le_waveNonlinearSlice`). |
| `Papers/arxiv_2205_01055/BlowupBootstrap.lean` | Explicit blowup horizon `mTypeBlowupHorizon`, 4-stage second-order differential inequality bootstrap (`lt_mTypeBlowupHorizon_of_second_order_ineq`), and $C_c^\infty((-1, 1))$ witness `compactGaussianBump`. |
| `Papers/arxiv_2205_01055/MTypeBlowup.lean` | Moving-slice functional $H(t)$, classical Theorem B.1 (`lifespan_lt_mTypeBlowupHorizon`, `not_isGlobalCosmologicalWaveSol_normalized_of_pos_edgeWaveMoment`, `exists_lt_mTypeBlowupHorizon_of_isConeLifespanWaveSol`), general $(\alpha > 0, \beta > 0)$ rescaled blowup, $[-\pi, \pi]$ boundary arrival, unified $(\alpha > 0, \beta \ge 0)$ blowup, Proposition 2.1 quadratic attainment witnesses, and multi-extrema witness `twoPeakCosmologicalVel`. |
| `Papers/arxiv_2205_01055/MildMTypeBlowup.lean` | Direct mild $W^{1,\infty} \times L^\infty$ extension of Theorem B.1 (`lifespan_lt_mTypeBlowupHorizon_of_isNormalizedMild`, `lifespan_lt_mTypeBlowupHorizon_of_mild`), global mild nonexistence (`not_isMildGlobalCosmologicalWaveSol_of_pos_generalEdgeWaveMoment`), mild $(1/\sqrt{\beta})$-Lipschitz cone-lifespan blowup (`exists_lt_mTypeBlowupHorizon_of_isMildConeLifespanWaveSol_general`), mild finite speed of propagation (`eq_zero_outside_wave_cone_general_of_isMild`), and `compactGaussianBump` witness (`not_isMildGlobalCosmologicalWaveSol_compactGaussianBump`). |
| `Papers/arxiv_2205_01055/WaveMaximalLifespan.lean` | Maximal cone-union mild and classical gluing, global vs. $(1/\sqrt{\beta})$-Lipschitz lifespan-domain dichotomy (`exists_maximal_mild_coneLifespan_or_global`, `exists_maximal_classical_coneLifespan_or_global`), and general Theorem B.1 plus `compactGaussianBump` finite cone-lifespan blowup specializations (`exists_maximal_mild_coneLifespan_of_pos_generalEdgeWaveMoment`, `exists_maximal_classical_coneLifespan_of_pos_generalEdgeWaveMoment`, `exists_maximal_classical_coneLifespan_compactGaussianBump`). |

Reusable space-time backward light-cone geometry and the abstract cone-union vs. $(1/c)$-Lipschitz
lifespan dichotomy are placed in the paper-independent leaf
`PaperLib/Analysis/PDE/Wave1D/ConeLifespan.lean`.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** None. Note that Conjecture C.1 in
  Appendix C (`main.tex` lines 1088–1094) is physical/numerical commentary explaining why periodic
  simulations on $[-\pi, \pi]$ terminate at the boundary before blowup for large $\beta$; the
  underlying mathematical finite-speed boundary-vanishing property is proved unconditionally in
  `Papers.arxiv_2205_01055.eq_zero_at_periodic_boundary_before_arrival`.

## Formalization Notes

Six minor repairable statement-level discrepancies were encountered while formalizing
`main.tex` (`arXiv:2205.01055v2`). In each case we prove a
counterexample under the original statement, establish the sharp repaired theorem under standard
Lean axioms, and prove all downstream results:

1. **Compactly supported Fourier space for the $\beta = 0$ local Cauchy problem**
   (`main.tex:274–275`, Section 1, Eq. (1.1), `arXiv:2205.01055v2`):
   Section 1 remarks that a contraction-mapping argument solves the local-in-time Cauchy problem for
   $\partial_t^2 u = \alpha (\partial_x u)^2$ in the space of Fourier transforms of compactly
   supported functions. Because multiplying in physical space convolves in frequency space,
   $(\partial_x u)^2$ doubles the Fourier support: under the $2\pi$ ordinary-frequency Fourier
   convention `MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ`, $f(x) = \mathrm{sinc}(Rx)$ has $L^2$
   Fourier transform supported in $[-R/(2\pi), R/(2\pi)]$, $(f')^2$ has support $[-R/\pi, R/\pi]$
   and fails to have $L^2$ Fourier transform supported in $[-\sigma, \sigma]$ for every
   $\sigma < R/\pi$, the first Duhamel iterate $f(x) + \frac{\alpha}{2} t^2 (f'(x))^2$ escapes
   compact Fourier support of bandwidth $\sigma$ for all $\alpha, t \ne 0$ and $\sigma < R/\pi$,
   and no curve remaining in the closed $L^2$ compact-Fourier subspace (nor any $C^2$ classical
   solution whose $x$-slices $u(t, \cdot)$ have $L^2$ Fourier transform supported in
   $[-\sigma, \sigma]$ and remain locally $L^2$-bounded or $L^2$-continuous as $t \to 0^+$, via
   Bernstein's $L^4$ inequality) can satisfy the PDE.
   Replacing compact Fourier support by a time-shrinking exponential Fourier weight
   $e^{(\rho_0 - \gamma t)|\xi|}$ recovers a genuine `ContractingWith` fixed-point local-in-time
   $C^\infty$ Cauchy theorem, including for any compactly supported Fourier initial data.
   - **Disproofs**: `Papers.arxiv_2205_01055.compactFourier_sinc_scaled`,
     `Papers.arxiv_2205_01055.not_compactFourier_deriv_sinc_sq`,
     `Papers.arxiv_2205_01055.zero_beta_duhamel_escapes_compactFourier`,
     `Papers.arxiv_2205_01055.no_compactFourier_L2_sol_of_sinc`,
     `Papers.arxiv_2205_01055.no_compactFourier_classical_sol_of_sinc_of_L2_diff_sq_le`,
     `Papers.arxiv_2205_01055.no_compactFourier_classical_sol_of_sinc_of_memLp_four`
     (`ZeroBetaCauchy.lean`), and
     `Papers.arxiv_2205_01055.no_compactFourier_classical_sol_of_sinc_of_L2_bound`,
     `Papers.arxiv_2205_01055.no_compactFourier_classical_sol_of_sinc_of_locally_uniform_L2_bound`,
     `Papers.arxiv_2205_01055.no_compactFourier_classical_sol_of_sinc_of_eLpNorm_bound`,
     `Papers.arxiv_2205_01055.no_compactFourier_classical_sol_of_sinc_of_continuous_L2`
     (`ZeroBetaBernstein.lean`).
   - **Sharp repairs**: `Papers.arxiv_2205_01055.exists_analytic_zero_beta_cauchy_sol`,
     `Papers.arxiv_2205_01055.exists_analytic_zero_beta_sol_witness`
     (`ZeroBetaAnalyticCauchy.lean`), and
     `Papers.arxiv_2205_01055.exists_analytic_zero_beta_cauchy_sol_of_compactFourier`,
     `Papers.arxiv_2205_01055.exists_analytic_zero_beta_sol_of_sinc` (`ZeroBetaCauchy.lean`).

2. **Initial velocity of the explicit quadratic V-type blowup profile**
   (`main.tex:280–284`, Section 1, Eq. (1.2), `arXiv:2205.01055v2`):
   For $u(x, t) = f(t) x^2$ with $f(t) = \frac{3}{2\alpha (t_0 - t)^2}$ solving
   $\partial_t^2 u = \alpha (\partial_x u)^2$, line 281 writes the initial velocity condition as
   $f'(0) = \frac{9}{\alpha t_0^4}$. Differentiating gives $f'(t) = \frac{3}{\alpha (t_0 - t)^3}$,
   so $f'(0) = \frac{3}{\alpha t_0^3}$, which disagrees with $\frac{9}{\alpha t_0^4}$ whenever
   $\alpha > 0$, $t_0 > 0$, and $t_0 \ne 3$ (e.g. $3 \ne 9$ at $\alpha = 1, t_0 = 1$).
   - **Disproofs**: `Papers.arxiv_2205_01055.erratum_eq1_2_initial_velocity_disproof`,
     `Papers.arxiv_2205_01055.erratum_eq1_2_initial_velocity_disproof_one` (`Defs.lean`).
   - **Sharp repairs**: `Papers.arxiv_2205_01055.deriv_quadraticBlowupCoeff_zero`,
     `Papers.arxiv_2205_01055.isCosmologicalWaveSolBefore_quadraticBlowupWave` (`Defs.lean`).

3. **Zero-energy divergence of the turning-time integral in Proposition 2.1(ii)**
   (`main.tex:418–426`, Proposition 2.1, Eq. (2.5), `arXiv:2205.01055v2`):
   Proposition 2.1(ii) states unconditionally for $f'(0) = g'(0) = 0$ and $g''(0) < 0$ that
   $u_{xx}(0, t)$ converges to $b_* = (-3 c / (2\alpha))^{1/3}$ in finite time $t_-$, attaching the
   proviso *(unless $c = 0$)* only to the subsequent post-turning blowup on line 426 (whereas
   Remark 2.4 on lines 454–456 notes $c \ne 0$). When $c = \frac{1}{2} g''(0)^2 -
   \frac{2}{3}\alpha f''(0)^3 = 0$ and $g''(0) < 0$ (so $f''(0) > 0$ and $b_* = 0$), the turning
   integrand $(\frac{4}{3}\alpha)^{-1/2} b^{-3/2}$ is not integrable on $(0, f''(0)]$; concretely,
   for $\alpha = 3$, $f(x) = \frac{1}{2} x^2$, $g(x) = -x^2$, the global $C^\infty$ solution
   $u(t, x) = \frac{1}{2(t + 1)^2} x^2$ satisfies $u_{xx}(t, 0) = (t + 1)^{-2} > 0 = b_*$ for all
   $t \ge 0$ and decays to $0$ only as $t \to +\infty$.
   - **Disproofs**: `Papers.arxiv_2205_01055.not_intervalIntegrable_vTypeTurningTime_of_energy_eq_zero`
     (`CurvatureElliptic.lean`), `Papers.arxiv_2205_01055.erratum_turning_time_zero_energy_disproof`
     (`VTypeBlowup.lean`).
   - **Sharp repairs**: `Papers.arxiv_2205_01055.curvature_turning_and_blowup_of_neg_vel_ne_zero`
     ($c \ne 0$) and `Papers.arxiv_2205_01055.curvature_decay_of_neg_vel_energy_eq_zero` ($c = 0$)
     (`VTypeBlowup.lean`).

4. **Turning-point derivative identity in Proposition 2.1(ii)**
   (`main.tex:424`, Proposition 2.1, `arXiv:2205.01055v2`):
   At the turning time $t_-$, line 424 writes $u_t(0, t_-) = 0$ ("which corresponds to (iii)").
   At a critical point $f'(0) = g'(0) = 0$, however, $u_x(t, 0) = 0$ forces $u_t(0, t) = g(0)$
   identically (nonzero whenever $g(0) \ne 0$, e.g. $\alpha = 1$, $f = 0$, $g(x) = 1 - \frac{1}{2}x^2$,
   where $u_t(0, t_-) = 1 \ne 0$). The derivative that vanishes at $t_-$ and reduces the trajectory
   to case (iii) ($g''(0) = 0$) is the curvature time derivative $\partial_t u_{xx}(0, t_-) = 0$.
   - **Disproof**: `Papers.arxiv_2205_01055.erratum_turning_time_field_velocity_disproof`
     (`VTypeBlowup.lean`).
   - **Sharp repairs**: `Papers.arxiv_2205_01055.curvature_turning_and_blowup_of_neg_vel_ne_zero`
     (`HasDerivAt (fun t ↦ deriv (deriv (u t)) 0) 0 tₘ`) and
     `Papers.arxiv_2205_01055.deriv_space_zero_of_critical_point` (`VTypeBlowup.lean`).

5. **Spatial-amplitude rescaling in Appendix B**
   (`main.tex:731–733`, Appendix B, `arXiv:2205.01055v2`):
   Lines 731–733 write that if $v(x, t)$ solves $v_{tt} = \alpha (v_x)^2 + \beta v_{xx}$
   ($\alpha, \beta > 0$), then $u(x, t) = \frac{\beta}{\alpha} v(\beta^{-1/2} x, t)$ solves the
   normalized equation $u_{tt} - u_{xx} = u_x^2$ (Eq. (B.1)). Both the amplitude and
   spatial factors are inverted: at $\alpha = 2, \beta = 4$, the global smooth solution
   $v(t, y) = y + t^2$ maps to $u(t, x) = x + 2 t^2$, for which $u_{tt} - u_{xx} = 4 \ne 1 = u_x^2$.
   The exact rescaling is $u(t, x) = \frac{\alpha}{\beta} v(t, \sqrt{\beta}\, x)$.
   - **Disproof**: `Papers.arxiv_2205_01055.erratum_appendixB_rescaling_disproof` (`Defs.lean`).
   - **Sharp repairs**: `Papers.arxiv_2205_01055.isGlobalCosmologicalWaveSol_rescale_iff`,
     `Papers.arxiv_2205_01055.isCosmologicalWaveSolBefore_rescale_iff`,
     `Papers.arxiv_2205_01055.isConeLifespanWaveSol_rescale_iff` (`Defs.lean`).

6. **Strong $C([0, t_0], W^{1,\infty}(\mathbb{R}) \times L^\infty(\mathbb{R}))$ continuity in
   Appendix B** (`main.tex:743–747`, Appendix B, `arXiv:2205.01055v2`):
   Lines 743–746 state that for initial data $(f, g) \in H = W^{1,\infty}(\mathbb{R}) \times
   L^\infty(\mathbb{R})$, a local fixed-point argument produces a solution $u(t) \in C([0, t_0], H)$.
   Because translation is not strongly continuous on $L^\infty(\mathbb{R})$, raw
   $W^{1,\infty}(\mathbb{R})$ data with jump discontinuities in $f'$ — concretely the compactly
   supported tent function $f(x) = \max(0, 1 - |x|)$ (`tentW1Infty`) with $g = 0$ — fail strong
   $W^{1,\infty}(\mathbb{R})$ continuity at $t = 0$. Restricting to the closed translation-continuous
   subspace $BUC^1(\mathbb{R}) \times BUC(\mathbb{R})$ restores strong
   $C([0, t_0], W^{1,\infty}(\mathbb{R}) \times L^\infty(\mathbb{R}))$ continuity, while $C_b^1
   \times C_b$ and $C_b^2 \times C_b^1$ data yield local mild/classical existence and the full
   maximal global vs. $(1/\sqrt{\beta})$-Lipschitz cone-lifespan dichotomy.
   - **Disproofs**: `Papers.arxiv_2205_01055.not_continuousWithinAt_w1p_tent_data`
     (`WaveTentCounterexample.lean`),
     `Papers.arxiv_2205_01055.exists_raw_tent_mild_sol_not_continuousWithinAt`
     (`WaveRawW1InftyCauchy.lean`).
   - **Sharp repairs**: `Papers.arxiv_2205_01055.exists_raw_w1p_lp_mild_sol`
     (`WaveRawW1InftyCauchy.lean`), `Papers.arxiv_2205_01055.continuousOn_w1p_lp_of_buc`,
     `Papers.arxiv_2205_01055.continuousOn_w1p_lp_of_buc_general`,
     `Papers.arxiv_2205_01055.exists_isMildCosmologicalWaveSolBefore` (`WaveCauchy.lean`),
     `Papers.arxiv_2205_01055.isCosmologicalWaveSolBefore_of_cb2_cb1`
     (`WaveClassicalUpgrade.lean`),
     `Papers.arxiv_2205_01055.exists_maximal_mild_coneLifespan_or_global`,
     `Papers.arxiv_2205_01055.exists_maximal_classical_coneLifespan_or_global`,
     `Papers.arxiv_2205_01055.exists_maximal_mild_coneLifespan_of_pos_generalEdgeWaveMoment`,
     `Papers.arxiv_2205_01055.exists_maximal_classical_coneLifespan_of_pos_generalEdgeWaveMoment`
     (`WaveMaximalLifespan.lean`).

**Internal proof adjustments (no extra theorem hypotheses)**:
- In Appendix B (`main.tex:829, 839, 858, 862–875, 890`), line 829 omits the factor $\frac{1}{2}$
  from Eq. (B.7), lines 862–875 integrate $F(t)$ and $J(t)$ from $\tau = 0$ instead of
  $\tau = X_1 = (X - X_0)/2$, and Eq. (B.21) (line 890) omits the $(t + X)$ denominator from
  Lemma B.3 (Eq. (B.13), line 844). Restricting Cauchy–Schwarz to $\tau \in [X_1, t]$
  yields $F_1(t) = -H(t)$ (`weighted_deriv_integral_eq_neg_mTypeFunctional`),
  $J_1(t) = X_1^2 (t - X_1)^2$, and $H''(t) \ge \frac{H(t)^2}{2 X_1^2 (t - X_1)^2 (t + X)}$
  (`quad_lower_bound_edgeSliceIntegral`), from which the four-stage ODE bootstrap
  (`lt_mTypeBlowupHorizon_of_second_order_ineq`) proves Theorem B.1 in full generality (without
  even requiring pointwise $M(x) \ge 0$ on $(X_0, X)$).
- In Appendix B, proof of Lemma B.3 (`main.tex:1014, 1020, 1026–1027, 1037`), lines 1014/1020/1026
  write $t - X_0$ instead of $t - X_1$ and line 1027 writes $\tau + x$ instead of $\tau + X$.
  `Papers.arxiv_2205_01055.le_waveNonlinearSlice` (`WaveDuhamel.lean`) proves Lemma B.3 directly
  via Tonelli's theorem for all $t \ge 0$ without needing compact support of $u_x$.
- The numerical plots in Figs. 1–5 (`V_divergence.pdf`, `M_divergence.pdf`, and Figs. 3–5), the
  Dormand–Prince Runge–Kutta discretization in Appendix C, and the preliminary radially symmetric
  $3+1$ numerical remark in the Abstract and Section 3 (`main.tex:213–214, 602–609`) are
  empirical simulation observations; all $(1+1)$-dimensional mathematical statements in the paper
  are formalized in Lean.
