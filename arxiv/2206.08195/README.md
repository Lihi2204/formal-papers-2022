# Formalization of `arXiv:2206.08195v3`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, `module` system; under standard Lean axioms `propext`,
`Classical.choice`, `Quot.sound`) of:

> Alexander N. Pchelintsev, *"On a High-Precision Method for Studying Attractors of Dynamical
> Systems and Systems of Explosive Type"*, `arXiv:2206.08195v3` (2022), *Mathematics* **10**
> (2022), no. 8, 1207.

## Source & Attribution

- **Title**: On a High-Precision Method for Studying Attractors of Dynamical Systems and Systems of
  Explosive Type
- **Author(s)**: Alexander N. Pchelintsev (Department of Higher Mathematics, Tambov State Technical
  University)
- **Copyright**: Copyright © 2022 Alexander N. Pchelintsev (retained under the Creative Commons
  Attribution 4.0 International license)
- **Source**: https://arxiv.org/abs/2206.08195 (`arXiv:2206.08195v3`; journal DOI:
  https://doi.org/10.3390/math10081207)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  https://creativecommons.org/licenses/by/4.0/ (full legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original work is provided as-is and without warranties of any
  kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2206_08195.lean` and
  `Papers/arxiv_2206_08195/*.lean`) and this `README.md` are an AI-generated formalization adapted
  from the source preprint `arXiv:2206.08195v3` (mathematical definitions, theorems, proofs, and
  repaired statements translated into Lean 4). No endorsement by or affiliation with the original
  author or copyright holder is implied.

## Scope

- **Formalized mathematical content**:
  - **Section 1 (system (1), Lorenz system, and tangent test equation)**: general
    quadratic autonomous ODEs `X' = B₀ + B₁ X + φ(X)` on `EuclideanSpace ℝ (Fin n)`, the Lorenz
    system (symmetry, equilibria, divergence trace, global uniform compact trapping, and
    exponential entry into an `x₀`-independent absorbing ball for `σ > 0, b > 0`), and the scalar
    tangent blow-up test equation `x₁' = 1 + x₁²` with vertical asymptote at `t_as = π / 2`.
  - **Section 2 (FGBFI power series, convergence estimates, and Algorithm 1)**: recursive FGBFI
    power-series coefficients, inductive norm bound `‖ϒ_i‖ ≤ h₂(ϒ₀) ^ i`, `HasFPowerSeriesOnBall`
    and `AnalyticAt` convergence on `(-τ(ϒ₀), τ(ϒ₀))`, termwise ODE satisfaction and uniqueness,
    geometric remainder bound, variable-step Algorithm 1 (`fgbfiStopIndex`, `fgbfiStep`,
    `fgbfiRun`) with guaranteed finite termination and exit-condition characterization on bounded
    attractors, symmetric backward-forward and forward-backward cancellation identities, and
    `O(‖x‖⁻²)` step-size decay when `0 < μ`.
  - **Section 4 (Lemma 1, Theorem 1, Gotthans–Petržela equation (17), and asymptote localization)**:
    population explosion ODE `x₁' = k x₁²` (explicit finite-time blow-up for `k > 0, x₀ > 0` and
    global boundedness for `x₀ ≤ 0`), Lemma 1 on sequence and uniform function limit separation,
    Theorem 1 on finite-time vertical asymptotes (generalized to `C¹` systems with quadratic
    growth, general `QuadraticODE` systems, and explicit row/column-deleted principal submatrix
    specializations in both `D^+` and `D^-`), unique-equilibrium and finite-time blow-up
    theorems for the Gotthans–Petržela system (equation (17)), general and purely recursive
    FGBFI asymptote localization (`t₀ + τ(γ(t₀)) < T_max`, `fgbfiSeriesOrbit`, and `t_l → T_max`),
    and `2 t_l → π` convergence on `tanExplosionODE`.
  - **Section 5 (Chua's circuit, piecewise-linear nonlinearity, and switching planes)**: global
    Lipschitz continuity of the Chua nonlinearity and vector field, unique global trajectory
    `chuaSolution`, `C^∞` regularity on the three open regions, exact agreement with `fgbfiSeries`
    and `fgbfiPartialSum`, minimal switching-plane crossing times onto `x₁ = ±1`
    (`chuaMiddleExitTime`, `chuaLeftExitTime`, `chuaRightExitTime`), piecewise FGBFI gluing across
    all three regions and two-regime crossing continuation, polynomial partial-sum crossing
    approximation, and an active crossing witness for Kuznetsov-type Chua parameters.
  - **Section 4 necessity counterexamples and general-system remark repair**: formal counterexamples
    illustrating the necessity of the initial-condition sign constraints in Theorem 1 (both `D^+`
    and `D^-` cases, as well as the comparison Cauchy problem) and in the Gotthans–Petržela system
    (equation (17)), together with a formal counterexample and quadratic-growth repair for the
    general-system Remark in Section 4 (`Pchelintsev_article_2022.tex`, line 560), documented under
    `## Formalization Notes` below and proved in `Papers/arxiv_2206_08195/Errata.lean`.
- **Software experiments, plots, and bibliographic remarks**:
  - **Section 3** reports external C++/Boost.uBLAS/MPFR floating-point simulations (100-bit and
    390-bit mantissa timings, numerical checks of Viswanath's Lorenz periodic orbit, and the
    Figure 1 trajectory plot) with no additional mathematical definitions or theorems; the
    underlying backward-forward series cancellation principle is formalized in `Algorithm.lean`.
  - **Section 5** (lines 588–592, 620) mentions models with hysteresis only as brief bibliographic
    analogies without mathematical definitions or theorem statements in the source.

## Formalization Notes

All references below refer to the pinned LaTeX source `Pchelintsev_article_2022.tex` of
`arXiv:2206.08195v3`. Counterexamples are proved under standard Lean axioms in
`Papers/arxiv_2206_08195/Errata.lean`, and the corresponding blow-up theorems are proved in
`Papers/arxiv_2206_08195/Explosive.lean`.

1. **Initial-condition sign constraint when $c_q = 0$ in Theorem 1
   (`Pchelintsev_article_2022.tex:386-409`) and the comparison Cauchy problem
   (`Pchelintsev_article_2022.tex:428-433, 512`)**:
   - In the pinned v3 manuscript (`arXiv:2206.08195v3`), Theorem 1 already requires
     $x_q(0) > a_{q,q}$ in the positive-definite case $D_{\tilde{Q}}^+$ and $x_q(0) < a_{q,q}$ in
     the negative-definite case $D_{\tilde{Q}}^-$ (alongside $x_k(0) \neq 0$), and the comparison
     problem $\dot{y} = c_q + \lambda_q (y - a_{q,q})^2$ already requires
     $x_q(0) - a_{q,q} > y(0) - a_{q,q} > 0$.
   - The formalized theorems in `Papers/arxiv_2206_08195/Explosive.lean`
     (`exists_hasVerticalAsymptoteAt_of_quadraticODE_pos`,
     `exists_hasVerticalAsymptoteAt_of_quadraticODE_neg`,
     `exists_hasVerticalAsymptoteAt_of_quadraticODE_submatrix_pos`, and
     `exists_hasVerticalAsymptoteAt_of_quadraticODE_submatrix_neg`) generalize Theorem 1 to the
     weaker disjunction $c_q > 0$, or $a_{q,q} < x_q(0)$, or
     ($x_q(0) = a_{q,q} \wedge x_k(0) \neq 0$) in $D_{\tilde{Q}}^+$, and symmetrically $c_q > 0$,
     or $x_q(0) < a_{q,q}$, or ($x_q(0) = a_{q,q} \wedge x_k(0) \neq 0$) in $D_{\tilde{Q}}^-$.
   - **Necessity counterexamples** (confirming that the sign constraint cannot be weakened to
     $x_q(0) \neq a_{q,q}$ when $c_q = 0$, as in the earlier `arXiv:2206.08195v1` text): when
     $c_q = 0$ and $x_q(0) < a_{q,q}$ (so $y_0 < a_{q,q}$), neither the comparison solution
     $y(t) = a_{q,q} - \frac{a_{q,q} - y_0}{1 + \lambda_q (a_{q,q} - y_0) t}$ nor $x_q(t)$ blows up
     in finite time. For `errataModifeqODE` ($\dot{x}_0 = x_0^2 + x_1^2$, $\dot{x}_1 = -x_1$) from
     $X_0 = (-1, 1/10)$ (`errataModifeq_satisfies_hypotheses`), the unique global forward solution
     remains in $[-1, 0) \times (0, 1/10]$ for all $t \ge 0$. Symmetrically, in $D_{\tilde{Q}}^-$,
     `errataModifeqODE.reflect` ($\dot{x}_0 = -x_0^2 - x_1^2$, $\dot{x}_1 = -x_1$) from
     $X_0 = (1, -1/10)$ (`errataModifeq_neg_satisfies_hypotheses`) stays in $(0, 1] \times [-1/10, 0)$
     for all $t \ge 0$. These are formalized as
     `Papers.arxiv_2206_08195.errataComparisonCauchy_counterexample`,
     `Papers.arxiv_2206_08195.errataModifeqODE_counterexample`, and
     `Papers.arxiv_2206_08195.errataModifeqODE_neg_counterexample`.

2. **Initial-condition sign constraint in the Gotthans–Petržela system (equation (17),
   `Pchelintsev_article_2022.tex:534-556`)**:
   - In the pinned v3 manuscript (`arXiv:2206.08195v3`, line 556), the blow-up discussion for the
     Gotthans–Petržela system (equation (17)) already explicitly assumes $x_3(0) > 0$ and
     $x_1(0) \neq 0$ (with $\alpha > 0$).
   - The formalized theorem `Papers.arxiv_2206_08195.gotthansPetrzelaODE_hasVerticalAsymptoteAt`
     generalizes this to $0 < x_3(0)$ or $x_3(0) = 0 \wedge (x_1(0) \neq 0 \vee x_2(0) \neq 0)$.
   - **Necessity counterexample** (confirming that $x_3(0) > 0$ cannot be weakened to
     $x_3(0) \neq 0$): since $c_3 = 0$ and $a_{3,3} = 0$, the negative branch $x_3(0) < 0$ admits
     bounded global forward solutions. For `gotthansPetrzelaODE 1 1 1` at
     $X_0 = \bigl(1, \tfrac{1}{2}, -\sqrt{(7 e^2 - 41)/8}\bigr)$
     (`gotthansPetrzelaODE_neg_init_hypotheses`), invariant preservation traps the unique global
     forward solution inside the closed ball of radius $\sqrt{2 + (7/8) e^2}$ on $[0, \infty)$
     (`Papers.arxiv_2206_08195.gotthansPetrzelaODE_neg_init_counterexample`).

3. **Quadratic growth control in the general-system Remark
   (`Pchelintsev_article_2022.tex:560`, `arXiv:2206.08195v3`)**:
   - Line 560 remarks that not all equations of system (1) need quadratic right-hand sides and that
     having at least one equation satisfying the conditions of Theorem 1 suffices. Without growth
     control on the remaining coordinates, another coordinate can blow up strictly earlier: the
     $C^\infty$ system `errataRemarkField`,
     $\dot{x}_0 = 1 + x_0^2 + x_1^2$, $\dot{x}_1 = \frac{64000}{3} x_1^4$ from $X_0 = (1, 1/10)$
     (`errataRemarkField_satisfies_coord0`), blows up in coordinate $1$ at $T_{\max} = 1/64$ while
     $x_0(t) \in [1, 2)$ throughout $[0, 1/64)$.
   - **Formal counterexample**: `Papers.arxiv_2206_08195.errataRemarkField_counterexample`.
   - **Repaired statement**: Assuming global quadratic growth $\|v(x)\| \le M_0 (1 + \|x\|^2)$ for
     the full $C^1$ vector field (together with the sign condition when $c_q = 0$) prevents earlier
     blow-up in other coordinates and yields a vertical asymptote in coordinate $q$ at
     $T_{\max} < \infty$ (`Papers.arxiv_2206_08195.exists_hasVerticalAsymptoteAt_of_contDiffOn_quadGrowth`).

## Section-to-Module Mapping

| Source section / items | Lean module | Main declarations |
| :--- | :--- | :--- |
| Sec. 1, 4, 5 definitions (system (1), Lorenz system, tangent equation, Gotthans–Petržela equation (17), Chua's circuit) | `Papers/arxiv_2206_08195/Defs.lean` | `QuadraticODE`, `HasVerticalAsymptoteAt`, `lorenzODE`, `tanExplosionODE`, `populationExplosionODE`, `gotthansPetrzelaODE`, `gotthansPetrzelaODE_eval_eq_zero_iff_of_pos`, `ChuaParams`, `chuaField` |
| Sec. 2 series & convergence (FGBFI power series, coefficient recurrence, step-size & remainder bounds) | `Papers/arxiv_2206_08195/FGBFI.lean` | `fgbfiCoeff`, `fgbfiTau`, `norm_fgbfiCoeff_le_pow`, `fgbfiSeries`, `hasDerivAt_fgbfiSeries`, `eq_fgbfiSeries_of_isQuadraticODESolOn`, `norm_fgbfiSeries_sub_partialSum_le` |
| Sec. 1–4 Algorithm 1 & applications (Algorithm 1, Lorenz trapping, tangent test equation) | `Papers/arxiv_2206_08195/Algorithm.lean` | `fgbfiStopIndex`, `fgbfiStep`, `fgbfiRun`, `fgbfiRun_terminates`, `fgbfiRun_termination_spec`, `fgbfiSeries_backward_forward_cancel`, `fgbfiSeries_forward_backward_cancel`, `fgbfiTau_isBigO`, `fgbfiTau_tanExplosionODE_add_lt_pi_div_two`, `lorenzODE_existsUnique_globalForward_bounded`, `lorenzODE_uniform_absorbing` |
| Sec. 4 blow-up & localization (Lemma 1, Theorem 1, Gotthans–Petržela equation (17), lines 319–570) | `Papers/arxiv_2206_08195/Explosive.lean` | `hasVerticalAsymptoteAt_populationExplosionSol`, `lt_of_tendsto_sub_ge`, `uniform_lt_of_tendstoUniformlyOn_sub_ge`, `exists_hasVerticalAsymptoteAt_of_contDiffOn_quadGrowth`, `exists_hasVerticalAsymptoteAt_of_quadraticODE_pos`, `exists_hasVerticalAsymptoteAt_of_quadraticODE_neg`, `exists_hasVerticalAsymptoteAt_of_quadraticODE_submatrix_pos`, `exists_hasVerticalAsymptoteAt_of_quadraticODE_submatrix_neg`, `gotthansPetrzelaODE_hasVerticalAsymptoteAt`, `tendsto_fgbfiAsymptoteTimes`, `fgbfiSeriesOrbit`, `tendsto_fgbfiSeriesOrbit_fst`, `tendsto_two_mul_fgbfiSeriesOrbit_tanExplosionODE` |
| Sec. 5 piecewise-smooth Chua & gluing (Chua's circuit, nonlinearity, switching planes) | `Papers/arxiv_2206_08195/Chua.lean` | `lipschitzWith_chuaPhi`, `lipschitzWith_chuaField`, `chuaSolution`, `contDiffOn_chuaField_left`, `contDiffOn_chuaField_middle`, `contDiffOn_chuaField_right`, `chuaSolution_eq_fgbfiSeries_middle`, `chuaMiddleExitTime_spec`, `chuaMiddleExitTime_fgbfiSeries_glue`, `chuaLeftExitTime_fgbfiSeries_glue`, `chuaRightExitTime_fgbfiSeries_glue`, `chuaMiddleExitTime_fgbfiSeries_twoRegime`, `exists_fgbfiPartialSum_crossing`, `kuznetsovChuaParams_crossing_witness` |
| Sec. 4 counterexamples (Theorem 1 sign necessity, comparison problem, equation (17) sign necessity, line 560 remark) | `Papers/arxiv_2206_08195/Errata.lean` | `errataModifeqODE_counterexample`, `errataModifeqODE_neg_counterexample`, `errataComparisonCauchy_counterexample`, `gotthansPetrzelaODE_neg_init_counterexample`, `errataRemarkField_counterexample` |
| Umbrella re-export | `Papers/arxiv_2206_08195.lean` | Re-exports `Defs`, `FGBFI`, `Algorithm`, `Explosive`, `Chua`, `Errata` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system Papers.arxiv_2206_08195
```
