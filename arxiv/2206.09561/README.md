# Harmonic Oscillators of Mathematical Biology: Many Faces of a Predator-Prey Model

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sergiy Koshkin and Isaiah Meyers, *"Harmonic Oscillators of Mathematical Biology: Many Faces of a Predator-Prey Model"* (`arXiv:2206.09561v1`, DOI `10.1080/0025570X.2022.2055424`, *Mathematics Magazine*; compiled source `main.tex`, submitted `2022-06-19`).

## Source & Attribution

- **Title**: *Harmonic Oscillators of Mathematical Biology: Many Faces of a Predator-Prey Model*
- **Author(s)**: Sergiy Koshkin, Isaiah Meyers
- **Copyright**: Copyright © 2022 Sergiy Koshkin, Isaiah Meyers (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.09561 (`arXiv:2206.09561v1`); DOI: https://doi.org/10.1080/0025570X.2022.2055424; *Mathematics Magazine*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Verification Status

- **Axiom profile**: Formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, no imported external axioms, and no open-conjecture hypotheses.
- **Coverage**: Every mathematical definition, model, Lyapunov function, stability/instability theorem, global convergence theorem, bifurcation result, viral peak outbreak bound and asymptotic limit, and plant-growth dichotomy and stopping criterion in `main.tex` (Introduction and Sections 1–8) is formalized faithfully inside `namespace Papers.arxiv_2206_09561`. Purely heuristic phase-portrait descriptions of separatrices (Section 1, lines 91–93) and MATLAB numerical plots (Sections 1–8) are descriptive illustrations rather than formal theorems.
- **Section 8 line 324 parameter bound**: In the 3D plant-growth Lyapunov construction (`V_m`), `main.tex:324` omits the outer minus sign in its threshold condition for `m` (`m > (v/σ)(1 - ln(v/σ))` instead of `m ≥ -(v/σ)(1 - ln(v/σ))`). Both the explicit Lean counterexample and the sharp repaired statement are proved in [`PlantGrowth.lean`](Papers/arxiv_2206_09561/PlantGrowth.lean) and detailed under [Formalization Notes](#formalization-notes).

## Formalization Notes

- **Section 8, line 324 (3D plant-growth Lyapunov parameter bound)**: Immediately following Eqs. (8) and (9), the paper observes that $g(y) := y - \frac{v}{\sigma}\ln y$ attains its global minimum $g_{\min} = \frac{v}{\sigma}(1 - \ln \frac{v}{\sigma})$ on $(0, \infty)$ at $y = \frac{v}{\sigma}$, and writes *"we can simply take any $m > \frac{v}{\sigma}(1 - \ln \frac{v}{\sigma})$"* to obtain $g(y) + m \ge 0$ for all $y > 0$. Requiring $g(y) + m \ge 0$ needs $m \ge -g_{\min} = -\frac{v}{\sigma}(1 - \ln \frac{v}{\sigma})$ rather than $m > g_{\min}$; whenever $v/\sigma > e$, $g_{\min} < 0$, so $m = 0$ satisfies $m > g_{\min}$ while $g(y) + m < 0$ near $y = v/\sigma$, making $\dot{V}_m$ positive where $x = \sigma/\gamma$ and $f(y) > 0$.
  - **Counterexample**: `Papers.arxiv_2206_09561.not_bvzLyapunov_deriv_nonpos_of_gt_min` and `Papers.arxiv_2206_09561.not_forall_bvzLyapunov_deriv_nonpos_of_gt_min` (proved under standard Lean axioms in [`PlantGrowth.lean`](Papers/arxiv_2206_09561/PlantGrowth.lean)) exhibit $v = 9$, $\gamma = 1$, $\sigma = 1$, $y_f = 10$ (so $v/\sigma = 9 < 10 = y_f$), $m = 0$, $f(y) = \max(y - 10, 0)$ (continuous, monotone, globally $1$-Lipschitz, nonnegative, $f(y) = 0 \iff y \le y_f$), and $(1, 11, 1) \in (0, \infty)^3$, where $9(1 - \ln 9) < 0 = m$ holds yet $\dot{V}_m(1, 11, 1) = 9 \ln 11 - 11 > 7 > 0$.
  - **Sharp repaired statement and downstream validity**: `Papers.arxiv_2206_09561.bvzLyapunov_fderiv_bvzField_nonpos` (via `nonneg_sub_div_mul_log_add_of_le`) proves $\dot{V}_m \le 0$ for $x, y > 0$, $z \ge 0$ under the sharp condition $m \ge -\frac{v}{\sigma}(1 - \ln \frac{v}{\sigma})$, and `bvzLyapunov_fderiv_bvzField_eq_zero_iff` / `bvzLyapunov_fderiv_bvzField_eq_zero_nonneg_iff` characterize $\dot{V}_m = 0$ under strict $m > -\frac{v}{\sigma}(1 - \ln \frac{v}{\sigma})$. Choosing any valid $m > -\frac{v}{\sigma}(1 - \ln \frac{v}{\sigma})$ restores the Lyapunov monotonicity used in Theorem 3 (`Papers.arxiv_2206_09561.plantGrowth_dichotomy`), and the line-339 stopping criterion (`Papers.arxiv_2206_09561.plantGrowth_stopping_criterion`) cancels $m\gamma z$ identically and holds for every $m \in \mathbb{R}$.

## Source-to-Module Mapping

| Paper Section (`main.tex`) | Topic & Key Results | Lean Module | Key Declarations |
| :--- | :--- | :--- | :--- |
| Intro & §1 (Eq. (1), lines 68–93) | Damped predator-prey equilibria, quadrant & half-strip invariance, global forward ODE well-posedness, Jacobian stability/instability | [`Basic.lean`](Papers/arxiv_2206_09561/Basic.lean) | `dampedPPField`, `extinctEquilibrium`, `coexEquilibrium`, `isPositivelyInvariant_halfStrip`, `dampedPPSol`, `not_isLyapunovStable_extinctEquilibrium`, `isLocallyAsymptoticallyStable_coexEquilibrium`, `isLocallyAsymptoticallyStable_extinctEquilibrium` |
| §2 (Eq. (2), lines 95–126) | Undamped energy conservation, damped energy dissipation `-2ax^2`, sublevel compactness, global asymptotic stability | [`LyapunovTheory.lean`](Papers/arxiv_2206_09561/LyapunovTheory.lean) | `harmonicOscField`, `harmonicEnergy`, `harmonicEnergy_eq_const_of_undamped`, `hasDerivWithinAt_harmonicEnergy_along`, `harmonicOsc_isGloballyAsymptoticallyStableIn` |
| §3 (Theorem 1, lines 128–164) | $\omega$-limit set compactness and flow-invariance; Lyapunov zero-dissipation theorem on arbitrary invariant regions | [`LyapunovTheory.lean`](Papers/arxiv_2206_09561/LyapunovTheory.lean) | `omegaLimitSet_isCompact_nonempty_of_isCompact_range`, `exists_globalForwardODESol_in_omegaLimitSet_of_isCompact`, `omegaLimitSet_mem_of_isLocalForwardODESol`, `lyapunov_omegaLimit_subset`, `lyapunov_omegaLimit_subset_open` |
| §4 (Eqs. (3)–(6), lines 167–216) | Lotka–Volterra first integral, vector-field splitting, `\dot{V}` identity, 1D `cu - d \ln u` coercivity & sublevel compactness | [`LyapunovTheory.lean`](Papers/arxiv_2206_09561/LyapunovTheory.lean) | `lvField`, `lvResidualField`, `dampedPP_eq_lv_add_residual`, `lvLyapunov`, `lvLyapunov_eq_const_along_lvField`, `lvLyapunov_fderiv_dampedPP`, `linearSubLogMin_le`, `isCompact_lvLyapunov_sublevel` |
| §5 (Theorem 2, lines 218–232) | Sublevel trapping and global attraction to `coexEquilibrium` for `α ≥ 0`, `α * σ < γ * δ` | [`PredatorPrey.lean`](Papers/arxiv_2206_09561/PredatorPrey.lean) | `isPositivelyInvariant_lvLyapunov_sublevel`, `omegaLimitSet_eq_singleton_coexEquilibrium`, `dampedPP_globalAttraction`, `tendsto_coexEquilibrium_of_nonneg_alpha`, `dampedPP_isGloballyAsymptoticallyStableIn` |
| §6 (lines 233–242) | Transcritical bifurcation to predator extinction (`γ * δ ≤ α * σ`, including `γ * δ = α * σ`), SIR first integral | [`LyapunovTheory.lean`](Papers/arxiv_2206_09561/LyapunovTheory.lean), [`PredatorPrey.lean`](Papers/arxiv_2206_09561/PredatorPrey.lean) | `extinctLyapunov`, `extinctLyapunov_eq_const_along_lvField`, `isCompact_extinctLyapunov_sublevel`, `posXNonnegY`, `dampedPP_extinction_tendsto_of_mem_posXNonnegY`, `dampedPP_extinction_isGloballyAsymptoticallyStableIn` |
| §7 (Virus Dynamics, lines 245–276) | Basic reproductive ratio `R`, immune killing `β = γ + q`, trapping-oval peak bound `\overline{y}`, transcendental equation, `γ → ∞` limit | [`VirusDynamics.lean`](Papers/arxiv_2206_09561/VirusDynamics.lean) | `basicReprodRatio`, `virus_extinction_of_basicReprodRatio_le_one`, `virus_persistence_of_one_lt_basicReprodRatio`, `trappingLevel_tangency_fderiv`, `peakUpperBound`, `virusTrappingRegion`, `virus_outbreak_peak_bound`, `peakLimit`, `tendsto_peakUpperBound_add_atTop` |
| §8 (Plant Growth, lines 280–348) | 3D Bessonov–Volpert shoot-growth model (7), `z = 1/L` equivalence (8), 3D Lyapunov function (9), line-324 counterexample & repair, Theorem 3 dichotomy, stopping criterion | [`PlantGrowth.lean`](Papers/arxiv_2206_09561/PlantGrowth.lean) | `bvField`, `bvzField`, `bvField_sol_iff_bvzField_sol`, `existsUnique_globalForwardODESol_bvField`, `bvzLyapunov`, `not_bvzLyapunov_deriv_nonpos_of_gt_min`, `bvzLyapunov_fderiv_bvzField_nonpos`, `plantGrowth_tendsto_atTop_of_threshold_lt`, `plantGrowth_dichotomy`, `plantGrowth_stopping_criterion` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2206_09561
lake exe axioms --module Papers.arxiv_2206_09561
```
