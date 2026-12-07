# Qualitative Analysis of Strictly Non-Volterra Quadratic Dynamical Systems with Continuous Time (`arXiv:2211.06186v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Rasulov Xaydar Raupovich's paper *Qualitative analysis of strictly non-Volterra quadratic dynamical systems with continuous time* (`arXiv:2211.06186v2`, DOI `10.46298/cm.10528`).

## Source & Attribution

- **Title**: *Qualitative analysis of strictly non-Volterra quadratic dynamical systems with continuous time*
- **Author(s)**: Rasulov Xaydar Raupovich
- **Copyright**: Copyright © 2022 Rasulov Xaydar Raupovich (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.06186 (`arXiv:2211.06186v2`); DOI: https://doi.org/10.46298/cm.10528; Communications in Mathematics, Volume 30 (2022), Issue 1 (December 27, 2022) cm:10528
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source paper. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all analytical definitions, reductions, equilibrium classifications, linearization and stability theorems, closed-form trajectory families, and asymptotic convergence theorems in `CiM-798-Rasulov.tex` (`arXiv:2211.06186v2`) under standard Lean axioms with zero custom axioms and zero `sorry` placeholders:

- **Continuous-time quadratic system `(1)` & simplex invariance** (`Papers/arxiv_2211_06186/System.lean`): constructs the strictly non-Volterra symmetric cubic stochastic heredity tensor `rasulovCubic` on `Fin 3` and its canonical `Dynamics.QuadraticStochasticOperator` `rasulovQSO`, establishes positive invariance and global forward well-posedness on the canonical standard 2-simplex `Dynamics.simplex (Fin 3)` (equated to the range of `Convexity.StdSimplex ℝ (Fin 3)` weights), formalizes Definition 1 stationary solutions, classifies all eight equilibria $M_1, \dots, M_8$ in $\mathbb{R}^3$, proves that $M_2 = (1/3, 1/3, 1/3)$ is the unique equilibrium on the simplex as well as the unique fixed point of the discrete quadratic stochastic operator `isCubicStochastic_rasulovCubic.quadraticSimplexOp`, and verifies the Section 4 distinction between equilibria on $\mathbb{R}^3$ and fixed points on the simplex.
- **Coordinate-sum ODE `(2)`–`(3)`, zero-sum reduction `(4)`, and Abel equations `(5)`** (`Papers/arxiv_2211_06186/Reductions.lean`): analyzes the five phase curves of $X' = X^2 - X$ and proves complete Cauchy representation via `sumSol`, establishes local asymptotic stability of $X = 0$ and instability of $X = 1$, shows that only $X \equiv 1$ is compatible with `Dynamics.simplex (Fin 3)`, classifies the four equilibria $N_1, \dots, N_4$ on $x_0 + x_1 + x_2 = 0$, derives the second-kind Abel ODE in $x_1$ from `(4)`, provides counterexamples to the sign typo in printed equation `(4)`, and derives the second-kind Abel ODE for `(5)` via $(v_0, v_1) = (3x_0 + 3x_1, x_0 - x_1)$.
- **Jacobian linearization `(6)`–`(9)` & hyperbolic saddle structure** (`Papers/arxiv_2211_06186/Linearization.lean` and reusable theory `PaperLib/Analysis/ODE/HyperbolicSaddle.lean`): proves Fréchet differentiability of `rasulovField` at $M_2$ with Jacobian $A$ ($\det A = 4$), factors its characteristic polynomial as $(\lambda + 2)^2 (\lambda - 1)$, establishes that $0$ (for `(7)`) and $M_2$ (for `(1)`) are hyperbolic equilibria (`ODE.IsHyperbolicEquilibrium`) and hyperbolic saddles (`ODE.IsHyperbolicSaddle`, `Matrix.IsSpectrallyHyperbolicSaddle`) per Definition 2, deduces nonlinear Lyapunov instability of $M_2$ in $\mathbb{R}^3$, and solves the linearized systems `(6)`–`(7)` explicitly with Cauchy uniqueness on $x_1 = x_2$ vs non-uniqueness from $x_1(0)$ alone.
- **Invariant lines `(10)`–`(15)` & numerical comparison benchmarks** (`Papers/arxiv_2211_06186/InvariantLines.lean`): analyzes the invariant line $x_1 = x_2 = v$, establishes asymptotic stability of $v = 1/3$ and instability of $v = -1$ (correcting the swapped labels in the source), verifies the closed-form solution families `(12)` and `(13)` together with Cauchy uniqueness on $x_1 = x_2$, proves quantitative exponential convergence to the simplex solutions and $M_2$, evaluates the initial conditions of Figures 1–6 together with `< 1 / 1000` proximity bounds for $t \ge 4$, and analyzes the full diagonal ODE `(14)`–`(15)` (including local asymptotic stability of $X = 0$, instability of $X = 1/3$, and rest-state uniqueness on the simplex).
- **Global simplex convergence & Main Theorem** (`Papers/arxiv_2211_06186/Asymptotics.lean`): proves global exponential decay $|x_i(t) - x_j(t)| \le |x_i(0) - x_j(0)| e^{-(3/2)t}$ and uniform convergence `‖x t - eqM2‖ ≤ 2 * exp (-(3/2) * t)` across the entire 2-simplex, combining all ingredients in `rasulov_main_theorem` alongside the explicit simplex trajectory realization `rasulov_intended_domain_witness`.

Sections 1 and 4 of the paper consist of background survey and narrative comparison with the discrete-time operator; the MathCAD numerical plots in Figures 1–6 are represented via their exact analytical initial-value trajectories and proved error bounds.

## Module Structure

| Source Section | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Section 2, System `(1)` & Def. 1 | `Papers/arxiv_2211_06186/System.lean` | `rasulovCubic`, `rasulovQSO`, `rasulovField`, `isPositivelyInvariant_simplex`, `existsUnique_globalForwardODESol_rasulovField_simplex`, `isGlobalForwardODESol_const_of_rasulovField_eq_zero` |
| Section 3, Equations `(2)`–`(5)` & Abel ODEs | `Papers/arxiv_2211_06186/Reductions.lean` | `sumOdeField`, `sumSol`, `eq_sumSol_of_isLocalForwardODESol`, `only_unit_sum_compatible_with_simplex`, `zeroSumReducedField3`, `zeroSumReducedField`, `zeroSumEquilibria_classification`, `abelSecondKind_of_zeroSumSystem`, `unitSumReducedField`, `abelSecondKind_of_vSystem` |
| Section 3, Equilibria $M_1..M_8$ | `Papers/arxiv_2211_06186/System.lean` | `eqM1`..`eqM8`, `rasulovField_eq_zero_iff`, `rasulovField_eq_zero_and_mem_simplex_iff`, `isFixedPt_quadraticSimplexOp_iff` |
| Reusable Hyperbolic Saddle Theory | `PaperLib/Analysis/ODE/HyperbolicSaddle.lean` | `Matrix.IsSpectrallyHyperbolicSaddle`, `ODE.IsHyperbolicSaddle`, `ODE.IsHyperbolicSaddle.not_isLyapunovStable_of_contDiffAt` |
| Section 3, Jacobian, Def. 2 & `(6)`–`(9)` | `Papers/arxiv_2211_06186/Linearization.lean` | `rasulovJacobianM2`, `hasFDerivAt_rasulovField_eqM2`, `charpoly_rasulovJacobianM2`, `isHyperbolicSaddle_rasulovField_eqM2`, `not_isLyapunovStable_rasulovField_eqM2`, `linearizedGeneralSol`, `linearizedGeneralSol_unique`, `linearizedSimplexSol_unique_of_coord_eq` |
| Section 3, `(10)`–`(15)` & Figures 1–6 | `Papers/arxiv_2211_06186/InvariantLines.lean` | `invariantLineSystemField`, `invariantLineOdeField`, `invariantLineSolLower`, `invariantLineSolUpper`, `eq_invariantLineSolLower_of_isLocalForwardODESol`, `invariantLineSol_benchmarks`, `invariantLineSolLower_fig1_close_to_eqM2`, `invariantLineSolUpper_fig2_close_to_eqM2`, `diagonalOdeField`, `diagonalSol`, `not_isLyapunovStable_diagonalOdeField_one_third` |
| Section 3, Main Theorem | `Papers/arxiv_2211_06186/Asymptotics.lean` | `abs_coord_sub_le_exp_of_mem_simplex`, `norm_sub_eqM2_le_exp_of_mem_simplex`, `tendsto_eqM2_of_globalForwardODESol_simplex`, `rasulov_main_theorem`, `rasulov_intended_domain_witness` |
| Umbrella export | `Papers/arxiv_2211_06186.lean` | Re-exports all paper modules above |

## Formalization Notes

This section documents two localized sign/label discrepancies in the source paper (a sign typo in the third equation of `(4)` and swapped stability labels for $v = -1$ and $v = 1/3$ in `(11)`) together with explicit Lean counterexamples and repaired formalizations, as well as two minor typographical notes.

All references below are to the compiled LaTeX source `CiM-798-Rasulov.tex` (`arXiv:2211.06186v2`, DOI `10.46298/cm.10528`).

### 1. Sign Discrepancy in the Zero-Sum Reduced System `(4)`

- **Source location**: `CiM-798-Rasulov.tex`, Section 3, equation `(4)` (`\label{eq4}`) and the subsequent equilibrium list $N_1, N_2, N_3, N_4$.
- **Discrepancy**: Substituting $x_0 = -x_1 - x_2$ (from $X = x_0 + x_1 + x_2 = 0$) into the third equation $\dot{x}_2 = \frac{1}{2}x_0^2 + \frac{1}{2}x_1^2 + 2x_0 x_1 - x_2$ of system `(1)` yields
  $$\dot{x}_2 = \frac{1}{2}(-x_1 - x_2)^2 + \frac{1}{2}x_1^2 + 2(-x_1 - x_2)x_1 - x_2 = -x_1^2 + \frac{1}{2}x_2^2 - x_1 x_2 - x_2.$$
  The third equation of `(4)` prints $+2x_1 x_2$ instead of $-x_1 x_2$:
  $$\dot{x}_2 = -x_1^2 + \frac{1}{2}x_2^2 + 2x_1 x_2 - x_2.$$
  Under the printed right-hand side (`printedZeroSumField`), the listed equilibrium points $N_3 = (-2/3, -2/3, 4/3)$ (`eqM4`) and $N_4 = (-2/3, 4/3, -2/3)$ (`eqM7`) are not equilibria (their third component evaluates to $-8/3 \neq 0$), and the zero-sum plane $x_0 + x_1 + x_2 = 0$ is not invariant ($\dot{x}_0 + \dot{x}_1 + \dot{x}_2 = 3x_1 x_2$).
- **Lean counterexamples**: `Papers.arxiv_2211_06186.printedZeroSumField_eqM4_ne_zero`, `Papers.arxiv_2211_06186.printedZeroSumField_eqM7_ne_zero`, and `Papers.arxiv_2211_06186.printedZeroSumField_sum_ne_zero` in `Papers/arxiv_2211_06186/Reductions.lean`.
- **Repaired formalization**: `Papers.arxiv_2211_06186.zeroSumReducedField3`, `Papers.arxiv_2211_06186.zeroSumReducedField`, `Papers.arxiv_2211_06186.rasulovField_zeroSum_proj`, and `Papers.arxiv_2211_06186.zeroSumEquilibria_classification` in `Papers/arxiv_2211_06186/Reductions.lean` use the exact reduced equations and recover all four equilibria $N_1(0, 0, 0)$, $N_2(4/3, -2/3, -2/3)$, $N_3(-2/3, -2/3, 4/3)$, and $N_4(-2/3, 4/3, -2/3)$.

### 2. Swapped Stability Labels for the Equilibria of Equation `(11)`

- **Source location**: `CiM-798-Rasulov.tex`, Section 3, discussion of equation `(11)` (`\label{eq11}`):
  $$v' = -\frac{3}{2}v^2 - v + \frac{1}{2}.$$
- **Discrepancy**: The prose following `(11)` states: *"Here, the point $v=-1$ is stable, and the point $v=\frac{1}{3}$ is an unstable equilibrium."* Since the right-hand side $h(v) = -\frac{3}{2}v^2 - v + \frac{1}{2} = -\frac{1}{2}(v + 1)(3v - 1)$ has derivative $h'(v) = -3v - 1$, we have $h'(-1) = +2 > 0$ and $h'(1/3) = -2 < 0$. Hence $v = -1$ is unstable (trajectories on $(-\infty, -1)$ diverge to $-\infty$ and trajectories on $(-1, 1/3)$ move toward $1/3$), while $v = 1/3$ is locally asymptotically stable (attracting all initial conditions in $(-1, +\infty)$).
- **Lean counterexample**: `Papers.arxiv_2211_06186.not_isLyapunovStable_invariantLineOdeField_neg_one` in `Papers/arxiv_2211_06186/InvariantLines.lean` disproves Lyapunov stability at $v = -1$.
- **Repaired formalization**: `Papers.arxiv_2211_06186.isLocallyAsymptoticallyStable_invariantLineOdeField_one_third` in `Papers/arxiv_2211_06186/InvariantLines.lean` proves local asymptotic stability at $v = 1/3$ (consistent with the closed-form solutions `(12)` and `(13)` converging to $v = 1/3$ as $t \to +\infty$).

### Minor Typographical Notes (Handled Directly in Formalization)

- **Parameter limits in `(3)` and `(15)` (Section 3)**: For $X(t) = \frac{1}{1 - C e^t}$, setting $C = 0$ gives the equilibrium $X \equiv 1$, whereas $C \to \pm\infty$ yields $X \equiv 0$ (reversed in the prose following `(3)`; formalized via `sumSol_zero`). Similarly, for $X(t) = \frac{1}{3 - C e^t}$ in `(15)`, setting $C = 0$ gives $X \equiv \frac{1}{3}$ whereas $C \to \pm\infty$ yields $X \equiv 0$ (reversed in the prose following `(15)`; formalized via `diagonalSol_zero`).
- **Equation cross-reference typos (Section 3)**: The prose introducing equation `(4)` refers to `system (2)` (`system \eqref{eq2}`) where system `(1)` is meant, and the prose introducing equation `(14)` likewise writes `(2)` (`\eqref{eq2}`) while referring to the equations of system `(1)`.
