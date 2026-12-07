# JDNN: Jacobi Deep Neural Network for Solving Telegraph Equation

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### 1. Section 5, Example 3: Velocity Initial Condition

- **Source location**: `arXiv:2212.12700` (`main.tex`), Section 5, Example 3, lines 494 and 501.
- **Discrepancy description**: Example 3 states the 2D hyperbolic telegraph initial conditions on $0 \le x_1, x_2 \le 1$ as
  $$u(x_1, x_2, 0) = x_1^2 + x_2^2, \qquad u_t(x_1, x_2, 0) = x_1^2 + x_2^2 + 1$$
  (line 494), together with exact solution $u(x_1, x_2, t) = x_1^2 + x_2^2 + t$ (line 501) and source term $f(x_1, x_2, t) = -2 + x_1^2 + x_2^2 + t$ (line 504). Differentiating $u(x_1, x_2, t) = x_1^2 + x_2^2 + t$ with respect to $t$ at $t = 0$ yields $\frac{\partial u}{\partial t}(x_1, x_2, 0) = 1$, which agrees with $x_1^2 + x_2^2 + 1$ only at the origin $(0, 0)$ and differs at every $(x_1, x_2) \in [0, 1]^2 \setminus \{(0, 0)\}$. Notice that the right-hand side $f$ and the numerical experiment at $t_1 = 0.6, t_2 = 0.8, t_3 = 1$ use the exact solution $u(x_1, x_2, t) = x_1^2 + x_2^2 + t$, indicating that the printed $+x_1^2 + x_2^2$ terms in line 494 are a typographical carry-over from $u(x, y, 0)$.
- **Formalized counterexample (`Papers.arxiv_2212_12700` in [`TelegraphPDE.lean`](Papers/arxiv_2212_12700/TelegraphPDE.lean))**:
  - `ex3_velocity_ic_counterexample`: exhibits $x_0 = (1, 0) \in \mathrm{unitSquare2D} = [0, 1]^2$, proving `iteratedDeriv 1 (ex3Exact x₀) 0 = 1` and `(1 : ℝ) ≠ (x₀ 0) ^ 2 + (x₀ 1) ^ 2 + 1`.
  - `ex3_velocity_ic_ne_printed`: proves `iteratedDeriv 1 (ex3Exact x) 0 ≠ (x 0) ^ 2 + (x 1) ^ 2 + 1` for every nonzero spatial point $x \in \mathbb{R}^2$.
  - `ex3_printed_ibvp_false`: proves `¬ IsTelegraphIBVP2D 1 1 unitSquare2D (frontier unitSquare2D) ex3Exact ex3RHS (fun x ↦ (x 0) ^ 2 + (x 1) ^ 2) (fun x ↦ (x 0) ^ 2 + (x 1) ^ 2 + 1) ex3Exact`.
- **Amended theorem (`TelegraphPDE.lean`)**:
  - `ex3Exact_solves_telegraph_repaired`: replaces the printed initial velocity with `g₂ := fun _ ↦ (1 : ℝ)` and proves `IsTelegraphIBVP2D 1 1 unitSquare2D (frontier unitSquare2D) ex3Exact ex3RHS (fun x ↦ (x 0) ^ 2 + (x 1) ^ 2) (fun _ ↦ 1) ex3Exact` on $[0, 1]^2$.

## Source & Attribution

- **Title**: *JDNN: Jacobi Deep Neural Network for Solving Telegraph Equation*
- **Author(s)**: Maryam Babaei, Kimia Mohammadi Mohammadi, Zeinab Hajimohammadi, Kourosh Parand
- **Copyright**: Copyright © 2022 Maryam Babaei, Kimia Mohammadi Mohammadi, Zeinab Hajimohammadi, Kourosh Parand (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.12700 (`arXiv:2212.12700v2`); arXiv math.NA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This Lean 4 formalization covers the compiled mathematical content (up to `\end{document}`) of `arXiv:2212.12700` (`main.tex`):

- Every mathematical definition, orthogonal polynomial identity, Sturm–Liouville differential equation, recurrence relation, 1D/2D/`d`-dimensional telegraph PDE and IBVP predicate, finite-difference consistency and truncation bound, semi-discrete telegraph scheme, JDNN architecture and $C^\infty$ realization, physics/boundary collocation loss characterization, discrete error inequality, and benchmark PDE/architecture example in Sections 1–5 is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, zero extra axioms, and zero open-conjecture hypotheses.
- Empirical GPU training trajectories (Adam + L-BFGS-B optimization), loss-history curves, and numerical solver accuracy tables in Section 5 are computational experiments outside deductive proof scope.
- One statement discrepancy in Section 5, Example 3 is documented in `## Formalization Notes`, accompanied by compiling counterexample theorems on `[0, 1]^2` and a verified repaired IBVP solution theorem.

## Module Structure

| Paper Section | Compiled Source Anchor | Lean Module | Key Formalized Contents |
|:--- |:--- |:--- |:--- |
| Section 3.1 | `main.tex` L210–240 | [`JacobiBasis.lean`](Papers/arxiv_2212_12700/JacobiBasis.lean) | Singular Sturm–Liouville ODE (`jacobiPoly_sturmLiouville_ode`), weighted orthogonality (`jacobi_orthogonality_kronecker`, `jacobiNormSq_pos_of_gt_neg_one`), explicit 3-term recurrence (`jacobiRecRho`, `jacobiRecSigma`, `jacobiRecTau`, `jacobiPoly_three_term_recurrence`), Legendre ($\alpha=\beta=0$) and Chebyshev first-kind ($\alpha=\beta=-1/2$) specializations (`legendre_orthogonality`, `chebyshevT_eq_scaled_jacobi`, `chebyshevT_orthogonality`) |
| Sections 1, 2, 5 | `main.tex` L141–200, L319–635 | [`TelegraphPDE.lean`](Papers/arxiv_2212_12700/TelegraphPDE.lean) | General `d`-dim, 1D, and 2D telegraph residuals and IBVP predicates (`telegraphResidual`, `IsTelegraphPDE`, `telegraphResidual1D`, `IsTelegraphIBVP1D`, `IsTelegraphIBVP2D`), Euclidean Laplacian coordinate bridges (`laplacian_finOne_eq_iteratedDeriv_coord`, `telegraphResidual_one_eq_telegraphResidual1D`, `laplacian_finTwo_eq_iteratedDeriv_coord`), benchmark domain `unitSquare2D`, and exact benchmark PDE/IBVP proofs for Examples 1–4 plus the Example 3 velocity IC counterexample/repair |
| Sections 3.2, 4, 5 | `main.tex` L242–318, L375–635 | [`FiniteDiffJDNN.lean`](Papers/arxiv_2212_12700/FiniteDiffJDNN.lean) | Forward and centered second finite differences with quantitative Taylor error bounds and `O(h)`/`O(h^2)`/`O(h^4)` asymptotics, semi-discrete telegraph scheme and consistency (`semidiscreteResidual`, `tendsto_semidiscreteResidual_div_sq_of_joint_contDiff`), JDNN architecture (`minMaxNormalize`, `jacobiActLayer`, `JDNN`, `JDNN.toSimpleANN`, `JDNN.contDiff_evalScalar`), MSE collocation losses (`jdnnResLoss`, `jdnnBCLoss`, `jdnnLoss`, `isMinOn_jdnnLoss_of_exact`), discrete `L_2`/`relative L_2`/`L_∞`/`RMS`/`MAE` error relations, and concrete non-degenerate instantiations `ex1JDNN`–`ex4JDNN` |
| Umbrella | `main.tex` | [`../arxiv-2212.12700.lean`](Papers/arxiv_2212_12700/) | Public re-export of all three modules in `namespace Papers.arxiv_2212_12700` |
