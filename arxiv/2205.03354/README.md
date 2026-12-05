# Formalization of *On the order of accuracy for finite difference approximations of partial differential equations using stencil composition* (`arXiv:2205.03354`)

Lean 4 formalization of the finite-difference stencil composition theory, order-of-accuracy theorems, Von Neumann stability analyses, analytic/PDE convergence examples, Cahn–Hilliard free-energy dissipation and spectral/sparsity properties, and boundary-mixing caveats from Abhishek Mishra, David Salac, and Matthew G. Knepley (`arXiv:2205.03354`).

## Formalization Notes

Formalization notes on statement discrepancies and clerical coefficient typos in Abhishek Mishra, David Salac, and Matthew G. Knepley, *On the order of accuracy for finite difference approximations of partial differential equations using stencil composition* (`arXiv:2205.03354`, `main.tex`).

### 1. Leading-Order Error Cancellation in Composed Stencils (Lemma 2.4 & Proposition 2.5, `main.tex` lines 397–443)

- **Source statement**: Lemma 2.4 (lines 397–399) states unconditionally that composing two stencils $A$ and $B$ of accuracy orders $q_a$ and $q_b$ yields a composed stencil $C = B(A)$ of accuracy order $q_c = \min(q_a, q_b)$, and its proof (line 430) asserts that when $q_a = q_b$, the leading error term $t_{q_a} h^{q_a} + t_{q_b} h^{q_b}$ implies order $q_a = q_b$. Similarly, Proposition 2.5 (lines 434–443) writes piecewise cases $q_c = q_a$, $q_c = q_b$, and $q_c = q_a = q_b$ without distinguishing strict inequalities when $q_a = q_b$, and treats $t_{q_a} + t_{q_b}$ as the leading non-zero error coefficient even when $t_{q_a} + t_{q_b} = 0$.
- **Note**: When $q_a = q_b$ and $t_{q_a} + t_{q_b} = 0$, the coefficient of $h^{q_a}$ in the composed Taylor series vanishes identically, so the composed stencil achieves a strictly higher order of accuracy ($> \min(q_a, q_b)$).
- **Counterexample**: Let $A$ be the first-order forward first-derivative stencil $(f(x_1) - f(x_0))/h$ ($q_a = 1$, $t_{q_a} = 1/2$) and $B$ be the first-order backward first-derivative stencil $(f(x_0) - f(x_{-1}))/h$ ($q_b = 1$, $t_{q_b} = -1/2$). Both stencils satisfy Definition 2.2 with exact accuracy order $1$, yet their composition $B(A)$ is the second-order centered second-derivative stencil $(f(x_1) - 2 f(x_0) + f(x_{-1}))/h^2$, which has exact accuracy order $2 > 1 = \min(1, 1)$. Formalized in `Papers.arxiv_2205_03354.lemmaAccuracy_cancellation_counterexample` (`Papers/arxiv-2205.03354/CahnHilliardAndErrata.lean`).
- **Formalization**: Unconditionally, the composed stencil has accuracy order at least $\min(q_a, q_b)$ (`hasAccuracyOrder1D_ge_mul`), and when $q_a \neq q_b \lor t_{q_a} + t_{q_b} \neq 0$, it has exact accuracy order $\min(q_a, q_b)$ with leading error coefficient given by the mutually exclusive branches $q_a < q_b$, $q_b < q_a$, and $q_a = q_b$ (`leadingErrorCoeff1D_mul`, `hasAccuracyOrder1D_mul`, `hasAccuracyOrder1D_comp` in `Papers/arxiv-2205.03354/Algebra.lean`).

### 2. Clerical Weight and Taylor-Coefficient Notes in Worked Examples (`main.tex` lines 455–470 and 993)

- **Lines 455–470 (Section 2.2.2)**: The prose lists outer stencil weights $\mathbf{b} = \{1/h, -1/h\}$ for the second-order centered first derivative instead of $\{1/(2h), -1/(2h)\}$, and the intermediate expansion (lines 458–462) likewise prints $1/h$ and $1/(12h^2)$ instead of $1/(2h)$ and $1/(24h^2)$ before jumping to $(\{1, 0, 1/6, \ldots\}, \beta = 2)$ at line 470, which matches the intended centered weights $\{1/(2h), -1/(2h)\}$.
- **Line 993 (Section 5)**: In the boundary-mixing example with outer stencil $\mathbf{u} = \{1, -1\}$, $\mathbf{a} = \{1/(2h), -1/(2h)\}$, centered weights at $x_1$, and $\mathbf{v}_{-1} = \{1, 0, -1\}$, $\mathbf{b}_{-1} = \{-1/(2h), 2/h, -3/(2h)\}$ at $x_{-1}$, the shifted Taylor series at $\beta = 2$ has coefficients $\{3/2, -1/2, 5/8, \ldots\}$ rather than $\{-1/2, 0, -1/24, \ldots\}$. As the paper notes, the mixed stencil fails consistency with $f''(x_0)$ (`Papers.arxiv_2205_03354.boundary_mixing_section5_literal` in `Papers/arxiv-2205.03354/CahnHilliardAndErrata.lean`).

## Source & Attribution

- **Title**: *On the order of accuracy for finite difference approximations of partial differential equations using stencil composition*
- **Author(s)**: Abhishek Mishra, David Salac, Matthew G. Knepley
- **Copyright**: Copyright © 2022 Abhishek Mishra, David Salac, Matthew G. Knepley (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.03354 (`arXiv:2205.03354`); arXiv math.NA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All theorems in this formalization are proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms:

- **Discrete Stencils & Formal Taylor Series (Section 2.1, Definition 2.2)**: 1D and `d`-dimensional finitely supported lattice stencils (`Stencil1D`, `StencilND`), grid evaluation (`apply1D`, `applyND`), formal exponential generating series and derivative-shifted Taylor series `(T, β)` (`rawTaylor1D`, `taylorSeries1D`, `rawTaylorND`, `taylorSeriesND`), consistency (`IsConsistent1D`, `IsConsistentND`), and order-of-accuracy predicates (`HasAccuracyOrder1D`, `HasAccuracyOrderND`, `leadingErrorCoeff1D`). Note that `StencilND 2` models single mixed-partial operators with `∏ i, h i ^ (-(derivOrder i))` scaling, so `laplacian2DStencil` and `biharmonic2DStencil` (sums of partial derivatives) record their weight convolutions with nominal `derivOrder := ![2, 2]` and `![4, 4]` rather than `applyND`/`IsConsistentND` scaling.
- **Algebraic Laws & Order-of-Accuracy Theory (Sections 2.2–2.3, Section 2.2.1, Lemma 2.4, Proposition 2.5)**: associativity and commutativity of stencil composition, equivalence between composed stencil evaluation and iterated grid evaluation, multiplicative Taylor-series ring homomorphisms, re-targeting expansion and correction series, lower bound `≥ min(q_a, q_b)` and exact order `min(q_a, q_b)` under non-cancellation (`q_a ≠ q_b ∨ t_{q_a} + t_{q_b} ≠ 0`), piecewise leading-order error coefficient formula, 2D outer-product accuracy, and analytic `O(h^q)` truncation-error bounds for `ContDiff` functions.
- **Worked Stencil Derivations & Von Neumann Stability (Sections 2.1–2.3, Table 1, Appendices A–B)**: exact Taylor expansions and compositions for 1D/2D stencils and exact Von Neumann CFL stability regions `0 ≤ Δt ≤ 2 h²` vs. `0 ≤ Δt ≤ h² / 2` (heat equation) and `0 ≤ Δt ≤ (27 / 32) h⁴` vs. `0 ≤ Δt ≤ (1 / 8) h⁴` (fourth-order diffusion PDE, ratio `27 / 4 = 6.75`).
- **Analytic & Biharmonic Benchmarks (Sections 3.1–3.3)**: exact derivatives and truncation error prefactors for `f(x) = sin(x) cos(x)` and `f(x, y) = sin(x) cos(y) + cos(x) sin(y)`, boundary conditions and PDE verification for the simply supported 2D biharmonic plate solution `sin(π x) sin(π y)`, and composition of the 5-point 2D Laplacian stencil into the 13-point 2D bi-Laplacian stencil.
- **Cahn–Hilliard Model, Spectral Properties & Sparsity (Section 4, Tables 2–3)**: double-well free energy `f_{chem}(c) = ρ (c - c_α)² (c - c_β)²`, chemical potential stationary points, discrete periodic mass conservation and Lyapunov free-energy dissipation on `ZMod N × ZMod N` built atop `PaperLib.NumericalAnalysis.FiniteDifference.PeriodicLaplacian2D`, bi-Laplacian spectral radius `ρ(B) = 64 / h⁴` (and odd-grid `h = 8` peak `(1/64) sin⁴(12π / 25)`), condition number `cond(I + Δt B) = 1 + Δt ρ(B)`, and `5 : 13` row sparsity counts.
- **Boundary-Mixing Caveat (Section 5)**: spatially varying composition `comp1DVarying` demonstrating loss of consistency or accuracy degradation when mixing one-sided and centered inner stencils across outer lattice nodes.

Empirical PETSc/MPI parallel wall-clock scaling plots and visual PDE time-stepping snapshots in Sections 3–4 are computational benchmarks outside the scope of the formalized mathematical statements.

## Module Structure

- [`Papers/arxiv-2205.03354.lean`](Papers/arxiv_2205_03354/): Root umbrella module re-exporting all formalization submodules.
- [`Papers/arxiv-2205.03354/Defs.lean`](Papers/arxiv_2205_03354/Defs.lean): Core 1D and `d`-dimensional stencil types, composition, re-targeting, formal Taylor series, order-of-accuracy predicates, and standard stencils.
- [`Papers/arxiv-2205.03354/Algebra.lean`](Papers/arxiv_2205_03354/Algebra.lean): Associativity, commutativity, formal Taylor series ring homomorphisms, re-targeting expansion, accuracy-order theorems, outer-product accuracy, and `Asymptotics.IsBigO` truncation-error bounds.
- [`Papers/arxiv-2205.03354/WorkedStencils.lean`](Papers/arxiv_2205_03354/WorkedStencils.lean): Worked 1D and 2D stencil derivations, compositions, re-targeting calculations, and outer-product Taylor tables.
- [`Papers/arxiv-2205.03354/StabilityAndExamples.lean`](Papers/arxiv_2205_03354/StabilityAndExamples.lean): Von Neumann stability criteria (Table 1, Appendix B), 1D/2D analytic benchmarks, and the 2D biharmonic boundary value problem.
- [`Papers/arxiv-2205.03354/CahnHilliardAndErrata.lean`](Papers/arxiv_2205_03354/CahnHilliardAndErrata.lean): Cahn–Hilliard free energy and discrete dissipation, 2D periodic bi-Laplacian spectrum and `5 : 13` sparsity (Tables 2–3), Section 5 boundary-mixing caveats, and formalization notes counterexamples.
- `## Formalization Notes`: Statement discrepancies and clerical coefficient notes identified in `arXiv:2205.03354`.
