# Formalization of `arXiv:2208.01390v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A Uniform Preconditioner for a Newton Algorithm for Total Variation Minimization and Minimum-Surface Problems*
- **Author(s)**: Xue-Cheng Tai, Ragnar Winther, Xiaodi Zhang, Weiying Zheng
- **Copyright**: Copyright © 2023 Xue-Cheng Tai, Ragnar Winther, Xiaodi Zhang, Weiying Zheng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.01390 (`arXiv:2208.01390v1`); DOI: https://doi.org/10.1137/22m1512776; *SIAM Journal on Numerical Analysis* (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers the compiled mathematical models, finite element spaces, inverse estimates, Babuška–Brezzi well-posedness analysis, exact and inexact block-diagonal preconditioners, MINRES convergence theory, Picard linearization comparison, damped Newton backtracking rule, and analytical/geometric benchmark constructions in `ROF20211230.tex` (`arXiv:2208.01390v1`). All declarations in `Papers/arxiv_2208_01390/` and its upstream MINRES infrastructure in `PaperLib/NumericalAnalysis/LinearAlgebra/Krylov/MINRES.lean` are proved strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero extra axioms.

Empirical MATLAB/$i$FEM runtime tables and plots in Section 6 are benchmark outputs rather than formal mathematical theorems; the analytical benchmark models (Examples 6.1–6.3), damped Newton backtracking condition, and concrete 1D `(0, 1)` and 2D `(0, 1)^2` conforming simplex meshes with joint domain non-vacuity witnesses are formalized in `ManufacturedSolutions.lean` and `PicardIteration.lean`. Two formalization discrepancies found in the compiled text (regarding the Chebyshev exponent `m` vs. `⌊m / 2⌋` for `δ = (κ - 1)/(κ + 1)` in Theorems 5.2–5.3 and the numerical evaluation at `α = 0.02` vs. `α = 0.01` in Example 6.2) are documented and accompanied by compiling Lean counterexamples/comparisons in [Formalization Notes](#formalization-notes).

## Section-to-Module Mapping

| Source Section (`ROF20211230.tex`) | Mathematical Content | Lean Module(s) |
| :--- | :--- | :--- |
| §1 Introduction | Continuous ROF (1.1), $\beta$-regularized ROF (1.3), minimum-surface ($\beta = 1$), strict convexity, uniqueness, weak Euler–Lagrange (1.4) | [`VariationalModel.lean`](Papers/arxiv_2208_01390/VariationalModel.lean), [`Flux.lean`](Papers/arxiv_2208_01390/Flux.lean) |
| §2 Model & Newton | Regularized norm `|x|_β`, Newton Jacobian `H(r)` and Rayleigh bounds (2.6), constrained ROF (2.1), Lagrangian saddle point, primal-dual PDE (2.2)–(2.3), continuous Newton linearization (2.4)–(2.7) | [`Flux.lean`](Papers/arxiv_2208_01390/Flux.lean), [`PrimalDual.lean`](Papers/arxiv_2208_01390/PrimalDual.lean) |
| §3 Finite Element | Simplex mesh $\mathcal{T}_h$, $\mathbf{V}_h = \mathbf{P}_0$, $U_h = P_1 \cap H^1$, $\mathbf{W}_h = \mathbf{P}_0$, discrete nonlinear system (3.1) (unconditional `∃!`), discrete Newton system (3.2)–(3.5), Remark 3.1 inverse inequality (3.7) | [`SimplexMesh.lean`](Papers/arxiv_2208_01390/SimplexMesh.lean), [`FiniteElement.lean`](Papers/arxiv_2208_01390/FiniteElement.lean) |
| §4 Well-Posedness | Operator-weighted inner product/norm (4.1)–(4.2), Lemma 4.1 (`c_0 = 2`), kernel $Z_h$ ($\nabla U_h \subseteq \mathbf{V}_h$), Lemma 4.2 (`c_1 = 1/2`), Lemma 4.3 (`c_2 = 1`), Theorem 4.1 and `(C, c)` isomorphism bounds (4.3) | [`WellPosedness.lean`](Papers/arxiv_2208_01390/WellPosedness.lean) |
| §5 Preconditioners | Exact Riesz block preconditioner $\mathcal{B}_h(\mathbf{r})$ (5.1), elliptic block $S_{\mathbf{r}, h}$, Theorem 5.1 (`1 ≤ κ ≤ 44`), Theorem 5.2 (both `∃ δ ∈ (0, 1)` and sharp `⌊m / 2⌋` Chebyshev rate), inexact block preconditioner, spectral equivalence condition, and Theorem 5.3 | [`Preconditioner.lean`](Papers/arxiv_2208_01390/Preconditioner.lean), [`MINRES.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/LinearAlgebra/Krylov/MINRES.lean) |
| §6 Numerical Experiments | Discrete Picard scheme and update with uniform well-posedness and preconditioner transfer, damped Newton line search, Examples 6.1–6.3 analytical models, 1D/2D conforming meshes, 2D joint domain witness, 1D `m = 1` MINRES counterexample | [`ManufacturedSolutions.lean`](Papers/arxiv_2208_01390/ManufacturedSolutions.lean), [`PicardIteration.lean`](Papers/arxiv_2208_01390/PicardIteration.lean), [`MinresCounterexample.lean`](Papers/arxiv_2208_01390/MinresCounterexample.lean) |
| §7 Conclusions | Summary of uniform convergence results and preconditioner optimality | [`../arxiv_2208_01390.lean`](Papers/arxiv_2208_01390/) |

## Verification Status

All modules build cleanly under Lean `v4.36.0` (`module` system) and depend only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The following discrepancies were identified while formalizing compiled statements in `ROF20211230.tex` (`arXiv:2208.01390v1`):

### 1. Chebyshev MINRES Rate Exponent in Theorems 5.2 and 5.3

- **Compiled source location**: `ROF20211230.tex` (`arXiv:2208.01390v1`), Theorem 5.2 (lines 589–602) and Theorem 5.3 (lines 651–670).
- **Description of discrepancy**: Both theorems state two claims for preconditioned MINRES applied to the symmetric indefinite preconditioned system $\mathcal{B}_h(\mathbf{r}) \mathcal{A}_h(\mathbf{r})$ (respectively $\widetilde{\mathcal{B}}_h(\mathbf{r}) \mathcal{A}_h(\mathbf{r})$):
  1. There exists $\delta \in (0, 1)$, depending only on the condition number $\kappa$, such that the $\mathcal{B}_h$-dual residual satisfies $\|r^m\| \le 2 \delta^m \|r^0\|$ for every $m \in \mathbb{N}$.
  2. One may take $\delta = (\kappa - 1)/(\kappa + 1)$ in the bound $2 \delta^m$.

  The first claim is true (verified in `weightedExactPrecond_minres_exists_delta` and `weightedInexactPrecond_minres_exists_delta` with $\delta(\kappa) = \max(1/2, ((\kappa - 1)/(\kappa + 1))^{1/3})$). However, the symmetric two-interval Chebyshev bound of Mardal–Winther (2011, Theorem 2.2) gives exponent $\lfloor m / 2 \rfloor$ rather than $m$ when $\delta = (\kappa - 1)/(\kappa + 1)$. Taking exponent $m$ fails at $m = 1$ whenever $1 < \kappa < 3$ (so $2 ((\kappa - 1)/(\kappa + 1))^1 < 1$), because on a symmetric indefinite system a single MINRES step can have $A_0 r^0 \perp r^0$ and therefore exact residual stagnation $\|r^1\| = \|r^0\| > 2 ((\kappa - 1)/(\kappa + 1))^1 \|r^0\|$.
- **Compiling Lean counterexample**:
  - `Papers.arxiv_2208_01390.exists_discreteExactPrecond_minres_linear_chebyshev_counterexample` (`Papers/arxiv_2208_01390/MinresCounterexample.lean`),
  - `Papers.arxiv_2208_01390.exists_discreteInexactPrecond_minres_linear_chebyshev_counterexample` (`Papers/arxiv_2208_01390/MinresCounterexample.lean`).

  On the conforming single-simplex 1D mesh `unitIntervalMesh` of $\Omega = (0, 1)$ with $\alpha = 1/24$, $\beta = 1$, and $r = 0$, the exact preconditioned operator $T = \mathcal{B}_h(0)\mathcal{A}_h(0)$ satisfies $1 \le \kappa(T) \le 21/8 < 3$, and taking $x = \Phi(!_2[1, 2/3, 0, 1])$, $x^0 = 0$ yields $\langle T^2 x, T x \rangle_{X_0} = 0$ and $\|r^1\|_{\mathcal{B}_h} = \|r^0\|_{\mathcal{B}_h} = 4/3 > 2 ((\kappa - 1)/(\kappa + 1))^1 (4/3)$. Using exact elliptic block inverse $\widetilde{S}_{0, h} = S_{0, h}^{-1}$ ($c_{1, s} = c_{2, s} = 1$) gives the same counterexample for Theorem 5.3.
- **Repaired sharp theorems**:
  - `Papers.arxiv_2208_01390.discreteExactPrecond_minres_chebyshev` and `Papers.arxiv_2208_01390.discreteInexactPrecond_minres_chebyshev` (`Papers/arxiv_2208_01390/Preconditioner.lean`), as well as `picardExactPrecond_minres_chebyshev` and `picardInexactPrecond_minres_chebyshev` (`Papers/arxiv_2208_01390/PicardIteration.lean`), proving the sharp rate $2 ((\kappa - 1)/(\kappa + 1))^{\lfloor m / 2 \rfloor}$ together with the existential $\exists \delta \in (0, 1)$ linear rate $2 \delta^m$ across all $m \in \mathbb{N}$.

### 2. Numerical Evaluation in Example 6.2

- **Compiled source location**: `ROF20211230.tex` (`arXiv:2208.01390v1`), Example 6.2 (lines 1024–1032).
- **Description of discrepancy**: For $\Omega = (0, 1)^2$, $r = 1/3$, and $f = \chi_{B_r(x_\Omega)}$, the text states $\alpha = 0.02$ and displays the exact piecewise-constant ROF solution
  $$u = \begin{cases} 1 - \dfrac{2\alpha}{r} = 0.94, & x \in B_r(x_\Omega), \\ \dfrac{2\pi r \alpha}{1 - \pi r^2} \approx 0.03, & x \in \Omega \setminus B_r(x_\Omega). \end{cases}$$
  While the symbolic formulas (from Strong–Chan 2003) are exact and conserve total mass $\int_\Omega u\,dx = \pi r^2$, evaluating them at $\alpha = 0.02$ and $r = 1/3$ yields $1 - 2\alpha/r = 0.88 = 22/25$ and $2\pi r \alpha / (1 - \pi r^2) \approx 0.064$, whereas the displayed numerical values $0.94 = 47/50$ and $\approx 0.032$ correspond to $\alpha = 0.01$.
- **Compiling Lean verification**:
  - `Papers.arxiv_2208_01390.diskExactROFSolution_at_two_hundredths` (`Papers/arxiv_2208_01390/ManufacturedSolutions.lean`, proving `diskExactROFSolution (1 / 50) (1 / 3) x = 22 / 25` inside $B_{1/3}(x_\Omega)$),
  - `Papers.arxiv_2208_01390.diskExactROFSolution_at_one_hundredth` (`Papers/arxiv_2208_01390/ManufacturedSolutions.lean`, proving `diskExactROFSolution (1 / 100) (1 / 3) x = 47 / 50` inside $B_{1/3}(x_\Omega)$),
  - `Papers.arxiv_2208_01390.diskExactROFSolution_mass_conservation` (`Papers/arxiv_2208_01390/ManufacturedSolutions.lean`, proving exact mass conservation for general $\alpha, r$).
