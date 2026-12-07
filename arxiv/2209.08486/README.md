# Numerical Approximations for the Null Controllers of Structurally Damped Plate Dynamics (`arXiv:2209.08486v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Pelin G. Geredeli, Carson Givens, and Ahmed Zytoon, *Numerical Approximations for the Null Controllers of Structurally Damped Plate Dynamics* (`arXiv:2209.08486v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The following mathematical discrepancies were identified in the compiled LaTeX source of Pelin G. Geredeli, Carson Givens, and Ahmed Zytoon, *Numerical Approximations for the Null Controllers of Structurally Damped Plate Dynamics* (`arXiv:2209.08486v1`, `main.tex`). Each item is accompanied by a compiling Lean 4 counterexample on genuine carriers satisfying all standing hypotheses of the paper (`Papers/arxiv_2209_08486/Errata.lean`) and a sharp amended theorem.

1. **Missing finite-horizon hypothesis in `Theorem \ref{thm:Discrete}` (`\eqref{controlbound}`, Section 1, lines 289–293)**
   - **Note**: `Theorem \ref{thm:Discrete}` states that for every $T > 0$, the constructive control $u_N^*(t) = \sum_{j=0}^k \mu_j^{(j)}(t)$ satisfies $\left(\int_0^T \|u_N^*(t)\|^2\,dt\right)^{1/2} \le C_k^* \|Y_{N,0}\| / T^{k + 1/2}$ with $C_k^*$ independent of $N$ and $T$. For $k \ge 1$ and $T \to \infty$, the $j = 0$ summand $\mu_0(t)$ decays as $T^{-1/2}$ rather than $T^{-(k+1/2)}$, so no $T$-independent constant holds across all $T > 0$.
   - **Counterexample**: `Papers.arxiv_2209_08486.erratum_discrete_large_T_counterexample` (and `triggiani_fin2_large_T_sharpness` in `TriggianiSteering.lean`) constructs a controllable $k = 1$ system satisfying `(A1)`–`(A3)` for all $t > 0$ and proves that for every $C \in \mathbb{R}$ there exists $T > 0$ with $\|u^*\|_{L^2(0,T)} > C \|Y_0\|_2 / T^{3/2}$.
   - **Formalized statement**: `exists_triggianiControl_l2_bound_multiscale` proves the all-$T > 0$ multi-scale bound $\sum_{j=0}^k T^{-(j + 1/2)}$, and `triggiani_discrete_null_control_bound` proves the uniform $T^{-(k+1/2)}$ bound for $T \in (0, T_0]$ for any fixed $T_0 > 0$.

2. **Smallest-eigenvalue asymptotic limit of $D_N$ (Section 3, Step 1, line 671)**
   - **Note**: The limit as $h \to 0$ of $\lambda_{1,1} = \frac{8 \sin^2(h\pi / (2a))}{h^2}$ is written as $\frac{2\pi}{a^2}$ with a missing square on $\pi$; since $\sin(h\pi/(2a)) \sim h\pi/(2a)$, the limit is $\frac{2\pi^2}{a^2}$.
   - **Counterexample**: `Papers.arxiv_2209_08486.erratum_fdm_min_eig_limit_counterexample` proves that `fdmMinEig a n` converges to $2\pi^2 / a^2$ and $2\pi^2 / a^2 \ne 2\pi / a^2$ for every $a > 0$.
   - **Formalized statement**: `tendsto_fdmMinEig` in `FdmLaplacian.lean`.

3. **Norm-squared estimate for $\rho x_1 + x_2$ (Section 3, Step 1, lines 681–682)**
   - **Note**: The inequality $\|\rho x_1 + x_2\|_{\mathbb{R}^N}^2 \le \max(1, \rho)(\|x_1\|_{\mathbb{R}^N}^2 + \|x_2\|_{\mathbb{R}^N}^2)$ omits the Cauchy–Schwarz cross-term factor and the square on $\rho$.
   - **Counterexample**: `Papers.arxiv_2209_08486.erratum_kalman_inv_norm_sq_counterexample` evaluates both sides at $\rho = 5/2$ and $x_1 = x_2 = (1)$, giving $\|\rho x_1 + x_2\|^2 = 49/4 > 10 = \max(1, \rho)(\|x_1\|^2 + \|x_2\|^2)$.
   - **Formalized statement**: `l2_opNorm_dampedPlateKalmanInv_le` in `DampedPlateMatrix.lean` uses Cauchy–Schwarz to establish $\|\rho x_1 + x_2\|^2 \le (\rho^2 + 1)(\|x_1\|^2 + \|x_2\|^2)$ and $\|\mathcal{K}_N^{-1}\|_2 \le \sqrt{\rho^2 + 1 + \|D_N^{-1}\|_2^2}$.

4. **Missing square on $\|D_N^{1/2} g\|$ in the dissipativity identity (Section 3, Step 2a, line 715)**
   - **Note**: The inner product $\left\langle \mathcal{A}_{FD,N} \begin{bmatrix} f \\ g \end{bmatrix}, \begin{bmatrix} f \\ g \end{bmatrix} \right\rangle$ is written as $-\rho \|D_N^{1/2} g\|$ without squaring the norm.
   - **Counterexample**: `Papers.arxiv_2209_08486.erratum_fdm_dissipativity_sq_counterexample` evaluates the inner product on $D = \mathrm{fdmLaplacian}(\pi, 1)$ at $\rho = 5/2$, $f = 0$, $g = (2)$, obtaining $-160 / \pi^2 \ne -20 / \pi = -\rho \|D^{1/2} g\|$.
   - **Formalized statement**: `inner_dampedPlateGenerator_self` in `DampedPlateMatrix.lean` proves $\langle x, \mathcal{A}(D, \rho) x \rangle = -\rho \|D^{1/2} g\|^2$.

5. **Contraction property stated over $t \in \mathbb{R}$ rather than $t \ge 0$ (Section 3, Step 2b, lines 766–771)**
   - **Note**: The family $\{e^{\mathcal{A}_{FD,N} t}\}_{t \in \mathbb{R}}$ is referred to as a "group of contractions"; while it is a group on $\mathbb{R}$, it is a contraction semigroup only for $t \ge 0$ and expands vectors for $t < 0$.
   - **Counterexample**: `Papers.arxiv_2209_08486.erratum_fdm_negative_time_contraction_counterexample` (and `one_lt_l2_opNorm_exp_dampedPlateGenerator_of_neg` in `DampedPlateMatrix.lean`) proves $1 < \|e^{(-1)\mathcal{A}_{FD,N}}\|_2$ on $D = \mathrm{fdmLaplacian}(\pi, 1)$ at $\rho = 5/2$.
   - **Formalized statement**: `l2_opNorm_exp_dampedPlateGenerator_le_one` in `DampedPlateMatrix.lean` proves $\|e^{t \mathcal{A}(D, \rho)}\|_2 \le 1$ for all $t \ge 0$.

6. **Omitted quadratic term in the integration-by-parts identity (Section 3, Step 2, line 933)**
   - **Note**: Integrating $-\int_0^t \langle z_{N_t}, v_N \rangle\,ds$ by parts and substituting $v_{N_t} = D_N z_N$ yields $-\langle z_N, v_N \rangle|_0^t + \int_0^t \langle D_N z_N, z_N \rangle\,ds$, whereas line 933 omits $+\int_0^t \langle D_N z_N, z_N \rangle\,ds$ (and instead writes $-\rho \int_0^t \langle D_N^{1/2} z_N, D_N^{1/2} v_N \rangle\,ds$). Because $\int_0^t \|D_N^{1/2} z_N\|^2\,ds$ is bounded by `\eqref{5}`, the subsequent energy bound `\eqref{10}` still holds.
   - **Counterexample**: `Papers.arxiv_2209_08486.erratum_fdm_ibp_counterexample` verifies the corrected identity on $D = \mathrm{fdmLaplacian}(\pi, 1)$ at $\rho = 5/2$, $v_0 = 0$, $z_0 = (1)$, $t = 1$ and proves $0 < \int_0^1 \langle D z(s), z(s) \rangle\,ds$.
   - **Formalized statement**: `dampedPlate_ibp_identity` in `DampedPlateMatrix.lean`.

7. **Omitted $1 / \sqrt{\rho^2 - 4}$ normalization factor in `\eqref{A9SOLREP}` (Section 7, lines 1889–1897, and Section 5, lines 1464–1474)**
   - **Note**: In Section 7, `\eqref{A2ndODE}` poses initial velocity $w(\cdot, 0) = \sin(2x)\sin(2y)$ and `\eqref{A6SOLREP}` includes the factor $\frac{1}{\sqrt{\rho^2 - 4}}$, which is dropped in `\eqref{A9SOLREP}`. Consequently, at $t = 0$ the second component of `\eqref{A9SOLREP}` equals $\sqrt{\rho^2 - 4}\sin(2x)\sin(2y)$ rather than $\sin(2x)\sin(2y)$; specializing `\eqref{A9SOLREP}` at $\rho = 5/2$ produces `\eqref{A10SOLREP}` with initial velocity $\frac{3}{2}\sin(2x)\sin(2y)$ (matching Section 5's `\eqref{eqn:TestProblem}` rather than `\eqref{A2ndODE}`). (In addition, line 1877 prints the nonzero mode index condition as $i = 0 = j$ rather than $i = 2 = j$.)
   - **Counterexample**: `Papers.arxiv_2209_08486.erratum_a9_initial_velocity_counterexample` proves that at $\rho = 5/2$ and $(\pi/4, \pi/4) \in (0, \pi)^2$, `paperA9W (5/2) 0 x = 3/2 ≠ 1 = testModeSpatial x`, whereas `repairedA9W (5/2) 0 x = 1`.
   - **Formalized statement**: `repairedA9V`, `repairedA9W`, and `repairedA9_zero` in `ExactTestProblem.lean`.

## Source & Attribution

- **Title**: *Numerical Approximations for the Null Controllers of Structurally Damped Plate Dynamics*
- **Author(s)**: Pelin G. Geredeli, Carson Givens, Ahmed Zytoon
- **Copyright**: Copyright © 2022 Pelin G. Geredeli, Carson Givens, Ahmed Zytoon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.08486 (`arXiv:2209.08486v1`); arXiv math.NA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All theoretical definitions, propositions, lemmas, algorithms, and theorems from Sections 1–4, 5 (problem setup), and 7 of `arXiv:2209.08486v1` are formalized under standard Lean axioms inside `namespace Papers.arxiv_2209_08486`, built directly on Mathlib, TauCeti, and existing PaperLib carriers (`Matrix.linearVariationOfConstants`, `Matrix.IsDissipative`, `Matrix.poissonTridiag`, `Matrix.dstOneMatrix`, `Matrix.gramMass`, `Matrix.galerkinStiffness`, `W1p0`, `HilbertBasis`, and `Laplacian.laplacian`). Empirical floating-point simulation tables (Tables 1–6 and Figures 2–3 in Section 5) are outside the scope of symbolic theorem proving; the exact analytical test problem (`\eqref{eqn:TestProblem}`) and its closed-form solution (`\eqref{A9SOLREP}`, `\eqref{A10SOLREP}`) are formalized in full.

## Module Structure

| Paper Section | Lean Module | Key Formalized Contents |
|:--- |:--- |:--- |
| Section 1 (`\eqref{DiscRes1}`–`\eqref{controlbound}`, `Theorem \ref{thm:Discrete}`) | [`TriggianiSteering.lean`](Papers/arxiv_2209_08486/TriggianiSteering.lean) | Scalar weight $f_T(t) = t^k(T-t)^k / C_{T,k}$, block Kalman matrix $[B, AB, \dots, A^k B]$, constructive steering control $u_N^*(t) = \sum_{j=0}^k \mu_j^{(j)}(t)$, exact null steering $Y_N(T) = 0$, multi-scale $L^2(0,T)$ bound, bounded-horizon $T^{-(k+1/2)}$ theorem, and large-$T$ sharpness witness. |
| Sections 2–4 & 7 (`\eqref{FEMSDG}`, `\eqref{FDMSDG}`, `\eqref{FDMIKMP}`, `\eqref{1}`, `\eqref{5}`, `\eqref{ANboundFD}`, `\eqref{A3SOLREP}`–`\eqref{A7SOLREP}`) | [`DampedPlateMatrix.lean`](Papers/arxiv_2209_08486/DampedPlateMatrix.lean) | $2 \times 2$ modal plate matrix, uniform Lyapunov exponential decay and analyticity, exact overdamped diagonalization ($\rho > 2$), block Kalman invertibility and norm bound, dissipativity, maximality, contraction for $t \ge 0$, energy and IBP identities, and backward-Euler Schur complements. |
| Section 3 (`\eqref{FDF}`, `\eqref{MBN}`, lines 416–486 & 647–674) | [`FdmLaplacian.lean`](Papers/arxiv_2209_08486/FdmLaplacian.lean) | 2D uniform finite-difference Dirichlet Laplacian $D_N$ on $(0, a)^2$, Kronecker-sum and 5-point central-difference formulas, 2D DST-I orthogonal diagonalization, uniform lower bound $\lambda_{1,1} \ge 8/a^2$, limit $2\pi^2/a^2$, and uniform bound $\|D_N^{-1}\| \le a^2/8$. |
| Section 3 (`\eqref{FDMMainNC}`, `\eqref{FDMNC}`, `Theorem \ref{thm:FDM}`) | [`FdmSemidiscrete.lean`](Papers/arxiv_2209_08486/FdmSemidiscrete.lean) | Semidiscrete FDM ODE and stencil equivalence, verification of `(A1)`–`(A3)`, explicit steering control, and uniform $T^{-3/2}$ null-controllability bound. |
| Section 4.2 (`\eqref{FDMMainNCTD}`–`\eqref{FDMVFTDALG}`, Algorithm 2) | [`FdmAlgorithm.lean`](Papers/arxiv_2209_08486/FdmAlgorithm.lean) | Fully-discrete backward-Euler FDM linear system, unconditional unique solvability, Algorithm 2 recurrences, and concrete $(0, \pi)^2$ witness. |
| Section 2 (`\eqref{FEMM}`–`\eqref{FEMVF}`, `Theorem \ref{thm:FEM}`) | [`FemSemidiscrete.lean`](Papers/arxiv_2209_08486/FemSemidiscrete.lean) | Conforming $H_0^1(\Omega)$ FEM mass and stiffness matrices, Poincaré positivity, whitened SPD generator conjugation, ODE/variational equivalence, and uniform $T^{-3/2}$ null-controllability bound. |
| Sections 2 & 4.1 (`\eqref{FEMVFTD}`–`\eqref{FEMVFTDALG}`, Algorithm 1) | [`FemAlgorithm.lean`](Papers/arxiv_2209_08486/FemAlgorithm.lean) | Classical mesh regularity assumptions, uniform triangulation witness, backward-Euler variational step, and Algorithm 1 recurrences. |
| Sections 1 & 7 (`\eqref{MainNC}`–`\eqref{2ndODE}`, `\eqref{Homo}`–`\eqref{A8SOLREP}`) | [`PlateSemigroup.lean`](Papers/arxiv_2209_08486/PlateSemigroup.lean) | Infinite-dimensional plate semigroup on `WithLp 2 (H × H)`, strong continuity, uniform exponential decay, spectral domain $D(A)$, and first-order/second-order ODE equivalence. |
| Section 1 (`\textbf{NC}`, `\eqref{minnorm}`, `Theorem \ref{thm:Blowuprate}`) | [`PlateNullControl.lean`](Papers/arxiv_2209_08486/PlateNullControl.lean) | Inhomogeneous mild solution, null controllability **(NC)**, minimal energy function $\mathcal{E}_{\min}(T)$, constructive Triggiani null controller, and optimal $O(T^{-3/2})$ blow-up rate. |
| Sections 5 & 7 (`\eqref{eqn:TestProblem}`, `\eqref{A2ndODE}`–`\eqref{A10SOLREP}`) | [`ExactTestProblem.lean`](Papers/arxiv_2209_08486/ExactTestProblem.lean) | Exact Dirichlet eigenpairs on $(0, \pi)^2$, repaired overdamped modal solution (`repairedA9V`, `repairedA9W`), printed formulas (`paperA9V`, `paperA9W`, `paperA10V`, `paperA10W`), and Section 5 test problem. |
| Sections 1, 3, 5, 7 | [`Errata.lean`](Papers/arxiv_2209_08486/Errata.lean) | Compiling Lean 4 counterexamples for the mathematical discrepancies recorded in `## Formalization Notes`. |
