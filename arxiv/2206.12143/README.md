# Subdomain Solution Decomposition Method for Nonstationary Problems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source file: `ddm.tex` (Petr N. Vabishchevich, *Subdomain solution decomposition method for nonstationary problems*, `arXiv:2206.12143v1`).

---

### 1. Strict Positivity `(3.9)` of $\bm A = S^* A S$ on Overlapping Subdomain Covers

1. **Source location and verbatim quote (`ddm.tex`, Section 3, lines 401–404)**:
   > Under the conditions of (2.7), this gives
   > $$\bm A = \bm A^* > 0.$$
   > (Eq. `(3.9)`)

2. **Mathematical analysis**:
   - In Section 3 (`lines 486–501`), the paper explicitly considers **overlapping** subdomain covers (e.g., Figure 2) with weighted restriction operators $(R_\alpha v)(\bm x) = m(\bm x)^{-1/2} v(\bm x)$ and direct-sum space $\bm H = H_1 \oplus \dots \oplus H_p$.
   - Whenever two subdomains share at least one grid node, $\dim \bm H > \dim H$, so the synthesis operator $S \bm v = \sum_{\alpha=1}^p R_\alpha^* v_\alpha$ has a nontrivial kernel. Every nonzero $\bm v \in \ker S$ satisfies $\langle \bm A \bm v, \bm v \rangle_{\bm H} = \langle A (S \bm v), S \bm v \rangle_H = 0$ and $\bm A \bm v = 0$, even when $A = A^* \ge \delta I$ ($\delta > 0$) as in `(2.7)`.
   - Thus $\bm A = \bm A^* > 0$ holds unconditionally for **non-overlapping** covers (`IsNonOverlappingCover`), whereas for **overlapping** covers only self-adjoint positive semidefiniteness $\bm A = \bm A^* \ge 0$ holds (`nonneg_liftedBlockOp`). Fortunately, all stability theorems in Section 4 (Theorems 2–6) depend solely on $\bm A = \bm A^* \ge 0$ and therefore hold verbatim for both overlapping and non-overlapping decompositions.

3. **Compiling Lean counterexamples (`Papers/arxiv_2206_12143/SubdomainDecomposition.lean`, `RedBlackDecomposition.lean`)**:
   - `Papers.arxiv_2206_12143.exists_overlappingCover_ker_liftedBlockOp_nontrivial`: on a $2 \times 2$ uniform grid on $(0, 1)^2$ with $k = c = 1$ (so $A = A^* \ge I$) and two overlapping subdomains covering $\omega$, constructs $\bm v \ne 0$ with $S \bm v = 0$, $\bm A \bm v = 0$, and $\langle \bm v, \bm A \bm v \rangle = 0$.
   - `Papers.arxiv_2206_12143.testProblem_overlapping_figTwo_stable`: proves the same kernel obstruction on the four-subdomain overlapping cover `figTwoOverlappingCover` (Figure 2, $p = 4$) while proving stability of Theorems 3 and 6.
   - `Papers.arxiv_2206_12143.coercive_liftedBlockOp_of_nonOverlapping` and `strictPos_liftedBlockOp_gridEllipticOp_of_nonOverlapping`: recover `(3.9)` and uniform coercivity $\bm A \ge c_1 \bm I$ under `IsNonOverlappingCover`.

---

### 2. Missing Interior Smoothness Term $\|A w\|$ in the $O(h^{-3/2})$ Interface Estimate

1. **Source location and verbatim quote (`ddm.tex`, Section 4, lines 673–679 and 950–955)**:
   > For our model problem (2.1), (2.2), when decomposing without overlapping subdomains, we obtain
   > $$\sum_{\alpha=1}^p \Big\| A R_\alpha R_\alpha^* \frac{d v}{d t}(t^{n+1}) \Big\| \le p M \max_{\bm x \in \omega} \Big| \frac{d v}{d t}(t^{n+1}) \Big|, \quad M = \mathcal{O}(h^{-3/2}), \quad h^2 = h_1^2 + h_2^2.$$
   (An analogous inequality appears on lines 950–955 for $\frac{d^2 v}{dt^2}(t^n)$.)

2. **Mathematical analysis**:
   - Let $P_\alpha = R_\alpha^* R_\alpha$ be the subdomain indicator projection onto $\omega_\alpha$ in the non-overlapping case (also correcting the operator-order notation $R_\alpha R_\alpha^*$ vs. $R_\alpha^* R_\alpha$; see Section 3 below). Decomposing $A(P_\alpha w) = P_\alpha(A w) + [A, P_\alpha] w$, the commutator $[A, P_\alpha] w$ vanishes away from the subdomain interface zone and has $L^2(\omega)$ norm $O(h^{-3/2}) \|w\|_\infty$, whereas $\|P_\alpha(A w)\| \le \|A w\|$.
   - Without an additional smoothness hypothesis controlling $\|A w\|$ (for instance, for a general grid function $w$ such as the discrete checkerboard $w_{ij} = (-1)^{i+j}$ even with $p = 1$, where $P_0 = I$ and the interface zone is empty), $\|A (P_0 w)\| = \|A w\|$ grows as $4 h_0^{-2} \|w\|_\infty$ rather than $O(h^{-3/2}) \|w\|_\infty$.

3. **Compiling Lean counterexample and universal amended bound (`Papers/arxiv_2206_12143/SubdomainDecomposition.lean`, `TwoLevelSplitting.lean`, `ThreeLevelSplitting.lean`)**:
   - `Papers.arxiv_2206_12143.exists_checkerboard_norm_A_proj_lower_bound`: for any $N \ge 2$ on $(0, 1)^2$ ($h_0 = 1/N$, $k = c = 1$, $p = 1$, $\omega_0 = \omega$), constructs $w(i, j) = (-1)^{i+j}$ with $|w(\bm x)| = 1$ everywhere and $\|A (P_0 w)\| \ge 4 h_0^{-2}$.
   - `Papers.arxiv_2206_12143.norm_gridEllipticOp_proj_le`, `diagTwoLevel_residual_nonOverlapping_bound`, and `norm_threeLevel_truncation_residual_rpow_le`: retain the exact interior contribution $\|A w\|$ alongside the $O(h^{-3/2}) \|w\|_\infty$ interface jump term.

---

### 3. Minor Typographical Slips Noted in `ddm.tex`

The following localized typographical slips in `ddm.tex` are formalized in their mathematically consistent forms:

1. **Directional operator $A^{(1)}$ formulas (`ddm.tex` lines 199–200, 210, 218)**: The second coordinate of $k$ and $v$ is printed as $h_2$ instead of $x_2$, and lines 210 and 218 write $y$ on the right-hand side instead of $v$. `gridDirOpXFun` uses $x_2$ (`faceMidX`) and $v$.
2. **Self-adjointness of $A^{(1)}$ (`ddm.tex` line 227)**: Printed as $A^{(1)} = (A^{(2)})^* \ge \tfrac{1}{2} c_1 I$; formalized as $A^{(1)} = (A^{(1)})^*$ (`isSelfAdjoint_gridDirOpX`).
3. **Time-step index in `(2.9)` and `(4.5)` right-hand sides (`ddm.tex` lines 309, 549)**: $\psi^n$ and $\bm \psi^n$ print $y^{n+1}$ / $\bm y^{n+1}$ on the right-hand side instead of $y^n$ / $\bm y^n$; formalized with `y n` (`twoLevelStepRhs`, `vectorTwoLevel_step_eq_iff`).
4. **Vector Cauchy initial condition and inner-product index (`ddm.tex` lines 367, 378)**: Line 367 writes $\bm v(t) = \bm v^0$ for $\bm v(0) = \bm v^0$; line 378 writes $\sum_{1=1}^p$ for $\sum_{\alpha=1}^p$.
5. **Coupled componentwise sum (`ddm.tex` line 554)**: Prints $\sum_{\beta=1}^p R_\alpha A R_\alpha^* y_\alpha^{n+1}$ instead of $\sum_{\beta=1}^p R_\alpha A R_\beta^* y_\beta^{n+1}$; formalized with $\beta$-summation (`vectorTwoLevel_step_iff_componentwise`).
6. **Subdomain projection operator order (`ddm.tex` lines 667, 671, 675, 758, 762, 944, 948, 952)**: Prints $A R_\alpha R_\alpha^*$ where the projection on $H$ is $P_\alpha = R_\alpha^* R_\alpha$; formalized with `(R α).adjoint (R α u)`.
7. **Second Peaceman–Rachford half-step (`ddm.tex` line 713)**: Prints $\bm A_2 \bm w^{n+1/2}$ instead of $\bm A_2 \bm w^{n+1}$ in the implicit second half-step matching the factorized form `(4.14)`; formalized with `w₁` (`IsAltTriHalfStepSystem`, `altTriGrid_iff_peacemanRachford`).
8. **Theorem 6, Eq. `(4.24)`, and line 944 (`ddm.tex` lines 868–869, 914, 944)**: Theorem 6 (Eq. `(4.22)`) prints $\bm y$ instead of $\bm w$; Eq. `(4.24)` lists $n = 0, \dots, N-1$ instead of $n = 1, \dots, N-1$; line 944 writes $\frac{dv}{dt}(t^{n+1})$ instead of $\frac{d^2 v}{dt^2}(t^n)$.
9. **Section 5 equation cross-references (`ddm.tex` lines 981, 1077–1078)**: Section 5 cites Eqs. `(4.15), (4.16)` in place of `(4.16), (4.17)` (for the standard three-level scheme) and in place of `(4.20), (4.21)` (for the three-level decomposition scheme), whereas Eq. `(4.15)` is the stability estimate of Theorem 4; it also cites `(5.2)–(5.4)` where `(5.3), (5.4)` are the three-level scheme equations.

## Source & Attribution

- **Title**: *Subdomain solution decomposition method for nonstationary problems*
- **Author(s)**: Petr N. Vabishchevich
- **Copyright**: Copyright © 2022 Petr N. Vabishchevich (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.12143 (`arXiv:2206.12143v1`); DOI: https://doi.org/10.1016/j.jcp.2022.111679; Elsevier Mathematics Journals
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized target**: All mathematical definitions, constructions, Theorems 1–6, a priori energy estimates, Peaceman–Rachford factorized half-step equivalence, inhomogeneous time-truncation error systems and asymptotic interface bounds, Figure 1–2–6 grid decompositions, and the Section 5 test-problem stability witnesses in `ddm.tex` (`arXiv:2206.12143v1`).
- **Note on numerical experiments**: The floating-point PDE solver outputs plotted in Figures 3–5 and 7–10 of Section 5 are not simulated in Lean; instead, `RedBlackDecomposition.lean` formalizes the exact Section 5 model problem (`testK`, `testC`, `testF`, `64 × 64` red-black cover and `4 × 4` Figure 2 overlapping cover) and verifies solvability, nontriviality, decoupling, and stability bounds directly on those concrete instances.

## Architecture

### Reusable Library Modules (`PaperLib/NumericalAnalysis/SolutionSplitting/`)

- `PaperLib/NumericalAnalysis/SolutionSplitting/OperatorSchemes.lean`: Continuous Cauchy energy estimates and Samarskii canonical/weighted two- and three-level operator-difference stability, unique solvability, and sharpness witnesses (`σ < 1/2`, `σ < 1/4`) on real inner product / Hilbert spaces.
- `PaperLib/NumericalAnalysis/SolutionSplitting/FrameSplitting.lean`: Finite tight-frame restriction families on `PiLp 2 Hα`, synthesis operator $S$, lifted operator $\bm A = S^* A S$, diagonal block operator $\bm A_0$, positivity/coercivity characterizations, sharp diagonal inequality $\bm A_0 \ge \tfrac{1}{p}\bm A$, and conjugate triangular splitting $\bm A = \bm A_1 + \bm A_2$.
- `PaperLib/NumericalAnalysis/SolutionSplitting/SplitSchemes.lean`: Two- and three-level error comparison equations, two-level diagonal explicit-implicit scheme, alternating-triangular Peaceman–Rachford scheme, three-level diagonal explicit-implicit scheme, and sharp threshold witnesses (`σ < p/2`, `σ < p/4`).

### Paper Modules (`Papers/arxiv_2206_12143/`, `namespace Papers.arxiv_2206_12143`)

- `Papers/arxiv_2206_12143.lean`: Top-level export module.
- `Papers/arxiv_2206_12143/GridSpace.lean`: Rectangular domain $\Omega = (0, l_1) \times (0, l_2)$, continuous parabolic Neumann IBVP `(2.1)–(2.3)`, cell-centered uniform grid $\omega$, weighted Hilbert space `GridH` (`SimpleGraph.WeightedL2`), maximum-norm bridges, and energy norms.
- `Papers/arxiv_2206_12143/GridOperator.lean`: Directional difference operators $A^{(1)}, A^{(2)}$, total elliptic operator $A = A^{(1)} + A^{(2)}$ `(2.6)–(2.7)`, summation-by-parts coercivity, `Matrix.neumannLaplacian1D` bridge, continuous estimate `(2.8)`, and Theorem 1 (`(2.9)–(2.12)`).
- `Papers/arxiv_2206_12143/SubdomainDecomposition.lean`: Subdomain covers, multiplicity $m(x)$, weighted restriction/extension frames `(3.1)–(3.2)`, vector Cauchy problem `(3.3)–(3.10)`, strict positivity analysis (with overlapping counterexample), Figure 2 overlapping cover, five-point stencil locality around $\gamma_\alpha$, and $O(h^{-3/2}) / O(h^{-7/2})$ interface bounds.
- `Papers/arxiv_2206_12143/TwoLevelSplitting.lean`: Theorems 2, 3, and 4, Peaceman–Rachford equivalence, two-level error schemes `(4.11)–(4.12)`, and truncation bounds.
- `Papers/arxiv_2206_12143/ThreeLevelSplitting.lean`: Theorems 5 and 6, Crank–Nicolson initialization, and three-level error comparison `(4.24)–(4.25)` with $O(\tau^2 h^{-3/2})$ interface bound.
- `Papers/arxiv_2206_12143/RedBlackDecomposition.lean`: Figure 6 two-color red-black four-quadrant decomposition, exact diagonal block decoupling, perimeter bound, and Section 5 model problem stability witnesses.
- `## Formalization Notes`: Formal statement discrepancies and compiling counterexamples.

## Source Correspondence Table

| Source label / equation | Formalized declarations | File |
|:--- |:--- |:--- |
| `(2.1)–(2.3)` | `rectDomain`, `IsContinuousParabolicNeumann`, `exists_spatiallyNonconstant_isContinuousParabolicNeumann` | `GridSpace.lean` |
| `§2` grid & Hilbert space `H` | `gridStep`, `gridNode`, `GridH`, `gridFunOf`, `gridH_inner_eq_sum`, `gridMaxNorm`, `energyNormSq` | `GridSpace.lean` |
| `(2.4)–(2.7)` | `gridDirOpX`, `gridDirOpY`, `gridEllipticOp`, `inner_gridDirOpX`, `coercive_gridEllipticOp`, `IsSemidiscreteCauchySolution` | `GridOperator.lean` |
| `(2.8)` | `semidiscrete_energy_bound`, `gridEllipticOp_semidiscrete_energy_bound` | `GridOperator.lean` |
| Theorem 1 (`(2.9)–(2.12)`) | `IsGridTwoLevelScheme`, `gridTwoLevel_canonical_iff`, `thm_one_twoLevel_stability`, `existsUnique_gridTwoLevelScheme` | `GridOperator.lean` |
| `(3.1)–(3.2)`, Fig. 1–2 | `IsGridCover`, `IsNonOverlappingCover`, `nodeMultiplicity`, `SubdomainH`, `subdomainRestrict`, `isTightFrame_subdomainRestrict`, `subdomain_solution_representation`, `figTwoOverlappingCover` | `SubdomainDecomposition.lean` |
| `(3.3)–(3.10)` | `IsVectorSemidiscreteSolution`, `vector_semidiscrete_energy_bound`, `coercive_liftedBlockOp_of_nonOverlapping`, `exists_overlappingCover_ker_liftedBlockOp_nontrivial` | `SubdomainDecomposition.lean` |
| Theorem 2 (`(4.1)–(4.5)`) | `IsVectorTwoLevelScheme`, `vectorTwoLevel_canonical_iff`, `thm_two_vectorTwoLevel_stability`, `vectorTwoLevel_step_eq_iff`, `existsUnique_vectorTwoLevelScheme` | `TwoLevelSplitting.lean` |
| Theorem 3 (`(4.6)–(4.12)`) | `IsDiagTwoLevelScheme`, `grid_diagBlockOp_ge_inv_p_liftedBlockOp`, `thm_three_diagTwoLevel_stability`, `diagTwoLevel_error_scheme`, `diagTwoLevel_residual_nonOverlapping_bound` | `TwoLevelSplitting.lean` |
| Theorem 4 (`(4.13)–(4.15)`) | `grid_triangular_splitting`, `IsAltTriGridScheme`, `altTriGrid_iff_peacemanRachford`, `thm_four_altTri_stability`, `altTri_error_scheme`, `altTri_residual_nonOverlapping_bound` | `TwoLevelSplitting.lean` |
| Theorem 5 (`(4.16)–(4.19)`) | `IsVectorThreeLevelScheme`, `IsThreeLevelCNInit`, `vectorThreeLevel_canonical_iff`, `thm_five_vectorThreeLevel_stability`, `thm_five_quarter_scalar_midpoint_bound` | `ThreeLevelSplitting.lean` |
| Theorem 6 (`(4.20)–(4.25)`) | `IsDiagThreeLevelScheme`, `threeLevelDiagReg`, `diagThreeLevel_canonical_iff`, `thm_six_diagThreeLevel_stability`, `diagThreeLevel_error_scheme`, `norm_threeLevel_truncation_residual_rpow_le` | `ThreeLevelSplitting.lean` |
| `§5` Fig. 6 & test problem | `redBlackCover`, `redBlack_step_system_iff_four_quadrants`, `testProblem_twoLevel_redBlack_stable`, `testProblem_threeLevel_redBlack_stable`, `testProblem_altTri_redBlack_stable`, `testProblem_overlapping_figTwo_stable` | `RedBlackDecomposition.lean` |
