# Stable Discrete Minimization of Conformal Energy for Disk Conformal Parameterization (`arXiv:2210.09125v1`)

This directory contains a Lean 4 formalization of the mathematical theory, variational optimization models, Karush–Kuhn–Tucker optimality conditions, boundary and triangle unfolding mechanisms, and complex-analytic Beltrami comparison analysis from Zhong-Heng Tan and Zhenyue Zhang, *Stable Discrete Minimization of Conformal Energy for Disk Conformal Parameterization* (`arXiv:2210.09125v1`, `SMDCE_R.tex`).

## Formalization Notes

All references below refer to the compiled source `SMDCE_R.tex` (`arXiv:2210.09125v1`).

1. **Unbound argument in the upper bound of the area-penalty comparison chain (`SMDCE_R.tex`, `arXiv:2210.09125v1`, Section 2.1, line 160).**
   * *Compiled statement*: The second inequality in the unnumbered display on lines 154–161 writes
     $$\min_{f_i \in \mathcal{M}^*} \Big\{\frac{1}{2}\langle Lf, f\rangle - A(f) + \mu\varepsilon_A(f)\Big\} \le \frac{1}{2}\langle LF^*, F^*\rangle - A(f^*) + \mu\varepsilon_A(f),$$
     where $F^* = \{f_i^* = f^*(v_i)\}$ is the optimal solution of the true-area penalized problem and $f$ in the final term $\mu\varepsilon_A(f)$ is left unbound (whereas evaluating the estimated-area objective at $F^*$ requires $\varepsilon_A(F^*)$).
   * *Counterexample & sharp statement*: Choosing any feasible $f$ with $\varepsilon_A(f) < \varepsilon_A(F^*)$ can make the displayed right-hand side strictly smaller than the left-hand side. On the 5-vertex wheel triangulation `wheel4Laplacian` at $\mu = 2$ (`Papers.arxiv_2210_09125.sdmceEstAreaObj_unbound_arg_counterexample` in `Papers/arxiv_2210_09125/EnergySchur.lean`), taking the collapsed unit-circle map $F^*$ ($A(F^*) = 0$) and the regular inscribed square $f$ ($A(f) = 2$) yields $\frac{1}{2}\langle LF^*, F^*\rangle - A(F^*) + 2\varepsilon_A(f) = (\pi - 2)^2 < \pi^2 = \frac{1}{2}\langle LF^*, F^*\rangle - A(F^*) + 2\varepsilon_A(F^*)$. Replacing $\mu\varepsilon_A(f)$ by $\mu\varepsilon_A(F^*)$ makes the bound unconditionally true whenever $A(F) \le \mathcal{A}^*$ on the feasible set $S$, as proved in `Papers.arxiv_2210_09125.sdmceObj_minimizer_chain` and `Papers.arxiv_2210_09125.sInf_sdmceEstAreaObj_le_of_mem` (`Papers/arxiv_2210_09125/EnergySchur.lean`).

2. **Missing factor of $1/2$ in the boundary sector area identity (`SMDCE_R.tex`, `arXiv:2210.09125v1`, Section 4.1, line 624).**
   * *Compiled statement*: Lines 621–625 state
     $$\frac{1}{2}\sin(t_i - t_{i-1}) = \frac{1}{2}(\sin t_i \cos t_{i-1} - \cos t_i \sin t_{i-1}) = f_{j_i}\Theta f_{j_{i-1}}^\top,$$
     with $\Theta = \bigl[\begin{smallmatrix} 0 & -1 \\ 1 & 0 \end{smallmatrix}\bigr]$ (line 253) and $f_{j_i} = (\cos t_i, \sin t_i)$ (line 620).
   * *Counterexample & sharp statement*: Direct multiplication gives $f_{j_i}\Theta f_{j_{i-1}}^\top = (x_i, y_i)\bigl[\begin{smallmatrix} 0 & -1 \\ 1 & 0 \end{smallmatrix}\bigr](x_{i-1}, y_{i-1})^\top = y_i x_{i-1} - x_i y_{i-1} = \sin(t_i - t_{i-1})$, omitting the factor $\frac{1}{2}$ on the right-hand side. The concrete unit-circle counterexample `Papers.arxiv_2210_09125.boundarySectorDot_ne_half_sin_counterexample` (`Papers/arxiv_2210_09125/BoundaryPenalty.lean`) exhibits `angleMatrix (regularAngles 4)` at $i = 1$, where $\frac{1}{2}\sin(t_1 - t_0) = \frac{1}{2} \ne 1 = f_{j_1}\Theta f_{j_0}^\top$. Because $\frac{1}{2} > 0$, the sign characterization $f_{j_i}\Theta f_{j_{i-1}}^\top < 0$ and the matrix penalty identity on lines 628–630 hold verbatim, while the exact sector-area equality is $\frac{1}{2}\sin(t_i - t_{i-1}) = \frac{1}{2} f_{j_i}\Theta f_{j_{i-1}}^\top$ (`Papers.arxiv_2210_09125.half_sin_eq_half_boundarySectorDot_angleMatrix`).

3. **Sign of the algebraic area in boundary folding cases (1) and (2) (`SMDCE_R.tex`, `arXiv:2210.09125v1`, Section 4, lines 594–595).**
   * *Compiled statement*: Items (1) and (2) of the three-case classification of boundary triangle folding on lines 594–595 state:
     - *(1)* A boundary triangle folds over its boundary edge, and the boundary vertices are not folded; "Hence, the algebra area is positive."
     - *(2)* A boundary triangle does not fold over its boundary edge, but the boundary vertices are folded; "In this case, the algebra area is also positive."
   * *Counterexamples & sharp statement*: Using the paper's definition $\det([f_{ji}, f_{kj}])$ (line 592), each orientation reversal flips the sign of the determinant once, so both case (1) and case (2) have strictly **negative** algebraic area (whereas only case (3), where both the triangle and the boundary edge reverse orientation, has positive algebraic area, matching lines 598 and 643). General sign theorems (`Papers.arxiv_2210_09125.triangleAlgArea_neg_of_boundaryFoldCase1`, `Papers.arxiv_2210_09125.triangleAlgArea_neg_of_boundaryFoldCase2`) and concrete unit-circle counterexamples (`Papers.arxiv_2210_09125.boundaryFoldCase1_counterexample`, `Papers.arxiv_2210_09125.boundaryFoldCase2_counterexample`) are proved in `Papers/arxiv_2210_09125/Unfolding.lean`, alongside `Papers.arxiv_2210_09125.triangleAlgArea_pos_of_boundaryFoldCase3` and `Papers.arxiv_2210_09125.boundaryFoldCase3_witness`.

## Source & Attribution

* **Title**: *Stable Discrete Minimization of Conformal Energy for Disk Conformal Parameterization*
* **Authors**: Zhong-Heng Tan and Zhenyue Zhang
* **Source**: [https://arxiv.org/abs/2210.09125](https://arxiv.org/abs/2210.09125) (`arXiv:2210.09125v1`, submitted 2022-10-17)
* **Copyright**: Copyright © 2022 Zhong-Heng Tan and Zhenyue Zhang, retained under the source license.
* **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
* **Disclaimer of Warranties**: The source work and this adaptation are provided as-is without warranties of any kind (see Section 5 of `CC BY 4.0`, [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
* **Modifications / Adaptation Notice**: These Lean 4 modules together with `README.md` are an AI-generated formalization adapted from the source preprint `arXiv:2210.09125v1`, translating the mathematical definitions, equations, optimality conditions, unfolding updates, and comparison results into Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

* **Mathematical scope**: All compiled mathematical models, matrix/variational identities, Schur-complement reductions, discrete maximum principle, global existence and KKT necessity theorems, boundary-folding regularization, triangle-unfolding linear systems, multi-covering diagnostics, adaptive parameter schedule invariants, and quasiconformal Beltrami/Cayley comparison theorems in `arXiv:2210.09125v1` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Empirical runtime benchmarks and numerical tables on the 28 surface mesh datasets (Tables 1–4 and Figures 1–5) lie outside the deductive theorem inventory.
* **Entrypoint**: [Papers/arxiv_2210_09125.lean](Papers/arxiv_2210_09125/) (`Papers.arxiv_2210_09125`).
* **Source notes**: Three minor statement discrepancies in the compiled preprint (an unbound argument on line 160, a missing factor of $1/2$ on line 624, and reversed orientation signs in cases (1)–(2) on lines 594–595) are documented with Lean counterexamples and sharp statements in `## Formalization Notes`.

## Module Overview

| Module | Paper Sections & Equations | Key Formalized Results |
|:--- |:--- |:--- |
| [Basic.lean](Papers/arxiv_2210_09125/Basic.lean) | Sec. 3.1, Sec. 4.1 (`D₁`, `D₂`, `Θ`) | Frobenius/rowwise inner products `frobInner`, `rdot`, `IsUnitBoundary`, `angleMatrix`, symplectic `thetaMat`, shift/difference matrices `cyclicShiftMat`/`diffMat2`, four `diskArea` formulas, bridge to `Polygon.signedArea`, and `diskArea_angleMatrix_lt_pi` |
| [EnergySchur.lean](Papers/arxiv_2210_09125/EnergySchur.lean) | Sec. 2, Sec. 2.1, Sec. 3, Sec. 3.1 | `dirichletEnergy`, `discreteConformalEnergy`, `ccemConformalEnergy` degeneration, `sdmceObj` vs `sdmceEstAreaObj` comparison chain, large-`μ` collapse avoidance, `harmonicExt`, `schurMat` completing-the-square & variational optimality, discrete maximum principle, compactness/global existence, and 5-vertex wheel witness |
| [OptimalityKKT.lean](Papers/arxiv_2210_09125/OptimalityKKT.lean) | Sec. 3.1 (–) | `IsReducedKKTPoint` and `IsFullKKTPoint`, Schur KKT equivalence, closed-form multiplier recovery, strict Fréchet derivatives, unconditional LICQ bridged to `Optimization.NonlinearProgram`, KKT necessity & existence of KKT global minimizers, and 5-vertex wheel KKT witness |
| [BoundaryPenalty.lean](Papers/arxiv_2210_09125/BoundaryPenalty.lean) | Sec. 2.2 (Algorithm 1 ), Sec. 3.2, Sec. 4.1, Algorithm 2 | `boundarySectorDot` & exact `rdot (D₁ F Θ) F = -boundarySectorDot F` identity, `boundaryFoldPenalty` & `regularizedSdmceObj`, minimizer existence & folding elimination threshold, `adaptiveAlphaStep`/`adaptiveAlphaIter`, multi-covering limit ($k\pi$) & double-cover `-π` diagnostic, and quadratic `μ`/bisection schedules |
| [Unfolding.lean](Papers/arxiv_2210_09125/Unfolding.lean) | Sec. 3.2, Sec. 4, Sec. 4.2, Sec. 4.3 (`\label{update F_{ijk}}`), Sec. 5 | `triangleAlgArea`, `IsTriangleFolded`, exact boundary folding sign theorems (three cases) & unit-circle counterexamples, convex-weight minimization existence & strict boundary unfolding, `3 × 3` M-matrix `interiorUnfoldMat` inverse nonnegativity, convex-hull/disk preservation & unique recovery, and angle/nearest-neighbor metrics |
| [BeltramiComparison.lean](Papers/arxiv_2210_09125/BeltramiComparison.lean) | Sec. 5.4 | Coupled Beltrami composition holomorphicity & converse equality, Cayley boundary linearization `cayleyTransform` & Beltrami modulus invariance, disk reflection `diskReflection` intertwining complex conjugation, and strictly quasiconformal non-vacuity witnesses via `Complex.affineBeltramiHomeomorph` |
