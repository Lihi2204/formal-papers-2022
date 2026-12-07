# Formalization of Discontinuous Systems with Sliding Modes (`arXiv:2204.11266v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of Alexander Fominyh's paper *"On differential inclusions arising from some discontinuous systems"* (`arXiv:2204.11266v2`, `sl_m.tex`, submitted `2022-04-24`, updated `2023-05-04`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no extra or megatheorem axioms.

## Formalization Notes

The notes below record mathematical statement discrepancies and formalization notes between Alexander Fominyh's LaTeX manuscript (`sl_m.tex`, `arXiv:2204.11266v2`, updated `2023-05-04`) and the Lean 4 formalization in `Papers/arxiv_2204_11266/`.

---

### 1. Ambient Dual Space in Theorem 6.1 (Section 6, eqs. `(10)`, `(13)`, and Section 2, Definition 2.2 / Remark 1)

- **Source location**: `sl_m.tex`, Section 2 Definition 2.2 (eq. `(5)`), Remark 1, and Section 6 Theorem 6.1 (eq. `(6.1)` and the superdifferential characterization of $\overline{\partial}\varphi(x)$).
- **Note**: Theorem 6.1 defines the superdifferential $\overline{\partial}\varphi(x)$ of
  $$
  \varphi(x) = \int_0^T h^2(x(t), \dot{x}(t))\,dt
  $$
  as a subset of the continuous dual $\bigl(C_n[0, T], \|\cdot\|_{L^2_n[0, T]}\bigr)^*$ (identified in Remark 1 with $L^2_n[0, T]$) consisting of functionals of the form
  $$
  w(g) = \int_0^T \bigl(\langle w_1(t), g(t) \rangle + \langle w_2(t), \dot{g}(t) \rangle\bigr)\,dt,
  \quad [w_1(t), w_2(t)] \in \overline{\partial} h^2(x(t), \dot{x}(t)) \text{ a.e.}
  $$
  However, differentiation $g \mapsto \dot{g}$ is unbounded on $(C_n[0, T], \|\cdot\|_{L^2_n[0, T]})$, so whenever a measurable selector satisfies $w_2 \ne 0$ in $L^2_n[0, T]$, the linear functional $g \mapsto \int_0^T (\langle w_1, g\rangle + \langle w_2, \dot g\rangle)\,dt$ cannot extend continuously to the $L^2_n[0, T]$ norm. Consequently, the literal superdifferential set inside `WeakDual ℝ (PiecewiseContOn n T)` can be empty even when all hypotheses of Section 6 hold.
- **Lean Counterexample (`Papers.arxiv_2204_11266.NonsmoothSuperdiff`)**:
  Take $n = 2$, $m = 1$, $T = 1$, $A = \bigl(\begin{smallmatrix} 0 & 2 \\ 0 & 0 \end{smallmatrix}\bigr)$, positive gain $\overline{a}_1 = 1 > 0$, initial point $x_0 = (0, 1)'$, and constant trajectory $x(t) = (0, 1)'$ in $W^{1,2}_2[0, 1]$ (with $\dot{x} \equiv 0$, which has a trivial single-interval constant-sign/zero partition on $[0, 1]$).
  1. `erratum1_counterexample_selector_bounds` shows that every bounded measurable selector $(w_1, w_2)$ with $(w_1(t), w_2(t)) \in \overline{\partial}(h^2)(x(t), 0)$ a.e. must satisfy $w_2(t) = (-2, 0)'$ and $\|w_1(t)\| \le \sqrt{8}$ a.e. on $[0, 1]$.
  2. `erratum1_counterexample_test_bound` tests smooth perturbations $g_k(t) = ((1 - t)^k, 0)'$ ($k \ge 1$), verifying $\|g_k\|_{L^2_2[0, 1]} = (2k + 1)^{-1/2}$ while
     $$
     \left|\int_0^1 \bigl(\langle w_1(t), g_k(t) \rangle + \langle w_2(t), \dot{g}_k(t) \rangle\bigr)\,dt\right| \ge 2 - \frac{2}{k + 1}.
     $$
  3. `erratum1_literal_L2_superdiff_empty` proves `literalL2SuperdiffPhi ... = ∅` in `WeakDual ℝ (PiecewiseContOn 2 1)`.
  4. `erratum1_literal_eq10_false` proves directly in $x$-space (`SobolevH1On 2 1`) that no $L^2$-bounded linear functional `w : SobolevH1On 2 1 →ₗ[ℝ] ℝ` can satisfy the Theorem 6.1 representation on $C^1[0, 1]$ test curves, that `HasL2SuperdiffAt` fails for `literalL2SuperdiffPhi` on every functional `φL2 : PiecewiseContOn 2 1 → ℝ`, and that along the constant perturbation $g_0(t) = (1, 0)'$ ($\dot{g}_0 = 0$) the right-hand directional derivative of `phiSec5Sobolev` (`eq. (6.1)`) is $-2 \ne 0 = \inf \emptyset$.
- **Amended Formalization**: `HasSobolevSuperdiffAt` (`Basic.lean`) and `sobolevSuperdiffPhi` / `theorem_3_sobolev` / `theorem_3_sobolev_piecewiseC1` (`NonsmoothSuperdiff.lean`) work in the continuous dual `WeakDual ℝ (SobolevH1On n T)` of $W^{1,2}_n[0, T]$ equipped with the norm $\|g\|_{W^{1,2}}^2 = \int_0^T (\|g(t)\|^2 + \|\dot g(t)\|^2)\,dt$, where $g \mapsto (g, \dot g)$ is an isometry into $L^2$ and `sobolevSuperdiffPhi` is nonempty, convex, and weak\* compact. `theorem_3_sobolev_witness` verifies non-vacuity on the same trajectory $x(t) = (0, 1)'$.

---

### 2. Coordinate Superdifferential Display for $h_i(x, z)$ (Section 6)

- **Source location**: `sl_m.tex`, Section 6 (unnumbered formulas for $\overline{\partial} h_i(x, z)$ and $\overline{\partial}(-\overline{a}_i |x_j| |\psi_i^*|)$).
- **Note**: While `sl_m.tex` (`v2`) already writes $\overline{\partial}(-\overline{a}_i |x_j| |\psi_i^*|)$ cleanly as $\{-\overline{a}_i |\psi_i^*| \mathbf{e}_j\}$ ($x_j > 0$), $\{\overline{a}_i |\psi_i^*| \mathbf{e}_j\}$ ($x_j < 0$), and $\mathrm{co}\{-\overline{a}_i |\psi_i^*| \mathbf{e}_j, \overline{a}_i |\psi_i^*| \mathbf{e}_j\}$ ($x_j = 0$) without any extraneous $x_j$ factor, the final display for $\overline{\partial} h_i(x, z)$ still omits the positivity hypothesis $h_i(x, z) > 0$. Although the preceding 2D analysis restricts to $h_1(x, z) > 0$ when differentiating $h_1$ and treats $h_1(x, z) = 0$ separately for $h_1^2$, the general display states the formula for $\overline{\partial} h_i(x, z)$ unconditionally. Because $h_i = \max\{0, \ell_i\}$, $h_i$ can fail to be superdifferentiable at points where $h_i(x, z) = 0$ (even though $h_i^2$ remains differentiable with gradient $0$).
- **Lean Counterexample (`Papers.arxiv_2204_11266.PlanarAndCoordSuperdiff`)**:
  - `erratum2_zero_locus_not_superdiff` takes $n = 2$, $m = 1$, $A = \bigl(\begin{smallmatrix} 0 & 2 \\ 0 & 0 \end{smallmatrix}\bigr)$, $\overline{a}_1 = 1 > 0$, $x = (0, 0)$, and $z = (0, 0)$, where $h_1(x, z) = 0$. The directional derivatives along $\pm((0, 0), (1, 0))$ are both $+1$, which cannot be realized as $\min_{w \in S} \langle w, \pm d\rangle$ for any set $S$, proving `¬ IsSuperdiffAt (fun p ↦ hCoord ... 0 p.fst p.snd) (x, z)`.
  - (`PlanarAndCoordSuperdiff.lean` also retains `hCoordLiteralTermSet`, `hCoordLiteralSuperdiff`, and `erratum2_literal_formula_false` as a formal refutation of the earlier `v1` variant that included an extraneous $x_j$ factor.)
- **Amended Formalization**: `hCoordTermSet`, `hCoordSuperdiff`, `hasSuperdiffAt_hCoord` (under $h_i(x, z) > 0$, noting $|\psi_i^*| = 1$), `hCoordSqSuperdiff`, and `hasSuperdiffAt_hCoord_sq` (`PlanarAndCoordSuperdiff.lean`).

---

### 3. Formalization Notes and Generalizations

1. **Normalization factor in eq. `(6.1)` vs eq. `(3.13)`**: Section 4 defines $\varphi(z) = \frac{1}{2} \int_0^T h^2(x(t), z(t))\,dt$ (`phiFunctional` in `VariationalReduction.lean`), whereas Section 6 eq. `(6.1)` omits the $\frac{1}{2}$ factor and defines $\varphi(x) = \int_0^T h^2(x(t), \dot{x}(t))\,dt$ (`phiSec5Sobolev` in `NonsmoothSuperdiff.lean`). `phiSec5Sobolev_toSobolevH1On` proves the exact relation `phiSec5Sobolev ... (z.toSobolevH1On x₀) = 2 * phiFunctional ... z` for $T \ge 0$.
2. **Gain-parameter sign relaxation**: Section 3 assumes positive bounds $\underline{a}_i, \overline{a}_i > 0$ (and symmetrizes $[\underline{a}_i, \overline{a}_i]|x|[-1, 1] = [-\overline{a}_i, \overline{a}_i]|x|$). Only $\overline{a}_i$ enters the differential inclusion and subsequent functionals; Theorems 5.1, 5.2, and 6.1 and Problem 1 are proved in Lean under the weaker condition `∀ k, 0 ≤ aBar k`, and Theorems 7.1–7.2 hold for arbitrary `α : Fin m → ℝ`.
3. **Partition assumption in Theorem 6.1**: Theorem 6.1 (Section 6) assumes $[0, T]$ can be partitioned into finitely many subintervals on each of which every coordinate $x_i$ is identically zero or keeps constant sign. `theorem_3_sobolev` proves superdifferentiability on all of $W^{1,2}_n[0, T]$ without any finite-partition assumption (`GENERALIZES`).
4. **Time-interval notation in Example 2 (Section 7)**: Example 2 specifies right-endpoint boundary conditions at $T = 0.2$ ($= 1/5$), whereas the surrounding prose writes $P_3[0, 1]$ and $L^2_3[0, 1]$. Using the actual horizon $T = 1/5$, `example2_initial_value` and `example2_initial_bounds` confirm the paper's reported initial objective value $I^{[1]}(z_{\{0\}}, c_{\{0\}}, b_{\{0\}}) \approx 1591.75905 \in (1591.7, 1591.8)$.
5. **Dimension notation in Theorem 7.2 (Section 7)**: Theorem 7.2 writes the LHS zero tuple as $0_n \times \mathbf{0}_n \times \mathbf{0}_m \times \mathbf{0}_m$, whereas the parameter space for $(C, b)$ is $\mathbb{R}^{m \times n} \times \mathbb{R}^m$. The Lean formalization uses the exact product `SmoothControlSpace n m T = WithLp 2 (PiecewiseContOn n T × EuclideanSpace ℝ (Fin m × Fin n) × EuclideanSpace ℝ (Fin m))`.

## Source & Attribution

- **Title**: *On differential inclusions arising from some discontinuous systems*
- **Author(s)**: Alexander Fominyh
- **Copyright**: Copyright © 2022–2023 Alexander Fominyh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.11266 (`arXiv:2204.11266v2`, `sl_m.tex`, submitted `2022-04-24`, updated `2023-05-04`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Context

All definitions, problems, propositions, and theorems from Sections 1–7 of `sl_m.tex` are formalized inside `namespace Papers.arxiv_2204_11266` using canonical `Mathlib` and `PaperLib` carriers (`EuclideanSpace ℝ (Fin n)`, `WeakDual`, `HasGateauxDerivAt`, `ODE.IsMarchaudMap`, `ODE.IsNonautDiffInclusionSolOn`, `ODE.scalarSgn`):

- **Function Spaces & Superdifferentials (Sections 2 & 6, `Basic.lean`)**:
  - $C_n[0, T]$ (`IsContOnInterval`), $P_n[0, T]$ (`PiecewiseContOn n T`, bounded piecewise continuous vector functions with $L^2[0, T]$ inner product and seminorm), and $W^{1,2}_n[0, T]$ (`SobolevH1On n T`, absolutely continuous $H^1$ trajectories with square-integrable weak derivative).
  - Vector $\ell^1$ norm (`l1Norm`), 1D support functions (`supportFun1D`), finite-dimensional Demyanov–Rubinov superdifferentials (`HasSuperdiffAt`, `IsSuperdiffAt`, `IsUniformlySuperdiffAt`) with sum, nonnegatively scaled square, smooth-gradient (`hasSuperdiffAt_of_hasGradientAt`), and $-\lvert\langle u, \cdot\rangle\rvert$ calculus rules, plus functional superdifferentials `HasL2SuperdiffAt` and `HasSobolevSuperdiffAt`.
- **Variational Reduction of Problem 1 (Sections 3–4, `VariationalReduction.lean`)**:
  - Trajectory reconstruction $x(t) = x_0 + \int_0^t z(\tau)\,d\tau$ (`trajectory`), Filippov sliding-mode differential inclusion $\dot x \in F(x)$ (`filippovField`, `isMarchaudMap_filippovField`), support function `supportFun1D_filippovCoord`, pointwise residuals $\ell_i, h_i, h^2$ (`ellCoord`, `hCoord`, `hNormSq`), Euclidean distance identity `infDist_filippovCoord_eq_hCoord`, functionals $\varphi, \chi, \omega, I$ (`phiFunctional`, `chiFunctional`, `omegaFunctional`, `totalFunctional`), Problem 1 (`IsProblem1Sol`, `IsProblem1Sol.isNonautDiffInclusionSolOn`), global-minimum equivalence (`totalFunctional_eq_zero_iff_isProblem1Sol`, `isGlobalMin_totalFunctional_iff_isProblem1Sol`), and isolated-zeros regularity (`HasIsolatedZerosOn`).
- **Gâteaux Differentiability & Necessary Optimality Conditions (Section 5, `GateauxOptimalityBase.lean`, `GateauxOptimality.lean`, `GateauxOptimalityBenchmark.lean`)**:
  - Unique active sphere maximizer $\psi_i^*(x, z) \in \{\pm 1\}$ (`psiStar`, `existsUnique_ellCoord_eq_hCoord`), Gâteaux gradient `totalGradZ`/`totalGradC`/`totalGradCLM`, **Theorem 5.1** (`theorem_1_gateauxDeriv`), **Theorem 5.2** (`theorem_2_necessary_min`, `theorem_2_necessary_min_pointwise`, `theorem_2_necessary_global_min`), zero-cost stationarity converse (`totalGrad_eq_zero_of_totalFunctional_eq_zero`), **Example 1** initial evaluations (`example1_totalFunctional_init_v2` verifying $I(z_{\{0\}}, c_{\{0\}}) = 1193/32 = 37.28125$ at $c_{\{0\}} = (1.25, -1.25)'$, `example1_totalFunctional_init` verifying $I = 37$ at the commented $(1, -1)'$ point, and non-vanishing gradient `example1_gateauxDeriv_init`), and a 2D sliding-mode non-vacuity witness (`slidingWitness_nonvacuous`).
- **Nonsmooth Superdifferential Calculus & Section 6 Repairs (Section 6, `PlanarAndCoordSuperdiff.lean`, `NonsmoothSuperdiff.lean`)**:
  - 2D planar analysis (`hasSuperdiffAt_h1Planar_of_pos`, `directionalDeriv_h1Planar_of_pos`, `hasSuperdiffAt_h1Planar_sq_of_pos`, `hasSuperdiffAt_h1Planar_sq_of_eq_zero`), general $n$-dimensional superdifferentials (`hCoordSuperdiff`, `hasSuperdiffAt_hCoord`, `hasSuperdiffAt_hCoord_sq`, `hasSuperdiffAt_hNormSq`), measurable minimizing selector (`hNormSqMinElem`, `measurable_hNormSqMinElem`, `norm_hNormSqSuperdiff_le`), and **Theorem 6.1** in `WeakDual ℝ (SobolevH1On n T)` (`theorem_3_sobolev`, `theorem_3_sobolev_piecewiseC1`, `theorem_3_sobolev_witness`).
- **Smooth Sliding-Mode Controls (Section 7, `SmoothSlidingControlsBase.lean`, `SmoothSlidingGradient.lean`, `SmoothSlidingControls.lean`)**:
  - Hyperplane switching surfaces $s(x) = Cx - b$ (`hyperplaneSurface`), smooth feedback controls $u^{[1]}$ (`smoothProfile1`, `control1`) and $u^{[2]}$ (`smoothProfile2`, `control2`, with explicit $C^1$ junction parameters `exists_smoothProfile2_c1_params`), Problem 2 variational equivalence (`IsProblem2Sol`, `totalSmoothFunctional_eq_zero_iff_isProblem2Sol`), **Theorem 7.1** (`theorem_4_of_contDiff`, `theorem_4_control1`, `theorem_4_control2`), **Theorem 7.2** (`theorem_5_of_contDiff`, `theorem_5_control1`, `theorem_5_control2`), zero-cost stationarity (`smoothGrad_eq_zero_of_totalSmoothFunctional_eq_zero`), **Example 2** rigorous initial-cost bounds (`example2_initial_value`, `example2_initial_bounds`: $1591.7 < I^{[1]} < 1591.8$), and exact sliding-mode witnesses (`exists_isProblem2Sol1_and_totalSmoothFunctional1_eq_zero`, `exists_isProblem2Sol2_and_totalSmoothFunctional2_eq_zero`).

### Key Repairs and Formalization Notes

Two statement discrepancies in Section 6 of `sl_m.tex` are formally disproved on genuine counterexamples and repaired (full details in `## Formalization Notes`):

1. **Sobolev Ambient Dual in Theorem 6.1 (`## Formalization Notes` §1)**: Theorem 6.1 seeks $\overline{\partial}\varphi(x)$ in the $L^2_n[0, T]$ dual $(C_n[0, T], \|\cdot\|_{L^2})^*$; `erratum1_literal_L2_superdiff_empty` proves `literalL2SuperdiffPhi` is empty in `WeakDual ℝ (PiecewiseContOn 2 1)`, and `erratum1_literal_eq10_false` proves directly in $x$-space (`SobolevH1On 2 1`) that no $L^2$-bounded linear functional satisfies the Theorem 6.1 representation on $x(t) = (0, 1)'$ (where `phiSec5Sobolev` has directional derivative $-2$ along $g_0(t) = (1, 0)'$). The formalization establishes Theorem 6.1 in `WeakDual ℝ (SobolevH1On n T)` (`theorem_3_sobolev`), which also removes the finite constant-sign partition assumption.
2. **Coordinate Superdifferential Display (`## Formalization Notes` §2)**: Section 6 omits the positivity hypothesis $h_i(x, z) > 0$ in the general display for $\overline{\partial} h_i(x, z)$; `erratum2_zero_locus_not_superdiff` refutes superdifferentiability at $(0, 0)$ where $h_1(x, z) = 0$, while `hCoordSuperdiff` and `hasSuperdiffAt_hCoord` establish the formula under $h_i(x, z) > 0$.
3. **Numerical Experiments**: In Examples 1 and 2, the formalization verifies exact and rigorously enclosed initial objective values and Gâteaux non-stationarity, together with exact closed-form sliding-mode solution witnesses; the 60/79-step steepest-descent runs and Runge–Kutta / Rosenbrock closed-loop numerical trajectory plots (`Figures 1–2`) are computational illustrations not simulated step-by-step in Lean.

## Module Inventory

- [`Papers.arxiv_2204_11266`](Papers/arxiv_2204_11266/): Top-level export module.
- [`Basic.lean`](Papers/arxiv_2204_11266/Basic.lean): Function spaces ($C_n[0,T]$, $P_n[0,T]$, $W^{1,2}_n[0,T]$), $\ell^1$ norm, 1D support functions, Demyanov–Rubinov finite-dimensional and functional superdifferentials.
- [`VariationalReduction.lean`](Papers/arxiv_2204_11266/VariationalReduction.lean): Sections 3–4 trajectory map, Filippov inclusion, pointwise residuals, variational functionals, Problem 1 equivalence, isolated zeros.
- [`GateauxOptimalityBase.lean`](Papers/arxiv_2204_11266/GateauxOptimalityBase.lean): Section 5 unit-sphere maximizers $\psi_i^*$, support-function gradients, directional derivative lemmas.
- [`GateauxOptimality.lean`](Papers/arxiv_2204_11266/GateauxOptimality.lean): Section 5 Gâteaux gradient `totalGradCLM`, Theorems 5.1 and 5.2, zero-cost converse.
- [`GateauxOptimalityBenchmark.lean`](Papers/arxiv_2204_11266/GateauxOptimalityBenchmark.lean): Section 5 Example 1 evaluations and sliding-mode non-vacuity witness.
- [`PlanarAndCoordSuperdiff.lean`](Papers/arxiv_2204_11266/PlanarAndCoordSuperdiff.lean): Section 6 2D planar and general coordinate superdifferentials, measurable minimizing selector, Note 2 counterexamples.
- [`NonsmoothSuperdiff.lean`](Papers/arxiv_2204_11266/NonsmoothSuperdiff.lean): Section 6 Theorem 6.1 in $W^{1,2}_n[0, T]$ and Note 1 counterexamples.
- [`SmoothSlidingControlsBase.lean`](Papers/arxiv_2204_11266/SmoothSlidingControlsBase.lean): Section 7 hyperplane surfaces, smooth feedback profiles $u^{[1]}, u^{[2]}$, Problem 2 equivalence.
- [`SmoothSlidingGradient.lean`](Papers/arxiv_2204_11266/SmoothSlidingGradient.lean): Section 7 Gâteaux gradient `smoothGradCLM` and coordinate directional derivatives.
- [`SmoothSlidingControls.lean`](Papers/arxiv_2204_11266/SmoothSlidingControls.lean): Section 7 Theorems 7.1 and 7.2, zero-cost stationarity, Example 2 initial bounds, non-vacuity witnesses.
