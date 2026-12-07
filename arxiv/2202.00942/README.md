# Length-Minimizing Level Curves via Calibrations (`arXiv:2202.00942v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below refer to the compiled LaTeX source `main.tex` of Kwok-Kun Kwong and Hojoo Lee, *"Length-minimizing level curves via calibrations"* (`arXiv:2202.00942v2`).

### 1. Orientation Consistency and Constant Conformal Speed in Theorem 1 and Corollary 3

- **Source location**: `arXiv:2202.00942v2`, `main.tex`, Theorem 1 (lines 68–127) and Corollary 3 (lines 395–412).
- **Note**:
  1. **Non-backtracking / simple curve hypothesis for weighted length minimization**: In the proof of Theorem 1, a single global sign is chosen in equation (1) so that $\mathbf{T}_* = \pm \nabla f / \|\nabla f\|$ agrees with the unit tangent vector field along the oriented curve $\mathbf{X}_*$. For an arbitrary $\mathcal{C}^1$ parameterized curve $\mathbf{X}_* : [a, b] \to \Omega$ contained in $\{g = \text{const}\}$, this sign consistency holds when $\mathbf{X}_*$ is regular ($\mathbf{X}_*'(t) \neq 0$ on $[a, b]$) or simple ($\mathbf{X}_*$ injective on $[a, b]$), whereas a $\mathcal{C}^1$ parameterization that stops and reverses direction along the level curve can reverse orientation across a critical point and strictly exceed the weighted length of a regular competitor. Because Corollary 3 deduces weighted length minimization from Theorem 1, the same regularity or injectivity assumption applies to $\mathbf{X}_* \subset C_\alpha$.
  2. **Regularity and constant conformal speed for the Levi-Civita geodesic ODE**: For $\mathbf{X}_*$ to solve the second-order Levi-Civita geodesic equation of the conformal metric $\|\nabla f\|^2 (dx^2 + dy^2)$, $f$ and $\mathbf{X}_*$ require $\mathcal{C}^2$ regularity (so that the conformal metric is $\mathcal{C}^1$ with a well-defined Levi-Civita connection) and $\mathbf{X}_*$ must be parameterized with constant conformal speed $\|\nabla f(\mathbf{X}_*(t))\| \, \|\mathbf{X}_*'(t)\| = \text{const}$. As an unoriented metric curve, any regular $\mathcal{C}^1$ level-set arc already realizes the intrinsic Riemannian distance `Manifold.riemannianEDist` on $[a, b]$ and on every subinterval.
- **Lean counterexamples**:
  - `Papers.arxiv_2202_00942.exists_backtracking_levelCurve_weightedLength_gt` (`Papers/arxiv_2202_00942/CalibrationCriterion.lean`): on $\Omega = \mathbb{R}^2$ with $f(x, y) = x$ and $g(x, y) = y$, the $\mathcal{C}^1$ curve $\mathbf{X}_*(t) = (t^2 - t, 0)$ for $t \in [0, 2]$ lies in $\{g = 0\}$ and connects $(0, 0)$ to $(2, 0)$, yet has weighted length $5/2 > 2$. The same $(f, g)$ gives $p(x, y) + i q(x, y) = z$ with $\alpha = 0$ in Corollary 3.
  - `Papers.arxiv_2202_00942.exists_nonconst_speed_regular_levelCurve_not_isGeodesicCurveOn` (`Papers/arxiv_2202_00942/CalibrationCriterion.lean`): on $\Omega = \mathbb{R}^2$ with $f(x, y) = x$ and $g(x, y) = y$, the regular, injective $\mathcal{C}^2$ curve $\mathbf{X}_*(t) = (t^2, 0)$ for $t \in [1, 2]$ lies in $\{g = 0\}$ and minimizes arc length, yet fails `TauCeti.Manifold.IsGeodesicCurveOn` because its conformal speed $2t$ is nonconstant.
- **Amended formalizations**:
  - `Papers.arxiv_2202_00942.weightedLength_le_of_orthogonal_gradient` (regular $\mathcal{C}^1$ curves) and `Papers.arxiv_2202_00942.weightedLength_le_of_orthogonal_gradient_injOn` (injective $\mathcal{C}^1$ curves) in `Papers/arxiv_2202_00942/CalibrationCriterion.lean`.
  - `Papers.arxiv_2202_00942.isLengthMinimizer_conformalGradMetric₀`, `Papers.arxiv_2202_00942.pathELength_subinterval_eq_riemannianEDist_conformalGradMetric₀`, and `Papers.arxiv_2202_00942.isGeodesicCurveOn_conformalGradMetric₁_iff` in `Papers/arxiv_2202_00942/CalibrationCriterion.lean`.
  - `Papers.arxiv_2202_00942.weightedLength_le_of_holomorphic_levelCurve` and `Papers.arxiv_2202_00942.weightedLength_le_of_holomorphic_levelCurve_injOn` in `Papers/arxiv_2202_00942/HarmonicSpiral.lean`.

### 2. Single-Branch Restriction of $C_\varepsilon$ for $\varepsilon > 1$ in Example 3

- **Source location**: `arXiv:2202.00942v2`, `main.tex`, Example 3 (lines 271–275).
- **Note**: For $\varepsilon \neq 1$, the horizontally shifted locus
  $$C_\varepsilon = \left\{ (x, y) \in \mathbb{R}^2 \;\middle|\; 1 - \varepsilon\left(x - \frac{\varepsilon}{1 - \varepsilon^2}\right) = \sqrt{\left(x - \frac{\varepsilon}{1 - \varepsilon^2}\right)^2 + y^2} \right\}$$
  is written as equal to $\{(x, y) \in \mathbb{R}^2 \mid (1 - \varepsilon^2)^2 x^2 + (1 - \varepsilon^2) y^2 = 1\}$. Squaring both sides yields $(1 - \varepsilon^2)^2 x^2 + (1 - \varepsilon^2) y^2 = 1$, which is equivalent to the defining equation only when the left-hand side $1 - \varepsilon(x - \varepsilon/(1 - \varepsilon^2)) = \frac{1}{1 - \varepsilon^2} - \varepsilon x$ is nonnegative. At $\varepsilon = 0$, this left-hand side equals $1 > 0$; for $\varepsilon \in (0, 1)$, every point on the ellipse satisfies $x \le \frac{1}{1 - \varepsilon^2} < \frac{1}{\varepsilon(1 - \varepsilon^2)}$, so $C_\varepsilon$ is the entire ellipse for all $\varepsilon \in [0, 1)$. For $\varepsilon > 1$, nonnegativity requires $x \le \frac{1}{\varepsilon(1 - \varepsilon^2)} < 0$, so $C_\varepsilon$ equals only the left branch $x < 0$ of the two-branched hyperbola.
- **Lean counterexample**: `Papers.arxiv_2202_00942.not_mem_conicCenteredSet_right_branch_of_gt_one` (`Papers/arxiv_2202_00942/ConicSections.lean`), proving that for any $\varepsilon > 1$, there exists a point $p = (1 / (\varepsilon^2 - 1), 0) \in \mathbb{R}^2$ on the right branch satisfying $(1 - \varepsilon^2)^2 x^2 + (1 - \varepsilon^2) y^2 = 1$ that does not belong to `conicCenteredSet ε` (while `mem_conicCenteredSet_iff_of_gt_one` establishes that no point with $x \ge 0$ belongs to `conicCenteredSet ε`).
- **Amended formalizations**: `Papers.arxiv_2202_00942.mem_conicCenteredSet_iff_of_lt_one` ($\varepsilon \in [0, 1)$) and `Papers.arxiv_2202_00942.mem_conicCenteredSet_iff_of_gt_one` ($\varepsilon > 1$, with $x < 0$) in `Papers/arxiv_2202_00942/ConicSections.lean`.

### 3. Domain Strip Height $1 / \sqrt{1 - \varepsilon^2}$ in Example 5

- **Source location**: `arXiv:2202.00942v2`, `main.tex`, Example 5 (line 303).
- **Note**: For $\varepsilon \in (0, 1)$, the domain strip is stated as $\Omega = \mathbb{R} \times \left(0, \frac{1}{1 - \varepsilon^2}\right)$. However, the radicand $1 - (1 - \varepsilon^2) y^2$ appearing in both $g(x, y)$ and $f(x, y)$ is strictly positive only when $0 < y < \frac{1}{\sqrt{1 - \varepsilon^2}}$ (since $\frac{1}{\sqrt{1 - \varepsilon^2}} < \frac{1}{1 - \varepsilon^2}$ for $0 < \varepsilon < 1$).
- **Lean counterexample**: `Papers.arxiv_2202_00942.exists_mem_uncorrected_ellipseStrip_radicand_neg` (`Papers/arxiv_2202_00942/ConicSections.lean`), showing that at $\varepsilon = \sqrt{3}/2$, the point $(0, 3)$ satisfies $0 < y < \frac{1}{1 - \varepsilon^2} = 4$ while $1 - (1 - \varepsilon^2) y^2 = -5/4 < 0$.
- **Amended formalizations**: `Papers.arxiv_2202_00942.ellipseStrip`, `Papers.arxiv_2202_00942.weightedLength_ellipseLevel_le`, and `Papers.arxiv_2202_00942.weightedLength_ellipseArc_le` on $\Omega = \mathbb{R} \times \left(0, \frac{1}{\sqrt{1 - \varepsilon^2}}\right)$ in `Papers/arxiv_2202_00942/ConicSections.lean`.

### 4. Real-Valued Primitive on $(1, \infty)$ in Example 7 and Branch Domain in Example 9

- **Source location**: `arXiv:2202.00942v2`, `main.tex`, Example 7 (line 364) and Example 9 (lines 414–415).
- **Precision notes**:
  1. In Example 7, for $\varepsilon \in (1, \infty)$ and $y > 0$, the quantity $u = \sqrt{1 - (1 - \varepsilon^2) y^2}$ satisfies $u > 1$, outside the real domain $(-1, 1)$ of $\tanh^{-1}$. Over $\mathbb{R}$, the primitive of $\frac{1}{1 - u^2}$ on $(1, \infty)$ is $\operatorname{arccoth}(u) = \tanh^{-1}(1 / u) = \frac{1}{2} \ln\left(\frac{1 + 1 / u}{1 - 1 / u}\right)$, which differentiates to $\frac{1}{1 - u^2}$ on $(1, \infty)$ and is formalized in `Papers.arxiv_2202_00942.hyperbolaCalibFn` (`Papers/arxiv_2202_00942/ConicSections.lean`).
  2. In Example 9 (lines 414–415), treating $p(x, y) + i q(x, y) = \ln(r / r_0) + i(\theta - \theta_0)$ as a single-valued holomorphic function requires excluding the origin and a branch cut; `Papers.arxiv_2202_00942.logSpiralDom` (`Papers/arxiv_2202_00942/HarmonicSpiral.lean`) formalizes this on the rotated slit plane $\{w \in \mathbb{R}^2 \mid z e^{-i \theta_0} \in \mathbb{C} \setminus (-\infty, 0]\}$, where $\theta - \theta_0 \in (-\pi, \pi)$.

## Source & Attribution

- **Title**: *Length-minimizing level curves via calibrations*
- **Author(s)**: Kwok-Kun Kwong, Hojoo Lee
- **Copyright**: Copyright © 2022 Kwok-Kun Kwong, Hojoo Lee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.00942 (`arXiv:2202.00942v2`); arXiv math.DG (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This Lean 4 formalization covers the complete mathematical content of Kwok-Kun Kwong and Hojoo Lee, *"Length-minimizing level curves via calibrations"* (`arXiv:2202.00942v2`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All planar curves, gradient fields, holomorphic pairs, and conformal Riemannian metrics are formalized on canonical Mathlib and TauCeti structures:

- Planar domains and coordinates are modeled on `EuclideanSpace ℝ (Fin 2)` with model with corners `𝓘(ℝ, EuclideanSpace ℝ (Fin 2))`, Euclidean `gradient`, and complex isometric identification `EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ`.
- Conformal Riemannian metrics `‖∇f‖² (dx² + dy²)` are constructed as `TauCeti.WithMetric` instances over open subsets `⟨Ω, hΩ⟩ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))`, connecting weighted Euclidean arc length directly to `TauCeti.Manifold.IsLengthMinimizer`, intrinsic Riemannian distance `Manifold.riemannianEDist`, and the Levi-Civita geodesic predicate `TauCeti.Manifold.IsGeodesicCurveOn`.

Every theorem, corollary, and worked example in `arXiv:2202.00942v2` is formalized and proved without `sorry` or custom axioms. Precision refinements to hypotheses and domains (together with Lean counterexamples showing their necessity) are documented in `## Formalization Notes`.

## Source-to-Module Mapping

| Source Location (`arXiv:2202.00942v2`, `main.tex`) | Mathematical Result | Lean Module & Key Declarations |
| --- | --- | --- |
| Top-level export | Umbrella import of all paper modules | `Papers/arxiv_2202_00942.lean` |
| Theorem 1 (lines 68–127) | First-order calibration inequality, weighted length minimization, conformal metric `IsLengthMinimizer` / `riemannianEDist`, and Levi-Civita geodesic ODE | `Papers/arxiv_2202_00942/CalibrationCriterion.lean`: `abs_sub_le_weightedLength_norm_gradient`, `weightedLength_le_of_orthogonal_gradient`, `weightedLength_le_of_orthogonal_gradient_injOn`, `isLengthMinimizer_conformalGradMetric₀`, `pathELength_eq_riemannianEDist_conformalGradMetric₀`, `isGeodesicCurveOn_conformalGradMetric₁_iff` |
| Example 1 (lines 131–154) | Astroid level curves `x^(2/3) + y^(2/3) = λ` for density `√(x^(2/3) + y^(2/3))` | `Papers/arxiv_2202_00942/BrachistochronePower.lean`: `astroidLevelFn`, `astroidCalibFn`, `weightedLength_astroid_le`, `astroidArc`, `weightedLength_astroidArc_le` |
| Power-metric generalization (lines 156–164) | Level curves of `Ψ_r(x) + Ψ_q(y)` for metric `(x^(2r) + y^(2q))(dx² + dy²)` | `Papers/arxiv_2202_00942/BrachistochronePower.lean`: `powerAux`, `powerLevelFn`, `powerCalibFn`, `weightedLength_powerMetric_le` |
| Example 2 (lines 166–216) | Vertical rays (`c = 0`) and inverted half-cycloids (`c ≠ 0`) for brachistochrone density `1 / √(-y)` | `Papers/arxiv_2202_00942/BrachistochronePower.lean`: `weightedLength_brachistochroneVertical_le`, `weightedLength_brachistochrone_le`, `cycloidCurve`, `weightedLength_cycloidCurve_le`, `isGeodesicCurveOn_cycloidCurve` |
| Corollary 2 (lines 220–260) | Generalized brachistochrone calibration for `1 / v(y)` on simply connected domains | `Papers/arxiv_2202_00942/BrachistochronePower.lean`: `exists_generalizedBrachistochrone_solution`, `exists_generalizedBrachistochrone_calibration`, `weightedLength_le_of_generalizedBrachistochrone` |
| Example 3 (lines 266–276) | Focus-centered and centered conic loci `D_ε` and `C_ε` for `ε ≥ 0` | `Papers/arxiv_2202_00942/ConicSections.lean`: `conicFocusSet`, `conicFocusSet_one_eq`, `conicCenteredSet`, `mem_conicCenteredSet_iff_of_lt_one`, `mem_conicCenteredSet_iff_of_gt_one`, `not_mem_conicCenteredSet_right_branch_of_gt_one` |
| Example 4 (lines 279–298) | Quarter circles in `ℝ × (0, ρ)` for hyperbolic density `1 / y` (`ε = 0`) | `Papers/arxiv_2202_00942/ConicSections.lean`: `hyperbolicStrip`, `circleLevelFn`, `circleCalibFn`, `weightedLength_circleLevel_le`, `quarterCircleArc`, `weightedLength_quarterCircleArc_le` |
| Example 5 (lines 301–323) | Ellipses in `ℝ × (0, 1 / √(1 - ε²))` for `√(ε² + 1 / y²)` (`ε ∈ (0, 1)`) | `Papers/arxiv_2202_00942/ConicSections.lean`: `ellipseStrip`, `ellipseLevelFn`, `ellipseCalibFn`, `weightedLength_ellipseLevel_le`, `ellipseArc`, `weightedLength_ellipseArc_le` |
| Example 6 (lines 327–349) | Parabolas in `ℝ × (0, ∞)` for `√(1 + 1 / y²)` (`ε = 1`) | `Papers/arxiv_2202_00942/ConicSections.lean`: `upperHalfPlane`, `parabolaLevelFn`, `parabolaCalibFn`, `weightedLength_parabolaLevel_le`, `parabolaArc`, `weightedLength_parabolaArc_le` |
| Example 7 (lines 352–366) | Hyperbola branches in `ℝ × (0, ∞)` for `√(ε² + 1 / y²)` (`ε ∈ (1, ∞)`) | `Papers/arxiv_2202_00942/ConicSections.lean`: `hyperbolaLevelFn`, `hyperbolaCalibFn`, `weightedLength_hyperbolaLevel_le`, `hyperbolaArc`, `weightedLength_hyperbolaArc_le` |
| Example 8 (lines 370–392) | Right half of the grim reaper `y = -ln(cos x)` for density `e^y` | `Papers/arxiv_2202_00942/GrimReaper.lean`: `grimReaperDensity`, `grimReaperHalfStrip`, `grimReaperBox`, `grimReaperLevelFn`, `grimReaperCalibFn`, `weightedLength_grimReaper_le`, `grimReaperCurve`, `weightedLength_grimReaperCurve_le` |
| Corollary 3 (lines 395–412) | Level curves `(sin α) p + (cos α) q = 0` of holomorphic functions `p + i q` with `‖∇p‖ > 0` | `Papers/arxiv_2202_00942/HarmonicSpiral.lean`: `IsHolomorphicPairOn`, `harmonicLevelSet`, `weightedLength_le_of_holomorphic_levelCurve`, `weightedLength_le_of_holomorphic_levelCurve_injOn`, `isLengthMinimizer_conformalGradMetric₀_of_holomorphic_levelCurve` |
| Example 9 (lines 414–415) | Logarithmic spirals `r = r₀ e^{(-cot α)(θ - θ₀)}` for radial density `1 / √(x² + y²)` | `Papers/arxiv_2202_00942/HarmonicSpiral.lean`: `logSpiralDom`, `logSpiralRealPart`, `logSpiralImagPart`, `logSpiralDensity`, `isHolomorphicPairOn_logSpiral`, `logSpiralCurve`, `weightedLength_logSpiralCurve_eq`, `weightedLength_logSpiralCurve_le` |
