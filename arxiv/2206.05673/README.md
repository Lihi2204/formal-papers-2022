# On a Side Condition for Wronskian-Involving Differential Equations

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Nicoleta Bîlă's paper *"On a Side Condition for Wronskian-Involving Differential Equations"*, formalized from `NBila_v2.tex` (`arXiv:2206.05673v2`).

## Formalization Notes

The notes below record the mathematical statement discrepancies identified between the compiled LaTeX source `NBila_v2.tex` (`arXiv:2206.05673v2`) and direct calculation, together with formal Lean 4 counterexamples and amended statements.

---

### 1. Sign of the Wronskian in Remark 2.1

- **Source location**: `NBila_v2.tex` (`arXiv:2206.05673v2`), Section 2.2, Remark 2.1 (, Equation , line 155).
- **Note**: For $\gamma(t) = 0$, the fundamental solution triple of $u''' + \delta u = 0$ ($\delta \neq 0$) is given by
  $$x(t) = \exp(-\delta^{1/3} t), \qquad y(t) = \exp\!\left(\tfrac{1}{2}\delta^{1/3} t\right)\cos\!\left(\tfrac{\sqrt{3}}{2}\delta^{1/3} t\right), \qquad z(t) = \exp\!\left(\tfrac{1}{2}\delta^{1/3} t\right)\sin\!\left(\tfrac{\sqrt{3}}{2}\delta^{1/3} t\right).$$
  The source states that the Wronskian of $(x, y, z)$ is $W(x, y, z)(t) = -3\delta\sqrt{3}/2$. Direct differentiation at $t = 0$ (and constancy of $W$ by Abel–Liouville–Ostrogradski) yields the opposite sign:
  $$W(x, y, z)(t) = +\frac{3\delta\sqrt{3}}{2}.$$
  This positive sign is also confirmed by Example 1 in Section 3.2 (line 363), where the paper substitutes $W(x, y, z)(t)$ into $\alpha = -\delta / W(x, y, z)(t)$ and obtains the negative constant $\alpha = -2\sqrt{3}/9$.
- **Lean counterexample**: `Papers.arxiv_2206_05673.erratum_remark21_wronskian_counterexample` in [`SpecialSideConditions.lean`](Papers/arxiv_2206_05673/SpecialSideConditions.lean) proves at $\delta = 1$ and $t = 0$ that `wronskian3 x y z 0 ≠ -3 * 1 * Real.sqrt 3 / 2` and `0 < wronskian3 x y z 0`.
- **Amended formalization**:
  - `Papers.arxiv_2206_05673.wronskian3_expTrigTriple`: proves `wronskian3 x y z t = 3 * δ * Real.sqrt 3 / 2` for all $\delta, t \in \mathbb{R}$.
  - `Papers.arxiv_2206_05673.satisfiesWronskianNonvanishing_expTrigTriple` and `Papers.arxiv_2206_05673.example1_isTzitzeicaCurve`: establish Wronskian nonvanishing and the Tzitzeica curve constant $\alpha = -2\sqrt{3}/9$ for $\delta \neq 0$.

---

### 2. Cyclic Coordinate Permutation in Section 3.2, Example 1

- **Source location**: `NBila_v2.tex` (`arXiv:2206.05673v2`), Section 3.2, Example 1 (line 363).
- **Note**: The Example 1 curve $(x(t), y(t), z(t))$ from `\ref{sol1}` satisfies the surface equation
  $$S : x(y^2 + z^2) = 1.$$
  The source states that applying the linear coordinate transformation $T : \tilde{x} = z,\; \tilde{y} = x,\; \tilde{z} = y$ maps $S$ onto the Tzitzeica surface of revolution
  $$\tilde{S} : \tilde{z}(\tilde{x}^2 + \tilde{y}^2) = 1$$
  and carries the curve `(x, y, z)` to an asymptotic curve on $\tilde{S}$. Under $(\tilde{x}, \tilde{y}, \tilde{z}) = (z, x, y)$, however, $\tilde{z}(\tilde{x}^2 + \tilde{y}^2) = y(z^2 + x^2)$, which does not agree with $x(y^2 + z^2) = 1$ (it maps $S$ onto $y(z^2 + x^2) = 1$ instead). The inverse cyclic permutation
  $$\tilde{T} : \tilde{x} = y,\; \tilde{y} = z,\; \tilde{z} = x$$
  satisfies $\tilde{z}(\tilde{x}^2 + \tilde{y}^2) = x(y^2 + z^2)$ and maps $S$ bijectively onto $\tilde{S}$, carrying `(x, y, z)` to `(y, z, x)`, which is an asymptotic curve on $\tilde{S}$.
- **Lean counterexample**: `Papers.arxiv_2206_05673.erratum_example1_affineMap_counterexample` in [`TzitzeicaExamples.lean`](Papers/arxiv_2206_05673/TzitzeicaExamples.lean) proves for $\delta = 1$ at $t = \pi / \sqrt{3}$ that `(x(t), y(t), z(t))` lies on $S$, whereas its image $(z(t), x(t), y(t))$ under the printed map $T_{\mathrm{printed}}(x, y, z) = (z, x, y)$ satisfies $\tilde{z}(\tilde{x}^2 + \tilde{y}^2) = 0 \neq 1$ and is therefore not an asymptotic curve on $\tilde{S}$.
- **Amended formalization**:
  - `Papers.arxiv_2206_05673.example1AffineMap`: defines $(x, y, z) \mapsto (y, z, x)$.
  - `Papers.arxiv_2206_05673.example1AffineMap_surface_iff` and `Papers.arxiv_2206_05673.example1_transformed_on_surface_Stilde`: prove the pointwise surface-membership equivalence between $S$ and $\tilde{S}$ under `example1AffineMap` and that the transformed curve lies on $\tilde{S}$ for all $\delta \in \mathbb{R}$.
  - `Papers.arxiv_2206_05673.example1_transformed_isAsymptotic` and `Papers.arxiv_2206_05673.example1_transformed_secondFundForm_zero`: prove that the transformed Example 1 Tzitzeica curve is a regular asymptotic curve on $\tilde{S}$ (both via the level-surface gradient criterion and via vanishing of the second fundamental form) for all $\delta \neq 0$.

## Source & Attribution

- **Title**: *On a Side Condition for Wronskian-Involving Differential Equations*
- **Author(s)**: Nicoleta Bîlă (Department of Mathematics and Computer Science, Fayetteville State University)
- **Copyright**: Copyright © 2022 Nicoleta Bîlă (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.05673 (`arXiv:2206.05673`; formalized version `arXiv:2206.05673v2`, submitted June 18, 2022); arXiv math.CA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizable definitions, theorems, propositions, special-case solution families, order-reduction integration procedures, differential-geometric surface characterizations, and Examples 1–4 (including the curve visualized in Figure 1 on `yz = 1 - 4x²`) from `arXiv:2206.05673v2` are formalized and verified in Lean 4 (`v4.36.0`) inside `namespace Papers.arxiv_2206_05673` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero unproven conjectures or external axiom pillars.

Two minor statement discrepancies in `arXiv:2206.05673v2`—a sign discrepancy in the Wronskian of Remark 2.1 and the cyclic coordinate permutation direction in Example 1—are witnessed by formal Lean counterexamples and proved in amended form; see `## Formalization Notes` for full details.

## Module Overview & Section Mapping

| Source Section (`arXiv:2206.05673v2`) | Lean Module | Mathematical Content |
|:--- |:--- |:--- |
| Umbrella export | [`Papers/arxiv_2206_05673.lean`](Papers/arxiv_2206_05673/) | Re-exports all modules of the formalization |
| Section 2.1 | [`SideConditionODE.lean`](Papers/arxiv_2206_05673/SideConditionODE.lean) | Third-order Wronskians, Abel–Liouville–Ostrogradski formula, trace-free reduction, linear independence, and Theorem 2.1 |
| Section 2.2 | [`SpecialSideConditions.lean`](Papers/arxiv_2206_05673/SpecialSideConditions.lean) | Explicit and Airy-integral fundamental solution triples for `γ(t) = 0`, constant `γ(t) = γ₀ ≠ 0` (`D > 0`, `D = 0`, `D < 0`), and `γ(t) = δ t` |
| Section 2.3 | [`OrderReduction.lean`](Papers/arxiv_2206_05673/OrderReduction.lean) | Four-step order-reduction integration method from a known solution `x₀` |
| Section 3.1 | [`TzitzeicaCurves.lean`](Papers/arxiv_2206_05673/TzitzeicaCurves.lean) | Space curves in `EuclideanSpace ℝ (Fin 3)`, osculating plane distance, Frenet curvature/torsion, Tzitzeica curves, and Proposition 3.1 |
| Section 3.2 (surface geometry) | [`TzitzeicaSurfaces.lean`](Papers/arxiv_2206_05673/TzitzeicaSurfaces.lean) | Asymptotic curves on level surfaces, Monge-graph second fundamental form, tangent-plane distance, Tzitzeica surface condition `K / d_T⁴ = c` for `S̃` and `M` |
| Section 3.2 (Examples 1–3) | [`TzitzeicaExamples.lean`](Papers/arxiv_2206_05673/TzitzeicaExamples.lean) | Examples 1, 2a–2c, and 3, asymptoticity on `S̃` (level-surface and second fundamental form), and Example 1 formalization note counterexample |
| Section 3.2 (Example 4, Fig. 1) | [`TzitzeicaExample4.lean`](Papers/arxiv_2206_05673/TzitzeicaExample4.lean) | Example 4 (`\ref{neweqn}`, Figure 1 ), non-asymptoticity on `M`, and simultaneous joint non-vacuity |
| Formalization notes | `## Formalization Notes` | Formal counterexamples and amended statements for Remark 2.1 and Example 1 |

## Key Formalized Results

### 1. Side Condition for Wronskian-Involving ODEs (`SideConditionODE.lean`)
- **Wronskian API**: `wronskian3 x y z t` (`W(x, y, z)(t)`) and `wronskian3Deriv x y z t` (`W(x', y', z')(t)`) defined via `Real.smoothWronskian`, with explicit Sarrus determinant expansions (`wronskian3_eq`, `wronskian3Deriv_eq`), functional scaling (`wronskian3_smul_left`), translation (`wronskian3_comp_add`), and dilation (`wronskian3_comp_mul_left`).
- **ODE Reduction & Abel–Liouville–Ostrogradski Identity**: `wronskian3Deriv_eq_neg_mul_wronskian3` proves `W(x', y', z')(t) = -δ W(x, y, z)(t)` along solutions of `u''' + β(t) u'' + γ(t) u' + δ u = 0`, and `deriv_wronskian3_eq_neg_mul` establishes `W'(x, y, z)(t) = -β(t) W(x, y, z)(t)`. Consequently, on an open interval where `W(x, y, z)` is nonzero constant or satisfies a nondegenerate reduced relation `G(W(t)) = 0`, `β(t) = 0` (`beta_eq_zero_of_wronskian3_const`, `beta_eq_zero_of_reducedODE_nondegenerate`), and conversely trace-free solutions have constant Wronskian (`wronskian3_const_of_traceFreeODE`).
- **Linear Independence & Theorem 2.1**: `linearIndependent_on_of_wronskian3_ne_zero` and `linearIndependent_deriv_on_of_wronskian3Deriv_ne_zero` deduce linear independence on open intervals from nonvanishing Wronskians, and `sideCondition_solves_wronskianODE` proves Theorem 2.1.

### 2. Special Side Conditions & Order Reduction (`SpecialSideConditions.lean`, `OrderReduction.lean`)
- **Remark 2.1 (`γ(t) = 0`)**: Built on canonical `Real.signedCbrt`, `expTrigTriple` solves `u''' + δ u = 0` (`expTrigTriple_solves_ode`) with constant Wronskian `3 δ √3 / 2` (`wronskian3_expTrigTriple`).
- **Remark 2.2 (`γ(t) = γ₀ ≠ 0`)**: Using canonical `Real.depressedCubicDiscriminant` and `Real.cardanoRoot`, classifies `v³ + γ₀ v + δ = 0` into three distinct real roots (`D > 0`, `depressedCubicDisc_pos_iff`, `distinctRootsTriple`), a double real root (`D = 0`, `depressedCubicDisc_eq_zero_iff`, `doubleRootTriple`), and complex conjugate roots (`D < 0`, `depressedCubicDisc_neg_iff`, `complexRootsTriple`), proving smoothness, ODE satisfaction, and exact constant Wronskians in all three regimes.
- **Remark 2.3 (`γ(t) = δ t`)**: `airyFirstIntegral_iff` integrates `u''' + δ t u' + δ u = 0` to `u'' + δ t u = C`, `wronskian3_eq_zero_of_airy_homog` proves `W = 0` when `C = 0`, and `airyIntegralTriple` solves the ODE with constant Wronskian `-Real.signedCbrt δ / π` (`wronskian3_airyIntegralTriple`).
- **Subsection 2.3 (Order Reduction, `OrderReduction.lean`)**: Given a nonvanishing solution `x₀` (`recoveredGamma`), `orderReduction_secondOrder_iff` reduces `u''' + γ₀(t) u' + δ u = 0` under `u(t) = x₀(t) ∫ w(s) ds` to the second-order linear ODE `x₀ w'' + 3 x₀' w' + (3 x₀'' + γ₀ x₀) w = 0`, and `orderReduction_fundamentalTriple` establishes that `(x₀, x₀ ∫ w₁, x₀ ∫ w₂)` forms a fundamental solution triple with Wronskian `x₀³ W(w₁, w₂)` (`wronskian3_orderReduction`).

### 3. Tzitzeica Space Curves & Proposition 3.1 (`TzitzeicaCurves.lean`)
- **Differential-Geometric Bridges**: `spaceCurve x y z` embeds curves into `EuclideanSpace ℝ (Fin 3)`, linking `curveBinormalVec` (`r' × r''`), the osculating plane `osculatingPlane`, signed and Euclidean distance from the origin `osculatingPlaneDist` (`abs_osculatingPlaneDist_eq_infDist` via `Metric.infDist`), Frenet curvature (`frenetCurvature_spaceCurve`), and torsion (`frenetTorsion_spaceCurve`) to `wronskian3` and `wronskian3Deriv`.
- **Tzitzeica Condition & Proposition 3.1**: `IsTzitzeicaCurveOn` (`τ(t) / d(t)² = α ≠ 0` with nonvanishing curvature, torsion, and osculating-plane distance) is proved equivalent to `W(x', y', z')(t) = α W(x, y, z)(t)²` (`isTzitzeicaCurveOn_iff_wronskian`), and `sideCondition_isTzitzeicaCurve` proves Proposition 3.1 with `α = -δ / W(x, y, z)(t)`.

### 4. Tzitzeica Surfaces & Examples 1–4 (`TzitzeicaSurfaces.lean`, `TzitzeicaExamples.lean`, `TzitzeicaExample4.lean`)
- **Surface Geometry (`TzitzeicaSurfaces.lean`)**: `IsAsymptoticCurveOnLevelSurface` defines regular `C²` asymptotic curves intrinsically via `HasGradientAt`, `secondFundFormMat_mongeGraph_quadForm_eq_zero_iff` equates the level-surface normal acceleration pairing with vanishing of the second fundamental form quadratic form on Monge graphs, `abs_tangentPlaneDist_eq_infDist` identifies `|tangentPlaneDist|` with `Metric.infDist 0 (tangentPlane σ p)`, and `isTzitzeicaSurfaceOn_surfaceStildeParam` and `isTzitzeicaSurfaceOn_surfaceMParam` prove `C²` regularity, negative Gaussian curvature, and `K / d_T⁴ = c` for `S̃ : z(x² + y²) = 1` (`c = -4/27`) and the one-sheeted hyperboloid `M : yz = 1 - 4x²` (`c = -1`, `hyperboloidEquiv`).
- **Examples 1–3 (`TzitzeicaExamples.lean`)**: `example1_isTzitzeicaCurve`, `example1_transformed_isAsymptotic`, `example1_transformed_secondFundForm_zero`, `example2a_isTzitzeicaCurve`, `example2b_isTzitzeicaCurve`, `example2c_isTzitzeicaCurve`, and `example3_airy_isTzitzeicaCurve`.
- **Example 4, Figure 1 & Joint Non-Vacuity (`TzitzeicaExample4.lean`)**: `ex4Base_recoveredGamma_general`, `ex4_reducedODE_div_iff`, `example4_isTzitzeicaCurve_Ioi_one`, `example4_on_surface_M`, `example4_figure1_curve`, `example4_not_asymptotic_on_M`, and `example4_secondFundForm_nonzero_on_M` formalize Example 4 and Figure 1, and `section32_joint_nonvacuity` witnesses their simultaneous consistency on intended-domain objects.
