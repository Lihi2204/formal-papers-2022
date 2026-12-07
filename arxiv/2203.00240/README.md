# Convergence Criteria of a Three-Step Scheme under Generalized Lipschitz Condition in Banach Spaces

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Akanksha Saxena, J. P. Jaiswal, and K. R. Pardasani, *Convergence Criteria of a Three Step Scheme under generalized Lipschitz Condition in Banach Spaces* (`arXiv:2203.00240v1`).

## Formalization Notes

The following statement discrepancies were identified while formalizing Akanksha Saxena, J. P. Jaiswal, and K. R. Pardasani, *Convergence Criteria of a Three Step Scheme under generalized Lipschitz Condition in Banach Spaces* (`arXiv:2203.00240v1`). Each item is accompanied by a compiling counterexample on a genuine Banach-space operator satisfying all standing assumptions of the paper, together with the amended theorem proved under standard Lean axioms.

### 1. Cross-Point Collapse in Eqs. (2.1), (2.3), and (2.5)

- **Compiled location**: Section 2, Definition 1 Eq. (2.1), Definition 3 Eq. (2.3), and Lemma 2.1(i) Eq. (2.5); specialized in Section 4, Corollary 4.3 Eq. (4.9) and Section 5, Corollary 5.1 Eq. (5.34) and Remark 5.4(b) Eq. (5.44) (which also omits $[G'(x^*)]^{-1}$ and derivatives in $\|G(x) - G(y^\tau)\|$).
- **Note**: Both Definition 1 Eq. (2.1) (even with its explicit $\tau = 1 \implies x = y$ restriction) and Definition 3 Eq. (2.3) / Lemma 2.1(i) Eq. (2.5) (which quantify universally over independent points $x, y \in B(x^*, \delta)$ and all $\tau \in [0, 1]$ without that restriction) force $G'$ to be constant on $B(x^*, \delta)$:
  - In Eq. (2.3), $\|[G'(x^*)]^{-1}(G'(x) - G'(y^\tau))\| \le \int_{\tau(\rho(x) + \rho(y))}^{\rho(x) + \rho(y)} \kappa(u)\,du$, setting $\tau = 1$ makes the lower and upper integration limits equal for every $x, y \in B(x^*, \delta)$, forcing $G'(x) = G'(y)$ identically on $B(x^*, \delta)$ (`errata_literal_eq_2_3_forces_const_fderiv` in `Uniqueness.lean`), so no non-affine operator satisfies Eq. (2.3) literally (`errata_literal_eq_2_3_quadratic_impossible`, and `literal_eq_2_3_exact_one_step` in `RayAverage.lean`).
  - Even in Definition 1 Eq. (2.1) (`IsOpLiteralRadiusLipschitz`, with the $\tau = 1 \implies x = y$ guard), for any operator whose Fréchet derivative is continuous on $B(x^*, \delta)$, taking $\tau \to 1^-$ still forces $G'(x) = G'(y)$ identically on $B(x^*, \delta)$ (`errata_literal_eq_2_1_forces_const_fderiv` in `Uniqueness.lean`).
- **Formalization**: Split Eq. (2.3) into the single-ray $\kappa$-average bound `IsRayAverageLipschitz` (comparing $G'(x)$ with $G'(x^\tau)$ along the radial segment to $x^*$) and the cross-ray $\kappa$-average bound `IsCrossRayAverageLipschitz` (comparing $G'(x)$ with $G'(y^\tau)$ against $\int_0^{2(\rho(x) + \tau\rho(y))} \kappa(u)\,du$). Using `crossRayIntegral`, `theorem_3_1_repaired`, `theorem_5_1_linear_repaired` / `theorem_5_1_order_repaired`, and `remark_5_4_b` recover local convergence for general nonlinear operators.

### 2. One-Step vs. Three-Step Convergence Radii in Corollaries 4.1, 4.3, 5.1 and Example 6.1

- **Compiled location**: Section 4, Corollary 4.1 Eq. (4.6) and Corollary 4.3 Eq. (4.11); Section 5, Corollary 5.1 Eq. (5.36); and Section 6, Example 6.1.
- **Note**:
  - Corollary 4.1 (Eq. (4.6)) states the convergence ball radius $\delta = \frac{1}{2\kappa_0 + \kappa}$, which is the one-step Newton radius rather than the three-step Newton–Traub radius. On $G(x) = x^2 + x$ at $x^* = 0$ ($\kappa_0 = \kappa = 1$, giving stated radius $1/3$), starting at $x_0 = -33/100 \in B(0, 1/3)$ produces $y_0 = +1089/3400$ and $x_1 \notin B(0, 1/3)$, escaping $B(0, 1/3)$ and converging to the second root $-1$ (`errata_corollary_4_1_counterexample` in `Uniqueness.lean`).
  - Example 6.1 evaluates $\delta_0, \delta_1, \delta_2$ with the same one-step formula $\frac{1}{2\kappa_0 + \kappa}$.
  - Similarly, Corollaries 4.3 (Eq. (4.11)) and 5.1 (Eq. (5.36)) inherit the single-step denominator from Eq. (2.3).
- **Formalization**: Evaluating the cross-ray budget `crossRayIntegral` yields the sharp three-step radii $\delta = \frac{1}{2\kappa_0 + 3\kappa}$ (`corollary_4_1_repaired`), $\delta = \frac{-5\gamma + \sqrt{25\gamma^2 + \frac{56}{3}\kappa + 8\kappa_0}}{\frac{28}{3}\kappa + 4\kappa_0}$ (`corollary_4_3_repaired`), and $\delta = \left(\frac{a + 1}{2^a (c_0 (a + 1) + c (2^{a+1} - 1))}\right)^{1/a}$ (`corollary_5_1_repaired`; in addition, Eq. (5.37) prints $q_1$ with numerator $c a 2^a \rho(x_0)^a / (1 + a)$, whereas the linear weak-average ratio uses $\int_0^{2\rho(x_0)} \kappa(u)\,du = c 2^a \rho(x_0)^a$). In `Examples.lean`, both the displayed one-step radii (`example61_one_step_radii_strict_order`) and the repaired three-step radii (`example61_repaired_radii_strict_order`) satisfy $\delta_0 < \delta_1 < \delta_2$.

### 3. Quadratic Sign in the Affine Uniqueness Radius (Corollary 4.4)

- **Compiled location**: Section 4, Corollary 4.4 Eq. (4.14).
- **Note**: Substituting $\kappa_0(u) = \gamma + \kappa_0 u$ into the uniqueness criterion Eq. (4.1) of Theorem 4.1 gives
  $$\frac{1}{2\delta}\int_0^{2\delta} (\gamma + \kappa_0 u)(2\delta - u)\,du = \gamma\delta + \frac{2}{3}\kappa_0 \delta^2 \le 1 \iff \frac{4}{3}\kappa_0 \delta^2 + 2\gamma\delta - 2 \le 0$$
  (`integral_affine_uniqueness_eq` in `Uniqueness.lean`), whose positive root is $\delta = \frac{-2\gamma + \sqrt{4\gamma^2 + \frac{32}{3}\kappa_0}}{\frac{8}{3}\kappa_0}$. Equation (4.14) prints $\delta = \frac{2\gamma - \sqrt{4\gamma^2 - \frac{16}{3}\kappa_0}}{\frac{8}{3}\kappa_0}$ with reversed signs in the numerator and under the radical. For $G(x) = x - x^2 - \frac{1}{2}x^3$ at $x^* = 0$ ($\gamma = 1$, $\kappa_0 = 3/4$), Eq. (4.14) yields $\delta = 1$, whereas $G$ has a second zero at $\sqrt{3} - 1 \in (0, 1)$ (`errata_corollary_4_4_counterexample`).
- **Formalization**: `corollary_4_4_repaired` proves uniqueness on $B(x^*, \delta)$ with $\delta = \frac{-2\gamma + \sqrt{4\gamma^2 + \frac{32}{3}\kappa_0}}{\frac{8}{3}\kappa_0}$.

### 4. Explicit Order Factors ($E \ge 1, F \ge 1$), Poles at $y_0, z_0 = x^*$, and $C_1$ Exponent

- **Compiled location**: Section 3, Theorem 3.1 Eq. (3.6); Section 4, Corollaries 4.1 and 4.3; Section 5, Theorem 5.1 Eqs. (5.9) and (5.22), Theorem 5.2 Eqs. (5.26)–(5.27), Corollaries 5.1–5.2, and Remark 5.4(b); Section 6, Example 6.3.
- **Note**:
  - Equation (3.6) prints $E = C_1 C_2 \frac{\rho(x_0)^2}{\rho(y_0)\rho(z_0)}$ with unsquared $C_1$, whereas the induction step in the proof of Theorem 3.1 and Theorem 5.1 Eq. (5.9) (with proof step Eq. (5.22)) use $E = C_1^2 C_2 \frac{\rho(x_0)^2}{\rho(y_0)\rho(z_0)}$.
  - More fundamentally, the preprint's closed-form order factors `centerOrderFactor` ($F$), `crossRayOrderFactor` ($E$ with $C_1^2$), and `theorem3OrderFactor` ($E$ with $C_1$), as well as the substep coefficients dividing by $\rho(x_0), \rho(y_0), \rho(z_0)$, have poles whenever $x_0 \ne x^*$ hits $y_0 = x^*$ or $z_0 = x^*$ (which occurs inside $B(0, 1/6)$ even for the paper's nonlinear oscillatory operator `example63Op` in `OscillatoryExamples.lean`). Furthermore, whenever $y_0 \ne x^*$ and $z_0 \ne x^*$, the substep bounds $\rho(y_0) \le q_1 \rho(x_0)$ and $\rho(z_0) \le q_1 q_2 \rho(x_0)$ (and analogously for $C_1, C_2$) force $1 \le \mathrm{centerOrderFactor}$ and $1 \le \mathrm{crossRayOrderFactor} \le \mathrm{theorem3OrderFactor}$, making the preprint's closed-form factors non-contracting (generically $> 1$, weaker than $\rho(x_t) \le \rho(x_0)$).
- **Formalization**: All nine order-bound theorems (`theorem_5_2_order`, `theorem_5_1_order_repaired`, `theorem_3_1_repaired`, `corollary_4_1_repaired`, `corollary_4_3_repaired`, `corollary_5_1_repaired`, `corollary_5_2`, `remark_5_4_b`, and `example63_convergence_ball_sixth`) retain universal quantification over $x_0 \in B(x^*, \delta)$, guard every division-bearing order and substep inequality ($x_0 \ne x^*$, $y_0 \ne x^*$, $z_0 \ne x^*$), pair those guards with exact finite-step convergence ($y_0 = x^* \lor z_0 = x^* \implies \forall t \ge 1,\, x_t = x^*$), and establish genuine contracting order-$(1 + 3a + a^2)$ (or fifth-order) bounds $\exists E \in [0, 1),\, \forall t,\, \rho(x_t) \le E^{(1+3a+a^2)^t - 1} \rho(x_0)$ avoiding $\rho(y_0)$ and $\rho(z_0)$ denominators. Additionally, `corollary_5_1_repaired` includes the per-substep bounds for $y_t, z_t, x_{t+1}$, and `theorem_3_1_repaired` establishes both the `crossRayOrderFactor` ($C_1^2$) and `theorem3OrderFactor` ($C_1$) bounds under the non-degeneracy guards.

## Source & Attribution

- **Title**: *Convergence Criteria of a Three Step Scheme under generalized Lipschitz Condition in Banach Spaces*
- **Author(s)**: Akanksha Saxena, J. P. Jaiswal, K. R. Pardasani
- **Copyright**: Copyright © 2022 Akanksha Saxena, J. P. Jaiswal, K. R. Pardasani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.00240 (`arXiv:2203.00240v1`); arXiv math.NA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, theorems, corollaries, remarks, and numerical examples from the compiled paper (`arXiv:2203.00240v1`) are formalized in Lean 4 and proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.

Where individual formulas in the source preprint contain boundary, algebraic, or denominator discrepancies (such as cross-point collapse in Eqs. (2.1), (2.3), and (2.5), one-step vs. three-step radius denominators in Corollaries 4.1, 4.3, and 5.1, a quadratic sign in Corollary 4.4, or degenerate poles and non-contracting $E, F \ge 1$ closed-form order factors in Theorems 3.1, 5.1, and 5.2), both compiling counterexamples on genuine Banach operators and the sharp amended statements (with guarded divisions, finite-step root branches, and genuine contracting order-$(1 + 3a + a^2)$ bounds) are formalized and documented in `## Formalization Notes`.

## Module Map

- [Papers/arxiv_2203_00240/](Papers/arxiv_2203_00240/): standalone component modules under `Papers.arxiv_2203_00240` (imported directly without an umbrella file).
- [Defs.lean](Papers/arxiv_2203_00240/Defs.lean): three-step Newton–Traub scheme, special and generalized Lipschitz / $\kappa$-average conditions, Fubini-type integrated remainder bounds (`Lemma 2.1`), weak $\kappa$-average monotonicity (`Lemma 2.2`), and Banach perturbation estimates.
- [WeakAverage.lean](Papers/arxiv_2203_00240/WeakAverage.lean): shared order-$(1 + 3a + a^2)$ recurrence and local convergence under the center weak $\kappa_0$-average condition alone (`Theorem 5.2`).
- [Uniqueness.lean](Papers/arxiv_2203_00240/Uniqueness.lean): uniqueness ball theorem (`Theorem 4.1`), constant and affine specializations (`Corollaries 4.1–4.4`), and compiling counterexamples to the unguarded $\tau = 1$ cross-point inequality and stated constant/affine radii.
- [RayAverage.lean](Papers/arxiv_2203_00240/RayAverage.lean): local convergence under monotone $\kappa$-average (`Theorem 3.1`) and weak $\kappa$-average (`Theorem 5.1`) conditions.
- [SpecialKappa.lean](Papers/arxiv_2203_00240/SpecialKappa.lean): Hölder power-law and Wang rational-kernel specializations (`Corollaries 5.1–5.3`) and the restricted-ball refinement (`Remark 5.4(b)`).
- [Examples.lean](Papers/arxiv_2203_00240/Examples.lean): finite- and infinite-dimensional benchmark operators on $\mathbb{R}^3$ (`Example 6.1`) and $C([0, 1], \mathbb{R})$ (`Example 6.2`), including non-degenerate initial-point witnesses.
- [OscillatoryExamples.lean](Papers/arxiv_2203_00240/OscillatoryExamples.lean): oscillatory integral operator on $\mathbb{R}$ (`Example 6.3`) demonstrating center-only convergence alongside impossibility of any interval-integrable radius $\kappa$-average bound, plus non-affine $C^{1,1/2}$ and rational witnesses for `Corollaries 5.1–5.3`.

## Paper-to-Lean Correspondence

| Paper Item (`arXiv:2203.00240v1`) | Lean Declaration(s) |
|:--- |:--- |
| Scheme Eq. (1.3) | `newtonStep`, `newtonTraubY`, `newtonTraubZ`, `newtonTraubStep`, `newtonTraubIter` |
| Definitions 1–4, Eqs. (2.1)–(2.4) | `IsOpLiteralRadiusLipschitz`, `IsOpCenterLipschitz`, `IsOpLiteralAverageRadiusLipschitz`, `IsOpAverageCenterLipschitz`, `IsCenterLipschitz`, `IsAverageCenterLipschitz`, `IsLiteralAverageRadiusLipschitz`, `IsRayAverageLipschitz`, `IsCrossRayAverageLipschitz`, `IsPairwiseLipschitz`, `errata_literal_eq_2_1_forces_const_fderiv`, `errata_literal_eq_2_3_forces_const_fderiv`, `errata_literal_eq_2_3_quadratic_impossible` |
| Lemma 2.1, Eqs. (2.5)–(2.8) | `lemma_2_1_i_literal`, `lemma_2_1_i_ray`, `lemma_2_1_i_crossRay`, `lemma_2_1_ii` |
| Lemma 2.2, Eq. (2.9) (with Eq. (5.7)) | `weakAverageFn`, `varphi`, `lemma_2_2` |
| Theorem 3.1, Eqs. (3.1)–(3.6) | `theorem_3_1_repaired`, `literal_eq_2_3_exact_one_step` |
| Theorem 4.1, Eq. (4.1) | `theorem_4_1`, `theorem_4_1_strict` |
| Corollary 4.1, Eqs. (4.6)–(4.7) | `corollary_4_1_repaired`, `errata_corollary_4_1_counterexample` |
| Corollary 4.2, Eq. (4.8) | `corollary_4_2` |
| Corollary 4.3, Eqs. (4.9)–(4.12) | `corollary_4_3_repaired` |
| Corollary 4.4, Eqs. (4.13)–(4.14) | `corollary_4_4_repaired`, `errata_corollary_4_4_counterexample` |
| Theorem 5.1, Eqs. (5.1)–(5.9) | `theorem_5_1_linear_repaired`, `theorem_5_1_order_repaired` |
| Theorem 5.2, Eqs. (5.23)–(5.27) | `theorem_5_2_linear`, `theorem_5_2_order` |
| Corollary 5.1, Eqs. (5.34)–(5.37) | `corollary_5_1_repaired`, `holderExampleOp_witness_corollary_5_1` |
| Corollary 5.2, Eqs. (5.38)–(5.40) | `corollary_5_2`, `holderExampleOp_witness_corollary_5_2` |
| Corollary 5.3, Eqs. (5.41)–(5.43) | `corollary_5_3`, `wangExampleOp_witness_corollary_5_3` |
| Remark 5.4(b), Eq. (5.44) | `remark_5_4_b`, `remark_5_4_b_const` |
| Example 6.1 | `example61Op`, `example61_kappa_strict_order`, `example61_one_step_radii_strict_order`, `example61_repaired_radii_strict_order`, `example61_convergence_and_uniqueness` |
| Example 6.2 | `example62Op`, `example62_affine_convergence`, `example62_uniqueness`, `example62_witness_theorem_3_1` |
| Example 6.3 | `example63Integrand`, `example63Op`, `example63_centerOrderFactor_eq`, `example63_convergence_ball_sixth`, `not_isRayAverageLipschitz_example63Op`, `not_isLiteralAverageRadiusLipschitz_example63Op` |
