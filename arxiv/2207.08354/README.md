# Integration of Bicomplex Valued Function along Hyperbolic Curve (`arXiv:2207.08354v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

* **Title:** Integration of Bicomplex Valued Function along Hyperbolic Curve
* **Authors:** Chinmay Ghosh, Soumen Mondal
* **arXiv e-print:** [`arXiv:2207.08354v1`](https://arxiv.org/abs/2207.08354) (17 July 2022)
* **Journal publication:** *Kyungpook Mathematical Journal* **31** (2023), no. 3, 323–338 ([DOI: 10.11568/kjm.2023.31.3.323](https://doi.org/10.11568/kjm.2023.31.3.323))

## Scope

This formalization covers all definitions, equations, remarks, propositions, theorems, and corollaries of Sections 2 and 3 of `arXiv:2207.08354v1` in Lean 4 (`v4.36.0`) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.

Explicit well-posedness and regularity conditions that are tacit or misstated in `arXiv:2207.08354v1` are stated transparently in the formalized definitions and theorems and documented with compiled counterexamples in `## Formalization Notes`:

1. Positive hyperbolic tolerances $\varepsilon_{\mathbb{D}}, \delta_{\mathbb{D}}$ in $\mathbb{D}$-limits, $\mathbb{D}$-continuity, $\mathbb{D}$-differentiability, and Riemann–Stieltjes $\mathbb{D}$-integrability lie in $\mathbb{D}^+ \setminus \mathbb{O}_0$ (`dStrongPos`, both idempotent coordinates strictly positive) rather than $\mathbb{D}^+ \setminus \{0\}$ (`dPos`).
2. Product-type decompositions $f(t\mathbf{e}_1 + s\mathbf{e}_2) = f_1(t)\mathbf{e}_1 + f_2(s)\mathbf{e}_2$ are stated explicitly via `IsProductTypeHypFunOn` / `IsProductTypeBCFunOn`, since $\mathbb{D}$-continuity alone permits cross-coordinate dependence.
3. Piecewise $\mathbb{D}$-smoothness (`IsDSmoothOn`, `IsPiecewiseDSmoothOn`) requires $\mathbb{D}$-continuity of $\Gamma'$ on each smooth subinterval so that $\mathbb{D}$-bounded variation holds.
4. Standard integrability/continuity and nondegeneracy hypotheses (`IsNondegenerateDInterval`, `IsDContinuousHypOn` in Proposition 4, `ContinuousOn Φ₁, Φ₂` in Proposition 6) are made explicit where totalization of integrals otherwise fails.

## Module Layout

* [`Papers/arxiv_2207_08354/Bicomplex.lean`](Papers/arxiv_2207_08354/Bicomplex.lean) — Bicomplex and hyperbolic algebra on canonical `PaperLib` carriers, idempotents, hyperbolic partial order, $\mathbb{D}$-modulus, $\mathbb{D}$-supremum, $\mathbb{D}$-limits, closed $\mathbb{D}$-intervals and partitions, product-type functions, $\mathbb{D}$-continuity, $\mathbb{D}$-paths, and Section 2 counterexamples.
* [`Papers/arxiv_2207_08354/RealPartition.lean`](Papers/arxiv_2207_08354/RealPartition.lean) — Tagged real partitions, mesh refinement, total variation, and piecewise-$C^1$ variation formulas.
* [`Papers/arxiv_2207_08354/ComplexStieltjes.lean`](Papers/arxiv_2207_08354/ComplexStieltjes.lean) — Complex Riemann–Stieltjes integration of continuous functions against bounded-variation integrators and reduction to Lebesgue interval integrals.
* [`Papers/arxiv_2207_08354/ComplexCurve.lean`](Papers/arxiv_2207_08354/ComplexCurve.lean) — Complex line and arclength integrals along rectifiable curves (Conway, Chapter IV, §1), reparametrization invariance, orientation reversal, modulus and $ML$-bounds, translation invariance, and the complex Fundamental Theorem of Calculus along rectifiable curves.
* [`Papers/arxiv_2207_08354/BicomplexVariation.lean`](Papers/arxiv_2207_08354/BicomplexVariation.lean) — Hyperbolic polygonal variation $v(\Gamma; P)$, total $\mathbb{D}$-variation $V(\Gamma)$, and Propositions 1–2.
* [`Papers/arxiv_2207_08354/BicomplexSmoothness.lean`](Papers/arxiv_2207_08354/BicomplexSmoothness.lean) — $\mathbb{D}$-differentiability, piecewise $\mathbb{D}$-smoothness, hyperbolic interval integrals, Volterra-type counterexample, Proposition 3, and bicomplex differentiability (`HasBCDerivAt`).
* [`Papers/arxiv_2207_08354/BicomplexStieltjes.lean`](Papers/arxiv_2207_08354/BicomplexStieltjes.lean) — Riemann–Stieltjes $\mathbb{D}$-integration on closed $\mathbb{D}$-intervals, Theorem 1, Remarks 1–2, Propositions 4–5 (with Dirichlet counterexample), and Theorem 2.
* [`Papers/arxiv_2207_08354/BicomplexLineIntegral.lean`](Papers/arxiv_2207_08354/BicomplexLineIntegral.lean) — Traces, rectifiable $\mathbb{D}$-paths, bicomplex line and arclength integrals, $\mathbb{D}$-monotone reparametrizations (with jump counterexample), Propositions 6–7, Definition 17, Remark 7, Theorem 3, Corollary 1, and concrete intended-domain evaluations.

## Source-to-Lean Correspondence

| Source (`arXiv:2207.08354v1`) | Lean 4 Declaration (`namespace Papers.arxiv_2207_08354`) | Module |
| --- | --- | --- |
| §2, Algebraic preliminaries, idempotents & order | `Hyperbolic`, `Bicomplex`, `dE₁`, `dE₂`, `bcE₁`, `bcE₂`, `dNonneg`, `dPos`, `dStrongPos` | `Bicomplex.lean` |
| §2, Defs. 1–3 ($\mathbb{D}$-modulus, $\mathbb{D}$-boundedness, $\mathbb{D}$-supremum) | `dHypModulus`, `dModulus`, `IsDBounded`, `dSup`, `isLUB_dSup` | `Bicomplex.lean` |
| §2, Defs. 4–7 ($\mathbb{D}$-limits, Cauchy sequences & $\mathbb{D}$-series) | `IsDConvergentTo`, `IsDCauchySeq`, `IsDSeriesConvergent`, `IsDSeriesAbsConvergent` | `Bicomplex.lean` |
| §2, Defs. 8–10 ($\mathbb{D}$-intervals, product sets, partitions, mesh) | `dIcc`, `dIoo`, `IsNondegenerateDInterval`, `hypProductSet`, `DPartition`, `dMesh` | `Bicomplex.lean` |
| §2, Defs. 11–12 & Ex. 1 ($\mathbb{D}$-paths, product functions, continuity) | `mkProductHypFun`, `mkProductBCFun`, `IsProductTypeHypFunOn`, `IsProductTypeBCFunOn`, `IsDContinuousHypOn`, `IsDContinuousBCOn`, `IsDOpen`, `IsDPath` | `Bicomplex.lean` |
| §3, Def. 13 (polygonal & total $\mathbb{D}$-variation) | `dPartVar`, `IsDBoundedVariation`, `dTotalVariation` | `BicomplexVariation.lean` |
| §3, Proposition 1 (monotone refinement & sublinearity) | `dPartVar_mono`, `isDBoundedVariation_add_smul`, `dTotalVariation_add_smul_le` | `BicomplexVariation.lean` |
| §3, Proposition 2 (componentwise bounded variation) | `isDBoundedVariation_iff_components`, `dTotalVariation_eq_components` | `BicomplexVariation.lean` |
| §3, Def. 14 (piecewise $\mathbb{D}$-smoothness) | `HasDDerivWithinAt`, `HasDDerivAt`, `dDerivWithin`, `dDeriv`, `IsDSmoothOn`, `IsPiecewiseDSmoothOn`, `hypIntervalIntegral` | `BicomplexSmoothness.lean` |
| §3, Proposition 3 (bounded variation & length of smooth paths) | `isDBoundedVariation_of_isPiecewiseDSmoothOn`, `dTotalVariation_eq_hypIntervalIntegral_dModulus_dDeriv` | `BicomplexSmoothness.lean` |
| §3, Theorem 1 & Remarks 1–2 (RS $\mathbb{D}$-integrability) | `HasBicomplexStieltjesIntegral`, `BicomplexStieltjesIntegrable`, `bicomplexStieltjesIntegral`, `bicomplexStieltjesIntegrable_of_isDContinuousHypOn_isDBoundedVariation`, `bicomplexStieltjesIntegral_mkProductHypFun` | `BicomplexStieltjes.lean` |
| §3, Proposition 4 ($\mathbb{BC}$-bilinearity) | `bicomplexStieltjesIntegral_linear_left_of_integrable`, `bicomplexStieltjesIntegral_linear_right_of_integrable`, `bicomplexStieltjesIntegral_linear_left`, `bicomplexStieltjesIntegral_linear_right` | `BicomplexStieltjes.lean` |
| §3, Proposition 5 (partition additivity) | `bicomplexStieltjesIntegral_sum_chain` | `BicomplexStieltjes.lean` |
| §3, Theorem 2 (reduction to $\int f(\tau)\Gamma'(\tau)\,d\tau$) | `bicomplexStieltjesIntegral_eq_hypIntervalIntegral_mul_dDeriv` | `BicomplexStieltjes.lean` |
| §3, Remark 3 & Def. 15 (trace & bicomplex line integral) | `dPathTrace`, `IsRectifiableDPath`, `dPathLength`, `dPathTrace_mkProductHypFun`, `bicomplexLineIntegral`, `bicomplexLineIntegral_mkProductHypFun` | `BicomplexLineIntegral.lean` |
| §3, Def. 16, Rems. 5–6 & Prop. 6 (reparametrization) | `IsDMonotoneIncreasingOn`, `IsDMonotoneDecreasingOn`, `IsDMonotoneOn`, `bicomplexLineIntegral_comp_monotone` | `BicomplexLineIntegral.lean` |
| §3, Eqs. (3)–(5) (cumulative variation & arclength integral) | `dVariationFromTo`, `dVariationFromTo_mkProductHypFun`, `bicomplexArclengthIntegral`, `bicomplexArclengthIntegral_mkProductHypFun` | `BicomplexLineIntegral.lean` |
| §3, Proposition 7 (reversal, modulus/$ML$ bounds, translation) | `bicomplexLineIntegral_neg_param`, `dModulus_bicomplexLineIntegral_le_arclength`, `arclength_le_mul_dSup`, `bicomplexLineIntegral_arclength_ml_bounds`, `dModulus_bicomplexLineIntegral_le_mul_dSup`, `dModulus_bicomplexLineIntegral_le_dModulus_arclength`, `bicomplexLineIntegral_add_const` | `BicomplexLineIntegral.lean` |
| §3, Def. 17, Rem. 7, Theorem 3 & Corollary 1 (differentiation, primitive, FTC & closed curves) | `HasBCDerivAt`, `IsProductTypePrimitiveOn`, `isProductTypePrimitiveOn_mkProductBCFun_iff`, `bicomplexLineIntegral_eq_sub_of_primitive`, `bicomplexLineIntegral_eq_zero_of_closed` | `BicomplexSmoothness.lean`, `BicomplexLineIntegral.lean` |

## Formalization Notes

All items below refer strictly to the compiled LaTeX source of Chinmay Ghosh and Soumen Mondal, *Integration of Bicomplex Valued Function along Hyperbolic Curve*, `arXiv:2207.08354v1`.

### 1. Strict Positivity in $\mathbb{D}$-Limits, $\mathbb{D}$-Continuity, $\mathbb{D}$-Differentiability, and RS $\mathbb{D}$-Integrability

* **Source location:** `arXiv:2207.08354v1`, Section 2, Definitions 4–6 (pp. 4–5); Section 3, Definition 14 and Theorem 1 (pp. 8–12).
* **Discrepancy:** The source writes $\varepsilon_{\mathbb{D}} \succ_{\mathbb{D}} 0$ and $\delta_{\mathbb{D}} \succ_{\mathbb{D}} 0$ (hyperbolic numbers in $\mathbb{D}^+ \setminus \{0\}$, represented by `dPos`), which permits one idempotent coordinate of $\varepsilon_{\mathbb{D}}$ or $\delta_{\mathbb{D}}$ to be $0$. Because the $\mathbb{D}$-modulus $|w|_{\mathbb{D}} = \|w_1\|\mathbf{e}_1 + \|w_2\|\mathbf{e}_2$ has non-negative coordinates and $x \prec_{\mathbb{D}} y$ requires $x_1 \le y_1$, $x_2 \le y_2$, and $x \ne y$, taking $\varepsilon_{\mathbb{D}} = 1 \cdot \mathbf{e}_1 + 0 \cdot \mathbf{e}_2 \succ_{\mathbb{D}} 0$ forces $\|w_2\| \le 0$ and $w_1 \ne 1$, which fails even for standard sequences tending to $0$. The intended domain for positive tolerances in $\mathbb{D}$ is $\mathbb{D}^+ \setminus \mathbb{O}_0$ (`dStrongPos`, where both idempotent coordinates are strictly positive).
* **Compiled counterexample:** `Papers.arxiv_2207_08354.not_isDLiteralConvergentTo_inv_nat` in [`Bicomplex.lean`](Papers/arxiv_2207_08354/Bicomplex.lean) proves that the sequence $a_n = \frac{1}{n+1}\mathbf{e}_1 + \frac{1}{n+1}\mathbf{e}_2$ does not converge to $0$ under `IsDLiteralConvergentTo` (which quantifies over `ε ∈ dPos`).
* **Repaired formalization:** `IsDConvergentTo`, `IsDCauchySeq`, `IsDSeriesConvergent`, `IsDContinuousHypOn`, `IsDContinuousBCOn`, `IsDOpen`, `HasDDerivWithinAt`, `HasDDerivAt`, `HasBCDerivAt`, and `HasBicomplexStieltjesIntegral` quantify over `ε, δ ∈ dStrongPos` ($\mathbb{D}^+ \setminus \mathbb{O}_0$).

### 2. Non-Product-Type $\mathbb{D}$-Continuous Functions

* **Source location:** `arXiv:2207.08354v1`, Section 2, Definitions 11–12 and Example 1 (p. 6); Section 3, Theorems 1–3 and Propositions 1–7.
* **Discrepancy:** Definition 11 decomposes every $\mathbb{D}$-path into $\gamma_1(t)\mathbf{e}_1 + \gamma_2(s)\mathbf{e}_2$, Definition 12 defines product-type functions, and Example 1 asserts that every $\mathbb{D}$-path is a product-type function (and similarly Section 3 treats $\mathbb{D}$-continuous functions $f : [\alpha, \beta]_{\mathbb{D}} \to \mathbb{BC}$ as product-type). In fact, $\mathbb{D}$-continuity only requires joint continuity in $(t, s)$ with respect to the product topology and does not preclude cross-coordinate dependence.
* **Compiled counterexample:** `Papers.arxiv_2207_08354.continuous_non_productType_counterexample` in [`Bicomplex.lean`](Papers/arxiv_2207_08354/Bicomplex.lean) proves that $\Gamma(t\mathbf{e}_1 + s\mathbf{e}_2) = s\mathbf{e}_1 + t\mathbf{e}_2$ is $\mathbb{D}$-continuous on $[0, 1]_{\mathbb{D}}$ (`IsDContinuousHypOn`) yet is not of product type (`¬ IsProductTypeHypFunOn`).
* **Repaired formalization:** `IsProductTypeHypFunOn`, `IsProductTypeBCFunOn`, and `IsDPath` include the product-type condition explicitly wherever componentwise decomposition is used.

### 3. Continuity of the Derivative in $\mathbb{D}$-Smoothness and Bounded Variation

* **Source location:** `arXiv:2207.08354v1`, Section 3, Definition 14 and Proposition 3 (pp. 8–10).
* **Discrepancy:** Definition 14 defines a $\mathbb{D}$-smooth path $\Gamma : [\alpha, \beta]_{\mathbb{D}} \to \mathbb{BC}$ solely by the existence of the derivative $\Gamma'(\tau)$ at every $\tau \in [\alpha, \beta]_{\mathbb{D}}$, without requiring $\Gamma'$ to be $\mathbb{D}$-continuous, and Proposition 3 asserts that every $\mathbb{D}$-smooth path is of $\mathbb{D}$-bounded variation. Without $\mathbb{D}$-continuity of $\Gamma'$, a Volterra-type oscillating path can be everywhere $\mathbb{D}$-differentiable on $[0, 1]_{\mathbb{D}}$ while failing to have $\mathbb{D}$-bounded variation.
* **Compiled counterexample:** `Papers.arxiv_2207_08354.not_isDBoundedVariation_of_isLiteralDSmoothOn` in [`BicomplexSmoothness.lean`](Papers/arxiv_2207_08354/BicomplexSmoothness.lean) constructs $\Gamma(t\mathbf{e}_1 + s\mathbf{e}_2) = \gamma_1(t)\mathbf{e}_1$ on $[0, 1]_{\mathbb{D}}$ with $\gamma_1(t) = t^2 \sin(1/t^2)$ for $t \neq 0$ and $\gamma_1(0) = 0$, proving both `IsLiteralDSmoothOn Γ 0 1` and `¬ IsDBoundedVariation Γ 0 1`.
* **Repaired formalization:** `IsDSmoothOn` and `IsPiecewiseDSmoothOn` require $\mathbb{D}$-continuity of `dDerivWithin` on each smooth piece, under which `isDBoundedVariation_of_isPiecewiseDSmoothOn` and `dTotalVariation_eq_hypIntervalIntegral_dModulus_dDeriv` (Proposition 3) hold unconditionally.

### 4. Nondegeneracy of $\mathbb{D}$-Intervals, Partition Steps, and Integrability Hypotheses

* **Source location:** `arXiv:2207.08354v1`, Section 2, Definition 10 (pp. 5–6); Section 3, Propositions 1–7, Theorems 1–3.
* **Discrepancy:** Closed $\mathbb{D}$-intervals $[\alpha, \beta]_{\mathbb{D}}$ require $\alpha \prec_{\mathbb{D}} \beta$ with $\alpha_1 < \beta_1$ and $\alpha_2 < \beta_2$ (`IsNondegenerateDInterval`) in order for two-coordinate `DPartition`s to exist. Likewise, Proposition 5's displayed statement writes $\alpha = \zeta_0 \prec_{\mathbb{D}} \cdots \prec_{\mathbb{D}} \zeta_n = \beta$, whereas its proof uses $\alpha_i = \zeta_0^i < \cdots < \zeta_n^i = \beta_i$, i.e., strongly positive steps $\zeta_k - \zeta_{k-1} \in \mathbb{D}^+ \setminus \mathbb{O}_0$ (`DPartition α β`); mere $\zeta_{k-1} \prec_{\mathbb{D}} \zeta_k$ produces degenerate subintervals on which the totalized subinterval integrals vanish. Moreover, Proposition 4 states $\mathbb{BC}$-linearity of $\int_{[\alpha, \beta]_{\mathbb{D}}} f\, d\Gamma$ without repeating the standing Theorem 1 assumptions (`BicomplexStieltjesIntegrable` / `IsDContinuousHypOn`); under totalization of `bicomplexStieltjesIntegral` to $0$ for non-integrable functions, linearity can fail if $f$ and $g$ are individually non-integrable while $af + bg$ is integrable.
* **Compiled counterexample:** `Papers.arxiv_2207_08354.not_bicomplexStieltjesIntegral_linear_left_without_continuity` in [`BicomplexStieltjes.lean`](Papers/arxiv_2207_08354/BicomplexStieltjes.lean) uses the Dirichlet indicator $f(t\mathbf{e}_1 + s\mathbf{e}_2) = \mathbf{1}_{\mathbb{Q}}(t)\mathbf{e}_1$ and $g = \mathbf{e}_1 - f$ on $[0, 1]_{\mathbb{D}}$.
* **Repaired formalization:** `bicomplexStieltjesIntegral_linear_left_of_integrable` / `_right_of_integrable` assume only `BicomplexStieltjesIntegrable` (and require no `IsNondegenerateDInterval`), `bicomplexStieltjesIntegral_linear_left` / `_right` combine them with Theorem 1 under explicit `IsDContinuousHypOn` and `IsNondegenerateDInterval`, and `bicomplexStieltjesIntegral_sum_chain` (Proposition 5) takes `P : DPartition α β`.

### 5. Continuity of Reparametrizations in Proposition 6

* **Source location:** `arXiv:2207.08354v1`, Section 3, Proposition 6 (pp. 17–18).
* **Discrepancy:** Proposition 6 omits `ContinuousOn` for the components $\Phi_1, \Phi_2$ from the displayed theorem statement even though its preceding paragraph and proof invoke the intermediate value theorem (`intermediate_value_Icc`) and require $\Gamma \circ \Phi$ to remain a continuous $\mathbb{D}$-path. Without continuity of $\Phi_1, \Phi_2$, $\Gamma \circ \Phi$ need not be a $\mathbb{D}$-path and its line integral need not exist, even when all explicit hypotheses ($\Gamma$ rectifiable $\mathbb{D}$-path, $\Phi$ product-type $\mathbb{D}$-monotone increasing with $\Phi(z) \notin \mathbb{O}$ everywhere on $[\lambda, \mu]_{\mathbb{D}}$, and $f$ product-type $\mathbb{D}$-continuous) hold. Conversely, the displayed side condition $\Phi(z) \notin \mathbb{O}$ is unnecessary and omitted.
* **Compiled counterexample:** `Papers.arxiv_2207_08354.not_bicomplexLineIntegral_comp_monotone_without_continuity` in [`BicomplexLineIntegral.lean`](Papers/arxiv_2207_08354/BicomplexLineIntegral.lean) exhibits $\Gamma(t\mathbf{e}_1 + s\mathbf{e}_2) = t\mathbf{e}_1 + s\mathbf{e}_2$, $f(z) = z$, and $\Phi_1(1) = 1$, $\Phi_1(t) = 2$ ($t > 1$), $\Phi_2(s) = s$ on $[1, 2]_{\mathbb{D}}$ (where all coordinates are $\ge 1$, so $\Phi(z) \notin \mathbb{O}$ holds everywhere on $[1, 2]_{\mathbb{D}}$).
* **Repaired formalization:** `bicomplexLineIntegral_comp_monotone` explicitly assumes `ContinuousOn Φ₁` and `ContinuousOn Φ₂`.

### 6. Arclength Bounds in Proposition 7(b) and Bicomplex Primitives in Definition 17 / Theorem 3

* **Source location:** `arXiv:2207.08354v1`, Section 3, Proposition 7(b) (p. 19) and Definition 17, Remark 7, Theorem 3, Corollary 1 (pp. 20–21).
* **Formalization choices:**
  * In Proposition 7(b), $\int_\Gamma |f(z)|_{\mathbb{D}}\,|dz|_{\mathbb{D}}$ has `Bicomplex` type as an arclength integral, but lies in $\mathbb{D}^+ \subseteq \mathbb{D} \subseteq \mathbb{BC}$ (`bicomplexArclengthIntegral_dModulus_eq_hypToBicomplex` and `bcRealPart_bicomplexArclengthIntegral_dModulus_nonneg`). The partial-order chain $\left|\int_\Gamma f\right|_{\mathbb{D}} \preceq_{\mathbb{D}} \int_\Gamma |f|_{\mathbb{D}}\,|dz|_{\mathbb{D}} \preceq_{\mathbb{D}} V(\Gamma) \sup_{\mathbb{D}}\{|f(z)|_{\mathbb{D}} : z \in \{\Gamma\}\}$ is stated directly via `bcRealPart` and `hypToBicomplex` in `dModulus_bicomplexLineIntegral_le_arclength`, `arclength_le_mul_dSup`, and `bicomplexLineIntegral_arclength_ml_bounds` (with `dModulus_bicomplexLineIntegral_le_mul_dSup` and `dModulus_bicomplexLineIntegral_le_dModulus_arclength` as immediate corollaries).
  * In Definition 17, bicomplex differentiation on $\mathbb{BC}$ is defined directly via `HasBCDerivAt` (limit over $h \to 0$ with $h \notin \mathfrak{O}_0$), `IsProductTypePrimitiveOn` requires `IsProductTypeBCFunOn F G ∧ ∀ x ∈ G, HasBCDerivAt F (f x) x`, and Remark 7 (`isProductTypePrimitiveOn_mkProductBCFun_iff`) is derived from it. In Theorem 3, the paper writes "initial and end points $\alpha, \beta$" and concludes $F(\beta) - F(\alpha)$, meaning the path endpoints $F(\Gamma(\beta)) - F(\Gamma(\alpha))$; this is stated explicitly for general `F, f, Γ, G` in `bicomplexLineIntegral_eq_sub_of_primitive` and `bicomplexLineIntegral_eq_zero_of_closed`.

## Source & Attribution

* **Title:** Integration of Bicomplex Valued Function along Hyperbolic Curve
* **Authors / Creators:** Chinmay Ghosh, Soumen Mondal
* **Copyright:** Copyright © 2022 Chinmay Ghosh and Soumen Mondal (retained under CC BY 4.0).
* **Source Links:** [`https://arxiv.org/abs/2207.08354`](https://arxiv.org/abs/2207.08354) (`arXiv:2207.08354v1`), DOI [`https://doi.org/10.11568/kjm.2023.31.3.323`](https://doi.org/10.11568/kjm.2023.31.3.323)
* **License:** Creative Commons Attribution 4.0 International (`CC BY 4.0`), [`https://creativecommons.org/licenses/by/4.0/`](https://creativecommons.org/licenses/by/4.0/), legal code [`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode). Under Section 5 of CC BY 4.0, the licensed material is offered as-is and as-available, without warranties of any kind.
* **Modification / Adaptation Notice:** The Lean 4 formalization files (`Papers/arxiv_2207_08354/*.lean`) and accompanying documentation (`README.md`) are an AI-generated adaptation translated and formalized from the source preprint `arXiv:2207.08354v1`.
* **Non-Endorsement Notice:** The original authors have not reviewed or endorsed this formalization.
