# Cournot Duopoly Games with Isoelastic Demands and Diseconomies of Scale (`arXiv:2203.09972v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical adjustments and typographical clarifications identified in the compiled LaTeX source of Xiaoliang Li, *Cournot duopoly games with isoelastic demands and diseconomies of scale* (`arXiv:2203.09972v1`, `duopoly_G.tex`), together with the sharp formal statements and genuine-carrier counterexamples proved in Lean 4.

### 1. Contradictory Inequality Signs for Linear-Cost Model GA (`duopoly_G.tex:595–596`, Theorem 6)

- **Location**: Subsection 2.4 (*Model GA: Gradient Adjustment + Adaptive Adjustment*), Theorem 6 (`duopoly_G.tex:594–601`, specifically lines 595–596).
- **Source text**: Line 595 prints that the unique positive Cournot–Nash equilibrium $(q_1^{\mathrm{lin}}, q_2^{\mathrm{lin}})$ of the linear-cost Model GA system *"is locally stable if $R_{GA}^2 > 0$ and $R_{GA}^2 < 0$"* (writing `"if"` rather than `"if and only if"`, and printing $R_{GA}^2$ twice with opposite signs, while defining both $R_{GA}^2$ and $R_{GA}^3$ on lines 598–600). As a literal one-way implication, the contradictory antecedent makes the printed `"if"` sentence vacuously true, even though the paper intends the displayed conditions (and the curves $R_{GA}^2 = 0$, $R_{GA}^3 = 0$ in Figure 4, `\label{fig:par-ga}`) to characterize the local stability region.
- **Mathematical adjustment**: Applying the 2D Jury stability conditions ($1 + \mathrm{Tr}(J_{GA}) + \mathrm{Det}(J_{GA}) > 0$, $1 - \mathrm{Tr}(J_{GA}) + \mathrm{Det}(J_{GA}) > 0$, $1 - \mathrm{Det}(J_{GA}) > 0$) to the Jacobian $J_{GA}$ at $(q_1^{\mathrm{lin}}, q_2^{\mathrm{lin}})$ for $c_1, c_2, K > 0$ and $0 < L < 1$ yields the non-empty sharp necessary and sufficient condition
  $$R_{GA}^2 < 0 \quad \text{and} \quad R_{GA}^3 > 0.$$
- **Formalized counterexample & sharp theorem** (`Papers/arxiv_2203_09972/ModelGLAndGA.lean`):
  - `Papers.arxiv_2203_09972.erratum_linGA_counterexample` refutes the printed condition $R_{GA}^2 > 0 \wedge R_{GA}^2 < 0$ as a characterization of the local stability region on the genuine discrete-time dynamical system `linStepGA`: at $(c_1, c_2, K, L) = (1, 1, 1/10, 1/2)$, $\neg(R_{GA}^2 > 0 \wedge R_{GA}^2 < 0)$ holds, while `linStepGA 1 1 (1/10) (1/2)` is locally asymptotically stable at `linEq 1 1`.
  - `Papers.arxiv_2203_09972.isLocallyStableAt_linStepGA_iff` supplies the sharp equivalence `IsLocallyStableAt (linStepGA c₁ c₂ K L) (linEq c₁ c₂) ↔ R_GA2 c₁ c₂ K L < 0 ∧ R_GA3 c₁ c₂ K L > 0`.

### 2. Reversed Inequality Signs for Linear-Cost Model GG (`duopoly_G.tex:698`, Theorem 8)

- **Location**: Subsection 2.5 (*Model GG: Gradient Adjustment + Gradient Adjustment*), Theorem 8 (`duopoly_G.tex:696–704`, specifically line 698).
- **Source text**: Line 698 prints that the unique positive equilibrium $(q_1^{\mathrm{lin}}, q_2^{\mathrm{lin}})$ of the linear-cost Model GG system *"is locally stable if $R_{GG}^3 > 0$ and $R_{GG}^4 < 0$"* (printing `"if"` rather than `"if and only if"`).
- **Mathematical adjustment**: Evaluating the Jury stability inequalities for $J_{GG}$ at $(q_1^{\mathrm{lin}}, q_2^{\mathrm{lin}})$ for $c_1, c_2, K_1, K_2 > 0$ shows that the signs of both boundary polynomials are reversed: local asymptotic stability holds if and only if
  $$R_{GG}^3 < 0 \quad \text{and} \quad R_{GG}^4 > 0.$$
  (In particular, for symmetric gains $K_1 = K_2 = K > 0$, $R_{GG}^3 = (c_1 + c_2) K^2 - 4 K < 0$ reduces to $0 < K < 4 / (c_1 + c_2)$, which agrees with the context of Proposition 7.)
- **Formalized counterexample & sharp theorem** (`Papers/arxiv_2203_09972/ModelGGAndErrata.lean`):
  - `Papers.arxiv_2203_09972.erratum_linGG_counterexample` proves on the genuine map `linStepGG` at $(c_1, c_2, K_1, K_2) = (10, 10, 1/6, 3)$ that $R_{GG}^3 = 11/3 > 0$ and $R_{GG}^4 = -560/3 < 0$ both hold, yet `linStepGG 10 10 (1/6) 3` is not locally asymptotically stable at `linEq 10 10` (its Jacobian has eigenvalues $-2/3$ and $-29$), refuting even the literal `"if"` implication of Theorem 8.
  - `Papers.arxiv_2203_09972.isLocallyStableAt_linStepGG_iff` proves the sharp equivalence `IsLocallyStableAt (linStepGG c₁ c₂ K₁ K₂) (linEq c₁ c₂) ↔ R_GG3 c₁ c₂ K₁ K₂ < 0 ∧ 0 < R_GG4 c₁ c₂ K₁ K₂`.

### 3. Omitted Lower Bound on Marginal Costs in Equal-Gain Model GG Comparison (`duopoly_G.tex:606–608, 707–709`, Propositions 6 and 7)

- **Location**: Subsection 2.5 (*Model GG: Gradient Adjustment + Gradient Adjustment*), Proposition 7 (`duopoly_G.tex:707–709`), and its copy-paste duplicate Proposition 6 at the end of Subsection 2.4 (`duopoly_G.tex:606–608`).
- **Source claim**: Unconditionally asserts for Model GG with equal adjustment speeds $K_1 = K_2 > 0$ that the linear-cost local stability region is strictly contained in the quadratic-cost local stability region.
- **Mathematical adjustment**: While the strict inclusion holds whenever marginal costs satisfy $c_1 c_2 > 4$ (and hence in particular for all sufficiently large marginal costs, matching the discussion in Section 1), it fails for small marginal costs because the determinant condition $1 - \mathrm{Det}(J_{GG}) > 0$ under quadratic costs imposes a stricter upper bound on $K$ than $K < 4 / (c_1 + c_2)$ when $c_1 c_2$ is small.
- **Formalized counterexample & sharp theorem** (`Papers/arxiv_2203_09972/ModelGGAndErrata.lean`):
  - `Papers.arxiv_2203_09972.erratum_prop2_6_equalGain_counterexample` proves on the genuine systems `linStepGG` and `stepGG` at $(c_1, c_2, K_1, K_2) = (1, 1, 3/2, 3/2)$ that `linStepGG 1 1 (3/2) (3/2)` is locally asymptotically stable at `linEq 1 1` ($R_{GG}^3 = -3/2 < 0$, $R_{GG}^4 = 1/2 > 0$), whereas `stepGG 1 1 (3/2) (3/2)` is locally unstable at `quadEq 1 1` ($1 - \mathrm{Det}(J_{GG}) = -5/4 < 0$).
  - `Papers.arxiv_2203_09972.linGG_equalGain_ssubset_quadGG` proves the sharp strict inclusion for all $c_1, c_2 > 0$ satisfying $4 < c_1 c_2$.

### 4. Model-Label Copy-Paste Misprints in Subsection 2.4 (`duopoly_G.tex:489, 606–608`, Theorem 5 and Proposition 6)

- **Location**: Subsection 2.4 (*Model GA: Gradient Adjustment + Adaptive Adjustment*), Theorem 5 (`duopoly_G.tex:488–493`, specifically line 489) and Proposition 6 (`duopoly_G.tex:606–608`).
- **Source text**:
  - Line 489 writes *"For Model GG, there exists a unique equilibrium with $q_1, q_2 > 0$. Moreover, this equilibrium is locally stable if $R_{GG}^1 < 0$"* inside Subsection 2.4 (Model GA), where the defining formula on lines 491–578 is the Model GA polynomial $R_{GA}^1$.
  - Lines 606–608 duplicate Proposition 7 from Subsection 2.5 (*"For Model GG, if $K_1 = K_2$, the stable region for the linear costs $C_i(q_i) = c_i q_i$ is strictly contained in that for the quadratic costs $C_i(q_i) = c_i q_i^2$"*) as Proposition 6 at the end of Subsection 2.4, where the Model GA system only has a single gradient-adjustment parameter $K$ and an adaptive parameter $L$.
- **Formalized treatment**: Theorem 5 is formalized for `stepGA` with $R_{GA}^1$ in `Papers.arxiv_2203_09972.isLocallyStableAt_stepGA_iff` (`Papers/arxiv_2203_09972/ModelGLAndGA.lean`), and Proposition 6 (the duplicated equal-gain Model GG comparison) is formalized alongside Proposition 7 in `Papers.arxiv_2203_09972.linGG_equalGain_ssubset_quadGG` and `Papers.arxiv_2203_09972.erratum_prop2_6_equalGain_counterexample` (`Papers/arxiv_2203_09972/ModelGGAndErrata.lean`).

### 5. Minor Notation and Typographical Adjustments (`duopoly_G.tex:137, 184, 320–321`)

- **Swapped arguments in Model GL's $S_2$ update (`duopoly_G.tex:137`)**: Line 87 defines $S_i(q_i(t), q_{-i}(t)) = (2 q_i(t) + q_{-i}(t)) / (2 (1 + c_i (q_i(t) + q_{-i}(t))^2))$, with the firm's own output first and its rival's output second. Line 137 (`\label{eq:sys-gl}`) prints $q_2(t+1) = S_2(q_1(t), q_2(t))$ with the arguments reversed relative to line 87 (and relative to line 375, `\label{eq:semi-gl}`). In `Papers/arxiv_2203_09972/ModelsAndEquilibria.lean`, `lmaResp` and `linLmaResp` take `(c, qSelf, qOther)`, and `stepGL` / `linStepGL` update firm 2 by `lmaResp c₂ q.2 q.1` / `linLmaResp c₂ q.2 q.1`, matching line 87, yielding the unique positive equilibrium $E$, and giving the stability equivalences in Theorem 4 (`isLocallyStableAt_stepGL_iff`) and Proposition 4 (`isLocallyStableAt_linStepGL_iff`).
- **Duplicate $q_1(t)$ factor in 1D Model GR (`duopoly_G.tex:184`, Theorem 1)**: Line 102 defines $G_i(q_i(t), q_{-i}(t)) = q_i(t) \frac{\partial \Pi_i(t)}{\partial q_i(t)}$, which already includes $q_i(t)$, and line 110 writes Model GR's first update as $q_1(t+1) = q_1(t) + K G_1(q_1(t), q_2(t))$. Line 184 (`\label{eq:gr-map-dim1}`)—and similarly inside the derivative term of `\label{eq:gr-system}` at lines 192–193—prints a duplicate factor $q_1(t)$ in front of $G_1$ as $q_1(t+1) = q_1(t) + K q_1(t) G_1(q_1(t), R_2(q_1(t)))$. In `Papers/arxiv_2203_09972/ModelsAndEquilibria.lean` and `Papers/arxiv_2203_09972/ModelGRAndGB.lean`, `stepGR1D` (and `linStepGR1D`) uses the exact $K G_1$ increment from line 110, matching `stepGR` and yielding $R_{GR}^1$ in Theorem 1 (`isLocallyStable1DAt_stepGR1D_iff`) and $R_{GR}^2$ in Theorem 2 (`isLocallyStable1DAt_linStepGR1D_iff`).
- **Repeated $R_{GB}^2$ label for $R_{GB}^3$ (`duopoly_G.tex:320–321`, Proposition 2)**: Line 318 states the linear-cost stability condition for Model GB (Proposition 2) as *"locally stable if $R_{GB}^2 > 0$ and $R_{GB}^3 < 0$"* (and Figure 2, `\label{fig:par-gb}`, refers to $R_{GB}^3 = 0$), whereas lines 320–321 accidentally print $R_{GB}^2 =$ on both lines. In `Papers/arxiv_2203_09972/ModelGRAndGB.lean`, `R_GB2` defines the expression on line 320 and `R_GB3` defines the expression on line 321, yielding Proposition 2 (`isLocallyStableAt_linStepGB_iff`).
- **Missing superscript on $R_{GL}^1$ (`duopoly_G.tex:399`, Theorem 4) and `"if"` vs. `"if and only if"`**: Line 399 prints *"locally stable if $R_{GL} < 0$"* before defining $R_{GL}^1$ on lines 401–403 (`R_GL1` in `isLocallyStableAt_stepGL_iff`). Across Theorems 1–5, Theorem 7, and Propositions 2 and 4, `duopoly_G.tex` states one-way `"locally stable if ..."` implications; the formalization proves the corresponding sharp `"if and only if"` Jury/Schur equivalences for Theorems 1–5 and Propositions 2 and 4, and both the exact Jury equivalence (`isLocallyStableAt_stepGG_iff`) and the printed sufficient condition (`isLocallyStableAt_stepGG_of_R_GG`) for Theorem 7.

## Source & Attribution

- **Title**: *Cournot duopoly games with isoelastic demands and diseconomies of scale*
- **Author(s)**: Xiaoliang Li
- **Copyright**: Copyright © 2022 Xiaoliang Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.09972 (`arXiv:2203.09972v1`); arXiv econ.TH (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes the mathematical definitions, equilibrium characterizations, local asymptotic stability theorems, and stability-region comparisons from Xiaoliang Li's preprint *Cournot duopoly games with isoelastic demands and diseconomies of scale* (`arXiv:2203.09972v1`, `duopoly_G.tex`) in Lean 4 inside `namespace Papers.arxiv_2203_09972`.

The formalization models both the **quadratic-cost** Cournot duopoly $C_i(q_i) = c_i q_i^2$ (diseconomies of scale) and the **linear-cost** benchmark $C_i(q_i) = c_i q_i$ under unit-elastic inverse demand $p(Q) = 1 / (q_1 + q_2)$, connects their stage games directly to `GameTheory.IsNashEquilibriumOn` on the positive orthant $(0, \infty)^2$, establishes Fréchet differentiability and Jacobian formulas at the unique positive Cournot–Nash equilibria, and proves all stability equivalences and linear-vs-quadratic stability region comparisons across all five adjustment specifications (`GR`, `GB`, `GL`, `GA`, and `GG`).

## Module Map

- [`Papers/arxiv_2203_09972.lean`](Papers/arxiv_2203_09972/): Umbrella export module importing all five formalization files.
- [`ModelsAndEquilibria.lean`](Papers/arxiv_2203_09972/ModelsAndEquilibria.lean): Payoff functions (`quadProfit`, `linProfit`, `quadGamePayoff`, `linGamePayoff`), Cardano closed-form rational best-response map (`rationalResp`, `rationalFOC_rationalResp`, `rationalResp_pos`, `rationalResp_unique`), linear best-response (`linRationalResp`), local monopolistic approximation (`lmaResp`, `linLmaResp`), gradient adjustment terms (`gradTerm`, `linGradTerm`), all ten discrete-time iteration maps (`stepGR`, `stepGR1D`, `stepGB`, `stepGL`, `stepGA`, `stepGG` and linear counterparts), unique positive Cournot–Nash equilibria (`quadEq`, `linEq`), Nash-equilibrium characterizations (`isNashEquilibriumOn_quadGamePayoff_iff`, `isNashEquilibriumOn_linGamePayoff_iff`), and fixed-point equivalences (`fixedPoint_quad_iff`, `fixedPoint_lin_iff`).
- [`LocalStabilityFramework.lean`](Papers/arxiv_2203_09972/LocalStabilityFramework.lean): 1D Schur and 2D Jury stability predicates (`IsSchurStable1D`, `IsJuryStable2D`), spectral equivalence with complex characteristic roots inside the unit disk (`isJuryStable2D_iff_eigenvalues_norm_lt_one`), Fréchet and 1D differentiability of every quadratic- and linear-cost adjustment map at `quadEq` and `linEq` (`hasDerivAt_stepGR1D_at_quadEq`, `hasFDerivAt_stepGB_at_quadEq`, `hasFDerivAt_stepGL_at_quadEq`, `hasFDerivAt_stepGA_at_quadEq`, `hasFDerivAt_stepGG_at_quadEq`, and linear counterparts).
- [`ModelGRAndGB.lean`](Papers/arxiv_2203_09972/ModelGRAndGB.lean):
  - **Model GR** (Gradient + Rational, Subsection 2.1): Boundary polynomials `R_GR1`, `R_GR2`, Theorem 1 (`isLocallyStable1DAt_stepGR1D_iff`), Theorem 2 (`isLocallyStable1DAt_linStepGR1D_iff`), and Proposition 1 strict inclusion `linGR_stable_ssubset_quadGR_stable` ($4 < c_1 \vee 3 < c_2$).
  - **Model GB** (Gradient + Best-Response, Subsection 2.2): Boundary polynomials `R_GB1`, `R_GB2`, `R_GB3`, Theorem 3 (`isLocallyStableAt_stepGB_iff`), Proposition 2 (`isLocallyStableAt_linStepGB_iff`), and Proposition 3 strict inclusion `linGB_stable_ssubset_quadGB_stable` ($13 < c_1 \vee 7 < c_2$).
- [`ModelGLAndGA.lean`](Papers/arxiv_2203_09972/ModelGLAndGA.lean):
  - **Model GL** (Gradient + Local Monopolistic Approximation, Subsection 2.3): Boundary polynomials `R_GL1`, `R_GL2`, `R_GL3`, Theorem 4 (`isLocallyStableAt_stepGL_iff`), Proposition 4 (`isLocallyStableAt_linStepGL_iff`), and Proposition 5 large-cost non-inclusion `not_linGL_stable_subset_quadGL_stable_large_costs` ($c_1, c_2 > 10^{100}$).
  - **Model GA** (Gradient + Adaptive, Subsection 2.4): Boundary polynomials `R_GA1`, `R_GA2`, `R_GA3`, Theorem 5 (`isLocallyStableAt_stepGA_iff`), adjusted Theorem 6 (`isLocallyStableAt_linStepGA_iff`), and genuine-carrier counterexample `erratum_linGA_counterexample` (and note on duplicated Proposition 6).
- [`ModelGGAndErrata.lean`](Papers/arxiv_2203_09972/ModelGGAndErrata.lean):
  - **Model GG** (Gradient + Gradient, Subsection 2.5): Boundary polynomials `R_GG1`, `R_GG2`, `R_GG3`, `R_GG4`, Theorem 7 (`isLocallyStableAt_stepGG_iff`, `isLocallyStableAt_stepGG_of_R_GG`), adjusted Theorem 8 (`isLocallyStableAt_linStepGG_iff`), adjusted Proposition 7 and duplicated Proposition 6 (`linGG_equalGain_ssubset_quadGG`), Proposition 8 (`not_linGG_stable_subset_quadGG_stable_large_costs`), and genuine-carrier counterexamples `erratum_linGG_counterexample` and `erratum_prop2_6_equalGain_counterexample`.
- `## Formalization Notes`: Detailed documentation of the sign, bound, and typographical adjustments in `arXiv:2203.09972v1` together with formalized counterexamples and sharp statements.

## Scope

Numerical simulation plots and bifurcation diagrams in Section 3 of the preprint are descriptive illustrations without numbered theorem, proposition, or lemma statements and are out of scope.
