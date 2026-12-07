# Uniformly Optimal Search Plans (`arXiv:2206.06450v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Liang Hong (2022), *"On several properties of uniformly optimal search plans"* (`arXiv:2206.06450v2`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Formalization Notes

### Statement and Formula Discrepancies (`arXiv:2206.06450v2`)

This note documents minor mathematical and typographical discrepancies identified during the Lean 4 formalization of Liang Hong (2022), *"On several properties of uniformly optimal search plans"* (`arXiv:2206.06450v2`, compiled source `MOR2022-035_Rv1.tex`, lines 1–600). Each item cites the exact compiled source location, explains the discrepancy, and identifies the corresponding compiling Lean counterexample and sharp amended theorem in `namespace Papers.arxiv_2206_06450`.

### 1. Theorem 3.1: Exhaustiveness Hypothesis on Regular Detection Functions

- **Source location**: `arXiv:2206.06450v2`, Section 3, Theorem 3.1 (`MOR2022-035_Rv1.tex`, lines 235–254).
- **Note**: Theorem 3.1 states that if $\pi$ is continuous, $d$ is regular, and $\lim_{T \to \infty} E(T) = \infty$, then $\lim_{T \to \infty} P[\varphi^\star(\cdot, T)] = 1$. At line 250–251 of the proof, the evaluation $\int_X d(x, q_x^{-1}(Q^{-1}(\lim_{T \to \infty} E(T))))\,\pi(x)\,dx = 1$ tacitly assumes that $d$ is *exhaustive* ($\lim_{y \to \infty} d(x, y) = 1$ for $x \in X$), which holds for exponential detection $d(x, y) = 1 - e^{-\alpha y}$ ($\alpha > 0$) but is not implied by regularity ($d(x, 0) = 0$ and $\partial_y d(x, y)$ continuous, positive, and strictly decreasing).
- **Lean counterexample**: `Papers.arxiv_2206_06450.counterexample_theorem_3_1` in `Counterexamples.lean` takes $X = \mathbb{R}$, standard normal density $\pi(x) = (2\pi)^{-1/2} e^{-x^2/2}$, linear effort $E(t) = t$, and regular detection $d(x, y) = \frac{1}{2}(1 - e^{-y})$, proving $P[\varphi^\star(\cdot, T)] \le 1/2$ for all $T$ and $\neg \lim_{T \to \infty} P[\varphi^\star(\cdot, T)] = 1$.
- **Formalized statement**: `Papers.arxiv_2206_06450.theorem_3_1` (adding `Optimization.IsExhaustiveDetection X d`) and `Papers.arxiv_2206_06450.theorem_3_1_expDetection` (for homogeneous exponential detection `Optimization.expDetection α` with `α > 0`, where exhaustiveness holds automatically).

### 2. Theorem 3.2(i): Scaling Factor and Normalization Denominator of the Posterior Plateau

- **Source location**: `arXiv:2206.06450v2`, Section 3, Theorem 3.2(i) (`MOR2022-035_Rv1.tex`, line 268).
- **Note**: For $d(x, y) = 1 - e^{-\alpha y}$ ($\alpha > 0$), the statement writes that the posterior density $\pi_T$ equals $Q^{-1}(E(T))$ on $D_T = \{x \mid Q^{-1}(E(T)) \le q_x(0)\}$. By the definition of $\pi_T$ at line 258 and the numerator calculation at line 293, the unnormalized numerator on $D_T$ is $[1 - d(x, \varphi^\star(x, T))]\pi(x) = Q^{-1}(E(T))/\alpha$, so the normalized posterior density on $D_T$ is
  \[
    \pi_T(x) = \frac{Q^{-1}(E(T)) / \alpha}{\int_X [1 - d(y, \varphi^\star(y, T))]\pi(y)\,dy},
  \]
  which is spatially constant on $D_T$ but differs from $Q^{-1}(E(T))$ whenever $\alpha Z_T \ne 1$.
- **Lean counterexample**: `Papers.arxiv_2206_06450.counterexample_theorem_3_2_i` in `Counterexamples.lean` uses the bivariate circular normal density `circularNormalPDF 1` on $\mathbb{R}^2$ with $\alpha = 1$ and $E(t) = \pi t$ at $T = 1$ and $x_0 = (0, 0) \in D_1$, proving $\pi_1(0, 0) = \frac{1}{4\pi} \ne \frac{e^{-1}}{2\pi} = Q^{-1}(E(1))$.
- **Formalized statement**: `Papers.arxiv_2206_06450.theorem_3_2_i`, `Papers.arxiv_2206_06450.theorem_3_2_i_one_sub`, and `Papers.arxiv_2206_06450.theorem_3_2_i_const` in `Properties.lean`.

### 3. Theorem 3.2(ii): Non-Uniformity of the Prior Outside the Searched Region

- **Source location**: `arXiv:2206.06450v2`, Section 3, Theorem 3.2(ii) (`MOR2022-035_Rv1.tex`, line 269).
- **Note**: Theorem 3.2(ii) states that if $d$ is regular and $\pi$ is non-uniform on $X$, then $\pi_T$ is not constant outside $D_T$. Since $\pi_T(x) = \pi(x)/Z_T$ for $x \in X \setminus D_T$, $\pi_T$ is non-constant on $X \setminus D_T$ if and only if $\pi$ is non-constant on $X \setminus D_T$ itself; if $\pi$ varies only inside $D_T$ while remaining constant on $X \setminus D_T$, then $\pi_T$ is constant on $X \setminus D_T$ even when $X$ is connected and $\pi$ is continuous and non-uniform on $X$.
- **Lean counterexample**: `Papers.arxiv_2206_06450.counterexample_theorem_3_2_ii` in `Counterexamples.lean` constructs a continuous piecewise-linear non-uniform density on $[0, 1]$ that equals $3/4$ on $[0, 1/2]$ and $2x - 1/4$ on $[1/2, 1]$, with regular detection $d(x, y) = 1 - e^{-(1 + x)y}$, proving that $X \setminus D_1$ is nonempty and $\pi_1$ is constant on $X \setminus D_1$.
- **Formalized statement**: `Papers.arxiv_2206_06450.theorem_3_2_ii_iff` (exact equivalence with non-constancy of $\pi$ on $X \setminus D_T$), `Papers.arxiv_2206_06450.theorem_3_2_ii_of_nonconst_compl`, and `Papers.arxiv_2206_06450.theorem_3_2_ii_connected` (sufficient geometric condition when $X$ is preconnected with $\mu(X) = \infty$, $\pi$ is continuous and non-constant on $X$, and $d$ is homogeneous exponential).

### 4. Theorem 3.3: Unbounded Effort and Infinite Positive-Support Measure Hypotheses

- **Source location**: `arXiv:2206.06450v2`, Section 3, Theorem 3.3 (`MOR2022-035_Rv1.tex`, lines 312–315).
- **Note**: The statement of Theorem 3.3 assumes $\mu(X) = \infty$, continuous PDF $\pi$, and $d(x, y) = 1 - e^{-\alpha y}$ ($\alpha > 0$), omitting two conditions needed for $\lim_{T \to \infty} \pi_T(x) = 0$:
  1. Unbounded cumulative effort $\lim_{T \to \infty} E(T) = \infty$ (used in the proof at line 347 to deduce $\lim_{T \to \infty} Q^{-1}(E(T)) = 0$).
  2. Infinite measure of the positive-density locus $\mu(\{x \in X \mid \pi(x) > 0\}) = \infty$ (rather than $\mu(X) = \infty$ alone, since $D_T \subseteq \{x \in X \mid \pi(x) > 0\}$ whenever $E(T) > 0$).
- **Lean counterexamples**:
  - `Papers.arxiv_2206_06450.counterexample_theorem_3_3_support` in `Counterexamples.lean` takes $X = \mathbb{R}$ ($\mu(X) = \infty$), $E(t) = t$, and the compactly supported tent density $\pi(x) = \max(0, 1 - |x|)$, proving $\pi_T(0) \ge 1/2$ for all $T > 0$.
  - `Papers.arxiv_2206_06450.counterexample_theorem_3_3_budget` in `Counterexamples.lean` takes $X = \mathbb{R}$, the everywhere-positive Laplace density $\pi(x) = \frac{1}{2} e^{-|x|}$, and bounded effort $E(t) = 1 - e^{-t}$, proving $\liminf_{T \to \infty} \pi_T(0) > 0$.
- **Formalized statement**: `Papers.arxiv_2206_06450.theorem_3_3_flattening_max`, `theorem_3_3_plateau_antitone`, `theorem_3_3_spreading`, `theorem_3_3_searchedRegion_tendsto_top`, `theorem_3_3_uniform_bound`, and `theorem_3_3_vanishing` in `Properties.lean`.

### 5. Section 4, Example 1: Exponent in the Closed-Form Detection Probability

- **Source location**: `arXiv:2206.06450v2`, Section 4, Example 1 (`MOR2022-035_Rv1.tex`, line 485).
- **Note**: Evaluating $\int_{D_T} [1 - e^{-(6WvT)^{1/3} + (x_1 + x_2)}] e^{-(x_1 + x_2)}\,dx_1\,dx_2$ yields
  \[
    P[\varphi^\star(\cdot, T)] = 1 - e^{-(6WvT)^{1/3}} - (6WvT)^{1/3} e^{-(6WvT)^{1/3}} - \frac{1}{2}(6WvT)^{2/3} e^{-(6WvT)^{1/3}}.
  \]
  Line 485 prints the final exponential factor as $e^{-(6WvT)^{2/3}}$ instead of $e^{-(6WvT)^{1/3}}$.
- **Lean counterexamples**: `Papers.arxiv_2206_06450.ex1_detectionProb_lt_paper_typo`, `Papers.arxiv_2206_06450.ex1_detectionProb_paper_typo_ne`, and `Papers.arxiv_2206_06450.ex1_detectionProb_paper_typo_witness` (`W = 1`, `v = 5`, `T = 10`) in `Example.lean`.
- **Formalized statement**: `Papers.arxiv_2206_06450.ex1_detectionProb_eq` in `Example.lean`.

### 6. Section 4, Example 1: Exponential Shift in the Posterior Density Outside $D_T$

- **Source location**: `arXiv:2206.06450v2`, Section 4, Example 1 (`MOR2022-035_Rv1.tex`, line 501).
- **Note**: For $x_1 > 0$, $x_2 > 0$, and $x_1 + x_2 > (6WvT)^{1/3}$, dividing the unnormalized numerator $[1 - d(x, \varphi^\star(x, T))]\pi(x) = e^{-(x_1 + x_2)}$ by the non-detection denominator $Z_T = (1 + (6WvT)^{1/3} + \frac{1}{2}(6WvT)^{2/3}) e^{-(6WvT)^{1/3}}$ cancels $e^{-(6WvT)^{1/3}}$, yielding
  \[
    \pi_T(x_1, x_2) = \frac{e^{-(x_1 + x_2 - (6WvT)^{1/3})}}{1 + (6WvT)^{1/3} + \frac{1}{2}(6WvT)^{2/3}},
  \]
  whereas line 501 writes $e^{-(x_1 + x_2)}$ in the numerator.
- **Lean counterexamples**: `Papers.arxiv_2206_06450.ex1_posteriorDensity_paper_typo_lt`, `Papers.arxiv_2206_06450.ex1_posteriorDensity_paper_typo_ne`, and `Papers.arxiv_2206_06450.ex1_posteriorDensity_paper_typo_witness` (`W = 1`, `v = 5`, `T = 10`, `x = (4, 4)`) in `Example.lean`.
- **Formalized statement**: `Papers.arxiv_2206_06450.ex1_posteriorDensity_eq` in `Example.lean`.

### 7. Remark after Theorem 3.3: Finite-Time Normalization Denominator and Origin Closure

- **Source location**: `arXiv:2206.06450v2`, Section 3, Remark after Theorem 3.3 (`MOR2022-035_Rv1.tex`, lines 354–369).
- **Note**: While the Remark rightly observes that Theorem 3.3 fails for the regular quadratic-rate detection function $d(x, y) = 1 - e^{-x^2 y}$ (`Papers.arxiv_2206_06450.remark_3_3_regular_nonvanishing`), its justification writes
  \[
    \pi_T(x) = \frac{Q^{-1}(E(T))/x^2}{\int_X Q^{-1}(E(T))/x^2\,dx} = \frac{1/x^2}{\int_X 1/x^2\,dx}
  \]
  for all $T > 0$ (and concludes $\pi_T(x) = 0$ if $X$ contains $0$, or a positive constant in $T$ otherwise):
  1. For $x \in X \setminus D_T$, the unnormalized numerator is $\pi(x) < Q^{-1}(E(T))/x^2$ rather than $Q^{-1}(E(T))/x^2$. Hence whenever $X \setminus D_T$ has positive measure at finite $T > 0$, $Z_T < Q^{-1}(E(T)) \int_X x^{-2}\,dx$ and $\pi_T(x)$ strictly exceeds $(1/x^2) / \int_X y^{-2}\,dy$.
  2. When $X = (0, \infty)$ (whose closure contains $0$, so $\int_X x^{-2}\,dx = \infty$), $\pi_T(x) > 0$ for every $T > 0$ and $x \in D_T$ rather than $0$; moreover, if $0 \in X$ itself, $\partial_y d(0, y) = 0$ fails the strict positivity condition of regularity.
- **Lean theorems**: `Papers.arxiv_2206_06450.remark_3_3_regular_nonvanishing`, `Papers.arxiv_2206_06450.remark_3_3_finite_T_strict_gt`, and `Papers.arxiv_2206_06450.remark_3_3_origin_closure_pos` in `Remarks.lean`.

## Source & Attribution

- **Title**: *On several properties of uniformly optimal search plans*
- **Author(s)**: Liang Hong
- **Copyright**: Copyright © 2022 Liang Hong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.06450 (`arXiv:2206.06450v2`); arXiv stat.AP (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Overview

This formalization covers all mathematical definitions, propositions, theorems, remarks, and worked examples in the compiled manuscript `MOR2022-035_Rv1.tex` (`arXiv:2206.06450v2`, lines 1–600 up to `\end{document}`):

1. **Stationary-Target Optimal Search & Stone's Characterization (Section 2)**:
   - General measure-theoretic definitions of target probability densities (`Optimization.IsTargetPDF`), effort allocations (`Optimization.IsAllocation`), linear effort cost (`Optimization.allocationCost`), detection probability (`Optimization.detectionProb`), search plans (`Optimization.IsSearchPlan`), budget classes (`Optimization.IsBudgetSearchPlan`), uniform optimality (`Optimization.IsUniformlyOptimal`), regular and exhaustive detection functions (`Optimization.IsRegularDetection`, `Optimization.IsExhaustiveDetection`), marginal attractiveness (`Optimization.marginalAttractiveness`, `Optimization.invMarginalAttractiveness`), total effort (`Optimization.totalEffort`, `Optimization.invTotalEffort`), Stone search plans (`Optimization.stoneSearchPlan`), searched regions (`Optimization.searchedRegion`), Bayesian posterior target densities (`Optimization.posteriorDenom`, `Optimization.posteriorDensity`), and additional effort density (`Optimization.additionalEffort`) are proved in `PaperLib/Optimization/OptimalSearch/Defs.lean` and `PaperLib/Optimization/OptimalSearch/Stone.lean`.
   - Specialization to measurable subsets `X ⊆ EuclideanSpace ℝ (Fin n)` with Lebesgue measure (`stoneTheorem21_uniformlyOptimal`, `stoneTheorem21_formula`).
2. **Circular Normal & Exponential Detection Baseline (Section 3 Warmup)**:
   - Closed-form expressions for the bivariate circular normal target density (`circularNormalPDF`), total effort `Q(λ)` (`circularNormal_totalEffort_eq`), generalized inverse `Q⁻¹(B)` (`circularNormal_invTotalEffort_eq`), Stone uniformly optimal search plan (`circularNormal_stoneSearchPlan_eq`), detection probability (`circularNormal_detectionProb_eq`), non-detection denominator (`circularNormal_posteriorDenom_eq`), Bayesian posterior target density (`circularNormal_posteriorDensity_eq`), and additional effort density (`circularNormal_additionalEffort_eq`).
3. **Four General Properties of Uniformly Optimal Search Plans (Section 3)**:
   - **Theorem 3.1 (`theorem_3_1`, `theorem_3_1_expDetection`)**: Asymptotic certainty of detection `P[φ⋆(·, T)] → 1` as `T → ∞` under regular and exhaustive detection with unbounded cumulative effort `E(T) → ∞`.
   - **Theorem 3.2 (`theorem_3_2_i`, `theorem_3_2_i_one_sub`, `theorem_3_2_i_const`, `theorem_3_2_ii_iff`, `theorem_3_2_ii_of_nonconst_compl`, `theorem_3_2_ii_connected`)**: Spatial constancy of the normalized posterior density `π_T` on the searched region `D_T` for homogeneous exponential detection, and spatial non-constancy of `π_T` on the unsearched complement `X \ D_T` whenever `π` is non-constant on `X \ D_T` (in particular, when `X` is preconnected of infinite Lebesgue measure and `π` is continuous and non-constant on `X`).
   - **Theorem 3.3 (`theorem_3_3_flattening_max`, `theorem_3_3_plateau_antitone`, `theorem_3_3_spreading`, `theorem_3_3_searchedRegion_tendsto_top`, `theorem_3_3_uniform_bound`, `theorem_3_3_vanishing`)**: Flattening (global maximum on `D_T` and monotone decay of the plateau height), spreading (`D_{T₁} ⊆ D_{T₂}` and `volume D_T → ⊤`), uniform upper bound `π_T(x) ≤ (volume D_T)⁻¹`, and pointwise vanishing `π_T(x) → 0` as `T → ∞` under infinite positive-support measure and `E(T) → ∞`.
   - **Theorem 3.4 (`theorem_3_4`, `theorem_3_4_const`, `theorem_3_4_pieces`)**: Spatial uniformity of additional effort `φ⋆_T(x, t)` across `D_T` and full three-piece decomposition across `D_T`, `D_{T + t} \ D_T`, and `X \ D_{T + t}` under homogeneous exponential detection.
4. **Regular-Detection Counterexample Remarks & Sharpness Witnesses (Section 3)**:
   - Inhomogeneous quadratic-rate regular detection `d(x, y) = 1 - exp(-x₁² y)` (`remark_3_2_i_posterior_formula`, `remark_3_2_i_nonconst_on_searched`, `remark_3_3_regular_nonvanishing`, `remark_3_3_finite_T_strict_gt`, `remark_3_3_origin_closure_pos`, `remark_3_4_additionalEffort_formula`, `remark_3_4_nonconst_on_searched`, `remark_3_4_regular_pieces`, `remark_3_4_quadRate_pieces`).
   - Explicit boundary counterexamples demonstrating sharpness of the hypotheses in Theorems 3.1, 3.2, and 3.3 (`counterexample_theorem_3_1`, `counterexample_theorem_3_2_i`, `counterexample_theorem_3_2_ii`, `counterexample_theorem_3_3_support`, `counterexample_theorem_3_3_budget`), plus the unconditional `Fin 2` joint-hypothesis witness `circularNormal_properties_witness`.
5. **First-Quadrant Exponential Target Worked Example (Section 4, Example 1)**:
   - Closed-form total effort, generalized inverse, uniformly optimal search plan (Equation (1)), detection probability, searched region volume, complement prior integral, Bayesian posterior density, additional effort density, parameter specializations for `W = 1`, `v = 5`, and `T ∈ {10, 50}` (Figures 1 and 2), and disproofs of the Section 4 closed-form typographical discrepancies (`ex1_detectionProb_lt_paper_typo`, `ex1_detectionProb_paper_typo_ne`, `ex1_detectionProb_paper_typo_witness`, `ex1_posteriorDensity_paper_typo_lt`, `ex1_posteriorDensity_paper_typo_ne`, `ex1_posteriorDensity_paper_typo_witness`; see `## Formalization Notes`).

## Module Map

- [`Papers/arxiv-2206.06450.lean`](Papers/arxiv_2206_06450/): Top-level module re-exporting all formalization modules under `namespace Papers.arxiv_2206_06450`.
- [`Papers/arxiv-2206.06450/Setup.lean`](Papers/arxiv_2206_06450/Setup.lean): Euclidean measure-preserving coordinate equivalences (`euclideanFin1Equiv`, `euclideanFin2Equiv`), Stone's optimality specialization on `EuclideanSpace ℝ (Fin n)`, and the Section 3 circular normal baseline.
- [`Papers/arxiv-2206.06450/Properties.lean`](Papers/arxiv_2206_06450/Properties.lean): General properties of uniformly optimal search plans (Theorems 3.1–3.4).
- [`Papers/arxiv-2206.06450/Remarks.lean`](Papers/arxiv_2206_06450/Remarks.lean): Section 3 regular-detection remarks (`d(x, y) = 1 - exp(-x₁² y)`) showing failure of Theorems 3.2(i), 3.3, and 3.4 beyond homogeneous exponential detection, together with `circularNormal_properties_witness`.
- [`Papers/arxiv-2206.06450/Example.lean`](Papers/arxiv_2206_06450/Example.lean): Section 4 worked example (`π(x₁, x₂) = exp(-(x₁ + x₂))` on the open first quadrant), plotted specializations for `W = 1`, `v = 5`, `T ∈ {10, 50}`, and disproofs of the Section 4 formula typos.
- [`Papers/arxiv-2206.06450/Counterexamples.lean`](Papers/arxiv_2206_06450/Counterexamples.lean): Explicit Lean counterexamples demonstrating sharpness of the hypotheses in Theorems 3.1, 3.2(i)–(ii), and 3.3.
- [Formalization Notes](#formalization-notes): Documentation of statement and formula discrepancies in `arXiv:2206.06450v2` together with compiling counterexamples and sharp amended formulations.
