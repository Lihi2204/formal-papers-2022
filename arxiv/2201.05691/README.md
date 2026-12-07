# Fixed Point Theorems in Controlled Rectangular Metric Spaces

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record verified statement discrepancies and typographical notes in Mohamed Rossafi and Abdelkarim Kari, *Fixed point theorems in controlled rectangular metric spaces* (`arXiv:2201.05691`, `main.tex`), together with formal Lean witnesses verifying each repair.

### 1. Lemma 2.6 (`main.tex`, lines 173–181): Argument-order typo in limit hypothesis

- **Note**: Line 178 writes $\lim_{n \to \infty} \alpha(x_n, x)$ and $\lim_{n \to \infty} \alpha(x, x_n)$ alongside $\lim_{n, m \to \infty,\, n \ne m} \alpha(x_n, x_m)$, whereas the proof at line 187 uses $\alpha(x_{n+1}, y)$ (so $\lim_{n \to \infty} \alpha(x_n, y)$ is required when $\alpha$ is not symmetric).
- **Formalization**: `Papers.arxiv_2201_05691.cauchy_limit_unique` states the hypotheses $\lim_{n \to \infty} \alpha(x, x_n)$, $\lim_{n \to \infty} \alpha(x_n, y)$, and $\lim_{n, m \to \infty,\, n \ne m} \alpha(x_n, x_m)$.

### 2. Theorem 2.7 (`main.tex`, lines 192–206): Omitted completeness hypothesis and notation typos

- **Note**:
  1. Line 193 introduces $(X, d)$ as *"a controlled rectangular metric space"* without explicitly stating completeness in the theorem statement, although the proof at line 419 explicitly invokes completeness (*"in the complete controlled rectangular metric space $(X, d)$"*).
  2. Line 195 omits the distance symbol $d$ on the right-hand side of the implication (`(Ty,Tx) \le k d(x,y)` instead of `d(Ty,Tx) \le k d(x,y)`).
  3. Line 199 writes $\lim_{i \to \infty} \sup_{m \ge 1} \dots < 1/k^2$, whereas the proof (lines 327, 410) and Theorems 2.8–2.10 (lines 457, 546, 645) write $\sup_{m \ge 1} \lim_{i \to \infty} \dots < 1/k^2$.
- **Formalization & Counterexample**:
  - `Papers.arxiv_2201_05691.banach_controlled_rectangular_fixedPt` includes `RectangularMetric.IsComplete d`, while `RectangularMetric.IsControlledRectangularMetric.existsUnique_fixedPt_of_banach_offDiag` also covers the weaker off-diagonal limit regime $L_{\mathrm{diag}} < 1 / k^2$ implied by both limit-supremum and supremum-limit conditions.
  - `Papers.arxiv_2201_05691.exists_incomplete_controlledRectangularMetric_banach_no_fixedPt` proves that on the incomplete space $X = (0, 1)$ with Euclidean metric and $\alpha \equiv 1$, the map $T(x) = x / 2$ satisfies every non-completeness hypothesis of Theorem 2.7 ($k = 1/2$, $x_0 = 1/2$) yet has no fixed point in $(0, 1)$.

### 3. Theorem 2.8 (`main.tex`, lines 449–467): Redundant weight-ratio condition

- **Note**: Line 457 repeats the weight-ratio inequality with bound $1/k^2$, which is automatically implied by off-diagonal convergence of $\alpha(x_n, x_m)$ together with $\lim_{n \to \infty} \alpha(Tx_n, Tx) < 1/k$ (since $1/k < 1/k^2$ for $0 < k < 1/2$).
- **Formalization**: `Papers.arxiv_2201_05691.kannan_controlled_rectangular_fixedPt` proves existence and uniqueness of the fixed point without requiring the redundant supremum condition.

### 4. Theorem 2.9 (`main.tex`, lines 538–557): Parameter typo and redundant limit hypothesis

- **Note**:
  1. Line 546 prints the upper bound `< 1/k^2` instead of `< 1/\lambda^2` (where the contraction constant is denoted $\lambda$ at line 540).
  2. Line 553 already states $\lim_{n \to \infty} \alpha(x_n, T^2 x_n) < 1/\lambda$ (used in the proof at line 603 to ensure $1 - \lambda \alpha(x_n, x_{n+2}) > 0$ in the limit) and line 554 states $\lim_{n \to \infty} \alpha(Tx_n, Tx) < 1/\lambda$; the additional condition $\lim_{n \to \infty} \alpha(Tx, Tx_n) < 1/\lambda$ at line 554 is not used in the proof and is redundant.
- **Formalization**: `Papers.arxiv_2201_05691.reich_controlled_rectangular_fixedPt` formalizes the regime $\lim_{n \to \infty} \alpha(x_n, T^2 x_n) < 1/\lambda$ and $\lim_{n \to \infty} \alpha(Tx_n, Tx) < 1/\lambda$, and `Papers.arxiv_2201_05691.reich_controlled_rectangular_fixedPt_supLim` formalizes the supremum-limit regime `< 1/\lambda^2`.

### 5. Theorem 2.10 (`main.tex`, lines 637–656): Additive versus multiplicative numerator in the rational contraction

- **Note**: Line 641 prints an additive numerator
  $$d(Tx, Ty) \le \lambda d(x, y) + \beta \frac{d(x, Tx) + d(y, Ty)}{1 + d(x, y)},$$
  whereas every step of the proof (lines 671, 692, 717, 728) uses the standard Dass–Gupta / Fisher product numerator $d(x, Tx)\,d(y, Ty)$.
- **Formalization & Counterexample**:
  - `Papers.arxiv_2201_05691.fisher_controlled_rectangular_fixedPt` and `Papers.arxiv_2201_05691.fisher_controlled_rectangular_fixedPt_supLim` formalize Theorem 2.10 with the multiplicative numerator $d(x, Tx)\,d(y, Ty)$ from the proof.
  - `Papers.arxiv_2201_05691.exists_additive_fisher_no_fixedPt` proves that with the additive numerator printed at line 641, the involution $T(x) = \neg x$ on the two-point discrete metric space $X = \mathrm{Bool}$ with $d(x, y) = 1/4$ ($x \ne y$) and $\alpha \equiv 1$ satisfies the inequality with $\lambda = 1/4$ and $\beta = 1/2$ ($\lambda + \beta = 3/4 < 1$, since $1/4 \le 21/80$) yet admits no fixed point.

### 6. Example 2.11 (`main.tex`, lines 732–839): Domain element $1/6$, controlled-metric claim, and intermediate contraction bound

- **Discrepancies**:
  1. **Domain index $n = 6$ (`main.tex`, line 733 vs. lines 747–748, 764–766)**: Line 733 defines $A = \{1/n : n \in \{2, 3, 4, 5\}\}$, omitting $n = 6$, whereas lines 747–748 and 764–766 explicitly define and use $d(1/3, 1/6)$, $d(1/4, 1/6)$, $d(1/5, 1/6)$, and $\alpha(1/4, 1/6)$. `Papers.arxiv_2201_05691.Ex211Space` includes $1/6$ ($A = \{1/2, 1/3, 1/4, 1/5, 1/6\}$).
  2. **Controlled-metric separation claim (`main.tex`, line 765)**: Item (2) asserts that $(X, d)$ is not a controlled metric space for $\alpha$, writing
     $$d(1/5, 1/6) = 0.36 > 0.3033 = \alpha(1/5, 1/4)\,d(1/5, 1/4) + \alpha(1/4, 1/6)\,d(1/4, 1/6).$$
     However, $\alpha(1/5, 1/4) = \alpha(1/4, 1/6) = 3$, $d(1/5, 1/4) = 0.04$, and $d(1/4, 1/6) = 0.09$, so the right-hand side equals $3 \cdot 0.04 + 3 \cdot 0.09 = 0.39 > 0.36$. In fact, `Papers.arxiv_2201_05691.isControlledMetric_ex211Dist` proves that `(Ex211Space, ex211Alpha, ex211Dist)` satisfies the controlled triangle inequality $d(x, y) \le \alpha(x, z)\,d(x, z) + \alpha(z, y)\,d(z, y)$ for all $x, y, z \in X$ (while items (1) and (3) are verified in `not_triangle_ex211Dist` and `not_isRectangularMetric_ex211Dist`).
  3. **Intermediate inequality in Case 2 (`main.tex`, lines 808–809)**: Lines 808–809 bound $(\sqrt{2} - 1)^2 \le \frac{1}{2}(x - 1/3)^2 \le \frac{1}{2}(x - y)^2$ for all $x \in [1, 2]$ and $y \in A$, which fails when $y = 1/2$ (since $x - 1/2 < x - 1/3$, and $(\sqrt{2} - 1)^2 = 3 - 2\sqrt{2} > 1/8 = \frac{1}{2}(1 - 1/2)^2$). Moreover, lines 813 and 819 write `k.d(y,Ty))` instead of `k.d(x,y)`. `Papers.arxiv_2201_05691.ex211Map_contraction` proves the true inequality $d(Tx, Ty) \le \frac{1}{2} d(x, y)$ for all $x \in [1, 2]$ and $y \in A$ via $(\sqrt{x} - 1)^2 \le (x - 1)^2 / 4 \le (x - 1/2)^2 / 2 \le (x - y)^2 / 2$.

## Source & Attribution

- **Title**: *Fixed point theorems in controlled rectangular metric spaces*
- **Author(s)**: Mohamed Rossafi, Abdelkarim Kari
- **Copyright**: Copyright © 2022 Mohamed Rossafi, Abdelkarim Kari (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.05691 (`arXiv:2201.05691v1`); arXiv math.GN (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, remarks, lemmas, propositions, theorems, and explicit examples in the compiled preprint (`main.tex`, `arXiv:2201.05691`, Sections 1–2) are formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero non-standard axioms.

The general definitions and contractive fixed-point theory of controlled rectangular metric spaces are built on top of `PaperLib.Topology.RectangularMetricSpace.Basic`, `PaperLib.Topology.RectangularMetricSpace.Controlled`, and `PaperLib.Topology.RectangularMetricSpace.ControlledContraction`.

## Module Overview

- [`Papers/arxiv_2201_05691.lean`](Papers/arxiv_2201_05691/): Root export module re-exporting all formalizations in `Papers.arxiv_2201_05691`.
- [`Papers/arxiv_2201_05691/FixedPoints.lean`](Papers/arxiv_2201_05691/FixedPoints.lean):
  - Banach contraction principle (`Papers.arxiv_2201_05691.banach_contraction_principle`)
  - Uniqueness of Cauchy limits (`Papers.arxiv_2201_05691.cauchy_limit_unique`)
  - Banach-type contractive fixed-point theorem (`Papers.arxiv_2201_05691.banach_controlled_rectangular_fixedPt`) and completeness-necessity counterexample (`Papers.arxiv_2201_05691.exists_incomplete_controlledRectangularMetric_banach_no_fixedPt`)
  - Kannan-type contractive fixed-point theorem (`Papers.arxiv_2201_05691.kannan_controlled_rectangular_fixedPt`)
  - Reich-type contractive fixed-point theorems (`Papers.arxiv_2201_05691.reich_controlled_rectangular_fixedPt`, `Papers.arxiv_2201_05691.reich_controlled_rectangular_fixedPt_supLim`)
  - Dass–Gupta / Fisher rational contractive fixed-point theorems (`Papers.arxiv_2201_05691.fisher_controlled_rectangular_fixedPt`, `Papers.arxiv_2201_05691.fisher_controlled_rectangular_fixedPt_supLim`) and additive-numerator counterexample (`Papers.arxiv_2201_05691.exists_additive_fisher_no_fixedPt`)
- [`Papers/arxiv_2201_05691/Examples.lean`](Papers/arxiv_2201_05691/Examples.lean):
  - Finite extended rectangular $b$-metric space on $\{1, 2, 3, 4, 5\}$ (`Papers.arxiv_2201_05691.isExtendedRectangularBMetric_asimDist`)
  - Separation witnesses between controlled rectangular metric spaces and extended rectangular $b$-metric spaces (`Papers.arxiv_2201_05691.isControlledRectangularMetric_ex23Dist`, `Papers.arxiv_2201_05691.not_isExtendedRectangularBMetric_ex23Dist`, `Papers.arxiv_2201_05691.isExtendedRectangularBMetric_modifiedAsimDist`, `Papers.arxiv_2201_05691.not_isControlledRectangularMetric_modifiedAsimDist`)
  - Complete controlled rectangular metric space on $A \cup [1, 2]$ and contractive square-root mapping (`Papers.arxiv_2201_05691.isControlledRectangularMetric_ex211Dist`, `Papers.arxiv_2201_05691.isComplete_ex211Dist`, `Papers.arxiv_2201_05691.isControlledMetric_ex211Dist`, `Papers.arxiv_2201_05691.ex211Map_contraction`, `Papers.arxiv_2201_05691.existsUnique_fixedPt_ex211Map`)

## Source-to-Lean Correspondence

| Paper item (`main.tex`) | Lean declaration(s) |
|:--- |:--- |
| Section 1, Theorem 1.1 (lines 57–64) | `Papers.arxiv_2201_05691.banach_contraction_principle` |
| Section 1, Definition 1.2 (lines 68–76) | `RectangularMetric.IsRectangularMetric` |
| Section 1, Definition 1.3 (lines 78–88) | `RectangularMetric.IsExtendedRectangularBMetric` |
| Section 1, Example 1.4 (lines 89–105) | `Papers.arxiv_2201_05691.asimTheta`, `Papers.arxiv_2201_05691.asimDist`, `Papers.arxiv_2201_05691.isExtendedRectangularBMetric_asimDist` |
| Section 2, Definition 2.1 & Remark 2.2 (lines 109–122) | `RectangularMetric.IsControlledRectangularMetric`, `RectangularMetric.isControlledRectangularMetric_const_iff` |
| Section 2, Example 2.3 (lines 123–153) | `Papers.arxiv_2201_05691.ex23Alpha`, `Papers.arxiv_2201_05691.ex23Dist`, `Papers.arxiv_2201_05691.isControlledRectangularMetric_ex23Dist`, `Papers.arxiv_2201_05691.not_isExtendedRectangularBMetric_ex23Dist` |
| Section 2, Modified Example 1.4 (lines 154–159) | `Papers.arxiv_2201_05691.modifiedAsimDist`, `Papers.arxiv_2201_05691.isExtendedRectangularBMetric_modifiedAsimDist`, `Papers.arxiv_2201_05691.not_isControlledRectangularMetric_modifiedAsimDist` |
| Section 2, Definitions 2.4–2.5 (lines 162–172) | `RectangularMetric.ConvergesTo`, `RectangularMetric.IsCauchySeq`, `RectangularMetric.IsComplete` |
| Section 2, Lemma 2.6 (lines 173–181) | `Papers.arxiv_2201_05691.cauchy_limit_unique` |
| Section 2, Theorem 2.7 (lines 192–206) | `Papers.arxiv_2201_05691.banach_controlled_rectangular_fixedPt` |
| Section 2, Theorem 2.8 (lines 449–467) | `Papers.arxiv_2201_05691.kannan_controlled_rectangular_fixedPt` |
| Section 2, Theorem 2.9 (lines 538–557) | `Papers.arxiv_2201_05691.reich_controlled_rectangular_fixedPt`, `Papers.arxiv_2201_05691.reich_controlled_rectangular_fixedPt_supLim` |
| Section 2, Theorem 2.10 (lines 637–656) | `Papers.arxiv_2201_05691.fisher_controlled_rectangular_fixedPt`, `Papers.arxiv_2201_05691.fisher_controlled_rectangular_fixedPt_supLim` |
| Section 2, Example 2.11 (lines 732–839) | `Papers.arxiv_2201_05691.Ex211Space`, `Papers.arxiv_2201_05691.ex211Dist`, `Papers.arxiv_2201_05691.ex211Alpha`, `Papers.arxiv_2201_05691.isControlledRectangularMetric_ex211Dist`, `Papers.arxiv_2201_05691.isComplete_ex211Dist`, `Papers.arxiv_2201_05691.ex211Map`, `Papers.arxiv_2201_05691.ex211Map_contraction`, `Papers.arxiv_2201_05691.existsUnique_fixedPt_ex211Map` |
