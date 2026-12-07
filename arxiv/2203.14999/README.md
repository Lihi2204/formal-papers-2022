# Partial Skew Motzkin Paths (`arXiv:2203.14999v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Helmut Prodinger, *Partial Skew Motzkin Paths* (`arXiv:2203.14999v2`).

All definitions, identities, generating functions, exact coefficient tables, singularity expansions,
and asymptotic theorems across Sections 1–5 are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). Four minor typographical discrepancies in displayed intermediate
equations of Sections 2 and 3 are formally disproved and repaired in full (see
[Formalization Notes](#formalization-notes)); in addition, the variable-name typo writing $F(z)+G(z)+H(z)+K(z)$ for
$F(u)+G(u)+H(u)+K(u)$ at `main.tex:304, 308` is formalized with the intended argument $u$.

## Overview of Formalized Results

- **Section 1 (Combinatorial paths & Figure 1 automaton)** —
  [`Defs.lean`](Papers/arxiv_2203_14999/Defs.lean): defines skew Motzkin steps (`up` $(1,1)$, `down` $(1,-1)$, `level`
  $(1,0)$, `left` $(-1,-1)$), non-negativity, geometric non-self-intersection (`walkPoints`), proves
  equivalence with forbidding adjacent `up`/`left` steps (`nodup_walkPoints_iff_noUpLeftAdjacent`),
  formalizes the four-layer state diagram of Figure 1 (`Layer`, `layerAllowsStep`), and establishes
  the exact layer recurrences for unweighted, $(t, w)$-weighted, and height-bounded paths.
- **Section 2 (Generating functions & kernel method)** —
  [`GeneratingFunctions.lean`](Papers/arxiv_2203_14999/GeneratingFunctions.lean): proves the linear system (`main.tex:227-230`),
  bivariate functional equations (`main.tex:238-241`), rational form (`main.tex:245-257`), kernel
  factorization `kernelDenom = z(u - u_1)(u - u_2)` (`main.tex:261-270`), kernel cancellation
  (`main.tex:273-276`), closed forms for $g_0, h_0, k_0$ and $1 + g_0 + h_0 + k_0$
  (`main.tex:280-287`), simplified $F(u), G(u), H(u), K(u)$ and their sum (`main.tex:297-304`),
  level-$j$ extraction (`main.tex:308`), the $u = 1$ generating function of all partial skew Motzkin
  paths (`main.tex:322`), and all printed leading coefficient tables (`main.tex:291, 314-317, 327`).
- **Section 3 (Counting flat and left steps)** —
  [`StepCounting.lean`](Papers/arxiv_2203_14999/StepCounting.lean): proves the $(t, w)$-weighted recurrences and bivariate
  system (`main.tex:334-344`), the quadratic kernel root $u_2(z; t, w)$ (`main.tex:354-355`), the
  repaired closed form $z(1 + wtz)(1 + g_0 + h_0 + k_0) = u_2 - wz$ (`main.tex:349`), and the
  leading polynomial coefficients up to $z^4$ (`main.tex:350`).
- **Section 4 (Asymptotics for the number of skew Motzkin paths)** —
  [`Asymptotics.lean`](Papers/arxiv_2203_14999/Asymptotics.lean): proves existence, uniqueness in $(0, 1)$, and 12-digit
  bounds for the dominant cubic singularity $\rho \approx 0.295597742522$ of $1 - 3z - z^2 - z^3 = 0$
  (`main.tex:365-367`), verified numerical bounds for the expansion constants (`main.tex:370-372`),
  holomorphicity and square-root singular expansion of $\mathscr{SM}(z)$ on a rescaled
  $\Delta$-domain (`smAnalytic_singular_expansion`), and the singularity-analysis asymptotic
  `skewMotzkinCount_asymptotics` (`main.tex:376`):
  $$[z^n]\mathscr{SM} \sim \frac{c_2}{2\sqrt{\pi}} \rho^{-n} n^{-3/2}, \qquad c_2 \approx 5.12562444.$$
- **Section 5 (Bounded height and average height)** —
  [`BoundedHeight.lean`](Papers/arxiv_2203_14999/BoundedHeight.lean), [`LogTransfer.lean`](Papers/arxiv_2203_14999/LogTransfer.lean),
  [`AverageHeightDomain.lean`](Papers/arxiv_2203_14999/AverageHeightDomain.lean), and
  [`AverageHeight.lean`](Papers/arxiv_2203_14999/AverageHeight.lean): establishes the finite linear system
  (`main.tex:384-387`), the second-order recurrence (`main.tex:394`), the exact Binet formula for
  $s[H]$ (`main.tex:398-407`), the limit $s[\infty] = A_o / A_u = \mathscr{SM}$ (`main.tex:411`),
  the exact tail formula $s[>H]$ (`main.tex:416-417`), logarithmic $\Delta$-domain transfer and
  sectorial Lambert-series asymptotics, verified numerical bounds for all Section 5 constants
  (`main.tex:423-458`), holomorphicity and logarithmic singular expansion of $\sum_{h \ge 0} s[>h]$
  (`totalHeightAnalytic_log_singularity`, `main.tex:448-449`), coefficient asymptotic
  `totalHeightSum_asymptotics` (`main.tex:453`), and the average height main theorem
  `avgHeight_asymptotics` (`main.tex:457-458`):
  $$\mathrm{avgHeight}(n) \sim c_{\mathrm{avg}} \sqrt{\pi n}, \qquad c_{\mathrm{avg}} \approx 0.70452514.$$

## Module Map

| Module | Contents |
| :--- | :--- |
| [`Papers/arxiv_2203_14999.lean`](Papers/arxiv_2203_14999/) | Umbrella exporting all eight modules |
| [`Defs.lean`](Papers/arxiv_2203_14999/Defs.lean) | Combinatorial paths, geometric non-self-intersection, Fig. 1 automaton, exact counts and recurrences |
| [`GeneratingFunctions.lean`](Papers/arxiv_2203_14999/GeneratingFunctions.lean) | Section 2 generating functions, kernel method, closed forms, exact coefficient tables, Section 2 errata disproofs |
| [`StepCounting.lean`](Papers/arxiv_2203_14999/StepCounting.lean) | Section 3 $(t, w)$-weighted generating functions, kernel closed form, leading terms, Section 3 errata disproofs |
| [`BoundedHeight.lean`](Papers/arxiv_2203_14999/BoundedHeight.lean) | Section 5 bounded-height recurrence, Binet formula, $s[\infty] = \mathscr{SM}$, tail formula $s[>H]$ |
| [`Asymptotics.lean`](Papers/arxiv_2203_14999/Asymptotics.lean) | Section 4 cubic singularity $\rho$, square-root expansion, $\Delta$-domain transfer for $[z^n]\mathscr{SM}$ |
| [`LogTransfer.lean`](Papers/arxiv_2203_14999/LogTransfer.lean) | Logarithmic $\Delta$-domain singularity transfer and sectorial Lambert-series asymptotics |
| [`AverageHeightDomain.lean`](Papers/arxiv_2203_14999/AverageHeightDomain.lean) | Section 5 algebraic constants, numerical bounds, analytic tail functions, $\Delta$-domain radius |
| [`AverageHeight.lean`](Papers/arxiv_2203_14999/AverageHeight.lean) | Section 5 holomorphicity and logarithmic expansion of $\sum s[>h]$, $[z^n]\sum s[>h]$, average height asymptotic |

## Source & Attribution

- **Title**: *Partial Skew Motzkin Paths*
- **Author(s)**: Helmut Prodinger
- **Copyright**: Copyright © 2022 Helmut Prodinger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.14999 (`arXiv:2203.14999v2`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

During formalization of Helmut Prodinger, *Partial Skew Motzkin Paths* (`arXiv:2203.14999v2`,
`main.tex`), four minor typographical discrepancies in displayed
intermediate equations were identified, formally refuted under standard Lean axioms, and repaired
with all downstream results proved in full.

### 1. Fourth bivariate functional equation in Section 2 (`main.tex:241`)

- **Printed statement (`arXiv:2203.14999v2`, `main.tex:241`)**:
  $$u K(u) = z G(u) + z H(u) + K(u) - z g_0 + z h_0 + z k_0.$$
- **Discrepancy**: The factor $z$ before $K(u)$ is omitted, and the signs of $z h_0$ and $z k_0$
  are positive rather than negative. Multiplying the recurrence
  $k_j = z g_{j+1} + z h_{j+1} + z k_{j+1}$ (`main.tex:230`) by $u^{j+1}$ and summing over
  $j \ge 0$ yields
  $$u K(u) = z G(u) + z H(u) + z K(u) - z g_0 - z h_0 - z k_0.$$
- **Formal disproof and repair**:
  - Disproof: `Papers.arxiv_2203_14999.erratum_sec2_eqK_false`
    (`Papers/arxiv_2203_14999/GeneratingFunctions.lean`), showing that at $[u^0 z^2]$ the
    left-hand side equals $0$ whereas the literal right-hand side equals $2$.
  - Repaired theorem: `Papers.arxiv_2203_14999.U_mul_K_biv_eq`.

### 2. Numerator $\mathscr{K}$ of the rational form in Section 2 (`main.tex:256-257`)

- **Printed statement (`arXiv:2203.14999v2`, `main.tex:248, 256-257`)**:
  $$(2z - u + zu - z^2 u + z u^2 - z^3 - z^3 u) K(u) = \mathscr{K},$$
  with $\mathscr{K} = z g_0 - z^3 - z^2 g_0 - z^2 h_0 + z k_0 - z^2 k_0 - z^3 g_0 - z^3 h_0 - z^3 k_0$.
- **Discrepancy**: Three terms $+ z h_0 - z^2 - z^2 u (g_0 + h_0 + k_0)$ are missing from
  $\mathscr{K}$. With $s_0 = g_0 + h_0 + k_0$, the exact numerator solving the system is
  $$\mathscr{K}_{\mathrm{rep}} = z s_0 - z^2 - z^3 - z^2 s_0 - z^3 s_0 - z^2 u s_0.$$
  Note that the subsequent kernel-cancelled formula for $K(u)$ at `main.tex:276`,
  $K(u) = (-z^2 g_0 - z^2 h_0 - z^2 k_0)/(z(u - u_1))$, agrees with the repaired numerator
  (where the coefficient of $u$ in $\mathscr{K}_{\mathrm{rep}}$ is $-z^2(g_0 + h_0 + k_0)$).
- **Formal disproof and repair**:
  - Disproof: `Papers.arxiv_2203_14999.erratum_sec2_scrK_false`
    (`Papers/arxiv_2203_14999/GeneratingFunctions.lean`), showing that at $[u^0 z^3]$ the
    repaired and literal numerators differ by $h_0[z^2] = 1 \neq 0$.
  - Repaired theorem: `Papers.arxiv_2203_14999.kernelDenom_mul_K_biv`.

### 3. Fourth bivariate functional equation in Section 3 (`main.tex:344`)

- **Printed statement (`arXiv:2203.14999v2`, `main.tex:344`)**:
  $$u K(u) = z w G(u) + z w H(u) + z w K(u) - z w g_0 + z w h_0 + z w k_0.$$
- **Discrepancy**: As in Section 2, the signs on $z w h_0$ and $z w k_0$ are reversed; summing
  $k_j = z w (g_{j+1} + h_{j+1} + k_{j+1})$ (`main.tex:337`) against $u^{j+1}$ gives
  $$u K(u) = z w (G(u) + H(u) + K(u)) - z w (g_0 + h_0 + k_0).$$
- **Formal disproof and repair**:
  - Disproof: `Papers.arxiv_2203_14999.erratum_sec3_eqK_false`
    (`Papers/arxiv_2203_14999/StepCounting.lean`), exhibiting a contradiction at $[u^0 z^2]$
    over $\mathbb{Q}$ for $t = w = 1$.
  - Repaired theorem: `Papers.arxiv_2203_14999.U_mul_K_wBiv_eq`.

### 4. Denominator of the weighted closed form in Section 3 (`main.tex:349`)

- **Printed statement (`arXiv:2203.14999v2`, `main.tex:348-349`)**:
  $$1 + g_0 + h_0 + k_0 = \frac{-z w + u_2}{z(1 + w t)}.$$
- **Discrepancy**: A factor of $z$ is missing from the term $w t$ in the denominator; the exact
  closed form matching both the recurrence system and the printed expansion at `main.tex:350` is
  $$1 + g_0 + h_0 + k_0 = \frac{-z w + u_2}{z(1 + w t z)}.$$
- **Formal disproof and repair**:
  - Disproof: `Papers.arxiv_2203_14999.erratum_sec3_closed_form_false`
    (`Papers/arxiv_2203_14999/StepCounting.lean`), showing that at $[z^1]$ for $t = w = 1$ over
    $\mathbb{Q}$ the cleared literal equation gives $2 = 1$.
  - Repaired theorems: `Papers.arxiv_2203_14999.smWeightedSeries_closed_form` and
    `Papers.arxiv_2203_14999.two_mul_X_sq_mul_smWeightedSeries`.
