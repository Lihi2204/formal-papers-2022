# Formalization of *Skew Dyck paths with catastrophes* (`arXiv:2201.02518v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record minor display discrepancies found in `main.tex` (`arXiv:2201.02518v2`) while formalizing the paper in Lean 4, together with the amended statements proved in the formalization and Lean counterexamples refuting the literal source displays.

### 1. Missing `z` factor on `f_0` in the bivariate equation for `F(u)`

- **Source location**: `main.tex` (`arXiv:2201.02518v2`), Section 3, line 512.
- **Printed display**:
  $$F(u) = f_0 + u z F(u) + z G(u).$$
- **Intended statement**:
  $$F(u) = z f_0 + u z F(u) + z G(u).$$
- **Mathematical note**: In the preceding line (`main.tex`, line 508), summing $f_{i+1} = z f_i + z g_i$ against $u^i$ over $i \ge 0$ yields $\sum_{i \ge 0} u^i z f_i + \sum_{i \ge 0} u^i z g_i = z f_0 + u z F(u) + z G(u)$ because $F(u) = \sum_{i \ge 1} u^{i-1} f_i$. The subsequent elimination of $G$ (`main.tex`, line 528, $G = -(z f_0 + z u F - F)/z$) uses the intended constant term $z f_0$.
- **Lean verification**:
  - Amended theorem: `Papers.arxiv_2201_02518.skewBivariateF_eq` in [`SkewSeries.lean`](Papers/arxiv_2201_02518/SkewSeries.lean).
  - Counterexample to the literal line-512 display: `Papers.arxiv_2201_02518.skewBivariateF_ne_printed_line512` in [`SkewSeries.lean`](Papers/arxiv_2201_02518/SkewSeries.lean), distinguishing the two expressions at coefficient $[u^0 z^0]$ ($0 \ne 1$).

### 2. Sign of the radical term in the rationalized closed form for `f_0(z)`

- **Source location**: `main.tex` (`arXiv:2201.02518v2`), Section 3, line 594.
- **Printed display**:
  $$f_0 = \frac{1 - 9z^3 - 5z^4 + 3z^5 + 2z^6 - (1 - z^2 - z^3)\sqrt{1 - 6z^2 + 5z^4}}{2(1 - 2z^2 - 6z^3 - 3z^4 + z^5 + z^6)}.$$
- **Intended statement**:
  $$f_0 = \frac{1 - 9z^3 - 5z^4 + 3z^5 + 2z^6 + (1 - z^2 - z^3)\sqrt{1 - 6z^2 + 5z^4}}{2(1 - 2z^2 - 6z^3 - 3z^4 + z^5 + z^6)}.$$
- **Mathematical note**: Evaluating the printed numerator at $z = 0$ with the minus sign yields $(1 - 1)/2 = 0$ rather than the empty-path count $[z^0] f_0 = 1$. Solving the linear catastrophe equation (`main.tex`, lines 587–592) produces a plus sign before $(1 - z^2 - z^3)\sqrt{1 - 6z^2 + 5z^4}$, which agrees with the series expansion printed immediately afterward (`main.tex`, lines 598–599: $1 + z^3 + z^4 + 4z^5 + \cdots$) as well as the downstream formulas for $f_0 + g_0 + h_0$ and $\sum_{j \ge 0} (f_j + g_j + h_j)$ in Theorem 1 (`main.tex`, lines 604, 614, 634, 639).
- **Lean verification**:
  - Repaired closed forms: `Papers.arxiv_2201_02518.skewFSeries_zero_eq_skewClosedF0` and `Papers.arxiv_2201_02518.coe_skewFSeries_zero_closedForm` in [`SkewMainTheorem.lean`](Papers/arxiv_2201_02518/SkewMainTheorem.lean) (together with `skewClosedF0_linear_eq` in [`SkewRadical.lean`](Papers/arxiv_2201_02518/SkewRadical.lean) and coefficient verification `map_coeff_skewFSeries_zero_range`).
  - Counterexamples to the literal line-594 expression (`skewPrintedTypoF0`): `Papers.arxiv_2201_02518.constantCoeff_skewPrintedTypoF0` (`constantCoeff skewPrintedTypoF0 = 0`), `Papers.arxiv_2201_02518.skewPrintedTypoF0_ne_skewClosedF0`, and `Papers.arxiv_2201_02518.skewFSeries_zero_ne_printed_line594`.

## Source & Attribution

- **Title**: *Skew Dyck paths with catastrophes*
- **Author(s)**: Helmut Prodinger
- **Copyright**: Copyright © 2022 Helmut Prodinger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.02518 (`arXiv:2201.02518v2`, submitted 2022-01-07); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This Lean 4 formalization covers the mathematical definitions, combinatorial bijections, recurrence relations, kernel-method derivations, closed-form power-series and Laurent-series formulas, initial coefficient tables, and generalizations in Helmut Prodinger's *Skew Dyck paths with catastrophes* (`main.tex`, `arXiv:2201.02518v1`, Sections 1–4 and Theorem 1).

All declarations are isolated inside `namespace Papers.arxiv_2201_02518` and proved unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external axioms and no additional conjecture assumptions. Two minor display typos in the source LaTeX (Section 3, lines 512 and 594) are documented with formal counterexamples in `## Formalization Notes`.

## Module Structure

| Module | Source sections | Key formalized content |
|:--- |:--- |:--- |
| [`DyckCatastrophe.lean`](Papers/arxiv_2201_02518/DyckCatastrophe.lean) | Sections 1–2 (Figs. 1–2) | Dyck walks with catastrophes (`DyckCatastropheWalk`), bijection between catastrophe-free excursions and `Mathlib`'s `DyckWord` (`card = catalan n`), kernel root factorization in `ℚ⟦X⟧` and `ℚ⸨X⸩`, closed forms for `f_i` and `∑_{i ≥ 0} f_i`, OEIS `A224747` and `A274115`. |
| [`SkewPath.lean`](Papers/arxiv_2201_02518/SkewPath.lean) | Section 3 (Figs. 3–4) | Geometric self-avoiding skew Dyck paths in `ℤ × ℕ` (`SkewGeoWalk`), characterization of vertex injectivity via forbidden adjacent steps (`skewGeoTrajectory_injective_iff`), red-decorated Dyck paths on `ℕ` (`SkewDecoratedWalk`), height-preserving bijection (`skewGeoWalkEquivDecorated`), and length-6 count (`10`). |
| [`SkewLayer.lean`](Papers/arxiv_2201_02518/SkewLayer.lean) | Section 3 (Fig. 5), Section 4 | Decorated skew Dyck paths with catastrophes (`SkewCatastropheWalk`), three-state-layer automaton (`SkewLayerWalk`), bijection `skewCatastropheWalkEquivLayerWalk`, arbitrary catastrophe level sets `C : Set ℕ` (`SkewGenLayerWalk`), and last-step counting recurrences. |
| [`SkewRadical.lean`](Papers/arxiv_2201_02518/SkewRadical.lean) | Section 3, Section 4 | Radical series `skewRadical = √(1 - 6z² + 5z⁴)` via `TauCeti.sqrtOneAddFour`, kernel roots `r₁, r₂`, geometric series `tsum` identities in `ℚ⟦X⟧`, rationalized closed-form series, and series expansions through degree 13. |
| [`SkewSeries.lean`](Papers/arxiv_2201_02518/SkewSeries.lean) | Section 3 | Generating series `f_j`, `g_j`, `h_j`, catastrophe-free equivalence with `SkewDecoratedWalk`, bivariate equations for `F(u), G(u), H(u)`, elimination and kernel cancellation, and level formulas `f_j`, `g_j`, `h_j` in `ℚ⟦X⟧`. |
| [`SkewMainTheorem.lean`](Papers/arxiv_2201_02518/SkewMainTheorem.lean) | Section 3 (Theorem 1) | Geometric tail evaluations for `j ≥ 2`, linear equation and closed form for `f_0`, closed forms for excursions `f_0 + g_0 + h_0` and open-ended walks `∑_{j ≥ 0} (f_j + g_j + h_j)`, and Theorem 1 in both `ℚ⟦X⟧` (`skew_dyck_catastrophes_theorem`) and `ℚ⸨X⸩` (`skew_dyck_catastrophes_laurent_theorem`). |
| [`GeneralCatastrophe.lean`](Papers/arxiv_2201_02518/GeneralCatastrophe.lean) | Section 4 | General catastrophe level set `C : Set ℕ` proving invariance of `f_j^C`, `g_j^C`, `h_j^C` in terms of `f_0^C` and `r₁, r₂`, linear equation for `f_0^C`, specialization to `{y | 2 ≤ y}`, and catastrophe-free specialization `C = ∅`. |
| [`EvenCatastrophe.lean`](Papers/arxiv_2201_02518/EvenCatastrophe.lean) | Section 4 | Explicit rationalized quintic-denominator closed forms in `ℚ⟦X⟧` and `ℚ⸨X⸩` and power-series expansions through degree 11 for positive even-level catastrophes `C = {i : ℕ | 2 ≤ i ∧ Even i}`. |

## Verification

- Build root module: `lake build`
- Check axioms: `lake exe axioms --module 'Papers.arxiv_2201_02518'`
- Run linter: `lake exe runLinter --no-build`
