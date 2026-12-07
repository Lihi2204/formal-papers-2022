# Approximation by Power Series of Functions (`arXiv:2211.13256v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Andrej Liptaj, *Approximation by Power Series of Functions*
(`arXiv:2211.13256v1`, 2022). Every compiled mathematical definition, combinatorial identity,
analytic expansion, convergence theorem, exactness claim, and polynomial remark in
`gPowers.tex` is proved entirely under standard Lean axioms, with
two minor parameter-domain sign restrictions (`w > 0` in `eq:app6` and `eq:app10`) counterexampled
and repaired (see [Formalization Notes](#formalization-notes)).

## Source & Attribution

- **Title**: *Approximation by Power Series of Functions*
- **Author(s)**: Andrej Liptaj
- **Copyright**: Copyright © 2022 Andrej Liptaj (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.13256 (`arXiv:2211.13256v1`); arXiv math.GM (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Real-domain convention**: Expansion `A₇` (`eq:app7`, `gPowers.tex:176`) involves `√α` and
  `α^{n - k/2}` over `ℝ` and is formalized on its natural real domain `α > 0, β ≠ 0`.
- **Empirical / numerical figures and remarks**: Figures 1–5 (`fig_exp_*`, `fig_sin_*`, `fig_x2_*`,
  `fig_ln_*`, `fig_5root`), the numerical error table comparing `A₈` and the Taylor polynomial for
  `ln(x + 1)` at `x = 0.5`, the hardware `fsqrt` timing discussion, and the preliminary numerical
  observations for the `m`-th root (`gPowers.tex:309-325, 403-456`) are empirical illustrations
  rather than formal theorems and are not formalized as theorems; the mathematical exactness claims
  in Footnote 3 (`gPowers.tex:324-325`) and the convergence-beyond-Taylor-radius claim for
  `ln(x + 1)` (`gPowers.tex:398-401`) are formally proved in `ConvergenceAndRemarks.lean`.

## Module Map

All declarations live in `namespace Papers.arxiv_2211_13256` and are exported via
`Papers/arxiv-2211.13256.lean`:

| Module | Contents |
|---|---|
| `Defs.lean` | Derivative-matching relations (`MatchesDerivsAt`, `MatchesDerivsUpTo`, `MatchesDerivsWithinUpTo`), coefficients (`gSeriesCoeff`, `bellCoeff`), partial sums (`gSeriesPartialSum`), infinite series (`gSeriesInfinite`), and all 19 expansion kernels (`g1`–`g13`, `g1Inv`–`g19Inv`). |
| `FaaDiBruno.lean` | Shift invariance (`eq:derMatching`), Stirling number formulas (alternating sum for second kind and Schlömilch formula for first kind), local two-sided and one-sided Faà di Bruno identities (`eq:koeficentyVzorec`), local inverse existence (`eq:xLikeExpansion`), and truncated, one-sided, and infinite derivative-matching theorems (`eq:mainSeries`), plus a concrete non-vacuity witness. |
| `BellIdentitiesPart1.lean` | Closed-form incomplete Bell polynomial identities `bell_A1`–`bell_A9` for Section 2.1 (`eq:app1`–`eq:app9`), plus `bell_A2_unsigned` and `d7_eq_sqrt_mul_descPochhammer`. |
| `BellIdentitiesPart2.lean` | Closed-form incomplete Bell polynomial identities `bell_A10`–`bell_A13` for Section 2.1 (`eq:app10`–`eq:app13`) and `bell_case1`, `bell_case2` for Section 2.2 (`eq:app14`–`eq:app15`). |
| `ExpansionsPart1.lean` | Smoothness, local invertibility, derivative sequences, closed-form partial sums, and derivative matching for `A₁`–`A₉`, limit extension for `g9`, the `α = 1` Taylor specialization of `A₅`, and the counterexample and repairs (`w > 0` and `g6Neg`) for `eq:app6`. |
| `ExpansionsPart2.lean` | Smoothness, local invertibility (two-sided for `A₁₀`, `A₁₃`; right-sided on `Ici 0` for `A₁₁`; left-sided on `Iic 0` for `A₁₂`), limit extensions for `g11Inv` and `g12Inv`, derivative sequences, closed-form partial sums, and derivative matching for `A₁₀`–`A₁₃`, plus the counterexample and repair (`w > 0`) for `eq:app10`. |
| `ImplicitExpansions.lean` | Smoothness, limit extensions (`g16Inv`, `g17Inv`, `g19Inv`), derivative sequences, local invertibility, and derivative matching for Section 2.2 Cases 1–6 (`eq:app14`–`eq:app19`), including the specialization of Case 5 to `A₁₀` (`g18Inv_eq_g10Inv`) and the left-sided power series for Case 6 (`g19Inv`). |
| `ConvergenceAndRemarks.lean` | Section 3 real and complex convergence transfer theorems (radius of convergence and Taylor remainder vanishing), exactness of `A₁₃` for `sin`, `A₁` for `ln(x + 1)` (together with divergence of the Taylor series for `|x| > 1`), `A₅`/`A₆`/TP for `x²`, pure polynomial approximations (`A₅` with `α = 1/k`, `A₇`), agreement of low-degree coefficients with TP, non-exactness on linear polynomials, and shifted fractional-order polynomial expansions (`eq:partDegPoly`). |

## Formalization Notes

This file records verified mathematical discrepancies in Andrej Liptaj, *Approximation by Power
Series of Functions* (`arXiv:2211.13256v1`, `gPowers.tex`),
together with formal counterexamples and repairs proved in Lean 4 under standard Lean axioms.

### 1. Sign restriction for `A₆` (`eq:app6`, `gPowers.tex:169`)

- **Compiled claim**: For `w ∈ ℝ \ {0}`, the kernel `g(x) = √(2x + w²) - w` and its inverse
  `g⁻¹(x) = (1/2) x² + w x` satisfy `g(0) = 0` and invert one another near `0`.
- **Discrepancy**: For every `w < 0`, `2 · 0 + w² = w² > 0` lies strictly inside the real domain
  of the principal square root, giving `g(0) = √(w²) - w = |w| - w = -2w ≠ 0`. In particular, at
  `w = -1` (which satisfies `w ∈ ℝ \ {0}`), `g₆(-1, 0) = 2 ≠ 0`.
- **Formal counterexample**:
  - `Papers.arxiv_2211_13256.erratum_A6_neg_counterexample` (`ExpansionsPart1.lean`):
    `w < 0 → g6 w 0 = -2 * w ∧ g6 w 0 ≠ 0`.
  - `Papers.arxiv_2211_13256.erratum_A6_counterexample` (`ExpansionsPart1.lean`):
    `(-1 : ℝ) ≠ 0 ∧ g6 (-1) 0 = 2 ∧ g6 (-1) 0 ≠ 0`.
- **Repair**: Restrict the stated formula `g₆(w, x) = √(2x + w²) - w` to `w > 0`
  (`g6_zero`, `g6Inv_g6_eventually`, `g6_g6Inv_eventually`, `matchesDerivsUpTo_A6`,
  `gSeriesPartialSum_A6`), or for `w < 0` use the negative square-root branch
  `g6Neg w x = -√(2x + w²) - w` (`g6Neg_zero`, `g6Inv_g6Neg_eventually`,
  `g6Neg_g6Inv_eventually`, `matchesDerivsUpTo_A6_neg`, `gSeriesPartialSum_A6_neg`).
  The Bell polynomial identity `bell_A6` itself holds for all `w ≠ 0`.

### 2. Sign restriction for `A₁₀` (`eq:app10`, `gPowers.tex:201`)

- **Compiled claim**: For `w ∈ ℝ \ {0}`, with `W` denoting the principal branch of the Lambert `W`
  function (`gPowers.tex:82`), the kernel `g(x) = W(exp(w - 1) (w + x - 1)) + 1 - w` and its
  inverse `g⁻¹(x) = (w + x - 1) exp(x) + 1 - w` satisfy `g(0) = 0` and invert one another near `0`.
- **Discrepancy**: For every `w < 0`, we have `w - 1 < -1`, so at `x = 0` the argument
  `u = (w - 1) exp(w - 1)` lies strictly inside the real domain `(-1/e, ∞)` of the principal branch
  `W`, yet `W(u) > -1 > w - 1`, which forces `g₁₀(w, 0) = W(u) + 1 - w > 0`. In particular, at
  `w = -1`, `-exp(-1) < -2 exp(-2)` and `g₁₀(-1, 0) ≠ 0`.
- **Formal counterexample**:
  - `Papers.arxiv_2211_13256.erratum_A10_neg_counterexample` (`ExpansionsPart2.lean`):
    `w < 0 → -Real.exp (-1) < Real.exp (w - 1) * (w + 0 - 1) ∧ 0 < g10 w 0`.
  - `Papers.arxiv_2211_13256.erratum_A10_counterexample` (`ExpansionsPart2.lean`):
    `(-1 : ℝ) ≠ 0 ∧ -Real.exp (-1) < Real.exp (-1 - 1) * (-1 + 0 - 1) ∧ g10 (-1) 0 ≠ 0`.
- **Repair**: Restrict the principal-branch formula `g₁₀(w, x)` to `w > 0`, where `w - 1 > -1`
  lies on the principal branch of `t ↦ t exp(t)` (`g10_zero`, `g10_g10Inv_eventually`,
  `g10Inv_g10_eventually`, `contDiffAt_g10`, `matchesDerivsUpTo_A10`, `gSeriesPartialSum_A10`).
  For `w < 0`, the real inverse of `g10Inv w` near `0` uses the lower branch `W₋₁`. The Bell
  polynomial identity `bell_A10` itself holds for all `w ∈ ℝ`.
