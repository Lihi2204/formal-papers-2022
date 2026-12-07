# Spectacularly Large Expansion Coefficients in Müntz's Theorem (`arXiv:2208.04176v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

> Lloyd N. Trefethen, *"Spectacularly large expansion coefficients in Müntz's theorem"*,
> *La Matematica* **2** (2023), 199–203. `arXiv:2208.04176v1`.

## Formalization Notes

Paper: Lloyd N. Trefethen, *"Spectacularly large expansion coefficients in Müntz's theorem"*,
*La Matematica* 2 (2023), 199–203 (`arXiv:2208.04176v1`, `p.tex`).

---

### Note 1 — Missing Small-$\varepsilon$ Threshold in Theorem 2, Equation `(cbound)`

1. **Source location**:
   `p.tex` (`arXiv:2208.04176v1`), Theorem 2 (,
   lines 117–128), specifically equation `(\ref{cbound})` (lines 124–127) and its splitting step
   `(\ref{parts})` in Section 2 (lines 178–186).

2. **Mathematical root cause & explicit counterexample**:
   Theorem 2 states that if $\varepsilon < 1/2$, then any solution $(n, c_0, \dots, c_n)$ of
   Problem E ($\bigl|x - \sum_{k=0}^n c_k x^{2k}\bigr| \le \varepsilon$ on $[0, 1]$) satisfies both
   `(\ref{Nbound})` $n > \frac{1}{20\varepsilon}$ and `(\ref{cbound})`
   $\max_{0 \le k \le n} |c_k| > \frac{3}{4} \varepsilon \, 2^{1 / (40\varepsilon)}$.
   While `(\ref{Nbound})` holds unconditionally for every $\varepsilon < 1/2$, the proof of
   `(\ref{cbound})` on lines 178–186 splits $\sum_{k=0}^n c_k x^{2k}$ at
   $m := \lfloor 1 / (80\varepsilon) \rfloor$ and invokes Bernstein's lower bound `(\ref{bern})` on
   the prefix $\sum_{k=0}^m c_k x^{2k}$ to claim its error on $|x|$ over $[-1, 1]$ exceeds
   $4\varepsilon$. However, `(\ref{bern})` explicitly requires degree $2m$ with $m \ge 1$
   (line 166: *"for any $n \ge 1$"*). Whenever $\frac{1}{80} < \varepsilon < \frac{1}{2}$, one has
   $m = \lfloor 1 / (80\varepsilon) \rfloor = 0$, so the prefix is the constant $c_0$, whose best
   uniform error on $[-1, 1]$ is $\frac{1}{2}$ (which fails to exceed $4\varepsilon$ once
   $\varepsilon \ge \frac{1}{8}$).

   Consequently, `(\ref{cbound})` does not hold for $\varepsilon$ close to $1/2$. Explicitly, take
   $\varepsilon = \frac{9}{20} = 0.45 < \frac{1}{2}$, $n = 1$, and
   $c_0 = c_1 = \frac{11}{40} = 0.275$:
   - On $[0, 1]$, $g(x) := x - \frac{11}{40} - \frac{11}{40} x^2$ satisfies
     $\frac{9}{20} - g(x) = \frac{(1 - x)(29 - 11 x)}{40} \ge 0$ and
     $g(x) + \frac{9}{20} = \frac{x(40 - 11 x) + 7}{40} > 0$, so
     $\bigl|x - (c_0 + c_1 x^2)\bigr| \le \frac{9}{20} = \varepsilon$ for all $x \in [0, 1]$.
   - Yet
     \[
       \max_{k \in \{0, 1\}} |c_k| = \frac{11}{40} = \frac{22}{80}
       < \frac{27}{80} = \frac{3}{4} \varepsilon
       \le \frac{3}{4} \varepsilon \, 2^{1 / (40 \varepsilon)}.
     \]

3. **Lean 4 counterexample and formalization**:
   Committed in `Papers/arxiv_2208_04176/CoefficientGrowth.lean` (under standard Lean axioms):
   - `Papers.arxiv_2208_04176.isEvenMuntzApprox_nine_twentieths`: proves
     `IsEvenMuntzApprox (9 / 20) 1 ![11 / 40, 11 / 40]`.
   - `Papers.arxiv_2208_04176.maxAbsCoeff_nine_twentieths_lt`: proves
     `maxAbsCoeff ![11 / 40, 11 / 40] < (3 / 4) * (9 / 20) * 2 ^ (1 / (40 * (9 / 20)))`.
   - `Papers.arxiv_2208_04176.exists_counterexample_cbound_lt_half`,
     `Papers.arxiv_2208_04176.not_forall_lt_maxAbsCoeff_of_lt_half`, and
     `Papers.arxiv_2208_04176.not_forall_lt_maxAbsCoeff_of_pos_lt_half`: prove the negation of
     the universal `ε < 1 / 2` (and `0 < ε < 1 / 2`) statement of `(\ref{cbound})` while satisfying
     all remaining hypotheses of Theorem 2.

4. **Sharp amended theorems**:
   Committed in `Papers/arxiv_2208_04176/CoefficientGrowth.lean`:
   - Unconditional Part 1 ( for all $\varepsilon < 1/2$):
     `Papers.arxiv_2208_04176.one_div_twenty_mul_lt_of_isEvenMuntzApprox`.
   - Verbatim splitting regime ($\varepsilon \le \frac{1}{80}$, where
     $\lfloor 1 / (80\varepsilon) \rfloor \ge 1$ validates lines 178–206 directly):
     `Papers.arxiv_2208_04176.lt_maxAbsCoeff_two_pow_floor_of_le_one_div_eighty` and
     `Papers.arxiv_2208_04176.lt_maxAbsCoeff_of_le_one_div_eighty`.
   - Extended Theorem 2 for all $\varepsilon \le \frac{1}{4}$ (combining Trefethen's splitting bound
     on $(0, \frac{1}{80}]$ with geometric series evaluation at $x = \frac{3}{5}$ on
     $(\frac{1}{80}, \frac{1}{4}]$, covering every accuracy $\varepsilon = 10^{-1}, \dots, 10^{-8}$
     in Table 1):
     `Papers.arxiv_2208_04176.lt_maxAbsCoeff_of_isEvenMuntzApprox` and
     `Papers.arxiv_2208_04176.evenMuntz_degree_and_coeff_bounds`.

---

### Minor Typographical & Heuristic Notes

- **Display `(\ref{prob2})` (`p.tex` line 153, `arXiv:2208.04176v1`)**:
  Writes $\bigl||x| - \sum_{k=0}^{2n} c_k x^{2k}\bigr| \le \varepsilon$ with upper summation index
  $2n$ instead of $n$. Problem E (lines 106–112) defines $(n + 1)$ coefficients $c_0, \dots, c_n$
  forming an even polynomial of degree $2n$ (as confirmed on lines 179–180, 212, and 235). Formalized
  with upper index $n$ in `Papers.arxiv_2208_04176.isEvenMuntzApprox_iff_abs_Icc`.
- **Heuristic sharper bounds `(\ref{Nboundest})` and `(\ref{cboundest})` (`p.tex` lines 130–138)**:
  Stated explicitly by Trefethen as unproved beliefs (*"Actually, I believe the following sharper
  bounds hold"*). Formalized strictly as `Prop` predicates
  (`Papers.arxiv_2208_04176.TrefethenSharpDegreeConjecture`,
  `Papers.arxiv_2208_04176.TrefethenSharpCoeffConjecture`) built on domain-guarded pointwise
  predicates (`TrefethenSharpDegreeBoundAt` requiring `0 < ε`, `TrefethenSharpCoeffBoundAt`
  requiring `0 < ε` and `1 ≤ n`), with compiling boundary witnesses in
  `Papers/arxiv_2208_04176/SharpBounds.lean` showing why $\varepsilon < 1/8$ is sharp in
  `(\ref{Nboundest})` (`not_trefethenSharpDegreeBoundAt_one_div_eight` via $\frac{1}{8} + x^2$ at
  $\varepsilon = 1/8$, plus `not_trefethenSharpDegreeBoundAt_of_half_le` and
  `not_trefethenSharpDegreeBoundAt_of_le_zero`) and why minimal degree
  (`IsMinimalEvenMuntzApprox`), $1 \le n$, and small $\varepsilon$ are required in
  `(\ref{cboundest})` (`exists_isEvenMuntzApprox_maxAbsCoeff_lt_cboundest`,
  `not_trefethenSharpCoeffBoundAt_nine_twentieths`,
  `not_trefethenSharpCoeffBoundAt_of_half_le`,
  `not_trefethenSharpCoeffBoundAt_of_le_zero`).

## Source & Attribution

- **Title**: *Spectacularly large expansion coefficients in M\"untz's theorem*
- **Author(s)**: Lloyd N. Trefethen
- **Copyright**: Copyright © 2022 Lloyd N. Trefethen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.04176 (`arXiv:2208.04176v1`); arXiv math.NA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

Trefethen contrasts the qualitative density guaranteed by Müntz's approximation theorem — for
instance, uniform density of the even powers $1, x^2, x^4, \dots$ in $C([0, 1], \mathbb{R})$ — with
the severe quantitative blowup required to approximate even the simplest odd function $f(x) = x$ on
$[0, 1]$ within $\varepsilon > 0$ (*Problem E*).

Shared mathematical foundations imported from `PaperLib`:
- `PaperLib.Analysis.Approximation.MuntzSzasz`: uniform Müntz–Szász completeness on
  `C(Set.Icc (0 : ℝ) 1, ℝ)` (`ContinuousMap.muntzPower`).
- `PaperLib.Algebra.Polynomial.Parity`: polynomial parity (`Polynomial.IsEven`).
- `PaperLib.NumericalAnalysis.Approximation.{Lagrange,Equioscillation.Basic,AbsApprox}`:
  best uniform polynomial approximation error (`Polynomial.bestUniformError`), homogeneous interval
  scaling, even-parity degree reduction, exact low-degree best errors ($E_0 = E_1 = 1/2$,
  $E_2 = E_3 = 1/8$), and Bernstein's 1914 lower bound
  $E_{2n}(|x|; [-1, 1]) > \frac{1}{4(1 + \sqrt{2})(2n - 1)}$ for all $n \ge 1$.

Paper modules in `Papers/arxiv_2208_04176/` (all declarations strictly in
`namespace Papers.arxiv_2208_04176`):
- `Defs.lean`: Problem E definitions (`evenMuntzPoly`, `IsEvenMuntzApprox`, `maxAbsCoeff`,
  `IsMinimalEvenMuntzApprox`) and open conjecture predicates (`TrefethenSharpDegreeBoundAt`,
  `TrefethenSharpDegreeConjecture`, `TrefethenSharpCoeffBoundAt`,
  `TrefethenSharpCoeffConjecture`).
- `MuntzTheorem.lean`: Theorem 1 (Müntz's theorem for $0 = a_0 < a_1 < a_2 < \cdots$ in both
  `¬ Summable` and `ℝ≥0∞`-`tsum` forms), uniform density of even powers and prime powers,
  finite-sum existence for Problem E, and square-exponent non-density sharpness.
- `CoefficientGrowth.lean`: automatic strict positivity $\varepsilon > 0$, equivalence with $|x|$ on
  $[-1, 1]$, unconditional degree bound $n > \frac{1}{20\varepsilon}$ for all $\varepsilon < 1/2$,
  explicit counterexample at $\varepsilon = 9/20 < 1/2$ refuting unguarded `(cbound)` together with
  Trefethen's splitting proof for $\varepsilon \le 1/80$ and the extended repair for all
  $\varepsilon \le 1/4$, and concrete $\varepsilon = 10^{-6}$ bounds with intended-domain witness.
- `SharpBounds.lean`: minimal-degree existence and boundary / sharpness witnesses for Trefethen's
  conjectured sharper bounds `(Nboundest)` and `(cboundest)`.
- `Papers/arxiv_2208_04176.lean`: top-level umbrella export.

Section 3 of `p.tex` presents empirical Chebfun `minimax` calculations (Table 1 and Figure 1) and
heuristic asymptotic estimates (`model`) rather than proved theorems; the rigorous content of
Sections 1–2 and the conjectured sharper bounds `(Nboundest)` and `(cboundest)` are completely
formalized.

## Source-to-Lean Correspondence

All Lean declarations below are in `namespace Papers.arxiv_2208_04176` (with upstream
`PaperLib` theorem `Polynomial.lt_bestUniformError_absIcc_two_mul` cited explicitly):

| Source item (`p.tex`, `arXiv:2208.04176v1`) | Lean declaration(s) | Status |
|:--- |:--- |:--- |
| Theorem 1 & `(muentzcond)` (lines 52–80) | `dense_span_muntzPower_iff`, `topologicalClosure_span_muntzPower_eq_top_iff`, `dense_span_muntzPower_iff_tsum_eq_top` | Unconditional (standard Lean axioms) |
| Even powers `(evens)` (lines 67–70, 83) | `evenMuntzExponent`, `dense_span_even_muntzPower`, `exists_even_pow_approx` | Unconditional (standard Lean axioms) |
| Prime powers `(primes)` (lines 84–88) | `primeMuntzExponent`, `dense_span_prime_muntzPower` | Unconditional (standard Lean axioms) |
| Problem E `(prob)` (lines 106–113) | `evenMuntzPoly`, `IsEvenMuntzApprox`, `pos_of_isEvenMuntzApprox`, `maxAbsCoeff`, `exists_isEvenMuntzApprox` | Unconditional (standard Lean axioms) |
| Equivalence `(prob2)` (lines 150–156) | `isEvenMuntzApprox_iff_abs_Icc` | Unconditional (upper index $n$ typo noted in `## Formalization Notes`) |
| Bernstein bound & `(bern)` (lines 161–172) | `Polynomial.lt_bestUniformError_absIcc_two_mul` (upstream `PaperLib`), `one_div_bernstein_lt_of_isEvenMuntzApprox`, `one_le_of_isEvenMuntzApprox_of_lt_half` | Unconditional (standard Lean axioms) |
| Theorem 2, Part 1 `(Nbound)` (lines 118–122) | `one_div_twenty_mul_lt_of_isEvenMuntzApprox` | Unconditional for all $\varepsilon < 1/2$ |
| Theorem 2, Part 2 `(cbound)` & `(parts)`–`(pbound)` (lines 124–128, 174–206) | Disproof on $(0, 1/2)$: `not_forall_lt_maxAbsCoeff_of_lt_half`, `not_forall_lt_maxAbsCoeff_of_pos_lt_half`; repaired: `lt_maxAbsCoeff_two_pow_floor_of_le_one_div_eighty`, `lt_maxAbsCoeff_of_le_one_div_eighty` ($\varepsilon \le 1/80$), `lt_maxAbsCoeff_of_isEvenMuntzApprox`, `evenMuntz_degree_and_coeff_bounds` ($\varepsilon \le 1/4$) | Formalization note repaired (`## Formalization Notes`) |
| Accuracy $\varepsilon = 10^{-6}$ specialization (lines 36–39, 139–140, 270) | `evenMuntz_bounds_ten_neg_six`, `exists_isEvenMuntzApprox_ten_neg_six` | Unconditional (standard Lean axioms) |
| Conjectured sharper bounds `(Nboundest)`, `(cboundest)` (lines 130–138) | `TrefethenSharpDegreeConjecture`, `TrefethenSharpCoeffConjecture`, `one_hundred_twenty_five_thousand_lt_of_sharpDegreeConjecture`, `coeff_lower_bound_of_sharpCoeffConjecture`, plus boundary witnesses | Open `Prop` predicates + boundary theorems |

## Conditional Hypotheses

Trefethen's explicitly unproved sharper bounds `(Nboundest)` and `(cboundest)` (*"Actually, I
believe the following sharper bounds hold"*, `p.tex` lines 130–138) are defined as `Prop`
predicates (`Papers.arxiv_2208_04176.TrefethenSharpDegreeConjecture`,
`Papers.arxiv_2208_04176.TrefethenSharpCoeffConjecture`) and never assumed on unconditional
theorems.
