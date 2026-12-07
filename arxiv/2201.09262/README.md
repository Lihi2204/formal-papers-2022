# Formalization of `arXiv:2201.09262`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: Li Lai, Cezar Lupu, and Derek Orr, *Elementary proofs of Zagier's formula for multiple zeta
values and its odd variant* (`arXiv:2201.09262`, staged compiled source
`main.tex`, DOI `10.1090/proc/17128`).

Only mathematical discrepancies in the compiled LaTeX source (up to `\end{document}`) are recorded
below; each is accompanied by a verified Lean 4 counterexample and a repaired formalization under
standard Lean axioms.

### 1. Denominator exponent in the even-order Clausen series (Section 2, line 225)

- **Source location**: Section 2, `main.tex` line 225.
- **Note**: The compiled display defines the even-order Clausen function as
  $$\operatorname{Cl}_{2m}(\theta) = \sum_{k=1}^{\infty} \frac{\sin(k\theta)}{k^{2m+1}},$$
  with exponent $2m + 1$ in place of $2m$. This conflicts with the immediately preceding formula
  $\operatorname{Cl}_2(\theta) = \sum_{k=1}^\infty \sin(k\theta)/k^2$ (line 224) and with the
  particular value $\operatorname{Cl}_{2m}(\pi/2) = \beta(2m)$ (line 229): at $m = 1$ and
  $\theta = \pi / 2$, the printed series evaluates to $\beta(3) \ge 26/27$ whereas
  $\beta(2) \le 209/225$.
- **Counterexample**:
  `Papers.arxiv_2201_09262.clausen_even_source_exponent_counterexample` in
  `Papers/arxiv_2201_09262/ClausenBeta.lean` proves
  $$\sum_{k=0}^{\infty} \frac{\sin((k + 1)\pi/2)}{(k + 1)^{2 \cdot 1 + 1}} \ne \beta(2 \cdot 1).$$
- **Formalization**: `Papers.arxiv_2201_09262.clausen_two_mul` proves the intended identity
  $\operatorname{Cl}_{2m}(\theta) = \sum_{k=0}^{\infty} \sin((k + 1)\theta)/(k + 1)^{2m}$ for
  all $m \ge 1$ and $\theta \in \mathbb{R}$, consistent with $\operatorname{Cl}_2$ and
  $\operatorname{Cl}_{2m}(\pi/2) = \beta(2m)$ (`clausen_two_mul_pi_div_two`).

### 2. Third parameter in the hypergeometric formula for $\sin(\lambda \arcsin x)$ (Section 4, line 443)

- **Source location**: Section 4, `main.tex` line 443.
- **Note**: The compiled display prints
  $$\sin(\lambda \arcsin x) = \lambda x \cdot {}_2F_1\!\left(\frac{1+\lambda}{2}, \frac{1-\lambda}{2}; \frac{1}{2}; x^2\right)$$
  with third parameter $c = 1/2$ rather than $c = 3/2$. At $\lambda = 3$ and $x = 1/2$, the
  left-hand side equals $\sin(3 \arcsin(1/2)) = \sin(\pi/2) = 1$, while the terminating
  hypergeometric series with $c = 1/2$ evaluates to
  $1 + \frac{2 \cdot (-1)}{1/2} \cdot \frac{1}{4} = 0$, giving $1 \ne 0$.
- **Counterexamples**: In `Papers/arxiv_2201_09262/HypergeometricArcsin.lean`:
  - `Papers.arxiv_2201_09262.sin_mul_arcsin_source_hypergeometric_ne_at_three_half` proves the
    inequality at $\lambda = 3, x = 1/2$;
  - `Papers.arxiv_2201_09262.sin_mul_arcsin_source_hypergeometric_counterexample` packages this
    as an existential disproof on $(-1, 1)$.
- **Formalization**: `Papers.arxiv_2201_09262.complex_sin_mul_arcsin_eq_ordinaryHypergeometric` and
  `Papers.arxiv_2201_09262.sin_mul_arcsin_eq_ordinaryHypergeometric` prove the corrected identity
  $$\sin(\lambda \arcsin x) = \lambda x \cdot {}_2F_1\!\left(\frac{1+\lambda}{2}, \frac{1-\lambda}{2}; \frac{3}{2}; x^2\right)$$
  for all $\lambda \in \mathbb{C}$ (resp. $\mathbb{R}$) and $x \in [-1, 1]$.

### Minor typographical notes (statements unaffected)

- In the proof of Lemma 4.1 (`main.tex` line 493), the factor
  $x^{2b}/(2b)!$ is omitted by a typographical slip in the first integrand on the intermediate line
  between lines 492 and 494; the subsequent identity (10) (line 494) and the
  lemma statement are unaffected.
- In Section 5 (`main.tex` line 664), `\zeta{2a+5}` is missing parentheses around its argument, and
  line 670 reads "Te right-hand side"; the mathematical content of Equation (13)
  and the common-denominator bound $q_a \ge (2a + 2)!$ is unaffected.

## Source & Attribution

- **Title**: *Elementary proofs of Zagier’s formula for multiple zeta values and its odd variant*
- **Author(s)**: Li Lai, Cezar Lupu, Derek Orr
- **Copyright**: Copyright © 2022, 2025 Li Lai, Cezar Lupu, Derek Orr (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.09262 (`arXiv:2201.09262v2`, 2022); DOI: https://doi.org/10.1090/proc/17128 (*Proceedings of the American Mathematical Society*, 2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers **100%** of the compiled mathematical results (up to `\end{document}` in
`main.tex`, excluding commented-out early-draft sections), proved
entirely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry`s and zero external megatheorems. All paper-specific declarations live inside
`namespace Papers.arxiv_2201_09262` and are exported via `Papers/arxiv_2201_09262.lean`.

Two minor mathematical discrepancies in the compiled source (the denominator exponent $2m + 1$
vs. $2m$ in $\operatorname{Cl}_{2m}(\theta)$ at line 225, and the third parameter $c = 1/2$ vs.
$3/2$ in the hypergeometric formula for $\sin(\lambda \arcsin x)$ at line 443) are explicitly
refuted with formal counterexamples and proved in amended form; see
`## Formalization Notes`.

## Shared Library Foundations

The formalization states all results on canonical shared carriers across `Mathlib` and
`PaperLib`:

- `MultipleZeta.mzv` (`PaperLib.NumberTheory.MultipleZeta.HarmonicRegularization`) — ascending
  multiple zeta values $\zeta(k_1, \dots, k_r)$.
- `MultipleZeta.multipleHurwitzZeta` and `MultipleZeta.multipleTValue`
  (`PaperLib.NumberTheory.MultipleZeta.MultipleTValue`) — ascending multiple Hurwitz zeta values
  $\zeta(k_1, \dots, k_r; a_1, \dots, a_r)$, Hoffman's multiple $t$-values $t(k_1, \dots, k_r)$,
  Euler's identity $\zeta(1, 2) = \zeta(3)$, Hoffman's odd Euler identity
  $t(1, 2) = -\frac{1}{2}t(3) + t(2)\log 2$, $t(2) = \pi^2/8$, and the repeated-twos evaluations
  $\zeta(\{2\}^n) = \pi^{2n}/(2n+1)!$ and $t(\{2\}^n) = \pi^{2n}/(2^{2n}(2n)!)$.
- `Real.multipleClausen` (`PaperLib.Analysis.SpecialFunctions.Clausen`), `riemannZeta`, and
  `ordinaryHypergeometric` (`Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric`).

## Module Map

| Module | Paper Coverage (`main.tex`) | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2201_09262.lean` | Umbrella export | Re-exports all 10 paper modules |
| `Papers/arxiv_2201_09262/ClausenBeta.lean` | Section 2 (lines 221–230) | `clausen`, `dirichletBeta`, `complexDirichletBeta`, `clausen_two_eq_neg_integral_log_two_sin_half`, `clausen_two_mul`, `clausen_two_mul_add_one`, `clausen_two_mul_pi`, `clausen_two_mul_add_one_pi`, `clausen_two_mul_pi_div_two`, `clausen_two_mul_add_one_pi_div_two`, `clausen_even_source_exponent_counterexample` |
| `Papers/arxiv_2201_09262/CotangentIntegrals.lean` | Section 2 (lines 233–263) | `integral_pow_mul_cot_pi_mul_unfactored`, `integral_pow_mul_cot_pi_mul`, `integral_pow_mul_cot_pi_div_two`, `integral_eval_mul_cot_pi_div_two`, `integral_eval_mul_cot_pi_div_two_eq_iteratedDeriv`, `not_intervalIntegrable_cot_zero_pi_div_two` |
| `Papers/arxiv_2201_09262/HypergeometricArcsin.lean` | Sections 3–4 (lines 280, 443) | `cos_mul_arcsin_eq_ordinaryHypergeometric`, `complex_cos_mul_arcsin_eq_ordinaryHypergeometric`, `sin_mul_arcsin_eq_ordinaryHypergeometric`, `complex_sin_mul_arcsin_eq_ordinaryHypergeometric`, `sin_mul_arcsin_source_hypergeometric_ne_at_three_half`, `sin_mul_arcsin_source_hypergeometric_counterexample` |
| `Papers/arxiv_2201_09262/ArcsinHarmonics.lean` | Sections 3–4 (lines 284–286, 446–448) | `evenArcsinHarmonic`, `oddArcsinHarmonic`, `evenArcsinCoeff`, `oddArcsinCoeff`, `summable_evenArcsinHarmonic_series`, `summable_oddArcsinHarmonic_series` |
| `Papers/arxiv_2201_09262/ArcsinSeries.lean` | Sections 3–4 (lines 284–286, 357–359, 446–448, 525, 536–538) | `arcsin_pow_two_mul_div_factorial`, `two_mul_arcsin_pow_two_mul_add_two_div_factorial`, `arcsin_pow_two_mul_add_one_div_factorial`, `two_mul_arcsin_pow_two_mul_add_two_div_factorial_mul`, `arcsin_pow_two_mul_add_one_div_factorial_mul` |
| `Papers/arxiv_2201_09262/ArccosOddMoments.lean` | Section 3 (lines 291–344) | `evenTailHarmonic`, `cosEvenMoment`, `cosEvenMoment_recurrence`, `cosEvenMoment_eq_evenTailHarmonic`, `integral_pow_two_mul_sub_one_mul_two_arccos_odd`, `integral_pow_two_mul_sub_one_mul_two_arccos_odd_eq_tsum` |
| `Papers/arxiv_2201_09262/ZagierFormula.lean` | Sections 1 & 3 (lines 172–178, 265–423) | `hoffmanEvenZeta`, `hoffmanZeta`, `hoffmanZetaRHS`, `hoffmanZeta_eq_integral_arcsin_arccos`, `hoffmanZeta_eq_integral_cot`, `integral_unit_cot_eq_hoffmanZetaRHS`, `integral_cot_eq_hoffmanZetaRHS`, `hoffmanZeta_eq_hoffmanZetaRHS`, `zagier_hoffman_formula`, `zagier_hoffman_formula_riemannZeta`, `zagierGenFun`, `zagierGenFunRHS`, `zagierGenFun_eq_zagierGenFunRHS`, `pi_div_sin_mul_zagierGenFun_eq` |
| `Papers/arxiv_2201_09262/ArccosEvenMoments.lean` | Section 4 (lines 455–513) | `oddTailHarmonic`, `cosOddMoment`, `cosOddMoment_recurrence`, `cosOddMoment_eq_oddTailHarmonic`, `integral_pow_two_mul_mul_arccos_odd`, `integral_pow_two_mul_mul_arccos_odd_eq_tsum` |
| `Papers/arxiv_2201_09262/OddVariant.lean` | Sections 1 & 4 (lines 203–210, 425–440, 515–582) | `hoffmanEvenT`, `hoffmanT`, `hoffmanTRHS`, `hoffmanT_eq_integral_arcsin_arccos`, `hoffmanT_eq_integral_cot`, `integral_unit_cot_eq_hoffmanTRHS`, `integral_cot_eq_hoffmanTRHS`, `hoffmanT_eq_hoffmanTRHS`, `murakami_hoffman_t_formula`, `murakami_hoffman_t_formula_riemannZeta`, `murakamiK`, `murakamiKRHS`, `murakami_K_formula`, `murakamiGenFun`, `murakamiGenFunRHS`, `murakamiGenFun_eq_murakamiGenFunRHS` |
| `Papers/arxiv_2201_09262/ArithmeticRemarks.lean` | Section 5 (lines 660–671) | `mul_cot_pi_div_two_lt_two_div_pi`, `diagonal_unit_cot_integral_eq_hoffmanZeta`, `arithmeticOrrCoeff`, `arithmetic_orr_eq`, `hoffmanZeta_diag_eq_arithmetic_orr_sum`, `exists_int_combo_arithmetic_orr`, `arithmetic_orr_eq_int_mul_factorial`, `common_denominator_gt_factorial`, `common_denominator_ge_factorial`, `lcm_den_ge_factorial` |

## Theorem Correspondence

| Paper Result (`main.tex`) | Lean Declaration |
|:--- |:--- |
| Section 1: $\zeta(1, 2) = \zeta(3)$, $t(1, 2) = -\frac{1}{2}t(3) + t(2)\log 2$, $t(2) = \pi^2/8$ (lines 154, 190) | `MultipleZeta.mzv_one_two`, `MultipleZeta.multipleTValue_one_two`, `MultipleZeta.multipleTValue_two` |
| Section 1: $\zeta(\{2\}^n) = \pi^{2n}/(2n+1)!$ and $t(\{2\}^n) = \pi^{2n}/(2^{2n}(2n)!)$ (lines 167, 198) | `MultipleZeta.mzv_replicate_two`, `MultipleZeta.multipleTValue_replicate_two` |
| Theorem 1.1 (lines 172–178) | `Papers.arxiv_2201_09262.zagier_hoffman_formula` (also `_riemannZeta_re`, `_riemannZeta`, `hoffmanZeta_eq_hoffmanZetaRHS`) |
| Theorem 1.2 (lines 203–210) | `Papers.arxiv_2201_09262.murakami_hoffman_t_formula` (also `_riemannZeta_re`, `_riemannZeta`, `hoffmanT_eq_hoffmanTRHS`) |
| Section 2: Clausen & Dirichlet beta definitions and values (lines 223–230) | `clausen`, `dirichletBeta`, `complexDirichletBeta`, `clausen_two_eq_neg_integral_log_two_sin_half`, `clausen_two_mul`, `clausen_two_mul_add_one`, `clausen_two_mul_pi`, `clausen_two_mul_add_one_pi`, `clausen_two_mul_pi_div_two`, `clausen_two_mul_add_one_pi_div_two` |
| Lemma 2.1 (lines 235–242) | `integral_pow_mul_cot_pi_mul_unfactored`, `integral_pow_mul_cot_pi_mul` |
| Lemma 2.2 ($z = 1/2$ specialization, lines 246–251) | `integral_pow_mul_cot_pi_div_two` |
| Lemma 2.3, Equation `(1)` (lines 256–263) | `integral_eval_mul_cot_pi_div_two`, `integral_eval_mul_cot_pi_div_two_eq_iteratedDeriv` |
| Section 3: Generating functions $F(x, y), \hat{F}(x, y)$ & $\cos(\lambda \arcsin x)$ (lines 269–280) | `zagierGenFun_eq_zagierGenFunRHS`, `pi_div_sin_mul_zagierGenFun_eq`, `cos_mul_arcsin_eq_ordinaryHypergeometric` |
| Section 3: Equations `(2)` & `(6)` (lines 284–286, 357–359) | `arcsin_pow_two_mul_div_factorial`, `two_mul_arcsin_pow_two_mul_add_two_div_factorial` |
| Lemma 3.1, Equations `(3)`–`(5)` (lines 291–344) | `cosEvenMoment_eq_evenTailHarmonic`, `integral_pow_two_mul_sub_one_mul_two_arccos_odd`, `integral_pow_two_mul_sub_one_mul_two_arccos_odd_eq_tsum` |
| Theorem 3.2, Equation `(7)` (lines 348–384) | `hoffmanZeta_eq_integral_arcsin_arccos`, `hoffmanZeta_eq_integral_cot` |
| Theorem 3.3 (lines 390–419) | `integral_unit_cot_eq_hoffmanZetaRHS`, `integral_cot_eq_hoffmanZetaRHS` |
| Section 4: Murakami's $K(a, b)$ formula, $G(x, y), \hat{G}(x, y)$, and $\sin(\lambda \arcsin x)$ (lines 427–443) | `murakami_K_formula`, `murakamiGenFun_eq_murakamiGenFunRHS`, `sin_mul_arcsin_eq_ordinaryHypergeometric` |
| Section 4: Equation `(8)` (lines 446–448) | `arcsin_pow_two_mul_add_one_div_factorial` |
| Lemma 4.1, Equations `(9)`–`(11)` (lines 455–512) | `cosOddMoment_eq_oddTailHarmonic`, `integral_pow_two_mul_mul_arccos_odd`, `integral_pow_two_mul_mul_arccos_odd_eq_tsum` |
| Theorem 4.2, Equation `(12)` (lines 515–546) | `hoffmanT_eq_integral_arcsin_arccos`, `hoffmanT_eq_integral_cot` |
| Theorem 4.3 (lines 552–578) | `integral_unit_cot_eq_hoffmanTRHS`, `integral_cot_eq_hoffmanTRHS` |
| Section 5: Equation `(13)` and $q_a \ge (2a + 2)!$ (lines 660–671) | `arithmetic_orr_eq`, `hoffmanZeta_diag_eq_arithmetic_orr_sum`, `exists_int_combo_arithmetic_orr`, `common_denominator_ge_factorial`, `common_denominator_gt_factorial`, `lcm_den_ge_factorial` |
