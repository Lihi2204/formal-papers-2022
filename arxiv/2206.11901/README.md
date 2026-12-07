# Formalization of *Enumeration of Tableaux of Unusual Shapes* (`arXiv:2206.11901`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of Amir Shoan, *Enumeration of Tableaux of Unusual Shapes* (`arXiv:2206.11901`, `main.tex`), verified strictly **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axiom pillars.

All definitions, lemmas, propositions, theorems, remarks, and concrete examples in the paper are formalized on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`YoungDiagram`, `YoungDiagram.rectangle`, `Nat.Partition`, `TauCeti.StandardYoungTableau`, `TauCeti.SkewStandardYoungTableau`, `Order.linearExtensionCount`, `ascPochhammer`, `ordinaryHypergeometric`, and `Hypergeometric.generalized`). For Theorem 5.11 ($k = 6$), the general theorem is proved with the repaired fifth row-2 upper parameter `-t - 1` in place of the typographical `t - 1` (`main.tex:3022, 3699`), while the literal printed parameter array is preserved as `upperK6Printed` and formally refuted at $(6, 1, 1)$ and $(11, 7, 1)$. For Theorems 3.6 and 3.8 (`main.tex:433-443, 669-692`), whose infinite series are defined without analytic continuation in Definition 3.2, `gauss_hypergeometric_one_of_re_pos` and `three_two_contiguous_complex` reinstate the required series-convergence hypotheses while `thm3_6_divergent_witness` and `thm3_8_divergent_witness` exhibit explicit divergence witnesses under the stated analytic-continuation hypotheses alone (see [Formalization Notes](#formalization-notes)).

## Source & Attribution

- **Title**: *Enumeration of Tableaux of Unusual Shapes*
- **Author(s)**: Amir Shoan
- **Copyright**: Copyright © 2022 Amir Shoan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.11901 (`arXiv:2206.11901v1`); arXiv math.CO
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| File | Mathematical Content | Key Declarations |
| :--- | :--- | :--- |
| [`../arxiv-2206.11901.lean`](Papers/arxiv_2206_11901/) | Umbrella module re-exporting the full formalization | Imports all 8 submodules |
| [`Defs.lean`](Papers/arxiv_2206_11901/Defs.lean) | Battery shapes, line-convex truncated shapes, SYTs, Hook-Length Formula, nested multiple hypergeometric series | `IsLineConvex`, `IsTruncatedShape`, `IsTruncatedSkewShape`, `batteryCells`, `CellSYT`, `BatterySYT`, `cellSYTCount`, `batteryCount`, `rectBatteryCount`, `hook_length_formula`, `termMultipleHypergeom`, `multipleHypergeom` |
| [`HypergeometricIdentities.lean`](Papers/arxiv_2206_11901/HypergeometricIdentities.lean) | Gauss `₂F₁(1)`, `₂F₁(-a, b; -c; 1)`, complex & terminating `₃F₂(1)` contiguous identities, 1/2/3-step algorithm, divergence witnesses | `gauss_hypergeometric_one_of_re_pos`, `gauss_hypergeometric_one_terminating`, `thm3_6_divergent_witness`, `terminating_two_one_neg_natCast_one`, `three_two_contiguous_complex`, `thm3_8_divergent_witness`, `lemma_3_10`, `lemma_3_11`, `three_two_contiguous_neg_natCast`, `three_two_iter_{one,two,three}`, `three_two_iter_{one,two,three}_complex` |
| [`PivotDecomposition.lean`](Papers/arxiv_2206_11901/PivotDecomposition.lean) | Unified pivot-cell decomposition bijection for `[(m^n), a, p + 1]` | `IsBulletCols`, `bulletColsFinset`, `bulletDiagram`, `circleDiagram`, `batterySYTPivotEquiv`, `rectBatteryCount_eq_sum_subtype`, `rectBatteryCount_eq_sum_bulletCols` |
| [`PivotHookRatio.lean`](Papers/arxiv_2206_11901/PivotHookRatio.lean) | Frobenius/hook-length ratio for bullet/circle diagrams & Pochhammer conversion lemmas | `standardCount_bulletDiagram_mul_prod`, `pivot_summand_ratio`, `pivot_summand_eq_prod`, `termMultipleHypergeom_eq_sum_subtype` |
| [`BatteryK2.lean`](Papers/arxiv_2206_11901/BatteryK2.lean) | Enumeration of `[(m^n), a, 2]` (Thms 1.4 & 4.1), Remark 4.2, and explicit cases `a = 1, 2, 3`, `m = 3, 4`, `n = 2, 3` | `rectBatteryCount_k2_terminating`, `rectBatteryCount_k2_generalized`, `choose_add_div_choose_add_sub`, `rectBatteryCount_k2_{a1,a2,a3,m3,m4,n2,n3}` |
| [`BatteryK3AndK4.lean`](Papers/arxiv_2206_11901/BatteryK3AndK4.lean) | Multiple hypergeometric formulas for `k = 3, 4` (Thms 5.5 & 5.6) and explicit `n = 2, 3` (`k = 3`), `n = 2` (`k = 4`, Ex 5.8) cases | `upperK3`, `lowerK3`, `rectBatteryCount_k3_{term,generalized,n2,n3}`, `upperK4`, `lowerK4`, `rectBatteryCount_k4_{term,generalized,n2}` |
| [`BatteryK5AndK6.lean`](Papers/arxiv_2206_11901/BatteryK5AndK6.lean) | Multiple hypergeometric formulas for `k = 5, 6` (Thms 5.9 & 5.11), explicit `[(m^2), a, 5]` (Ex 5.10), repaired `upperK6`, and printed `upperK6Printed` | `upperK5`, `lowerK5`, `rectBatteryCount_k5_{term,generalized,n2}`, `upperK6`, `upperK6Printed`, `lowerK6`, `rectBatteryCount_k6_{term,generalized}` |
| [`ExamplesAndErrata.lean`](Papers/arxiv_2206_11901/ExamplesAndErrata.lean) | Concrete diagrams, explicit tableau witnesses, Examples 5.7 and 5.12 (Buchanan), and Theorem 5.11 counterexamples | `example1_3_tableau`, `standardCount_321`, `example2_3_tableau`, `example2_5_skewTableau`, `isTruncatedShape_ex2_7`, `isTruncatedSkewShape_ex2_8`, `example5_4_tableau`, `example5_7_rectBatteryCount`, `example5_12_buchanan_rectBatteryCount`, `not_thm5_11_printed_generalized` |
| [Formalization Notes](#formalization-notes) | Statement discrepancies, divergence witnesses, and counterexamples for Theorems 3.6, 3.8, and 5.11 | — |

## Coverage of Results

| Source Section / Item (`main.tex`) | Formalization |
| :--- | :--- |
| Defs 1.1–1.2, 2.1, 2.4, 2.6; Subsec 2.5 | `batteryCells`, `CellSYT`, `BatterySYT`, `equivStandardYoungTableau`, `equivSkewStandardYoungTableau`, `IsLineConvex`, `IsTruncatedShape`, `IsTruncatedSkewShape`, `isTruncatedSkewShape_batteryCells` ([`Defs.lean`](Papers/arxiv_2206_11901/Defs.lean)) |
| Prop 2.2 (Hook-Length Formula) | `hook_length_formula`, `hook_length_formula_field`, `hook_length_formula_partition` ([`Defs.lean`](Papers/arxiv_2206_11901/Defs.lean)) |
| Exs 1.3, 2.3, 2.5, 2.7–2.8 & `(5,3,1)` diagram | `example1_3_tableau`, `cells_ofPartition_531`, `standardCount_321`, `example2_3_tableau`, `example2_5_skewTableau`, `isTruncatedShape_ex2_7`, `isTruncatedSkewShape_ex2_8` ([`ExamplesAndErrata.lean`](Papers/arxiv_2206_11901/ExamplesAndErrata.lean)) |
| Sec 3.1 (Pochhammer & `_{p}F_{q}`) & Sec 5 Def 5.1, Rems 5.2–5.3 | `pochhammer_eq_prod_range`, `pochhammer_eq_choose_mul_factorial`, `termMultipleHypergeom`, `multipleHypergeom`, `multipleHypergeom_eq_termMultipleHypergeom`, `multipleHypergeom_one_row` ([`Defs.lean`](Papers/arxiv_2206_11901/Defs.lean)) |
| Sec 3.2 (Thms 3.6–3.9, Lems 3.10–3.11) & Sec 4.2 | `gauss_hypergeometric_one_*`, `thm3_6_{divergent_witness,nonvacuous}`, `terminating_two_one_neg_natCast_one`, `two_one_neg_natCast_one`, `three_two_contiguous_complex`, `thm3_8_{divergent_witness,nonvacuous}`, `lemma_3_10`, `lemma_3_11`, `three_two_contiguous_neg_natCast*`, `three_two_iter_{one,two,three}`, `three_two_iter_{one,two,three}_complex` ([`HypergeometricIdentities.lean`](Papers/arxiv_2206_11901/HypergeometricIdentities.lean)) |
| Thms 1.4 & 4.1 (`k = 2`), Rem 4.2, Secs 4.3–4.5 | `rectBatteryCount_k2_terminating`, `rectBatteryCount_k2_generalized`, `choose_add_div_choose_add_sub`, `rectBatteryCount_k2_{a1,a2,a3,m3,m4,n2,n3}` ([`BatteryK2.lean`](Papers/arxiv_2206_11901/BatteryK2.lean)) |
| Sec 5 Ex 5.4, Thm 5.5 (`k = 3`), Sec 5.1 (`n = 2, 3`), Thm 5.6 (`k = 4`), Exs 5.7–5.8 | `example5_4_*`, `example5_7_rectBatteryCount` ([`ExamplesAndErrata.lean`](Papers/arxiv_2206_11901/ExamplesAndErrata.lean)); `rectBatteryCount_k3_*`, `rectBatteryCount_k4_*` ([`BatteryK3AndK4.lean`](Papers/arxiv_2206_11901/BatteryK3AndK4.lean)) |
| Sec 5 Thm 5.9 (`k = 5`), Ex 5.10, Thm 5.11 (`k = 6` repaired + erratum), Ex 5.12 (Buchanan) | `rectBatteryCount_k5_*`, `rectBatteryCount_k6_*` ([`BatteryK5AndK6.lean`](Papers/arxiv_2206_11901/BatteryK5AndK6.lean)); `example5_12_buchanan_rectBatteryCount`, `thm5_11_*`, `not_thm5_11_printed_generalized` ([`ExamplesAndErrata.lean`](Papers/arxiv_2206_11901/ExamplesAndErrata.lean)) |

## Verification

Verified with `lake build`, `lake exe runLinter --no-build`, `lake exe module-system 'Papers.arxiv_2206_11901'`, and `lake exe axioms --module 'Papers.arxiv_2206_11901'`, confirming zero `sorry`s, zero linter warnings/errors, and strictly standard Lean axioms (`[propext, Classical.choice, Quot.sound]`).

## Formalization Notes

This note documents discrepancies found while formalizing Amir Shoan, *Enumeration of Tableaux of Unusual Shapes* (`arXiv:2206.11901`, `main.tex`). All formal statements below are proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Sign Discrepancy in Theorem 5.11 (`k = 6`, `main.tex:3022, 3699`)

### Statement in the Source
In Theorem 5.11 (`main.tex:3008-3068`, Section 5, `[(m^n), a, 6]`, and repeated at the end of the proof at `main.tex:3699` of `arXiv:2206.11901`), the fifth upper parameter in row `2` (for summation index $w$, depending on outer indices $(t, v)$) of the multiple hypergeometric array ${}_{[3,5,7,9,11]}F_{[2,4,6,8,10]}$ is printed as $t - 1$ (`main.tex:3022`, `main.tex:3699`):

```tex
a+t+v & m-2 & -n-2 & -t-1 & t-1 & -v\\
```

### Origin in the Proof
Earlier in the same derivation (`main.tex:3565-3567`), the numerator contains the squared binomial factor $\binom{t+1}{w}^2$. Rewriting $\binom{t+1}{w}$ in rising Pochhammer notation gives

$$
\binom{t+1}{w} = \frac{(-1)^w (-t - 1)_w}{w!},
$$

as reflected in the fourth entry $-t - 1$ of the same row, so the matching fifth entry must also be $-t - 1$ rather than $t - 1$.

### Formal Counterexamples and Refutation
In [`BatteryK5AndK6.lean`](Papers/arxiv_2206_11901/BatteryK5AndK6.lean) and [`ExamplesAndErrata.lean`](Papers/arxiv_2206_11901/ExamplesAndErrata.lean), `Papers.arxiv_2206_11901.upperK6Printed` encodes the literal printed array with `t - 1` at row `2`, entry `4`:

1. **Counterexample at $(m, n, a) = (6, 1, 1)$** (satisfying all standing assumptions $m \ge 6$, $n \ge 1$, $a \ge 1$):
   - The exact count of standard Young tableaux of battery shape $[(6^1), 1, 6]$ is $6$ (`Papers.arxiv_2206_11901.thm5_11_exact_6_1_1`), matching the repaired `-t - 1` formula (`Papers.arxiv_2206_11901.thm5_11_repaired_6_1_1_term`).
   - Evaluating the literal printed `t - 1` array gives $3 \ne 6$ in both terminating and `multipleHypergeom` forms (`Papers.arxiv_2206_11901.thm5_11_printed_6_1_1_term`, `thm5_11_printed_6_1_1_generalized`, `thm5_11_printed_6_1_1_ne`, `thm5_11_printed_6_1_1_generalized_ne`).
   - Consequently, the literal printed universal formula for $m \ge 6, n \ge 1, a \ge 1$ is refuted in `Papers.arxiv_2206_11901.not_thm5_11_printed_generalized`.

2. **Counterexample at $(m, n, a) = (11, 7, 1)$ (Example 5.12 / Buchanan's chess problem)**:
   - The exact count of standard Young tableaux of battery shape $[(11^7), 1, 6]$ is

     $$
     2^5 \cdot 3^2 \cdot 5^2 \cdot 11 \cdot 13 \cdot 17^2 \cdot 19^3 \cdot 23^2 \cdot 29 \cdot 31 \cdot 37^2 \cdot 41 \cdot 3361178017 \cdot 2839893182041
     $$

     (`Papers.arxiv_2206_11901.example5_12_buchanan_rectBatteryCount`).
   - Evaluating the literal printed `t - 1` array yields `135499168508384890925986669601839642302982350`, which differs from the exact count (`Papers.arxiv_2206_11901.thm5_11_printed_11_7_1_term`, `thm5_11_printed_11_7_1_generalized`, `thm5_11_printed_11_7_1_ne`, `thm5_11_printed_11_7_1_generalized_ne`).

### Sharp Repair
Replacing `t - 1` by `-t - 1` in the fifth entry of row `2` (`Papers.arxiv_2206_11901.upperK6`) restores the exact identity for all $m \ge 6$, $n \ge 1$, and $a \ge 1$, proved in `Papers.arxiv_2206_11901.rectBatteryCount_k6_term` and `Papers.arxiv_2206_11901.rectBatteryCount_k6_generalized`.

### 2. Omitted Series-Convergence Hypotheses in Theorems 3.6 and 3.8 (`main.tex:433-443, 669-692`)

### Statement in the Source
Definition 3.2 (`main.tex:386-394` of `arXiv:2206.11901`) defines the generalized hypergeometric function ${}_pF_q(a_1, \ldots, a_p; b_1, \ldots, b_q; z)$ strictly as an infinite series $\sum_{n=0}^{\infty} \frac{(a_1)_n \cdots (a_p)_n}{(b_1)_n \cdots (b_q)_n} \frac{z^n}{n!}$ without analytic continuation. However:

1. **Theorem 3.6 (`main.tex:433-443`)**, citing DLMF Theorem 15.4.20, assumes only $c, c - a, c - b, c - a - b \notin \{0, -1, -2, \ldots\}$, omitting the series-convergence condition $\operatorname{Re}(c - a - b) > 0$.
2. **Theorem 3.8 (`main.tex:669-692`)**, citing DLMF Theorem 16.4.13, assumes $\operatorname{Re}(e - a) > 0$ and $d + e - b - c \notin \{0, -1, -2, \ldots\}$ (sufficient only for the analytically continued function), omitting the series-convergence condition $\operatorname{Re}(d + e - a - b - c) > 0$ required for the right-hand infinite series of Definition 3.2 to converge.

### Formal Divergence Witnesses and Sharp Repairs
In [`HypergeometricIdentities.lean`](Papers/arxiv_2206_11901/HypergeometricIdentities.lean):

1. **Theorem 3.6**: `Papers.arxiv_2206_11901.thm3_6_divergent_witness` verifies that at $(a, b, c) = (1, 2, 3/2)$ all four non-pole exclusions hold, yet `ordinaryHypergeometricCoefficient 1 2 (3 / 2)` is not `Summable` (its real terms are $\ge 1$). Adding `0 < (c - a - b).re` yields the convergent summation theorem `Papers.arxiv_2206_11901.gauss_hypergeometric_one_of_re_pos` (verified jointly non-vacuous at $(1, 1, 3)$ in `thm3_6_nonvacuous`), and `Papers.arxiv_2206_11901.gauss_hypergeometric_one_terminating` establishes the identity in the terminating case $a = -m$ ($m \in \mathbb{N}$).
2. **Theorem 3.8**: `Papers.arxiv_2206_11901.thm3_8_divergent_witness` verifies that at $(a, b, c, d, e) = (1, 0, 2, 1, 2)$ the hypotheses `0 < (e - a).re`, `d + e - b - c ∉ {0, -1, ...}`, and non-resonance `d, e ∉ {0, -1, ...}` all hold and the left-hand series converges to `1`, whereas both right-hand series reduce termwise to the divergent harmonic series `1 / (n + 1)` (`¬ Summable`). Adding the series-convergence hypothesis `0 < (d + e - a - b - c).re` together with non-resonance gives `Papers.arxiv_2206_11901.three_two_contiguous_complex` (and the multi-step expansions `three_two_iter_{one,two,three}_complex`, verified jointly non-vacuous at $(1, 1, 1, 2, 3)$ in `thm3_8_nonvacuous`). All combinatorial applications in Sections 4–5 rely only on the terminating integer version (Theorem 3.9, proved unconditionally in `three_two_contiguous_neg_natCast`).
