# Extension of a Method of Gilmer (`arXiv:2211.13139v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Extension of a Method of Gilmer*
- **Author(s)**: Luke Pebody
- **Copyright**: Copyright © 2022 Luke Pebody (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.13139 (`arXiv:2211.13139v1`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

This directory contains a complete Lean 4 formalization (targeting `leanprover/lean4:v4.36.0`) of every compiled definition, lemma, proposition, theorem, and corollary in `GilmerPaper.tex` (`arXiv:2211.13139v1`). All declarations reside strictly inside `namespace Papers.arxiv_2211_13139` and are proved unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axioms.

In addition to the paper's explicit proofs, this formalization supplies full proofs for the two monotonicity lemmas left `"To be proven."` in Section 3 (Lemma 5 and Lemma 6) and for Gilmer's coordinate-by-coordinate Shannon entropy chain-rule and conditional-entropy reduction connecting Theorem 1 and the Abstract to Lemma 3 cited in Section 2. Statements with minor typographical or boundary discrepancies in the source preprint are formalized in repaired form alongside formal counterexamples to the literal wording; see `## Formalization Notes` below. Note also that `Real.binEntropy` in Mathlib uses natural logarithms (nats, where `Real.binEntropy t ≤ Real.log 2 < 1` via `binEntropy_lt_one`), whereas the paper's numerical percentages (`1%`, `(3 - √5) / 2 ≈ 38.1%`) and ratios `H(x^2) / H(x)` are invariant under base conversion (`log 2` cancels in every entropy ratio).

## Module Overview

| Module | Source Section | Key Declarations |
| :--- | :--- | :--- |
| [`EntropyQuotient.lean`](Papers/arxiv_2211_13139/EntropyQuotient.lean) | Section 4 (Lemma 7, `g`, Lemma 8) | `binEntropyDiv`, `bijOn_binEntropyDiv`, `bijOn_binEntropyDiv_Ioo`, `binEntropyDivInv`, `hasDerivAt_binEntropyDivInv`, `strictConvexOn_binEntropyDiv_mul_binEntropyDivInv`, `convexOn_binEntropyDiv_mul_binEntropyDivInv` |
| [`Monotonicity.lean`](Papers/arxiv_2211_13139/Monotonicity.lean) | Section 3 (Lemma 5, Lemma 6) & threshold bounds | `strictMonoOn_binEntropy_sq_div`, `binEntropySqRatio`, `strictMonoOn_binEntropySqRatio`, `strictMonoOn_binEntropy_sq_div_mul`, `binEntropySqDivMulRatio`, `strictMonoOn_binEntropySqDivMulRatio`, `binEntropy_lt_binEntropy_two_mul_sub_sq` |
| [`JointEntropy.lean`](Papers/arxiv_2211_13139/JointEntropy.lean) | Section 5 (Lemma 9, Theorem 10, Corollary 11) | `acePoint`, `aceWeight`, `exists_ace_pair`, `ace_properties`, `exists_counterexample_ace_sq_typo`, `exists_twoPoint_le_sum_binEntropy_mul`, `exists_twoPoint_measure_binEntropy_mul_le`, `mul_binEntropy_div_sq_le_integral_prod`, `isLeast_integral_prod_binEntropy`, `isLeast_integral_prod_binEntropy_of_lt_one`, `mul_binEntropy_div_sq_le_sum_binEntropy_mul`, `exists_nondegenerate_ace_and_nyssa_witness` |
| [`MainLemma.lean`](Papers/arxiv_2211_13139/MainLemma.lean) | Section 2 (Lemma 4, Lemma 3) | `sum_binEntropy_mul_ge_of_weighted_ge`, `sum_binEntropy_union_prob_ge`, `one_lt_binEntropy_two_mul_sub_sq_div`, `binEntropy_sq_div_lt_one`, `exists_eq_binEntropyDivInv_at_binEntropy`, `exists_nondegenerate_main_lemma_witness` |
| [`BinaryChainRule.lean`](Papers/arxiv_2211_13139/BinaryChainRule.lean) | Abstract & Section 2 chain-rule reduction | `condEntropyReal_bool_eq_sum`, `condEntropyRVReal_bool_eq_sum`, `finsetFinMeasurableEquiv`, `shannonEntropyRVReal_finset_fin_eq_sum_condEntropy`, `condEntropyRVReal_bool_or_reduction`, `condEntropyRVReal_union_coord_reduction`, `exists_nondegenerate_union_coord_reduction_witness` |
| [`UnionClosed.lean`](Papers/arxiv_2211_13139/UnionClosed.lean) | Abstract, Section 1 (Theorem 1, Theorem 2) & counterexamples | `shannonEntropyRVReal_union_ge_strong_fin`, `shannonEntropyRVReal_union_ge_strong`, `shannonEntropyRVReal_union_ge_fin`, `shannonEntropyRVReal_union_ge`, `pmfShannonEntropyReal_union_ge_strong_fin`, `pmfShannonEntropyReal_union_ge_strong`, `pmfShannonEntropyReal_union_ge_fin`, `pmfShannonEntropyReal_union_ge`, `condEntropyRVReal_bool_or_ge`, `exists_mem_card_filter_ge_of_unionClosed`, `exists_mem_freq_ge_of_unionClosed`, `exists_mem_card_filter_ge_of_unionClosed_fin`, `exists_unionClosed_singleton_empty_counterexample`, `exists_counterexample_tmain_strict_ineq`, `not_differentiableWithinAt_binEntropyDiv_one`, `exists_nondegenerate_tmain_witness`, `exists_nondegenerate_unionClosed_witness` |

All modules are re-exported from [`../arxiv_2211_13139.lean`](Papers/arxiv_2211_13139/).

## Formalization Notes

The following notes document minor discrepancies between the literal compiled text of `GilmerPaper.tex` (`arXiv:2211.13139v1`) and the repaired Lean 4 statements in `namespace Papers.arxiv_2211_13139`, each paired with a verified standard-Lean-axioms counterexample and sharp repair.

1. **Theorem 1 and Proof of Theorem 2 (`GilmerPaper.tex:43-47, 59-60`, `arXiv:2211.13139v1`)**:
   - Theorem 1 prints $H(A \cup B) \ge \frac{H(\alpha^2)}{H(\alpha)} H(A)$ and the proof of Theorem 2 invokes Theorem 1 to deduce $\frac{H(\alpha^2)}{H(\alpha)} H(A) > H(A)$ for $\alpha < \frac{3 - \sqrt{5}}{2}$.
   - For all $0 < \alpha \le \frac{3 - \sqrt{5}}{2}$, $\alpha^2 < \alpha < \frac{1}{2}$ yields $\frac{H(\alpha^2)}{H(\alpha)} < 1$ (`Papers.arxiv_2211_13139.binEntropy_sq_div_lt_one`), so while the printed weaker inequality holds (`shannonEntropyRVReal_union_ge`, `pmfShannonEntropyReal_union_ge`), the strict inequality $> H(A)$ fails for every distribution with $H(A) > 0$.
   - **Counterexample**: `Papers.arxiv_2211_13139.exists_counterexample_tmain_strict_ineq` (`UnionClosed.lean`), at $\alpha = 1/3$ and $\mu = \frac{2}{3}\delta_\emptyset + \frac{1}{3}\delta_{\{0\}}$ on subsets of $\mathrm{Fin}\,1$ (verified in both nats and base-2 bits).
   - **Repair**: Applying Lemma 3 (`sum_binEntropy_union_prob_ge`) through Gilmer's chain-rule reduction yields the intended stronger factor $\frac{H(2\alpha - \alpha^2)}{H(\alpha)}$ (strictly $> 1$ on $(0, \frac{3 - \sqrt{5}}{2})$ via `one_lt_binEntropy_two_mul_sub_sq_div`), formalized in `shannonEntropyRVReal_union_ge_strong`, `shannonEntropyRVReal_union_ge_strong_fin`, `pmfShannonEntropyReal_union_ge_strong`, and `pmfShannonEntropyReal_union_ge_strong_fin`.

2. **Union-Closed Sets Theorem (Theorem 2, `GilmerPaper.tex:50-54`, `arXiv:2211.13139v1`)**:
   - The printed hypotheses "$\mathcal{F} \subseteq 2^{[n]}$ union-closed, $\mathcal{F} \ne \emptyset$" allow the singleton family $\mathcal{F} = \{\emptyset\}$, where every element has frequency $0 < \frac{3 - \sqrt{5}}{2}$.
   - **Counterexample**: `Papers.arxiv_2211_13139.exists_unionClosed_singleton_empty_counterexample` (`UnionClosed.lean`).
   - **Repair**: Adding the standard hypothesis `F ≠ {∅}` yields `exists_mem_card_filter_ge_of_unionClosed`, `exists_mem_freq_ge_of_unionClosed`, and `exists_mem_card_filter_ge_of_unionClosed_fin` (`UnionClosed.lean`, on canonical `Finset.IsUnionClosed` and `Finset.memberFreq`).

3. **Codomain and Boundary Derivative of $f(x) = H(x)/x$ (`GilmerPaper.tex:107-109, 116-118`, `arXiv:2211.13139v1`)**:
   - Lemma 7 states that $f(x) = H(x)/x$ maps $(0, 1]$ onto $(0, \infty)$, and lines `116-118` state that for all $y \ge 0$ with $g(y) = x$, $g$ is differentiable at $y$ with derivative $1/f'(x)$. At $x = 1 \in (0, 1]$, however, $f(1) = 0 \notin (0, \infty)$, and at $y = 0$ ($x = g(0) = 1$), $f$ is not left-differentiable at $1$.
   - **Counterexamples**: `Papers.arxiv_2211_13139.exists_mem_Ioc_binEntropyDiv_notMem_Ioi` (`EntropyQuotient.lean`) and `Papers.arxiv_2211_13139.not_differentiableWithinAt_binEntropyDiv_one` (`UnionClosed.lean`).
   - **Repair**: `bijOn_binEntropyDiv` proves the bijection $(0, 1] \to [0, \infty)$, `bijOn_binEntropyDiv_Ioo` proves $(0, 1) \to (0, \infty)$, and `hasDerivAt_binEntropyDivInv` proves $g'(y) = g(y)^2 / \log(1 - g(y)) = 1/f'(g(y))$ for all $y > 0$ (`EntropyQuotient.lean`).

4. **Joint-Entropy Collapse Inequality (Lemma 9, `GilmerPaper.tex:170, 203`, `arXiv:2211.13139v1`)**:
   - Item 3 prints $p_1^2 H(x_1^2) + 2p_1 p_2 H(x_1 x_2) + p_2^2 H(x_2^2) \ge q^2 H(y)^2$ (and line `203` prints $H(x_1)^2, H(x_2)^2$), whereas line `201` of the proof derives and uses $q^2 H(y^2)$.
   - **Counterexample**: `Papers.arxiv_2211_13139.exists_counterexample_ace_sq_typo` (`JointEntropy.lean`), at $p_1 = p_2 = 1/2$, $x_1 = x_2 = 1/10$, $q = 1$, $y = 1/10$ (in both nats and base-2 bits).
   - **Repair**: `Papers.arxiv_2211_13139.ace_properties` (`JointEntropy.lean`) proves the intended inequality with $q^2 H(y^2)$.

5. **Strict vs. Non-Strict Inverse Comparison (`GilmerPaper.tex:236-240, 244, 268`, `arXiv:2211.13139v1`)**:
   - The proofs of Corollary 11 and Lemma 4 write $f(v) = u/t \le H(t)/t = f(t)$ and deduce strict inequality $t < v$; because $f$ is strictly decreasing on $(0, 1]$, this implies only $t \le v$, with equality $t = v$ at $u = H(t)$.
   - **Boundary witness**: `Papers.arxiv_2211_13139.exists_eq_binEntropyDivInv_at_binEntropy` (`MainLemma.lean`) at $t = 1/2$, $u = H(1/2)$.
   - **Repair**: The sharp weak bound $t \le v$ suffices for both `exists_measure_integral_prod_eq_mul_binEntropy_div_sq` (`JointEntropy.lean`) and `sum_binEntropy_mul_ge_of_weighted_ge` (`MainLemma.lean`), which also handle the degenerate cases $u = 0$ and $t = 1$. In natural-log nats, $H(t) \le \log 2 < 1$ (`binEntropy_lt_one`), so $u \le H(t)$ automatically implies $u < 1$; in base-2 bits, $H_2(1/2) = 1$ attains $u = 1$ as a valid boundary point where `isLeast_integral_prod_binEntropy` still holds.
