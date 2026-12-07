# A Class of Few-Lee Weight $\mathbb{Z}_2[u]$-Linear Codes Using Simplicial Complexes and Minimal Codes via Gray Map

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A class of few-Lee weight $\mathbb{Z}_2[u]$-linear codes using simplicial complexes and minimal codes via Gray map*
- **Author(s)**: Pramod Kumar Kewat, Nilay Kumar Mondal
- **Copyright**: Copyright © 2022 Pramod Kumar Kewat, Nilay Kumar Mondal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.06470 (`arXiv:2205.06470v2`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

This formalization covers all definitions, lemmas, propositions, theorems, tables, remarks, and concrete examples in `arXiv:2205.06470v2`, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s. All paper-specific definitions, theorems, and instances reside inside `namespace Papers.arxiv_2205_06470`, built on reusable foundations in `PaperLib.InformationTheory.Coding` (`LeeGray`, `SimplicialComplex`, `MinimalCode`) together with `Mathlib` and `TauCeti`.

Where statements in `arXiv:2205.06470v2` omit a hypothesis or misstate an index bound or weight count (specifically Lemma 3.1(2), the $E = F$ case of Table 3.2 / Example 4.2 / Theorem 4.5 Case II, and the $n = 0$ five-weight instances in Examples 4.6(3) and 4.7(4)), the formalization proves the exact repaired statements alongside compiling Lean counterexamples to the unconditioned source claims. Full details appear in [Formalization Notes](#formalization-notes).

## Module Overview & Source Correspondence

| Source Section / Item | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Preliminaries: Gray map $\phi, \Phi$, Lee metric, self-orthogonality criterion | `PaperLib.InformationTheory.Coding.LeeGray` | `TauCeti.leeWeight`, `TauCeti.grayMap`, `TauCeti.hammingNorm_grayMap`, `TauCeti.grayImage`, `TauCeti.weightEnumerator_grayImage`, `TauCeti.isSelfOrthogonal_grayImage_of_four_dvd_leeWeight` |
| Preliminaries: Single-generator simplicial complexes, generating polynomial (Eq. 1, Lemma 2.1), disjointness counts (Lemma 2.2) | `PaperLib.InformationTheory.Coding.SimplicialComplex` | `TauCeti.singleGenSimplicialComplex`, `TauCeti.simplicialGenPoly_singleGenSimplicialComplex`, `TauCeti.sum_negOnePow_dotProduct_compl_singleGenSimplicialComplex`, `TauCeti.card_filter_nonempty_disjoint`, `TauCeti.symmDiffPairCount` |
| Preliminaries: Minimal linear codes | `PaperLib.InformationTheory.Coding.MinimalCode` | `TauCeti.LinearCode.IsMinimalCode` |
| Section 2 & Section 3 (Eq. 2): Mixed ring $\mathcal{R} = \mathbb{Z}_2\mathbb{Z}_2[u]$, defining set $L$, code $C_L$, Lee weight formula | [`MixedRingCode.lean`](Papers/arxiv_2205_06470/MixedRingCode.lean) | `MixedRing`, `MixedWord`, `mixedInner`, `definingSet`, `card_definingSet`, `codewordMap`, `simplicialMixedCode`, `two_mul_leeWeight_codewordMap`, `leeWeight_codewordMap_eq` |
| Section 3, Lemma 3.1: Joint disjointness and symmetric-difference pair identities | [`WeightDistribution.lean`](Papers/arxiv_2205_06470/WeightDistribution.lean) | `card_not_disjoint_not_disjoint_eq`, `card_not_disjoint_disjoint_eq`, `card_disjoint_not_disjoint_eq`, `sum_symmDiffPairCount_zero_eq` |
| Section 3, Theorem 3.2, Table 3.1 & Remark 3.3: Size, Lee weight distribution, and homogeneous Lee weight enumerator of $C_L$ | [`WeightDistribution.lean`](Papers/arxiv_2205_06470/WeightDistribution.lean) | `tableLeeWeight`, `tablePreimageFreq`, `piece`, `leeWeight_codewordMap_of_mem_piece`, `card_piece_eq_tablePreimageFreq`, `card_ker_codewordMap`, `card_simplicialMixedCode`, `leeWeightDistribution_simplicialMixedCode`, `card_ker_mul_leeWeightEnumerator` |
| Section 3, Table 3.2: Lee weight distribution and enumerator for $\|D\| = \|E\| = \|F\| = m - 1$ ($E \neq F$ and $E = F$) | [`WeightDistributionTable32.lean`](Papers/arxiv_2205_06470/WeightDistributionTable32.lean) | `leeWeightDistribution_of_card_eq_sub_one`, `leeWeightEnumerator_of_card_eq_sub_one` |
| Section 3, Examples 3.4–3.7 & Section 3 counterexamples | [`WeightExamples.lean`](Papers/arxiv_2205_06470/WeightExamples.lean) | `section3_example1`, `section3_example2`, `section3_example3`, `section3_example4`, `lemma3_1_literal_sum_counterexample`, `table3_2_equal_EF_counterexample` |
| Section 4, Proposition 4.1 & Example 4.2: Doubly-even self-orthogonality and $[2^{3m-2}, 3m-1, 2^{3m-4}]$ ($E \neq F$) / $[2^{3m-2}, 3m-1, 2^{3m-3}]$ ($E = F$) parameters | [`GrayImageAndMinimal.lean`](Papers/arxiv_2205_06470/GrayImageAndMinimal.lean) | `four_dvd_leeWeight_of_mem_simplicialMixedCode`, `isSelfOrthogonal_grayImage_simplicialMixedCode`, `section4_example1_params`, `section4_example1_equal_EF_counterexample` |
| Section 4, Lemma 4.4: Binary Ashikhmin–Barg minimality condition | [`GrayImageAndMinimal.lean`](Papers/arxiv_2205_06470/GrayImageAndMinimal.lean) | `IsMinimalCodeword`, `isMinimalCode_one_iff_forall_isMinimalCodeword`, `maxNonzeroWeight`, `ashikhmin_barg_binary_forall_isMinimalCodeword`, `ashikhmin_barg_binary` |
| Section 4, Example 4.3 & Theorem 4.5: Parameters, weight ratio, and minimality of $\Phi(C_L)$ | [`GrayImageAndMinimal.lean`](Papers/arxiv_2205_06470/GrayImageAndMinimal.lean) | `section4_example2_params`, `grayImage_simplicialMixedCode_weightRatio`, `simplicialMixedCode_grayImage_isMinimalCode`, `simplicialMixedCode_grayImage_forall_isMinimalCodeword`, `thm4_2_case_two_weightRatio`, `thm4_2_case_two_equal_EF_counterexample` |
| Section 4, Examples 4.6–4.7, five-weight $n = 0$ counterexamples & joint non-vacuity witness | [`MinimalCodeExamples.lean`](Papers/arxiv_2205_06470/MinimalCodeExamples.lean) | `section4_example3_part1`, `section4_example3_part2`, `section4_example3_part3_five_weights_counterexample`, `section4_example4_part1`, `section4_example4_part2`, `section4_example4_part3`, `section4_example4_part4_five_weights_counterexample`, `joint_intended_domain_nonvacuity_witness` |

## Formalization Notes

This section records verified statement discrepancies between the compiled LaTeX source of Pramod Kumar Kewat and Nilay Kumar Mondal, *A class of few-Lee weight $\mathbb{Z}_2[u]$-linear codes using simplicial complexes and minimal codes via Gray map* (`arXiv:2205.06470v2`), and the exact mathematical behavior of the objects defined therein. Each item is accompanied by a compiling Lean 4 counterexample on the paper's actual objects as well as the proved repaired statement.

### 1. Summation Index Limits in Lemma 3.1(2)

- **Source location**: `arXiv:2205.06470v2`, Section 3, Lemma 3.1(2) (`main.tex:196, 213`, statement and proof).
- **Discrepancy**: For $D, E \subseteq [m]$ and $i \in \{0, 1, 2\}$, $T'_i$ is defined as
  $$T'_i = \bigl|\{(X, Y) \mid \emptyset \neq X, Y \subseteq [m],\; X \neq Y,\; \chi(Y \mid E) = 0,\; \chi(X \mid D) + \chi(X \oplus Y \mid D) = i\}\bigr|.$$
  The source statement and proof assert that $\sum_{i=1}^{3} T'_i = (2^m - 2^{m - |E|})(2^m - 2)$. Because $\chi$ takes values in $\{0, 1\}$, we always have $\chi(X \mid D) + \chi(X \oplus Y \mid D) \in \{0, 1, 2\}$ and $T'_3 = 0$, whereas pairs with $\chi(X \mid D) = \chi(X \oplus Y \mid D) = 0$ are counted in $T'_0$. Thus the literal sum $\sum_{i=1}^{3} T'_i = T'_1 + T'_2$ omits $T'_0$.
- **Lean counterexample**: `Papers.arxiv_2205_06470.lemma3_1_literal_sum_counterexample` in [`WeightExamples.lean`](Papers/arxiv_2205_06470/WeightExamples.lean) instantiates $m = 2$, $D = \{0\}$, $E = \{1\}$ (corresponding to 1-indexed $\{1\}, \{2\} \subseteq [2]$) and proves that $\sum_{i=1}^{3} T'_i = 2 \neq (2^2 - 2^{2 - 1})(2^2 - 2) = 4$.
- **Repaired statement**: Summing over the intended index range $i \in \{0, 1, 2\}$ yields $\sum_{i=0}^{2} T'_i = (2^m - 2^{m - |E|})(2^m - 2)$, proved in `Papers.arxiv_2205_06470.sum_symmDiffPairCount_zero_eq` in [`WeightDistribution.lean`](Papers/arxiv_2205_06470/WeightDistribution.lean).

### 2. Missing $E \neq F$ Hypothesis in Table 3.2, Example 4.2, and Theorem 4.5 Case II

- **Source location**: `arXiv:2205.06470v2`, Section 3, Table 3.2 and Remark 3.3 (`main.tex:518-532, 589-591`); Section 4, Example 4.2 and Theorem 4.5 Case II (`main.tex:621-623, 635-643`).
- **Discrepancy**: When $|D| = |E| = |F| = m - 1$ with $m > 1$, the general frequency formulas in Table 3.1 depend on $|E \cup F|$ and $|E \cap F|$:
  - When $E \neq F$, we have $|E \cup F| = m$ and $|E \cap F| = m - 2$, so $f_6 + f_{18} + f_{47} + f_{48} = 4$ and $f_{13} + f_{14} + f_{32} + f_{56} = 4$. Dividing by $|\ker(f)| = 2$ gives the five Lee weights $0$, $2^{3m - 3}$, $2^{3m - 2}$, $2^{3m - 3} + 2^{3m - 4}$, and $2^{3m - 4}$ with frequencies $1$, $2^{3m - 1} - 6$, $1$, $2$, and $2$ (Table 3.2), minimum Hamming distance $w_0 = 2^{3m - 4}$ for $\Phi(C_L)$ (Example 4.2), and weight ratio $w_0 / w_\infty = 1 / 4$ (Theorem 4.5 Case II).
  - When $E = F$, however, $|E \cup F| = |E \cap F| = m - 1$, so $2^{|E| - |E \cap F|} - 1 = 0$ and $2^{m - |F|} - 2^{m - |E \cup F|} = 0$. Consequently $f_6 + f_{18} + f_{47} + f_{48} = 0$ and $f_{13} + f_{14} + f_{32} + f_{56} = 0$: the intermediate weights $2^{3m - 3} + 2^{3m - 4}$ and $2^{3m - 4}$ have multiplicity $0$, leaving a three-Lee-weight code with weights $0$, $2^{3m - 3}$, and $2^{3m - 2}$ and frequencies $1$, $2^{3m - 1} - 2$, and $1$. The binary Gray image $\Phi(C_L)$ then has minimum distance $w_0 = 2^{3m - 3}$ rather than $2^{3m - 4}$, and weight ratio $w_0 / w_\infty = 1 / 2$ rather than $1 / 4$ (note that $1 / 2 \le 1 / 2$, so the main conclusion of Theorem 4.5—that the Ashikhmin–Barg sufficient condition $w_0 / w_\infty > 1 / 2$ does not apply when $n = m - 1$—still holds).
- **Lean counterexamples**: For $m = 2$ and $D = E = F = \{0\}$ (so $|D| = |E| = |F| = 1 = m - 1$ with $m > 1$):
  - `Papers.arxiv_2205_06470.table3_2_equal_EF_counterexample` in [`WeightExamples.lean`](Papers/arxiv_2205_06470/WeightExamples.lean) shows that the frequencies at Lee weights $8$, $4$, and $12$ are $30$, $0$, and $0$ rather than $26$, $2$, and $2$.
  - `Papers.arxiv_2205_06470.section4_example1_equal_EF_counterexample` in [`GrayImageAndMinimal.lean`](Papers/arxiv_2205_06470/GrayImageAndMinimal.lean) shows that $\Phi(C_L)$ has minimum distance $8$ rather than $2^{3 \cdot 2 - 4} = 4$.
  - `Papers.arxiv_2205_06470.thm4_2_case_two_equal_EF_counterexample` in [`GrayImageAndMinimal.lean`](Papers/arxiv_2205_06470/GrayImageAndMinimal.lean) shows that $w_0 / w_\infty = 1 / 2 \neq 1 / 4$.
- **Repaired statements**: The exact formulas distinguishing $E = F$ and $E \neq F$ are proved in `leeWeightDistribution_of_card_eq_sub_one` and `leeWeightEnumerator_of_card_eq_sub_one` ([`WeightDistributionTable32.lean`](Papers/arxiv_2205_06470/WeightDistributionTable32.lean)), `section4_example1_params` ([`GrayImageAndMinimal.lean`](Papers/arxiv_2205_06470/GrayImageAndMinimal.lean)), and `thm4_2_case_two_weightRatio` ([`GrayImageAndMinimal.lean`](Papers/arxiv_2205_06470/GrayImageAndMinimal.lean)).

### 3. Weight Count for $n = 0$ in Examples 4.6(3) and 4.7(4)

- **Source location**: `arXiv:2205.06470v2`, Section 4, Example 4.6(3) ($m = 3, n = 0$, `main.tex:650`) and Example 4.7(4) ($m = 4, n = 0$, `main.tex:660`).
- **Discrepancy**: In both examples, $D = E = F = \emptyset$ ($n = 0$), so $|D| = |E| = |F| = 0$ and $|L| = (2^m - 1)^3$. The source describes $\Phi(C_L)$ as a seven-weight minimal binary linear code in both cases. However, evaluating Table 3.1 at $|D| = |E| = |F| = 0$ ($m \ge 3$) shows that:
  1. The four entries $k \in \{3, 5, 9, 11\}$ carry non-integer rational Lee weights $|L| \pm \frac{1}{2}(2^m - 1)^2$ and $|L| \pm \frac{1}{2}(2^m - 1)$, each with frequency $0$.
  2. The central Lee weight $|L|$ ($343$ for $m = 3$; $3375$ for $m = 4$) has total frequency $0$ because the remaining nonzero frequencies in Table 3.1 sum to $(2^{3m} - 1)$ (namely, $2(2^m - 1)$ from $k \in \{2, 7\}$, $(2^m - 1)(2^{m+1} - 3)$ from $k \in \{6, 8\}$, and the frequencies from $k \in \{4, 10, 12\}$ at weights $|L| \pm \frac{1}{2}\bigl((2^m - 1)^2 - (2^m - 1)\bigr)$ and $|L| + (2^m - 1)$, leaving $2^{3m} - 1 - (2^{3m} - 1) = 0$ codewords of Lee weight $|L|$).
  3. The pairs $\{k = 2, k = 7\}$ and $\{k = 6, k = 8\}$ produce identical weights $|L| + (2^m - 1)^2$ and $|L| - (2^m - 1)$, respectively.

  Hence $\Phi(C_L)$ is a **five-weight** minimal binary linear code in both $n = 0$ instances:
  - For $m = 3, n = 0$ ($[686, 9, 336]$): the nonzero weights are $\{336, 340, 344, 364, 392\}$ with homogeneous weight enumerator
    $$X^{686} + 91 X^{350} Y^{336} + 98 X^{346} Y^{340} + 294 X^{342} Y^{344} + 14 X^{322} Y^{364} + 14 X^{294} Y^{392}.$$
  - For $m = 4, n = 0$ ($[6750, 12, 3360]$): the nonzero weights are $\{3360, 3368, 3376, 3480, 3600\}$ with homogeneous weight enumerator
    $$X^{6750} + 435 X^{3390} Y^{3360} + 450 X^{3382} Y^{3368} + 3150 X^{3374} Y^{3376} + 30 X^{3270} Y^{3480} + 30 X^{3150} Y^{3600}.$$
- **Lean counterexamples**: `Papers.arxiv_2205_06470.section4_example3_part3_five_weights_counterexample` and `Papers.arxiv_2205_06470.section4_example4_part4_five_weights_counterexample` in [`MinimalCodeExamples.lean`](Papers/arxiv_2205_06470/MinimalCodeExamples.lean) prove the exact five-element nonzero weight sets and show that the cardinality of the set of nonzero Hamming weights is $5 \neq 7$.
