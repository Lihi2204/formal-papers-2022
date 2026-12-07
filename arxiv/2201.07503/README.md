# Dual-Code Bounds on Multiple Concurrent (Local) Data Recovery

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

- **Title:** Dual-Code Bounds on Multiple Concurrent (Local) Data Recovery
- **Authors:** Gianira N. Alfarano, Alberto Ravagnani, Emina Soljanin
- **Source:** [`arXiv:2201.07503v2`](https://arxiv.org/abs/2201.07503) (`forarxiv.tex`, figure `MDSregionBounds.pdf`)
- **License:** Adapted from `arXiv:2201.07503v2` (CC BY 4.0); see `SOURCE_LICENSE.txt`.

## Scope

This formalization covers all definitions, propositions, lemmas, theorems, corollaries, remarks, and worked examples (including Figure 1) from the compiled source of `arXiv:2201.07503v2`. Every declaration is isolated inside `namespace Papers.arxiv_2201_07503` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

| Module | Source Section (`forarxiv.tex`) | Key Formalized Results |
|:--- |:--- |:--- |
| [`Papers/arxiv_2201_07503/Basic.lean`](Papers/arxiv_2201_07503/Basic.lean) | Section 2 (Definitions 2.2, 2.4, 2.5, Remark 2.6) & Section 3 (Proposition 3.1, Definition 3.2, Proposition 3.3) | `RecoverySystem`, `FeasibleAllocation`, `serviceRateRegionOfSystem`, `serviceRateRegionOfSystem_smul_one`, `serviceRateRegionOfSystem_mono`, `serviceRateRegionOfSystem_minRecoverySystem_eq_all` |
| [`Papers/arxiv_2201_07503/FirstDualBound.lean`](Papers/arxiv_2201_07503/FirstDualBound.lean) | Section 4 (Lemma 4.1, Remark 4.2) & Subsection 4.1 (Proposition 4.4, Corollary 4.5, Theorem 4.6, Corollary 4.7) | `total_capacity_bound`, `sum_demand_le_card_div_of_card_ge`, `isRecoverySet_iff_mem_or_exists_dual`, `isMinimalRecoverySet_iff_eq_singleton_or_exists_dual`, `mem_or_sub_le_card_of_isRecoverySet`, `eq_singleton_or_sub_le_card_of_isMinimalRecoverySet`, `first_dual_distance_bound`, `mds_service_rate_bound` |
| [`Papers/arxiv_2201_07503/SecondDualBound.lean`](Papers/arxiv_2201_07503/SecondDualBound.lean) | Subsection 4.2 (Notation 4.9, Proposition 4.10, Theorem 4.11, Proposition 4.14) | `extendedGenMatrix`, `dualExtendedSupportWeights`, `gammaParam`, `deltaOneParam`, `deltaTwoParam`, `omegaParam`, `isRecoverySet_iff_exists_extended_dual`, `omegaParam_eq_card_minWeightRecoverySets`, `second_dual_distance_bound`, `systematic_params_of_three_le_dualDistance`, `first_dual_distance_bound_of_second_bound` |
| [`Papers/arxiv_2201_07503/Examples.lean`](Papers/arxiv_2201_07503/Examples.lean) | Section 2 & Subsection 4.2 (Example 2.3, Example 2.7 + Figure 1, Example 4.12) | `mdsEx42Matrix_bound_sharp`, `reedMullerEx_params`, `reedMullerEx_not_sharp` |
| [`Papers/arxiv_2201_07503/FiniteFieldExamples.lean`](Papers/arxiv_2201_07503/FiniteFieldExamples.lean) | Subsection 4.2 (Example 4.13 for $[5,3]_8$, Example 4.15 for $[5,3]_7$) | `f8Ex_params`, `f8Ex_second_bound`, `f7Ex_params`, `f7Ex_second_strictly_stronger` |
| [`Papers/arxiv_2201_07503/Errata.lean`](Papers/arxiv_2201_07503/Errata.lean) | Discrepancies in Proposition 4.4, Corollary 4.5, and Example 2.3 | `counterexample_prop_dualcodewords_and_cor_size_recovery`, `counterexample_ex_MDScode_superset` |
| [`Papers/arxiv_2201_07503.lean`](Papers/arxiv_2201_07503/) | Root entry point | Re-exports all modules above |

## Formalization Notes

The following discrepancies occur in the compiled source of Gianira N. Alfarano, Alberto Ravagnani, and Emina Soljanin, *Dual-Code Bounds on Multiple Concurrent (Local) Data Recovery*, [`arXiv:2201.07503v2`](https://arxiv.org/abs/2201.07503) (`forarxiv.tex`). Neither affects the main bounds (Theorem 4.6, Corollary 4.7, Theorem 4.11), which hold as stated.

### 1. Non-minimal supersets $R \supsetneq \{i\}$ in Proposition 4.4 and Corollary 4.5

- **Source location:** `arXiv:2201.07503v2`, Subsection 4.1, Proposition 4.4 and Corollary 4.5 (`forarxiv.tex`, lines 503–528).
- **Discrepancy:**
  - Proposition 4.4 states that for systematic $G$, $R \subseteq \{1,\dots,n\}$, and $i \in \{1,\dots,k\}$, $R \in \mathcal{R}_i^{\mathrm{all}}$ if and only if $R = \{i\}$ or there exists $x \in \mathcal{C}^\perp$ with $\sigma(x) \subseteq R \cup \{i\}$ and $i \in \sigma(x)$.
  - Corollary 4.5 deduces that if $R \in \mathcal{R}_i^{\mathrm{all}}$, then $R = \{i\}$ or $|R| \ge d^\perp - 1$.
  - By Definition 2.2 (`forarxiv.tex`, lines 283–284), $\mathcal{R}_i^{\mathrm{all}}$ contains all supersets $R \subseteq \{1,\dots,n\}$ whose columns span $e_i$. When $G$ is systematic ($G^i = e_i$), any superset $R \supsetneq \{i\}$ satisfies $i \in R$ and hence belongs to $\mathcal{R}_i^{\mathrm{all}}$ even when $R \ne \{i\}$, no dual codeword has support inside $R \cup \{i\}$, and $|R| < d^\perp - 1$ (whenever $d^\perp \ge 4$).
- **Counterexample:** For the systematic $[5, 3]_5$ MDS generator matrix
  $$G = \begin{pmatrix} 1 & 0 & 0 & 1 & 1 \\ 0 & 1 & 0 & 1 & 2 \\ 0 & 0 & 1 & 1 & 3 \end{pmatrix} \in \mathbb{F}_5^{3 \times 5}$$
  with $d^\perp = 4$, the set $R = \{1, 2\}$ (`{0, 1}` in 0-based indexing) belongs to $\mathcal{R}_1^{\mathrm{all}}$ with $R \ne \{1\}$, has no dual codeword supported in $\{1, 2\}$, and satisfies $|R| = 2 < 3 = d^\perp - 1$. Formalized in `counterexample_prop_dualcodewords_and_cor_size_recovery` in [`Papers/arxiv_2201_07503/Errata.lean`](Papers/arxiv_2201_07503/Errata.lean).
- **Adjusted formulation:**
  - For all recovery sets $R \in \mathcal{R}_i^{\mathrm{all}}$, replace the condition $R = \{i\}$ with $i \in R$: `isRecoverySet_iff_mem_or_exists_dual` and `mem_or_sub_le_card_of_isRecoverySet` ($i \in R \lor |R| \ge d^\perp - 1$) in [`Papers/arxiv_2201_07503/FirstDualBound.lean`](Papers/arxiv_2201_07503/FirstDualBound.lean).
  - With the literal condition $R = \{i\}$, both statements hold for minimal recovery sets $R \in \mathcal{R}_i^{\mathrm{min}}$: `isMinimalRecoverySet_iff_eq_singleton_or_exists_dual` and `eq_singleton_or_sub_le_card_of_isMinimalRecoverySet` in [`Papers/arxiv_2201_07503/FirstDualBound.lean`](Papers/arxiv_2201_07503/FirstDualBound.lean).

### 2. Omitted supersets in Example 2.3

- **Source location:** `arXiv:2201.07503v2`, Section 2, Example 2.3 (`forarxiv.tex`, lines 302–305).
- **Discrepancy:** For $G = \begin{pmatrix} 1 & 0 & 1 & 1 \\ 0 & 1 & 2 & 1 \end{pmatrix} \in \mathbb{F}_3^{2 \times 4}$, the paper writes
  $$\mathcal{R}_1^{\mathrm{all}} = \{\{1\}, \{2,3\}, \{2,4\}, \{3,4\}, \{2,3,4\}\}, \qquad \mathcal{R}_2^{\mathrm{all}} = \{\{2\}, \{1,3\}, \{1,4\}, \{3,4\}, \{1,3,4\}\},$$
  omitting the non-singleton supersets containing $\{1\}$ (such as $\{1, 2\}$) from $\mathcal{R}_1^{\mathrm{all}}$ and the non-singleton supersets containing $\{2\}$ (such as $\{1, 2\}$) from $\mathcal{R}_2^{\mathrm{all}}$.
- **Counterexample & repair:** `counterexample_ex_MDScode_superset` in [`Papers/arxiv_2201_07503/Errata.lean`](Papers/arxiv_2201_07503/Errata.lean) verifies $\{1, 2\} \in \mathcal{R}_1^{\mathrm{all}} \cap \mathcal{R}_2^{\mathrm{all}}$ and $|\mathcal{R}_1^{\mathrm{all}}| = |\mathcal{R}_2^{\mathrm{all}}| = 12$; the complete 12-element lists for $\mathcal{R}_i^{\mathrm{all}}$ and 4-element lists for $\mathcal{R}_i^{\mathrm{min}}$ are proved in `mdsEx42Matrix_allRecovery_zero`, `mdsEx42Matrix_allRecovery_one`, `mdsEx42Matrix_minRecovery_zero`, and `mdsEx42Matrix_minRecovery_one` in [`Papers/arxiv_2201_07503/Examples.lean`](Papers/arxiv_2201_07503/Examples.lean).

## Source & Attribution

- **Source paper:** Gianira N. Alfarano, Alberto Ravagnani, Emina Soljanin, *Dual-Code Bounds on Multiple Concurrent (Local) Data Recovery*, [`arXiv:2201.07503v2`](https://arxiv.org/abs/2201.07503) (`forarxiv.tex`).
- **Original copyright & license:** Copyright © 2022 the author(s), licensed under Creative Commons Attribution 4.0 International ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)). See `SOURCE_LICENSE.txt`.
- **Adaptation & disclaimer:** This Lean 4 formalization is an adapted work translating the mathematical definitions, theorems, and proofs of `arXiv:2201.07503v2` into Lean 4. It is provided without warranties of any kind (see [CC BY 4.0 Legal Code](https://creativecommons.org/licenses/by/4.0/legalcode)), and no endorsement by the original authors is implied.
