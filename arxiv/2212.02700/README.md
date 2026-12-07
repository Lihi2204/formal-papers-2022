# A Symmetric Chain Decomposition of $L(5, n)$ (`arXiv:2212.02700`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A symmetric chain decomposition of $L(5,n)$*
- **Author(s)**: Xiangdong Wen
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2212.02700 (`arXiv:2212.02700v4`, 2022-12-05); arXiv math.CO (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete, self-contained Lean 4 formalization of Xiangdong Wen's construction of a symmetric chain decomposition (SCD) of Young's lattice $L(5, n)$ for every $n \in \mathbb{N}$, proving Stanley's symmetric chain decomposition conjecture whenever $\min(m, n) = 5$.

All definitions, intermediate constructions, generating-function evaluations, algebraic identities, and headline theorems are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axiomatized theorems and no conjectural hypotheses. In Section 4 of the paper, the verification of the six-variable multivariate generating function identity $\sum_{r=1}^9 \sum_{n=0}^\infty \sum_{\vec{a} \in C_r(n)} w(\vec{a}) = \prod_{c=0}^5 (1 - x_c)^{-1}$ was delegated to an external Wolfram Language notebook; here that entire multivariate rational identity is proved formally inside Lean 4 via exact factor elimination over the fraction field of $\mathbb{Z}[[x_0, \dots, x_5]]$.

## Module Map

All declarations live in `namespace Papers.arxiv_2212_02700` and are exported via `Papers/arxiv_2212_02700.lean`:

| Module | Contents | Paper Correspondence |
| --- | --- | --- |
| `Defs.lean` | `YoungLattice m n`, `rank`, `orderIsoYoungDiagram`, `gapTuple`, `weight`, `generatingSeries`, `generatingSeries_mul_prod_one_sub_eq_one` | Sections 1 & 4 |
| `RectanglePeeling.lean` | Recursive rectangle perimeter peeling `peelRect`, `isSymmetricChainDecomp_peelRect`, `RectChainGrid`, `l2Scd`, `isSymmetricChainDecomp_l2Scd` | Section 3 (Figures 1–3) |
| `ParallelChains1to3.lean` | Parallel chain families $C_1, C_2, C_3$ (`chain1Elem`..`chain3Elem`, `chain1Grid`..`chain3Grid`) | Sections 2–3 (Tables 1–3) |
| `ParallelChains4to6.lean` | Parallel chain families $C_4, C_5, C_6$ (`chain4Elem`..`chain6Elem`, `chain4Grid`..`chain6Grid`) | Sections 2–3 (Tables 4–6) |
| `ParallelChains7to9.lean` | Parallel chain families $C_7, C_8, C_9$ (`chain7Elem`..`chain9Elem`, `chain7Grid`..`chain9Grid`) | Sections 2–3 (Tables 7–9) |
| `GeneratingFunctionCore.lean` | Formal power series `PS6`, fraction field `K6`, `gradedSeries`, `segSeries`, `coneSeries`, open/closed segment telescoping | Section 4 |
| `GenSeriesCore.lean` | `gridFamilySeries`, `coeff_gridFamilySeries`, weighted cone parameter reindexing and coordinate shifting, `existsUnique_l2ChainElem` | Section 4 |
| `GenSeries1to3.lean` | Grid sets, formal generating series, and closed rational evaluations for $C_1, C_2, C_3$ (`toK6_fam1Series`..`toK6_fam3Series`) | Section 4 |
| `GenSeries4to6.lean` | Grid sets, formal generating series, and closed rational evaluations for $C_4, C_5, C_6$ (`toK6_fam4Series`..`toK6_fam6Series`) | Section 4 |
| `GenSeries7to9.lean` | Grid sets, formal generating series, and closed rational evaluations for $C_7, C_8, C_9$ (`toK6_fam7Series`..`toK6_fam9Series`) | Section 4 |
| `RationalIdentityDefs.lean` | `coneRat`, `openSegRat`, `closedSegRat`, closed rational expressions `fam1Rat`..`fam4Rat` | Section 4 |
| `RationalIdentityDefs2.lean` | Closed rational expressions `fam5Rat`..`fam9Rat` | Section 4 |
| `RationalIdentityFactors.lean` | The 32 irreducible denominator factors `ratF0`..`ratF31`, `ratFactorsNZ_X6`, and canonical bucket denominators `ratD0`..`ratD102` | Section 4 |
| `RationalIdentityPolys.lean` | Named intermediate quotient polynomials `ratQ1`..`ratQ19` | Section 4 |
| `RationalIdentityBuckets.lean` | Bucket expansions `fam1Rat_buckets`..`fam9Rat_buckets` | Section 4 |
| `RationalIdentitySteps1.lean` | Exact factor elimination steps 1–14 (`elimStep1`..`elimStep14`) | Section 4 |
| `RationalIdentity.lean` | Exact factor elimination steps 15–20, `sum_famRat_eq_inv_prod`, and `sum_famRat_eq_generatingSeries_K6` | Section 4 |
| `Main.lean` | `sum_famSeries_eq_generatingSeries`, `card_filter_allGrids_eq_one`, `scdL5n`, `isSymmetricChainDecomp_scdL5n`, `YoungLattice.transposeIso`, `exists_isSymmetricChainDecomp_of_min_eq_five` | Abstract & Sections 1–4 |

## Headline Results

- `Papers.arxiv_2212_02700.sum_famSeries_eq_generatingSeries`: The sum of the six-variable generating series of $C_1, \dots, C_9$ equals `YoungLattice.generatingSeries 5`.
- `Papers.arxiv_2212_02700.isSymmetricChainDecomp_scdL5n`: For every $n \in \mathbb{N}$, `scdL5n n` is a symmetric chain decomposition (`Order.IsSymmetricChainDecomp YoungLattice.rank (5 * n)`) of `YoungLattice 5 n`.
- `Papers.arxiv_2212_02700.exists_isSymmetricChainDecomp_of_min_eq_five`: For all $m, n \in \mathbb{N}$ with $\min(m, n) = 5$, `YoungLattice m n` admits a symmetric chain decomposition of top rank $m n$.

## Formalization Notes

Source: Xiangdong Wen, *"A symmetric chain decomposition of $L(5,n)$"*, `arXiv:2212.02700` (`main.tex`).
