# Computing the optimal BWT of very large string collections (`arXiv:2212.01156`)

A `sorry`-free Lean 4 formalization of the mathematical definitions, structural theorems,
single-pass optimal-BWT algorithm (Algorithm 1), SAIS and BCR SAP-construction invariants, and
worked DNA examples from Cenzato, Guerrini, Lipták, and Rosone (`arXiv:2212.01156`), verified
unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Computing the optimal BWT of very large string collections*
- **Author(s)**: Davide Cenzato, Veronica Guerrini, Zsuzsanna Lipták, Giovanna Rosone
- **Copyright**: Copyright © 2022 Davide Cenzato, Veronica Guerrini, Zsuzsanna Lipták, Giovanna Rosone (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.01156 (`arXiv:2212.01156`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical content in Sections 1–3 and the worked examples of `main.tex`
is formalized without `sorry` under standard Lean axioms. Section 4 (`Tables 2–3`, `Figures 2–3`)
reports empirical benchmarks of the C++ tool `optimalBWT` on sequencing datasets and is outside
formal theorem-proving scope; the theoretical grouping property of the `rlo`/colex heuristic noted
in Section 4 (`main.tex:516–517`) is formalized (`colexBWT_sapIntervals_sorted`).

## Module Structure

All declarations live in `namespace Papers.arxiv_2212_01156` and are re-exported by
`Papers/arxiv_2212_01156.lean`:

- **`Papers/arxiv_2212_01156/Defs.lean`**: Parikh vectors (`parikhVec`), equal-letter run counts
  (`numRuns`), lexicographic and colexicographic orders (`listLexLe`, `colexLt`, `colexLe`),
  single-string suffix-array and rotation BWTs (`singleBWT`, `rotationBWT`,
  `singleBWT_eq_rotationBWT`), multidollar string-collection BWTs (`concatBWT`, `noConcatBWT`,
  `mdolBWT`), SAP-array (`sapArray`, `sapIntervals`), interesting intervals
  (`IsInterestingInterval`), and the reduced SAP-array (`reducedSapArray`, `reducedSapIntervals`).
- **`Papers/arxiv_2212_01156/Permutations.lean`**: Exact invariance of `totalLen`, `sapArray`,
  `reducedSapArray`, and per-interval Parikh vectors under arbitrary input permutations
  `π : Equiv.Perm (Fin k)`; pointwise invariance outside interesting intervals; `dolEBWT` and
  `colexBWT` grouping; and exact simultaneous realizability (`realizePerm_mdolBWT`) of arbitrary
  duplicate-free per-interval character orderings via a concrete input permutation.
- **`Papers/arxiv_2212_01156/OptBWT.lean`**: Exact border-match dynamic program (`dpStep`,
  `optDP`, `optMatches`, `dp_numRuns_lower_bound`), computable single-pass stack implementation of
  Algorithm 1 (`OptBWTState`, `flushStackBWT`, `processParikh`, `finishOptBWT`, `algoOpt`,
  `optBWT`, `optBWTFromReducedSap`), universal optimality (`optBWT_optimal`), permutation
  realizability (`optBWT_realizable`), and equivalence of using `sapArray` vs. `reducedSapArray`
  (`optBWT_of_reducedSap_eq_optBWT`).
- **`Papers/arxiv_2212_01156/SAPConstruction.lean`**: SAIS SAP-propagation and bucket induction
  (`prevPos`, `induceStep`, `sais_sap_propagation`, `sais_sap_interval_length`,
  `sais_sap_nontrivial_iff`, `sais_global_induce_bucket`) and BCR right-to-left incremental
  construction (`maxStringLen`, `bcrSortedSuffixes`, `bcrSlice`, `bcrBWT`, `bcrSAP`,
  `bcrReducedSAP`, `bcrSlice_length_le`, `bcr_base_zero_bwt`, `bcr_base_zero_sap`,
  `bcr_group_stabilizes`, `bcr_slice_groups_exact`, `bcr_complete_bwt`, `bcr_complete_sap`,
  `bcr_complete_reducedSap`).
- **`Papers/arxiv_2212_01156/Examples.lean`**: Concrete DNA (`A < C < G < T`) verifications of
  Section 2 (`CAAACCCTTTTG`), Figure 1 (`{TCGA, GGAA, TCCT, TTCT, GCCT}`), Table 1
  (`{TGA, CACAA, AGAGT, TAA, CGAGT, CCA, TA}`), and SAIS/BCR ground witnesses.

## Mapping to Source Paper (`main.tex`)

| Paper Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2212_01156.*`) | Summary |
| :--- | :--- | :--- |
| Section 2 (`312–314`) | `parikhVec`, `numRuns`, `sec2String_parikhVec`, `sec2String_numRuns` | Parikh vector, equal-letter runs, and `CAAACCCTTTTG` (`(3,4,1,4)`, `5` runs). |
| Section 2 (`318`) | `listLexLe`, `colexLt`, `colexLe`, `colexLeBool` | Lexicographic and colexicographic (`rlo`) string orders. |
| Section 2 (`320–321`, fn. 2) | `suffixArrayList`, `singleBWT`, `rotationBWT`, `singleBWT_eq_rotationBWT`, `singleBWT_perm` | Equivalence of suffix-array and rotation BWT definitions on `$`-terminated strings. |
| Section 2 (`323–326`) & Figure 1 (`256–305`) | `totalLen`, `concatBWT`, `noConcatBWT`, `mdolBWT`, `concatBWT_map_collapseDollar`, `concatBWT_eq_noConcatBWT_of_ne_bot` | Concatenated vs. non-concatenated collection BWTs agree everywhere except dollar subscripts and collapse to the same `mdolBWT`. |
| Section 3 (`335–352`) | `sapArray`, `sapIntervals`, `IsInterestingInterval`, `reducedSapArray`, `reducedSapIntervals_eq_flatMap` | SAP-array, SAP-intervals, interesting intervals, and reduced SAP-array `SAP_red`. |
| Section 3.1 (`388`) | `sapArray_comp_perm`, `reducedSapArray_comp_perm`, `sapIntervals_comp_perm_parikhVec`, `sapIntervalOf_comp_perm_eq_of_not_interesting` | Invariance of `SAP`, `SAP_red`, and interval Parikh vectors under input permutations; non-interesting intervals are fixed pointwise. |
| Section 1 (`227, 233`) & Section 4 (`516–517`) | `dolEBWT`, `colexBWT`, `colexBWT_sapIntervals_sorted`, `fig1_heuristics_suboptimal` | `colexBWT` sorts every SAP-interval into minimal internal runs, yet both `colexBWT` (`14`) and `dolEBWT` (`17`) are strictly suboptimal on Figure 1 (`11`). |
| Section 1 (`235`) & Section 3.1 (`391–392`) | `expandParikh`, `realizePerm`, `realizePerm_sapIntervalOf`, `realizePerm_mdolBWT` | Every valid duplicate-free per-interval character ordering is realized by a concrete input permutation `π : Equiv.Perm (Fin k)`. |
| Section 3.1 (`391–441`), Algorithm 1 (`algo:opt`) | `dp_numRuns_lower_bound`, `algoOpt`, `optBWT`, `optBWT_optimal`, `optBWT_realizable` | Exact optimality and permutation realizability of Algorithm 1's single-pass stack output over all input permutations. |
| Section 3 (`348–351`) | `optBWTFromReducedSap`, `optBWT_of_reducedSap_eq_optBWT` | Running Algorithm 1 on `reducedSapArray M` produces the exact same optimal BWT as on `sapArray M`. |
| Section 3.2 (`445–451`, SAIS) | `induceStep`, `sais_sap_propagation`, `sais_sap_interval_length`, `sais_sap_nontrivial_iff`, `sais_global_induce_bucket` | Inducing `c` from a shared-suffix SAP-interval `w` yields the exact sorted `(c :: w)`-interval of length `count ↑c`. |
| Section 3.3 (`453–461`, BCR) | `maxStringLen`, `bcrBWT`, `bcrSAP`, `bcrReducedSAP`, `bcrSlice_length_le`, `bcr_base_zero_bwt`, `bcr_group_stabilizes`, `bcr_slice_groups_exact`, `bcr_complete_bwt`, `bcr_complete_sap`, `bcr_complete_reducedSap` | Right-to-left BCR scans at most `k` positions per slice over `ℓ + 1` iterations, stabilizes every SAP-interval and its interestingness at `j = |w|`, and recovers `mdolBWT`, `sapArray`, and `reducedSapArray`. |
| Figure 1 (`256–305`) | `fig1Collection`, `fig1_mdolBWT_eq`, `fig1_sapArray_eq`, `fig1_dolEBWT_eq`, `fig1_colexBWT_eq`, `fig1_optBWT_eq`, `fig1_optBWT_realized` | Exact character-for-character verification of Figure 1 (`inputBWT` 17, `dolEBWT` 17, `colexBWT` 14, `optBWT` 11 runs). |
| Table 1 (`361–383, 405–406`) | `tab1Collection`, `tab1_mdolBWT_eq`, `tab1_sapArray_eq`, `tab1_reducedSapArray_eq`, `tab1_optBWT_eq`, `tab1_both_optimal_realized` | Exact verification of Table 1 (`inputBWT` 23 runs, `SAP`, `SAP_red`, and both `AACGT` and `AAGCT` optimal BWTs at 16 runs). |
