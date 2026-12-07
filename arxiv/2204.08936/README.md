# Formalization of *On Permutations Avoiding Partially Ordered Patterns Defined by Bipartite Graphs* (`arXiv:2204.08936`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 (`v4.36.0`) formalization of Sergey Kitaev and Artem
Pyatkin, *On Permutations Avoiding Partially Ordered Patterns Defined by Bipartite Graphs*, built on
the canonical `PosetPattern` and `PosetDeletion` carriers in `PaperLib`.

## Formalization Notes

The notes below record boundary-condition discrepancies observed between the compiled source
`main.tex` (`arXiv:2204.08936v1`, submitted 2022-04-19; published in *The Electronic Journal of
Combinatorics*, 2023, DOI `https://doi.org/10.37236/11199`) and the verified Lean 4 formalization
in `Papers/arxiv_2204_08936/`. All counterexamples and amended statements compile under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Theorem 1.2: reduced generating-function summation bounds at `k = 2, 3`

- **Compiled location**: `main.tex`, Section 1, Theorem 1.2 (lines 194–201).
- **Note**: Theorem 1.2 asserts for all `k ≥ 2` both the recurrence
  `a(n) = 2(k - 2) a(n - 1) - (k - 2)(k - 3) a(n - 2)` (`n ≥ k`, `a(n) = n!` for `n < k`) and the
  reduced ordinary generating function
  `(A(x) - B(x) + C(x)) / (1 - 2(k - 2)x + (k - 2)(k - 3)x^2)` with
  `A(x) = ∑_{i=0}^{k-3} i! x^i`, `B(x) = 2(k - 2) ∑_{i=0}^{k-4} i! x^{i+1}`, and
  `C(x) = (k - 2)(k - 3) ∑_{i=0}^{k-5} i! x^{i+2}`. While the recurrence holds for every `k ≥ 2`,
  the cancellation reducing the unreduced upper limits (`k - 1`, `k - 2`, `k - 3`) to
  (`k - 3`, `k - 4`, `k - 5`) requires `k ≥ 4`:
  - At `k = 2`, the reduced numerator sums are empty (`0`), whereas the true generating function
    of `extremeCompleteBipartite 2 le_rfl` is `1 + x`.
  - At `k = 3`, the reduced formula evaluates to `(1 - 2x)⁻¹` (coefficient `2` at `x¹`), whereas
    the true generating function of `extremeCompleteBipartite 3 _` is `(1 - x)(1 - 2x)⁻¹`
    (coefficient `1` at `x¹`).
- **Lean counterexamples**:
  - `Papers.arxiv_2204_08936.avoidOgf_extremeCompleteBipartite_two_ne_paper_reduced`
    (`Papers/arxiv_2204_08936/CompleteBipartiteExtreme.lean`)
  - `Papers.arxiv_2204_08936.coeff_one_avoidOgf_extremeCompleteBipartite_three_ne_paper_reduced`
    (`Papers/arxiv_2204_08936/CompleteBipartiteExtreme.lean`)
- **Verified repairs**:
  - `Papers.arxiv_2204_08936.avoidOgf_extremeCompleteBipartite_unreduced` (valid for all `k ≥ 2`),
    together with the explicit small-length formulas `avoidOgf_extremeCompleteBipartite_two` and
    `avoidOgf_extremeCompleteBipartite_three`.
  - `Papers.arxiv_2204_08936.avoidOgf_extremeCompleteBipartite` (the reduced formula, valid for
    all `k ≥ 4`).

### 2. Theorems 3.2 and 3.7: `n = 2` boundary for the three-term recurrence

- **Compiled location**: `main.tex`, Section 3, Theorem 3.2 (lines 439–460, pattern **3124**) and
  Theorem 3.7 (lines 1020–1036, pattern **1423**).
- **Note**: Both theorems state `a(0) = a(1) = 1` and, for `n ≥ 2`,
  `a(n) = 4 a(n - 1) - 3 a(n - 2) + a(n - 3)`. Under the standard generating-function and
  integer-indexed sequence convention `a(k) = 0` for `k < 0`, evaluating the right-hand side at
  `n = 2` gives `4 a(1) - 3 a(0) + a(-1) = 4 - 3 + 0 = 1`, whereas the true avoidance count is
  `a(2) = 2`. (In contrast, Theorem 3.8 states `n ≥ 4` alongside `a(n) = n!` for `n ≤ 3`.)
- **Lean counterexamples**:
  - `Papers.arxiv_2204_08936.avoidCount_nWord3124_erratum_two`
    (`Papers/arxiv_2204_08936/NPatternClassTwo3124.lean`)
  - `Papers.arxiv_2204_08936.avoidCount_nWord1423_erratum_two`
    (`Papers/arxiv_2204_08936/NPatternClassTwo1423.lean`)
- **Verified repairs**:
  - `Papers.arxiv_2204_08936.avoidCount_nWord3124_rec` (`hn : 3 ≤ n`) and
    `Papers.arxiv_2204_08936.avoidCount_nWord1423_rec` (`hn : 3 ≤ n`), together with `a(0) = 1`,
    `a(1) = 1`, `a(2) = 2`, yield the stated binomial closed forms (`n ≥ 1`) and rational
    ordinary generating functions `(1 - 3x + x^2) / (1 - 4x + 3x^2 - x^3)` identically.

## Source & Attribution

- **Title**: *On Permutations Avoiding Partially Ordered Patterns Defined by Bipartite Graphs*
- **Author(s)**: Sergey Kitaev, Artem Pyatkin
- **Copyright**: Copyright © 2022–2023 Sergey Kitaev, Artem Pyatkin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.08936 (`arXiv:2204.08936v1`, submitted 2022-04-19); published in *The Electronic Journal of Combinatorics* (2023-02-10), DOI: https://doi.org/10.37236/11199
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: All compiled mathematical definitions, constructions, lemmas, propositions,
  theorems, and corollaries from Sections 1–4 of `main.tex` are
  formalized faithfully (Section 5 consists strictly of open questions and future directions). Two
  small-parameter index boundary discrepancies in Theorems 1.2, 3.2, and 3.7 are accompanied by
  compiling counterexamples and adjusted formulations in `## Formalization Notes`.

## Shared Carriers & Module Layout

### `PaperLib` Foundations
- `PaperLib.Combinatorics.PermutationPattern.PosetPattern`: finite poset patterns (`PosetPattern`),
  complete bipartite POPs (`completeBipartite`), complement/dual symmetries, comparability and Hasse
  graphs (`IsBipartite`), containment/avoidance, `avoidCount`, `IsWilfEquivalent`, `avoidOgf`, and
  `avoidEgf`.
- `PaperLib.Combinatorics.PermutationPattern.PosetDeletion`: single-position (`deletePos`),
  single-value (`deleteVal`), multi-value (`eraseValues`), and block-standardization
  (`blockStandardize`) embeddings, bijections, and inclusion–exclusion lemmas.

### `Papers/arxiv_2204_08936/` Modules
- **Root export**: `Papers/arxiv_2204_08936.lean`
- **Sections 1–2 (Complete bipartite POPs and length-5 exceptional patterns)**:
  - `BipartiteIntro.lean`: intro example (`introExamplePop` in `41253`, equivalence with
    `312`/`321`/`231`), Theorem 1.3, and `p`-equivalence criteria.
  - `CompleteBipartiteInterval.lean`: Theorem 2.2, Theorem 2.1, and Theorem 1.1.
  - `CompleteBipartiteExtreme.lean`: Theorem 1.2, two-term rational OGF solvers, and
    `k = 2, 3` reduced-formula counterexamples.
  - `CompleteBipartiteGapOne.lean`: Theorem 2.3, length-4 and generic length-5 `|A| = 2`
    classifications (OEIS A006012, A094433), and complement symmetry of `{1,4}/{2,5}`.
  - `ExceptionalPopDefs.lean`, `ExceptionalPopSubcounts.lean`, `ExceptionalPopRecurrences.lean`,
    `ExceptionalPopTheorem.lean`: Theorem 2.4 enumerating the exceptional length-5
    complete bipartite POPs `({1, 4}, {2, 3, 5})` and `({2, 5}, {1, 3, 4})` (`1, 1, 2, 6, 24, 108,
    504, 2364, 11052, 51456`).
- **Section 3 (Wilf-equivalence classification of N-patterns)**:
  - `NPatternDefs.lean`: N-word encoding, comparability/Hasse `4`-path characterization of
    `IsNPattern`, dihedral symmetry orbits, and Table 1 class assignment (`14 + 8 + 2 = 24`).
  - `NPatternSolvers.lean`: closed-form and rational OGF solvers for all three Wilf-equivalence
    classes (including Pascal-telescoping for `∑ C(n + 2i - 1, 3i)`).
  - `NPatternContainment.lean`: four-index containment equivalences and shared deletion/partition
    bijection lemmas.
  - `NPatternClassOne2134.lean`, `NPatternClassOne2143.lean`, `NPatternClassOne1234.lean`,
    `NPatternClassOne1324.lean`, `NPatternClassOne1432.lean`: Theorems 3.1, 3.3, 3.4, 3.5, and 3.6
    for Wilf-class 1 (OEIS A111277).
  - `NPatternClassTwo3124.lean`, `NPatternClassTwo1423.lean`: Theorems 3.2 and 3.7 (including
    direct proof of `3124` and `n = 2` boundary counterexamples) for Wilf-class 2 (OEIS A052544).
  - `NPatternClassThree3142.lean`: Theorem 3.8 for Wilf-class 3 (`3142` and `2413`).
  - `NPatternClassification.lean`: unified Table 1 iff classification over all `24` N-patterns,
    `n = 5` separation (`59 ≠ 60 ≠ 61`), and `n = 7` generic-vs-exceptional separation (`2376 ≠
    2364`).
- **Section 4 (Disjoint-chains POPs)**:
  - `DisjointChainsDefs.lean`: `chainOfPerm`, `disjointUnion`, `dcPattern`, `occurrenceCount`,
    quasi-avoidance (`QuasiAvoidsPosetPattern`, `quasiAvoidCount`, `quasiAvoidEgf`), and
    Proposition 4.1 (`A★(X) = (X - 1)A(X) + 1`).
  - `DisjointChains.lean`: `K_2 ∪ K_1` classification (`a₁(n) = n`, `a₂(n) = F_{n+1}`), Theorem 4.2,
    Corollary 4.3 (e.g.f. `(1 - (1 + (X - 1)e^X)^m)(1 - X)⁻¹`), and Theorem 4.4.

## Source-to-Lean Result Index

| Source Result (`main.tex`) | Primary Lean Declaration(s) |
|:--- |:--- |
| Sec. 1 intro example (`41253`, `312`/`321`/`231`) | `occurrenceCount_introExamplePop_perm41253`, `avoidsPosetPattern_introExamplePop_iff_three_patterns` |
| Theorem 1.1 | `avoidCount_completeBipartite_singleton`, `avoidOgf_completeBipartite_singleton` |
| Theorem 1.2 | `avoidCount_extremeCompleteBipartite`, `avoidOgf_extremeCompleteBipartite_unreduced`, `avoidOgf_extremeCompleteBipartite` |
| Theorem 1.3 | `avoidCount_eq_complement_eq_dual`, `isWilfEquivalent_trivial_symmetries` |
| Theorem 2.1 | `avoidCount_completeBipartite_pair_adj` |
| Theorem 2.2 | `avoidCount_completeBipartite_interval`, `avoidCount_completeBipartite_triple` |
| Theorem 2.3 | `avoidCount_completeBipartite_pair_gap_one`, `avoidOgf_completeBipartite_pair_gap_one` |
| Length-4/5 corollaries (lines 273–275) | `isWilfEquivalent_completeBipartite_four_card_two`, `isWilfEquivalent_completeBipartite_five_card_two_generic`, `not_isWilfEquivalent_completeBipartite_five_generic_exceptional` |
| Theorem 2.4 | `avoidCount_exceptionalPop14`, `avoidCount_exceptionalPop25`, `avoidCount_exceptionalPop14_init` |
| Table 1 & Sec. 3 classification | `isNPattern_iff_hasseGraph_fourPath`, `isWilfEquivalent_nPattern_iff`, `exists_unique_wilfClass_rep_of_isNPattern` |
| Theorem 3.1 (**2134**) | `avoidCount_nWord2134_rec`, `avoidCount_nWord2134`, `avoidOgf_nWord2134` |
| Theorem 3.2 (**3124**) | `avoidCount_nWord3124_rec`, `avoidCount_nWord3124`, `avoidOgf_nWord3124`, `avoidCount_nWord3124_erratum_two` |
| Theorem 3.3 (**2143**) | `avoidCount_nWord2143_rec`, `isWilfEquivalent_nWord2143_nWord2134` |
| Theorem 3.4 (**1234**) | `avoidCount_nWord1234_rec`, `isWilfEquivalent_nWord1234_nWord2134` |
| Theorem 3.5 (**1324**) | `avoidCount_nWord1324_rec`, `isWilfEquivalent_nWord1324_nWord2134` |
| Theorem 3.6 (**1432**) | `avoidCount_nWord1432_rec`, `isWilfEquivalent_nWord1432_nWord2134` |
| Theorem 3.7 (**1423**) | `avoidCount_nWord1423_rec`, `isWilfEquivalent_nWord1423_nWord3124`, `avoidCount_nWord1423_erratum_two` |
| Theorem 3.8 (**3142**) | `avoidCount_nWord3142_rec`, `avoidOgf_nWord3142`, `isWilfEquivalent_of_mem_nWordOrbit_nWord3142` |
| Sec. 4 `K_2 ∪ K_1` classification | `avoidCount_k2k1First_of_pos`, `avoidCount_k2k1Second`, `not_isWilfEquivalent_k2k1First_k2k1Second` |
| Proposition 4.1 | `quasiAvoidEgf_eq` |
| Theorem 4.2 | `avoidCount_chainOfPerm_disjointUnion`, `avoidEgf_chainOfPerm_disjointUnion` |
| Corollary 4.3 | `avoidEgf_dcPattern_of_isBipartite_of_size_eq`, `isWilfEquivalent_dcPattern_of_isBipartite_of_size_eq` |
| Theorem 4.4 | `avoidEgf_dcPattern`, `avoidEgf_dcPattern_eq_sum_mul_prod_quasiAvoidEgf` |
