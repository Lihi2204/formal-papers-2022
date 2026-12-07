# A full characterization of Bertrand numeration systems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *A full characterization of Bertrand numeration systems* (`arXiv:2202.04938v1`, 2022) by Émilie Charlier, Célia Cisternino, and Manon Stipulanti.

## Scope

All definitions, intermediate lemmas, propositions, theorems, corollaries, and concrete examples in `paper.tex` are formalized inside `namespace Papers.arxiv_2202_04938` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

## Source & Attribution

- **Title**: *A full characterization of Bertrand numeration systems*
- **Author(s)**: Émilie Charlier, Célia Cisternino, Manon Stipulanti
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2202.04938 (`arXiv:2202.04938v1`); arXiv math.CO (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

- `Papers/arxiv_2202_04938.lean` — Umbrella module re-exporting all 13 modules below (`Papers.arxiv_2202_04938`).
- [`BetaExpansion.lean`](Papers/arxiv_2202_04938/BetaExpansion.lean) — Finite/infinite lexicographic orders, left shift, periodicity, Bertrand's strict shift-maximality lemma (`lem_bertrand`), greedy $\beta$-expansions $d_\beta(x)$, Parry and simple Parry numbers, and quasi-greedy expansions $d_\beta^*(1) = \lim_{x \to 1^-} d_\beta(x)$.
- [`PositionalSystem.lean`](Papers/arxiv_2202_04938/PositionalSystem.lean) — Positional numeration systems `IsPositionalNumeration`, digit alphabets `alphabetSet`, greedy $U$-representations `greedyRep`, numeration languages `numerationLanguage`, the Bertrand criterion `IsBertrandNumeration`, Example 1 (`exampleU1`, `exampleU2`), and `lem_repU_equal_suff`, `lem_fac_bertrand`, `lem_convergence_bertrand`.
- [`DiscreteRenewal.lean`](Papers/arxiv_2202_04938/DiscreteRenewal.lean) — Discrete renewal theorem (`renewal_theorem`) derived from `TauCeti.Probability.Renewal.Lattice`, together with asymptotic growth $U(i)/\beta^i$ and consecutive ratio convergence $U(i+1)/U(i) \to \beta$ (`tendsto_bertrand_quotient_pow_and_ratio`).
- [`ParryCharacterization.lean`](Papers/arxiv_2202_04938/ParryCharacterization.lean) — Order bridges, injectivity of $d_\beta(1)$ and $d_\beta^*(1)$, Parry's characterization (`parry_existsUnique_beta`, `exists_beta_betaExpansion_one_eq_iff`), and construction of $\beta > 1$ from Bertrand sequences (`existsUnique_beta_of_bertrand_seq`).
- [`LinearRecurrence.lean`](Papers/arxiv_2202_04938/LinearRecurrence.lean) — Polynomial-form linear recurrences via Mathlib `LinearRecurrence`, Bertrand recurrences, and characteristic polynomials (`pro_bertrandParry_canonical`, `pro_bertrandParry_nonCanonical`, `cor_simpleParryPolynomial`).
- [`MainCharacterization.lean`](Papers/arxiv_2202_04938/MainCharacterization.lean) — Canonical and non-canonical $\beta$-shift sets $S_\beta$ and $S_\beta'$, construction `bertrandSeqOfWord`, the full corrected characterization (`thm_new_bertrand_iff`, `thm_new_bertrand_canonical`, `thm_new_bertrand_nonCanonical`, `thm_new_bertrand`), and end-to-end linear recurrence bridges.
- [`CounterExamples.lean`](Papers/arxiv_2202_04938/CounterExamples.lean) — Example 2 and minimal DFAs (Figures 1–2) for base $3$ and $\varphi = (1+\sqrt{5})/2$, disproofs of the original Bertrand–Mathis recurrence for $S_3'$ and $S_\varphi'$, and joint non-vacuity witnesses.
- [`HollanderConvergence.lean`](Papers/arxiv_2202_04938/HollanderConvergence.lean) — Prefix-topology convergence `WordSeqTendsto`, Hollander words $w_k$, and Hollander's theorem (`pro_convergence_real_bases`).
- [`LexMaxExamples.lean`](Papers/arxiv_2202_04938/LexMaxExamples.lean) — Example 3 (integer base $b \ge 2$, Zeckendorf, $\varphi^2$) and Example 4 (non-convergent system `nonConvSeq` with dominant root $\varphi$).
- [`LexMaxCharacterization.lean`](Papers/arxiv_2202_04938/LexMaxCharacterization.lean) — Refinement of Hollander's theorem (`pro_convergence_wj_not_possible`), lexicographically greatest words characterization (`thm_convergence_bertrand`), and case-by-case correspondence (`thm_convergence_bertrand_case_correspondence`).
- [`NonCanonicalShift.lean`](Papers/arxiv_2202_04938/NonCanonicalShift.lean) — Bundled `SymbolicDynamics.FullShift.Subshift` carriers `canonicalBetaShift`, `canonicalBetaShiftEmbedded`, and `nonCanonicalBetaShift`, prefix-language bridges, equality/strict inclusion characterization via `IsSimpleParry`, and `isParry_iff_isBetaNumber`.
- [`NonCanonicalShiftSofic.lean`](Papers/arxiv_2202_04938/NonCanonicalShiftSofic.lean) — Sofic subshift equivalence with regular prefix language, Lothaire DFA and simple Parry DFA, soficity characterization (`prop_nonCanonicalBetaShift_isSofic_iff`, `canonicalBetaShift_isSofic_iff`), and Figure 1–2 DFA subshift bridges (Example 5).
- [`NonCanonicalShiftProperties.lean`](Papers/arxiv_2202_04938/NonCanonicalShiftProperties.lean) — Coded subshifts `IsCodedSubshift`, minimal forbidden factors $110^*1$ and failure of finite-type and codedness for $S_\varphi'$ (Example 6), topological entropy $\log \beta$ (`pro_nonCanonicalBetaShift_entropy`, `pro_nonCanonicalBetaShift_coverEntropy`, `pro_canonicalBetaShift_coverEntropy`), and the simple Parry word-count relation $U'(i+n) = U(i+n) + U'(i)$ (`simpleParry_bertrandSeq_add_eq`).

## Paper-to-Lean Correspondence

| Paper Item (`paper.tex`) | Primary Lean Declaration(s) |
|:--- |:--- |
| Section 1–2 Definitions, Equation (1) | `IsBetaRepresentation`, `betaExpansion`, `quasiGreedyBetaExpansion`, `IsPositionalNumeration`, `greedyRep`, `numerationLanguage`, `IsBertrandNumeration`, `wordLexLt`, `wordLexLe` |
| Section 3, Example 1 | `exampleU1`, `not_isBertrandNumeration_exampleU1`, `exampleU2`, `not_isBertrandNumeration_exampleU2` |
| Section 3, Example 2 & Figures 1–2 | `canonicalBase3DFA`, `nonCanonicalBase3DFA`, `canonicalPhiDFA`, `nonCanonicalPhiDFA`, `not_satisfiesBertrandRecurrence_quasiGreedy_nonCanonicalBase3`, `not_satisfiesBertrandRecurrence_quasiGreedy_nonCanonicalPhiSeq` |
| Section 3, Lemma 1 | `lem_repU_equal_suff` |
| Section 3, Lemma 2 | `lem_fac_bertrand` |
| Section 3, Lemma 3 | `lem_convergence_bertrand` |
| Section 3, Lemma 4 | `lem_bertrand` |
| Section 3, Theorem 1 | `renewal_theorem`, `renewal_limit_of_nonneg` |
| Section 3, Theorem 2 (Equations (3)–(4)) | `thm_new_bertrand_iff`, `thm_new_bertrand_canonical`, `thm_new_bertrand_nonCanonical`, `thm_new_bertrand` |
| Section 4, Proposition 1 | `pro_bertrandParry_canonical`, `pro_bertrandParry_nonCanonical`, `pro_bertrandParry_canonical_of_numerationLanguage`, `pro_bertrandParry_nonCanonical_of_numerationLanguage` |
| Section 4, Corollary 1 | `cor_simpleParryPolynomial`, `cor_simpleParryPolynomial_of_numerationLanguage` |
| Section 5, Proposition 2 | `pro_convergence_real_bases_not_simple`, `pro_convergence_real_bases_simple`, `pro_convergence_real_bases` |
| Section 5, Example 3 | `greedyRep_intBaseSeq_sub_one`, `greedyRep_zeckendorfSeq_sub_one`, `greedyRep_goldenSqSeq_sub_one` |
| Section 5, Example 4 | `nonConvSeq`, `tendsto_ratio_nonConvSeq`, `greedyRep_nonConvSeq_sub_one_mod_zero_one`, `greedyRep_nonConvSeq_sub_one_mod_two_three`, `not_exists_wordSeqTendsto_nonConvSeq` |
| Section 5, Proposition 3 | `pro_convergence_wj_not_possible` |
| Section 5, Theorem 3 | `thm_convergence_bertrand`, `thm_convergence_bertrand_case_correspondence` |
| Section 6, Proposition 4 | `prop_nonCanonicalBetaShift_isSofic_iff`, `prop_nonCanonicalBetaShift_isRegular_iff`, `canonicalBetaShift_isSofic_iff` |
| Section 6, Example 5 | `accepts_canonicalBase3DFA_prefixLanguage`, `accepts_nonCanonicalBase3DFA_prefixLanguage`, `accepts_canonicalPhiDFA_prefixLanguage`, `accepts_nonCanonicalPhiDFA_prefixLanguage`, `canonicalBetaShift_three_isSofic`, `nonCanonicalBetaShift_three_isSofic`, `canonicalBetaShift_goldenRatio_isSofic`, `nonCanonicalBetaShift_goldenRatio_isSofic` |
| Section 6, Example 6 ($S_\varphi'$) | `oneOneZerosOne_notMem_prefixLanguage`, `proper_infix_oneOneZerosOne_mem_prefixLanguage`, `not_nonCanonicalPhi_isOfFiniteType`, `not_exists_finset_forbiddenFactors_nonCanonicalPhi`, `not_nonCanonicalPhi_isCodedSubshift` |
| Section 6, Proposition 5 | `pro_nonCanonicalBetaShift_entropy`, `pro_nonCanonicalBetaShift_coverEntropy`, `pro_canonicalBetaShift_coverEntropy` |
| Section 6, Proposition 6 (`U'(i+n) = U(i+n) + U'(i)`) | `simpleParry_bertrandSeq_add_eq` |
