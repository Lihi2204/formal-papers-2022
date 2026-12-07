# Monochromatic Quotients, Products and Polynomial Sums in the Rationals (`arxiv-2212.09244`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Monochromatic quotients, products and polynomial sums in the rationals*
- **Author(s)**: Rongzhong Xiao
- **Copyright**: Copyright © 2024 Rongzhong Xiao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.09244 (`arXiv:2212.09244v1`); DOI: https://doi.org/10.1016/j.disc.2023.113795; Discrete Mathematics (Rank #107)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This folder contains a complete Lean 4 formalization of every compiled definition, lemma, proposition, claim, remark, question equivalence, and theorem in Rongzhong Xiao's *Monochromatic quotients, products and polynomial sums in the rationals* (`pattern.tex`, `arXiv:2212.09244`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axiomatizations.

All paper-specific results live strictly inside `namespace Papers.arxiv_2212_09244` and build on paper-independent `Mathlib`, `TauCeti`, and `PaperLib` infrastructure (large subsets of groups, set-polynomial Bergelson–Leibman recurrence, shift-space minimal subsystems, $\mathrm{IP}_r^*$ group-polynomial return, leading-term rational coloring, and rational power-sum Ramsey theorems).

## Formalization Notes

- **Nonzero coordinates in `IsRatRamseyFamily`**: While Section 1 of the paper defines a Ramsey family on $\mathbb{Q}$ over tuples in $\mathbb{Q}^i$, its multiplicative/quotient families (`x * y^n`, `x * y^(-n)`) and Abstract/Theorem 1.2 explicitly require $x, y \neq 0$ (preventing degenerate $0$ solutions or $0^{-n} = 0$ totalization artifacts). Accordingly, `IsRatRamseyFamily` in `Defs.lean` requires nonzero witness coordinates `x j ≠ 0` (matching the witnesses constructed in Proposition 3.1; `not_isRatRamseyFamily_shiftOne` rules out nonzero witnesses for $\{x, x + 1\}$, while `not_mono_floorParityColoring_const_one` and `Combinatorics.floorParityColoring_add_eval_one_ne` rule out $\{x, x + 1\}$ across all of $\mathbb{Q}$).
- **Open question**: Question 1.1 (, Hindman–Leader–Strauss Question 3 on whether $\{(x, y) \mapsto x, y, x \cdot y, x + y\}$ is Ramsey on $\mathbb{N}_{>0}$) is an open problem; we formalize the family `hindmanPairFamily` and prove its exact equivalence with `Combinatorics.HindmanPairSumProdConjecture` in `Papers.arxiv_2212_09244.isNatRamseyFamily_hindmanPairFamily_iff`.
- **Natural-number convention**: Where the paper writes $k, a, n \in \mathbb{N}$ (which under positive-integer conventions excludes $0$), all main theorems (`theorem_1_2`, `exists_mono_rat_inv_pow_and_pow_poly_sum`, `isRatRamseyFamily_pow_and_invPowArithProgRatFamily`) are proved for all `ℕ` (including `0`).

## Module Map

| Module | Contents |
| :--- | :--- |
| [`Papers/arxiv_2212_09244.lean`](Papers/arxiv_2212_09244/) | Root entry point re-exporting `Defs`, `PolynomialRecurrence`, and `MainTheorem` |
| [`Defs.lean`](Papers/arxiv_2212_09244/Defs.lean) | Section 1 (`IsNatRamseyFamily`, `IsRatRamseyFamily`, Question 1.1 equivalence) and Section 2.1 (Definition 2.1, Theorem 2.2, Proposition 2.3, Lemma 2.4) |
| [`PolynomialRecurrence.lean`](Papers/arxiv_2212_09244/PolynomialRecurrence.lean) | Paper-specific bridges for Sections 2.2–2.3 (faithful-action Theorem 2.5, Claim 1 orbit closure, Proposition 2.7 pointwise return, and the `Finset (Polynomial ℚ)` $\mathrm{IP}_r^*$ bridge for Proposition 2.9 on canonical `Set.IsIPrStar`) |
| [`MainTheorem.lean`](Papers/arxiv_2212_09244/MainTheorem.lean) | Theorem 1.2, Abstract corollary, Proposition 3.1, and joint non-vacuity / sharpness witnesses |

## Key Formalized Results

| Source Item (`pattern.tex`) | Lean Declaration(s) | Module / Location |
| :--- | :--- | :--- |
| Abstract (line 93) | `Papers.arxiv_2212_09244.exists_mono_rat_inv_pow_and_pow_poly_sum` | `MainTheorem.lean` |
| Ramsey families (line 98) | `Papers.arxiv_2212_09244.{IsNatRamseyFamily, IsRatRamseyFamily, not_isNatRamseyFamily_shiftThreeFamily, not_isRatRamseyFamily_shiftOne}` | `Defs.lean` |
| Question 1.1 (, lines 103–105) | `Papers.arxiv_2212_09244.{hindmanPairFamily, isNatRamseyFamily_hindmanPairFamily_iff}` | `Defs.lean` |
| Theorem 1.2 (, lines 107–113, Section 3) | `Papers.arxiv_2212_09244.{exists_mono_infinite_inv_pow_poly_sum, exists_mono_infinite_pow_poly_sum, theorem_1_2}` | `MainTheorem.lean` |
| Definition 2.1 `(a)–(e)` (lines 120–129) | `Papers.arxiv_2212_09244.{isThickSet_iff_forall_nonempty_finset_mul_singleton, isSyndeticSet_iff_exists_nonempty_finset_mul_eq_univ, isPiecewiseSyndeticSet_iff_exists_nonempty_finset_mul_isThickSet, isMulIPrSet_iff_exists_finProd_subset, isMulIPrStar_iff_forall_inter_nonempty}` (using canonical `Set.{IsMulIPrSet, IsIPrSet, IsMulIPrStar, IsIPrStar}`) | `Defs.lean` (`PaperLib.Combinatorics.IPSet.Multiplicative`) |
| Theorem 2.2 (, lines 131–133) | `Papers.arxiv_2212_09244.{isPiecewiseSyndeticSet_or_of_union, exists_isPiecewiseSyndeticSet_inter_fiber}` | `Defs.lean` |
| Proposition 2.3 (, lines 134–139) | `Papers.arxiv_2212_09244.{isThickSet_sdiff_finset, isAddPiecewiseSyndeticSet_ne_zero_rat}` | `Defs.lean` |
| Lemma 2.4 (, lines 140–149) | `Papers.arxiv_2212_09244.{IsMultiplicativelyThickRat, IsMultiplicativelyThickRat.exists_isIPrSet, exists_multiplicative_thick_localization_rat}` | `Defs.lean` |
| Section 2.2 set-polynomials (lines 150–157) | `Combinatorics.{setMonomialMap, IsSetPolynomialOfDegLe, IsSetPolynomial, setPolynomialDegree}` | `PaperLib/Combinatorics/Ramsey/SetPolynomial.lean` |
| Theorem 2.5 (, lines 160–162) | `Dynamics.exists_setPolynomial_dist_lt`; `Papers.arxiv_2212_09244.exists_setPolynomial_faithful_dist_lt` | `SetPolynomial.lean`, `PolynomialRecurrence.lean` |
| Remark 2.6 (lines 163–165) | `Dynamics.{exists_mem_open_setPolynomial_dist_lt, dense_setPolynomial_dist_lt_of_infinite, dense_setPolynomial_dist_lt_of_isometry}` | `PaperLib/Combinatorics/Ramsey/SetPolynomial.lean` |
| Claim 1 (, lines 175–177) | `Set.IsPiecewiseSyndeticSet.exists_minimal_hull_ne_false`; `Papers.arxiv_2212_09244.{exists_minimal_orbitClosure_ne_false, exists_addMinimal_orbitClosure_ne_false}` | `PiecewiseSyndeticReturn.lean`, `PolynomialRecurrence.lean` |
| Proposition 2.7 (, lines 168–170) | `Combinatorics.exists_isPiecewiseSyndeticSet_inter_setPolynomial`; `Papers.arxiv_2212_09244.{exists_isPiecewiseSyndeticSet_inter_setOf_mul_setPolynomial, exists_isAddPiecewiseSyndeticSet_inter_setOf_add_addSetPolynomial}` | `PiecewiseSyndeticReturn.lean`, `PolynomialRecurrence.lean` |
| Definition 2.8 (lines 186–188) | `GroupPolynomial.{mulDiff, mulDiffList, IsMulGroupPolynomialOfDegLe, isMulGroupPolynomialOfDegLe_iff_toAdditive, isGroupPolynomialOfDegLe_polynomial_eval}` | `PaperLib/Combinatorics/Ramsey/PiecewiseSyndeticReturn.lean` |
| Proposition 2.9 (, lines 189–191) | `Combinatorics.{isMulIPrStar_piecewiseSyndetic_mulGroupPolynomial, isIPrStar_addPiecewiseSyndetic_groupPolynomial, isIPrStar_addPiecewiseSyndetic_polynomial_eval}`; `Papers.arxiv_2212_09244.isIPrStar_addPiecewiseSyndetic_finset_polynomial_eval_rat` | `PiecewiseSyndeticReturn.lean`, `PolynomialRecurrence.lean` |
| Proposition 3.1 (lines 233–235) | `Papers.arxiv_2212_09244.{powArithProgRatFamily, invPowArithProgRatFamily, isRatRamseyFamily_pow_and_invPowArithProgRatFamily}` | `MainTheorem.lean` |

## Verification

- `lake build`
- `lake exe runLinter --no-build`
- `lake env .lake/build/bin/module-system 'Papers.arxiv_2212_09244'`
