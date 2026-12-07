# A Proof of Frankl's Conjecture on Cross-Union Families (`arxiv-2202.10365`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms of Stijn Cambie, Jaehoon Kim, Hong Liu, and Tuan Tran, *"A proof of Frankl's conjecture on cross-union families"* (`arXiv:2202.10365v2`, `CT.tex`).

## Source & Attribution

- **Title**: *A proof of Frankl's conjecture on cross-union families*
- **Author(s)**: Stijn Cambie, Jaehoon Kim, Hong Liu, Tuan Tran
- **Copyright**: Copyright © 2022 Stijn Cambie, Jaehoon Kim, Hong Liu, Tuan Tran (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.10365v2 (`arXiv:2202.10365v2`, updated 2023-04-24; v1 submitted 2022-02-21)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

Open conjectures and questions discussed in the paper are formalized as canonical `Prop` predicates rather than axioms:

- `Finset.ErdosMatchingConjecture` / `Finset.ErdosMatchingConjectureAt` (`PaperLib.Combinatorics.SetFamily.ErdosMatching`)
- `Finset.CrossErdosMatchingMinConjecture` (`PaperLib.Combinatorics.SetFamily.CrossUnion`)
- `Papers.arxiv_2202_10365.CrossUnionSmallSQuestion` (`Papers.arxiv_2202_10365.Concluding`)
- `Finset.FranklCrossUnionConjecture` (`PaperLib.Combinatorics.SetFamily.CrossUnion`) is **unconditionally proved** under standard Lean axioms by `Papers.arxiv_2202_10365.franklCrossUnionConjecture`.

## Architecture

### Paper Modules (`Papers/arxiv_2202_10365/`)

- [`Papers/arxiv_2202_10365.lean`](Papers/arxiv_2202_10365/): umbrella module exporting all three paper modules.
- [`SliceInequalities.lean`](Papers/arxiv_2202_10365/SliceInequalities.lean): Section 2.2 real-variable derivatives for `Ring.choose`, binomial margin bounds (Lemma 2.9), and different-slices monotonicity with equality characterization (Lemma 2.10).
- [`CrossUnionExtremal.lean`](Papers/arxiv_2202_10365/CrossUnionExtremal.lean): Section 1 remarks, quantitative small-`s` lower-bound family (Example 1.4), Section 2 shadow-level characterization, Section 3 shifted nested reduction (Claim 3.1), lower bound on `𝒢 0` (Claim 3.2), nested upper bound and equality characterization, equal-families rigidity (Claim 3.4), the main theorem (Theorem 1.5), and the unconditional proof of Frankl's conjecture (Conjecture 1.3).
- [`Concluding.lean`](Papers/arxiv_2202_10365/Concluding.lean): Section 4 small-`s` cross-union question, product and sum asymptotic bounds for `U(s + 1, k * (s + 1) - 1)` (Propositions 4.2–4.3) with extremal witnesses and strict clique separation, and Cross Erdős Matching Conjecture (Conjecture 4.4) equivalences and reductions.

### Shared Library Dependencies (`PaperLib/`)

- `PaperLib.Combinatorics.SetFamily.CrossUnion`: `Finset.IsCrossUnion`, `Finset.IsUnionBounded`, `Finset.IsRWiseUnion`, `Finset.avoidStarFamily`, `Finset.FranklCrossUnionConjecture`, `Finset.CrossErdosMatchingMinConjecture`, shifting preservation (`Finset.exists_tuple_isLeftCompressed_of_isCrossUnion`, Lemma 2.2), and the probabilistic Katona circle bound + uniqueness equality (`Finset.sum_card_div_choose_le_of_isCrossUnion`, `Finset.card_partition_filter_notMem_eq_one_of_sum_eq`, `Finset.eq_of_sum_card_div_choose_eq_of_isCrossUnion`, Lemma 2.3 and Claims 2.4–2.7).
- `PaperLib.Combinatorics.SetFamily.RWiseUnion`: `r`-wise union upper bound and extremal star-avoiding uniqueness (`Finset.card_le_choose_sub_one_of_isRWiseUnion`, `Finset.exists_avoidStarFamily_of_sized_isRWiseUnion_card_eq`, Theorem 2.1).
- `PaperLib.Combinatorics.SetFamily.LovaszShadow`: Lovász real-binomial shadow theorem (`Finset.choose_sub_le_card_shadow_iterate`, Theorem 2.8).
- `PaperLib.Combinatorics.SetFamily.ErdosKoRado`: standalone Erdős–Ko–Rado theorem (Theorem 1.1).
- `PaperLib.Combinatorics.SetFamily.HiltonMilner`: Hilton's cross-intersecting sum theorem (`Finset.card_add_card_le_of_sized_crossIntersecting_fin`, `Finset.exists_sized_crossIntersecting_card_add_card_eq`) and cross-intersecting minimum bound (`Finset.min_card_le_choose_pred_of_sized_crossIntersecting`, whose self-specialization recovers the Erdős–Ko–Rado upper bound).
- `PaperLib.Combinatorics.SetFamily.ErdosMatching`: `Finset.setMatchingNum`, `Finset.ErdosMatchingConjecture`, `Finset.erdosMatchingExtremal`.

## Source Correspondence (`CT.tex`)

All paper-specific declarations below are in `namespace Papers.arxiv_2202_10365`.

| `CT.tex` item (location) | Formalized declaration(s) | Module |
|:--- |:--- |:--- |
| Theorem 1.1: Erdős–Ko–Rado (`CT.tex:170-173`) | `Finset.min_card_le_choose_pred_of_sized_crossIntersecting` (self-specialization; standalone theorem in `PaperLib.Combinatorics.SetFamily.ErdosKoRado`) | `PaperLib.Combinatorics.SetFamily.HiltonMilner`, `PaperLib.Combinatorics.SetFamily.ErdosKoRado` |
| Asymmetric `s = 1` cross-intersecting example (`CT.tex:180`) | `Finset.card_add_card_le_of_sized_crossIntersecting`, `Finset.exists_sized_crossIntersecting_card_add_card_eq` | `PaperLib.Combinatorics.SetFamily.HiltonMilner` |
| Cross-union definition (`CT.tex:184-186`) | `Finset.IsCrossUnion`, `Finset.isCrossUnion_bool_iff_crossIntersecting_compls` | `PaperLib.Combinatorics.SetFamily.CrossUnion` |
| Conjecture 1.3: Frankl's Conjecture (`CT.tex:194-200`) | `Finset.FranklCrossUnionConjecture`, `franklCrossUnionConjecture_uniform_s₀`, `franklCrossUnionConjecture` | `CrossUnion`, `CrossUnionExtremal` |
| Remarks `n > (s+1)k` & dropping smallest family (`CT.tex:201-208`) | `isCrossUnion_const_powersetCard_of_mul_lt`, `exists_subtuple_isCrossUnion_mean_le`, `exists_inj_isCrossUnion_mean_le` | `CrossUnionExtremal` |
| Example 1.4: quantitative small-`s` example (`CT.tex:214-228`) | `exampFamily`, `exampFamily_props`, `exampFamily_sum_gt` | `CrossUnionExtremal` |
| Theorem 1.5: Main Theorem (`CT.tex:233-240`) | `sum_card_le_of_isCrossUnion`, `mean_card_le_of_isCrossUnion`, `eq_avoidStarFamily_of_sum_card_eq_of_isCrossUnion`, `mean_card_le_and_eq_iff_of_isCrossUnion` | `CrossUnionExtremal` |
| Conjecture 1.6: Erdős Matching Conjecture & link (`CT.tex:247-256`) | `Finset.ErdosMatchingConjecture`, `Finset.isCrossUnion_const_iff_setMatchingNum_le`, `isUnionBounded_const_iff_setMatchingNum_le` | `ErdosMatching`, `CrossUnion`, `Concluding` |
| Shadow `σ_ℓ` (`CT.tex:267`) & Theorem 2.1: `r`-wise union (`CT.tex:271-274`) | `mem_shadow_iterate_iff_exists_subset_card`, `Finset.card_le_choose_sub_one_of_isRWiseUnion`, `Finset.exists_avoidStarFamily_of_sized_isRWiseUnion_card_eq` | `CrossUnionExtremal`, `RWiseUnion` |
| Lemma 2.2: Shifting lemma (`CT.tex:283-285`) | `Finset.exists_tuple_isLeftCompressed_of_isCrossUnion` | `CrossUnion` |
| Lemma 2.3 & Claims 2.4–2.7: Katona circle & equality (`CT.tex:291-353`) | `Finset.sum_card_div_choose_le_of_isCrossUnion`, `Finset.card_partition_filter_notMem_eq_one_of_sum_eq`, `Finset.eq_of_sum_card_div_choose_eq_of_isCrossUnion` | `CrossUnion` |
| Theorem 2.8: Lovász shadow theorem (`CT.tex:417-419`) | `Finset.choose_sub_le_card_shadow_iterate` | `LovaszShadow` |
| Lemma 2.9: Binomial margin bounds (`CT.tex:422-447`) | `binom_margin_ge_div_of_two_mul_le`, `binom_margin_ge_choose_of_lt_two_mul` | `SliceInequalities` |
| Lemma 2.10: Different-slices inequality & rigidity (`CT.tex:450-484`) | `hasDerivAt_choose_real_prod`, `hasDerivAt_choose_real`, `choose_div_choose_add_le_choose_div_choose`, `choose_div_choose_add_lt_of_lt`, `choose_div_choose_eq_iff` | `SliceInequalities` |
| Claim 3.1: Shifted nested reduction (`CT.tex:499-504`) | `exists_nested_isCrossUnion_of_isCrossUnion` | `CrossUnionExtremal` |
| Claim 3.2: Lower bound on `𝒢 0` (`CT.tex:539-551`) | `lower_bound_card_zero_of_isCrossUnion` | `CrossUnionExtremal` |
| Section 3 nested bound & equality (`CT.tex:553-575`) | `sum_card_le_of_monotone_isCrossUnion`, `exists_choose_eq_of_monotone_isCrossUnion_sum_eq` | `CrossUnionExtremal` |
| Claim 3.4: Equal-families rigidity (`CT.tex:582-607`) | `all_eq_of_sum_card_eq_of_isCrossUnion` | `CrossUnionExtremal` |
| Section 4 small-`s` question (`CT.tex:626-629`) | `CrossUnionSmallSQuestion`, `crossUnionSmallSQuestion_iff_fintype` | `Concluding` |
| Property `U(s + 1, q)` equivalences (`CT.tex:633-635`) | `Finset.IsUnionBounded`, `Finset.isCrossUnion_iff_isUnionBounded`, `isUnionBounded_const_iff_setMatchingNum_le` | `CrossUnion`, `Concluding` |
| Proposition 4.2: Product asymptotic bound (`CT.tex:640-646`) | `prod_card_le_of_isUnionBounded_fin`, `prod_card_le_of_isUnionBounded`, `prod_card_extremal_eq_of_isUnionBounded` | `Concluding` |
| Proposition 4.3: Sum asymptotic bound & separation (`CT.tex:657-664`) | `sum_card_le_of_isUnionBounded_fin`, `sum_card_le_of_isUnionBounded`, `sum_card_extremal_eq_of_isUnionBounded`, `lt_one_add_mul_choose_sub_choose` | `Concluding` |
| Conjecture 4.4: Cross Erdős Matching Conjecture (`CT.tex:669-672`) | `Finset.CrossErdosMatchingMinConjecture`, `erdosMatchingConjecture_of_crossErdosMatchingMinConjecture`, `crossErdosMatchingMinConjecture_one_right` | `CrossUnion`, `Concluding` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2202_10365
```
