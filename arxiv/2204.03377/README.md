# The $\mathcal{R}$-Height of Semigroups and Their Bi-Ideals

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Craig Miller, *"The $\mathcal{R}$-height of semigroups and their bi-ideals"* (`arXiv:2204.03377v2`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`.

## Formalization Notes

See `## Formalization Notes` (`None.`).

Source: Craig Miller, *"The $\mathcal{R}$-height of semigroups and their bi-ideals"* (`arXiv:2204.03377v2`).

## Source & Attribution

- **Title**: *The $\mathcal{R}$-height of semigroups and their bi-ideals*
- **Author(s)**: Craig Miller
- **Copyright**: Copyright © 2022 Craig Miller (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.03377 (`arXiv:2204.03377v2`); arXiv math.GR (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Modules

All paper-specific declarations live inside `namespace Papers.arxiv_2204_03377` and are exported via `Papers/arxiv_2204_03377.lean`. General semigroup-theoretic definitions and textbook theorems (bi-ideals, one-sided and two-sided ideals, minimal ideals and Clifford's 1948 kernel theorems, Green's $\mathcal{R}$/$\mathcal{L}$/$\mathcal{H}$/$\mathcal{J}$-heights, semigroup presentations with zero, bicyclic monoid, Baer–Levi semigroups, and Brandt extensions) reside in reusable `PaperLib.GroupTheory.Semigroup.*` leaf modules:

- `PaperLib.GroupTheory.Semigroup.BiIdeal`
- `PaperLib.GroupTheory.Semigroup.RHeight`
- `PaperLib.GroupTheory.Semigroup.BrandtExtension`
- `PaperLib.GroupTheory.Semigroup.BaerLevi`

### Paper Modules

| Module | Coverage |
| --- | --- |
| `Papers/arxiv_2204_03377/Preliminaries.lean` | Section 2: Lemma 2.1 (`max+min`), Lemma 2.2 (`R-height1`), Lemma 2.3 (`bi-ideal chain`), Lemma 2.4 (`lem:lri`), Corollary 2.5 (`cor:bi-ideal,CS`) |
| `Papers/arxiv_2204_03377/Bounds.lean` | Section 3: Theorems 3.1, 3.3, 3.6, 3.8, 3.10, 3.14; Corollaries 3.2, 3.4, 3.7, 3.9, 3.11, 3.15; Propositions 3.5, 3.12; Example 3.13 (5-element Brandt semigroup & Figure 1); Example 3.16 (null ideal extension) |
| `Papers/arxiv_2204_03377/AttainingBoundsBiIdeal.lean` | Section 4 (Part 1): Open Problem 4.1, Question (6), Question (2) $n=1$, finite presentation `BiIdealSemigroup n` ($|S| = 12(n-1)+1$), completely simple kernel $\{0\}$, excluded set, $\mathcal{R}$-class poset (Figure 2), and $\HR(S) = n$ |
| `Papers/arxiv_2204_03377/BiIdealAndBrandtBounds.lean` | Section 3 introductory $(\mathbb{Z}, \mathbb{N})$ subsemigroup remark; Section 4 Theorem 4.2 ($\HR(B) = 3n-2$), Question (2) for all $n \ge 1$, Figure 3 ($n = 2$), Remark 4.4 ($\langle y, z, t \rangle \cong B_3$), Theorem 4.5 (`thm:Brandt`), and Corollary 4.6 (Question 3) |
| `Papers/arxiv_2204_03377/AttainingBoundsLeftIdeal.lean` | Section 4 (Part 2): Proposition 4.7 (`prop:rightsimple`) with Baer–Levi instantiation, Theorem 4.8 (`thm:leftideal`) with Figure 4 poset structure, and Corollary 4.9 (Question 4) |
| `Papers/arxiv_2204_03377/LeftCSSemigroup.lean` | Section 4: Finite presentation `LeftCSSemigroup n` ($|S| = 6(n-1)+1$) and multiplication table for Theorem 4.10 |
| `Papers/arxiv_2204_03377/LeftCSAndHeightComparisons.lean` | Section 4: Theorem 4.10 (`thm:leftideal,CS`, Figures 5–6) and Question (5) for all $n \ge 1$; Section 5: $\HR(S) \le \HJ(S)$ for stable semigroups, $\mathcal{T}_n$ heights, $\HJ(S) = 2n-1$ and $\mathcal{J}$-class chain for `LeftCSSemigroup n`, bicyclic monoid, inverse semigroup idempotent-semilattice height, and Open Problems 5.1–5.2 |

## Source Correspondence

| Source Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2204_03377.*`) |
| --- | --- |
| Lemma 2.1 (`\label{max+min}`, L124) | `exists_max_min_greenRPoset_and_isKernel` |
| Lemma 2.2 (`\label{R-height1}`, L133) | `rHeight_eq_one_iff_eq_sUnion_minimalRightIdeals` |
| Lemma 2.3 (`\label{bi-ideal chain}`, L146) | `biIdeal_exists_strictMono_fin_head_mem_kernel` |
| Lemma 2.4 (`\label{lem:lri}`, L164) | `biIdeal_greenRLE_and_greenRLT_iff_of_lri` |
| Corollary 2.5 (`\label{cor:bi-ideal,CS}`, L178) | `biIdeal_greenRLE_and_greenRLT_iff_of_kernel_cs` |
| Section 3 intro ($\mathbb{Z}, \mathbb{N}$, L191) | `rHeight_multiplicative_int`, `rHeight_multiplicative_nat`, `rHeight_nonnegIntSubsemigroup` |
| Theorem 3.1 (`\label{thm:bi-ideal,bound}`, L193) | `biIdeal_rHeight_le` |
| Corollary 3.2 (`\label{cor:bi-ideal,bound}`, L219) | `biIdeal_rHeight_le_three_mul_rHeight_sub_one` |
| Theorem 3.3 (`\label{thm:bi-ideal,CS,bound}`, L226) | `biIdeal_rHeight_le_of_isCompletelySimple_kernel` |
| Corollary 3.4 (`\label{cor:bi-ideal,CS,bound}`, L243) | `biIdeal_rHeight_le_three_mul_rHeight_sub_two_of_isCompletelySimple` |
| Proposition 3.5 (`\label{prop:lri}`, L250) | `prop_lri` |
| Theorem 3.6 (`\label{thm:rightideal,bound}`, L257) | `rightIdeal_rHeight_le` |
| Corollary 3.7 (`\label{cor:rightideal,bound}`, L280) | `rightIdeal_rHeight_le_two_mul_rHeight_sub_one` |
| Theorem 3.8 (`\label{thm:leftideal,bound}`, L287) | `leftIdeal_rHeight_le` |
| Corollary 3.9 (`\label{cor:leftideal,bound}`, L306) | `leftIdeal_rHeight_le_two_mul_rHeight` |
| Theorem 3.10 (`\label{thm:leftideal,CS,bound}`, L313) | `leftIdeal_rHeight_le_of_isCompletelySimple_kernel` |
| Corollary 3.11 (`\label{cor:leftideal,CS,bound}`, L332) | `leftIdeal_rHeight_le_two_mul_rHeight_sub_one_of_isCompletelySimple` |
| Proposition 3.12 (`\label{prop:left ideal,reg}`, L339) | `leftIdeal_rHeight_eq_of_subset_regular` |
| Example 3.13 & Figure 1 (`\label{ex:Brandt}`, L346) | `ex_brandt_counterexample` |
| Theorem 3.14 (`\label{thm:ideal,bound}`, L378) | `twoSidedIdeal_rHeight_le` |
| Corollary 3.15 (`\label{cor:ideal,bound}`, L396) | `twoSidedIdeal_rHeight_le_rHeight` |
| Example 3.16 (null ideal extension, L403) | `NullIdealExtension`, `nullIdeal`, `nullIdealExtension_heights`, `exists_nullIdealExtension_gap` |
| Open Problem 4.1 (L424) | `biIdealUpperBoundAttainableProblem` |
| Question (6) (L428) | `rHeight_twoSidedIdeal_top`, `exists_twoSidedIdeal_rHeight_eq` |
| Question (2), $n=1$ (L429) | `question2_case_one` |
| Theorem 4.2 & Figures 2–3 (`\label{thm:bi-ideal}`, L431) | `BiIdealSemigroup`, `biIdealSemigroup_card`, `fig_biIdeal_rClasses`, `fig_biIdeal_poset_order`, `thm_biIdeal`, `exists_biIdeal_rHeight_eq_three_mul_sub_two`, `fig_biIdeal_n2` |
| Definition 4.3 (Brandt extension, L538) | `Semigroup.BrandtSemigroup` (`PaperLib.GroupTheory.Semigroup.BrandtExtension`) |
| Remark 4.4 ($\langle y,z,t \rangle$, L548) | `subsemigroupYztEquivBrandt`, `subsemigroupYzt_card` |
| Theorem 4.5 (`\label{thm:Brandt}`, L552) | `eqtn_brandt`, `thm_brandt` |
| Corollary 4.6 (Question 3, L586) | `exists_finite_rightIdeal_rHeight_eq_two_mul_sub_one` |
| Proposition 4.7 (`\label{prop:rightsimple}`, L597) | `prop_rightSimple`, `baerLevi_nat_leftIdeal_rHeight` |
| Theorem 4.8 & Figure 4 (`\label{thm:leftideal}`, L606) | `LeftIdealExt`, `thm_leftIdeal` |
| Corollary 4.9 (Question 4, L649) | `exists_leftIdeal_rHeight_eq_two_mul` |
| Theorem 4.10 & Figures 5–6 (`\label{thm:leftideal,CS}`, L660) | `LeftCSSemigroup`, `leftCSSemigroup_card`, `fig_leftCS_rClasses`, `fig_leftCS_poset_order`, `thm_leftIdeal_cs`, `exists_finite_leftIdeal_cs_rHeight_eq_two_mul_sub_one`, `fig_leftCS_n2` |
| Section 5 height comparisons (L737–754) | `stable_rHeight_le_jHeight`, `fullTrans_fin_heights`, `leftCSSemigroup_jClasses_chain`, `leftCSSemigroup_stable_jHeight`, `bicyclicMonoid_jHeight_one_rHeight_top`, `inverseSemigroup_heights_eq_idempotentHeight` |
| Open Problems 5.1 & 5.2 (L743, L750) | `jHeightUpperBoundInTermsOfRHeightProblem`, `biIdealFiniteJHeightProblem` |
