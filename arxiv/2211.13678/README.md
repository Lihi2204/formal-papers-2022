# On sumsets of nonbases of maximum size (`arXiv:2211.13678`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Béla Bajnok** and **Péter Pál Pach**, *On sumsets of nonbases of maximum size* (`arXiv:2211.13678v1`, 2022; published in *European Journal of Combinatorics*, 2024, DOI: `10.1016/j.ejc.2023.103835`).

## Formalization Notes

None.

## Source & Attribution

- **Title**: *On sumsets of nonbases of maximum size*
- **Author(s)**: Béla Bajnok, Péter Pál Pach
- **Copyright**: Copyright © 2022 Béla Bajnok, Péter Pál Pach (arXiv preprint, retained under CC BY 4.0); journal version published in *European Journal of Combinatorics* (2024).
- **Source**: https://arxiv.org/abs/2211.13678v1 (`arXiv:2211.13678v1`, submitted 2022-11-24); published version DOI: https://doi.org/10.1016/j.ejc.2023.103835 (*European Journal of Combinatorics*, 2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

All definitions, lemmas, propositions, claims, theorems, and corollaries of `arXiv:2211.13678` (Sections 1–4) are formalized in `namespace Papers.arxiv_2211_13678` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no extra axioms and no conditional or open-conjecture hypotheses.

### Canonical Mathematical Carriers

- **Finite additive abelian groups**: `{G : Type*} [AddCommGroup G] [Fintype G]` (under the standing group-order assumption `2 ≤ Fintype.card G` from Section 1).
- **Iterated sumsets & stabilizers**: pointwise scalar multiples `h • A` on `Finset G` (`Mathlib.Algebra.Pointwise.Stabilizer`), `AddAction.stabilizer G`, and `Finset.addStabilizer` (`PaperLib.Combinatorics.Additive.Kneser`, `PaperLib.Combinatorics.Additive.TupleSubproduct`).
- **Group invariants**: group exponent `AddMonoid.exponent G` (`Mathlib.GroupTheory.Exponent`), $3$-adic valuation `padicValNat 3` (`Mathlib.Data.Nat.PadicValNat`), cyclicity `IsAddCyclic G` (`Mathlib.GroupTheory.SpecificGroups.Cyclic`), and invariant factors / subgroup duality (`PaperLib.GroupTheory.FiniteAbelian.InvariantFactors`, `PaperLib.GroupTheory.FiniteAbelian.SubgroupDuality`).

## Section-to-Module Mapping

| Paper Section | Module(s) | Mathematical Content |
|:--- |:--- |:--- |
| Section 1 (Definitions & Setup) | `Preliminaries.lean` | $h$-completeness (`IsHComplete`), $h$-incompleteness (`IsHIncomplete`), $h$-critical number $\chi(G, h)$ (`hCriticalNumber`), sumset-size spectrum $S(G, h)$ (`maxHIncompleteSumsetSizes`), elementary abelian $p$-groups (`IsElemAbelianPGroup`), and quotient/subgroup existence helpers |
| Section 1 (Theorems 1.1 & 1.2) | `MainClassification.lean` | Headline classification of maximum $2$- and $3$-incomplete subset sizes and $S(G, 2)$, $S(G, 3)$ (`thm_intro_h_eq_two`, `thm_intro_h_eq_three`), exhaustive arithmetic trichotomy (`three_fold_regime_trichotomy`), and concrete evaluations across every regime |
| Section 2 (Theorem 2.1 & Lemmas 2.2–2.3) | `StabilizerCosets.lean` | Kneser's theorem for $h$-fold sumsets (`kneser_sum_fin`, `kneser_nsmul`), stabilizer coset decomposition (`lemma_k2_ge`), and surjective-homomorphism preimage lifting (`lemma_surjective_preimage`, `lemma_phi_inverse`) |
| Section 2 (Proposition 2.4) | `MixedRadix.lean`, `InitialSegments.lean`, `ModifiedInitialSegments.lean` | Mixed-radix weights and digit expansions on $\prod_i \mathbb{Z}_{n_i}$, lexicographic initial segments $I(G, m)$ (`initialSegment`) and modified initial segments $I'(G, m)$ (`modifiedInitialSegment`), and exact $h$-fold sumset cardinalities (`prop_initial_segments`) |
| Sections 3 & 4 (Propositions 3.1 & 4.1) | `CriticalNumbers.lean` | Exact formulas for $\chi(G, 2)$ (`prop_two_critical`) and $\chi(G, 3)$ (`prop_three_critical`) |
| Section 3 (Theorems 3.2 & 3.3) | `TwoFoldEven.lean` | Gray-code projection intersections (`claim_two_projection_inter_card`), unequal-component coset split when $4 \nmid \kappa$ (`thm_two_unequal_components`), $\mathbb{Z}_2 \times \mathbb{Z}_4$ sharpness witness (`exists_zmod2_prod_zmod4_equal_components`), and even-order $S(G, 2)$ (`thm_h_eq_two_even`) |
| Section 3 (Theorem 3.4) | `TwoFoldOdd.lean` | Exceptional odd-order characterization (`odd_exceptional_iff`), modified-segment witnesses in $\mathbb{Z}_3^r$ ($r \ge 3$) and $\mathbb{Z}_5^r$ ($r \ge 2$), product lifting (`lift_zmod_odd_two_sumset_erase`), and odd-order $S(G, 2)$ (`thm_h_eq_two_odd`) |
| Section 4 (Theorems 4.2 & 4.3) | `ThreeFoldDivisible.lean` | $S(G, 3) = \{n - n/p\}$ when a prime $p \equiv 2 \pmod 3$ divides $n$ (`thm_three_sumset_exists_prime_two_mod_three`), Claims 1–5 (`claim1_three_dvd`–`claim5_three_dvd`), and $S(G, 3)$ when $3 \mid n$ with no $2 \pmod 3$ divisors (`thm_three_sumset_three_dvd_no_two_mod_three`) |
| Section 4 (Theorem 4.4) | `CyclicTwoIntervals.lean`, `ThreeFoldOneModThree.lean` | Cyclic interval decompositions under $|S \setminus (1 + S)| \le 2$, exclusion of $k - 2$ for two intervals in $\mathbb{Z}_{6m+1}$ (`card_three_nsmul_two_intervals_ne_sub_two`), Claims 1–3 (`claim1_one_mod_three`–`claim3_one_mod_three`), and $S(G, 3) = \{n - 3, n - 1\}$ when all divisors of $n$ are $1 \pmod 3$ and $G \not\cong \mathbb{Z}_7^r$ (`thm_three_sumset_all_divisors_one_mod_three`) |
| Section 4 (Theorem 4.5 & Corollary 4.6) | `ElemAbelianSevenBase.lean`, `ElemAbelianSevenFlats.lean`, `ElemAbelianSeven.lean` | Subgroup intersection formula $|A \cap H| = (|H| - 1)/3$ (`card_filter_mem_addSubgroup_eq`), $\mathbb{Z}_7^2$ affine-line double count (`exists_hyperplane_decomp_fin_two`), $A$-flat induction for $r \ge 3$ (`exists_hyperplane_decomp_zmod_seven_pow`), recursive coset flag characterization of maximum $3$-incomplete subsets of $\mathbb{Z}_7^r$ (`thm_zmod_seven_pow_structure`), and $S(G, 3) = \{n - 3\}$ for elementary abelian $7$-groups (`cor_elem_abelian_seven`) |

## Key Theorem Inventory

| Source Result (`main.tex`) | Lean Declaration | Module |
|:--- |:--- |:--- |
| Theorem 1.1 (L167–175) | `Papers.arxiv_2211_13678.thm_intro_h_eq_two` | `MainClassification.lean` |
| Theorem 1.2 (L179–187) | `Papers.arxiv_2211_13678.thm_intro_h_eq_three` | `MainClassification.lean` |
| Theorem 2.1 (Kneser's Theorem, L199–202) | `Papers.arxiv_2211_13678.kneser_sum_fin`, `Papers.arxiv_2211_13678.kneser_nsmul` | `StabilizerCosets.lean` |
| Lemma 2.2 (L211–217) | `Papers.arxiv_2211_13678.lemma_k2_ge` | `StabilizerCosets.lean` |
| Lemma 2.3 (L225–229) | `Papers.arxiv_2211_13678.lemma_phi_inverse` | `StabilizerCosets.lean` |
| Proposition 2.4 (L249–256) | `Papers.arxiv_2211_13678.prop_initial_segments` | `ModifiedInitialSegments.lean` |
| Proposition 3.1 (L274–278) | `Papers.arxiv_2211_13678.prop_two_critical` | `CriticalNumbers.lean` |
| Theorem 3.2 (L292–295) | `Papers.arxiv_2211_13678.thm_two_unequal_components` | `TwoFoldEven.lean` |
| Theorem 3.3 (L326–332) | `Papers.arxiv_2211_13678.thm_h_eq_two_even` | `TwoFoldEven.lean` |
| Theorem 3.4 (L345–349) | `Papers.arxiv_2211_13678.thm_h_eq_two_odd` | `TwoFoldOdd.lean` |
| Proposition 4.1 (L390–399) | `Papers.arxiv_2211_13678.prop_three_critical` | `CriticalNumbers.lean` |
| Theorem 4.2 (L422–426) | `Papers.arxiv_2211_13678.thm_three_sumset_exists_prime_two_mod_three` | `ThreeFoldDivisible.lean` |
| Theorem 4.3 (L442–447) | `Papers.arxiv_2211_13678.thm_three_sumset_three_dvd_no_two_mod_three` | `ThreeFoldDivisible.lean` |
| Theorem 4.4 (L529–532) | `Papers.arxiv_2211_13678.thm_three_sumset_all_divisors_one_mod_three` | `ThreeFoldOneModThree.lean` |
| Theorem 4.5 (L622–628) | `Papers.arxiv_2211_13678.thm_zmod_seven_pow_structure` | `ElemAbelianSeven.lean` |
| Corollary 4.6 (L675–677) | `Papers.arxiv_2211_13678.cor_elem_abelian_seven` | `ElemAbelianSeven.lean` |
