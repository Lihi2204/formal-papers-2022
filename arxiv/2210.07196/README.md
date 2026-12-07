# Small subsets with large sumset: Beyond the Cauchy–Davenport bound (`arXiv:2210.07196`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Small subsets with large sumset: Beyond the Cauchy–Davenport bound*
- **Author(s)**: Jacob Fox, Sammy Luo, Huy Tuan Pham, Yunkun Zhou
- **Copyright**: Copyright © 2024 Jacob Fox, Sammy Luo, Huy Tuan Pham, Yunkun Zhou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.07196 (`arXiv:2210.07196v1`); DOI: https://doi.org/10.1017/s0963548324000014; Combinatorics, Probability and Computing
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, claims, lemmas, propositions, theorems, and corollaries in Sections 1–6 of `main.tex` (`arXiv:2210.07196`) inside `namespace Papers.arxiv_2210_07196` using canonical `Mathlib` and `PaperLib` carriers without unproved preprint-only assumptions:

- **Full Lean 4 proofs of paper arguments and medium-subset lifting**: All results in Sections 1–6—including bipartite sumset walk counting (Lemmas 2.1–2.2), bounded-subset sumset and difference-set lower bounds and tightness constructions (Theorems 1.1–1.2, Propositions 2.3–2.5), the integer and modular medium-subset Cauchy–Davenport lifting pipeline (`MediumPollardReduction`, `MediumIntOrderEmb`, `MediumIntCutSelection`, `MediumIntDenseSumset`, `MediumIntSubsetSumset`, `MediumZModPieces`, `MediumZModLift`, plus `PaperLib.Combinatorics.Additive.AsymmetricLevSmeliansky`), Theorem 2.7, medium-subset upper bounds (Proposition 2.8), close-interval three-element Cauchy–Davenport bounds in `ZMod p` (Lemma 3.6), progression-intersection bounds (Claims 3.9–3.10), Theorem 1.3 / Theorem 3.1, high-dimensional dimension filling and medium-subset counterexamples (Proposition 4.1, Lemma 4.2), Theorem 1.4 / Theorem 4.3, general-group and Ellenberg whole-sumset saturation bounds (Theorem 5.1, Corollaries 1.5–1.6, 5.3–5.5, 5.7), Behrend and `𝔽_p^n` lower bounds (Propositions 5.8, 5.9, 5.11), and non-saturating constructions over `𝔽_2^n`, `ZMod N`, `ℤ`, and `ZMod p` (Claim 6.1, Theorem 1.8)—are formally proved from `Mathlib` and reusable `PaperLib.Combinatorics.Additive.*` modules. Section 7 contains only two open research questions (`ques`) and no theorem claims.
- **External peer-reviewed published pillars (`PaperLib` megatheorems)**: Four deep external theorems published in peer-reviewed journals/monographs are declared as allowlisted `PaperLib` `megatheorem`s and invoked directly with exact hypotheses (while `PaperLib.ZMod.freiman_rectification` is proved unconditionally under standard Lean axioms in `PaperLib.Combinatorics.Additive.FreimanRectification`). Note that Bollobás–Leader–Tiba (`arXiv:2206.09366`, Theorem 1; cited as Theorem 2.6, ) is an unrefereed preprint and is NOT axiomatized; instead, the required equal-sized `2n - 1` medium-subset initialization bound in `ZMod p` (`exists_init_medium_sumset`) is proved directly in Lean from `PaperLib.ZMod.exists_ap_cover_of_card_add_le` together with the integer Pollard/Lev–Smeliansky lifting pipeline.

## Section-to-Module Mapping

| Paper Section / Labels | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Shared objects | `Papers/arxiv_2210_07196/Defs.lean` | `behrendSphere`, `hadamardProd` |
| Section 2.1 | `Papers/arxiv_2210_07196/SmallSubsetBounds.lean` | `exists_subsets_card_le_max_card_add_ge`, `exists_subset_card_le_card_add_ge`, `exists_subset_card_le_card_sub_ge`, `exists_subset_card_le_card_add_ge_of_sub`, `exists_finset_intVec_small_subset_upper`, `exists_finset_int_asymmetric_necessity` |
| Section 2.2 medium-subset integer & modular lifting ( initial `2n - 1` step) | `Papers/arxiv_2210_07196/MediumIntOrderEmb.lean`, `MediumIntCutSelection.lean`, `MediumIntDenseSumset.lean`, `MediumPollardReduction.lean`, `MediumIntSubsetSumset.lean`, `MediumZModPieces.lean`, `MediumZModLift.lean` | `exists_int_medium_subset_sumset`, `exists_int_medium_sumset_or_small_doubling`, `exists_init_medium_sumset` |
| Section 2.2 | `Papers/arxiv_2210_07196/MediumSubsetBounds.lean` | `exists_medium_subsets_card_add_ge`, `exists_finset_int_medium_subset_upper`, `not_exists_finset_int_medium_subset_upper_one` |
| Section 3 | `Papers/arxiv_2210_07196/RectificationBounds.lean` | `exists_isAddFreimanIso_nsmul_union_int`, `exists_subset_card_le_three_card_add_ge_of_bounded_doubling`, `exists_subset_card_le_three_card_add_ge_of_close_interval`, `isContainedInAP_of_card_sub_lt_param`, `isContainedInAP_of_card_sub_lt` |
| Section 3 | `Papers/arxiv_2210_07196/ThreeElementZp.lean` | `card_inter_add_sdiff_le`, `card_inter_add_union_translate_le`, `exists_subset_card_le_three_card_add_ge_zmod` |
| Section 4 | `Papers/arxiv_2210_07196/HighDimSumsets.lean` | `exists_finset_intVec_notCoveredByHyperplanes_medium_upper`, `exists_finset_notCoveredByParallelSubspaces`, `exists_subset_card_add_ge_two_pow_sub` |
| Section 5 (, , , , , Corollary 5.7, , Propositions 5.9 & 5.11) | `Papers/arxiv_2210_07196/EntireSumsetSaturation.lean` | `exists_subsets_mul_eq_union_small`, `exists_subsets_mul_eq_union_group`, `exists_subsets_add_eq_union_bounded_doubling`, `exists_subsets_mul_eq_union_bounded_doubling`, `exists_subsets_add_eq_union_fintype_power_saving`, `exists_subsets_add_eq_union_ellenberg`, `behrendSphere_no_three_ap`, `exists_finset_int_saturation_lower`, `exists_finset_zmod_vec_saturation_lower` |
| Section 6 (, Claim 6.1,  over `𝔽_2^n`) | `Papers/arxiv_2210_07196/NonSaturatingBoolean.lean` | `card_hammingAnnulus_hadamard_ge_le`, `exists_non_saturating_zmod_two_vec` |
| Section 6 ( over `ZMod q × ∏ ZMod (p i)` and composite `ZMod N`) | `Papers/arxiv_2210_07196/NonSaturatingCyclic.lean` | `exists_non_saturating_prod_zmod`, `exists_non_saturating_zmod_composite` |
| Section 6 ( over `ℤ` and prime `ZMod p`) | `Papers/arxiv_2210_07196/NonSaturatingPrime.lean` | `exists_non_saturating_int`, `exists_non_saturating_zmod_prime` |
| Public umbrella re-export | `Papers/arxiv_2210_07196.lean` | Re-exports all main section modules above |

## Formalization Notes

- **Proposition 2.8 (, `main.tex:283, 289`, `arXiv:2210.07196`)**: The informal statement quantifies over all positive integers `n, k` with `k ≤ √n`, and its proof bounds `|[(k + 1)n₀]|` from below by `(k + 1)(n - k + 1)` while taking `|[2, 2n₀]|` to have cardinality `2n₀` instead of `2n₀ - 1`. At the boundary `n = 1, k = 1`, every singleton `A ⊆ ℤ` satisfies `#(A + A) = 1`, so `κ = #(A + A) / #A = 1 ∉ (1, 2]` (`Papers.arxiv_2210_07196.not_exists_finset_int_medium_subset_upper_one`). The sharp bound holds for all `n ≥ 2` and is formalized unconditionally in `Papers.arxiv_2210_07196.exists_finset_int_medium_subset_upper`.
