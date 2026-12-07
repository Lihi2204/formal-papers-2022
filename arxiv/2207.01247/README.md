# Formalization of `arXiv:2207.01247`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Some Generalized Central Sets Theorem Near Zero Along Phulara's Way** (arXiv record title: *A Study Of Some Generalized Central Sets Theorem Along Phulara's Way*) by Jyotirmoy Poddar and Sujan Pal (`arXiv:2207.01247v3`, *Palestine Journal of Mathematics*, 14(2) 2025, 410–415).

## Formalization Notes

None.

## Source & Attribution

- **Title**: *A Study Of Some Generalized Central Sets Theorem Along Phulara's Way*
- **Author(s)**: Sujan Pal, Jyotirmoy Poddar
- **Copyright**: Copyright © 2022 Sujan Pal, Jyotirmoy Poddar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.01247 (`arXiv:2207.01247v3`); Palestine Journal of Mathematics, 14(2) 2025, 410–415
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers every definition, lemma, and theorem across Sections 1–3 of `main.tex` (`arXiv:2207.01247v3`), with zero `sorry`s and standard Lean axioms only:

- **Section 1 (Introduction)**: van der Waerden's theorem (`van_der_waerden_theorem`, `van_der_waerden_theorem_pnat`), Furstenberg's original Central Sets Theorem (`original_central_sets_theorem`, `original_central_sets_theorem_pnat`), the summable near-zero sequence family `𝓩` (`IsNearZeroSummableFamily`), the Hindman–Leader Central Sets Theorem near zero (`central_sets_theorem_near_zero`, `central_sets_theorem_near_zero_pnat`), and Phulara's noncommutative `J(S)` Central Sets Theorem (`phulara_noncomm_jSet_central_sets`).
- **Section 2 (Definitions and Preliminaries)**: discrete central sets (`Set.IsCentralSet` via `centralSet_iff_mem_minimalIdeal_idempotent`), thick/syndetic/`J`-sets (`Set.IsThickSet`, `Set.IsSyndeticSet`, `Semigroup.IsJSet`) and the commutative `J`-set characterization (`isAddJSet_comm_iff_nat`), dense additive subsemigroups of `((0, +∞), +)` (`DensePosAddSubsemigroup`, with canonical instances `posRealSubsemigroup` and `posRatSubsemigroup`), the compact Hausdorff right topological semigroup `0^+(S)` (`zeroPlus`, `ZeroPlus`), central/syndetic sets near zero (`IsCentralNearZero`, `IsSyndeticNearZero`), convergent near-zero sequences (`IsNearZeroSeq`), `J`-sets near zero (`IsJSetNearZero`), and `J_0(S)` (`jZeroSetUltrafilters`).
- **Section 3 (Central Sets Theorem Near Zero Along Phulara's Way)**: the shifted-index `J`-set near-zero lemma (`isJSetNearZero_iff_forall_min_gt`, Lemma 3.1), Phulara's tree-indexed Central Sets Theorem near zero for idempotents in `J_0(S)` (`generalized_central_sets_near_zero`, Theorem 3.2), and the sequential extraction theorem (`phulara_central_sets_near_zero_seq`, `phulara_central_sets_near_zero_seq_central`, Theorem 3.3), together with concrete non-vacuity witnesses on `ℝ₊` and `ℚ₊`.

(In Definition 2.2(6), `main.tex` line 262 writes `f ∈ \mathcal{T}` where `f ∈ F` is intended as in Definition 2.2(5) and 2.2(7); the formalization uses the canonical `Semigroup.IsJSet` definition with `f ∈ F`.)

## Module and Source Map

| Source item (`main.tex`) | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 1, lines 63–73 (Theorem 1.1: van der Waerden) | `Papers/arxiv_2207_01247/BackgroundCST.lean` | `van_der_waerden_theorem`, `van_der_waerden_theorem_pnat` |
| Section 1, lines 79–93 (Theorem 1.2: Original CST) | `Papers/arxiv_2207_01247/BackgroundCST.lean` | `original_central_sets_theorem`, `original_central_sets_theorem_pnat` |
| Section 1, lines 116–124 (Definition 1.3: `𝓩`) | `Papers/arxiv_2207_01247/Defs.lean` | `DensePosAddSubsemigroup`, `IsNearZeroSummableFamily` |
| Section 1, lines 126–144 (Theorem 1.4: CST near `0`) | `Papers/arxiv_2207_01247/NearZeroCST.lean` | `central_sets_theorem_near_zero`, `central_sets_theorem_near_zero_pnat`, `exists_central_sets_near_zero_witness` |
| Section 1, lines 157–182 (Theorem 1.5: Phulara `J(S)` CST) | `Papers/arxiv_2207_01247/BackgroundCST.lean` | `phulara_noncomm_jSet_central_sets`, `exists_phulara_noncomm_jSet_witness` |
| Section 2, lines 230–271 (Definitions 2.1–2.2) | `Papers/arxiv_2207_01247/BackgroundCST.lean` | `centralSet_iff_mem_minimalIdeal_idempotent`, `isAddJSet_comm_iff_nat` |
| Section 2, lines 284–313 (Definitions 2.3–2.4: `0^+(S)`, near-zero largeness, `J`-sets near `0`, `J_0(S)`) | `Papers/arxiv_2207_01247/Defs.lean`, `Papers/arxiv_2207_01247/NearZeroStoneCech.lean`, `Papers/arxiv_2207_01247/NearZeroJSets.lean` | `zeroPlus`, `ZeroPlus`, `isClosed_zeroPlus`, `zeroPlus_nonempty`, `exists_isMinimalIdempotentElem_zeroPlus`, `IsSyndeticNearZero`, `IsCentralNearZero`, `IsNearZeroSeq`, `IsJSetNearZero`, `jZeroSetUltrafilters`, `minimalIdeal_zeroPlus_subset_jZeroSetUltrafilters`, `exists_isIdempotentElem_mem_jZeroSetUltrafilters`, `concrete_nearZero_benchmarks` |
| Section 3, lines 322–333 (Lemma 3.1: shifted `J`-sets near `0`) | `Papers/arxiv_2207_01247/NearZeroJSets.lean` | `isJSetNearZero_iff_forall_min_gt`, `IsCentralNearZero.isJSetNearZero`, `IsPiecewiseSyndeticNearZero.isJSetNearZero` |
| Section 3, lines 335–424 (Theorem 3.2: Phulara CST near `0`) | `Papers/arxiv_2207_01247/NearZeroPhulara.lean` | `generalized_central_sets_near_zero`, `generalized_central_sets_near_zero_Ioo`, `generalized_central_sets_near_zero_of_isMinimalIdempotentElem` |
| Section 3, lines 427–477 (Theorem 3.3: Sequential Phulara CST near `0`) | `Papers/arxiv_2207_01247/NearZeroPhulara.lean` | `phulara_central_sets_near_zero_seq`, `phulara_central_sets_near_zero_seq_central`, `phulara_central_sets_near_zero_seq_of_isMinimalIdempotentElem`, `exists_phulara_near_zero_witnesses` |

## Verification

- Build: `lake build`
- Lint: `lake exe runLinter --no-build 'Papers.arxiv_2207_01247.<Module>'`
- Module system: `lake env .lake/build/bin/module-system 'Papers.arxiv_2207_01247'`
