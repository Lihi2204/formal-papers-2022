# Parallel Self-Avoiding Walks for a Low-Autocorrelation Binary Sequences Problem

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, equations, parallel
self-avoiding walk algorithms, exponential stopping-condition model, and all 17 new best-known
skew-symmetric binary sequences from Borko Bošković, Jana Herzog, and Janez Brest,
*Parallel Self-Avoiding Walks for a Low-Autocorrelation Binary Sequences Problem*
(`arXiv:2210.15962`, DOI: `10.1016/j.jocs.2024.102260`).

All declarations live in `namespace Papers.arxiv_2210_15962` and are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), without `sorry`,
`admit`, `native_decide`, or extra axioms.

## Source & Attribution

- **Title**: *Parallel Self-Avoiding Walks for a Low-Autocorrelation Binary Sequences Problem*
- **Author(s)**: Borko Bošković, Jana Herzog, Janez Brest
- **Copyright**: Copyright © 2022 Borko Bošković, Jana Herzog, Janez Brest (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.15962 (`arXiv:2210.15962v2`); DOI: https://doi.org/10.1016/j.jocs.2024.102260
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Modeling

This formalization covers all mathematical objects, algorithmic invariants, analytical identities,
and concrete combinatorial witnesses presented in `main.tex`:

- **LABS & skew-symmetric search space (Eq. 1–2)**: built directly on the shared carriers
  `CodingTheory.aperiodicAutocorr`, `CodingTheory.sidelobeEnergy`, `CodingTheory.IsBinarySeq`,
  `CodingTheory.golayMeritFactor`, `CodingTheory.IsSkewSymmetricSeq`, and
  `SimpleGraph.hypercubeGraph` from `PaperLib`, together with `hammingDist` and
  `ProbabilityTheory.expMeasure` from `Mathlib`.
- **Fast neighborhood evaluation & parallel SAW algorithms (Eq. 3–5, Algorithms 1–2)**:
  exact incremental sidelobe-array and energy-delta formulas (`CalculateNeighborhoodDelta`,
  `UpdateData`), power-of-two parallel binary-tree reductions (`CalculateEnergy`,
  `BestUnvisitedNeighbor`), self-avoiding hypercube walks (modeling the collision-free hash table
  by an exact `Finset` of visited pivots, and halting cleanly if all `D` neighbors are already
  visited), and the `sokol_skew` outer host loop.
- **Predictive exponential stopping model (Eq. 6–7)**: exact equivalence with Mathlib's
  `ProbabilityTheory.expMeasure`, independent-run survival pooling, exact Eq. (6) ↔ Eq. (7)
  inversion, and geometric scaling of the fitted stopping limit.
- **All 17 Table 1 sequences (`L = 171, ..., 247`) & `L = 19` optimality gap**: kernel-checked
  via a proved Kronecker-multiplication autocorrelation evaluator (using three `Nat`
  multiplications in base `512`, no `native_decide`).
- **Experimental measurements outside deductive scope**: hardware GPU wall-clock runtime curves,
  speedup measurements against `lssOrel`, empirical Anderson–Darling goodness-of-fit tests, and
  regression plots (Figures 1–5 in Section 4) are empirical benchmark observations rather than
  deductive mathematical claims.

## Modules

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2210_15962.Defs` | LABS objective equivalence (Eq. 1), skew-symmetric bijection & cardinality `2^D` (Eq. 2), even-lag energy sum, sidelobe array, hypercube `flipBit`, hexadecimal decoding & polarity invariance |
| `Papers.arxiv_2210_15962.Neighborhood` | Exact single-spin and skew-symmetric autocorrelation deltas, `UpdateData` sidelobe array correctness, `CalculateNeighborhoodDelta` energy update, and Barker-5 witness |
| `Papers.arxiv_2210_15962.ParallelSAW` | Thread count (Eq. 5), GPU block divisibility (Section 4.1), parallel binary-tree reductions, contiguous SAW invariants (Eq. 3 & Algorithm 2), `sokol_skew` outer loop (Eq. 4 & Algorithm 1), and Barker-5 execution witness |
| `Papers.arxiv_2210_15962.StoppingModel` | Exponential stopping model (Eq. 6–7), equivalence with `ProbabilityTheory.expMeasure`, independent-run pooling, inversion, and geometric scaling of `sokolStoppingLimit` |
| `Papers.arxiv_2210_15962.BestKnownSequences` | Certified Kronecker-multiplication energy evaluator, exact kernel verification of all 17 Table 1 sequences (`L = 171..247`), merit-factor comparison bounds, and proof of the `L = 19` skew-symmetric optimality gap |
| `Papers.arxiv_2210_15962` | Public re-export umbrella |

## Source Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2210_15962` |
| :--- | :--- |
| Eq. (1)  (`L148-153`) | `golayMeritFactor_le_iff_sidelobeEnergy_ge`, `golayMeritFactor_lt_iff_sidelobeEnergy_gt`, `exists_optimal_binarySeq` (reusing `CodingTheory.aperiodicAutocorr`, `sidelobeEnergy`, `IsBinarySeq`, `golayMeritFactor`) |
| Eq. (2)  (`L160-168`) | `skewExpand`, `skewBinaryEquiv`, `card_skewBinarySeq`, `card_binarySeq_eq_mul_card_skewBinarySeq`, `exists_optimal_skewBinarySeq`, `sidelobeEnergy_eq_sum_even_lags` (reusing `CodingTheory.IsSkewSymmetricSeq`) |
| Skew-symmetric non-optimality remark (`L162-163, 600-601`) | `skewBinarySeq19_sidelobeEnergy_ge_33`, `nonSkewWitness19_spec`, `exists_nonSkew_strictly_better_than_all_skew_19` |
| Sidelobe array & incremental updates (`L335-343, 371-375`) | `sidelobeArray`, `sidelobeEnergyFromArray_sidelobeArray`, `skewFlipAutocorrDelta`, `aperiodicAutocorr_skewOfBool_flipBit`, `skewFlipAutocorrDelta_offCenter_closed_form`, `updatedSidelobeArray_eq`, `sidelobeEnergy_skewOfBool_flipBit` |
| Eq. (5)  & GPU blocks (`L349-352, 420-427`) | `sokolThreads`, `le_sokolThreads`, `sokolThreads_lt_two_mul`, `sokolThreads_le_pow`, `sokolThreads_245`, `sokolBlocks`, `sokolBlocks_245`, `sokolThreads_dvd_6912`, `sokolBlocks_mul_sokolThreads` |
| Parallel reductions (`L346-359`) | `treeReduce`, `treeReduce_add_eq_sum`, `parallelCalculateEnergy_sidelobeArray`, `bestUnvisitedNeighbor_eq_none_iff`, `bestUnvisitedNeighbor_spec` |
| Eq. (3)  & Algorithm 2  (`L280-288, 361-383`) | `SawBlockState`, `sawBlockRun`, `SawBlockInvariant`, `sawBlockStep_greedy_opt`, `sawBlockRun_spec` |
| Eq. (4)  & Algorithm 1  (`L297-321`) | `psawRun`, `hostReduceBlocks_spec`, `hostReduceBlocks_energy_perm`, `sokolRun`, `sokolRun_spec`, `sokolRun_barker5_witness` |
| Eq. (6)  & Eq. (7)  (`L438, 469-486`) | `optProbability_eq_cdf_expMeasure`, `optProbability_sum_eq_one_sub_prod_survival`, `cdf_expMeasure_sum_eq_one_sub_prod`, `optProbability_mul_eq_iff_eq_stoppingLimit`, `optProbability_sum_stoppingLimit`, `optProbability_sokolStoppingLimit`, `sokolStoppingLimit_succ`, `sokolStoppingLimit_strictMono` |
| Hexadecimal decoding & polarity invariance (`L489-493`) | `decodeHexHalf`, `decodeHexSeq`, `isBinarySeq_decodeHexSeq`, `isSkewSymmetricSeq_decodeHexSeq`, `decodeHexSeq_polarity_invariance` |
| Table 1  (`L498-525`) & merit bounds (`L569-579, 620-622`) | `sidelobeEnergy_decodeHexSeq_eq_kronecker`, `table1Seq171_spec` through `table1Seq247_spec`, `table1Seq247_meritFactor_bounds`, `table1_fourteen_meritFactor_gt_nine` |
