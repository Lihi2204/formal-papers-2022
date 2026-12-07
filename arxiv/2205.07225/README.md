# On an Existence Problem of Periodic Points in Intervals Whose Images Cover Themselves

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Yihan Wang**, *On an existence problem of periodic points in intervals whose images cover themselves* (`arXiv:2205.07225v1`).

## Source & Attribution

- **Title**: *On an existence problem of periodic points in intervals whose images cover themselves*
- **Author(s)**: Yihan Wang
- **Copyright**: Copyright © 2022 Yihan Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.07225 (`arXiv:2205.07225v1`); arXiv math.DS (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modification / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, reductions, exhaustive finite verifications, and theorems in this formalization are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems.

- **Open conjectures**: Bogatyi–Shavgulidze's general interval-covering conjecture (Conjecture 1.2, `IntervalCoveringConjecture`), the discrete pair-return conjecture (Conjecture 1.4, `DiscreteCoveringConjecture`), and the characteristic-sequence conjecture (Conjecture 1.7, `CharacteristicSequenceConjecture`) remain open in full generality and are formalized as explicit `Prop` definitions. The paper's unconditional implications connecting them — Theorem 1.5 (`intervalCoveringConjecture_of_discreteCoveringConjecture`), Proposition 3.2 (`discreteCoveringConjecture_iff_transitivePermCoveringConjecture`), Proposition 3.4 (`discreteCoveringConjecture_of_characteristicSequenceConjecture`), and Theorem 1.8 (`characteristicSequenceConjecture_iff_discreteCoveringConjecture`) — are proved unconditionally under standard Lean axioms.
- **Unconditional $k \le 5$ existence theorem (Theorem 1.3 & Remark 2.9)**: `exists_periodicPt_of_isIntervalCovering_le_five` and `exists_periodicPt_of_isIntervalCovering_five` are proved unconditionally under standard Lean axioms by combining minimal ordered covering reductions (`MinimalReduction`) with verified finite combinatorial case-splitting and soundness proofs (`CaseFiveChecker`, `CaseFiveZones00`–`22`, `CaseFiveCoverage`, `CaseFiveSoundness`, `CaseFiveSearchSoundness`, `CaseFiveBfsSoundness`, `CaseFiveZoneSoundness`, `CaseFiveExtraction`), together with faithful formalizations and continuous piecewise-linear witnesses for Examples 2.1, 2.3, 2.6, 2.7 (Cases 1–3), and 2.8.
- **Discretization, permutation digraphs, and examples (Section 3)**: Formalizes $C^0$ perturbation stability (Lemma 3.1), the discretization construction and $10$-piece / $S_9$ example (Theorem 1.5, Proposition 3.2, Example 3.3), closed-walk and simple-cycle characterizations on $\Gamma_\sigma$ (Proposition 3.5), sharpness counterexamples (Remark 3.6(1)–(2)), and cyclic / Štefan characteristic-sequence formulas (Example 3.7(1)–(2)).
- **Scope note on Example 3.7(3)**: Section 3, Example 3.7(3) remarks that an external computer program verified Conjecture 1.7 for $n \le 12$ and cites Straffin (1978) for directed graphs in $S_5$. Here, `characteristicSequence_le_of_le_five` formally proves `CharacteristicSequenceConjecture` inside Lean for all $1 \le n \le 5$; the external numerical search claim for $6 \le n \le 12$ is not formalized.

## Section-to-Module Mapping

| Paper Section (`arXiv:2205.07225v1`) | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Umbrella export | `Papers/arxiv_2205_07225.lean` | Re-exports all 35 submodules below |
| §1 Definitions & conjectures (Def 1.1, Conj 1.2, 1.4, Def 1.6, Conj 1.7, Ex 3.7(1) $n=3$) | `Papers/arxiv_2205_07225/Defs.lean` | `IsClosedInterval`, `IsIntervalCovering`, `IntervalCoveringConjecture`, `discreteHull`, `convStep`, `IsDiscreteSurjective`, `IsContiguousPartition`, `DiscreteCoveringConjecture`, `IsTransitivePerm`, `convPerm`, `adjPair`, `charNumber`, `charSeq`, `CharacteristicSequenceConjecture`, `PermGraphAdj` |
| §2 Basic reductions & minimal ordered decomposition (Ex 2.1, Rem 2.2, Ex 2.3, Lem 2.4, Rem 2.5, Ex 2.6, Ex 2.8) | `Papers/arxiv_2205_07225/MinimalReduction.lean` | `exists_fixedPt_of_Icc_subset_image`, `exists_periodicPt_of_isIntervalCovering_one`, `exists_periodicPt_of_perm_covering`, `exists_periodicPt_of_endomap_covering`, `exists_exact_subinterval_with_endpoints`, `exists_periodicPt_le_two_of_right_overlap`, `exists_periodicPt_le_two_of_left_overlap`, `exists_periodicPt_of_iterate_subcovering`, `IsMinimalOrderedCovering`, `exists_minimalOrderedCovering_or_periodicPt` |
| §2 Exhaustive $2 \le k \le 5$ decision engine (Thm 1.3, Rem 2.9) | `Papers/arxiv_2205_07225/CaseFiveChecker.lean` | `WholeRule`, `VfItem`, `allZoneLists`, `checkZoneLayout`, `checkZonesList`, `checkAllZones_two`, `checkAllZones_three` |
| §2 Verified boundary-zone slices for $k = 4$ and $k = 5$ (Thm 1.3, Rem 2.9) | `CaseFiveZones00.lean`, `CaseFiveZones01.lean`–`CaseFiveZones22.lean`, `CaseFiveCoverage.lean` | `checkAllZones_four`, `zonesFiveSlice01`–`22`, `checkZones_five_01`–`22`, `checkAllZones_five` |
| §2 Soundness & extraction for $k \le 5$ verifier (Thm 1.3, Rem 2.5, Rem 2.9) | `CaseFiveSoundness.lean`, `CaseFiveSearchSoundness.lean`, `CaseFiveBfsSoundness.lean`, `CaseFiveZoneSoundness.lean`, `CaseFiveExtraction.lean` | `NodeInv`, `exists_periodicPt_of_isIntervalCovering_two`, `checkWholeLoop_sound`, `checkPropLoop_sound`, `hasPfFixedPt_sound`, `hasWholeOverlapWin_sound`, `solveNode_sound`, `hasProperClosedStart_false_of_minimal`, `checkZoneLayout_sound`, `exists_periodicPt_of_minimalOrderedCovering` |
| §1–§2 Five-interval theorem & illustrative examples (Thm 1.3, Ex 2.6, Ex 2.7 Cases 1–3, Ex 2.8, Rem 2.9) | `Papers/arxiv_2205_07225/CaseFive.lean` | `exists_periodicPt_of_isIntervalCovering_le_five`, `exists_periodicPt_of_isIntervalCovering_five`, `example26_periodicPt`, `example26_witness`, `example27_caseOne`, `example27_caseTwo`, `example27_caseThree`, `example27_periodicPt`, `example27_witness`, `example28_periodicPt`, `example28_witness` |
| §1 & §3 Discretization & transitive-permutation reduction (Lem 3.1, Thm 1.5, Prop 3.2, Ex 3.3) | `Papers/arxiv_2205_07225/Discretization.lean` | `exists_uniform_delta_no_periodicPt_le`, `exists_c0Ball_no_periodicPt_le`, `intervalCoveringConjecture_of_discreteCoveringConjecture`, `TransitivePermCoveringConjecture`, `discreteCoveringConjecture_iff_transitivePermCoveringConjecture`, `example33Map`, `example33Partition`, `example33Partition_blocks`, `example33Perm`, `example33Embed`, `example33Perm_return`, `example33Map_return` |
| §1 & §3 Characteristic sequences, digraphs & examples (Prop 3.4, Prop 3.5, Thm 1.8, Rem 3.6, Ex 3.7) | `Papers/arxiv_2205_07225/CharacteristicSequence.lean` | `discreteCoveringConjecture_of_characteristicSequenceConjecture`, `IsPermGraphWalk`, `IsPermGraphClosedWalk`, `IsPermGraphSimpleCycle`, `adjPair_subset_iterate_convPerm_iff_exists_walk`, `charNumber_eq_iff_min_closedWalk`, `charNumber_eq_iff_min_simpleCycle`, `characteristicSequenceConjecture_iff_discreteCoveringConjecture`, `remark36_swapZeroTwo`, `fourCycle36`, `remark36_fourCycleWithoutHull`, `charSeq_finRotate`, `stefanPerm`, `charSeq_stefanPerm`, `characteristicSequence_le_of_le_five` |

See [Formalization Notes](#formalization-notes) for source-errata verification.

## Formalization Notes

All compiled definitions, theorems, propositions, lemmas, remarks, and examples in Yihan Wang, *On an existence problem of periodic points in intervals whose images cover themselves* (`arXiv:2205.07225v1`, `main.tex`, including Figures `example2.3.png`, `example2.6.png`, `example2.7.png`, `example2.8.png`, and `example3.5.png`) were formalized faithfully without mathematical counterexamples or statement discrepancies.
