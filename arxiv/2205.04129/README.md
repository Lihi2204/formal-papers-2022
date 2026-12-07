# Reusing Comparator Networks in Pseudo-Boolean Encodings (`arXiv:2205.04129`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of all mathematical definitions, algorithms, theorems, claims,
and worked examples in Sections 2 and 3 of *Reusing Comparator Networks in Pseudo-Boolean
Encodings* by Michał Karpiński and Marek Piotrów (`arXiv:2205.04129`), proved unconditionally
under standard Lean axioms. Section 4 (*Experimental Evaluation*, `main.tex:720-820`) reports
empirical solver benchmarks on the PB16 suite and contains no mathematical theorems.

## Source & Attribution

- **Title**: *Reusing Comparator Networks in Pseudo-Boolean Encodings*
- **Author(s)**: Michał Karpiński, Marek Piotrów
- **Copyright**: \Copyright{Micha\l~Karpi\'nski and Marek~Piotr\'ow}
- **Source**: https://arxiv.org/abs/2205.04129 (`arXiv:2205.04129`); DOI: https://doi.org/10.1109/ICTAI56018.2022.00117
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2205_04129` and are re-exported from
`Papers/arxiv_2205_04129.lean`.

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2205_04129/Defs.lean` | Globally ordered Boolean literal sequences (`BoolSeq`, Definition 1), binary sequences and top-`k` sortedness (`BinSeq`, `IsSorted`, `IsTopKSorted`, Definition 2), comparator networks and `m`-mergers (`Comparator`, `ComparatorNetwork`, `IsMMerger`, `FourWayMergerFamily`, Definition 3). |
| `Papers/arxiv_2205_04129/ComparatorNetworks.lean` | Direct selection network CNF clauses and counts (`directSelectorClauses`), concrete comparator-network `m`-merger (`selectTopKNet`, `concreteFourWayMergerFamily`), Algorithm 1 (`multiWayMerge`), step length-order preservation, top-`k` sortedness and permutation correctness, and the 4-Way Merge Selection Network (`fourWaySelect`). |
| `Papers/arxiv_2205_04129/MixedRadix.lean` | Mixed radix bases (`MixedRadixBase`), canonical digit decomposition, carry subsequence extraction (`carrySubseq`), interconnected sorting-network chain correctness (`mixedRadixChain_lt_iff`, `mixedRadixChain_wire_false_iff`), and the worked PB-encoding and sorter-reuse examples. |
| `Papers/arxiv_2205_04129/NPHardness.lean` | Exact 1-to-1 optimization correspondence on `TauCeti.UniformHypergraph 3 V` (`hypergraphMaxMatching_iff_optimalCover`), polynomial-time reductions `Cslib.Complexity.ThreeExactCover ≤_p ThreeUniformHypergraphMatching ≤_p BooleanSequenceCoverDecision`, and Turing-machine NP-hardness (`booleanSequenceCover_npHard`). |
| `Papers/arxiv_2205_04129/GreedyApproximation.lean` | Relational and executable formulations of Algorithm 2 (`IsGreedyTrace`, `IsGreedyOutput`, `greedyBooleanSequenceCover`), tightness family for `M ≥ 2` (`theorem_main_tight_family`), cover-position partition Claims 1–3, the Claim 3 lower-bound counterexample, and Theorem 3 (`theorem_main`). |

## Source-to-Lean Correspondence

| Compiled source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2205_04129` |
| :--- | :--- |
| Definition 1 (, L202–L217) | `BoolSeq`, `BoolSeq.length`, `BoolSeq.count`, `BoolSeq.IsSubseq`, `BoolSeq.sub`, `MutuallyDisjointIn`, `seqSetLen`, `IsOptimalCover` |
| Definition 2 (, L219–L226) | `BinSeq`, `IsSorted`, `IsTopKSorted`, `isTopKSorted_iff_paper` |
| Direct selector clauses & Example `(6, 3)` / Remark `(n, n)` (L258–L268, L296–L300) | `directSelectorClauses`, `directSelectorClauses_card`, `directSelectorClauses_card_6_3`, `directSelectorClauses_card_full`, `directSelectorSat_iff` |
| Definition 3 (, L276–L281) | `Comparator`, `ComparatorNetwork`, `IsMMerger`, `selectTopKNet_isMMerger` |
| 4-Way Merge Selection Network & Example `(18, 6)` (L283–L294, L302–L310) | `fourWaySelect`, `fourWaySelect_spec`, `fourWaySelect_example_18_6` |
| Algorithm 1 (, L358–L392) & Theorem (L394–L404) | `skipIndex`, `chunkFour`, `multiWayMergeStep`, `multiWayMerge`, `multiWayMergeStep_lengths_antitone`, `multiWayMerge_isTopKSorted`, `multiWayMerge_perm`, `multiWayMerge_concrete_spec` |
| Mixed radix system, carry lemma & worked examples (L414–L520) | `MixedRadixBase`, `mixedRadix_example_164`, `carrySubseq_spec`, `mixedRadixChain_lt_iff`, `mixedRadixChain_wire_false_iff`, `example_mixedRadix_psi`, `example_reuse_sorter` |
| Theorem 2 (, L554–L577) | `hypergraphMaxMatching_iff_optimalCover`, `threeUniformHypergraphMatching_npHard`, `polyTimeReducible_threeUniformHypergraphMatching_booleanSequenceCover`, `booleanSequenceCover_npHard`, `booleanSequenceCoverDecision_nonvacuity` |
| Algorithm 2 (, L584–L600) | `IsGreedyTrace`, `IsGreedyOutput`, `greedyBooleanSequenceCover`, `IsGreedyOutput.subset`, `IsGreedyOutput.mutuallyDisjointIn`, `greedyBooleanSequenceCover_isGreedyOutput` |
| Theorem 3 (, L608–L716) & Claims 1–3 (L677–L695) | `theorem_main_tight_family`, `theorem_main_exists`, `CoverAssignment`, `exists_coverAssignment`, `greedy_partition_nonempty`, `greedy_partition_length_le`, `greedy_partition_card_le`, `booleanSequenceCover_greedy_approx_sq`, `booleanSequenceCover_greedy_approx`, `theorem_main` |

## Upstream Dependencies Reused

- `CslibFrontier.Computability.Complexity.Problems.ThreeExactCover`: `Cslib.Complexity.ThreeExactCover`, `Cslib.Complexity.ThreeExactCover_npHard`, `Cslib.Complexity.encNatSetList`
- `CslibFrontier.Computability.Complexity.Reduction`: `Cslib.Complexity.NPHard`, `Cslib.Complexity.PolyTimeReducible`
- `CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.*` & `CslibFrontier.Tactic.PolyTime`: `Turing.MultiTapeTM.ComputableInPolyTime` (`insertionSortWithInput`, `eraseDupsByWithInput`, `decide_nodup`, `binary_div'`, `binary_mod'`, `binary_mul`, `binary_le`, `decide_mem`)
- `TauCeti.Combinatorics.Hypergraph.Basic`: `TauCeti.UniformHypergraph`

## Formalization Notes

- **Claim 3 lower bound (`main.tex:692`, `arXiv:2205.04129`)**: In the proof of Theorem 3, Claim 3 states $1 \le |O_i| \le |\bar{s}_i|$ for every $1 \le i \le |S'|$. The lower bound $1 \le |O_i|$ does not hold in general: on $\bar{d} = \langle 0, 1, 2, 3 \rangle$ with $S = \{\langle 0, 1 \rangle, \langle 2 \rangle, \langle 1, 2 \rangle, \langle 0, 3 \rangle\}$, the greedy run $S' = \{\langle 0, 1 \rangle, \langle 2 \rangle\}$ and optimal cover $O = \{\langle 1, 2 \rangle, \langle 0, 3 \rangle\}$ satisfy all hypotheses of Theorem 3, yet every cover-position assignment `(g_{S'}, g_O)` yields $O_2 = \emptyset$ (`|O_2| = 0`), because both sequences in $O$ already intersect $g_{S'}(1)$. This is formally proved under standard Lean axioms in `Papers.arxiv_2205_04129.claim3_lower_bound_counterexample`. Only the upper bound $|O_i| \le |\bar{s}_i|$ (`Papers.arxiv_2205_04129.greedy_partition_card_le`) is used in the final chain of inequalities (`main.tex:710-715`), so Theorem 3 (`Papers.arxiv_2205_04129.theorem_main`) holds unconditionally as stated.
