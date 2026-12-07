# First Order Logic on Pathwidth Revisited Again

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

> Michael Lampis, *"First Order Logic on Pathwidth Revisited Again"*, arXiv:2210.09899
> (`https://arxiv.org/abs/2210.09899`), DOI: `https://doi.org/10.46298/lmcs-22(2:26)2026`
> (*Logical Methods in Computer Science*, Vol. 22, Issue 2, 2026).

Every definition, observation, lemma, and theorem of arXiv:2210.09899 is formalized in
`namespace Papers.arxiv_2210_09899` and verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), including explicit deterministic multi-tape Turing machine
time-complexity certificates for constructive pathwidth approximation, interval-peeling
path-decomposition normalization, irrelevant-ring degree reduction, bounded-degree first-order
model checking, and the headline elementary fixed-parameter tractability theorem (`Theorem 1`).

## Shared Library Foundations

The formalization builds on `Mathlib.ModelTheory.Graph`, `CslibFrontier` (`quantifierRank`,
`Cslib.Complexity.FPT`, `Cslib.Complexity.Graph`, and `Turing.MultiTapeTM.ComputableInPolyTime`),
`PaperLib.Combinatorics.StructuralDecomposition.Pathwidth`, and two reusable `PaperLib` modules:

* `PaperLib.Computability.Complexity.ElementaryFPT`: iterated exponential towers (`expTower`),
  elementarily bounded functions (`IsElementaryBounded`), unary tower padding on multi-tape Turing
  machines (`exists_computableInO_expTower_pad`), and the complexity class `ElementaryFPT`.
* `PaperLib.Combinatorics.SimpleGraph.IntervalPeeling`: greedy interval-chain peeling producing a
  `(2 * p)`-ranking of any interval graph of clique size at most `p` with at most `2` overlapping
  neighbors per strictly higher rank (`peelIntervalRankingList_spec`,
  `exists_isLowForwardIntervalRanking`, `exists_normalized_ranked_pathDecomposition`).

## Module and Result Map

| Source section & label (`fopathwidth.tex`) | Module | Key declarations (`Papers.arxiv_2210_09899.*`) |
| :--- | :--- | :--- |
| §2 Preliminaries (`def:kterm`, `lem:iso1`, towers) | `TerminalLogic.lean` | `tow`, `IsElementary`, `TerminalGraph`, `terminalSet`, `nonterminalSet`, `quantifierCount`, `models`, `modelsSentence`, `IsTerminalIso`, `models_iff_of_isTerminalIso` |
| §3 Identical sets & `r`-similarity (`def:id`, `lem:isomorphic`, `def:similar`, `obs:easy`, `lem:sameN`) | `TerminalLogic.lean` / `Similarity.lean` | `AreIdenticalSets`, `models_induce_compl_iff_of_pairwise_identical`, `IsNonterminalInternalWalk`, `nonterminalReachSet`, `nonterminalBallSet`, `IsRSimilar`, `IsRSimilar.mono`, `models_iff_of_isRSimilar_equiv`, `models_iff_of_same_carrier_isRSimilar`, `models_snoc_iff_of_isRSimilar` |
| §4.1–4.2 Ranked decompositions & block isomorphism (`def:rank`, `lem:normal`, `def:block-iso`, `lem:php1`, `lem:php2`, `lem:pwD`) | `RankedBlocks.lean` | `IsRankedPathDecomp`, `IsNormalizedPathDecomp`, `exists_isNormalizedPathDecomp`, `HasSameRankProfile`, `canonicalBlockMap`, `IsBlockIsomorphic`, `ApproxBlockL`, `approxBlockL_classes_le`, `exists_approxBlockL_pair`, `exists_approxBlockL_family`, `nonterminalBall_subset_block` |
| §4.3 Rewiring & identical rings (`def:rewiring`, `lem:rewire`, `lem:foundid`) | `Rewiring.lean`, `RewireLocality.lean`, `IdenticalRings.lean` | `rewireGraph`, `multiRewireGraph`, `isRSimilar_rewireGraph_section`, `models_rewireGraph_iff`, `models_multiRewireGraph_section_iff`, `foundidCounterGraph`, `not_foundid_without_cut_separation`, `areIdenticalSets_of_rewired_rings`, `areIdenticalSets_of_double_rewire` |
| §4.4 Recursive degree reduction (`def:delta`, Observation, `lem:main`) | `DegreeSplice.lean`, `DegreeReduction.lean` | `pathwidthDelta`, `isElementary_pathwidthDelta`, `isNormalizedPathDecomp_splice`, `exists_smaller_normalized_equiv`, `exists_smaller_normalized_equiv_quantifierCount`, `exists_bounded_degree_equiv` |
| §4.4 Constructive pathwidth approximation & poly-time kernelization | `PathwidthDP.lean`, `PathwidthApproximation.lean`, `PolyTimeState.lean`, `PolyTimeReduction.lean`, `PolyTimeKernel.lean` | `approxBagBound`, `approxPathDecomp`, `isValidBagsBool_approxPathDecomp`, `computableInPolyTime_approxPathDecomp`, `initRankedState`, `reduceDegreeStep`, `kernelizeFromBags`, `kernelizePathwidth`, `kernelizePathwidth_spec`, `computableInPolyTime_kernelizePathwidth` |
| §4.4 Bounded-degree FO evaluation & Theorem 1 (`thm:elem`) | `GraphFormula.lean`, `BoundedDegreeFO.lean`, `ModelChecking.lean` | `GraphFormula`, `GraphSentence`, `GraphFormula.equivBoundedFormula`, `encGraphSentence`, `evalBoundedDegreePad`, `evalBoundedDegreePad_eq_true_iff`, `computableInPolyTime_evalBoundedDegreePad`, `foModelChecking_pathwidth_elementary`, `foModelChecking_pathwidth_elementary_quantifierCount`, `foModelChecking_pathwidth_elementary_formulaLength`, `foModelCheckingDecomp_mem_ElementaryFPT`, `foModelCheckingDecomp_mem_FPT`, `theorem1_nonvacuous_on_path6` |

## Formalization Notes

* **Cut separation in Lemma 4.13 (, `fopathwidth.tex:1369–1381`,
  arXiv:2210.09899):** Lemma  considers two `R`-block-isomorphic sections
  `[s₁, s₁ + R]` and `[s₂, s₂ + R]` inside a normalized path decomposition where every non-terminal
  appears in at most `Δ` bags, together with indices `j₁, j₂ ∈ {0, ..., R - 1}` satisfying
  `j₁ < j₂`, and concludes that after rewiring `(s₁ + j₁, s₁ + j₂)` and `(s₂ + j₁, s₂ + j₂)` the
  disconnected ring sets `C₁` and `C₂` are identical (`AreIdenticalSets`). When `Δ ≥ 2` and
  `j₁ < j₂ < j₁ + 2 * Δ - 1`, a single non-terminal vertex `w` can simultaneously belong to
  `X(s₁ + j₁) \ T` and `X(s₁ + j₂) \ T`; by the definition of `C₁ = M₁ ∪ (X(s₁ + j₂) \ T)` such a
  vertex `w` belongs to `C₁`, whereas the first rewiring rule retains edges between
  `X(s₁ + j₁) \ T` and the left exterior `V₁`, leaving an edge between `C₁` and `V₁` (and thus
  between `C₁` and `C₂` if `w`'s counterpart has an edge entering `V \ (T ∪ C₁ ∪ C₂)`). The public
  theorem `Papers.arxiv_2210_09899.not_foundid_without_cut_separation` (paired with the joint
  hypothesis check `Papers.arxiv_2210_09899.foundid_counterexample_hypotheses` on the 5-vertex
  graph `foundidCounterGraph` with `Δ = 2`, `R = 2`, `j₁ = 0`, `j₂ = 1`, verified under standard
  Lean axioms) exhibits this boundary case. Adding the cut-separation condition
  `j₁ + 2 * Δ ≤ j₂ + 1` (which simplifies to `j₁ < j₂` when `Δ = 1`) guarantees disjointness of
  `X(s_c + j₁) \ T` and `X(s_c + j₂) \ T` and yields `Papers.arxiv_2210_09899.areIdenticalSets_of_rewired_rings`
  and `Papers.arxiv_2210_09899.areIdenticalSets_of_double_rewire`. Every invocation in the proof
  of Lemma  (`fopathwidth.tex:1556–1571`) already enforces `j₁ + 6 * L < j₂` with
  `L ≥ Δ`, so all downstream results hold unchanged in full generality.

## Source & Attribution

- **Title**: *First Order Logic on Pathwidth Revisited Again*
- **Author(s)**: Michael Lampis
- **Copyright**: \Copyright{Michael Lampis}
- **Source**: https://arxiv.org/abs/2210.09899 (`arXiv:2210.09899`); DOI: https://doi.org/10.46298/lmcs-22(2:26)2026; Logical Methods in Computer Science, Volume 22, Issue 2 (June 11, 2026) lmcs:12677
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint, including machine-checked multi-tape Turing machine complexity proofs and the boundary condition documented in `## Formalization Notes`. No endorsement by or affiliation with the original authors or copyright holders is implied.
