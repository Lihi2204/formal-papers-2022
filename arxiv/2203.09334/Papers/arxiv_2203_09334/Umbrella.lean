module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eldon Chung, Kasper Green Larsen, "Stronger
   3SUM-Indexing Lower Bounds", arXiv:2203.09334, https://arxiv.org/abs/2203.09334, DOI:
   https://doi.org/10.1137/1.9781611977554.ch19. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_09334.Defs
public import Papers.arxiv_2203_09334.SumsetIndependence
public import Papers.arxiv_2203_09334.BoundaryCounterexamples
public import Papers.arxiv_2203_09334.ButterflyReduction
public import Papers.arxiv_2203_09334.LopsidedReduction
public import Papers.arxiv_2203_09334.NonAdaptiveLowerBound
public import Papers.arxiv_2203_09334.BitProbeLowerBound

/-!
# Stronger $3\mathrm{SUM}$-Indexing Lower Bounds

This umbrella module exports the Lean 4 formalization of Eldon Chung and Kasper Green Larsen,
*Stronger 3SUM-Indexing Lower Bounds* (`arXiv:2203.09334`, DOI `10.1137/1.9781611977554.ch19`),
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside
`namespace Papers.arxiv_2203_09334`:

* `Papers.arxiv_2203_09334.Defs`: Definition 1 (`ThreeSumInput`, `threeSumIndexing`), 1-to-1
  recalls of Definitions 2–3 (`ButterflyEdge`, `IsButterflyWalk`, `butterflyReachability`) and
  Lemmas 1, 2, and 4 (`butterfly_reachability_lower_bound`, `blocked_lsd_lower_bound`,
  `girth_bound_of_two_lt_averageDegree`), fine-grained $3\mathrm{SUM}$-Indexing Conjectures 1–3
  (`ThreeSumIndexingConjectureA`, `ThreeSumIndexingConjectureB`, `ThreeSumIndexingConjectureC`) and
  their implication chain (`threeSumIndexingConjectureB_of_conjectureC`,
  `threeSumIndexingConjectureA_of_conjectureB`, `threeSumIndexingConjectureA_of_conjectureC`), and
  carry-free cyclic/XOR padding combinators (`padZModThreeSumInput`, `padXorThreeSumInput`).
* `Papers.arxiv_2203_09334.SumsetIndependence`: Lemma 3
  (`exists_probabilityMeasure_threeSumIndexing_indep`) establishing mutual independence and exact
  `1 / 2` marginals of $3\mathrm{SUM}$-Indexing answers on any query set `Q ⊆ G` of size `|Q| ≤ n`
  when `2 * n ^ 2 ≤ |G|`.
* `Papers.arxiv_2203_09334.BoundaryCounterexamples`: explicit cell-probe schemes and sharpness
  theorems (`not_nonAdaptive_threeSum_lowerBound_without_space_ge_n`,
  `not_adaptive_threeSum_lowerBound_without_space_ge_n`,
  `not_smallUniverse_threeSum_lowerBound_without_space_ge_n`,
  `not_threeSum_lowerBound_without_card_lowerBound`,
  `not_unrestricted_twoBitProbe_linear_space`) witnessing the parameter regimes of Theorems 1–3 and
  Theorem 5.
* `Papers.arxiv_2203_09334.ButterflyReduction`: Theorem 2 (`adaptive_threeSum_zmod_lower_bound`,
  `adaptive_threeSum_xor_lower_bound`), proving adaptive `Ω(log n / log(S w / n))` cell-probe lower
  bounds via a 5-block reduction from Butterfly reachability.
* `Papers.arxiv_2203_09334.LopsidedReduction`: Theorem 3
  (`smallUniverse_threeSum_zmod_lower_bound`, `smallUniverse_threeSum_xor_lower_bound`), proving
  adaptive `Ω(log n / log(S w / n))` lower bounds on small universes of size `Ω(n ^ (1 + δ))` via
  grouped reductions from Blocked Lopsided Set Disjointness.
* `Papers.arxiv_2203_09334.NonAdaptiveLowerBound`: Theorem 4 (`nonAdaptive_threeSum_lower_bound`)
  and Theorem 1 (`nonAdaptive_threeSum_previous_lower_bound`) for non-adaptive cell-probe schemes
  via cell sampling and Lemma 3.
* `Papers.arxiv_2203_09334.BitProbeLowerBound`: Theorem 5
  (`twoBitProbe_threeSum_linear_space_lower_bound`), proving `S ≥ |G| / 25` for non-adaptive
  `2`-bit-probe $3\mathrm{SUM}$-Indexing schemes via 2-bit truth-table classification and Lemma 4.

## Main definitions

* `Papers.arxiv_2203_09334.ThreeSumInput`, `Papers.arxiv_2203_09334.threeSumIndexing`:
  two-set $3\mathrm{SUM}$-Indexing (Definition 1).
* `Papers.arxiv_2203_09334.ButterflyEdge`, `Papers.arxiv_2203_09334.butterflyReachability`:
  Butterfly graph edges and reachability queries (Definitions 2 and 3).
* `Papers.arxiv_2203_09334.IsThreeSumIndexingScheme`,
  `Papers.arxiv_2203_09334.ThreeSumIndexingConjectureA`,
  `Papers.arxiv_2203_09334.ThreeSumIndexingConjectureB`,
  `Papers.arxiv_2203_09334.ThreeSumIndexingConjectureC`: fine-grained $3\mathrm{SUM}$-Indexing
  conjectures (Conjectures 1–3).

## Main results

* `Papers.arxiv_2203_09334.nonAdaptive_threeSum_previous_lower_bound`: Theorem 1.
* `Papers.arxiv_2203_09334.adaptive_threeSum_zmod_lower_bound`,
  `Papers.arxiv_2203_09334.adaptive_threeSum_xor_lower_bound`: Theorem 2.
* `Papers.arxiv_2203_09334.smallUniverse_threeSum_zmod_lower_bound`,
  `Papers.arxiv_2203_09334.smallUniverse_threeSum_xor_lower_bound`: Theorem 3.
* `Papers.arxiv_2203_09334.nonAdaptive_threeSum_lower_bound`: Theorem 4.
* `Papers.arxiv_2203_09334.twoBitProbe_threeSum_linear_space_lower_bound`: Theorem 5.
* `Papers.arxiv_2203_09334.butterfly_reachability_lower_bound`,
  `Papers.arxiv_2203_09334.blocked_lsd_lower_bound`,
  `Papers.arxiv_2203_09334.exists_probabilityMeasure_threeSumIndexing_indep`,
  `Papers.arxiv_2203_09334.girth_bound_of_two_lt_averageDegree`: Lemmas 1–4.

## References

* Eldon Chung and Kasper Green Larsen, *Stronger 3SUM-Indexing Lower Bounds* (2023), Proceedings of
  the 2023 Annual ACM-SIAM Symposium on Discrete Algorithms (SODA), 444–455,
  doi:10.1137/1.9781611977554.ch19, `arXiv:2203.09334`.
-/

public section

namespace Papers.arxiv_2203_09334

end Papers.arxiv_2203_09334
