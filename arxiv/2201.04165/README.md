# Approximating Subset Sum Ratio via Partition Computations (`arXiv:2201.04165`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Approximating Subset Sum Ratio via Partition Computations* by
Giannis Alonistiotis, Antonis Antonopoulos, Nikolaos Melissinos, Aris Pagourtzis,
Stavros Petsalakis, and Manolis Vasilakis (`arXiv:2201.04165`).

All definitions, lemmas, algorithms, concrete Partition solvers, and Section 5 complexity bounds
are formalized and proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s and zero megatheorems.

## Source & Attribution

- **Title**: *Approximating Subset Sum Ratio via Partition Computations*
- **Author(s)**: Giannis Alonistiotis, Antonis Antonopoulos, Nikolaos Melissinos, Aris Pagourtzis, Stavros Petsalakis, Manolis Vasilakis
- **Copyright**: Copyright © 2022 Giannis Alonistiotis, Antonis Antonopoulos, Nikolaos Melissinos, Aris Pagourtzis, Stavros Petsalakis, Manolis Vasilakis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.04165 (`arXiv:2201.04165`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

All declarations live in `namespace Papers.arxiv_2201_04165` and are re-exported by
`Papers/arxiv_2201_04165.lean`:

- **`Papers/arxiv_2201_04165/Defs.lean`**: Core definitions and API for subset sums (`setSum`),
  the Subset Sum Ratio objective (`subsetSumRatio`), feasible and optimal unconstrained/constrained
  pairs (`IsValidSSRPair`, `IsConstrainedSSRPair`, `IsOptSSR`, `IsOptConstrainedSSR`) with
  existence proofs (`exists_isOptSSR`, `exists_isOptConstrainedSSR`), large/small partitions
  `L(S, ε)` and `M(S, ε)` (`largeElems`, `smallElems`), exact and approximate `Partition`
  (Definitions 1–2: `IsOptPartition`, `optPartitionSum`, `IsApproxPartition`), and the reduced
  error margin `ε' = ε / (2 + ε)` (`epsPrime`, `one_add_div_one_sub_le_iff`).
- **`Papers/arxiv_2201_04165/Bins.lean`**: Bins of width `l = ε² · a_n` (`binWidth`, `binIndex`),
  Lemma 1 (`lem_two_sets_one_bin`), the exact cardinality bounds `2 ^ |L| ≤ n / ε²`
  (`card_powerset_largeElems_le`) and `|L| ≤ log₂(n / ε²)` (`card_largeElems_le_logb`), and the
  early-terminating `TimeM ℕ` bin-filling collision detector (`findBinCollisionM`) with correctness
  (`findBinCollisionM_spec`) and `O(n / ε²)` step bound (`findBinCollisionM_largeElems_time_le`).
- **`Papers/arxiv_2201_04165/Approximation.lean`**: Lemma 2 (`lem_large_apx`), `Θ(n)` prefix-sum
  table (`buildPrefixSumTableM`), greedy small-element addition (`addSmallElems`) using
  `Cslib.Algorithms.Lean.lowerBound` and `Cslib.Query.lowerBoundQ` (`smallPrefixIdx`,
  `smallPrefixIdxQ`, `smallPrefixIdx_spec`, `countQueries_smallPrefixIdxQ_le`), Lemma 3
  (`lem_general`), Algorithm 1 (`constrainedSSR`, `constrainedSSR_correct`), and Algorithm 2
  (`ssr`, `ssr_correct`).
- **`Papers/arxiv_2201_04165/PartitionSolvers.lean`**: Two unconditionally verified Partition
  solvers instantiating the framework:
  1. Horowitz–Sahni Meet-in-the-Middle exact `Partition` (`meetInTheMiddlePartition`,
     `meetInTheMiddlePartition_isOpt`) using `Cslib.Query.mergeSort` and a `TimeM ℕ` two-pointer
     scan (`twoPointerScanM`), with exact cost bound `O(2^(|X|/2) · |X|)`
     (`meetInTheMiddleCost_le`);
  2. Approximate `Partition` (`knapsackApproxPartition`, `knapsackApproxPartition_isApprox`) built
     directly from `Cslib.Algorithms.Lean.Knapsack.fptas`;
  together with unconditional end-to-end instantiations `ssrExact` (`ssrExact_correct`) and
  `ssrApprox` (`ssrApprox_correct`).
- **`Papers/arxiv_2201_04165/Complexity.lean`**: Explicit operation-count model
  (`constrainedSSRCost`, `ssrTotalCost`), `log₂(1 + √2) < 1.3` (`logb_two_one_add_sqrt_two_lt`),
  the Binomial Theorem bound (`mitm_binomial_sum_le`, `mitm_pow_logb_le`,
  `mitm_all_large_subsets_cost_le`), unconditional total complexity
  `O((n^2.3 / ε^2.6) · log₂(n / ε²))` for `ssrExact` (`ssrExact_totalCost_le`), the general
  parametric Partition reduction bound (`ssrTotalCost_of_partition_bound`), explicit complexity
  transfers for Kellerer et al. [2003] (`kellerer_transfer_le`) and Bringmann–Nakos [SODA 2021,
  Theorem 5.1] (`bringmannNakos_transfer_le`), dominance over non-Partition overhead
  (`totalBounds_dominate_overhead`), the unconditional `O((n + 1 / ε)^c)` bound with
  `c = 4.95 < 5` (`totalBoundExact_le_rpow_lt_five`, `ssrExact_complexity_exponent_lt_five`), and
  a concrete intended-domain joint non-vacuity witness (`witness_intended_domain_ssr`).

## Upstream Libraries Reused

- `Cslib.Algorithms.Lean.TimeM` (`TimeM`, `TimeM.tick`): step-count tracking for prefix-sum
  construction, bin-filling collision search, and the Meet-in-the-Middle two-pointer scan.
- `Cslib.Algorithms.Lean.Query.Sort.Merge.{Defs,Lemmas}` (`Cslib.Query.mergeSort`,
  `Cslib.Query.mergeSort_perm`, `Cslib.Query.mergeSort_sorted`,
  `Cslib.Query.mergeSort_countQueries_le`): sorting half-subset sums with verified comparison
  bounds in Meet-in-the-Middle Partition.
- `CslibFrontier.Algorithms.Lean.Query.BinarySearch` (`Cslib.Algorithms.Lean.lowerBound`,
  `Cslib.Algorithms.Lean.lowerBound_spec`, `Cslib.Query.lowerBoundQ`,
  `Cslib.Query.countQueries_lowerBoundQ_le`): binary search on prefix sums for adding small
  elements in `⌊log₂(|M| + 1)⌋ + 1 ≤ ⌊log₂ n⌋ + 1` threshold probes.
- `CslibFrontier.Algorithms.Lean.Knapsack.FPTAS` (`Cslib.Algorithms.Lean.Knapsack.fptas`,
  `fptas_sublist`, `sum_map_fst_fptas_le`, `one_sub_mul_value_le_fptas`): concrete approximate
  Partition solver.

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2201_04165.*`) |
| :--- | :--- |
| SSR objective (`L137–141`) | `subsetSumRatio`, `IsValidSSRPair`, `IsOptSSR` |
| `L(S, ε)`, `M(S, ε)` (`L201–210`) | `largeElems`, `smallElems` |
| Definition 1 (`\Part`, `L214–217`) | `IsOptPartition`, `optPartitionSum`, `partComplement` |
| Definition 2 (Approx. `\Part`, `L219–222`) | `IsApproxPartition` |
| Algorithm 1 (`alg:outline`, `L248–272`) | `constrainedSSR`, `constrainedSSR_correct` |
| Lemma 1 (`lem:two_sets_one_bin`, `L295–330`) | `lem_two_sets_one_bin` |
| `2^\|L\| ≤ n / ε²`, `\|L\| ≤ log₂(n / ε²)` (`L265, 380–382`) | `card_powerset_largeElems_le`, `card_largeElems_le_logb` |
| Lemma 2 (`lem:large_apx`, `L338–358`) | `lem_large_apx` |
| Lemma 3 (`lem:general`, `L385–506`) | `lem_general` |
| Adding small elements via binary search (`L508–515`) | `smallPrefixIdx`, `smallPrefixIdxQ`, `addSmallElems`, `smallPrefixIdx_spec`, `countQueries_smallPrefixIdxQ_le` |
| Algorithm 2 (`alg:final`, `L537–549`) | `ssr`, `ssr_correct`, `ssrExact`, `ssrApprox` |
| Exact Partition / Meet-in-the-Middle (`L573–599`) | `meetInTheMiddlePartition`, `meetInTheMiddlePartition_isOpt`, `meetInTheMiddleCost_le`, `logb_two_one_add_sqrt_two_lt`, `mitm_binomial_sum_le`, `mitm_pow_logb_le`, `mitm_all_large_subsets_cost_le`, `ssrExact_totalCost_le` |
| Approx. Partition `ε'` & transfers (`L601–640`) | `epsPrime`, `one_add_div_one_sub_le_iff`, `one_div_epsPrime`, `ssrTotalCost_of_partition_bound`, `kellerer_transfer_le`, `bringmannNakos_transfer_le` |
| Total complexity & `c < 5` (`L114–115, 642–664`) | `totalBoundMin`, `totalBounds_dominate_overhead`, `totalBoundExact_le_rpow_lt_five`, `ssrExact_complexity_exponent_lt_five` |

## Formalization Notes

1. **Intermediate step in Case 2.a of Lemma 3 (`main.tex:460–462`, `arXiv:2201.04165`)**:
   Lemma 3 itself (`Papers.arxiv_2201_04165.lem_general`) holds unconditionally as stated, with
   no additional hypotheses. Inside the proof of Case 2.a (`main.tex:460–462`), the text assumes
   `Σ(L₁*) + Σ(M) ≤ Σ(L₂*)` and concludes `L₁* = L*_p` and `L₂* = L̄*_p` (where `(L*_p, L̄*_p)` is
   an optimal Partition of `L* = L₁* ∪ L₂*`). This intermediate equality can fail when the optimal
   Partition of `L*` satisfies `Σ(L*_p) + Σ(M) > Σ(L̄*_p)`. A compiling witness is provided in
   `Papers.arxiv_2201_04165.case2a_partition_equality_counterexample`: on
   `A = {4, 5, 6, 18, 21}` with `ε = 1/5`, all `16` subsets of `L = {5, 6, 18, 21}` have pairwise
   distinct integer sums (separated by at least `1 > 21/25 = ε² · 21 = l`), the pair
   `(S₁*, S₂*) = ({4, 5, 18}, {6, 21})` achieves the optimal ratio `27 / 27 = 1` with
   `Σ(L₁*) + Σ(M) = 23 + 4 = 27 ≤ 27 = Σ(L₂*)`, yet `Σ(L₁*) = 23 < 24 = optPartitionSum L*`
   (achieved by `L*_p = {6, 18}`). Splitting directly on `Σ(L̄*_p) ≤ Σ(L*_p) + Σ(M)` versus
   `Σ(L*_p) + Σ(M) < Σ(L̄*_p)` closes the proof cleanly without changing the statement of Lemma 3.
2. **Complexity-model scope (`main.tex:556–652`)**:
   For exact Partition, the Meet-in-the-Middle algorithm (`meetInTheMiddlePartition`) is implemented
   and verified unconditionally, with its step/comparison count (`meetInTheMiddleCost`) integrated
   into `ssrTotalCost` to prove both the `O((n^2.3 / ε^2.6) · log₂(n / ε²))` bound
   (`ssrExact_totalCost_le`) and the headline `O((n + 1 / ε)^c)` bound with `c = 4.95 < 5`
   (`ssrExact_complexity_exponent_lt_five`). For the cited external approximate Partition schemes
   of Kellerer et al. [2003] and Bringmann–Nakos [SODA 2021, Theorem 5.1], the formalization proves
   the general Partition-to-SSR cost reduction (`ssrTotalCost_of_partition_bound`) together with the
   explicit algebraic complexity transfers (`kellerer_transfer_le`, `bringmannNakos_transfer_le`),
   and additionally instantiates the approximate Partition interface concretely via
   `Cslib.Algorithms.Lean.Knapsack.fptas` (`knapsackApproxPartition`).
