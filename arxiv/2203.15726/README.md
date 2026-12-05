# Scheduling UET-UCT DAGs of Depth Two on Two Processors (`arXiv:2203.15726`)

Lean 4 (`v4.36.0`) formalization of Ruzayn Quaddoura and Gassan Samara,
*"Scheduling UET-UCT DAGs of Depth Two on Two Processors"* (`arXiv:2203.15726`).

All definitions, positive theorems, repairs, and disproofs are verified strictly under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorems.
Because the paper's key depth-two optimality claim (that every DAG of depth two admits an optimal
natural schedule computed by the Section 3 hinge algorithm) is false on weakly connected,
all-positive-degree depth-two DAGs, this formalization proves all sound definitions, depth-two
makespan bounds, time-reversal symmetry, and the complete depth-one bipartite scheduling theory
(with sharp repairs for boundary and parity omissions), commits public disproof theorems for the
refuted depth-two claims, and omits the strictly dependent Section 3 algorithm optimality claim.

## Source & Attribution

- **Title**: *Scheduling UET-UCT DAGs of Depth Two on Two Processors*
- **Author(s)**: Ruzayn Quaddoura, Gassan Samara
- **Copyright**: Copyright © 2022 Ruzayn Quaddoura, Gassan Samara (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.15726 (`arXiv:2203.15726`); DOI: https://doi.org/10.1109/ACIT53391.2021.9677100
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

- **Definition 1 (Section 2)** and **Section 3 Main Result / Scheduling Algorithm** (`arXiv:2203.15726`): irreparably refuted by `Papers.arxiv_2203_15726.refute_optimal_natural_schedule_existence` (via `Papers.arxiv_2203_15726.naturalRefutationDAG_optMakespan` and `Papers.arxiv_2203_15726.naturalRefutationDAG_levelOrdered_makespan_ge_six`), on a 10-vertex weakly connected, all-positive-degree depth-two DAG (`|A| = 4`, `|B| = 3`, `|C| = 3`) whose optimal makespan is `5 = ⌈10/2⌉` while every level-ordered schedule has makespan `≥ 6`; standing-hypothesis non-vacuity is witnessed by `Papers.arxiv_2203_15726.exists_depthTwo_with_naturalSchedule`. In addition, greedy two-phase hinge selection (Section 3) is refuted even on depth-two DAGs that admit an optimal natural schedule by `Papers.arxiv_2203_15726.greedyRefutationDAG_greedy_hinge_suboptimal`.
- **Corollary 9 (Section 3)** and **Corollary 10 (Section 3)** (`arXiv:2203.15726`): literal depth-one makespan characterizations refuted by `Papers.arxiv_2203_15726.corollary9_counterexample_evenB`, `Papers.arxiv_2203_15726.corollary9_counterexample_oddB`, `Papers.arxiv_2203_15726.corollary10_counterexample_evenB`, and `Papers.arxiv_2203_15726.corollary10_counterexample_W1`, and sharply repaired in `Papers.arxiv_2203_15726.corollary9_repaired_full` and `Papers.arxiv_2203_15726.corollary10_repaired_full` (with parallel counterexamples and repairs for Lemma 4, Lemma 3(2), Corollary 7(2), and Corollary 8(2–3) documented in `## Formalization Notes`).

Downstream results not formalized (depend on refuted Definition 1 and Section 3 Main Result / Scheduling Algorithm): optimality and `O(n + m)` correctness claim of the Section 3 depth-two scheduling algorithm (Section 3, Scheduling Algorithm and Complexity; Section 4).

## Formalization Notes

During formalization of `arXiv:2203.15726`, the following discrepancies between literal source
statements and the underlying mathematics were identified, witnessed by counterexamples under
standard Lean axioms, and either sharply repaired (for the depth-one bipartite lemmas and
corollaries) or refuted (for the depth-two optimality claims):

1. **Definition 1 and Section 3 depth-two natural-schedule optimality (Section 2, Definition 1;
   Section 3, Scheduling Algorithm, `arXiv:2203.15726`)**: The paper assumes that every DAG of
   depth two `G = (A ∪ B ∪ C, E)` admits an optimal natural schedule executing `A`, then `B`, then
   `C`, and designs its Section 3 algorithm around computing a reverse natural schedule. Unlike
   depth-one bipartite DAGs (where adjacent-inversion swaps always preserve feasibility and
   makespan, proved in `Papers.arxiv_2203_15726.BipartiteDAG.exists_levelOrdered_same_makespan`),
   depth-two DAGs can strictly benefit from interleaving `A`, `B`, and `C`. On the 10-vertex
   weakly connected, all-positive-degree depth-two DAG `Papers.arxiv_2203_15726.naturalRefutationDAG`
   (`|A| = 4`, `|B| = 3`, `|C| = 3`), an interleaved schedule achieves makespan `5 = ⌈10/2⌉`
   (`Papers.arxiv_2203_15726.naturalRefutationDAG_optMakespan`), whereas every feasible
   level-ordered schedule has makespan at least `6`
   (`Papers.arxiv_2203_15726.naturalRefutationDAG_levelOrdered_makespan_ge_six`), yielding the
   disproof `Papers.arxiv_2203_15726.refute_optimal_natural_schedule_existence`. Furthermore,
   even on depth-two DAGs that admit an optimal natural schedule, greedy `G[B ∪ C]`-first vertical
   hinge selection with `|B| > 3` can pick a hinge whose complement in `B` is completely adjacent
   to `A`, forcing makespan at least `5` instead of `4`
   (`Papers.arxiv_2203_15726.greedyRefutationDAG_greedy_hinge_suboptimal`). The predicate
   `DepthTwoDAG.IsNaturalSchedule` itself is non-vacuously inhabited on weakly connected,
   all-positive-degree depth-two DAGs
   (`Papers.arxiv_2203_15726.exists_depthTwo_with_naturalSchedule`).
2. **Lemma 4 (Section 3, `arXiv:2203.15726`)**: Condition 2 (`∀ w ∈ W, d⁻(w) ≥ |B| - 1`
   and all vertices of negative degree `|B| - 1` share the same neighborhood) holds vacuously when
   `G` is complete bipartite, where zero vertices `b ∈ B` satisfy `d⁺(b) < |W|` rather than
   exactly one. This is witnessed on `K_{2,2}` by
   `Papers.arxiv_2203_15726.lemma4_counterexample` and sharply repaired both unconditionally for
   *at most one* vertex (`Papers.arxiv_2203_15726.lemma4_atMostOne`) and with `¬ G.IsComplete`
   for *exact* uniqueness (`Papers.arxiv_2203_15726.lemma4_repaired`).
3. **Lemma 3, Part 2 (Section 3, `arXiv:2203.15726`)**: The condition
   `∀ b ∈ B, d⁺(b) ≥ |W| - 1` also holds when `G` is complete bipartite, in which case `P₂` is
   idle at *both* `⌈|W|/2⌉` and `⌈|W|/2⌉ + 1` rather than only `⌈|W|/2⌉`. Witnessed on `K_{2,3}`
   by `Papers.arxiv_2203_15726.lemma3_part2_counterexample` and sharply repaired with
   `¬ G.IsComplete` in `Papers.arxiv_2203_15726.lemma3_part2_repaired`.
4. **Corollary 7, Part 2 (Section 3, `arXiv:2203.15726`)**: Inheriting the omission from
   Lemma 4, condition 2a holds on complete bipartite `K_{2,2}` where the vertical left hinge is
   `(i, i)` rather than `(b₀, i)`. Witnessed by
   `Papers.arxiv_2203_15726.corollary7_part2_counterexample` and repaired with `¬ G.IsComplete`
   in `Papers.arxiv_2203_15726.corollary7_part2_repaired`.
5. **Corollary 8, Parts 2 and 3 (Section 3, `arXiv:2203.15726`)**: Part 2 omits
   `¬ G.IsComplete` (witnessed on `K_{2,3}` by
   `Papers.arxiv_2203_15726.corollary8_part2_counterexample` and repaired in
   `Papers.arxiv_2203_15726.corollary8_part2_repaired`). Part 3 omits the existence clause
   (Lemma 3, condition 3a: `∃ w₁ ≠ w₂, N̄_B(w₁) ∩ N̄_B(w₂) ≠ ∅`), so its right-hand side holds even
   on non-complete graphs with horizontal hinge `(i, b₀)` (witnessed on `K_{2,3}` minus one edge
   by `Papers.arxiv_2203_15726.corollary8_part3_counterexample` and repaired in
   `Papers.arxiv_2203_15726.corollary8_part3_repaired`).
6. **Corollary 9 (Section 3, `arXiv:2203.15726`)**: The literal characterization of
   `C_max*(G) = ⌈|B ∪ W|/2⌉` for even `|W|` misses two cases: (a) when two sinks `w₁ ≠ w₂` have
   *equal* neighborhoods `N⁻(w₁) = N⁻(w₂)` of size `≤ |B| - 2`, a full vertical hinge still
   exists (witnessed on a connected all-positive-degree `4 × 4` bipartite DAG by
   `Papers.arxiv_2203_15726.corollary9_counterexample_evenB`), because negating Lemma 4(2)
   permits `d⁻(w₁) ≤ |B| - 2`; and (b) when `|B|` is odd, `|B ∪ W|` is odd so a single idle slot
   is absorbed into `⌈|B ∪ W|/2⌉` whenever `G` is not complete (witnessed on `3 × 2` by
   `Papers.arxiv_2203_15726.corollary9_counterexample_oddB`). Sharp characterizations are proved
   for even `|B|` in `Papers.arxiv_2203_15726.corollary9_repaired_evenB` and for all nonempty
   `B` in `Papers.arxiv_2203_15726.corollary9_repaired_full`.
7. **Corollary 10 (Section 3, `arXiv:2203.15726`)**: The literal condition characterizes
   full horizontal hinges (`P₄` in `Gᶜ`), which coincides with `C_max*(G) = ⌈|B ∪ W|/2⌉` precisely
   when `|W| ≥ 3` is odd and `|B| ≥ 3` is odd
   (`Papers.arxiv_2203_15726.corollary10_repaired_oddB`). When `|B|` is even (`|B ∪ W|` odd),
   any non-complete graph achieves `⌈|B ∪ W|/2⌉` (witnessed on `2 × 3` by
   `Papers.arxiv_2203_15726.corollary10_counterexample_evenB`), and when `|W| = 1` with `|B| ≥ 3`
   odd, two non-neighbors of the unique sink suffice (witnessed on `3 × 1` by
   `Papers.arxiv_2203_15726.corollary10_counterexample_W1`). The complete characterization for
   all odd `|W| ≥ 1` and all nonempty `B` is proved in
   `Papers.arxiv_2203_15726.corollary10_repaired_full`.

## Module Overview

- `Papers/arxiv_2203_15726.lean`: root export module.
- `Papers/arxiv_2203_15726/Defs.lean`: two-processor UET-UCT schedules, feasibility, makespan,
  optimality, time-reversal symmetry, depth-one bipartite DAGs, depth-two DAGs, and bridges to
  `Mathlib.Combinatorics.Digraph.Basic` (`Digraph`),
  `CslibFrontier.Foundations.Combinatorics.Digraph.Layered` (`Cslib.LayeredDigraph`), and
  `CslibFrontier.Algorithms.Lean.Scheduling.Precedence`
  (`Cslib.Algorithms.Lean.Scheduling.Precedence.IsFeasible`, `makespan`, `sum_le_mul_makespan`).
- `Papers/arxiv_2203_15726/DepthOneCombinatorics.lean`: Lemmas 4–6 (`lemma4_counterexample`,
  `lemma4_atMostOne`, `lemma4_repaired`, `lemma5`, `lemma6`) and full vertical/horizontal hinge
  combinatorial equivalences.
- `Papers/arxiv_2203_15726/DepthOneScheduling.lean`: level-ordered optimality for depth-one
  bipartite DAGs (`BipartiteDAG.exists_levelOrdered_same_makespan`), constructive optimal
  schedules for all hinge cases, and matching exact makespan lower bounds.
- `Papers/arxiv_2203_15726/DepthOneHinges.lean`: unconditional proofs of Lemmas 2–3 and
  Corollaries 7–10 (with counterexamples and sharp repairs) and the complete depth-one optimal
  makespan dichotomy (`BipartiteDAG.optMakespan_eq_ceil_half_or_succ`).
- `Papers/arxiv_2203_15726/DepthTwo.lean`: Section 2 makespan bounds
  (`DepthTwoDAG.optMakespan_bounds`, `DepthTwoDAG.upper_bound_tight`) and the formal refutations
  of optimal natural schedule existence and greedy two-phase hinge selection
  (`refute_optimal_natural_schedule_existence`, `greedyRefutationDAG_greedy_hinge_suboptimal`)
  with non-vacuity witness (`exists_depthTwo_with_naturalSchedule`).
