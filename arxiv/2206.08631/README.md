# On Computing Optimal Linear Diagrams (`arXiv:2206.08631`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Alexander Dobler and Martin Nöllenburg, *"On Computing Optimal Linear Diagrams"* (`arXiv:2206.08631`). Every mathematical definition, lemma, and theorem in the compiled paper is formalized completely and unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, zero custom axioms, and zero megatheorem dependencies.

## Source & Attribution

- **Title**: *On Computing Optimal Linear Diagrams*
- **Author(s)**: Alexander Dobler, Martin Nöllenburg
- **Copyright**: Copyright © 2022 Alexander Dobler, Martin Nöllenburg (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.08631 (`arXiv:2206.08631v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Declarations Used

- **`Cslib`**: `Cslib.Algorithms.Lean.TimeM` (explicit tick-counted time complexity monad for the Burkard–Deineko–Woeginger PQ-tree TSP dynamic program and Theorem 2 algorithm).
- **`CslibFrontier`**:
  - `Cslib.Algorithms.Lean.TSP.cycleCost`, `Cslib.Algorithms.Lean.TSP.cycleCost_append_comm` (`CslibFrontier.Algorithms.Lean.TSP.Walk`) for cyclic TSP tour cost.
  - `Cslib.Complexity.NP`, `Cslib.Complexity.IsVerifier`, `Cslib.Complexity.PolyTimeReducible`, `Cslib.Complexity.NPHard`, `Cslib.Complexity.NPComplete`, `Cslib.Complexity.Graph`, `Cslib.Complexity.encGraph`, `Cslib.Complexity.PositiveOneInExactThreeSAT`, `Cslib.Complexity.PositiveOneInExactThreeSAT_npComplete`, and multi-tape Turing machine polynomial-time combinators (`Turing.MultiTapeTM.ComputableInPolyTime`) for unconditional `NP`-completeness of `CubicHamPath`, `ConsecutiveBlockMinimization23`, and `ConsecutiveBlockMinimization`.
- **`Mathlib`**: `SimpleGraph`, `Equiv.Perm`, `Finset`, `Fintype`, `List.Perm`, and standard finite combinatorics.

## Module Structure

| Module | Contents |
| --- | --- |
| `Papers.arxiv_2206_08631` | Root re-export umbrella for the full formalization. |
| `Papers.arxiv_2206_08631.Defs` | Binary matrices, `cons1`, `splits`, C1P, set-system bijection, Hamming distance, zero-column augmentation, TSP tours, and `cycleCost` bridge. |
| `Papers.arxiv_2206_08631.TourModel` | Lemma 1 (`lemma:tour`), TSP optimality, identical-column collapsing, Lemma 2 (`lemma:hierarchical`), two-row C1P, three-row non-C1P counterexample, two-priority-row forcing, and the Section 4.3 weighted Hamming TSP model. |
| `Papers.arxiv_2206_08631.CubicHamPath` (`Construction`, `Pearls`, `Regularity`, `Forward`) | Unconditional `NP`-completeness of `CubicHamPath` (Hamiltonian path on 3-regular simple graphs) via a polynomial-time 3-regular gadget reduction from `PositiveOneInExactThreeSAT`. |
| `Papers.arxiv_2206_08631.NPCompleteness` | Theorem 1 (`ConsecutiveBlockMinimization23_npComplete` and `ConsecutiveBlockMinimization_npComplete`) via the vertex–edge incidence matrix reduction from `CubicHamPath`. |
| `Papers.arxiv_2206_08631.PQTree` (`Defs`, `QNode`, `PNode`, `DP`) | PQ-trees, `Π(T)`, maximum tree degree, full Burkard–Deineko–Woeginger `O(2 ^ d * N ^ 3)` PQ-tree TSP dynamic program in `TimeM ℕ`, zero-column tree augmentation `T'`, and Theorem 2 (`theorem_pqTree`). |
| `Papers.arxiv_2206_08631.Witnesses` | Concrete non-degenerate joint-hypothesis witnesses for Theorem 1 (`K₄` YES and 16-vertex NO `(2, 3)`-matrices), Lemma 1, the weighted model, Lemma 2, and Theorem 2 (mixed P/Q-tree on `Fin 4`). |

## Paper-to-Lean Correspondence

| Paper Reference (`main.tex`) | Lean Declaration (`Papers.arxiv_2206_08631.*`) |
| --- | --- |
| Section 2 (L188–216): Binary matrices, column permutations, blocks of consecutive ones, `cons1`, `splits`, Hamming distance | `BinaryMatrix`, `permuteCols`, `IsConsecutiveOnesBlock`, `cons1Row`, `cons1Matrix`, `splitsRow`, `splitsMatrix`, `colHammingDist` |
| Section 2 (L218–226): Complete graph `G(A)`, tours, and tour length | `tourLength`, `appendZeroCol`, `embedTour`, `extractPerm`, `tourLength_eq_cslib_cycleCost` |
| Section 3 (L231–240): Set-system correspondence and Consecutive Ones Property (C1P) | `SetSystem`, `setSystemMatrixEquiv`, `HasC1P` |
| Section 3 (L245–247): `CONSECUTIVE BLOCK MINIMIZATION` decision problem | `CBMInstance`, `encCBMInstance`, `ConsecutiveBlockMinimization`, `ConsecutiveBlockMinimization23` |
| Section 3, **Theorem 1** (L250–277): `CONSECUTIVE BLOCK MINIMIZATION` is `NP`-complete for `(2, 3)`-matrices (via `CubicHamPath` and incidence matrices) | `incidenceMatrix`, `hamPath_iff_incidence_cons1_le`, `CubicHamPath_npComplete`, `polyTimeReducible_CubicHamPath_CBM23`, `ConsecutiveBlockMinimization23_npComplete`, `ConsecutiveBlockMinimization_npComplete` |
| Section 4.1, **Lemma 1** (`lemma:tour`, L301–306) & TSP optimality (L310–316) | `tourLength_hamming_eq_two_mul_cons1`, `min_tourLength_hamming_iff_min_cons1` |
| Section 4.1 (L321–324): Collapsing identical columns optimization | `collapseIdenticalCols_cons1_eq`, `collapseIdenticalCols_optimal` |
| Section 4.2 (L333, L363): Three-row non-C1P counterexample & two-row C1P | `exists_three_row_not_hasC1P`, `two_row_hasC1P` |
| Section 4.2, **Lemma 2** (`lemma:hierarchical`, L335–360) & two-priority-row application (L361–363) | `ColsConsecutive`, `priorityDist`, `tourLength_priorityDist_eq`, `min_tour_priority_consecutive_and_optimal`, `two_priority_rows_optimal` |
| Section 4.3 (L367–376): Weighted consecutive-block minimization TSP model | `weightedHammingDist`, `weightedCons1`, `tourLength_weightedHamming_eq_two_mul_weightedCons1`, `min_tourLength_weightedHamming_iff` |
| Section 4.4 (L382–395): PQ-trees, `Π(T)`, maximum degree, and Burkard–Deineko–Woeginger PQ-tree TSP algorithm (`O(2^d n^3)`) | `PQTree`, `PQTree.Valid`, `PQTree.maxDegree`, `PQTree.perms`, `PQTree.pqTreeTSPM`, `PQTree.pqTreeTSPM_memPerms_and_optimal`, `PQTree.pqTreeTSPM_time_le` |
| Section 4.4, **Theorem 2** (`thm:PQtree`, L406–421): Optimal `π ∈ Π(T)` in time `O(max(m_A n_A^2, 2^d n_A^3))` | `PQTree.augmentPQTree`, `buildHammingDistM`, `pqTreeMinCons1M`, `pqTreeMinCons1M_memPerms`, `pqTreeMinCons1M_optimal`, `pqTreeMinCons1M_time_le`, `theorem_pqTree` |
| Non-degenerate joint-hypothesis witnesses | `witness_cbm23_yes`, `witness_cbm23_no`, `witness_lemma1_tourLength`, `witness_weighted_tourLength`, `witness_lemma2_two_priority_rows`, `witness_theorem2_pqTree` |
