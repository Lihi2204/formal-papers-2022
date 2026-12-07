# Lean 4 Formalization of `arXiv:2206.05162v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Cheng Chi and Long-Tu Yuan's paper determining the Turán number and
extremal graphs for edge blow-ups of trees in the missing minimum-degree-1 regime.

All theorems, definitions, lemmas, and corollaries are formalized strictly **under standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external
axioms.

## Source & Attribution

- **Title**: *The Turán number for the edge blow-up of trees: The missing case*
- **Author(s)**: Cheng Chi, Long-Tu Yuan
- **Copyright**: Copyright © 2022–2023 Cheng Chi, Long-Tu Yuan (preprint submitted 2022-06-10 as `arXiv:2206.05162v1`; published in *Discrete Mathematics*, 2023; retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.05162 (`arXiv:2206.05162v1`, submitted 2022-06-10); published version: *Discrete Mathematics* (2023), DOI: https://doi.org/10.1016/j.disc.2023.113370
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Faithfulness Summary

- **Theorem 1.5 (Main Theorem, `main.tex:303-313`, resolving Question 1.1, `main.tex:222-225`)**:
  Proved in full in `Papers.arxiv_2206_05162.main_theorem`, which strictly generalizes the source
  statement by omitting the mathematically unused hypothesis `B.ncard < T.indepNum` (`α(T) > |B|`).
  Joint non-vacuity of the complete original hypothesis bundle (including `B.ncard < T.indepNum`)
  is witnessed by `Papers.arxiv_2206_05162.main_theorem_hypotheses_nonempty` on
  `SimpleGraph.doubleBroom 5 2 2` (representing $B(4, 2, 2)$, since `DistanceExtremal.doubleBroom`
  parameterizes a spine of length `k - 1`).
- **Corollary 1.6 (Double Broom Corollary, `main.tex:357-364`)**: Proved in full in
  `Papers.arxiv_2206_05162.doubleBroom_corollary` on the canonical `PaperLib` double broom
  `SimpleGraph.doubleBroom (2 * k + 1) s t` (representing $B(2k, s, t)$), together with the proof's
  parameter evaluations (`doubleBroom_bipartite_witness`, `treeBlowUpParamQ_doubleBroom`,
  `boundaryFamily_doubleBroom`, and `card_edgeFinset_doubleBroom_7_5_3` recalling
  `SimpleGraph.card_edgeFinset_doubleBroom_8_5_3` for Figure 1).
- **Lemma 2.1 (`main.tex:384-387`) and Theorem 2.2 (`main.tex:389-391`)**: Lemma 2.1 is formalized
  and repaired in `Papers.arxiv_2206_05162.treeBlowUpDecompFamily_eq_vertexSplitFamily` with the
  sharp nonempty-edge (`H ≠ ⊥`) and no-isolated-vertex (`∀ v, ∃ w, H.Adj v w`) hypotheses
  (automatic for every tree on at least two vertices via
  `treeBlowUpDecompFamily_eq_vertexSplitFamily_of_isTree`), with sharpness counterexample
  `vertexSplit_empty_not_mem_treeBlowUpDecompFamily_k2_sum_k1` on `K_2 ⊔ K_1`. Theorem 2.2 is
  recalled 1-to-1 in `Papers.arxiv_2206_05162.erdos_stone_turan`.
- **Section 1 Prior-Work Statements (Theorems 1.3 and 1.4)**:
  `Papers.arxiv_2206_05162.liu2013_part1` derives the first bullet of Theorem 1.3 (Liu 2013) from
  `main_theorem`, with joint hypothesis non-vacuity verified by
  `Papers.arxiv_2206_05162.liu2013_part1_hypotheses_nonempty` on `SimpleGraph.pathGraph 4`;
  `liu2013_part2_counterexample`, `whlm_formula_overlap_witness`,
  `whlm_formula_overlap_contradicts_piecewise`, and `whlm_formula_gap_witness` document exact
  witnesses for literal statement discrepancies in the quoted Section 1 formulas of Theorem 1.3
  (Liu 2013, bullet 2) and Theorem 1.4 (Wang–Hou–Liu–Ma 2021) (see `## Formalization Notes`).

## Formalization Notes

All notes below refer strictly to the compiled LaTeX source
`main.tex` (`arXiv:2206.05162v1`, submitted 2022-06-10, Cheng Chi and Long-Tu Yuan,
*The Turán number for the edge blow-up of trees: the missing case*; later published in
*Discrete Mathematics*, 2023).
Every main theorem and corollary of the paper (Theorem 1.5 and Corollary 1.6)
holds as stated and is formalized strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

1. **Lemma 2.1 (`main.tex:384-387`) — Omitted Nonempty-Edge and No-Isolated-Vertex Hypotheses**:
   The quoted lemma (attributed to Liu 2013) states that for every `p ≥ 3` and every graph `H`
   with `χ(H) ≤ p - 1`, `M(H^{p+1}) = H(H)`. This equality fails when `H` has isolated vertices (or
   no edges), because every member of `simonovitsDecompFamily` is free of isolated vertices
   (`Papers.arxiv_2206_05162.exists_adj_of_mem_simonovitsDecompFamily`), whereas
   `H.vertexSplit ∅ ≃g H` retains isolated vertices.
   - `Papers.arxiv_2206_05162.vertexSplit_empty_not_mem_treeBlowUpDecompFamily_k2_sum_k1`
     (`DecompositionFamily.lean`) proves that for `H = K_2 ⊔ K_1` and `p = 3`, `H ≠ ⊥` and
     `H.Colorable (3 - 1)`, yet `H ∈ vertexSplitFamily H`, `H ∉ treeBlowUpDecompFamily H 3`, and
     `treeBlowUpDecompFamily H 3 ≠ vertexSplitFamily H`.
   - `Papers.arxiv_2206_05162.treeBlowUpDecompFamily_eq_vertexSplitFamily` proves the repaired
     equality under the sharp additional hypotheses `H ≠ ⊥` and `∀ v, ∃ w, H.Adj v w`, which every
     tree on at least two vertices satisfies automatically
     (`Papers.arxiv_2206_05162.treeBlowUpDecompFamily_eq_vertexSplitFamily_of_isTree`), leaving
     all downstream Section 3 proofs completely intact.

2. **Theorem 1.3 (Quoted Liu 2013 Bullet 2, `main.tex:259-261`) — Omitted `|A| ≥ 2` Condition
   (Counterexample on `K_{1,3}`)**:
   Theorem 1.3 quotes Liu (*Electron. J. Combin.* 20(1), 2013, #P65) as claiming in its second
   bullet (`main.tex:259-260`) that if `T` is a tree with bipartition classes `|A| ≤ |B|` and
   `δ_T(A) ≥ 2`, then `ex(n, T^{p+1}) = h(n, p, |A|) + 1` for sufficiently large `n` (`p ≥ 3`).
   For the star `T = K_{1,3}` (`|A| = 1 ≤ 3 = |B|`, `δ_T(A) = 3 ≥ 2`), where `h(n, p, 1) = t(n, p)`,
   adding a triangle `K_3` inside one Turán part of `T(n, p)` produces a `K_{1,3}^{p+1}`-free graph
   on `n` vertices with `t(n, p) + 3 = h(n, p, 1) + 3` edges for all `p ≥ 3` and `n ≥ 2p + 1`,
   exceeding and refuting `= h(n, p, 1) + 1`.
   Formalized in `Papers.arxiv_2206_05162.liu2013_part2_counterexample` (`Liu2013.lean`), which
   also proves `¬ ∃ N, ∀ n ≥ N, extremalNumber n (K13.edgeBlowUp (p + 1)) = turanApexEdgeCount n p 1 + 1`.
   Neither `main_theorem` nor `doubleBroom_corollary` depends on this Section 1 literature quote.

3. **Theorem 1.4 (Quoted Wang–Hou–Liu–Ma 2021 Theorem, `main.tex:280-296`) — Overlapping and
   Uncovered Cases**:
   Theorem 1.4 quotes a four-case piecewise formula from Wang, Hou, Liu, and Ma (*Discrete Math.*
   344, 2021, 112627) for `k = δ_T(A) ≥ 2`, `q = |A|`, and `b + 2 = δ(B_0)` where
   `B_0 = {y ∈ B : |N(y) ∩ A_0| ≥ 2}`:
   - **Case overlap with incompatible values**: Whenever `k ≥ 3` is odd, `B_0 ≠ ∅`, and
     `b = q - 1 - ⌈(k - 1) / (q - 1)⌉ ≥ 1`, both Case 3 (`main.tex:290`, giving
     `h(n, p, q) + g_1(k)`) and Case 4 (`main.tex:291`, giving
     `h'(n, p, q) + g_2(k) + ⌊(q - 1)(b - 1) / 2⌋`) inequalities hold simultaneously while their
     reported values need not agree. `Papers.arxiv_2206_05162.whlm_formula_overlap_witness` and
     `Papers.arxiv_2206_05162.whlm_formula_overlap_contradicts_piecewise` (`WHLM2021.lean`)
     exhibit the 13-vertex tree `whlmTwoLeafStar 4` (`q = 4`, `k = 3`, `b = 2`, threshold `2`)
     where `whlmCase3Cond` and `whlmCase4Cond` both hold while `whlmCase3Val = h'(n, p, 4) + 8` and
     `whlmCase4Val = h'(n, p, 4) + 7` for all `p, n`.
   - **Uncovered boundary regime**: Whenever `k ≥ 3` is odd, `B_0 ≠ ∅`, `b = 0`, and
     `q - 1 - ⌈(k - 1) / (q - 1)⌉ < 0`, none of the four case conditions hold. On the 7-vertex
     tree `whlmTwoLeafStar 2` (`q = 2`, `k = 3`, `b = 0`, threshold `-1`),
     `Papers.arxiv_2206_05162.whlm_formula_gap_witness` (`WHLM2021.lean`) proves that all four
     case predicates `whlmCase1Cond`–`whlmCase4Cond` are simultaneously false.
   - **Notation distinction (`h` vs. `h'`)**: `main.tex:235` defines `H'(n, p, q)` and `h'(n, p, q)`,
     while `main.tex:257, 260, 288-290, 361, 363` write `h(n, p, ·)` and `H(n, p, ·)`
     (`K_{q-1} + T(n - q + 1, p)`) and `main.tex:291` mixes `h'(n, p, q)`
     (`\overline{K}_{q-1} + T(n - q + 1, p)`). Both `turanApexJoin`/`turanApexEdgeCount` (`H`/`h`)
     and `turanIndepJoin`/`turanIndepEdgeCount` (`H'`/`h'`) are distinguished faithfully throughout.

4. **Corollary 1.6 Proof Text (`main.tex:368`) — Minor Typo in `|B|`**:
   In the proof of Corollary 1.6 (`main.tex:368`), for `T = B(2k, s, t)`
   (`doubleBroom (2 * k + 1) s t`) with `k, s, t ≥ 2` and bipartition `|A| ≤ |B|`, the text writes
   `|B| = k + min{s, t}` instead of `k + max{s, t}`. `SimpleGraph.doubleBroom_bipartite_witness`
   (recalled as `Papers.arxiv_2206_05162.doubleBroom_bipartite_witness`) verifies
   `|A| = k + min s t`, `|B| = k + max s t`, and `α(T) = k - 1 + s + t > k + max{s, t} = |B|` for
   all `k, s, t ≥ 2`, leaving `doubleBroom_corollary` completely intact.

5. **Theorem 1.5 (`main.tex:303-313`, resolving Question 1.1, `main.tex:222-225`) — Generalization
   Omitting Unused `α(T) > |B|` Hypothesis**:
   `Papers.arxiv_2206_05162.main_theorem` (`MainTheorem.lean`) proves the full conclusion of
   Theorem 1.5 without requiring `B.ncard < T.indepNum` (`α(T) > |B|`), strictly
   generalizing the statement so it also covers the `α(T) = |B|` case
   (`Papers.arxiv_2206_05162.liu2013_part1`). Joint satisfiability of all original hypotheses
   including `B.ncard < T.indepNum` is verified in
   `Papers.arxiv_2206_05162.main_theorem_hypotheses_nonempty` on `SimpleGraph.doubleBroom 5 2 2`.

## Module Structure

| Module | Contents |
| :--- | :--- |
| [`PaperLib/Combinatorics/ExtremalGraphTheory/EdgeBlowUp.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/ExtremalGraphTheory/EdgeBlowUp.lean) | Canonical `SimpleGraph.edgeBlowUp`, `minDegreeOn`, `turanApexJoin`, `turanIndepJoin`, `vertexSplit`, chromatic number, and Turán-join embeddings |
| [`PaperLib/Combinatorics/ExtremalGraphTheory/FamilyFreeExtremal.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/ExtremalGraphTheory/FamilyFreeExtremal.lean) | Canonical `SimpleGraph.singletonFamily`, `familyExtremalNum`, `IsFamilyExtremal`, and `familyChromaticNumber_singletonFamily` (with `ChromaticProfile.lean`, `GraphSaturation.lean`, `CliqueJoin.lean`, and `ErdosStone.lean`) |
| [`PaperLib/Combinatorics/SimpleGraph/IndepVertexCover.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/IndepVertexCover.lean) | Bridges on canonical `VertexCoverCount.vertexCoverNumNat` and `Crosscut.indepCoveringNumber` / `Crosscut.indepVertexCoverNum`: `IsIndepVertexCover`, `familyIndepCoverNum`, Gallai's identity, and tree/connected covering number |
| [`PaperLib/Combinatorics/Caterpillar/DoubleBroom.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Caterpillar/DoubleBroom.lean) | Canonical properties on `DistanceExtremal.doubleBroom`: `isTree_doubleBroom`, `card_edgeFinset_doubleBroom`, `indepNum_doubleBroom`, `doubleBroom_bipartite_witness`, and `card_edgeFinset_doubleBroom_8_5_3` |
| [`Papers/arxiv_2206_05162.lean`](Papers/arxiv_2206_05162/) | Umbrella entry-point re-exporting all paper modules |
| [`Defs.lean`](Papers/arxiv_2206_05162/Defs.lean) | Subgraph-copy combinators, `simonovitsDecompFamily`, `vertexSplitFamily`, `treeBlowUpParamQ`, `boundaryFamily`, `IsInExtremalBlowUpFamily` |
| [`DecompProperties.lean`](Papers/arxiv_2206_05162/DecompProperties.lean) | Minimality attainment, absence of isolated vertices in `simonovitsDecompFamily`, matching vertex split, and `IsInExtremalBlowUpFamily` edge counts |
| [`LowerBound.lean`](Papers/arxiv_2206_05162/LowerBound.lean) | Chromatic minimum of `T^{p+1}`, lower bound construction, `blowUpExcess`, and progressive induction |
| [`TuranSplitting.lean`](Papers/arxiv_2206_05162/TuranSplitting.lean) | Edge splitting identity `card_edgeFinset_split`, Turán upper bound, and increment formulas |
| [`DecompositionFamily.lean`](Papers/arxiv_2206_05162/DecompositionFamily.lean) | Proof of Lemma 2.1 (`M(H^{p+1}) = H(H)`), matching containment, and `K_2 ⊔ K_1` sharpness counterexample |
| [`BlowUpEmbedding.lean`](Papers/arxiv_2206_05162/BlowUpEmbedding.lean) | Decomposition-cover blow-up embedding `edgeBlowUp_isContained_of_copy_induce_vertexCover` |
| [`TuranPartition.lean`](Papers/arxiv_2206_05162/TuranPartition.lean) | Erdős–Stone recall `erdos_stone_turan`, matching elimination, and Turán partition extraction |
| [`ApexExtraction.lean`](Papers/arxiv_2206_05162/ApexExtraction.lean) | Greedy apex extraction `exists_max_apex_state` and clean partition splitting `exists_clean_split_sets` |
| [`ProgressiveInduction.lean`](Papers/arxiv_2206_05162/ProgressiveInduction.lean) | Structural dichotomy `exists_extremal_partition` for large extremal graphs |
| [`VertexSplitEmbed.lean`](Papers/arxiv_2206_05162/VertexSplitEmbed.lean) | Vertex-split leaf extraction and coloring helpers for Case 1 / Case 2 |
| [`PartIndependence.lean`](Papers/arxiv_2206_05162/PartIndependence.lean) | Part-independence embedding proof `not_adj_in_part` |
| [`MainTheorem.lean`](Papers/arxiv_2206_05162/MainTheorem.lean) | Extremal characterization, `main_theorem`, and `main_theorem_hypotheses_nonempty` |
| [`DoubleBroom.lean`](Papers/arxiv_2206_05162/DoubleBroom.lean) | Bipartition witness recall, `q = k + 1`, `B = {K_{k+1}}`, and `doubleBroom_corollary` |
| [`Liu2013.lean`](Papers/arxiv_2206_05162/Liu2013.lean) | `liu2013_part1`, `liu2013_part1_hypotheses_nonempty`, and `liu2013_part2_counterexample` (`K_{1,3}`) |
| [`WHLM2021.lean`](Papers/arxiv_2206_05162/WHLM2021.lean) | `whlm_formula_overlap_witness`, `whlm_formula_overlap_contradicts_piecewise`, and `whlm_formula_gap_witness` |
| [`PriorResults.lean`](Papers/arxiv_2206_05162/PriorResults.lean) | Re-export module combining `Liu2013` and `WHLM2021` |

## Source-to-Lean Correspondence

| Source Location (`main.tex`) | Lean Declaration(s) | Status |
| :--- | :--- | :--- |
| `main.tex:215-249` (Notation & Definition 1.2) | `SimpleGraph.minDegreeOn`, `SimpleGraph.edgeBlowUp`, `SimpleGraph.turanIndepJoin`, `simonovitsDecompFamily`, `SimpleGraph.indepCoveringNumber`, `SimpleGraph.indepVertexCoverNum`, `SimpleGraph.familyIndepCoverNum` | Formalized |
| `main.tex:251-257` (Theorem 1.3, Liu 2013, bullet 1) | `Papers.arxiv_2206_05162.liu2013_part1`, `Papers.arxiv_2206_05162.liu2013_part1_hypotheses_nonempty` | Formalized |
| `main.tex:259-261` (Theorem 1.3, Liu 2013, bullet 2) | `Papers.arxiv_2206_05162.liu2013_part2_counterexample` | Discrepancy witnessed (`## Formalization Notes`) |
| `main.tex:267-296` (Theorem 1.4, WHLM 2021) | `whlm_formula_overlap_witness`, `whlm_formula_overlap_contradicts_piecewise`, `whlm_formula_gap_witness` | Discrepancy witnessed (`## Formalization Notes`) |
| `main.tex:222-225, 298-313` (Question 1.1 & Theorem 1.5) | `main_theorem`, `main_theorem_hypotheses_nonempty` | Formalized (generalized; non-vacuity verified) |
| `main.tex:321-354` (Double broom `B(ℓ, s, t)` & Figure 1) | `SimpleGraph.doubleBroom` (`doubleBroom (2 * k + 1) s t`, `doubleBroom 8 5 3`), `SimpleGraph.isTree_doubleBroom`, `card_edgeFinset_doubleBroom_7_5_3`, `SimpleGraph.card_edgeFinset_doubleBroom_8_5_3` | Formalized |
| `main.tex:357-370` (Corollary 1.6 & proof) | `doubleBroom_bipartite_witness`, `treeBlowUpParamQ_doubleBroom`, `boundaryFamily_doubleBroom`, `doubleBroom_corollary` | Formalized (proof typo noted in `## Formalization Notes`) |
| `main.tex:380-387` (Lemma 2.1) | `treeBlowUpDecompFamily_eq_vertexSplitFamily`, `mem_treeBlowUpDecompFamily_matching`, `vertexSplit_empty_not_mem_treeBlowUpDecompFamily_k2_sum_k1` | Repaired (`## Formalization Notes`) |
| `main.tex:389-391` (Theorem 2.2) | `Papers.arxiv_2206_05162.erdos_stone_turan` (recalling `SimpleGraph.erdos_stone_turanGraph`) | Formalized |
| `main.tex:401-571` (Proof of Theorem 1.5) | `LowerBound.lean`, `TuranSplitting.lean`, `BlowUpEmbedding.lean`, `TuranPartition.lean`, `ApexExtraction.lean`, `ProgressiveInduction.lean`, `VertexSplitEmbed.lean`, `PartIndependence.lean`, `MainTheorem.lean` | Formalized |
