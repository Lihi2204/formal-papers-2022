# Lean 4 Formalization of `arXiv:2201.02332v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of Michael Plantholt, Hamidreza Habibi, and Benjamin Mussell,
*On f-Derangements and Decomposing Bipartite Graphs into Paths* (`arXiv:2201.02332v1`),
verified in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
with no external axioms or `sorry`.

Three locally repairable discrepancies in the source preprint (Property 2 at `(A, B, C) = (2, 2, 0)`,
an index transposition in the proof of Property 3, and the `r ≥ 3` factor in Section 3 Lemma `(**)`)
are documented with verified counterexamples and sharp repairs under
[Formalization Notes](#formalization-notes) below; Theorem 1 and all downstream results hold
unmodified.

## Module Structure

- [`Papers/arxiv-2201.02332.lean`](Papers/arxiv_2201_02332/): umbrella module exporting all paper
  declarations inside `namespace Papers.arxiv_2201_02332`.
- [`Defs.lean`](Papers/arxiv_2201_02332/Defs.lean): Section 1 (`main.tex:38-63`) — `f`-derangements, `k`-max functions,
  equivalence with standard derangements for permutations, relabeling invariance, and elementary
  examples and limits (constant map, single-point update, even two-image split, and equitable
  `s`-image limit `((s - 1) / s)^s → 1 / e`).
- [`TwoMax.lean`](Papers/arxiv_2201_02332/TwoMax.lean): Section 2 (`main.tex:64-143`) — partial `2`-max functions with
  parameters `(A, B, C)`, parity of `A`, canonical parameter invariance `D[A, B, C]`, and
  combinatorial partition proofs of Recursion Formulas 1 and 2.
- [`TwoMaxProperties.lean`](Papers/arxiv_2201_02332/TwoMaxProperties.lean): Section 2 (`main.tex:66-163`) — exact
  verification of Tables 1, 2, and 3 (`n = 4, 5, 6`), Section 2 worked examples, Property 1
  (evenness for `A > 0`), vertical/horizontal table monotonicity, Property 2 (counterexample at
  `(2, 2, 0)` and sharp characterization `A + B + C ≥ 5`), and Property 3 (iterated Recursion
  Formula 2 bound and `1 / e` convergence for `2`-max functions).
- [`KMaxLimit.lean`](Papers/arxiv_2201_02332/KMaxLimit.lean): Section 3 (`main.tex:54, 165-191`) — exact single-element
  fiber-splitting comparison identity, Section 3 Lemma part `(*)` and sharp repaired part `(**)`
  (`(r - 1)(n - 2)!`, recovering `(n - 2)!` at `r = 2`), counterexamples and universal disproof for
  `r ≥ 3`, quantitative iterative reduction to permutations, and Theorem 1 (`D[f_n] / n! → 1 / e`).
- [`BipartitePaths.lean`](Papers/arxiv_2201_02332/BipartitePaths.lean): Section 4 (`main.tex:192-242`) — path-decomposition
  specializations of Ringel's conjecture, the bipartite Ringel conjecture, and the Graham–Häggkvist
  conjectures; König's perfect-matching and `5`-matching decomposition theorems for `5`-regular
  bipartite graphs; formalization of the 3-step heuristic; proof that the fourth-vertex map is
  `2`-max; equivalence between Step-3 success (for both start-attachment and end-attachment) and
  `g ∈ permFDerangements f`; and the `5 * 2 = 10` options theorem connected to
  `IsFiveMatchingDecomp`.
- [`BipartiteExamples.lean`](Papers/arxiv_2201_02332/BipartiteExamples.lean): Section 4 (`main.tex:221-238`) — both
  explicit `K_{5,5}` examples (Example 1 Euler-tour `SimpleGraph.pathGraph 6`-design and Example 2
  `f`-derangement failure at repeated vertex `A`).
- Shared library companion module:
  `PaperLib.Combinatorics.SimpleGraph.TreeDecompositionConjecture` — universe-polymorphic
  definitions of `SimpleGraph.HasFiniteGraphDesign`, `SimpleGraph.RingelConjecture`,
  `SimpleGraph.BipartiteRingelConjecture`, and `SimpleGraph.GrahamHaggkvistConjecture` (plus
  regular/bipartite parts, reductions, and `s = 0, 1` base cases).

## Main Theorem Map

| Paper item (`main.tex`) | Lean declaration (`Papers.arxiv_2201_02332.*`) |
| :--- | :--- |
| Section 1: `f`-derangements & `k`-max (`L40, 49`) | `fDerangements`, `permFDerangements`, `numFDerangements`, `fDerangementFraction`, `IsKMax` |
| Section 1: permutation reduction (`L49`) | `permFDerangements_id`, `permFDerangementsEquivDerangements`, `numFDerangements_perm`, `numFDerangements_of_isKMax_one` |
| Section 1: elementary examples & equitable `s`-split limit (`L59-62`) | `numFDerangements_const`, `numFDerangements_update_const`, `numFDerangements_evenSplitFun`, `tendsto_fDerangementFraction_evenSplitFun`, `equitableSplitFun`, `tendsto_fDerangementFraction_equitableSplitFun`, `tendsto_fDerangementFraction_equitableSplitFun_three`, `tendsto_equitableSplitLimit_inv_e` |
| Section 2: `D[A, B, C]` invariance (`L66, 122`) | `HasTwoMaxParams`, `twoMaxDerangements`, `numPartialFDerangements_eq_twoMaxDerangements` |
| Section 2: Tables 1–3 & examples (`L66-120, 130, 142, 157`) | `table1_n4`, `table2_n5`, `table3_n6`, `section2_example_n4_eq`, `section2_example_n6_partial`, `section2_rec1_example_2_3_1`, `section2_rec2_example_2_3_1`, `section2_extreme_n6_fraction` |
| Section 2: Recursion Formula 1 (`L124-128`) | `twoMaxDerangements_rec1`, `twoMaxDerangements_rec1_succ` |
| Section 2: Recursion Formula 2 (`L137-139`) | `twoMaxDerangements_rec2`, `twoMaxDerangements_rec2_sub` |
| Section 2: Property 1 (`L147-148`) | `even_numPartialFDerangements_of_hasTwoMaxParams`, `even_twoMaxDerangements` |
| Section 2: Property 2 (`L153-154`, repaired) | `twoMaxDerangements_rec2_le`, `property2_counterexample_2_2_0`, `not_property2_literal`, `twoMaxDerangements_strict_lt_iff`, `property2_repaired` |
| Section 2: Property 3 (`L159-162`) | `twoMaxDerangements_iter_rec2`, `numDerangements_sub_twoMaxDerangements_le`, `property3_proof_step_counterexample`, `tendsto_fDerangementFraction_of_isKMax_two` |
| Section 3: Lemma `(*)` & `(**)` (`L173-189`, repaired) | `numFDerangements_le_update_fin`, `numFDerangements_update_sub_le_fin`, `numFDerangements_update_sub_le_fin_two`, `section3_lemma_counterexample_three`, `not_section3_lemma_literal`, `section3_lemma_counterexample_five` |
| Section 1 & 3: Theorem 1 (`L54, 169`) | `tendsto_fDerangementFraction_of_isKMax`, `tendsto_numFDerangements_div_factorial_of_isKMax` |
| Section 4: Tree/path conjectures (`L197-211`) | `ringelConjecture_pathGraph`, `bipartiteRingelConjecture_pathGraph`, `grahamHaggkvistRegularConjecture_pathGraph`, `grahamHaggkvistBipartiteConjecture_pathGraph`, `grahamHaggkvistConjecture_completeBipartiteGraph_pathGraph` |
| Section 4: König's matching & `5`-matching decomposition (`L215, 240`) | `exists_perfectMatching_of_isRegularOfDegree`, `IsFiveMatchingDecomp`, `exists_isFiveMatchingDecomp` |
| Section 4: 3-step heuristic & `2`-max map (`L213-221, 238`) | `IsStep2Decomp`, `fourthVertexMap`, `IsStep2Decomp.isKMax_two_fourthVertexMap`, `IsStep2Decomp.isGraphDesign_extended_iff_mem_permFDerangements`, `IsStep2Decomp.hasGraphDesign_of_mem_permFDerangements` |
| Section 4: end-attachment & `5 * 2 = 10` options (`L240`) | `IsStep2Decomp.endTargetMap`, `IsStep2Decomp.isKMax_two_endTargetMap`, `IsStep2Decomp.isGraphDesign_endExtended_iff_mem_permFDerangements`, `hasGraphDesign_of_exists_option`, `hasGraphDesign_of_fiveRegular_bipartite_options` |
| Section 4: `K_{5,5}` examples 1 & 2 (`L221-238`) | `example1_isGraphDesign_completeBipartiteGraph_five`, `example1_hasGraphDesign_completeBipartiteGraph_five`, `example2_not_mem_permFDerangements`, `example2_first_walk_repeats_A`, `example2_not_isGraphDesign` |

## Formalization Notes

Three locally repairable discrepancies were identified in the compiled LaTeX source
`main.tex` (`arXiv:2201.02332v1`); each is accompanied by a
standard-Lean-axioms counterexample/disproof theorem, a sharp repair, and full proofs of all
downstream results:

1. **Section 2, Property 2 (`main.tex:153-154`, `arXiv:2201.02332v1`)**: The compiled statement
   claims strict inequality $D[A, B, C] > D[A + 2, B - 2, C]$ for every $2$-max function with
   $A > 0$ (and $B \ge 2$ from Recursion Formula 2). Strict inequality requires
   $D[A, B - 2, C] > 0$, which fails at $(A, B, C) = (2, 2, 0)$ ($n = 4$, Table 1) where
   $D[2, 0, 0] = 0$ and $D[2, 2, 0] = 8 = D[4, 0, 0]$.
   - Verified counterexample and disproof: `Papers.arxiv_2201_02332.property2_counterexample_2_2_0`
     and `Papers.arxiv_2201_02332.not_property2_literal`.
   - Sharp repair: weak monotonicity holds universally (`twoMaxDerangements_rec2_le`), and for
     even $A > 0$ and $B \ge 2$, strict inequality holds if and only if $A + B + C \ge 5$, i.e.,
     $(A, B, C) \neq (2, 2, 0)$ (`twoMaxDerangements_strict_lt_iff`, `property2_repaired`).

2. **Section 2, Proof of Property 3 (`main.tex:161`, `arXiv:2201.02332v1`)**: The displayed rewrite
   of Recursion Formula 2 states $D[A, B, 0] = D[A - 2, B + 2, 0] - D[A, B - 2, 0]$; substituting
   $(A - 2, B + 2, 0)$ into Recursion Formula 2 actually yields
   $D[A, B, 0] = D[A - 2, B + 2, 0] - D[A - 2, B, 0]$. At $(A, B) = (2, 4)$ ($n = 6$),
   $D[2, 4, 0] = 256 \neq 257 = 265 - 8 = D[0, 6, 0] - D[2, 2, 0]$.
   - Verified counterexample and corrected iteration:
     `Papers.arxiv_2201_02332.property3_proof_step_counterexample`,
     `Papers.arxiv_2201_02332.twoMaxDerangements_iter_rec2`, and
     `Papers.arxiv_2201_02332.numDerangements_sub_twoMaxDerangements_le`, proving Property 3
     (`tendsto_fDerangementFraction_of_isKMax_two`) unmodified.

3. **Section 3, Lemma part `(**)` (`main.tex:173-189`, `arXiv:2201.02332v1`)**: Part `(*)`
   ($D[f] \le D[f^*]$) holds for all $r \ge 2$, and part `(**)` ($D[f^*] - D[f] \le (n - 2)!$)
   holds literally when $r = 2$. For $r \ge 3$, the Case 2 pairing in `main.tex:183-184` omits the
   $r - 2$ configurations with $g(r) = 1$ and $g(j) = 2$ for $j \in \{2, \dots, r - 1\}$, where
   swapping $1$ and $2$ violates $g'(j) \neq f(j) = 1$. The unmatched $f^*$-derangements number at
   most $(r - 1)(n - 2)!$.
   - Verified counterexamples and disproof:
     `Papers.arxiv_2201_02332.section3_lemma_counterexample_three` ($(n, r) = (3, 3)$:
     $D[f^*] - D[f] = 2 > 1 = (3 - 2)!$),
     `Papers.arxiv_2201_02332.not_section3_lemma_literal`, and
     `Papers.arxiv_2201_02332.section3_lemma_counterexample_five` ($(n, r) = (5, 4)$ with
     $D[f] = 24$, $D[f^*] = 36$, difference $12 > 6 = (5 - 2)!$).
   - Sharp repair: `numFDerangements_update_sub_le` / `numFDerangements_update_sub_le_fin` prove
     $D[f^*] - D[f] \le (r - 1)(n - 2)!$ (recovering $(n - 2)!$ at $r = 2$ via
     `numFDerangements_update_sub_le_fin_two`), yielding $D(n) - D[f_n] \le (k - 1) n (n - 2)!$ and
     proving Theorem 1 (`tendsto_fDerangementFraction_of_isKMax`) unmodified.

## Scope Notes

- All theorems in `Papers.arxiv_2201_02332` and
  `PaperLib.Combinatorics.SimpleGraph.TreeDecompositionConjecture` are proved unconditionally
  under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Open conjectures discussed in Section 4 (Ringel's Conjecture, the Bipartite Ringel Conjecture,
  and the Graham–Häggkvist Conjectures) are formalized as named `Prop` predicates in
  `PaperLib.Combinatorics.SimpleGraph.TreeDecompositionConjecture` and passed as explicit
  hypotheses to the path-specialization theorems.
- Informal probabilistic heuristics in Section 4 (expecting single-iteration success probability
  roughly `1 / e` under rough randomness assumptions on `f`, and confidence across the `10`
  options) are informal remarks in the paper; all formal combinatorial statements supporting them
  (König's `5`-matching decomposition, the `2`-max property of the fourth-vertex/end-target maps,
  the exact `f`-derangement equivalence, and the `5 * 2 = 10` options structure) are formalized in
  full.

## Source & Attribution

- **Title**: *On f-Derangements and Decomposing Bipartite Graphs into Paths*
- **Author(s)**: Michael Plantholt, Hamidreza Habibi, Benjamin Mussell
- **Copyright**: Copyright © 2022 Michael Plantholt, Hamidreza Habibi, Benjamin Mussell (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.02332 (`arXiv:2201.02332v1`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
