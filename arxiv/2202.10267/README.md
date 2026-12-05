# Greedy Approximation Algorithms for Sparse Collections (`arXiv:2202.10267`)

Formalization in Lean 4 (`v4.36.0`) of Guillermo Rey, *Greedy approximation algorithms for sparse collections* (`arXiv:2202.10267`, Publicacions Matemàtiques, DOI `10.5565/publmat6812411`).

All modules compile under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or external axiomatic pillars. Every compiled definition, lemma, algorithm, theorem, corollary, remark, and counterexample in `snippet.tex` is proved; for the unlabelled dyadic-rectangle counterexample at `snippet.tex:780-784`, the formalization supplies both the amended theorem under the sharp dimension hypothesis `2 ≤ d` and formal disproofs at `d = 1` and `d = 0` (see `## Formalization Notes`).

## Formalization Notes

Source checked: `snippet.tex` (`arXiv:2202.10267`, Guillermo Rey, *Greedy approximation algorithms for sparse collections*).

### Missing Ambient Dimension Bound (`2 ≤ d`) in Dyadic Rectangle Counterexample

* **Location**: `snippet.tex:780-784` (Section 4, unlabelled theorem before the end of the paper).
* **Compiled statement**: Asserts that there exists a measure $\mu$ on $\mathbb{R}^d$ such that for every integer $N \ge 1$ and $\Lambda \ge 2$, there is a finite collection $\mathcal{E}$ of dyadic rectangles with $\|\mathcal{E}\|_{\mathrm{Carleson}(\mu)} \le \Lambda$ whose partitions into $N$ subfamilies always have at least one subfamily with Carleson constant $\ge \frac{1}{2}\Lambda$.
* **Note**: The ambient dimension $d$ is not constrained in the theorem statement, whereas the staircase rectangles $R_m^j = [0, 2^m) \times [j, j + 2^{-m})$ constructed in the proof (`snippet.tex:785-889`) require at least two coordinate directions ($d \ge 2$). In dimension $d = 1$, every finite collection of dyadic rectangles consists of 1D dyadic intervals, for which the dyadic maximal operator satisfies the restricted weak-type estimate $(\eta, \eta^{-1})$ with respect to *every* Borel measure $\mu$ on $\mathbb{R}$ (`Papers.arxiv_2202_10267.dyadicRectangle_one_hasMaximalRWTFinset`). Applying the finite splitting theorem (`Papers.arxiv_2202_10267.split_theorem_finset`) at $\eta = 1/2$, $M = 2$, and $\gamma = 1/4$ shows that for $\Lambda = 10$ and $N = 81$, every finite collection of dyadic intervals with Carleson constant at most $10$ admits an $81$-partition whose pieces all have Carleson constant at most $4 < 5 = \Lambda / 2$.
* **Formalized disproof and repair**:
  * Disproof at $d = 1$: `Papers.arxiv_2202_10267.errata_dyadic_rectangle_d1_false` (`Papers/arxiv_2202_10267/ErrataCounterexamples.lean`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
  * Disproof at $d = 0$: `Papers.arxiv_2202_10267.errata_dyadic_rectangle_d0_false` (`Papers/arxiv_2202_10267/ErrataCounterexamples.lean`).
  * Amended theorem for `2 ≤ d`: `Papers.arxiv_2202_10267.dyadic_rectangle_no_split` and `Papers.arxiv_2202_10267.dyadic_rectangle_no_split_cover` (`Papers/arxiv_2202_10267/Counterexamples.lean`), embedding $[0, 2^m) \times [j, j + 2^{-m}) \times [0, 1)^{d-2}$ in $\mathbb{R}^d$.

## Source & Attribution

- **Title**: *Greedy approximation algorithms for sparse collections*
- **Author(s)**: Guillermo Rey
- **Copyright**: Copyright © 2024 Guillermo Rey (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.10267 (`arXiv:2202.10267`); DOI: https://doi.org/10.5565/publmat6812411; Publicacions Matemàtiques (Rank #188)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv_2202_10267.lean`](Papers/arxiv_2202_10267/) | Root export module for the formalization |
| [`Defs.lean`](Papers/arxiv_2202_10267/Defs.lean) | Shadow, height, average height, Carleson & sparse constants, maximal operator, restricted weak-type condition `(1.3)`, and weak-`L¹` height ratio |
| [`GeneralAlgo.lean`](Papers/arxiv_2202_10267/GeneralAlgo.lean) | Section 2 selection lemma, algorithm `ApproximateCarleson`, and `O(log(e + A))` theorem |
| [`MaximalAlgo.lean`](Papers/arxiv_2202_10267/MaximalAlgo.lean) | Section 3 maximal selection lemma, improved algorithm, ordered-tail theorem, Carleson equivalence corollary, and Theorem C (`weaktype11`) |
| [`Splitting.lean`](Papers/arxiv_2202_10267/Splitting.lean) | Section 4 finite and countable splitting theorems, `(P₁)` decomposition remark, and Theorem A (`SplitTheorem`) |
| [`Counterexamples.lean`](Papers/arxiv_2202_10267/Counterexamples.lean) | Theorem B (`NoSplitTheorem`, `split:counter1`) on `ℝ` and the `2 ≤ d` dyadic staircase counterexample (`fig:stairs`) |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2202_10267/ErrataCounterexamples.lean) | 1D dyadic maximal inequality, `d = 1` and `d = 0` disproofs of `snippet.tex:780-784`, and non-vacuity checks under `volume` |

## Source Correspondence

All declarations live in `namespace Papers.arxiv_2202_10267`:

* **Section 1 & Definitions (`\eqref{def:car}`, , `\eqref{rwt}`)**: `shadow`, `height`, `avgHeight`, `carlesonConst`, `carlesonConstFinset`, `IsSparse`, `IsSparseFinset`, `sparseConst`, `sparseConstFinset`, `carlesonConst_le_inv_of_isSparse`, `collectionMaximal`, `collectionMaximalFinset`, `HasMaximalRWT`, `HasMaximalRWTFinset`, `maximalRWTConst`, `maximalRWTConstFinset`, `weakL1HeightRatio` (expressed using `MeasureTheory.eLorentzNorm`).
* **Theorem A**: `split_theorem_intro_finset` (finite collections) and `split_theorem_intro` (countable collections).
* **Theorem B & Theorem **: `no_split_theorem`, `split_counter1_cover`, `split_counter1`.
* **Theorem C**: `weaktype11` (finite collections) and `weaktype11_collection` (arbitrary indexed collections).
* **Section 2**: `generalSelectionFn`, `general_selection_lemma`, `approxCarlesonOrder`, `approxCarlesonTail`, `approxCarlesonLocalConst`, `approxCarlesonConst`, `approxCarlesonFun`, `general_correctness_upper`, `general_correctness`.
* **Section 3**: `measure_height_gt_le_avgHeight_mul`, `maximal_selection_lemma`, `approxCarlesonImprovedOrder`, `approxCarlesonImprovedTail`, `approxCarlesonImprovedConst`, `approxCarlesonImprovedSet`, `approxCarlesonImproved_key_ineq`, `maximal_general_thm_sparse`, `maximal_general_thm`, `maximal_coro_upper`, `maximal_coro`.
* **Section 4**: `split_theorem_finset_buckets`, `split_theorem_finset`, `split_theorem`, `split_theorem_optimal`, `split_theorem_set`, `IsGreedyBucketList`, `IsP1List`, `IsP1Seq`, `p1_decomposition_finset`.
* **Section 4 Dyadic Staircase Counterexample (`snippet.tex:780-889`, )**: `dyadicRectangle`, `IsDyadicRectangle`, `stairsRect`, `stairsDisjointPart`, `stairsOrigin`, `stairsPt`, `stairsMeasure`, `carlesonConst_stairsRect_le`, `le_carlesonConst_stairsRect`, `dyadic_rectangle_no_split`, `dyadic_rectangle_no_split_cover`, plus the `d = 1` and `d = 0` disproofs `errata_dyadic_rectangle_d1_false` and `errata_dyadic_rectangle_d0_false`.
* **Intended-domain non-vacuity**: `nonvacuity_dyadic_unit_interval_triple` and `nonvacuity_dyadic_nested_countable` verify joint satisfiability of the main theorem hypotheses on non-trivial dyadic collections on `ℝ` with respect to Lebesgue measure `volume`.
