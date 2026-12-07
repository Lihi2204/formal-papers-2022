# Greedy Approximation Algorithms for Sparse Collections (`arXiv:2202.10267`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Guillermo Rey, *Greedy approximation algorithms for sparse collections* (`arXiv:2202.10267`, Publicacions Matemàtiques, DOI `10.5565/publmat6812411`).

All modules compile under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or external axiomatic pillars. Every compiled definition, lemma, algorithm, theorem, corollary, remark, and counterexample in `snippet.tex` is proved; for the unlabelled dyadic-rectangle counterexample (Theorem 4.4 at `snippet.tex:780-784`), the formalization supplies both the amended theorem under the sharp dimension hypothesis `2 ≤ d` and formal disproofs at `d = 1` and `d = 0` (see `## Formalization Notes`).

## Formalization Notes

Source checked: `snippet.tex` (`arXiv:2202.10267`, Guillermo Rey, *Greedy approximation algorithms for sparse collections*).

### Missing Ambient Dimension Bound (`2 ≤ d`) in Dyadic Rectangle Counterexample (Theorem 4.4)

* **Location**: `snippet.tex:780-784` (Section 4, unlabelled Theorem 4.4 before the end of the paper).
* **Compiled statement**: Asserts that there exists a measure $\mu$ on $\mathbb{R}^d$ such that for every integer $N \ge 1$ and $\Lambda \ge 2$, there is a finite collection $\mathcal{E}$ of dyadic rectangles with $\|\mathcal{E}\|_{\mathrm{Carleson}(\mu)} \le \Lambda$ whose partitions into $N$ subfamilies always have at least one subfamily with Carleson constant $\ge \frac{1}{2}\Lambda$.
* **Note**: The ambient dimension $d$ is not constrained in the theorem statement, whereas the staircase rectangles $R_m^j = [0, 2^m) \times [j, j + 2^{-m})$ constructed in the proof (`snippet.tex:785-889`) require at least two coordinate directions ($d \ge 2$). In dimension $d = 1$, every finite collection of dyadic rectangles consists of 1D dyadic intervals, for which the dyadic maximal operator satisfies the restricted weak-type estimate $(\eta, \eta^{-1})$ with respect to *every* Borel measure $\mu$ on $\mathbb{R}$ (`Papers.arxiv_2202_10267.dyadicRectangle_one_hasMaximalRWTFinset`). Applying the finite splitting theorem (`Papers.arxiv_2202_10267.split_theorem_finset`) at $\eta = 1/2$, $M = 2$, and $\gamma = 1/4$ shows that for $\Lambda = 10$ and $N = 81$, every finite collection of dyadic intervals with Carleson constant at most $10$ admits an $81$-partition whose pieces all have Carleson constant at most $4 < 5 = \Lambda / 2$.
* **Formalized disproof and repair**:
  * Disproof at $d = 1$: `Papers.arxiv_2202_10267.errata_dyadic_rectangle_d1_false` (`Papers/arxiv_2202_10267/ErrataCounterexamples.lean`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
  * Disproof at $d = 0$: `Papers.arxiv_2202_10267.errata_dyadic_rectangle_d0_false` (`Papers/arxiv_2202_10267/ErrataCounterexamples.lean`).
  * Amended theorem for `2 ≤ d`: `Papers.arxiv_2202_10267.dyadic_rectangle_no_split` and `Papers.arxiv_2202_10267.dyadic_rectangle_no_split_cover` (`Papers/arxiv_2202_10267/Counterexamples.lean`), embedding $[0, 2^m) \times [j, j + 2^{-m}) \times [0, 1)^{d-2}$ in $\mathbb{R}^d$.

### Non-Degeneracy Guard in Algorithm Lower Bounds (Theorem 2.2 and Corollary 3.3)

* **Location**: `snippet.tex:390-427` (Algorithm 1 and Theorem 2.2) and `snippet.tex:558-635` (Algorithm 2 and Corollary 3.3).
* **Adjustment**: `Papers.arxiv_2202_10267.general_correctness` (`Papers/arxiv_2202_10267/GeneralAlgo.lean`) and `Papers.arxiv_2202_10267.maximal_coro` (`Papers/arxiv_2202_10267/MaximalAlgo.lean`) require `hpos : ∃ i ∈ s, 0 < μ (R i)` for the two-sided inequality `A ≤ ‖ℰ‖_{Carleson(μ)} ≤ ...`.
* **Reason**: Both Algorithm 1 (`snippet.tex:394`) and Algorithm 2 (`snippet.tex:562`) initialize `A = 1`, so `1 ≤ A` always holds. When `s = ∅` or `μ (R i) = 0` for every `i ∈ s`, `‖ℰ‖_{Carleson(μ)} = 0` (under the paper's `0 / 0 = 0` convention at `snippet.tex:348`), making the lower bound `A ≤ ‖ℰ‖_{Carleson(μ)}` false (`1 ≤ 0`), as formalized in `Papers.arxiv_2202_10267.algorithm_lower_bound_requires_pos` (`Papers/arxiv_2202_10267/ErrataCounterexamples.lean`). The upper bounds (`general_correctness_upper` and `maximal_coro_upper`) are proved unconditionally without `hpos`.

### Finite Carleson Constant Guard in Countable Splitting (Theorem A and Theorem 4.1)

* **Location**: `snippet.tex:283-290` (Theorem A) and `snippet.tex:651-665` (Theorem 4.1).
* **Adjustment**: The countable splitting theorems `split_theorem`, `split_theorem_optimal`, `split_theorem_set`, and `split_theorem_intro` (`Papers/arxiv_2202_10267/Splitting.lean`) include `hcar : carlesonConst μ R ≠ ⊤`.
* **Reason**: Any collection partitioned into `N` `γ`-sparse subcollections (`γ > 0`) has finite Carleson constant `‖ℰ‖_{Carleson(μ)} ≤ N γ⁻¹ < ∞`, so finiteness of `‖ℰ‖_{Carleson(μ)}` is implicitly necessary whenever a countable collection is partitioned into finitely many sparse or Carleson-bounded subcollections, as formalized on the constant `[0, 1)` family in `Papers.arxiv_2202_10267.countable_splitting_requires_finite_carleson` (`Papers/arxiv_2202_10267/ErrataCounterexamples.lean`). The finite-collection counterparts (`split_theorem_finset` and `split_theorem_intro_finset`) require no such hypothesis since `carlesonConstFinset μ R s ≤ s.card < ∞`.

### Threshold Bound (`η < 1/2`) and Finite Collections in `(P₁)` Decomposition (Remark 4.2)

* **Location**: `snippet.tex:725-733` (Remark 4.2).
* **Adjustment**: `Papers.arxiv_2202_10267.p1_decomposition_finset` (`Papers/arxiv_2202_10267/Splitting.lean`) is stated for finite collections `s : Finset ι` under `hη : (2⁻¹ : ℝ≥0∞) < 1 - η` (i.e., `η < 1/2`).
* **Reason**: Remark 4.2 invokes Theorem 4.1 with `γ = 1/2`, which requires `1/2 < 1 - η` when the restricted weak-type hypothesis Eq. (1.4) (`snippet.tex:261-263`) is assumed at a single threshold `η`. When `η ≥ 1/2` (e.g., `η = 3/4`), the finite family `R_i = A ∪ E_i` with `μ(A) = 2/3` and pairwise-disjoint `E_i` of measure `1/3` satisfies `‖ℰ‖_{Carleson(μ)} ≤ 3` and Eq. (1.4) with `M = 4` uniformly in `#ℰ`, yet every `(P₁)` sublist has length at most `1`, so no bucket bound depending only on `(M, η, ‖ℰ‖_{Carleson(μ)})` holds (`Papers.arxiv_2202_10267.p1_decomposition_requires_eta_lt_half`). Furthermore, infinite countable collections such as `[0, 2^{-n})` (`n ∈ ℕ`) admit no `ℕ`-indexed `(P₁)` sequence (`Papers.arxiv_2202_10267.dyadicNested_no_isP1Seq`) without reversing the order type; hence the `(P₁)` list decomposition is formalized for finite collections (with bucket count bounded independently of `#s`), while `split_theorem` at `γ = 2⁻¹` provides a finite `(1/2)`-sparse partition for countable collections with finite Carleson constant.

## Source & Attribution

- **Title**: *Greedy approximation algorithms for sparse collections*
- **Author(s)**: Guillermo Rey
- **Copyright**: Copyright © 2024 Guillermo Rey (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.10267 (`arXiv:2202.10267v1`); DOI: https://doi.org/10.5565/publmat6812411; Publicacions Matemàtiques
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2202_10267/Defs.lean) | Shadow, height, average height, Carleson & sparse constants, maximal operator, restricted weak-type condition `(1.4)`, and weak-`L¹` height ratio |
| [`GeneralAlgo.lean`](Papers/arxiv_2202_10267/GeneralAlgo.lean) | Section 2 selection lemma, algorithm `ApproximateCarleson`, and `O(log(e + A))` theorem |
| [`MaximalAlgo.lean`](Papers/arxiv_2202_10267/MaximalAlgo.lean) | Section 3 maximal selection lemma, improved algorithm, ordered-tail theorem, Carleson equivalence corollary, and Theorem C (`weaktype11`) |
| [`Splitting.lean`](Papers/arxiv_2202_10267/Splitting.lean) | Section 4 finite and countable splitting theorems, `(P₁)` decomposition remark, and Theorem A (`SplitTheorem`) |
| [`Counterexamples.lean`](Papers/arxiv_2202_10267/Counterexamples.lean) | Theorem B (`NoSplitTheorem`, Theorem 4.3) on `ℝ` and the `2 ≤ d` dyadic staircase counterexample (Theorem 4.4, Figure 1) |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2202_10267/ErrataCounterexamples.lean) | 1D dyadic maximal inequality, `d = 1` and `d = 0` disproofs of Theorem 4.4 (`snippet.tex:780-784`), side-condition counterexamples, and non-vacuity checks under `volume` |

## Source Correspondence

All declarations live in `namespace Papers.arxiv_2202_10267`:

* **Section 1 & Definitions (Eq. `(1.1)`, Definition 1, Eq. `(1.4)`)**: `shadow`, `height`, `avgHeight`, `carlesonConst`, `carlesonConstFinset`, `IsSparse`, `IsSparseFinset`, `sparseConst`, `sparseConstFinset`, `carlesonConst_le_inv_of_isSparse`, `collectionMaximal`, `collectionMaximalFinset`, `HasMaximalRWT`, `HasMaximalRWTFinset`, `maximalRWTConst`, `maximalRWTConstFinset`, `weakL1HeightRatio` (expressed using `MeasureTheory.eLorentzNorm`).
* **Theorem A (`snippet.tex:283-290`)**: `split_theorem_intro_finset` (finite collections) and `split_theorem_intro` (countable collections).
* **Theorem B (`snippet.tex:299-306`) & Theorem 4.3 (`snippet.tex:736-743`)**: `no_split_theorem`, `split_counter1_cover`, `split_counter1`.
* **Theorem C (`snippet.tex:312-319`)**: `weaktype11` (finite collections) and `weaktype11_collection` (arbitrary indexed collections).
* **Section 2 (Lemma 2.1, Algorithm 1, Theorem 2.2)**: `generalSelectionFn`, `general_selection_lemma`, `approxCarlesonOrder`, `approxCarlesonTail`, `approxCarlesonLocalConst`, `approxCarlesonConst`, `approxCarlesonFun`, `general_correctness_upper`, `general_correctness`.
* **Section 3 (Eq. `(3.4)`, Lemma 3.1, Algorithm 2, Theorem 3.2, Corollary 3.3)**: `measure_height_gt_le_avgHeight_mul`, `maximal_selection_lemma`, `approxCarlesonImprovedOrder`, `approxCarlesonImprovedTail`, `approxCarlesonImprovedConst`, `approxCarlesonImprovedSet`, `approxCarlesonImproved_key_ineq`, `maximal_general_thm_sparse`, `maximal_general_thm`, `maximal_coro_upper`, `maximal_coro`.
* **Section 4 (Theorem 4.1, Remark 4.2)**: `split_theorem_finset_buckets`, `split_theorem_finset`, `split_theorem`, `split_theorem_optimal`, `split_theorem_set`, `IsGreedyBucketList`, `IsP1List`, `IsP1Seq`, `p1_decomposition_finset`.
* **Section 4 Dyadic Staircase Counterexample (Theorem 4.4 at `snippet.tex:780-889`, Figure 1, Eqs. `(4.6)`–`(4.7)`)**: `dyadicRectangle`, `IsDyadicRectangle`, `stairsRect`, `stairsDisjointPart`, `stairsOrigin`, `stairsPt`, `stairsMeasure`, `carlesonConst_stairsRect_le`, `le_carlesonConst_stairsRect`, `dyadic_rectangle_no_split`, `dyadic_rectangle_no_split_cover`, plus the `d = 1` and `d = 0` disproofs `errata_dyadic_rectangle_d1_false` and `errata_dyadic_rectangle_d0_false`.
* **Side-condition counterexamples**: `algorithm_lower_bound_requires_pos`, `countable_splitting_requires_finite_carleson`, `p1_decomposition_requires_eta_lt_half`, and `dyadicNested_no_isP1Seq`.
* **Intended-domain non-vacuity**: `nonvacuity_dyadic_unit_interval_triple` and `nonvacuity_dyadic_nested_countable` verify joint satisfiability of the main theorem hypotheses on non-trivial dyadic collections on `ℝ` with respect to Lebesgue measure `volume`.
