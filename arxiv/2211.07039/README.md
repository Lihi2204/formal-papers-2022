# Approximating the $\lambda$-Low-Density Value (`arXiv:2211.07039`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of all compiled mathematical definitions, lemmas, observations, corollaries, algorithms, and theorems in *Approximating the lambda-low-density value* by Joachim Gudmundsson, Zijin Huang, and Sampson Wong (`arXiv:2211.07039`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Approximating the lambda-low-density value*
- **Author(s)**: Joachim Gudmundsson, Zijin Huang, Sampson Wong
- **Copyright**: \Copyright{Joachim Gudmundsson, Zijin Huang and Sampson Wong}
- **Source**: https://arxiv.org/abs/2211.07039 (`arXiv:2211.07039v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Upstream Reuse

The paper studies approximating the $\lambda$-low-density value of a set $S$ of $n$ line segments in $\mathbb{R}^2$—the minimum $\lambda \in \mathbb{N}$ such that every closed Euclidean ball $B$ of radius $r$ intersects at most $\lambda$ segments of length at least $r$. It develops:

1. An $O(n^2)$ 25-approximation algorithm via covering the stadium $P_s$ with a $5|s| \times 5|s|$ square $Q_s$ partitioned into 25 balls (§2.1).
2. An $O(n^2)$ 3-approximation algorithm using a sheared equilateral-triangle grid and three covering balls per grid triangle (§2.2).
3. An $O(n \log n + \lambda n)$ static 3-approximation algorithm using dyadic canonical squares, constant-time unit-RAM bit operations, preprocessing, compressed quadtree construction (Har-Peled Lemma 2.11), and ordered segment push-down (§3 & Appendix A).
4. A dynamic insertion algorithm maintaining a 3-approximation on a height-balanced AVL-backed compressed quadtree (Har-Peled Corollary 2.17 & Theorem 2.22) in $O(\log n + \lambda n)$ worst-case time and $O(\log n + \lambda^2)$ amortized time per segment (§3.4 & Appendix B).

Section 4 and Appendix C of the preprint present empirical measurements on twelve trajectory datasets and contain no formal mathematical claims.

The formalization builds directly on upstream libraries:
- **`Mathlib`**: `EuclideanSpace ℝ (Fin 2)`, `Metric.closedBall`, `segment ℝ`, `midpoint`, `Finset`, `Nat.log`, `Nat.clog`.
- **`Cslib`**: `Cslib.Algorithms.Lean.TimeM` (monadic time-complexity accounting) and `Cslib.Algorithms.Lean.MergeSort.MergeSort` ($O(n \log n)$ comparison sorting).
- **`CslibFrontier`**: `CslibFrontier.Computability.WordRAM.Structured` (structured word-RAM programs and execution bounds for constant-time bit operations) and `CslibFrontier.DataStructure.AVLTree.{Basic,Erase}` + `OrderedSet.Basic` (balanced AVL trees backing the dynamic compressed quadtree).

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2211_07039.lean` | Package umbrella re-exporting all submodules. |
| `Papers/arxiv_2211_07039/Defs.lean` | Segments, balls, `IsLowDensity`, `lowDensityValue`, scale/translation invariance, `lemma_same_size`, `obs_minkowski_sum`, `cor_o_lambda_Qs`, `cor_o_lambda_rect`, `alg25Approx`, and unit-square scaling. |
| `Papers/arxiv_2211_07039/ThreeApprox.lean` | Equilateral triangle cover (`lemma_3_approx`), 48,600 sheared-grid candidate balls (`balls3Approx`), and quadratic 3-approximation (`alg3ApproxQuadratic`, `thm_3_approx_correct`, `thm_3_approx_time`). |
| `Papers/arxiv_2211_07039/CanonicalSquare.lean` | Dyadic canonical squares, laminar containment, `Z`-order (`LinearOrder`), `lca`, and adjacent-LCA property. |
| `Papers/arxiv_2211_07039/CoverSquares.lean` | `O(1)` canonical-square cover (`coverCanonicalSquares`, $\le 121$ squares) and `lemma_split_constant`. |
| `Papers/arxiv_2211_07039/UnitRAM.lean` | Word-RAM programs for most significant separator (`lemma_find_most_significant_separator`) and `Z`-order / LCA comparison (`harPeled_cor_2_17`). |
| `Papers/arxiv_2211_07039/Preprocess.lean` | Generating, sorting, and deduplicating covering canonical squares (`lemma_preprocessing_complexity`). |
| `Papers/arxiv_2211_07039/QuadtreeBuild.lean` | Monotone-stack compressed quadtree construction (`clemma_quadtree_from_squares`) and associated-segment lists (`buildAssocNodes`). |
| `Papers/arxiv_2211_07039/QuadtreeAlgo.lean` | Ordered push-down (`lemma_quadtree_construction`), unit-square algorithm (`thm_quadtree_3_approx_unitSquare`), and general algorithm (`algQuadtree3ApproxGeneral`, `thm_quadtree_3_approx`). |
| `Papers/arxiv_2211_07039/DynamicTree.lean` | AVL-backed `DynQuadtree`, invariants (`DynQuadtree.Valid`), size bound (`DynQuadtree.Valid.card_tree_le`), and `DynQuadtree.pointLocation`. |
| `Papers/arxiv_2211_07039/DynamicTreeInsert.lean` | $O(\log n)$ square insertion (`DynQuadtree.insertSquare`, `DynQuadtree.insertSquare_spec`). |
| `Papers/arxiv_2211_07039/DynamicTreeDelete.lean` | $O(\log n)$ square deletion with degree-1 contraction (`DynQuadtree.deleteSquare`, `harPeled_thm_2_22`). |
| `Papers/arxiv_2211_07039/DynamicAlgoCore.lean` | `DynamicLowDensityState`, `DynamicLowDensityState.Valid`, `card_assoc_le_o_lambda` ($\le 225 \lambda$), `DynamicLowDensityState.Valid.isApproxLowDensity`, and Phases 1–3 of Algorithm 3. |
| `Papers/arxiv_2211_07039/DynamicAlgo.lean` | Phases 4–5 of Algorithm 3, `dynamicInsert`, `thm_insertion_worstCase`, `dynamicInsertAll`, and `thm_insertion`. |
| `Papers/arxiv_2211_07039/Witness.lean` | Non-degenerate 3-segment configuration of exact density $\lambda = 3$ witnessing joint non-vacuity (`nonvacuity_witness`). |

## Result Correspondence

All declarations below live in `namespace Papers.arxiv_2211_07039`.

| Paper item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Definition `def:low_density` (`main.tex:195-198`) | `IsLowDensity`, `lowDensityValue`, `IsOptimalBall`, `IsApproxLowDensity` |
| Lemma `lemma:same_size` (`main.tex:209-214`) | `lemma_same_size` |
| Algorithm 1 `alg:25-approximation` (`main.tex:240-254`) | `alg25Approx`, `alg25Approx_correct`, `alg25Approx_time` |
| Corollary `lemma:o_lambda` (`main.tex:259-262`) | `cor_o_lambda_Qs` |
| Observation `obs:minkowski_sum` (`main.tex:288-291`) | `obs_minkowski_sum` |
| Lemma `lemma:3-approx` (`main.tex:298-303`) | `threeBalls`, `lemma_3_approx` |
| Theorem `thm:3-approx` (`main.tex:343-349`) | `alg3ApproxQuadratic`, `thm_3_approx_correct`, `thm_3_approx_time` |
| Lemma `lemma:split_constant` (`main.tex:393-396`, App. A `main.tex:692-720`) | `coverCanonicalSquares`, `lemma_split_constant` |
| Lemma `lemma:find_most_significant_separator` (`main.tex:419-430`) | `findMostSignificantSeparatorCode`, `lemma_find_most_significant_separator` |
| Lemma `lemma:preprocessing_complexity` (`main.tex:451-454`) | `preprocessSquares`, `lemma_preprocessing_complexity` |
| Lemma `clemma:quadtree_from_squares` (Har-Peled Lem. 2.11, `main.tex:463-466`) | `buildCompressedQuadtree`, `clemma_quadtree_from_squares` |
| Corollary `cor:o_lambda` (`main.tex:476-479`) | `cor_o_lambda_rect`, `CanonicalSquare.card_segmentsIntersecting_le` |
| Lemma `lemma:quadtree_construction` (`main.tex:483-486`) | `buildPushedQuadtree`, `lemma_quadtree_construction` |
| Algorithm 2 `alg:quadtree_3-approx` & Theorem `thm:quadtree_3-approx` (`main.tex:498-528`) | `algQuadtree3Approx`, `thm_quadtree_3_approx_unitSquare`, `algQuadtree3ApproxGeneral`, `thm_quadtree_3_approx` |
| Har-Peled Corollary 2.17 (`main.tex:744-746`) | `zOrderCompareCode`, `harPeled_cor_2_17` |
| Theorem `cthm:quadtree_operations` (Har-Peled Thm. 2.22, `main.tex:750-753`) | `DynQuadtree`, `DynQuadtree.pointLocation`, `DynQuadtree.insertSquare`, `DynQuadtree.deleteSquare`, `harPeled_thm_2_22` |
| Algorithm 3 `alg:insert` & Theorem `thm:insertion` (`main.tex:531-533, 757-792`) | `dynamicInsert`, `thm_insertion_worstCase`, `dynamicInsertAll`, `thm_insertion` |
| Joint non-vacuity witness (all 5 algorithms on $\lambda = 3$) | `witnessSegments`, `nonvacuity_witness` |

## Formalization Notes

During formalization of `arXiv:2211.07039`, we noted and resolved four minor technical slips in the preprint's formulas and intermediate arguments (each accompanied by a compiling witness theorem under standard Lean axioms) plus one data-structure detail in Algorithm 3:

1. **Ball $A$ center sign in `lemma:3-approx` (`main.tex:284,306`)**: For an upward equilateral triangle $T$ centered at $(x, y)$, the text lists the first ball center as $(x - (\frac{\sqrt{3}}{4} + \frac{1}{36})|s|,\; y - (\frac{1}{4} + \frac{1}{36\sqrt{3}})|s|)$ with a minus sign on the $y$-offset, placing both balls $A$ and $B$ below $y$. As witnessed by `Papers.arxiv_2211_07039.literal_three_balls_not_cover`, those literal three balls leave a top-left boundary point of the optimal ball centered at $(x, y)$ uncovered for every $|s| > 0$. By symmetry with ball $C$, flipping the $y$-offset of ball $A$ to $+(\frac{1}{4} + \frac{1}{36\sqrt{3}})|s|$ yields the intended three-fold symmetric arrangement (matching Figure 3 of the paper), for which `Papers.arxiv_2211_07039.lemma_3_approx` proves full coverage.
2. **Unit-square scaling for $Q_s$ (`main.tex:357`)**: Scaling and translating segment endpoints into $[0, 1]^2$ does not guarantee that the expanded $5|s| \times 5|s|$ squares $Q_s$ stay inside $[0, 1]^2$; `Papers.arxiv_2211_07039.unitSquare_endpoints_Qs_not_subset` exhibits a segment with endpoints in $[0, 1]^2$ whose $Q_s$ extends outside $[0, 1]^2$. Using `Papers.arxiv_2211_07039.exists_scaling_Qs_subset_openUnitSquare`, we scale and translate so that every $Q_s \subset (0, 1)^2$ while preserving exact $\lambda$-low-density values (`lowDensityValue_image_scaleTranslate`), giving the general theorem `thm_quadtree_3_approx` for arbitrary non-degenerate segments in $\mathbb{R}^2$.
3. **Intermediate square level in Appendix A (`main.tex:706-716`)**: In the proof of `lemma:split_constant`, defining $c = -\lceil \log_2 \max(|a - k/2^i|, |b - k'/2^j|) \rceil$ does not always imply $c > \max(i, j)$ when $Q_s$ is much wider on one side of its most significant separator than the distance from the separator to the next coarser grid line; `Papers.arxiv_2211_07039.appendixA_separator_level_note` exhibits a concrete instance where $c \le \max(i, j)$. We prove `lemma_split_constant` directly by covering $Q_s$ with the grid cells of level `targetLevel |s|` (side length in $(|s|/2, |s|]$) intersecting $Q_s$, yielding at most $121$ disjoint canonical squares inside a $7|s| \times 7|s|$ neighborhood of $s$.
4. **Center-containment test for half-open canonical squares (`main.tex:740`)**: Modeling canonical squares as half-open dyadic cells $[a, a+r) \times [b, b+r)$, the root $[0, 1)^2$ has center $(1/2, 1/2)$, which lies in its top-right child $[1/2, 1)^2$ even though the root is not a subset of its child (`Papers.arxiv_2211_07039.CanonicalSquare.root_center_mem_tr_halfOpen`). Testing containment in the open interior `CanonicalSquare.openSet` (equivalently prefix order `c₁.toPath <+: c₂.toPath`) cleanly restores the exact equivalence `c₁.center ∈ c₂.openSet ↔ c₂.toPath <+: c₁.toPath` used in `UnitRAM.lean` (`harPeled_cor_2_17`).
5. **Dynamic parent-list inheritance and incremental ball updates (`main.tex:757-792`)**: In Algorithm 3 (`alg:insert`), maintaining the sentinel root `CanonicalSquare.root` ensures every non-root node has a parent, and inheriting all intersecting segments from the parent `v_p` (rather than filtering to segments of length $\ge |s|$) ensures that future shorter segments inserted below $v$ still discover all longer intersecting segments while preserving $|{\rm inter}(v)| \le \lambda$. Deduplicating affected old segments across visited nodes' associated lists (each of size $\le 225\lambda$ by `card_assoc_le_o_lambda`) and incrementing their maintained candidate-ball counts yields the exact $O(\log n + \lambda n)$ worst-case bound (`thm_insertion_worstCase`) and $O(\log n + \lambda^2)$ amortized bound (`thm_insertion`).
