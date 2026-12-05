# On the Longest Flip Sequence to Untangle Segments in the Plane (`arXiv:2210.12036`)

Lean 4 (`v4.36.0`) formalization, under standard Lean axioms, of *On the Longest Flip Sequence to Untangle Segments in the Plane* (`arXiv:2210.12036`) by Guilherme D. da Fonseca, Yan Gerard, and Bastien Rivier.

## Source & Attribution

- **Title**: *On the Longest Flip Sequence to Untangle Segments in the Plane*
- **Author(s)**: Guilherme D. da Fonseca, Yan Gerard, Bastien Rivier
- **Copyright**: Copyright © 2022 Guilherme D. da Fonseca, Yan Gerard, Bastien Rivier (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.12036v2 (`arXiv:2210.12036v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Module Overview

All definitions, lemmas, and theorems in `main.tex` are formalized under standard Lean axioms on Euclidean planar carriers (`EuclideanSpace ℝ (Fin 2)`) inside `namespace Papers.arxiv_2210_12036`, reusing general-position and convex-position predicates together with planar segment-crossing and point-perturbation results from `PaperLib`:

- **`Papers/arxiv-2210.12036/Defs.lean`** (§1.2, `main.tex:95-109`):
  - Proper planar segment-segment crossings (`SegmentsCross`) and affine line-segment crossings (`LineCrossesSegment`) on segments in $\binom{P}{2}$ (`ValidSeg`).
  - Flips $f = (s_1, s_2 \twoheadrightarrow s_1', s_2')$ (`Flip`, `Flip.IsValidOn`, `Flip.Applicable`, `Flip.apply`), vertex degrees (`vertexDegree`), flip sequences (`FlipSequence`), and distinct 4-segment flip sets (`Flip.segmentSet`, `FlipSequence.distinctFlipCount`).
  - Line and crossing potentials (`linePotential`, `totalLinePotential`, `crossingPotential`) and Van Leeuwen's cubic upper bound $m \le n^3$ (`flipSequence_length_le_cube`).
  - The four reconfiguration versions (`IsMultigraphOn`, `IsMonochromaticMatchingOn`, `IsRedBlueMatchingOn`, `IsTSPTourOn`), version abstraction (`SegmentVersion`), extremal flip-sequence lengths $\mathbf{D}_\Pi(n)$ (`maxFlipLength`, `D_G`, `D_MM`, `D_RB`, `D_TSP`), and property monotonicity (`maxFlipLength_mono`).
- **`Papers/arxiv-2210.12036/MatchingReductions.lean`** and **`Papers/arxiv-2210.12036/Reductions.lean`** (§2, `main.tex:111-162`, and §1, `main.tex:65, 67`):
  - **Theorem 2.1 (`thm:reduction`, `main.tex:116-124`)**: `Papers.arxiv_2210_12036.thm_reduction` (together with `D_G_le_D_MM`, `D_MM_eq_D_G`, `two_mul_D_MM_le_D_RB`, `two_mul_D_RB_le_D_TSP`, `D_TSP_le_D_MM`) proving $\mathbf{D}_{\mathtt{MM}}(n) = \mathbf{D}_{\mathtt{G}}(n)$, $2\mathbf{D}_{\mathtt{MM}}(n) \le \mathbf{D}_{\mathtt{RB}}(2n) \le \mathbf{D}_{\mathtt{MM}}(2n)$, and $2\mathbf{D}_{\mathtt{RB}}(n) \le \mathbf{D}_{\mathtt{TSP}}(3n) \le \mathbf{D}_{\mathtt{MM}}(3n)$ for all $n > 0$.
  - Introduction sandwiches `D_MM_le_D_RB_two_mul` ($\mathbf{D}_{\mathtt{MM}}(n) \le \mathbf{D}_{\mathtt{RB}}(2n) \le \mathbf{D}_{\mathtt{MM}}(2n)$) and `D_MM_le_D_TSP_six_mul` ($\mathbf{D}_{\mathtt{MM}}(n) \le \mathbf{D}_{\mathtt{TSP}}(6n) \le \mathbf{D}_{\mathtt{MM}}(6n)$ for $n > 0$), plus concrete witness `one_le_D_MM_two`.
- **`Papers/arxiv-2210.12036/TriangleCrossing.lean`** and **`Papers/arxiv-2210.12036/NearConvex.lean`** (§3, `main.tex:165-220`, and §1, `main.tex:71`):
  - Open-triangle crossing-change bound (`crossingPotential_apply_le_add_triangle_points`), combined potential $\Phi(M) = \Phi_X(M) + \Phi_L(M)$ over $L = L_1 \cup L_2$ (`nearConvexLines`), and strict unit decrease per flip (`nearConvexPotential_step_drop`).
  - Convex-position upper bound $m \le \binom{n}{2}$ (`convex_monochromaticMatching_flipSeq_le_choose_two`) and unified near-convex bound $m \le (2t + 3)n^2$ for all $t \ge 0$ (`nearConvex_monochromaticMatching_flipSeq_le`).
  - **Theorem 3.1 (`thm:ConvexToGeneralBis`, `main.tex:171-174`)**: `Papers.arxiv_2210_12036.thm_convexToGeneralBis` and `Papers.arxiv_2210_12036.thm_convexToGeneralBis_bigO` proving $m \le 5 t n^2$ ($\mathcal{O}(t n^2)$) for $1 \le t$, paired with `not_nearConvex_bound_at_t_zero` and non-convex witness `nearConvex_nonvacuity_witness`.
- **`Papers/arxiv-2210.12036/DistinctFlips.lean`** (§4, `main.tex:223-262`):
  - Intrinsic flip potential drop `flipLineDrop`, proved independent of the ambient multiset (`totalLinePotential_sub_eq_flipLineDrop`) and invariant under 4-segment-set equality (`flipLineDrop_eq_of_segmentSet_eq`).
  - **Lemma 4.2 (`lem:bigDrops`, `main.tex:235-238`)**: `Papers.arxiv_2210_12036.lem_bigDrops` and `Papers.arxiv_2210_12036.lem_bigDrops_bigO` proving $(2n^3)/k$ ($\mathcal{O}(n^3/k)$) for $1 \le k$, paired with `not_bigDrops_bound_at_nonpos_k`.
  - **Lemma 4.3 (`lem:smallDrops`, `main.tex:243-245`)**: `Papers.arxiv_2210_12036.lem_smallDrops` and `Papers.arxiv_2210_12036.lem_smallDrops_bigO` proving $8 n^2 k^2$ ($\mathcal{O}(n^2 k^2)$) for all $k \in \mathbb{Z}$ via angular sweep.
  - **Theorem 4.1 (`thm:distinct`, `main.tex:228-231`)**: `Papers.arxiv_2210_12036.thm_distinct` and `Papers.arxiv_2210_12036.thm_distinct_bigO` (plus version specializations `thm_distinct_multigraph`, `thm_distinct_monochromaticMatching`, `thm_distinct_redBlueMatching`, `thm_distinct_tsp`) proving `distinctFlipCount ≤ 34 * n ^ (8 / 3)` ($\mathcal{O}(n^{8/3})$) across all versions.
- **`Papers/arxiv-2210.12036.lean`**: Root umbrella re-exporting all six paper modules.

## Formalization Notes

- **Theorem 3.1 (`thm:ConvexToGeneralBis`, `main.tex:171-174`, `arXiv:2210.12036`) — positivity of $t$ in the multiplicative form $c \cdot t \cdot n^2$**: Theorem 3.1 states that if all except $t$ points of $P$ are in convex position, the length of a monochromatic-matching flip sequence is $\mathcal{O}(t n^2)$. At the boundary value $t = 0$ (all points in convex position), any literal multiple $c \cdot 0 \cdot n^2$ vanishes, whereas two crossing diagonals on the unit square ($n = 2$, four points in convex position) admit a valid flip sequence of length $m = 1$ (`Papers.arxiv_2210_12036.not_nearConvex_bound_at_t_zero`). Following the paper's potential $\Phi = \Phi_X + \Phi_L$, `Papers.arxiv_2210_12036.nearConvex_monochromaticMatching_flipSeq_le` proves $m \le (2t + 3)n^2$ for all $t \ge 0$ (alongside the sharp convex bound $m \le \binom{n}{2}$ in `Papers.arxiv_2210_12036.convex_monochromaticMatching_flipSeq_le_choose_two`), and `Papers.arxiv_2210_12036.thm_convexToGeneralBis` / `Papers.arxiv_2210_12036.thm_convexToGeneralBis_bigO` state the multiplicative $\mathcal{O}(t n^2)$ bound ($m \le 5 t n^2$) under the clarified hypothesis $1 \le t$.
- **Lemma 4.2 (`lem:bigDrops`, `main.tex:235-238`, `arXiv:2210.12036`) — positivity of threshold $k$ in $\mathcal{O}(n^3 / k)$**: Lemma 4.2 writes "For any integer $k$, the number of flips $f$ in a flip sequence with $\Phi(M) - \Phi(M') \ge k$ is $\mathcal{O}(n^3 / k)$." Dividing by $k$ requires $1 \le k$: for $k \le 0$ (for example $k = 0$), every valid flip satisfies $\Phi(M) - \Phi(M') \ge 2 \ge k$ while $(c n^3) / k \le 0$, as witnessed on the unit square ($n = 2, m = 1$) by `Papers.arxiv_2210_12036.not_bigDrops_bound_at_nonpos_k`. Under the clarified hypothesis $1 \le k$, `Papers.arxiv_2210_12036.lem_bigDrops` and `Papers.arxiv_2210_12036.lem_bigDrops_bigO` establish the bound $(2 n^3) / k$. By contrast, Lemma 4.3 (`lem:smallDrops`, `main.tex:243-245`) holds for every integer $k \in \mathbb{Z}$ without restriction (`Papers.arxiv_2210_12036.lem_smallDrops`), since $\Phi(M) - \Phi(M') \ge 2$ makes the set of flips with drop $< k$ empty whenever $k \le 2$.
