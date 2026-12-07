# The Geodesic Cover Problem for Butterfly Networks (`arXiv:2210.12675v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization (`Papers.arxiv_2210_12675`) of all results and proofs in Paul Manuel, Sandi Klavžar, R. Prabha, and Andrew Arokiaraj, *The geodesic cover problem for butterfly networks* (`geodesic_cover_problem.tex`, `arXiv:2210.12675v3`, *Fundamenta Informaticae* 194(3), 2025). Every declaration lives strictly inside `namespace Papers.arxiv_2210_12675` and is verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Formalization Notes

During formalization of `geodesic_cover_problem.tex` (`arXiv:2210.12675v3`, *Fundamenta Informaticae* 194(3), 2025), we verified all main theorems ( through ) and observed the following regarding small-dimension values and minor prose slips:

1. **Small-dimension remark following Theorem  (`geodesic_cover_problem.tex:747`, `arXiv:2210.12675v3`)**:
   - Following Theorem  ($\mathrm{gcover}(\mathrm{BF}(r)) = \lceil (2/3) 2^r \rceil$ for $r \ge 5$), line 747 remarks that *"we require $r \ge 5$ because $\ell = \lfloor \frac{2^{r-3}}{3} \rfloor$ is well-defined only when $r \ge 5$. It can be checked by hand that $\mathrm{gcover}(\mathrm{BF}(1)) = 2$, $\mathrm{gcover}(\mathrm{BF}(2)) = 4$, $\mathrm{gcover}(\mathrm{BF}(3)) = 6$ and $\mathrm{gcover}(\mathrm{BF}(4)) = 12$."*
   - **Cases $r = 1$ and $r = 3$ (confirmed)**: Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), `Papers.arxiv_2210_12675.butterflyGraph_one_geodesicCoverNum_witness` proves $(\mathrm{butterflyGraph}\ 1).\mathrm{geodesicCoverNum} = 2 = \lceil (2/3) \cdot 2^1 \rceil$, and `Papers.arxiv_2210_12675.butterflyGraph_three_geodesicCoverNum_witness` proves $(\mathrm{butterflyGraph}\ 3).\mathrm{geodesicCoverNum} = 6 = \lceil (2/3) \cdot 2^3 \rceil$.
   - **Case $r = 2$ ($\mathrm{gcover}(\mathrm{BF}(2)) = 3 \ne 4$)**: Under standard Lean axioms, `Papers.arxiv_2210_12675.butterflyGraph_two_geodesicCoverNum_witness` and `Papers.arxiv_2210_12675.butterflyGraph_two_geodesicCoverNum_ne_four` prove that the three diametral geodesics `{p1, p2, p3}` cover all $12$ vertices of $\mathrm{BF}(2)$, which together with the $r \ge 1$ lower bound `ceil_two_thirds_le_geodesicCoverNum_butterflyGraph_of_one_le` yields $(\mathrm{butterflyGraph}\ 2).\mathrm{geodesicCoverNum} = 3 = \lceil (2/3) \cdot 2^2 \rceil \ne 4$.
   - **Case $r = 4$ ($\mathrm{gcover}(\mathrm{BF}(4)) = 11 \ne 12$) and Stage 1–3 validity for $r \ge 4$**: Taking $\ell = \lfloor 2^{4-3}/3 \rfloor = 0$ in Case 2 ($2^{4-3} = 3 \cdot 0 + 2$) of the paper's Stage 1–3 construction (`butterflyUpperCover` with `stage3RemA`, `stage3RemB`, `stage3RemC`) already yields a valid geodesic cover of size $4 + 4 + 3 = 11$ for $\mathrm{BF}(4)$ (`isGeodesicCover_butterflyUpperCover` and `geodesicCoverNum_butterflyGraph_le_of_four_le` for all $r \ge 4$). Combining this with the lower bound `ceil_two_thirds_le_geodesicCoverNum_butterflyGraph`, `Papers.arxiv_2210_12675.butterflyGraph_four_geodesicCoverNum_witness` and `Papers.arxiv_2210_12675.butterflyGraph_four_geodesicCoverNum_ne_twelve` prove under standard Lean axioms that $(\mathrm{butterflyGraph}\ 4).\mathrm{geodesicCoverNum} = 11 = \lceil (2/3) \cdot 2^4 \rceil \ne 12$. Together with the $r = 1, 2, 3$ witnesses, `Papers.arxiv_2210_12675.geodesicCoverNum_butterflyGraph_eq_of_one_le` establishes $(\mathrm{butterflyGraph}\ r).\mathrm{geodesicCoverNum} = \lceil (2/3) \cdot 2^r \rceil$ for every $r \ge 1$.
   - **Downstream impact**: None; Theorem  (`geodesicCoverNum_butterflyGraph_eq`) is stated for $r \ge 5$ and holds verbatim without modification.
2. **Notation typos in Section 3 prose**:
   - In  (`geodesic_cover_problem.tex:367`) and  (`geodesic_cover_problem.tex:401`), *"If $U$ and $V$ are as above"* refers to $U$ and $W$; the formal statements use `levelZeroSet r` ($U$) and `levelLastSet r` ($W$).
   - At `geodesic_cover_problem.tex:660`, the prose lists $W^r_4 = \{w^r_x, w^b_y\}$ and repeats $W^r_4 = \{w^b_x, w^b_y\}$, whereas the accompanying tables (`geodesic_cover_problem.tex:694,730`) give $W^r_4 = \{w^r_x, w^r_y\}$ and $W^b_4 = \{w^b_x, w^b_y\}$, which the Lean definitions follow.

## Source & Attribution

- **Title**: *The geodesic cover problem for butterfly networks*
- **Author(s)**: Paul Manuel, Sandi Klavzar, R. Prabha, Andrew Arokiaraj
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2210.12675 (`arXiv:2210.12675v3`); DOI: https://doi.org/10.46298/fi.10201; Fundamenta Informaticae, Volume 194, Issue 3 (October 27, 2025) fi:10201
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Notes

- All compiled lemmas, observations, properties, propositions, theorems, and corollaries in `geodesic_cover_problem.tex` (`arXiv:2210.12675v3`) are proved under standard Lean axioms using canonical shared butterfly-graph, geodesic-cover, and metric carriers (`PaperLib.Combinatorics.SimpleGraph.ButterflyGraph`, `PaperLib.Combinatorics.SimpleGraph.GeodesicCover`, and `PaperLib.Combinatorics.VertexSpan.Metric`).
- While Theorem  (`geodesicCoverNum_butterflyGraph_eq`) holds for $r \ge 5$, the Stage 1–3 construction actually works for all $r \ge 4$ (`geodesicCoverNum_butterflyGraph_eq_of_four_le`), and together with explicit witnesses for $r = 1, 2, 3$ the formula $\mathrm{gcover}(\mathrm{BF}(r)) = \lceil (2/3) \cdot 2^r \rceil$ holds for all $r \ge 1$ (`geodesicCoverNum_butterflyGraph_eq_of_one_le`), correcting the line-747 values $\mathrm{gcover}(\mathrm{BF}(2)) = 4$ and $\mathrm{gcover}(\mathrm{BF}(4)) = 12$ to $3$ and $11$, respectively; see `## Formalization Notes`.

## Module Map

| Module | Summary |
| :--- | :--- |
| `Papers/arxiv_2210_12675.lean` | Public root module re-exporting all 12 submodules |
| `Papers/arxiv_2210_12675/Preliminaries.lean` | Section 2: maximal-geodesic reduction, $\mathrm{gcover}(K_{r,r})$, boundary-level & degree-2 rigidity, witnesses |
| `Papers/arxiv_2210_12675/Defs.lean` | Normal parametrizations (`normalU`, `normalW`), partitions `A`–`D`, colorings,  |
| `Papers/arxiv_2210_12675/UpperBoundDefs.lean` | Section 3.2: Stage 1–3 walks, index bijections, finsets, and cardinality bounds ($r \ge 4$) |
| `Papers/arxiv_2210_12675/UpperBoundCover.lean` | Section 3.2: geodesic validity of Stages 1–3 and level-0 / level-$r$ boundary coverage ($r \ge 4$) |
| `Papers/arxiv_2210_12675/UpperBound.lean` | Section 3.2: internal vertex coverage, `isGeodesicCover_butterflyUpperCover`,  upper bound ($r \ge 4$) |
| `Papers/arxiv_2210_12675/BoundarySets.lean` | Section 3.1.1: sets $U, W, U^b, U^r, W^b, W^r$, cardinalities, and  |
| `Papers/arxiv_2210_12675/BoundaryFamilies.lean` | Section 3.1.1: six-part partition  and reduced family $M'_{U,W}(\mathrm{BF}(r))$ |
| `Papers/arxiv_2210_12675/BoundaryReduction.lean` | Section 3.1.2:  and injective walk transfer to $G'' = K_{2^r+1, 2^r+1}$ |
| `Papers/arxiv_2210_12675/LowerBound.lean` | Sections 3.1.2–3.2: , , main theorem , $r=1,2,3,4,5$ witnesses and `geodesicCoverNum_butterflyGraph_eq_of_one_le` |
| `Papers/arxiv_2210_12675/TwoFourEdges.lean` | Section 4: $(2,4)$-edges (`2^(r+2)` count), $\le 4$ bound per geodesic, $2^r$ lower bound, antipodal isometry |
| `Papers/arxiv_2210_12675/HalfCycleDecomp.lean` | Section 4: `HasHalfCycleDecomp`, $r=2$ explicit base decomposition, bit-prepending bridge-walk machinery |
| `Papers/arxiv_2210_12675/EdgeCover.lean` | Section 4: inductive cycle partition  and main edge theorem  |

## Paper-to-Lean Correspondence

| Source Reference | Lean Declaration(s) |
| :--- | :--- |
|  | `eGeodesicCoverNum_eq_on_maximalGeodesicWalks`, `geodesicCoverNum_eq_on_maximalGeodesicWalks` |
|  | `geodesicCoverNum_completeBipartiteGraph_eq`, `geodesicCoverNum_completeBipartiteGraph_three_witness` |
|  | `card_level_zero_mem_support_le_two`, `card_level_last_mem_support_le_two`, `set_pair_eq_endpoints_of_mem_support_level_zero`, `set_pair_eq_endpoints_of_mem_support_level_last` |
|  | `isMaximalGeodesic_of_endpoints_level_zero_or_last` |
|  | `card_degree_two_mem_support_le_three`, `length_filter_degree_two_mem_support_le_three` |
|  | `endpoints_degree_two_and_isMaximalGeodesic_of_three_degree_two` |
|  | `disjoint_support_levelLastSet_of_isGeodesic_uBlue`, `disjoint_support_levelZeroSet_of_isGeodesic_wBlue`, `existsUnique_geodesic_uBlue_uRed_through_levelLast`, `ncard_maximalGeodesics_uBlue_uRed`, `existsUnique_geodesic_wBlue_wRed_through_levelZero`, `ncard_maximalGeodesics_wBlue_wRed` |
|  | `boundaryMaximalGeodesics_eq_union`, `pairwise_disjoint_boundaryMaximal_parts` |
|  | `geodesicCoverNumOn_reducedBoundary_le_geodesicCoverNum` |
|  | `injOn_reducedBoundaryToGDoublePrime`, `geodesicCoverNumOn_gDoublePrime_le_reducedBoundary`, `geodesicCoverNumOn_gPrime_eq_gDoublePrime`, `ceil_two_thirds_le_geodesicCoverNumOn_reducedBoundary` |
|  | `ceil_two_thirds_le_geodesicCoverNum_butterflyGraph`, `ceil_two_thirds_le_geodesicCoverNum_butterflyGraph_of_one_le` |
|  | `existsUnique_diametralWalkThroughU`, `existsUnique_diametralWalkThroughW` |
|  (upper bound) | `isGeodesicCover_butterflyUpperCover`, `card_butterflyUpperCover_le`, `geodesicCoverNum_butterflyGraph_le_of_four_le`, `geodesicCoverNum_butterflyGraph_le` |
|  (main theorem) | `geodesicCoverNum_butterflyGraph_eq`, `geodesicCoverNum_butterflyGraph_eq_of_four_le`, `geodesicCoverNum_butterflyGraph_eq_of_one_le`, `butterflyGraph_five_geodesicCoverNum_witness` |
| Line-747 $r \in \{1,2,3,4\}$ remark | `butterflyGraph_one_geodesicCoverNum_witness`, `butterflyGraph_two_geodesicCoverNum_witness`, `butterflyGraph_two_geodesicCoverNum_ne_four`, `butterflyGraph_three_geodesicCoverNum_witness`, `butterflyGraph_four_geodesicCoverNum_witness`, `butterflyGraph_four_geodesicCoverNum_ne_twelve` (refuting the $r = 2, 4$ values; see `## Formalization Notes`) |
|  | `exists_isometricCycle_partition_butterflyGraph`, `exists_isometricCycle_partition_butterflyGraph_ge_two` |
|  | `two_pow_le_edgeGeodesicCoverNum`, `two_pow_le_edgeGeodesicPartitionNum`, `edgeGeodesicCoverNum_butterflyGraph_eq`, `edgeGeodesicPartitionNum_butterflyGraph_eq`, `butterflyGraph_three_edgeGeodesicCover_witness` |
