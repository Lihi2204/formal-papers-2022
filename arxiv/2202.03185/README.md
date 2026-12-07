# Euclidean Preferences in the Plane under $\ell_1$, $\ell_2$ and $\ell_\infty$ Norms (`arXiv:2202.03185v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Bruno Escoffier, Olivier Spanjaard, and Magdaléna Tydrichová,
*"Euclidean preferences in the plane under $\ell_1$, $\ell_2$ and $\ell_\infty$ norms"*
(`arXiv:2202.03185v2`), developed strictly inside `namespace Papers.arxiv_2202_03185`.

## Source & Attribution

- **Title**: *Euclidean preferences in the plane under $\ell_1$, $\ell_2$ and $\ell_\infty$ norms*
- **Author(s)**: Bruno Escoffier, Olivier Spanjaard, Magdaléna Tydrichová
- **Copyright**: Copyright © 2022 Bruno Escoffier, Olivier Spanjaard, Magdaléna Tydrichová (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.03185 (`arXiv:2202.03185v2`); arXiv math.MG (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every compiled definition, example, observation, lemma, proposition, theorem, and corollary in
  `main.tex` is formalized in Lean 4 on Mathlib's canonical
  `PiLp`/`EuclideanSpace`/`Finset`/`Convex` carriers.
- All declarations compile with zero `sorry` and depend solely on the three **standard Lean axioms**
  (`propext`, `Classical.choice`, `Quot.sound`).
- No formalization notes were found; see `## Formalization Notes`.

## Modules

| Module | Contents |
|:--- |:--- |
| [`Papers.arxiv_2202_03185.Defs`](Papers/arxiv_2202_03185/Defs.lean) | $\ell_1/\ell_2/\ell_\infty$ normed spaces, `StrictRanking`, Euclidean representability, bisectors/hypersurfaces, dominance zones, ranking areas, $\ell_2$ convexity, and Type 1/2/3 predicates |
| [`Papers.arxiv_2202_03185.NormComparison`](Papers/arxiv_2202_03185/NormComparison.lean) | Planar 3- and 4-candidate $\ell_2$ examples, $45^\circ$ `PlaneL1 ≃ₗᵢ[ℝ] PlaneLInf` equivalence, $2d$ ($\ell_\infty$) and $2^d$ ($\ell_1$) last-ranked bounds with tightness, and $d \ge 3$ separation |
| [`Papers.arxiv_2202_03185.PlanarL1Types`](Papers/arxiv_2202_03185/PlanarL1Types.lean) | Geometric decompositions of Type 1 vertical/horizontal bisectors (two axis-parallel rays and a diagonal segment), Type 2, and Type 3 bisectors |
| [`Papers.arxiv_2202_03185.PlanarL1Classification`](Papers/arxiv_2202_03185/PlanarL1Classification.lean) | Canonical Type 1 perturbation, $H^-/V^-/H^+/V^+$ classification, non-convexity under $\ell_1$/$\ell_\infty$, universal $m \le 3$ realizability, and Example 2 $\ell_1$-vs-$\ell_2$ separation |
| [`Papers.arxiv_2202_03185.PlanarL1Intersections`](Papers/arxiv_2202_03185/PlanarL1Intersections.lean) | Pairwise bisector intersection trichotomy (0, 1, 2, or infinitely many points), generic finite-intersection perturbation, triple intersections, and common-endpoint bound |
| [`Papers.arxiv_2202_03185.ParallelogramCharacterization`](Papers/arxiv_2202_03185/ParallelogramCharacterization.lean) | Diagonal lines, open parallelogram `paralInterior`, triple-intersection dichotomy, and exclusion of interior candidates from last-ranked positions |
| [`Papers.arxiv_2202_03185.PlanarL1TwoPointExclusion`](Papers/arxiv_2202_03185/PlanarL1TwoPointExclusion.lean) | Infinite bisector cardinality and reduction of finite $\ge 2$-point bisector intersections to Type 1 pairs |
| [`Papers.arxiv_2202_03185.FourPointIntersections`](Papers/arxiv_2202_03185/FourPointIntersections.lean) | Proof that at most one pair partition of four points in `PlaneL1` has a two-point bisector intersection |
| [`Papers.arxiv_2202_03185.FourCandidatesL1`](Papers/arxiv_2202_03185/FourCandidatesL1.lean) | Upper bound of 19 for 4-candidate planar $\ell_1$/$\ell_\infty$ profiles, explicit 19-ranking witness `profileP0`, and exact maximum cardinality 19 |
| [`Papers.arxiv_2202_03185.FourCandidatesL2`](Papers/arxiv_2202_03185/FourCandidatesL2.lean) | Three pairwise non-isomorphic 18-ranking profiles `profileP1`, `profileP2`, `profileP3` characterizing 4-candidate planar $\ell_2$ profiles (maximum size 18) |
| [`Papers.arxiv_2202_03185.AppendixBConstruction`](Papers/arxiv_2202_03185/AppendixBConstruction.lean) | Recursive planar $\ell_1$ candidate sequence `appendixBCandidate` realizing `(horizCount m + 1) * (vertCount m + 1)` distinct preferences |
| [`Papers.arxiv_2202_03185.Asymptotics`](Papers/arxiv_2202_03185/Asymptotics.lean) | Planar $\ell_1$/$\ell_\infty$ $\le 4$ last-ranked bound vs arbitrary-sized `PlaneL2` circle witnesses, $O(m^4)$ upper bound, and $\Theta(m^4)$ maximum cardinality |

## Result Map

| Paper Reference | Main Lean Declaration(s) |
|:--- |:--- |
| Section 3.1 (`def:euclid`, `def:euclidian_zones`, Prop., $\ell_2$ convexity) | `IsVoterEuclidean`, `IsEuclideanProfile`, `boundaryHypersurface`, `dominanceZone`, `rankingArea`, `isEuclideanProfile_iff_exists_isCandidateRep`, `convex_rankingArea_l2` |
| Section 3.2 (`ex:n=3ell2`, `ex:n=4ell2`, non-convexity) | `isEuclideanProfile_planeL2_univ_fin3`, `example2Profile`, `not_isEuclideanProfile_planeL2_example2`, `exists_not_convex_rankingArea_planeL1`, `exists_not_convex_rankingArea_planeLInf` |
| Section 3.3 (`obs:l1linf`, `prop:2d`, $d \ge 3$ separation) | `isEuclideanProfile_planeL1_iff_planeLInf`, `card_lastRankedCandidates_lInf_le`, `card_lastRankedCandidates_l1_le`, `exists_isEuclideanProfile_lInf_card_lastRanked_eq`, `exists_isEuclideanProfile_l1_card_lastRanked_eq`, `exists_l1_not_lInf_of_three_le` |
| Section 4.1 (`lemma:type1`, Examples cont.) | `isType1Pair_or_isType2Pair_or_isType3Pair`, `bisector_eq_vertRays_union_segment`, `exists_isType1Rep_of_isEuclideanProfile_planeL1`, `isType1Pair_iff_four_types`, `isEuclideanProfile_planeL1_and_not_planeL2_example2` |
| Section 4.2 (`prop:nb_intersections`, `lemma:noinfiniteinter`, `prop:triangle_intersection`, `lemma:inter`, `cor:int`) | `bisector_inter_trichotomy`, `exists_isType1Rep_inter_ncard_le_two`, `bisector_pairwise_inter_empty_of_all_vertical_or_horizontal`, `existsUnique_mem_bisector_inter_of_mixed`, `bisector_inter_three_perm`, `ncard_bisector_inter_le_one_of_isType1Pair` |
| Section 4.2 (`def:diag_rect`, `prop:diag_rect`, `cor:jamais_dernier`, `prop:nb_intersections_l1_c4`) | `paralInterior`, `bisector_inter_paralInterior_dichotomy`, `notMem_lastRankedCandidates_of_mem_paralInterior`, `bisector_inter_two_points_at_most_one_four_pts`, `not_two_inter_distinct_pair_partitions` |
| Section 5.1 (`prop:formule_profile_max_l2`, `lemma:atmost19`, `lemma:19`, `th:19`) | `card_le_eighteen_of_isEuclideanProfile_planeL2`, `card_le_nineteen_of_isEuclideanProfile_planeL1`, `profileP0`, `card_profileP0`, `isEuclideanProfile_planeL1_profileP0`, `isGreatest_card_isEuclideanProfile_planeL1_fin4` |
| Section 5.2 (`th:3max`) | `profileP1`, `profileP2`, `profileP3`, `isEuclideanProfile_planeL2_iff_isoToSubprofile`, `isGreatest_card_isEuclideanProfile_planeL2_fin4` |
| Section 6 & Appendix B.1 (Footnote 1, `th:thetam4`) | `card_lastRankedCandidates_planeL1_le_four`, `exists_isEuclideanProfile_planeL2_card_lastRanked_eq`, `appendixBCandidate`, `exists_isCandidateRep_appendixB_card_ge`, `maxCardProfilePlaneL1_isTheta_pow_four`, `maxCardProfilePlaneLInf_isTheta_pow_four` |

## Build & Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2202_03185'
lake exe axioms --module 'Papers.arxiv_2202_03185'
```
