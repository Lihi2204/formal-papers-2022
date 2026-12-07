# Generalization of Edge General Position Problem (`arXiv:2207.07357`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Paul Manuel, R. Prabha, and Sandi Klavžar, *"Generalization of edge general position problem"* (`arXiv:2207.07357`). Every compiled definition, construction, lemma, proposition, theorem, and corollary in `Generalization_of_edge_general_position_problem.tex` is formalized in `namespace Papers.arxiv_2207_07357` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axiom dependencies.

## Source & Attribution

- **Title**: *Generalization of edge general position problem*
- **Author(s)**: Paul Manuel, R. Prabha, Sandi Klavžar
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2207.07357 (`arXiv:2207.07357v1`); arXiv math.CO
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Notes

- **Standard Lean axioms only**: All results are proved constructively or classically inside Lean 4 (`propext`, `Classical.choice`, `Quot.sound`) using canonical shared `SimpleGraph`, `cycleGraph`, `boxProd`, `Walk.IsGeodesic`, `IsMatchingSet`, `IsPartialCube`, `ThetaClass`, `hypercubeGraph`, and `cycleDist` carriers.
- **No formalization notes required**: Every compiled mathematical result in the source TeX holds as stated. In Section 3 (Lemma 3.1, Theorem 3.3), the Lean theorems hold for all `t : ℕ` satisfying `2 ^ t ≤ 2 ^ (r - 1) - 2` (including `t = 0`, where Theorem 3.3 uses an antipodal horizontal-edge construction of size `2 ^ (r + 1)`). In Section 5 (Theorem 5.2), the standing Section 5 parameter hypothesis `r ≥ 3` is stated explicitly.

## Module Map

| Module | Section | Mathematical Content |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2207_07357/Defs.lean) | §§1, 3, 5 | Set/edge/walk distances, `IsEdgeKGeneralPositionSet`, `edgeKGeneralPositionNum`, `IsEdgeGeodesicCover`, `edgeGeodesicCoverNum`, `IsEdgeGeodesicPartition`, `edgeGeodesicPartitionNum`, `torusGraph`, `IsHorizontalEdge`, `IsVerticalEdge`, `IsParallelTorusEdges`, `benesGraph` |
| [`PreliminaryBounds.lean`](Papers/arxiv_2207_07357/PreliminaryBounds.lean) | §2 | Matching characterization (Proposition 2.1), geodesic-packing verification criteria (Proposition 2.2, Corollary 2.3), duality inequalities (Lemma 2.4) |
| [`TorusPartition.lean`](Papers/arxiv_2207_07357/TorusPartition.lean) | §3 | Cycle & box-product diameters and edge counts, even-cycle partition, equidistant cycle sets (Lemma 3.1), and `4 * r` torus geodesic partition (Proposition 3.2) |
| [`TorusGeneralPosition.lean`](Papers/arxiv_2207_07357/TorusGeneralPosition.lean) | §3 | Box-product geodesic projections, metric/structural parallel-edge exclusion, and exact `k`-gp number for `torusGraph (2 ^ r) (2 ^ r)` (Theorem 3.3) |
| [`PartialCubes.lean`](Papers/arxiv_2207_07357/PartialCubes.lean) | §4 | Djoković–Winkler `Θ`-class geodesic exclusion, union of `k - 1` `Θ`-classes (Lemma 4.1), explicit hypercube edge geodesic partitions, and Theorem 4.2 |
| [`BenesMetric.lean`](Papers/arxiv_2207_07357/BenesMetric.lean) | §5 | `benesGraph` automorphisms, level edge sets, vertex degrees, `diam (benesGraph r) = 2 * r`, and explicit `2 ^ (r + 1)` diametral edge geodesic partition |
| [`BenesGeneralPosition.lean`](Papers/arxiv_2207_07357/BenesGeneralPosition.lean) | §5 | Boundary-level and middle-level geodesic intersection bounds (`≤ 2` each), Theorem 5.1, and Theorem 5.2 |

## Theorem Correspondence

| Source Reference | Lean Declaration (`Papers.arxiv_2207_07357`) |
|:--- |:--- |
| Proposition 2.1 | `diam_le_two_mul_sub_two_iff_forall_matching_isEdgeKGP` |
| Proposition 2.2 | `isEdgeKGeneralPosition_geodesicPack` |
| Corollary 2.3 | `isEdgeKGeneralPositionSet_of_edgeDist_lt` |
| Lemma 2.4 | `edgeKGeneralPositionNum_le_mul_edgeGeodesicCoverNum`, `edgeKGeneralPositionNum_le_mul_edgeGeodesicCoverNum_le_partition` |
| Lemma 3.1 | `edgeKGeneralPositionNum_cycleGraph_pow_two` |
| Proposition 3.2 | `edgeGeodesicCoverNum_torusGraph_even`, `edgeGeodesicPartitionNum_torusGraph_even` |
| Theorem 3.3 | `edgeKGeneralPositionNum_torusGraph_pow_two` |
| Lemma 4.1 | `isEdgeKGeneralPositionSet_iUnion_thetaClass`, `isEdgeKGeneralPositionSet_biUnion_thetaClass` |
| Theorem 4.2 | `edgeKGeneralPositionNum_hypercubeGraph`, `edgeKGeneralPositionNum_hypercubeGraph_chain` |
| Theorem 5.1 | `edgeGeodesicCoverNum_benesGraph`, `edgeGeodesicPartitionNum_benesGraph`, `edgeGeodesicCoverNum_eq_edgeGeodesicPartitionNum_benesGraph` |
| Theorem 5.2 | `edgeKGeneralPositionNum_benesGraph`, `edgeKGeneralPositionNum_benesGraph_three`, `edgeKGeneralPositionNum_benesGraph_five`, `edgeKGeneralPositionNum_benesGraph_mem` |
