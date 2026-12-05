# Max-Min $k$-Dispersion on a Convex Polygon (`arXiv:2205.02021`)

Lean 4 formalization of *Max-Min $k$-Dispersion on a Convex Polygon* by Vishwanath R. Singireddy and Manjanna Basappa (`arXiv:2205.02021`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem axioms.

## Source & Attribution

- **Title**: *Max-Min $k$-Dispersion on a Convex Polygon*
- **Author(s)**: Vishwanath R. Singireddy, Manjanna Basappa
- **Copyright**: Copyright © 2022 Vishwanath R. Singireddy, Manjanna Basappa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.02021 (`arXiv:2205.02021`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all compiled mathematical definitions, observations, algorithms, and theorems of `main.tex` (`arXiv:2205.02021`) on canonical Euclidean planar polygon carriers (`EuclideanSpace ℝ (Fin 2)` and Mathlib's `Polygon Plane n`):

- **Formalized in full (with noted repairs where needed):** Observation 3.1 (`main.tex:582`), Observation 3.2 (`main.tex:596`, with the literal cardinality equality sharpened to `|C'| ≤ |C| = n(n - 2)`), Algorithm 1 binary search over `C'` (`main.tex:672`, repairing the strict-vs-non-strict update at `main.tex:685` via `Cslib.Query.lowerBoundQ`), and **Theorem 5.1** (`main.tex:901`, proving both the `1 / (2 √2)` approximation guarantee and the `O(log n)` query-complexity bound `≤ 18 * (Nat.log 2 n + 1) + 37` via `Cslib.Query.lowerBoundBy`).
- **Refuted key claims & omitted dependents:** Under the paper's candidate-vertex definition (`main.tex:638`), **Claim 4.1** (`main.tex:663`) and the Section 4 line-distance filtering (`main.tex:645`) and charging (`main.tex:705`) subroutines admit concrete counterexamples on strictly convex polygons. We prove unconditional disproof theorems under all standing and local hypotheses (paired with a non-vacuity witness) and omit the strictly dependent downstream results **Lemma 4.2** (`main.tex:697`) and **Theorem 4.3** (`main.tex:714`). For the repaired abstract 2-way greedy tree (`main.tex:618`), we prove soundness for all `k` and completeness for `k ≤ 3`.

## Refuted Key Results

- **Claim 4.1 (`main.tex:663-667`, `arXiv:2205.02021`)** — Disproved under the paper's candidate-vertex rule (`main.tex:638`) by `Papers.arxiv_2205_02021.claim_4_1_paper_candidates_false` (via `Papers.arxiv_2205_02021.sec4_preprocessing_l638_false` on the strictly convex equilateral triangle `Papers.arxiv_2205_02021.equilateralTriangle`, with `n = 3`, `k = 2 < 3`, `r = 1/2`, and `2r = 1 ∈ C'`). Standing and local hypotheses are verified jointly non-vacuous by `Papers.arxiv_2205_02021.claim_4_1_hypotheses_nonvacuous` (and `Papers.arxiv_2205_02021.standing_hypotheses_nonvacuous`).
- **Section 4 line-distance filtering (`main.tex:645`, `arXiv:2205.02021`)** — Disproved by `Papers.arxiv_2205_02021.sec4_line_unimodality_l645_false` on `Papers.arxiv_2205_02021.lineUnimodalityCounterexample`.
- **Lemma 4.2 proof part (ii) charging claim (`main.tex:705`, `arXiv:2205.02021`)** — Disproved by `Papers.arxiv_2205_02021.lemma_4_2_charging_false` on `Papers.arxiv_2205_02021.diamondSquare`.

Downstream results not formalized (depend on refuted Claim 4.1 / Section 4 decision procedure): Lemma 4.2 (`main.tex:697`), Theorem 4.3 (`main.tex:714`).

## Formalization Notes

1. **Observation 3.2 cardinality equality (`main.tex:596-598`, `arXiv:2205.02021`)**: The source states `$2r_{max}\in C'$ and $|C|=|C'|=O(n^2)$`, where `C` is the set of directed edges and chords (excluding identical vertices and the backward edge from each vertex, modeled by `edgeChordPairs n`, of cardinality `n * (n - 2)`) and `C'` is the set of distinct Euclidean distances determined by pairs in `C`. Because distinct pairs can share the same Euclidean distance, `|C'|` can be strictly smaller than `|C|`. On `Papers.arxiv_2205_02021.unitSquarePolygon`, `Papers.arxiv_2205_02021.observation_3_2_literal_eq_false` proves `|C| = 8` while `|C'| = 2`. We prove the sharp statements `2 * rMax P k ∈ distSet P` (`Papers.arxiv_2205_02021.observation_3_2_mem`), `(edgeChordPairs n).card = n * (n - 2)` (`Papers.arxiv_2205_02021.edgeChordPairs_card`), and `(distSet P).card ≤ (edgeChordPairs n).card ∧ (distSet P).card ≤ n * (n - 2)` (`Papers.arxiv_2205_02021.observation_3_2_card_le`).
2. **Algorithm 1 YES-branch candidate deletion (`main.tex:685`, `arXiv:2205.02021`)**: In Algorithm 1, when `Decision(P, k, r) = YES`, line 685 updates `X_{i+1} ← X_i \ {e ∈ X_i | e ≤ 2r}`. If the tested median `2r` already equals `2 * r_max`, this non-strict inequality deletes `2 * r_max` from `X_{i+1}`. `Papers.arxiv_2205_02021.algorithm1_l685_update_false` verifies this on `unitSquarePolygon` (`n = 4, k = 3, r = 1/2`). Replacing `≤` with `<` (equivalently searching for the upper-bound transition via `Cslib.Query.lowerBoundQ`) yields the exact optimal radius `rMax P k` in at most `Nat.log 2 (distSet P).card + 1 ≤ 2 * Nat.log 2 n + 2` decision-oracle queries (`Papers.arxiv_2205_02021.algorithm1_binary_search`).
3. **Section 4 preprocessing, line-distance filtering, charging, and Claim 4.1 (`main.tex:638, 645, 663-670, 705`, `arXiv:2205.02021`)**:
   - The preprocessing rule (`main.tex:638`) defines candidate vertices `u` for a vertex `v_s` using strict straddling inequalities (`|v_s u_{β-1}| < 2r < |v_s u_{β+1}|` or vice versa). On `equilateralTriangle` (`n = 3, k = 2 < 3, r = 1/2, 2r = 1 ∈ C'`), every pairwise distance equals `1 = 2r`, so every candidate list is empty (`Papers.arxiv_2205_02021.sec4_preprocessing_l638_false`), refuting Claim 4.1 under the paper's candidate-vertex definition (`Papers.arxiv_2205_02021.claim_4_1_paper_candidates_false`; joint non-vacuity of the standing and local hypotheses is proved by `Papers.arxiv_2205_02021.claim_4_1_hypotheses_nonvacuous` and `Papers.arxiv_2205_02021.standing_hypotheses_nonvacuous`).
   - The conflict-testing subroutine (`main.tex:645`) claims that checking whether a candidate vertex `v_p` lies within distance `< 2r` of any already-packed disk center reduces to finding the already-packed center closest in perpendicular distance to the line `ℓ_{p, up}`. On `lineUnimodalityCounterexample` (`((9, 0), (19/2, 10), (10, 10), (10, 0))`), `Papers.arxiv_2205_02021.sec4_line_unimodality_l645_false` shows that the center closest to `ℓ_{p, up}` is at Euclidean distance `> 2r` from `v_p` while another already-packed center is at distance `< 2r`.
   - The charging argument in Lemma 4.2 proof part (ii) (`main.tex:705`) charges each optimal disk $d_{j'}^{\mathrm{OPT}}$ to an intersecting algorithmic disk $d_j$ and deduces a contradiction when $k' \ge k + 1$, which requires the overlap charging map to be injective (i.e., each algorithmic disk intersecting at most one optimal disk). `Papers.arxiv_2205_02021.lemma_4_2_charging_false` exhibits `diamondSquare` where a single radius-`1` disk centered at vertex `1` intersects two distinct disks `{0, 2}` of an optimal packing (`dist = √2 < 2`).
   - For the repaired abstract 2-way greedy tree (`Papers.arxiv_2205_02021.AbstractTwoWayReachable`, scanning open arcs for the first vertex at distance `≥ 2r` from all placed centers), we prove soundness for all `k` (`Papers.arxiv_2205_02021.abstractTwoWayReachable_isDiskPacking`) and completeness for `k ≤ 3` (`Papers.arxiv_2205_02021.claim_4_1_abstract_k_le_three`). Because the paper's 1-sentence proof of Claim 4.1 (`main.tex:669`) does not establish general-`k` completeness and the Section 4 decision subroutines fail, Lemma 4.2 (`main.tex:697`) and Theorem 4.3 (`main.tex:714`) are omitted.
4. **Theorem 5.1 proof intermediate inequality (`main.tex:909`, `arXiv:2205.02021`)**: In Case 1 of the proof of Theorem 5.1 (`main.tex:909`), the source asserts `|ad| ≥ |α₃ α₄| / 2`, where `|α₃ α₄|` is the bounding-box width `W`. On `thinKitePolygon = ((0, 0), (1, 1), (100, 0), (1, -1))`, all four extreme points are distinct and `W = 100`, yet `|ad| = √2 < 50` and `rMax P 3 = 1 < 25 = W / 4` (`Papers.arxiv_2205_02021.theorem_5_1_source_proof_step_false`). Theorem 5.1 itself is true and proved unconditionally in `Papers.arxiv_2205_02021.theorem_5_1` via rotated `(bisectorVal, perpLineVal)` coordinates and the triangle inequality on an optimal 3-dispersion triple (`Papers.arxiv_2205_02021.approx3_axis_pair_bound`, `Papers.arxiv_2205_02021.approx3_yaxis_pair_bound`).

## Compiled Source Inventory & Lean Mapping

| Source item (`main.tex`) | Module | Lean declaration(s) | Status |
| :--- | :--- | :--- | :--- |
| Standing defs (§2–3) | `Defs.lean` | `Plane`, `IsStrictlyConvexCW`, `IsDiskPacking`, `rMax`, `Decision`, `standing_hypotheses_nonvacuous` | Formalized |
| Observation 3.1 (`L582`) | `Prelims.lean` | `observation_3_1` | Faithful |
| Observation 3.2 (`L596`) | `Prelims.lean` | `observation_3_2_mem`, `edgeChordPairs_card`, `observation_3_2_card_le`, `observation_3_2_literal_eq_false` | Repaired (note 1) |
| Claim 4.1 (`L663`) & §4 subroutines (`L638, L645, L705`) | `ExactFPT.lean` | `claim_4_1_paper_candidates_false`, `claim_4_1_hypotheses_nonvacuous`, `sec4_preprocessing_l638_false`, `sec4_line_unimodality_l645_false`, `lemma_4_2_charging_false`, `claim_4_1_abstract_k_le_three` | Refuted (note 3) |
| Algorithm 1 (`L672`) | `ExactFPT.lean` | `algorithm1_binary_search`, `algorithm1_l685_update_false` | Repaired (note 2) |
| Lemma 4.2 (`L697`) | — | Omitted (depends on refuted §4 decision procedure & Claim 4.1) | Downstream of refuted |
| Theorem 4.3 (`L714`) | — | Omitted (depends on Lemma 4.2 & Claim 4.1) | Downstream of refuted |
| Theorem 5.1 (`L901`) | `Approx3Geom.lean`, `Approx3.lean` | `approx3_axis_pair_bound`, `approx3_yaxis_pair_bound`, `approx3QueryProg`, `theorem_5_1`, `theorem_5_1_source_proof_step_false` | Faithful (note 4) |

## Upstream Libraries Reused

- **Mathlib**: `Polygon` (`Mathlib.Geometry.Polygon.Basic`), `EuclideanSpace ℝ (Fin 2)` (`Mathlib.Analysis.InnerProductSpace.PiL2`), `ConvexIndependent` (`Mathlib.Analysis.Convex.Independent`), `Finset.sort` / `powersetCard`, `Real.sqrt`, `Nat.log`.
- **Cslib & CslibFrontier**: `Cslib.FreeM` (`Cslib.Algorithms.Lean.Query.FreeM`), `Cslib.Algorithms.Lean.lowerBound`, `lowerBound_spec`, `Cslib.Query.ProbeQuery`, `lowerBoundQ`, `eval_lowerBoundQ`, `countQueries_lowerBoundQ_le`, `lowerBoundBy`, `eval_lowerBoundBy`, `countQueries_lowerBoundBy_le` (`CslibFrontier.Algorithms.Lean.Query.BinarySearch`).
