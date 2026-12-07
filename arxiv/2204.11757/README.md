# Parallel Coarsening of Graph Data with Spectral Guarantees (`arXiv:2204.11757v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, spectral lifting properties,
discrepancy analysis, counterexamples to the literal `O(ε)` bounds, and sharp repaired `O(√ε)`
spectral bounds for Christopher Brissette, Andy Huang, and George Slota, *"Parallel coarsening
of graph data with spectral guarantees"* (`arXiv:2204.11757v1`).

## Source & Attribution

- **Title**: *Parallel coarsening of graph data with spectral guarantees*
- **Author(s)**: Christopher Brissette, Andy Huang, George Slota
- **Copyright**: Copyright © 2022 Christopher Brissette, Andy Huang, George Slota (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.11757 (`arXiv:2204.11757v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary of Results

All mathematical definitions, structural lemmas, counterexamples, and repaired spectral bounds in
Sections 1–2 of `arXiv:2204.11757v1` (`main.tex`) are proved unconditionally under standard Lean
axioms. Section 3 empirical benchmarks on the Stanford bunny mesh and ego-Facebook graph are
computational experiments outside the scope of formalization.

### Formalized Modules

- [Defs.lean](Papers/arxiv_2204_11757/Defs.lean): `SymmetricWeightGraph` (symmetric nonnegative weighted graphs allowing
  self-loops, with canonical unit-weight bridge `ofSimpleGraph` agreeing with
  `SimpleGraph.normLapMatrix` from `PaperLib.Combinatorics.SpectralGraph.NormalizedLaplacian`),
  normalized adjacency matrix `normAdjMatrix`, normalized Laplacian `normLaplacian`, sorted
  eigenvalues `normLapEigenvalue`, `ℓ_∞` spectral distance `spectralInfDist`, `ℓ_1` row
  discrepancy `normAdjL1Dist`, **Definition 1** (`coarsen`, `coarsenPair`, `coarsenMerges`,
  `main.tex:105-107`), and **Definition 2** (`lift`, `liftPair`, `liftMerges`, `main.tex:109-111`).
- [SpectralLift.lean](Papers/arxiv_2204_11757/SpectralLift.lean): column-orthonormal lift isometry `liftIsometry`, exact
  characteristic polynomial factorization `charpoly_normLaplacian_lift` and spectral inclusion
  `mem_range_normLapEigenvalue_lift_of_mem_coarsen` (`main.tex:117`, citing Jin & Loukas 2020),
  Weyl quadratic-form perturbation `abs_eigenvalues₀_sub_le_of_quad_bound`, and the exact
  inner-loop work identity `sum_edgeFinset_degree_add_eq_sum_sq_degree` (`main.tex:120`).
- [SingleMergeBounds.lean](Papers/arxiv_2204_11757/SingleMergeBounds.lean): degree-weighted coarsening isometry
  `degIsometry`, rank-at-most-2 projection identity `degIsometry_pairMerge_conj_eq_proj`, and
  exact repaired bounds for **Theorem 1** (`theorem1_repaired_sqrt`,
  `theorem1_repaired_sqrt_loopless_nonadj`, `theorem1_exact_twins`, `theorem1_linear_of_degRatio`,
  `theorem1_regular_linear`).
- [MultiMergeBounds.lean](Papers/arxiv_2204_11757/MultiMergeBounds.lean): **Theorem 2 Proof Parts 1–2**
  (`merge_normalized_adj_diff_eq`, `merge_normalized_adj_diff_le`,
  `sequential_merge_l1_discrepancy_le`, `main.tex:127-134`), repaired **Theorem 2**
  (`theorem2_repaired_sqrt`, `theorem2_repaired_sqrt_closed_form`, `theorem2_exact_twins`,
  `theorem2_regular_disjoint_linear`), and the **Algorithm 1** (`main.tex:139-158`) spectral
  guarantee `approxGreedy_spectral_bound`.
- [Counterexamples.lean](Papers/arxiv_2204_11757/Counterexamples.lean): explicit unweighted simple connected counterexample
  family `bipartiteTwinLeafGraph k` (`k ≥ 1`), refutations of literal Theorem 1
  (`theorem1_counterexample`, `theorem1_unbounded_ratio`) and literal Theorem 2 for every merge
  count `s ≥ 1` (`theorem2_counterexample_forall_steps`), sharpness identity
  `bipartiteTwinLeafGraph_spectralInfDist`, and standing-hypothesis non-vacuity witnesses
  (`standing_hypotheses_nonvacuous`, `regular_linear_nonvacuous`,
  `regular_disjoint_linear_nonvacuous`).
- [AdjacentCounterexample.lean](Papers/arxiv_2204_11757/AdjacentCounterexample.lean): 5-vertex loopless connected
  integer-weighted graph `adjCounterexampleGraph` with adjacent hubs (`w(0, 1) = 1 > 0`,
  `d_0 = d_1 = 16`) refuting literal Theorem 1 even when restricted to edge merges
  (`theorem1_adjacent_counterexample`).

## Formalization Notes

1. **Theorem 1 (Section 1, `main.tex:113-116`, `arXiv:2204.11757v1`, quoting Jin,
   Loukas, and JaJa, AISTATS 2020)**:
   The literal linear inequality `‖Λ - Λ̂‖_∞ ≤ ε` under `‖w_u/d_u - w_v/d_v‖_1 ≤ ε` does not hold
   in general for connected graphs without degree-zero vertices — even for unweighted simple
   connected graphs with equal degrees `d_u = d_v` and loopless coarsenings/lifts, or when `u`
   and `v` are adjacent.
   - **Counterexamples**:
     - `Papers.arxiv_2204_11757.theorem1_counterexample` constructs an 8-vertex unweighted simple
       connected bipartite graph (`bipartiteTwinLeafSimpleGraph 4`) with equal hub degrees
       `d_u = d_v = 5` and loopless lift where `‖w_u/d_u - w_v/d_v‖_1 = 2/5`, while the exact
       sorted normalized Laplacian eigenvalues give `‖Λ - Λ̂‖_∞ = 1/√5 > 2/5`.
     - `Papers.arxiv_2204_11757.theorem1_unbounded_ratio` uses the family
       `bipartiteTwinLeafSimpleGraph k` (`k ≥ 1`, where `ε = 2 / (k + 1)` and
       `‖Λ - Λ̂‖_∞ = 1 / √(k + 1)`) to show that no constant multiple `C * ε` can upper-bound
       `‖Λ - Λ̂‖_∞`.
     - `Papers.arxiv_2204_11757.theorem1_adjacent_counterexample` gives a 5-vertex loopless
       connected integer-weighted graph (`adjCounterexampleGraph`) where the merged vertices are
       adjacent (`w(0, 1) = 1 > 0`, `d_0 = d_1 = 16`), with `‖w_0/d_0 - w_1/d_1‖_1 = 1/4` and
       `‖Λ - Λ̂‖_∞ ≥ (1 + √65) / 32 > 1/4`.
   - **Sharp repairs proved unconditionally**:
     - `Papers.arxiv_2204_11757.SymmetricWeightGraph.theorem1_repaired_sqrt` proves the universal
       square-root bound `‖Λ - Λ̂‖_∞ ≤ √(2 ε / 3)` for every finite symmetric weighted graph
       (including graphs with self-loops) with positive degrees.
     - `Papers.arxiv_2204_11757.SymmetricWeightGraph.theorem1_repaired_sqrt_loopless_nonadj`
       sharpens this to `‖Λ - Λ̂‖_∞ ≤ √(ε / 2)` whenever `w(u, u) = w(v, v) = w(u, v) = 0`, which
       is attained with exact equality on `bipartiteTwinLeafGraph k` for every `k ≥ 1`
       (`bipartiteTwinLeafGraph_spectralInfDist`).
     - `Papers.arxiv_2204_11757.SymmetricWeightGraph.theorem1_exact_twins` recovers exact
       spectral invariance `Λ(G) = Λ(Ĝ)` when `ε = 0`.
     - `Papers.arxiv_2204_11757.SymmetricWeightGraph.theorem1_linear_of_degRatio` and
       `theorem1_regular_linear` prove that the literal linear bound `‖Λ - Λ̂‖_∞ ≤ ε` holds on
       every `d`-regular graph (`d > 0`) and whenever `d_u d_v ≤ (3/4) (d_u + d_v) d_min`.

2. **Theorem 2 (Section 2, `main.tex:122-125`, `arXiv:2204.11757v1`)**:
   Both algebraic/combinatorial parts of the paper's proof (`main.tex:127-129`) hold as stated and
   are formalized in full (`merge_normalized_adj_diff_eq`, `merge_normalized_adj_diff_le`, and
   `sequential_merge_l1_discrepancy_le`: at merge step `k`, the intermediate coarsened supernodes
   have `ℓ_1` discrepancy at most `k ε`). However, because the final step invokes the literal
   linear bound of Theorem 1, the stated conclusion `‖Λ - Λ̂‖_∞ ≤ (s (s + 1) / 2) ε` fails for
   every `s ≥ 1`.
   - **Counterexample**:
     `Papers.arxiv_2204_11757.theorem2_counterexample_forall_steps` proves that for every
     `s ≥ 1`, there exists an unweighted simple connected graph (`bipartiteTwinLeafSimpleGraph k`
     with `k = max (s + 1) (s² (s + 1)²)`) and `s` distinct pairs of distinct vertices each with
     `ℓ_1` discrepancy `≤ ε = 2 / (k + 1)` such that
     `‖Λ(G) - Λ(Ĝ)‖_∞ = 1 / √(k + 1) > (s (s + 1) / 2) * ε`.
   - **Sharp repair proved unconditionally**:
     Combining the paper's own Parts 1–2 induction (`sequential_merge_l1_discrepancy_le`) with
     `theorem1_repaired_sqrt` via isometric lifting yields
     `Papers.arxiv_2204_11757.SymmetricWeightGraph.theorem2_repaired_sqrt`:
     `‖Λ(G) - Λ(Ĝ)‖_∞ ≤ ∑_{k=0}^{s-1} √(2 (k + 1) ε / 3)` (and the closed form
     `s √(2 s ε / 3)` in `theorem2_repaired_sqrt_closed_form`), preserving the paper's key
     algorithmic property that the spectral guarantee depends only on the original graph's
     uncoarsened `ℓ_1` discrepancies and requires no intermediate recomputation
     (`approxGreedy_spectral_bound`). On any `d`-regular graph (`d > 0`),
     `Papers.arxiv_2204_11757.SymmetricWeightGraph.theorem2_regular_disjoint_linear` recovers the
     literal linear bound `‖Λ(G) - Λ(Ĝ)‖_∞ ≤ s ε` for pairwise vertex-disjoint merges
     (non-vacuity witnessed on `C_4` by `regular_disjoint_linear_nonvacuous`).

3. **Algorithm 1 (Section 2, `main.tex:139-158`, `arXiv:2204.11757v1`)**:
   Line `main.tex:152` prints the loop guard as `s < n_c`, whereas `s` is initialized to `|V|`
   (`main.tex:142`) and decremented via `s ← s - 1` (`main.tex:155`) across `n - n_c` steps
   (`main.tex:160`), so `s > n_c` is intended. `Papers.arxiv_2204_11757.SymmetricWeightGraph.approxGreedy_spectral_bound`
   formalizes the spectral guarantee directly in terms of the number of selected merges `s`
   (`0 < s ≤ sortedEdges.length`).
