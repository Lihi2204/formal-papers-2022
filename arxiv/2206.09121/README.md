# Linear Subspaces in Cubic Hypersurfaces (`arXiv:2206.09121v1`)

Lean 4 formalization of *Linear subspaces in cubic hypersurfaces* by Alexander Polishchuk and
Chen Wang (`arXiv:2206.09121v1`, *Israel Journal of Mathematics*, 2024).

## Formalization Notes

### 1. Implicit `r ≥ 3` Hypothesis in Lemma 4.1 (`main.tex:481-489`)

- **Source location**: Section 4.1 (`main.tex:481-489`),
  placed inside Section 4 (*Cubics of rank `3`*, `main.tex:477`).
- **Source statement**: For a cubic `f` of slice rank `r` with three minimal subspaces
  `P_1, P_2, P_3 ∈ 𝒫_f` having pairwise trivial intersections, `f` depends on at most
  `r(r + 3) / 2` variables.
- **Proof boundary at `r ∈ {1, 2}` (`main.tex:487-488`)**: Letting `k = dim(P_3 ∩ (P_1 + P_2)) ≤ r`,
  the proof correctly establishes via Lemma 3.2 and Lemma 2.2 that `f` depends on at most
  `3r - k + k.choose 2` variables, and then bounds `3r - k + k.choose 2 ≤ r(r + 3) / 2` because the
  convex function `k ↦ k.choose 2 - k` on `[0, r]` attains its maximum at an endpoint `k = 0`
  (value `3r`) or `k = r` (value `3r - r + r(r - 1) / 2 = r(r + 3) / 2`). Comparing the two
  endpoints gives `3r ≤ r(r + 3) / 2` if and only if `r = 0` or `r ≥ 3`. For `r = 1` (`k = 0`) one
  has `3 > 2`, and for `r = 2` (`k = 0`) one has `6 > 5`:
  - At `r = 1`, the homogeneous cubic `f = X_0 X_1 X_2 ∈ K[X_0, X_1, X_2]` has `sliceRank f = 1`,
    three pairwise disjoint minimal `1`-dimensional subspaces `⟨X_0⟩, ⟨X_1⟩, ⟨X_2⟩ ∈ 𝒫_f`, and
    `L_f = ⟨X_0, X_1, X_2⟩` of dimension `3`, so `f` cannot belong to `S(V)` for any subspace `V`
    of dimension `≤ 1 · (1 + 3) / 2 = 2` (since `f ∈ S(V)` implies `L_f ⊆ V`).
- **Lean formalization (`Papers/arxiv_2206_09121/CubicStructure.lean`)**:
  - `Papers.arxiv_2206_09121.counterexample_deg3_trivial_intersect_rank_one`: verifies over every
    field `K` that `f = X_0 X_1 X_2` has `sliceRank f = 1`, three pairwise disjoint minimal
    subspaces in `𝒫_f`, and `¬ DependsOnAtMost (sliceRank f * (sliceRank f + 3) / 2) f`.
  - `Papers.arxiv_2206_09121.deg3_trivial_intersect_estimate`: proves the stated bound
    `DependsOnAtMost (sliceRank f * (sliceRank f + 3) / 2) f` under the intended Section 4
    hypothesis `3 ≤ sliceRank f`.
  - `Papers.arxiv_2206_09121.deg3_trivial_intersect_estimate_general`: proves the sharp all-rank
    endpoint bound `DependsOnAtMost (max (3 * sliceRank f) (sliceRank f * (sliceRank f + 3) / 2)) f`
    without any restriction on `sliceRank f`.
- **Downstream impact**: None. Lemma 4.1 is invoked in the paper only in Case 1.a of
  Proposition 4.4 (`main.tex:534`) at `r = 3`, where `3 · (3 + 3) / 2 = 9 = 3 · 3` holds
  unconditionally; Proposition 4.4 and Theorem 4.5 (`10 ≤ c(3) ≤ 12`) are formalized without
  modification.

## Source & Attribution

- **Title**: *Linear subspaces in cubic hypersurfaces*
- **Author(s)**: Alexander Polishchuk, Chen Wang
- **Copyright**: Copyright © 2024 Alexander Polishchuk, Chen Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.09121 (`arXiv:2206.09121v1`); DOI: https://doi.org/10.1007/s11856-024-2675-0; Israel Journal of Mathematics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, claim, lemma, proposition, and theorem of `arXiv:2206.09121v1` (together with the
three external lemmas `[KP, Lemma 3.2]`, `[KP, Lemma 3.6]`, and `[KP, Theorem 3.7]` invoked by the
source proofs) is formalized and proved under standard Lean axioms (`[propext, Classical.choice,
Quot.sound]`) over an arbitrary field `K` of any characteristic, finite or infinite.

Where Section 3.2 (`main.tex:434-469`) appeals to a geometric codimension estimate on the singular
locus of the affine cone `(f_n = 0)` over an algebraically closed field to deduce
`P ∩ ⟨x_1, ..., x_n⟩ ≠ 0` when `dim P ≤ n - 2`, `TestPolynomials.lean` replaces that step with a
characteristic-free linear-algebraic evaluation homomorphism into `MvPolynomial (Option (Fin n)) K`,
establishing the exact slice rank `rk(f_n) = n - 1` and span dimension
`dim_K L_{f_n} = n + n.choose 2` over arbitrary fields.

For the test cubics `f_{r+1}` (`r ≥ 1`), Proposition 3.3 gives `rk(f_{r+1}) = r` and
`dim_K L_{f_{r+1}} = (r + 1).choose 2 + r + 1`, yielding both the sharp lower bound
`(r + 1).choose 2 + r + 1 ≤ c(r)` (`choose_add_one_le_maxCubicLinearSubspaceDim`, evaluating to
`3, 6, 10` at `r = 1, 2, 3`) and the introduction's stated lower bound
`(r + 1).choose 2 + r ≤ c(r)` (`choose_add_le_maxCubicLinearSubspaceDim`, for all `r : ℕ`).

## Module Layout

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2206_09121.lean` | Root umbrella re-exporting all submodules |
| `Papers/arxiv_2206_09121/Defs.lean` | Core carriers: `LinearForms`, `linearIdeal`, `linearSubalgebra`, `homogeneousPart`, `numHomogeneousGenerators`, `sliceRank`, `minimalLinearSubspaces`, `linearSubspaceSpan`, `DependsOnAtMost`, `maxCubicLinearSubspaceDim`, `TestVar`, `testCubic` |
| `Papers/arxiv_2206_09121/Basic.lean` | Coordinate linear ideals, monomial projection `killCoord`, and degree-`0`/`1`/`2`/`3` structure of intersections of linear ideals (`exists_cubic_decomp_of_mem_iInf_linearIdeal`) |
| `Papers/arxiv_2206_09121/LinearIdeals.lean` | Section 2.1 quadratic component bound (`finrank_homogeneousPart_two_iInf_le`) and degree-`2` minimal generator bound (`theorem_b`) |
| `Papers/arxiv_2206_09121/ThreeSubspaces.lean` | Section 2.2 `2 × 2`-minor structure (`quadraticPart_inf_three_coord_eq_span_minors`) and exact quadratic dimension formula for three linear ideals (`finrank_homogeneousPart_two_inf_three_disjoint`) |
| `Papers/arxiv_2206_09121/SliceRankBounds.lean` | Section 3.1 variable-dependence bounds, irredundant-intersection sum estimate (`finrank_iSup_le_of_irredundant_iInf_eq_bot`), quotient reduction modulo common subspaces, and universal quadratic bound (`theorem_a`, `maxCubicLinearSubspaceDim_le_bound`) |
| `Papers/arxiv_2206_09121/TestPolynomials.lean` | Section 3.2 exact slice rank and span dimension of the test cubics `f_n`, quadratic lower bounds on `c(r)`, and `c(1) = 3` (`maxCubicLinearSubspaceDim_one`) |
| `Papers/arxiv_2206_09121/CubicStructure.lean` | Section 4.1 coordinate quadratic monomial counting (`validCoordPairs`), pairwise-disjoint three-subspace bounds and rank-`1` counterexample, quadratic generator containment, and hyperplane-intersection dichotomy |
| `Papers/arxiv_2206_09121/RankTwo.lean` | Exact rank-`2` dimension bound `dim_K L_f ≤ 6` (`finrank_linearSubspaceSpan_le_six_of_sliceRank_two`) and `c(2) = 6` (`maxCubicLinearSubspaceDim_two`) |
| `Papers/arxiv_2206_09121/DisjointRankThree.lean` | Section 4.2 coordinate witness engine (`dependsOnAtMost_of_coord_witness`) and Cases 1.a–1.d (`dependsOnAtMost_twelve_of_non_case1e`) |
| `Papers/arxiv_2206_09121/RankThree.lean` | Section 4.2 Case 1.e, Case 2, Case 3, `c(3) ≤ 12` (`finrank_linearSubspaceSpan_le_twelve_of_sliceRank_three`, `maxCubicLinearSubspaceDim_three_le_twelve`), and `10 ≤ c(3) ≤ 12` (`maxCubicLinearSubspaceDim_three_bounds`) |

## Source-to-Lean Correspondence

| Source Item (`main.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Slice rank `rk(f)`, minimal subspaces `𝒫_f`, span `L_f`, and universal bound `c(r)` (`main.tex:195-201, 227-228`) | `Papers.arxiv_2206_09121.sliceRank`, `Papers.arxiv_2206_09121.minimalLinearSubspaces`, `Papers.arxiv_2206_09121.linearSubspaceSpan`, `Papers.arxiv_2206_09121.maxCubicLinearSubspaceDim` |
| Theorem A (`main.tex:209`): `dim L_f ≤ r^2 + (r + 1)^2 / 4 + r` and `c(r) ≤ r^2 + (r + 1)^2 / 4 + r` | `Papers.arxiv_2206_09121.theorem_a_nat`, `Papers.arxiv_2206_09121.theorem_a`, `Papers.arxiv_2206_09121.maxCubicLinearSubspaceDim_le_bound` |
| Quadratic lower bound on `c(r)` (`main.tex:232-233`) | `Papers.arxiv_2206_09121.choose_add_one_le_maxCubicLinearSubspaceDim`, `Papers.arxiv_2206_09121.choose_add_le_maxCubicLinearSubspaceDim` |
| Small-rank values `c(1) = 3`, `c(2) = 6`, and `10 ≤ c(3) ≤ 12` (Section 1, `main.tex:235-236`; Theorem 4.5, `main.tex:583-589`) | `Papers.arxiv_2206_09121.maxCubicLinearSubspaceDim_one`, `Papers.arxiv_2206_09121.maxCubicLinearSubspaceDim_two`, `Papers.arxiv_2206_09121.maxCubicLinearSubspaceDim_three_bounds` |
| Theorem B (`main.tex:219-220`): degree-`2` minimal generator bound `≤ r^2` when `⋂_i P_i = 0` | `Papers.arxiv_2206_09121.theorem_b` |
| Theorem 2.1 (`main.tex:242-246`): `dim I_2 ≤ r^2` when `⋂_i P_i = 0` and `dim P_i ≤ r` | `Papers.arxiv_2206_09121.finrank_homogeneousPart_two_iInf_le` |
| Lemma 2.2 (`main.tex:319-324`): exact formula for `dim (P_1 ∩ P_2 ∩ P_3)_2` | `Papers.arxiv_2206_09121.finrank_homogeneousPart_two_inf_three_disjoint`, `Papers.arxiv_2206_09121.finrank_homogeneousPart_two_inf_three_pairwise_disjoint` |
| Claim 2.3 (`main.tex:337-339`): `2 × 2`-minor generation of `((x_1, ..., x_k) ∩ (y_1, ..., y_k) ∩ (x_1 + y_1, ..., x_k + y_k))_2` | `Papers.arxiv_2206_09121.quadraticPart_inf_three_coord_eq_span_minors`, `Papers.arxiv_2206_09121.finrank_quadraticPart_inf_three_coord` |
| Section 3.1 (`main.tex:367-372`): `f ∈ S(V) ⟹ L_f ⊆ V` and variable-dependence bound | `Papers.arxiv_2206_09121.DependsOnAtMost`, `Papers.arxiv_2206_09121.linearSubspaceSpan_le_of_mem_linearSubalgebra`, `Papers.arxiv_2206_09121.finrank_linearSubspaceSpan_le_of_dependsOnAtMost` |
| `[KP, Lemma 3.2]` (`main.tex:383`) & Lemma 3.2 (`main.tex:374-385`): cubic decomposition and `dim W + dim I_2` variable bound | `Papers.arxiv_2206_09121.exists_cubic_decomp_of_mem_iInf_linearIdeal`, `Papers.arxiv_2206_09121.dependsOnAtMost_of_mem_iInf_linearIdeal` |
| `[KP, Lemma 3.6]` (`main.tex:393-394`): irredundant-intersection sum bound `dim(∑ P_i) ≤ (r + 1)^2 / 4 + r` | `Papers.arxiv_2206_09121.finrank_iSup_le_of_irredundant_iInf_eq_bot` |
| Proposition 3.3 (`main.tex:423-425`): `rk(f_n) = n - 1` and `dim L_{f_n} = n + n.choose 2` | `Papers.arxiv_2206_09121.sliceRank_testCubic`, `Papers.arxiv_2206_09121.linearSubspaceSpan_testCubic`, `Papers.arxiv_2206_09121.finrank_linearSubspaceSpan_testCubic` |
| Lemma 4.1 (`main.tex:481-489`): pairwise-disjoint three-subspace variable bound (`r ≥ 3` and general `r`) | `Papers.arxiv_2206_09121.deg3_trivial_intersect_estimate`, `Papers.arxiv_2206_09121.deg3_trivial_intersect_estimate_general`, `Papers.arxiv_2206_09121.counterexample_deg3_trivial_intersect_rank_one` |
| Lemma 4.2 (`main.tex:491-494`): `I_2 ⊆ (P) ⟹ P ⊆ W` | `Papers.arxiv_2206_09121.le_iSup_of_homogeneousPart_two_le_linearIdeal` |
| Lemma 4.3 (`main.tex:506-509`): `3`-plane pairwise `2`-dimensional intersection dichotomy | `Papers.arxiv_2206_09121.two_le_finrank_iInf_or_finrank_iSup_le_four` |
| Proposition 4.4 (`main.tex:518-519`): `c(3) ≤ 12` | `Papers.arxiv_2206_09121.finrank_linearSubspaceSpan_le_twelve_of_sliceRank_three`, `Papers.arxiv_2206_09121.maxCubicLinearSubspaceDim_three_le_twelve` |

## Refuted Key Results

- **Lemma 4.1 (`main.tex:481-489`)** — Stated inside Section 4 (*Cubics of rank `3`*) without an explicit `r ≥ 3` side condition; the final numerical step `3r - k + k.choose 2 ≤ r(r + 3) / 2` (`main.tex:487-488`) fails at `k = 0` for `r ∈ {1, 2}` (`3 > 2` at `r = 1`, `6 > 5` at `r = 2`), as witnessed at `r = 1` by `f = X_0 X_1 X_2` (`dim L_f = 3 > 2`) in `Papers.arxiv_2206_09121.counterexample_deg3_trivial_intersect_rank_one`. The bound holds for all `r ≥ 3` (`Papers.arxiv_2206_09121.deg3_trivial_intersect_estimate`) and in the all-rank form `max (3r) (r(r + 3) / 2)` (`Papers.arxiv_2206_09121.deg3_trivial_intersect_estimate_general`), leaving Proposition 4.4 and Theorem 4.5 (`r = 3`) completely unaffected; see `## Formalization Notes`.
