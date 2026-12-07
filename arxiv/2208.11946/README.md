# Formalization of *Hiding canonicalisation in tensor computer algebra* (`arXiv:2208.11946`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This package formalizes the mathematical framework, algorithms, tensor identities, Young-projector
properties, adjacency-representation optimisations, complexity bounds, and dimension-dependent
identities of Dominic Price, Kasper Peeters, and Marija Zamaklar, *"Hiding canonicalisation in
tensor computer algebra"* (`arXiv:2208.11946`), in Lean 4 (`v4.36.0`). All definitions and proofs
are verified unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
with zero `sorry`s.

## Source & Attribution

- **Title**: *Hiding canonicalisation in tensor computer algebra*
- **Author(s)**: Dominic Price, Kasper Peeters, Marija Zamaklar
- **Copyright**: Copyright © 2022 Dominic Price, Kasper Peeters, Marija Zamaklar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.11946 (`arXiv:2208.11946v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

| Module | Contents |
| :--- | :--- |
| [`Papers/arxiv_2208_11946.lean`](Papers/arxiv_2208_11946/) | Top-level re-export of all 7 leaf modules |
| [`Defs.lean`](Papers/arxiv_2208_11946/Defs.lean) | Tensor carriers, Young projectors, `symmetrizerOn`, `Adjacency`, `WeightedTerm`, `meldStep`, `meld`, `meldPruned` |
| [`MeldAlgorithm.lean`](Papers/arxiv_2208_11946/MeldAlgorithm.lean) | Correctness and linear independence of `meld`, scalar clearing, truncated linear-system verification, side-relation projection |
| [`YoungProjectors.lean`](Papers/arxiv_2208_11946/YoungProjectors.lean) | Idempotency, antipode, orthogonality across distinct shapes, support cardinality `|R_T| · |C_T|`, square-diagram complexity bound, column-length formula |
| [`YoungCompleteness.lean`](Papers/arxiv_2208_11946/YoungCompleteness.lean) | Explicit `S₃` and Keppeler–Sjödahl Hermitian projectors, completeness/orthogonality for `S₂`, `S₃`, `S₄`, and failure of both at `S₅` |
| [`AdjacencyOptimisations.lean`](Papers/arxiv_2208_11946/AdjacencyOptimisations.lean) | Dummy-relabelling invariance, disjoint-slot commutativity, contracted-index cancellation, free-block sorting/dropping, worked examples |
| [`TensorIdentities.lean`](Papers/arxiv_2208_11946/TensorIdentities.lean) | Mono-term Riemann group `G_R ≤ S₄`, 16-term Young projection, `Tr(F ∧ A ∧ A) = -Tr(A ∧ F ∧ A)`, quadratic/cubic/quartic Riemann identities |
| [`DimensionIdentities.lean`](Papers/arxiv_2208_11946/DimensionIdentities.lean) | Hook tableaux `(3, 1)` and `(3, 2)`, `Invar2` covariant-derivative cubic identity, trace cyclicity, Lovelock 5-index expansion, 4D cubic Riemann identity |

All declarations live inside `namespace Papers.arxiv_2208_11946` and build directly on canonical
`Mathlib` and `TauCeti` foundations (including `TauCeti.YoungDiagram`,
`TauCeti.StandardYoungTableau`, `TauCeti.rowSubgroup`, `TauCeti.colSubgroup`,
`TauCeti.youngSymmetrizer`, `TauCeti.youngSymmetrizer_mul_self`,
`TauCeti.youngDiagram_hook_length_formula`, `MonoidAlgebra`, `Equiv.Perm`, and
`Matrix.trace_mul_cycle`).

## Formalized Results

### Sections 2.2–2.3: Mono-Term Symmetries, Young Diagrams & Projectors

| Paper reference (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2208_11946.*`) | Summary |
| :--- | :--- | :--- |
| Sec. 2.2, Eqs. (1)–(5) (`main.tex:244-289`) | `MonoRiemannTensor`, `AlgebraicRiemannTensor`, `riemannMonoGroup`, `swap_2_3_mem_riemannMonoGroup`, `card_and_index_riemannMonoGroup`, `riemannMonoGroup_three_cosets`, `riemannMono_orbit_cdba`, `monoTerm_not_implies_firstBianchi` | Order-8 mono-term Riemann group `G_R ≤ S₄`, index 3 coset decomposition, and non-sufficiency for first Bianchi |
| Sec. 2.3 (`main.tex:312`) | `cycle_mul_123_24_eq_and_ne` | Exact cycle product `(1 2 3)(2 4)` (see Formalization Note 1) |
| Sec. 2.3, Eq. (7) (`main.tex:327-332`) | `matrix_sym_antisym_decomp` | Symmetric + antisymmetric decomposition of any 2-index tensor over a ring with `2` invertible |
| Sec. 2.3, Eq. (11) (`main.tex:397-402`) | `hookLength_prod_5_4_1` | Hook-length product `∏ h = 12600` for shape `(5, 4, 1)` |
| Sec. 2.3, Eqs. (10)–(11) (`main.tex:390-409`) | `youngProjectorPos`, `youngProjectorNeg`, `isIdempotentElem_youngProjectorPos`, `isIdempotentElem_youngProjectorNeg`, `antipode_youngProjectorPos`, `youngProjectorOfCard`, `isIdempotentElem_youngProjectorOfCard` | Normalized Young projectors `P⁺(Λ)`, `P⁻(Λ)` built on `TauCeti.youngSymmetrizer`, idempotency, and antipode identity |
| Sec. 2.3, Eqs. (13), (15) (`main.tex:429-446`) | `youngProjectorOfCard_mul_eq_zero_of_col_meets_row`, `youngProjectorOfCard_mul_eq_zero_of_ne_shape`, `sumAllSYTProjectors`, `s2_youngProjectors_sum_eq_one`, `s3_youngProjectors_sum_eq_one`, `s3_youngProjectors_orthogonal`, `s4_youngProjectors_sum_eq_one`, `s4_youngProjectors_orthogonal`, `s5_youngProjectors_not_orthogonal`, `s5_youngProjectors_sum_ne_one` | Orthogonality across distinct shapes; full completeness and orthogonality for `n = 2, 3, 4`; failure of both at `n = 5` (see Formalization Note 2) |
| Sec. 2.3, Eqs. (12), (14) & Sec. 2.7.2, Eq. (37) (`main.tex:411-440, 998-1007`) | `s3_youngProjectors_explicit`, `s3_littlewoodRichardson_sum_ne`, `hermitianKS_s3_properties` | Explicit `S₃` Young projectors, Littlewood–Richardson sum inequality, and Hermitian Keppeler–Sjödahl projectors |

### Sections 2.4–2.6: Projection Canonicalisation, `meld` Algorithm & Tensor Identities

| Paper reference (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2208_11946.*`) | Summary |
| :--- | :--- | :--- |
| Sec. 2.4, Eqs. (16)–(19) (`main.tex:482-515`) | `riemannPartition`, `riemannTableau`, `riemannYoungProjector`, `riemann_youngProjector_eq_16_terms`, `riemann_youngProjector_firstBianchi`, `riemann_youngProjector_two_terms` | Explicit 16-term `(2, 2)` Riemann Young projection, first Bianchi vanishing, and 2-term reduction |
| Sec. 2.5 (`main.tex:522-565`) | `WeightedTerm`, `evalTerms`, `meldStep`, `meld`, `meldPruned`, `meld_eval_proj`, `meld_linearIndependent`, `meld_terms_subset`, `meldPruned_eval_proj`, `meldPruned_eq_nil_iff`, `meld_equiv_iff_meldPruned_sub_nil`, `meld_length_le_length`, `meld_length_le_finrank`, `meld_nonvacuity_witness` | Core `meld` algorithm: projector-invariant simplification, linear independence of retained basis terms, zero-testing, equivalence testing, dimension bound, and non-vacuity witness |
| Sec. 2.5, Eqs. (20)–(21) (`main.tex:558-563`) | `riemann_cubic_cdef_eq_two_cedf`, `riemann_cubic_identity_cdef`, `riemann_cubic_identity_cedf`, `constCurvatureRiemann`, `riemann_cubic_paper_typo_counterexample` | Portugal cubic Riemann identity (both index orderings) and constant-curvature witness (see Formalization Note 3) |
| Sec. 2.6.1, Eqs. (22)–(23) (`main.tex:606-668`) | `trace_F_wedge_A_wedge_A`, `meld_equal_proj_pair` | Yang–Mills identity `Tr(F ∧ A ∧ A) = -Tr(A ∧ F ∧ A)` and mono-term equal-projection merging |
| Sec. 2.6.2 (`main.tex:670-701`) | `meld_weighted_bianchi`, `meld_order_dependence` | Weighted first Bianchi simplification and output order dependence of `meld` |
| Sec. 2.6.3, Eqs. (24)–(26) (`main.tex:703-791`) | `riemann_quadratic_identity`, `riemann_quartic_identity` | Quadratic and Peeters/Frolov quartic Riemann polynomial identities over arbitrary commutative rings |
| Sec. 2.6.4, Eqs. (27)–(34) (`main.tex:793-857`) | `youngProjectorOfPos`, `hook_3_1_bianchi_and_paper_counterexample`, `hook_3_2_second_bianchi_and_paper_counterexample`, `CovDeriv2RiemannTensor`, `covDeriv2_riemann_cubic_identity`, `covDeriv2RiemannTensor_nonvacuity_witness` | Hook tableaux `(3, 1)` and `(3, 2)` Bianchi identities (see Formalization Notes 4–5) and the `Invar2` second-covariant-derivative cubic identity with non-vacuity witness |

### Sections 2.7–2.8: Implementation Details, Adjacency Optimisations & Complexity

| Paper reference (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2208_11946.*`) | Summary |
| :--- | :--- | :--- |
| Sec. 2.7.1 (`main.tex:867-910`) | `Adjacency`, `Adjacency.permAct`, `Adjacency.adjacencyRep`, `SlotAssignment`, `SlotAssignment.toAdjacency`, `SlotAssignment.relabelDummy`, `SlotAssignment.toAdjacency_relabelDummy` | Dummy-index adjacency representation and invariance under dummy-index relabelling |
| Sec. 2.7.2, Eqs. (35)–(39) (`main.tex:911-1028`) | `symmetrizerOn`, `meld_smul`, `clearedProjectorSum_eq`, `meld_clearedProjectorSum` | Slot-subset symmetrizers and invariance of `meld` under clearing rational denominators |
| Sec. 2.7.3, Eqs. (40)–(41) (`main.tex:1029-1093`) | `exists_invertible_rowSubmatrix`, `cols_le_rows_of_linearIndependent`, `mulVec_eq_unique_truncated`, `mulVec_eq_iff_truncated_verify`, `mulVec_eq_iff_sum_col` | Exactness of truncated square-submatrix solving plus full-row verification for linear dependence |
| Sec. 2.7.4, Eqs. (42)–(44) (`main.tex:1094-1150`) | `commute_perm_of_disjoint`, `commute_of_disjoint_support`, `commute_symmetrizerOn_of_disjoint`, `commute_antisymmetrizerOn_of_disjoint`, `commute_symmetrizerOn_antisymmetrizerOn_of_disjoint`, `IsContractedPair`, `contractedPair_perm_transfer`, `antisymmetrizerOn_contracted_cancel`, `symmetrizerOn_contracted_cancel`, `symmetrizerOn_antisymmetrizerOn_contracted_eq_zero`, `antisymmetrizerOn_sort_free_block`, `symmetrizerOn_sort_free_block`, `isolated_free_block_drop_antisym_iff`, `isolated_free_block_drop_sym_iff`, `adj_R_abcd_F_cd`, `worked_example_R_abcd_F_cd`, `example_RF_eps_optimisation` | Disjoint-slot commutativity, contracted symmetric/antisymmetric cancellation, free-block sorting and isolated-block dropping, and both worked optimisation examples |
| Sec. 2.8, Eqs. (45)–(46) (`main.tex:1152-1195`) | `mul_rowSubgroup_colSubgroup_injective`, `card_rowSubgroup_eq_prod_factorial`, `card_colSubgroup_eq_prod_factorial`, `youngTermCount`, `card_support_youngSymmetrizer_eq_youngTermCount`, `youngTermCount_le_factorial`, `youngTermCount_eq_factorial_iff`, `colLen_eq_sum_heaviside_rowLen`, `paper_theta_typo_ne_colLen`, `squareDiagram`, `youngTermCount_squareDiagram`, `symmetrizer_S_abab_eq_three_terms` | Exact projector support size `|R_T| · |C_T| ≤ n!`, column-length Heaviside identity (see Formalization Note 6), square-diagram bound `(m!)^(2m)`, and `S_{a b a b}` symmetrization (see Formalization Note 7) |

### Section 3: Extensions

| Paper reference (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2208_11946.*`) | Summary |
| :--- | :--- | :--- |
| Sec. 3.1, Eq. (47) (`main.tex:1338-1350`) | `trace_mul_cyclic` | Cyclic invariance `Tr(A B C) = Tr(B C A) = Tr(C A B)` |
| Sec. 3.2, Eqs. (48)–(50) (`main.tex:1351-1378`) | `antisymmetrization_eq_zero_of_lt`, `antisymmetrization_two_dim_one`, `lovelock_five_index_expansion`, `riemann_cubic_dim_le_four` | Vanishing of `n`-index antisymmetrization in `d < n` dimensions, exact 5-index Lovelock expansion over arbitrary commutative rings, and the 4D cubic Riemann identity |
| Sec. 3.3, Eqs. (51)–(53) (`main.tex:1379-1413`) | `meldPruned_eq_nil_iff_mem_sideRelation`, `commutatorSideRelProj`, `commutatorSideRelProj_idempotent`, `mem_ker_commutatorSideRelProj_iff`, `meld_commutatorSideRelProj`, `paperSideRelMap`, `paperSideRelMap_not_annihilates_and_not_idempotent` | Multi-term side-relation projection for `[X, Y] = Z` (see Formalization Note 8) |

## Formalization Notes

During formalization against the compiled source `main.tex` (`arXiv:2208.11946v1`), eight minor
typographical or scope discrepancies in the source formulas were identified, verified with compiling
witnesses under standard Lean axioms, and paired with exact repairs:

1. **Cycle composition example** (Section 2.3, `main.tex:312`):
   The text prints `(1 2 3)(2 4) = (2 4 1 3)`. Under right-to-left permutation composition (and
   equivalently left-to-right composition), `(1 2 3)(2 4) = (2 4 3 1)` (resp. `(2 3 1 4)`), both
   distinct from `(2 4 1 3)`. Both the exact compositions and the inequality with `(2 4 1 3)` are
   verified in `Papers.arxiv_2208_11946.cycle_mul_123_24_eq_and_ne`.

2. **Completeness of unmodified Young projectors at `n = 5`** (Section 2.3, Eq. (13),
   `main.tex:431`):
   While the text states that `∑_{Λ ∈ SYT(n)} P⁺(Λ) = 1` holds for all `n` (even though mutual
   orthogonality fails at `n ≥ 5`), direct calculation over all 26 standard Young tableaux of size
   `5` shows that completeness holds for `n = 2, 3, 4`
   (`Papers.arxiv_2208_11946.s2_youngProjectors_sum_eq_one`, `s3_youngProjectors_sum_eq_one`,
   `s4_youngProjectors_sum_eq_one`) but fails at `n = 5`, where the coefficient of the 4-cycle
   `(1 2 4 3)` in `∑_{Λ ∈ SYT(5)} P⁺(Λ)` is `1/24 ≠ 0`
   (`Papers.arxiv_2208_11946.s5_youngProjectors_sum_ne_one`). Non-orthogonality at `n = 5` is
   also proved directly in `Papers.arxiv_2208_11946.s5_youngProjectors_not_orthogonal`.

3. **Portugal cubic Riemann identity index ordering** (Section 2.5, Eqs. (20)–(21),
   `main.tex:558, 562`):
   The third term is printed as `-1/4 R^{a b c d} R^{e f}_{a b} R_{c e d f}` (with `d` and `e`
   transposed). By first Bianchi, `R_{a b c d} R_{e f a b} R_{c d e f} = 2 R_{a b c d} R_{e f a b}
   R_{c e d f}` (`Papers.arxiv_2208_11946.riemann_cubic_cdef_eq_two_cedf`), so the valid identity
   has coefficient `-1/4` with `R_{c d e f}` (`Papers.arxiv_2208_11946.riemann_cubic_identity_cdef`)
   or `-1/2` with `R_{c e d f}` (`Papers.arxiv_2208_11946.riemann_cubic_identity_cedf`). The
   3-dimensional constant-curvature witness `Papers.arxiv_2208_11946.constCurvatureRiemann`
   confirms that the printed combination is nonzero
   (`Papers.arxiv_2208_11946.riemann_cubic_paper_typo_counterexample`).

4. **Hook tableau `(3, 1)` labelling** (Section 2.6.4, Eqs. (27)–(28), `main.tex:801-807`):
   With the printed tableau `[[0, 1, 3], [2]]`, slot `0` sits in column `{0, 2}`, so Eq. (28)
   (`T_{a b c d} + T_{a c d b} + T_{a d b c} = 0`, fixing slot `0`) does not vanish under
   `P⁺([[0, 1, 3], [2]])`, whereas the cyclic Bianchi identity fixing slot `3` does vanish.
   Relabelling the tableau to `[[1, 0, 3], [2]]` (putting slot `0` outside column `{1, 2}`) restores
   Eq. (28) identically (`Papers.arxiv_2208_11946.hook_3_1_bianchi_and_paper_counterexample`).

5. **Hook tableau `(3, 2)` labelling and second Bianchi typo** (Section 2.6.4, Eqs. (29)–(30), (32),
   `main.tex:811-817, 829`):
   The printed tableau `[[1, 3, 0], [2, 4]]` satisfies the second Bianchi identity
   `∇_e R_{a b c d} + ∇_c R_{a b d e} + ∇_d R_{a b e c} = 0` (correcting the transposed index
   `R_{a b d c}` in the third term of Eq. (32) at `main.tex:829`), but does not annihilate the
   four-term combination in Eq. (30). Relabelling the tableau to `[[1, 2, 0], [3, 4]]` makes Eq. (30)
   hold identically (`Papers.arxiv_2208_11946.hook_3_2_second_bianchi_and_paper_counterexample`).

6. **Heaviside step function in the column-length formula** (Section 2.8, Eq. (45),
   `main.tex:1173`):
   The piecewise definition of `Θ(x)` prints `1` in both branches (`x ≥ 0` and `x < 0`), which
   would evaluate `∑_{i=1}^n Θ(r_i - k)` to `n` regardless of `k`. With the standard step function
   `Θ(x) = 1` for `x ≥ 0` and `0` for `x < 0`, the column-length identity holds for every Young
   diagram (`Papers.arxiv_2208_11946.colLen_eq_sum_heaviside_rowLen`), while the printed
   constant-1 formula differs on the shape `(2, 1)` (`Papers.arxiv_2208_11946.paper_theta_typo_ne_colLen`).

7. **Symmetrization of `S_{a b a b}` over `S₄`** (Section 2.8, `main.tex:1183-1184`):
   The text notes a 2-term result for totally symmetrizing `S_{a b a b}`. Over all 24 permutations
   in `S₄`, the three distinct slot matchings `S_{a a b b}`, `S_{a b a b}`, and `S_{a b b a}` each
   occur with multiplicity `8`, giving `(1/3)(S_{a a b b} + S_{a b a b} + S_{a b b a})`
   (`Papers.arxiv_2208_11946.symmetrizer_S_abab_eq_three_terms`).

8. **Side-relation projection matrix for `[X, Y] = Z`** (Section 3.3, Eq. (53),
   `main.tex:1400-1408`):
   In the printed `3 × 3` projection matrix mapping `(X Y, Y X, Z)` modulo `X Y - Y X - Z`, the
   third column / third basis-image coefficients `(-1/2, 1/2, 1/2)` (row 3 of `paperSideRelMap` is
   `(1/2, -1/2, 1/2)`) neither annihilate `(1, -1, -1)` nor yield an idempotent operator
   (`Papers.arxiv_2208_11946.paperSideRelMap_not_annihilates_and_not_idempotent`). Replacing the
   projection with the orthogonal projection onto `(1, -1, -1)^⊥` (denominator `3`, rows
   `(2/3, 1/3, 1/3)`, `(1/3, 2/3, -1/3)`, `(1/3, -1/3, 2/3)`) gives an exact idempotent projector
   whose kernel is spanned by `(1, -1, -1)` (`Papers.arxiv_2208_11946.commutatorSideRelProj`,
   `commutatorSideRelProj_idempotent`, `mem_ker_commutatorSideRelProj_iff`,
   `meld_commutatorSideRelProj`).
