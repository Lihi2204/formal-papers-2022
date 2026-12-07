# Formalisation of Fisher's Inequality (`arXiv:2207.02728v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A standalone, `sorry`-free Lean 4 formalization (under standard Lean axioms
`[propext, Classical.choice, Quot.sound]`) of **Formalising Fisher's Inequality: Formal Linear
Algebraic Proof Techniques in Combinatorics** by Chelsea Edmonds and Lawrence C. Paulson
(`arXiv:2207.02728v1`, ITP 2022).

## Formalization Notes

- **Section 3.5, Theorem 3**: The informal statement omits the non-empty-block
  requirement (no all-zero column in `N`) from Definition 1 and restricts `r, λ` to positive
  integers whereas regular PBDs under Section 2.1 permit `λ = 0`. See item 1 below for compiling Lean
  counterexamples (`Papers.arxiv_2207_02728.exists_zeroOneMatrix_gram_eq_not_design`,
  `Papers.arxiv_2207_02728.not_exists_orderedDesign_incMatOf_eq_zeroCol`,
  `Papers.arxiv_2207_02728.exists_regularPBD_lam_zero`,
  `Papers.arxiv_2207_02728.exists_regularPBD_lam_zero_not_pos_gram`) and the repaired
  equivalences (`Papers.arxiv_2207_02728.isRegularPBD_matToBlocks_iff`,
  `Papers.arxiv_2207_02728.exists_isRegularPBD_matToBlocks_iff`).
- **Minor prose and library generality notes**:
  - Section 4.1 step 4 (`linear_algebra_techniques_arxiv.tex`, line 239) repeats
    $\mathrm{rk}(A) \le \text{dim-col}(A)$ twice where the second bound is the row dimension.
  - Section 4.3 restricts the base ring in Isabelle JNF to `conjugatable_ordered_field`; here
    `rank_mat_mult_le_min_rank_factor` and `rank_argument_general` hold over any
    `[CommSemiring R] [StrongRankCondition R]`, and `rank_argument_det_mul` / `rank_argument_det`
    hold over any `[Field F]`.
  - Section 3.6 (`dual_intersect_balance.tex`) inherits `2 ≤ b` from Isabelle's PBD locale;
    `dual_isPairwiseBalanced_of_isConstIntersect` holds without `2 ≤ Bs.length`.
  - Sections 6.2 and 6.5 include standard BIBD / proper-design non-degeneracy side conditions
    (`1 ≤ lam` and `2 ≤ Vs.length` or `Bs ≠ []`).

Statement discrepancies identified while formalizing
`linear_algebra_techniques_arxiv.tex` (`arXiv:2207.02728v1`,
Chelsea Edmonds and Lawrence C. Paulson, *Formalising Fisher's Inequality: Formal Linear Algebraic
Proof Techniques in Combinatorics*, ITP 2022) are documented below.

---

### 1. Missing non-empty-block hypothesis and positivity restriction in Section 3.5, Theorem 3

1. **Source location (`arXiv:2207.02728v1`)**:
   `linear_algebra_techniques_arxiv.tex`, Section 3.5, Theorem 3,
   lines 201–203 (referencing Stinson [22]), together with Definition 1 (lines 103–105).
2. **Discrepancy explanation**:
   Theorem 3 states:

   > *Let $N$ be a $v \times b$ $0$-$1$ matrix. Then $N$ is the incidence matrix of a regular
   > pairwise balanced design having $v$ points and $b$ blocks if and only if there exist positive
   > integers $r$ and $\lambda$ such that $N N^T = \lambda J_v + (r - \lambda) I_v$.*

   Under Definition 1 of the paper (lines 103–105), a *design* (and hence a pairwise balanced design
   and regular PBD) must have **no empty blocks**, whereas an arbitrary $v \times b$ $0$-$1$ matrix
   $N$ satisfies $N N^T = \lambda J_v + (r - \lambda) I_v$ unchanged when an all-zero column is
   appended. Consequently:
   - *(Sufficiency direction)* A $0$-$1$ matrix satisfying $N N^T = \lambda J_v + (r - \lambda) I_v$
     with $r, \lambda > 0$ fails to be the incidence matrix of *any* ordered design (or regular PBD)
     whenever $N$ has an all-zero column. For example, taking $v = 3$, $b = 4$, and appending a
     fourth all-zero column to the $3 \times 3$ incidence matrix of all $2$-element subsets of
     $\{0, 1, 2\}$ yields $N N^T = J_3 + I_3$ ($r = 2 > 0$, $\lambda = 1 > 0$), yet column $3$
     represents the empty block $\emptyset$. In the paper's accompanying Isabelle snippet
     `isabelle_snippets/pbd_exists_mat.tex`, only one direction (`rpbd_incidence_matrix_cond`,
     assuming a regular PBD to deduce the Gram equation) is shown.
   - *(Necessity direction)* Under Section 2.1, a pairwise balanced design may have $\lambda = 0$
     (blocks of size $1$ partitioning the point set, as guarded explicitly later in Section 6.5,
     `isabelle_snippets/fishers_dual.tex`, via $\Lambda > 0$). Thus a regular PBD can satisfy
     $N N^T = 0 \cdot J_v + (1 - 0) I_v$ with $\lambda = 0$, for which no positive integers
     $r, \lambda > 0$ satisfy the Gram equation.
3. **Compiling Lean 4 counterexamples** (all proved under standard Lean axioms only in
   `Papers/arxiv_2207_02728/DesignAlgebra.lean`):
   - `Papers.arxiv_2207_02728.exists_zeroOneMatrix_gram_eq_not_design`: constructs the $3 \times 4$
     $0$-$1$ matrix `M` satisfying `M * Mᵀ = 1 • J + (2 - 1) • I` while `∅ ∈ matToBlocks M`,
     refuting both `IsOrderedDesign (List.finRange 3) (matToBlocks M)` and `IsRegularPBD`.
   - `Papers.arxiv_2207_02728.not_exists_orderedDesign_incMatOf_eq_zeroCol`: strengthens the
     refutation to prove that no ordered incidence system `(Vs, Bs)` over any point type `α` with
     incidence matrix `M` can be an ordered design or a regular PBD.
   - `Papers.arxiv_2207_02728.exists_regularPBD_lam_zero` and
     `Papers.arxiv_2207_02728.exists_regularPBD_lam_zero_not_pos_gram`: construct the simple
     incomplete `(1, 0)`-PBD `([0, 1], [{0}, {1}])` and prove that no `r, lam > 0` satisfy
     `incMatOf ℤ Vs Bs * (incMatOf ℤ Vs Bs)ᵀ = lam • J + (r - lam) • I`.
4. **Sharp amended statements** (`Papers/arxiv_2207_02728/DesignAlgebra.lean`):
   - `Papers.arxiv_2207_02728.isRegularPBD_matToBlocks_iff`: requires the sharp
     column-nonemptiness hypothesis `hnonempty : ∀ j : Fin b, ∃ i : Fin v, M i j = 1` and relaxes
     `r, lam` to arbitrary natural numbers `r lam : ℕ`, giving the exact equivalence
     `IsRegularPBD (List.finRange v) (matToBlocks M) r lam ↔ M * Mᵀ = lam • J + (r - lam) • I`.
   - `Papers.arxiv_2207_02728.exists_isRegularPBD_matToBlocks_iff`: existential form matching
     Theorem 3's phrasing,
     `(∃ r lam : ℕ, IsRegularPBD (List.finRange v) (matToBlocks M) r lam) ↔ ∃ r lam : ℕ, M * Mᵀ = lam • J + (r - lam) • I`.

## Source & Attribution

- **Title**: *Formalising Fisher's Inequality: Formal Linear Algebraic Proof Techniques in
  Combinatorics*
- **Author(s)**: Chelsea Edmonds, Lawrence C. Paulson
- **Copyright**: Copyright © 2022 Chelsea Edmonds and Lawrence C. Paulson (retained under the CC BY
  4.0 license).
- **Source**: <https://arxiv.org/abs/2207.02728> (`arXiv:2207.02728v1`; published in *13th
  International Conference on Interactive Theorem Proving (ITP 2022)*, LIPIcs Vol. 237,
  pp. 11:1–11:19, DOI `10.4230/LIPIcs.ITP.2022.11`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Disclaimer of Warranties**: The source work and this adaptation are provided as-is without
  warranties of any kind (see Section 5 of the CC BY 4.0 legal code,
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2207_02728.lean`,
  `Papers/arxiv_2207_02728/*.lean`, and `Papers/arxiv_2207_02728/README.md`) is an AI-generated
  adaptation translating and formalizing the
  mathematical definitions, proof techniques, and theorems from the source preprint into Lean 4. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Root umbrella**: `Papers/arxiv_2207_02728.lean` (all declarations strictly inside
  `namespace Papers.arxiv_2207_02728`)
- **Source specification**: `linear_algebra_techniques_arxiv.tex`
  (`arXiv:2207.02728v1`) and compiled snippets under
  `isabelle_snippets/`.
- **Coverage**: Formalizes every compiled definition, matrix/dual lemma, linear-algebraic proof
  framework, and combinatorial theorem across Sections 2.1, 3.1–3.6, 4, 5, and 6.1–6.5, together
  with a canonical bridge from ordered designs and BIBDs to `Configuration.IsBlockDesign`. Sections
  1, 2.2–2.3, and 7–8 are informal motivation, related-work survey, and discussion.

## Source-to-Lean Correspondence

All declarations below reside in `namespace Papers.arxiv_2207_02728`.

| Paper Section / Item | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 2.1, 3.1 (`ordered_inc_sys_locale.tex`, `ordered_inc_sys_sublocale.tex`, Def. 1) | `Defs.lean`, `IncidenceMatrices.lean` | `IsOrderedIncidence`, `IsOrderedIncidence.sublocale_finite_incidence`, `exists_isOrderedIncidence_of_finset_multiset`, `IsSimpleBlocks`, `IsOrderedDesign`, `IsIncompleteBlocks`, `repNumber`, `pointsIndex`, `pairIndex`, `interSize`, `IsPairwiseBalanced`, `IsRegularPBD`, `IsBIBD` |
| Sec. 3.2 (`const_intersect_locale.tex`) | `Defs.lean`, `IncidenceMatrices.lean` | `IsConstIntersect`, `isConstIntersect_iff_multiset_erase` |
| Sec. 3.3–3.4 (`inc_mat_of.tex`, `zero_one_matrix.tex`, `mat_rep_number.tex`, Def. 2) | `Defs.lean`, `IncidenceMatrices.lean` | `incMatOf`, `incVecOf`, `IsZeroOneMatrix`, `vecToBlock`, `matToBlocks`, `isOrderedIncidence_matToBlocks`, `incMatOf_matToBlocks`, `matRepNum`, `matBlockSize`, `IsBIBD.matBlockSize_incMatOf`, `matPairIndex`, `matInterNum`, `col_injective_incMatOf_iff` |
| Sec. 3.5 (`mat_complement.tex`, isomorphisms, `pbd_exists_mat.tex`, Thm. 3) | `Defs.lean`, `DesignAlgebra.lean` | `complementBlocks`, `incMatOf_complementBlocks`, `IncidenceIso`, `IncidenceIso.ofIncMatOfEq`, `IncidenceIso.exists_perm_incMatOf_eq`, `rpbd_incidence_matrix_cond`, `isRegularPBD_matToBlocks_iff`, `exists_isRegularPBD_matToBlocks_iff`, `exists_zeroOneMatrix_gram_eq_not_design`, `not_exists_orderedDesign_incMatOf_eq_zeroCol`, `exists_regularPBD_lam_zero`, `exists_regularPBD_lam_zero_not_pos_gram` |
| Sec. 3.6 (`dual_design.tex`, `dual_design_inc_mat.tex`, `dual_intersect_balance.tex`, Def. 4) | `Defs.lean`, `DualSystems.lean` | `dualPoints`, `dualBlocks`, `isOrderedIncidence_dual`, `dual_incidence_mat_eq_trans`, `dual_isPairwiseBalanced_of_isConstIntersect`, `dual_isConstIntersect_of_isPairwiseBalanced`, `dual_isSimpleBlocks_of_incomplete_pbd` |
| Sec. 4.1–4.3 (`sec:rankarg`, `add_mult_rows.tex`, `rank_lt_prod_min.tex`, `rank_arg.tex`) | `Defs.lean`, `LinearMethods.lean` | `addRowsToRow`, `addRowToRows`, `addColsToCol`, `addColToCols`, `det_addRowsToRow`, `det_addRowToRows`, `det_addColsToCol`, `det_addColToCols`, `det_gram_uniform`, `rank_mat_mult_le_min_rank_factor`, `rank_argument_general`, `rank_argument_det_mul`, `rank_argument_det`, `rank_argument_det_fin` |
| Sec. 5.1–5.2 (`sec:linearbound`, Thm. 5, `lin_bound_general.tex`, `lin_bound.tex`) | `LinearMethods.lean` | `linear_algebra_bound`, `lin_bound_arg_general_set`, `lin_bound_arg_general_set'`, `lin_bound_argument_cols`, `lin_bound_argument_matrix`, `lin_bound_argument_cols_fin`, `lin_bound_argument_fin` |
| Sec. 6.1 (`lift_01_mat.tex`) | `Defs.lean`, `IncidenceMatrices.lean` | `ofZeroNeqOne`, `lift01Mat`, `isZeroOneMatrix_lift01Mat`, `lift01Mat_incMatOf`, `lift01Mat_transpose`, `lift01Mat_col_injective_iff` |
| Sec. 6.2 (`uniform_fishers.tex`, Thm. 6) | `FishersInequality.lean` | `IsBIBD.points_le_blocks_rank`, `IsBIBD.points_le_blocks_of_nonempty_blocks` |
| Sec. 6.3 (`odd_town_locale.tex`, `odd_town_proof.tex`, Thm. 7) | `Defs.lean`, `IncidenceMatrices.lean`, `FishersInequality.lean` | `IsOddTown`, `isOddTown_iff_multiset_erase`, `IsOddTown.toIsOrderedDesign`, `IsOddTown.isSimpleBlocks`, `IsOddTown.blocks_le_points`, `odd_town_indexed_range`, `odd_town_finset_range` |
| Sec. 6.4 (`generalised_fishers.tex`, Thm. 8) | `FishersInequality.lean` | `sum_split_coeffs_0`, `IsConstIntersect.blocks_le_points`, `generalized_fishers_indexed_Icc`, `generalized_fishers_finset` |
| Sec. 6.5 (`fishers_dual.tex`) | `FishersInequality.lean` | `IsPairwiseBalanced.points_le_blocks`, `IsPairwiseBalanced.points_le_blocks_of_nonempty_blocks`, `IsBIBD.points_le_blocks_of_dual` |
| Canonical configuration bridge & concrete design witnesses | `DesignAlgebra.lean`, `LinearMethods.lean`, `FishersInequality.lean` | `IsPairwiseBalanced.toConfiguration`, `IsBIBD.toConfigurationBlockDesign`, `witness_det_gram_uniform_three`, `witness_rank_argument_det_fin`, `witness_lin_bound_argument_fin`, `witness_bibd_and_constIntersect`, `witness_section6_joint_nonvacuity` |

## Module Breakdown

| Module | Description |
|:--- |:--- |
| `Papers/arxiv_2207_02728.lean` | Top-level paper umbrella re-exporting all submodules |
| `Papers/arxiv_2207_02728/Defs.lean` | Shared incidence-system predicates, matrix/dual/isomorphism definitions, elementary operations |
| `Papers/arxiv_2207_02728/LinearMethods.lean` | Elementary matrix operations, Gram determinant, rank argument, linear algebra bound, witnesses |
| `Papers/arxiv_2207_02728/IncidenceMatrices.lean` | Ordered incidence sublocales, multiset-erase criteria, `0`-`1` matrices, lifting, counts, dot products |
| `Papers/arxiv_2207_02728/DesignAlgebra.lean` | `Configuration.BlockDesign` bridge, complements, isomorphisms, regular PBD matrix characterization & Theorem 3 refutations |
| `Papers/arxiv_2207_02728/DualSystems.lean` | Dual incidence systems, transpose identity, constant-intersect/PBD duality |
| `Papers/arxiv_2207_02728/FishersInequality.lean` | Uniform Fisher's, Odd Town, generalised Fisher's, dual Fisher's, concrete design witnesses |
