# Rainbow Triangles in Families of Triangles (`arXiv:2209.15493`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Rainbow triangles in families of triangles* by Ido Goorevitch and Ron Holzman (`arXiv:2209.15493`, 2022), verified completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no external axioms or megatheorems.

## Source & Attribution

- **Title**: *Rainbow triangles in families of triangles*
- **Author(s)**: Ido Goorevitch, Ron Holzman
- **Copyright**: Copyright © 2022 Ido Goorevitch, Ron Holzman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.15493 (`arXiv:2209.15493v2`); arXiv math.CO
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Coverage

This formalization covers 100% of the definitions, constructions, theorems, intermediate steps, and illustrative examples in `main.tex` (the staged version incorporating the authors' post-v1 historical abstract/remarks attributing prior discovery of the `n^2 / 8` bound to Győri (2006, Theorem 2) and Frankl–Füredi–Simonyi (unpublished), and Győri (2006, Theorem 1) for repetitions when `n ≥ 100`):

- **Section 1 & Definitions** (`Papers/arxiv_2209_15493/Defs.lean`):
  - General rainbow subsets (`IsRainbowSet`), triangle edge sets (`triangleEdgeSet`), distinct triangle families (`IsTriangleFamily`, `HasRainbowTriangle`, `IsRainbowTriangleFree`), multiset triangle families (`IsTriangleMultiset`, `HasMultisetRainbowTriangle`, `IsMultisetRainbowTriangleFree`), and equivalence bridges (`hasRainbowTriangle_iff_isRainbowSet`, `hasMultisetRainbowTriangle_iff_isRainbowSet`, `hasMultisetRainbowTriangle_iff_exists_isRainbowSet`, `isMultisetRainbowTriangleFree_val_iff`).
  - Union graph `unionGraph`, independence intersection bounds (`card_inter_le_one_and_two_le_card_sdiff`), shared-edge uniqueness (`eq_of_shared_edges`), and negative benchmark checks (`not_isRainbowTriangleFree_fin4_example`, `not_isMultisetRainbowTriangleFree_replicate_three`).
- **Extremal Family $\mathcal{T}^*_n$** (`Papers/arxiv_2209_15493/ExtremalFamily.lean`):
  - Vertex-bijection isomorphisms `TriangleFamilyIso` preserving membership and rainbow-triangle freeness.
  - Structural predicate `IsExtremalFamily` and canonical family `extremalFamily n` on `Fin n` for `4 ∣ n` (Figure 1), with proofs of `isTriangleFamily_extremalFamily`, `isRainbowTriangleFree_extremalFamily`, `card_extremalFamily` (`8 * |𝒯^*_n| = n^2`), `isExtremalFamily_iff_nonempty_iso`, and the `n = 8` witness `extremalFamily_eight_spec`.
- **Theorem 2.1 — Sharp Upper Bound for Distinct Triangles** (`Papers/arxiv_2209_15493/DistinctUpper.lean`):
  - Edge assignment `betaEdge` (`β : 𝒯 → E(B)`), degree `betaDeg`, double-counting identity `sum_sum_betaDeg_eq` (Eq. `(1)`), independent set construction `indepSetFor` (Figure 2) with `card_indepSetFor` and `isIndepSet_indepSetFor`, bounds `sum_betaDeg_le_card_A` (Eq. `(2)`) and `two_mul_card_le_mul` (Eq. `(3)`), and Theorem 2.1 (`eight_mul_card_le_sq`, `card_le_sq_div_eight`).
- **Theorem 2.2 — Uniqueness of the Extremal Family** (`Papers/arxiv_2209_15493/ExtremalUniqueness.lean`):
  - Arithmetic divisibility `four_dvd_of_eight_mul_eq_sq` (`4 ∣ n`), equality saturation `equality_analysis`, Step 1 (`step1_no_triangle_in_B`), the `A`-colored multigraph `inducedMultigraph` (`Graph V (Finset V)`) and Properties 1–4 (`inducedMultigraph_triangleFree`, `inducedMultigraph_path_three_ne_color`, `inducedMultigraph_simple_of_same_color`, `inducedMultigraph_regular`; Figures 3–4), Step 2 (`step2_case_all_nonsimple`, `step2_no_simple_edge`), Theorem 2.2 (`isExtremalFamily_of_eight_mul_card_eq`, `extremal_uniqueness`, `isExtremalFamily_of_card_eq_sq_div_eight`, `extremal_uniqueness_of_card_eq_sq_div_eight`), and non-vacuity witness `swapped_extremalFamily_eight_nonempty_iso`.
- **Section 3 & Theorem 3.1 — Families Allowing Repetitions** (`Papers/arxiv_2209_15493/MultisetBound.lean`):
  - Multiplicity bound `count_le_two_of_isMultisetRainbowTriangleFree` (`count ≤ 2`), decomposition `distinctTriangles_val_add_repeatedTriangles_val` (`𝒯 = 𝒯₁ + 𝒯₂`), and local linearity of `unionGraph (repeatedTriangles 𝒯)` (`locallyLinear_unionGraph_repeatedTriangles`, `cliqueFinset_unionGraph_repeatedTriangles`).
  - Direct derivation of the Ruzsa–Szemerédi `(6, 3)` `o(n^2)` bound (`locallyLinear_card_cliqueFinset_lt`, `ruzsaSzemerediNumberNat_isLittleO`, `locallyLinear_card_edgeFinset_lt`) from Mathlib's triangle removal lemma (`SimpleGraph.EdgeDisjointTriangles.farFromTriangleFree` and `SimpleGraph.FarFromTriangleFree.le_card_cliqueFinset`) under standard Lean axioms.
  - Multiset upper bounds: exact `n^2 / 4` bound (`four_mul_card_le_sq_of_isMultisetRainbowTriangleFree`), `n^2 / 8 + ruzsaSzemerediNumberNat n` (`card_le_sq_div_eight_add_ruzsaSzemeredi`), and Theorem 3.1 in `ε`-`N`, additive `o(n^2)`, and multiplicative `1 + o(1)` forms (`multiset_upper_bound_eps`, `multiset_upper_bound_add_littleO`, `multiset_upper_bound_mul_littleO`), plus the exact asymptotic formula `maxRainbowFreeMultisetCard_isLittleO`.
  - Construction and verification of the 12-triangle rainbow-triangle-free multiset on 9 vertices (`smallNineExample`, Figure 5), proving `smallNineExample_beats_bound` (`12 > 9^2 / 8`) and `eight_mul_card_smallNineExample_gt`.
  - Note: Prose remarks in Section 3 cite Fox (2011) for the sharper quantitative Ruzsa–Szemerédi bound `n^2 / exp(Ω(log^* n))` and note that the authors' conjecture that the exact `n^2 / 8` bound holds for multisets for sufficiently large `n` was proved earlier by Győri (2006, Theorem 1) for `n ≥ 100`.

## Formalization Notes

None.

## Module Map

| File | Main Declarations |
| :--- | :--- |
| `Papers/arxiv_2209_15493.lean` | Umbrella export for all modules in `Papers.arxiv_2209_15493` |
| `Papers/arxiv_2209_15493/Defs.lean` | `IsRainbowSet`, `triangleEdgeSet`, `IsTriangleFamily`, `HasRainbowTriangle`, `IsRainbowTriangleFree`, `IsTriangleMultiset`, `HasMultisetRainbowTriangle`, `IsMultisetRainbowTriangleFree`, `unionGraph`, `eq_of_shared_edges` |
| `Papers/arxiv_2209_15493/ExtremalFamily.lean` | `TriangleFamilyIso`, `IsExtremalFamily`, `extremalFamily`, `card_extremalFamily`, `isExtremalFamily_iff_nonempty_iso` |
| `Papers/arxiv_2209_15493/DistinctUpper.lean` | `edgesInB`, `betaEdge`, `betaDeg`, `sum_sum_betaDeg_eq`, `indepSetFor`, `sum_betaDeg_le_card_A`, `eight_mul_card_le_sq`, `card_le_sq_div_eight` |
| `Papers/arxiv_2209_15493/ExtremalUniqueness.lean` | `four_dvd_of_eight_mul_eq_sq`, `equality_analysis`, `step1_no_triangle_in_B`, `inducedMultigraph`, `edgeColor`, `IsSimpleEdge`, `step2_case_all_nonsimple`, `step2_no_simple_edge`, `extremal_uniqueness`, `extremal_uniqueness_of_card_eq_sq_div_eight` |
| `Papers/arxiv_2209_15493/MultisetBound.lean` | `count_le_two_of_isMultisetRainbowTriangleFree`, `distinctTriangles`, `repeatedTriangles`, `ruzsaSzemerediNumberNat_isLittleO`, `multiset_upper_bound_eps`, `multiset_upper_bound_add_littleO`, `multiset_upper_bound_mul_littleO`, `maxRainbowFreeMultisetCard_isLittleO`, `smallNineExample`, `smallNineExample_spec` |

## Build and Verification

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2209_15493'
```
