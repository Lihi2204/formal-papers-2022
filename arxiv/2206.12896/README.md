# On the Impossibility of Decomposing Binary Matroids (`arXiv:2206.12896v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **On the Impossibility of Decomposing Binary Matroids** by Marilena
Leichter, Benjamin Moseley, and Kirk Pruhs (`arXiv:2206.12896v2`).

## Formalization Notes

1. **Lemma 3 (`ArXiVmain.tex:224`, `arXiv:2206.12896v2`, `n = 1` boundary case)**:
   - **Compiled claim**: Lemma 3 (lines 220–225) asserts that taking `d = n` gives coloring number
     `k = ⌈2 ^ n / n⌉` for the binary vector matroid `binaryMatroid n`.
   - **Discrepancy and disproof**: For `n = 1`, `binaryMatroid 1` is a 1-element rank-1 loopless
     matroid whose coloring number is `1`, whereas `⌈2 ^ 1 / 1⌉ = 2`. This is formally disproved
     under standard Lean axioms in
     `Papers.arxiv_2206_12896.binaryMatroid_one_chromaticNumber_ne_ceil`.
   - **Adjusted formulation and downstream impact**: The sharp identity
     `⌈(2 ^ n - 1) / n⌉` holds for all `n : ℕ`
     (`Papers.arxiv_2206_12896.chromaticNumber_binaryMatroid_eq_ceil_sub_one`) and equals
     `⌈2 ^ n / n⌉` for every `n ≥ 2` since `n ∤ 2 ^ n - 1` (`not_dvd_two_pow_sub_one`,
     `chromaticNumber_binaryMatroid_eq_ceil`). All downstream results in Section 2 remain valid.

2. **Proof of Theorem 5 (`ArXiVmain.tex:297`, `arXiv:2206.12896v2`, intermediate partition-length bound)**:
   - **Compiled proof step**: Line 297 in the proof of Theorem 5 asserts *"Then using the fact that
     $\ell$ is at most $n$..."* when bounding the number of rank-`d` flats covered across the `ℓ`
     parts `X₁, ..., X_ℓ` of an arbitrary `(b, c)`-decomposition of `binaryMatroid n`.
   - **Discrepancy and disproof**: While `ℓ ≤ b * M.rank` holds in general for every full-transversal
     `(b, c)`-decomposition (`Papers.arxiv_2206_12896.length_le_mul_rank_of_isBCDecompositionFull`)
     and specializes to `ℓ ≤ M.rank = n` when `b = 1` (`length_le_rank_of_isBCDecompositionFull_one`),
     the bound `ℓ ≤ n` fails when `b ≥ 2` (for instance, partitioning the 3-element rank-2 binary
     matroid `binaryMatroid 2` into `ℓ = 3` singletons yields a valid `(2, 1)`-decomposition with
     `ℓ = 3 > 2`). This is formally disproved under standard Lean axioms in
     `Papers.arxiv_2206_12896.exists_isBCDecompositionFull_length_gt_rank`.
   - **Adjusted formulation and downstream impact**: Theorem 5
     (`Papers.arxiv_2206_12896.le_four_mul_sq_mul_two_pow_of_isBCDecomposable` and
     `Papers.arxiv_2206_12896.le_four_mul_sq_mul_two_pow_of_isBCDecomposableFull`) holds verbatim
     without assuming `ℓ ≤ n`—and for all real `c : ℝ`, including `0 < c < 1` where the `c / 2 ≤ c ^ 2`
     algebraic bound also fails—by summing `((X i).ncard).choose 2` against
     `∑ i, (X i).ncard = 2 ^ n - 1` (`sum_choose_two_le_mul_ncard_real`) together with exact
     `q`-binomial pair-extension counting (`qBinom_two_pair_mul_pow_sub_one`,
     `ncard_rankDFlats_coveredBy_set_le_qBinom`, and
     `le_four_mul_mul_two_pow_sub_one_of_isBCDecomposition`).

## Source & Attribution

- **Title**: *On the Impossibility of Decomposing Binary Matroids*
- **Author(s)**: Marilena Leichter, Benjamin Moseley, Kirk Pruhs
- **Copyright**: Copyright © 2022 Marilena Leichter, Benjamin Moseley, Kirk Pruhs (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.12896 (`arXiv:2206.12896v2`); arXiv cs.DS (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All compiled definitions, lemmas, Theorem 5, corollaries, and the refutation of the
Bérczi–Schwarcz–Yamaguchi partition-reduction conjecture in `ArXiVmain.tex`
(through `\end{document}` at line 319; lines 321–400 are uncompiled draft text and there are no
figures in the source) are formalized under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) inside `namespace Papers.arxiv_2206_12896`, built on shared `Mathlib` and
`PaperLib` carriers (`Matroid`, `Matroid.Colorable`, `Matroid.chromaticNumber`, `Matroid.mulUnion`,
`Matroid.CommonColorable`, `Matroid.commonChromaticNumber`, `Matroid.IsReduction`,
`Matroid.IsPartitionMatroid`, `Matroid.BercziSchwarczYamaguchiPartitionReductionConjecture`,
`Matroid.vectorMatroid`, `Matroid.IsBinary`, `Matroid.projGeomMatroid`, `Matroid.fanoMatroid`,
`Submodule (ZMod 2) (Fin n → ZMod 2)`, and `qBinom`):

- **Section 1 & Section 1.2 (`Papers/arxiv_2206_12896/Defs.lean`)**:
  - Matroid and subset $k$-colorability (`IsColorable`, `subsetColoringNumber`), exact equivalence
    with `Matroid.Colorable`, `Matroid.chromaticNumber`, and `Matroid.mulUnion`
    (`isColorable_iff_colorable_restrict`, `isColorable_ground_iff`,
    `isColorable_iff_mulUnion_indep`), and Edmonds' Matroid Covering Theorem characterization
    (`isColorable_iff_forall_ncard_le_mul_rk`).
  - Matroid intersection coloring (`IsHereditarySetSystem`, `IsCommonIndep`,
    `IsIntersectionColorable`, `intersectionChromaticNumber`), the individual-matroid lower bound
    (`chromaticNumber_le_intersectionChromaticNumber`), and the $h = 2$ equivalence with
    `Matroid.CommonColorable` and `Matroid.commonChromaticNumber` (`isIntersectionColorable_pair_iff`,
    `intersectionChromaticNumber_pair_eq`).
  - Section 1.2 finite augmentation axioms, rank, and flats (`matroidOfFiniteCardAugment`,
    `rk_eq_sSup_ncard_indep`, `indep_exists_insert_of_ncard_lt`, `isFlat_iff_forall_rk_lt_insert`).
  - Definition 1 (`(b, c)`-decompositions with `c : ℝ`) in both the partial-transversal formulation
    (`IsBCDecomposition`, `IsBCDecomposable`) and full-transversal formulation
    (`IsBCDecompositionFull`, `IsBCDecomposableFull`), their equivalence
    (`isBCDecomposition_iff_isBCDecompositionFull`, `isBCDecomposable_iff_isBCDecomposableFull`), the
    $b = 1$ partition-reduction specialization (`isBCDecomposition_one_iff`,
    `isBCDecomposable_one_iff_exists_partition_reduction`, `isBCDecomposable_one_two_iff`), and the
    `[im2020matroid]` $k \cdot h \cdot c \cdot b^h$ intersection-coloring theorem
    (`imp20_intersection_colorable`).
- **Section 2, Definition 2, Lemma 3 & Lemma 4 (`Papers/arxiv_2206_12896/BinaryMatroid.lean`)**:
  - Definition 2: `binaryGround n` and `binaryMatroid n` via `Matroid.vectorMatroid`, canonical
    isomorphisms `binaryMatroidIsoProjGeom n` and `binaryMatroidThreeIsoFanoMatroid`, ground
    cardinality $2^n - 1$ (`binaryMatroid_ground_ncard`), rank $n$ (`binaryMatroid_rank`),
    simplicity/binary representation (`binaryMatroid_isBinary`), and the flat-to-subspace order
    isomorphism `binaryMatroidFlatOrderIso n`.
  - Lemma 3: density bound $|R| \cdot d \le (2^d - 1) \cdot r(R)$
    (`ncard_mul_rk_flat_le`), coloring number $\lceil (2^d - 1) / d \rceil$ of rank-$d$ flats
    (`isColorable_flat_iff`, `subsetColoringNumber_flat_eq_ceil`,
    `subsetColoringNumber_flat_toNat_eq_nat_div`), global coloring number $\lceil (2^n - 1) / n \rceil$
    for all $n$ (`chromaticNumber_binaryMatroid_eq_ceil_sub_one`), equality with $\lceil 2^n / n \rceil$
    for $n \ge 2$ (`not_dvd_two_pow_sub_one`, `chromaticNumber_binaryMatroid_eq_ceil`), and the
    Note 1 counterexample at $n = 1$ (`binaryMatroid_one_chromaticNumber_ne_ceil`).
  - Lemma 4: rank-$d$ flat enumeration (`rankDFlats n d`), exact
    `qBinom 2 n d` and pair-extension counts (`ncard_rankDFlats_eq_qBinom`,
    `ncard_rankDFlats_containing_pair_eq_qBinom`, `qBinom_two_pair_mul_pow_sub_one`), basis product
    identity (`ncard_rankDFlats_mul_prod_eq_prod`), intermediate bound $\bigl((2^n - 2^d)/2^d\bigr)^d$
    (`pow_div_le_ncard_rankDFlats`), and main lower bound $2^{d n} / 2^{d^2 + d}$ for $d \le n / 2$
    (`two_pow_le_two_pow_mul_ncard_rankDFlats`, `two_pow_div_le_ncard_rankDFlats`,
    `two_pow_div_le_ncard_rankDFlats_real`).
- **Section 2, Theorem 5 & Corollaries (`Papers/arxiv_2206_12896/Impossibility.lean`)**:
  - Minimum uncolorable flat rank `minUncolorableRank b`, uncolorability of rank-$d$ flats
    (`not_isColorable_flat_of_gt`, `not_isColorable_flat_minUncolorableRank`), flat covering
    (`FlatCoveredBy`, `exists_part_flatCoveredBy`), partition-length bounds
    (`length_le_mul_rank_of_isBCDecompositionFull`, `length_le_rank_of_isBCDecompositionFull_one`) and
    Note 2 counterexample (`exists_isBCDecompositionFull_length_gt_rank`), pair-extension upper
    bounds (`ncard_rankDFlats_containing_pair_le_choose`, `ncard_rankDFlats_containing_pair_le_pow`,
    `ncard_rankDFlats_coveredBy_set_le_qBinom`), and `ncard_rankDFlats_mul_le`.
  - Theorem 5 (`le_four_mul_mul_two_pow_sub_one_of_isBCDecomposition`,
    `le_four_mul_sq_mul_two_pow_of_isBCDecomposable`,
    `le_four_mul_sq_mul_two_pow_of_isBCDecomposableFull`), holding for all $n, b \in \mathbb{N}$ and
    all $c \in \mathbb{R}$, together with $(O(1), O(1))$-impossibility corollaries
    (`not_isBCDecomposable_of_gt`, `not_isBCDecomposableFull_of_gt`,
    `eventually_not_isBCDecomposable`) and the refutation of the Bérczi–Schwarcz–Yamaguchi conjecture
    (`not_isBCDecomposable_one_two`, `exists_binary_matroid_not_one_two_decomposable`,
    `not_bercziSchwarczYamaguchiPartitionReductionConjecture`).
  - Intended-domain non-vacuity and strict-separation witnesses (`fano_binaryMatroid_three_properties`,
    `binaryMatroid_two_one_one_decomposable`, `binaryMatroid_three_two_one_decomposable`,
    `not_isBCDecomposable_three_one_one`, `strict_generalization_binaryMatroid_three`).

Two minor source discrepancies (`ArXiVmain.tex:224` at $n = 1$ in Lemma 3 and
`ArXiVmain.tex:297` claiming $\ell \le n$ for $b \ge 2$ in the proof of Theorem 5) are formally
disproved (`binaryMatroid_one_chromaticNumber_ne_ceil`,
`exists_isBCDecompositionFull_length_gt_rank`), amended, and documented in
`## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Primary Declarations |
|:--- |:--- |:--- |
| Section 1 & 1.2: Matroid coloring & intersection | `Papers/arxiv_2206_12896/Defs.lean` | `IsColorable`, `subsetColoringNumber`, `isColorable_iff_forall_ncard_le_mul_rk`, `IsHereditarySetSystem`, `IsCommonIndep`, `IsIntersectionColorable`, `intersectionChromaticNumber`, `chromaticNumber_le_intersectionChromaticNumber`, `matroidOfFiniteCardAugment`, `isFlat_iff_forall_rk_lt_insert` |
| Section 1, Definition 1 & `[im2020matroid]` | `Papers/arxiv_2206_12896/Defs.lean` | `IsGroundPartition`, `IsNonemptyGroundPartition`, `IsBCDecomposition`, `IsBCDecompositionFull`, `isBCDecomposition_iff_isBCDecompositionFull`, `IsBCDecomposable`, `IsBCDecomposableFull`, `isBCDecomposable_iff_isBCDecomposableFull`, `isBCDecomposable_one_iff_exists_partition_reduction`, `isBCDecomposable_one_two_iff`, `imp20_intersection_colorable` |
| Section 2, Definition 2: Binary vector matroid | `Papers/arxiv_2206_12896/BinaryMatroid.lean` | `binaryGround`, `binaryMatroid`, `binaryMatroid_isBinary`, `binaryMatroid_ground_ncard`, `binaryMatroid_rank`, `binaryMatroidIsoProjGeom`, `binaryMatroidThreeIsoFanoMatroid`, `binaryMatroidFlatOrderIso` |
| Section 2, Lemma 3 | `Papers/arxiv_2206_12896/BinaryMatroid.lean` | `ncard_mul_rk_flat_le`, `isColorable_flat_iff`, `subsetColoringNumber_flat_eq_ceil`, `not_dvd_two_pow_sub_one`, `chromaticNumber_binaryMatroid_eq_ceil_sub_one`, `chromaticNumber_binaryMatroid_eq_ceil`, `binaryMatroid_one_chromaticNumber_ne_ceil` |
| Section 2, Lemma 4 | `Papers/arxiv_2206_12896/BinaryMatroid.lean` | `rankDFlats`, `ncard_rankDFlats_eq_qBinom`, `ncard_rankDFlats_containing_pair_eq_qBinom`, `qBinom_two_pair_mul_pow_sub_one`, `ncard_rankDFlats_mul_prod_eq_prod`, `pow_div_le_ncard_rankDFlats`, `two_pow_le_two_pow_mul_ncard_rankDFlats`, `two_pow_div_le_ncard_rankDFlats_real` |
| Section 2, Theorem 5 & Corollaries | `Papers/arxiv_2206_12896/Impossibility.lean` | `minUncolorableRank`, `FlatCoveredBy`, `exists_part_flatCoveredBy`, `length_le_mul_rank_of_isBCDecompositionFull`, `exists_isBCDecompositionFull_length_gt_rank`, `ncard_rankDFlats_coveredBy_set_le_qBinom`, `ncard_rankDFlats_mul_le`, `le_four_mul_mul_two_pow_sub_one_of_isBCDecomposition`, `le_four_mul_sq_mul_two_pow_of_isBCDecomposable`, `le_four_mul_sq_mul_two_pow_of_isBCDecomposableFull`, `not_isBCDecomposable_of_gt`, `eventually_not_isBCDecomposable` |
| Abstract & Section 1: Conjecture refutation & witnesses | `Papers/arxiv_2206_12896/Impossibility.lean` | `not_isBCDecomposable_one_two`, `exists_binary_matroid_not_one_two_decomposable`, `not_bercziSchwarczYamaguchiPartitionReductionConjecture`, `fano_binaryMatroid_three_properties`, `binaryMatroid_two_one_one_decomposable`, `binaryMatroid_three_two_one_decomposable`, `not_isBCDecomposable_three_one_one`, `strict_generalization_binaryMatroid_three` |
