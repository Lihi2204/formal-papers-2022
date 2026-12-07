# Qualitative Representations of Chromatic Algebras (`arXiv:2201.03098`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
of Badriah Al Juaid, Marcel Jackson, James Koussas, and Tomasz Kowalski, *Qualitative
representations of chromatic algebras* (`arXiv:2201.03098`).

## Source & Attribution

- **Title**: *Qualitative representations of chromatic algebras*
- **Author(s)**: Badriah Al Juaid, Marcel Jackson, James Koussas, Tomasz Kowalski
- **Copyright**: Copyright © 2022 Badriah Al Juaid, Marcel Jackson, James Koussas, Tomasz Kowalski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.03098 (`arXiv:2201.03098v1`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All original definitions, constructions, lemmas, propositions, theorems, corollaries, and
Summary Table Column-2 composition equations proved in `main.tex`
are formalized in Lean 4 with zero `sorry`s strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). Section 2 foundations—nonassociative relation algebras bridged to
`PaperLib.Algebra.RelationAlgebra`, herd embeddings, atom-level representation criteria,
Peircean atom structures, the `toComplexAlgebra` embedding/isomorphism, Maddux's characterization
`At(Cm(X)) ≅ X`, universe-decoupled representability, countable downward closure, and the sharp
finite cubic bound $3 |\mathrm{At}(\mathbf{A})|^3$—live in
`PaperLib.Logic.NonClassical.{RelationAlgebra,RepresentabilityReduction,ComplexAlgebra}`.
(No `arxiv_metadata.json` is present in `arXiv:2201.03098`, so no `vN` version
suffix is attached.)

External historical remarks cited in prose and the empirical computational search entries in Row
`{2, 3}` of the Summary Table (the Bruck–Ryser theorem `BR49` on nonexistence of projective planes,
Monk's non-finite-axiomatizability theorem `MJ64`, and the finite-$n$ Ramsey computational bounds
`n ≲ 2000` except `8, 13` from Alm / Manske) are not proved in `arXiv:2201.03098` and are outside
this formalization's claims. Several statements in the preprint require sharpened hypotheses or
boundary adjustments; each discrepancy is documented with compiling counterexamples and repaired
theorems in [Formalization Notes](#formalization-notes), [`Papers/arxiv_2201_03098/Errata.lean`](Papers/arxiv_2201_03098/Errata.lean), and
[`Papers/arxiv_2201_03098/BoundaryErrata.lean`](Papers/arxiv_2201_03098/BoundaryErrata.lean).

## Module Map

| Module | Paper Section | Key Declarations |
| :--- | :--- | :--- |
| `PaperLib.Logic.NonClassical.RelationAlgebra` | Sec. 2 (herds, atom criteria, bridges) | `NonAssocRelAlg`, `RelAlg`, `RelAlg.toRelationAlgebra`, `relAlgEquivRelationAlgebra`, `IsHerdMap`, `IsStrongSquareRep`, `IsStrongRepOn.ulift`, `IsQualRep`, `IsFeebleRep`, `strongSquareRep_iff_atoms`, `qualRep_iff_atoms`, `feebleRep_iff_atoms` |
| `PaperLib.Logic.NonClassical.RepresentabilityReduction` | Sec. 2 (universe decoupling & downward closure) | `IsStronglyRepresentable`, `is*Representable_iff_exists`, `exists_countable_*_of_countable`, `exists_finite_feebleRep_card_le`, `isRepresentable_iff_isStronglySquareRepresentable` |
| `PaperLib.Logic.NonClassical.ComplexAlgebra` | Sec. 2 (atom structures & finite bound) | `AtomStructure`, `AtomStructure.IsPeircean`, `ComplexAlgebra`, `atomStructureOf`, `toComplexAlgebra`, `toComplexAlgebraOrderIso`, `atomStructureOfComplexAlgebraIso`, `AtomStructure.isPeircean_iff_exists_nonAssocRelAlg`, `exists_finite_qualRep_card_le` |
| `Papers.arxiv_2201_03098.ChromaticAlgebra` | Sec. 3 & Summary Table Col. 2 | `ChromaticAtom`, `ChromaticAlg`, `coloringRep`, `IsQualColoring`, `IsFeebleColoring`, `IsStrongColoring`, `is*Representable_iff_coloring_exists`, `isFeeblyRepresentable_mono`, `colorAtom_comp_*` (16 Col. 2 equations) |
| `Papers.arxiv_2201_03098.BasicFamilies` | Sec. 4 (`S = ∅, {1}, {1,2}, {1,2,3}`) | `isStronglyRepresentable_zero`, `coloring_empty_unique`, `isStronglyRepresentable_empty_iff`, `isQualColoring_singleton_one_iff`, `isStronglyRepresentable_singleton_one_iff`, `symmDiffMinColor`, `isStronglyRepresentable_one_two`, `exists_finite_qualRep_one_two`, `disjointTrianglesColoring`, `isQualitativelyRepresentable_one_two_three`, `exists_finite_strongRep_one_two_three`, `isStronglyRepresentable_one_two_three` |
| `Papers.arxiv_2201_03098.Trichromatic` | Sec. 5 Part 1 (`S = {3}`, qualitative & `obs:3-feeble`) | `IsCommIdempQuasigroup`, `SatisfiesThreeCycle`, `quasigroupColoring₁`, `quasigroupColoring₂`, `midpointQuasigroup`, `isQualitativelyRepresentable_trichromatic_iff`, `isQualColoring_trichromatic_classification`, `isFeeblyRepresentable_of_three_mem` |
| `Papers.arxiv_2201_03098.TrichromaticStrong` | Sec. 5 Part 2 (`S = {3}`, strong reps) | `midpointThreeColoring`, `isStrongColoring_trichromatic_three_unique`, `isStrongSquareRep_trichromatic_three_unique`, `chromaticAlg_trichromatic_not_assoc`, `isStronglyRepresentable_trichromatic_iff` |
| `Papers.arxiv_2201_03098.DichromaticOrder` | Sec. 6 Part 1 (`S = {2}`) | `isFeeblyRepresentable_of_two_mem`, `exists_saturated_qualColoring`, `NaturallyOrderedSubgraph`, `about_ell`, `ell_eq_pred_or_succ`, `three_cases`, `one_forces_n`, `three_cases_n` |
| `Papers.arxiv_2201_03098.Dichromatic` | Sec. 6 Part 2 (`S = {2}` impossibility) | `one_out_1_1`, `all_out`, `two_out_n`, `two_out_1`, `one_out_1_n`, `not_isQualitativelyRepresentable_dichromatic`, `isQualitativelyRepresentable_dichromatic_iff`, `chromaticAlg_dichromatic_comp_assoc`, `relationAlgebraDichromatic`, `isStrongColoring_dichromatic_two_unique`, `not_isStronglyRepresentable_dichromatic`, `isStronglyRepresentable_dichromatic_iff` |
| `Papers.arxiv_2201_03098.Walecki` | Sec. 7 (`S = {2, 3}`, Walecki) | `cyclicShift`, `waleckiColoring`, `waleckiColor_shiftVertex`, `isQualColoring_waleckiColoring`, `isQualitativelyRepresentable_ramsey_of_pos`, `isQualitativelyRepresentable_ramsey` |
| `Papers.arxiv_2201_03098.LinearSpaceGeometry` | Sec. 8 Part 1 (`S = {1, 3}`) | `LinearSpace`, `IsParallelism`, `IsResolvingParallelism`, `LinearSpaceAtInf`, `LyndonGeometry`, `linearSpace_adjoined_iff`, `lyndonGeometry_adjoined`, `isFeeblyRepresentable_lyndon_iff_linearSpace`, `NearPencilLine`, `HasLS4`, `HasLS5`, `AffineLyndonGeometry`, `isQualColoring_parallelismColoring_iff`, `affineLyndonGeometry_of_affinePlane` |
| `Papers.arxiv_2201_03098.LyndonAlgebra` | Sec. 8 Part 2 (Lyndon strong rep, `thm:drop`, `cor:notstrLyndon`) | `DroppedPoint`, `DroppedLine`, `droppedParallel`, `affineLyndonGeometry_dropped`, `exists_affineLyndonGeometry_blocks_ge_four`, `isQualitativelyRepresentable_lyndon_iff`, `isStronglyRepresentable_lyndon_iff_affinePlane`, `isStronglyRepresentable_lyndon_iff` |
| `Papers.arxiv_2201_03098.InfiniteCardinals` | Sec. 9 (`thm:uncountable`) | `not_isStronglyRepresentable_infinite_of_mem`, `not_isStronglyRepresentable_cardinal_of_mem`, `isQualitativelyRepresentable_infinite_iff`, `isQualitativelyRepresentable_cardinal_iff`, `isQualitativelyRepresentable_ord_toType_iff`, `isFeeblyRepresentable_infinite_iff` |
| `Papers.arxiv_2201_03098.Errata` | Sec. 2 discrepancy counterexamples | `counter14AtomStructure`, `counter14_qualRep_card_ge`, `not_exists_qualRep_le_three_mul_atoms_counter14`, `nonInjCounterMap`, `nonCoveringHerdMap` |
| `Papers.arxiv_2201_03098.BoundaryErrata` | Secs. 5–8 & Summary Table boundary counterexamples | `counterexample_trichromatic_one`, `counterexample_lem_quasigrps_one`, `trichromatic_one_classification`, `counterexample_ramsey_zero_empty_graph`, `not_isQualRep_ramsey_fin_zero`, `counterexample_drop_three_one`, `counterexample_lyndon_three`, `paley13Coloring`, `not_linearSpace_adjoined_nearPencil3`, `not_linearSpace_adjoined_dropped_f4`, `counterexample_summary_dichromatic_small`, `counterexample_summary_zero_colors`, `counterexample_summary_lyndon_strong` |

## Formalization Notes

All references are to the compiled LaTeX source `main.tex`
of *Qualitative representations of chromatic algebras* (`arXiv:2201.03098`). (No `arxiv_metadata.json`
is present in `arXiv:2201.03098`, so no specific `vN` suffix is attached.) Each
discrepancy is witnessed by a compiling counterexample and sharp repair proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Finite Representation Bound (`lem:finiterep`, `main.tex:299–301`)

- **Paper statement**: Citing [HJK19, Lemma 13], Lemma `lem:finiterep` states that if a finite
  (atomic) nonassociative relation algebra $\mathbf{A}$ has a qualitative representation, then it
  has one over a base of size at most $3 |\mathrm{At}(\mathbf{A})|$.
- **Discrepancy**: Consider the $14$-atom symmetric Peircean atom structure
  `counter14AtomStructure` (`Errata.lean`) consisting of `id`, a background atom `bg`, and four
  atoms each of types `left`, `right`, and `top`, where consistent triples among diversity atoms
  are either two `bg` atoms with one non-`id` atom or a triangle `(left i, right j, top k)`.
  Its complex algebra admits a qualitative representation on $192$ vertices
  (`isQualitativelyRepresentable_counter14`), yet every qualitative representation must realize
  all $4^3 = 64$ triples `(left i, right j, top k)` at distinct vertices, forcing base size
  $|U| \ge 64 > 42 = 3 |\mathrm{At}(\mathbf{A})|$ (`counter14_qualRep_enatCard_ge`,
  `counter14_qualRep_card_ge`, `not_exists_qualRep_le_three_mul_atoms_counter14`).
- **Repair**: Formalized in `RelationAlgebra.exists_finite_qualRep_card_le`
  (`PaperLib/Logic/NonClassical/ComplexAlgebra.lean`) with the sharp cubic bound
  $3 |\mathrm{At}(\mathbf{A})|^3$ (taking one witness triple per consistent atom triple).

### 2. Atom-Level Characterization Hypotheses (`q-rep-char`, `main.tex:204–225`)

- **Paper statement**: Lemma `q-rep-char` states equivalences `(R1) ↔ (R2)`, `(Q1) ↔ (Q2)`, and
  `(F1) ↔ (F2)` for a complete atomic nonassociative algebra $\mathbf{A}$ and a map
  $\varphi : A \to \mathcal{P}(U \times U)$ assumed only to preserve Boolean operations, $1'$,
  and converse, without stating injectivity or atom-covering ($U \times U = \bigcup_{a \in
  \mathrm{At}(A)} \varphi(a)$).
- **Discrepancy**:
  - Without injectivity, `nonInjCounterMap : ChromaticAlg (Fin 1) ∅ → SetRel (Fin 1) (Fin 1)`
    (sending $X$ to `Set.univ` iff $1' \in X$) preserves all Boolean operations, $1'$, and
    converse (`nonInjCounterMap_props`) and satisfies `(F2)`
    (`nonInjCounterMap_satisfiesFeebleAtomCond`), yet fails injectivity and hence `(F1)`
    (`not_isFeebleRep_nonInjCounterMap`, `Errata.lean`).
  - Without atom-covering, on the complete atomic group algebra `ComplexAlgebra
    intGroupAtomStructure` over $(\mathbb{Z}, +)$, the map `nonCoveringHerdMap` into
    `SetRel (ℤ ⊕ ℤ) (ℤ ⊕ ℤ)` routing cross-summand pairs through the nonprincipal hyperfilter
    `Filter.hyperfilter ℤ` is an injective herd embedding (`isHerdMap_nonCoveringHerdMap`) and
    satisfies `(R2)`, `(Q2)`, and `(F2)`, yet fails `IsAtomCovering`
    (`not_isAtomCovering_nonCoveringHerdMap`) and fails `(F1)`, `(Q1)`, and `(R1)`
    (`not_isFeebleRep_nonCoveringHerdMap`, `not_isQualRep_nonCoveringHerdMap`,
    `not_isStrongSquareRep_nonCoveringHerdMap`, `Errata.lean`).
- **Repair**: `RelationAlgebra.feebleRep_iff_atoms`, `RelationAlgebra.qualRep_iff_atoms`, and
  `RelationAlgebra.strongSquareRep_iff_atoms` (`PaperLib/Logic/NonClassical/RelationAlgebra.lean`)
  require `IsHerdMap φ` (which includes injectivity) and `IsAtomCovering φ` (derived
  automatically from `IsHerdMap` when `A` is finite via `IsHerdMap.isAtomCovering_of_finite`).

### 3. Smallest Trichromatic Case $n = 1$ (`thm:trichromatic`, `main.tex:528–532`, Summary `main.tex:1731`)

- **Paper statement**: Theorem `thm:trichromatic` states that $\mathfrak{E}_{n+1}^{\{3\}}$ is
  qualitatively representable if and only if $n \ge 3$ is odd (and that up to isomorphism every
  representation arises from $\lambda_1^{-1}$ or $\lambda_2^{-1}$), and the Summary Table lists
  strong representability as `"Yes iff n = 3"`.
- **Discrepancy**: For $n = 1$, there are no triples of $3$ distinct proper colors, and on $K_2$
  there are no triangles; hence the unique $1$-edge coloring of $K_2$ yields a strong (and
  qualitative) representation of $\mathfrak{E}_{2}^{\{3\}}$ (`counterexample_trichromatic_one` in
  `BoundaryErrata.lean`, `isStronglyRepresentable_trichromatic_one` in `Trichromatic.lean`).
  For structural Part 2 at $n = 1$, no representation exists on $K_1$
  (`not_exists_qualColoring_trichromatic_one_on_one`), and every qualitative representation arises
  exclusively from $\lambda_2$ on `Option (Fin 1)` (`trichromatic_one_classification`).
- **Repair**: Formalized in `isQualitativelyRepresentable_trichromatic_iff` (`Trichromatic.lean`)
  and `isStronglyRepresentable_trichromatic_iff` (`TrichromaticStrong.lean`, `1 ≤ n`) as
  `n = 1 ∨ (3 ≤ n ∧ Odd n)` and `n = 1 ∨ n = 3`, respectively, and in
  `isQualitativelyRepresentable_trichromatic_iff_of_three_le` and
  `isStronglyRepresentable_trichromatic_iff_of_three_le` for `3 ≤ n`. The structural theorem
  `isQualColoring_trichromatic_classification` (`Trichromatic.lean`) covers all finite color
  sets `C` (routing `|C| = 0, 1` to `quasigroupColoring₂`).

### 4. Dropped Affine Plane of Order $n = 3$ with $k = 1$ (`thm:drop`, `main.tex:1446–1453`)

- **Paper statement**: Theorem `thm:drop` states that dropping any set $D$ of $k \le n - 2$
  points from an affine plane $(G, \mathscr{L})$ of order $n \ge 3$ and defining two lines to be
  parallel if they meet at a unique point of $D$ (or otherwise were parallel in $(G, \mathscr{L})$)
  yields an affine Lyndon geometry with $n + k + 1$ parallel classes.
- **Discrepancy**: When $n = 3$ and $k = 1 \le 3 - 2$ (for example, deleting $(0, 0)$ from
  `ZMod 3 × ZMod 3`), every line in $(G, \mathscr{L})$ has $3$ points, so every line passing
  through the deleted point retains only $2$ points in $G \setminus D$; thus the new parallel
  class contains no line of size $\ge 3$, violating `(LS4)` (`counterexample_drop_three_one`,
  `not_hasLS4_puncturedZMod3` in `BoundaryErrata.lean`, and `not_hasLS4_dropped_zmodThree_singleton`
  in `LyndonAlgebra.lean`). (Additionally, in the `(old, old, new)` case of `(LS5)` at
  `main.tex:1503–1506`, the line $L_3$ through $d_3$ must avoid the old directions of $L_1$ and
  $L_2$ as well as $D \setminus \{d_3\}$, which still leaves at least $(n + 1) - (k - 1) - 2 \ge 2$
  lines.)
- **Repair**: `affineLyndonGeometry_dropped` (`Papers/arxiv_2201_03098/LyndonAlgebra.lean`) adds
  the sharp condition `4 ≤ Configuration.AffinePlane.order P L ∨ D = ∅` alongside
  `3 ≤ Configuration.AffinePlane.order P L`.

### 5. Lyndon Algebras at $n = 3$, $n = 1$, and $n = 5$ (`cor:notstrLyndon`, `main.tex:1550–1554`, Summary `main.tex:1718–1720`)

- **Paper statement**: Corollary `cor:notstrLyndon` asserts that affine Lyndon geometries exist of
  all orders greater than $3$, equivalently $\mathfrak{E}_{n+1}^{\{1,3\}}$ is qualitatively
  representable for all $n \ge 3$, and the Summary Table states `"Yes iff n > 3"` for qualitative
  representability and `"Yes iff ∃ proj. plane of ord. n-1"` (without restricting $n \ge 4$) for
  strong representability. Moreover, the proof invokes prime-order affine planes in Theorem `thm:drop`.
- **Discrepancy**:
  - For $n = 3$, $\mathfrak{E}_{4}^{\{1,3\}}$ is not qualitatively (hence not strongly)
    representable (`counterexample_lyndon_three` in `BoundaryErrata.lean`,
    `not_isQualitativelyRepresentable_lyndon_three` in `LinearSpaceGeometry.lean`):
    any qualitative representation must realize a monochromatic triangle `[c_0, c_0, c_0]`, which
    by `(LS2)` and the exclusion of dichromatic triangles forces every edge in the graph to have
    color `c_0`, contradicting surjectivity onto $3$ colors. Yet a projective plane of order
    $3 - 1 = 2$ (the Fano plane) exists (`counterexample_summary_lyndon_strong`). (By the
    repaired `thm:drop`, $n \ge 4$ corresponds to affine Lyndon geometries of order $\ge 3$.)
  - For $n = 1$ (and $n = 0$), $\mathfrak{E}_{2}^{\{1,3\}}$ is strongly and qualitatively
    representable on $K_3$ (and $\mathfrak{E}_{1}^{\{1,3\}}$ on $K_1$), despite no projective
    plane of order $0$ existing (`counterexample_lyndon_one`, `counterexample_summary_lyndon_strong`
    in `BoundaryErrata.lean`, `isStronglyRepresentable_lyndon_one` in `LinearSpaceGeometry.lean`).
  - For $n = 5$ (affine Lyndon geometry of order $4$), `[p, 2(p - 1)]` over primes $p \ge 3$ misses
    $5$ (since $p = 3$ only gives $D = \varnothing$, i.e. $4$ blocks, and $p = 5$ starts at $6$
    blocks); order $4$ is obtained instead from the affine plane over $\mathbb{F}_4$
    (`GaloisField 2 2`).
- **Repair**: Formalized in `exists_affineLyndonGeometry_blocks_ge_four`,
  `exists_affineLyndonGeometry_order_ge_three`, the sharp qualitative classification
  `isQualitativelyRepresentable_lyndon_iff` (`n = 1 ∨ 4 ≤ n` for `1 ≤ n`), and Lyndon's strong
  representability equivalence `isStronglyRepresentable_lyndon_iff` /
  `isStronglyRepresentable_lyndon_iff_affinePlane` (`4 ≤ n`) in
  `Papers/arxiv_2201_03098/LyndonAlgebra.lean`.

### 6. Finite Strong Representations for $S = \{1, 2\}$ (Summary Table `main.tex:1725–1726`)

- **Paper statement**: The Summary Table entry for $S = \{1, 2\}$ states `"Yes (only infinite
  rep's)"` for strong representability of $\mathfrak{E}_{n+1}^{\{1,2\}}$.
- **Discrepancy**: Finite strong representations exist for $n = 1$ on $K_3$
  (`isStronglyRepresentable_one_two_one_finite`, `BoundaryErrata.lean`) and for $n = 2$ on the
  $13$-vertex Paley $2$-coloring `paley13Coloring` over `ZMod 13`
  (`isStronglyRepresentable_one_two_two_finite`, `BoundaryErrata.lean`).

### 7. Index Typo in `(LS5)` (`thm:qualLyndon`, `main.tex:1418`)

- **Paper statement**: Axiom `(LS5)` reads `$\overline{p_1p_2}\in d_1$, $\overline{p_2p_3}\in d_1$,
  $\overline{p_3p_1}\in d_3$`.
- **Discrepancy**: The second parallel class is a typographical repetition of $d_1$ for $d_2$ (a
  trichromatic triangle requires three distinct parallel classes $d_1, d_2, d_3$). Formalized with
  the corrected condition $\overline{p_2p_3} \in d_2$ in `HasLS5` (`LinearSpaceGeometry.lean`).

### 8. $L_\infty$ Distinguished-Line Presentation (`main.tex:1399, 1425–1431`)

- **Paper statement**: Section 8 asserts that adjoining the parallel classes of any parallelism
  $\varpi$ of a linear space $(G, \mathscr{L})$ (and in particular of any affine Lyndon geometry)
  as additional points at infinity forming a distinguished line $L_\infty$ yields a new linear space
  (a Lyndon geometry).
- **Discrepancy**: The adjoined incidence structure satisfies `(LS2)` (`partialLinear_adjoined`),
  and forms a linear space (satisfying `(LS1)` and `(LS3)`) if and only if the parallelism is
  *resolving* (`IsResolvingParallelism`: every parallel class contains a line through every point
  of $G$) and has at least two parallel classes (`Nontrivial`). Whenever a parallel class misses a
  point $p \in G$, adjoining that parallel class as a point $c_\infty \in L_\infty$ leaves $p$ and
  $c_\infty$ on no common line, violating `(LS1)`:
  - On the $3$-point near pencil `(NearPencilPoint 3, NearPencilLine 3)` with the trivial
    parallelism `Eq`, the base line misses point `0` (`not_isResolvingParallelism_nearPencil3`), so
    the adjoined structure fails to be a linear space (`not_linearSpace_adjoined_nearPencil3`,
    `BoundaryErrata.lean`).
  - Even for an `AffineLyndonGeometry`, dropping $(0, 0)$ from the affine plane of order $4$ over
    `GaloisField 2 2` (`affineLyndonGeometry_dropped_f4`) gives a parallelism in which every old
    parallel class misses its deleted line through $(0, 0)$ (`not_isResolvingParallelism_dropped_f4`),
    so adjoining $L_\infty$ fails `(LS1)` (`not_linearSpace_adjoined_dropped_f4`,
    `BoundaryErrata.lean`).
- **Repair**: Formalized in `LinearSpaceGeometry.lean` as `linearSpace_adjoined_iff`,
  `linearSpaceAtInf_adjoined`, and `lyndonGeometry_adjoined` under the sharp hypotheses
  `IsResolvingParallelism G L r` and `Nontrivial (Quotient (parallelismSetoid hr))`; conversely,
  deleting `lInf` from any `LinearSpaceAtInf` or `LyndonGeometry` unconditionally produces a
  resolving parallelism (`isResolvingParallelism_deletedParallel`, `affineLyndonGeometry_deleted`).

### 9. Quasigroup Colorings at $n = 1$ (`lem:quasigrps`, `main.tex:443–451`)

- **Paper statement**: Lemma `lem:quasigrps` is stated for any commutative idempotent quasigroup
  $(Q, \cdot)$ on $\{0, 1, \dots, n - 1\}$ without restricting $n \ge 2$, claiming that
  $\lambda_1^{-1}$ and $\lambda_2^{-1}$ are feeble representations of $\mathfrak{E}_{n+1}^{\{3\}}$,
  that `(1) ↔ (3)`, and that `(1) → (2)`.
- **Discrepancy**: For $n = 1$ (`C = Fin 1`), `finOneQuasigroup` (likewise `midpointQuasigroup 1`)
  is a commutative idempotent quasigroup satisfying `SatisfiesThreeCycle` vacuously, yet
  `quasigroupColoring₁` lives on `K_1` (`Fin 1`), which has no edges; thus $\lambda_1$ fails
  surjectivity, `IsFeebleColoring {3}`, `IsQualColoring {3}`, `RelationAlgebra.IsFeebleRep`, and
  `RelationAlgebra.IsQualRep` (`counterexample_lem_quasigrps_one`, `BoundaryErrata.lean`), whereas
  $\lambda_2$ (`quasigroupColoring₂`) succeeds on `K_2` (`Option (Fin 1)`).
- **Repair**: `isFeebleColoring_quasigroupColoring₁`,
  `coloringRep_quasigroupColoring₁_isFeebleRep`, `isQualColoring_quasigroupColoring₁_iff`, and
  `coloringRep_quasigroupColoring_isQualRep` (`Trichromatic.lean`) explicitly assume `[Nontrivial C]`
  (`|C| ≥ 2`), while `isFeebleColoring_quasigroupColoring₂` and
  `coloringRep_quasigroupColoring₂_isFeebleRep` hold unconditionally.

### 10. Empty-Graph Boundary $n = 0$ for Ramsey Algebras (Section 7, `main.tex:1360–1363`)

- **Paper statement**: The theorem in Section 7 (`main.tex:1360–1363`) states: *"For any natural
  number $n$ the algebra $\mathfrak{E}_{n+1}^{\{2,3\}}$ is qualitatively representable on the graph
  $K_{2n}$."*
- **Discrepancy**: For $n = 0$, $K_{2\cdot 0} = K_0$ (`Fin 0`) has empty vertex set, so
  `SetRel (Fin 0) (Fin 0)` is a one-element algebra (`Set.univ = ∅`) whereas
  `ChromaticAlg (Fin 0) {2, 3}` has two elements ($\top \neq \bot$). Consequently, no herd
  embedding, feeble representation, qualitative representation, or qualitative coloring exists on
  `Fin (2 * 0)` (`counterexample_ramsey_zero_empty_graph` and `not_isQualRep_ramsey_fin_zero`,
  `BoundaryErrata.lean`).
- **Repair**: `isQualitativelyRepresentable_ramsey_of_pos` (`Walecki.lean`) realizes $K_{2n}$ via
  `waleckiColoring n` for `1 ≤ n` (`[NeZero n]`), while `isQualitativelyRepresentable_ramsey 0`
  realizes `ChromaticAlg (Fin 0) {2, 3}` on $K_1$ (`Unit`) via `isStronglyRepresentable_zero`.

### 11. Summary Table Small-$n$ Entries for $S \in \{\{2\}, \{1\}, \varnothing\}$ (`main.tex:1736, 1741, 1746`)

- **Paper statement**: In the Summary Table, Row `{2}` (`main.tex:1736`) states `"No | No"`
  for qualitative and strong representability of $\mathfrak{E}_{n+1}^{\{2\}}$, while Rows `{1}`
  (`main.tex:1741`) and `∅` (`main.tex:1746`) state `"Yes iff n = 1 | Yes iff n = 1"`.
- **Discrepancy**:
  - For $S = \{2\}$, $\mathfrak{E}_{n+1}^{\{2\}}$ is strongly and qualitatively representable for
    $n = 0$ (`Unit`), $n = 1$ (`K_2`), and $n = 2$ (the `5`-vertex pentagon `ZMod 5`), refuted in
    `counterexample_summary_dichromatic_small` (`BoundaryErrata.lean`); non-representability holds
    only for $n > 2$.
  - For $S \in \{\{1\}, \varnothing\}$, the $n = 0$ identity-only algebra
    `ChromaticAlg (Fin 0) S` is also strongly and qualitatively representable on `Unit`
    (`counterexample_summary_zero_colors`, `BoundaryErrata.lean`).
- **Repair**: Formalized with sharp conditions `1 ≤ n` (`isQualitativelyRepresentable_dichromatic_iff`,
  `isStronglyRepresentable_dichromatic_iff`, `is*Representable_empty_iff`,
  `is*Representable_singleton_one_iff`) and `2 < n` (`not_isQualitativelyRepresentable_dichromatic`,
  `not_isStronglyRepresentable_dichromatic`), with `n = 0` covered by `isStronglyRepresentable_zero`.

### 12. Minor Source Typos

- `main.tex:579, 611` (`fig:complex` prose and caption): writes $\mathfrak{E}_{n}^{\{3\}}$ /
  $\mathfrak{E}_{7}^{\{3\}}$ as a subscript slip for $\mathfrak{E}_{n+1}^{\{3\}}$ /
  $\mathfrak{E}_{8}^{\{3\}}$.
- `main.tex:987` (Section 6): writes $\mathfrak{E}_{n+1}^{\{1,3\}}$ as a superscript slip for
  $\mathfrak{E}_{n+1}^{\{2\}}$.
