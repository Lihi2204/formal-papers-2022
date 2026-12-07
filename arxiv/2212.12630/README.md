# Study of Exoo's Lower Bound for Ramsey Number $R(5, 5)$ (`arXiv:2212.12630v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Lachlan Ge, Yasiru Jayasooriya, Alex Qiu, Michael Sun, and
Victor Yuan, *Study of Exoo's lower bound for Ramsey number $R(5,5)$* (`arXiv:2212.12630v3`,
`main.tex`).

## Formalization Notes

This file records one numerical discrepancy encountered while formalizing Lachlan Ge, Yasiru
Jayasooriya, Alex Qiu, Michael Sun, and Victor Yuan, *Study of Exoo's lower bound for Ramsey
number $R(5,5)$* (`arXiv:2212.12630v3`, `main.tex`). All results in
Sections 1–5 and Example 6.1 hold exactly as stated in the paper.

### 1. Section 6, Example 6.2 (`main.tex`, lines 1166–1167, `arXiv:2212.12630v3`)

- **Source statement**: Starting from $\mathrm{Cyclic}(43)$ on $K_{43}$, applying the sixteen
  red-to-blue edge colour changes of $\mathrm{Exoo}(42)$ without deleting vertex $0$, and
  additionally changing the colour of $\mathrm{e}(21, 22)$ from red to blue yields a $2$-colouring
  of $K_{43}$ with *one red $K_5$ and eight blue $K_5$'s*.
- **Note**: Changing $\mathrm{e}(21, 22)$ from red to blue eliminates three of the four red
  $K_5$'s of Example 6.1, leaving the single red $K_5$ $\{0, 1, 2, 22, 23\}$ as stated. However,
  because recolouring $\mathrm{e}(21, 22)$ from red to blue only enlarges the blue edge set
  (`exoo43Blue ≤ exoo43Flip2122Blue`), every one of the $9$ blue $K_5$'s established in Example 6.1
  persists. Moreover, $\mathrm{e}(21, 22)$ combines with the already recoloured edge
  $\mathrm{e}(16, 17)$ to form two additional blue $K_5$'s,
  $$\{13, 16, 17, 21, 22\} \quad \text{and} \quad \{16, 17, 21, 22, 25\},$$
  whose remaining pairwise chord lengths lie in $\{3, 4, 5, 6, 8, 9\}$ (all blue-lengths). Thus the
  resulting colouring of $K_{43}$ has **$11$ blue $K_5$'s** (for a total of $12$ monochromatic
  $K_5$'s) rather than $8$.
- **Counterexample and repaired classification in Lean (`Variations.lean`)**:
  - `Papers.arxiv_2212_12630.nine_le_card_exoo43Flip2122Blue_cliqueFinset_five`: proves directly by
    subgraph monotonicity from Example 6.1 that at least $9$ blue $K_5$'s are present.
  - `Papers.arxiv_2212_12630.isNClique_exoo43Flip2122Blue_extra`: verifies that both
    $\{13, 16, 17, 21, 22\}$ and $\{16, 17, 21, 22, 25\}$ are blue $5$-cliques in
    `exoo43Flip2122Blue`.
  - `Papers.arxiv_2212_12630.card_exoo43Flip2122Blue_cliqueFinset_five_ne_eight`: refutes the
    count `(exoo43Flip2122Blue.cliqueFinset 5).card = 8` on the exact $K_{43}$ colouring of
    Example 6.2.
  - `Papers.arxiv_2212_12630.exoo43Flip2122Red_cliqueFinset_five`,
    `Papers.arxiv_2212_12630.card_exoo43Flip2122Red_cliqueFinset_five`,
    `Papers.arxiv_2212_12630.exoo43Flip2122Blue_cliqueFinset_five`, and
    `Papers.arxiv_2212_12630.card_exoo43Flip2122Blue_cliqueFinset_five`: establish the exact
    classifications and counts ($1$ red $K_5$ and $11$ blue $K_5$'s, total $12$ via
    `Papers.arxiv_2212_12630.card_monochromatic_k5_exoo43Flip2122`).

## Source & Attribution

- **Title**: *Study of Exoo's lower bound for Ramsey number $R(5,5)$*
- **Authors**: Lachlan Ge, Yasiru Jayasooriya, Alex Qiu, Michael Sun, and Victor Yuan
- **Copyright**: Copyright © 2022 Lachlan Ge, Yasiru Jayasooriya, Alex Qiu, Michael Sun, and Victor
  Yuan (retained under the source paper license)
- **Source**: [https://arxiv.org/abs/2212.12630](https://arxiv.org/abs/2212.12630)
  (formalized from `arXiv:2212.12630v3`, December 2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`,
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/); full
  legal code at
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is licensed without warranties of any kind
  pursuant to Section 5 (*Disclaimer of Warranties and Limitation of Liability*) of `CC BY 4.0`
  ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv-2212.12630.lean` and
  `Papers/arxiv-2212.12630/*.lean`) together with `README.md` constitute an
  AI-generated formalization adapted from `arXiv:2212.12630v3`, translating its definitions,
  statements, and human-checkable case proofs into machine-checked Lean 4. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** The open McKay–Radziszowski
  conjecture $R(5, 5) = 43$ (`SimpleGraph.McKayRadziszowskiConjecture`, defined as a `Prop` in
  `PaperLib.Combinatorics.Ramsey.RamseyMultiplicityBounds`) is not assumed;
  `MainTheorem.lean` proves Exoo's unconditional lower bound $43 \le R(5, 5)$
  (`Papers.arxiv_2212_12630.fortyThree_le_cliqueRamsey_five_five`) and establishes exact
  equivalences between `SimpleGraph.McKayRadziszowskiConjecture` (`SimpleGraph.cliqueRamsey 5 5 = 43`)
  and monochromatic $K_5$-forcing / positivity of the Ramsey multiplicity
  `SimpleGraph.ramseyMultiplicity (⊤ : SimpleGraph (Fin 5)) 43`.

## Canonical Carriers

- **Canonical carriers**: Minor-arc distance on the 43-cycle uses `ZMod.cyclicDist` from
  `PaperLib.Data.ZMod.CyclicMetric`, $\mathrm{Cyclic}(43)$ is modeled via
  `SimpleGraph.circulantGraph` on `ZMod 43`, $\mathrm{Exoo}(42)$ is modeled as the induced
  subgraph on `{ v : ZMod 43 // v ≠ 0 }` after recolouring the $16$ edges of `colorChangeEdges`,
  cliques and clique-freeness use `SimpleGraph.IsNClique`, `SimpleGraph.CliqueFree`, and
  `SimpleGraph.cliqueFinset`, $R(5, 5)$ uses `SimpleGraph.cliqueRamsey 5 5`, and Ramsey
  multiplicity uses `SimpleGraph.ramseyMultiplicity`.
- **Formalization notes**: One numerical count discrepancy in Section 6, Example 6.2 (`main.tex` lines
  1166–1167 of `arXiv:2212.12630v3`: $11$ blue $K_5$'s rather than $8$ when $\mathrm{e}(21, 22)$ is
  also recoloured blue on $K_{43}$) is documented with a compiling counterexample and exact
  classification in [Formalization Notes](#formalization-notes) and [`Variations.lean`](Papers/arxiv_2212_12630/Variations.lean).

## Section-to-Module Mapping

All declarations specific to this paper reside strictly inside `namespace Papers.arxiv_2212_12630`
and are re-exported by [`Papers/arxiv-2212.12630.lean`](Papers/arxiv_2212_12630/)
(`'Papers.arxiv_2212_12630'`).

| Module | Source section (`main.tex`) | Key Lean declarations |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2212_12630/Defs.lean) | Sections 1–2 definitions (lines 131–342) | `redLengths`, `blueLengths`, `redJumps`, `blueJumps`, `cyclic43Red`, `cyclic43Blue`, `cyclicRedK5`, `consecFlipStarts`, `colorChangeEdges`, `exoo43Red`, `exoo43Blue`, `exoo42Red`, `exoo42Blue`, `blueDiffs`, `edgeSymm`, `AreSymmetricAbout`, `AreSetsSymmetricAbout`, `commonBlueNeighborsConsec`, `IsStandardClique` |
| [`CyclicStructure.lean`](Papers/arxiv_2212_12630/CyclicStructure.lean) | Section 1, Proposition 1.1, Lemma 1.1 (lines 139–245) | `cyclicDist_unique_spec`, `cyclicDist_eq_min_dist_nat`, `disjoint_redLengths_blueLengths`, `redLengths_union_blueLengths`, `cyclic43Blue_eq_compl`, `isNClique_cyclicRedK5`, `cyclicRedK5_injective`, `card_image_cyclicRedK5`, `card_colorChangeEdges`, `exoo43Blue_eq_compl`, `exoo42Blue_eq_compl`, `zero_mem_cyclicRedK5_iff`, `not_isNClique_exoo43Red_cyclicRedK5_of_zero_notMem`, `not_isNClique_exoo42Red_cyclicRedK5` |
| [`SymmetryAndStandard.lean`](Papers/arxiv_2212_12630/SymmetryAndStandard.lean) | Section 2, Lemma 2.2, standard-$K_5$ reduction (lines 246–342, 593–595) | `cyclic43Blue_adj_iff_dist_nat`, `exoo42Blue_adj_of_dist_nat`, `exoo42Red_adj_of_dist_nat`, `areSetsSymmetricAbout_iff_bijection`, `cyclic43Red_adj_of_areSymmetricAbout`, `cyclic43Blue_adj_of_areSymmetricAbout`, `filter_cyclic43Blue_consec`, `card_commonBlueNeighborsConsec`, `areSetsSymmetricAbout_commonBlueNeighborsConsec`, `exists_standard_of_isNClique_five` |
| [`RedStandardCases.lean`](Papers/arxiv_2212_12630/RedStandardCases.lean) | Section 3, Lemmas 3.1–3.3 (lines 344–548) | `standard_redK5_of_two_mem`, `not_standard_redK5_of_three_mem_two_notMem`, `not_standard_redK5_of_eight_mem` |
| [`RedCheck.lean`](Papers/arxiv_2212_12630/RedCheck.lean) | Section 3, Lemmas 3.4–3.5, Theorem 3.1 (lines 550–588) | `isStandardClique_cyclicRedK5_one`, `standard_redK5_iff`, `cyclic43Red_isNClique_five_iff`, `cyclic43Red_cliqueFinset_five`, `card_cyclic43Red_cliqueFinset_five`, `exoo42Red_cliqueFree_five` |
| [`BlueCyclic.lean`](Papers/arxiv_2212_12630/BlueCyclic.lean) | Section 4 (lines 589–714) | `not_standard_blueK5_of_four_mem`, `not_standard_blueK5_of_five_mem`, `not_standard_blueK5_of_six_mem`, `not_standard_blueK5_of_seven_mem`, `not_standard_blueK5_of_nine_mem`, `not_isStandardClique_cyclic43Blue`, `cyclic43Blue_cliqueFree_five` |
| [`BlueExoo.lean`](Papers/arxiv_2212_12630/BlueExoo.lean) | Section 5, Lemma 5.1, Theorem 5.1, Proposition 5.1 (lines 859–1078) | `filter_exoo43Blue_consec`, `exoo43Blue_adj_consecFlip`, `no_colorChange_in_commonBlueNeighborsConsec`, `not_isNClique_exoo43Blue_of_consecFlip`, `not_isNClique_exoo42Blue_of_consecFlip`, `not_isNClique_exoo42Blue_edge_four_five`, `isNClique_exoo43Blue_flip_zero_one`, `commonBlueNeighbors1132`, `filter_exoo43Blue_11_32`, `not_isNClique_exoo42Blue_edge_11_32`, `isNClique_exoo43Blue_imp_cyclic_or_zero_11_32`, `isNClique_exoo42Blue_imp_cyclic43Blue` |
| [`MainTheorem.lean`](Papers/arxiv_2212_12630/MainTheorem.lean) | Introduction (lines 90–98), Section 5 conclusion (line 1078), Section 6 remark (line 1177) | `exoo42Blue_cliqueFree_five`, `exoo42_red_and_blue_cliqueFree_five`, `exoo42Red_and_compl_cliqueFree_five`, `not_isEdgeRamsey₂_top_fin_42_five`, `fortyThree_le_cliqueRamsey_five_five`, `cliqueRamsey_five_five_eq_43_iff_forall_exists_monochromatic_k5`, `cliqueRamsey_five_five_eq_43_iff_forall_monochromatic_cliqueFinset_pos`, `cliqueRamsey_five_five_eq_43_iff_ramseyMultiplicity_pos`, `mcKayRadziszowskiConjecture_iff_ramseyMultiplicity_pos` |
| [`Variations.lean`](Papers/arxiv_2212_12630/Variations.lean) | Section 6, Examples 6.1–6.2 (lines 1099–1168) | `exoo43RedK5s`, `exoo43BlueK5s`, `exoo43Red_cliqueFinset_five`, `card_exoo43Red_cliqueFinset_five`, `exoo43Blue_cliqueFinset_five`, `card_exoo43Blue_cliqueFinset_five`, `card_monochromatic_k5_exoo43`, `exoo43Flip2122Red`, `exoo43Flip2122Blue`, `exoo43Flip2122Red_cliqueFinset_five`, `card_exoo43Flip2122Red_cliqueFinset_five`, `exoo43Flip2122BlueK5s`, `exoo43Flip2122Blue_cliqueFinset_five`, `card_exoo43Flip2122Blue_cliqueFinset_five`, `card_exoo43Flip2122Blue_cliqueFinset_five_ne_eight`, `card_monochromatic_k5_exoo43Flip2122` |

## Verification Commands

```bash
lake build PaperLib.Combinatorics.Ramsey.RamseyMultiplicityBounds
lake exe runLinter --no-build PaperLib.Combinatorics.Ramsey.RamseyMultiplicityBounds
lake env .lake/build/bin/module-system 'Papers.arxiv_2212_12630' PaperLib.Combinatorics.Ramsey.RamseyMultiplicityBounds
```
