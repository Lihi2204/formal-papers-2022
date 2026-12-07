# Extremal Sombor Indices of Trees with a Given Degree Sequence (`arXiv:2211.11920`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Ivan Damnjanović, Marko Milošević, and Dragan Stevanović, *"A note on
extremal Sombor indices of trees with a given degree sequence"*, `arXiv:2211.11920`.

## Formalization Notes

None.

All compiled definitions, hypotheses, theorem statements, and proof arguments in
`arxiv_version.tex` (`arXiv:2211.11920`) are formalized directly on
canonical `SimpleGraph` carriers under standard Lean axioms without statement discrepancies.

## Source & Attribution

- **Title**: *A note on extremal Sombor indices of trees with a given degree sequence*
- **Author(s)**: Ivan Damnjanović, Marko Milošević, Dragan Stevanović
- **Copyright**: Copyright © 2022 Ivan Damnjanović, Marko Milošević, Dragan Stevanović (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.11920 (`arXiv:2211.11920v1`); DOI: https://doi.org/10.46793/match.90-1.197D; MATCH Commun. Math. Comput. Chem. 90 (2023) 197-202
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All results are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`)
with zero custom axioms or external `megatheorem` assumptions. In particular, the cited general
extremal theorem of Hua Wang (*Cent. Eur. J. Math.* 12 (2014) 1656–1663; Theorem 1 in
`arxiv_version.tex`) is proved in full inside `PaperLib` under
standard Lean axioms and instantiated on the paper's negated Sombor kernel
`f(x, a) = -\sqrt{x^2 + a^2}`.

Note that `fig-greedy.png` is not included in the staged source archive; its
construction for the internal degree sequence `(5, 4, 3, 3, 3, 2, 2, 2)` is completely described in
prose in `arxiv_version.tex` and is formalized via explicit
non-isomorphic alternating greedy tree witnesses.

## Main Declarations

All paper declarations live in `namespace Papers.arxiv_2211_11920` across
`Papers/arxiv_2211_11920/WangSombor.lean` (Sections 1–4) and
`Papers/arxiv_2211_11920/Witnesses.lean` (Section 5 concrete witnesses), and are re-exported by
`Papers/arxiv_2211_11920.lean`:

- **Negated Sombor kernel & squaring equivalence**:
  - `negSomborKernel`, `negSomborKernel_symm`
  - `sombor_sq_prod_le_iff`, `sombor_sq_prod_lt_iff`
  - `sombor_sqrt_add_le_iff_sq_prod`, `sombor_sqrt_add_lt_iff_sq_prod`
  - `isStrictCrossingKernel_negSomborKernel`, `isCrossingKernel_negSomborKernel`
  - `edgeDegreeSum_negSomborKernel` (`G.edgeDegreeSum negSomborKernel _ = -G.somborIndex`)
- **Edge-switching monotonicity for Sombor index**:
  - `somborIndex_treeSwitch_add`, `somborIndex_treeSwitch_le`, `somborIndex_treeSwitch_lt`,
    `somborIndex_le_treeSwitch`, `somborIndex_lt_treeSwitch`
- **Wang's extremal tree theorem (Theorem 1)**:
  - `wang_theorem_of_internalDegSeq`, `wang_theorem_sameDegreeSeq`, `wang_theorem_canonical`,
    `wang_theorem_exists`
- **Sombor index extremality & non-uniqueness (Corollary)**:
  - `somborIndex_extremal_of_internalDegSeq`, `somborIndex_extremal_of_sameDegreeSeq`,
    `somborIndex_extremal_canonical`, `exists_sombor_extremal_trees`
  - `somborIndex_eq_of_isAltGreedyTree`, `somborIndex_eq_of_isGreedyTree`
- **Concrete intended-domain & Figure 1 witnesses**:
  - `wangWitnessTreeEight_sombor_strict_sandwich`: strict separation
    `SO(internalGreedyTree [4, 3, 2]) < SO(wangWitnessTreeEight) < SO(altGreedyTree [4, 3, 2])`
  - `altWitness_sombor_nonisomorphic`: non-isomorphic alternating greedy trees for
    `[4, 3, 3, 3, 2, 2]` with equal Sombor index
  - `fig1TreeA`, `fig1TreeB`, `isAltGreedyTree_fig1TreeA`, `isAltGreedyTree_fig1TreeB`,
    `isEmpty_iso_fig1TreeA_fig1TreeB`, `fig1Tree_sombor_extremal`: non-isomorphic alternating
    greedy trees for the Figure 1 internal degree sequence `[5, 4, 3, 3, 3, 2, 2, 2]` attaining the
    same maximum Sombor index.

## Verification Scope

Verified with `lake build`, `lake exe runLinter --no-build`, scoped `lake exe module-system`, and
`lake exe axioms --module` on `Papers.arxiv_2211_11920` and its `PaperLib` support modules.
See `## Formalization Notes` for formalization notes.
