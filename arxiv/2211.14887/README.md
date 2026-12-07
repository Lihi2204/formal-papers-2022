# Cats in cubes (`arXiv:2211.14887v1`) — Lean 4 Formalization

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Noga Alon and Noah Kravitz, *Cats in cubes* (`arXiv:2211.14887v1`,
`main.tex`). All declarations live in
`namespace Papers.arxiv_2211_14887` and are proved **under standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external theorem postulates.

A minor factor-of-2 discrepancy in a single intermediate proof step at `main.tex:163` is repaired
and documented with an explicit counterexample in [Formalization Notes](#formalization-notes);
Equation (1) (`main.tex:168`), Lemma 2, Theorem 1, Theorem 3, and every remark in the paper are
proved unconditionally.

## Source & Attribution

- **Title**: *Cats in cubes*
- **Author(s)**: Noga Alon, Noah Kravitz
- **Copyright**: Copyright © 2022 Noga Alon, Noah Kravitz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.14887v1 (`arXiv:2211.14887v1`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Content

Every compiled definition, construction, lemma, proposition, theorem, figure claim, and remark
in `main.tex` is formalized on discrete tori
`(Fin d → ZMod n)` and `(i : Fin d) → ZMod (n i)`:

1. **Constructions, Figure 1, and Enumeration** (`Papers/arxiv_2211_14887/Defs.lean`, `Papers/arxiv_2211_14887/PatchellSpiro.lean`):
   - Three-letter alphabet `Letter` (`C`, `A`, `T`), `{-1, 0, 1}^d \ {0}` integer step vectors
     `stepVectors d`, `ZMod` step vectors `zmodStepVectors n`, word occurrences `countWord` /
     `countCat`, ordered pair counters `countPair` / `countSetPair`, and equivalence with
     `zmodStepVectors` when side lengths are at least `3` (`countCat_eq_zmod`, `countPair_eq_zmod`,
     `countWord_eq_zmod`).
   - Original and modified 2D Patchell--Spiro labelings (`patchellSpiro2D`,
     `modifiedPatchellSpiro2D`), generalized Patchell--Spiro labelings `genPatchellSpiroCAT` and
     predicates `IsGenPatchellSpiroCAT` / `IsGenPatchellSpiroCATAsymm`, and `foldIndex` word
     labelings `IsGenPatchellSpiroWord`.
   - Exact `CAT` counts (`genPatchellSpiroCAT_countCat`, `patchellSpiro2D_countCat`,
     `modifiedPatchellSpiro2D_countCat`, `genPatchellSpiroCATAsymm_countCat`), per-point counts
     matching Figure 1 (`3` per `A` and `6` per `C`/`T` in `figExamples_counts`
     and `figExamples_counts_eight`), injectivity/enumeration showing all `d * 2^(2^(d-1)+1)`
     generalized labelings are distinct (`card_genPatchellSpiroCAT_examples`), and exact `w`-counts
     for distinct-letter words (`genPatchellSpiroWord_countWord`).
2. **Spectral Theory & Fourier Analysis on Discrete Tori** (`Papers/arxiv_2211_14887/Spectral.lean`):
   - Additive characters `torusChar` built from `ZMod.stdAddChar`, orthogonality, Fourier
     inversion `fourier_inversion`, and Parseval's identities `parseval_inner`, `parseval_sq`.
   - King's-graph adjacency matrix `stepMatrix`, identification with `(torusKingGraph n).adjMatrix`
     for `3 ≤ n i` (`stepMatrix_eq_adjMatrix_of_three_le`), iterated Kronecker decomposition
     `stepMatrix_symm_eq_iterKronecker_cycle` via `SimpleGraph.cycleGraph` (`cycleAdjZMod`),
     explicit eigenvalues `torusEig` (`stepMatrix_mulVec_torusChar`) and level-set binomial formula
     (`trinomial_sum_zpow`, `torusEig_symm_eq_prod_pow`).
   - Eigenvalue lower bound `torusEig_ge` (`≥ -1 - 3^(d-1)`), equality characterization
     `torusEig_eq_iff`, and quadratic-form lower bound + single-mode rigidity
     (`quadForm_ge`, `quadForm_eq_iff`).
3. **Lemma 2 & Theorem 1** (`Papers/arxiv_2211_14887/CatsInCubes.lean`):
   - Repaired `main.tex:163` pair expansion `quadForm_letter_eq_pairCounts`, counterexample
     `main_tex_line163_counterexample`, and Equation (1) (`quadForm_letter_eq_quadratic_form`).
   - Lemma 2 (`lem_eigenval_symm`, `lem_eigenval_symm_eq_iff`, `lem_eigenval_asymm`,
     `lem_eigenval_asymm_eq_iff`, `lem_eigenval_zmod`).
   - Theorem 1 (`thm_multi_le`, `thm_multi_eq_iff`, `thm_multi_asymm_le`,
     `thm_multi_asymm_eq_iff`, `thm_multi_zmod`).
4. **General Words & Repeated-Letter Examples** (`Papers/arxiv_2211_14887/Words.lean`):
   - Parity-index predicates (`oddIdxPred`, `evenIdxPred`, `DisjointParityIndices`) and
     consecutive pair injectivity (`oePair`) yielding `countWord_le_asymm` and `countWord_le_symm`.
   - Theorem 3 (`main.tex:206-208`) for distinct-letter words of length `r ≥ 2`: upper bound
     `thm_word_le`, equality characterization `thm_word_eq_iff`, and `zmodStepVectors` form
     `thm_word_zmod`.
   - Concrete examples from Section 3: `LION` (`lion_le`, `lion_eq_iff`), `TIGER` (`tiger_le`,
     `tiger_eq_iff`), `FELINE` (`feline_disjointParityIndices`, `feline_oePair_injective`,
     `feline_le`, `feline_fold_countWord`), and `ELEPHANT` (`elephant_disjointParityIndices`,
     `elephant_not_oePair_injective`).
5. **Remarks** (`Papers/arxiv_2211_14887/Remarks.lean`):
   - Asymmetric torus `zmodStepVectors` form `thm_multi_asymm_zmod` and extremal existence iff
     `∃ i, 4 ∣ n i` (`exists_isGenPatchellSpiroCATAsymm_iff`,
     `exists_thm_multi_asymm_zmod_eq_iff`).
   - Largest eigenvalue `torusEig_le` (`≤ 3^d - 1`) and `cycleAdjZMod` character eigenvalues
     `2 cos (2π k / m)` (`cycleAdjZMod_mulVec_stdAddChar`).
   - Two-dimensional non-toroidal grid gluing bounds (`main.tex:82`):
     `countGridCat_le_countCat_torusExtension`, `countCat_torusExtension_sub_countGridCat_le`
     (`≤ 32 * n`), `countGridCat_le`, and `zmodCat_torusExtension_sub_countGridCat_le`.

## Module Map

| File | Role |
| :--- | :--- |
| [`Papers/arxiv_2211_14887.lean`](Papers/arxiv_2211_14887/) | Root module exporting all submodules |
| [`Papers/arxiv_2211_14887/Defs.lean`](Papers/arxiv_2211_14887/Defs.lean) | Types, step vectors, counters, and Patchell--Spiro constructions |
| [`Papers/arxiv_2211_14887/PatchellSpiro.lean`](Papers/arxiv_2211_14887/PatchellSpiro.lean) | Exact `CAT`/word counts, Figure 1, and example enumeration |
| [`Papers/arxiv_2211_14887/Spectral.lean`](Papers/arxiv_2211_14887/Spectral.lean) | Torus Fourier analysis, `stepMatrix` Kronecker product, eigenvalues, rigidity |
| [`Papers/arxiv_2211_14887/CatsInCubes.lean`](Papers/arxiv_2211_14887/CatsInCubes.lean) | Repaired `main.tex:163`, Lemma 2, Theorem 1 |
| [`Papers/arxiv_2211_14887/Words.lean`](Papers/arxiv_2211_14887/Words.lean) | Theorem 3 for general words and `LION`/`TIGER`/`FELINE`/`ELEPHANT` |
| [`Papers/arxiv_2211_14887/Remarks.lean`](Papers/arxiv_2211_14887/Remarks.lean) | Asymmetric existence, cycle eigenvalues, and 2D grid gluing bounds |
| [Formalization Notes](#formalization-notes) | Minor `main.tex:163` quadratic-form factor-of-2 note & counterexample |

## Verification

Verified on the final commit under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) via:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2211_14887
lake exe axioms --module Papers.arxiv_2211_14887
```

## Formalization Notes

Formalization of Noga Alon and Noah Kravitz, *Cats in cubes* (`arXiv:2211.14887v1`,
`main.tex`), proved under standard Lean axioms.

### 1. Quadratic-Form Display (`main.tex:163`)

- **Compiled source location**: `main.tex:163`, Proof of Lemma 2.
- **Discrepancy**: In the expansion of $f^T M f$ (where $f(x) = 1$ when $L(x) = \mathsf{A}$ and
  $f(x) = -1$ when $L(x) \in \{\mathsf{C}, \mathsf{T}\}$), line 163 writes:
  $$f^T M f = 2\bigl(\#(\mathsf{AA}) + \#(\mathsf{CC}) + \#(\mathsf{TT}) + \#(\mathsf{CT}) - \#(\mathsf{AC}) - \#(\mathsf{AT})\bigr).$$
  Because `#(XY)` is defined (`main.tex:153`) as the number of *ordered* pairs $(x, x + y)$
  ($y \in \{-1, 0, 1\}^d \setminus \{0\}$) with labels $\mathsf{X}, \mathsf{Y}$ in that order:
  - Each distinct-letter unordered pair contributes two ordered pairs (`#(CT) = #(TC)`,
    `#(AC) = #(CA)`, `#(AT) = #(TA)`), giving coefficient $2$ on $\#(\mathsf{CT})$,
    $-\#(\mathsf{AC})$, and $-\#(\mathsf{AT})$.
  - Each ordered monochromatic pair $(x, x + y)$ with $L(x) = L(x + y)$ is already counted once
    in $\#(\mathsf{AA})$, $\#(\mathsf{CC})$, or $\#(\mathsf{TT})$, so it contributes $+1$ rather
    than $+2$ to $f^T M f = \sum_{x, y} f(x) f(x + y)$.
- **Formal counterexample**: [`Papers.arxiv_2211_14887.main_tex_line163_counterexample`](Papers/arxiv_2211_14887/CatsInCubes.lean)
  proves under standard Lean axioms that for $d = 1$, $n = 3$, and the all-$\mathsf{A}$ labeling
  $L \equiv \mathsf{A}$ on $\mathbb{Z}/3\mathbb{Z}$, one has $f^T M f = 6$ whereas the literal
  right-hand side of line 163 evaluates to $12$, so $6 \neq 12$.
- **Exact repair & downstream impact**:
  [`Papers.arxiv_2211_14887.quadForm_letter_eq_pairCounts`](Papers/arxiv_2211_14887/CatsInCubes.lean) proves the exact
  identity
  $$f^T M f = (\#(\mathsf{AA}) + \#(\mathsf{CC}) + \#(\mathsf{TT})) + 2\bigl(\#(\mathsf{CT}) - \#(\mathsf{AC}) - \#(\mathsf{AT})\bigr).$$
  The immediately following identity at `main.tex:164`,
  $$f^T M f = (3^d - 1)n^d - 4\bigl(\#(\mathsf{AC}) + \#(\mathsf{AT})\bigr),$$
  is unaffected and exact (formalized in
  [`Papers.arxiv_2211_14887.quadForm_letter_eq_quadratic_form`](Papers/arxiv_2211_14887/CatsInCubes.lean) for
  Equation (1) at `main.tex:168`), as are Lemma 2, Theorem 1, and all results in Section 3.
