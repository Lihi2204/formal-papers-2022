# Lean 4 Formalization of `arXiv:2206.15451v3`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Nohra Hage, *"A super Robinson-Schensted-Knuth correspondence with symmetry and the super Littlewood-Richardson rule"* (`arXiv:2206.15451v3`).

## Source & Attribution

- **Title**: *A super Robinson-Schensted-Knuth correspondence with symmetry and the super Littlewood-Richardson rule*
- **Author(s)**: Nohra Hage
- **Copyright**: Copyright © 2022 Nohra Hage (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.15451 (`arXiv:2206.15451v3`); DOI: https://doi.org/10.1007/s10801-026-01524-9
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized scope**: Every formalizable definition, algorithm, lemma, proposition, theorem, corollary, matrix-ball diagram, and worked example in Sections 2--4 of `SuperRSK.tex` (`arXiv:2206.15451v3`) is proved in `Papers/arxiv_2206_15451/` inside `namespace Papers.arxiv_2206_15451`, building on the reusable super Young tableau and super plactic carriers in `PaperLib/Combinatorics/Young/SuperPlactic/`.
- **Section coverage & statement notes (`arXiv:2206.15451v3`)**: Sections 2--4 (including Section 4.2.1 `SS:Yamanouchi` / `Ex:SuperLRExample`, and noting Section 4.2.2 `SS:MatrixVersion` is a short prose summary of `[Hage26]`) are covered, and all source discrepancies (`L:SuperplacticLargestSmallest`, `T:SuperLittlewoodRichardsonRule` / `C:SuperLittlewoodRichardsonRule`, `Ex:RSKExample2` monomial exponent, and `SS:Yamanouchi` / `Ex:SuperLRExample` reading-word orientation and finite-alphabet outer nonemptiness) are documented, repaired, and accompanied by compiling witnesses in [Formalization Notes](#formalization-notes).

## Module Overview

### Reusable Combinatorial Foundations (`PaperLib/Combinatorics/Young/SuperPlactic/`)
- [`Alphabet.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Young/SuperPlactic/Alphabet.lean): signed alphabets `(α, ε : α → ZMod 2)`, `superRowRel`, `superColRel`, `hookParity`, and super-row/column predicates.
- [`Tableau.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Young/SuperPlactic/Tableau.lean): `SuperTableau ε μ` over `YoungDiagram`, `toRows`/`colReading`, `transposeEquiv`, and bridges to `SuperYoungTableau` (`equivSuperYoungTableau`), `SemistandardYoungTableau`, and `StandardYoungTableau`.
- [`SkewTableau.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Young/SuperPlactic/SkewTableau.lean): `SuperSkewTableau ε inner outer`, `colReading`, `content`, skew concatenation (`concat`), and bridge to `TauCeti.SkewSemistandardYoungTableau`.
- [`Insertion.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Young/SuperPlactic/Insertion.lean): computable `superRowBump`, `superRowInsert`, `superRowInsertIndex`, `superRevRowInsert`, and the super Row-Bumping Lemma.
- [`Correspondence.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Young/SuperPlactic/Correspondence.lean): `superRS`, `superRSEquiv`, `robinsonSchensted_stdWord`, and canonical `SuperTableau.ofWord` / `SuperTableau.rowInsertIndex` / `colReading` correspondence.

### Paper Formalization (`Papers/arxiv_2206_15451/`)
- [`PlacticMonoid.lean`](Papers/arxiv_2206_15451/PlacticMonoid.lean): Sections 2.2--2.3 super-RS insertion/recording algorithms, row-bumping lemma, `SuperKnuthStep`, `SuperPlacticMonoid`, cross-section property, tableau monoid isomorphism, and largest/smallest letter removal invariance.
- [`JeuDeTaquin.lean`](Papers/arxiv_2206_15451/JeuDeTaquin.lean): Sections 2.1 & 2.4 inner/outer corners, forward and reverse super jeu de taquin slides, confluence (`rectify`), super-plactic invariance, and skew tableau multiplication.
- [`SuperRSK.lean`](Papers/arxiv_2206_15451/SuperRSK.lean): Section 3.1 forward/reverse super-RSK algorithms, bijection `superRSKEquiv`, Berele--Remmel specialization, and reduction to `TauCeti.robinsonSchenstedKnuth` in the purely even case.
- [`MatrixBall.lean`](Papers/arxiv_2206_15451/MatrixBall.lean): Section 3.2 signed ball arrays, 3-step super matrix-ball construction, equivalence with super-RSK, and transpose symmetry theorem (`symmetryRSK`).
- [`LeftInsertion.lean`](Papers/arxiv_2206_15451/LeftInsertion.lean): Sections 3.3--3.4.2 compatibility of super-RSK with jeu de taquin, column/left insertion (`leftInsert`), commutation property, and opposite-word plactic invariance.
- [`DualRSK.lean`](Papers/arxiv_2206_15451/DualRSK.lean): Section 3.4 Schützenberger super evacuation (`oppositeTableau`), dual super-RSK algorithm (`dualRSKAlgo`), equivalence `rskAlgoDual_eq`, and full trace verifications.
- [`LittlewoodRichardson.lean`](Papers/arxiv_2206_15451/LittlewoodRichardson.lean): Sections 4.1--4.2 LR fibers (`lrFiberEquiv`), `superLRCoeff`, `lrCoeff_independent`, super Schur elements in $R_\Sigma$ and $\mathbb{Z}[X]$, and the super Littlewood--Richardson rule (`superLittlewoodRichardsonRule`).
- [`SuperLRTableaux.lean`](Papers/arxiv_2206_15451/SuperLRTableaux.lean): Section 4.2.1 (`SS:Yamanouchi`) classical Yamanouchi words (`IsYamanouchiWord`, `isYamanouchiWordOk`), `ClassicalLRTableau`, column-reading vs. reading-word equivalence (`isLatticeWord_readingWord_iff_skewColReading_reverse`), order-embedding transfer, and unconditional alphabet stabilization (`stableSuperLRCoeff`, `superSkewSchurPlactic_eq_stable`).
- [`ExamplesAndErrata.lean`](Papers/arxiv_2206_15451/ExamplesAndErrata.lean): Section 2.2 17-step trace, Section 4.2 monomial verifications (`ex1_monomials`, `ex2_monomials`, `ex2_T_monomial_ne_paper`), full `Ex:SuperLRExample` classification of `LR((2,1), (3,1,1))` and 10-term expansion of $S_{(3,1,1)} S_{(2,1)}$, and compiling witnesses for `## Formalization Notes`.
- [`Papers/arxiv_2206_15451.lean`](Papers/arxiv_2206_15451/): top-level export module importing all 9 leaf modules.

## Verification

Verified on frozen `HEAD` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using scoped `lake build`, `runLinter --no-build`, `module-system`, and static hygiene checks.

## Formalization Notes

Source inspected: `SuperRSK.tex` (`arXiv:2206.15451v3`, DOI: `10.1007/s10801-026-01524-9`). All notes listed below occur in compiled TeX before `\end{document}` and are accompanied by compiling Lean 4 witnesses and repaired theorems under standard Lean axioms.

### 1. Removing the $i$ Largest and $j$ Smallest Letters (`L:SuperplacticLargestSmallest`, `SuperRSK.tex:1240-1252`)

- **Source statement**: Lemma `L:SuperplacticLargestSmallest` states that removing "the $i$ largest and the $j$ smallest letters" from super plactic equivalent words $w$ and $v$ preserves super plactic equivalence.
- **Discrepancy**: The proof (`SuperRSK.tex:1246-1252`) treats the phrase as removing every occurrence of each of the $i$ largest (resp. $j$ smallest) distinct letters in the alphabet/word. If instead only a *single* occurrence (first or last) of the largest letter is deleted (`List.erase`), super plactic equivalence is not preserved.
- **Compiling witness (`ExamplesAndErrata.lean`: `errata_largestSmallest_single_occ`)**:
  - Over $(\{0 < 1\}, \varepsilon \equiv 0)$ (`hookParity 2 0`), `[1, 0, 1] ~ [1, 1, 0]` (`SuperKnuthStep.swap_yxz`), yet deleting one `1` yields `[0, 1]` and `[1, 0]`, whose insertion tableaux `[[0, 1]]` and `[[0], [1]]` differ.
  - Over $(\{0 < 1\}, \varepsilon(0) = 0, \varepsilon(1) = 1)$ (`hookParity 1 1`), `[0, 1, 1] ~ [1, 0, 1]`, yet deleting the last occurrence of `1` yields `[0, 1]` and `[1, 0]`, which are likewise inequivalent.
- **Formalized repair**: `largestSmallest_invariance` (`PlacticMonoid.lean`) iterates `eraseMaxStep` and `eraseMinStep`, removing *all* occurrences of the extremal letter at each step.

### 2. Skew Littlewood--Richardson Rule and Outer Shape Nonemptiness (`T:SuperLittlewoodRichardsonRule`, `C:SuperLittlewoodRichardsonRule`, `SuperRSK.tex:4046-4059, 4094-4097`)

- **Source statement**: Theorem `T:SuperLittlewoodRichardsonRule` asserts $S_{\nu/\lambda} = \sum_\mu c_{\lambda,\mu}^\nu S_\mu$ in $R_\Sigma$ for all partitions $\lambda, \mu, \nu$ with $\lambda \subseteq \nu$, and Corollary `C:SuperLittlewoodRichardsonRule` states that $c_{\lambda,\mu}^\nu$ equals both $\#\mathbf{Yt}(\Sigma,\lambda,\mu,\dashv t)$ and $\#\mathbf{St}(\Sigma,\nu/\lambda,\dashv T)$.
- **Discrepancy**: In `LittlewoodRichardson.lean` (`lrFiberEquiv`), the bijection $\mathbf{Yt}(\Sigma,\lambda,\mu,\dashv t) \simeq \mathbf{St}(\Sigma,\nu/\lambda,\dashv T)$ requires choosing an outer tableau $t \in \mathbf{Yt}(\Sigma,\nu)$. When $\Sigma$ is finite, $\mathbf{Yt}(\Sigma,\nu)$ can be empty (when $\nu$ violates the $(m \mid n)$-hook condition); in that regime $c_{\lambda,\mu}^\nu$ vanishes even when skew tableaux of shape $\nu/\lambda$ exist and rectify to valid tableaux over $\Sigma$.
- **Compiling witness (`LittlewoodRichardson.lean`: `errata_non_hook_outer_lr_mismatch`)**: Over $\Sigma = \Sigma^{1|0}$ (`Fin 1`, `hookParity 1 0`), take $\lambda = (1, 1)$, $\nu = (2, 1)$, and $\mu = (1)$. Then $\lambda \le \nu$, `SuperTableau (hookParity 1 0) ν` is empty (so `superLRCoeff (hookParity 1 0) λ κ ν = 0` for every $\kappa$), yet `superSkewSchurPlactic (hookParity 1 0) λ ν = superSchurPlactic (hookParity 1 0) μ ≠ 0`, `superSkewSchurPoly (hookParity 1 0) λ ν = X 0`, and `#(lrSkewFiber (hookParity 1 0) λ ν (exLRBox1Tab ... 0)) = 1`.
- **Formalized repair**:
  - `superSkewSchurPlactic_eq`, `superSkewSchurPoly_eq`, `card_lrSkewFiber`, and `superLittlewoodRichardsonRule` (`LittlewoodRichardson.lean`) state the explicit hypothesis `Nonempty (SuperTableau ε ν)`.
  - `stableSuperLRCoeff`, `card_lrSkewFiber_eq`, and `superSkewSchurPlactic_eq_stable` (`SuperLRTableaux.lean`) recover the unconditional skew Littlewood--Richardson expansion over any finite signed alphabet by stabilizing $\Sigma$ with additional odd letters.

### 3. Monomial $x^{\mathbf{T}(w)}$ for `Ex:RSKExample2` (`SuperRSK.tex:4036-4040`)

- **Source statement**: `SuperRSK.tex:4037` prints $x^{\mathbf{T}(w)} = x_1^2 x_2^2 x_3^2 x_4$ for the tableau $\mathbf{T}(w)$ of `Ex:RSKExample2` (`SuperRSK.tex:2302-2309`).
- **Discrepancy**: In `Ex:RSKExample2`, $\mathbf{T}(w) = [[1,1,2],[2,3],[2,4],[3]]$ contains three occurrences of $2$ (matching the second row $3, 2, 1, 2, 4, 3, 1, 2$ of $w$), so its content monomial is $x_1^2 x_2^3 x_3^2 x_4$ rather than $x_1^2 x_2^2 x_3^2 x_4$.
- **Compiling witness (`ExamplesAndErrata.lean`: `ex2_monomials`, `ex2_T_monomial_ne_paper`)**: Verifies the exact monomials $x_1^2 x_2^3 x_3^2 x_4$ and $x_1^2 x_2^2 x_3^2 x_4^2$ for $\mathbf{T}(w)$ and $\mathbf{Q}(w)$ and proves the printed $x_2^2$ exponent differs in $\mathbb{Z}[X]$.

### 4. Reading-Word Orientation and Outer Shape Nonemptiness in `SS:Yamanouchi` and `Ex:SuperLRExample` (`SuperRSK.tex:4099-4214`)

- **Source statement**: Section 4.2.1 (`SS:Yamanouchi`, `SuperRSK.tex:4101-4112`) defines a word to be Yamanouchi left-to-right (`#(i') ≥ #((i+1)')` on prefixes), defines a skew tableau $S$ to be a Littlewood--Richardson tableau if its reading word $\mathbf{R}(S)$ (`SuperRSK.tex:743`, column-wise bottom-to-top, left-to-right) is Yamanouchi, and recalls from `[Hage25]` that $\mathbf{LR}(\mu,\lambda) \times \mathbf{Yt}(\Sigma,\nu) \simeq \mathbf{Yt}(\Sigma,\lambda) \times \mathbf{Yt}(\Sigma,\mu)$ and $c_{\lambda,\mu}^\nu = \#\mathbf{LR}(\nu/\lambda,\mu)$ for $\lambda \subseteq \nu$.
- **Discrepancies**:
  1. **Reading-word reversal**: Of the 11 skew tableaux listed in `Ex:SuperLRExample` (`SuperRSK.tex:4119-4206`), 8 have column reading $\mathbf{R}(S) = 211$, which is not left-to-right Yamanouchi; instead they are Yamanouchi under the reversed column reading $\mathbf{R}(S)^{\mathrm{rev}}$ (equivalently the top-to-bottom, right-to-left row reading `TauCeti.SkewSemistandardYoungTableau.readingWord`).
  2. **Finite-alphabet outer nonemptiness**: Over a finite signed alphabet $\Sigma$, the recalled `[Hage25]` formula $c_{\lambda,\mu}^\nu = \#\mathbf{LR}(\nu/\lambda,\mu)$ still requires `Nonempty (SuperTableau ε ν)` (or alphabet stabilization), and the bijection $\bigsqcup_\nu \mathbf{LR}(\nu/\lambda,\mu) \times \mathbf{Yt}(\Sigma,\nu) \simeq \mathbf{Yt}(\Sigma,\lambda) \times \mathbf{Yt}(\Sigma,\mu)$ sums over $\nu$.
- **Compiling witnesses & formalization**:
  - `exLR_colReading_vs_reverse` (`ExamplesAndErrata.lean`) shows the first tableau of `Ex:SuperLRExample` has `colReading = [1, 0, 0]` (`¬ [1, 0, 0].IsLatticeWord`) while `[1, 0, 0].reverse.IsLatticeWord` and `readingWord.IsLatticeWord` hold; `exLR_lrTableau_card`, `exLR_nonempty_outer`, `exLR_superLRCoeff_eq`, and `exLR_expansion` verify all 11 tableaux and the exact 10-term expansion of $S_{(3,1,1)} S_{(2,1)}$.
  - `isLatticeWord_readingWord_iff_skewColReading_reverse` (`SuperLRTableaux.lean`) proves `S.readingWord.IsLatticeWord ↔ (skewColReading S).reverse.IsLatticeWord` for all skew semistandard Young tableaux, and `yamanouchi_nonempty_outer_necessary` witnesses `Nat.card (TauCeti.LRTableau [1] [1, 1] [1]) = 1` vs. `superLRCoeff (hookParity 1 0) [1] [1] [1, 1] = 0` (`stableSuperLRCoeff = 1`).
