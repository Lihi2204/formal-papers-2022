# A Classification of Two-Dimensional Endo-Commutative Algebras over $\mathbb{F}_2$ (`arXiv:2211.04015` v1)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

1. **Proposition 8(iii) and Section 1 (`arXiv:2211.04015` v1, `main.tex` lines 117–118, 876, and 1027): endo-commutativity of $S'_{10}$ and associative straight algebras.**
   - **Compiled claim**: In Section 8(III) (line 876) and Section 9, Proposition 8(iii) (line 1027), the paper sets $S'_{10} = S(0, 1, 1, 0, 1, 0)$ and states:
     > "(iii) $A$ is associative iff it is isomorphic to either one of $ECS^2_7, ECS^2_8, ECS^2_{10}$ and $S'_{10}$. The algebra $S'_{10}$ is not endo-commutative."
     Correspondingly, Section 1 (Introduction, lines 117–118) states:
     > "whereas unitality implies endo-commutativity, if a two-dimensional straight algebra over $\mathbb F_2$ is commutative or associative, then it is not necessarily endo-commutative."
   - **Mathematical correction**: By definition in Section 7 (line 735) and Section 8(III) (line 876), $S'_{10} = S(0, 1, 1, 0, 1, 0)$ is identical to $S_{11} = ECS^2_{11} = S(0, 1, 1, 0, 1, 0)$ (the unital commutative associative straight algebra with $e^2 = f$, $ef = fe = e$, $f^2 = f$, isomorphic to $\mathbb{F}_2[t]/(t^2)$ via $f \mapsto 1$, $e \mapsto 1 + t$; by contrast, $\mathbb{F}_2 \times \mathbb{F}_2$ is the curled algebra $ECC^2_6 = C_{12}$), which is already one of the thirteen endo-commutative straight algebras in Proposition 6 and Theorem 2. Therefore $S'_{10}$ **is** endo-commutative, and every associative two-dimensional straight algebra over $\mathbb{F}_2$ is both commutative and endo-commutative (whereas commutative straight two-dimensional $\mathbb{F}_2$-algebras indeed need not be endo-commutative, as witnessed by $S'_1, \dots, S'_9$).
   - **Formalization**:
     - Genuine counterexample: `Papers.arxiv_2211_04015.S'10_eq_S11` and `Papers.arxiv_2211_04015.isEndoCommutative_S'10` in `Papers/arxiv_2211_04015/StraightAlgebras.lean`.
     - Corrected theorem: `Papers.arxiv_2211_04015.straight_special_classification_corrected` in `Papers/arxiv_2211_04015/StraightAlgebras.lean` and `Papers.arxiv_2211_04015.straight_associative_imp_commutative_and_endoCommutative` in `Papers/arxiv_2211_04015/Classification.lean`.

## Source & Attribution

- **Title**: *A Classification of Two-dimensional Endo-commutative Algebras over F_2*
- **Author(s)**: Sin-Ei Takahasi, Kiyoshi Shirayanagi, Makoto Tsukada
- **Copyright**: Copyright © 2022 Sin-Ei Takahasi, Kiyoshi Shirayanagi, Makoto Tsukada (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.04015 (`arXiv:2211.04015v1` v1); arXiv math.RA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

A nonassociative algebra $A$ over a field $F$ is **endo-commutative** if its squaring map $x \mapsto x^2$ preserves multiplication, i.e., $x^2 y^2 = (xy)^2$ for all $x, y \in A$. Takahasi, Shirayanagi, and Tsukada (`arXiv:2211.04015` v1) classify all two-dimensional endo-commutative algebras over $\mathbb{F}_2$ up to algebra isomorphism into **21 pairwise non-isomorphic classes**:

- **8 curled classes** (`ECC^2_0, ..., ECC^2_7`), where $x^2 \in \mathbb{F}_2 x$ for every $x \in A$, and
- **13 straight classes** (`ECS^2_1, ..., ECS^2_{13}`), where there exists $x \in A$ with $x^2 \notin \mathbb{F}_2 x$.

All definitions, intermediate lemmas, propositions, corollaries, and classification theorems are proved unconditionally in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Module Map

- **`Papers.arxiv_2211_04015.Basic`**: Self-contained foundations for nonassociative algebras, nonunital algebra equivalences (`NonUnitalAlgEquiv`), algebraic predicates (`IsEndoCommutative`, `IsZeropotent`, `IsUnitalMul`, `IsCommutativeMul`, `IsAssociativeMul`, `IsCurled`, `IsStraight`), derived square submodule and product rank, isomorphism invariance (`*_congr`), and `OfBilin` bilinear-form algebras.
- **`Papers.arxiv_2211_04015.StructureMatrix`**: `4 × 2` square-first structure matrices over `ZMod 2`, the group homomorphism `tensorLiftHom : GL_2(F_2) →* GL_4(F_2)` (Lemma 1), the algebra isomorphism criterion (Proposition 1), matrix rank invariance (Corollary 1), and linear independence of the nine bivariate-pair monomials and eight trivariate monomials yielding the polynomial endo-commutativity criterion (Lemmas 2 & 7, Proposition 2).
- **`Papers.arxiv_2211_04015.CurledAlgebras`**: Curled normal form `C(a, b, c, d, ε, δ)`, polynomial criteria for curledness and endo-commutativity (Lemmas 3–4, Proposition 3), characterizations of unital, commutative, and associative curled algebras (Lemmas 5–6, Lemma 8, Proposition 4, Corollary 2), equivalence reductions among the 20 endo-commutative curled matrices and pairwise non-isomorphism of `ECC^2_0, ..., ECC^2_7` (Lemmas 9–13, Theorem 1, Proposition 5).
- **`Papers.arxiv_2211_04015.StraightAlgebras`**: Straight normal form `S(p, q, a, b, c, d)`, polynomial criterion for endo-commutativity yielding `S_1, ..., S_{13}` (Lemma 14, Proposition 6), characterizations of unital, commutative, and associative straight algebras (Lemmas 15–17, Proposition 7), rank-1 and rank-2 pairwise non-isomorphism proofs yielding `ECS^2_1, ..., ECS^2_{13}` (Lemmas 18–19, Theorem 2), and the corrected Proposition 8.
- **`Papers.arxiv_2211_04015.Classification`**: Explicit basis multiplication tables for Theorems 1 and 2, the unified 21-class classification (`ec2Rep`, `classification_twoDim_endoCommutative`), classification of the 8 purely endo-commutative classes (`purely_endoCommutative_twoDim_classification`), and the Section 1 comparison of unitality, commutativity, and associativity vs. endo-commutativity.
- **`Papers.arxiv_2211_04015`**: Entry-point module re-exporting the entire formalization.

## Result Correspondence (`arXiv:2211.04015` v1)

| Source Result | Lean Declaration(s) |
| --- | --- |
| Lemma 1 (Section 2) | `tensorLiftHom` |
| Proposition 1 (Section 2) | `algEquiv_algOfMat_iff_exists_gl2`, `algEquiv_iff_exists_gl2` |
| Corollary 1 (Section 2) | `matrix_rank_eq_of_algEquiv`, `matrix_rank_eq_productRank` |
| Lemma 2 (Section 3) | `linearIndependent_polyX`, `linearIndependent_evalPolyX` |
| Proposition 2 (Section 3) | `IsEndoCommutativeMat`, `isEndoCommutative_algOfMat_iff` |
| Lemma 3 (Section 4) | `isCurled_curledAlg_iff` |
| Lemma 4 (Section 4) | `isEndoCommutative_and_isCurled_curledAlg_iff` |
| Proposition 3 (Section 4) | `mem_eccAll_isEndoCommutative_and_isCurled`, `exists_mem_eccAll_algEquiv` |
| Lemma 5 (Section 5) | `isUnitalMul_curledAlg_iff` |
| Lemma 6 (Section 5) | `isCommutativeMul_curledAlg_iff` |
| Lemma 7 (Section 5) | `linearIndependent_polyZ`, `linearIndependent_evalPolyZ` |
| Lemma 8 (Section 5) | `isAssociativeMul_curledAlg_iff` |
| Proposition 4 (Section 5) | `isUnitalMul_curled_iff_iso`, `isCommutativeMul_curled_iff_iso`, `isAssociativeMul_curled_iff_iso` |
| Corollary 2 (Section 5) | `isEndoCommutative_of_curled_of_special` |
| Lemmas 9–13 (Section 6) | `algEquiv_C1_C1'`..`algEquiv_C15_C7`, `not_algEquiv_C0_C1`..`not_algEquiv_ecc2Rep` |
| Theorem 1 (Section 6) | `classification_twoDim_endoCommutative_curled`, `ecc2_basis_mul_tables` |
| Proposition 5 (Section 6) | `curled_special_classification` |
| Lemma 14 (Section 7) | `isEndoCommutative_straightAlg_iff` |
| Proposition 6 (Section 7) | `isEndoCommutative_straightAlg_iff_mem` |
| Lemma 15 (Section 8) | `isUnitalMul_straightAlg_iff` |
| Lemma 16 (Section 8) | `isCommutativeMul_straightAlg_iff` |
| Lemma 17 (Section 8) | `isAssociativeMul_straightAlg_iff` |
| Proposition 7 (Section 8) | `straight_special_iso_characterization` |
| Lemmas 18–19 (Section 9) | `ecs1_rank_one`, `ecs2_rank_two`, `not_algEquiv_ecs2Rep` |
| Theorem 2 (Section 9) | `classification_twoDim_endoCommutative_straight`, `ecs2_basis_mul_tables` |
| Proposition 8 (Section 9) | `straight_special_classification_corrected` (see `## Formalization Notes`) |
| Section 1 Summary (Introduction) | `classification_twoDim_endoCommutative`, `purely_endoCommutative_twoDim_classification`, `curled_special_imp_endoCommutative`, `straight_unital_imp_endoCommutative`, `isCommutativeMul_and_not_isEndoCommutative_S'1`, `straight_associative_imp_commutative_and_endoCommutative` |

## Scope & Verification

All theorems are proved for arbitrary two-dimensional nonassociative algebras `A` over `ZMod 2` (`Module.finrank (ZMod 2) A = 2`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). One minor oversight in Proposition 8(iii) and Section 1 of `arXiv:2211.04015` v1 regarding the algebra $S'_{10} = S_{11}$ is documented with a verified counterexample and repair in `## Formalization Notes`.
