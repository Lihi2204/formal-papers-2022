# Algebraic Andô Dilation (`arXiv:2210.11310`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of K. Mahesh Krishna, *Algebraic Andô Dilation* (`ANDO.tex`).

## Source & Attribution

- **Title**: Algebraic Andô Dilation
- **Author**: K. Mahesh Krishna
- **Journal Reference**: *Filomat*, Vol. 37, No. 22 (2023), 7401–7405 (DOI: `10.2298/FIL2322401M`)
- **Source Identifier & URL**: `arXiv:2210.11310v1` (preprint dated `2022-10-06`; [https://arxiv.org/abs/2210.11310](https://arxiv.org/abs/2210.11310))
- **Copyright Notice**: Copyright © 2022 K. Mahesh Krishna (retained under the Creative Commons Attribution 4.0 International License)
- **Source License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Per Section 5 of CC BY 4.0, the source work and this adaptation are provided as-is without warranties of any kind.
- **Adaptation Notice**: The Lean 4 formalization modules (`Papers/arxiv_2210_11310.lean`, `Papers/arxiv_2210_11310/*.lean`), and `README.md` are an AI-generated Lean 4 formalization adapted from the source preprint (with the Lean formalization released under Apache-2.0).
- **Non-Endorsement Notice**: No endorsement of this formalization or its authors by K. Mahesh Krishna is implied.

## Scope

- **Complete Coverage of Theorems and Resolved Questions**: All three theorems in `ANDO.tex` (`Theorem 1.1`, `Theorem 2.1`, `Theorem 2.2`) and the algebraic/bijective dilation open questions (`Question 1.2` and `Question 2.3 (iv)`–`(v)`) are formalized and proved in Lean. The remaining open-problem items in `Question 2.3 (i)`–`(iii)` (asking about explicit matrix representations, Halmos dilations, and Egerváry $N$-dilations), `Remark 2.4` (noting open problems on $p$-adic magic contractions and indefinite inner product modules over $*$-rings of characteristic $2$), and `Section 3` (historical timeline) are open-problem discussion and historical survey prose rather than theorems.
- **Complex Hilbert-Space Scope (`HilbertAndo.lean`)**: Theorem 1.1 is formalized for commuting contractions on arbitrary **complex** Hilbert spaces (`[InnerProductSpace ℂ H] [CompleteSpace H]`), connecting the adjoint compression formula `(I†) ∘L (U^n ∘L V^m) ∘L I = T^n ∘L S^m` with the orthogonal projection `(LinearMap.range I.toLinearMap).starProjection` onto the embedded subspace.
- **Algebraic Generalizations (`AlgebraicBhat.lean`, `AlgebraicAndo.lean`)**:
  - Theorem 2.1 is generalized from vector spaces over a field to left modules over an arbitrary ring `[Ring R]`.
  - Theorem 2.2 is generalized from vector spaces over a field to vector spaces over an arbitrary division ring `[DivisionRing K]`, formalizing both the finite-dimensional (`Module.Finite K V`) and infinite-dimensional (`ℵ₀ ≤ Module.rank K V`) complementation cases of Krishna's proof.
- **Affirmative Resolution of Open Questions (`BijectiveAndMultivariable.lean`)**: Question 1.2 and Question 2.3 `(iv)`–`(v)` are formalized over arbitrary rings `[Ring R]` and proved affirmatively via bilateral coordinate shifts conjugated by a non-negative history shear on `⨁ _ : (Fin d → ℤ), V`, producing commuting **bijective** dilations satisfying both ordered power products (`compPowTuple`) and arbitrary finite words (`List (Fin d)`).

## Module Architecture

All declarations live in `namespace Papers.arxiv_2210_11310`.

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2210_11310.lean` | Umbrella re-export of the formalization |
| `Papers/arxiv_2210_11310/Defs.lean` | Algebraic dilation predicates (`IsAlgebraicDilation`, `IsAlgebraicAndoDilation`, `IsAlgebraicBijectiveAndoDilation`, `IsAlgebraicTupleDilation`, `IsAlgebraicBijectiveTupleDilation`) and `compPowTuple` word/power API |
| `Papers/arxiv_2210_11310/HilbertAndo.lean` | Complex Hilbert-space Andô unitary dilation theorem (`hilbert_ando_dilation`) and `EuclideanSpace ℂ (Fin 2)` non-scalar witness |
| `Papers/arxiv_2210_11310/AlgebraicBhat.lean` | Bhat–De–Rakshit / algebraic Sz.-Nagy shift `bhatShift`, injectivity, dilation theorem over `[Ring R]`, and `Fin 2 → ℚ` witness |
| `Papers/arxiv_2210_11310/AlgebraicAndo.lean` | Krishna's four-fold block extension (`andoShift`, `andoQuadMap`, `andoSubspaceEquiv`, `exists_linearEquiv_extend_of_disjoint`, `andoFourEquiv`, `natQuadBlockEquiv`, `andoBlockPerm`, `andoU`, `andoV`), algebraic Andô theorem over `[DivisionRing K]`, and finite/infinite-dimensional witnesses |
| `Papers/arxiv_2210_11310/BijectiveAndMultivariable.lean` | Formal statements and constructive affirmative proofs of Question 1.2 and Question 2.3 `(iv)`–`(v)` (`bilateralShift`, `tupleHistoryMap`, `tupleShearEquiv`, `bijectiveTupleOp`), plus `d = 3` non-scalar witness on `Fin 2 → ℚ` |

## Source Correspondence

| Source Location (`ANDO.tex`) | Lean Declaration(s) (`Papers.arxiv_2210_11310.*`) | Notes |
|:--- |:--- |:--- |
| Section 1, Theorem 1.1 | `hilbert_ando_dilation`, `hilbert_ando_dilation_witness_fin2` | Formalized over complex Hilbert spaces (`ℂ`) |
| Section 1, Question 1.2 | `KrishnaJohnsonBijectiveAndoQuestion`, `krishnaJohnson_bijective_ando_dilation` | Formalized and proved affirmatively over `[Ring R]` |
| Section 2, Theorem 2.1 | `bhatShift`, `bhatShift_injective`, `isAlgebraicDilation_bhatShift`, `algebraic_szNagy_dilation`, `algebraic_szNagy_dilation_witness_fin2_rat` | Formalized and generalized to `[Ring R]` |
| Section 2, Theorem 2.2 | `andoU`, `andoV`, `andoU_comp_andoV`, `isAlgebraicAndoDilation_andoU_andoV`, `algebraic_ando_dilation`, `algebraic_ando_dilation_witness_fin2_rat`, `algebraic_ando_dilation_witness_inf_rat` | Formalized and generalized to `[DivisionRing K]` |
| Section 2, Question 2.3 `(iv)`–`(v)` | `MultivariableAlgebraicAndoQuestion`, `MultivariableBijectiveAndoQuestion`, `multivariable_algebraic_ando_dilation`, `multivariable_bijective_ando_dilation`, `multivariable_bijective_witness_fin2_rat` | Formalized and proved affirmatively over `[Ring R]` |

Note: Section 2 (`Question 2.3 (i)`–`(iii)`, `Remark 2.4`) and Section 3 (`Conclusions`) contain only open-problem discussion on external matrix/Halmos/Egerváry/$p$-adic/indefinite notions and historical timeline remarks rather than theorems.
