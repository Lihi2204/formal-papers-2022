# Quadratic Decomposition of Bivariate Orthogonal Polynomials (`arXiv:2202.09575v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

- **Title**: *Quadratic decomposition of bivariate orthogonal polynomials*
- **Authors**: Amílcar Branquinho, Ana Foulquié Moreno, Teresa E. Pérez
- **Preprint**: [`arXiv:2202.09575v1`](https://arxiv.org/abs/2202.09575) (`math.CA`, submitted 2022-02-19; source file `Quad_22_02_04.tex`)

All definitions, lemmas, propositions, theorems, corollaries, and proofs in the compiled paper are formalized in Lean 4 with zero `sorry`s and proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

### Reusable Bivariate Orthogonal Polynomial Library (`PaperLib/Analysis/OrthogonalPolynomials/Bivariate/`)

- `PaperLib/Analysis/OrthogonalPolynomials/Bivariate/Basic.lean`: graded monomial column vectors $\mathbb{X}_n$, shift matrices $\mathrm{L}_{n,k}$, monic polynomial systems, bivariate weight functions, inner products, Gram matrices, and monic orthogonal polynomial systems (MOPS).
- `PaperLib/Analysis/OrthogonalPolynomials/Bivariate/Recurrence.lean`: uniqueness of bivariate MOPS, Gram-Schmidt construction `bivariateMOPS`, three-term recurrence relations $\mathbb{X}_n x_k = \mathrm{L}_{n,k}\mathbb{X}_{n+1} + \mathrm{D}_{n,k}\mathbb{X}_n + \mathrm{C}_{n,k}\mathbb{X}_{n-1}$, and uniqueness of recurrence coefficients.
- `PaperLib/Analysis/OrthogonalPolynomials/Bivariate/Christoffel.lean`: linear Christoffel short relations $\mathbb{P}_n = \mathrm{L}_{n,k}\widehat{\mathbb{P}}_n + \Gamma_{n,k}\widehat{\mathbb{P}}_{n-1}$, coordinate reflection symmetries of domains, and change-of-variables integration formulas for $(x, y) \mapsto (x^2, y^2)$ across the four quadrants.

### Paper Formalization (`Papers/arxiv_2202_09575/`, namespace `Papers.arxiv_2202_09575`)

- `Papers/arxiv_2202_09575.lean`: root module importing and re-exporting all seven paper modules.
- `Papers/arxiv_2202_09575/ParityMatrices.lean`: parity extraction matrices $\mathrm{J}_n^{(i,j)}$, orthogonality/rank identities, commutation with shift matrices (Lemma 2.1), Christoffel short relation summary (Lemma 2.2), and graded block matrix-vector multiplication for block Jacobi operators.
- `Papers/arxiv_2202_09575/PolySymmetry.lean`: central, $x$-, and $y$-reflection symmetries of bivariate polynomials, quadratic variable substitution $(x,y) \mapsto (x^2, y^2)$, parity extraction operators $\mathcal{P}_{i,j}$, and uniqueness of polynomial coefficient matrices.
- `Papers/arxiv_2202_09575/SymmetricMOPS.lean`: symmetric bivariate weights, odd-moment vanishing, $xy$-symmetry of monic orthogonal polynomial systems (Lemma 3.2), parity decomposition into the four small polynomial systems $\widehat{\mathbb{P}}_n^{(i,j)}$ (Lemmas 3.3 and 3.4), and parity-orthogonality.
- `Papers/arxiv_2202_09575/QuadraticDecomposition.lean`: quadrant-transformed weights $W^{(i,j)}$, the direct quadratic decomposition theorem (Theorem 4.1), and the converse reconstruction theorem (Theorem 4.2).
- `Papers/arxiv_2202_09575/BacklundRelations.lean`: vanishing of $\mathrm{D}_{n,k}$ for centrally symmetric weights, short Christoffel relations for the four parity sub-vectors (Lemma 5.4), and three-term recurrences for the big polynomial vectors (Lemma 5.5).
- `Papers/arxiv_2202_09575/BlockFactorizations.lean`: Bäcklund-type three-term recurrence relations for the four small MOPS (Theorem 5.1 and Lemma 5.6), Christoffel short relations for the small systems (Corollary 5.7), and graded block LU/UL factorizations of the shifted block Jacobi matrices $\pmb{\mathsf{J}}_k - \delta_{k,1}\pmb{\mathsf{I}}$ and $\pmb{\mathsf{J}}_k$.
- `Papers/arxiv_2202_09575/BallSimplexCaseStudy.lean`: Section 6 unit-ball $\mathbf{B}^2$ to unit-simplex $\mathbf{T}^2$ quadratic decomposition, concrete instantiation on $(\mathbf{B}^2, W \equiv 1)$ (`exists_ball_simplex_mops_one`), and compiling counterexamples documenting the index and scalar misprints in `Quad_22_02_04.tex`.

## Paper Correspondence

| Paper Reference (`arXiv:2202.09575v1`) | Lean Declaration(s) |
| --- | --- |
| Section 2: MOPS, Gram matrices, three-term recurrence | `BivariateOrthogonal.IsBivariateMonicOPS`, `BivariateOrthogonal.three_term_recurrence_zero`, `BivariateOrthogonal.three_term_recurrence_succ` |
| Section 2: Parity extraction matrices $\mathrm{J}_n^{(i,j)}$ | `extractParityMat`, `extractParityMat_mul_transpose`, `extractParityMat_rank` |
| Section 2, Lemma 2.1 | `extractParityMat_zero_zero_mul_bivariateShiftMat`, `extractParityMat_one_one_mul_bivariateShiftMat`, `extractParityMat_self_one_sub_mul_bivariateShiftMat`, `extractParityMat_one_sub_self_mul_bivariateShiftMat` |
| Section 2, Lemma 2.2 | `christoffel_shortRel_summary` |
| Section 3: Symmetric domains & weights (Definition 3.1) | `IsCentrallySymmetricWeight`, `IsXSymmetricWeight`, `IsYSymmetricWeight`, `IsXYSymmetricWeight` |
| Section 3, Lemma 3.2 | `isXYSymmetricMonicPS_of_isXYSymmetricWeight` |
| Section 3, Lemma 3.3 | `smallPolySys`, `bigPolyVec`, `symmMOPS_zero_eq_bigPolyVec`, `symmMOPS_even_succ_eq_bigPolyVec`, `symmMOPS_odd_eq_bigPolyVec` |
| Section 3, Lemma 3.4 | `smallPolySys`, `smallPolySys_eq_extractParityMat_mulVec`, `isBivariateMonicPS_smallPolySys` |
| Section 4, Theorem 4.1 | `quadWeight`, `direct_quadratic_decomposition` |
| Section 4, Theorem 4.2 | `converseWeight`, `reconstructSymmPS`, `converse_quadratic_decomposition` |
| Section 5: Central symmetry $\mathrm{D}_{n,k} = 0$ (Equation (5.1)) | `bivariateRecD_eq_zero_of_isCentrallySymmetric`, `symm_three_term_recurrence_zero`, `symm_three_term_recurrence_succ` |
| Section 5, Lemma 5.4 | `shortRel_bigPoly_eq1`, `shortRel_bigPoly_eq2_zero`, `shortRel_bigPoly_eq2_succ`, `shortRel_bigPoly_eq3`, `shortRel_bigPoly_eq4_zero`, `shortRel_bigPoly_eq4_succ` |
| Section 5, Lemma 5.5 | `ttr_bigPoly_00_zero`, `ttr_bigPoly_00_succ`, `ttr_bigPoly_11_zero`, `ttr_bigPoly_11_succ`, `ttr_bigPoly_10_zero`, `ttr_bigPoly_10_succ`, `ttr_bigPoly_01_zero`, `ttr_bigPoly_01_succ` |
| Section 5, Theorem 5.1 & Lemma 5.6 | `backlundD`, `backlundC`, `ttr_smallPoly_00_zero`, `ttr_smallPoly_00_succ`, `ttr_smallPoly_11_zero`, `ttr_smallPoly_11_succ`, `ttr_smallPoly_10_zero`, `ttr_smallPoly_10_succ`, `ttr_smallPoly_01_zero`, `ttr_smallPoly_01_succ`, `backlund_relations` |
| Section 5, Corollary 5.7 | `small_christoffel_short_relations` |
| Section 5: Block LU/UL factorizations | `blockLowerL0`, `blockLowerL1`, `blockUpperU0`, `blockUpperU1`, `block_lu_ul_factorizations_vec`, `block_lu_ul_factorizations_mat` |
| Section 6: Unit ball $\mathbf{B}^2$ vs. unit simplex $\mathbf{T}^2$ | `unitBall2`, `unitSimplex2`, `ballWeight`, `simplexWeight`, `ball_simplex_quadratic_decomposition`, `exists_ball_simplex_mops_one` |

## Verification Scope

- Every numbered definition, lemma, theorem, corollary, and block-matrix factorization in `arXiv:2202.09575v1` (`Quad_22_02_04.tex`) is formalized and proved with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Seven typographical index/scalar misprints in `Quad_22_02_04.tex` are amended in the main theorem statements and documented with compiling counterexamples in `## Formalization Notes` and `Papers/arxiv_2202_09575/BallSimplexCaseStudy.lean`.

## Formalization Notes

All items below refer to the compiled LaTeX source `Quad_22_02_04.tex` (`arXiv:2202.09575v1`, 2022-02-19) and are formalized with compiling counterexamples in `Papers/arxiv_2202_09575/BallSimplexCaseStudy.lean`.

1. **Section 2 (line 206) — Upper column index bound of $\mathrm{J}_n^{(i,j)}$**:
   - *Printed statement*: Writes the column range of the $(n+1) \times (2n + 1 + i + j)$ matrix $\mathrm{J}_n^{(i,j)}$ as $0 \le k \le 2n - 1 + i + j$.
   - *Correction*: The upper bound is $2n + i + j$, matching the matrix dimension $(n+1) \times (2n + 1 + i + j)$ on line 203 and the explicit entry $j_{n,\,2n+j}^{(n,i,j)} = 1$ in the four block formulas on lines 210–239.
   - *Formalization*: `extractParityMat` in `Papers/arxiv_2202_09575/ParityMatrices.lean`; counterexample `erratum_J_matrix_upper_index_ne` in `Papers/arxiv_2202_09575/BallSimplexCaseStudy.lean`.

2. **Section 2, Lemma 2.1 (line 251) — Parity superscript in the fourth $\mathrm{J}\text{–}\mathrm{L}$ commutation identity**:
   - *Printed statement*: Writes $\mathrm{J}_n^{(2-k,\,k)} \mathrm{L}_{2n+1, k} = \mathrm{L}_{n, k} \mathrm{J}_{n+1}^{(0, 0)}$ for $k = 1, 2$.
   - *Correction*: The left-hand factor is $\mathrm{J}_n^{(2-k,\,k-1)}$. For $k = 1$, $\mathrm{J}_n^{(1,1)}$ has $2n + 3$ columns whereas $\mathrm{L}_{2n+1, 1}$ has $2n + 2$ rows; for $k = 2$, the superscript $(0, 2)$ falls outside $\{0, 1\}^2$.
   - *Formalization*: `extractParityMat_one_sub_self_mul_bivariateShiftMat` in `Papers/arxiv_2202_09575/ParityMatrices.lean`; counterexample `erratum_J_L_fourth_superscript_dim_ne` in `Papers/arxiv_2202_09575/BallSimplexCaseStudy.lean`.

3. **Section 4, Proof of Theorem 4.1 (lines 521–526, 534–542, 553–556) — Scalar factor $\frac{1}{4}$ in the Gram matrix relation**:
   - *Printed statement*: Places an extra factor $\frac{1}{4}$ in front of $\int_{\Omega^*} \widehat{\mathbb{P}}_n^{(i,j)} (\widehat{\mathbb{P}}_n^{(i,j)})^\top W^{(i,j)}(u, v)\,\mathrm{d}u\,\mathrm{d}v$ while omitting the factor $4$ from the four-quadrant change of variables $(x, y) \mapsto (x^2, y^2)$.
   - *Correction*: With $W^{(0,0)}(u, v) = \frac{1}{4\sqrt{uv}} W(\sqrt{u}, \sqrt{v})$ as defined on lines 472–479, the four-quadrant integral introduces a factor of $4$, cancelling $\frac{1}{4}$ on the integral side and yielding $\widehat{\mathbf{P}}_n^{(i,j)} = \frac{1}{4} \mathrm{J}_n^{(i,j)} \mathbf{P}_n^{(i,j)} (\mathrm{J}_n^{(i,j)})^\top$ across all four parity pairs.
   - *Formalization*: `smallPolyGram_eq_extractParityMat_mul_bigPolyGram` and `direct_quadratic_decomposition` in `Papers/arxiv_2202_09575/QuadraticDecomposition.lean`; counterexample `erratum_direct_proof_gram_factor_ne` on $([-1, 1]^2, W \equiv 1)$ in `Papers/arxiv_2202_09575/BallSimplexCaseStudy.lean`.

4. **Section 5, Lemma 5.6, Equations (5.12)–(5.15) (lines 914, 918, 925) — Transpose index and hardcoded variable subscript $k = 1$**:
   - *Printed statement*: Line 914 writes $(\mathrm{J}_n^{(0,0)})^\top$ instead of $(\mathrm{J}_{n-1}^{(0,0)})^\top$ on the $\widehat{\mathbb{P}}_{n-1}^{(0,0)}$ term, and lines 914, 918, 925 write $\Gamma_{2n, 1}\Gamma_{2n-1, 1}$ and $\Gamma_{2n+1, 1}\Gamma_{2n, 1}$ with hardcoded index $1$ instead of $k$.
   - *Correction*: The right-hand factor on $\widehat{\mathbb{P}}_{n-1}^{(0,0)}$ is $(\mathrm{J}_{n-1}^{(0,0)})^\top$ (matching the column dimension $2n - 1$ of $\Gamma_{2n, k} \Gamma_{2n-1, k}$ for $n \ge 1$), and the recurrence coefficients carry index $k \in \{1, 2\}$ throughout.
   - *Formalization*: `backlundC`, `ttr_smallPoly_00_succ`, `ttr_smallPoly_11_succ`, `ttr_smallPoly_10_succ`, `ttr_smallPoly_01_succ`, and `backlund_relations` in `Papers/arxiv_2202_09575/BlockFactorizations.lean`; counterexamples `erratum_small_P0_TTR_right_J_index_ne` and `erratum_small_TTR_hardcoded_one_ne` in `Papers/arxiv_2202_09575/BallSimplexCaseStudy.lean`.

5. **Section 5, Corollary 5.7 (lines 940, 948–951) — Hardcoded index $k = 2$ on line 940 and $k = 1$ superscripts on lines 948–951**:
   - *Printed statement*: Line 940 writes $\widehat{\Gamma}_{n, 2}^{(0,1)}$ instead of $\widehat{\Gamma}_{n, k}^{(0,1)}$, and lines 948–951 hardcode the $k = 1$ parity superscripts $(1, 0)$ and $(0, 1)$ in all four Christoffel short relations.
   - *Correction*: Line 940 carries index $k$, and lines 948–951 carry the $k$-dependent superscripts $(2 - k, k - 1)$ and $(k - 1, 2 - k)$ (i.e., $(1 - k, k)$ and $(k, 1 - k)$ in 0-based `Fin 2` indexing).
   - *Formalization*: `small_christoffel_short_relations` in `Papers/arxiv_2202_09575/BlockFactorizations.lean`; counterexample `erratum_corollary_superscript_dim_ne` in `Papers/arxiv_2202_09575/BallSimplexCaseStudy.lean`.

6. **Section 5, Block matrix $\pmb{\mathsf{U}}_k^1$ (line 986) — Top-left diagonal block index**:
   - *Printed statement*: Writes $\widehat{\Gamma}_{1, k}^{(1,0)}$ in the $(0, 0)$ diagonal block of $\pmb{\mathsf{U}}_k^1$.
   - *Correction*: The $(0, 0)$ diagonal block is $\widehat{\Gamma}_{0, k}^{(1,0)}$ (the $m = 0$ block, matching $\widehat{\Gamma}_{m, k}^{(1,0)}$ in the $(m, m)$ position).
   - *Formalization*: `blockUpperU1` in `Papers/arxiv_2202_09575/BlockFactorizations.lean`; counterexample `erratum_block_U1_top_left_index` in `Papers/arxiv_2202_09575/BallSimplexCaseStudy.lean`.

7. **Section 6 (line 1074) — Scalar factor $\frac{1}{4}$ in $W^{(0,0)}$ on the unit simplex $\mathbf{T}^2$**:
   - *Printed statement*: Writes $W^{(0,0)}(x, y) = \frac{1}{\sqrt{xy}} W^{\mathbf{B}}(\sqrt{x}, \sqrt{y}) = W^{\mathbf{T}}(x, y)$.
   - *Correction*: By Theorem 4.1 (line 472), $W^{(0,0)}(x, y) = \frac{1}{4\sqrt{xy}} W^{\mathbf{B}}(\sqrt{x}, \sqrt{y}) = \frac{1}{4} W^{\mathbf{T}}(x, y)$. The monic orthogonal polynomials $\widehat{\mathbb{P}}_n^{(0,0)}$ are unaffected because rescaling a positive weight by $\frac{1}{4}$ scales the Gram matrices by $\frac{1}{4}$.
   - *Formalization*: `quadWeight_ballWeight_zero_zero` and `ball_simplex_quadratic_decomposition` in `Papers/arxiv_2202_09575/BallSimplexCaseStudy.lean`; counterexample `erratum_case_study_W00_factor_ne` in `Papers/arxiv_2202_09575/BallSimplexCaseStudy.lean`.

## Source & Attribution

- **Title**: Quadratic decomposition of bivariate orthogonal polynomials
- **Authors / Creators**: Amílcar Branquinho, Ana Foulquié Moreno, Teresa E. Pérez
- **Retained Copyright Notice**: Copyright (c) 2022 Amílcar Branquinho, Ana Foulquié Moreno, Teresa E. Pérez
- **Source**: [`arXiv:2202.09575v1`](https://arxiv.org/abs/2202.09575) (`https://arxiv.org/abs/2202.09575`)
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [summary](https://creativecommons.org/licenses/by/4.0/) (`https://creativecommons.org/licenses/by/4.0/`), [legal code](https://creativecommons.org/licenses/by/4.0/legalcode) (`https://creativecommons.org/licenses/by/4.0/legalcode`)
- **Disclaimer of Warranties**: Pursuant to Section 5 of the CC BY 4.0 license, the original work and this adaptation are provided "as-is" without representations or warranties of any kind, express or implied.
- **Adaptation / Modification Notice**: This directory contains an AI-generated Lean 4 formalization and accompanying documentation adapted from the original preprint `arXiv:2202.09575v1` (`Quad_22_02_04.tex`), translating its definitions, theorems, and proofs into Lean 4 and repairing minor index/factor misprints as detailed in `## Formalization Notes`.
- **Non-Endorsement**: No endorsement of this formalization by the original authors or by arXiv is implied.
