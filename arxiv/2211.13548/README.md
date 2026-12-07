# A New Proof of Stanley's Theorem on the Strong Lefschetz Property

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ho V. N. Phuong and Quang Hoa Tran, *"A new proof of Stanley's theorem on the strong Lefschetz property"* (`arXiv:2211.13548`).

## Formalization Notes

Formalization notes for Ho V. N. Phuong and Quang Hoa Tran, *"A new proof of Stanley's theorem on the strong Lefschetz property"* (`arXiv:2211.13548`).

### 1. Exponent in the Determinant of Example 2.5 (`main.tex`, Section 2, line 192)

- **Source location (`arXiv:2211.13548`)**: Section 2, Example 2.5 (`main.tex`, lines 185–193, specifically line 192).
- **Source statement**: For $R = \Bbbk[x_1, x_2, x_3, x_4]$ ($\mathrm{char}(\Bbbk) = 0$ or $\mathrm{char}(\Bbbk) > 4$), $A = R / (x_1^2, x_2^2, x_3^2, x_4^2)$, and $\ell = x_1 + x_2 + x_3 + x_4$, the $4 \times 4$ matrix of $\times \ell^2 : A_1 \to A_3$ with respect to the colexicographically ordered square-free bases $\mathfrak{B}_1$ and $\mathfrak{B}_3$ is
  $$M_1^2 = \begin{bmatrix} 2 & 2 & 2 & 0 \\ 2 & 2 & 0 & 2 \\ 2 & 0 & 2 & 2 \\ 0 & 2 & 2 & 2 \end{bmatrix},$$
  and line 192 writes $\det(M_1^2) = -2^4 \cdot 3^2 \neq 0$.
- **Note**: Reversing the column order of $M_1^2$ (an even permutation consisting of two transpositions) yields $2(J_4 - I_4)$, where $J_4$ is the $4 \times 4$ all-ones matrix with eigenvalues $4, 0, 0, 0$. Hence $J_4 - I_4$ has eigenvalues $3, -1, -1, -1$ and determinant $-3$, giving
  $$\det(M_1^2) = -2^4 \cdot 3 = -48$$
  rather than $-2^4 \cdot 3^2 = -144$.
- **Lean verification and impact**:
  - Exact matrix entries: `Papers.arxiv_2211_13548.example_2_5_matrix` (`Papers/arxiv_2211_13548/QuadraticSLP.lean`).
  - Counterexample to the printed exponent over $\mathbb{Q}$ (characteristic $0$, satisfying all assumptions of Example 2.5): `Papers.arxiv_2211_13548.example_2_5_det_rat_ne_paper_value` proves `(quadraticExampleMatrix ℚ).det ≠ -(2 ^ 4 * 3 ^ 2 : ℚ)`.
  - Amended formula and isomorphism conclusion: `Papers.arxiv_2211_13548.example_2_5_det` proves `(quadraticExampleMatrix k).det = -(2 ^ 4 * 3 : k)` over every field $k$, and `Papers.arxiv_2211_13548.example_2_5_bijective` proves bijectivity of $\times \ell^2 : A_1 \to A_3$ whenever $\mathrm{char}(k) = 0$ or $\mathrm{char}(k) > 4$.
  - Because $-2^4 \cdot 3$ and $-2^4 \cdot 3^2$ have the same prime factors ($2$ and $3$), nonvanishing of $\det(M_1^2)$ for $\mathrm{char}(\Bbbk) = 0$ or $\mathrm{char}(\Bbbk) > 4$, the isomorphism conclusion of Example 2.5, and all lemmas, propositions, and theorems in `arXiv:2211.13548` are unaffected.

## Source & Attribution

- **Title**: *A new proof of Stanley's theorem on the strong Lefschetz property*
- **Author(s)**: Ho V. N. Phuong, Quang Hoa Tran
- **Copyright**: Copyright © 2022 Ho V. N. Phuong, Quang Hoa Tran (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.13548 (`arXiv:2211.13548v1`); arXiv math.AC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, lemma, proposition, worked example, and theorem in `arXiv:2211.13548` (`main.tex`, Sections 1–3) is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no additional axioms or conditional hypotheses. All declarations live inside `namespace Papers.arxiv_2211_13548`.

## Mathematical Overview

Phuong and Tran give an elementary linear-algebraic proof of Stanley's theorem (1980) on the strong Lefschetz property of Artinian monomial complete intersections, together with its sharp positive-characteristic extension:

1. **Artinian quadratic monomial complete intersections (Section 2)**: For $B = \Bbbk[x_1, \dots, x_n] / (x_1^2, \dots, x_n^2)$, the square-free monomials ordered colexicographically form a $\Bbbk$-basis $\mathfrak{B}_t$ of each homogeneous component $B_t$ of dimension $\binom{n}{t}$. Splitting $\mathfrak{B}_t = \overline{\mathfrak{B}}_t \sqcup \mathfrak{B}_t'$ according to whether $x_n$ divides a monomial expresses the matrix $M_i^t$ of multiplication by $\ell^t$ in $2 \times 2$ block form
   $$M_i^t = \begin{bmatrix} \overline{M}_i^t & 0 \\ a_n t \overline{M}_i^{t-1} & \overline{M}_{i-1}^t \end{bmatrix}.$$
   Applying the block rank identity $\mathrm{rank}\begin{bmatrix} A P & 0 \\ P & P B \end{bmatrix} = n + \mathrm{rank}(A P B)$ for nonsingular $P$ yields by induction on $n$ that $\ell = x_1 + \dots + x_n$ is a strong Lefschetz element of $B$ whenever $\mathrm{char}(\Bbbk) = 0$ or $\mathrm{char}(\Bbbk) > n$.
2. **Reduction of general monomial complete intersections to the quadratic case (Section 3)**: For $A = \Bbbk[y_1, \dots, y_n] / (y_1^{a_1 + 1}, \dots, y_n^{a_n + 1})$ of socle degree $m = a_1 + \dots + a_n$, the graded $\Bbbk$-algebra homomorphism $\phi : \Bbbk[y_1, \dots, y_n] \to \Bbbk[x_1, \dots, x_m] / (x_1^2, \dots, x_m^2)$ sending $y_i$ to the $i$-th block sum of $a_i$ variables satisfies $\mathrm{Ker}(\phi) = (y_1^{a_1 + 1}, \dots, y_n^{a_n + 1})$ whenever $\mathrm{char}(\Bbbk) = 0$ or $\mathrm{char}(\Bbbk) > m$. The resulting graded embedding $A \hookrightarrow B$ intertwines multiplication by $y_1 + \dots + y_n$ and $x_1 + \dots + x_m$; injectivity of the middle maps $\times \ell^{m - 2i} : B_i \to B_{m - i}$ restricts to $A_i \to A_{m - i}$, which is bijective by Hilbert-function symmetry $\dim_\Bbbk A_i = \dim_\Bbbk A_{m - i}$.

## Module Structure

| File | Mathematical Contents |
|:--- |:--- |
| `Papers/arxiv_2211_13548.lean` | Umbrella module re-exporting all formalization components |
| `Papers/arxiv_2211_13548/Defs.lean` | Strong Lefschetz predicates, symmetric middle-map reductions, Hilbert functions, socle degrees, $h$-vectors, unimodality/symmetry, monomial complete intersection quotients, and monomial-box bases |
| `Papers/arxiv_2211_13548/BlockRank.lean` | Matrix maximal rank, equivalence with `LinearMap.HasMaximalRank` via `LinearMap.toMatrix`, and the $2 \times 2$ block matrix elimination and rank additivity lemma |
| `Papers/arxiv_2211_13548/QuadraticSLP.lean` | Square-free and colexicographic bases, binomial Hilbert function and $h$-vector properties, maximal-rank characterizations, $2 \times 2$ block recursion, Example 2.5, Theorem 2.7, and characteristic-$2$ sharpness |
| `Papers/arxiv_2211_13548/MonomialEmbedding.lean` | Block-sum algebra homomorphism $\phi$, kernel identity $\mathrm{Ker}(\phi) = J$, induced graded algebra embedding $A \hookrightarrow B$, and homogeneous multiplication commutative diagrams |
| `Papers/arxiv_2211_13548/StanleyTheorem.lean` | Theorem 3.1 (both Artinian $\mathbb{N}$-socle-degree and unconstrained $\mathbb{Z}$-bound forms), Stanley's theorem in characteristic zero, $h$-vector unimodality, 24-dimensional witnesses over $\mathbb{Q}$ and $\mathbb{Z}/7\mathbb{Z}$, and positive-characteristic sharpness over $\mathbb{Z}/3\mathbb{Z}$ |

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2211_13548`) |
|:--- |:--- |
| SLP & strong Lefschetz element (Sec. 1, lines 84–87) | `IsStrongLefschetzElem`, `HasStrongLefschetzProperty`, `isStrongLefschetzElem_iff_injective_or_surjective` |
| Stanley's theorem (Sec. 1, lines 90–94) | `stanley_theorem_elem`, `stanley_theorem`, `stanley_theorem_isStrongLefschetzElement`, `stanley_theorem_unimodal` |
| Definition 2.1 (lines 107–115) | `hilbertFunction`, `IsSocleDegree`, `socleDegree`, `hVector`, `IsUnimodalFinSeq`, `IsSymmetricFinSeq` |
| Lemma 2.2 (lines 118–142) | `lemma_3_2`, `quadraticSquarefreeBasis`, `quadraticColexBasis`, `hilbertFunction_quadratic`, `isSocleDegree_quadratic`, `isSymmetricFinSeq_hVector_quadratic`, `isUnimodalFinSeq_hVector_quadratic` |
| Proposition 2.3 (lines 146–158) | `proposition_3_3`, `proposition_3_3_general` |
| Equation (2.1) & Lemma 2.4 (lines 159–184) | `quadraticColexSplitEquiv`, `quadraticColexSplitOrderIso`, `quadraticMulPowMatrix_split`, `lemma_3_4` |
| Example 2.5 (lines 185–193) | `quadraticExampleMatrix`, `example_2_5_matrix`, `example_2_5_det`, `example_2_5_det_rat_ne_paper_value`, `example_2_5_bijective` |
| Lemma 2.6 (lines 196–207) | `fromBlocks_elim_mul_zero_self_mul`, `rank_fromBlocks_mul_zero_self_mul`, `lemma_3_5`, `rank_fromBlocks_of_smul_isUnit` |
| Theorem 2.7 (lines 210–234) | `theorem_3_7_isStrongLefschetzElement`, `theorem_3_7`, `theorem_3_7_hasStrongLefschetzProperty` |
| Section 3 Claim ($\mathrm{Ker}(\phi) = J$, lines 253–259) | `blockSumPhi`, `blockSumPhi_X_pow_succ_eq_zero`, `blockSumPhi_prod_X_pow`, `ker_blockSumPhi_eq_monomialCIIdeal` |
| Commutative Diagram (3.1) (lines 262–271) | `monomialToQuadraticAlgHom`, `monomialToQuadraticAlgHom_injective`, `monomialEquivRangeQuadratic`, `monomialToQuadraticPieceLinearMap_comm_mulPow`, `bijective_mulPowLinearMap_monomial_of_injective_quadratic` |
| Theorem 3.1 (lines 237–272) | `theorem_3_1_isStrongLefschetzElement`, `theorem_3_1_artinian_elem`, `theorem_3_1_artinian`, `theorem_3_1_elem`, `theorem_3_1`, `isUnimodalFinSeq_hVector_monomialCI` |

## Concrete Witnesses & Sharpness

- **Non-quadratic Artinian witnesses (`StanleyTheorem.lean`)**: `witness_monomialCI_234_rat` and `witness_monomialCI_234_zmod7` instantiate the main results on $\Bbbk[x_1, x_2, x_3] / (x_1^2, x_2^3, x_3^4)$ (dimension $24$, socle degree $6$) over $\mathbb{Q}$ and $\mathbb{Z}/7\mathbb{Z}$.
- **Sharpness of characteristic bounds (`QuadraticSLP.lean`, `StanleyTheorem.lean`)**: `not_hasStrongLefschetzProperty_quadratic_zmod2` shows failure on $(\mathbb{Z}/2\mathbb{Z})[x_1, x_2] / (x_1^2, x_2^2)$ ($\mathrm{char} = 2 = n$), and `not_hasStrongLefschetzProperty_zmod3_23` shows failure on $(\mathbb{Z}/3\mathbb{Z})[x_1, x_2] / (x_1^2, x_2^3)$ at equality $\mathrm{char}(\mathbb{Z}/3\mathbb{Z}) = 3 = (2 + 3) - 2$.

## Statement & Calculation Notes

See `## Formalization Notes` for a minor arithmetic note in Example 2.5 (`main.tex`, line 192), where $\det(M_1^2) = -2^4 \cdot 3 = -48$ is printed as $-2^4 \cdot 3^2$; nonvanishing and all theorems in the paper are unaffected.
