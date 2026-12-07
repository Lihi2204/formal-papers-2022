# Positive-Definite Matrices over Finite Fields (`arXiv:2202.04012v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Positive-Definite Matrices over Finite Fields* by Joshua Cooper, Erin
Hanna, and Hays Whitlatch (`arXiv:2202.04012v1`).

## Formalization Notes

The notes below record statement discrepancies encountered while formalizing Joshua Cooper, Erin
Hanna, and Hays Whitlatch, *"Positive-Definite Matrices over Finite Fields"*, `arXiv:2202.04012v1`
(`main.tex`).

### 1. Gram Matrices and Positive-Definiteness over Finite Definite Fields (Section 2, Theorem 4, `main.tex` lines 349–351; Appendix proof, lines 839–847)

- **Compiled source statement (`arXiv:2202.04012v1`, `main.tex` lines 349–351)**:
  Theorem 4 (Section 2) states: *"A matrix, $M \in \mathcal{M}_n(\mathbb{F}_q)$, is a Gram
  matrix if and only if it is positive definite."* In the Appendix proof (`main.tex` lines
  844–846), a Gram matrix $M \in \mathcal{M}_n(\mathbb{F}_q)$ is written as $M = A^T A$ where the
  columns $x_1, \dots, x_n \in \mathbb{F}_q^n$ of $A$ are linearly independent.
- **Mathematical analysis**:
  1. **Reverse implication (sound for all $n \ge 0$ and every definite field)**: If $M$ is positive
     definite (`M = L * Lᵀ` with lower-triangular $L$ having positive diagonal entries), then $L$
     is invertible, so the columns of $A = L^T$ (the rows of $L$) are linearly independent in
     $F^n$ and $M = A^T A$. (Line 846 refers to the columns of $L$, which yield $L^T L$; taking
     the rows of $L$, i.e. the columns of $L^T$, gives $L L^T = M$ directly.)
  2. **Forward implication (fails for $n \ge 2$ over finite definite fields)**: Line 844 writes the
     leading $k \times k$ principal submatrix of $M = A^T A$ as $M_k = A_k^T A_k$, where $A_k$ has
     columns $x_1, \dots, x_k \in \mathbb{F}_q^n$, and concludes $\det(M_k) = \det(A_k^T A_k) =
     \det(A_k)^2$. For $1 \le k < n$, however, $A_k$ is a rectangular $n \times k$ matrix rather
     than a $k \times k$ square matrix, so $\det(A_k)$ is only defined at $k = n$. By the
     Cauchy–Binet formula, $\det(M_k)$ is a sum of squares of $k \times k$ minors of $A_k$; over
     $\mathbb{R}$ a nonzero sum of squares is positive, whereas over a finite definite field
     $\mathbb{F}_q$ a sum of nonzero squares can vanish or equal a non-square.
- **Verified Lean counterexamples (`Papers/arxiv_2202_04012/CholeskyPosDef.lean`)**:
  Both counterexamples satisfy every standing and local hypothesis of `arXiv:2202.04012v1` (finite
  definite fields in both characteristic $2$ and odd characteristic, with $n = 2$ and linearly
  independent columns in $\mathbb{F}_q^2$):
  - **Over $\mathbb{F}_2$ (`ZMod 2`)**: Let
    $$A = \begin{bmatrix} 1 & 0 \\ 1 & 1 \end{bmatrix} \in M_2(\mathbb{F}_2)$$
    (`Matrix.gramCounterexampleFactorZMod2`). Since $\det(A) = 1 \ne 0$, the columns of $A$ are
    linearly independent in $\mathbb{F}_2^2$, so
    $$M = A^T A = \begin{bmatrix} 0 & 1 \\ 1 & 1 \end{bmatrix}$$
    is a square Gram matrix (`Matrix.IsSquareGramMatrix M` and `Matrix.IsGramMatrix M`). Its
    $1 \times 1$ leading principal minor is $0$, which is not positive in $\mathbb{F}_2$, so $M$
    has no Cholesky decomposition and is not positive definite
    (`Matrix.gramCounterexampleZMod2_isSquareGramMatrix_and_not_isFieldPosDef`).
  - **Over $\mathbb{F}_3$ (`ZMod 3`)**: Let
    $$A = \begin{bmatrix} 1 & 0 \\ 1 & 1 \end{bmatrix} \in M_2(\mathbb{F}_3)$$
    (`Matrix.gramCounterexampleFactorZMod3`). Since $\det(A) = 1 \ne 0$, the columns of $A$ are
    linearly independent in $\mathbb{F}_3^2$, so
    $$M = A^T A = \begin{bmatrix} 2 & 1 \\ 1 & 1 \end{bmatrix}$$
    is a square Gram matrix. Its $1 \times 1$ leading principal minor is $2$, which is not a square
    in $\mathbb{F}_3$, so $M$ is not positive definite
    (`Matrix.gramCounterexampleZMod3_isSquareGramMatrix_and_not_isFieldPosDef`).
- **Amended statements formalized (`Papers/arxiv_2202_04012/CholeskyPosDef.lean`)**:
  - Unconditional reverse implication for all $n$ over every definite field:
    `Matrix.IsFieldPosDef.isSquareGramMatrix` and `Matrix.IsFieldPosDef.isGramMatrix`.
  - Unconditional equivalence for $n \le 1$ over every definite field
    (`Matrix.isSquareGramMatrix_iff_isFieldPosDef_of_le_one`) and for all $n$ over $\mathbb{R}$
    (`Matrix.isGramMatrix_real_iff_isFieldPosDef`,
    `Matrix.isSquareGramMatrix_real_iff_isFieldPosDef`).
  - Sharp repaired equivalences over every definite field $F$ and all $n \ge 0$:
    1. $M \in M_n(F)$ is positive definite if and only if $M$ is a square Gram matrix whose proper
       leading principal minors ($k < n$) are positive
       (`Matrix.isFieldPosDef_iff_isSquareGramMatrix_and_proper_leadingPrincipalMinor_isPositive`;
       see also `Matrix.isFieldPosDef_iff_isGramMatrix_and_leadingPrincipalMinor_isPositive`).
    2. $M \in M_n(F)$ is positive definite if and only if $M = A^T A$ for an upper-triangular
       matrix $A \in M_n(F)$ with linearly independent columns
       (`Matrix.isFieldPosDef_iff_exists_isUpperTriangular_gram`).

## Source & Attribution

- **Title**: Positive-Definite Matrices over Finite Fields
- **Authors**: Joshua Cooper, Erin Hanna, and Hays Whitlatch
- **Copyright**: Copyright © 2022 Joshua Cooper, Erin Hanna, and Hays Whitlatch (retained under CC
  BY 4.0)
- **Source**: https://arxiv.org/abs/2202.04012 (formalized version: `arXiv:2202.04012v1`, dated
  February 7, 2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  https://creativecommons.org/licenses/by/4.0/ (legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original preprint is provided "as-is" and "as-available"
  without warranties of any kind, as set forth in Section 5 of CC BY 4.0
  (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2202_04012.lean` and
  `Papers/arxiv_2202_04012/*.lean`, together with this `README.md`, are an
  AI-generated formalization adapted from `arXiv:2202.04012v1` by translating its definitions,
  examples, theorems, and proofs into Lean 4. No endorsement by, or affiliation with, the original
  authors or copyright holders is implied.

## Mathematical Scope

All six sections and the Appendix of `arXiv:2202.04012v1` are formalized in Lean with standard
axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero imported
megatheorems, and zero conditional open-conjecture hypotheses:

- **Section 1 (Introduction)**: Bicolored graphs (`SimpleGraph.BicoloredGraph`), the vertex-pressing
  operation on closed neighborhoods, non-repetition and finiteness of pressing sequences, the
  symmetric `ZMod 2` adjacency matrix and its rank-one elimination rule, the 5-vertex worked
  example with its `Uᵀ * U` state-change factorization, and all classical equivalent
  characterizations and properties of Hermitian positive-definite matrices over `ℝ` and `ℂ`.
- **Section 2 & Appendix (Defining Positive-Definiteness in a Finite Field)**: Chevalley–Warning
  isotropy of quadratic forms in $n \ge 3$ variables over finite fields, positive elements
  (`Field.IsPositive`), definite fields (`Field.IsDefinite`), Legendre symbol criteria, the
  complete classification of finite definite fields ($\mathrm{char}(F) = 2$ or $|F| = p^k$ with
  $p \equiv 3 \pmod 4$ and positive odd $k$), Cholesky decompositions (`Matrix.IsCholeskyFactor`,
  `Matrix.HasCholesky`), positive-definite matrices over definite fields (`Matrix.IsFieldPosDef`),
  consistency with `Matrix.PosDef` over `ℝ`, unit-triangular `LDU` existence/uniqueness/pivots,
  Sylvester's leading-principal-minor criterion, and Gram matrices.
- **Section 3 (Counterexamples)**: Explicit matrices over the finite definite fields $\mathbb{F}_2$,
  $\mathbb{F}_3$, and $\mathbb{F}_7$ refuting all seven classical Hermitian positive-definite
  properties (positive eigenvalues and its converse, anisotropy of the associated bilinear/quadratic
  form, arbitrary principal submatrices, matrix inversion $A^{-1}$, matrix addition $A + B$, triple
  products $ABA$ and $BAB$, and the Hadamard and Frobenius products).
- **Section 4 (Other Properties)**: Preservation of positive-definiteness over any definite field
  under positive scalar multiplication $r \cdot A$, anti-inversion $\nabla A^{-1} \nabla$ via the
  exchange matrix $\nabla$ and lower-triangular principal submatrices, and Kronecker products
  $A \otimes B = (L \otimes M)(L \otimes M)^T$.
- **Section 5 (Pressing Sequences)**: $F$-pseudographs (`SimpleGraph.Pseudograph`), symmetric
  weighted adjacency matrices, Schur-complement vertex pressing (including the $3 \times 3$
  transformation in Figure 1 and compatibility with Section 1 bicolored pressing over $\mathbb{F}_2$),
  and the equivalence between successful pressing in the standard vertex order and
  positive-definiteness of the weighted adjacency matrix.
- **Section 6 (Future Work)**: Verification that the 3-vertex $\mathbb{F}_3$-pseudograph with
  vertex weights $1$ and edge weights $2$ has positive vertex weights yet admits no successful
  pressing sequence in any vertex order.

## Module Overview

| Module | Contents | Source Sections |
|:--- |:--- |:--- |
| `Papers/arxiv_2202_04012.lean` | Top-level umbrella re-exporting all paper modules | All sections |
| `Papers/arxiv_2202_04012/BicoloredPressing.lean` | Bicolored graphs, vertex pressing, `ZMod 2` adjacency matrices, 5-vertex worked example (`Uᵀ * U`) | Section 1 (Definition 1, Example 1) |
| `Papers/arxiv_2202_04012/DefiniteFields.lean` | Isotropic quadratic forms ($n \ge 3$), `Field.IsPositive`, `Field.IsDefinite`, Legendre symbol lemmas, classification of finite definite fields | Section 2 (Proposition 1, Definitions 3–5, Lemma 1, Theorem 1) |
| `Papers/arxiv_2202_04012/MatrixProperties.lean` | Classical Hermitian `PosDef` equivalences & properties, leading principal minors, unit-triangular `LDU` existence/uniqueness/pivots, exchange matrix & anti-inverse | Section 1 (Definition 2), Section 2 (Lemma 3, Theorem 3 / Cor. 3.5.5), Section 3 (Theorem 5), Section 4 (anti-inverse, Lemma 6) |
| `Papers/arxiv_2202_04012/CholeskyPosDef.lean` | `Matrix.IsCholeskyFactor`, `Matrix.IsFieldPosDef`, real `PosDef` bridge, Sylvester & `LDU` criteria, Gram matrices (with `ZMod 2`/`ZMod 3` counterexamples & repaired characterizations), scalar multiple, anti-inverse, and Kronecker product | Section 2 & Appendix (Theorem 2, Lemmas 2 & 4, Corollary 1, Lemma 5, Theorem 4), Section 4 (Theorems 7–9) |
| `Papers/arxiv_2202_04012/FiniteCounterexamples.lean` | Concrete counterexamples over `ZMod 2`, `ZMod 3`, and `ZMod 7` to all seven classical properties | Section 3 (Theorem 6, items 1–7) |
| `Papers/arxiv_2202_04012/PseudographPressing.lean` | `SimpleGraph.Pseudograph`, weighted adjacency matrices, Schur-complement pressing (Figure 1), `BicoloredGraph` bridge, pressing-sequence equivalence with `Matrix.IsFieldPosDef`, and unpressable $\mathbb{F}_3$ example | Section 5 (Pressing Sequences, Figure 1, Theorem 10), Section 6 |
