# A Block Triangular Preconditioner for a Class of Three-by-Three Block Saddle Point Problems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Hamed Aslani and Davod Khojasteh Salkuyeh**, *A block triangular
preconditioner for a class of three-by-three block saddle point problems*, `arXiv:2201.11282v1`
(2022).

## Formalization Notes

The notes below record four statement discrepancies identified while formalizing Hamed Aslani and
Davod Khojasteh Salkuyeh, *A block triangular preconditioner for a class of three-by-three block
saddle point problems*, `arXiv:2201.11282v1` (2022-01-26). Each item cites the compiled source
location in `main.tex`, points to a Lean counterexample constructed
on genuine matrices satisfying the standing assumptions of the paper, and states the repaired
result proved in the formalization.

---

### 1. Semipositive-Real Inequality for $\mathcal{B}$ (`main.tex`, Section 1, Property 1, line 103)

- **Source location**: `arXiv:2201.11282v1`, Section 1, page 2 (`main.tex`, line 103).
- **Source statement**: Following equation `(2)` defining the sign-flipped coefficient matrix
  $\mathcal{B}$ of order $\mathbf{n} = n + m + l$, Property 1 writes:
  "$\mathcal{B}$ is semipositive real, that is, $v^T \mathcal{B} v > 0$, for all
  $v \in \mathbb{R}^n$."
- **Note**: Besides the typographical ambient dimension $\mathbb{R}^n$ in place of
  $\mathbb{R}^{\mathbf{n}} = \mathbb{R}^{n+m+l}$, the off-diagonal skew-symmetric coupling blocks
  cancel in the quadratic form, giving $v^T \mathcal{B} v = x^T A x$ for every block vector
  $v = (x; y; z) \in \mathbb{R}^{n+m+l}$. Consequently, whenever $x = 0$ and $(y, z) \ne (0, 0)$,
  one has $v \ne 0$ while $v^T \mathcal{B} v = 0$ (consistent with the standard meaning of
  *semipositive real*, i.e., positive semidefinite symmetric part $v^T \mathcal{B} v \ge 0$).
- **Lean counterexample**: `Papers.arxiv_2201_11282.exists_unsymmThreeBlockSaddleMatrix_quadForm_eq_zero`
  in `Papers/arxiv_2201_11282/SaddleSystem.lean` (on $n = m = l = 1$ with $A = [1]$ SPD, $B = [1]$
  and $C = [1]$ of full row rank, and nonzero $v = (0; 1; 0)$).
- **Formalized statement**:
  `Papers.arxiv_2201_11282.vec3_dotProduct_unsymmThreeBlockSaddleMatrix_mulVec`,
  `Papers.arxiv_2201_11282.dotProduct_unsymmThreeBlockSaddleMatrix_mulVec_nonneg`, and
  `Papers.arxiv_2201_11282.vec3_dotProduct_unsymmThreeBlockSaddleMatrix_mulVec_pos_iff` prove
  $v^T \mathcal{B} v = x^T A x \ge 0$ for all $v \in \mathbb{R}^{n+m+l}$, with strict positivity
  $v^T \mathcal{B} v > 0$ if and only if $x \ne 0$ when $A$ is SPD. In addition,
  `Papers.arxiv_2201_11282.re_nonneg_of_mem_spectrum_unsymmThreeBlockSaddleMatrix` and
  `Papers.arxiv_2201_11282.re_pos_of_mem_spectrum_unsymmThreeBlockSaddleMatrix` establish both positive
  semistability ($\mathrm{Re}(\lambda) \ge 0$) and strict positive stability
  ($\mathrm{Re}(\lambda) > 0$) of $\mathcal{B}$.

---

### 2. Transposed Eigenvalue Sets for $\mathcal{P}_2^{-1} \mathcal{A}$ and $\mathcal{P}_3^{-1} \mathcal{A}$ (`main.tex`, Section 1, line 165)

- **Source location**: `arXiv:2201.11282v1`, Section 1, page 3 (`main.tex`, lines
  148–165).
- **Source statement**: Summarizing the three Schur-complement block preconditioners
  $\mathcal{P}_1, \mathcal{P}_2, \mathcal{P}_3$ of Xie and Li (2020), the text writes that
  $\mathcal{P}_1^{-1} \mathcal{A}$, $\mathcal{P}_2^{-1} \mathcal{A}$, and
  $\mathcal{P}_3^{-1} \mathcal{A}$ "have only eigenvalues $\{1\}, \{\pm \tfrac{1}{2}, 1\}$ and
  $\{\pm 1\}$, respectively."
- **Note**: The cited eigenvalue sets for $\mathcal{P}_2^{-1} \mathcal{A}$ and
  $\mathcal{P}_3^{-1} \mathcal{A}$ are swapped in the summary sentence: $\mathcal{P}_2^{-1}
  \mathcal{A}$ has spectrum $\{1, -1\}$, whereas $\mathcal{P}_3^{-1} \mathcal{A}$ has spectrum
  contained in $\{1, \tfrac{1}{2}, -\tfrac{1}{2}\}$ (specifically $\{1, -\tfrac{1}{2}\}$ when
  $m = l$ and $\{1, \tfrac{1}{2}, -\tfrac{1}{2}\}$ when $l < m$).
- **Lean counterexample**:
  `Papers.arxiv_2201_11282.exists_xieLiPrecond2_xieLiPrecond3_swapped_eigenvalues` in
  `Papers/arxiv_2201_11282/SaddleSystem.lean` (on $n = m = l = 1$ with $A = B = C = [1]$, proving
  $-1 \in \sigma(\mathcal{P}_2^{-1} \mathcal{A}) \setminus \{\pm \tfrac{1}{2}, 1\}$ and
  $-\tfrac{1}{2} \in \sigma(\mathcal{P}_3^{-1} \mathcal{A}) \setminus \{\pm 1\}$).
- **Formalized statement**: `Papers.arxiv_2201_11282.spectrum_xieLiPrecond1_inv_mul`,
  `Papers.arxiv_2201_11282.spectrum_xieLiPrecond2_inv_mul`,
  `Papers.arxiv_2201_11282.spectrum_xieLiPrecond3_inv_mul_subset`,
  `Papers.arxiv_2201_11282.spectrum_xieLiPrecond3_inv_mul_eq_of_card_eq`, and
  `Papers.arxiv_2201_11282.spectrum_xieLiPrecond3_inv_mul_eq_of_card_lt` prove the exact complex spectra of
  all three preconditioned operators under the standing assumptions.

---

### 3. Displayed Splitting Remainder $\mathcal{R}$ and Block Dimension of $C$ (`main.tex`, Section 2, lines 177–181 and 194)

- **Source location**: `arXiv:2201.11282v1`, Section 2, page 3 (`main.tex`, lines 172–181
  and Theorem 1, line 194).
- **Source statement**: Introducing the splitting $\mathcal{B} = \mathcal{P} - \mathcal{R}$ for
  $\alpha, \beta > 0$, lines 177–181 display
  $$\mathcal{R} = \begin{pmatrix} 0 & 0 & 0 \\ B & 0 & -C^T \\ 0 & -C & 0 \end{pmatrix},$$
  and Theorem 1 (line 194) writes "$C \in \mathbb{R}^{m \times l}$".
- **Note**: Subtracting $\mathcal{B}$ from the block upper-triangular preconditioner
  $\mathcal{P}$ yields
  $$\mathcal{P} - \mathcal{B} = \begin{pmatrix} 0 & 0 & 0 \\ B & \alpha I + \beta B B^T & 0 \\ 0 & -C & \alpha I + \beta C C^T \end{pmatrix}$$
  rather than the displayed matrix $\mathcal{R}_{\mathrm{printed}}$. With
  $\mathcal{R}_{\mathrm{printed}}$, $\mathcal{P} - \mathcal{R}_{\mathrm{printed}} \ne \mathcal{B}$
  and the unique solution of $\mathcal{B} \mathbf{x} = \mathbf{b}$ is not a fixed point of the
  stationary iteration $\mathbf{x}^{(k+1)} = \mathcal{P}^{-1} \mathcal{R}_{\mathrm{printed}}
  \mathbf{x}^{(k)} + \mathcal{P}^{-1} \mathbf{b}$. In the proof of Theorem 1 (equations `(9)`–`(11)`,
  lines 204–207) and in the preconditioned identity $\mathcal{P}^{-1} \mathcal{B} = I -
  \mathcal{G}_{\alpha,\beta}$ (line 289), the authors use the true splitting remainder
  $\mathcal{R} = \mathcal{P} - \mathcal{B}$, and $C$ has the standing dimension $\mathbb{R}^{l
  \times m}$ from Section 1 (line 82). (In addition, when $C y = 0$ in the proof of Theorem 1,
  multiplying by $\lambda - 1$ on line 226 introduces the root $\lambda = 1$ so $|b/a| = 1 + c/a$;
  combining $(\lambda - 1)(\lambda - c/a) = 0$ with the already-established $\lambda \ne 1$ still
  yields $|\lambda| = |c/a| < 1$, formalized in
  `Papers.arxiv_2201_11282.norm_lt_one_of_saddle_quadratic`.)
- **Lean counterexample**: `Papers.arxiv_2201_11282.exists_printedBlockTriangularRem_discrepancy` in
  `Papers/arxiv_2201_11282/Preconditioner.lean` (on $n = m = l = 1$ with $A = B = C = [1]$ and
  $\alpha = \beta = 1$, satisfying all standing assumptions as well as the convergence inequality
  `(8)` of Theorem 1).
- **Formalized statement**: `Papers.arxiv_2201_11282.blockTriangularRem` defines $\mathcal{R} = \mathcal{P} -
  \mathcal{B}$ with $C : \mathrm{Matrix}\ l\ m\ \mathbb{R}$, and
  `Papers.arxiv_2201_11282.unsymmThreeBlockSaddleMatrix_eq_sub_blockTriangular`,
  `Papers.arxiv_2201_11282.spectralRadius_blockTriangularIterMatrix_lt_one`, and
  `Papers.arxiv_2201_11282.tendsto_blockTriangularIterStep_iterate` prove Theorem 1 in full.

---

### 4. Grid-Size Threshold $p \ge 2$ for Full Row Rank of $C = E^T$ in Example 2 (`main.tex`, Section 3, Example 2, lines 433–459)

- **Source location**: `arXiv:2201.11282v1`, Section 3, Example 2, page 6
  (`main.tex`, lines 433–459).
- **Source statement**: Example 2 defines $\tilde{p} = p^2$, $\hat{p} = p(p+1)$, $n = \hat{p} +
  4\tilde{p}$, $m = 2\tilde{p}$, $l = \hat{p}$, $\widehat{E} = \mathrm{bidiag}(2, -1) \in
  \mathbb{R}^{p \times (p+1)}$, and $E = \binom{\widehat{E} \otimes I_p}{I_p \otimes \widehat{E}}
  \in \mathbb{R}^{m \times l}$, stating without a lower bound on $p$ that $B = [E, -I_{2\tilde{p}},
  I_{2\tilde{p}}]$ and $C = E^T$ "are both full row-rank matrices" (Table 3 evaluates $p \in
  \{16, 32, 64, 128, 256, 512\}$).
- **Note**: At $p = 1$, the dimensions satisfy $n = 6 \ge m = 2 \ge l = 2 \ge 1$, $A \in
  \mathbb{R}^{6 \times 6}$ is SPD, and $B \in \mathbb{R}^{2 \times 6}$ has full row rank $2$, but
  $$E = \begin{pmatrix} 2 & -1 \\ 2 & -1 \end{pmatrix} \in \mathbb{R}^{2 \times 2}$$
  annihilates $(1, 2)^T$ and has rank $1 < 2$, so $C = E^T$ does not have full row rank and
  $\mathcal{A}$ and $\mathcal{B}$ are singular. For every integer $p \ge 2$, $\ker(E) = \{0\}$
  because $(2^p - 2) v_0 = 0$ forces $v = 0$, so $C = E^T$ has full row rank $p(p+1)$.
- **Lean counterexample**: `Papers.arxiv_2201_11282.not_hasFullRowRank_example2MatrixC_one` and
  `Papers.arxiv_2201_11282.example2_one_counterexample` in `Papers/arxiv_2201_11282/BenchmarkMatrices.lean`
  (plus `Papers.arxiv_2201_11282.singular_schurPreconds_and_isUnit_blockTriangularPrecond_example2_one` in
  `Papers/arxiv_2201_11282/BenchmarkConvergence.lean`, showing that $\mathcal{P}$ and
  $\mathcal{P}_{D1}$ remain invertible even at $p = 1$).
- **Formalized statement**: `Papers.arxiv_2201_11282.hasFullRowRank_example2MatrixC`
  (`BenchmarkMatrices.lean`) and
  `Papers.arxiv_2201_11282.tendsto_blockTriangularIterStep_example2_of_alphaTilde_lt`
  (`BenchmarkConvergence.lean`) establish full row rank of $C = E^T$, nonsingularity of
  $\mathcal{A}$ and $\mathcal{B}$, and global convergence of the block-triangular splitting
  iteration for all $p \ge 2$.

## Source & Attribution

- **Title**: *A block triangular preconditioner for a class of three-by-three block saddle point
  problems*
- **Author(s)**: Hamed Aslani and Davod Khojasteh Salkuyeh (Faculty of Mathematical Sciences,
  University of Guilan, Rasht, Iran)
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain
  Dedication.
- **Source**: <https://arxiv.org/abs/2201.11282> (`arXiv:2201.11282v1`, 2022-01-26; arXiv `math.NA`)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication
  (<https://creativecommons.org/publicdomain/zero/1.0/>, legal code:
  <https://creativecommons.org/publicdomain/zero/1.0/legalcode>).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of
  CC0 1.0; see <https://creativecommons.org/publicdomain/zero/1.0/legalcode>).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2201_11282/`, the
  umbrella file `Papers/arxiv_2201_11282.lean`, and the companion documentation `README.md` and
  `## Formalization Notes` are an AI-generated mathematical formalization adapted from the `arXiv:2201.11282v1`
  LaTeX preprint. Per Section 4(d) of CC0 1.0, no endorsement by or affiliation with the original
  authors or copyright holders is implied.

## Mathematical Scope

Every analytical definition, matrix splitting, preconditioner, spectral and singular-value bound,
global convergence theorem, parameter-selection threshold, back-substitution algorithm, and
mathematical benchmark family in Sections 1–3 of `arXiv:2201.11282v1` is formalized in **Lean with
standard axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero
additional axioms or megatheorems, and zero unproven conjecture hypotheses.

- **Formalized in full**:
  - **Section 1**: The symmetric 3×3 saddle-point system $\mathcal{A}\mathbf{x} = (f; g; h)$ and
    equivalent sign-flipped system $\mathcal{B}\mathbf{x} = (f; -g; h)$, dimension ordering
    $n \ge m \ge l$ from full row rank, nonsingularity and unique solvability when $A$ is symmetric
    positive definite (SPD) and $B, C$ have full row rank, the semipositive-real quadratic form
    identity $v^T \mathcal{B} v = x^T A x \ge 0$, positive semistability ($\mathrm{Re}(\lambda)
    \ge 0$) and strict positive stability ($\mathrm{Re}(\lambda) > 0$) of $\mathcal{B}$, and the
    comparison preconditioners $\mathcal{P}_{D1}$, $\mathcal{P}_{D2}$, $\mathcal{P}_1$,
    $\mathcal{P}_2$, $\mathcal{P}_3$ together with the exact complex spectra of
    $\mathcal{P}_k^{-1}\mathcal{A}$ ($k = 1, 2, 3$).
  - **Section 2**: The block upper-triangular preconditioner $\mathcal{P}$, splitting remainder
    $\mathcal{R} = \mathcal{P} - \mathcal{B}$, stationary iteration matrix
    $\mathcal{G}_{\alpha,\beta} = \mathcal{P}^{-1}\mathcal{R}$, Lemma 1 (Jury–Schur–Cohn modulus
    criterion for $x^2 - b x + c = 0$), Theorem 1 (global convergence $\rho(\mathcal{G}_{\alpha,
    \beta}) < 1$ and trajectory convergence from every initial vector under the singular-value /
    eigenvalue inequality), asymptotic convergence for large $\alpha$ or $\beta$, the quadratic
    polynomial $q(\alpha)$, discriminant $\Delta$, and explicit parameter bound
    $(\alpha > \tilde{\alpha}, \beta \ge \alpha)$, containment of $\sigma(\mathcal{P}^{-1}
    \mathcal{B})$ inside the open disk $\{z \in \mathbb{C} : |z - 1| < 1\}$, Algorithm 1
    (three-step SPD back-substitution solver for $\mathcal{P}^{-1} w$), and the practical
    norm-averaging heuristic $\beta = \tfrac{\alpha}{2}(\|C\|_2^{-2} + \|B\|_2^{-2})$.
  - **Section 3 (mathematical content)**: The 2D finite-difference Kronecker family of Example 1
    for all $p \ge 1$, the weighted Gaussian / Kronecker family of Example 2 (with a counterexample
    at $p = 1$ and full row rank and convergence proved for all $p \ge 2$), the equality-constrained
    quadratic program and Karush–Kuhn–Tucker (KKT) equivalence of Example 3, global convexity
    optimality, and the singularity of $\mathcal{P}_{D2}$ and $\mathcal{P}_1$ versus
    nonsingularity of $\mathcal{P}$ and $\mathcal{P}_{D1}$ when $C$ lacks full row rank.
- **Outside formal scope**: Empirical MATLAB R2019a flexible GMRES (FGMRES) iteration counts,
  residual norms, and laptop CPU runtimes reported in Tables 1–6 of Section 3 (including external
  CUTEr test files `MOSARQP1`, `AUG2DC`, `AUG2D`, `YAO`, `LISWET12`, and `HUESMOD`).

## Section-to-Module Mapping

| Paper section (`arXiv:2201.11282v1`) | Lean module | Key formalized contents |
|:--- |:--- |:--- |
| Section 1 (`(1)`–`(6)`, Xie–Li preconditioners) | `Papers/arxiv_2201_11282/SaddleSystem.lean` | `Papers.arxiv_2201_11282.threeBlockSaddleMatrix`, `Papers.arxiv_2201_11282.threeBlockSaddleMatrix_eq_part1`, `Papers.arxiv_2201_11282.threeBlockSaddleMatrix_reindex_part2`, `Papers.arxiv_2201_11282.unsymmThreeBlockSaddleMatrix`, `Papers.arxiv_2201_11282.threeBlockSaddleMatrix_mulVec_eq_iff`, `Papers.arxiv_2201_11282.isUnit_threeBlockSaddleMatrix`, `Papers.arxiv_2201_11282.isUnit_unsymmThreeBlockSaddleMatrix`, `Papers.arxiv_2201_11282.dotProduct_unsymmThreeBlockSaddleMatrix_mulVec_nonneg`, `Papers.arxiv_2201_11282.re_nonneg_of_mem_spectrum_unsymmThreeBlockSaddleMatrix`, `Papers.arxiv_2201_11282.re_pos_of_mem_spectrum_unsymmThreeBlockSaddleMatrix`, `Papers.arxiv_2201_11282.blockDiagPrecond1`, `Papers.arxiv_2201_11282.blockDiagPrecond2`, `Papers.arxiv_2201_11282.xieLiPrecond1`–`Papers.arxiv_2201_11282.xieLiPrecond3`, `Papers.arxiv_2201_11282.spectrum_xieLiPrecond1_inv_mul`–`Papers.arxiv_2201_11282.spectrum_xieLiPrecond3_inv_mul_subset` |
| Section 2 (Lemma 1, Rayleigh / singular-value bounds, $q(\alpha)$, $\Delta$, $\tilde{\alpha}$, `(25)`) | `Papers/arxiv_2201_11282/SpectralBounds.lean` | `Papers.arxiv_2201_11282.monicQuadratic_roots_norm_lt_one_iff`, `Papers.arxiv_2201_11282.norm_lt_one_of_saddle_quadratic`, `Papers.arxiv_2201_11282.minSingularValue_transpose_pos_of_hasFullRowRank`, `Papers.arxiv_2201_11282.sq_minSingularValue_transpose_eq_outerGram`, `Papers.arxiv_2201_11282.complexQuadForm_saddle_lt_four_mul`, `Papers.arxiv_2201_11282.saddleParamPoly`, `Papers.arxiv_2201_11282.saddleParamDiscriminant`, `Papers.arxiv_2201_11282.saddleParamAlphaTilde`, `Papers.arxiv_2201_11282.saddle_convergence_bound_of_alphaTilde_lt`, `Papers.arxiv_2201_11282.averageBetaHeuristic` |
| Section 2 ($\mathcal{P}$, $\mathcal{R}$, `(7)`, Theorem 1, disk enclosure, Algorithm 1) | `Papers/arxiv_2201_11282/Preconditioner.lean` | `Papers.arxiv_2201_11282.blockTriangularPrecond`, `Papers.arxiv_2201_11282.blockTriangularRem`, `Papers.arxiv_2201_11282.blockTriangularIterMatrix`, `Papers.arxiv_2201_11282.blockTriangularIterStep`, `Papers.arxiv_2201_11282.spectralRadius_blockTriangularIterMatrix_lt_one`, `Papers.arxiv_2201_11282.tendsto_blockTriangularIterStep_iterate`, `Papers.arxiv_2201_11282.tendsto_blockTriangularIterStep_of_alphaTilde_lt`, `Papers.arxiv_2201_11282.norm_sub_one_lt_one_of_mem_spectrum_preconditioned`, `Papers.arxiv_2201_11282.blockTriangularSolve`, `Papers.arxiv_2201_11282.eq_blockTriangularSolve_iff` |
| Section 3, Examples 1 & 2 (Kronecker matrix families) | `Papers/arxiv_2201_11282/BenchmarkMatrices.lean` | `Papers.arxiv_2201_11282.example1MatrixA`–`Papers.arxiv_2201_11282.example1MatrixC`, `Papers.arxiv_2201_11282.posDef_example1MatrixA`, `Papers.arxiv_2201_11282.hasFullRowRank_example1MatrixB`, `Papers.arxiv_2201_11282.hasFullRowRank_example1MatrixC`, `Papers.arxiv_2201_11282.example2MatrixA`–`Papers.arxiv_2201_11282.example2MatrixC`, `Papers.arxiv_2201_11282.not_hasFullRowRank_example2MatrixC_one`, `Papers.arxiv_2201_11282.hasFullRowRank_example2MatrixC` |
| Section 3, Example 3 (Quadratic programming & KKT) | `Papers/arxiv_2201_11282/QuadraticProgram.lean` | `Papers.arxiv_2201_11282.saddleQPObj`, `Papers.arxiv_2201_11282.IsSaddleQPFeasible`, `Papers.arxiv_2201_11282.saddleQPLagrangian`, `Papers.arxiv_2201_11282.hasFDerivAt_saddleQPLagrangian_x`/`_y`/`_lam`, `Papers.arxiv_2201_11282.IsSaddleQPKKT`, `Papers.arxiv_2201_11282.isSaddleQPKKT_iff_threeBlockSaddleMatrix`, `Papers.arxiv_2201_11282.saddleQPObj_le_of_isSaddleQPKKT`, `Papers.arxiv_2201_11282.existsUnique_isSaddleQPKKT_of_posDef` |
| Sections 2–3 end-to-end synthesis | `Papers/arxiv_2201_11282/BenchmarkConvergence.lean` | `Papers.arxiv_2201_11282.tendsto_blockTriangularIterStep_example1_of_alphaTilde_lt`, `Papers.arxiv_2201_11282.tendsto_blockTriangularIterStep_example2_of_alphaTilde_lt`, `Papers.arxiv_2201_11282.singular_schurPreconds_and_isUnit_blockTriangularPrecond_example2_one`, `Papers.arxiv_2201_11282.tendsto_blockTriangularIterStep_to_saddleQPKKT`, `Papers.arxiv_2201_11282.mosarqp_rankDeficient_precond_comparison` |
| Umbrella export | `Papers/arxiv_2201_11282.lean` | Re-exports all six modules above |
