# Solving Linear Systems on a GPU with Hierarchically Off-Diagonal Low-Rank Approximations (`arXiv:2208.06290v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source inspected: Chao Chen and Per-Gunnar Martinsson, *Solving Linear Systems on a GPU with
Hierarchically Off-Diagonal Low-Rank Approximations*, `arXiv:2208.06290v1` (`2022-08-12`,
`main.tex`).

All algebraic identities and solver theorems in Sections II, III.A–III.C, and III.E hold as
stated. In Section III.D (*Complexity analysis*, uniform leaf size $m = N / 2^L$ with $m > 0$ and
uniform off-diagonal rank $r$), two minor closed-form slips occur between the bullet derivations
/ algorithm pseudocode and the displayed theorem equations; neither affects the stated asymptotic
$\mathcal{O}(\cdot)$ bounds.

---

### 1. Theorem 2 (*Storage*, `main.tex`, lines 1240–1256): Factor of $2$ in Off-Diagonal Basis Storage

- **Compiled source text**:
  - Bullet derivation (`main.tex`, lines 1243–1246): diagonal blocks store
    $m^2 \times 2^L = m N$ entries, and off-diagonal blocks ($U_{\mathrm{big}}$ and
    $V_{\mathrm{big}}$, with $Y_{\mathrm{big}}$ overwriting $U_{\mathrm{big}}$ in-place) store
    $2 \times N \times r \times L = 2 r N L$ entries.
  - Displayed equation in Theorem 2 (`main.tex`, line 1254): writes
    $m_f = m N + r N L = \mathcal{O}(r N \log(N))$, omitting the factor of $2$ on $r N L$.
  - Cross-check in Section III.D (`main.tex`, line 1310): immediately after Theorem 4
    ($t_s = 2 m N + 4 r N L$, Eq. (17)), the paper notes that $t_s$ is *twice* the storage in
    Theorem 2 because every stored entry is touched once with one multiplication and one addition
    ($2(m N + 2 r N L) = 2 m N + 4 r N L$, whereas $2(m N + r N L) = 2 m N + 2 r N L$).
- **Counterexample under standing assumptions**:
  For $m = 1$, $L = 1$ ($N = m 2^L = 2$), and $r = 1$ on `uniformClusterTree 1 1 Nat.one_pos`, the
  $2^1 = 2$ leaf diagonal blocks store $1^2 \times 2 = 2$ entries and the two $2 \times 1$ basis
  matrices $U_{\mathrm{big}}, V_{\mathrm{big}}$ store $2 \times (2 \times 1) = 4$ entries, giving
  $2 + 4 = 6$ total entries (`hodlrStorageEntries = 6`, matching $t_s / 2 = 12 / 2 = 6$), whereas
  $m N + r N L = 2 + 2 = 4 \neq 6$. Formalized in
  `Papers.arxiv_2208_06290.storage_theorem2_discrepancy` and
  `Papers.arxiv_2208_06290.storage_theorem2_counterexample` (`Complexity.lean`).
- **Formalized statement**:
  `Papers.arxiv_2208_06290.hodlrStorageEntries_uniform_eq` proves
  `hodlrStorageEntries (uniformClusterTree m L hm) r = m * (m * 2 ^ L) + 2 * r * (m * 2 ^ L) * L`,
  `Papers.arxiv_2208_06290.solutionDominantFlops_eq_two_mul_storage` proves
  `solutionDominantFlops T r = 2 * (hodlrStorageEntries T r : ℝ)` for every `ClusterTree`, and
  `Papers.arxiv_2208_06290.hodlrStorageEntries_isBigO` proves the stated
  $\mathcal{O}(r N \log N)$ bound.

---

### 2. Theorem 3 (*Factorization cost*, `main.tex`, lines 1267–1284): Level-Loop Index Range $0 \le \ell \le L - 1$ vs. $1 \le \ell \le L$

- **Compiled source text**:
  - Algorithm 1 (`main.tex`, lines 897–942) and Algorithm 3 (`main.tex`, line 1108) iterate over
    tree levels $\ell = L - 1$ down to $0$. At level $\ell$, the column prefix `1 : r\ell` has
    width $r \ell$ (so at the root $\ell = 0$, the prefix is empty and Eqs. (13)–(14) perform
    $4 r^2 N \cdot 0 = 0$ operations; at $\ell = L - 1$, they perform $4 r^2 N (L - 1)$
    operations).
  - Section III.D (`main.tex`, lines 1268 & 1280–1281) shifts the summation index to
    $1 \le \ell \le L$, writing
    $\sum_{\ell=1}^{L} 4 r^2 N \ell = 2 r^2 N (L + L^2)$ instead of
    $\sum_{\ell=0}^{L-1} 4 r^2 N \ell = 2 r^2 N (L^2 - L)$ (or $2 r^2 N L^2$ when also counting the
    $2 r^2 N$ operations per level to form the $r \times r$ blocks $V_\alpha^* Y_\alpha$ and
    $V_\beta^* Y_\beta$ of $K_\gamma$, i.e. $T^{\ell+1}$ in line 5 of Algorithm 3).
- **Counterexample under standing assumptions**:
  For $m = 1$, $L = 1$ ($N = 2$), and $r = 1$ on `uniformClusterTree 1 1 Nat.one_pos`, Algorithm 1
  executes a single internal-level iteration $\ell = 0$, where `1 : r\ell` has $0$ columns, so
  Eqs. (13)–(14) perform $0$ matrix-matrix multiplication operations (and forming
  $V_0^* Y_0, V_1^* Y_1$ performs $2 r^2 N = 4$ operations), both strictly smaller than
  $\sum_{\ell=1}^{1} 4 r^2 N \ell = 8$. Formalized in
  `Papers.arxiv_2208_06290.factorization_theorem3_level_index_counterexample` (`Complexity.lean`).
- **Formalized statement**:
  `Papers.arxiv_2208_06290.factorizationDominantFlops_uniform_eq` proves the exact Eqs. (13)–(14)
  prefix-update total $\frac{2}{3} m^2 N + 2 m r N L + 2 r^2 N (L^2 - L)$,
  `Papers.arxiv_2208_06290.factorizationAllGemmFlops_uniform_eq` proves the full gemm total
  $\frac{2}{3} m^2 N + 2 m r N L + 2 r^2 N L^2$ (including $T^{\ell+1}$), and
  `Papers.arxiv_2208_06290.factorizationDominantFlops_isBigO` and
  `Papers.arxiv_2208_06290.factorizationTotalFlops_isBigO` prove the stated
  $\mathcal{O}(r^2 N \log^2 N)$ bound including all coupling-matrix LU operations.

## Source & Attribution

- **Title**: *Solving Linear Systems on a GPU with Hierarchically Off-Diagonal Low-Rank Approximations*
- **Author(s)**: Chao Chen, Per-Gunnar Martinsson
- **Copyright**: Copyright © 2022 Chao Chen, Per-Gunnar Martinsson (retained under CC BY 4.0).
- **Source**: <https://arxiv.org/abs/2208.06290> (`arXiv:2208.06290v1`, submitted `2022-08-12`, `math.NA`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (<https://creativecommons.org/licenses/by/4.0/>, legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the mathematical definitions, recursive/nonrecursive/GPU algorithms,
correctness theorems, structural examples, and asymptotic storage/operation-count bounds in
Sections II and III.A–III.E of `arXiv:2208.06290v1`. All declarations are proved under **standard
Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems and
zero open-conjecture hypotheses.

Section IV (*Numerical Results*) and the Appendix of `arXiv:2208.06290v1` consist exclusively of
empirical CPU/GPU benchmark timings and numerical compression-rank tables and contain no
mathematical theorems, propositions, lemmas, or corollaries.

Two minor coefficient/summation-index discrepancies in the displayed formulas of Section III.D
(Theorem 2 storage count and Theorem 3 level-sum bounds) are documented with concrete compiling
counterexamples and sharp amended formulas in `## Formalization Notes`.

## Shared Foundations (`PaperLib` & `TauCeti`)

- `PaperLib.NumericalAnalysis.LinearAlgebra.HODLR.ClusterTree`: binary tree navigation
  (`Matrix.leftChild`, `Matrix.rightChild`, `Matrix.parentNode`, `Matrix.siblingNode`),
  `Matrix.ClusterTree`, level-partition and sibling-pair tessellation theorems
  (`Matrix.ClusterTree.card_sibling_pairs_eq`, `Matrix.ClusterTree.tessellation_dichotomy`), and
  uniform power-of-two cluster trees (`Matrix.uniformClusterTree`).
- `PaperLib.NumericalAnalysis.LinearAlgebra.HODLR.Decomposition`: exact maximum off-diagonal
  block rank (`Matrix.ClusterTree.maxOffDiagRank`), `Matrix.ClusterTree.IsHODLRMatrix`, factorized
  representation (`Matrix.HODLRFactors`, `Matrix.HODLRFactors.toMatrix`), and rank-characterization
  bridges (`Matrix.exists_hodlrFactors_of_isHODLRMatrix`,
  `Matrix.HODLRFactors.isHODLRMatrix_toMatrix_uniform`).
- `PaperLib.LinearAlgebra.Matrix.Woodbury`: Sherman–Morrison–Woodbury matrix inversion and
  determinant identities (`Matrix.woodbury_inv_add_mul`, `Matrix.det_add_mul_mul_eq_mul_det`,
  `Matrix.isUnit_one_add_mul_iff`).

## Module Map (`namespace Papers.arxiv_2208_06290`)

| Module | Source Coverage (`main.tex`) | Key Declarations |
|:--- |:--- |:--- |
| `Defs.lean` | Section II (Definitions 1–2, Figs. 1–2) & Section III.A–III.B (Eqs. (6)–(12), Fig. 3) | `HasExactHODLRRank`, `fig1ClusterTree`, `twoBlockMatrix`, `couplingMatrix`, `woodburyCore`, `twoBlockSolve`, `nodeRightBasis`, `concatLeftBases`, `concatRightBases` |
| `NonrecursiveAlgorithm.lean` | Section III.B Algorithms 1 & 2 (Eqs. (13)–(16)) | `nonrecFactorizeLeaf`, `nonrecCoupling`, `nonrecFactorizeStep`, `nonrecFactorize`, `nonrecSolveLeaf`, `nonrecSolveStep`, `nonrecSolve`, `IsAllNodesInvertible`, `IsFactorizableHODLR` |
| `RecursiveSolver.lean` | Section III.A Theorem 1 (and Woodbury identity Eq. (10) in its proof), full recursive solver, Section III.B Example 1 | `inv_one_add_offDiag_woodbury`, `recursion_correctness`, `twoBlockSolve_eq_inv_mulVec`, `twoBlockMatrixSolve_spec`, `recursiveSolve`, `recursiveSolve_spec`, `example1_leaf_subproblems_iff` |
| `BatchedGPU.lean` | Section III.C Table I, uniform stride, Algorithms 3 & 4, unnumbered coupling variants | `blockRowView`, `blockRowMul`, `uniformClusterTree_constant_stride`, `gpuFactorize`, `gpuSolve`, `gpuFactorize_eq_nonrecFactorize`, `gpuSolve_eq_nonrecSolve`, `coupling_variants_tfae` |
| `Complexity.lean` | Section III.D Theorems 2 (*Storage*), 3 (*Factorization cost*), and 4 (*Solution cost*, Eq. (17)) | `hodlrStorageEntries_uniform_eq`, `hodlrStorageEntries_isBigO`, `factorizationDominantFlops_uniform_eq`, `factorizationTotalFlops_isBigO`, `solutionDominantFlops_uniform_eq`, `solutionDominantFlops_eq_two_mul_storage`, `solutionDominantFlops_isBigO` |
| `NonrecursiveSolver.lean` | Section III.B–III.C loop invariants & exactness of Algorithms 1–4; coupling-invertibility sharpness | `isAllNodesInvertible_iff_isFactorizableHODLR`, `nonrecFactorize_colSlice_eq_inv_mul`, `nonrecSolve_spec`, `nonrecSolve_eq_recursiveSolve`, `gpuSolve_spec`, `exists_singular_coupling_counterexample` |
| `LevelFactorization.lean` | Section III.E multilevel factors, Example 2, Sylvester determinant product, Example 3 sparse Schur system | `leafLevelFactor`, `internalLevelFactor`, `hodlrFactoredMatrix`, `example2_three_level_factorization`, `det_toMatrix_eq_prod_of_solved`, `extendedSparseMatrix`, `extendedSparseMatrix_schurComplement`, `extendedSparseMatrix_gaussian_elimination_iff` |
| `FactorizationEquivalence.lean` | Section III.E Theorem 5 synthesis, complete HODLR matrix solver theorem, 3-level (`L = 2, N = 4`) real witness | `factorization_and_solve_equivalence`, `det_toMatrix_eq_prod_nonrecFactorize`, `example2_nonrecFactorize_three_level`, `hodlr_matrix_solver_complete`, `exists_three_level_hodlr_witness` |
