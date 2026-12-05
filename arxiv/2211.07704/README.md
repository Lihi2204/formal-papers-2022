# Laplacian Filtered Loop-Star Decompositions and Quasi-Helmholtz Laplacian Filters

Lean 4 formalization of the geometric, topological, spectral, algorithmic, and EFIE preconditioning
theory of `arXiv:2211.07704v1` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

This document records minor indexing and cutoff-parameter discrepancies in the compiled preprint
`arXiv:2211.07704v1` (*Laplacian Filtered Loop-Star Decompositions and Quasi-Helmholtz Laplacian
Filters: Definitions, Analysis, and Efficient Algorithms*,
`LapFiltersTAP.tex`), together with compiling Lean 4 counterexamples
on genuine 3D surface-mesh carriers and the corresponding sharp repaired statements formalized in
`Papers/arxiv_2211_07704/`.

---

### 1. Butterworth cutoff at an exact eigenvalue in Section V.B (`LapFiltersTAP.tex`, line 1023)

- **Source location**: `arXiv:2211.07704v1`, Section V.B, equation
  `\label{eq:limit_proj}` (`LapFiltersTAP.tex`, line 1023).
- **Description**: Equation `\label{eq:limit_proj}` writes
  $$(\Sigma^\top \Sigma)_n = (\Sigma^\top \Sigma) \lim_{m \to \infty}
    f_{m, \sigma_n(\Sigma^\top \Sigma)}(\Sigma^\top \Sigma),$$
  setting the Butterworth cutoff parameter directly equal to $x_c = \sigma_n(\Sigma^\top \Sigma)$.
  Whenever $x_c = \sigma_n(\Sigma^\top \Sigma) > 0$ is an eigenvalue of $\Sigma^\top \Sigma$, the
  scalar filter satisfies $f_{m, x_c}(x_c) = (1 + (x_c / x_c)^m)^{-1} = 1/2$ for every $m \ge 1$,
  so on the $x_c$-eigenspace the limit scales eigenvalues by $1/2$ rather than $1$ or $0$. Moreover,
  under the paper's standing nonincreasing singular-value convention (`\label{eq:svd}`–`\label{eq:def_L}`,
  lines 691–702, where $(\Sigma^\top \Sigma)_n$ retains the trailing $n$ smallest eigenvalues),
  converging to $(\Sigma^\top \Sigma)_n$ requires choosing $x_c > 0$ strictly inside the spectral
  gap $\lambda_{N_S - n} > x_c > \lambda_{N_S - n + 1}$ (1-based; $\lambda_{N_S - n - 1} > x_c >
  \lambda_{N_S - n}$ in 0-based `Fin N_S`).
- **Lean counterexample & sharp repair**:
  - `Papers.arxiv_2211_07704.source_limit_proj_false_octahedronMesh` (`FilteringAlgorithms.lean`):
    on `octahedronMesh` ($\Sigma^\top \Sigma$ eigenvalues `![6, 4, 4, 4, 2, 2, 2, 0]`), setting
    $x_c = \text{`gramEigenvalues Smat 3`} = 4$ (the 0-based index-`3` / 1-based 4th eigenvalue)
    evaluates $f_{m, 4}(4) = 1/2$ on the $3$-dimensional $\lambda = 4$ eigenspace, so
    $\mathrm{trace}((\Sigma^\top \Sigma) f_{m, 4}(\Sigma^\top \Sigma)) = 6 f_{m, 4}(6) + 6 +
    6 f_{m, 4}(2) \to 12$ as $m \to \infty$, whereas `trace (filteredGram Σ k)` belongs to
    `{0, 2, 4, 6, 10, 14, 18, 24}` for every `k : ℕ`, refuting entrywise convergence to
    `filteredGram Σ k` for all `k : ℕ`.
  - `Papers.arxiv_2211_07704.butterworthScalar_self` (`FilteringAlgorithms.lean`): proves
    `butterworthScalar m x_c x_c = 1 / 2` for all $x_c \ne 0$ and all $m$.
  - `Papers.arxiv_2211_07704.tendsto_butterworthMatrix_gram` (`FilteringAlgorithms.lean`): proves
    entrywise convergence `(Xᵀ * X) * butterworthMatrix m x_c (Xᵀ * X) → filteredGram X n` as
    $m \to \infty$ whenever $x_c > 0$ strictly separates the trailing $n$ eigenvalues (`< x_c`) from
    the leading $N_x - n$ eigenvalues (`> x_c`).

---

### 2. Phase denominator `N` vs `m` in the roots-of-unity Butterworth factorization (`LapFiltersTAP.tex`, line 1028)

- **Source location**: `arXiv:2211.07704v1`, Section V.B, equation
  `\label{eq:factorized_butterworth}` (`LapFiltersTAP.tex`, line 1028).
- **Description**: Equation `\label{eq:factorized_butterworth}` writes
  $$\prod_{k=1}^{m} \left( \frac{\Sigma^\top \Sigma}{\sigma_n(\Sigma^\top \Sigma)}
    - e^{(2k + 1) i \pi / N} I \right)^{-1},$$
  dividing the complex root-of-`-1` phase by the ambient RWG edge count `N` rather than the
  Butterworth order `m`. Whenever $m \ne N$, the phases $e^{(2k+1) i \pi / N}$ ($k = 1, \dots, m$)
  do not form the $m$-th roots of $-1$, so their product does not equal $(I + (A / x_c)^m)^{-1}$.
- **Lean counterexamples & sharp repair**:
  - `Papers.arxiv_2211_07704.source_factorized_butterworth_false_tetrahedronMesh`
    (`FilteringAlgorithms.lean`): on `tetrahedronMesh` ($N = 6$, $N_S = 4$), at order $m = 1$ and
    any $x_c > 0$, the left-multiplied product $(\Sigma^\top \Sigma)((\Sigma^\top \Sigma) / x_c -
    e^{3 i \pi / 6} I)^{-1} = (\Sigma^\top \Sigma)((\Sigma^\top \Sigma) / x_c - i I)^{-1}$ has
    nonzero imaginary trace and never equals $(\Sigma^\top \Sigma)(I + (\Sigma^\top \Sigma) /
    x_c)^{-1}$.
  - `Papers.arxiv_2211_07704.source_factorized_butterworth_false_when_N_ne_m`
    (`FilteringAlgorithms.lean`): scalar $1 \times 1$ counterexample at $N = 1, m = 2, A = I_1,
    x_c = 1$ ($1/4 \ne 1/2$).
  - `Papers.arxiv_2211_07704.prod_sub_butterworthRoot`,
    `Papers.arxiv_2211_07704.butterworthMatrixComplex_eq_prod_inv`,
    `Papers.arxiv_2211_07704.butterworthMatrixComplex_gram_eq_prod_inv`, and
    `Papers.arxiv_2211_07704.tendsto_butterworthFactorized_gram` (`FilteringAlgorithms.lean`):
    prove exact invertibility of every factor, unconditional equality of the $/ m$ product with
    `butterworthMatrix m x_c (Xᵀ * X)` for all $m \ge 1$ and $x_c > 0$, and entrywise convergence to
    `filteredGram X n` across any separating cutoff $x_c > 0$.

---

### 3. Block-size formula for logarithmic eigenvalue sampling when `α > 2` (`LapFiltersTAP.tex`, lines 1123–1127 and 1189–1192)

- **Source location**: `arXiv:2211.07704v1`, Section VI.A,
  `LapFiltersTAP.tex`, lines 1123–1131 and 1189–1192.
- **Description**: The programmatic diagonal definition $[D_{\tilde\Sigma, \alpha}]_{i, i} =
  [D_{\tilde\Sigma}]_{f_{\tilde\Sigma}(i)}$ with
  $f_{\tilde\Sigma}(i) = N_S - \alpha^{\lfloor \log_\alpha(N_S - i + 1) \rfloor} + 1$ (line 1131)
  groups indices $i$ according to $k = \lfloor \log_\alpha(N_S - i + 1) \rfloor$. For
  $0 \le k < \lfloor \log_\alpha N_S \rfloor$, the set of integers $m \in \{1, \dots, N_S\}$ with
  $\lfloor \log_\alpha m \rfloor = k$ has cardinality $(\alpha - 1) \alpha^k$, leaving remainder
  block size $N_S - \alpha^{\lfloor \log_\alpha N_S \rfloor} + 1$ at $k = \lfloor \log_\alpha N_S
  \rfloor$. By contrast, the displayed block-diagonal equation (lines 1123–1127) lists identity
  blocks of sizes $N_{S, \alpha} / \alpha, \dots, 1$ and remainder size
  $N_S - (1 - N_{S, \alpha})(1 - \alpha)^{-1}$, which match $f_{\tilde\Sigma}(i)$ when $\alpha = 2$
  but assign block sizes $\alpha^k$ instead of $(\alpha - 1)\alpha^k$ when $\alpha > 2$.
- **Lean counterexamples & sharp repair**:
  - `Papers.arxiv_2211_07704.source_block_sizes_mismatch_tetrahedronMesh` (`Preconditioning.lean`):
    on `tetrahedronMesh` ($N_S = 4$, eigenvalues `![4, 4, 4, 0]`) with $\alpha = 3$, the index map
    `logSampledEigenvalues Σ 3 _` yields `![4, 4, 0, 0]` (two copies of $\lambda_1 = 4$ and two
    copies of $\lambda_3 = 0$), whereas the displayed block-size formula (`N^rem = 3` and `I_1`)
    yields `![4, 4, 4, 0]`.
  - `Papers.arxiv_2211_07704.source_block_sizes_mismatch_alpha_three` (`Preconditioning.lean`):
    verifies at $\alpha = 3, N_S = 9$ that $N^{\mathrm{rem}} = 5$ vs actual remainder cardinality
    $1$ and finest-block cardinality $2$.
  - `Papers.arxiv_2211_07704.logSampleIndex`, `Papers.arxiv_2211_07704.logSampledEigenvalues`,
    and `Papers.arxiv_2211_07704.logSampledEigenvalues_le` (`Preconditioning.lean`): formalize the
    programmatic index formula directly for all integer bases $\alpha \ge 2$.

---

### 4. Telescoping band-sum limits in Sections VI.A, VI.B, and VII (`LapFiltersTAP.tex`, `\label{eqnolabel2}` lines 1158–1160, lines 1183–1185, 1248–1250, 1259–1261, `\label{eq:norm_star_proj_scaling}` lines 1293–1295, and `\label{eq:norm_loop_proj_scaling}` lines 1305–1307)

- **Source location**: `arXiv:2211.07704v1`, Sections VI.A, VI.B, and VII (`LapFiltersTAP.tex`,
  `\label{eqnolabel2}` lines 1158–1160; lines 1183–1185; lines 1248–1250; lines 1259–1261;
  `\label{eq:norm_star_proj_scaling}` lines 1293–1295; and `\label{eq:norm_loop_proj_scaling}`
  lines 1305–1307).
- **Description**: In each telescoping decomposition of a logarithmically sampled spectral operator
  into differences of SVD-truncated operators $X_{\alpha^l - 1} - X_{\alpha^{l-1} - 1}$ (or
  projector filters $P_{\alpha^l - 1}^X - P_{\alpha^{l-1} - 1}^X$), the summation index starts at
  $l = 2$ instead of $l = 1$ (omitting the finest-scale band $(X_{\alpha - 1} - X_0) = X_{\alpha -
  1}$) and writes upper limit $N_{X, \alpha} = \alpha^{\lfloor \log_\alpha N_x \rfloor}$ instead of
  $\log_\alpha N_{X, \alpha} = \lfloor \log_\alpha N_x \rfloor$ with remainder cutoff
  $\alpha^{N_{X, \alpha}} - 1$ instead of $\alpha^{\lfloor \log_\alpha N_x \rfloor} - 1$ (and in
  `\label{eq:norm_loop_proj_scaling}` lines 1306 and 1313, writes $d_{N_{S, \alpha} + 1}$ in place
  of $d_{\lfloor \log_\alpha N_L \rfloor + 1}$).
- **Lean counterexamples & sharp repair**:
  - `Papers.arxiv_2211_07704.source_telescoping_sum_false_octahedronMesh` (`Preconditioning.lean`):
    on `octahedronMesh` ($N_S = 8, N = 12$) with $\alpha = 3$ ($N_{S, 3} = 3$) and $T_{\mathrm{h}} =
    \Sigma \Sigma^\top$, starting the sum in `\label{eq:norm_star_proj_scaling}` at $l = 2$
    annihilates the non-zero $l = 1$ Star mode `starFilter Σ 2` for **every** choice of weights,
    whereas `normScaledProjectorPrecond Σ Th 3` acts non-trivially on `starFilter Σ 2`.
  - `Papers.arxiv_2211_07704.source_telescoping_sum_missing_finest_mode` (`Preconditioning.lean`):
    counterexample at $\alpha = 2, N_S = 4, X = I_4$ (trace $3 \ne 4$).
  - `Papers.arxiv_2211_07704.filteredBasisPrecond_eq_spectral` and
    `Papers.arxiv_2211_07704.filteredProjectorPrecond_eq_spectral` (`Preconditioning.lean`): prove
    the exact telescoping identities over `l ∈ Finset.Icc 1 (Nat.log α N_x)` with remainder cutoff
    `α ^ (Nat.log α N_x) - 1` for every matrix `X` and every integer base $\alpha \ge 2$.

## Source & Attribution

- **Title**: *Laplacian Filtered Loop-Star Decompositions and Quasi-Helmholtz Laplacian Filters: Definitions, Analysis, and Efficient Algorithms*
- **Author(s)**: Adrien Merlini, Clément Henry, Davide Consoli, Lyes Rahmouni, Alexandre Dély, Francesco P. Andriulli
- **Copyright**: Copyright © 2022 Adrien Merlini, Clément Henry, Davide Consoli, Lyes Rahmouni, Alexandre Dély, Francesco P. Andriulli (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.07704 (`arXiv:2211.07704v1`, submitted 14 November 2022; arXiv `math.NA`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`/`README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This directory formalizes the geometric, topological, spectral, algorithmic, and EFIE
preconditioning results of `arXiv:2211.07704v1` under standard Lean axioms:

1. **3D Oriented Surface Triangulations, RWG/Patch/Pyramid Bases, and Loop–Star Matrices** (`Background.lean`):
   - Concrete 3D closed oriented triangular surface meshes (`OrientedSurfaceMesh`), wrapping finite
     simplicial complexes (`AbstractSimplicialComplex`) satisfying `IsClosedSurfaceTriangulation`,
     coherent 2-simplex orientations, non-degenerate 3D Euclidean vertex embeddings, and the
     closed-mesh identities `3 * N_S = 2 * N`, `N_S ≤ N`, and `N_L ≤ N`.
   - Outgoing 3D Helmholtz Green kernel (`helmholtzGreenKernel`), discretized EFIE impedance and
     scalar-potential matrices (`efieImpedance`, `efieScalarPotential`), piecewise-affine
     Rao–Wilton–Glisson (`rwgBasis`), patch (`patchBasis`), and vertex-pyramid (`pyramidBasis`)
     basis functions, and positive definiteness of their assembled $L^2(\Gamma)$ Gram matrices
     (`rwgGramMatrix_posDef`, `patchGramMatrix_posDef`, `pyramidGramMatrix_posDef`).
   - Loop (`loopMatrix`) and Star (`starMatrix`) transformation matrices, exact cochain
     orthogonality `Σᵀ * Λ = 0` (`starMatrix_transpose_mul_loopMatrix`), primal and dual
     graph-Laplacian identifications (`loopMatrix_transpose_mul_self_eq_lapMatrix`,
     `starMatrix_transpose_mul_self_eq_dual_lapMatrix`), connectedness of `dualGraph`, and exact
     rank formulas `Λ.rank = N_L - 1` and `Σ.rank = N_S - 1`.
2. **Quasi-Helmholtz Projectors, Discrete Hodge Rank Formula, and 3D Benchmarks** (`Projectors.lean`):
   - Primal and dual quasi-Helmholtz projectors (`starProjector`, `primalLoopHarmonicProjector`,
     `dualLoopProjector`, `dualStarHarmonicProjector`, `harmonicProjector`), Moore–Penrose
     range-projector characterizations, symmetry, idempotency, positive semidefiniteness, mutual
     annihilation, and three-way discrete Helmholtz–Hodge decomposition
     (`discreteHelmholtz_decomposition_eq`, `exists_discreteHelmholtz_decomposition`).
   - Topological discrete Hodge rank theorem `rank_loop_add_rank_star_add_rank_harmonic_of_ortho`,
     Euler-characteristic formula `OrientedSurfaceMesh.rank_harmonicProjector_eq_two_sub_eulerChar`
     (`= 2 - χ(M)`), vanishing of `harmonicProjector` on sphere triangulations
     (`harmonicProjector_eq_zero_of_isSphereTriangulation`), and concrete verified 3D meshes:
     `tetrahedronMesh` (`N = 6`, `χ = 2`), `octahedronMesh` (`N = 12`, `χ = 2`, dual Laplacian
     eigenvalues `![6, 4, 4, 4, 2, 2, 2, 0]`), and `torusMesh` (`N = 21`, `χ = 0`, harmonic rank
     `2`).
3. **Laplacian Filtered Loop–Star Bases and Quasi-Helmholtz Filters** (`FilteredLoopStar.lean`):
   - Nonincreasing Gram eigenvalues (`gramEigenvalues`), truncated Gram/Laplacian operators
     `(Xᵀ * X)_n` (`filteredGram`), spectral-gap eigenbasis independence
     (`filteredGram_eq_of_orthogonal_diag_of_gap`), Moore–Penrose pseudoinverse formula
     (`pinv_filteredGram`), min-index product law `(Xᵀ * X)_n * (Xᵀ * X)_m = ((Xᵀ * X)_{min n m})^2`
     (`filteredGram_mul_filteredGram`), filtered Loop–Star bases `X_n` (`filteredLoopStar`),
     orthogonality preservation `Σ_nᵀ * Λ_m = 0`, disjoint-band orthogonality
     (`filteredLoopStar_sub_transpose_mul_sub_eq_zero`), and exact rank formula
     `(filteredLoopStar X n).rank = X.rank - (N_x - n)` (`rank_filteredLoopStar`).
   - Primal and dual Gram-normalized Loop–Star operators (`normalizedEFIE`, `primalNormStar`,
     `primalNormLoop`, `dualNormStar`, `dualNormLoop`), standard and normalized quasi-Helmholtz
     filters (`starFilter`, `primalLoopHarmonicFilter`, `dualLoopFilter`, `dualStarHarmonicFilter`,
     `filters_eq_of_rank_sum`), idempotency, min-index product laws, disjoint-band orthogonality,
     Appendix A normalized decomposition and simply-connected complementarity
     (`primalNorm_decomposition_of_rank_sum`, `primalNormComplementarity_of_rank_sum`,
     `dualNormComplementarity_of_rank_sum`), and explicit filter hierarchy on `octahedronMesh`
     (`octahedronMesh_starFilter_ranks`).
4. **SVD-Free Butterworth and Chebyshev Matrix Filtering Algorithms** (`FilteringAlgorithms.lean`):
   - Scalar and symmetric positive-semidefinite matrix Butterworth filters (`butterworthScalar`,
     `butterworthMatrix`), entrywise convergence `(Xᵀ * X) f_{m, x_c}(Xᵀ * X) → (Xᵀ * X)_n` as
     `m → ∞` across a spectral gap (`tendsto_butterworthMatrix_gram`), complex $m$-th roots of `-1`
     product factorization (`butterworthRoot`, `prod_sub_butterworthRoot`,
     `butterworthMatrixComplex_eq_prod_inv`, `butterworthMatrixComplex_gram_eq_prod_inv`), entrywise
     convergence of the factorized product (`tendsto_butterworthFactorized_gram`), and Chebyshev
     first-kind polynomial matrix filters with $L^2$-operator-norm error bounds
     (`chebyshevMatrixTerm`, `chebyshevMatrixTerm_add_two`, `chebyshevMatrixFilter`,
     `chebyshevMatrixFilter_gram_eq_spectral`,
     `chebyshevMatrixFilter_gram_opNorm_sub_butterworth_le`).
5. **Telescoping EFIE Preconditioners and Multi-Scale Decoupling** (`Preconditioning.lean`):
   - Singular-matrix spectral condition number `pseudoCond A = ‖A‖ * ‖A.pinv‖` in the $L^2$-operator
     norm (`Matrix.Norms.L2Operator`), `pseudoCond_one`, and two-sided unitary conjugation invariance
     (`pseudoCond_unitary_conj`).
   - Normalized scalar-potential factorization (`normalizedEFIE_efieScalarPotential`), pseudoinverse
     compression (`efieScalarPotential_pinv_compression`), and additional-Laplacian fractional power
     identity (`additional_laplacian_rpow_identity`).
   - Logarithmic eigenvalue staircase (`logSampleIndex`, `logSampledEigenvalues`,
     `logSampledEigenvalues_le`), telescoping band decompositions (`filteredBasisPrecond_eq_spectral`,
     `filteredProjectorPrecond_eq_spectral`), full block-basis and projector EFIE preconditioners
     (`efieWaveletPrecond`, `efieWaveletPrecond_transpose_mul_efieImpedance_mul`,
     `efieProjectorPrecond`, `efieProjectorPrecond_mul_efieImpedance_mul_self`), Section VII
     unit-operator-norm scaled preconditioners (`normScaledProjectorPrecond`,
     `normScaledBand_opNorm_eq_one`), and end-to-end mesh instantiation
     (`OrientedSurfaceMesh.efieProjectorPrecond_decoupling`).
6. **Full SVD, Spectral Preconditioning Bounds, Low-Frequency Limits, and Torus Witness** (`SVDConditioning.lean`, `SpectralPreconditioning.lean`):
   - Rectangular SVD factorization `X = U_X * S_X * V_Xᵀ` (`leftSingularUnitary`,
     `singularValueMatrix`, `eq_leftSingularUnitary_mul_singularValueMatrix_mul_transpose`) and
     Section VI.B SVD-to-projector reductions (`svd_projector_exponent_reduction`,
     `filteredProjectorPrecond_eq_svd`).
   - Isometric `pseudoCond` invariance (`pseudoCond_isometry_conj`), diagonal-scaling condition
     bounds (`pseudoCond_diagonal_conj_le`), and explicit Section VI condition-number bounds
     (`pseudoCond_logStarPrecondOp_le`, `pseudoCond_filteredBasisPrecond_Th_le`,
     `pseudoCond_filteredBasisPrecond_Ts_le`, `pseudoCond_filteredProjectorPrecond_Th_le`,
     `pseudoCond_filteredProjectorPrecond_Ts_le`) relative to `stdStarPrecondOp` and
     `stdLoopPrecondOp`, together with the sharp $\beta = 2$ ratio on `octahedronMesh`
     (`octahedronMesh_logSampled_ratio_two`).
   - Low-frequency ($k \to 0^+$) static limits for both full EFIE preconditioners
     (`tendsto_efieWaveletPrecond_lowFreq`, `pseudoCond_efieWaveletStaticLimit_le`,
     `tendsto_efieProjectorPrecond_lowFreq`), and joint non-vacuity instantiation on the genus-1
     3D Császár torus `torusMesh` (`torusMesh_joint_helmholtz_filter_precond_witness`).

### Scope Notes

- In Section VI, continuous boundary-element Sobolev Calderón spectral-equivalence bounds on smooth
  surfaces $\Gamma \subset \mathbb{R}^3$ cited without proof from Nédélec (2001) and O'Neil (2018)
  enter via the condition numbers of the standard Laplacian-preconditioned operators
  `stdStarPrecondOp` and `stdLoopPrecondOp`; every matrix reduction from those standard operators to
  the logarithmically sampled, filtered-basis, quasi-Helmholtz filter, and low-frequency static EFIE
  preconditioners is formalized under standard Lean axioms. Section II.B (`LapFiltersTAP.tex`, line
  606) omits explicit Buffa–Christiansen / Chen–Wilton dual basis formulas and accesses dual
  discretizations via positive-definite dual Gram matrices (`dualNormLoop`, `dualNormStar`), and
  Section VIII reports empirical floating-point BEM plots.

---

## Section-to-Module Mapping

| Paper Section (`LapFiltersTAP.tex`) | Lean Module | Key Declarations |
|---|---|---|
| Section II.A–C | `Papers/arxiv_2211_07704/Background.lean` | `OrientedSurfaceMesh`, `rwgBasis`, `patchBasis`, `pyramidBasis`, `rwgGramMatrix_posDef`, `efieImpedance`, `efieScalarPotential`, `starMatrix_transpose_mul_loopMatrix`, `starMatrix_transpose_mul_self_eq_dual_lapMatrix` |
| Section II.D | `Papers/arxiv_2211_07704/Projectors.lean` | `starProjector`, `dualLoopProjector`, `harmonicProjector`, `discreteHelmholtz_decomposition_eq`, `rank_loop_add_rank_star_add_rank_harmonic_of_ortho`, `OrientedSurfaceMesh.rank_harmonicProjector_eq_two_sub_eulerChar`, `tetrahedronMesh`, `octahedronMesh`, `torusMesh` |
| Section III | `Papers/arxiv_2211_07704/FilteredLoopStar.lean`, `Papers/arxiv_2211_07704/SVDConditioning.lean` | `leftSingularUnitary`, `singularValueMatrix`, `eq_leftSingularUnitary_mul_singularValueMatrix_mul_transpose`, `gramEigenvalues`, `filteredSingularDiag`, `filteredGram`, `filteredGram_mul_filteredGram`, `filteredLoopStar`, `filteredLoopStar_transpose_mul_of_ortho`, `rank_filteredLoopStar`, `primalNormStar`, `primalNormLoop`, `dualNormStar`, `dualNormLoop` |
| Section IV & Appendix A | `Papers/arxiv_2211_07704/FilteredLoopStar.lean` | `starFilter`, `dualLoopFilter`, `primalLoopHarmonicFilter`, `dualStarHarmonicFilter`, `filters_eq_of_rank_sum`, `rank_starFilter`, `primalNorm_decomposition_of_rank_sum`, `primalNormComplementarity_of_rank_sum`, `dualNormComplementarity_of_rank_sum`, `octahedronMesh_starFilter_ranks` |
| Section V | `Papers/arxiv_2211_07704/FilteringAlgorithms.lean` | `butterworthScalar`, `butterworthMatrix`, `tendsto_butterworthMatrix_gram`, `butterworthRoot`, `butterworthMatrixComplex_gram_eq_prod_inv`, `tendsto_butterworthFactorized_gram`, `chebyshevMatrixTerm`, `chebyshevMatrixFilter`, `chebyshevMatrixFilter_gram_opNorm_sub_butterworth_le` |
| Sections VI & VII | `Papers/arxiv_2211_07704/Preconditioning.lean`, `Papers/arxiv_2211_07704/SVDConditioning.lean`, `Papers/arxiv_2211_07704/SpectralPreconditioning.lean` | `pseudoCond`, `pseudoCond_isometry_conj`, `additional_laplacian_rpow_identity`, `normalizedEFIE_efieScalarPotential`, `filteredBasisPrecond_eq_spectral`, `filteredProjectorPrecond_eq_spectral`, `svd_projector_exponent_reduction`, `pseudoCond_logStarPrecondOp_le`, `pseudoCond_filteredBasisPrecond_Th_le`, `pseudoCond_filteredBasisPrecond_Ts_le`, `pseudoCond_filteredProjectorPrecond_Th_le`, `pseudoCond_filteredProjectorPrecond_Ts_le`, `tendsto_efieWaveletPrecond_lowFreq`, `pseudoCond_efieWaveletStaticLimit_le`, `tendsto_efieProjectorPrecond_lowFreq`, `normScaledProjectorPrecond`, `normScaledBand_opNorm_eq_one`, `torusMesh_joint_helmholtz_filter_precond_witness` |

See `README.md` (`## Formalization Notes`) for documented minor indexing/cutoff statement discrepancies in
`arXiv:2211.07704v1` and their compiling Lean counterexamples and repaired theorems.
