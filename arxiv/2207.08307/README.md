# An Efficient Randomized Fixed-Precision Algorithm for Tensor Singular Value Decomposition

> This formalization is of v11 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, algorithms, decomposition theorems, and
error-recurrence identities from `arXiv:2207.08307v11` (updated 2024-04-08), verified under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record minor statement discrepancies and notational conventions encountered when
formalizing Salman Ahmadi-Asl, *"An Efficient Randomized Fixed-Precision Algorithm for Tensor
Singular Value Decomposition"*, `arXiv:2207.08307v11` (`main.tex`).

### Notes

#### 1. Section IV, Theorem 2: Left (Partial) Orthogonality of Rectangular $\underline{\mathbf{Q}}$

- **Compiled statement (`arXiv:2207.08307v11`)**: Theorem 2 states that for a given tensor
  $\underline{\mathbf{X}} \in \mathbb{R}^{I_1 \times I_2 \times I_3}$, an orthogonal tensor
  $\underline{\mathbf{Q}} \in \mathbb{R}^{I_1 \times R \times I_3}$ ($R < I_2$), and
  $\underline{\mathbf{B}} = \underline{\mathbf{Q}}^T * \underline{\mathbf{X}} \in
  \mathbb{R}^{R \times I_2 \times I_3}$,
  $$\|\underline{\mathbf{X}} - \underline{\mathbf{Q}} * \underline{\mathbf{B}}\|_F^2 =
    \|\underline{\mathbf{X}}\|_F^2 - \|\underline{\mathbf{B}}\|_F^2.$$
- **Note**: Section II, Definition 5 defines orthogonality only for square first/second modes via
  the two-sided condition $\underline{\mathbf{Q}}^T * \underline{\mathbf{Q}} =
  \underline{\mathbf{Q}} * \underline{\mathbf{Q}}^T = \underline{\mathbf{I}}$. When $R < I_1$ and
  $I_3 \ge 1$, no rectangular tensor $\underline{\mathbf{Q}} \in
  \mathbb{R}^{I_1 \times R \times I_3}$ can satisfy $\underline{\mathbf{Q}} *
  \underline{\mathbf{Q}}^T = \underline{\mathbf{I}}_{I_1}$ (and when $R = I_1$, two-sided
  orthogonality gives $\underline{\mathbf{Q}} * \underline{\mathbf{B}} = \underline{\mathbf{X}}$,
  reducing both sides to $0$). As shown in the paper's proof, the intended condition on rectangular
  $\underline{\mathbf{Q}} \in \mathbb{R}^{I_1 \times R \times I_3}$ is left (partial) orthogonality
  $\underline{\mathbf{Q}}^T * \underline{\mathbf{Q}} = \underline{\mathbf{I}}_R$, and the bound
  $R < I_2$ is not needed.
- **Lean counterexample & amended theorem**:
  - `Papers.arxiv_2207_08307.not_tProd_transposeTensor_eq_idTensor_of_lt` and
    `Papers.arxiv_2207_08307.not_exists_twoSided_orthogonal_rect` (`FixedPrecision.lean`) prove on
    concrete $3 \times 2 \times 3$ tensors ($R = 2 < I_1 = I_2 = 3$, $I_3 = 3$) that two-sided
    orthogonality is uninhabited, while
    `Papers.arxiv_2207_08307.tubalFrobNorm_sub_tProd_proj_sq_of_isOrthogonalTensor` shows that
    square two-sided orthogonality forces zero residual.
  - `Papers.arxiv_2207_08307.tubalFrobNorm_sub_tProd_proj_sq` and
    `Papers.arxiv_2207_08307.tubalFrobNorm_sub_tProd_proj_sq_of_eq` (`FixedPrecision.lean`) prove
    the Pythagorean residual identity for every partially orthogonal
    $\underline{\mathbf{Q}} \in \mathbb{R}^{I_1 \times R \times I_3}$ without restricting $R$, and
    `Papers.arxiv_2207_08307.exists_strict_tubal_residual_witness_3x2x3` exhibits a $3 \times 2
    \times 3$ witness with $0 < \|\underline{\mathbf{X}} - \underline{\mathbf{Q}} *
    \underline{\mathbf{B}}\|_F^2 < \|\underline{\mathbf{X}}\|_F^2$.

#### 2. Section IV, Theorem 3: Cumulative Block-Column Bound $i \cdot b \le I_1$

- **Compiled statement (`arXiv:2207.08307v11`)**: Theorem 3 states that after the $i$-th iteration of
  Algorithm 4,
  $$E_i = E_{i - 1} - \|\underline{\mathbf{B}}^{(i)}\|_F^2, \qquad i = 1, 2, \dots,$$
  where $E_i = \|\underline{\mathbf{X}} - \underline{\mathbf{Q}}_i * \underline{\mathbf{B}}_i\|_F^2$
  for $\underline{\mathbf{Q}}_i = [\underline{\mathbf{Q}}^{(1)}, \dots, \underline{\mathbf{Q}}^{(i)}]$
  and $\underline{\mathbf{B}}_i = [\underline{\mathbf{B}}^{(1)}; \dots; \underline{\mathbf{B}}^{(i)}]$.
- **Note**: The proof applies Theorem 2 to the concatenated tensor
  $\underline{\mathbf{Q}}_i \in \mathbb{R}^{I_1 \times (i b) \times I_3}$, which requires
  $\underline{\mathbf{Q}}_i^T * \underline{\mathbf{Q}}_i = \underline{\mathbf{I}}_{i b}$ (each block
  is partially orthogonal and distinct blocks are mutually t-orthogonal). Because each Fourier
  frontal slice $\widehat{\underline{\mathbf{Q}}}_i(:, :, k) \in \mathbb{C}^{I_1 \times (i b)}$ can
  have $i \cdot b$ orthonormal columns in $\mathbb{C}^{I_1}$ only when $i \cdot b \le I_1$, the
  recurrence cannot hold once $i \cdot b > I_1$ (for example, when $b$ does not divide $I_1$ and a
  small tolerance $\varepsilon$ has not yet stopped the loop at step $i - 1$). In addition, if a
  projected block on Line 9 of Algorithm 4 has a rank-deficient Fourier slice, completing its thin
  QR factor to $b$ orthonormal columns requires choosing the completion in the orthogonal complement
  of the previous blocks (`algOrthCompl`; when every Fourier slice has full column rank $b$, any
  thin t-QR factor is automatically t-orthogonal to previous blocks by
  `tProd_transposeTensor_eq_zero_of_fullRank`).
- **Lean counterexample & amended theorem**:
  - `Papers.arxiv_2207_08307.not_algRR_residual_recurrence_of_lt_mul` (`FixedPrecision.lean`)
    proves for $\underline{\mathbf{X}} = \underline{\mathbf{I}} \in \mathbb{R}^{3 \times 3 \times 3}$
    with $b = 2 < \min(I_1, I_2)$ and $\varepsilon = 1/2$ that at step $i = 1$ every partially
    orthogonal block $\underline{\mathbf{Q}}^{(1)} \in \mathbb{R}^{3 \times 2 \times 3}$ leaves
    $E_1 = 1 \ge \varepsilon^2 = 1/4$ (so Algorithm 4 proceeds to $i = 2$, where $i \cdot b = 4 >
    I_1 = 3$), and at $i = 2$ *no* partially orthogonal blocks $\underline{\mathbf{Q}}^{(1)},
    \underline{\mathbf{Q}}^{(2)} \in \mathbb{R}^{3 \times 2 \times 3}$ satisfy
    $\|\underline{\mathbf{X}} - \underline{\mathbf{Q}}_2 * \underline{\mathbf{B}}_2\|_F^2 =
    E_1 - \|\underline{\mathbf{B}}^{(2)}\|_F^2$.
  - `Papers.arxiv_2207_08307.algRR_residual_recurrence_of_orthogonalBlocks`,
    `Papers.arxiv_2207_08307.algRRIterate_residual_recurrence`, and
    `Papers.arxiv_2207_08307.algRRIterate_E_succ` (`FixedPrecision.lean`) prove the full invariant
    and recurrence for all steps $i$ satisfying $i \cdot b \le I_1$ (with $b \le I_2$ when $q \ge 1$
    so the intermediate economy t-QR of $\underline{\mathbf{X}}^T * \underline{\mathbf{Q}}^{(i)}$ is
    well-dimensioned).

#### 3. Section III, Subspace Power Iteration (Eq. (4)): Transpose Symmetry $\underline{\mathbf{S}}^T = \underline{\mathbf{S}}$ for General f-Diagonal Factorizations

- **Compiled statement (`arXiv:2207.08307v11`)**: Substituting Eq. (4)
  ($\underline{\mathbf{X}} = \underline{\mathbf{U}} * \underline{\mathbf{S}} *
  \underline{\mathbf{V}}^T$ with orthogonal $\underline{\mathbf{U}}, \underline{\mathbf{V}}$ and
  f-diagonal $\underline{\mathbf{S}}$) into
  $\underline{\mathbf{Y}} = (\underline{\mathbf{X}} * \underline{\mathbf{X}}^T)^q *
  \underline{\mathbf{X}}$ yields $\underline{\mathbf{Y}} = \underline{\mathbf{U}} *
  \underline{\mathbf{S}}^{2q + 1} * \underline{\mathbf{V}}^T$.
- **Note**: For the canonical Algorithm 2 t-SVD (`truncatedTSVDFactors`), every Fourier slice
  of $\underline{\mathbf{S}}$ is real diagonal, so $\underline{\mathbf{S}}^T =
  \underline{\mathbf{S}}$ holds automatically (`transposeTensor_S_truncatedTSVDFactors`) and the
  identity holds without extra assumptions. However, under the abstract characterization in Eq. (4)
  where $\underline{\mathbf{S}}$ is merely an arbitrary f-diagonal tensor,
  $(\underline{\mathbf{X}} * \underline{\mathbf{X}}^T)^q * \underline{\mathbf{X}}$ equals
  $\underline{\mathbf{U}} * (\underline{\mathbf{S}} * \underline{\mathbf{S}}^T)^q *
  \underline{\mathbf{S}} * \underline{\mathbf{V}}^T$ and simplifies to
  $\underline{\mathbf{U}} * \underline{\mathbf{S}}^{2q + 1} * \underline{\mathbf{V}}^T$ only when
  $\underline{\mathbf{S}}^T = \underline{\mathbf{S}}$ (i.e., real Fourier tubes).
- **Lean counterexample & amended theorems**:
  - `Papers.arxiv_2207_08307.not_powerIterTensor_eq_odd_pow_of_asymmetric_fdiag`
    (`TubalDecompositions.lean`) exhibits a $1 \times 1 \times 3$ compact t-SVD with f-diagonal
    $\underline{\mathbf{S}}$ ($\underline{\mathbf{S}}^T \ne \underline{\mathbf{S}}$) for which
    $(\underline{\mathbf{X}} * \underline{\mathbf{X}}^T)^1 * \underline{\mathbf{X}} \ne
    \underline{\mathbf{U}} * \underline{\mathbf{S}}^3 * \underline{\mathbf{V}}^T$.
  - `Papers.arxiv_2207_08307.powerIterTensor_eq_truncatedTSVDFactors` proves the odd-power formula
    unconditionally for Algorithm 2's t-SVD, `Papers.arxiv_2207_08307.powerIterTensor_eq_of_isCompactTSVD`
    proves it for any compact t-SVD satisfying `transposeTensor S = S`, and
    `Papers.arxiv_2207_08307.powerIterTensor_eq_general_of_isCompactTSVD` proves the general
    $(\underline{\mathbf{S}} * \underline{\mathbf{S}}^T)^q * \underline{\mathbf{S}}$ identity.

### Notational Clarifications

- **Section III, Eq. (4) vs. Algorithm 2**: Following Eq. (4), the text writes
  $\underline{\mathbf{V}} \in \mathbb{R}^{R \times I_2 \times I_3}$ alongside
  $\underline{\mathbf{X}} \approx \underline{\mathbf{U}} * \underline{\mathbf{S}} *
  \underline{\mathbf{V}}^T$, whereas Algorithm 2 specifies the conforming dimension
  $\underline{\mathbf{V}}_R \in \mathbb{R}^{I_2 \times R \times I_3}$ so that
  $\underline{\mathbf{V}}_R^T \in \mathbb{R}^{R \times I_2 \times I_3}$. `IsCompactTSVD` and
  `truncatedTSVDFactors` (`TubalDecompositions.lean`) follow Algorithm 2's $I_2 \times R \times I_3$
  convention.
- **Section II, Definition 8 & Section III, Lemma 1**: `IsLinearAdjoint` (`Preliminaries.lean`)
  follows Definition 8 directly, and `tubalInner_tProd_left` / `adjoint_tProdLeftEuclideanMap` prove
  Lemma 1 for general rectangular $\underline{\mathbf{Q}} \in \mathbb{R}^{I_1 \times R \times I_3}$
  as well as square endomorphisms (`tubalInner_tProd_left_end`).

## Source & Attribution

- **Title**: *An Efficient Randomized Fixed-Precision Algorithm for Tensor Singular Value Decomposition*
- **Author(s)**: Salman Ahmadi-Asl
- **Copyright**: Copyright © 2022 Salman Ahmadi-Asl (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.08307 (`arXiv:2207.08307v11`, submitted 2022-07-17, updated 2024-04-08); arXiv math.NA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations in `Papers.arxiv_2207_08307` are proved under standard Lean axioms only (zero
custom axioms or external megatheorems).

- **Covered in full**:
  - **Section II (`Preliminaries`)**: third-order real and complex tubal tensor carriers,
    frontal/lateral/horizontal slices and mode-3 tubes, mode-1 and mode-2 block concatenations
    ($\boxplus_1$, $\boxplus_2$), tensor inner product and Frobenius norm (Definition 1),
    block-circulant unfolding and the t-product (Definition 2, Eq. (1)), discrete Fourier transform
    diagonalization of block-circulant matrices and half-spectrum $\lceil (I_3 + 1) / 2 \rceil$
    conjugate-symmetry reduction (Algorithm 1, Eqs. (2)–(3)), tensor transpose, identity,
    orthogonal, partially orthogonal, f-diagonal, and first-slice i.i.d. Gaussian random tensors
    (Definitions 3–7), linear operator adjoints (Definition 8), and the left t-product adjoint and
    Frobenius norm preservation theorems (Section III, Lemma 1, Eq. (9)).
  - **Section III (`TubalDecompositions`)**: nonzero tube count and Kilmer–Martin tubal rank with
    variational characterizations, full and truncated t-SVD with half-spectrum conjugate-symmetry
    recovery (Eqs. (4)–(6), Algorithm 2), exact Fourier singular-value tail residual formula and
    the Kilmer–Martin Eckart–Young best low-tubal-rank approximation theorem, full and economy
    tubal QR (`tubalOrth`) with $I_3 = 1$ reductions to classical matrix SVD and QR (Eq. (7)),
    two-stage compressed t-SVD lifting and Pythagorean error decomposition (Eq. (8)), and subspace
    power iteration $(\underline{\mathbf{X}} * \underline{\mathbf{X}}^T)^q * \underline{\mathbf{X}}$.
  - **Sections IV–VI (`FixedPrecision`)**: blocked matrix `randQB` residual recurrence and
    Martinsson–Voronin column-space equivalence (Eqs. (10)–(12), Algorithm 3), the Pythagorean tubal
    residual formula (Theorem 2), conjugate-symmetric subspace-aware thin tubal QR (`algOrth`,
    `algOrthCompl`), stabilized power-iterated randomized fixed-precision block updates
    (Algorithm 4) and incremental squared-residual recurrence (Theorem 3), horizontal-slice rank
    selection and two-stage compact t-SVD recovery (Algorithm 5), sketching vs deterministic
    complexity comparison and compression ratio (Sections V–VI), synthetic polynomial/exponential
    singular-value decay and noisy benchmark tensors (Example 1), and synthetic Hilbert-type
    third-order benchmark tensors (Example 2), together with multidimensional witnesses verifying
    joint satisfiability of all algorithmic hypotheses.
- **Empirical simulation boundary**: Section VI reports laptop wall-clock execution times and visual
  image reconstructions on external image datasets (Yale B in Example 3 and COIL-100 in Example 4).
  Those empirical runtime benchmarks and external image files are experimental evaluations rather
  than mathematical statements and are outside formal theorem scope; the mathematical benchmark
  tensor constructors, noise-norm identity, and compression-ratio formulas from Section VI are
  formalized.

## Section-to-Module Mapping

| Paper section (`arXiv:2207.08307v11`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| Section II (Preliminaries): slices, tubes, $\boxplus_1$, $\boxplus_2$, Defs. 1–2, Eq. (1), Alg. 1, Eqs. (2)–(3) | `Papers/arxiv_2207_08307/Preliminaries.lean` | `TubalTensor`, `frontalSlice`, `lateralSlice`, `horizontalSlice`, `rowSlice`, `tube`, `concatMode1`, `concatMode2`, `tubalInner`, `tubalFrobNorm`, `circTensor`, `tProd`, `fftTensor`, `tProdFFT_eq_tProd`, `tProdHalfSpectrum_eq_tProd` |
| Section II, Defs. 3–8 & Section III, Lemma 1, Eq. (9) | `Papers/arxiv_2207_08307/Preliminaries.lean` | `transposeTensor`, `idTensor`, `IsOrthogonalTensor`, `IsPartiallyOrthogonalTensor`, `IsFDiagonalTensor`, `IsRandomTubalTensor`, `isRandomTubalTensor_firstSliceRandomTensor`, `IsLinearAdjoint`, `tubalInner_tProd_left`, `adjoint_tProdLeftEuclideanMap`, `tubalFrobNorm_tProd_of_isPartiallyOrthogonalTensor` |
| Section III (t-SVD and t-QR): tubal rank, t-SVD, Alg. 2, Eqs. (4)–(6), Eckart–Young optimality | `Papers/arxiv_2207_08307/TubalDecompositions.lean` | `nonzeroTubeCount`, `tubalRank`, `isLeast_nonzeroTubeCount_factorization`, `IsFullTSVD`, `IsCompactTSVD`, `fullTSVDFactors`, `truncatedTSVDFactors`, `truncatedTSVD`, `isCompactTSVD_truncatedTSVDFactors`, `truncatedTSVDFactors_halfSpectrum_conj`, `mul_tubalFrobNorm_sub_truncatedTSVD_sq`, `tubalFrobNorm_sub_truncatedTSVD_le` |
| Section III: t-QR, `orth`, $I_3 = 1$ matrix specialization (Eq. (7)), compressed t-SVD (Eq. (8)), power iteration | `Papers/arxiv_2207_08307/TubalDecompositions.lean` | `IsFullTQR`, `IsThinTQR`, `fullTQRFactors`, `thinTQRFactors`, `tubalOrth`, `isThinTQR_fin_one_iff`, `isFullTSVD_fin_one_iff`, `isCompactTSVD_tProd_left`, `tubalFrobNorm_sub_compressed_tsvd_sq`, `powerIterTensor`, `powerIterTensor_eq_truncatedTSVDFactors`, `singularValues_fftTensor_powerIterTensor` |
| Section IV (Proposed approach): blocked matrix `randQB` (Eqs. (10)–(12), Alg. 3) & Theorem 2 | `Papers/arxiv_2207_08307/FixedPrecision.lean` | `matrixRandQBResidual`, `matrixRandQBResidual_eq_sub`, `frobenius_norm_sub_concatMatrixCols_mul_sq`, `range_concatMatrixCols_eq_range_mul_concatMatrixCols`, `tubalFrobNorm_sub_tProd_proj_sq`, `tubalFrobNorm_sub_tProd_proj_sq_of_eq` |
| Section IV: Alg. 4, Theorem 3, Alg. 5, two-stage recovery | `Papers/arxiv_2207_08307/FixedPrecision.lean` | `algOrth`, `algOrthCompl`, `algPowerIter`, `algRRStep`, `algRRIterate`, `algRR_residual_recurrence_of_orthogonalBlocks`, `algRRIterate_residual_recurrence`, `algRRIterate_E_succ`, `preciseTubalRankJ`, `preciseTubalRank_spec`, `exists_isCompactTSVD_of_fixedPrecision` |
| Sections V & VI (Complexity & Simulations, Examples 1–2) | `Papers/arxiv_2207_08307/FixedPrecision.lean` | `compressionRatio`, `randomized_sketch_cost_lt_deterministic`, `fastPolyDecayMiddleTensor`, `fastExpDecayMiddleTensor`, `noisySyntheticTensor`, `tubalFrobNorm_noisySyntheticTensor_sub`, `hilbertTubalTensor`, `sqrtHilbertTubalTensor`, `fixedPrecision_intended_domain_witness_4x3x3` |

See `## Formalization Notes` for statement discrepancies and formalization notes on
`arXiv:2207.08307v11`.
