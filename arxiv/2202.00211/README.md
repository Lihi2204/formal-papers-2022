# GNNRank: Learning Global Rankings from Pairwise Comparisons via Directed Graph Neural Networks

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, algorithms, and convergence guarantees in **arXiv:2202.00211v3**.

## Formalization Notes

The notes below record three statement discrepancies identified in the compiled LaTeX source (`ICML_arxiv_v2.tex`) of **arXiv:2202.00211v3** (*"GNNRank: Learning Global Rankings from Pairwise Comparisons via Directed Graph Neural Networks"* by Yixuan He, Quan Gan, David Wipf, Gesine Reinert, Junchi Yan, and Mihai Cucuringu), together with compiling Lean 4 counterexamples and sharp amended formulations.

---

### 1. Appendix B: Off-by-one denominator in the piecewise formula for $\mathbf{R}_k$

#### Source statement (`arXiv:2202.00211v3`)
In Appendix B (*Details on Finding $\mathbf{Q}$ for Proximal Gradient Steps*), the paper defines $\mathbf{R} = \mathbf{Q}^\top = \mathbf{R}_{n-1}\mathbf{R}_{n-2}\cdots\mathbf{R}_1$ as a product of $n - 1$ Givens rotations on adjacent axes $(k, k+1)$ ($1 \le k \le n - 1$), and prints the piecewise entries of $\mathbf{R}_k$ as:
$$
\left[\mathbf{R}_k\right]_{ij} = \begin{cases}
\sqrt{\frac{1}{n - k}} & i = k, j = k \text{ or } i = k + 1, j = k + 1 \\
-\sqrt{\frac{n - k - 1}{n - k}} & i = k, j = k + 1 \\
\sqrt{\frac{n - k - 1}{n - k}} & i = k + 1, j = k \\
1 & i = j,\text{ and } i, j \ne k \text{ or } k + 1 \\
0 & \text{otherwise.}
\end{cases}
$$

#### Note
The radicand denominator in the piecewise display is shifted by $1$: it writes $n - k$ and $n - k - 1$ instead of $n - k + 1$ and $n - k$. For $k = 1$, the displayed piecewise formula gives $\sqrt{1 / (n - 1)}$ and $\sqrt{(n - 2)/(n - 1)}$ (which for $n = 2$, and more generally for $k = n - 1$, evaluates to $\sqrt{1/1} = 1$ and $\sqrt{0/1} = 0$, yielding the identity matrix $\mathbf{I}_n$ rather than a nontrivial Givens rotation), whereas the explicit matrix displays for $\mathbf{R}_1$ and $\mathbf{R}_2$ immediately below and the resulting upper-Hessenberg matrix $\mathbf{Q}$ use $\sqrt{1/n}$ and $\sqrt{(n - 1)/n}$ for $\mathbf{R}_1$, and in general $\sqrt{1/(n - k + 1)}$ and $\sqrt{(n - k)/(n - k + 1)}$ for $1 \le k \le n - 1$ (equivalently, $\sqrt{1/(n - k)}$ and $\sqrt{(n - k - 1)/(n - k)}$ in $0$-indexed $k \in \{0, \dots, n - 2\}$).

#### Lean counterexample & repair ([`Papers/arxiv_2202_00211/OrthogonalProjection.lean`](Papers/arxiv_2202_00211/OrthogonalProjection.lean))
- **Counterexample**: `Papers.arxiv_2202_00211.givensProductPrinted_fin_three_ne_transpose` proves at $n = 3$ that the literally printed piecewise formula (`givensProductPrinted 3`) has $(0, 0)$ entry $\sqrt{1/2}$ rather than $\sqrt{1/3}$, so `givensProductPrinted 3 ≠ (upperHessenbergOrtho 3)ᵀ`.
- **Formalized statement**: `Papers.arxiv_2202_00211.givensProduct_eq_transpose` proves that the index-aligned Givens rotations (`givensRotation`) satisfy `givensProduct n = (upperHessenbergOrtho n)ᵀ` for every $n \in \mathbb{N}$.

---

### 2. Appendix C (Eq. (8) and Lemma C.3): Missing $\frac{1}{2}$ factor in Eq. (8) relative to Lemma C.3

#### Source statement (`arXiv:2202.00211v3`)
In Appendix C, Eq. (8) states the auxiliary spherical quadratic problem as
$$
\min_{\mathbf{x}} \mathbf{x}^\top \mathbf{B}\mathbf{x} - \mathbf{b}^\top \mathbf{x} \quad \text{s.t.} \quad \|\mathbf{x}\|_2^2 = 1,
$$
and Lemma C.3 immediately below states that $\mathbf{x}_*$ is a stationary point of Eq. (8) if and only if $\mathbf{x}_* \in \mathcal{S}^{m-1}$ and there exists $\nu(\mathbf{x}_*)$ such that $\mathbf{r}_* = \mathbf{A}\mathbf{x}_* - \mathbf{b} = \nu(\mathbf{x}_*)\cdot\mathbf{x}_*$ (also writing $\mathbf{A}$ for $\mathbf{B}$).

#### Note
For the unscaled objective $f_0(\mathbf{x}) = \mathbf{x}^\top \mathbf{B}\mathbf{x} - \mathbf{b}^\top \mathbf{x}$ with symmetric $\mathbf{B}$, the Euclidean gradient is $\nabla f_0(\mathbf{x}) = 2\mathbf{B}\mathbf{x} - \mathbf{b}$, so first-order stationarity on $\mathcal{S}^{m-1}$ is $2\mathbf{B}\mathbf{x}_* - \mathbf{b} = \nu\mathbf{x}_*$, not $\mathbf{B}\mathbf{x}_* - \mathbf{b} = \nu\mathbf{x}_*$. The stationarity condition $\mathbf{B}\mathbf{x}_* - \mathbf{b} = \nu\mathbf{x}_*$ corresponds to the objective $\frac{1}{2}\mathbf{x}^\top \mathbf{B}\mathbf{x} - \mathbf{b}^\top \mathbf{x}$ (matching Vu et al., 2019, eq. (2)). Note that in the homogeneous case $\mathbf{b} = \mathbf{0}$ used for Eq. (7) in Theorems 3.1, C.1, and C.2, the two objectives differ only by a positive scalar factor of $2$ and share the same stationary points and strict local minimizers.

#### Lean counterexample & repair ([`Papers/arxiv_2202_00211/SphereQuadratic.lean`](Papers/arxiv_2202_00211/SphereQuadratic.lean))
- **Counterexample**: `Papers.arxiv_2202_00211.vuEq7_unscaled_not_stationary_counterexample` constructs $\mathbf{B} = \mathrm{diag}(1, 2)$, $\mathbf{b} = (1/\sqrt{2}, 3/\sqrt{2})^\top$, and $\mathbf{x}_* = (1/\sqrt{2}, 1/\sqrt{2})^\top \in \mathcal{S}^1$, proving that $\mathbf{x}_*$ is the strict global minimizer of $\mathbf{x}^\top\mathbf{B}\mathbf{x} - \mathbf{b}^\top\mathbf{x}$ on $\mathcal{S}^1$, yet $\mathbf{B}\mathbf{x}_* - \mathbf{b} = (0, -1/\sqrt{2})^\top$ is not a scalar multiple of $\mathbf{x}_*$.
- **Amended theorems**: `Papers.arxiv_2202_00211.sphereQuadObj` formalizes $\frac{1}{2}\langle \mathbf{x}, \mathbf{B}\mathbf{x}\rangle - \langle \mathbf{b}, \mathbf{x}\rangle$, and `Papers.arxiv_2202_00211.vuLemma1` / `Papers.arxiv_2202_00211.vuLemma1_of_isLocalExtrOn` prove the exact first-order stationarity equivalence $\mathbf{B}\mathbf{x}_* - \mathbf{b} = \nu\mathbf{x}_*$.

---

### 3. Appendix C (Lemma C.4 and Theorem C.5): Necessity of strict inequality $\nu(\mathbf{x}_*) < \lambda_{m-1}(\mathbf{x}_*)$ when $\mathbf{b} \ne \mathbf{0}$

#### Source statement (`arXiv:2202.00211v3`)
Lemma C.4 states that a stationary point $\mathbf{x}_*$ of Eq. (8) is a strict local minimum if and only if $\nu(\mathbf{x}_*) < \lambda_{m-1}(\mathbf{x}_*)$, where $\lambda_1(\mathbf{x}_*) \ge \dots \ge \lambda_{m-1}(\mathbf{x}_*)$ are the eigenvalues of $\mathbf{P}\mathbf{B}\mathbf{P}$ restricted to the tangent space $\{\mathbf{v} : \mathbf{x}_*^\top\mathbf{v} = 0\}$. Theorem C.5 repeats the characterization "$\mathbf{x}_*$ is a strict local minimum of Eq. (8), i.e. $\nu < \lambda_{m-1}$, if and only if there exists $\beta > 0$ such that Algorithm 1 [PGD] with step size $\alpha$ [$\beta$] converges locally uniformly to $\mathbf{x}_*$" (also printing $\alpha$ for $\beta$ in the statement of Theorem C.5).

#### Note
The strict inequality $\nu(\mathbf{x}_*) < \lambda_{m-1}(\mathbf{x}_*)$ is always sufficient for strict local minimality (and for locally uniform PGD convergence with $\beta(\lambda_1 + \nu) < 2$), and when $\mathbf{b} = \mathbf{0}$ it is also necessary (which is the homogeneous regime $\mathbf{b} = \mathbf{0}$ applied in Eq. (7) and Theorems 3.1, C.1, and C.2). However, for general $\mathbf{b} \ne \mathbf{0}$, strict local minimality only implies the non-strict inequality $\nu(\mathbf{x}_*) \le \lambda_{m-1}(\mathbf{x}_*)$: at the boundary $\nu(\mathbf{x}_*) = \lambda_{m-1}(\mathbf{x}_*)$, the second-order tangent term vanishes along the $\lambda_{m-1}$-eigenspace, while higher-order curvature from $-\mathbf{b}^\top \mathbf{x}$ on $\mathcal{S}^{m-1}$ can make $\mathbf{x}_*$ a strict local (and even strict global) minimizer. Similarly, in the converse of Theorem C.5 for general $\mathbf{b}$, locally uniform PGD convergence with $\beta\nu \ne 1$ implies $\beta\nu < 1$ and $\nu \le \lambda_{m-1}(\mathbf{x}_*)$, with exact equivalence $\nu < \lambda_{m-1}(\mathbf{x}_*)$ holding in the homogeneous case $\mathbf{b} = \mathbf{0}$.

#### Lean counterexample & repairs ([`Papers/arxiv_2202_00211/SphereQuadratic.lean`](Papers/arxiv_2202_00211/SphereQuadratic.lean), [`Papers/arxiv_2202_00211/PGDLocalRate.lean`](Papers/arxiv_2202_00211/PGDLocalRate.lean), [`Papers/arxiv_2202_00211/PGDConvergence.lean`](Papers/arxiv_2202_00211/PGDConvergence.lean))
- **Counterexample**: `Papers.arxiv_2202_00211.vuLemma2_inhomogeneous_boundary_counterexample` constructs $\mathbf{B} = \mathrm{diag}(0, -1)$, $\mathbf{b} = (1, 0)^\top$, and $\mathbf{x}_* = (1, 0)^\top \in \mathcal{S}^1$, proving that $\mathbf{B}\mathbf{x}_* - \mathbf{b} = (-1)\mathbf{x}_*$, $\nu(\mathbf{x}_*) = -1 = \lambda_1(\mathbf{x}_*)$, and $\mathbf{x}_*$ is the strict global (hence strict local) minimizer of `sphereQuadObj B b` on $\mathcal{S}^1$.
- **Amended theorems**:
  - General $\mathbf{b} \in \mathbb{R}^m$: `vuLemma2_strictLocalMin` (sufficiency of $\nu < \lambda_{m-1}$), `vuLemma2_localMin_nec` (necessity of $\nu \le \lambda_{m-1}$), `vuThm1_linearRate` & `vuThm1_locallyUniform` & `vuThm1_exists_stepSize` (sufficiency of $\nu < \lambda_{m-1}$ for locally uniform linear PGD convergence), and `vuThm1_nec` (necessity of $\beta\nu < 1$ and $\nu \le \lambda_{m-1}$ when $\beta\nu \ne 1$).
  - Homogeneous $\mathbf{b} = \mathbf{0}$: `vuLemma2_strictLocalMin_iff_of_homogeneous` and `vuThm1_iff_of_homogeneous` (where `vuThm1_iff_of_homogeneous` also carries the `β * ν ≠ 1` side condition, ruling out the `sphereProj 0 = e_1` discontinuity) establish the exact biconditional equivalences with $\nu < \lambda_{m-1}$ for $\mathbf{b} = \mathbf{0}$, which directly power `strictLocalMinOn_problem5_iff_spectral_gap`, `theoremC1_reduced`, and `theorem3_1_reduced` in [`Papers/arxiv_2202_00211/Convergence.lean`](Papers/arxiv_2202_00211/Convergence.lean).

## Source & Attribution

- **Title**: *GNNRank: Learning Global Rankings from Pairwise Comparisons via Directed Graph Neural Networks*
- **Author(s)**: Yixuan He, Quan Gan, David Wipf, Gesine Reinert, Junchi Yan, Mihai Cucuringu
- **Copyright**: Copyright © 2022 Yixuan He, Quan Gan, David Wipf, Gesine Reinert, Junchi Yan, Mihai Cucuringu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.00211 (`arXiv:2202.00211v3`); arXiv cs.LG (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:2202.00211v3` (`ICML_arxiv_v2.tex`).
- **Mathematical scope**: All mathematical definitions, constructions, algorithms, lemmas, and theorems in Section 3 (Sections 3.1–3.7, Equations (1)–(7), Figure 1, Algorithms 1–2, and Theorem 3.1) and Appendices B–C (Appendix B Givens factorization & fast multiplication, Theorem C.1, Theorem C.2, Eq. (8), Lemma C.3, Lemma C.4, and Theorem C.5) are formalized faithfully on canonical `Mathlib` and `PaperLib` types (`Matrix`, `Matrix.IsUpperHessenberg`, `Matrix.givensMatrix`, `Matrix.IsDisagreementBasis`, `EuclideanSpace ℝ`, `Equiv.Perm`, `InnerProductSpace`, `Module.End`, `Real.sigmoid`, `Real.relu`, `Optimization.IsStrictLocalMinOn`, `Equiv.Perm.kendallDist`, `ProbabilityTheory.kendallUStat`). Empirical dataset summary tables, benchmark comparisons, and hyperparameter sweeps in Section 4 (Tables 1–3) and Appendices D–I (Tables 4–23) are experimental evaluations outside the scope of formal theorem statements.

## Module Overview & Source Correspondence

The umbrella module [`Papers/arxiv_2202_00211.lean`](Papers/arxiv_2202_00211/) exports seven submodules under `namespace Papers.arxiv_2202_00211`:

| Source Section / Item (`arXiv:2202.00211v3`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| **Sections 3.1–3.2** (Pairwise comparison matrices & SerialRank connection) | [`Papers/arxiv_2202_00211/Losses.lean`](Papers/arxiv_2202_00211/Losses.lean) | `skewComparisonMatrix`, `nonzeroEntryCount`, `scoreDiffMatrix`, `signMatrix`, `binaryComparisonMatrix`, `serialRankSimilarity`, `serialRankSimilarity_isSymm`, `serialRankSimilarity_posSemidef`, `serialRankSimilarity_eq_count_formula` |
| **Section 3.3, Eqs. (1)–(4)** (Ranking upset losses & induced rankings) | [`Papers/arxiv_2202_00211/Losses.lean`](Papers/arxiv_2202_00211/Losses.lean) | `upsetNaiveLoss`, `normComparisonMatrix`, `scoreRatioMatrix`, `maskedScoreRatioMatrix`, `upsetRatioLoss`, `unitSphereScoreTransform`, `upsetMarginLoss`, `upsetSimpleLoss`, `IsInducedRanking`, `IsStrictInducedRanking`, `exists_isInducedRanking` |
| **Section 4.1** (Kendall tau rank correlation) | [`Papers/arxiv_2202_00211/Losses.lean`](Papers/arxiv_2202_00211/Losses.lean) | `permKendallTau`, `kendallUStat_perm_eq_permKendallTau` |
| **Section 3.4 & Appendix D** (Hermitian spectral node features & directed GNN encoders) | [`Papers/arxiv_2202_00211/Algorithm.lean`](Papers/arxiv_2202_00211/Algorithm.lean) | `hermitianSkewAdjacency`, `hermitianSkewAdjacency_isHermitian`, `hermitianSpectralFeatures`, `hermitianSpectralFeatures_pair_norm_sq`, `DigraphGNNEncoder`, `DIMPAWeights`, `dimpaEncoder`, `dimpaEncoder_direction_sensitive`, `InceptionBlockWeights`, `inceptionBlockEncoder` |
| **Section 3.5, Eq. (5)** (Gaussian RBF similarity, graph Laplacian & pretraining loss) | [`Papers/arxiv_2202_00211/Algorithm.lean`](Papers/arxiv_2202_00211/Algorithm.lean) | `nodeEmbedding`, `gaussianSimilarity`, `gaussianSimilarity_isSymm`, `gaussianSimilarity_mem_Ioc`, `graphLaplacian`, `graphLaplacian_isSymm`, `graphLaplacian_mulVec_one`, `graphLaplacian_posSemidef`, `similarityPretrainLoss` |
| **Section 3.5 & Appendix B** (Upper-Hessenberg orthogonal matrix $\mathbf{Q}$, Givens product & Eq. (7) reduction) | [`Papers/arxiv_2202_00211/OrthogonalProjection.lean`](Papers/arxiv_2202_00211/OrthogonalProjection.lean) | `upperHessenbergOrtho`, `upperHessenbergOrtho_isUpperHessenberg`, `upperHessenbergOrtho_eq_add`, `givensRotation`, `givensProduct`, `givensProduct_eq_transpose`, `reducedMatrix`, `charpoly_eq_X_mul_reducedMatrix_charpoly`, `reduceVec`, `liftVec`, `isometry_liftVec`, `isMinOn_reduceVec_iff`, `isLocalMinOn_reduceVec_iff`, `isStrictLocalMinOn_reduceVec_iff`, `eigenvector_reduceVec_iff` |
| **Section 3.6, Fig. 1, Algorithms 1 & 2** (Proximal gradient steps & GNNRank inference variants) | [`Papers/arxiv_2202_00211/Algorithm.lean`](Papers/arxiv_2202_00211/Algorithm.lean) | `zeroCenter`, `proximalInit`, `proximalLoop`, `proximalLoop_const_eq_pgdIter`, `proximalGradientSteps`, `proximalGradientSteps_mem_feasible`, `quadForm_proximalGradientSteps_antitone`, `GNNRankVariant`, `distScores`, `innerProductScores`, `gnnRankScores`, `exists_inducedRanking_gnnRankScores` |
| **Appendix C, Eq. (8), Lemma C.3 & Lemma C.4** (Spherical quadratic stationarity & second-order optimality) | [`Papers/arxiv_2202_00211/SphereQuadratic.lean`](Papers/arxiv_2202_00211/SphereQuadratic.lean) | `sphereProj`, `matrixOp`, `sphereQuadObj`, `IsSphereStationary`, `vuLemma1`, `vuLemma1_of_isLocalExtrOn`, `sphereTangentSubspace`, `tangentEigenvalues`, `tangent_rayleigh_sandwich`, `vuLemma2_strictLocalMin`, `vuLemma2_localMin_nec`, `vuLemma2_strictLocalMin_iff_of_homogeneous`, `vuLemma2_globalMin_iff` |
| **Appendix C, Theorem C.5 (forward linear rate)** (Spherical PGD local linear & locally uniform convergence) | [`Papers/arxiv_2202_00211/PGDLocalRate.lean`](Papers/arxiv_2202_00211/PGDLocalRate.lean) | `pgdStep`, `pgdIter`, `pgdContractionRate`, `pgdContractionRate_lt_one_iff`, `pgdTangentLinearMap`, `vuThm1_linearRate`, `LocallyUniformPGD`, `vuThm1_locallyUniform`, `vuThm1_exists_stepSize` |
| **Appendix C, Theorem C.5 (converse & equivalence)** (Cone-escape instability & homogeneous exact equivalence) | [`Papers/arxiv_2202_00211/PGDConvergence.lean`](Papers/arxiv_2202_00211/PGDConvergence.lean) | `vuThm1_nec`, `vuThm1_iff_of_homogeneous` |
| **Section 3.7 & Appendix C** (Laplacian spectral bounds, Theorem C.1, Theorem 3.1 / Theorem C.2 & concrete witness) | [`Papers/arxiv_2202_00211/Convergence.lean`](Papers/arxiv_2202_00211/Convergence.lean) | `graphLaplacian_quadForm_le`, `reducedMatrix_graphLaplacian_eig_mem_Icc`, `tangentEigenvalues_reducedMatrix_graphLaplacian_mem_Icc`, `strictLocalMinOn_problem5_iff_spectral_gap`, `pgdContractionRate_lt_one_of_strictLocalMinOn`, `theoremC1_reduced`, `theoremC1_proximalLoop`, `theoremC1_proximalGradientSteps`, `theorem3_1_reduced`, `theorem3_1_proximalLoop`, `theorem3_1_proximalGradientSteps`, `witness_theorem3_1_jointly_inhabited` |

## Intended-Domain Non-Vacuity

In [`Papers/arxiv_2202_00211/Convergence.lean`](Papers/arxiv_2202_00211/Convergence.lean), `witness_theorem3_1_jointly_inhabited` constructs an explicit 3-node graph with 1D embeddings $\mathbf{Z} = [-1, 0, 1]^\top$, Gaussian RBF similarity $\mathbf{S}$ ($\sigma = 1$), combinatorial graph Laplacian $\mathbf{L} = \mathbf{D} - \mathbf{S}$, unit Fiedler eigenvector $\mathbf{r}^* = \frac{1}{\sqrt{2}}(1, 0, -1)^\top$ with eigenvalue $\rho = e^{-1} + 2e^{-4} < 3e^{-1}$, and step size $\alpha = \frac{1}{10} \in (0, \frac{1}{8})$, proving that all hypotheses of Theorem 3.1 (`theorem3_1_proximalGradientSteps`) are jointly satisfied on a non-degenerate instance.
