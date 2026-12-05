# Contrastive and Non-Contrastive Self-Supervised Learning (`arXiv:2205.11508v1`)

This folder contains a faithful Lean 4 formalization of Randall Balestriero and Yann LeCun,
*Contrastive and Non-Contrastive Self-Supervised Learning Recover Global and Local Spectral Embedding
Methods* (`arXiv:2205.11508v1`). All definitions, theorems, propositions, lemmas, corollaries, and
counterexample witnesses live inside `namespace Papers.arxiv_2205_11508` and are proved under
**standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero
custom axioms.

During formalization, several minor notation slips and missing regularity or normalization
hypotheses in the preprint displays were identified, documented below in
[`## Formalization Notes`](#formalization-notes), witnessed by explicit genuine-carrier
counterexamples, and proved in sharp repaired form alongside all downstream results.

## Scope & Formalized Results

1. **Core Definitions (`Defs.lean`, `ContrastiveDefs.lean`)**: centering projection $M = I_N -
   \frac{1}{N}\mathbf{1}\mathbf{1}^T$, empirical covariance $\mathrm{Cov}(Z) = \frac{1}{N} Z^T M Z$,
   graph Laplacians, multi-view / supervised relations, VICReg hinge and quadratic losses, LE /
   KLPP / LPP / LDA scatter matrices, SimCLR entropic and quadratic graph-estimation objectives,
   MDS / Kernel MDS, BarlowTwins cross-correlation, CCA, and linear/affine downstream probe losses.
2. **VICReg Spectral Optimality & Sparse Augmented Equivalence (`VICReg.lean`)**: Frobenius
   completion of the square, singular-value identity and Hoffman–Wielandt global lower bound,
   closed-form minimizer with positive-part eigenvalue clamping, arbitrary-$K$ stationary
   eigenvector subsets vs. saddle-point escape, and spectral equivalence with the sparse
   $(N + 1) \times (N + 1)$ Hubbard–Stratonovich matrix.
3. **VICReg → Laplacian Eigenmaps, LLE, and Kernel LPP (`VICRegLaplacianEigenmaps.lean`)**:
   $\sqrt{Nc}$-rescaled equivalence of constrained VICReg with Laplacian Eigenmaps (`thm:LE`),
   Ky Fan optimality on $(\mathrm{span}\{\mathbf{1}\})^\perp$, symmetric idempotent LLE equivalence,
   and Kernel LPP (`eq:KLPP`).
4. **Linear VICReg → LPP, Closed-Form Linear Parameters, and LDA (`VICRegLPP.lean`,
   `VICRegLinear.lean`, `VICRegLDA.lean`)**: generalized-eigenvalue similarity (`lemma:NN`), LPP
   reduction and Ky Fan optimality, closed-form linear VICReg minimizer `linearVicregOptimalW`
   with $K < D$ / non-commuting / indefinite-$B$ counterexamples, balanced affine-shifted LDA
   equivalence, unbalanced `supervisedRelation` counterexample, and exact Fisher LDA recovery via
   `normalizedSupervisedRelation` (`thm:vicreg_linear`).
5. **SimCLR Step 1 & Step 2: Graph Estimation, Collapse, and MDS / ISOMAP (`SimCLR.lean`,
   `SimCLRMDS.lean`)**: unique entropic optimality of exponential and softmax graph weights
   (`lemma:infoNCE`), cosine-similarity softmax recovery, exact symmetry characterization and
   metric counterexample, quadratic-regularizer graph estimation with masked vs. unmasked diagonal
   (`eq:simclr_G2`), zero-diagonal PSD collapse, Mirsky–Eckart–Young optimal factor (`thm:simclr`),
   Torgerson double-centering, ISOMAP, classical MDS, and Kernel MDS / Kernel PCA (`thm:simclr_mds`).
6. **BarlowTwins, KCCA, Linear CCA, and Supervised LDA (`BarlowTwins.lean`)**: equivalence of
   normalized and whitened cross-correlations, variational KCCA optimality (`thm:BT`) and rank
   collapse, nonlinear featurizer rank counterexample, linear CCA eigenvectors (`thm:BT_cca`),
   PSD weight sharing vs. sign-flip counterexample, and supervised CCA–LDA bijection.
7. **Downstream Linear Probing, Rank Bounds, Summary Corollaries, and Non-Vacuity
   (`Downstream.lean`, `DownstreamSSL.lean`, `DownstreamVICReg.lean`, `DownstreamBounds.lean`,
   `DownstreamWitness.lean`)**: normal equations, SVD Moore–Penrose kernel solution family vs.
   `Y = 0` counterexample, zero-error subspace inclusion (`thm:optimal`), VICReg (centered PSD,
   $c$-regular PSD `exists_vicreg_regular_downstream_optimal_iff`, and full-rank `PosDef`), SimCLR,
   and BarlowTwins range recovery and downstream optimality instantiations, affine probe bias
   resolution, Eckart–Young rank-$R$ error bounds and tightness, VICReg–SimCLR gap bounds and
   `cor:rank` counterexample, `fig:summary` PCA / LPP–CCA corollaries, and the joint
   intended-domain non-vacuity witnesses `joint_ssl_intended_domain_benchmark` and
   `vicreg_downstream_optimal_intended_domain_witness`.

## Module Map

| File | Summary |
| :--- | :--- |
| `Papers/arxiv-2205.11508.lean` | Root barrel importing all 15 submodules |
| `Papers/arxiv-2205.11508/Defs.lean` | Centering, graph Laplacians, VICReg, LE, KLPP, LPP, LDA defs |
| `Papers/arxiv-2205.11508/ContrastiveDefs.lean` | SimCLR, regularizers, MDS, BarlowTwins, CCA, probe defs |
| `Papers/arxiv-2205.11508/VICReg.lean` | Non-parametric VICReg optimality and sparse matrix equivalence |
| `Papers/arxiv-2205.11508/VICRegLaplacianEigenmaps.lean` | VICReg equivalence with LE, LLE, and Kernel LPP |
| `Papers/arxiv-2205.11508/VICRegLPP.lean` | Similarity lemma `lemma:NN` and LPP recovery |
| `Papers/arxiv-2205.11508/VICRegLinear.lean` | Linear VICReg minimizer, Hoffman–Wielandt bound, counterexamples |
| `Papers/arxiv-2205.11508/VICRegLDA.lean` | Linear VICReg recovery of LDA and unbalanced counterexample |
| `Papers/arxiv-2205.11508/SimCLR.lean` | SimCLR Step 1 entropic and quadratic graph estimation |
| `Papers/arxiv-2205.11508/SimCLRMDS.lean` | SimCLR Step 2, dimensional collapse, ISOMAP, MDS, Kernel MDS |
| `Papers/arxiv-2205.11508/BarlowTwins.lean` | BarlowTwins, KCCA, linear CCA, weight sharing, CCA–LDA |
| `Papers/arxiv-2205.11508/Downstream.lean` | Normal equations, SVD kernel family, subspace optimality |
| `Papers/arxiv-2205.11508/DownstreamSSL.lean` | SSL probe optimality for SimCLR, BarlowTwins, and affine probes |
| `Papers/arxiv-2205.11508/DownstreamVICReg.lean` | Constructive VICReg downstream optimality and regime counterexamples |
| `Papers/arxiv-2205.11508/DownstreamBounds.lean` | Eckart–Young rank bounds, VICReg–SimCLR gap, `cor:rank` counterexample |
| `Papers/arxiv-2205.11508/DownstreamWitness.lean` | `fig:summary` PCA / LPP–CCA corollaries and joint non-vacuity benchmarks |

## Formalization Notes

During formalization of `arXiv:2205.11508v1`, the following minor typographical slips and missing
regularity or normalization hypotheses in the preprint displays were resolved, witnessed by
explicit genuine-carrier counterexamples in `namespace Papers.arxiv_2205_11508`, and proved in
sharp repaired form:

1. **Notation and Normalization Clarifications in Objective Displays**
   (`arXiv:2205.11508v1`, `content/background.tex:46,57,70`, `content/simclr.tex:39,56-57`,
   `content/summary_figure.tex:45,47`, `content/vicreg.tex:146,268-270`, `content/proof.tex:294`):
   - `eq:simCLR` (`content/background.tex:46`) prints $\mathbb{I}_{\{i=j\}}$ rather than the
     off-diagonal indicator $\mathbb{I}_{\{i\neq j\}}$ (confirmed by the accompanying code at
     `content/background.tex:57`), and `eq:opti_W_simclr` (`content/simclr.tex:56-57`) prints
     $\mathbb{I}_{\{1\neq j\}}$ instead of $\mathbb{I}_{\{i\neq j\}}$.
   - `eq:BT` (`content/background.tex:70`) prints $(\mathbf{C})_{k,k}^2$ inside the off-diagonal
     double sum instead of $(\mathbf{C})_{k,k'}^2$.
   - `eq:R_C` (`content/simclr.tex:39`) omits the factor $1/2$ inside $\tau W_{i,j}(W_{i,j}/2 - 1)$
     that appears in `proof:contrastive` (`content/proof.tex:294`). Without $1/2$, the
     unconstrained ReLU minimizer is halved
     (`Papers.arxiv_2205_11508.graphEstObjective_half_reluGraphEst_regQuadFull_le` in
     `SimCLR.lean`).
   - `fig:summary` (`content/summary_figure.tex:45,47`) writes $X^T X$ on two edges where
     `content/simclr.tex:182` uses the sample Gram matrix $X X^T$.
   - `content/vicreg.tex:146` refers to eigenvalues $2:K+1$ of the augmented matrix
     `vicregSparseAugMatrix` (`eq:sparse_J`), whereas the formalization connects zero-mean
     eigenvectors of `vicregSpectralMatrix` directly to `vicregSparseAugMatrix` via
     `Papers.arxiv_2205_11508.vicregSpectralMatrix_mulVec_iff_vicregSparseAugMatrix`
     (`VICReg.lean`).
   - `content/vicreg.tex:268-270` writes "KLLE" in the proposition statement for Kernel LPP
     (`eq:KLPP`).
   - Formalized definitions and recoveries:
     `Papers.arxiv_2205_11508.softmaxGraphEst_cosineDist_eq_simclrSimilarity` (`SimCLR.lean`),
     `Papers.arxiv_2205_11508.barlowTwinsLoss` (`ContrastiveDefs.lean`), and
     `Papers.arxiv_2205_11508.graphEstObjective_half_reluGraphEst_regQuadFull_le` (`SimCLR.lean`).

2. **Negative Eigenvalues and Saddle-Point Selections in Non-Parametric VICReg
   (`thm:VICReg_optimal`)** (`arXiv:2205.11508v1`, `content/vicreg.tex:38-51`
   [`thm:VICReg_optimal`, `eq:VICReg_optimal`], `content/proof.tex:104-172`
   [`proof:VICReg_optimal`]):
   - When the spectral operator `vicregSpectralMatrix α γ G` has negative eigenvalues, the optimal
     singular values of the minimizer clamp to $\max(0, \lambda_k)$. Without clamping, the formula
     $\alpha(K - \sum_{k=1}^K \lambda_k^2)$ can become strictly negative even though
     `vicregQuadLoss` is always nonnegative (`Papers.arxiv_2205_11508.vicregUnclampedFormula_neg_counterexample`
     in `VICReg.lean`, on `N = 3, K = 2` with symmetric `{0, 1}`-valued zero-diagonal `G` giving
     unclamped value `-2 < 0`).
   - Selecting an arbitrary $K$-subset of eigenvectors of `vicregSpectralMatrix`
     (`vicregSubspaceRepr`) satisfies first-order stationarity but need not be a local minimum when
     lower positive eigenvalues are selected instead of the top $K$
     (`Papers.arxiv_2205_11508.vicregSubspaceRepr_not_localMin_counterexample` in `VICReg.lean`,
     on `N = 3, K = 1` where the stationary second eigenpair escapes to strictly lower loss along
     the first eigenvector).
   - Sharp repairs (`VICReg.lean`): `Papers.arxiv_2205_11508.vicregQuadLoss_ge_optimal_value`,
     `Papers.arxiv_2205_11508.vicregQuadLoss_vicregOptimalRepr`, and
     `Papers.arxiv_2205_11508.vicregQuadLoss_vicregOptimalRepr_of_posSemidef`.

3. **Scaling Factor $\sqrt{Nc}$ Between Laplacian Eigenmaps / Kernel LPP and VICReg (`thm:LE`,
   `eq:KLPP`)** (`arXiv:2205.11508v1`, `content/vicreg.tex:231-270` [`thm:LE`, `eq:LE`, `eq:KLPP`],
   `content/proof.tex:173-204` [`proof:vicreg_le`]):
   - Under `degreeMatrix G = c • 1`, the Laplacian Eigenmaps constraint $Z_{\mathrm{LE}}^T D
     Z_{\mathrm{LE}} = I_K$ and the empirical unit-covariance constraint $\mathrm{Cov}(Z_{\mathrm{VIC}})
     = I_K$ differ by the rescaling $Z_{\mathrm{VIC}} = \sqrt{Nc}\,Z_{\mathrm{LE}}$.
   - Counterexample (`VICRegLaplacianEigenmaps.lean`):
     `Papers.arxiv_2205_11508.leFeasible_unrescaled_vicregVar_pos_counterexample` (`N = 2, K = 1`,
     `D = I_2`, where unrescaled `Z_le` has strictly positive `vicregVarHinge` and `vicregVarSq`).
   - Additionally, the spectral equivalence theorems for Laplacian Eigenmaps and Kernel LPP require
     $K + 1 \le N$ (since the constant vector $\mathbf{1}$ occupies one dimension, leaving $N - 1$
     centered dimensions), and the Kernel LPP infimum equivalence (`csInf_klppObjective_eq_leObjective_of_surjective`,
     `two_mul_csInf_klppObjective_eq_csInf_vicregInvLoss`) requires surjectivity of $\Phi$
     (`LinearMap.range Φ.toEuclideanLin = ⊤`, e.g., when $\Phi \Phi^T$ is positive definite).
   - Sharp repairs (`VICRegLaplacianEigenmaps.lean`):
     `Papers.arxiv_2205_11508.isLEFeasible_iff_rescaled_vicreg_constraints`,
     `Papers.arxiv_2205_11508.vicregInvLoss_rescaled_eq_two_mul_leObjective`, and
     `Papers.arxiv_2205_11508.isKLPPFeasible_iff_rescaled_vicreg_constraints`.

4. **Linear VICReg: $K < D$ Column Subsets, Non-Commuting $(A, B)$, and Indefinite $B$
   (`eq:Wstar_vicreg`)** (`arXiv:2205.11508v1`, `content/vicreg.tex:287-300` [`eq:Wstar_vicreg`],
   `content/proof.tex:205-238` [`proof:linear_vicreg`]):
   - `content/proof.tex:233` omits the sample-size factor $N$ in the covariance normalization step.
   - Taking the first $K < D$ columns of $A^{-1} B^{1/2}$ need not minimize linear VICReg even
     when $A$ and $B$ commute; when $A$ and $B$ do not commute, those columns need not even be
     stationary; and outside the small-$\gamma$ regime $B$ can fail to be positive semidefinite so
     $B^{1/2}$ does not exist over $\mathbb{R}$.
   - Counterexamples (`VICRegLinear.lean`):
     `Papers.arxiv_2205_11508.linearVicregPaperW_k_lt_d_counterexample` (`N = 4, D = 2, K = 1`),
     `Papers.arxiv_2205_11508.linearVicregTargetMatrix_not_posSemidef_counterexample` (`N = 4, D =
     2, K = 2`, negative eigenvalue `-1`), and
     `Papers.arxiv_2205_11508.linearVicregPaperW_noncommuting_not_stationary_counterexample`
     (`N = 4, D = 2, K = 1`, `A * B ≠ B * A` with nonzero directional derivative).
   - Sharp repairs via symmetric whitened diagonalization and `max 0` clamping (`VICRegLinear.lean`):
     `Papers.arxiv_2205_11508.linearVicregOptimalW` and
     `Papers.arxiv_2205_11508.isGlobalMin_linearVicregOptimalW`.

5. **Supervised Linear VICReg vs. LDA under Unbalanced Classes (`eq:H`, `thm:vicreg_linear`)**
   (`arXiv:2205.11508v1`, `content/vicreg.tex:301-313` [`eq:H`, `thm:vicreg_linear`],
   `content/proof.tex:422-454` [`proof:vicreg_lda`]):
   - Using the unnormalized adjacency `supervisedRelation` (`eq:H`, $1_{\{y_i = y_j, i \neq j\}}$)
     produces isotropic degree and an order-preserving affine shift of LDA only when classes are
     balanced with size $m \ge 2$; on unbalanced classes, both isotropic degree and LDA eigenvectors
     fail. Class normalization (`normalizedSupervisedRelation`, matching `content/proof.tex:432`)
     recovers exact Fisher LDA.
   - Counterexample and sharp repairs (`VICRegLDA.lean`):
     `Papers.arxiv_2205_11508.supervisedRelation_unbalanced_counterexample` (`N = 5, C = 2, D = 2`,
     class sizes 3 and 2), `Papers.arxiv_2205_11508.lpp_eigenvector_iff_lda_eigenvector_of_balanced`,
     and `Papers.arxiv_2205_11508.vicreg_linear_recovers_lda`.

6. **SimCLR Step 1 & Step 2: Softmax Symmetry, Unmasked Diagonal in `eq:simclr_G2`, Zero-Diagonal
   PSD Collapse, and Double-Centering (`lemma:infoNCE`, `thm:simclr`, `thm:simclr_mds`)**
   (`arXiv:2205.11508v1`, `content/simclr.tex:52-60,144-197`, `content/proof.tex:240-395`):
   - Row-normalized `softmaxGraphEst` is symmetric if and only if all row partition sums coincide,
     so it fails symmetry on generic squared metric distances.
   - The unmasked matrix expression in `eq:simclr_G2` (`content/simclr.tex:58`) has strictly
     positive diagonal entries whenever row distance sums are positive, violating
     `IsZeroDiagNonneg`.
   - Every zero-diagonal positive semidefinite matrix vanishes identically, and uncentered Euclidean
     ReLU loss `simclrEuclidLoss` fails to vanish at `Z = 0` on `N = 2`. Double-centering recovers
     the ISOMAP / Kernel MDS / Kernel PCA equivalences on $G + I - \frac{2}{\tau} Z Z^T$.
   - For the cross-entropy / softmax branch of `thm:simclr`, only Gibbs' inequality
     (`simclrCrossEntropyLoss_self_le`, `simclrCrossEntropyLoss_eq_self_iff`,
     `simclrCrossEntropyLoss_self_le_of_offDiag_pos`) is formalized; the cross-entropy rank-collapse
     claim (which in `proof:simclr` relies on $\epsilon$-label smoothing and the softmax bottleneck
     argument) is not formalized.
   - Counterexamples and sharp repairs (`SimCLR.lean`, `SimCLRMDS.lean`):
     `Papers.arxiv_2205_11508.softmaxGraphEst_isSymm_iff`,
     `Papers.arxiv_2205_11508.not_isSymm_softmaxGraphEst_counterexample` (`N = 3`),
     `Papers.arxiv_2205_11508.reluRightStochUnmasked_diag_pos_of_row_pos`,
     `Papers.arxiv_2205_11508.not_isZeroDiagNonneg_reluRightStochUnmasked_counterexample`
     (`N = 3, τ = 1`), `Papers.arxiv_2205_11508.graphEstObjective_reluRightStochMasked_le`,
     `Papers.arxiv_2205_11508.posSemidef_eq_zero_of_diag_zero`,
     `Papers.arxiv_2205_11508.simclrEuclidLoss_reluGraphEst_zero_counterexample` (`N = 2`),
     `Papers.arxiv_2205_11508.centeringMatrix_simclr_reluGraphEst_isomap`, and
     `Papers.arxiv_2205_11508.kernelMdsLoss_kernelPcaHead`.

7. **BarlowTwins: Weight-Sharing PSD Hypothesis and Nonlinear Featurizer Rank (`thm:BT`,
   `thm:BT_cca`)** (`arXiv:2205.11508v1`, `content/barlowtwins.tex:35-38,133-142`,
   `content/proof.tex:396-415,455-620`):
   - Weight sharing ($W_a = W_b$) in `thm:BT_cca`(i) requires a positive-semidefiniteness condition
     on $C_{bb}^{-1} C_{ba}$; an involutive view swap with negative eigenvalue $-1$ incurs strictly
     positive BarlowTwins loss for every shared linear projection.
   - The cross-correlation rank bound $\mathrm{rank} \le \min(K, D, \mathrm{rank}(G))$ holds in the
     linear regime (`rank_whitenedCrossCorr_linear_pair_le`) but can be exceeded by a nonlinear
     featurizer $\phi : \mathbb{R}^D \to \mathbb{R}^S$ when $S > D$.
   - Over all whitened projections `IsCCAWhitened` without assuming diagonal cross-correlation,
     global minimization of `barlowTwinsLoss α` (`barlowTwinsLoss_ccaOptimal_le_of_one_le` and
     `barlowTwinsLoss_ccaSharedOptimalW_le_of_one_le`) requires the trade-off threshold $1 \le \alpha$
     (whereas over `IsCCADiagFeasible`, `barlowTwinsLoss_ccaOptimal_le_of_diag` holds for all $\alpha$).
   - Counterexamples and sharp repairs (`BarlowTwins.lean`):
     `Papers.arxiv_2205_11508.barlowTwins_weightSharing_counterexample` (`N = 2, D = 2`),
     `Papers.arxiv_2205_11508.barlowTwinsLoss_ccaSharedOptimalW_le_of_one_le`,
     `Papers.arxiv_2205_11508.barlowTwins_nonlinear_rank_gt_input_dim_counterexample` (`N = 2, D =
     1, S = 2, K = 2`), and `Papers.arxiv_2205_11508.rank_whitenedCrossCorr_linear_pair_le`.

8. **Downstream Probes: Kernel Family Syntax, VICReg Range, Centering Bias, and `cor:rank` Lower
   Bound** (`arXiv:2205.11508v1`, `content/downstream.tex:28,47-55,106-133` [`eq:solution`,
   `thm:optimal`, `cor:rank`], `content/proof.tex:31-41` [`proof:optimal_matrix`]):
   - In `eq:solution` (`content/downstream.tex:28`), writing $(Z^+ + \bar{V} M) Y$ collapses all
     nullspace variations to $0$ when $Y = 0$ and $Z$ is rank-deficient, whereas the additive kernel
     family $Z^+ Y + M$ ($Z M = 0$) parametrizes every normal-equation solution.
   - Full-rank non-collapsed VICReg embeddings can achieve zero probe error on tasks outside
     $\mathrm{range}(G)$, and centered SSL representations incur positive unbiased probe error on
     constant targets unless an affine bias term is included; sharp VICReg downstream optimality
     holds for centered PSD $G$ (`G.rank = K`), $c$-regular PSD $G$ (`α = γ * c`, range
     `centeringMatrix N * G`, via `exists_vicreg_regular_downstream_optimal_iff`), and full-rank
     `PosDef` $G$ on centered tasks or with affine probes. Moreover,
     `downstream_vicreg_fullrank_and_uncentered_counterexample` witnesses constrained unit-covariance
     (`empiricalCov Zstar = 1`) VICReg optimality, whereas
     `downstream_cor_rank_gap_lower_bound_counterexample` witnesses both unconstrained `vicregQuadLoss`
     global optimality (`vicregOptimalRepr`) and constrained `empiricalCov = 1` global optimality.
   - Because `linearProbeLoss` includes the standard $1/2$ normalization factor
     $\frac{1}{2}\|Y - ZW\|_F^2$, the Eckart–Young tail bound in `cor:rank`
     (`content/downstream.tex:126-133`, specifically `content/downstream.tex:130`) carries the
     matching $1/2$ factor $\frac{1}{2}\sum_{j \ge R} \sigma_j(Y)^2$. Moreover, the universal lower
     bound fails when $R < \mathrm{rank}(Z_{\mathrm{VIC}})$ (`Z_vic` need not cover
     $\mathrm{range}(Y)$); it holds whenever $\mathrm{range}(Y) \subseteq \mathrm{range}(Z_{\mathrm{VIC}})$.
   - Counterexamples, sharp repairs, and intended-domain witnesses (`Downstream.lean`,
     `DownstreamSSL.lean`, `DownstreamVICReg.lean`, `DownstreamBounds.lean`,
     `DownstreamWitness.lean`):
     `Papers.arxiv_2205_11508.downstream_postmultiplied_kernel_family_counterexample`,
     `Papers.arxiv_2205_11508.normal_eq_iff_exists_ker_add`,
     `Papers.arxiv_2205_11508.downstream_vicreg_fullrank_and_uncentered_counterexample`,
     `Papers.arxiv_2205_11508.exists_vicreg_downstream_optimal_iff`,
     `Papers.arxiv_2205_11508.exists_vicreg_regular_downstream_optimal_iff`,
     `Papers.arxiv_2205_11508.exists_vicreg_posDef_range_eq`,
     `Papers.arxiv_2205_11508.exists_affineProbeLoss_eq_zero_iff`,
     `Papers.arxiv_2205_11508.downstream_cor_rank_gap_lower_bound_counterexample` (`N = 4, K = 2, R
     = 1, C = 2`), `Papers.arxiv_2205_11508.downstream_vicreg_simclr_gap_ge_tail_of_range_le`,
     `Papers.arxiv_2205_11508.downstream_vicreg_simclr_gap_eq_tail_sum`,
     `Papers.arxiv_2205_11508.joint_ssl_intended_domain_benchmark`, and
     `Papers.arxiv_2205_11508.vicreg_downstream_optimal_intended_domain_witness`.

## Verification

```bash
lake build
lake exe axioms --module 'Papers.arxiv_2205_11508'
```

## Source & Attribution

- **Title**: *Contrastive and Non-Contrastive Self-Supervised Learning Recover Global and Local Spectral Embedding Methods*
- **Author(s)**: Randall Balestriero, Yann LeCun
- **Copyright**: Copyright © 2022 Randall Balestriero, Yann LeCun (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.11508 (`arXiv:2205.11508v1`); arXiv cs.LG (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: This Lean 4 formalization and accompanying documentation are AI-generated adaptations translated and formalized from the preprint (`arXiv:2205.11508v1`), with documented mathematical clarifications and repairs in [`## Formalization Notes`](#formalization-notes); no endorsement by the original authors is implied.
