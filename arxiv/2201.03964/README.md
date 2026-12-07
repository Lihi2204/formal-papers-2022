# Formalization of arXiv:2201.03964 — *A stochastic gradient descent approach with partitioned-truncated singular value decomposition for large-scale inverse problems of magnetic modulus data*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Paper**: Wenbin Li, Kangzhi Wang, and Tingting Fan, *A stochastic gradient descent approach with partitioned-truncated singular value decomposition for large-scale inverse problems of magnetic modulus data* ([arXiv:2201.03964](https://arxiv.org/abs/2201.03964))
- **Source**: `paper.tex`
- **Root umbrella**: `Papers/arxiv-2201.03964.lean` (`Papers.arxiv_2201_03964`)
- **`TauCeti` & `PaperLib` foundations reused**:
  - `PaperLib.Geometry.Euclidean.SignedDistance.{Basic,Differential}`
  - `PaperLib.Probability.StochasticApproximation.VarianceReduction`
  - `PaperLib.NumericalAnalysis.LinearAlgebra.TruncatedSVD`
  - `PaperLib.NumericalAnalysis.NeuralNetwork.Operations`
  - `TauCeti.Analysis.Calculus.FDeriv.Norm`
  - `TauCeti.Analysis.Matrix.{EuclideanLin,L2OpNorm,SingularValues}`
  - `TauCeti.Probability.Distributions.Gaussian.Moments`
- **Verification**: `0` errors, `0` warnings, `0` `sorry`s.

## Formalization Notes

All differences from the source statements and typographical slips found in
`paper.tex` (*A stochastic gradient descent approach with
partitioned-truncated singular value decomposition for large-scale inverse problems of magnetic
modulus data*, Wenbin Li, Kangzhi Wang, and Tingting Fan) are documented below: (1) exact source location, (2) mathematical explanation of the
counterexample, (3) compiling Lean 4 counterexample satisfying all remaining original hypotheses,
and (4) sharp amended theorem(s).

---

### 1. With-replacement sampling expectation equals the empirical misfit, not the continuous surface expectation (Section 4.2, line 189)

1. **Source location**: `paper.tex`, Section 4.2, line 189: *"In the with-replacement sampling, $S_k$ is uniformly drawn from the data index set $\{1,2,\cdots,M\}$ for each iteration, so that $\mathbb{E}(f^{S_k}(\phi)) = \mathbb{E}(f(\phi,\mathbf{r}))$ and $\mathbb{E}(\frac{\partial f^{S_k}(\phi)}{\partial\phi}) = \frac{\partial\mathbb{E}(f(\phi,\mathbf{r}))}{\partial\phi}$."*
2. **Counterexample explanation**: For fixed sensor points $\{r_1, \dots, r_M\} \subset \Gamma$, drawing a uniform with-replacement index tuple $(i_1, \dots, i_b) \in \{1, \dots, M\}^b$ gives $\mathbb{E}[f^{S_k}(\phi)] = \frac{1}{M}\sum_{i=1}^M f(\phi, r_i) = f^M(\phi)$ (eq. (4.13)), the discrete empirical misfit, rather than the continuous normalized surface integral $\frac{1}{|\Gamma|} \int_\Gamma f(\phi, r)\,\mathrm{d}r$ (eqs. (4.1)–(4.2)). On the unit planar surface $\Gamma = [0,1]^2 \times \{1\}$ with $\mu(\Gamma) = 1$, $r_1 = (0, 0, 1) \in \Gamma$ ($M = 1, b = 1$), $d \equiv 0$, and $d^*(r) = r_0$, we have $\mu(\Gamma) = 1 \in (0, \infty)$, $r_1 \in \Gamma$, and exact single-draw with-replacement expectation $f^M(\phi) = 0$, whereas `surfaceMisfit` equals $\int_0^1 \frac{1}{2} x^2\,\mathrm{d}x = \frac{1}{6} \neq 0$.
3. **Compiling Lean counterexamples** (`Papers/arxiv-2201.03964/StochasticSampling.lean`):
   - `Papers.arxiv_2201_03964.planarSurfaceMisfit_ne_empiricalMisfit`
   - `Papers.arxiv_2201_03964.not_withReplacement_expectation_eq_continuousSurfaceMisfit`
4. **Sharp amended theorems** (`Papers/arxiv-2201.03964/StochasticSampling.lean`):
   - `Papers.arxiv_2201_03964.withReplacement_expectation_vector_eq`
   - `Papers.arxiv_2201_03964.withReplacement_expectation_eq_empiricalMisfit`
   - `Papers.arxiv_2201_03964.withReplacement_variance_eq`

---

### 2. Unconditional equal-size epoch partitioning without assuming $b \mid M$ (Section 4.2, Algorithm 1 Step 4, line 199)

1. **Source location**: `paper.tex`, Section 4.2, Algorithm 1 Step 4, line 199: *"With a given batch size $b$, partition the shuffled index set into $n = \frac{M}{b}$ subsets: $S_k = \{\sigma((k-1)b+1), \cdots, \sigma(kb)\}$, $k = 1, 2, \cdots, n$."*
2. **Counterexample explanation**: Partitioning an $M$-element index set $\{1, \dots, M\}$ into $n$ pairwise disjoint $b$-element subsets requires $M = \sum_{k=1}^n |S_k| = n b$, i.e., $b \mid M$. When $M = 5$ and $b = 2$ ($\neg\, 2 \mid 5$), no integer $n$ can yield $n$ pairwise disjoint $2$-element subsets covering $\{0, 1, 2, 3, 4\}$. Assuming `hM : M = n * b` makes the contiguous permutation-indexed batches `epochBatch hM σ k` exact pairwise-disjoint $b$-element subsets exhausting `Fin M` and recovering the deterministic empirical mean over every epoch.
3. **Compiling Lean counterexample** (`Papers/arxiv-2201.03964/StochasticSampling.lean`):
   - `Papers.arxiv_2201_03964.not_exists_equalBatchPartition_five_two`
4. **Sharp amended definitions & theorems** (`Papers/arxiv-2201.03964/StochasticSampling.lean`):
   - `Papers.arxiv_2201_03964.epochBatch`
   - `Papers.arxiv_2201_03964.epochBatch_card`
   - `Papers.arxiv_2201_03964.epochBatch_disjoint`
   - `Papers.arxiv_2201_03964.biUnion_epochBatch_eq_univ`
   - `Papers.arxiv_2201_03964.sum_epochBatch_eq`
   - `Papers.arxiv_2201_03964.avg_epochBatch_miniBatchAvg_eq`

---

### 3a. Omitted 3D Euclidean factor $\sqrt{\Delta x^{-2} + \Delta y^{-2} + \Delta z^{-2}}$ in the forward-Euler Hamilton–Jacobi CFL condition (Section 4.3, eq. (4.23), line 234)

1. **Source location**: `paper.tex`, Section 4.3, equation (4.23) (line 234):
   $$\Delta t \left(\frac{\max |V_n|}{\min\{\Delta x, \Delta y, \Delta z\}} + \frac{2\alpha}{\Delta x^2} + \frac{2\alpha}{\Delta y^2} + \frac{2\alpha}{\Delta z^2}\right) < 1\,.$$
2. **Counterexample explanation**: In three dimensions, the Godunov / Osher–Fedkiw upwind Euclidean gradient norm and diagonal upwind advection combine contributions from all three coordinate axes simultaneously, requiring the 3D Euclidean advection factor $|V_n|\sqrt{\Delta x^{-2} + \Delta y^{-2} + \Delta z^{-2}}$ rather than $|V_n| / \min\{\Delta x, \Delta y, \Delta z\}$ (which strictly underestimates it whenever two or more mesh spacings are finite; e.g., on an isotropic grid $\Delta x = \Delta y = \Delta z = h$, $\sqrt{3}/h$ vs. $1/h$). At $\Delta x = \Delta y = \Delta z = 1$, $V_n = 1$, $\alpha = 0$, and $\Delta t = \frac{3}{5}$, the printed condition holds ($\frac{3}{5} \cdot 1 < 1$), yet:
   - for the 3D Godunov upwind step `hjGodunovStep` on the discrete pyramid `unitPyramid3D` taking values in $[0, 1]$, `hjGodunovStep` at $(0, 0, 0)$ equals $1 - \frac{3}{5}\sqrt{3} < 0 \notin [0, 1]$;
   - for the explicit linear diagonal upwind step `linearDiagonalUpwindStep` along $\frac{1}{\sqrt{3}}(1, 1, 1)$ on the alternating checkerboard `checkerboard3D` bounded in $[-1, 1]$, the updated value at $(0, 0, 0)$ is $1 - \frac{6}{5}\sqrt{3}$ with $|1 - \frac{6}{5}\sqrt{3}| > 1$.
   Replacing $|V_n| / \min\{\Delta x, \Delta y, \Delta z\}$ with $|V_n|\sqrt{\Delta x^{-2} + \Delta y^{-2} + \Delta z^{-2}}$ (`satisfiesEuclideanCFL`) restores both the 3D discrete min-max principle (`hjGodunovStep_mem_Icc`) and $\ell^\infty$ contractivity (`abs_linearDiagonalUpwindStep_le`); `satisfiesPaperCFL` remains sharp in the 1D axial specialization (`hjGodunovStep_mem_Icc_axisX`).
3. **Compiling Lean counterexamples** (`Papers/arxiv-2201.03964/LevelSetCFL.lean`):
   - `Papers.arxiv_2201_03964.satisfiesPaperCFL_three_fifths`
   - `Papers.arxiv_2201_03964.hjGodunovStep_unitPyramid3D_neg`
   - `Papers.arxiv_2201_03964.not_hjGodunovStep_mem_Icc_of_satisfiesPaperCFL`
   - `Papers.arxiv_2201_03964.one_lt_abs_linearDiagonalUpwindStep_checkerboard3D`
   - `Papers.arxiv_2201_03964.not_linearDiagonalUpwindStep_contractive_of_satisfiesPaperCFL`
4. **Sharp amended definitions & theorems** (`Papers/arxiv-2201.03964/LevelSetCFL.lean`):
   - `Papers.arxiv_2201_03964.invSqSum`, `Papers.arxiv_2201_03964.euclideanCflDenominator`, `Papers.arxiv_2201_03964.satisfiesEuclideanCFL`
   - `Papers.arxiv_2201_03964.hjGodunovStep_mem_Icc`, `Papers.arxiv_2201_03964.hjGodunovStep_mem_stencilIcc`
   - `Papers.arxiv_2201_03964.abs_linearDiagonalUpwindStep_le`
   - `Papers.arxiv_2201_03964.hjGodunovStep_mem_Icc_axisX` (sharp 1D recovery under `satisfiesPaperCFL`)

---

### 3b. Dropping artificial viscosity terms in the step-size rule (4.25) (Section 4.3, lines 240–243)

1. **Source location**: `paper.tex`, Section 4.3, lines 240–243 (eq. (4.25)): *"In practice, as the regularization parameter $\alpha$ can be very small, $\frac{\alpha}{\min\{\Delta x, \Delta y, \Delta z\}} \ll \max|V_n|$, one can drop the terms including $\alpha$ in equation (4.24), and the stepsize is taken as $\Delta t = C\left(\frac{\max|V_n|}{\min\{\Delta x,\Delta y,\Delta z\}}\right)^{-1}$."*
2. **Counterexample explanation**: Choosing $\Delta t = C \left(\frac{\max |V_n|}{\min\{\Delta x, \Delta y, \Delta z\}}\right)^{-1}$ satisfies eq. (4.23) iff $C\left(1 + \frac{\min\{\Delta x,\Delta y,\Delta z\}}{\max |V_n|} \cdot 2\alpha(\Delta x^{-2} + \Delta y^{-2} + \Delta z^{-2})\right) < 1$ (`satisfiesPaperCFL_cflStepSizeInviscid_iff`). On an isotropic 3D mesh with $h = \Delta x = \Delta y = \Delta z$, this product equals $C(1 + 6\alpha / (h \max|V_n|))$, which exceeds $1$ whenever $C$ is close enough to $1$ even though $\alpha / h \ll \max|V_n|$. Specifically, at the shallow mesh spacing $h = \frac{1}{40}$, $\max|V_n| = 1$, $\alpha = \frac{1}{4040}$ (giving $\alpha / h = \frac{1}{101} |V_n| < \frac{1}{100} |V_n|$), and $C = \frac{99}{100} \in (0, 1)$, we get $\Delta t \cdot \text{paperCflDenominator} = \frac{10593}{10100} > 1$. Retaining the viscous denominator in `cflStepSize` (`satisfiesPaperCFL_cflStepSize`) or enforcing the exact threshold in `satisfiesPaperCFL_cflStepSizeInviscid_iff` repairs the step-size rule.
3. **Compiling Lean counterexample** (`Papers/arxiv-2201.03964/LevelSetCFL.lean`):
   - `Papers.arxiv_2201_03964.not_satisfiesPaperCFL_cflStepSizeInviscid_shallow`
4. **Sharp amended theorems** (`Papers/arxiv-2201.03964/LevelSetCFL.lean`):
   - `Papers.arxiv_2201_03964.satisfiesPaperCFL_cflStepSize`
   - `Papers.arxiv_2201_03964.satisfiesPaperCFL_cflStepSizeInviscid_iff`

---

### 4. Inverted depth-layer coordinate $\tilde{z}_j^h = (h - 1)\Delta z$ outside $\Omega = [0, X] \times [0, Y] \times [-Z, 0]$ (Section 4.4, line 285 vs. lines 265 and 281)

1. **Source location**: `paper.tex`, Section 4.4, line 285 (*"where $\tilde{\mathbf{r}}_j^h = \tilde{\mathbf{r}}_{j+(h-1)\tilde{M}}$ and so $\tilde{z}_j^h = (h-1)\Delta z$"*) compared with lines 265 ($\Omega = [0, X] \times [0, Y] \times [-Z, 0]$, $\Gamma \subset \{z > 0\}$) and 281 ($\tilde{z}_1 \le \tilde{z}_2 \le \dots \le \tilde{z}_N$).
2. **Counterexample explanation**: Because the computational domain is $\Omega = [0, X] \times [0, Y] \times [-Z, 0]$ beneath the sensor plane and the layers are ordered ascending from bottom to top ($\tilde{z}_1 \le \dots \le \tilde{z}_N$), the formula $\tilde{z}_j^h = (h - 1)\Delta z$ (with $\Delta z = Z / (n_z - 1) > 0$) produces nonnegative coordinates for every layer $h \ge 1$ (e.g., $\tilde{z}_j^h > 0 \notin [-Z, 0]$ for every $h \ge 2$ in $1$-based indexing, or $h \ge 1$ in $0$-based `Fin nz`), placing $n_z - 1$ depth layers strictly above the earth surface $z = 0$ and outside $\Omega$. Shifting the origin to the bottom depth $-Z$ gives $\tilde{z}_j^h = -Z + h\Delta z$ (0-indexed `zLayerAscending`), which maps `Fin nz` strictly monotonically into $[-Z, 0]$.
3. **Compiling Lean counterexamples** (`Papers/arxiv-2201.03964/PartitionedSVD.lean`):
   - `Papers.arxiv_2201_03964.zLayerNaive_not_mem_depthInterval`
   - `Papers.arxiv_2201_03964.exists_zLayerNaive_not_mem_depthInterval`
4. **Sharp amended definition & theorems** (`Papers/arxiv-2201.03964/PartitionedSVD.lean`, specialized in `Papers/arxiv-2201.03964/NoisyBenchmarks.lean`):
   - `Papers.arxiv_2201_03964.zLayerAscending`
   - `Papers.arxiv_2201_03964.zLayerAscending_mem_depthInterval`
   - `Papers.arxiv_2201_03964.strictMono_zLayerAscending`
   - `Papers.arxiv_2201_03964.shallowZLayerAscending`, `Papers.arxiv_2201_03964.cubicZLayerAscending`

---

### 5. Sign-inverted depth center $(z - 0.25)^2$ in shallow initial level-set function $\phi_{\text{initial}}$ (Section 5.1, line 361)

1. **Source location**: `paper.tex`, Section 5.1, line 361:
   $$\phi_{initial} = 1 - \sqrt{\frac{(x - 0.5)^2}{0.35^2} + \frac{(y - 0.5)^2}{0.35^2} + \frac{(z - 0.25)^2}{0.15^2}}\,.$$
2. **Counterexample explanation**: The shallow survey domain is $\Omega = [0, 1] \times [0, 1] \times [-0.5, 0]$ (line 359). Because $z \le 0$ for every $(x, y, z) \in \Omega$, we have $|z - 0.25| \ge 0.25$, so $(z - 0.25)^2 / 0.15^2 \ge (5/3)^2$, forcing $\phi_{\text{initial}}(x, y, z) \le 1 - \frac{5}{3} = -\frac{2}{3} < 0$ everywhere on $\Omega$. Hence the zero level set $\{\phi_{\text{initial}} = 0\}$ is empty in $\Omega$, contradicting Figure 1(b). Changing $(z - 0.25)^2$ to $(z + 0.25)^2$ centers the ellipsoid at $(0.5, 0.5, -0.25) \in \Omega$ with $\phi(0.5, 0.5, -0.25) = 1$ and zero level set intersecting $\Omega$ (e.g., at $(0.5, 0.5, -0.1) \in \Omega$).
3. **Compiling Lean counterexample** (`Papers/arxiv-2201.03964/NoisyBenchmarks.lean`):
   - `Papers.arxiv_2201_03964.shallowInitialPhiPaper_neg_on_shallowSurveyDomain`
4. **Sharp amended definition & theorems** (`Papers/arxiv-2201.03964/NoisyBenchmarks.lean`):
   - `Papers.arxiv_2201_03964.shallowInitialPhiRepaired`
   - `Papers.arxiv_2201_03964.shallowInitialPhiRepaired_center_pos`
   - `Papers.arxiv_2201_03964.shallowInitialPhiRepaired_zeroLevel_mem`

---

### 6. Sign-inverted depth center $(z - 0.5)^2$ in cubic initial level-set function $\phi_{\text{initial}}$ (Section 5.2, line 473)

1. **Source location**: `paper.tex`, Section 5.2, line 473:
   $$\phi_{initial} = 0.4 - \sqrt{(x - 0.5)^2 + (y - 0.5)^2 + (z - 0.5)^2}\,.$$
2. **Counterexample explanation**: The cubic survey domain is $\Omega = [0, 1] \times [0, 1] \times [-1, 0]$ (line 471). Because $z \le 0$ for every $(x, y, z) \in \Omega$, we have $|z - 0.5| \ge 0.5$, forcing $\phi_{\text{initial}}(x, y, z) \le 0.4 - 0.5 = -0.1 < 0$ everywhere on $\Omega$. Hence the zero level set $\{\phi_{\text{initial}} = 0\}$ is empty in $\Omega$, contradicting Figure 11(b). Changing $(z - 0.5)^2$ to $(z + 0.5)^2$ centers the sphere of radius $0.4$ at $(0.5, 0.5, -0.5) \in \Omega$ with $\phi(0.5, 0.5, -0.5) = 0.4$ and zero level set intersecting $\Omega$ (e.g., at $(0.5, 0.5, -0.1) \in \Omega$).
3. **Compiling Lean counterexample** (`Papers/arxiv-2201.03964/NoisyBenchmarks.lean`):
   - `Papers.arxiv_2201_03964.cubicInitialPhiPaper_neg_on_cubicSurveyDomain`
4. **Sharp amended definition & theorems** (`Papers/arxiv-2201.03964/NoisyBenchmarks.lean`):
   - `Papers.arxiv_2201_03964.cubicInitialPhiRepaired`
   - `Papers.arxiv_2201_03964.cubicInitialPhiRepaired_center_pos`
   - `Papers.arxiv_2201_03964.cubicInitialPhiRepaired_zeroLevel_mem`

## Source & Attribution

- **Title**: *A stochastic gradient descent approach with partitioned-truncated singular value decomposition for large-scale inverse problems of magnetic modulus data*
- **Author(s)**: Wenbin Li, Kangzhi Wang, Tingting Fan
- **Copyright**: Copyright © 2022 Wenbin Li, Kangzhi Wang, Tingting Fan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.03964 (`arXiv:2201.03964v1`); DOI: https://doi.org/10.1088/1361-6420/ac6a03
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Highlights

1. **Three-Dimensional Magnetic Forward Model & Level-Set Susceptibility (`ForwardModel.lean`)**:
   - Formalizes the reciprocal Euclidean distance `invNormDiff`, dipolar integral kernel `magneticKernel` (eqs. (3.2), (4.26)), spatial gradient identity `∇_r ⟪b0Hat, ∇_r (‖r - r'‖⁻¹)⟫ = magneticKernel`, sharp $O(|r - r'|^{-3})$ decay bound `norm_magneticKernel_le` with axial attainment `norm_magneticKernel_attained`, Bochner field integral `magneticField`, Cartesian coordinate projection `magneticComponent`, and rotation-/reflection-invariant observable `magneticModulus`.
   - Connects piecewise anomaly susceptibility `piecewiseSusceptibility κ₀ D` (eq. (3.4)) with level-set susceptibility `levelSetSusceptibility κ₀ (signedDistAnomaly D)` (eqs. (3.5)–(3.6)), initializes `inducingDir` with exact unit norm (`norm_inducingDir`), and constructs a concrete non-degenerate 3D shallow spherical anomaly witness (`magneticComponent_shallowSurveyDomain_two_neg`, `magneticModulus_shallowSurveyDomain_pos`).
2. **Variational Objective, First Variations & Green's First Identity (`VariationalSGD.lean`)**:
   - Formalizes `pointwiseMisfit`, `surfaceMisfit`, normalized `surfaceProbabilityMeasure`, $H^1$ seminorm `h1Regularization`, and `totalObjective` (eqs. (4.1)–(4.5)), proving `IsProbabilityMeasure`, expectation equivalence, and a.e. zero-misfit identifiability.
   - Proves exact directional first variations (`firstVariation_h1Regularization`, `hasDerivAt_magneticComponent_add_smul`, `hasDerivAt_magneticModulus_and_pointwiseMisfit`, `hasDerivAt_surfaceMisfit`, `hasDerivAt_pointwiseMisfit_smoothedHeaviside`), 3D rectangular Green's first identity `integral_inner_gradient_boxRegion_eq` yielding `firstVariation_h1Regularization_eq_neg_laplacian_of_zeroBoundary`, and the coupled total-objective variation `hasDerivAt_smoothedTotalObjective_eq_zeroBoundary` with joint non-vacuous shallow witnesses (`hasDerivAt_pointwiseMisfit_shallowAnomalyBall_logistic`, `hasDerivAt_smoothedTotalObjective_shallow_witness`).
   - Defines empirical and mini-batch functionals (`empiricalMisfit`, `miniBatchMisfit`, `empiricalGradient`, `miniBatchGradient`, `miniBatchEvolutionRHS`) with exact double-sum coordinate expansions (eqs. (4.13)–(4.17)).
3. **Mini-Batch Sampling Strategies & Epoch Reshuffling (`StochasticSampling.lean`)**:
   - Analyzes uniform with-replacement (`withReplacementBatchAvg`) and without-replacement mini-batching over `Fin M`, proving unbiasedness for both, exact variance formulas with the finite-population correction `(M - b) / ((M - 1) * b)`, and strict variance reduction `withoutReplacement_variance_lt_withReplacement` whenever `1 < b < M` and sample dispersion is positive.
   - Formalizes random-reshuffling epoch partitions `epochBatch` under `M = n * b` (`epochBatch_card`, `epochBatch_disjoint`, `biUnion_epochBatch_eq_univ`, `avg_epochBatch_miniBatchAvg_eq`), plus compiling disproofs of **Note 1** (`not_withReplacement_expectation_eq_continuousSurfaceMisfit`) and **Note 2** (`not_exists_equalBatchPartition_five_two`).
4. **Tubular Dirac, Hamilton–Jacobi PDE & 3D CFL Stability (`LevelSetCFL.lean`)**:
   - Formalizes `tubularDirac`, `normalVelocity`, reduction of `miniBatchEvolutionRHS` to `-V_n |\nabla \phi| + \alpha \Delta \phi` (eqs. (4.18)–(4.22)), and `eulerLevelSetUpdate`.
   - Analyzes the printed CFL rule (`paperCflDenominator`, `satisfiesPaperCFL`, eq. (4.23)) and inviscid simplification (`cflStepSizeInviscid`, eq. (4.25)), providing compiling counterexamples **Formalization note 3a** (`not_hjGodunovStep_mem_Icc_of_satisfiesPaperCFL` on `unitPyramid3D`; `not_linearDiagonalUpwindStep_contractive_of_satisfiesPaperCFL` on `checkerboard3D`) and **Formalization note 3b** (`not_satisfiesPaperCFL_cflStepSizeInviscid_shallow`), alongside the repaired 3D Euclidean CFL (`satisfiesEuclideanCFL`) giving 3D Osher–Fedkiw Godunov min-max stability (`hjGodunovStep_mem_Icc`) and $\ell^\infty$ contractivity (`abs_linearDiagonalUpwindStep_le`), sharp 1D specialization (`hjGodunovStep_mem_Icc_axisX`), and a joint 3D shallow-survey CFL witness (`shallowNormalVelocity_cfl_witness`).
5. **Partitioned-Truncated SVD (`PartitionedSVD.lean`)**:
   - Formalizes depth-layer blocking `layerIndexEquiv : Fin nz × Fin mTilde ≃ Fin (nz * mTilde)` (eqs. (4.31)–(4.32)), proves **Note 4** (`exists_zLayerNaive_not_mem_depthInterval`) and the repaired monotonic grid `zLayerAscending` in `[-Z, 0]`, builds full rectangular SVD (`exists_matrix_svd`) and truncated factors `truncLeftFactors` / `truncQMatrix` bridging identically to `Matrix.truncSvdTol` (eqs. (4.33)–(4.38)), and proves quantitative spectral and Euclidean forward/gradient error bounds `O(ε_svd √nz)` (injective and general batch), exact binary column masking (`mul_indicatorDiagonal_eq_colMask`), and a joint 3D shallow witness (`shallowTwoLayerGrid_ptSvd_witness`).
6. **Gaussian Component Noise & Survey Benchmarks (`NoisyBenchmarks.lean`)**:
   - Formalizes the multiplicative 5% Gaussian component noise model (`noisyFieldComponent`, `noisyField`, `noisyModulus`), deriving exact component mean/variance, squared-modulus expectation `(1 + η ^ 2) * ‖B(r)‖ ^ 2`, unbiased rescaled estimator `unbiased_noisyModulus_sq_estimator`, and a 3D product standard-Gaussian shallow witness.
   - Formalizes all shallow (`41 × 41 × 21`) and cubic (`41 × 41 × 41`) survey meshes, benchmark inclusions (Examples 1, 3, 4), exact inverse-cubic vertical kernel attenuation (`512 / 27`), and compiling disproofs + repairs of **Note 5** (`shallowInitialPhiPaper_neg_on_shallowSurveyDomain`) and **Note 6** (`cubicInitialPhiPaper_neg_on_cubicSurveyDomain`).
7. **Deep Neural Network Inverse-Problem Generalization (`DeepNetworkGeneralization.lean`)**:
   - Bridges magnetic forward composition `σ₂ ∘ L ∘ σ₁` (eq. (6.1)) to Layer-3 `NeuralNetwork.ANN` via `annRealizeWithOuter` and introduces `DeepOperatorNet` (a paper-specific heterogeneous Euclidean affine-nonlinear chain `σ_N ∘ L_N ∘ ⋯ ∘ σ_1 ∘ L_1` complementary to uniform-activation `NeuralNetwork.ANN`, matching eq. (6.2)), proving continuity (`continuous_realize`), layerwise TSVD replacement (`truncSvd`), inductive Euclidean stability (`norm_realize_sub_truncSvd_le`), and a non-degenerate two-layer shallow witness (`shallowTwoLayer_deepOperator_witness`).

## Source-to-Lean Correspondence

| Paper Item (`paper.tex`) | Lean Module(s) | Key Declarations |
|:--- |:--- |:--- |
| Sec. 3, eqs. (3.1)–(3.6), (4.26) (lines 70–110, 250–255) | `ForwardModel.lean` | `invNormDiff`, `magneticKernel`, `hasGradientAt_invNormDiff`, `hasGradientAt_inner_gradient_invNormDiff`, `norm_magneticKernel_le`, `norm_magneticKernel_attained`, `magneticField`, `magneticComponent`, `magneticModulus`, `heaviside`, `piecewiseSusceptibility`, `levelSetSusceptibility`, `signedDistAnomaly`, `levelSetSusceptibility_signedDistAnomaly_eq`, `inducingDir`, `magneticModulus_shallowSurveyDomain_pos` |
| Sec. 4.1–4.2a, eqs. (4.1)–(4.17) (lines 111–188) | `VariationalSGD.lean` | `pointwiseMisfit`, `surfaceMisfit`, `surfaceProbabilityMeasure`, `h1Regularization`, `totalObjective`, `firstVariation_h1Regularization`, `boxRegion`, `integral_inner_gradient_boxRegion_eq`, `firstVariation_h1Regularization_eq_neg_laplacian_of_zeroBoundary`, `hasDerivAt_magneticModulus_and_pointwiseMisfit`, `hasDerivAt_surfaceMisfit`, `pointwiseMisfitGrad`, `hasDerivAt_pointwiseMisfit_smoothedHeaviside`, `smoothedTotalObjective`, `hasDerivAt_smoothedTotalObjective_eq_zeroBoundary`, `hasDerivAt_smoothedTotalObjective_shallow_witness`, `empiricalMisfit`, `miniBatchMisfit`, `empiricalGradient`, `miniBatchGradient`, `miniBatchEvolutionRHS` |
| Sec. 4.2b, Algorithm 1 Steps 3–4 (lines 189–207) | `StochasticSampling.lean` | `withReplacementBatchAvg`, `planarSurfaceMisfit_ne_empiricalMisfit`, `not_withReplacement_expectation_eq_continuousSurfaceMisfit`, `withReplacement_expectation_vector_eq`, `withReplacement_expectation_eq_empiricalMisfit`, `withReplacement_variance_eq`, `withoutReplacement_expectation_eq`, `withoutReplacement_variance_eq`, `withoutReplacement_variance_lt_withReplacement`, `epochBatch`, `biUnion_epochBatch_eq_univ`, `avg_epochBatch_miniBatchAvg_eq`, `not_exists_equalBatchPartition_five_two` |
| Sec. 4.3, Algorithm 1 Step 6, eqs. (4.18)–(4.25) (lines 200–244) | `LevelSetCFL.lean` | `tubularDirac`, `normalVelocity`, `miniBatchGradient_tubularDirac_eq`, `miniBatchEvolutionRHS_eq_hjViscosity`, `eulerLevelSetUpdate`, `paperCflDenominator`, `satisfiesPaperCFL`, `cflStepSize`, `cflStepSizeInviscid`, `euclideanCflDenominator`, `satisfiesEuclideanCFL`, `hjGodunovStep`, `hjGodunovStep_mem_Icc`, `not_hjGodunovStep_mem_Icc_of_satisfiesPaperCFL`, `abs_linearDiagonalUpwindStep_le`, `not_linearDiagonalUpwindStep_contractive_of_satisfiesPaperCFL`, `satisfiesPaperCFL_cflStepSizeInviscid_iff`, `not_satisfiesPaperCFL_cflStepSizeInviscid_shallow`, `hjGodunovStep_mem_Icc_axisX`, `shallowNormalVelocity_cfl_witness` |
| Sec. 4.4, eqs. (4.27)–(4.44) (lines 249–342) | `PartitionedSVD.lean` | `fullKernelMatrix`, `batchKernelMatrix`, `sensitivityWeight`, `tubeMaskMatrix`, `discreteForward`, `discreteGradientVec`, `layerIndexEquiv`, `layerKernelBlock`, `zLayerNaive`, `exists_zLayerNaive_not_mem_depthInterval`, `zLayerAscending`, `strictMono_zLayerAscending`, `exists_matrix_svd`, `truncLeftFactors`, `truncQMatrix`, `truncLeftFactors_mul_truncQMatrix_eq_truncSvdTol`, `ptSvdForward`, `ptSvdLayerGradientVec`, `ptSvdGradientVec`, `norm_discreteForward_sub_ptSvdForward_le_of_injective`, `norm_discreteForward_sub_ptSvdForward_le`, `norm_discreteGradientVec_sub_ptSvdGradientVec_le_of_injective`, `norm_discreteGradientVec_sub_ptSvdGradientVec_le`, `mul_indicatorDiagonal_eq_colMask`, `shallowTwoLayerGrid_ptSvd_witness` |
| Sec. 5, Noise & Shallow/Cubic Benchmarks (lines 343–537) | `NoisyBenchmarks.lean` | `noisyFieldComponent`, `noisyField`, `noisyModulus`, `integral_noisyFieldComponent`, `variance_noisyFieldComponent`, `integral_noisyModulus_sq`, `unbiased_noisyModulus_sq_estimator`, `noisyModulus_shallowSensor_gaussian_witness`, `shallowGridCellCount`, `cubicGridCellCount`, `shallowSurveyBatchCount`, `cubicSurveyDomain`, `shallowMeasurementSurface`, `cubicMeasurementSurface`, `example1Cube`, `example1Sphere`, `example3Cube`, `example3Sphere`, `example3PrismRegion`, `example4DeepSphere`, `kernel_vertical_depth_attenuation_ratio`, `shallowInitialPhiPaper_neg_on_shallowSurveyDomain`, `shallowInitialPhiRepaired`, `cubicInitialPhiPaper_neg_on_cubicSurveyDomain`, `cubicInitialPhiRepaired` |
| Sec. 6, eqs. (6.1)–(6.2) (lines 538–552) | `DeepNetworkGeneralization.lean` | `magneticForwardOperator`, `magneticForwardOperator_eq`, `discreteMagneticForwardOp`, `discreteMagneticForwardOp_eq`, `annRealizeWithOuter`, `annRealizeWithOuter_comp`, `continuous_annRealizeWithOuter`, `DeepOperatorNet`, `DeepOperatorNet.comp`, `DeepOperatorNet.realize_comp`, `DeepOperatorNet.continuous_realize`, `DeepOperatorNet.truncSvd`, `DeepOperatorNet.norm_realize_sub_truncSvd_le`, `shallowTwoLayer_deepOperator_witness` |

## Module Breakdown

| Module | Lines |
|:--- | ---: |
| `Papers/arxiv-2201.03964/ForwardModel.lean` | 800 |
| `Papers/arxiv-2201.03964/VariationalSGD.lean` | 1,455 |
| `Papers/arxiv-2201.03964/StochasticSampling.lean` | 423 |
| `Papers/arxiv-2201.03964/LevelSetCFL.lean` | 1,159 |
| `Papers/arxiv-2201.03964/PartitionedSVD.lean` | 1,282 |
| `Papers/arxiv-2201.03964/NoisyBenchmarks.lean` | 687 |
| `Papers/arxiv-2201.03964/DeepNetworkGeneralization.lean` | 623 |
| `Papers/arxiv-2201.03964.lean` | 124 |
| **Total (`Papers/arxiv-2201.03964*`)** | **6,553** |
