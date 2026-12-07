# Formalization of arXiv:2202.09501 — *The Adaptive Spectral Koopman Method for Dynamical Systems*

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Paper**: Bian Li, Yi-An Ma, J. Nathan Kutz, and Xiu Yang, *The Adaptive Spectral Koopman Method for Dynamical Systems* ([arXiv:2202.09501](https://arxiv.org/abs/2202.09501))
- **Source**: `main.tex` (`intro.tex`, `background.tex`, `method.tex`, `numeric_1.tex`, `append.tex`)
- **Root umbrella**: `Papers/arxiv_2202_09501.lean` (`Papers.arxiv_2202_09501`)
- **Reused foundations**:
  - `PaperLib.Dynamics.Semigroup.Koopman`, `PaperLib.Dynamics.Ergodic.KoopmanSpectrum`, and `TauCeti.Geometry.Manifold.Flow.Complete`
  - `PaperLib.NumericalAnalysis.Approximation.BernsteinEllipse`, `PaperLib.NumericalAnalysis.DiscontinuousGalerkin.NodalAdvection`, `PaperLib.NumericalAnalysis.FiniteDifference.Stencil`, and `PaperLib.LinearAlgebra.Matrix.Kronecker`
- **Verification**: `0` errors, `0` warnings, `0` `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All domain generalizations, version alignments, and source formula/pseudocode repairs relative
to the pinned arXiv v4 source archive (*The Adaptive Spectral Koopman Method for Dynamical Systems*,
Bian Li, Yi-An Ma, J. Nathan Kutz, and Xiu Yang) are documented below: (1) exact source location,
(2) mathematical explanation, (3) formalized theorems and any counterexamples, and (4) repaired or
generalized declarations.

---

### 1. Continuous-time Koopman eigenvalue $\lambda_n = n \mu$ for $\frac{\mathrm{d}x}{\mathrm{d}t} = \mu x$ (`background.tex`, Section 2.2)

1. **Source location**: `background.tex`, Section 2.2 (*Infinitesimal generator*).
2. **Alignment & mathematical explanation**: In the pinned arXiv v4 manuscript (`background.tex`, Section 2.2), the scalar linear ODE example $\frac{\mathrm{d}x}{\mathrm{d}t} = \mu x$ is stated with $x, \mu \in \mathbb{R}$, $\mu \ne 0$, observable $\varphi_n(x) = x^n$, generator eigenvalue $\lambda_n = n \mu$, and modal evolution factor $e^{\mu j t}$. This matches the exact continuous-time flow $x(t) = x_0 e^{\mu t}$, along which $\varphi_n(x(t)) = (x_0 e^{\mu t})^n = x_0^n e^{n \mu t}$ and $\mathcal{K}\varphi_n(x) = \mu x \cdot n x^{n-1} = (n \mu) x^n$. The Lean formalization generalizes this example from real $\mu \ne 0$ to arbitrary complex $\mu \in \mathbb{C}$ and $n \in \mathbb{N}$ (`isKoopmanGenEigenfunction_linearScalar_pow`, `linearScalar_mode_id`). For completeness against earlier preprint versions (prior to v4) that conflated the discrete-time multiplier $\mu^n$ ($|\mu| \ne 1$) with the continuous-time generator eigenvalue $\lambda_n = n\mu$, `not_isKoopmanGenEigenfunction_linearScalar_source_erratum` also records the explicit counterexample at $\mu = 3$ and $n = 2$, where $6 \ne 9 = 3^2$ and $\varphi_2(x(1)) = e^6 \ne e^9$.
3. **Formalized linear-ODE theorems** (`Papers/arxiv_2202_09501/KoopmanFlow.lean`):
   - `Papers.arxiv_2202_09501.isKoopmanGenEigenfunction_linearScalar_pow`
   - `Papers.arxiv_2202_09501.linearScalar_mode_id`
4. **Historical discrete-multiplier counterexample** (`Papers/arxiv_2202_09501/KoopmanFlow.lean`):
   - `Papers.arxiv_2202_09501.not_isKoopmanGenEigenfunction_linearScalar_source_erratum`

---

### 2. Global punctured-plane closed-form solution in the planar limit-cycle benchmark (`numeric_1.tex`, Section 4.1.4)

1. **Source location**: `numeric_1.tex`, Section 4.1.4 (*Limit cycle*).
2. **Alignment & domain extension**: For the planar limit-cycle ODE
   $$\frac{\mathrm{d}x_1}{\mathrm{d}t} = -x_1 - x_2 + \frac{x_1}{\sqrt{x_1^2 + x_2^2}}, \qquad \frac{\mathrm{d}x_2}{\mathrm{d}t} = x_1 - x_2 + \frac{x_2}{\sqrt{x_1^2 + x_2^2}},$$
   the pinned arXiv v4 manuscript (`numeric_1.tex`, Section 4.1.4) already specifies the coupled closed-form solution
   $$x_1(t) = \left[1 - \left(1 - \sqrt{x_1(0)^2 + x_2(0)^2}\right) e^{-t}\right]\cos\!\left(t + \arctan\!\left(\frac{x_2(0)}{x_1(0)}\right)\right),$$
   $$x_2(t) = \left[1 - \left(1 - \sqrt{x_1(0)^2 + x_2(0)^2}\right) e^{-t}\right]\sin\!\left(t + \arctan\!\left(\frac{x_2(0)}{x_1(0)}\right)\right)$$
   (rather than an uncoupled $\arcsin$ formula). At the benchmark initial condition $\bm{x}(0) = (\frac{\sqrt{2}}{2}, -\frac{\sqrt{2}}{2})^\top$, since $x_1(0) > 0$, $\arctan(x_2(0)/x_1(0)) = -\frac{\pi}{4}$ gives the exact solution $(\cos(t - \frac{\pi}{4}), \sin(t - \frac{\pi}{4}))^\top$. Because $\arctan(x_2(0)/x_1(0))$ omits the $x_1(0) = 0$ axis and differs by $\pi$ when $x_1(0) < 0$, the formalization writes the globally valid algebraic form on $\mathbb{R}^2 \setminus \{0\}$ with $r_0 = \sqrt{x_1(0)^2 + x_2(0)^2} > 0$:
   $$\frac{1 + (r_0 - 1)e^{-t}}{r_0}(x_1(0)\cos t - x_2(0)\sin t,\, x_1(0)\sin t + x_2(0)\cos t),$$
   covering all nonzero initial states (`limitCyclePolarSol`) as well as the unit circle (`limitCycleUnitSol`). For completeness against earlier preprint versions that wrote the uncoupled $(\cos(t + \arcsin(x_1(0))), \sin(t + \arcsin(x_2(0))))$ formula, `not_hasDerivAt_limitCycleSourceFormula_paper_init` records why that uncoupled $\arcsin$ formula fails at $\bm{x}(0) = (\frac{\sqrt{2}}{2}, -\frac{\sqrt{2}}{2})^\top$ (assigning mismatched phases $+\frac{\pi}{4}$ and $-\frac{\pi}{4}$ and collapsing to $(0, 0)$ at $t = \frac{\pi}{4}$).
3. **Global closed-form theorems** (`Papers/arxiv_2202_09501/BenchmarkModels.lean`):
   - `Papers.arxiv_2202_09501.limitCycleUnitSol`
   - `Papers.arxiv_2202_09501.limitCycleUnitSol_unit_circle`
   - `Papers.arxiv_2202_09501.hasDerivAt_limitCycleUnitSol`
   - `Papers.arxiv_2202_09501.limitCycleUnitSol_paper_init`
   - `Papers.arxiv_2202_09501.limitCyclePolarSol`
   - `Papers.arxiv_2202_09501.limitCyclePolarSol_norm_sq_pos`
   - `Papers.arxiv_2202_09501.hasDerivAt_limitCyclePolarSol`
4. **Historical uncoupled-$\arcsin$ counterexample** (`Papers/arxiv_2202_09501/BenchmarkModels.lean`):
   - `Papers.arxiv_2202_09501.not_hasDerivAt_limitCycleSourceFormula_paper_init`

---

### 3. Omitted non-resonance condition $\beta \ne 2\alpha$ in the Appendix A Koopman observable closed-form solution (`append.tex`, Appendix A, lines 6–52)

1. **Source location**: `append.tex`, Appendix A (*An example of the observable*), lines 6–52.
2. **Counterexample explanation**: For the nonlinear planar system $\frac{\mathrm{d}x_1}{\mathrm{d}t} = \alpha x_1$, $\frac{\mathrm{d}x_2}{\mathrm{d}t} = \beta(x_2 - x_1^2)$ with arbitrary parameters $\alpha, \beta \in \mathbb{R}$ and initial condition $x_1(0) = x_2(0) = 1$, lines 24–52 write the closed-form solution as a pure-exponential linear combination of $e^{\alpha t}$, $e^{\beta t}$, and $e^{2\alpha t}$ with denominators $\beta - 2\alpha$, without assuming $\beta \ne 2\alpha$. While the $3 \times 3$ linear Koopman lifting $\frac{\mathrm{d}\bm{y}}{\mathrm{d}t} = A \bm{y}$ for $\bm{y} = (x_1, x_2, x_1^2)^\top$ and the matrix-exponential evolution $\bm{y}(t) = \exp(t A)\bm{y}(0)$ hold unconditionally for all $\alpha, \beta \in \mathbb{R}$, at resonance $\beta = 2\alpha \ne 0$ the $3 \times 3$ Koopman matrix has a non-trivial $2 \times 2$ Jordan block at eigenvalue $2\alpha$: explicitly, for $\alpha = 1, \beta = 2$, no linear combination $x_2(t) = c_1 e^{t} + c_2 e^{2t} + c_3 e^{2t}$ satisfies $x_2(0) = 1$ and $x_2'(t) = 2(x_2(t) - e^{2t})$, whereas the true solution is $(e^t, (1 - 2t)e^{2t})$.
3. **Compiling Lean counterexample** (`Papers/arxiv_2202_09501/BenchmarkModels.lean`):
   - `Papers.arxiv_2202_09501.not_exists_exp_modal_bruntonLusch_resonant`
4. **Sharp amended theorems** (`Papers/arxiv_2202_09501/BenchmarkModels.lean`):
   - `Papers.arxiv_2202_09501.hasDerivAt_bruntonLuschObs`
   - `Papers.arxiv_2202_09501.bruntonLuschFlow`
   - `Papers.arxiv_2202_09501.isSemiflow_bruntonLuschFlow`
   - `Papers.arxiv_2202_09501.hasDerivAt_bruntonLuschFlow`
   - `Papers.arxiv_2202_09501.bruntonLuschObs_flow_eq_exp_mulVec`
   - `Papers.arxiv_2202_09501.bruntonLuschObs_flow_ones_of_ne`
   - `Papers.arxiv_2202_09501.bruntonLuschFlow_ones_of_ne`

---

### 4. Checkpoint exponent slip $\tau_k - \tau_{k-1}$ and $T - \tau_n$ vs. elapsed time since last domain update $t_0$ in Algorithm 1 (`method.tex`, Section 3.6, lines 370 & 380)

1. **Source location**: `method.tex`, Section 3.6, Algorithm 1, lines 370 and 380, compared with Section 3.4 (*Adaptivity*), lines 254–258.
2. **Counterexample explanation**: Section 3.4 (lines 254–258) correctly specifies that the local Koopman modes $\mathbf{C}, \mathbf{V}, \mathbf{\Lambda}$ are anchored at the most recent domain-update time $t_0$ (initially $\tau_0 = 0$, and reset to $t_0 = \tau_k$ **only** when $\bm{x}(\tau_k)$ exits the acceptable box $R_1 \times \dots \times R_d$), so the state at any subsequent time $t$ is evaluated with factor $e^{\lambda_j(t - t_0)}$. However, in Algorithm 1 (after commenting out the last-update index tracker on line 376), line 370 writes $e^{\lambda_j(\tau_k - \tau_{k-1})}$ and line 380 writes $e^{\lambda_j(T - \tau_n)}$. Whenever an earlier checkpoint stays inside $R_1 \times \dots \times R_d$ so $\mathbf{C}, \mathbf{V}, \mathbf{\Lambda}$ are not recomputed, using $T - \tau_n$ instead of $T - t_0$ evaluates the initial domain expansion at the wrong elapsed time: concretely, for $\frac{\mathrm{d}x}{\mathrm{d}t} = 1$, $x_0 = 0$, $r = 10$, $\gamma = 0.5$, $N = 2$, $\tau_k = k$ ($n = 2$), and $T = 3$, both checkpoints $\tau_1 = 1$ and $\tau_2 = 2$ remain inside $[-5, 5]$ (`decompCount = 1`, $t_0 = 0$); evaluating with $T - t_0 = 3$ recovers the exact solution $x(3) = 3$, whereas evaluating the un-updated modes at $T - \tau_2 = 1$ returns $1 \ne 3$.
3. **Compiling Lean counterexample** (`Papers/arxiv_2202_09501/BenchmarkModels.lean`):
   - `Papers.arxiv_2202_09501.askRun1D_vs_naive_prev_checkpoint_erratum`
4. **Sharp amended theorems** (`Papers/arxiv_2202_09501/AdaptiveMethod.lean`):
   - `Papers.arxiv_2202_09501.askStep`
   - `Papers.arxiv_2202_09501.askRunSteps`
   - `Papers.arxiv_2202_09501.askRun`
   - `Papers.arxiv_2202_09501.askRun1D_neg_id_adaptive_witness`

## Source & Attribution

- **Title**: *The Adaptive Spectral Koopman Method for Dynamical Systems*
- **Author(s)**: Bian Li, Yi-An Ma, J. Nathan Kutz, Xiu Yang
- **Copyright**: Copyright © 2022 Bian Li, Yi-An Ma, J. Nathan Kutz, Xiu Yang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.09501 (`arXiv:2202.09501v4`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Highlights

1. **Continuous-Time Koopman Semigroups, Generators & Modal Expansions (`KoopmanFlow.lean`)**:
   - Proves equivalence between autonomous ODEs $\frac{\mathrm{d}\bm{x}}{\mathrm{d}t} = \mathbf{f}(\bm{x})$ and the integral flow equation $\bm{x}(t_0 + t) = \bm{x}(t_0) + \int_{t_0}^{t_0+t} \mathbf{f}(\bm{x}(s))\,\mathrm{d}s$, together with the semiflow bridge for complete $C^1$ vector fields on smooth manifolds (`TauCeti.flowOf`).
   - Establishes the right-hand slope limit characterization of the infinitesimal Koopman generator and proves Fréchet, Euclidean-gradient (`EuclideanSpace ℝ (Fin d)`), coordinate-partial (`∑ i, ∂_i g · f_i`), and smooth-manifold chain rules.
   - Formalizes countable (`HasSum` / `tsum`) and finite vector-valued Koopman modal expansions, proves the continuous-time scalar linear ODE eigenfunction spectrum $\lambda_n = n \mu$ on $\frac{\mathrm{d}x}{\mathrm{d}t} = \mu x$ for all $\mu \in \mathbb{C}$ and $n \in \mathbb{N}$, and documents the pre-v4 discrete-multiplier counterexample $\lambda_n = \mu^n$ (Note 1).
2. **Gauss–Lobatto Grids & Discretized Koopman Generators in $d = 1, 2, 3$ (`Defs.lean`, `CollocationGenerator.lean`)**:
   - Formalizes Chebyshev–Gauss–Lobatto and Legendre–Gauss–Lobatto collocation grids on $[L, U]$, proving endpoint interpolation, strict monotonicity, reflection symmetry, interval rescaling $\xi \mapsto \frac{U - L}{2}(\xi + 1) + L$ and $\mathbf{D}_{[L, U]} = \frac{2}{U - L}\mathbf{D}_{[-1, 1]}$, and the exact even-order midpoint identity $\xi_{N/2} = x_0$ on $[x_0 - r, x_0 + r]$ ($N = 2m, m \ge 1$) for both families, together with flat vectorization midpoint indices $[(N+1)^2 - 1]/2$ and $[(N+1)^3 - 1]/2$.
   - Formalizes 1D, 2D (Hadamard/transpose), and 3D (mode-$1, 2, 3$ tensor contraction) discretized Koopman operators and proves exact Kronecker matrix-vectorization identities (`vec_koopmanOp2DMat`, `vecTensor3_koopmanOp3DTensor`), polynomial differentiation exactness up to degree $N$, and $(N+1)$-nilpotency of 1D Lagrange differentiation matrices.
3. **Spectral Modal Evaluation, Conjugate Eigenpairs, Real-Valuedness & Adaptive Loop (`AdaptiveMethod.lean`)**:
   - Proves that for every real matrix $\mathbf{K}$ and any invertible complex eigendecomposition $\mathbf{K}\mathbf{V} = \mathbf{V}\mathbf{\Lambda}$, the ASK modal expansion coincides with the matrix exponential $(\exp(t \mathbf{K})\bm{g}(\mathbf{\Xi}))_{i_0}$ and is independent of the choice of eigenbasis.
   - Proves Lemma 3.1 (Section 3.5): eigenvector conjugation, characteristic-polynomial root/spectrum conjugation, equal algebraic multiplicity (`rootMultiplicity_charpoly_star_of_real`), and linear independence of non-real conjugate eigenvector pairs.
   - Proves Theorem 3.2 (Section 3.5) both via the paper's explicit conjugate-pair cosine–sine cancellation $2 P e^{Ct}\cos(Dt) - 2 Q e^{Ct}\sin(Dt)$ and unconditionally for arbitrary diagonalizable real matrices (plus direct 1D/2D/3D real-system specializations), alongside a sharpness witness (`f(x) = 1`) showing non-diagonalizability of nilpotent collocation generators while confirming exactness of the matrix-exponential evaluator.
   - Formalizes the multi-checkpoint adaptive loop (`askStep`, `askRunSteps`, `askRun`), the $\gamma = 1$ forced-update characterization, Appendix B pseudocode correspondence, and concrete non-vacuity witnesses (`askRun1D_neg_id_adaptive_witness` with `decompCount = 3 > 1`, `4 × 4` complex-conjugate rotation eigenbasis, and exact 2D harmonic rotation).
4. **Six Nonlinear Benchmark ODEs, Complexity & Finite Koopman Subspace (`BenchmarkModels.lean`)**:
   - Formalizes all six benchmark systems in Section 4: cosine (`arctan` exact solution), Lotka–Volterra (equilibria and logarithmic Hamiltonian conservation on $(0, \infty)^2$), simple pendulum ($L = g \ne 0$ reduction, second-order equivalence, energy conservation), planar limit cycle (global unit-circle and punctured-plane closed-form solutions plus the Note 2 extension across $x_1(0) \le 0$ and pre-v4 $\arcsin$ disproof), Kraichnan–Orszag (two quadratic invariants), and Lorenz ($\mathbb{Z}_2$-equivariance and constant divergence $-14$), together with $(N+1)^d$ collocation evaluation bounds and 2D RMS error properties.
   - Formalizes the Appendix A Brunton–Lusch nonlinear system $\dot{x}_1 = \alpha x_1, \dot{x}_2 = \beta(x_2 - x_1^2)$: unconditional $3 \times 3$ linear Koopman closure on $(x_1, x_2, x_1^2)$, global semiflow and matrix-exponential evolution for all $\alpha, \beta \in \mathbb{R}$, non-resonant modal closed form for $\beta \ne 2\alpha$, and the resonant Note 3 disproof and secular repair at $\alpha = 1, \beta = 2$.

## Source-to-Lean Correspondence

| Paper Item (arXiv:2202.09501 v4) | Lean Module(s) | Key Declarations |
|:--- |:--- |:--- |
| Sec. 2.1, Autonomous ODE (Eq. (1)), flow map (Eq. (2)), Koopman definition (`background.tex:8–38`) | `KoopmanFlow.lean` | `eq_add_intervalIntegral_of_ode`, `hasDerivAt_of_eq_add_intervalIntegral`, `isSemiflow_manifoldFlowOf`, `Dynamics.Semigroup.koopmanOp`, `Dynamics.Semigroup.IsSemiflow.koopmanOp_add` |
| Sec. 2.2, Generator, chain rule, eigenpairs, modal sums, linear ODE example (`background.tex`) | `KoopmanFlow.lean` | `koopmanOp_slope_tendsto`, `hasKoopmanGenerator_of_fderiv`, `hasKoopmanGenerator_euclidean_gradient`, `hasKoopmanGenerator_pi_coord`, `hasKoopmanGenerator_manifold_flowOf`, `koopmanOp_eq_complexExp_of_eigen`, `hasSum_koopmanOp_eigenfunction_expansion`, `hasKoopmanGenerator_vec_modal_sum`, `isKoopmanGenEigenfunction_linearScalar_pow`, `not_isKoopmanGenEigenfunction_linearScalar_source_erratum` |
| Sec. 3.1, Discretized generators for $d = 1, 2, 3$ (`method.tex:15–135`) | `Defs.lean`, `CollocationGenerator.lean` | `koopmanMat1D`, `koopmanMat1D_mulVec_eval_poly`, `koopmanOp2DMat`, `koopmanMat2D`, `vec_koopmanOp2DMat`, `koopmanGen2D`, `koopmanOp3DTensor`, `koopmanMat3D`, `vecTensor3_koopmanOp3DTensor`, `koopmanGen3D` |
| Sec. 3.2–3.3, Eigendecomposition, Gauss–Lobatto midpoint & modal solutions (`method.tex:138–213`) | `CollocationGenerator.lean`, `AdaptiveMethod.lean` | `collocNode_mid`, `flat_midIdx2D`, `flat_midIdx3D`, `askEval`, `askModeCoeff`, `askSingleEval`, `askModeMatrix`, `askVecEval`, `askSingleEval_eq_exp_mulVec`, `askSingleEval_basis_independent` |
| Sec. 3.4 & Sec. 3.6, Acceptable range, adaptivity, Algorithm 1, interval scaling (`method.tex:217–266, 347–396`) | `Defs.lean`, `CollocationGenerator.lean`, `AdaptiveMethod.lean`, `BenchmarkModels.lean` | `acceptableInterval`, `inAcceptableRegion`, `AskState`, `askStep`, `askRunSteps`, `askRun`, `gamma_one_acceptable_iff`, `askStep_decompCount_succ_of_gamma_one`, `collocNode_scale`, `diffMatrix1D_affine_interval`, `askRun1D_vs_naive_prev_checkpoint_erratum` |
| Sec. 3.5, Lemma 3.1 & Theorem 3.2 (`method.tex:270–343`) | `AdaptiveMethod.lean`, `BenchmarkModels.lean` | `conj_eigenvector_of_real_matrix`, `mem_spectrum_star_iff_mem_spectrum`, `exists_conj_eigenpair_of_mem_spectrum`, `rootMultiplicity_charpoly_star_of_real`, `linearIndependent_conj_eigenvector_of_im_ne_zero`, `conjugate_pair_mode_sum_eq_real`, `askSingleEval_im_eq_zero_of_conjPair`, `askSingleEval_im_eq_zero`, `askVecEval_im_eq_zero`, `askLocalGen1D_singleEval_im_eq_zero`, `askLocalGen2D_vecEval_im_eq_zero`, `askLocalGen3D_vecEval_im_eq_zero` |
| Sec. 4.1–4.2, Six nonlinear ODE benchmarks & complexity (`numeric_1.tex`) | `BenchmarkModels.lean` | `hasDerivAt_cosineModelSol`, `hasDerivAt_lotkaVolterraHamiltonian_eq_zero`, `pendulumParamField_ode_iff`, `hasDerivAt_simplePendulumEnergy_eq_zero`, `not_hasDerivAt_limitCycleSourceFormula_paper_init`, `hasDerivAt_limitCycleUnitSol`, `hasDerivAt_limitCyclePolarSol`, `hasDerivAt_kraichnanOrszagDiffSq_eq_zero`, `hasDerivAt_kraichnanOrszagEnergy_eq_zero`, `lorenzField_z2_symm`, `sum_deriv_lorenzField`, `askFuncEvalCount_decompCount_bounds`, `rmsError2D_eq_zero_iff` |
| Appendices A & B, Observable lifting & pseudocode (`append.tex:1–78`) | `BenchmarkModels.lean`, `AdaptiveMethod.lean` | `hasDerivAt_bruntonLuschObs`, `bruntonLuschFlow`, `bruntonLuschObs_flow_eq_exp_mulVec`, `bruntonLuschObs_flow_ones_of_ne`, `not_exists_exp_modal_bruntonLusch_resonant`, `askAppB_cosineSq_singleEval_eq` |

## Module Breakdown

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2202_09501/Defs.lean` | Collocation node types, 3D tensor contractions/vectorization, acceptable regions, and `AskState` |
| `Papers/arxiv_2202_09501/KoopmanFlow.lean` | Continuous-time Koopman operators, generators, chain rules, modal expansions, and scalar linear ODE |
| `Papers/arxiv_2202_09501/CollocationGenerator.lean` | Gauss–Lobatto geometry/symmetry, differentiation matrices, and 1D/2D/3D discretized Koopman generators |
| `Papers/arxiv_2202_09501/AdaptiveMethod.lean` | Spectral modal evaluation, matrix exponential equivalence, Lemma 3.1, Theorem 3.2, and adaptive stepping |
| `Papers/arxiv_2202_09501/BenchmarkModels.lean` | Six nonlinear ODE benchmarks, complexity/RMS error, Appendix A closure, and spectral/checkpoint diagnostics |
| `Papers/arxiv_2202_09501.lean` | Root umbrella module re-exporting all submodules |
