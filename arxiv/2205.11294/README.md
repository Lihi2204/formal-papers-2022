# Constraint Energy Minimizing Generalized Multiscale Finite Element Method for Multi-Continuum Richards Equations (`arXiv:2205.11294v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of the mathematical model, finite element discretizations, Picard linearization convergence theory, CEM-GMsFEM auxiliary/multiscale basis construction, online algorithm, and numerical benchmark formulations from:

> Tina Mai, Siu Wun Cheung, Jun Sur Richard Park,
> *Constraint Energy Minimizing Generalized Multiscale Finite Element Method for multi-continuum Richards equations*,
> `arXiv:2205.11294v1` (2022), DOI `10.1016/j.jcp.2023.111915`.

All formalized definitions, theorems, benchmark syntheses, and genuine-carrier counterexamples live inside `namespace Papers.arxiv_2205_11294`, are re-exported by [`Papers.arxiv_2205_11294`](Papers/arxiv_2205_11294/), and depend strictly on **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms or open conjectures.

## Formalization Notes

This file documents mathematical discrepancies identified in the compiled LaTeX source
`CEM_Multicontinuum_Richards_Eqs.tex` (`arXiv:2205.11294v1`), together with compiling counterexamples on genuine Sobolev/finite-element carriers in `Papers.arxiv_2205_11294` and the corresponding repaired formalizations.

---

### 1. Missing temporal step factor $\tau$ in trapezoidal quadrature (`\eqref{lag}`, Section 4.2, lines 968--973)

- **Source text**: Setting composite trapezoidal weights $w_1 = w_{S+1} = 1/2$ and $w_b = 1$ for $b = 2, \dots, S$ on the uniform temporal grid $t_s = s\tau$ ($\tau = T/S$), `\eqref{lag}` writes
  $$A_Q^{(j)}(\mathbf{p}, \mathbf{v}) = \int_0^T a_Q^{(j)}(\mathbf{p}, \mathbf{v}; \mathbf{p}_h^\star)\,\mathrm{d}t, \qquad R^{(j)}(\mathbf{p}, \mathbf{v}) = \int_0^T r^{(j)}(\mathbf{p}, \mathbf{v}; \mathbf{p}_h^\star)\,\mathrm{d}t,$$
  without multiplying the weighted sample sums (`\eqref{lbi}`) by $\tau$.
- **Note**: Because $\sum_{b=1}^{S+1} w_b = S$ while $\int_0^T 1\,\mathrm{d}t = T = S\tau$, the unscaled sample sums evaluate to $\tau^{-1}$ times the corresponding continuous time integrals whenever $\tau \ne 1$. (Scaling both $A_Q^{(j)}$ and $R^{(j)}$ uniformly by $\tau > 0$ preserves generalized spectral eigenvalues $\lambda_k^{(j)}$, while rescaling $R^{(j)}$-normalized eigenfunctions by $\tau^{-1/2}$.)
- **Counterexample**: [`exists_counterexample_unscaled_trapezoidal_lag`](Papers/arxiv_2205_11294/CemAuxiliary.lean) exhibits $\Omega = (0,1)^2$, $4 \times 4$ coarse grid, $T = 2$, $S = 20$ ($\tau = 1/10$), and constant unit coefficients $\varkappa \equiv 1, Q \equiv 1$, where the unscaled `sampleLocalEnergyForm` and `sampleLocalMassH1Form` differ strictly from the exact interval integrals over $[0, 2]$ (by factor $20$ versus $2$).
- **Formalized statement**: [`tau_mul_sum_trapezoidal_eq_integral`](Papers/arxiv_2205_11294/CemAuxiliary.lean), [`tau_mul_sampleLocalForms_trapezoidal_eq_integral`](Papers/arxiv_2205_11294/CemAuxiliary.lean), and [`isLocalSpectralEigenpair_scale_weights_iff`](Papers/arxiv_2205_11294/CemAuxiliary.lean) prove the exact $\tau$-scaled composite trapezoidal quadrature identity and weight-scaling spectral invariance.

---

### 2. Omitted reciprocal exchange symmetry and single-continuum notation typo (`\eqref{eq:min1}`, `\eqref{eq:var1}`, Section 4.3, lines 1018--1037)

- **Source text**:
  1. Line 1019 (`\eqref{eq:min1}`) states the localized constrained minimization problem over $\boldsymbol{\psi} \in V_0(K_{j,m})$ (single-continuum notation) instead of the multi-continuum space $\mathbf{V}_0(K_{j,m})$ used in lines 1016 and 1032 (`\eqref{eq:var1}`).
  2. Neither `\eqref{Coercivity}` (Section 2) nor Section 4.3 requires reciprocal symmetry $Q_{il}(x, u_i, u_l) = Q_{li}(x, u_l, u_i)$ (`IsSymmetricExchange Q`) when asserting equivalence between the constrained minimization problems (`\eqref{eq:min1_glo}`, `\eqref{eq:min1}`) and the variational saddle-point systems (`\eqref{eq:var1_glo}`, `\eqref{eq:var1}`).
- **Note**: For non-symmetric $Q$, the energy functional $\boldsymbol{\psi} \mapsto A_Q(\boldsymbol{\psi}, \boldsymbol{\psi})$ depends only on the symmetric part $\frac{1}{2}(A_Q(\boldsymbol{\psi}, \mathbf{v}) + A_Q(\mathbf{v}, \boldsymbol{\psi}))$. Consequently, even when `\eqref{eq:min1}` admits a unique minimizer $\boldsymbol{\psi}_{\min}$, its Euler--Lagrange equation differs from `\eqref{eq:var1}` whenever the skew-symmetric part of $A_Q$ does not vanish identically, and no Lagrange multiplier $\boldsymbol{\mu} \in \mathbf{V}_{\mathrm{aux}}(K_{j,m})$ need solve `\eqref{eq:var1}`.
- **Counterexample**: [`exists_counterexample_cem_min_ne_var_of_asymmetric`](Papers/arxiv_2205_11294/CemMultiscaleBasis.lean) constructs a dual-continuum problem on $(0,1)^2$ ($1 \times 1$ coarse block, $\varkappa_i \equiv 10$, $Q_{01} \equiv 1$, $Q_{10} \equiv 2$, $L_0 = 1$, $m = 0$) where `IsLocalCemMinimizer` has a unique solution $\psi_{\min}$, yet no multiplier $\mu \in \mathbf{V}_{\mathrm{aux}}(K_{0,0})$ satisfies `IsLocalCemSaddlePoint` (`\eqref{eq:var1}`).
- **Formalized statement**: [`IsLocalCemMinimizer`](Papers/arxiv_2205_11294/CemMultiscaleBasis.lean) uses the coupled space $\mathbf{V}_0(K_{j,m})$, and global/localized well-posedness and exact minimization-to-saddle-point equivalence ([`isGlobalCemMinimizer_iff_exists_saddlePoint`](Papers/arxiv_2205_11294/CemMultiscaleBasis.lean), [`isLocalCemMinimizer_iff_exists_saddlePoint`](Papers/arxiv_2205_11294/CemMultiscaleBasis.lean), [`existsUnique_localCemSaddlePoint`](Papers/arxiv_2205_11294/CemMultiscaleBasis.lean)) are established under the explicit reciprocal exchange symmetry hypothesis `IsSymmetricExchange Q`.

---

### 3. Appendix A Picard convergence proof (, lines 2611--2717): uniform error lower bound, unsigned difference inequality `\eqref{nvvf}`, and linear step `\eqref{in1xi2}`--`\eqref{re6}`

- **Source text**:
  1. Line 2617 assumes uniform positive constants $M_l > 0$ such that $M_l \le \|p_l^{n+1} - p_{l,s+1}\|_{L^2(\Omega)}$ for all Picard iterates $n$, used to divide the squared energy inequality `\eqref{in1xi}` by $\|p_i^{n+1} - p_{i,s+1}\|_{L^2(\Omega)}$.
  2. `\eqref{nvvf}` (line 2613) asserts $\|p_i^n - p_l^n\|_{L^2(\Omega)} \le \|(p_i^n, p_l^n)\| = \|\mathbf{p}^n\|$ and applies it to signed iterate differences $e_i^n = p_i^n - p_{i,s+1}$ in `\eqref{in1xi}`--`\eqref{in1xi3}`.
  3. Passing from the squared inequality `\eqref{in1xi}` (whose first terms are $\tau^{-1}\|e_i^{n+1}\|_{L^2}^2 + \underline{\varkappa}\|\nabla e_i^{n+1}\|_{\mathbf{L}^2}^2$ and whose diffusion-Lipschitz term scales quadratically in the error norms) to `\eqref{in1xi2}`--`\eqref{re6}` drops the squares linearly, claiming an $O(\tau)$ contraction rate.
- **Note**:
  1. On any convergent Picard sequence, $\|p_l^{n+1} - p_{l,s+1}\|_{L^2(\Omega)} \to 0$ as $n \to \infty$ (and equals $0$ at step $1$ whenever $\mathbf{p}^0 = \mathbf{p}_{s+1}$), so no uniform lower bound $M_l > 0$ can hold.
  2. While $\|p_i - p_l\|_{L^2} \le \|\mathbf{p}\|_{[L^2]^2}$ holds when $p_i, p_l \ge 0$ almost everywhere (`norm_valueL_sub_le_of_ae_nonneg`), general signed differences satisfy the sharp factor $\sqrt{2}$ bound $\|e_0 - e_1\|_{L^2} \le \sqrt{2}\|\mathbf{e}\|_{[L^2]^2}$ (`norm_valueL_sub_le_sqrt_two_mul`).
  3. An inequality $a\|e_{\mathrm{next}}\|_{L^2}^2 \le b\|e_{\mathrm{curr}}\|_{L^2}^2$ ($0 < b < a$) does not imply $a\|e_{\mathrm{next}}\|_{L^2} \le b\|e_{\mathrm{curr}}\|_{L^2}$; preserving the quadratic energy scaling yields an $O(\sqrt{\tau})$ contraction rate $\lambda_{\mathrm{Pic}}(\tau) = \sqrt{C_{\mathrm{lip}} / (\tau^{-1} - C_\beta)}$ rather than $O(\tau)$.
- **Counterexamples**:
  - [`counterexample_no_picard_error_lower_bound`](Papers/arxiv_2205_11294/PicardConvergence.lean): on $\mathbf{V}_h \le [H^1_0((0,1)^2)]^2$ with `benchmarkConductivity` and `benchmarkExchange`, exact fixed-point initialization gives $\|e_0^1\|_{L^2} = 0$, and convergent trajectories from $\mathbf{p}^0 = 2\mathbf{p}_{\mathrm{exact}}$ ($\|e_0^0\|_{L^2} > 0$) tend to $0$, giving a counterexample to any $M > 0$.
  - [`counterexample_signed_continuum_diff_norm`](Papers/arxiv_2205_11294/PicardConvergence.lean): constructs a nonzero signed pair $\mathbf{e} = (\psi, -\psi) \in \mathbf{V}_h$ on $(0,1)^2$ with $\|e_0 - e_1\|_{L^2} = \sqrt{2}\|\mathbf{e}\|_{[L^2]^2} > \|\mathbf{e}\|_{[L^2]^2}$.
  - [`counterexample_unsquared_error_implication`](Papers/arxiv_2205_11294/PicardConvergence.lean): constructs nonzero $e_{\mathrm{curr}}, e_{\mathrm{next}} \in V_h$ on $(0,1)^2$ with $\|e_{\mathrm{next}}\|_{L^2}^2 \le \frac{3}{4}\|e_{\mathrm{curr}}\|_{L^2}^2$ while violating $\|e_{\mathrm{next}}\|_{L^2} \le \frac{3}{4}\|e_{\mathrm{curr}}\|_{L^2}$.
- **Formalized statement**: [`picard_error_sq_le_of_symmetric`](Papers/arxiv_2205_11294/PicardContraction.lean), [`picard_error_sq_le_of_asymmetric`](Papers/arxiv_2205_11294/PicardContraction.lean), [`picard_l2_contraction`](Papers/arxiv_2205_11294/PicardContraction.lean), [`contractingWith_subspacePicardMap`](Papers/arxiv_2205_11294/PicardConvergence.lean), and [`existsUnique_q1_backwardEuler_picard_of_asymmetric`](Papers/arxiv_2205_11294/PicardConvergence.lean) establish global uniqueness and unconditional geometric $O(\sqrt{\tau})$ convergence on $\mathbf{V}_h$ and discrete CEM subspaces without any positive lower bound on the error.

---

### 4. Componentwise per-continuum testing on coupled $\mathbf{V}_{\mathrm{ms}}$ (`\eqref{pms0}`, line 1068; `\eqref{ongmspicard}`, line 1080, Section 4.4)

- **Source text**: Both `\eqref{pms0}` (`line 1068`: $a_i(p_{i,h,0} - p_{i,\mathrm{ms},0}, v_i; p_{i,h,0}) + q_i(\mathbf{p}_{h,0} - \mathbf{p}_{\mathrm{ms},0}, v_i; \mathbf{p}_{h,0}) = 0$) and `\eqref{ongmspicard}` (`line 1080`: $(\tau^{-1}(p_{i,\mathrm{ms},s+1}^{n+1} - p_{i,\mathrm{ms},s}), \psi_i) + a_i(p_{i,\mathrm{ms},s+1}^{n+1}, \psi_i; p_{i,\mathrm{ms},s+1}^n) + q_i(\mathbf{p}_{\mathrm{ms},s+1}^{n+1}, \psi_i; \mathbf{p}_{\mathrm{ms},s+1}^n) = (f_{i,s+1}, \psi_i)$) impose $N$ separate equations indexed by $i = 1, \dots, N$ for every test function $\mathbf{v}$ or $\boldsymbol{\psi}$ in the coupled multiscale space $\mathbf{V}_{\mathrm{ms}}$.
- **Note**: On the product space $\mathbf{V}_h = V_h^N$, testing componentwise against $\mathbf{v} \in \mathbf{V}_h$ is equivalent to the coupled Galerkin formulation summed over $i = 1, \dots, N$ because $\mathbf{V}_h$ contains single-continuum basis elements supported in each component $i$. In $\mathbf{V}_{\mathrm{ms}}$ (`\eqref{vms}`), however, the local and global multiscale basis functions couple the continua together, so requiring all $N$ individual continuum residuals to vanish against each basis function yields $N \cdot \dim(\mathbf{V}_{\mathrm{ms}})$ equations for $\dim(\mathbf{V}_{\mathrm{ms}})$ unknowns, overdetermining the discrete system for $N \ge 2$.
- **Counterexamples**: Using the coupled $1$-dimensional dual-continuum CEM space `singleCellDiagMsSubmodule` on $(0,1)^2$ constructed in [`CemDiagonalSpace.lean`](Papers/arxiv_2205_11294/CemDiagonalSpace.lean):
  - [`counterexample_initialCemProjectionComponentwise_overdetermined`](Papers/arxiv_2205_11294/CemOnlineCounterexamples.lean) constructs an explicit nonzero fine-grid datum $\mathbf{p}_{h,0} \in \mathbf{V}_h$ for which literal `IsInitialCemProjectionComponentwise` (`\eqref{pms0}`) has no solution in `singleCellDiagMsSubmodule`, whereas coupled `IsInitialCemProjection` has a unique solution.
  - [`counterexample_cemPicardStepComponentwise_overdetermined`](Papers/arxiv_2205_11294/CemOnlineCounterexamples.lean) constructs an explicit asymmetric forcing $\mathbf{f}_0 \in [L^2((0,1)^2)]^2$ for which literal `IsCemPicardStepComponentwise` (`\eqref{ongmspicard}`) has no solution for any guess, whereas coupled `IsCemPicardStep` has a unique solution for every guess.
- **Formalized statement**: [`IsInitialCemProjection`](Papers/arxiv_2205_11294/CemOnlineScheme.lean) and [`IsCemPicardStep`](Papers/arxiv_2205_11294/CemOnlineScheme.lean) sum over $i = 1, \dots, N$ to obtain well-posed coupled Galerkin formulations on arbitrary subspaces $W \le \mathbf{V}$, coinciding with the literal componentwise equations for $N = 1$ ([`isInitialCemProjectionComponentwise_iff_of_fin_one`](Papers/arxiv_2205_11294/CemOnlineScheme.lean), [`isCemPicardStepComponentwise_iff_of_fin_one`](Papers/arxiv_2205_11294/CemOnlineScheme.lean)).

---

### 5. Fixed step-1 subscript in online time stepping (`\eqref{predatacem}`, Section 4.4, line 1085)

- **Source text**: After halting the Picard iteration at index $\alpha$ during time step $s + 1$, `\eqref{predatacem}` (`line 1085`) reads
  $$\mathbf{p}_{\mathrm{ms}, s+1} = \mathbf{p}_{\mathrm{ms}, 1}^{\alpha},$$
  hardcoding subscript $1$ instead of $s + 1$ on the right-hand side.
- **Note**: Reassigning $\mathbf{p}_{\mathrm{ms}, s+1} = \mathbf{p}_{\mathrm{ms}, 1}^{\alpha}$ at every step $s \ge 1$ replaces every subsequent time level by the first-step iterate, preventing time marching from advancing past step $1$ whenever the solution varies in time (for instance when forcing $\mathbf{f}_2 = 0$ after $\mathbf{f}_1 \ne 0$).
- **Counterexample**: [`counterexample_literal_predatacem_fails_step_two`](Papers/arxiv_2205_11294/CemOnlineCounterexamples.lean) constructs a 2-step trajectory ($T = 2, S = 2, \tau = 1$, $\mathbf{f}_1 \ne 0, \mathbf{f}_2 = 0$) on `singleCellDiagMsSubmodule` where a trajectory satisfies literal `IsLiteralPredatacemTrajectory`, every such trajectory fails `IsCemBackwardEulerTrajectory` at step $s = 1$, and the repaired `IsCemOnlineTrajectory` realizes the exact `IsCemBackwardEulerTrajectory` on the same data.
- **Formalized statement**: [`IsCemOnlineTrajectory`](Papers/arxiv_2205_11294/CemOnlineScheme.lean) updates $\mathbf{p}_{\mathrm{ms}, s+1} = \mathbf{p}_{\mathrm{ms}, s+1}^{\alpha_{s+1}}$ using the $(s+1)$-th halted Picard iterate.

## Source & Attribution

- **Title**: *Constraint Energy Minimizing Generalized Multiscale Finite Element Method for multi-continuum Richards equations*
- **Author(s)**: Tina Mai, Siu Wun Cheung, Jun Sur Richard Park
- **Copyright**: Copyright © 2022 Tina Mai, Siu Wun Cheung, Jun Sur Richard Park (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.11294 (`arXiv:2205.11294v1`); DOI: https://doi.org/10.1016/j.jcp.2023.111915
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Boundaries

- **Formalized under standard Lean axioms**:
  - **Multi-continuum Sobolev framework and variational model (Section 2)**: coupled $H_0^1(\Omega)^N$ spaces (`RichardsSpace`, `MultiContinuumSpace`), Frobenius gradient norms, Rellich--Kondrachov compactness, Poincaré inequalities, conductivity and mass-exchange coefficient families (`IsConductivityFamily`, `HasBoundedSpatialConductivityGrad`, `IsExchangeFamily`, `IsSymmetricExchange`), diffusion/exchange/coupled forms ($a_i, q_i, a_Q$), symmetric coercivity, asymmetric Gårding inequalities, $N = 2$ skew-symmetry defect identity, evolutionary/steady weak formulations, and Lax--Milgram linearized/frozen-state well-posedness.
  - **Fine-grid discretization and Picard iteration (Section 3)**: Cartesian rectangular grids `CartesianBoxGrid` and open-block partitions `OpenBlockPartition`, conforming multilinear finite element spaces $V_h$ (`bilinearQ1Submodule`) and $\mathbf{V}_h = V_h^N$ (`multiContinuumQ1Submodule`), $W^{1,\infty}$ essential inverse bounds, $[L^2(\Omega)]^N$ orthogonal projection $P_h$ (`fineGridL2Proj`), uniform backward-Euler time discretization (`IsBackwardEulerStep`, `IsSubspaceBackwardEulerStep`), Brouwer fixed-point existence under both symmetric and Gårding-bounded asymmetric exchange, Picard step mapping (`subspacePicardMap`), and relative successive-difference halting criterion (`MeetsPicardStoppingCriterion`).
  - **Amended global Picard convergence theory (Appendix A)**: exact variational subtraction identities, two-state diffusion/exchange splittings, sharp $\sqrt{2}$ signed continuum-difference bounds, squared energy contraction inequalities, weighted $(\alpha [L^2]^N + \gamma [H^1_0]^N)$ Banach `ContractingWith` theorem (`contractingWith_subspacePicardMap`), unconditional small-$\tau$ existence, uniqueness, and geometric $O(\sqrt{\tau})$ convergence on $\mathbf{V}_h$ and discrete CEM subspaces, plus three genuine-carrier counterexamples illustrating the adjusted steps in Appendix A.
  - **CEM-GMsFEM offline and online framework (Section 4)**: coarse-grid nodal multilinear partition of unity $\{\chi_k\}$ with uniform bounds on $\sum_k |\nabla \chi_k|^2$, spectral weights $\widetilde{\varkappa}_i$, sample-weighted local/global bilinear forms $A_Q^{(j)}, R^{(j)}, A_Q, R$ and partition additivity, generalized spectral eigenproblems, $\tau$-scaled composite trapezoidal temporal quadrature (with an unscaled counterexample), auxiliary spaces $\mathbf{V}_{\mathrm{aux}}^{(j)}, \mathbf{V}_{\mathrm{aux}}, \mathbf{V}_{\mathrm{aux}}(K_{j,m})$, $\phi$-orthogonality, orthogonal projections $\pi_j, \pi$, global and oversampled localized constrained minimization (`\eqref{eq:min1_glo}`, `\eqref{eq:min1}`) and Brezzi saddle-point equivalence (`\eqref{eq:var1_glo}`, `\eqref{eq:var1}`) under `IsSymmetricExchange Q` (with an asymmetric counterexample), multiscale space $\mathbf{V}_{\mathrm{ms}}$ (`multiscaleSubmodule`) with $\dim(\mathbf{V}_{\mathrm{ms}}) = \sum_j L_j$, online initial projection `IsInitialCemProjection`, coupled online Picard step `IsCemPicardStep`, repaired online trajectory `IsCemOnlineTrajectory`, single-continuum/steady reductions (`Remark \ref{cemgen}`), and genuine-carrier counterexamples on `singleCellDiagMsSubmodule` (`## Formalization Notes`).
  - **Numerical benchmark formulations and non-vacuity syntheses (Section 5)**: $(0,1)^2$ fine/coarse grid dimensions (`benchmarkFineGrid` with $128 \times 128$ cells and $16129$ interior DOFs, `benchmarkCoarseGrid`), Table 1--4 DOF counts (`multiscaleBasisCount`), oversampling formula `oversamplingLayerFormula`, truncated exponential, Gardner--Basha, and asymmetric rational-exchange constitutive models, sinusoidal and exponential source/sink $L^2$ data, relative $L^2$/$H^1$ error metrics, and unified non-vacuity synthesis (`exists_benchmark_cemOnline_pipeline`).
- **Explicit scope boundaries**:
  - The global coercivity and Lipschitz bounds `\eqref{Coercivity}` in Section 2 fail globally on $\mathbb{R}$ for the untruncated exponential conductivity $\kappa(x) e^p$ (proved explicitly in `not_isConductivityFamily_expRichardsConductivity`), and similarly for raw rational exchange / Gardner--Basha laws on unbounded ranges; Section 5 therefore formalizes both the exact untruncated laws (`expRichardsConductivity`, `gardnerBashaKr`, `rationalExchange`) and threshold-truncated models (`truncatedExpConductivity`, `truncatedGardnerBashaConductivity`, `truncatedRationalExchange`) proved identical to the untruncated laws on $|p| \le M$.
  - Floating-point numerical PDE simulation runs, empirical error percentage tables (Tables 1--4), and solution plots (`Figures 3--7`) are outside theorem-proving scope; all discretization counts, stability thresholds, and non-vacuous discrete trajectory existence theorems are formally proved.
  - Several compiled statements in `arXiv:2205.11294v1` require mathematical repairs documented in detail with compiling genuine-carrier counterexamples in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Source section | Core contents |
|:--- |:--- |:--- |
| [`SobolevSpaces.lean`](Papers/arxiv_2205_11294/SobolevSpaces.lean) | Sec. 2 (`\eqref{Coercivity}`) | $V = H^1_0(\Omega)$, $\mathbf{V} = V^N$, Rellich--Kondrachov compactness, Poincaré inequalities, coefficient families |
| [`RectangularMesh.lean`](Papers/arxiv_2205_11294/RectangularMesh.lean) | Sec. 4.1, 4.3 (Figs. 1--2) | `OpenBlockPartition`, `CartesianBoxGrid`, oversampling regions $K_{j,m}$, index sets $Z_j$, $\mathcal{Q}_1$ uniqueness |
| [`BilinearForms.lean`](Papers/arxiv_2205_11294/BilinearForms.lean) | Sec. 2 (`\eqref{ai}`, `\eqref{qi}`) | $a_i, q_i, a_Q$, symmetric coercivity, asymmetric Gårding bound, $N=2$ skew-symmetry defect |
| [`VariationalModel.lean`](Papers/arxiv_2205_11294/VariationalModel.lean) | Sec. 2 (`\eqref{r1e}`, `\eqref{ini}`) | Evolutionary/steady weak Richards formulations, Lax--Milgram solvability, unit-square witnesses |
| [`ConformingQ1.lean`](Papers/arxiv_2205_11294/ConformingQ1.lean) | Sec. 3 (`\eqref{Vh}`) | Conforming $V_h$, $\mathbf{V}_h$, $W^{1,\infty}$ bounds, $P_h$, interior tent basis elements |
| [`PicardDiscretization.lean`](Papers/arxiv_2205_11294/PicardDiscretization.lean) | Sec. 3 (`\eqref{r1ed}`, `\eqref{r1el}`, `\eqref{r1elh}`, `\eqref{pt}`) | Backward-Euler stepping, Brouwer fixed-point existence, `subspacePicardMap`, halting criterion |
| [`PicardDecompositions.lean`](Papers/arxiv_2205_11294/PicardDecompositions.lean) | App. A (`\eqref{in1}`, `\eqref{lhs}`, `\eqref{rhsin1}`) | State-Lipschitz classes, subtraction identities, residual splittings, $\sqrt{2}$ difference bound, contraction rates |
| [`PicardContraction.lean`](Papers/arxiv_2205_11294/PicardContraction.lean) | App. A (`\eqref{in1xi}`) | Squared energy estimates and $O(\sqrt{\tau})$ $[L^2]^N$/$[H^1_0]^N$ Picard contraction |
| [`PicardConvergence.lean`](Papers/arxiv_2205_11294/PicardConvergence.lean) | App. A | Weighted `ContractingWith`, fine-grid convergence theorems, Appendix A counterexamples |
| [`CemPartitionUnity.lean`](Papers/arxiv_2205_11294/CemPartitionUnity.lean) | Sec. 4.1 | Subdomain restriction/zero-extension, nodal partition of unity $\{\chi_k\}$, gradient sum-of-squares bounds |
| [`CemLocalForms.lean`](Papers/arxiv_2205_11294/CemLocalForms.lean) | Sec. 4.1 (`\eqref{eq:bilinear_loc1}`--`\eqref{bis}`) | $\widetilde{\varkappa}_i$, local/global forms $a_Q^{(j)}, r^{(j)}, r$, coercivity, partition additivity |
| [`CemAuxiliary.lean`](Papers/arxiv_2205_11294/CemAuxiliary.lean) | Sec. 4.1--4.2 (`\eqref{lbi}`--`\eqref{lag}`) | Sample-weighted forms, spectral basis, $\tau$-scaled trapezoidal quadrature repair & counterexample |
| [`CemAuxProjection.lean`](Papers/arxiv_2205_11294/CemAuxProjection.lean) | Sec. 4.1, 4.3 | $L^2$ zero-extensions, $\mathbf{V}_0(D)$ density, $\mathbf{V}_{\mathrm{aux}}$, $\phi$-orthogonality, $\pi_j, \pi$, feasible lifts |
| [`CemMultiscaleBasis.lean`](Papers/arxiv_2205_11294/CemMultiscaleBasis.lean) | Sec. 4.3 (`\eqref{eq:min1_glo}`--`\eqref{vms}`) | Minimization/saddle-point equivalence, $\mathbf{V}_{\mathrm{ms}}$ (`multiscaleSubmodule`), dimension $\sum_j L_j$, asymmetric counterexample |
| [`NumericalBenchmarks.lean`](Papers/arxiv_2205_11294/NumericalBenchmarks.lean) | Sec. 5 (Tables 1--4) | Fine/coarse meshes, DOF & oversampling formulas, constitutive laws, forcings, relative errors |
| [`CemOnlineScheme.lean`](Papers/arxiv_2205_11294/CemOnlineScheme.lean) | Sec. 4.4 (`\eqref{pms0}`--`\eqref{predatacem}`, Rem. `\ref{cemgen}`) | Subspace inverse bounds, `IsInitialCemProjection`, `IsCemPicardStep`, `IsCemOnlineTrajectory`, $N=1$/steady reductions |
| [`CemBenchmarkHat.lean`](Papers/arxiv_2205_11294/CemBenchmarkHat.lean) | Sec. 3, 5 | Explicit nonnegative conforming $\mathcal{Q}_1$ pyramid `benchmarkFineHat` and strict $L^2$ positivity pairings |
| [`CemDiagonalSpace.lean`](Papers/arxiv_2205_11294/CemDiagonalSpace.lean) | Sec. 4.3--4.4 | Coupled 1-dimensional space `singleCellDiagMsSubmodule` on $(0,1)^2$ and positivity pairings |
| [`CemOnlineCounterexamples.lean`](Papers/arxiv_2205_11294/CemOnlineCounterexamples.lean) | Sec. 4.4 | Counterexamples to literal componentwise `\eqref{pms0}`/`\eqref{ongmspicard}` and step-1 reset `\eqref{predatacem}` |
| [`CemBenchmarkSynthesis.lean`](Papers/arxiv_2205_11294/CemBenchmarkSynthesis.lean) | Sec. 5 | End-to-end single- and dual-continuum benchmark solvability, $64$-dim CEM trajectory, and unified synthesis |

## Verification

All modules in `Papers.arxiv_2205_11294` build `sorry`-free under `Lean 4.36.0` using strictly standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- `lake build`
