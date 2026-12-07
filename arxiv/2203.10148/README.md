# PiTSBiCG: Parallel in Time Stable Bi-Conjugate Gradient Algorithm

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mohamed Kamel Riahi, *"PiTSBiCG: Parallel in Time Stable Bi-Conjugate Gradient Algorithm"*, [`arXiv:2203.10148`](https://arxiv.org/abs/2203.10148) (`arXiv:2203.10148v1`, 2022-03-18).

## Formalization Notes

The notes below record statement, formula, and modeling notes identified during formalization of Mohamed Kamel Riahi, *"PiTSBiCG: Parallel in Time Stable Bi-Conjugate Gradient Algorithm"* (`arXiv:2203.10148v1`), together with compiling Lean 4 counterexamples, amended statements, and boundary-condition conventions.

---

### 1. Iteration Superscripts in the Parareal Update (Eq. (5))

- **Source location**: Section 2 (*Parallel in time settings*), Eq. (5) (`arXiv:2203.10148v1`).
- **Note**: The printed Parareal predictor–corrector recurrence writes
  $$\lambda_{n+1}^{k+1} = \mathcal{G}_\Delta(\lambda_n^{k+1}) + \mathcal{F}_\Delta(\lambda_n^{k+1}) - \mathcal{G}_\Delta(\lambda_n^{k+1})$$
  carrying iteration superscript $k+1$ on all three right-hand side terms, and states that this update is algebraically equivalent to the preconditioned Richardson system Eq. (6):
  $$\mathbfcal{X}^{k+1} = \mathbfcal{X}^k + \mathbfcal{G}^{-1}(\mathbfcal{B} - \mathbfcal{F}\mathbfcal{X}^k).$$
  Literally, $\mathcal{G}_\Delta(\lambda_n^{k+1})$ cancels identically at every step, collapsing the recurrence to sequential fine propagation $\lambda_{n+1}^{k+1} = \mathcal{F}_\Delta(\lambda_n^{k+1}) = \mathcal{F}_\Delta^{n+1}(\lambda_0)$ independent of $\mathcal{G}_\Delta$ and $\boldsymbol{\Lambda}^k$.
- **Lean counterexample & amended theorem** (`Papers/arxiv_2203_10148/ParallelSettings.lean`):
  - `literalPrintedPararealStep_eq_pow` proves that `literalPrintedPararealStep F G y0 u n = (F ^ n.1) y0`.
  - `literalPrintedPararealStep_ne_algebraic` and `exists_literalPrintedPararealStep_ne_algebraic` exhibit an explicit separation from `pararealAlgebraicStep` for $N = 3$, $F = \frac{1}{2} I$, $G = \frac{1}{4} I$, $x = 0$, and $y_0 \neq 0$.
  - `pararealSchemeStep_eq_pararealAlgebraicStep` proves the algebraic equivalence with Eq. (6) for the standard Parareal recurrence $\lambda_{n+1}^{k+1} = \mathcal{G}_\Delta(\lambda_n^{k+1}) + \mathcal{F}_\Delta(\lambda_n^k) - \mathcal{G}_\Delta(\lambda_n^k)$.

---

### 2. Bottom-Left Block Exponent in the Inverse Operator (Eq. (7))

- **Source location**: Section 3 (*PiTSBiCG method*), Eq. (7) (`arXiv:2203.10148v1`).
- **Note**: In Eq. (4), the unknown vector $\boldsymbol{\Lambda} = (\boldsymbol{\lambda}_0, \dots, \boldsymbol{\lambda}_{N-1})^t$ and the block lower-bidiagonal operator $\mathbfcal{F}$ have $N$ block rows and $N$ block columns indexed by $0, \dots, N-1$. In Eq. (7), the bottom-left $(N-1, 0)$ entry of $\mathbfcal{F}^{-1}$ (and likewise of $\mathbfcal{G}^{-1}$) is printed as $\mathcal{F}_\Delta^N$ (respectively $\mathcal{G}_\Delta^N$) instead of $\mathcal{F}_\Delta^{N-1}$ (respectively $\mathcal{G}_\Delta^{N-1}$).
- **Lean counterexample & amended theorem** (`Papers/arxiv_2203_10148/PreconditionedSystem.lean`):
  - `literalPrintedBlockInv` models the block lower-triangular operator with $\mathcal{F}_\Delta^N$ in the $(N-1, 0)$ entry (`literalPrintedBlockInv_bottomLeft`).
  - `literalPrintedBlockInv_two_ne` and `exists_literalPrintedBlockInv_not_inv` prove on the infinite-dimensional Hilbert space $\ell^2(\mathbb{N}, \mathbb{R})$ for $N = 2$ and $F = \frac{1}{2} I$ that `literalPrintedBlockInv 2 F` fails to be either a left inverse or a right inverse of `blockLowerBidiagOp 2 F`.
  - `blockLowerTriInvOp_comp_right`, `blockLowerTriInvOp_comp_left`, and `blockLowerTriInvOp_bottomLeft` establish the exact two-sided inverse with $(N - 1, 0)$ entry $\mathcal{F}_\Delta^{N-1}$ without invertibility assumptions on $\mathcal{F}_\Delta$.

---

### 3. Search-Direction Index on Shadow Restart and Return Index in Algorithm 1

- **Source location**: Section 3 (*PiTSBiCG method*), Algorithm 1, line 17 and the `Result` statement (`arXiv:2203.10148v1`).
- **Note**:
  1. **Shadow-restart direction assignment (Algorithm 1, line 17)**: Inside the restart branch `if` $|\langle \mathbfcal{R}^{k+1}, \tilde{\mathbfcal{R}} \rangle_{(L^2(\Omega))^N}| \le \epsilon_0$ (line 15), immediately after computing $\mathbfcal{P}^{k+1} \gets \mathbfcal{R}^{k+1} + \beta_k(\mathbfcal{P}^k - \omega_k \mathbfcal{D}^k)$ (line 14) and resetting $\tilde{\mathbfcal{R}} \gets \mathbfcal{R}^{k+1}$ (line 16), line 17 writes $\mathbfcal{P}^k \gets \mathbfcal{R}^{k+1}$ rather than $\mathbfcal{P}^{k+1} \gets \mathbfcal{R}^{k+1}$. Mutating the already-consumed iterate $\mathbfcal{P}^k$ leaves $\mathbfcal{P}^{k+1}$ un-reset whenever $0 < |\langle \mathbfcal{R}^{k+1}, \tilde{\mathbfcal{R}} \rangle| \le \epsilon_0$, $\beta_k \neq 0$, and $\mathbfcal{P}^k - \omega_k \mathbfcal{D}^k \neq 0$.
  2. **Post-increment return iterate (Algorithm 1, `Result` statement)**: At the end of the `while` loop (`\|\mathbfcal{R}^k\|_{N,\infty} > \epsilon`), line 18 increments $k \gets k + 1$ before re-testing the loop guard, and the final `Result` statement returns $\mathbfcal{X}^\star = \mathbfcal{X}^{k+1}$ rather than the stopping iterate $\mathbfcal{X}^k$ that satisfied $\|\mathbfcal{R}^k\|_{N,\infty} \le \epsilon$. When $0 < \|\mathbfcal{R}^k\|_{N,\infty} \le \epsilon$, $\mathbfcal{X}^{k+1}$ executes an extra unguarded step after the stopping criterion has already been met.
- **Lean counterexamples & repaired declarations** (`Papers/arxiv_2203_10148/PiTSBiCGAlgorithm.lean`):
  - `literalPrintedPiTSBiCGStep_p_ne_of_restart` and `exists_literalPrintedPiTSBiCGStep_ne_repaired` construct an explicit witness on $\ell^2(\mathbb{N}, \mathbb{R})$ ($N = 2$, $F = \frac{1}{2}I + \frac{1}{2}S_R$, $G = I$, $\epsilon_0 = \frac{1}{5}$, $x_0 = 0$) where $|\langle \mathbfcal{R}^1, \mathbfcal{R}^0 \rangle| = \frac{9}{70} \le \epsilon_0$ triggers the restart branch and $\mathbfcal{R}^1 \neq 0$, showing `(pitsbicgStep 2 F G eps0 st0).p = r_1` whereas `(literalPrintedPiTSBiCGStep 2 F G eps0 st0).p ≠ r_1`.
  - `exists_literalPrintedPiTSBiCGResult_ne_stopping` constructs an explicit witness on $\ell^2(\mathbb{N}, \mathbb{R})$ with $\|\mathbfcal{R}^0\|_{2,\infty} = \frac{1}{2} \le 1 = \epsilon$ where the loop exits at $k = 0$ with `(pitsbicgExecute ...).x = x_0 = 0`, whereas `literalPrintedPiTSBiCGResult` returns $\mathbfcal{X}^1 \neq \mathbfcal{X}^0$.
  - `pitsbicgStep`, `pitsbicgWhile`, and `pitsbicgExecute` formalize the repaired shadow-restart reset and unbounded/fuel-bounded stopping iterate (`pitsbicgWhile_stopping_le`, `pitsbicgExecute_stopping_le`, `pitsbicgExecute_eq_of_pitsbicgStopIndex_le`, `pitsbicgRun_contraction_of_coarse_defect`).

---

### 4. Sign of the Divergence Diffusion Term in Eq. (9)

- **Source location**: Section 4 (*Numerical evidences*), Eq. (9) (`arXiv:2203.10148v1`).
- **Note**: The parabolic advection–diffusion–reaction equation in Eq. (9) prints
  $$\frac{\partial}{\partial t} y(t,x) + \mathbf{u} \cdot \nabla y(t,x) + \nabla \cdot (\mu(t,x) \nabla y) + r(t,x) y(t,x) = f(t,x)$$
  with a plus sign in front of $\nabla \cdot (\mu(t,x) \nabla y)$ rather than $-\nabla \cdot (\mu(t,x) \nabla y)$. For $\mu > 0$, the printed sign corresponds to the anti-elliptic principal coefficient $a = -\mu I$ in divergence form $-\partial_i(a^{ij}\partial_j y)$, yielding a backward-in-time diffusion operator whose Dirichlet energy form is strictly negative on $H^1_0(\Omega) \setminus \{0\}$, whereas the forward Backward Euler time-marching scheme and benchmark parameters ($\mu = 1$ and $\mu = 0.1$) in Section 4 correspond to the standard forward parabolic operator with $-\nabla \cdot (\mu(t,x) \nabla y)$.
- **Lean counterexamples & amended theorems** (`Papers/arxiv_2203_10148/AdvectionDiffusionReaction.lean`):
  - `energyFormH1_negDiffusivity_neg`, `not_uniformlyEllipticOn_negDiffusivity`, and `not_isCoercive_negDiffusivity` prove on $\Omega = (-1/2, 1/2)^2$ and $H^1_0(\Omega)$ (`TauCeti.W1p0 MeasureTheory.volume unitSquareDomain 2`) that `diffusivityMatrix (-mu)` ($\mu > 0$) has a strictly negative quadratic form on every $w \in H^1_0(\Omega)$ with $\nabla w \neq 0$ (`exists_w1p0_gradient_ne_zero`) and fails both uniform ellipticity and coercivity.
  - `isCoercive_posDiffusivity`, `exists_parabolicWeakSolution_advectionDiffusionReaction`, and `isCoercive_backwardEuler_advectionDiffusionReaction` establish uniform ellipticity, parabolic weak-solution well-posedness on $[0, 6.4]$, and Backward Euler coercivity and unique solvability for the repaired forward operator $-\nabla \cdot (\mu \nabla y) + \mathbf{u} \cdot \nabla y + r y$ across all three benchmark regimes.

---

### 5. Boundary Conditions and Coefficient Generality in Eq. (9)

- **Source location**: Section 4 (*Numerical evidences*), Eq. (9) (`arXiv:2203.10148v1`).
- **Note**: Eq. (9) prints both a Dirichlet condition ($y(t,x) = g(t,x)$) and a Neumann condition ($\frac{\partial y}{\partial \vec{n}}(t,x) = h(t,x)$) on the full lateral boundary $[0, T] \times \partial\Omega$, without specifying $g$, $h$, or a boundary partition, and writes time- and space-dependent coefficients $\mu(t,x)$, $r(t,x)$ alongside the constant benchmark values. Imposing both conditions simultaneously across the entire boundary $\partial\Omega$ is overdetermined.
- **Lean overdetermination proofs & general formalizations**:
  - `Papers/arxiv_2203_10148/AdvectionDiffusionReactionBC.lean` formally proves that simultaneous homogeneous Dirichlet ($y \in H^1_0(\Omega)$) and weak homogeneous Neumann conditions across all of $\partial\Omega$ admit no weak solution for constant forcing $f = 1$, both for the stationary Laplacian $-\Delta y = 1$ (`not_exists_laplacian_simultaneous_dirichlet_neumann`) and for any Backward Euler step $(I - dt\,\Delta) y = 1$ with $dt > 0$ (`not_exists_backwardEuler_simultaneous_dirichlet_neumann`).
  - `Papers/arxiv_2203_10148/AdvectionDiffusionReaction.lean` formalizes the three Section 4 benchmark regimes under homogeneous Dirichlet boundary conditions in $H^1_0(\Omega)$ (`TauCeti.W1p0 MeasureTheory.volume unitSquareDomain 2`) and constant $(\mu, r)$.
  - `Papers/arxiv_2203_10148/AdvectionDiffusionReactionBC.lean` generalizes both parabolic weak-solution well-posedness and Backward Euler solvability to arbitrary jointly measurable bounded time- and space-dependent coefficients $(\mu(t,x), \mathbf{u}(t,x), r(t,x))$ (`IsParabolicWeakSolutionTD`, `exists_parabolicWeakSolutionTD`, `unique_parabolicWeakSolutionTD`) and arbitrary non-homogeneous Dirichlet boundary data $y - g \in H^1_0(\Omega)$ (`IsParabolicWeakSolutionDirichletBC`, `exists_parabolicWeakSolutionDirichletBC`, `exists_parabolicWeakSolutionDirichletBC_const`, `unique_parabolicWeakSolutionDirichletBC`, `existsUnique_backwardEuler_dirichlet`, `existsUnique_backwardEuler_dirichlet_diffusion`, `existsUnique_backwardEuler_dirichlet_diffusionReaction`, `existsUnique_backwardEuler_dirichlet_advectionDiffusionReaction`).

## Source & Attribution

- **Title**: *PiTSBiCG: Parallel in Time Stable Bi-Conjugate Gradient Algorithm*
- **Author(s)**: Mohamed Kamel Riahi
- **Copyright**: Copyright © 2022 Mohamed Kamel Riahi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.10148 (`arXiv:2203.10148v1`); arXiv math.NA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, operator identities, Krylov subspace theorems, finite-step termination and contraction bounds, and PDE well-posedness and coercivity theorems in `arXiv:2203.10148v1` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms:

- **Time-Domain Decomposition & Multiple-Shooting System (Section 2, Eqs. (1)–(6))**: Uniform time grid $0 = T_0 < T_1 < \dots < T_N = T$ (`subintervalStep`, `timeBreakpoint`), sub-interval continuity conditions (`IsContinuityCondition`, `IsForcedContinuityCondition`), block lower-bidiagonal operators $\mathbfcal{F}$ and $\mathbfcal{G}$ (`fineSystemOp`, `coarseSystemOp`), explicit lower-triangular inverse $\mathbfcal{G}^{-1}$ (`coarseSystemInvOp`), mild, classical, forced/inhomogeneous, sub-interval, and two-parameter evolution-family Cauchy problem solutions (`mildSolution_solves_fineSystemOp`, `classicalSolution_solves_fineSystemOp`, `forcedSubintervalSource`, `forcedMildSolution_solves_fineSystemOp`, `subintervalMildSolution_continuity_iff_fineSystemOp`, `IsEvolutionFamily`, `evolutionFamily_solves_fineSystemOp`), and the algebraic equivalence between the Parareal predictor–corrector scheme and preconditioned Richardson iteration (`pararealSchemeStep_eq_pararealAlgebraicStep`, `pararealAlgebraicStep_iterate_eq_exact`).
- **Preconditioned Block Operator & Krylov Structure (Section 3, Eqs. (7)–(8))**: Block-structured Hilbert space $\mathrm{BlockHilbert}\ H\ N = \ell^2(\mathrm{Fin}\ N; H)$ with block inner product $\langle x, y \rangle = \sum_{n=0}^{N-1} \langle x_n, y_n \rangle$ and supremum stopping norm $\|\cdot\|_{N,\infty}$ (`blockInfNorm`), primal and dual Krylov subspaces $\mathbfcal{K}_m$ and $\mathbfcal{L}_m$ (`primalKrylov`, `dualKrylov`), matrix-free sequential forward substitution (`forwardSubSolve`), left-preconditioned operator $\mathbfcal{G}^{-1}\mathbfcal{F}$ (`precondOp`), exact index-$N$ nilpotency $(\mathbfcal{G}^{-1}\mathbfcal{F} - I)^N = 0$ (`precondOp_sub_id_pow_eq_zero`), dimension-independent primal and dual Krylov stabilization at step $N$ (`primalKrylov_stabilizes`, `dualKrylov_stabilizes`), and $L^2$-in-time coarse-defect norm bounds (`norm_precondOp_sub_id_le`).
- **PiTSBiCG Algorithm & Convergence (Section 3, Algorithm 1)**: Complete state and transition formalization (`PiTSBiCGState`, `pitsbicgInit`, `pitsbicgStep`, `pitsbicgUnrestartedRun`, `pitsbicgRun`, `pitsbicgExecute`, unbounded `while`-loop semantics `PitsbicgTerminates`, `pitsbicgStopIndex`, `pitsbicgWhile`, `pitsbicgExecute_eq_of_pitsbicgStopIndex_le`) over arbitrary real Hilbert spaces $H$, proving unconditional residual invariance (`pitsbicgRun_residual_invariant`, `pitsbicgRun_shooting_residual`), zero-residual fixed-point preservation (`pitsbicgStep_eq_self_of_r_eq_zero`), steepest-descent Petrov–Galerkin orthogonality and global 1D residual minimization (`pitsbicg_omega_orthogonal`, `pitsbicg_omega_optimal`), Krylov subspace containment (`pitsbicgRun_mem_primalKrylov`), unconditional one-step termination when $\mathcal{G}_\Delta = \mathcal{F}_\Delta$ (`pitsbicgRun_exact_precond_one_step`, `pitsbicgWhile_exact_precond`), exact termination in at most $N$ steps under non-breakdown (`pitsbicgUnrestartedRun_exact_of_le`), and non-breakdown and contraction bounds under small coarse-propagator defect (`pitsbicgRun_contraction_of_coarse_defect`, `pitsbicg_coercive_residual_drop`).
- **Advection–Diffusion–Reaction Benchmarks, Boundary Generality & Non-Vacuity Witness (Section 4, Eq. (9))**: Open unit square $\Omega = (-1/2, 1/2)^2 \subset \mathbb{R}^2$ (`unitSquareDomain`, `volume_unitSquareDomain`), infinite-dimensional state space `StateSpaceL2` ($L^2(\Omega)$), Gaussian initial condition $y_0(x) = \exp(-c\|x\|^2)$ (`gaussianInitial`), parabolic weak-solution existence and uniqueness on $[0, 6.4]$ for all three benchmark regimes (Diffusion, Diffusion–Reaction, and Advection–Diffusion–Reaction with rotational velocity $\mathbf{u}(x_0, x_1) = (-x_1, x_0)$), general time- and space-dependent $(\mu(t,x), \mathbf{u}(t,x), r(t,x))$ and non-homogeneous Dirichlet boundary data $y - g \in H^1_0(\Omega)$ (`IsParabolicWeakSolutionTD`, `IsParabolicWeakSolutionDirichletBC`, `existsUnique_backwardEuler_dirichlet`), formal overdetermination of simultaneous Dirichlet and Neumann conditions across all of $\partial\Omega$ (`not_exists_laplacian_simultaneous_dirichlet_neumann`, `not_exists_backwardEuler_simultaneous_dirichlet_neumann`), strict coercivity and unique solvability of the Backward Euler step operator $I + dt\,L$ at $dt = 10^{-3}$, and an end-to-end joint non-vacuity and contraction witness on $(L^2(\Omega))^4$ (`exists_adr_pitsbicg_joint_witness`). Empirical FreeFem++ numerical plots and multi-CPU wall-clock timings in Section 4 (Figure 1) are empirical software benchmarks rather than formal theorems and are not executed in Lean.

## Module Organization

| Module | Source Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_2203_10148.ParallelSettings` | Section 2 | `timeBreakpoint`, `fineSystemOp`, `IsContinuityCondition`, `IsForcedContinuityCondition`, `mildSolution_solves_fineSystemOp`, `forcedMildSolution_solves_fineSystemOp`, `subintervalMildSolution_continuity_iff_fineSystemOp`, `IsEvolutionFamily`, `evolutionFamily_solves_fineSystemOp`, `pararealSchemeStep_eq_pararealAlgebraicStep`, `exists_literalPrintedPararealStep_ne_algebraic` |
| `Papers.arxiv_2203_10148.PreconditionedSystem` | Section 3 (system & preconditioner) | `BlockHilbert`, `blockInfNorm`, `primalKrylov`, `dualKrylov`, `blockLowerTriInvOp`, `forwardSubSolve`, `precondOp`, `precondOp_sub_id_pow_eq_zero`, `primalKrylov_stabilizes`, `dualKrylov_stabilizes`, `exists_literalPrintedBlockInv_not_inv` |
| `Papers.arxiv_2203_10148.PiTSBiCGAlgorithm` | Section 3 (Algorithm 1) | `PiTSBiCGState`, `pitsbicgInit`, `pitsbicgStep`, `pitsbicgRun`, `pitsbicgExecute`, `pitsbicgStopIndex`, `pitsbicgWhile`, `pitsbicgRun_residual_invariant`, `pitsbicg_omega_optimal`, `pitsbicgRun_exact_precond_one_step`, `pitsbicgWhile_exact_precond`, `pitsbicgUnrestartedRun_exact_of_le`, `pitsbicgRun_contraction_of_coarse_defect`, `exists_literalPrintedPiTSBiCGStep_ne_repaired`, `exists_literalPrintedPiTSBiCGResult_ne_stopping` |
| `Papers.arxiv_2203_10148.AdvectionDiffusionReaction` | Section 4 (ADR PDE benchmarks) | `unitSquareDomain`, `StateSpaceL2`, `gaussianInitial`, `IsParabolicWeakSolution`, `exists_parabolicWeakSolution_advectionDiffusionReaction`, `isCoercive_backwardEuler_advectionDiffusionReaction`, `energyFormH1_negDiffusivity_neg`, `exists_adr_pitsbicg_joint_witness`, `adr_pitsbicg_finite_termination`, `exists_adr_pitsbicg_finite_termination_witness` |
| `Papers.arxiv_2203_10148.AdvectionDiffusionReactionBC` | Section 4 (Eq. (9) boundary generality & overdetermination) | `volume_unitSquareDomain`, `not_exists_laplacian_simultaneous_dirichlet_neumann`, `not_exists_backwardEuler_simultaneous_dirichlet_neumann`, `IsParabolicWeakSolutionTD`, `exists_parabolicWeakSolutionTD`, `IsParabolicWeakSolutionDirichletBC`, `exists_parabolicWeakSolutionDirichletBC`, `unique_parabolicWeakSolutionDirichletBC`, `existsUnique_backwardEuler_dirichlet`, `existsUnique_backwardEuler_dirichlet_advectionDiffusionReaction` |
