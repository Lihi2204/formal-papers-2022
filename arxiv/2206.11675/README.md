# Convexification Numerical Method for a Coefficient Inverse Problem for the Radiative Transport Equation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Convexification Numerical Method for a Coefficient Inverse Problem for the Radiative Transport Equation*
- **Author(s)**: Michael V. Klibanov, Jingzhi Li, Loc H. Nguyen, Zhipeng Yang
- **Copyright**: Copyright © 2022 Michael V. Klibanov, Jingzhi Li, Loc H. Nguyen, Zhipeng Yang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.11675 (`arXiv:2206.11675v1`); arXiv math.NA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview & Scope

This directory contains a Lean 4 formalization of the analytical theory in `TRv4.tex` (`arXiv:2206.11675v1`), covering:

- **Section 2 (Forward Problem)**: spatial geometry, smooth point-source mollifier, directional-derivative radiative transport equation `(2.10)`–`(2.18)`, Volterra integral-equation equivalence `(2.32)`, joint $C^1$ regularity away from the source diagonal, and **Theorem 2.1** (global existence, uniqueness, sharp attenuated positivity, and far-field behavior).
- **Section 3 (Logarithmic Transform, Orthonormal Basis, Galerkin System, and Semi-Discrete Spaces)**: logarithmic elimination of the unknown emission coefficient `(3.1)`–`(3.8)`, Klibanov's complete orthonormal exponential-polynomial basis `(3.9)`–`(3.11)` and **Remark 3.1**, Galerkin projection `(3.12)`–`(3.21)`, semi-discrete Sobolev spaces $H_N^{1,h}(\Omega^h)$ and $H_{N,0}^{1,h}(\Omega^h)$, boundary traces, Sobolev embedding `(3.29)`, semi-discrete operators `(3.30)`–`(3.34)`, and coefficient reconstruction `(3.35)`–`(3.37)`.
- **Sections 4 & 5 (Convexification and Global Convergence Analysis)**: **Lemma 4.1**, **Corollary 4.1**, the Carleman-weighted cost functional $J_\lambda$, **Theorem 4.1** (Carleman estimate), **Theorem 4.2** (Fréchet differentiability, Lipschitz gradient, strong convexity on $\overline{B(R, P^h)}$, unique minimizer, and variational inequality), **Theorem 4.3** (uniqueness of the semi-discrete CIP), **Theorem 4.4** (accuracy estimate under data noise $\delta$), **Theorem 4.5** (global linear convergence of gradient descent for both the state $W_n^h$ and the reconstructed coefficient $a_n^h$), and a joint non-vacuity instantiation on a non-degenerate system.
- **Section 6 (Numerical Studies)**: the analytical Henyey–Greenstein scattering kernel `(6.2)` is formalized in `Geometry.lean` (`henyeyGreensteinKernel`, symmetry, positivity, and smoothness). The remaining content of Section 6 consists of numerical simulations and reconstruction plots (`plot_*.eps.png`), which are empirical demonstrations rather than formal mathematical theorems.

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2206_11675`. Eight minor discrepancies in the compiled preprint (`TRv4.tex`) were identified during formalization; each is documented in [Formalization Notes](#formalization-notes) with both a machine-checked counterexample and a sharp repaired theorem used throughout the downstream proofs.

---

## Module Map

Entrypoint: `Papers/arxiv_2206_11675.lean` (re-exports all 19 modules below).

| Module | Contents |
|---|---|
| `Geometry.lean` | Prisms $\Omega, \overline{\Omega}$, boundary faces, slabs $D^{n+1}, D_a^{n+1}$, source segment $\Gamma_d$, smooth mollifier `rteSourceMollifier`, sign-error disproofs for `(2.7)`/`(2.8)` (`\label{2.5}`/`\label{2.50}`), ray direction `rteRayDir` and `(3.6)` bounds, Henyey–Greenstein kernel `(6.2)`. |
| `ExponentialBasis.lean` | Orthonormal basis `klibanovBasis` via Gram–Schmidt on $e^\alpha \alpha^s$, completeness in $L^2(-d, d)$, derivative matrix `klibanovDerivMatrix` ($\det = 1$), **Remark 3.1**, **Lemma 4.1**, and matrix perturbation invertibility. |
| `SemiDiscreteSpaces.lean` | Semi-discrete grids, `SemiDiscreteL2`, Carleman weight `carlemanWeightL2`, `SemiDiscreteH1`, horizontal finite differences `semiDiscreteDiffX`, vertical derivative `semiDiscreteDerivY`, and norm `semiDiscreteH1Norm`. |
| `SemiDiscreteBoundary.lean` | Boundary traces `SemiDiscreteBoundaryTrace`, trace operator `semiDiscreteTrace`, boundary lift, real Hilbert space `SemiDiscreteH10`, and affine balls `semiDiscreteBall` / `semiDiscreteClosedBall`. |
| `SemiDiscreteCarleman.lean` | Continuous representative `semiDiscreteRep`, interior Sobolev embedding `(3.29)` (`\label{3.41}`) + `m = 2` boundary counterexample, and 1D Carleman identity `(5.4)` with bounds `(5.5)`, `(5.6)` (`\label{5.50}`). |
| `HilbertConvexOpt.lean` | Abstract strongly convex Hilbert optimization, affine trace-ball reduction + empty-ball counterexample (`exists_empty_semiDiscreteClosedBall`), and Carleman-weighted Agmon–Young inequalities. |
| `GalerkinMatrices.lean` | Modal expansion, boundary Fourier coefficients, Galerkin matrices $A_{n+1}, A_i$, principal matrix `rtePrincipalMatrix` ($M_N^T + A_{n+1}$) vs literal `rtePrincipalMatrixLit` ($M_N + A_{n+1}$) + asymmetry proof, invertibility threshold $a_0 > 1$, normalized matrices $G_i$, pointwise transport coercivity. |
| `NonlinearReaction.lean` | Nonlinear reaction term `rteNonlinearReaction`, Fréchet differentiability, Jacobian Lipschitz bounds, and uniform Taylor estimates `(4.5)`–`(4.8)` (`\label{4.5}`–`\label{4.61}`). |
| `ForwardProblem.lean` | Forward RTE predicate `IsForwardRTESolution` `(2.10)`–`(2.18)`, optical depth, ballistic radiance, integral operator `rteIntegralRHS`, and PDE $\leftrightarrow$ integral-equation `(2.32)` (`\label{2.25}`) equivalence. |
| `ForwardRegularity.lean` | Joint $C^1$ regularity of solutions of the integral equation away from the source diagonal $\mathbf{x} = \mathbf{x}_\alpha$ (`contDiffOn_of_eq_rteIntegralRHS`). |
| `ForwardSolvability.lean` | **Theorem 2.1** (`existsUnique_forwardRTESolution`): global existence, uniqueness, ballistic formula on $y \le a$, sharp attenuated positivity $u \ge e^{-p} m_0 \ge m_{\mathrm{att}} > 0$ on $\overline{\Omega} \times [-d, d]$, and far-field value $u = m_0$. |
| `ForwardCounterexamples.lean` | Counterexamples for the three Theorem 2.1 notes: `(2.20)` (`\label{2.16}`) unattenuated lower bound, `(2.22)` (`\label{2.18}`) far-field vanishing, and source-point $C^1$ regularity at $\mathbf{x} = \mathbf{x}_\alpha$. |
| `LogTransform.lean` | Logarithmic transform `(3.1)`–`(3.8)`, elimination of $a(\mathbf{x})$ via $\partial_\alpha$, and Galerkin projection `(3.12)`–`(3.17)`. |
| `SemiDiscreteOperators.lean` | Semi-discrete operators `(3.30)`–`(3.34)`, **Corollary 4.1**, **Theorem 4.1** (`carleman_normLinOp_ge`, `carleman_normLinOp_toH1_ge` with sharp factor $1/4$) + unit-factor counterexamples, and weighted cost functional `rteCostFunctional`. |
| `CostFunctionalGrad.lean` | Fréchet gradient `rteCostGrad` in $H_{N,0}^{1,h}(\Omega^h)$ and its Lipschitz continuity `(4.13)` (`\label{4.80}`). |
| `Convexification.lean` | **Theorem 4.2** (`theorem4_2_part1`, `theorem4_2_part2`, `theorem4_2_part3`, `theorem4_2`): Fréchet derivative, strong convexity on $\overline{B(R, P^h)}$, unique minimizer, and variational inequality `(4.17)` (`\label{4.10}`). |
| `CoeffReconstruction.lean` | Coefficient reconstruction `(3.35)`–`(3.37)` (`rteReconstructCoeff`), consistency with `(3.2)`, Lipschitz continuity on bounded balls (`exists_lip_rteReconstructCoeff`), and small-$d$ lower-bound blowup. |
| `GlobalConvergence.lean` | **Theorem 4.3** (`theorem4_3`), **Theorem 4.4** (`theorem4_4`), and **Theorem 4.5** (`theorem4_5`, `theorem4_5_third_margin`). |
| `GlobalConvergenceCounterexamples.lean` | Counterexamples for omitted `(3.31)` (`\label{3.43}`) in Theorem 4.3 (`not_theorem4_3_without_boundary`) and unscaled `(4.31)` (`\label{4.22}`) in Theorem 4.5 (`not_theorem4_5_unscaled_4_22`), plus joint non-vacuity realization (`exists_joint_nonvacuous_convergence_system`). |

---

## Correspondence of Named Results

| Paper Reference (`TRv4.tex`) | Lean Declaration (`Papers.arxiv_2206_11675.*`) | Notes |
|---|---|---|
| Theorem 2.1 (`TRv4.tex:419-442`) | `existsUnique_forwardRTESolution` (`ForwardSolvability.lean`) | Sharp repair (see [Formalization Notes](#formalization-notes) §2); counterexamples in `ForwardCounterexamples.lean`. |
| Remark 3.1 (`TRv4.tex:805-815`) | `not_isUnit_derivInnerMatrix_of_const_zero` (`ExponentialBasis.lean`) | Non-invertibility of derivative Gram matrix when $\Psi_0' \equiv 0$. |
| Lemma 4.1 (`TRv4.tex:1244-1251`) | `exists_pos_forall_norm_mulVec_sq_ge` (`ExponentialBasis.lean`) | Coercivity of an invertible real $k \times k$ matrix. |
| Corollary 4.1 (`TRv4.tex:1253-1282`) | `corollary4_1_pointwise`, `corollary4_1_L2`, `corollary4_1_carlemanL2`, `corollary4_1_residual_carlemanL2` (`SemiDiscreteOperators.lean`) | Pointwise, $L^2$, and Carleman-weighted coercivity. |
| Theorem 4.1 (`TRv4.tex:1299-1315`) | `carleman_normLinOp_ge`, `carleman_normLinOp_toH1_ge` (`SemiDiscreteOperators.lean`) | Sharp factor $1/4$ (see [Formalization Notes](#formalization-notes) §6); unit-factor counterexamples in `SemiDiscreteOperators.lean`. |
| Theorem 4.2 (`TRv4.tex:1318-1371`) | `theorem4_2_part1`, `theorem4_2_part2`, `theorem4_2_part3`, `theorem4_2` (`Convexification.lean`) | Requires non-empty $\overline{B(R, P^h)}$ (see [Formalization Notes](#formalization-notes) §5). |
| Theorem 4.3 (`TRv4.tex:1378-1382`) | `theorem4_3`, `theorem4_3_h0` (`GlobalConvergence.lean`) | Includes boundary condition `(3.31)` (`\label{3.43}`, see [Formalization Notes](#formalization-notes) §7). |
| Theorem 4.4 (`TRv4.tex:1423-1445`) | `theorem4_4`, `theorem4_4_at_threshold2`, `theorem4_4_ball`, `theorem4_4_third` (`GlobalConvergence.lean`) | Noise-stability estimate `(4.26)` (`\label{4.17}`). |
| Theorem 4.5 (`TRv4.tex:1463-1495`) | `theorem4_5`, `theorem4_5_third_margin` (`GlobalConvergence.lean`) | Scaled coefficient bound with $C_a$ (see [Formalization Notes](#formalization-notes) §8). |
| Joint non-vacuity | `exists_joint_nonvacuous_convergence_system` (`GlobalConvergenceCounterexamples.lean`) | Concrete non-trivial system ($n=1, N=2, m=3$, smooth compactly supported $\mu_s \ne 0$, Henyey–Greenstein $K$) jointly witnessing Theorems 4.2–4.5. |

## Formalization Notes

This document records mathematical discrepancies identified in the compiled source
`TRv4.tex` of Michael V. Klibanov, Jingzhi Li, Loc H. Nguyen, and
Zhipeng Yang, *"Convexification Numerical Method for a Coefficient Inverse Problem for the
Radiative Transport Equation"* (`arXiv:2206.11675v1`). Each entry below is accompanied by a
machine-checked counterexample under standard Lean axioms and the corresponding sharp repaired
statement proved in `Papers/arxiv_2206_11675/`.

---

### 1. Source Mollifier Exponent Sign — `(2.7)` and `(2.8)` (`\label{2.5}` and `\label{2.50}`, `TRv4.tex:300-315`)

- **Source statement**: Equations `(2.7)` and `(2.8)` (`\label{2.5}` and `\label{2.50}`, `TRv4.tex:300-315`) define the smooth
  mollifier $f(\mathbf{x})$ for $|\mathbf{x}| < \varepsilon$ using a positive exponent
  $\exp\!\bigl(|\mathbf{x}|^2 / (\varepsilon^2 - |\mathbf{x}|^2)\bigr)$ and assert that a
  normalization constant $C_\varepsilon$ makes $\int_{|\mathbf{x}| < \varepsilon} f(\mathbf{x})\,d\mathbf{x} = 1$
  and $f \in C^\infty(\mathbb{R}^{n+1})$.
- **Discrepancy**: As $|\mathbf{x}| \to \varepsilon^-$, the positive exponent diverges to
  $+\infty$ faster than any inverse power of $\varepsilon - |\mathbf{x}|$. Consequently, the
  literal integrand is not integrable on $B(0, \varepsilon)$, no normalization constant
  $C_\varepsilon$ exists, and no nonzero scalar multiple is continuous on $\mathbb{R}^{n+1}$.
- **Formal counterexamples** (`Papers/arxiv_2206_11675/Geometry.lean`):
  - `Papers.arxiv_2206_11675.lintegral_rteLiteralBumpRaw_eq_top`
  - `Papers.arxiv_2206_11675.not_integrableOn_rteLiteralBumpRaw`
  - `Papers.arxiv_2206_11675.not_exists_normConst_rteLiteralBumpRaw`
  - `Papers.arxiv_2206_11675.not_continuous_smul_rteLiteralBumpRaw`
- **Repair**: Using the standard negative-exponent mollifier
  $\exp\!\bigl(-|\mathbf{x}|^2 / (\varepsilon^2 - |\mathbf{x}|^2)\bigr)$ on
  $|\mathbf{x}| < \varepsilon$ (and $0$ outside) yields a smooth, compactly supported,
  unit-integral radial mollifier (`Papers.arxiv_2206_11675.rteSourceMollifier`).

---

### 2. Forward Problem Regularity, Positivity Constant, and Far-Field Value — Theorem 2.1 (`TRv4.tex:419-442`)

Theorem 2.1 (`TRv4.tex:419-442`) contains three distinct discrepancies between the stated
conclusions and the forward radiative transport problem `(2.10)`–`(2.18)`:

### 2a. Unattenuated lower bound `(2.20)`–`(2.21)` (`\label{2.16}`–`\label{2.17}`, `TRv4.tex:426-435`)

- **Source statement**: Inequality `(2.20)` (`\label{2.16}`) asserts $u(\mathbf{x}, \alpha) \ge m$ on
  $\overline{\Omega} \times [-d, d]$, where $m$ in `(2.21)` (`\label{2.17}`) is the unattenuated ballistic line
  integral $m_0 = \int_0^\varepsilon f(s\,\mathbf{e})\,ds$.
- **Discrepancy**: From `(2.32)` (`\label{2.25}`), the solution satisfies
  $u(\mathbf{x}, \alpha) \ge e^{-p(\mathbf{x}, \alpha)} u_0(\mathbf{x}, \alpha)$ where
  $p(\mathbf{x}, \alpha) = \int_{L(\mathbf{x}, \mathbf{x}_\alpha)} a(\mathbf{x}(s))\,ds$ is the
  optical depth. When $\mu_s = 0$ and $\mu_a > 0$ on an open subset of $\Omega$, the exact solution
  is $u(\mathbf{x}, \alpha) = e^{-p(\mathbf{x}, \alpha)} m_0 < m_0$ strictly at points downstream
  of the support of $\mu_a$.
- **Formal counterexample** (`Papers/arxiv_2206_11675/ForwardCounterexamples.lean`):
  - `Papers.arxiv_2206_11675.not_forwardRTESolution_ge_unattenuated_min`

### 2b. Far-field value `(2.22)` (`\label{2.18}`, `TRv4.tex:436-442`)

- **Source statement**: Equation `(2.22)` (`\label{2.18}`) states that for sufficiently large $X > A$,
  $u(\mathbf{x}, \alpha) = 0$ whenever $|x_1|, \dots, |x_n| > X$ and $\alpha \in (-d, d)$.
- **Discrepancy**: For any ray from $\mathbf{x}_\alpha \in \Gamma_d$ to a point $\mathbf{x}$ with
  $|\mathbf{x} - \mathbf{x}_\alpha| \ge \varepsilon$ that avoids $\Omega$, the scattering and
  attenuation terms vanish, so the transport equation integrates to the strictly positive
  ballistic constant $u(\mathbf{x}, \alpha) = u_0(\mathbf{x}, \alpha) = m_0 > 0$, never $0$ (in
  particular, on $D_a^{n+1}$ and in vacuum $\mu_a = \mu_s = 0$).
- **Formal counterexamples** (`Papers/arxiv_2206_11675/ForwardCounterexamples.lean`):
  - `Papers.arxiv_2206_11675.not_forwardRTESolution_far_field_zero`
  - `Papers.arxiv_2206_11675.not_forwardRTESolution_far_field_zero_upperSlab`
  - `Papers.arxiv_2206_11675.exists_forwardRTESolution_vacuum`

### 2c. $C^1$ regularity across the source point $\mathbf{x} = \mathbf{x}_\alpha$ (`TRv4.tex:391, 421-422`)

- **Source statement**: The Forward Problem and Theorem 2.1 claim
  $u \in C^1(\overline{D^{n+1}} \times [-d, d])$.
- **Discrepancy**: Near $\mathbf{x} = \mathbf{x}_\alpha$, $u(\mathbf{x}, \alpha)$ coincides with
  the ballistic radiance $u_0(\mathbf{x}, \alpha) = \int_0^{|\mathbf{x} - \mathbf{x}_\alpha|} f(s\,\mathbf{e})\,ds$,
  whose radial slope at the origin is $f(0) > 0$. Thus $u$ has a conical singularity
  $u(\mathbf{x}, \alpha) = f(0)|\mathbf{x} - \mathbf{x}_\alpha| + o(|\mathbf{x} - \mathbf{x}_\alpha|)$
  and is not differentiable at $\mathbf{x} = \mathbf{x}_\alpha$.
- **Formal counterexample** (`Papers/arxiv_2206_11675/ForwardCounterexamples.lean`):
  - `Papers.arxiv_2206_11675.not_differentiableWithinAt_forwardRTESolution_source`

### Repair for Theorem 2.1 (`Papers/arxiv_2206_11675/ForwardSolvability.lean`)

- `Papers.arxiv_2206_11675.existsUnique_forwardRTESolution` proves existence and uniqueness of a
  solution $u$ that is continuous on $\overline{D^{n+1}} \times [-d, d]$, jointly $C^1$ away from
  the source diagonal $\{(\mathbf{x}, \alpha) : \mathbf{x} = \mathbf{x}_\alpha\}$ (in particular
  $C^1$ on $\overline{\Omega} \times [-d, d]$), equals the ballistic radiance for $y \le a$,
  satisfies the sharp attenuated lower bound
  $u(\mathbf{x}, \alpha) \ge e^{-p(\mathbf{x}, \alpha)} m_0 \ge m_{\mathrm{att}} > 0$ on
  $\overline{\Omega} \times [-d, d]$, and equals the ballistic constant $m_0$ for
  $|x_1|, \dots, |x_n| > X$. Every downstream use of Theorem 2.1 (positivity and $C^1$ regularity
  on $\overline{\Omega} \times [-d, d]$ for the logarithmic transform in Section 3.1) holds under
  this sharp statement.

---

### 3. Galerkin Derivative Matrix Transpose — `(3.17)` and `(3.20)` (`\label{3.26}` and `\label{3.28}`, `TRv4.tex:879, 905-906`)

- **Source statement**: With $(M_N)_{s,k} = \int_{-d}^d \Psi_s'(\alpha)\,\Psi_k(\alpha)\,d\alpha$
  as defined in `(3.10)` (`\label{3.11}`, `TRv4.tex:790-792`), equation `(3.17)` (`\label{3.26}`, `TRv4.tex:879`) writes
  $(M_N + A_{n+1}(\mathbf{x})) W_y(\mathbf{x})$ after testing `(3.14)` (`\label{3.22}`) against $\Psi_k(\alpha)$
  for $k = 0, \dots, N-1$, and `(3.20)` (`\label{3.28}`, `TRv4.tex:905-906`) also writes $A_1(\mathbf{x})$
  instead of $A_{n+1}(\mathbf{x})$ in the factorization.
- **Discrepancy**: Substituting $w(\mathbf{x}, \alpha) = \sum_{s=0}^{N-1} w_s(\mathbf{x})\Psi_s(\alpha)$
  into $w_\alpha(\mathbf{x}, \alpha)$ and multiplying by $\Psi_k(\alpha)$ yields row $k$ equal to
  $\sum_{s=0}^{N-1} \bigl(\int_{-d}^d \Psi_s'(\alpha)\Psi_k(\alpha)\,d\alpha\bigr) (w_s)_y(\mathbf{x}) = (M_N^T W_y)_k$.
  Because $M_N$ is lower-triangular with a nonzero subdiagonal entry
  $(M_N)_{1,0} \ne 0$, $M_N^T \ne M_N$ for all $N \ge 2$.
- **Formal counterexample** (`Papers/arxiv_2206_11675/GalerkinMatrices.lean`):
  - `Papers.arxiv_2206_11675.klibanovDerivMatrix_one_zero_ne_zero`
  - `Papers.arxiv_2206_11675.klibanovDerivMatrix_transpose_ne`
- **Repair**: The Galerkin projection in `Papers/arxiv_2206_11675/LogTransform.lean`
  (`Papers.arxiv_2206_11675.galerkin_projection_eq`) and all downstream modules use the exact
  projected principal matrix $D_N(\mathbf{x}) = M_N^T + A_{n+1}(\mathbf{x})$
  (`Papers.arxiv_2206_11675.rtePrincipalMatrix`), with factorization
  $M_N^T (I + (M_N^T)^{-1} A_{n+1}(\mathbf{x}))$ (`rtePrincipalMatrix_eq_mul_one_add`). Since
  $\det(M_N^T) = \det(M_N) = 1$, invertibility for $a \ge a_0$ and all downstream estimates hold
  unchanged (and are also verified for the literal matrix `rtePrincipalMatrixLit` in
  `GalerkinMatrices.lean`).

---

### 4. Semi-Discrete Sobolev Embedding on Lateral Boundary when $m = 2$ — `(3.29)` (`\label{3.41}`, `TRv4.tex:1075-1078`)

- **Source statement**: Equation `(3.29)` (`\label{3.41}`, `TRv4.tex:1075-1078`) states
  $\|Q^h\|_{C_N^h(\overline{\Omega^h})} \le C_2 \|Q^h\|_{H_N^{1,h}(\Omega^h)}$ for all
  $Q^h \in H_N^{1,h}(\Omega^h)$, where by `(3.26)` (`\label{3.400}`) and Remark 3.3 (`TRv4.tex:1005-1093`) the
  $H_N^{1,h}$ norm sums only over interior horizontal grid indices $j \in \{1, \dots, m-1\}^n$.
- **Discrepancy**: For $m = 2$, the central finite difference at the unique interior node $j = 1$
  is $(Q_2 - Q_0)/(2h)$, which depends only on the difference $Q_2 - Q_0$. Setting $Q_0 = Q_2 = 1$
  and $Q_1 = 0$ gives $\|Q^h\|_{H_N^{1,h}} = 0$ while the lateral boundary values equal $1$.
- **Formal counterexample** (`Papers/arxiv_2206_11675/SemiDiscreteCarleman.lean`):
  - `Papers.arxiv_2206_11675.exists_zero_semiDiscreteH1Norm_ne_zero_rep`
- **Repair**: The continuous embedding holds unconditionally on all interior grid lines
  (`Papers.arxiv_2206_11675.norm_semiDiscreteRep_interior_le`) and on the full closed grid
  $\overline{\Omega^h}$ for $Q^h \in H_{N,0}^{1,h}(\Omega^h)$
  (`Papers.arxiv_2206_11675.norm_semiDiscreteRep_toH1_le`), which is all that is used in
  Sections 4–5 (since Remark 3.3 restricts all operators and nonlinearities to interior grid
  lines).

---

### 5. Non-Emptiness of the Feasible Set $\overline{B(R, P^h)}$ — `(4.1)` and Theorem 4.2 (`TRv4.tex:1177-1180, 1362-1370`)

- **Source statement**: Theorem 4.2 part 3 (`TRv4.tex:1362-1370`) asserts the existence of a unique
  minimizer $W_{\min, \lambda}^h \in \overline{B(R, P^h)}$ for arbitrary $R > 0$ and boundary data
  $P^h$ without requiring $\overline{B(R, P^h)} \ne \emptyset$.
- **Discrepancy**: By the 1D Sobolev trace inequality on $[a, b]$, if the prescribed boundary
  values $P^h$ exceed $C_{\mathrm{Sob}}(b - a)\,R$ on the bottom or top face, then no function
  $W^h \in H_N^{1,h}(\Omega^h)$ with trace $P^h$ can satisfy $\|W^h\|_{H_N^{1,h}} \le R$, so
  $\overline{B(R, P^h)} = \emptyset$.
- **Formal counterexample** (`Papers/arxiv_2206_11675/HilbertConvexOpt.lean`):
  - `Papers.arxiv_2206_11675.exists_empty_semiDiscreteClosedBall`
- **Repair**: Theorem 4.2 (`Papers.arxiv_2206_11675.theorem4_2`, `theorem4_2_part3`) assumes
  explicitly that `(semiDiscreteClosedBall hm hab h R P).Nonempty`. In Theorems 4.4 and 4.5,
  non-emptiness follows automatically from the existence of the extension $S^h \in B(R, P^h)$ in
  `(4.21)` (`\label{4.14}`).

---

### 6. Carleman Estimate Lower-Bound Factor — Theorem 4.1 `(4.12)` (`\label{4.8}`, `TRv4.tex:1299-1315`)

- **Source statement**: Theorem 4.1 `(4.12)` (`\label{4.8}`, `TRv4.tex:1304-1315`) states that for $\lambda \ge \lambda_0$
  and $W^h \in H_{N,0}^{1,h}(\Omega^h)$,
  $$
  \left\|\left(W_y^h + \sum_{i=1}^n G_i^h W_{x_i}^h\right) e^{\lambda y}\right\|_{L_N^{2,h}}^2
  \ge \|W_y^h e^{\lambda y}\|_{L_N^{2,h}}^2 + \lambda^2 \|W^h e^{\lambda y}\|_{L_N^{2,h}}^2
  $$
  with leading coefficient $1$ on both terms on the right-hand side.
- **Discrepancy**: In the proof (`TRv4.tex:1577-1610`), applying $(p + q)^2 \ge \frac{1}{2} p^2 - q^2$
  and splitting $\frac{1}{2}\|W_y^h e^{\lambda y}\|^2$ into derivative and zero-order pieces via
  `(5.5)` yields coefficient $1/4$, not $1$. Indeed, for $m = 2$ and $W^h \in H_{N,0}^{1,h}(\Omega^h)$,
  all horizontal differences $W_{x_i}^h$ vanish identically, so the left-hand side equals
  $\|W_y^h e^{\lambda y}\|_{L_N^{2,h}}^2$, which is strictly smaller than
  $\|W_y^h e^{\lambda y}\|_{L_N^{2,h}}^2 + \lambda^2 \|W^h e^{\lambda y}\|_{L_N^{2,h}}^2$ for
  every nonzero $W^h$ and every $\lambda > 0$.
- **Formal counterexamples** (`Papers/arxiv_2206_11675/SemiDiscreteOperators.lean`):
  - `Papers.arxiv_2206_11675.carleman_derivY_unit_factor_false`
  - `Papers.arxiv_2206_11675.not_carleman_normLinOp_unit_factor`
- **Repair**: `Papers.arxiv_2206_11675.carleman_normLinOp_ge` and
  `Papers.arxiv_2206_11675.carleman_normLinOp_toH1_ge` establish the sharp Carleman estimate with
  coefficient $\frac{1}{4}$ on both terms:
  $$
  \left\|\left(W_y^h + \sum_{i=1}^n G_i^h W_{x_i}^h\right) e^{\lambda y}\right\|_{L_N^{2,h}}^2
  \ge \frac{1}{4}\|W_y^h e^{\lambda y}\|_{L_N^{2,h}}^2
    + \frac{1}{4}\lambda^2 \|W^h e^{\lambda y}\|_{L_N^{2,h}}^2.
  $$
  All downstream strong convexity and convergence theorems (Theorems 4.2–4.5) follow from this
  sharp inequality.

---

### 7. Omitted Boundary Condition `(3.31)` (`\label{3.43}`) in Uniqueness — Theorem 4.3 (`TRv4.tex:1378-1382`)

- **Source statement**: Theorem 4.3 (`TRv4.tex:1378-1382`) asserts that there is at most one pair
  $(W^h, a^h)$ satisfying `(3.30)` (`\label{3.42}`) and `(3.37)` (`\label{3.48}`), omitting the boundary condition `(3.31)` (`\label{3.43}`,
  $W^h|_{\partial\Omega^h} = P^h$).
- **Discrepancy**: Without fixing the boundary data `(3.31)` (`\label{3.43}`), the homogeneous equation `(3.30)` (`\label{3.42}`)
  has infinitely many solutions with distinct boundary traces: for example, when $\mu_s = 0$, both
  $W^h = 0$ and the constant function $W^h \equiv c \ne 0$ solve `(3.30)` (`\label{3.42}`) and reconstruct the
  same coefficient $a^h = 0$ via `(3.37)` (`\label{3.48}`). (Even with nonzero $\mu_s$, distinct boundary data
  $P_1^h \ne P_2^h$ admit distinct solutions.)
- **Formal counterexample** (`Papers/arxiv_2206_11675/GlobalConvergenceCounterexamples.lean`):
  - `Papers.arxiv_2206_11675.not_theorem4_3_without_boundary`
- **Repair**: `Papers.arxiv_2206_11675.theorem4_3` (and `theorem4_3_h0`) prove uniqueness of
  $(W^h, a^h)$ satisfying `(3.30)` (`\label{3.42}`), `(3.31)` (`\label{3.43}`, fixed boundary data $P^h$), and `(3.37)` (`\label{3.48}`), matching
  the proof via Theorem 4.2 (`TRv4.tex:1373`).

---

### 8. Missing Coefficient-Reconstruction Constant in Gradient Descent Bound — Theorem 4.5 `(4.31)` (`\label{4.22}`, `TRv4.tex:1485-1490`)

- **Source statement**: Inequality `(4.31)` (`\label{4.22}`) in Theorem 4.5 (`TRv4.tex:1485-1490`) bounds the
  reconstructed coefficient error by the same unscaled right-hand side as `(4.30)` (`\label{4.21}`):
  $$
  \|a_n^h - a^{h\ast}\|_{L_N^{2,h}(\Omega^h)}
  \le C_3 \delta + \theta^n \|W_0^h - W_{\min,\lambda_2}^h\|_{H_N^{1,h}(\Omega^h)}.
  $$
- **Discrepancy**: The reconstruction map $W^h \mapsto a^h$ defined by `(3.35)`–`(3.37)` (`\label{3.46}`–`\label{3.48}`) is
  Lipschitz on $\overline{B(R, P^h)}$ with a constant $C_a > 0$ depending on $(n, N, A, a, b, d, h_0, R, \mu_s, K)$,
  whose lower bound blows up like $(2d)^{-1/2}$ as $d \to 0^+$ even when $\mu_s = 0$ and $N = 1$.
  Consequently, the $\theta^n \|W_0^h - W_{\min,\lambda_2}^h\|$ term in `(4.31)` (`\label{4.22}`) requires a
  multiplicative factor $C_a$ (the $C_3 \delta$ term can absorb $C_a$, but $\theta^n$ has
  coefficient $1$ in the literal formula `(4.31)` (`\label{4.22}`)). For sufficiently small $d \in (0, 1)$, there
  exist parameters satisfying all hypotheses of Theorem 4.5 for which the first gradient iterate
  $W_1^h$ strictly violates the unscaled inequality `(4.31)` (`\label{4.22}`) for every $C_3 \ge 1$, $\lambda \ge 1$,
  $\gamma > 0$, and $\theta \in (0, 1)$.
- **Formal counterexample** (`Papers/arxiv_2206_11675/GlobalConvergenceCounterexamples.lean`,
  building on the small-$d$ blowup estimates in `Papers/arxiv_2206_11675/CoeffReconstruction.lean`):
  - `Papers.arxiv_2206_11675.not_theorem4_5_unscaled_4_22`
- **Repair**: `Papers.arxiv_2206_11675.theorem4_5` (and `theorem4_5_third_margin`) prove the
  sharp scaled estimate
  $$
  \|a_n^h - a^{h\ast}\| \le C_{\mathrm{acc}} \delta
    + C_a \theta^n \|W_0^h - W_{\min,\lambda_2}^h\|_{H_N^{1,h}(\Omega^h)},
  $$
  where $C_a > 0$ is the explicit Lipschitz constant of `rteReconstructCoeff` established in
  `Papers.arxiv_2206_11675.exists_lip_rteReconstructCoeff` (with $C_a$ absorbed into
  $C_{\mathrm{acc}}$ on the $\delta$ term).
