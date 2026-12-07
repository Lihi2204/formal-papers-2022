# An Inverse Random Source Problem for the Helium Production-Diffusion Equation Driven by a Fractional Brownian Motion

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jing Li, Hao Cheng, and Xiaoxiao Geng, *"An inverse random source problem for the Helium production-diffusion equation driven by a fractional Brownian motion"* (`arXiv:2206.02359v1`, staged source `new.tex`).

## Formalization Notes

The notes below record localized formula discrepancies identified while formalizing the compiled source `new.tex` (`arXiv:2206.02359v1`) of Jing Li, Hao Cheng, and Xiaoxiao Geng, *"An inverse random source problem for the Helium production-diffusion equation driven by a fractional Brownian motion"*. None of the main theorems (Theorem 3.1, Theorem 4.1, and Theorem 4.2) is affected; each is proved unconditionally in the formalization.

All counterexamples and adjusted formulations below are formalized in `Papers/arxiv-2206.02359/Errata.lean` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Singular-Regime Covariance Formula (Equation (2.1), `new.tex:117–123`)

- **Source location**: Section 2, Equation (2.1) of `arXiv:2206.02359v1` (`new.tex:117–123`, and repeated in Section 4.1, `new.tex:332–338`).
- **Note**: For $H \in (0, 1/2)$, the transfer operator $K_{H,t}^*\psi(s) = K_H(t,s)\psi(s) + \int_s^t (\psi(u) - \psi(s))\frac{\partial K_H}{\partial u}(u,s)\,du$ requires the partial derivative
  $$\frac{\partial K_H}{\partial u}(u, s) = c_H \left(H - \frac{1}{2}\right) \left(\frac{u}{s}\right)^{H - 1/2} (u - s)^{H - 3/2}.$$
  Equation (2.1) in `arXiv:2206.02359v1` (`new.tex:120,122`) omits the negative factor $(H - \frac{1}{2}) < 0$ in the second integral (and prints $(u - s)^{h - 1/2}$ instead of $(u - s)^{H - 1/2}$ in the kernel integral at lines 119, 121, 332). Because $(H - 1/2) < 0$ is omitted, the proof of Theorem 4.1 (`new.tex:335–360`) treats $M_H(\tau) > 0$ as having a positive sign in the cross terms $\tilde{c}_3, \tilde{c}_4$, whereas in the true kernel expansion those cross terms carry the negative factor $(H - 1/2)$.
- **Counterexample (`erratum_eq21_counterexample`)**: Taking $H = 1/4 \in (0, 1/2)$, $t = 1$, and smooth $\varphi(s) = s$ on $[0, 1]$, both $K_{1/4}(1, s)s > 0$ and the second integral $\int_s^1 (u - s)c_{1/4}(u/s)^{-1/4}(u - s)^{-5/4}\,du > 0$ hold for every $s \in (0, 1)$. Consequently, the squared integrand of the un-corrected formula $(A(s) + B(s))^2$ strictly exceeds the true squared integrand $(A(s) - \frac{1}{4}B(s))^2$ for every $s \in (0, 1)$.
- **Formalization**: `molchanAdjointOp` (`Papers/arxiv-2206.02359/MolchanKernel.lean`) and `correctedEq21Op` (`Papers/arxiv-2206.02359/Errata.lean`) restore the factor $(H - 1/2)$ in the second integral (with `covariance_wienerIntegralFbm_lt_half` in `Papers/arxiv-2206.02359/FbmSingularRegime.lean` establishing the repaired Eq (2.1) covariance formula of `arXiv:2206.02359v1` for $H \in (0, 1/2)$). Theorem 4.1 (`covariance_wienerIntegralFbm_modeKernel_pos` in `ModalEstimates.lean` and `theorem_4_1_uniqueness` in `InverseProblem.lean`) is proved across all $H \in (0, 1)$ via the integration-by-parts initial-increment representation without relying on positivity of $\tilde{c}_3, \tilde{c}_4$.

---

### 2. Second Derivative $\varphi_n''(\tau)$ and Monotonicity of $\varphi_n'(\tau)$ (Proof of Theorem 4.1, `new.tex:355`)

- **Source location**: Section 4.1, proof of Theorem 4.1 in `arXiv:2206.02359v1` (`new.tex:355`).
- **Note**: For $\varphi_n(\tau) = \exp\left(-\lambda_n \int_\tau^T a(s)\,ds\right)$ with $\varphi_n'(\tau) = \lambda_n a(\tau)\varphi_n(\tau)$, differentiating a second time gives
  $$\varphi_n''(\tau) = \lambda_n a'(\tau)\varphi_n(\tau) + \lambda_n^2 a(\tau)^2 \varphi_n(\tau).$$
  Line 355 omits the derivative factor $a'(\tau)$ in the first term, writing $\varphi_n''(\tau) = \lambda_n \varphi_n(\tau) + \lambda_n^2 a^2(\tau)\varphi_n(\tau) > 0$, and infers that $\varphi_n'(\tau)$ is monotonically increasing on $(0, T)$. Under the paper's standing ellipticity assumption $0 < a_0 \le a(\tau) \le a_1$ (`new.tex:84`), $a'(\tau)$ need not exist and, when $a$ is smooth and decreasing, can be negative enough that $\varphi_n''(\tau) < 0$ and $\varphi_n'$ fails to be monotone increasing.
- **Counterexample (`erratum_thm41_phiSecondDeriv_counterexample`, `erratum_thm41_phiSecondDeriv_general`)**: On $R_0 = \pi$, $T = 1$, and $a(\tau) = 1 + e^{-c\tau}$ with $c = 5\lambda_0 + 1$ ($\lambda_0 = ((0+1)\pi/\pi)^2 = 1$, so $c = 6$), we have $1 \le a(\tau) \le 2$ for all $\tau \in [0, 1]$ (satisfying $0 < a_0 \le a(\tau) \le a_1$ with $a_0 = 1, a_1 = 2$). For the fundamental mode $n = 0$, the true second derivative at $\tau = 0$ is $\varphi_0''(0) = -(\lambda_0^2 + \lambda_0)\varphi_0(0) = -2\varphi_0(0) < 0$ (whereas the un-corrected expression evaluates to $(\lambda_0 + 4\lambda_0^2)\varphi_0(0) = 5\varphi_0(0) > 0$), and $\varphi_0'(1/c) < \varphi_0'(0)$, so $\varphi_0'$ is not monotonically increasing on $[0, 1]$.
- **Formalization**: `truePhiSecondDeriv` (`Papers/arxiv-2206.02359/Errata.lean`) includes $a'(\tau)$, and the proof of Theorem 4.1 (`covariance_wienerIntegralFbm_modeKernel_pos` in `ModalEstimates.lean`) uses only $\varphi_n'(\tau) = \lambda_n a(\tau)\varphi_n(\tau) \ge 0$ (non-negativity of the first derivative), requiring neither differentiability nor monotonicity of $a(\tau)$.

---

### 3. Spherical Radial Laplacian Display and Boundary Ellipticity in Section 5 (`new.tex:76`, `new.tex:554`)

- **Source locations**: Section 1, Equation (1.1), `arXiv:2206.02359v1` (`new.tex:76`), and Section 5 (`new.tex:554`).
- **Discrepancies**:
  1. Equation (1.1) (`new.tex:76`) writes $u_t(r,t) = a(t)[u_{rr}(r,t) + \frac{2}{r}u(r,t)] + F(r,t)$, omitting the radial derivative prime on the lower-order term $\frac{2}{r}u_r(r,t)$ of the spherical Laplacian $\Delta_{\mathrm{rad}} u = u_{rr} + \frac{2}{r}u_r$. As verified in `erratum_eq11_radial_laplacian_mismatch` (and `radial_laplacian_eigenfun` in `SphericalBasis.lean`), the Dirichlet eigenfunctions $\omega_n(r) = \sqrt{2/R_0}\sin((n+1)\pi r/R_0)/r$ satisfy $\omega_n''(r) + \frac{2}{r}\omega_n'(r) = -\lambda_n \omega_n(r)$, not $\omega_n''(r) + \frac{2}{r}\omega_n(r) = -\lambda_n \omega_n(r)$.
  2. Section 5 (`new.tex:554`) selects $a(t) = t^2$ on $[0, T]$ ($T = 1$) for the numerical examples. Because $a(0) = 0$, $a(t) = t^2$ degenerates at $t = 0$ and does not admit a uniform lower bound $0 < a_0 \le a(t)$ on $[0, 1]$, although $a(t_n) = (n h_t)^2 > 0$ at every positive time grid node $t_n = n h_t$ ($n \ge 1$) used in the backward-Euler scheme (5.1) (`erratum_sec5_diffusivity_boundary`).

## Source & Attribution

- **Title**: *An inverse random source problem for the Helium production-diffusion equation driven by a fractional Brownian motion*
- **Author(s)**: Jing Li, Hao Cheng, Xiaoxiao Geng
- **Copyright**: Copyright © 2022 Jing Li, Hao Cheng, Xiaoxiao Geng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.02359 (`arXiv:2206.02359v1`, `new.tex`); arXiv math.NA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live inside `namespace Papers.arxiv_2206_02359` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The formalization covers all compiled mathematical sections of `new.tex` (`arXiv:2206.02359v1`):

- **Section 1–2 (Problem formulation, fractional Brownian Wiener integral, and spherical Dirichlet eigenbasis)**:
  - Weighted radial Hilbert space $L^2((0, R_0]; r^2\,dr)$ (`RadialL2 R₀`), radial Dirichlet eigenvalues $\lambda_n = ((n+1)\pi/R_0)^2$ (`eigenvalue`), orthonormal spherical eigenfunctions $\omega_n(r) = \sqrt{2/R_0}\sin((n+1)\pi r/R_0)/r$ (`eigenfun`, `radialHilbertBasis`), Parseval identity (`tsum_radialCoeff_sq`), and sign-ambiguous recovery from pairwise coefficient products $g_m g_n$ (`ae_eq_or_neg_of_radialCoeff_mul_eq`, `ae_abs_eq_of_radialCoeff_mul_eq`).
  - Fractional Brownian motion ($H \in (0, 1)$) increment moments, $L^2(\mathbb{P})$ curve (`fbmToL2`), integration-by-parts deterministic Wiener integral (`wienerIntegralFbm`), equidistant step-sum mean-square convergence (`tendsto_stepSum_wienerIntegralFbm`), centered Gaussianity (`hasGaussianLaw_wienerIntegralFbm`), Itô isometry at $H = 1/2$ (`covariance_wienerIntegralFbm_half`), double-integral covariance formula for $H \in (1/2, 1)$ (`covariance_wienerIntegralFbm_gt_half`), and the Molchan–Golosov kernel, corrected adjoint transfer operator, and covariance formula for $H \in (0, 1/2)$ (`molchanKernel`, `molchanAdjointOp`, `covariance_wienerIntegralFbm_lt_half`).
- **Section 3 (Direct problem well-posedness and stability)**:
  - Standing hypotheses (`Assumption1`), modal coefficients $I_{n,1}(t)$, $I_{n,2}(t)$, $u_n(t)$ (`detModalCoeff`, `stochModalCoeff`, `modalCoeff`), existence and uniqueness of the mild solution in $L^2(\mathbb{P}; L^2((0, R_0]; r^2\,dr))$ (`mildSolution`, `IsMildSolution`, `hasSum_mildSolution`, `unique_mildSolution`), uniform-in-mode variance bound $\operatorname{Var}[I_t(\varphi_n)] \le t^{2H}$ across all $H \in (0, 1)$ (`variance_wienerIntegralFbm_modeKernel_le`), Theorem 3.1 energy stability estimate (`theorem_3_1_direct_stability`), and joint intended-domain non-vacuity (`exists_intended_domain_instance`).
- **Section 4 (Inverse problem uniqueness and ill-posedness)**:
  - Final-time expectation, variance, and cross-covariance identities (`expectation_modalCoeff_final`, `variance_modalCoeff_final`, `covariance_modalCoeff_final`).
  - Strict positivity of deterministic and stochastic forward factors (`integral_mul_modeKernel_pos`, `covariance_wienerIntegralFbm_modeKernel_pos`) and Theorem 4.1 uniqueness of $f$ and $\pm g$ (hence $|g|$) from $\{\mathbb{E}[u_n(T)], \operatorname{Cov}(u_m(T), u_n(T)) : m, n \in \mathbb{N}\}$ (`theorem_4_1_uniqueness`).
  - Theorem 4.2 spectral decay bounds $\left|\int_0^T h(\tau)e^{-\lambda_n\int_\tau^T a(s)\,ds}\,d\tau\right| \lesssim \lambda_n^{-1}$ and $\operatorname{Var}[I_T(\varphi_n)] \le C_1\lambda_n^{-1} + C_2\lambda_n^{-2H} \le C\lambda_n^{-\min(2H,1)} \to 0$ across all $H \in (0, 1)$ (`abs_integral_mul_modeKernel_le`, `variance_wienerIntegralFbm_modeKernel_decay`, `theorem_4_2_instability`).
- **Section 5 (Numerical discretization, quadrature, and test profiles)**:
  - Backward-Euler / central-difference residual (`fdResidual`), tridiagonal matrix (`fdMatrix`), algebraic system equivalence (`fdResidual_eq_zero_iff_fdMatrix_mulVec`), strict row diagonal dominance (`isStrictlyRowDiagDominant_fdMatrix`), invertibility (`isUnit_fdMatrix`), and $\ell_\infty$ inverse stability (`norm_inv_fdMatrix_mulVec_le`).
  - Composite Simpson quadrature (`compositeSimpson`) with fourth-derivative error bound (`abs_compositeSimpson_sub_integral_le`), $N_1$-term spectral truncation (`truncatedSourceF`, `truncatedSourceGSq`, `truncatedSourceGSq_rankOne`), and $L^2((0, \pi]; r^2\,dr)$ regularity and non-degeneracy of Examples 1–3 (`example1Source`, `example2Source`, `example3Source`).
- **Formalization Notes & Formalization notes (`## Formalization Notes`)**:
  - Compiling counterexamples and adjusted formulations for minor formula discrepancies in compiled `new.tex` (`arXiv:2206.02359v1`, `Papers/arxiv-2206.02359/Errata.lean`).

## Module Organization

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv-2206.02359.lean` | Umbrella export | Re-exports all eleven modules below |
| `Papers/arxiv-2206.02359/SphericalBasis.lean` | Sections 1, 2, 4 | `RadialL2`, `eigenvalue`, `eigenfun`, `radial_laplacian_eigenfun`, `radialHilbertBasis`, `tsum_radialCoeff_sq`, `ae_eq_or_neg_of_radialCoeff_mul_eq`, `ae_abs_eq_of_radialCoeff_mul_eq` |
| `Papers/arxiv-2206.02359/FbmIntegral.lean` | Section 2 | `fbmToL2`, `wienerIntegralFbm`, `tendsto_stepSum_wienerIntegralFbm`, `hasGaussianLaw_wienerIntegralFbm`, `covariance_wienerIntegralFbm_half` |
| `Papers/arxiv-2206.02359/FbmRegularRegime.lean` | Section 2 | `hurstCoupling`, `covariance_wienerIntegralFbm_gt_half` |
| `Papers/arxiv-2206.02359/MolchanKernel.lean` | Section 2 | `fbmBeta`, `molchanConstant`, `molchanKernel`, `molchanAdjointOp`, `integral_molchanKernel_mul_rpow_one`, `integral_molchanKernel_mul_deriv_eq` |
| `Papers/arxiv-2206.02359/MolchanReproducing.lean` | Section 2 | `molchanKernel_le_bound`, `integrableOn_molchanKernel_sq`, `integral_molchanKernel_sq_one`, `integral_molchanKernel_mul_eq_fbmCov` |
| `Papers/arxiv-2206.02359/FbmSingularRegime.lean` | Section 2 | `covariance_wienerIntegralFbm_lt_half` |
| `Papers/arxiv-2206.02359/ModalEstimates.lean` | Sections 2, 3, 4 | `IsDiffusionCoeff`, `modeKernel`, `inner_wienerIntegralFbm_eq_initial_increment`, `covariance_wienerIntegralFbm_modeKernel_pos`, `variance_wienerIntegralFbm_modeKernel_le`, `variance_wienerIntegralFbm_modeKernel_decay` |
| `Papers/arxiv-2206.02359/DirectProblem.lean` | Sections 2, 3 | `Assumption1`, `detModalCoeff`, `stochModalCoeff`, `modalCoeff`, `mildSolution`, `IsMildSolution`, `unique_mildSolution`, `theorem_3_1_direct_stability`, `exists_intended_domain_instance` |
| `Papers/arxiv-2206.02359/InverseProblem.lean` | Section 4 | `expectation_modalCoeff_final`, `variance_modalCoeff_final`, `covariance_modalCoeff_final`, `integral_mul_modeKernel_pos`, `theorem_4_1_uniqueness`, `abs_integral_mul_modeKernel_le`, `theorem_4_2_instability`, `theorem_4_1_nonvacuous` |
| `Papers/arxiv-2206.02359/NumericalScheme.lean` | Section 5 | `noisyData`, `fdResidual`, `fdMatrix`, `fdResidual_eq_zero_iff_fdMatrix_mulVec`, `isStrictlyRowDiagDominant_fdMatrix`, `isUnit_fdMatrix`, `norm_inv_fdMatrix_mulVec_le`, `compositeSimpson`, `abs_compositeSimpson_sub_integral_le`, `truncatedSourceF`, `truncatedSourceGSq`, `example1Source`, `example2Source`, `example3Source` |
| `Papers/arxiv-2206.02359/Errata.lean` | Sections 1, 2, 4, 5 | `erratum_eq21_counterexample`, `erratum_thm41_phiSecondDeriv_counterexample`, `erratum_thm41_phiSecondDeriv_general`, `erratum_eq11_radial_laplacian_mismatch`, `erratum_sec5_diffusivity_boundary` |
