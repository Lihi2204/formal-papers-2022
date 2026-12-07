# Estimates for the Nonlinear Viscoelastic Damped Wave Equation on Compact Lie Groups

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Arun Kumar Bhardwaj, Vishvesh Kumar, and Shyam Swarup Mondal, *"Estimates for the nonlinear viscoelastic damped wave equation on compact Lie groups"* (`arXiv:2207.06645v3`, DOI `10.1017/prm.2023.38`).

## Formalization Notes

The notes below record mathematical statement and proof discrepancies encountered while formalizing Arun Kumar Bhardwaj, Vishvesh Kumar, and Shyam Swarup Mondal, *"Estimates for the nonlinear viscoelastic damped wave equation on compact Lie groups"* (`arXiv:2207.06645v3`, DOI `10.1017/prm.2023.38`, compiled source `main.tex`, lines 1–949).

### 1. Intermediate Duhamel $L^2$ Symbol Estimate in Eq. (5.6) at $(i, j) = (1, 1)$

- **Location**: `main.tex`, Section 5, Eq. (5.6) (lines 764–772).
- **Source statement**: For $(i, j) \in \{(0, 0), (1, 0), (0, 1), (1, 1)\}$, the source writes
  $$\|\partial_t^j (-\mathcal{L})^{i/2} I[u]\|_{L^2(G)} \lesssim \int_0^t (1 + t - s)^{-j - \frac{i}{2}} \|u(s, \cdot)\|_{L^{2p}(G)}^p\,ds \lesssim t \|u\|_{X(t)}^p$$
  by differentiating inside the Duhamel integral $I[u](t, x) = \int_0^t |u(s, x)|^p *_x E_1(t - s, x)\,ds$ and invoking the $L^2$ decay estimates of Theorem 1.1.
- **Note**:
  1. For $(i, j) = (1, 1)$, the propagator $E_1(\tau)$ has Fourier symbol $\mathcal{K}_1(\tau, \lambda_\xi^2)$, so $(-\mathcal{L})^{1/2} \partial_t E_1(\tau)$ has symbol $\lambda_\xi \partial_\tau \mathcal{K}_1(\tau, \lambda_\xi^2)$. While Theorem 1.1 bounds $\|(-\mathcal{L})^{1/2} \partial_t E_1(\tau) u_1\|_{L^2(G)} \lesssim (1 + \tau)^{-3/2} \|u_1\|_{H_{\mathcal{L}}^1(G)}$ for initial data $u_1 \in H_{\mathcal{L}}^1(G)$ (using one extra derivative on $u_1$ to absorb a factor of $\lambda_\xi$), the nonlinear source term $|u(s, \cdot)|^p$ is only estimated in $L^2(G)$ (via Gagliardo–Nirenberg on $L^{2p}(G)$), not in $H_{\mathcal{L}}^1(G)$.
  2. Without $H_{\mathcal{L}}^1(G)$ regularity on the source term, the uniform $L^2 \to L^2$ operator bound $\sup_{\lambda \ge 0} \lambda |\partial_\tau \mathcal{K}_1(\tau, \lambda^2)| \le C (1 + \tau)^{-3/2}$ does not hold near $\tau \to 0^+$: setting $\lambda = \tau^{-1/2}$ for $\tau \in (0, 1/6]$ gives
     $$\lambda |\partial_\tau \mathcal{K}_1(\tau, \lambda^2)| = \tau^{-1/2} \frac{e^{-1} - \tau e^{-\tau}}{1 - \tau} \ge \frac{1}{2 e} \tau^{-1/2} \to +\infty \quad (\tau \to 0^+).$$
- **Lean counterexample & resolution**:
  - Formal disproof: `Papers.arxiv_2207_06645.erratum_duhamel_L2_bound_fails_at_one_one` in `Papers/arxiv_2207_06645/LocalWellPosedness.lean` proves
    `¬ ∃ C > 0, ∀ (τ lam : ℝ), 0 < τ → 0 ≤ lam → lam * |derivKernelOne τ (lam ^ 2)| ≤ C * (1 + τ) ^ (-(3 / 2 : ℝ))`.
  - Resolution: Rather than differentiating the kernel $E_1(t - s)$ in time, `hasDerivWithinAt_duhamelIntegral` (`Papers/arxiv_2207_06645/DuhamelIntegral.lean`) integrates by parts in time (`duhamel_scalar_ibp`) for $F \in C^1([0, T], L^2(G))$, establishing
    $$\partial_t I[F](t) = E_1(t) F(0) + I[F'](t)$$
    in $H_{\mathcal{L}}^1(G)$. Using the $L^2(G) \to H_{\mathcal{L}}^1(G)$ smoothing bound `exists_wavePropOne_memSpectralSobolev` (`Papers/arxiv_2207_06645/EvolutionSpace.lean`) and `norm_duhamelIntegral_le` (`Papers/arxiv_2207_06645/DuhamelIntegral.lean`, which bounds $\|I[F](t)\|_{H_{\mathcal{L}}^1(G)} \le C_E \int_0^t \|F(s)\|_{L^2(G)}\,ds$), the time derivative $\partial_t I[u](t)$ is controlled in $H_{\mathcal{L}}^1(G)$ via $F'(s) = DF(u(s))(\partial_t u(s)) \in L^2(G)$ (`hasDerivWithinAt_powerNonlinearity`) without any $\tau^{-1/2}$ singularity. Independently, `exists_sqrt_mul_abs_derivKernelOne_le` (`Papers/arxiv_2207_06645/WaveKernels.lean`) establishes the integrable kernel bound $\lambda |\partial_\tau \mathcal{K}_1(\tau, \lambda^2)| \le 64\,\tau^{-1/2}(1 + \tau)^{-1}$ for all $\tau > 0$ and $\lambda \ge 0$. Theorem 1.4 (`local_existence_viscoelastic_wave` in `Papers/arxiv_2207_06645/LocalWellPosedness.lean`) is thus proved unconditionally as stated.

### 2. Sign Typo in Eq. (5.7) and Eq. (5.9)

- **Location**: `main.tex`, Section 5, Eqs. (5.7) and (5.9).
- **Note**: In Eq. (5.7) (and Eq. (5.9)), the source displays a minus sign in $\|u\|_{X(t)}^{p-1} - \|v\|_{X(t)}^{p-1}$ from a transcription typo for the plus sign $\|u\|_{X(t)}^{p-1} + \|v\|_{X(t)}^{p-1}$ present on the preceding line. `exists_norm_powerNonlinearity_sub_le` (`Papers/arxiv_2207_06645/EvolutionSpace.lean`) formalizes the mathematically valid sum bound.

### 3. Picard-Iteration Repair for Subquadratic Exponents $1 < p < 2$ in Theorem 1.4

- **Location**: `main.tex`, Section 5, proof of Theorem 1.4.
- **Note**: For $1 < p < 2$, the Fréchet derivative $DF(u) = p |u|^{p-2} u$ of $F(u) = |u|^p$ is only $(p - 1)$-Hölder continuous in $u$ rather than locally Lipschitz, so the Duhamel operator $N$ is not directly a contraction in the $X(T)$ norm. In `Papers/arxiv_2207_06645/LocalWellPosedness.lean`, `local_existence_viscoelastic_wave` handles $p \ge 2$ via Banach's contraction principle (`exists_mildSolution_superquad`) and $1 < p < 2$ via a two-tier Picard iteration (`exists_mildSolution_subquad`) in which the $C^0([0, T], H_{\mathcal{L}}^1(G))$ component contracts geometrically at rate $1/2$ and drives geometric convergence of the time-derivative component at rate $\max(3/4, 2^{-(p-1)}) < 1$.

## Source & Attribution

- **Title**: *Estimates for the nonlinear viscoelastic damped wave equation on compact Lie groups*
- **Author(s)**: Arun Kumar Bhardwaj, Vishvesh Kumar, Shyam Swarup Mondal
- **Copyright**: Copyright © 2022 Arun Kumar Bhardwaj, Vishvesh Kumar, Shyam Swarup Mondal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.06645v3 (`arXiv:2207.06645v3`); DOI: https://doi.org/10.1017/prm.2023.38; Proceedings of the Royal Society of Edinburgh Section A: Mathematics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

| Module | Source Section / Labels | Main Formalized Results |
|:--- |:--- |:--- |
| `Papers/arxiv-2207.06645.lean` | Barrel export | Public re-export of all 11 modules in `Papers.arxiv_2207_06645` |
| `Papers/arxiv-2207.06645/SpectralLaplacian.lean` | Sections 2–3 | `IsBiInvariantMetric`, `exists_biInvariantMetric`, `haarProb_eq_inv_vol_smul_riemannianVolume`, `complexLaplaceBeltrami`, `complexLaplaceBeltrami_matrixCoeff`, `fourierOp_complexLaplaceBeltrami`, `finite_laplaceEigenvalue_le`, `exists_spectralGap_regionTwo`, `exists_spectralGap_regionFour`, `laplaceEigenvalue_eq_zero_iff_trivial` |
| `Papers/arxiv-2207.06645/WaveKernels.lean` | Section 3 | `kernelZero`, `kernelOne`, `derivKernelZero`, `derivKernelOne`, `ode_kernelZero`, `ode_kernelOne`, `kernelZero_add`, `kernelOne_add`, `duhamel_ode`, four-region decay bounds, `exists_sqrt_mul_abs_derivKernelOne_le` |
| `Papers/arxiv-2207.06645/SpectralSobolev.lean` | Sections 1–2 | `dualLInfNorm`, `memDualLInf_fourierOp`, `dualLInfNorm_fourierOp_le`, `SpectralSobolevH` (`CompleteSpace`), `SpectralSobolevH.fractionalLaplacianSqrt`, `SpectralSobolevH.tendsto_ofFourierSynthesis_truncation` |
| `Papers/arxiv-2207.06645/HomogeneousWave.lean` | Sections 1, 3 | `wavePropZero`, `wavePropOne`, `homogeneousWaveSol`, `homogeneousWaveDeriv`, `hasDerivWithinAt_homogeneousWaveSol`, `continuousWithinAt_homogeneousWaveDeriv`, `eq_homogeneousWaveSol_of_mode_ode` |
| `Papers/arxiv-2207.06645/GagliardoNirenberg.lean` | Section 5 (Lemma 5.2, Eq. (5.4)) | `gagliardoExponent`, `gagliardo_nirenberg_spectralSobolevH1` (Gagliardo–Nirenberg inequality on $H_{\mathcal{L}}^1(G)$) |
| `Papers/arxiv-2207.06645/HomogeneousDecay.lean` | Sections 1, 3, 4 (Theorem 1.1, Remarks 1.2–1.3) | `homogeneous_wave_L2_estimates`, `norm_fractionalLaplacianSqrt_homogeneousWaveDeriv_zero`, `homogeneous_wave_L1_regionOne_bound`, `no_L1_L2_decay_improvement` |
| `Papers/arxiv-2207.06645/EvolutionSpace.lean` | Section 5 (Eqs. (5.1), (5.7)) | `EvolutionC1Space` ($X(T) = C^1([0, T], H_{\mathcal{L}}^1(G))$), `integral_deriv_eq_sub`, `powerNonlinearity`, `exists_norm_powerNonlinearity_le`, `exists_norm_powerNonlinearity_sub_le` |
| `Papers/arxiv-2207.06645/DuhamelCalculus.lean` | Section 5 | `wavePropOneSobolev`, `continuous_wavePropOneSobolev_pair`, `powerNonlinearityDeriv`, `exists_norm_powerNonlinearityDeriv_le`, `hasDerivWithinAt_powerNonlinearity` |
| `Papers/arxiv-2207.06645/DuhamelIntegral.lean` | Section 5 | `duhamelIntegral`, `duhamelIntegral_zero`, `norm_duhamelIntegral_le`, `continuousOn_duhamelIntegral`, `hasDerivWithinAt_duhamelIntegral` |
| `Papers/arxiv-2207.06645/DuhamelOperator.lean` | Section 5 (Eqs. (5.3), (5.8)) | `homogeneousWaveCurve`, `norm_homogeneousWaveCurve_le`, `duhamelTermCurve`, `duhamelNonlinearOp`, `IsMildSolution`, `exists_norm_duhamelNonlinearOp_le`, subquadratic and superquadratic Lipschitz bounds |
| `Papers/arxiv-2207.06645/LocalWellPosedness.lean` | Sections 1, 5 (Theorem 1.4, Eq. (5.6)) | `local_existence_viscoelastic_wave`, `exists_compact_connected_lieGroup_dim_ge_three` ($3$-torus joint non-vacuity witness), `erratum_duhamel_L2_bound_fails_at_one_one` |
