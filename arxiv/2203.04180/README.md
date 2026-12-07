# Tuning-free multi-coil compressed sensing MRI with Parallel Variable Density Approximate Message Passing (P-VDAMP)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, algorithms, and proofs in Charles Millard, Mark Chiew, Jared Tanner, Aaron T. Hess, and Boris Mailhe, *"Tuning-free multi-coil compressed sensing MRI with Parallel Variable Density Approximate Message Passing (P-VDAMP)"* (`arXiv:2203.04180v3`).

All declarations live in `namespace Papers.arxiv_2203_04180` and compile under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms.

## Scope

This formalization covers all analytical results in `arXiv:2203.04180v3` (Sections II-A through II-D, Algorithm 1, and Appendix Claims 1 and 2). The numerical MRI reconstruction experiments in Section III (Figures 1–4 on simulated brain and knee datasets) are empirical evaluations rather than mathematical theorems and are outside scope.

## Module Map

| Module | Source correspondence (`manuscript.tex`, `arXiv:2203.04180v3`) | Key declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2203_04180/Model.lean` | Section II-A (`sec:err_prop`, Eqs. (1)–(3)) & Appendix Eqs. (9)–(11) | `coilTrueKSpace`, `coilMeasurement`, `zeroFilledEstimate`, `IsNormalizedCoils`, `sum_coil_adjoint_fourier_trueKSpace`, `zeroFilledEstimate_unbiased`, `psiHat`, `psiHatCoil`, `waveletZeroFilledCoeffs_sub_waveletTrueCoeffs`, `coilSpectralScale`, `coilSpectralScale_normSq_eq`, `coilSpectralScale_isMin`, `aliasingModel`, `oracleAliasingVar`, `nonvacuous_multiCoil_setup`, `coilSpectralScale_unconjugated_counterexample`, `aliasingResidual_minus_sign_counterexample` |
| `Papers/arxiv_2203_04180/CSURE.lean` | Section II-B (`sec:param_tuning_with_SURE`, Eqs. (5)–(7)) | `complexDivCoord`, `cSURE`, `complexGaussian1D`, `complexGaussianMeasure`, `pairVecToComplex`, `complexGaussian_stein_1d`, `cSURE_unbiased` |
| `Papers/arxiv_2203_04180/Algorithm.lean` | Section II-C (`sec:statement_of_alg`, Algorithm 1, Eq. (8)) & Section II-D (`sec:mc_in_practice`) | `subbandAvg`, `subbandAvg_constant_on_subband`, `PVDAMPState`, `PVDAMPStepResult`, `pvdampResidual`, `pvdampLinearEst`, `pvdampVarianceEst`, `pvdampStep`, `pvdampDampedStep`, `pvdampRun`, `pvdampDataConsistentOutput`, `pvdampUnbiasedOutput`, `pvdampStopCriterion`, `pvdampLinearEst_zero`, `pvdampVarianceEst_zero`, `pvdampDampedStep_one_eq_undamped`, `weightedDataObjective`, `weightedDataGrad`, `weightedDataGrad_eq`, `pvdampLinearEst_eq_weightedGradStep` |
| `Papers/arxiv_2203_04180/StateEvolution.lean` | Appendix Claim 1 (`eqn:tau_expr_y0`) & Claim 2 (`clm:imp_samp`, `eqn:tau_expr`) | `bernoulli_centered_sq_integral`, `bernoulli_sq_div_integral`, `bernoulli_centered_mul_div_integral`, `aliasingResidual_cov_entry`, `wavelet_error_eq_surrogate_sum`, `claim1_surrogate_aliasing_variance_conj`, `claim1_surrogate_aliasing_variance_real`, `claim1_wavelet_aliasing_variance_conj`, `claim1_wavelet_aliasing_variance_real`, `claim1_complex_xi_counterexample`, `claim2_aliasingModel_unbiased` |
| `Papers/arxiv_2203_04180.lean` | Root umbrella | Re-exports `Model`, `CSURE`, `Algorithm`, and `StateEvolution` |

## Formalization Notes

The following discrepancies in `manuscript.tex` (`arXiv:2203.04180v3`) were identified during formalization and resolved as noted below.

### 1. Hermitian Conjugate in Coil-Spectral Scaling Factor (`manuscript.tex`, Section II-A, line 105)

- **Compiled statement**: In Section II-A (line 105), the least-squares coil-spectral scaling factor approximating $\hat{\bm{\Psi}}^c_j \approx \xi_{c,j} \hat{\bm{\Psi}}_j$ is written as
  $$\xi_{c,j} = \langle |\bm{\Psi}_j|^2, \mathrm{Diag}(\bm{S}_c) \rangle,$$
  omitting the conjugate transpose on the diagonal sensitivity matrix $\bm{S}_c$.
- **Counterexample (`coilSpectralScale_unconjugated_counterexample` in `Papers/arxiv_2203_04180/Model.lean`)**: For $N = 1$, $N_c = 2$, $\bm{\Psi} = \bm{F} = I_1$, and normalized sensitivities $\bm{S} = (i, 0)$, the unconjugated formula gives $\xi_{\mathrm{raw}} = i$, yielding squared approximation error $\|\hat{\bm{\Psi}}_0^0 - \xi_{\mathrm{raw}} \hat{\bm{\Psi}}_0\|_2^2 = 4 > 0 = \|\hat{\bm{\Psi}}_0^0 - \xi_{0,0} \hat{\bm{\Psi}}_0\|_2^2$.
- **Resolution**: Both Algorithm 1 (line 149) and the Appendix derivation (line 356) write $\xi_{c,j} = \langle |\bm{\Psi}_j|^2, \mathrm{Diag}(\bm{S}_c^H) \rangle$, which is the unique global minimizer of $\|\hat{\bm{\Psi}}^c_j - \xi \hat{\bm{\Psi}}_j\|_2^2$ when $\bm{\Psi}_j \bm{\Psi}_j^H = 1$. `coilSpectralScale` (`Papers/arxiv_2203_04180/Model.lean`) follows Algorithm 1 and the Appendix (`Diag(S_c^H)`), proved optimal in `coilSpectralScale_normSq_eq` and `coilSpectralScale_isMin`.

### 2. Sign of the Noise Term in the K-Space Perturbation Vector $\bm{q}_c$ (`manuscript.tex`, Appendix, line 342 & line 346)

- **Compiled statement**: Given $\bm{y}_c = \bm{M}_\Omega (\bm{y}_{0,c} + \bm{\varepsilon}_c)$ (Section II-A, line 65), expanding $\bm{P}^{-1} \bm{y}_c - \bm{y}_{0,c}$ in the Appendix (lines 342 and 346) yields
  $$\bm{q}_c = (\bm{P}^{-1} \bm{M}_\Omega - \mathds{1}) \bm{y}_{0,c} - \bm{P}^{-1} \bm{M}_\Omega \bm{\varepsilon}_c,$$
  with a minus sign before $\bm{P}^{-1} \bm{M}_\Omega \bm{\varepsilon}_c$.
- **Counterexample (`aliasingResidual_minus_sign_counterexample` in `Papers/arxiv_2203_04180/Model.lean`)**: For $N = 1$, $N_c = 1$, $\bm{\Psi} = \bm{F} = \bm{S} = I_1$, $p_0 = m_0 = 1$, $\bm{x}_0 = 0$, and $\varepsilon_{0,0} = 1$, the true residual is $r_{0,0} - w_{0,0} = 1$, whereas the minus-sign expression evaluates to $-1 \neq 1$.
- **Resolution**: Substituting $\bm{y}_c = \bm{M}_\Omega (\bm{y}_{0,c} + \bm{\varepsilon}_c)$ into $\bm{P}^{-1} \bm{y}_c - \bm{y}_{0,c}$ gives
  $$\bm{P}^{-1} \bm{y}_c - \bm{y}_{0,c} = (\bm{P}^{-1} \bm{M}_\Omega - \mathds{1}) \bm{y}_{0,c} + \bm{P}^{-1} \bm{M}_\Omega \bm{\varepsilon}_c.$$
  `aliasingResidual` (`Papers/arxiv_2203_04180/Model.lean`) uses the plus sign, under which `waveletZeroFilledCoeffs_sub_waveletTrueCoeffs` ($\bm{r}_0 - \bm{w}_0 = \sum_c \hat{\bm{\Psi}}^c \bm{q}_c$) holds identically.

### 3. Complex Conjugation on $\bm{\xi}_j$ in Claim 1 (`manuscript.tex`, Appendix, lines 369–395, Eq. (13))

- **Compiled statement**: Claim 1 (Eq. (13), lines 370 and 381–394) equates $\mathds{E}\left\{\left|\sum_{c,i} \hat{\Psi}_{ji} q_{c,i} \xi_{c,j}\right|^2\right\}$ with
  $$\bm{\xi}_j^H \left( \sum_i |\hat{\Psi}_{ji}|^2 \left[ \left(\frac{1 - p_i}{p_i}\right) \bm{y}_{0,i} \bm{y}_{0,i}^H + \frac{1}{p_i}\bm{\Sigma}_{\varepsilon, i}^2 \right] \right) \bm{\xi}_j,$$
  expanding $\left|\sum_c \xi_{c,j} q_{c,i}\right|^2$ as $|\bm{\xi}_j^H \bm{q}_i|^2 = \bm{\xi}_j^H (\bm{q}_i \bm{q}_i^H) \bm{\xi}_j$ where $[\bm{\xi}_j]_c = \xi_{c,j}$.
- **Counterexample (`claim1_complex_xi_counterexample` in `Papers/arxiv_2203_04180/StateEvolution.lean`)**: For $N_c = 2$ coils, $N = 1$, $\bm{\Psi} = \bm{F} = I_1$, sampling probability $p_0 = 1/2$, noiseless measurements $\bm{\Sigma}_{\varepsilon,0}^2 = 0$, ground-truth k-space vector $\bm{y}_{0,0} = (1, i)^T$, and complex coil-spectral weights $\bm{\xi}_0 = (1, i)^T$:
  - Left-hand side: $\frac{1 - p_0}{p_0} \left|\sum_{c=0}^1 y_{0,0,c} \xi_{0,c}\right|^2 = 1 \cdot |1 \cdot 1 + i \cdot i|^2 = |1 - 1|^2 = 0$.
  - Right-hand side: $\operatorname{Re}\!\left(\bm{\xi}_0^H (\bm{y}_{0,0} \bm{y}_{0,0}^H) \bm{\xi}_0\right) = |\bm{\xi}_0^H \bm{y}_{0,0}|^2 = |1 \cdot 1 + (-i) \cdot i|^2 = |2|^2 = 4 \neq 0$.
- **Resolution**: Because $\sum_c \xi_{c,j} q_{c,i} = \overline{\bm{\xi}_j}^H \bm{q}_i$ where $[\overline{\bm{\xi}_j}]_c = \overline{\xi_{c,j}}$, the identity holds generally with $\overline{\bm{\xi}_j}$ on the right-hand side (`claim1_surrogate_aliasing_variance_conj`) and holds verbatim with $\bm{\xi}_j$ whenever $\xi_{c,j} \in \mathbb{R}$ (`claim1_surrogate_aliasing_variance_real`).

## Source & Attribution

- **Title**: Tuning-free multi-coil compressed sensing MRI with Parallel Variable Density Approximate Message Passing (P-VDAMP)
- **Authors / Creators**: Charles Millard, Mark Chiew, Jared Tanner, Aaron T. Hess, Boris Mailhe
- **Source**: https://arxiv.org/abs/2203.04180 (`arXiv:2203.04180v3`)
- **Copyright**: Copyright © 2022 the author(s)
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Warranty Disclaimer**: Provided as-is without warranties of any kind, as set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Adaptation / Modification Notice**: This repository contains an AI-generated Lean 4 formalization and accompanying documentation adapted from the original preprint (`arXiv:2203.04180v3`), translating its mathematical definitions, algorithm specification, and proofs into machine-checked Lean 4 code.
- **Non-Endorsement Notice**: This adaptation is independent of and not endorsed by the original authors or copyright holders.
