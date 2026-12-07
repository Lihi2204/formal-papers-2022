# Single-Pass Nyström Approximation in Mixed Precision

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, algorithms, lemmas, theorems, heuristics, and
benchmark models in Erin Carson and Ieva Daužickaitė, *Single-Pass Nyström Approximation in Mixed
Precision* (`arXiv:2205.13355v3`, `main_arxiv.tex`; published in *SIAM Journal on Matrix Analysis
and Applications*, 2024, DOI: https://doi.org/10.1137/22m154079x).

## Source & Attribution

- **Title**: *Single-Pass Nyström Approximation in Mixed Precision*
- **Author(s)**: Erin Carson, Ieva Daužickaitė
- **Copyright**: Copyright © 2022–2024 Erin Carson, Ieva Daužickaitė (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.13355 (`arXiv:2205.13355v3`, submitted 2022-05-26, updated 2023-07-21); DOI: https://doi.org/10.1137/22m154079x; *SIAM Journal on Matrix Analysis and Applications* (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint `arXiv:2205.13355v3`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

The notes below record one statement discrepancy and quantitative formalization conventions
encountered while formalizing Erin Carson and Ieva Daužickaitė, *Single-Pass Nyström Approximation
in Mixed Precision*, `arXiv:2205.13355v3` (`main_arxiv.tex`). All numbering follows the compiled
`siamltex` section-prefixed counters of `main_arxiv.tex`.

---

### 1. Theorem 3.1 (Section 3.1, eq. (3.6) and Appendix B, eq. (B.11))

- **Source location**: Section 3.1, Theorem 3.1, eq. (3.6) (`main_arxiv.tex`, line 658; repeated as
  $b_{\mathrm{uppspd}}$ in Section 4.2.1, line 864) and intermediate Appendix B eq. (B.11) (line
  1202) in `arXiv:2205.13355v3`.
- **Note**: In Appendix B (lines 1164–1199), combining eqs. (B.6), (B.7), (B.8), (B.9), and (B.10)
  bounds
  $$
    \lambda_{\max}\!\left((A + \mu I)^{-1/2} \widehat{P} (A + \mu I)^{-1/2}\right)
    \le \frac{1}{\widehat{\lambda}_k + \mu}
      \left(1 + \frac{\|\mathcal{E}\|_2}{\lambda_{\min}(A) + \mu}\right)
      + \frac{1}{\lambda_{\min}(A) + \mu}.
  $$
  When collecting terms in eq. (B.11) (line 1202) and eq. (3.6) (line 658), the factor
  $(\widehat{\lambda}_k + \mu)^{-1}$ multiplying $\|\mathcal{E}\|_2 / (\lambda_{\min}(A) + \mu)$ is
  omitted, yielding
  $(\widehat{\lambda}_k + \mu)^{-1} + (\|\mathcal{E}\|_2 + 1) / (\lambda_{\min}(A) + \mu)$.
  Whenever $\widehat{\lambda}_k + \mu \ge 1$ (or $\mathcal{E} = 0$), the displayed expression upper
  bounds the exact expression; however, when $0 < \widehat{\lambda}_k + \mu < 1$ and
  $\mathcal{E} \ne 0$, both eq. (B.11) and eq. (3.6) can fail strictly.
- **Compiling counterexamples**:
  - `Papers.arxiv_2205_13355.exists_counterexample_precondCondSpdUpperBound_fin_two`
    (`Papers/arxiv_2205_13355/PreconditioningBounds.lean`): a $2 \times 2$ symmetric positive
    definite matrix $A$, $\mu = 0$, orthonormal $\widehat{U}$, positive eigenvalues $\theta$ with
    `IsLeast (Set.range θ) (1 / 100)`, positive semidefinite $E$, and symmetric $\mathcal{E}$ with
    $A = \widehat{A}_N + E + \mathcal{E}$ for which both eq. (B.11) and eq. (3.6) fail strictly.
  - `Papers.arxiv_2205_13355.exists_counterexample_precondCondSpdUpperBound_low_rank`
    (`Papers/arxiv_2205_13355/PreconditioningBounds.lean`): a rank-$2$ counterexample in dimension
    $n = 3$ ($1 \le k < n$) with strictly decreasing positive Ritz values (`StrictAnti θ`,
    `IsLeast (Set.range θ) (1 / 1600)`).
  - `Papers.arxiv_2205_13355.exists_counterexample_precondCondSpdUpperBound_flMatMul_fin_four`
    (`Papers/arxiv_2205_13355/FinitePrecisionCounterexamples.lean`): a rank-$2$ ($n = 4$)
    counterexample on a `binary16`-exact strictly positive definite matrix $A$ ($\|A\|_2 = 3001 <
    65504$) where $\widehat{A}_N = \widehat{U} \mathrm{diag}(\theta) \widehat{U}^T =
    \mathrm{perturbedPsdNystromApprox}\,A\,Q\,\Delta$ arises directly from IEEE `binary16`
    `FloatingPoint.flMatMul` schedules $|\delta|, |\eta| \le 2^{-11}$ with positive definite
    perturbed Gram matrix and `IsLeast (Set.range θ) (1 / 64)`.
- **Amended statements**:
  - Unconditional general SPD bounds retaining $\|\mathcal{E}\|_2 / (\widehat{\lambda}_k + \mu)$
    for all $\widehat{\lambda}_k + \mu > 0$:
    `Papers.arxiv_2205_13355.inv_minEigenvalue_splitPrecondShifted_le_general` and
    `Papers.arxiv_2205_13355.spectralCond_le_precondCondSpdGeneralUpperBound`
    (`Papers/arxiv_2205_13355/PreconditioningBounds.lean`).
  - Verbatim displayed bounds under $1 \le \widehat{\lambda}_k + \mu \lor \mathcal{E} = 0$:
    `Papers.arxiv_2205_13355.inv_minEigenvalue_splitPrecondShifted_le` and
    `Papers.arxiv_2205_13355.spectralCond_le_precondCondSpdUpperBound`.

---

### 2. Theorem 2.1 Quantitative Framing (Section 2.3, eqs. (2.16), (2.28), (2.33), (2.39), and Appendix A)

- **Source location**: Section 2.1 (Assumptions 1–7, lines 204–227), Section 2.3 (Theorem 2.1, eq.
  (2.16), and proof eqs. (2.17)–(2.39), lines 280–469), and Appendix A (lines 996–1115) in
  `arXiv:2205.13355v3`.
- **Note**: Theorem 2.1 is stated with the informal precision symbols $\ll$ (Assumptions 4 and 7,
  eqs. (2.8)–(2.9)) and $\lesssim$ (dropping higher-order terms in the first-order inverse
  approximation preceding eq. (2.33) and in eqs. (2.16), (2.34), (2.35), and (2.39)). In
  `Papers/arxiv_2205_13355/ShiftedFinitePrecision.lean`, we make these regimes explicit without
  dropping higher-order terms:
  1. The perturbed inverse $(\Omega^T (A + \widehat{\nu} I) \Omega + \Delta_2)^{-1}$ is bounded
     **exactly and nonlinearly** via the Banach resolvent inequality under
     $\|(\Omega^T (A + \widehat{\nu} I) \Omega)^{-1}\|_2 \|\Delta_2\|_2 \le 1/2$
     (`frobNorm_shiftedNystrom_diff_le`, valid for all $\theta < 1$ with factor $(1 - \theta)^{-1}$),
     eliminating the first-order approximation error in eq. (2.33).
  2. The informal conditions $\kappa_2(A_k + \widehat{\nu} I_k)\widetilde{\kappa}(\Omega)^2 \ll u_p^{-2}, u^{-1}$
     (eqs. (2.8)–(2.9)) and Appendix A.4's quadratic absorption inequality (lines 1085–1088) are
     instantiated with explicit non-asymptotic bounds yielding `highamTildeGamma (308 + 3 * c_ν)`
     (`frobNorm_shiftedNystrom_simplified_le`, `frobNorm_sub_shiftedNystrom_simplified_le`, and the
     concrete `FloatingPoint.flMatMul` specialization `frobNorm_sub_shiftedNystrom_flMatMul_le`).
  3. In the final triangle inequality (`main_arxiv.tex`, lines 463–467), absorbing the shift term
     $\widehat{\nu} \|I\|_F = n^{1/2}\widehat{\nu}$ uses the scale-invariant shift bound
     $\widehat{\nu} \le c_\nu u_p \|A\|_F \widetilde{\kappa}(\Omega)^2$, which follows automatically
     from Assumption 6 ($\widehat{\nu} \le c_\nu u_p \|A\|_F \|\Omega\|_F^2$) for orthonormal
     sketches $\Omega^T \Omega = I_k$ via `frobNorm_sq_le_sketchCondKappa_sq_of_orthonormal`.
  4. Minor intermediate printing slips in the proof — line 328 writes $3k + 1$ in the first term of
     eq. (2.28) where Appendix A.1 eq. (A.4) derives the sharper $k + 1$, and lines 395 and 399 omit
     transpose signs on the trailing $\Delta_1$ factors before eq. (2.33) — do not affect the
     validity of Theorem 2.1.

## Scope & Coverage

- **Coverage**: Formalizes Sections 1–4 and Appendices A–B of `arXiv:2205.13355v3`, including:
  - Exact single-pass Nyström approximation eq. (1.1), error eq. (2.1), Frangella–Tropp–Udell
    expected Gaussian error bound eq. (2.4), and Algorithm 2.1 (`NystromApprox.lean`,
    `NystromErrorBounds.lean`);
  - Section 2.1–2.2 Moore–Penrose conditioning, sketch conditioning $\widetilde{\kappa}(\Omega)$ eq.
    (2.10), weighted pseudoinverse $X_A^\dagger$ eq. (2.11), and deterministic bounds eqs. (2.14)
    and (2.15), together with Section 2.4 Frobenius heuristics eqs. (2.40)–(2.41) and Section 2.5
    assumption, Cholesky-success, and shift-proposal guarantees eqs. (2.42)–(2.49)
    (`PinvConditioning.lean`, `WeightedPseudoinverse.lean`, `FrobeniusNystrom.lean`);
  - Section 2.3 and Appendix A shifted mixed-precision finite-precision analysis, exact Algorithm 2.1
    backtracking eq. (2.32), Cholesky conditioning eq. (2.36), exact nonlinear perturbation bound
    eq. (2.33), and Theorem 2.1 eq. (2.16) (including concrete IEEE `FloatingPoint.flMatMul`
    instantiation and a `Fin 3` `binary32`/`binary64` non-vacuity witness)
    (`ShiftedFinitePrecision.lean`);
  - Section 3 and Appendix B spectral limited memory preconditioning eqs. (3.1)–(3.4) and
    Theorem 3.1 condition number bounds eqs. (3.5)–(3.6), together with compiling counterexamples
    and repaired SPD bounds (`Preconditioning.lean`, `PreconditioningBounds.lean`,
    `FinitePrecisionCounterexamples.lean`);
  - Section 4 mathematical constructions for synthetic exponential-decay, polynomial-decay, and
    PSD-noise families (Section 4.1.1), left-PCG equivalence and similarity (Section 4.2.2), and
    Gaussian RBF kernel ridge regression matrices (Section 4.3) (`NumericalBenchmarks.lean`).
    Empirical MATLAB plots and timing experiments on external SuiteSparse data files are numerical
    illustrations rather than mathematical theorems.
  - Supplementary Gaussian random-matrix and unshifted spectral-norm perturbation modules
    (`WeightedPseudoinverseProb.lean`, `NystromPerturbation.lean`, `NystromOrthonormalFactor.lean`,
    `FinitePrecisionError.lean`) remain included and proved under standard Lean axioms.

## Shared Mathematical Prerequisite

- `PaperLib/NumericalAnalysis/FloatingPoint/HighamGamma.lean`: Higham scaled rounding-error
  constants $\widetilde{\gamma}_n^{(c)} = c n u / (1 - c n u)$, Frobenius and Euclidean spectral-norm
  forward error bounds for floating-point matrix multiplication `flMatMul`, and low-precision
  floating-point format constants.

## Section-to-Module Mapping

| Paper Section (`arXiv:2205.13355v3`) | Module | Key Formalized Results |
|:--- |:--- |:--- |
| Sections 1 & 2 (eqs. (1.1), (2.1), Algorithm 2.1) | `Papers/arxiv_2205_13355/NystromApprox.lean` | `psdNystromApprox`, `psdNystromError`, `psdNystromApprox_eq_sqrt_mul_rangeProjector`, `psdNystromApprox_mul_of_vecMul_injective`, `eigenvalues₀_le_l2_opNorm_psdNystromError`, `unshifted_nystrom_svd_approx_and_eigvecs` |
| Section 2 (eq. (2.4)) | `Papers/arxiv_2205_13355/NystromErrorBounds.lean` | `integral_l2_opNorm_psdNystromError_stdGaussianMatrix_le_eigenvalues₀`, `integral_l2_opNorm_psdNystromError_qr_le_inf`, `l2_opNorm_sub_flMatMul_le_nystromFinPrecEstimate` |
| Section 2.1 (Moore–Penrose conditioning) | `Papers/arxiv_2205_13355/PinvConditioning.lean` | `l2PinvCondNumber`, `l2PinvCondNumber_truncatedSVD_eq_eigenvalues₀`, `measureReal_l2_opNorm_ge_stdGaussianMatrix_le`, `measureReal_singularValues_pred_lt_stdGaussianMatrix_le` |
| Section 2.2 (eqs. (2.11)–(2.15)) | `Papers/arxiv_2205_13355/WeightedPseudoinverse.lean` | `weightedPinv`, `weightedPinv_eq_sqrt_mul_pinv`, `l2_opNorm_weightedPinv_le_of_topEigenvectors`, `l2_opNorm_inv_transpose_mul_self_le_of_topEigenvectors` |
| Sections 2.1–2.2, 2.4–2.5 (eqs. (2.10), (2.14)–(2.15), (2.40)–(2.49)) | `Papers/arxiv_2205_13355/FrobeniusNystrom.lean` | `frobNorm`, `frobNorm_flMatMul_sub_le`, `sketchCondKappa`, `l2_opNorm_weightedPinv_shifted_le`, `l2_opNorm_inv_transpose_mul_shifted_le`, `posDef_add_of_l2_opNorm_inv_mul_lt_one`, `frobHeuristicFull`, `frobHeuristicSimple`, `minEigenvalue_shiftedGram_ge`, `posDef_tildeB_of_frobNorm_lt_one`, `shift_proposal_satisfies_cond` |
| Section 2.3 & Appendix A (Theorem 2.1, eqs. (2.16)–(2.39), (A.1)–(A.4)) | `Papers/arxiv_2205_13355/ShiftedFinitePrecision.lean` | `shiftRemovalError`, `shiftedNystrom_backtrack_eq`, `frobNorm_choleskyFactor_sq_le`, `l2PinvCondNumber_cholesky_le`, `frobNorm_shiftedNystrom_diff_le`, `frobNorm_shiftedNystrom_simplified_le`, `frobNorm_sub_shiftedNystrom_simplified_le`, `frobNorm_sub_shiftedNystrom_flMatMul_le`, `exists_shifted_finitePrecision_witness_fin_three` |
| Section 3 & Section 3.1 setup (eqs. (3.1)–(3.4)) | `Papers/arxiv_2205_13355/Preconditioning.lean` | `spectralLMP`, `spectralLMPInv`, `spectralLMPInv_mul_shifted_mul_eigvecs`, `nystromLMPInv`, `cfcSqrt_nystromLMPInv`, `splitPrecondShifted` |
| Section 3.1 & Appendix B (Theorem 3.1, eqs. (3.5)–(3.6), (B.1)–(B.11)) | `Papers/arxiv_2205_13355/PreconditioningBounds.lean` | `spectralCond_mem_Icc_precondCondBounds`, `spectralCond_le_precondCondSpdGeneralUpperBound`, `spectralCond_le_precondCondSpdUpperBound`, `spectralCond_exact_nystrom_mem_Icc`, `exists_counterexample_precondCondSpdUpperBound_low_rank` |
| Section 3.1 (`binary16` counterexample) & supplementary witnesses | `Papers/arxiv_2205_13355/FinitePrecisionCounterexamples.lean` | `exists_counterexample_precondCondSpdUpperBound_flMatMul_fin_four`, `exists_joint_mixed_precision_nystrom_witness` |
| Section 4 (Sections 4.1.1, 4.2.2, 4.3) | `Papers/arxiv_2205_13355/NumericalBenchmarks.lean` | `expDecayMatrix`, `polyDecayMatrix`, `psdNoiseMatrix`, `conj_sqrt_splitPrecondShifted_eq_leftPrecond`, `posSemidef_gaussianKernelMatrix` |
| Supplementary Gaussian & unshifted spectral-norm analyses | `WeightedPseudoinverseProb.lean`, `NystromPerturbation.lean`, `NystromOrthonormalFactor.lean`, `FinitePrecisionError.lean` | `measureReal_l2_opNorm_weightedPinv_gt_stdGaussianMatrix_le`, `perturbedPsdNystromApprox_eq_add_firstOrder_add_remainder`, `orthonormalFactor`, `measureReal_perturbedPsdNystromApprox_flMatMul_error_gt_le` |
