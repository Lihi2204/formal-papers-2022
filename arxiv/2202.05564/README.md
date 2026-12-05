# Formalization of `arXiv:2202.05564v1` — JADD Channel Prediction for FDD Massive MIMO

## Formalization Notes

This document records mathematical discrepancies identified in the LaTeX source (`bare_jrnl.tex`) of Ziao Qin, Haifan Yin, Yandi Cao, Weidong Li, and David Gesbert, *"A Partial Reciprocity-based Channel Prediction Framework for FDD Massive MIMO with High Mobility"* (`arXiv:2202.05564v1`, DOI `https://doi.org/10.1109/TWC.2022.3178499`), together with machine-checked disproofs, counterexamples, and amended statements formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2202_05564`.

Standing physical hypotheses are shown jointly satisfiable on the 3GPP NR band n65 array and a two-path high-mobility channel in `Papers.arxiv_2202_05564.standing_hypotheses_nonvacuous` (`Papers/arxiv_2202_05564/SystemModel.lean`), and on the physical array family `Papers.arxiv_2202_05564.isPhysical_collisionArray` (`Papers/arxiv_2202_05564/RefutedPerformance.lean`).

---

### Refuted Key Results

The following three key performance claims in Section 5.1 and Appendices B–C do not hold as stated under the paper's standing physical hypotheses and cannot be salvaged without fundamentally altering the claims; each has a counterexample formalized in `Papers/arxiv_2202_05564/RefutedPerformance.lean` and `Papers/arxiv_2202_05564/AsymptoticAndBounds.lean` under standard Lean axioms:

1. **Lemma 2 — Off-diagonal orthogonality (Appendix B, `arXiv:2202.05564v1`)**
   - **Note**: Lemma 2 asserts that for all $i, j \in \{1, \dots, N_s\}$, the rotated downlink angle-delay basis vectors satisfy $\mathbf{d}_i^{\mathrm{H}} \mathbf{d}_j = \delta_{ij}$. While the diagonal identity $\mathbf{d}_j^{\mathrm{H}} \mathbf{d}_j = 1$ holds (`Papers.arxiv_2202_05564.lemma2_diag_dotProduct_self`), the off-diagonal claim $\mathbf{d}_i^{\mathrm{H}} \mathbf{d}_j = 0$ ($i \ne j$) in general fails because column $i$ and column $j$ are rotated by *distinct* frequency-shift unitary matrices $\mathbf{R}(\theta_i, \phi_i)$ and $\mathbf{R}(\theta_j, \phi_j)$, leaving $\mathbf{R}_{i,j} = \mathbf{R}(\theta_i, \phi_i)^{\mathrm{H}} \mathbf{R}(\theta_j, \phi_j) \ne \mathbf{I}$ inside $\mathbf{q}_i^{\mathrm{H}}(\mathbf{I}_{N_f} \otimes \mathbf{R}_{i,j})\mathbf{q}_j$.
   - **Lean 4 counterexample and formalization**:
     - `Papers.arxiv_2202_05564.lemma2_offDiag_false_nrN65` proves that on the 3GPP NR band n65 array (`nrN65Array`), distinct DFT columns $k_0 = (0,(0,0))$ and $k_1 = (0,(0,1))$ with physical angles $(\pi/2, \pi/2)$ and $(0, \pi/2)$ have $(\mathbf{d}_0^{\mathrm{H}}\mathbf{d}_1).\mathrm{im} < 0$ and thus $\mathbf{d}_0^{\mathrm{H}}\mathbf{d}_1 \ne 0$.
     - `Papers.arxiv_2202_05564.lemma2_offDiag_false_onGrid_collision` proves that on the physical array `collisionArray` (`isPhysical_collisionArray`, $N_f=1, N_h=1, N_v=2, f^d=2f^u, l_v=c/f^u$) with distinct DFT columns $k_0 = (0,(0,0))$ and $k_1 = (0,(0,1))$ and exact on-grid angles $(\pi/2, \pi/2)$ and $(\pi/3, \pi/2)$, the rotated basis vectors actually coincide ($\mathbf{d}_0 = \mathbf{d}_1$), giving $\mathbf{d}_0^{\mathrm{H}} \mathbf{d}_1 = 1 \ne 0$.
   - **Impact**: Although Appendix B invokes Lemma 2 to evaluate the noise Frobenius norm $\|\mathbf{D}\mathbf{E}(t_p)(\mathbf{S}^\dagger)^\top\|_F^2$, `Papers.arxiv_2202_05564.frobenius_normSq_dlBasis_doppler_pinvS` (`Papers/arxiv_2202_05564/DownlinkTraining.lean`) proves that same identity $\|\mathbf{D}\mathbf{E}(t_p)(\mathbf{S}^\dagger)^\top\|_F^2 = N_s M$ directly from unit column norms of $\mathbf{D}$ via cyclic trace without off-diagonal orthogonality.

2. **Theorem 1 — Full-dimension identity and lower-bound claim (Section 5.1, Eq. (58), and Appendix B, `arXiv:2202.05564v1`)**
   - **Note**: Theorem 1 asserts that setting $N_s = N_f N_t$ yields the lower bound $\varepsilon = 10\log_{10}(\sigma^2 N_s M / \mathbb{E}\|\mathbf{h}^d(t_p)\|_2^2)$, relying in Appendix B on $\mathbf{D}\mathbf{D}^\dagger = \mathbf{I}_{N_f N_t}$. Both parts fail in general:
     1. When the $N_s = N_f N_t$ columns of $\mathbf{D}$ are formed by per-column frequency-shift rotations as in Proposition 1, Eq. (33), distinct DFT columns can collide so $\mathbf{D}$ is rank-deficient and $\mathbf{D}\mathbf{D}^\dagger \ne \mathbf{I}$.
     2. Even when $\mathbf{D}$ is restricted to be genuinely unitary ($\mathbf{D}\mathbf{D}^{\mathrm{H}} = \mathbf{I}$ and $\mathbf{D}^{\mathrm{H}}\mathbf{D} = \mathbf{I}$), where the equality Eq. (58) holds verbatim (`Papers.arxiv_2202_05564.theorem1_unitary_equality`), choosing $N_s = N_f N_t$ maximizes rather than minimizes the noise amplification term $N_s M \sigma^2$, so it is *not* a lower bound on the JADD prediction error.
   - **Lean 4 counterexample and formalization**:
     - `Papers.arxiv_2202_05564.theorem1_fullDim_identity_false_of_collision` proves that on `collisionArray` with $N_s = N_f N_t = 2$, $\mathrm{rank}(\mathbf{D}) < 2$ and $\mathbf{D}\mathbf{D}^\dagger \ne \mathbf{I}$.
     - `Papers.arxiv_2202_05564.theorem1_lowerBound_false` proves that on `nrN65Array` ($N_f N_t = 9792$) with $M = 1$, $\sigma > 0$, $\mathbf{S} = \mathbf{I}$, and $\mathbf{h}^d = \mathbf{d}_0$, choosing sparse $N_s = 1$ gives linear NMSE $\sigma^2$ (`jaddDbError = 10 * Real.logb 10 (σ ^ 2)`), strictly smaller than the value $9792\,\sigma^2$ achieved by any unitary full-size matrix ($N_s = 9792$).

3. **Theorem 2 — Asymptotic zero prediction error (Section 5.1, Eq. (59), and Appendix C, `arXiv:2202.05564v1`)**
   - **Note**: Theorem 2 asserts that with $L = 1, N_L = 2, N_s = N_P$, the normalized downlink prediction error converges to $0$ as $N_t, N_f \to \infty$. However, for generic off-grid delays, a single DFT bin cannot capture the continuous delay steering vector uniformly as $N_f \to \infty$: the maximum inner product squared with any DFT column of length $N_f$ stays bounded away from $N_f$, leaving a constant residual energy fraction. (Moreover, Appendix C relaxes $\|\mathbf{x} - \mathbf{y}\|^2$ to $\|\mathbf{x}\|^2 + \|\mathbf{y}\|^2$ without justification, and the $1/\sqrt{N_t N_f}$ DFT scaling does not cancel the factor in the denominator when paths concentrate energy proportional to $\sqrt{N_t N_f}$.)
   - **Formal disproof & sound case (`Papers/arxiv_2202_05564/AsymptoticAndBounds.lean`)**:
     - `Papers.arxiv_2202_05564.theorem2_asymptotic_false` and `Papers.arxiv_2202_05564.theorem2_not_tendsto_zero` prove that for $P = 1, N_s = 1, M = 1, \sigma = 0$, *any* physical UPA array with odd $N_f \ge 3$, and off-grid single-path delay $\tau = 1 / (2 f_\Delta)$, for *every* DFT column index $k$ and *every* choice of rotation angles $(\theta_j, \phi_j)$, the relative projection error and `jaddLinearNMSE` are both bounded below by $5/9$, so no sequence of odd-$N_f$ arrays with $N_f(n) = 2n+3 \to \infty$ can converge to $0$ (`¬ Filter.Tendsto err Filter.atTop (nhds 0)`).
     - `Papers.arxiv_2202_05564.theorem2_onGrid_exact_recovery` and `Papers.arxiv_2202_05564.theorem2_onGrid_endToEnd_exact_recovery` prove exact zero prediction error when $(\tau, \theta, \phi)$ lies exactly on a DFT grid bin.

No further downstream formal mathematical theorems in `bare_jrnl.tex` depend on Theorem 2 (which concludes Section 5.1 alongside Remark 2); Section 6 reports empirical 3GPP CDL-A/CDL-D simulation plots.

---

### Repairable Discrepancies and Formalization Notes

The following local discrepancies and scale-notation typos in Sections 3–5 and Appendices A and D admit concrete counterexamples and adjusted formulations, all formalized in `Papers/arxiv_2202_05564/`:

1. **Spurious delay-vector phase prefix (Section 3.1, Eq. (13), `arXiv:2202.05564v1`)**
   - **Note**: Eq. (13) prepends $e^{-j 2\pi f^u f_\Delta \tau_p^u}$ to $\mathbf{c}(\tau_p^u)$, which has inconsistent physical units ($\mathrm{Hz}^2 \cdot \mathrm{s}$) and does not appear when vectorizing Eq. (10) into Eq. (12).
   - **Counterexample and formalization**: `Papers.arxiv_2202_05564.spuriousFactor_ne_delayVec_nrN65` exhibits the mismatch $-1 \ne 1$ on `nrN65Array` at $\tau = 1 / (2 \cdot 1.92 \times 10^9 \cdot 3 \times 10^4)$, and `Papers.arxiv_2202_05564.ulChannelVec_eq_sum` proves the exact vectorization using `delayVec`.

2. **Matrix $\mathbf{Z}_2$ entry typos (Section 3.2, Eq. (24), `arXiv:2202.05564v1`)**
   - **Note**: The printed $(1,2)$ and $(2,1)$ entries of $\mathbf{Z}_2$ in Eq. (24) both read $z_1(i)^{L-1}$ instead of $z_1(i)^{L-2}$ and $z_2(i)^{L-1}$.
   - **Counterexample and formalization**: `Papers.arxiv_2202_05564.eq489_rightVandermonde_typo_counterexample` refutes $\mathbf{P}_0 = \mathbf{Z}_1 \mathbf{A}_u \mathbf{Z}_2$ under the printed matrix at $M=2, L=3, N_L=5$; the corrected `mpRightVandermonde` satisfies `mpMatrixP0_eq_mul` and `mpMatrixP1_eq_mul` (`Papers/arxiv_2202_05564/MatrixPencil.lean`).

3. **Lemma 1 missing hypotheses and zero eigenvalues (Section 3.2, Lemma 1, Eq. (27), `arXiv:2202.05564v1`)**
   - **Note**: Lemma 1 states without distinct-pole or nonzero-amplitude hypotheses that every eigenvalue of $\mathbf{P}_0^\dagger \mathbf{P}_1$ in Eq. (27) equals a pole $z_m^u(i)$. Whenever $L > M$, $0$ is always an eigenvalue of the $L \times L$ rank-$M$ matrix $\mathbf{P}_0^\dagger \mathbf{P}_1$.
   - **Counterexample and formalization**: `Papers.arxiv_2202_05564.lemma1_literal_eigenvalue_eq_pole_false` proves that for $M=1, L=2, N_L=4$ with $a=[1], z=[1]$, the vector $v=[1,-1]^\top$ is a $0$-eigenvector even though $0 \ne z_0$. Sharp Hua–Sarkar repairs with pairwise distinct poles and nonzero amplitudes are proved in `lemma1_pole_is_eigenvalue`, `lemma1_nonzero_eigenvalue_eq_pole`, and `lemma1_square_eigenvalue_eq_pole` ($L = M$).

4. **Missing Wax–Kailath complexity penalty in MDL (Section 3.3, unnumbered MDL equation, `arXiv:2202.05564v1`)**
   - **Note**: The unnumbered MDL objective displayed at the start of Section 3.3 prints only the log-likelihood term and omits the Wax–Kailath penalty $\frac{1}{2} x(2L - x)\log N_L$. Without the penalty, AM–GM forces the objective to be everywhere nonnegative (`paperMdlObjective_nonneg`) and identically $0$ at $x = L - 1$ (`paperMdlObjective_last_eq_zero`), always selecting $L - 1$ rather than $M$.
   - **Formalization**: `waxKailathMdl_lt_of_const_tail` proves that adding the penalty causes the true rank $k$ to strictly outperform every larger $x > k$ when tail singular values are constant (`Papers/arxiv_2202_05564/MatrixPencil.lean`).

5. **Truncated SVD submatrix row-slice indices (Section 3.3, Eq. (31), `arXiv:2202.05564v1`)**
   - **Note**: Slicing $\mathbf{V}_M \in \mathbb{C}^{(L+1)\times M}$ at rows `1:M-1` and `2:M` in Eq. (31) yields $M - 1$ columns (rank $< M$, and $0$ columns when $M = 1$) instead of $L$ columns.
   - **Counterexample and formalization**: `eq565_svd_submatrix_defect` and `eq565_svd_submatrix_defect_eq_one` establish the rank drop, while `eq565_svd_submatrix_repair` and `eq560_truncatedSVD_pole_recovery` prove that slicing rows `2:L+1` and `1:L` recovers the exact $L$-column submatrices and poles (`Papers/arxiv_2202_05564/MatrixPencil.lean`).

6. **Unsigned `arccos` Doppler sign ambiguity (Section 4.1, Eq. (35), `arXiv:2202.05564v1`)**
   - **Note**: Using $\arccos(\Re(z / |z|)) \in [0, \pi]$ in Eq. (35) drops the sign of negative uplink Doppler phases $w^u \in (-\pi, 0)$.
   - **Counterexample and formalization**: `eq40_arccos_loses_sign_nrN65` proves failure on `nrN65Array` at $w^u = -\pi/2$, while `signedArgDlPoleFromUl_recovers` proves exact recovery for all $w^u \in (-\pi, \pi]$ via `Complex.arg` (`Papers/arxiv_2202_05564/AngleDelayDFT.lean`).

7. **Pilot-time vs. prediction-time Doppler matrix mismatch (Section 4.2, Eq. (52) vs. Section 5.1, Eq. (55), `arXiv:2202.05564v1`)**
   - **Note**: Eq. (52) constructs $\hat{\mathbf{a}}^d$ using $\mathbf{E}(t)$ at pilot time $t$, while Eq. (55) simplifies $\mathbf{D}\mathbf{E}(t_p)(\mathbf{D}\mathbf{E}(t_p))^\dagger$ at $t_p = t + T_d$. For $M = 1$ or $T_d = 0$, exact noiseless recovery holds (`jadd_exact_recovery_of_single_doppler`, `jadd_exact_recovery_of_delay_zero`, `jadd_exact_recovery`, `jadd_precoded_exact_recovery`), whereas for $M \ge 2$ and $T_d > 0$ with distinct Doppler shifts, $\mathbf{E}(t + T_d)\mathbf{E}(t)^\dagger \mathbf{E}(t) \ne \mathbf{E}(t + T_d)$ (`dlDopplerMatrix_mul_pinv_mul_ne`, `dlDopplerMatrix_mul_pinv_mul_ne_of_distinct`, `dlDopplerMatrix_time_mismatch_witness` in `Papers/arxiv_2202_05564/DownlinkTraining.lean`).

8. **Appendix A 1D-DFT flattening and angle-inversion formulas (Appendix A, `arXiv:2202.05564v1`)**
   - **Note**: The DFT-column display in Appendix A writes the DFT column using an unnormalized 1D DFT vector rather than the 3D Kronecker product $\mathbf{W}(N_f)^H \otimes \mathbf{W}(N_h) \otimes \mathbf{W}(N_v)$ of Eq. (15), and the angle-inversion display in Appendix A writes $\sin\theta_j \sin\phi_j$ (instead of $\cos\theta_j \cos\phi_j$ per Section 2, Eq. (3)) and unshifted 1-based indices $i^v \in \{1, \dots, N_v\}$, yielding $\cos\theta_j > 1$ on `nrN65Array`.
   - **Counterexamples**: `appendixA_flatKronCol_ne_angleDelayCol_nrN65`, `appendixA_eq962_ratio_gt_one`, and `appendixA_eq962_no_real_angle_nrN65` (`Papers/arxiv_2202_05564/AngleDelayDFT.lean`).

9. **Section 5.2 summary complexity bound (Section 5.2, `arXiv:2202.05564v1`)**
   - **Note**: After summing $\mathcal{O}(N_f^2 N_t^2)$ (parameter transformation) and $\mathcal{O}(N_f N_t N_s^2 M^2)$ (channel prediction) in Section 5.2, the prose summary reports only $\mathcal{O}(N_f N_t N_s^2 M^2)$, silently dropping the $\mathcal{O}(N_f^2 N_t^2)$ summand. This reduction holds when $N_s M \ge \sqrt{N_f N_t}$ (including the full-dimension regime $N_s = N_f N_t$) and fails in the sparse regime $N_s M < \sqrt{N_f N_t}$, where $N_f^2 N_t^2$ strictly dominates $N_f N_t N_s^2 M^2$ (`Papers.arxiv_2202_05564.sec52_complexity_summand_dominates_sparse` in `Papers/arxiv_2202_05564/DownlinkTraining.lean`).

10. **Remark 2 — Decibel-vs-linear scale-notation typo (Section 5.1, Eq. (60), and Appendix D, `arXiv:2202.05564v1`)**
    - **Note**: Eq. (60) in Remark 2 is a scale-notation typo: it places the symbol $\varepsilon$ — defined in Eq. (54) on the decibel scale $10 \log_{10}(\mathrm{NMSE})$ — between two linear-scale quantities (`signalRelErr - noiseTerm` and `signalRelErr + noiseTerm`), whereas the derivation in Appendix D bounds the *linear-scale* expectation inside $10\log_{10}(\cdot)$. The linear-scale inequality derived in Appendix D holds verbatim.
    - **Formalization (`Papers/arxiv_2202_05564/AsymptoticAndBounds.lean`)**:
      - `Papers.arxiv_2202_05564.remark2_linearNMSE_eq` and `Papers.arxiv_2202_05564.remark2_linearNMSE_bounds` formalize the exact linear-scale decomposition $\mathrm{NMSE} = \mathrm{signalRelErr} + \mathrm{noiseTerm}$ and the verbatim two-sided linear-scale bounds from Appendix D.
      - `Papers.arxiv_2202_05564.remark2_literal_false` records that the literal mixed-scale inequality Eq. (60) fails on `nrN65Array` with $N_s = M = L = 1, N_L = 2, \mathbf{S} = \mathbf{I}, \sigma = 1$, and $\mathbf{h}^d = 10\,\mathbf{d}_0$ (`jaddDbError = -20 < -1/100 = remark2Lhs`).

## Source & Attribution

- **Title**: *A Partial Reciprocity-based Channel Prediction Framework for FDD Massive MIMO with High Mobility*
- **Author(s)**: Ziao Qin, Haifan Yin, Yandi Cao, Weidong Li, David Gesbert
- **Copyright**: Copyright © 2022 Ziao Qin, Haifan Yin, Yandi Cao, Weidong Li, David Gesbert (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.05564 (`arXiv:2202.05564v1`); DOI: https://doi.org/10.1109/TWC.2022.3178499; arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Summary and Scope

This directory contains a Lean 4 formalization of `arXiv:2202.05564v1` (`bare_jrnl.tex`, English; Section 6 reports empirical 3GPP CDL-A/CDL-D simulation plots and Section 7 is conclusion prose). All declarations are placed inside `namespace Papers.arxiv_2202_05564` and are verified with zero `sorry`s, reusing canonical carriers from `Mathlib`, `TauCeti` (`TauCeti.Probability.Distributions.Gaussian.ProperComplex.{Basic,Moments,Affine}`, `TauCeti.LinearAlgebra.Matrix.Rank`), and `PaperLib` (`PaperLib.Analysis.Fourier.CircularConvolution2D`, `PaperLib.LinearAlgebra.Matrix.Kronecker`, `PaperLib.LinearAlgebra.Matrix.GeneralizedInverse`, and `PaperLib.NumericalAnalysis.LinearAlgebra.TruncatedSVD`).

- **Sound Sections 2–4, Section 5.2, Appendix D, and local repairs**: All well-posed system definitions, partial reciprocity identities, 3D DFT angle-delay decomposition, Matrix Pencil factorizations, Algorithm 1 end-to-end support/pole/Doppler extraction, Section 3.3 Wax–Kailath MDL and truncated-SVD pole recovery (`eq560_truncatedSVD_pole_recovery`), Assumption 1 quasi-stationarity and drift bounds, Proposition 1, Remark 1, JADD precoding and noiseless recovery conditions (`jadd_precoded_received_reconstruction`, `jadd_precoded_exact_recovery`), the Appendix B Frobenius norm identity (proved directly without off-diagonal orthogonality), `TauCeti.Probability.properComplexGaussianMeasure` noise expectation, the linear-scale Appendix D bounds of Remark 2 (`remark2_linearNMSE_eq`, `remark2_linearNMSE_bounds`), feedback overhead bound, and sharp repairs for local discrepancies are formally proved.
- **Refuted Section 5.1 / Appendices B–C claims**: Three key performance claims in Section 5.1 and Appendices B–C (Lemma 2 off-diagonal orthogonality, Theorem 1, and Theorem 2) do not hold as stated under the paper's standing physical hypotheses and are formally disproved under standard Lean axioms (alongside standing-hypothesis non-vacuity and physical channel realization witnesses `Papers.arxiv_2202_05564.standing_hypotheses_nonvacuous`, `Papers.arxiv_2202_05564.isPhysical_collisionArray`, `Papers.arxiv_2202_05564.exists_nrN65Array_physical_channel_eq_smul_d0`, and `Papers.arxiv_2202_05564.exists_physical_offGrid_channel`). See `## Refuted Key Results` below and `## Formalization Notes` for full details.

---

## Refuted Key Results

Under all standing physical hypotheses of Section 2 (`UpaArray.IsPhysical`, `MultipathChannel.IsPhysical`, verified jointly inhabited by `Papers.arxiv_2202_05564.standing_hypotheses_nonvacuous` and `Papers.arxiv_2202_05564.isPhysical_collisionArray`) and local theorem hypotheses, the following compiled results in `arXiv:2202.05564v1` are formally disproved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`; see `## Formalization Notes`):

- **Lemma 2 (Appendix B, `arXiv:2202.05564v1`)** — off-diagonal orthogonality (`d_i^H d_j = 0` for `i ≠ j`) is refuted both on the 3GPP NR band n65 array by `Papers.arxiv_2202_05564.lemma2_offDiag_false_nrN65` and on an exact on-grid physical array by `Papers.arxiv_2202_05564.lemma2_offDiag_false_onGrid_collision` (where `d₀ = d₁`, giving inner product `1`). The diagonal identity (`i = j`) is proved in `Papers.arxiv_2202_05564.lemma2_diag_dotProduct_self`.
- **Theorem 1 (Section 5.1, Eq. (58), and Appendix B, `arXiv:2202.05564v1`)** — the full-dimension pseudoinverse identity `D D† = I` used in Appendix B is refuted under on-grid column collision by `Papers.arxiv_2202_05564.theorem1_fullDim_identity_false_of_collision`, and the lower-bound claim is refuted on the 3GPP NR band n65 array by `Papers.arxiv_2202_05564.theorem1_lowerBound_false` (sparse `N_s = 1` achieves `σ²` whereas any unitary `N_s = 9792` basis gives `9792 σ²`, with `d₀` realized by a physical 1-path channel via `Papers.arxiv_2202_05564.exists_nrN65Array_physical_channel_eq_smul_d0`). The unitary equality holds in `Papers.arxiv_2202_05564.theorem1_unitary_equality`, and the Appendix B Frobenius norm identity is proved without off-diagonal orthogonality in `Papers.arxiv_2202_05564.frobenius_normSq_dlBasis_doppler_pinvS`.
- **Theorem 2 (Section 5.1, Eq. (59), and Appendix C, `arXiv:2202.05564v1`)** — asymptotic convergence of the normalized prediction error to `0` as `N_t, N_f → ∞` at fixed `L = 1, N_L = 2, N_s = N_P` is refuted for off-grid delays (`τ = 1 / (2 f_Δ)`, odd `N_f ≥ 3`, non-vacuity witness `Papers.arxiv_2202_05564.exists_physical_offGrid_channel`) by `Papers.arxiv_2202_05564.theorem2_asymptotic_false` and `Papers.arxiv_2202_05564.theorem2_not_tendsto_zero` (establishing a uniform `5/9` lower bound for every DFT column and rotation angle and negating `Filter.Tendsto ... (nhds 0)`). Exact recovery for on-grid parameters is proved in `Papers.arxiv_2202_05564.theorem2_onGrid_exact_recovery` and `Papers.arxiv_2202_05564.theorem2_onGrid_endToEnd_exact_recovery`.

Note on **Remark 2 (Section 5.1, Eq. (60), and Appendix D)**: Eq. (60) contains a decibel-vs-linear scale-notation typo (placing the dB-scale symbol $\varepsilon$ of Eq. (54) between linear-scale bounds, witnessed by `Papers.arxiv_2202_05564.remark2_literal_false`), while the underlying linear-scale inequality derived in Appendix D holds verbatim (`Papers.arxiv_2202_05564.remark2_linearNMSE_eq`, `Papers.arxiv_2202_05564.remark2_linearNMSE_bounds`); see Repairable Note #10 in `## Formalization Notes`.

Downstream results not formalized (depend on refuted Lemma 2 / Theorem 1 / Theorem 2): None — all three refuted claims are directly disproved, Theorem 2 is a terminal claim in Section 5.1, the Appendix B Frobenius norm identity used toward Theorem 1 is proved independently of Lemma 2's off-diagonal claim, and all upstream definitions and sound results are formalized.

---

## Module Map

| File | Scope & Key Declarations |
|:--- |:--- |
| [Papers/arxiv_2202_05564.lean](Papers/arxiv_2202_05564/) | Root export module importing all six paper modules |
| [Papers/arxiv_2202_05564/SystemModel.lean](Papers/arxiv_2202_05564/SystemModel.lean) | Section 2 UPA/OFDM model (`UpaArray`, `MultipathChannel`, `nrN65Array`, `nrN65SampleChannel`, `standing_hypotheses_nonvacuous`, `steerVec`, `spatialRotMatrix`, `dopplerShift_reciprocity`, `ulPathChannel`, `dlPathChannel`) |
| [Papers/arxiv_2202_05564/AngleDelayDFT.lean](Papers/arxiv_2202_05564/AngleDelayDFT.lean) | Sections 3.1 & 4.1 (`delayVec`, `angleDelayMatrix`, `IsThresholdSupport`, Proposition 1 `dlBasisFromUlVec_ulAtom_eq_dlAtom`, Remark 1 `dualPol_dlBasisFromUlVec_eq`, repairs for Eq. (13), Eq. (35), and Appendix A) |
| [Papers/arxiv_2202_05564/MatrixPencil.lean](Papers/arxiv_2202_05564/MatrixPencil.lean) | Sections 3.2–3.3 (Assumption 1 `assumption1_exact_extrapolation` / `assumption1_drift_bound`, `mpMatrixP0` / `mpMatrixP1`, Lemma 1 counterexample + Hua–Sarkar repairs, Algorithm 1 `alg1ProjSamples` / `alg1_support_and_pole_recovery` / `alg1_exact_channel_pipeline`, `waxKailathMdl_lt_of_const_tail`, `eq565_svd_submatrix_repair`, `eq560_truncatedSVD_pole_recovery`) |
| [Papers/arxiv_2202_05564/DownlinkTraining.lean](Papers/arxiv_2202_05564/DownlinkTraining.lean) | Sections 4.2, 5.2 & Appendix B (`dlBasisMatrix`, `dlDopplerMatrix`, `jaddPrecoder`, `dlAmplitudeEstimate`, `jadd_precoded_received_reconstruction`, `jadd_precoded_exact_recovery`, `jadd_exact_recovery`, `dlDopplerMatrix_mul_pinv_mul_ne`, `frobenius_normSq_dlBasis_doppler_pinvS`, `integral_normSq_dlChannelPredict_error`, `sec52_complexity_summand_dominates_sparse`, `jaddFeedbackOverhead_le_mul`) |
| [Papers/arxiv_2202_05564/RefutedPerformance.lean](Papers/arxiv_2202_05564/RefutedPerformance.lean) | Section 5.1 & Appendix B (`jaddLinearNMSE`, `jaddDbError`, `exists_nrN65Array_physical_channel_eq_smul_d0`, `lemma2_diag_dotProduct_self`, `lemma2_offDiag_false_*`, `theorem1_*`) |
| [Papers/arxiv_2202_05564/AsymptoticAndBounds.lean](Papers/arxiv_2202_05564/AsymptoticAndBounds.lean) | Section 5.1 & Appendices C–D (`exists_physical_offGrid_channel`, `theorem2_asymptotic_false`, `theorem2_not_tendsto_zero`, `theorem2_onGrid_exact_recovery`, `theorem2_onGrid_endToEnd_exact_recovery`, `remark2_literal_false`, `remark2_linearNMSE_eq`, `remark2_linearNMSE_bounds`) |
| [Formalization Notes](#formalization-notes) | Detailed record of all refuted claims and local repairs |

---

## Verification

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) via `lake build`.
