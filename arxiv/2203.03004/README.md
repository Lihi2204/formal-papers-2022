# Formalization of `arXiv:2203.03004v2` (IRS-Aided NOMA with Imperfect CSI)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Low-Complexity Beamforming Design for IRS-Aided NOMA Communication System with Imperfect CSI*
- **Author(s)**: Yasaman Omid, S. M. Mahdi Shahabi, Cunhua Pan, Yansha Deng, Arumugam Nallanathan
- **Copyright**: Copyright © 2022 Yasaman Omid, S. M. Mahdi Shahabi, Cunhua Pan, Yansha Deng, Arumugam Nallanathan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.03004 (`arXiv:2203.03004v2`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes the mathematical results of `arXiv:2203.03004v2` (`main.tex`) in Lean 4 inside `namespace Papers.arxiv_2203_03004`. All proofs are `sorry`-free and rely exclusively on **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or megatheorem axioms.

All definitions, channel models, optimization reformulations, Theorem 1 and Appendix A derivations, Theorem 2 WMMSE equivalence, closed-form PDD-BSUM block updates and projections, Algorithm 1 monotone surrogate descent, discrete trellis dynamic-programming optimality, Big-O/Little-o complexity comparisons, and FDMA/TDMA benchmark proofs from Sections II–V and Appendix A are formalized in the modules below. Section I provides background context, Section VI presents Monte Carlo simulation parameters and empirical figures illustrating the results proved in Sections II–V, and Section VII states the conclusions.

During formalization, ten mathematical discrepancies in the source text were identified, countered with explicit Lean counterexamples, and repaired, alongside two structural modeling qualifications (see [Formalization Notes](#formalization-notes)).

## Module Map

- [`Papers/arxiv_2203_03004.lean`](Papers/arxiv_2203_03004/) — Root export module re-exporting all nine leaf modules.
- [`SystemModel.lean`](Papers/arxiv_2203_03004/SystemModel.lean) — Section II & Section III preamble: continuous and discrete IRS phase sets (`continuousPhaseSet`, `discretePhaseSet`), cascaded and effective channels (`cascadedChannel`, `effectiveChannel`), proper complex Gaussian estimation error law (`effectiveErrorLaw`), NOMA achievable rates (`nomaUser1Rate`, `nomaUser2Rate`, `nomaSumRate`) linked to `InformationTheory.NomaChannel`, and feasibility (`IsNomaFeasible`, `exists_isNomaFeasible_nontrivial`).
- [`SumRateTheorem.lean`](Papers/arxiv_2203_03004/SumRateTheorem.lean) — Theorem 1 & Appendix A: Woodbury and Sylvester rank-1 matrix identities (`appendixA_woodbury_identity`, `appendixA_sylvester_det`), rank-1 determinant degeneracy (`appendixA_rank1_det_zero`, `appendixA_twoPiE_rank1_det_zero`), scalar Donsker–Varadhan Médard mutual-information lower bound (`medard_mutualInfoRV_lower_bound`), and achievable user and sum rates (`theorem1_user1_rate`, `theorem1_user2_rate`, `theorem1_sum_rate`, `exists_theorem1_nontrivial_witness`).
- [`PddFormulation.lean`](Papers/arxiv_2203_03004/PddFormulation.lean) — Section III.A (eqs. (13)–(24)): PDD variable-splitting equivalence (`nomaOpt_equiv_pddOpt`), augmented Lagrangian penalty (`penaltyQ`), Theorem 2 WMMSE reformulation (`theorem2_wmmse_nats_eq`, `theorem2_wmmse_bits_eq`), and literal unit/scaling errata (`theorem2_literal_nats_counterexample`, `theorem2_literal_log2_counterexample`).
- [`PddBlockUpdates.lean`](Papers/arxiv_2203_03004/PddBlockUpdates.lean) — Section III.A (eqs. (25)–(32)): closed-form global optimality for beamforming vectors `W` (`wUpdate_isMin`), power allocation coefficients `a` (`a1Update_isMin`, `a2Update_isMin`), and splitting matrix `T` (`tUpdate_isMin`).
- [`PddProjections.lean`](Papers/arxiv_2203_03004/PddProjections.lean) — Section III.A (eqs. (33)–(36) & Footnote 1): auxiliary constraint projections for `Tbar` (`tBarOpt_isMin`), `Wbar` (`ballProj_isMin`, `wBarUpdate_isMin`), and `abar` (`circleProj_isMin`), with counterexamples to the literal `Tbar` and `abar` expressions.
- [`PddAlgorithm.lean`](Papers/arxiv_2203_03004/PddAlgorithm.lean) — Section III.A (eqs. (37)–(43) & Algorithm 1): Hermitian positive-semidefinite quadratic phase reformulation (`pdd_v_quadratic_equiv`, `vCoordUpdate_isMin`), inner/outer PDD-BSUM steps (`pddBsumInnerStep`, `pddOuterStep`), monotone descent (`pddBsum_monotone_descent`), and joint non-vacuity witness (`exists_pddBsum_monotone_descent_nontrivial`).
- [`TrellisAndComplexity.lean`](Papers/arxiv_2203_03004/TrellisAndComplexity.lean) — Section III.B & Section IV: discrete trellis objective equivalence (`quadPhaseObj_eq_trace_add_two_mul_trellisObjective`), dynamic-programming optimality on `T`-banded matrices (`trellisDP_quadPhaseObj_optimal_of_banded`), asymptotic Big-O/Little-o scaling laws (`contPddComplexity_isLittleO_muBenchComplexity_M`, `muBenchComplexity_isLittleO_contPddComplexity_N`, `discPddComplexity_isLittleO_exhPddComplexity_M`), and the large-`N` scaling counterexample (`complexity_largeN_prose_counterexample`).
- [`OmaFdma.lean`](Papers/arxiv_2203_03004/OmaFdma.lean) — Section V.A: FDMA achievable rates and mutual-information lower bounds (`fdmaUserRate_le_half_mutualInfo`, `fdmaSumRate_le_half_mutualInfo`), MRT beamforming optimality (`mrtBeamformer_optimal_rate`), FDMA phase surrogate non-equivalence and weighting errata (`fdma_phase_surrogate_not_equiv_counterexample`, `fdma_phase_literal_counterexample`), and repaired coordinate-wise phase updates (`fdmaPhaseCoordUpdate_isMax`).
- [`OmaPowerAndTdma.lean`](Papers/arxiv_2203_03004/OmaPowerAndTdma.lean) — Sections V.A–V.B: strict concavity of power allocation (`fdmaPowerObj_strictConcaveOn`), repaired Citardauq closed-form power optimum (`fdmaPowerP1Opt_isMax`) and eq. (61) sign erratum (`fdmaPowerP1_literal_counterexample`), TDMA time-slot decoupling (`tdmaPhaseCoordUpdate_channel_isMax`), and TDMA dominance over FDMA (`tdma_dominates_fdma`, `sSup_fdma_le_sSup_tdma`, `tdma_strictly_beats_fdma_witness`).

## Formalization Notes

This section records mathematical discrepancies found in `main.tex` (`arXiv:2203.03004v2`) during Lean 4 formalization, together with the verified Lean counterexamples and repaired formulations inside `namespace Papers.arxiv_2203_03004`.

1. **Appendix A rank-1 determinant degeneracy (`main.tex:1104-1137`, Proof of Theorem 1)**
   - **Source text**: Evaluates differential entropy via `\log_2 \det(2\pi e \mathbf{v}_i)` where `\mathbf{v}_i = \alpha_i^2 \mathbf{w}_i \mathbf{w}_i^H` is a rank-1 transmit covariance matrix, and applies Woodbury/Sylvester determinant identities to `\mathbf{v}_i`.
   - **Formal finding**: For `N ≥ 2` AP antennas, `det(\mathbf{v}_i) = 0` and `det(2\pi e \mathbf{v}_i) = 0` (`Papers.arxiv_2203_03004.appendixA_rank1_det_zero`, `Papers.arxiv_2203_03004.appendixA_twoPiE_rank1_det_zero`), rendering `\log_2 \det(2\pi e \mathbf{v}_i)` singular.
   - **Repair**: Theorem 1 remains true for all `N ≥ 1` and is formalized directly via the scalar Donsker–Varadhan Médard lower bound (`Papers.arxiv_2203_03004.medard_mutualInfoRV_lower_bound`, `Papers.arxiv_2203_03004.theorem1_user1_rate`, `Papers.arxiv_2203_03004.theorem1_user2_rate`, `Papers.arxiv_2203_03004.theorem1_sum_rate`).

2. **Appendix A `Γ_2` matrix-shape typo (`main.tex:1113`, eq. (73))**
   - **Source text**: Writes the User 1 interference term inside the scalar noise-plus-interference variance `Γ_2` as `\hat{\mathbf{h}}^{[2]H} \mathbf{v}_1 \hat{\mathbf{h}}^{[2]}` (an `N × N` matrix).
   - **Repair**: Formalized with the scalar quadratic form `\hat{\mathbf{h}}^{[2]} \mathbf{v}_1 \hat{\mathbf{h}}^{[2]H} = \alpha_1^2 |\hat{\mathbf{h}}^{[2]} \mathbf{w}_1|^2` matching `main.tex:1107` (eq. (72)) and final rates (11) and (79) (`Papers.arxiv_2203_03004.theorem1_user2_rate`).

3. **Appendix A conservative variance step in `Γ_i` (`main.tex:1112` vs `1147-1148`)**
   - **Source text**: Equation (73) gives estimation-error variance `\sum_{k=1}^2 \sigma_h^2 \tr(\mathbf{v}_k) + \sigma_n^2 = \sigma_h^2 (\alpha_1^2 \|\mathbf{w}_1\|^2 + \alpha_2^2 \|\mathbf{w}_2\|^2) + \sigma_n^2`, whereas (10)–(11) and (79) state `\sigma_h^2 (\|\mathbf{w}_1\|^2 + \|\mathbf{w}_2\|^2) + \sigma_n^2`.
   - **Repair**: Because `\alpha_1^2 + \alpha_2^2 = 1` implies `\alpha_1^2, \alpha_2^2 ≤ 1`, `\sigma_h^2 (\alpha_1^2 \|\mathbf{w}_1\|^2 + \alpha_2^2 \|\mathbf{w}_2\|^2) + \sigma_n^2 ≤ \sigma_h^2 (\|\mathbf{w}_1\|^2 + \|\mathbf{w}_2\|^2) + \sigma_n^2`, yielding valid conservative lower bounds in `Papers.arxiv_2203_03004.theorem1_user1_rate` and `Papers.arxiv_2203_03004.theorem1_user2_rate`.

4. **Theorem 2 WMMSE logarithm base and scaling mismatch (`main.tex:436-439`, eq. (16))**
   - **Source text**: Equates the base-2 sum rate in (13) (`bits`) directly to `\max \sum_{i=1}^2 (\log(d_i) - d_i f_i(q_i, S)) + 2`.
   - **Formal finding**: Under natural `log`, the supremum equals `(\ln 2) · PddObj` rather than `PddObj` (`Papers.arxiv_2203_03004.theorem2_literal_nats_counterexample`: `2 * Real.log 2 ≠ 2`). Under base-2 `\log_2`, substituting `d_1 = d_2 = 1 / \ln 2` yields a strictly positive objective on a zero-gain channel (`Papers.arxiv_2203_03004.theorem2_literal_log2_counterexample`).
   - **Repair**: Formalized in both nats (`Papers.arxiv_2203_03004.theorem2_wmmse_nats_eq`) and bits via `1 / \ln 2` scaling (`Papers.arxiv_2203_03004.wmmseSurrogateBits`, `Papers.arxiv_2203_03004.theorem2_wmmse_bits_eq`).

5. **Auxiliary `\bar{T}` constraint projection formula (`main.tex:513-524`, eq. (33))**
   - **Source text**: For `|y_{11}|^2 < |y_{22}|^2`, outputs `diag((y_{11} - y_{22})/2, (y_{11} - y_{22})/2)` or `diag((y_{11} + y_{22})/2, (y_{11} + y_{22})/2)`.
   - **Formal finding**: Repeating `(y_{11} - y_{22})/2` in both diagonal positions fails even on real diagonal matrices (`Y = diag(-1, 2)`, `Papers.arxiv_2203_03004.tBar_literal_real_counterexample`), and both linear candidates fail on complex entries (`Y = diag(1, 2i)`, `Papers.arxiv_2203_03004.tBar_literal_complex_counterexample`).
   - **Repair**: Repaired via phase-preserving radial averaging `tBarOpt`, scaling `y_{11}` and `y_{22}` to equal magnitude `(|y_{11}| + |y_{22}|)/2` (`Papers.arxiv_2203_03004.tBarOpt_feasible`, `Papers.arxiv_2203_03004.tBarOpt_isMin`).

6. **Auxiliary `\bar{a}` unit-circle projection sign (`main.tex:537-538`, eqs. (35)–(36))**
   - **Source text**: Sets `\bar{\alpha}_1 = \sqrt{1 / (1 + (z_2 / z_1)^2)}` and `\bar{\alpha}_2 = (z_2 / z_1) \bar{\alpha}_1` where `z = a + γ λ_a`.
   - **Formal finding**: Since `\bar{\alpha}_1 ≥ 0`, whenever `z_1 < 0` the literal formula returns the antipodal point `-z / \|z\|` with strictly larger distance to `z` (`Papers.arxiv_2203_03004.aBar_literal_neg_counterexample`), and divides by zero when `z_1 = 0`.
   - **Repair**: Repaired by direct Euclidean normalization `circleProj` (`Papers.arxiv_2203_03004.circleProj_norm_sq`, `Papers.arxiv_2203_03004.circleProj_isMin`).

7. **Section IV large-`N` asymptotic complexity comparison (`main.tex:701`, eqs. (46)–(47))**
   - **Source text**: States that continuous PDD complexity rises as `N^3` while the benchmark rises as `N`, yet claims that even for large `N` continuous PDD complexity remains far less than the benchmark.
   - **Formal finding**: The continuous PDD bound `(46)` is `Θ(N^3)` (`contPddComplexity_isTheta_N_cube`) whereas `(47)` is `Θ(N^{3/2})` (`muBenchComplexity_isTheta_N_rpow`), so the benchmark complexity is asymptotically strictly smaller in `N` (`Papers.arxiv_2203_03004.muBenchComplexity_isLittleO_contPddComplexity_N`), demonstrated explicitly at `K = 2, M = 50, μ_c = 0.1, N = 100` in `Papers.arxiv_2203_03004.complexity_largeN_prose_counterexample`. (For fixed small `N = 2` and `M = 50`, the paper's `> 100×` comparison is confirmed in `contPddComplexity_num_ratio_gt_100`.)

8. **Section V.A FDMA phase-update surrogate non-equivalence (`main.tex:787-794`, eqs. (54)–(55))**
   - **Source text**: Replaces `max_v ∑_{k=1}^2 \log_2(1 + P_k \|\hat{\mathbf{h}}^{[k]}\|^2 / (\frac{1}{2} P_k σ_h^2 + \frac{1}{2} σ_n^2))` by `max_v ∑_{k=1}^2 P_k \|\hat{\mathbf{h}}^{[k]}\|^2`.
   - **Formal finding**: Because `v` is shared across both users in FDMA, maximizing the weighted sum of channel norms does not in general maximize the concave log sum-rate (`Papers.arxiv_2203_03004.fdma_phase_surrogate_not_equiv_counterexample` on `M = N = 1`).

9. **Section V.A unweighted FDMA phase update matrix `A` and vector `c` (`main.tex:796-804`, eqs. (56)–(57))**
   - **Source text**: Defines `A = ∑_k \hat{H}_c^{[k]} \hat{H}_c^{[k]H}` and `c = ∑_k \hat{h}_{AU}^{[k]} \hat{H}_c^{[k]H}` without the `P_k` weights from eq. (55).
   - **Formal finding**: Dropping `P_k` produces a strictly suboptimal coordinate update for the stated weighted surrogate (`Papers.arxiv_2203_03004.fdma_phase_literal_counterexample`).
   - **Repair**: Formalized with `P_k`-weighted `fdmaMatA` and `fdmaVecC`, proved exact and coordinate-optimal in `Papers.arxiv_2203_03004.fdma_phase_quadratic_equiv` and `Papers.arxiv_2203_03004.fdmaPhaseCoordUpdate_isMax`.

10. **Section V.A eq. (61) quadratic `A`-coefficient sign (`main.tex:816-836`, eqs. (59)–(61))**
    - **Source text**: For the FDMA power-allocation problem in eq. (59), states the optimal solution `P_1 = (-B + √(B^2 - 4AC))/(2A)` in eq. (60) with quadratic coefficient `A = \frac{1}{4} σ_h^4 (\|\hat{\mathbf{h}}^{[1]}\|^2 + \|\hat{\mathbf{h}}^{[2]}\|^2)` in eq. (61) (and `B`, `C` in eqs. (62)–(63)).
    - **Formal finding**: The exact derivative numerator (`fdmaQuad_deriv_numerator_identity`) has `A = \frac{1}{4} σ_h^4 (\|\hat{\mathbf{h}}^{[2]}\|^2 - \|\hat{\mathbf{h}}^{[1]}\|^2)`. Using the `+` sign yields a strictly suboptimal power split (`Papers.arxiv_2203_03004.fdmaPowerP1_literal_counterexample`), and dividing by `2A` fails when `σ_h^2 = 0` or `\|\hat{\mathbf{h}}^{[1]}\|^2 = \|\hat{\mathbf{h}}^{[2]}\|^2`.
    - **Repair**: Formalized using `fdmaQuadARep` and the Citardauq root `-2C / (B + √(B^2 - 4AC))` in `Papers.arxiv_2203_03004.fdmaPowerP1Opt`, proved globally optimal across all parameter regimes (`0 ≤ P, 0 ≤ g_1, g_2, σ_h^2, 0 < σ_n^2`) in `Papers.arxiv_2203_03004.fdmaPowerP1Opt_isMax`.

### Structural Qualifications

1. **Algorithm 2 trellis DP global optimality (`main.tex:638-671`, eqs. (44)–(45), [`TrellisAndComplexity.lean`](Papers/arxiv_2203_03004/TrellisAndComplexity.lean))**
   - Exact global optimality of `Papers.arxiv_2203_03004.trellisOptimalVec` over all `M_IRS ^ M` discrete phase vectors in `discretePhaseVec M M_IRS` holds when the quadratic matrix `A` has upper bandwidth at most `T` (`Papers.arxiv_2203_03004.IsTBanded A T`, i.e., `A i j = 0` whenever `T < j - i`), proved in `Papers.arxiv_2203_03004.trellisDP_optimal_of_banded` and `Papers.arxiv_2203_03004.trellisDP_quadPhaseObj_optimal_of_banded`, and unconditionally for arbitrary matrices `A` whenever `M - 1 ≤ T` (`Papers.arxiv_2203_03004.trellisDP_optimal_of_sub_one_le`).

2. **Algorithm 1 Step 7 single cyclic sweep (`main.tex:542-565, 623`, [`PddAlgorithm.lean`](Papers/arxiv_2203_03004/PddAlgorithm.lean))**
   - Algorithm 1 Step 7 computes `v` by solving eq. (37) (the phase-shift subproblem, via coordinate updates (40)–(41)) in an iterative loop until convergence. In the Lean formalization, `Papers.arxiv_2203_03004.pddStepV` performs a single full cyclic Gauss–Seidel coordinate sweep over `Fin M` (`(List.finRange M).foldl (fun cur k ↦ vCoordUpdate A c cur k) s.v`), which preserves unit-modulus feasibility `continuousPhaseVec M` and suffices for step-by-step monotone descent of `bsumSurrogate` and monotone ascent of `natsAugLagrangian` in `Papers.arxiv_2203_03004.pddBsum_monotone_descent`.
