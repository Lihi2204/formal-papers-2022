# Formalization of `arXiv:2207.10591v1`: FDD Massive MIMO Channel Training Optimal Rate Distortion Bounds and the Efficiency of One-Shot Schemes

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This section records verified mathematical and typographical discrepancies identified in the
compiled LaTeX source (`main-one-col.tex`, exact version
`arXiv:2207.10591v1`) of:

> Mahdi Barzegar Khalilsarai, Yi Song, Tianyu Yang, Giuseppe Caire,
> *"FDD Massive MIMO Channel Training Optimal Rate Distortion Bounds and the Efficiency of one-shot Schemes"*,
> `arXiv:2207.10591v1` (2022).

All line numbers refer strictly to the compiled portion of
`main-one-col.tex` (up to `\end{document}` at line 1015).

---

### 1. Uplink Capacity Formula: `log(M κ snrDL)` vs. `log(1 + M κ snrDL)` (`arXiv:2207.10591v1`, L296 vs. L885)

- **Source statement**: In Section 2 (L296), the uplink per-dimension rate omits `+ 1` inside the
  logarithm and writes `C^ul = log(M snrUL) = log(M κ snrDL)` (in bits/s/Hz, base 2), whereas in
  Appendix B (L885) the proof includes `+ 1` and writes `C^ul = log(1 + M κ snrDL)`. For any
  positive downlink SNR with `M κ snrDL < 1` (e.g. `M = 32, κ = 1/10, snrDL = 1/10`), the unshifted
  formula `log₂(M κ snrDL)` becomes strictly negative.
- **Counterexample & Formalization**:
  `Papers.arxiv_2207_10591.uplinkCapacity_naive_neg_of_lt` and
  `Papers.arxiv_2207_10591.uplinkCapacity_naive_counterexample` (`ComparisonsAndExperiments.lean`)
  prove `Real.logb 2 (M * κ * snrDL) < 0 < uplinkCapacity M κ snrDL` at `0 < M * κ * snrDL < 1`
  and at `(M, κ, snrDL) = (32, 1/10, 1/10)`. `ChannelModel.lean` defines
  `uplinkCapacity M κ snrDL = Real.logb 2 (1 + M * κ * snrDL)` uniformly across the paper
  (`RateDistortion.lean`, `ECSQFeedback.lean`, `Theorem1Scaling.lean`), matching L885; since
  `1 + M κ snrDL = Θ(snrDL)` as `snrDL → ∞`, all asymptotic QSE results (`thm_rate_asymp`,
  `prop_ecsq_alpha`) hold verbatim while keeping `uplinkCapacity ≥ 0` for all `snrDL ≥ 0`.

### 2. Logarithm Base (`ln` vs. `log₂`) and Endpoint `D = D_mmse` in Lemma 1 (`arXiv:2207.10591v1`, L360–367, L878–884)

- **Source statement**: Lemma 1 (Eq. (9), L360–361)
  states `R_h^r(D) = R_{h_hat}(D - D_mmse)` for `D ≥ D_mmse`, whereas at the endpoint `D = D_mmse`
  when `Σ^u ≠ 0` the water-filling threshold vanishes and `R_h^r(D_mmse) = +∞` (`⊤` in `ENNReal`),
  so the finite logarithmic expression holds strictly for `D > D_mmse`. Furthermore, the mutual
  information expressions in Appendix A (`L800–818`) are naturally expressed in nats whereas uplink
  capacity `C^ul` and the distortion-rate expression in Appendix B (L883) write `2^{(f(r) - R)/r}` in bits (`log₂`).
- **Counterexample & Formalization**:
  `Papers.arxiv_2207_10591.lem_remoteInfoRateDistortion_eq_top_at_mmse` and
  `Papers.arxiv_2207_10591.lem_remoteInfoRateDistortion_at_mmse_counterexample` (`RateDistortion.lean`)
  prove that whenever `mmseCovariance SigmaH Xtr ≠ 0` (witnessed concretely at `n = 1, p = 1,
  SigmaH = 1, Xtr = 1`), `InformationTheory.remoteInfoRateDistortion ... (mmseDistortion SigmaH Xtr) = ⊤`.
  `PaperLib.InformationTheory.RateDistortion.Remote` keeps `infoRateDistortion` and
  `remoteInfoRateDistortion` in nats (`ℝ≥0∞`) and `gaussianRateDistortion` / `uplinkBitBudget` in
  bits (`ℝ`); `lem_remoteInfoRateDistortion_eq` (with `mmseDistortion SigmaH Xtr < D`) and
  `lem_remoteInfoDistortionRate_eq` carry the exact `Real.log 2` conversion factor (`R_bits * Real.log 2`),
  matching `remote_op_distortion_lower_bound`, `isAchievableRemoteRD_ecsq_block`, and `Theorem1Scaling.lean`.

### 3. Appendix C Rank Claim and Omitted `μ μᴴ` Term in Analog Feedback Power Normalization (`arXiv:2207.10591v1`, L494–495 vs. L965)

- **Source statement**: In Appendix C (L965), the power-normalization
  coefficient `a_i = M κ snrDL / (c_i snrDL + 1)` writes `c_i = φ_iᴴ X_0^{trᴴ} Σ^h X_0^{tr} φ_i`
  (omitting the `μ μᴴ` term present in L494's `R_{y^{tr}} = X^{trᴴ} (Σ^h + μ μᴴ) X^{tr} + I`) and
  states that `X_0^{trᴴ} Σ^h X_0^{tr}` is full-rank `β_tr` with probability one; in fact, whenever
  `r < β_tr` (such as Section 5's `r = 30, β_tr = 60`), `rank(X_0^{trᴴ} Σ^h X_0^{tr}) ≤ r < β_tr`
  for every `X_0^{tr}`, whereas `R_{y^{tr}}` itself is unconditionally positive definite (rank `β_tr`)
  due to the `+ I` noise term (L494–495).
- **Counterexample & Formalization**:
  `Papers.arxiv_2207_10591.rank_conjTranspose_mul_cov_mul_le` and
  `Papers.arxiv_2207_10591.af_appC_rank_and_autocorr_counterexample`
  (`ComparisonsAndExperiments.lean`) prove `(X₀ᴴ * SigmaH * X₀).rank ≤ r < β_tr` and
  `¬ (X₀ᴴ * SigmaH * X₀).PosDef` whenever `r < β_tr`, while `(afPilotAutocorr μ SigmaH X₀).PosDef`
  holds at `M = 32, N = 32, r = 30, β_tr = 60` and omitting `μ μᴴ` strictly lowers `c_i` when `μ ≠ 0`.
  `AnalogFeedback.lean` defines `afPilotAutocorr` and `afSpreadingCoeff` with the full `SigmaH + μ * μᴴ`
  matrix (`L494`) and verifies `IsValidAFSpreading` without assuming `X₀ᴴ * SigmaH * X₀` has rank `β_tr`.

### 4. Spurious `- μ μᴴ` Term in Appendix B Karhunen–Loève Covariance (`arXiv:2207.10591v1`, L871)

- **Source statement**: In Appendix B (L870–871), the MMSE estimate covariance
  formula writes `Σ^u = Σ^h X^{tr} (X^{trᴴ} Σ^h X^{tr} + I)^{-1} X^{trᴴ} Σ^h - μ μᴴ` (spurious `- μ μᴴ`).
- **Counterexample & Formalization**:
  `Papers.arxiv_2207_10591.not_posSemidef_mmseCovariance_sub_mean_outer` and
  `Papers.arxiv_2207_10591.mmseCovariance_sub_mean_outer_counterexample`
  (`ComparisonsAndExperiments.lean`) prove that whenever `(μᴴ Σ^u μ).re < ‖μ‖^4` (and concretely at
  `M = 32, N = 32, r = 30, β_tr = 60` with `μ ≠ 0`), `mmseCovariance SigmaH Xtr - μ μᴴ` fails to be
  positive semidefinite and therefore cannot be a covariance matrix. `ChannelModel.lean` (`law_mmseEstimate`)
  and `ECSQFeedback.lean` (`law_ecsqKLTransform`) use the exact `mmseCovariance SigmaH Xtr` without `- μ μᴴ`.

### 5. ECSQ Excess-Rate Bound `1.508` vs. `log₂(2πe / 6)` and Notation Slip in Remark 1 (`arXiv:2207.10591v1`, L435–439, L902–904)

- **Source statement**: Section 4.1 (Eq. (14), L435–439) writes
  `R_ECSQ(D) = R_h^r(D) + 1.508 r̃` (citing Ziv [1985] for an excess rate bound of at most `1.508`
  bits per active complex coefficient), and Remark 1 (Appendix B, L902–904) writes `R_h^r(D)` on the
  left-hand side in place of `R_ECSQ(D)` with `1.508 r`. In the standard Ziv / Gaussian-maximum-entropy
  upper-bound derivation over active eigenmodes `λ_i > ξ`,
  `H(Q_Δ(u_i + z) | z) ≤ log₂(λ_i / ξ) + log₂((π e / 6)(1 + ξ / λ_i))`.
  Near the water-filling cutoff `ξ ↑ λ_i`, the upper-bound excess constant
  `log₂((π e / 6)(1 + ξ / λ_i))` approaches `log₂(2 π e / 6) ≈ 1.509234 > 1.508`, so the literal
  Gaussian-entropy upper bound is `≤ 1.508` strictly when `ξ / λ_i ≤ 0.998` (high-SNR / small-distortion
  regime `D_q ≤ 0.998 r_pos λ_min`) and exceeds `1.508` by `≈ 0.00123` bits near `ξ ↑ λ_i`.
- **Counterexample & Formalization**:
  `Papers.arxiv_2207_10591.ecsq_excess_const_gt_1508` (`ECSQFeedback.lean`) proves
  `(1508 / 1000 : ℝ) < Real.logb 2 (2 * Real.pi * Real.exp 1 / 6)`. `ECSQFeedback.lean` therefore proves
  both sharp forms: (1) `ecsqTotalEntropyBits_le` with the globally valid excess constant
  `Real.logb 2 (2 * π * e / 6)` (establishing `prop_ecsq_alpha` for all large `snrDL`), and
  (2) `ecsqTotalEntropyBits_le_smallDist` with the paper's literal `1.508` constant in the
  small-distortion regime `D_q ≤ (998 / 1000) * card {i // 0 < lam_hat i} * lam_hat i`.

## Source & Attribution

- **Title**: *FDD Massive MIMO Channel Training Optimal Rate Distortion Bounds and the Efficiency of one-shot Schemes*
- **Author(s)**: Mahdi Barzegar Khalilsarai, Yi Song, Tianyu Yang, Giuseppe Caire
- **Copyright**: Copyright © 2022 Mahdi Barzegar Khalilsarai, Yi Song, Tianyu Yang, Giuseppe Caire (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.10591 (`arXiv:2207.10591v1`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Completeness**: 100% of the compiled mathematical content of `main-one-col.tex` (`arXiv:2207.10591v1`, Sections 1–5 and Appendices A–C up to `\end{document}` at line 1015) is formalized faithfully in `namespace Papers.arxiv_2207_10591` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers. Note on Section 5: the 3GPP `nrCDLChannel` MATLAB link-level simulator (Section 5, item 2) is an empirical software object; all mathematical models and metrics in Section 5 (synthetic multipath wideband channel covariance using the intended `a(θ_ℓ)` steering vector and arbitrary real AoDs rather than the L598 print typos `[-\pi/2, \pi/d]` / `a(\tau_\ell)`, normalized MSE, multi-user ZF SINR and weighted sum-rate, QSE region comparisons with the closed boundaries `r ≤ β_tr`, `r ≤ β_fb` of Theorems 1–2, and concrete `M = 32, N = 32, r ∈ {5, 30}` non-vacuity instantiations) are formalized in `ComparisonsAndExperiments.lean`.
- **Formalization notes**: Verified mathematical discrepancies in `arXiv:2207.10591v1`—each backed by a public compiling Lean theorem under standard Lean axioms (`log(M κ snrDL)` vs. `log(1 + M κ snrDL)` at L296, the `D = D_mmse` infinity endpoint of Lemma 1 at L361, the Appendix C `L965` rank/`μ μᴴ` discrepancy, the spurious `- μ μᴴ` term in Appendix B `L871`, and the `1.508` vs. `log₂(2πe / 6) ≈ 1.509234` Gaussian-entropy upper-bound constant at the water-filling boundary)—are documented in [Formalization Notes](#formalization-notes).

## Module Layout

| Module | Lines | Description |
|:--- |:---: |:--- |
| `Papers/arxiv_2207_10591.lean` | 63 | Root re-export module |
| `Papers/arxiv_2207_10591/ChannelModel.lean` | 1,415 | Wideband MIMO-OFDM channel, pilot measures, uplink capacity, linear MMSE estimator & covariance, asymptotic/QSE scaling |
| `Papers/arxiv_2207_10591/SpectralAnalysis.lean` | 662 | Woodbury/Gram trace reduction and deterministic MMSE distortion sandwich & scaling laws |
| `Papers/arxiv_2207_10591/PilotObservability.lean` | 1,169 | Almost-sure full-rank pilot subspace observability for wideband isotropic and multi-subcarrier OFDM pilots |
| `Papers/arxiv_2207_10591/AnalogFeedback.lean` | 1,477 | Analog feedback spreading matrices, distortion formula, Theorem 2 (`thm_af_distortion_modified`, `thm_af_distortion_modified_ofdm`), MMSE QSE dichotomy |
| `Papers/arxiv_2207_10591/RateDistortion.lean` | 1,328 | Lemma 1 (`lem_remoteInfoRateDistortion_eq`, `lem_remoteInfoDistortionRate_eq`, `D = D_mmse` counterexample), operational converse (`remote_op_distortion_lower_bound`), eigenvalue bounds, `rdQSE` |
| `Papers/arxiv_2207_10591/ECSQFeedback.lean` | 1,461 | KL transform, Ziv subtractive dithering MSE, ECSQ conditional entropy bounds (`log₂(2πe/6)` and `1.508`), Proposition 1 & Remark 1 (`prop_ecsq_alpha`, `prop_ecsq_alpha_ofdm`) |
| `Papers/arxiv_2207_10591/OperationalAchievability.lean` | 1,287 | Information distortion-rate scaling (`remoteDistortionRate_scaling_of_posDef`, `remoteDistortionRate_scaling_of_lt`), deterministic block-coding operational achievability (`isAchievableRemoteRD_zero_rate`, `isAchievableRemoteRD_ecsq_block`) |
| `Papers/arxiv_2207_10591/Theorem1Scaling.lean` | 667 | Operational `remoteOpDistortionRate` bounds/scaling and Theorem 1 (`thm_rate_asymp`, `thm_rate_asymp_ofdm`, `thm_rate_asymp_ofdm_of_posDef_le`) |
| `Papers/arxiv_2207_10591/CompressedSensing.lean` | 1,484 | 3GPP-inspired quantized OMP bit budget and off-grid CS zero-QSE theorems (`cs_zero_qse_of_sparse_estimators`, `cs_zero_qse_of_bounded_sparse_estimators`, `exists_offGrid_ula_witness`) |
| `Papers/arxiv_2207_10591/ComparisonsAndExperiments.lean` | 678 | Figure 1 QSE phase diagram (R₁, R₂, R₃), Section 5 synthetic multipath covariance & ZF sum-rate metrics, intended-domain non-vacuity witnesses, and Formalization Notes counterexamples |

## Shared `PaperLib` Prerequisites Added

- `PaperLib/InformationTheory/KullbackLeibler/Tensorization.lean` (+ `.tex`): multi-information & subadditivity of mutual information for independent targets.
- `PaperLib/InformationTheory/RateDistortion/Remote.lean` (+ `.tex`): informational and operational (direct & remote) rate-distortion / distortion-rate functions, reverse water-filling, scalar quantizers.
- `PaperLib/InformationTheory/RateDistortion/ConverseExt.lean` (+ `.tex`): operational remote rate-distortion converse via KL tensorization and convexity.
- `PaperLib/InformationTheory/RateDistortion/BasicExt.lean` (+ `.tex`): Ziv subtractive dithering uniform error identity and random-coding achievability via typical sets.
- `PaperLib/InformationTheory/RateDistortion/Gaussian.lean` (+ `.tex`): real Gaussian reverse water-filling and Wolfowitz–Berger remote Gaussian decomposition.
- `PaperLib/InformationTheory/RateDistortion/ComplexGaussian.lean` (+ `.tex`): proper complex Gaussian rate-distortion and distortion-rate functions (`properComplexGaussianMeasure`).
- `PaperLib/InformationTheory/RateDistortion/ScalarQuantizer.lean` (+ `.tex`): conditional discrete Shannon entropy of subtractively dithered complex scalar quantizers (`log₂(2πe/6)` universal excess bound and `1.508` small-distortion bound).

## Paper-to-Lean Fidelity Table

| Source Item (`arXiv:2207.10591v1`) | Location | Lean Declaration(s) (`Papers.arxiv_2207_10591`) | Module | Carriers | Fidelity | Notes |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| Wideband MIMO-OFDM channel & pilot signal model | Sec. 2, Eqs. (1)–(3) | `ChannelIndex`, `ofdmTrainingMatrix`, `ofdmPilotSignal`, `ofdmPilotMeasure`, `isotropicPilotMeasure` | `ChannelModel.lean` | `Matrix (ChannelIndex M N) ... ℂ`, `properComplexGaussianMeasure` | Exact | Models both per-subcarrier OFDM block-diagonal pilots and wideband i.i.d. isotropic pilots |
| Uplink AWGN feedback capacity & bit budget | Sec. 2 (L296), Sec. 3 | `uplinkCapacity`, `uplinkBitBudget`, `tendsto_uplinkCapacity_atTop`, `uplinkCapacity_naive_counterexample` | `ChannelModel.lean`, `RateDistortion.lean`, `ComparisonsAndExperiments.lean` | `ℝ`, `Real.logb 2` | Exact | Uses `log₂(1 + M κ snrDL)` (see Formalization Notes #1) |
| Linear MMSE channel estimator, error covariance & orthogonality | Sec. 3, Eqs. (7)–(8) | `mmseGain`, `mmseEstimate`, `mmseCovariance`, `mmseDistortion`, `mmseDistortion_eq_mse`, `mse_eq_mmseDistortion_add`, `law_mmseEstimate`, `channelPilotJointMeasure_eq_map_mmseEstimate` | `ChannelModel.lean`, `RateDistortion.lean` | `Matrix (Fin n) (Fin n) ℂ`, `properComplexGaussianMeasure` | Exact | Proves Pythagorean MSE decomposition and exact Gaussian conditional independence `h - h_hat ⊥ y` |
| Quality Scaling Exponent (QSE) & asymptotic `Θ(·)` scaling | Sec. 2, Eq. (5) | `HasAsympScaling`, `HasQualityScalingExponent`, `hasQualityScalingExponent_of_hasAsympScaling` | `ChannelModel.lean` | `ℝ → ℝ`, `Filter.atTop` | Exact | Matches `lim_{snrDL → ∞} (-log D / log snrDL)` |
| Woodbury / subspace Gram reduction & a.s. pilot observability | App. B, Sec. 3 | `mmseDistortion_eq_trace_diagonal_mul_inv`, `mmseDistortion_scaling_of_posDef`, `mmseDistortion_scaling_of_lt`, `ae_posDef_isotropicPilotMeasure`, `ae_posDef_ofdmPilotMeasure`, `thm_mmse_qse_dichotomy`, `thm_mmse_qse_dichotomy_ofdm` | `SpectralAnalysis.lean`, `PilotObservability.lean`, `AnalogFeedback.lean` | `Matrix (Fin r) (Fin r) ℂ`, `PosDef` | Exact | Proves `D_mmse = Θ(snrDL⁻¹)` for `r ≤ β_tr` a.s. and `Θ(1)` for `β_tr < r` (isotropic and multi-subcarrier OFDM) |
| **Lemma 1** (Remote Gaussian Rate-Distortion Reduction) | Sec. 3, Lemma 1, Eqs. (9)–(10) (L361) | `lem_remoteInfoRateDistortion_eq`, `lem_remoteInfoRateDistortion_eq_top_at_mmse`, `lem_remoteInfoRateDistortion_at_mmse_counterexample`, `lem_remoteInfoDistortionRate_eq`, `remote_op_distortion_lower_bound`, `remoteInfoDistortionRate_le_remoteOpDistortionRate` | `RateDistortion.lean`, `Theorem1Scaling.lean` | `remoteInfoRateDistortion`, `remoteInfoDistortionRate`, `remoteOpDistortionRate`, `gaussianRateDistortion`, `gaussianDistortionRate` | Exact | Includes explicit `Real.log 2` nats-to-bits factor, `D = D_mmse` counterexample (Formalization Notes #2), and operational converse over all `RateDistortionCode`s |
| **Theorem 1** (Optimal Remote Rate-Distortion QSE) | Sec. 3, Theorem 1, Eq. (11) (L377–382) | `rdQSE`, `isAchievableRemoteRD_ecsq_block`, `remoteDistortionRate_scaling_of_posDef`, `remoteOpDistortionRate_scaling_of_posDef`, `thm_rate_asymp`, `thm_rate_asymp_ofdm`, `thm_rate_asymp_ofdm_of_posDef_le` | `RateDistortion.lean`, `OperationalAchievability.lean`, `Theorem1Scaling.lean` | `remoteInfoDistortionRate`, `remoteOpDistortionRate`, `isotropicPilotMeasure`, `ofdmPilotMeasure` | Exact | Proves both operational (`remoteOpDistortionRate`) and informational (`remoteInfoDistortionRate`) `Θ(snrDL ^ (-rdQSE))` and `HasQualityScalingExponent` a.s. with universal converse |
| Karhunen–Loève transform & Ziv subtractive dithering | Sec. 4.1, Eqs. (12)–(14) | `ecsqKLTransform`, `ecsqKLInverse`, `law_ecsqKLTransform`, `ecsqExpectedQuantError_eq`, `ecsqExpectedChannelMSE_eq`, `ecsqTotalEntropyBits_le`, `ecsqTotalEntropyBits_le_smallDist`, `mmseCovariance_sub_mean_outer_counterexample` | `ECSQFeedback.lean`, `ComparisonsAndExperiments.lean` | `properComplexGaussianMeasure`, `zivDitherMeasure`, `condComplexQuantizedEntropyBits` | Exact | Proves both universal `log₂(2πe/6)` bound and small-distortion `1.508` bound (Formalization Notes #4, #5) |
| **Proposition 1 & Remark 1** (One-Shot ECSQ Achieves Optimal QSE) | Sec. 4.1, Proposition 1; App. B, Remark 1 | `ecsqQSE`, `ecsqQSE_eq_rdQSE`, `ecsq_feasible_at_budget`, `prop_ecsq_alpha`, `prop_ecsq_alpha_ofdm` | `ECSQFeedback.lean` | `ecsqDistortion`, `ecsqTotalEntropyBits`, `isotropicPilotMeasure`, `ofdmPilotMeasure` | Exact | Proves `ecsqQSE = rdQSE`, strict entropy budget feasibility, and exact end-to-end channel MSE at large `snrDL` |
| **Theorem 2** (Analog Feedback Distortion & QSE) | Sec. 4.2, Theorem 2, Eq. (19); App. C | `IsValidAFSpreading`, `afEstimate`, `afDistortion`, `afQSE`, `thm_af_distortion_modified`, `thm_af_distortion_modified_ofdm`, `af_appC_rank_and_autocorr_counterexample` | `AnalogFeedback.lean`, `ComparisonsAndExperiments.lean` | `Matrix (Fin β_tr) (Fin β_fb) ℂ`, `isotropicPilotMeasure`, `ofdmPilotMeasure` | Exact | Proves universal `afQSE = 0` for `min(β_tr, β_fb) < r` across all valid spreading matrices and achievability of `afQSE = 1` for `r ≤ min(β_tr, β_fb)` (Formalization Notes #3) |
| 3GPP-inspired quantized OMP bit budget & off-grid CS zero-QSE | Sec. 4.3, Eqs. (21), (24) (L580–589) | `csDictionary`, `csFeedbackBits`, `csFeedbackDim`, `csApproxResidualSq`, `cs_mse_floor_of_sparse_image`, `cs_zero_qse_of_sparse_estimators`, `cs_zero_qse_of_bounded_sparse_estimators`, `exists_offGrid_ula_witness` | `CompressedSensing.lean` | `Kronecker`, `dftDictionary`, `offGridPathChannel` | Exact | Proves `α_cs = 0` for any `s₀`-sparse on-grid estimator on off-grid channels and exhibits explicit ULA off-grid witness |
| Figure 1 QSE phase diagram, Sec. 5 multipath covariance & metrics, and non-vacuity | Fig. 1, Sec. 5.2 (normalized MSE, ZF sum-rate) | `InQSERegion1`, `InQSERegion2`, `InQSERegion3`, `afQSE_lt_ecsqQSE_on_region2`, `syntheticMultipathCovariance`, `normalizedMSE`, `zfAchievableSumRate`, `section5_witness_r30`, `section5_witness_r5` | `ComparisonsAndExperiments.lean` | `Matrix (ChannelIndex M N) ... ℂ`, `Fin 32` | Exact | Instantiates all main theorems jointly at Section 5 parameters `M = 32, N = 32, r ∈ {5, 30}, κ = 1/10` |
