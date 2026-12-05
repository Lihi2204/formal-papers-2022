# Formalization of *Deep Generative Models for Downlink Channel Estimation in FDD Massive MIMO Systems* (`arXiv:2203.04935v1`)

This directory formalizes the mathematical definitions, analytical derivations, and convergence results of *Deep Generative Models for Downlink Channel Estimation in FDD Massive MIMO Systems* (`arXiv:2203.04935v1`, DOI `10.1109/TSP.2022.3163671`, `ArXiv_FDD_GAN.tex`) in Lean 4 under `namespace Papers.arxiv_2203_04935`.

All formalized claims, repairs, and refutations are proved strictly using only **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). **Scope note (refuted rank assertion and repaired statements):** Section 5.3's literal rank equality `rank(ℬ) = min(|M_dl|, L)` (`ArXiv_FDD_GAN.tex:856, 1087, 1093`) is false under all standing paper assumptions and is formally refuted below (`## Refuted Key Results`), with the dependent rank-equality inferences omitted and replaced by sharp rank upper bounds and exact `rank(ℬ) = L` phase-identifiability equivalences. In addition, repaired versions (with counterexamples to the literal statements) are proved for the Reg-GAN `+λ₂` sign (`§4.1.2`), Lemma 1's unbounded-gain and non-`C^{1,1}` gaps (`§5.1`, `§6.2.1`, `Appendix B`), the Hessian-norm typo in the Taylor descent expansion (`§5.1`), Appendix A's `lip_sum` constant, and Appendix A's `QM_AM_inequality` denominator notation (see [Formalization Notes](#formalization-notes)). Sections 6.1, 6.2.2–6.3 (excluding `§6.1.2` preprocessing, `§6.2.1` generator architecture, and `§6.3.1` NMSE formula) describe dataset construction, hyperparameter search, and Monte-Carlo simulation experiments (Tables 1–2, Figs. 2–7) and do not contain mathematical theorems.

---

## Source & Attribution

- **Title**: *Deep Generative Models for Downlink Channel Estimation in FDD Massive MIMO Systems*
- **Author(s)**: Javad Mirzaei, Shahram ShahbazPanahi, Raviraj Adve, Navaneetha Gopal
- **Copyright**: Copyright © 2022 Javad Mirzaei, Shahram ShahbazPanahi, Raviraj Adve, Navaneetha Gopal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.04935 (`arXiv:2203.04935v1`); DOI: https://doi.org/10.1109/TSP.2022.3163671; arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Refuted Key Results

- Proposition 5.3 (ArXiv_FDD_GAN.tex:856, arXiv:2203.04935v1) — unnumbered identifiability rank assertion `rank(ℬ) = min(|M_dl|, L)` in Section 5.3 (`\subsection{Identifiability}`, `arXiv:2203.04935v1`, repeated at `ArXiv_FDD_GAN.tex:1087`, `1093`): refuted under all standing paper hypotheses using only standard Lean axioms by `Papers.arxiv_2203_04935.not_downlinkMatrix_rank_eq_min_of_lt`, `Papers.arxiv_2203_04935.not_downlinkMatrix_rank_eq_min_of_gt`, `Papers.arxiv_2203_04935.not_literal_identifiability_rank_claim`, and `Papers.arxiv_2203_04935.not_literal_identifiability_fullRank_of_gt`, paired with the standing-hypothesis non-vacuity witness `Papers.arxiv_2203_04935.exists_nontrivial_downlink_identifiability_witness`. See [Formalization Notes](#formalization-notes) for counterexample parameters (`M = 4, K = 2, L = 2, p = 1, |M_dl| = 1 < L, |K_dl| = 2` giving `rank(ℬ) = 2 ≠ 1`, and `M = 4, K = 2, L = 2, p = 2, |M_dl| = 3 > L, |K_dl| = 1, θ ∈ {π/6, 5π/6}` giving `rank(ℬ) = 1 ≠ 2` with colliding feasible phases) and sharp verified replacements (`Papers.arxiv_2203_04935.downlinkStackedMatrix_rank_le`, `Papers.arxiv_2203_04935.downlinkStackedMatrix_rank_le_subarray_of_card_one`, `Papers.arxiv_2203_04935.downlinkComplexGain_identifiable_iff_rank_eq`, `Papers.arxiv_2203_04935.downlinkPhase_identifiable_of_rank_eq`, `Papers.arxiv_2203_04935.downlinkPhase_eq_of_rank_eq_of_mem_Ico`).

Downstream results omitted (strictly depend on refuted Proposition 5.3): inferring `rank(ℬ) = |M_dl|` from `|M_dl| < L` alone and inferring full column rank `rank(ℬ) = L` (hence phase identifiability) from `|M_dl| > L` and `p |K_dl| ≥ L` alone without additional array/steering/pilot-subcarrier hypotheses.

---

## Module Architecture & Source Correspondence

1. **[`Papers/arxiv_2203_04935.lean`](Papers/arxiv_2203_04935/)**: Root export module importing all six submodules below.
2. **[`AppendixA.lean`](Papers/arxiv_2203_04935/AppendixA.lean)** (*Appendix A, `ArXiv_FDD_GAN.tex:1219–1270`*):
   - `IsLipschitzContinuous` (Def. 1) and equivalence with Mathlib's `LipschitzWith`; composition closure (`lipschitz_comp`, Lemma 2).
   - Counterexamples to the literal `max` bound in Lemma `lip_sum` (`not_lip_sum_max_literal`, `not_lip_sum_max_counterexample`) and repaired sum bounds (`isLipschitzContinuous_sum`, `isLipschitzContinuous_sum_card_mul_max`, Lemma 3).
   - Counterexamples to the literal `n ≠ N` denominator in `QM_AM_inequality` (`not_qm_ge_am_mismatched_denom`, `not_qm_eq_am_mismatched_denom`), repaired inequality and equality characterization (`qm_ge_am`, `qm_eq_am_iff`, Lemma 4), and `sum_abs_le_sqrt_card_mul_norm`.
   - Block `L²` triangle inequality and equality condition (`norm_subvec_le`, `norm_subvec_eq_of_eq`, `norm_subvec_eq_iff`, Lemma 5) and oscillatory phase Lipschitz bounds (`norm_cexp_I_mul_sub_le`, `norm_cexp_I_mul_sin_sub_le`, `norm_cos_mul_cexp_I_mul_sin_sub_le`).
3. **[`SystemModel.lean`](Papers/arxiv_2203_04935/SystemModel.lean)** (*Sections 2–3, `§6.3.1` DL-LS, `ArXiv_FDD_GAN.tex:259–362, 962`*):
   - Canonical carriers `FreqIndepParam L`, `UplinkParam L`, `LatentParam d L`.
   - ULA response `arrayResponse` (Eq. 5), subarray `subArrayResponse`, uplink/downlink channels `uplinkChannel` (Eq. 4), `downlinkChannel` (Eq. 6), received signals, and least-squares objectives `uplinkLSObjective` (Eq. 9) and `downlinkLSObjective` (Eq. 16).
   - Periodicity in phases (`uplinkLSObjective_periodic`, `downlinkLSObjective_periodic`), `phaseModTwoPi` projection, equivalence of `[0, 2π]^L`-constrained and unconstrained problems (`uplink_sInf_unconstrained_eq_constrained`, `downlink_sInf_unconstrained_eq_constrained`), generator-range infimum comparison (`uplink_feasible_inf_le_latent_inf`), `ℬ` and `ℬ̃` matrix factorizations (`downlinkLSObjective_eq_stacked_norm_sq`, `downlinkStackedMatrix_mulVec_eq_tildeB_mulVec`), and non-vacuity witness `exists_nontrivial_feasible_systemModel_witness`.
4. **[`ChannelGradient.lean`](Papers/arxiv_2203_04935/ChannelGradient.lean)** (*Appendix B gradient core, `ArXiv_FDD_GAN.tex:1291–1306`*):
   - Exact Fréchet derivatives and real gradients of `uplinkChannelEntry` (`hasFDerivAt_uplinkChannelEntry`) and `uplinkLSObjective` (`hasGradientAt_uplinkLSObjective`, `gradient_uplinkLSObjective_eq`) for arbitrary finite subcarrier sets `K_up`.
   - Uniform norm bounds (`norm_uplinkChannelEntry_le`, `norm_uplinkLSGrad_le`) on gain-bounded parameters `{∀ l, |α_l| ≤ B_α}`.
5. **[`ChannelGradLipschitz.lean`](Papers/arxiv_2203_04935/ChannelGradLipschitz.lean)** (*Appendix B Lipschitz estimates, `ArXiv_FDD_GAN.tex:1308–1557`*):
   - Explicit coordinatewise Lipschitz bounds for `T_α`, `T_τ`, `T_θ`, and `T_φ` (`norm_antennaGrad_sub_alpha_le`, `_tau_le`, `_theta_le`, `_phi_le`) and joint global Lipschitz continuity `norm_uplinkLSGrad_sub_le_const` / `norm_uplinkLSGrad_sub_le` over `{∀ l, |α_l| ≤ B_α}` for arbitrary finite `K_up`.
6. **[`GenerativeModel.lean`](Papers/arxiv_2203_04935/GenerativeModel.lean)** (*Sections 4, 5.2, 5.3, 6.1.2, 6.3.1, `ArXiv_FDD_GAN.tex:365–815, 852–857, 900–905, 1016–1018`, Fig. 1*):
   - Footnote 2 range feasibility (`generator_range_feasible`).
   - GAN minimax value (`ganValue`, `ganLatentValue`, Eq. 18), optimal Bayes discriminator `optimalDiscriminator`, Jensen–Shannon divergence reduction (`ganValue_optimalDiscriminator_eq`), and minimax equilibrium `ganValue_optimalDiscriminator_eq_neg_two_log_two_iff` / `ganLatentValue_optimalDiscriminator_eq_iff` (`D* = 1/2`, `P_r = P_g`).
   - Reg-GAN losses `(T_G)`, `(T_E)`, `(T_D)` (Eqs. 19–21), `RegGanEpochStep` (Algorithm 1), sign counterexample `not_regGan_plusSign_encourages_real`, and repaired monotonicity (`regGanEncLossRepaired_lt_of_lt`, `regGanGenLossRepaired_lt_of_lt`).
   - Complexity scales (`uplinkComplexityScale`, `downlinkComplexityScale`) and `O(log(1/ε))` geometric-decay iteration bounds (`gd_geometric_decay_iter_bound`, `gd_geometric_decay_natCeil`).
   - Section 5.3 rank refutations, non-vacuity witness, and sharp rank/phase identifiability theorems (see `## Refuted Key Results`).
   - Path-permutation invariance (`uplinkChannel_permute`, `downlinkChannel_permute`, `exists_perm_monotone_tau`), feature preprocessing (`preprocessChannelVec`, `normalizeByGlobalMax_mem_Icc`, Eqs. 22–23), and population/empirical NMSE properties (`channelNMSE`, `channelSampleNMSE`, `channelNMSE_eq_integral_sample`, `channelNMSE_empirical`, `channelNMSE_eq_zero_iff`, `exists_nontrivial_channelNMSE_witness`, Eq. 24).
7. **[`LipschitzConvergence.lean`](Papers/arxiv_2203_04935/LipschitzConvergence.lean)** (*Sections 5.1, 6.2.1, Appendix B, `ArXiv_FDD_GAN.tex:820–851, 909–911, 1271–1290, 1487–1557`*):
   - Latent objective `uplinkLatentObj`, exact chain-rule gradient `uplinkLatentGrad` (`hasGradientAt_uplinkLatentObj`), and repaired Lemma 1 (`hasLipschitzGrad_uplinkLatentObj` yielding `TauCeti.HasLipschitzGrad`).
   - Counterexamples to literal statements: `not_hasLipschitzGrad_uplink_unbounded_alpha`, `not_differentiable_leakyRelu_tanh_net`, `not_hasLipschitzGrad_leakyRelu_tanh_uplink`, `not_hasLipschitzGrad_of_C1_bounded_lip_generator`, and `not_taylor_hessian_eq_literal`.
   - `C^{1,1}` theory for `Real.tanh` `NeuralNetwork.ANNChain` generators (`c11_annChain_realizeLayerwise_tanh`, `c11_annTanhGenerator`) and `[8, 10, 12, 14, 15]` joint non-vacuity witness (`exists_nontrivial_smooth_ann_uplink_witness` with `M = 4, K = 16, L = 5`).
   - Repaired gradient-descent inequalities (`descent_step_le`, `descent_step_repaired_half`, Eqs. 11–13) and convergence (`antitone_uplinkLatent_gdSeq`, `tendsto_uplinkLatent_gdSeq`, `summable_norm_uplinkLatentGrad_sq_gdSeq`, `tendsto_norm_uplinkLatentGrad_gdSeq_zero`).

## Formalization Notes

### Mathematical Formalization Notes & Errata (`arXiv:2203.04935v1`)

This document records statement discrepancies, missing regularity hypotheses, and refuted literal claims encountered while formalizing *Deep Generative Models for Downlink Channel Estimation in FDD Massive MIMO Systems* (`arXiv:2203.04935v1`, `ArXiv_FDD_GAN.tex`), together with the exact Lean 4 counterexamples, standing-hypothesis non-vacuity witnesses, and repaired results in `namespace Papers.arxiv_2203_04935`. All counterexamples and repairs are proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Downlink Pilot-Matrix Rank Formula in Section 5.3 (`ArXiv_FDD_GAN.tex:856, 1087, 1093`) — Refuted Claim

- **Source reference**: Section 5.3 (, `ArXiv_FDD_GAN.tex:856`), repeated in Section 6.3 (`ArXiv_FDD_GAN.tex:1087, 1093`) of `arXiv:2203.04935v1`.
- **Literal statement**: The paper asserts that the `p |K_dl| × L` stacked downlink matrix `ℬ` in `\eqref{DL_received signal_non_linear}` "is of rank `min(|M_dl|, L)`", concluding that if `|M_dl| < L` then `rank(ℬ) = |M_dl|` (causing non-identifiability of `φ^dl`), while if `|M_dl| > L` then `ℬ` becomes full column rank (`rank(ℬ) = L`) provided `p |K_dl| ≥ L`.
- **Counterexamples under all standing assumptions**: Neither branch holds as stated even under all standing physical and pilot assumptions (`L, M, K, p > 0`, `α_l > 0`, `τ_l > 0`, distinct `θ_l ∈ (0, 2π)`, `d̄, B, λ_dl > 0`, and orthonormal downlink pilot rows `S_dl k * (S_dl k)ᴴ = I_p`):
  1. **`|M_dl| < L` regime**: When `|K_dl| > 1`, stacking across subcarriers can yield rank up to `min(p |K_dl|, L) > |M_dl|`. With `M = 4`, `K = 2`, `L = 2`, `p = 1`, `M_dl = {0}` (`|M_dl| = 1 < 2`), and `K_dl = {0, 1}`, the matrix `ℬ` has rank `2 ≠ 1 = min(|M_dl|, L)`.
     - Disproof: `Papers.arxiv_2203_04935.not_downlinkMatrix_rank_eq_min_of_lt` (`GenerativeModel.lean`).
     - Universal negation: `Papers.arxiv_2203_04935.not_literal_identifiability_rank_claim` (`GenerativeModel.lean`).
  2. **`|M_dl| > L` and `p |K_dl| ≥ L` regime**: Because `sin(π/6) = sin(5π/6)` for distinct azimuth angles `θ₁ = π/6, θ₂ = 5π/6 ∈ (0, 2π)`, two propagation paths share the same ULA/subarray steering vector `b(θ₁, λ_dl) = b(θ₂, λ_dl)`. Whenever `B (τ₂ - τ₁) / K` is an integer on the active subcarriers (e.g., `K_dl = {0}`, `M = 4`, `M_dl = {0, 1, 2}` of size `3 > 2 = L`, `p = 2`, `p |K_dl| = 2 ≥ L`, and `S_dl` selecting two antennas), `ℬ` has two identical columns, so `rank(ℬ) = 1 ≠ 2 = L`, and distinct feasible phase vectors `φ₁ = (0, π)`, `φ₂ = (π, 0)` in `[0, 2π]²` satisfy `ℬ g(φ₁) = ℬ g(φ₂)`. (Additionally, rank depends on the choice of orthonormal pilot matrix `S_dl`, e.g., when pilot rows are orthogonal to a steering vector or only `|K_dl| = 1` subcarrier is used.)
     - Disproof: `Papers.arxiv_2203_04935.not_downlinkMatrix_rank_eq_min_of_gt` (`GenerativeModel.lean`).
     - Universal negation: `Papers.arxiv_2203_04935.not_literal_identifiability_fullRank_of_gt` (`GenerativeModel.lean`).
- **Standing-hypothesis non-vacuity witness**: `Papers.arxiv_2203_04935.exists_nontrivial_downlink_identifiability_witness` constructs explicit non-degenerate parameters satisfying every standing hypothesis simultaneously with `rank(ℬ) = 2`.
- **Sharp verified results and omitted dependents**: Because no simple typographic correction makes `rank(ℬ) = min(|M_dl|, L)` true without extra geometric and pilot-design hypotheses not stated in the paper, the bare rank-equality inference for `|M_dl| < L` and the full-column-rank inference from `|M_dl| > L` and `p |K_dl| ≥ L` are omitted. In their place, the formalization proves the sharp universal bounds and exact rank-`L` identifiability equivalences:
  - `Papers.arxiv_2203_04935.downlinkStackedMatrix_rank_le` (`rank(ℬ) ≤ min(p |K_dl|, L)`),
  - `Papers.arxiv_2203_04935.downlinkStackedMatrix_rank_le_subarray_of_card_one` (`|K_dl| = 1 → rank(ℬ) ≤ |M_dl|`),
  - `Papers.arxiv_2203_04935.downlinkComplexGain_identifiable_iff_rank_eq` and `downlinkTildeMatrix_identifiable_iff_rank_eq` (injectivity iff `rank = L`),
  - `Papers.arxiv_2203_04935.downlinkStackedMatrix_rank_eq_tildeB_rank` (rank coincidence with `DL-LS` matrix `ℬ̃` when `α_l ≠ 0`),
  - `Papers.arxiv_2203_04935.downlinkPhase_identifiable_of_rank_eq` and `downlinkPhase_eq_of_rank_eq_of_mem_Ico` (`rank(ℬ) = L` yields unique `g(φ)` and unique `φ` on `[0, 2π)^L`).

---

### 2. Reg-GAN Encoder/Generator Regularizer Sign in Section 4.1.2 (`ArXiv_FDD_GAN.tex:771–772, 800–809`) — Repaired Statement

- **Source reference**: Section 4.1.2, equations `(T_G)` and `(T_E)` (`ArXiv_FDD_GAN.tex:771–772`), and Algorithm 1 (, `ArXiv_FDD_GAN.tex:800–809`) of `arXiv:2203.04935v1`.
- **Discrepancy**: Line 767 states that the second regularizer `E_x[log D(G(E(x)))]` is included to encourage `G(E(x))` to be assigned high probability by `D` while minimizing `T_G` and `T_E` (`ArXiv_FDD_GAN.tex:779`). However, `(T_G)`, `(T_E)`, and Algorithm 1 write `+ λ₂ log D(G(E(x)))` (`λ₂ > 0`). Since `log` is strictly increasing on `(0, 1)`, minimizing `+ λ₂ log D(G(E(x)))` lowers `D(G(E(x)))` rather than raising it.
- **Counterexample**: `Papers.arxiv_2203_04935.not_regGan_plusSign_encourages_real` exhibits probability measures and functions with identical reconstruction error where `D(G₁(E₁(0))) = 1/4 < 3/4 = D(G₂(E₂(0)))` yet both `regGanEncLoss` and `regGanGenLoss` are strictly smaller for `(G₁, E₁)` for every `λ₂ > 0`.
- **Repair**: Defining `regGanEncLossRepaired` and `regGanGenLossRepaired` with `- λ₂ log D(G(E(x)))`, `Papers.arxiv_2203_04935.regGanEncLossRepaired_lt_of_lt` and `Papers.arxiv_2203_04935.regGanGenLossRepaired_lt_of_lt` prove strict decrease as `D(G(E(x)))` increases for `λ₂ > 0`.

---

### 3. Hypotheses of Lemma 1 and Appendix B (`ArXiv_FDD_GAN.tex:822–825, 909–911, 1271–1557`) — Repaired Statement

- **Source reference**: Section 5.1 Lemma 1 (, `ArXiv_FDD_GAN.tex:822–825`), Section 6.2.1 (`ArXiv_FDD_GAN.tex:909–911`), and Appendix B (, `ArXiv_FDD_GAN.tex:1271–1557`) of `arXiv:2203.04935v1`.
- **Discrepancy**: Lemma 1 states unconditionally that the gradient of `J_up(G(z), φ)` is Lipschitz-continuous, while Appendix B derives the bound only for `|K_up| = 1`, relies implicitly on bounded path gains `|α_l| ≤ B_α` (line 1343), assumes Lipschitz continuity of `G` without assuming differentiability or Lipschitz continuity of `Df`, and combines per-antenna bounds via Lemma `lip_sum` (lines 1482, 1543). Moreover, Section 6.2.1 specifies Leaky ReLU hidden activations (`slope = 0.2`), which are nondifferentiable at `0`.
- **Counterexamples**:
  - `Papers.arxiv_2203_04935.not_hasLipschitzGrad_uplink_unbounded_alpha`: without a path-gain bound `|α_l| ≤ B_α`, `∇ J_up` is not globally Lipschitz-continuous even for `M = K = L = 1`.
  - `Papers.arxiv_2203_04935.not_differentiable_leakyRelu_tanh_net` and `Papers.arxiv_2203_04935.not_hasLipschitzGrad_leakyRelu_tanh_uplink`: an `[8, 10, 12, 14, 15]` `NeuralNetwork.ANNChain` with Leaky ReLU (`0.2`) hidden activations and `tanh` output is nondifferentiable at `0` and cannot give a Lipschitz gradient for `J_up(G(z), φ)`.
  - `Papers.arxiv_2203_04935.not_hasLipschitzGrad_of_C1_bounded_lip_generator`: even for a globally `C¹`, gain-bounded (`|α| ≤ 1`), globally `5/2`-Lipschitz generator `G`, `∇_z J_up(G(z), φ)` need not be globally Lipschitz when `Df` fails Lipschitz continuity.
- **Repair & witness**: Adding the explicit gain bound `|α_l| ≤ B_α` and `C^{1,1}` hypotheses on `G` (`Differentiable ℝ G`, `‖Df(z)‖ ≤ λ_g`, `‖Df(z₁) - Df(z₂)‖ ≤ L_g' ‖z₁ - z₂‖`), `Papers.arxiv_2203_04935.norm_antennaGrad_sub_le` / `norm_uplinkLSGrad_sub_le_const` / `norm_uplinkLSGrad_sub_le` (`ChannelGradLipschitz.lean`) and `Papers.arxiv_2203_04935.hasLipschitzGrad_uplinkLatentObj` (`LipschitzConvergence.lean`) prove `TauCeti.HasLipschitzGrad` for arbitrary finite `K_up` by summing over subcarriers and antennas instead of taking a max. Replacing hidden Leaky ReLU with `tanh` yields `C^{1,1}` smoothness (`c11_annChain_realizeLayerwise_tanh`, `c11_annTanhGenerator`), realized jointly with `M = 4, K = 16, L = 5, d = 8, n = 15` in `exists_nontrivial_smooth_ann_uplink_witness`.
- **Minor Appendix B notation notes**: Equation `\eqref{f_m_def}` (`ArXiv_FDD_GAN.tex:1293`) omits complex conjugation and `Re(·)` in `f_m(x)`, which `Papers.arxiv_2203_04935.antennaGrad` (`ChannelGradient.lean`) repairs (`2 * Re(star(s_k h_m - y_m) * s_k * ∂h_m)`, certified by `hasGradientAt_antennaResidualCost`). Appendix B also contains typographical index slips at `ArXiv_FDD_GAN.tex:1470` (`τ₂` inside `T_θ`), `1523–1524` (`|ᾰ_l^(2)|` for `|α̌_l^(2)|`), and `1539` (`θ_L` inside `T_φ`), none of which affect the repaired Lean proofs in `ChannelGradLipschitz.lean`.

---

### 4. Hessian-Norm Typo in Section 5.1 (`ArXiv_FDD_GAN.tex:836–845`) — Repaired Statement

- **Source reference**: Section 5.1, `\eqref{Taylor expansion}` (`ArXiv_FDD_GAN.tex:836–845`) of `arXiv:2203.04935v1`.
- **Discrepancy**: Lines 842 and 844 write `- (1/C_ℓ) ‖∇ℓ(z̃^(i))‖² + (1/(2 C_ℓ)) ‖∇²ℓ(z̃^(i))‖² = ℓ(z̃^(i)) - (1/(2 C_ℓ)) ‖∇²ℓ(z̃^(i))‖²`, replacing `∇ℓ(z̃^(i))` with `∇²ℓ(z̃^(i))` in the last term of line 842 and in line 844 (and treating `∇ℓ` as a row vector in line 838 versus `∇ℓ^T ∇ℓ` in line 840).
- **Counterexample**: `Papers.arxiv_2203_04935.not_taylor_hessian_eq_literal` shows both lines 842 and 844 fail on `ℓ(z) = z²/2`, `C_ℓ = 1`, `z = 2` (`ℓ(0) = 0`, whereas `2 - 2 + 1/2 = 1/2` and `2 - 1/2 = 3/2`).
- **Repair**: `Papers.arxiv_2203_04935.descent_step_le` and `Papers.arxiv_2203_04935.descent_step_repaired_half` formalize the corrected quadratic descent inequality `ℓ(z̃ - η ∇ℓ(z̃)) ≤ ℓ(z̃) - η (1 - C_ℓ η / 2) ‖∇ℓ(z̃)‖²` (giving `-(1/(2 C_ℓ)) ‖∇ℓ(z̃)‖²` at `η = 1/C_ℓ`), yielding `antitone_uplinkLatent_gdSeq`, `tendsto_uplinkLatent_gdSeq`, `summable_norm_uplinkLatentGrad_sq_gdSeq`, and `tendsto_norm_uplinkLatentGrad_gdSeq_zero`.

---

### 5. Missing Factor `N` in Appendix A Lemma `lip_sum` (`ArXiv_FDD_GAN.tex:1238–1245`) — Repaired Statement

- **Source reference**: Appendix A, Lemma `\ref{lip_sum}` (`ArXiv_FDD_GAN.tex:1238–1245`) of `arXiv:2203.04935v1`.
- **Discrepancy**: Lemma `lip_sum` states that if each `f_n` (`1 ≤ n ≤ N`) is `L_n`-Lipschitz, then `∑_{n=1}^N f_n` is `L_f`-Lipschitz with `L_f = max{L₁, ..., L_N}`, dropping the summation factor `N` between line 1244's `∑_{n=1}^N L_n |x^(i) - x^(j)|` and `L_f |x^(i) - x^(j)|`.
- **Counterexamples**: `Papers.arxiv_2203_04935.not_lip_sum_max_literal` and `Papers.arxiv_2203_04935.not_lip_sum_max_counterexample` (`AppendixA.lean`) instantiate `f₁ = f₂ = id` (`L₁ = L₂ = 1`, `max = 1`) where `(f₁ + f₂)(x) = 2x` has Lipschitz constant `2 > 1`.
- **Repair**: `Papers.arxiv_2203_04935.isLipschitzContinuous_sum` (exact constant `∑ i ∈ s, L i`) and `Papers.arxiv_2203_04935.isLipschitzContinuous_sum_card_mul_max` (constant `|s| * max_{i ∈ s} L i`).

---

### 6. Appendix A `QM_AM_inequality` Denominator (`ArXiv_FDD_GAN.tex:1247–1253`) — Repaired Statement

- **Source reference**: Appendix A, Lemma `\ref{QM_AM_inequality}` (`ArXiv_FDD_GAN.tex:1247–1253`) of `arXiv:2203.04935v1`.
- **Discrepancy**: The displayed inequality at line 1250 writes `√((a_1^2 + ... + a_N^2)/n) ≥ (a_1 + ... + a_N)/n` using lowercase `n` on both denominators although the sums have `N` terms `a₁, ..., a_N` (equality still requires `n = N` in the quadratic-arithmetic mean inequality).
- **Counterexamples**: `Papers.arxiv_2203_04935.not_qm_ge_am_mismatched_denom` refutes the literal inequality with independent `n ≠ N` (`N = 2`, `n = 1`, `a = (1, 1)` gives `(1 + 1)/1 = 2 > √2 = √((1² + 1²)/1)`), and `Papers.arxiv_2203_04935.not_qm_eq_am_mismatched_denom` shows `a₁ = ⋯ = a_N` does not imply equality when `n ≠ N` (`N = 2`, `n = 4`, `a = (1, 1)` gives `√(2/4) ≠ 2/4`).
- **Repair**: `Papers.arxiv_2203_04935.qm_ge_am` and `Papers.arxiv_2203_04935.qm_eq_am_iff` (`AppendixA.lean`) formalize the inequality with uniform positive denominator `(N : ℝ)` under `(hN : 0 < N)` and `(ha : ∀ i, 0 ≤ a i)` (relaxing strict positivity `0 < a_i` to nonnegativity `0 ≤ a_i`) and establish its exact equality characterization `∀ i j : Fin N, a i = a j`.
