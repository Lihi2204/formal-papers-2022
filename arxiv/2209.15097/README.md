# Likelihood Adjusted Semidefinite Programs for Clustering Heterogeneous Data

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Likelihood Adjusted Semidefinite Programs for Clustering Heterogeneous Data* (`arXiv:2209.15097v2`).

## Formalization Notes

All entries below apply to the compiled source `MAIN.tex` of *Likelihood Adjusted Semidefinite Programs for Clustering Heterogeneous Data* (`arXiv:2209.15097v2`, Yubo Zhuang, Xiaohui Chen, Yun Yang).

### 1. Objective Value Equality in Isotropic Equivalence (`prop:asdp_to_sdp`)

- **Source location**: `MAIN.tex`, Section 3.1, Proposition 1 (`prop:asdp_to_sdp`), lines 568–570 (`arXiv:2209.15097v2`).
- **Note**: The proposition states that when `\Sigma_k = \sigma^2 I_p` for all `k \in [K]`, the maximum `M₁` of the $K$-means SDP (`eqn:kmeans_sdp`) and the maximum `M₂` of the isotropic LA-SDP (`eqn:kmeans_asdp`; referenced as `eqn:kmeans_sdp` on line 569) satisfy `M₁ = M₂`. Because `laSimMatrix (σ² • I_p) X` carries the constant diagonal-and-determinant shift `-log(σ^{2p}) - (1/2) σ⁻² (‖X_i‖² + ‖X_j‖²)` relative to `σ⁻² (Xᵀ X)_{ij}`, the two objectives are related by the affine identity
  $$M_2 = \sigma^{-2} M_1 - n p \log(\sigma^2) - \sigma^{-2} \operatorname{tr}(X^\top X),$$
  so `M₁ = M₂` fails in general whenever `X ≠ 0` or `σ ≠ 1`.
- **Lean counterexample**: `Papers.arxiv_2209_15097.errata_prop_asdp_to_sdp_value_counterexample` in `Papers/arxiv-2209.15097/AlternatingMax.lean` constructs `p = 1`, `n = 2`, `K = 2`, `σ = 1`, `X = ![!₂[1], !₂[-1]]`, where `Zhat = 1` is the unique maximizer of the $K$-means SDP with value `M₁ = 2`, while the isotropic LA-SDP maximizer `Zhat_k` achieves value `M₂ = 0 ≠ M₁`.
- **Amended formalization**: `lasdpObjective_isotropic_eq_trace`, `prop_asdp_to_sdp_maximizer`, and `prop_asdp_to_sdp_unique` in `Papers/arxiv-2209.15097/AlternatingMax.lean` prove the exact affine identity `M₂ = σ⁻² M₁ - n p log(σ²) - σ⁻² tr(Xᵀ X)`, recover `M₂ = M₁` under the side condition `σ = 1` and `tr(Xᵀ X) = 0`, and confirm that `∑ k, Zhat_k` maximizes the $K$-means SDP (and equals `Zhat` when `Zhat` is unique).

### 2. Direction of Monotonicity in iLA-SDP (`rem:mono`)

- **Source location**: `MAIN.tex`, Section 3.2, Remark 5 (`rem:mono`), lines 664–667 (`arXiv:2209.15097v2`).
- **Note**: Referring to `thm:lasdp` (lines 660–662, which states that Algorithm 1 monotonically maximizes the log-likelihood objective), the remark states that *"the objective values are non-increasing over the iterations"*, reversing the direction of monotonicity (`"non-increasing"` rather than `"non-decreasing"`).
- **Lean counterexample**: `Papers.arxiv_2209_15097.errata_rem_mono_strict_increase_witness` in `Papers/arxiv-2209.15097/AlternatingMax.lean` exhibits an explicit `IsILASDPTrace` (`p = 1`, `n = 4`, `K = 2`, `X = ![!₂[-10], !₂[-8], !₂[8], !₂[10]]`) with positive-definite covariance iterates and positive cluster weights whose objective strictly increases from iteration `0` to iteration `1`: `ilaspObjective X (Z 0) (Sigma 0) < ilaspObjective X (Z 1) (Sigma 1)`. (`exists_covUpdate_strict_improvement_witness` also exhibits strict increase of a single covariance update step.)
- **Amended formalization**: `ilaspObjective_step_le` and `thm_lasdp_monotone` in `Papers/arxiv-2209.15097/AlternatingMax.lean` establish that `s ↦ ilaspObjective X (Z s) (Sigma s)` is monotonically non-decreasing (`s₁ ≤ s₂ → obj(s₁) ≤ obj(s₂)`).

### 3. Hypotheses and Scaling Factor in Covariance Separation (`lem:sepa2`)

- **Source location**: `MAIN.tex`, Appendix A.5.3, Lemma 8 (`lem:sepa2`), lines 1203–1214 and lines 1312–1331 (`arXiv:2209.15097v2`).
- **Discrepancies**:
  1. *Constant upper bound (`C < 1`)*: Because `min (D_{(k,l)}, D_{(l,k)}) ≤ 1` holds for every pair of positive-definite covariance matrices (`min_klDivEigRatio_le_one`), the hypothesis `min_{k ≠ l} D_{(k,l)} ≥ C (1 + log n / p + p / n)` is uninhabited whenever `C ≥ 1` (`K ≥ 2`, `p ≥ 1`, `n ≥ 2`); distinct constants `C₁ < 1` (separation threshold) and `C₂ > 0` (failure probability coefficient) are required.
  2. *Omitted cluster-size lower bound*: Without a minimum cluster-size bound (such as `n / (2 K) ≤ |G_l^*|` or `8 ≤ |G_l^*|`), a singleton cluster `|G_1^*| = 1` satisfies `min_{k ≠ l} D_{(k,l)} ≥ C (1 + log n / p + p / n)` for any `C` with `C (1 + log n / p + p / n) < 1`, while the within-block similarity difference equals `log |\Sigma_0| - log |\Sigma_1| < 0` deterministically for every sample outcome (`P(...) = 0 < 1 - C K² / n`).
  3. *Missing `n_l` factor in proof sketch (`MAIN.tex` lines 1325–1330)*: Evaluating `T = [A_{l, G_l G_l} 1_{G_l}]_j - [A_{k, G_l G_l} 1_{G_l}]_j` gives `n_l ∑_{i=1}^p (λ_i - log(1 + λ_i))` plus `n_l` times the three Gaussian fluctuation terms, rather than omitting the cluster-size factor `n_l = |G_l^*|`.
- **Lean counterexamples**:
  - `Papers.arxiv_2209_15097.errata_lem_sepa2_vacuous_of_one_le_C` (`Papers/arxiv-2209.15097/ErrataWitnesses.lean`) proves uninhabitedness of the separation condition for every `C ≥ 1`.
  - `Papers.arxiv_2209_15097.errata_lem_sepa2_unbalanced_counterexample` and `errata_lem_sepa2_unbalanced_concrete` (`Papers/arxiv-2209.15097/ErrataWitnesses.lean`) prove deterministic failure (`P(...) = 0`) on genuine heterogeneous GMM samples with a singleton cluster `|G_1^*| = 1`.
- **Amended formalization**: `withinBlockSimDiff_gmmSample_eq` (restoring the exact `n_l` factor), `withinBlockSimDiff_ge_on_goodEvent`, and `lem_sepa2_repaired` in `Papers/arxiv-2209.15097/CovarianceSeparation.lean` (with balance `n / (2 K) ≤ |G_l^*|`, `C_sep = 49 / 50 < 1`, and failure probability `≤ 16 K² / n`), together with the balance-free version `withinBlockSimDiff_ge_of_card_ge_eight` in `Papers/arxiv-2209.15097/DualNoiseConcentration.lean` requiring only `8 ≤ |G_l^*|` and `C_sep = 99 / 100` (and `withinBlockSimDiff_ge_of_card_ge_three_at` requiring only `3 ≤ |G_l^*|`).

### 4. Tail Direction, Index Set, Absolute Value, and Hypotheses in Center Separation (`lem:sepa1`)

- **Source location**: `MAIN.tex`, Appendix A.5.3, Lemma 9 (`lem:sepa1`), lines 1216–1241 (`arXiv:2209.15097v2`).
- **Discrepancies**:
  1. *Probability direction (line 1234)*: The display states `P(...) ≤ C K^3 / n^δ` for the favorable separation event instead of `≥ 1 - C K^3 / n^δ` (or `≤ C K^3 / n^δ` for the complement failure event).
  2. *Index domain `(k, l, l') ≠ (k, k, k)` (line 1233)*: Allowing diagonal pairs `l' = l` with `k ≠ l` makes the sample-mean Mahalanobis difference vanish identically, so the left-hand side is `-(2 / n_l) |[A_{l, G_l G_l} 1_{G_l}]_j - [A_{k, G_l G_l} 1_{G_l}]_j| ≤ 0` while the right-hand side `(2 / n_l) p - r_{k,l,l}` is strictly positive for large `p`, causing deterministic failure (`P(...) = 0`). The intended quantification is over `l ≠ l'` (`l' ≠ l`, off-diagonal blocks).
  3. *Absolute value on the within-block difference (line 1231)*: Subtracting `(2 / n_l) |[A_{l, G_{l'} G_l} 1_{G_l}]_j - [A_{k, G_{l'} G_l} 1_{G_l}]_j|` degrades the leading signal term when `M > 2` (from `‖\Sigma_k^{-1/2}(\mu_l - \mu_{l'})‖² ≥ M⁻¹ ‖\Sigma_l^{-1/2}(\mu_l - \mu_{l'})‖²` to `(2 - M) ‖\Sigma_l^{-1/2}(\mu_l - \mu_{l'})‖²`, becoming negative), and as `M → 1⁺` with `M = 1 + t⁻⁴`, `p = m₀ = t¹²` it converts the nonnegative KL contribution `2 p (log M - (1 - M⁻¹)) ≥ t⁴ / 2` into a penalty of size `-t⁴ / 2` that overwhelms `d² ≤ t⁴ / 1000` even when `δ = 1`, `4 (1 + δ)² / δ² ≤ m`, and `(k, l, l')` are mutually distinct. Using the signed difference without absolute value yields exact algebraic cancellation of the `Σ_l^{-1}` quadratic term into `+‖Σ_k^{-1/2}(μ_l - μ_{l'})‖²`.
  4. *Omitted covariance-separation lower bound and cluster nonemptiness*: Even for the signed target, bounding cross and Wishart fluctuations requires nonemptiness of every cluster `G_m^*` and a covariance-separation lower bound bounding `M` away from `1` (such as `min_{k ≠ l} D_{(k,l)} ≥ 49 / 50`, which forces `M ≥ 4` via `four_le_covRatioOpNorm_of_klDivEigRatio_ge`). As `M → 1⁺` (`M = 1 + n⁻¹`), Condition (2) of `lem:sepa1` vanishes relative to `log n`, so `Δ²` is constrained only by Condition (1) (`O((1 + δ) log n)`), allowing negative linear cross-term fluctuations `-2 d (Z̄₀ - √M Z_j)` on small clusters (`|G₀^*| = 3`) to violate the target inequality with probability exceeding `10 K² n^{-δ}`.
- **Lean counterexamples**:
  - `Papers.arxiv_2209_15097.errata_lem_sepa1_diag_l_eq_l'_counterexample` (`Papers/arxiv-2209.15097/ErrataWitnesses.lean`) constructs an explicit 2-cluster GMM satisfying all `lem:sepa1` hypotheses where quantifying over `(k, l, l') ≠ (k, k, k)` fails deterministically everywhere on `Ω`.
  - `Papers.arxiv_2209_15097.errata_lem_sepa1_abs_value_M_gt_two_counterexample` (`Papers/arxiv-2209.15097/ErrataWitnesses.lean`) constructs a 3-cluster GMM (`M = 10^6 > 2`, `min_{k ≠ l} D_{(k,l)} ≥ 99 / 100`) satisfying both `lem:sepa1` separation displays where the absolute-value inequality for mutually distinct `(k, l, l')` holds with probability at most `1 / 20`.
  - `Papers.arxiv_2209_15097.errata_lem_sepa1_small_M_abs_value_counterexample` (`Papers/arxiv-2209.15097/ErrataSmallMCounterexample.lean`) constructs a 3-cluster GMM with arbitrarily small heterogeneity `1 < M = 1 + t⁻⁴ < 1 + ε` (`p = m₀ = t¹²`, `δ = 1`, `4 (1 + δ)² / δ² ≤ m`) satisfying both `lem:sepa1` separation displays where the absolute-value inequality for mutually distinct `(k, l, l')` holds with probability at most `1 / 100 < 1 - C K³ n^{-δ}`.
  - `Papers.arxiv_2209_15097.errata_lem_sepa1_no_hsep_signed_counterexample` (`Papers/arxiv-2209.15097/ErrataSignedCounterexample.lean`) constructs a 2-cluster 1D GMM (`p = 1`, `|G₀^*| = 3`, `δ = 500`, `β = 1 / 2`, `η = 999 / 1000`, `1 < M = 1 + n⁻¹ < 1 + ε`, `4 (1 + δ)² / δ² ≤ m`) satisfying both `lem:sepa1` separation displays on which even the repaired signed target without a covariance-separation bound `hsep` holds with probability strictly less than `1 - 10 K² n^{-δ}` and `1 - C K³ n^{-δ}`.
- **Amended formalization**: `blockTargetVec_gmmSample_eq` (`Papers/arxiv-2209.15097/SeparationParams.lean`) establishes the exact signed off-diagonal cancellation identity, and `lem_sepa1_repaired`, `blockTargetVec_offDiag_ge_of_mem_centerSepGoodEvent`, and `blockTargetVec_pos_and_sum_ge_on_goodEvent` (`Papers/arxiv-2209.15097/CenterSeparation.lean`) formalize the repaired high-probability center separation bound (`≥ 1 - 10 K² n^{-δ}`) for every `0 < δ` under cluster nonemptiness and `49 / 50 ≤ klDivEigRatio`.

### 5. Unbounded-`δ` Exponent Regime in Exact Recovery (`thm:main_thm`)

- **Source location**: `MAIN.tex`, Section 3.1, Theorem 2 (`thm:main_thm`), lines 574–592, and Appendix A.5.3, lines 1127–1157 (`arXiv:2209.15097v2`).
- **Note**: The theorem allows arbitrary `δ > 0`, `β ∈ (0, 1)`, and `η ∈ (0, 1)` subject only to `(H1)–(H5)` without a joint upper bound relating `(1 + δ) log n` to `p` and `n` (such as `(1 + δ) log n ≤ min(p / 2000, √n / 7)`). Because `(H1)` and `(H3)–(H5)` do not prevent holding `(p, n, M)` fixed once `m ≥ 16` and `δ ≥ 1` while `(H2)` grows as `β² / (1 - β)² = (k - 1)² → +∞` with `β = 1 - k⁻¹` and centroid separation `Δ² = O(k⁴ log n)` satisfies `(H4)` for any prescribed constants `C₁, …, C₇ > 0` (`C₃ < 1`), letting `δ = (k - 1)² C₂ √M / 2 → +∞` drives `1 - C₇ K³ n^{-δ}` closer to `1` than the fixed-dimension probability `P(E_rect) ≳ c_coord^{np} k^{-8np}` of a Gaussian box event on which a feasible rank-2 perturbation `mainPerturbZ` strictly outperforms `Z^*` and every feasible family summing to `Z^*`. Consequently, literal `thm:main_thm` fails for large `δ` whenever `C₁, …, C₇ > 0` and `C₃ < 1`.
- **Lean counterexample**: `Papers.arxiv_2209_15097.errata_thm_main_thm_unbounded_delta_counterexample` (`Papers/arxiv-2209.15097/ErrataMainCounterexample.lean`, using `ErrataMainPerturbation.lean`, `ErrataMainBox.lean`, and `ErrataMainEvent.lean`) proves that for every `C₁, …, C₇ > 0` with `C₃ < 1`, there exist a heterogeneous 2-cluster GMM and parameters `(δ, β, η)` satisfying every literal hypothesis `(H1)–(H5)` of `thm:main_thm`, yet both the unique-maximizer exact recovery event (`Zhat = Z^*`) and the weaker partition-sum maximizer event (`∑ k, Zhat_k = Z^*`) have probability strictly less than `1 - C₇ K³ n^{-δ}`.
- **Amended formalization**: `thm_main_thm`, `thm_main_thm_explicit`, `thm_main_thm_explicit_cubic`, and `thm_main_thm_bm` (`Papers/arxiv-2209.15097/ExactRecovery.lean`) prove exact recovery for every `0 < δ` under `(1 + δ) log n ≤ min(p / 2000, √n / 7)` (inhabited at `δ = 2 > 1` on non-isotropic heterogeneous covariances by `exists_thm_main_thm_regime_witness`), while `thm_main_thm_of_delta_le_four` and `thm_main_thm_bm_of_delta_le_four` prove that on the bounded regime `0 < δ ≤ 4` strengthening `C₃` in `(H5)` from `99 / 100` to `19999 / 20000 < 1` forces `(1 + δ) log n ≤ min(p / 2000, √n / 7)` automatically with no extra hypothesis beyond `(H1)–(H5)`.

### 6. Dimension Exponent in GMM Log-Likelihood (`MAIN.tex`, Section 2)

- **Source location**: `MAIN.tex`, Section 2, inline log-likelihood display (`\ell((G_k, \mu_k, \Sigma_k)_{k=1}^K \mid \mathbf{X})`), lines 472–473 (`arXiv:2209.15097v2`).
- **Note**: The source display writes `-\sum_{k=1}^K \frac{|G_k|}{2} \log(2\pi |\Sigma_k|)` rather than `-\sum_{k=1}^K \frac{|G_k|}{2} \log((2\pi)^p |\Sigma_k|)` (omitting the dimension exponent `p` on `2\pi` when `p ≠ 1`). Because `2\pi` is independent of `(G, \mu, \Sigma)`, this shifts `\ell` by an additive constant (`\frac{n(p - 1)}{2} \log(2\pi)`) independent of model parameters and leaves centroid profiling (`profileLogLik`) and all optimization and recovery results unaffected.
- **Lean formalization**: `gmmLogLik` in `Papers/arxiv-2209.15097/Model.lean` faithfully transcribes the literal formula in `MAIN.tex` lines 472–473, and `two_mul_gmmLogLik_add_eq_profileLogLik_sub`, `gmmLogLik_le_profileLogLik`, and `gmmLogLik_eq_profileLogLik_iff` establish the exact profiling identity with offset `(n : ℝ) * Real.log (2 * Real.pi)`.

## Source & Attribution

- **Title**: *Likelihood Adjusted Semidefinite Programs for Clustering Heterogeneous Data*
- **Author(s)**: Yubo Zhuang, Xiaohui Chen, Yun Yang
- **Copyright**: Copyright © 2022 Yubo Zhuang, Xiaohui Chen, Yun Yang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.15097 (`arXiv:2209.15097v2`); arXiv stat.ML (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Target namespace**: `Papers.arxiv_2209_15097`, exported via `Papers/arxiv-2209.15097.lean`.
- **Formalized scope**:
  - Sections 2, 3, and 4 (`sec:likelihood_model`, `subsec:LA-SDP_oracle`, `subsec:LA-SDP_feasible`, `subsec:connections`, `sec:real_data`) together with the full Appendix A.5.3 exact-recovery proof (`appendix:proof`).
  - The main exact-recovery theorem (`thm:main_thm`, `thm_main_thm`, `thm_main_thm_explicit`, `thm_main_thm_explicit_cubic`) and its Burer–Monteiro corollary (`thm_main_thm_bm`) are formalized for every `0 < δ` under the repaired sample-size cap `(1 + δ) log n ≤ min (p / 2000) (√n / 7)` with explicit verified universal constants `C₁ = 500`, `C₂ = 1 / 20`, `C₃ = 99 / 100`, `C₄ = 10`, `C₅ = 100`, `C₆ = 100`, `C₇ = 28` (and tighter quadratic tail `16 K² n^{-δ}`). Condition `(H2)` (`C₂`) is unused in this proof and omitted from the explicit versions (`thm_main_thm_explicit`, `thm_main_thm_explicit_cubic`, `thm_main_thm_bm`). On the bounded regime `0 < δ ≤ 4` (including `δ = 2 > 1`), `thm_main_thm_of_delta_le_four` and `thm_main_thm_bm_of_delta_le_four` derive the exponent cap automatically from `(H5)` with `C₃ = 19999 / 20000 < 1` and no extra hypotheses beyond `(H1)–(H5)`.
  - Five mathematical statements in `arXiv:2209.15097v2` (`prop:asdp_to_sdp`, `rem:mono`, `lem:sepa2`, `lem:sepa1`, and `thm:main_thm`) require repairs relative to their literal source text; compiling counterexamples on genuine carriers and sharp amended theorems are documented in `## Formalization Notes`.
- **Out of scope**: Empirical simulation benchmarks, numerical plots, real-data experiments, heuristic algorithm variants, and narrative discussion in Section 5 (`sec:discuss`) and Appendices A.1–A.4 (`MAIN.tex` lines 880–1056) contain no mathematical proofs and are not formalized.

## Section-to-Module Mapping

| Source Section / Label (`MAIN.tex`) | Module | Key Declarations |
|---|---|---|
| Sec. 2 (`sec:likelihood_model`, `eqn:gmm`, `eqn:profile_loglik`) | `Papers/arxiv-2209.15097/Model.lean` | `IsLabelPartition`, `mahalanobisInner`, `sampleMean`, `gmmLogLik`, `profileLogLik`, `two_mul_gmmLogLik_add_eq_profileLogLik_sub`, `gmmLogLik_le_profileLogLik`, `gmmLogLik_eq_profileLogLik_iff` |
| Sec. 3.1 (`subsec:LA-SDP_oracle`, `eqn:kmeans_sdp`, `eqn:A_k`, `eqn:kmeans_asdp`) | `Papers/arxiv-2209.15097/Model.lean` | `clusterLiftedMatrix`, `liftedPartitionMatrix`, `laSimMatrix`, `IsKMeansSDPFeasible`, `IsLASDPFeasible`, `lasdpObjective`, `lasdpObjective_clusterLiftedMatrix_eq_profileLogLik`, `lasdpObjective_isotropic_eq` |
| Sec. 3.1 (`prop:asdp_to_sdp`, Prop. 1) | `Papers/arxiv-2209.15097/AlternatingMax.lean` | `lasdpObjective_isotropic_eq_trace`, `prop_asdp_to_sdp_maximizer`, `prop_asdp_to_sdp_unique`, `errata_prop_asdp_to_sdp_value_counterexample` |
| Sec. 3.2 (`lem:assign_to_cov`, Lem. 3) | `Papers/arxiv-2209.15097/AlternatingMax.lean` | `covUpdateMatrix`, `posSemidef_covUpdateMatrix`, `lem_assign_to_cov_le`, `lem_assign_to_cov_unique` |
| Sec. 3.2 (`alg:asdp`, `thm:lasdp` Thm. 4, `rem:mono` Rem. 5) | `Papers/arxiv-2209.15097/AlternatingMax.lean` | `ilaspObjective`, `IsILASDPStep`, `IsILASDPTrace`, `thm_lasdp_monotone`, `errata_rem_mono_strict_increase_witness` |
| Sec. 3.2 (`prop:soft_lasdp`, Prop. 6) | `Papers/arxiv-2209.15097/AlternatingMax.lean` | `exists_vecMulVec_self_of_posSemidef_rank_one`, `softClusterWeights`, `softSampleMean`, `prop_soft_lasdp`, `prop_soft_lasdp_of_rank_one` |
| Sec. 3.3 (`subsec:connections`, `eqn:EM_algo`) | `Papers/arxiv-2209.15097/Model.lean` | `emELBO`, `emELBO_le_logLik`, `emELBO_eq_logLik_iff`, `exists_strict_emELBO_witness` |
| Sec. 4 (`sec:real_data`, `eqn:kmeans_asdp_BM`) | `Papers/arxiv-2209.15097/Model.lean`, `Papers/arxiv-2209.15097/ExactRecovery.lean` | `IsBMFeasible`, `bmObjective`, `bmObjective_eq_lasdpObjective`, `bm_exact_recovery_of_lasdp`, `bm_exact_recovery_on_goodEvent`, `thm_main_thm_bm`, `thm_main_thm_bm_of_delta_le_four` |
| App. A.5.3 (Hanson–Wright & Gaussian bilinear concentration) | `Papers/arxiv-2209.15097/GaussianBilinear.lean` | `hasTwoSidedSubGammaMGF_inner_bilin_stdGaussian`, `measureReal_abs_inner_bilin_gt_stdGaussian_le`, `measureReal_abs_sum_inner_sub_trace_gt_le`, `measureReal_opNorm_clusterNoise_gt_le`, `klDivEigRatio`, `min_klDivEigRatio_le_one` |
| App. A.5.3 (KKT dual certificate `(C1)–(C2)`) | `Papers/arxiv-2209.15097/DualCertificate.lean` | `dualSlackMatrix`, `IsDualCertificate`, `lasdpObjective_le_dual`, `dual_certificate_unique_maximizer`, `blockTargetVec`, `blockRankOneB`, `isDualCertificate_of_blockTargetVec_pos`, `dotProduct_dualSlackMatrix_mulVec_eq` |
| App. A.5.3 (`lem:sepa2`, Lem. 8) | `Papers/arxiv-2209.15097/CovarianceSeparation.lean` | `ProbabilityTheory.clusterFiber`, `gmmSample`, `withinBlockSimDiff`, `withinBlockSimDiff_gmmSample_eq`, `covSepGoodEvent`, `covSepGoodEventAt`, `withinBlockSimDiff_ge_on_goodEvent`, `lem_sepa2_repaired` |
| Sec. 3.1 & App. A.5.3 (Separation & SNR parameters) | `Papers/arxiv-2209.15097/SeparationParams.lean` | `centroidSepSq`, `minHarmonicClusterSize`, `minClusterSize`, `covRatioOpNorm`, `chosenDualLambda`, `snrThresholdE1`, `snrThresholdE2`, `four_le_covRatioOpNorm_of_klDivEigRatio_ge`, `klDivEigRatio_le_two_mul_opNorm`, `blockTargetVec_gmmSample_eq` |
| App. A.5.3 (`lem:sepa1`, Lem. 9) | `Papers/arxiv-2209.15097/CenterSeparation.lean` | `centerSepGoodEvent`, `measureReal_centerSepGoodEvent_ge`, `lem_sepa1_repaired`, `blockTargetVec_offDiag_ge_of_mem_centerSepGoodEvent`, `blockTargetVec_pos_and_sum_ge_on_goodEvent` |
| App. A.5.3 (Cluster noise operator-norm, mean norm, & triple cancellation) | `Papers/arxiv-2209.15097/ClusterNoiseConcentration.lean` | `clusterNoiseGoodEvent`, `norm_sq_sum_smul_stdGaussian_le`, `meanNormGoodEvent`, `norm_sq_clusterSampleMean_le`, `sum_v_mul_blockTargetVec_gmmSample_eq`, `sum_v_mul_blockTargetVec_diag_gmmSample_eq` |
| App. A.5.3 (Dual noise concentration & truncated Bernstein bounds) | `Papers/arxiv-2209.15097/DualNoiseConcentration.lean` | `withinBlockSimDiff_ge_of_card_ge_eight`, `withinBlockSimDiff_ge_of_card_ge_three_at`, `quadSqTruncGoodEventAt`, `quadSqGoodEventAt`, `sum_sq_quad_sub_trace_at_le_five_mul` |
| App. A.5.3 (Dual slack PSD on `Γ`) | `Papers/arxiv-2209.15097/DualSlackPSD.lean` | `dualSlackGoodEvent`, `chosenDualLambda_ge_of_snr`, `dotProduct_laSimMatrix_mulVec_le`, `dotProduct_blockRankOneB_diag_le`, `dotProduct_blockRankOneB_offDiag_le`, `dualSlackMatrix_posSemidef_and_pos_on_goodEvent`, `lasdp_exact_recovery_of_mem_dualSlackGoodEvent` |
| Sec. 3.1 (`thm:main_thm`, Thm. 2) | `Papers/arxiv-2209.15097/ExactRecovery.lean` | `thm_main_thm_explicit`, `thm_main_thm_explicit_cubic`, `thm_main_thm_of_delta_le_four`, `thm_main_thm`, `thm_main_thm_bm`, `thm_main_thm_bm_of_delta_le_four`, `exists_thm_main_thm_regime_witness` |
| Witnesses & counterexamples (`lem:sepa2`, diagonal/large-`M` `lem:sepa1`, isotropy) | `Papers/arxiv-2209.15097/ErrataWitnesses.lean` | `exists_main_thm_witness`, `errata_lem_sepa2_vacuous_of_one_le_C`, `errata_lem_sepa2_unbalanced_counterexample`, `errata_lem_sepa1_diag_l_eq_l'_counterexample`, `errata_lem_sepa1_abs_value_M_gt_two_counterexample`, `errata_per_layer_isotropic_nonunique` |
| Small-`M` & unbounded-`δ` counterexamples (`lem:sepa1` as `M → 1⁺`, `thm:main_thm`) | `Papers/arxiv-2209.15097/ErrataCounterexamples.lean`, `Papers/arxiv-2209.15097/ErrataSmallMEvent.lean`, `Papers/arxiv-2209.15097/ErrataSmallMCounterexample.lean`, `Papers/arxiv-2209.15097/ErrataSignedCounterexample.lean`, `Papers/arxiv-2209.15097/ErrataMainPerturbation.lean`, `Papers/arxiv-2209.15097/ErrataMainBox.lean`, `Papers/arxiv-2209.15097/ErrataMainEvent.lean`, `Papers/arxiv-2209.15097/ErrataMainCounterexample.lean` | `errata_lem_sepa1_small_M_abs_value_counterexample`, `errata_lem_sepa1_no_hsep_signed_counterexample`, `mainPerturbZ`, `mainRectSets`, `mainRectEvent_objective_strict`, `errata_thm_main_thm_unbounded_delta_counterexample` |

## Verification

Build and inspect the formalization with:

```bash
lake build
lake exe axioms --module 'Papers.arxiv_2209_15097'
lake exe runLinter --no-build
```
