# Formalization of `arXiv:2211.16162v3`: Scalable Hierarchical Over-the-Air Federated Learning

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 formalization of the mathematical system model, over-the-air estimation and interference analysis, hierarchical federated optimization algorithm (`MultiAirFed`), convergence theorem (Theorem 1), single- and large-cluster corollaries (Corollaries 1 and 2), and Section V design remarks (Remarks 1–7 and 9–12, with `v3` Remark 8 noted below) from `arXiv:2211.16162v3` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

See below for five mathematical discrepancies identified in `arXiv:2211.16162v3` (Theorem 1 step-size display and optimality-gap bound together with Appendix A drift/variance coefficients, omitted Rayleigh survival factor `exp(th)`, omitted server guard zone for uplink polar integrability, multi-cluster Binomial conditioning and missing `σ_{g,y} ≤ θ_b` assumptions, and entrywise-vs-`d`-dimensional MSE vector scaling), each accompanied by a compiling Lean counterexample and verified repair.

This document records mathematical discrepancies identified during the Lean 4 formalization of Seyed Mohammad Azimi-Abarghouyi and Viktoria Fodor, *Scalable Hierarchical Over-the-Air Federated Learning* (`arXiv:2211.16162v3`, `MultiAirFed_FINAL.tex`). Each entry cites the exact compiled location in `arXiv:2211.16162v3`, states a compiling genuine-carrier Lean counterexample proving falsity of the stated form under the paper's standing assumptions, and records the verified repair formalized in `Papers.arxiv_2211_16162`.

### 1. Theorem 1 Step-Size Conditions and Appendix A Drift Coefficients

- **Compiled location**: `MultiAirFed_FINAL.tex` (`arXiv:2211.16162v3`), Section V, Theorem 1 (step-size display and optimality-gap convergence bound), and Appendix A (smoothness expansion, drift-norm expansion, and final descent step).
- **Issue**: The Theorem 1 step-size display states
  $$1 - \frac{1}{2} L^2 \mu^2 \tau(\tau - 1) - L \mu \tau - L^2 \mu^2 \tau \gamma \ge 0, \qquad 1 - \frac{1}{2} L^2 \mu^2 \gamma(\gamma - 1) - L \mu \gamma \ge 0,$$
  whereas even in the deterministic noiseless single-cluster single-device case (`σ = 0`, `C = 1`, `M = 1`) at `L = 1`, `δ = 1`, `F(w) = ‖w‖² / 2`, `τ = γ = T = 1`, `μ = 1 / 2`, and `w₀ = (1)`, all three Theorem 1 step-size inequalities hold (`μ (τ + γ) δ = 1`, `1 - 0 - 1/2 - 1/4 = 1/4 ≥ 0`, `1 - 0 - 1/2 = 1/2 ≥ 0`), yet the Algorithm 1 iterate reaches `w_1 = (1/4)` so `F(w_1) - F* = 1/32 > 0 = (1 - μ(τ+γ)δ)^T (F(w_0) - F*)`, contradicting the Theorem 1 optimality-gap bound. In Appendix A, expanding `‖w - w_avg‖²` and `‖g‖²` via Young's / triangle inequalities in the smoothness and drift-norm bounds (along with cross-terms involving the inter-round reference-device discrepancy `roundPrevDisc` and intra-to-local drift coupling) introduces step-size coefficients `3/2`, `6`, `6` (intra) and `3`, `6` (local) rather than `1/2`, `1`, `1` and `1/2`, `1`, together with corresponding factor-of-2 stochastic/intra-cluster bracket scaling and `2 L² μ (τ + γ) + (3/2) L E[1/|A|] + (5/2) L` (rather than `L² μ (τ + γ) + (L/2) E[1/|A|] + L`) on the inter-cluster downlink noise term.
- **Lean counterexample**: `Papers.arxiv_2211_16162.unrepaired_step_size_counterexample` in [`Counterexamples.lean`](Papers/arxiv_2211_16162/Counterexamples.lean).
- **Verified repair**: `one_round_descent` in [`StepDescent.lean`](Papers/arxiv_2211_16162/StepDescent.lean) and `multiAirFed_convergence` in [`Convergence.lean`](Papers/arxiv_2211_16162/Convergence.lean) enforce the amended step-size conditions
  $$0 \le 1 - \frac{3}{2} L^2 \mu^2 \tau(\tau - 1) - 6 L \mu \tau - 6 L^2 \mu^2 \tau \gamma, \qquad 0 \le 1 - 3 L^2 \mu^2 \gamma(\gamma - 1) - 6 L \mu \gamma,$$
  paired with `multiAirFedErrorBracket`.

### 2. Omitted Conditioning Survival Factor `exp(th)` in Rayleigh Inverse Moments

- **Compiled location**: `MultiAirFed_FINAL.tex` (`arXiv:2211.16162v3`), Section IV.B (uplink interference derivation) and Section V (downlink error variance bound).
- **Issue**: When evaluating conditional expectations `E[u⁻¹ | u > th]` for exponential channel power gains `u ~ Exp(λ)` (unit-mean `λ = 1` in the Section IV.B uplink interference derivation and `λ = 1 / σ_d²` in the Section V downlink error variance bound), the truncated tail integral `∫_{th}^∞ u⁻¹ λ e^{-λ u} du = λ E₁(λ th)` is used directly without dividing by the conditioning survival probability `P(u > th) = e^{-λ th}`, omitting the factor `e^{λ th}` (`e^{th₁}` for uplink, `e^{th₀ / σ_d²}` for downlink).
- **Lean counterexamples**:
  - `Papers.arxiv_2211_16162.cond_integral_inv_expMeasure_one_ne_expIntegralE1` at `th₁ = 1` in [`WirelessChannel.lean`](Papers/arxiv_2211_16162/WirelessChannel.lean).
  - `Papers.arxiv_2211_16162.cond_integral_inv_expMeasure_inv_sq_ne_unscaled` at `σ_d = 1`, `th₀ = 1` in [`WirelessChannel.lean`](Papers/arxiv_2211_16162/WirelessChannel.lean).
- **Verified repair**: `cond_integral_inv_expMeasure_one_Ioi` (`exp th₁ * expIntegralE1 th₁`) and `cond_integral_inv_expMeasure_inv_sq_Ioi` (`(exp (th₀ / σ_d²) / σ_d²) * expIntegralE1 (th₀ / σ_d²)`) in [`WirelessChannel.lean`](Papers/arxiv_2211_16162/WirelessChannel.lean), carried explicitly through `multiAirFed_wireless_convergence` in [`WirelessBridge.lean`](Papers/arxiv_2211_16162/WirelessBridge.lean).

### 3. Omitted Server Guard Zone in Uplink Campbell Polar Integral

- **Compiled location**: `MultiAirFed_FINAL.tex` (`arXiv:2211.16162v3`), Section IV.B (uplink interference derivation, step `(b)`).
- **Issue**: Step `(b)` of the Section IV.B uplink interference derivation writes `Ψ` using an outer integral over `x ∈ [2 r₀, ∞)` and inner integrals over `θ ∈ [0, 2π]` and `y ∈ [r₀, R]` for the path-loss factor `(1 + x² / y² - 2 (x / y) cos θ)^{-α / 2}` without imposing a reference-server exclusion guard zone separating interfering devices `x + y` from the origin server `o` (`‖x + y‖ ≥ r₀` or `‖x - y‖ ≥ r₀`). Whenever `2 r₀ < R` and `α ≥ 2`, the unrestricted polar integrand on `[2 r₀, ∞) × [0, 2π] × [r₀, R]` diverges due to the singularity along `x = y ∈ (2 r₀, R)`, `θ = 0`.
- **Lean counterexample**: `Papers.arxiv_2211_16162.not_integrableOn_unrestricted_uplink_polar` in [`WirelessChannel.lean`](Papers/arxiv_2211_16162/WirelessChannel.lean).
- **Verified repair**: Explicit annular guard zones `{x | r₀ ≤ ‖x + y₀‖}` (downlink) and `{x | 2 * r₀ ≤ ‖x‖}` with reference-server guard separation in `integrableOn_uplinkClusterSpatialFactor`, `campbell_downlink_interference`, and `campbell_uplink_interference_add_noise` in [`WirelessChannel.lean`](Papers/arxiv_2211_16162/WirelessChannel.lean).

### 4. Multi-Cluster Zero-Truncated Binomial Collapse, Unconditioned Mean Replacement, and Missing `σ_{g,y} ≤ θ_b` Hypothesis

- **Compiled location**: `MultiAirFed_FINAL.tex` (`arXiv:2211.16162v3`), Section V (the multi-cluster active-device inverse, inverse-square, and squared-ratio expectation formulas, the intra-cluster uplink and downlink error variance bounds, and the active-device deviation bound preceding them).
- **Issue**:
  1. **Multi-cluster Binomial conditioning**: The Section V multi-cluster active-device expectation formulas collapse the sum `∑_{c=1}^C m_c` of `C` independent zero-truncated `Binomial(M, p)` counts (given `m_c > 0` for all `c`) into a single `Binomial(C M, p)` sum over `m ∈ {C, ..., C M}` scaled by `((1 - p)^M / (1 - (1 - p)^M))^C`, which includes invalid compositions where some cluster has zero active devices. At `C = 2, M = 2, p = 1/2`, the true conditional moments are `43/108` and `217/1296`, distinct from the collapsed formula.
  2. **Unconditioned mean replacement**: In the Section V intra-cluster uplink and downlink error variance bounds, replacing the zero-truncated active mean `E[|A^o| | |A^o| > 0] = M p / (1 - (1 - p)^M)` in the numerator with the unconditioned mean `M e^{-th₁} = M p` underestimates the bound (e.g., at `M = 2, p = 1/10, Ψ = 0`).
  3. **Missing `σ_{g,y} ≤ θ_b` hypothesis**: Bounding `∑_{y ∈ A^o} (θ* - σ_{g,y})² ≤ |A^o| θ_b²` using only `θ* ≤ θ_b` fails without requiring `∀ y ∈ A^o, σ_{g,y} ≤ θ_b` (and nonnegativity `0 ≤ σ_{g,y}`).
- **Lean counterexamples**:
  - `Papers.arxiv_2211_16162.cond_clusterBinomial_two_two_ne_paper_formula` (`C = 2, M = 2, p = 1/2`) in [`OverTheAirEstimation.lean`](Papers/arxiv_2211_16162/OverTheAirEstimation.lean).
  - `Papers.arxiv_2211_16162.unconditioned_intraUplinkMSE_bound_false` (`M = 2, p = 1/10, Ψ = 0`) in [`OverTheAirEstimation.lean`](Papers/arxiv_2211_16162/OverTheAirEstimation.lean).
  - `Papers.arxiv_2211_16162.exists_theta_le_bound_not_sum_sq_le` in [`OverTheAirEstimation.lean`](Papers/arxiv_2211_16162/OverTheAirEstimation.lean).
- **Verified repairs**: `cond_clusterBinomial_total_inv_moment`, `cond_clusterBinomial_total_inv_sq_moment`, `cond_clusterBinomial_sq_ratio_moment`, `cond_binomial_repaired_mse_bounds`, `cond_clusterBinomial_repaired_mse_bounds`, `intraOptimalTheta_mem_Icc_and_sum_sq_le`, and `interOptimalTheta_mem_Icc_and_sum_sq_le` in [`OverTheAirEstimation.lean`](Papers/arxiv_2211_16162/OverTheAirEstimation.lean).

### 5. Coordinate-Wise vs. `d`-Dimensional Vector MSE Scaling

- **Compiled location**: `MultiAirFed_FINAL.tex` (`arXiv:2211.16162v3`), Section IV.B–C (intra- and inter-cluster estimation error definitions) and Section V (the Theorem 1 optimality-gap bound and the uplink/downlink error variance bounds).
- **Issue**: In the Section V uplink/downlink error variance bounds, each normalized vector entry has unit variance (`Var(ḡ_{y,i}) = 1`), yielding per-entry scalar MSE bounds without a dimension factor `d`, whereas the Theorem 1 optimality-gap bound requires bounds on the full `d`-dimensional vector norm expectation `E[‖ε‖²] = ∑_{i=1}^d E[(ε_i)²]`, introducing an explicit factor `d` when `d > 1`. For a uniform `2`-dimensional Rademacher vector, every coordinate satisfies `E[(ε_i)²] = 1` while `E[‖ε‖²] = 2 > 1`.
- **Lean counterexample**: `Papers.arxiv_2211_16162.entrywise_vs_vector_mse_dim_two` in [`Counterexamples.lean`](Papers/arxiv_2211_16162/Counterexamples.lean).
- **Verified repair**: `integral_norm_sq_le_dim_mul` and explicit `d * ...` scaling of all four wireless error variance budgets in `multiAirFed_wireless_convergence` in [`WirelessBridge.lean`](Papers/arxiv_2211_16162/WirelessBridge.lean).

## Source & Attribution

- **Title**: *Scalable Hierarchical Over-the-Air Federated Learning*
- **Author(s)**: Seyed Mohammad Azimi-Abarghouyi, Viktoria Fodor
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2211.16162 (`arXiv:2211.16162v3`); arXiv cs.IT (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all mathematical constructions, theorems, lemmas, corollaries, and remarks in Sections II–V and Appendix A of `arXiv:2211.16162v3` (`MultiAirFed_FINAL.tex`), together with amended formulations where the source text contains sign/factor omissions (documented with compiling counterexamples in [Formalization Notes](#formalization-notes)). Empirical MNIST/CIFAR-10 neural-network simulations and hyperparameter plots in Section VI (`Experimental Results`) contain no mathematical theorems and are out of scope.

## Module Architecture

Every declaration lives strictly inside `namespace Papers.arxiv_2211_16162` and reuses canonical upstream carriers from `Mathlib`, `TauCeti`, and `PaperLib` (`EuclideanSpace ℝ (Fin d)`, `MeasureTheory.polarVec2D`, `TauCeti.Probability.IsPoissonRandomMeasure`, `ProbabilityTheory.expMeasure`, `Real.expIntegralE1`, `ProbabilityTheory.binomial`, `TauCeti.HasLipschitzGrad`, `TauCeti.IsPolyakLojasiewicz`, and `MeasureTheory.Measure.infinitePi`).

| Module | Lines | Mathematical Contents & Main Declarations |
| --- | ---: | --- |
| [`../arxiv-2211.16162.lean`](Papers/arxiv_2211_16162/) | 40 | Top-level umbrella exporting all 16 submodules |
| [`Defs.lean`](Papers/arxiv_2211_16162/Defs.lean) | 621 | Annular 2D spatial carrier (`annulus2D`, `annulusUniformMeasure`), empirical risk (`localLoss`, `globalLoss`), Algorithm 1 (`idealMultiAirFed`, `weightedClusterAvg`), entrywise normalization (`normalizeVec`), power control (`uplinkPowerAlloc`, `optimalPowerParam`), MMSE thresholds (`intraOptimalTheta`, `interOptimalTheta`), and latency (`totalLatency`) |
| [`WirelessChannel.lean`](Papers/arxiv_2211_16162/WirelessChannel.lean) | 778 | Polar radial moments on `annulusUniformMeasure`, truncated and conditioned Rayleigh exponential-integral moments (`cond_integral_inv_expMeasure_one_Ioi`, `cond_integral_inv_expMeasure_inv_sq_Ioi`), channel-inversion power identity (`expected_uplinkPowerAlloc_sq_optimalPowerParam`), Campbell shot-noise evaluations (`campbell_downlink_interference`, `campbell_uplink_interference_add_noise`), and channel/guard-zone formalization notes counterexamples |
| [`OverTheAirEstimation.lean`](Papers/arxiv_2211_16162/OverTheAirEstimation.lean) | 817 | Uplink/downlink estimator error decompositions (`intraGradEstimate_eq_avg_add_errors`, `interModelEstimate_eq_avg_add_errors`), global MMSE optimality (`intraOptimalTheta_isGlobalMin`, `interOptimalTheta_isGlobalMin`), conditioned Binomial inverse moments (`cond_binomial_inv_moment`, `cond_clusterBinomial_total_inv_moment`), large-cluster limits, repaired MSE bounds (`cond_binomial_repaired_mse_bounds`, `cond_clusterBinomial_repaired_mse_bounds`), and counterexamples |
| [`NoisyDynamics.lean`](Papers/arxiv_2211_16162/NoisyDynamics.lean) | 459 | Stochastic noisy `MultiAirFed` recursion (`stochasticMultiAirFed`), chronological `MultiAirFedSlot` indexing and slot draws (`multiAirFedPrimitiveDraw`), and round-wise `idealMultiAirFed` coincidence when noise vanishes |
| [`SlotOrthogonality.lean`](Papers/arxiv_2211_16162/SlotOrthogonality.lean) | 1232 | Chronological slot-time ordering (`slotTime`, `isActiveSetSlot`), measurable prefix adaptedness (`AdaptedBefore`, `RegVec`), `iIndepFun` extraction on `multiAirFedPrimitiveDraw`, and Fubini-style zero-mean orthogonality and second-moment bounds for mini-batch gradient noise and channel error slots |
| [`RoundBracket.lean`](Papers/arxiv_2211_16162/RoundBracket.lean) | 387 | `multiAirFedErrorBracket` definition and algebra, `finsetInd` indicator measurability, active-card measurability, adaptedness of round-start trajectories, and convex/orthogonal vector norm inequalities |
| [`DiscrepancyNoise.lean`](Papers/arxiv_2211_16162/DiscrepancyNoise.lean) | 687 | Variance and orthogonality bounds for cross-cluster model discrepancies and intra/inter-cluster gradient-discrepancy terms under `stochasticMultiAirFed` |
| [`IntraNoiseBounds.lean`](Papers/arxiv_2211_16162/IntraNoiseBounds.lean) | 765 | Measurability, `MemLp 2` integrability, and quadratic noise bounds across `τ` intra-cluster aggregation steps |
| [`PrefixNoiseBounds.lean`](Papers/arxiv_2211_16162/PrefixNoiseBounds.lean) | 801 | Cumulative intra-cluster error propagation and local-step prefix noise bounds across `γ` local SGD steps |
| [`RoundNoise.lean`](Papers/arxiv_2211_16162/RoundNoise.lean) | 273 | Combined inter-cluster communication noise (`roundInterNoise`) and full round noise vector (`roundNoiseVec`) orthogonality and `multiAirFedErrorBracket` variance contribution |
| [`IntraDriftBounds.lean`](Papers/arxiv_2211_16162/IntraDriftBounds.lean) | 1082 | `L`-smoothness drift bounds and inner-product estimates for `roundIntraDrift` over `τ` intra-cluster steps |
| [`LocalDriftBounds.lean`](Papers/arxiv_2211_16162/LocalDriftBounds.lean) | 1057 | `L`-smoothness drift bounds and inner-product estimates for `roundLocalDrift` over `γ` local steps |
| [`StepDescent.lean`](Papers/arxiv_2211_16162/StepDescent.lean) | 522 | Appendix A one-round update decomposition (`one_round_diff_eq`) and repaired single-round PL descent inequality (`one_round_descent`) |
| [`Convergence.lean`](Papers/arxiv_2211_16162/Convergence.lean) | 580 | Telescoping geometric recurrence (`telescoping_linear_recurrence`), Theorem 1 (`multiAirFed_convergence`), Algorithm 1 specializations (`idealMultiAirFed_convergence`, `idealMultiAirFed_deterministic_convergence`), Corollary 1 (`multiAirFed_convergence_single_cluster`), Corollary 2 (`multiAirFed_convergence_large_clusters`), and `v3` Remarks 11–12 (`tendsto_multiAirFedErrorBracket_atTop`, `tendsto_clusterBinomial_errorBracket`, `largeClusterLimitBracket_symm_errors`) |
| [`WirelessBridge.lean`](Papers/arxiv_2211_16162/WirelessBridge.lean) | 1389 | Entrywise-to-`d`-dimensional MSE scaling (`integral_norm_sq_le_dim_mul`), joint end-to-end wireless+FL+latency theorem (`multiAirFed_wireless_convergence`), and Section V design remarks (`v3` Remarks 1–7 and 9–10, named `remark1_*`–`remark9_*`) |
| [`Counterexamples.lean`](Papers/arxiv_2211_16162/Counterexamples.lean) | 700 | Quadratic step-size counterexample to Theorem 1 (`unrepaired_step_size_counterexample`), `d = 2` entrywise-vs-vector MSE witness (`entrywise_vs_vector_mse_dim_two`), joint non-convex PL `Measure.infinitePi` non-vacuity witness (`multiAirFed_nonconvex_pl_witness`), and joint physical wireless non-vacuity witness (`wireless_parameters_joint_witness`) |

## Mathematical Coverage

1. **System Model & Algorithm 1 (Sections II–III)**: Annular spatial user distribution `annulusUniformMeasure r₀ R`, distributed empirical risk `globalLoss`, `idealMultiAirFed` (`τ` intra-cluster gossip steps and `γ` local SGD steps per global round), weighted variant `weightedClusterAvg`, and latency decomposition `totalLatency`.
2. **Clustered Over-the-Air Wireless Transmission (Section IV)**: Truncated channel-inversion power control `uplinkPowerAlloc`, exact expectation `optimalPowerParam`, Campbell shot-noise evaluations `downlinkBeta_eq_campbell_plus_noise` and `campbell_uplink_interference_add_noise`, MMSE scaling optimality (`intraOptimalTheta_isGlobalMin`, `interOptimalTheta_isGlobalMin`), active-cluster conditioned Binomial inverse moments, and repaired uplink/downlink MSE bounds.
3. **Convergence Analysis (Section V, Appendix A)**: Chronological `iIndepFun` factorization on `MultiAirFedSlot`, `one_round_descent`, Theorem 1 (`multiAirFed_convergence`), Algorithm 1 zero-noise and deterministic specializations, Corollary 1 (`C = 1`), Corollary 2 (`C → ∞`), Section V `v3` Remarks 1–7 and 9–12 (`remark1_*` through `remark7_*` and `remark8_*`–`remark9_*` in `WirelessBridge.lean`, and Remarks 11–12 in `Convergence.lean`; `v3` Remark 8 on fixed total active devices follows directly from the monotonicity of conditional inverse-square moments), and end-to-end joint theorem `multiAirFed_wireless_convergence`.
4. **Joint Intended-Domain Non-Vacuity**: `multiAirFed_nonconvex_pl_witness` realizes all hypotheses of `multiAirFed_convergence` jointly on a genuinely non-convex Polyak-Łojasiewicz objective (`TauCeti.plNonconvexWitness`, `L = 8`, `δ = 1 / 32`, `C = 2`, `M = 2`, `σ = 1`, `vuo = vdo = vu = vd = 1`, `iIndepFun` on `Measure.infinitePi`), and `wireless_parameters_joint_witness` witnesses strict positivity and `remark8_cluster_density_monotoneOn` on concrete MCP-H wireless parameters.
