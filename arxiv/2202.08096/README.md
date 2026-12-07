# Massive Unsourced Random Access: Exploiting Angular Domain Sparsity (`arXiv:2202.08096v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical models, algorithms, and asymptotic theorems from Xinyu Xie, Yongpeng Wu, Jianping An, Junyuan Gao, Wenjun Zhang, Chengwen Xing, Kai-Kit Wong, and Chengshan Xiao, *Massive Unsourced Random Access: Exploiting Angular Domain Sparsity* (`arXiv:2202.08096v1`).

All formal declarations reside inside `namespace Papers.arxiv_2202_08096`, exported through [Papers/arxiv_2202_08096.lean](Papers/arxiv_2202_08096/).

## Formalization Notes

The notes below record the six statement discrepancies identified while formalizing the compiled LaTeX source of Xie, Wu, An, Gao, Zhang, Xing, Wong, and Xiao, *Massive Unsourced Random Access: Exploiting Angular Domain Sparsity* (`arXiv:2202.08096v1`), together with two minor intermediate display typos in Appendix B.

Each discrepancy below is supported by an explicit Lean 4 counterexample theorem on genuine objects satisfying all standing assumptions of the paper, paired with the repaired Lean statement.

---

### Summary of Statement Discrepancies

| # | Compiled source location (`arXiv:2202.08096v1`) | Discrepancy | Lean counterexample | Repaired Lean declaration |
|:--- |:--- |:--- |:--- |:--- |
| 1 | Appendix A, eq. `(50)` (`text.tex` line 644) | Dirichlet prefactor written as `1 / √M_v` instead of `1 / M_v` | `appendixA_magnitude_formula_false` | `dirichletKernel_norm_eq` |
| 2 | Appendix A, eq. `(52)`, `\eqref{v2}` (`text.tex` line 652) | Horizontal AoA main-lobe bound omits modulo-`1` frequency wrapping | `appendixA_v2_empty_counterexample` | `exists_wrapped_grid_dist`, `mainLobe_lower_bound` |
| 3 | Section IV.B, eq. `(15)`, `\eqref{map}` (`text.tex` line 234) | Posterior observation exponent omits `1/2` relative to Table 1 & §IV.D | `table1_obsLikelihood_ratio_ne_map_eq15` | `jointPosteriorWeight_eq`, `jointPosteriorWeight_mul_eq` |
| 4 | Section IV.D, eqs. `(40)–(41)`, `\eqref{deri_lambda}`–`\eqref{lambda}` (`text.tex` lines 405–409) | Laplace rate EM update numerator uses MRF prior `ρ_{jm}` instead of posterior `P(x_{jm} ≠ 0 \| Y)` | `postActiveProb_lt_rho_at_zero`, `emLambdaPaper_ne_emLambdaRepaired_at_zero` | `emLambdaRepaired`, `emLambdaQ_le_emLambdaRepaired` |
| 5 | Section IV.E, Corollary 1 eqs. `(44)–(45)`, and Appendix C eq. `(74)` (`text.tex` lines 437–446, 758) | (a) Writes `c E{‖v‖²} = c M ϱ²` for `v ~ CN(0, I_M)`; (b) equates active misdetection `PUPE` with inactive false-alarm integral | `cor1_threshold_expectation_ne`, `cor1_unscaled_threshold_not_tendsto_zero`, `pupe_ne_inactive_false_alarm_witness` | `expected_sq_norm_scaledComplexGaussian`, `inactive_tail_eq_regularizedUpperGamma`, `tendsto_inactive_tail_atTop`, `pupe` |
| 6 | Section V.C, Algorithm 2 line 17 (`text.tex` line 522) | Ordered tuple equality test `C^{t, S} = C^{t-1, S}` can oscillate in a strict 2-cycle | `alg2_ordered_stopping_period_two_counterexample` | `unlabeled_set_stabilizes_counterexample`, `batchSlotBalancedStep_finite_termination` |

---

### Detailed Notes, Counterexamples, and Repairs

#### 1. Appendix A Dirichlet Kernel Prefactor (`ChannelModel.lean`)
- **Source location**: `arXiv:2202.08096v1`, Appendix A, eq. `(50)` (`text.tex` line 644).
- **Note**: Because both the DFT column `U_v(:, m_v)` and the steering vector `e_v(Ω^v)` are normalized by `1 / √M_v`, their inner product `(U_vᴴ e_v(Ω^v))_{m_v}` carries prefactor `1 / M_v`, not `1 / √M_v`. With `1 / √M_v`, the stated formula can exceed `1`, whereas unitarity (`‖U_vᴴ e_v‖ ≤ ‖e_v‖ = 1`) requires every entry to have magnitude at most `1`.
- **Counterexample**: `appendixA_magnitude_formula_false` shows that at `M = 4`, `m = 0`, `ω = 1 / 8`, the `1 / √M` expression strictly exceeds `1` while the true inner-product norm is strictly less than `1`.
- **Formalization**: `dirichletKernel_norm_eq` proves the exact magnitude formula with prefactor `1 / M`; `dirichletKernel_eq_one_of_sin_eq_zero` and `dirichletKernel_norm_le_one` establish the degenerate grid case and universal upper bound `≤ 1`.

#### 2. Appendix A Horizontal AoA Main-Lobe Wrapping (`ChannelModel.lean`)
- **Source location**: `arXiv:2202.08096v1`, Appendix A, eq. `(52)` / `\eqref{v2}` (`text.tex` line 652).
- **Note**: Eq. `(52)` requires an unwrapped distance `|sin φ cos θ - (m_h - 1)/(Δ M_h)| < 1/(Δ M_h)` for `1`-based `m_h ∈ {1, ..., M_h}` (i.e., `0`-based `m_h ∈ {0, ..., M_h - 1}`). When `Δ = 1 / 2` and `φ = -π / 2, θ = 0` inside `[-π / 2, π / 2]`, we have `sin φ cos θ = -1`, while all normalized grid points `(m_h) / (Δ M_h) = 2 m_h / M_h` lie in `[0, 2 - 2 / M_h]`, leaving the unwrapped interval empty.
- **Counterexample**: `appendixA_v2_empty_counterexample` proves that for `Δ = 1 / 2`, `M_h = 4`, `φ = -π / 2`, `θ = 0` in `[-π / 2, π / 2]`, the stated inequality fails for every `m_h : Fin 4`, even though `m_h = 2` achieves Dirichlet norm `1`.
- **Formalization**: `exists_wrapped_grid_dist` and `exists_wrapped_grid_dist_lt` restore modulo-`1` periodic frequency wrapping (`|ω - m / M - k| ≤ 1 / (2 M)` for some `k : ℤ`), and `mainLobe_lower_bound` proves the resulting main-lobe bound `2 / π ≤ ‖(Uᴴ e(ω))_m‖`.

#### 3. Observation Likelihood Exponent in Posterior Factorization (`BayesianMRF.lean`)
- **Source location**: `arXiv:2202.08096v1`, Section IV.B, eq. `(15)` / `\eqref{map}` (`text.tex` line 234).
- **Note**: Table 1 (, line 220) specifies the Gaussian observation factor `f_{lm} = (2 π σ²)⁻¹/² exp(-(y_{lm} - z_{lm})² / (2 σ²))`, and Section IV.D (`eqs. (34), (36)–(38)`) differentiates this exact `N(y_{lm}; z_{lm}, σ²)` density. However, eq. `(15)` writes `exp(-‖Y - Z‖_2^2 / σ^2)` without the factor `1 / 2` in the exponent (and uses `‖·‖_2` notation for the matrix Frobenius norm).
- **Counterexample**: `table1_obsLikelihood_ratio_ne_map_eq15` evaluates the product of Table 1 Gaussian factors `obsFactor` on `N = 1, M_v = 1, M_h = 1, σ ≠ 0` between `‖Y₁ - Z‖_F = 1` and `Y₀ = Z`, showing the true ratio is `exp(-1 / (2 σ²)) ≠ exp(-1 / σ²)`.
- **Formalization**: `jointPosteriorWeight_eq` and `jointPosteriorWeight_mul_eq` establish the exact posterior factorization proportional to `exp(-‖Y - Z‖_F^2 / (2 σ²))`.

#### 4. EM M-Step Numerator for the Laplace Rate `λ` (`EMAndAsymptotics.lean`)
- **Source location**: `arXiv:2202.08096v1`, Section IV.D, eqs. `(40)–(41)` / `\eqref{deri_lambda}`–`\eqref{lambda}` (`text.tex` lines 405–409).
- **Note**: On `{0}ᶜ`, `(d/dλ) ln p(x_{jm}; λ) = 1/λ - |x_{jm}|`, and `0` at `x_{jm} = 0`. Integrating against the Bernoulli–Laplace posterior `p(x_{jm} | Y)` over `x_{jm} ∈ ℝ \ {0}` yields `P(x_{jm} ≠ 0 | Y) / λ - E[|x_{jm}| | Y]`, where `P(x_{jm} ≠ 0 | Y) = postActiveProb` is the posterior activity probability (`ρ (I_x⁻ + I_x⁺) / I_x`), not the MRF prior weight `ρ_{jm}`. Using `ρ_{jm}` in the numerator of eqs. `(40)–(41)` differs from the stationary point of the EM objective `emLambdaQ`.
- **Counterexample**: `postActiveProb_lt_rho_at_zero` proves `postActiveProb 0 μ_r ρ λ < ρ` strictly whenever `μ_r > 0`, `λ > 0`, and `ρ ∈ (0, 1)`; `emLambdaPaper_ne_emLambdaRepaired_at_zero` shows on the `1 × 1` instance `(r = 0, μ_r = 1, ρ = 1 / 2, λ = 1)` that `emLambdaRepaired < emLambdaPaper` and `deriv (emLambdaQ r μ_r ρ λ) (emLambdaPaper ...) ≠ 0`.
- **Formalization**: `emLambdaRepaired` replaces `ρ_{jm}` with `postActiveProb`, and `hasDerivAt_emLambdaQ`, `deriv_emLambdaQ_at_emLambdaRepaired`, `emLambdaQ_le_emLambdaRepaired`, and `emLambdaQ_eq_iff_eq_emLambdaRepaired` prove global optimality and uniqueness over `η > 0`.

#### 5. Corollary 1 Threshold Expectation and PUPE Identification (`EMAndAsymptotics.lean`)
- **Source location**: `arXiv:2202.08096v1`, Section IV.E, Corollary 1 eqs. `(44)–(45)` (`text.tex` lines 437–446), and Appendix C eq. `(74)` (`text.tex` line 758).
- **Discrepancy (a) — Unscaled noise norm expectation**: Corollary 1 sets `υ = c E{‖v‖²} = c M ϱ²` for `v ~ CN(0, I_M)`. Since `v` has unit covariance `I_M`, `E{‖v‖²} = M`, whereas the scaled inactive error vector `ϱ v` satisfies `E{‖ϱ v‖²} = M ϱ²`. Using the literal `υ_M = c M` fails to vanish asymptotically when `ϱ` is not fixed at `1`.
  - **Counterexamples**: `cor1_threshold_expectation_ne` proves `c M ≠ c M ϱ²` whenever `M ≥ 1`, `c ≠ 0`, `ϱ² ≠ 1`; `cor1_unscaled_threshold_not_tendsto_zero` proves that for any `c > 0` with `υ_M = c M` and `ϱ = √(2 c)`, `Q(M, υ_M ϱ⁻²) = Q(M, M / 2)` converges to `1` rather than `0`.
  - **Formalization**: `expected_sq_norm_stdComplexGaussian` (`= M`), `expected_sq_norm_scaledComplexGaussian` (`= M ϱ²`), and `tendsto_inactive_tail_atTop` (for `υ_M = c M ϱ²` with `c > 1`).
- **Discrepancy (b) — PUPE vs. per-inactive false-alarm tail**: Corollary 1 and Appendix C eq. `(74)` write `PUPE = E{|A_a \ X| / |A_a|} = ∫_{‖x̂‖² > υ} p(x̂ | x = 0) dx̂ = Q(M, υ ϱ⁻²)`. The RHS integral is the per-inactive-codeword false-alarm probability `P(i ∈ X | i ∉ A_a)`, whereas `PUPE` measures active-codeword misdetection `E{|A_a \ X| / |A_a|}` (which depends on active channel energies/distributions and does not reduce to `p(x̂ | x = 0)` alone).
  - **Counterexample**: `pupe_ne_inactive_false_alarm_witness` constructs a Gaussian State Evolution model (`C = 2`, `M = 1`, `A_a = {0}`, nonzero active channel `x₀ = 1/10`, inactive `x₁ = 0`, `ϱ = 1`, `υ = 2 · 1 · 1² = 2` with `v_i ~ CN(0, I_1)`) where the inactive false-alarm probability equals `Q(1, 2) = exp(-2)`, while `pupe ≥ 1 - exp(-1) > 1/2 > exp(-2)`.
  - **Formalization**: `inactive_tail_eq_regularizedUpperGamma` and `inactive_pdf_integral_eq_regularizedUpperGamma` separate the exact inactive false-alarm integral/tail formula `Q(M, υ ϱ⁻²)` from the active-user `pupe` functional.

#### 6. Algorithm 2 Ordered Centroid Stopping Criterion (`ClusteringDecoder.lean`)
- **Source location**: `arXiv:2202.08096v1`, Section V.C, Algorithm 2 line 17 (`text.tex` line 522).
- **Note**: Algorithm 2 iterates sequentially across slots `s = 1, ..., S` using `(dis)` and `(c1)`, terminating only on the ordered tuple equality `C^{t, S} = C^{t-1, S}`. Because slot-balanced assignments are invariant under cluster-index permutations, the ordered tuple can permute cyclically between rounds even when optimal matchings are unique at every slot.
- **Counterexample**: `alg2_ordered_stopping_period_two_counterexample` exhibits a concrete 3-slot, 2-cluster, 2-dimensional dataset `ceSlots` initialized at `ceInit` on which every slot of every round has a strictly unique optimal matching (`IsAlg2Round`), yet `C^{2k-1, 3} = ceFinal₁` and `C^{2k, 3} = ceFinal₂` oscillate in a strict period-2 cycle (`∀ t ≥ 2, traj t ≠ traj (t - 1)`), so the ordered stopping criterion never triggers.
- **Formalization**: `unlabeled_set_stabilizes_counterexample` verifies that the unlabeled centroid set and multiset stabilize after round 1 (`ceFinal₂` is the cluster-swap permutation of `ceFinal₁`); moreover, `batchSlotBalancedStep_wcss_descent` and `batchSlotBalancedStep_finite_termination` define a batch slot-balanced Lloyd iteration with guaranteed monotone WCSS descent and termination in at most `(K_a !)^S` rounds.

---

### Additional Intermediate-Display Notes (Appendix B)

Two intermediate algebraic/formatting typos occur inside derivations in Appendix B of `arXiv:2202.08096v1` before the paper arrives at the correct final formulas (formalized directly without counterexample claims):

1. **Appendix B square completion for `x < 0` (`text.tex` eq. `(56)`, line 676)**: the middle display writes `[x² - (r̂ + λ μ^r)]²` instead of `[x - (r̂ + λ μ^r)]²`, before returning to the correct shifted mean `r̂⁻ = r̂ + λ μ^r` in the next line (`laplace_mul_gaussian_eq_neg` in `BayesianMRF.lean`).
2. **Appendix B first-moment derivation (`text.tex` eq. `(72)` / `\eqref{57}`, lines 741–744)**: the first two lines of the derivation of `∫ x N(x; r̂, μ^r) ν_{g→x} dx` drop the prior weight `ρ` before restoring it in the final line and in `eq. (27)` (`\eqref{xhat}`) (`integral_id_bernoulliLaplacePosterior` in `BayesianMRF.lean`).

## Source & Attribution

- **Title**: *Massive Unsourced Random Access: Exploiting Angular Domain Sparsity*
- **Author(s)**: Xinyu Xie, Yongpeng Wu, Jianping An, Junyuan Gao, Wenjun Zhang, Chengwen Xing, Kai-Kit Wong, Chengshan Xiao
- **Copyright**: Copyright © 2022 Xinyu Xie, Yongpeng Wu, Jianping An, Junyuan Gao, Wenjun Zhang, Chengwen Xing, Kai-Kit Wong, Chengshan Xiao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.08096 (`arXiv:2202.08096v1`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source version**: Formalized strictly against the compiled portion (preceding `\end{document}`) of `arXiv:2202.08096v1`.
- **Formalized coverage**:
  - **Section II** (eqs. (1)–(9)) and **Section IV.A** (eqs. (10)–(11)): UPA 3D-MIMO spatial and virtual angular channels, DFT unitarity, URA signal model, unitary invariance of circularly symmetric complex Gaussian noise, inactive-row probability, complex-to-real equivalence.
  - **Section IV.B–C** (Table 1, Algorithm 1 lines 4–11, eqs. (12)–(21), (23)–(31)) and **Appendix B** (eqs. (53)–(73)): 4-neighbor UPA grid graph, Ising MRF prior, joint posterior factorization, Gaussian–Laplace square completion, boundary-aware and interior MRF sum-product message updates, truncated Gaussian moments, exact Bernoulli–Laplace posterior probability measure and closed-form mean/variance, linear GAMP step, complex reconstruction, and active support thresholding.
  - **Section IV.D–E** (eqs. (32)–(45), Algorithm 1 line 2, Proposition 1, Corollary 1) and **Appendix C** (eqs. (74)–(77)): global optimality and uniqueness of the EM M-step updates for the noise variance `σ²` and Laplace rate `λ`, state evolution recursion, Proposition 1 Hermitian complex Gaussian density, regularized upper incomplete Gamma tail identity, and exponential Chernoff decay as `M → ∞`.
  - **Section V** (eqs. (46a)–(48), Algorithm 2) and **Section VI.B** (eq. (49), spectral efficiency benchmark): slot-balanced constrained clustering equivalence with per-slot permutations, Birkhoff LP relaxation and permutation optimality, sequential centroid fold identity and WCSS optimality, collision row-sum padding and energy-mask update, finite-termination batch Lloyd repair, misdetection/false-alarm/total error rates, and `Ψ = 12` spectral efficiency.
  - **Appendix A** (eqs. (50)–(52)): Dirichlet-kernel magnitude formula and periodic main-lobe lower bound `2 / π`.
- **Boundary of formalization**:
  - **Section III** gives a high-level architectural comparison between coded and uncoupled compressed sensing; its constituent channel, CS-decoding, and clustering mechanisms are formalized in `ChannelModel`, `BayesianMRF`, `EMAndAsymptotics`, and `ClusteringDecoder`.
  - **Section VI numerical simulations**: Empirical Monte Carlo channel generation and simulation plots (Figs. 3–8) are excluded; Section VI.B's formal error-rate definitions (`eq. (49)`) and exact spectral-efficiency calculation (`Ψ = 12`) are included in `ClusteringDecoder`.
  - Six verified source discrepancies in `arXiv:2202.08096v1` are documented in `## Formalization Notes` alongside compiling counterexamples and amended statements.

## Module Architecture & Source Correspondence

| Module | Compiled source sections | Key declarations |
|:--- |:--- |:--- |
| [ChannelModel.lean](Papers/arxiv_2202_08096/ChannelModel.lean) | §II.A–B (`(1)–(9)`), §IV.A (`(10)–(11)`), Appendix A (`(50)–(52)`) | `steeringVec`, `dftMatrix`, `upaUnitary_mem_unitaryGroup`, `spatialChannelMatrix`, `angularChannelMatrix_spatialChannelMatrix`, `angularChannelVec_vectorizeMatrix`, `IsCodewordSelection`, `unitary_noise_invariance`, `upa_noise_invariance`, `inactiveRow_prob`, `realify_signal_equiv`, `dirichletKernel_norm_eq`, `exists_wrapped_grid_dist`, `mainLobe_lower_bound`, `intended_domain_witness_valid` |
| [BayesianMRF.lean](Papers/arxiv_2202_08096/BayesianMRF.lean) | §IV.B–C (`Table 1`, `Algorithm 1`, `(12)–(21)`, `(23)–(31)`), Appendix B (`(53)–(73)`) | `upaGridGraph`, `isingJointWeight_eq`, `obsFactor`, `condPriorMeasure`, `jointPosteriorWeight_eq`, `rHatMinus`, `rHatPlus`, `ixMinus`, `ixPlus`, `varpi_mem_Ioo`, `MRFDir`, `activeDirs`, `card_activeDirs_eq_degree`, `kappaUpdateOn_eq_sumProductRatio`, `kappaUpdateOn_mem_Ioo`, `rhoUpdateOn_mem_Ioo`, `normConstIx`, `bernoulliLaplacePosterior`, `postMean`, `postVar`, `integral_id_bernoulliLaplacePosterior`, `variance_id_bernoulliLaplacePosterior`, `gampScalarStep`, `gampScalarStep_pos`, `reconstructComplexMatrix`, `activeSupport`, `twoByTwo_bayesianMRF_witness` |
| [EMAndAsymptotics.lean](Papers/arxiv_2202_08096/EMAndAsymptotics.lean) | §IV.D–E (`(32)–(45)`, Prop. 1, Cor. 1), Appendix C (`(74)–(77)`) | `emNoiseVarUpdate`, `emNoiseVarQ_le_emNoiseVarUpdate`, `emNoiseVarQ_eq_iff_eq_emNoiseVarUpdate`, `emInitNoiseVar_pos`, `postActiveProb`, `postAbsMean`, `integral_abs_bernoulliLaplacePosterior`, `emLambdaRepaired`, `emLambdaQ_le_emLambdaRepaired`, `emLambdaQ_eq_iff_eq_emLambdaRepaired`, `stateEvolutionStep`, `seDenoiserMSE`, `prop1_conditional_likelihood`, `inactive_tail_eq_regularizedUpperGamma`, `inactive_pdf_integral_eq_regularizedUpperGamma`, `tendsto_regularizedUpperGamma_mul_atTop`, `tendsto_inactive_tail_atTop`, `pupe`, `intended_domain_witness_em_se_asymptotics` |
| [ClusteringDecoder.lean](Papers/arxiv_2202_08096/ClusteringDecoder.lean) | §V.A–C (`(46a)–(48)`, `Algorithm 2`), §VI.B (`(49)`, `Ψ = 12`) | `IsSlotBalancedPartition`, `slotAssignmentCluster`, `isSlotBalancedPartition_iff_exists_perm`, `slotCostMatrix`, `slotAssignment_eq_birkhoff`, `exists_permMatrix_slotAssignment_eq`, `slotSqAssignment_minimizes_partitionWCSS`, `seqCentroidUpdate`, `seqCentroidUpdate_fold_eq_centroid`, `seqCentroidUpdate_fold_minimizes_clusterWCSS`, `inferredActiveCount`, `paddedCostMatrix_dup_row_sum_max`, `IsEnergySupportMask`, `maskCentroidUpdate`, `alg2Round`, `alg2Iter`, `batchSlotBalancedStep_wcss_descent`, `batchSlotBalancedStep_finite_termination`, `misdetectionProb`, `falseAlarmProb`, `totalErrorRate`, `spectralEfficiency_benchmark` |

## Constructed Domain Witnesses

- `intended_domain_witness_valid` (`ChannelModel.lean`): explicit `M_v = 4, M_h = 4, L = 2, C = 4, K_a = 2` channel and signal configuration witnessing DFT unitarity, non-vanishing spatial/angular channels, unitary noise invariance, `(1 - C⁻¹)^K_a`, and complex-to-real equivalence.
- `twoByTwo_bayesianMRF_witness` (`BayesianMRF.lean`): explicit `2 × 2` UPA grid witness exercising `upaGridGraph 2 2`, `varpi`, corner MRF updates `kappaUpdateOn` and `rhoUpdateOn`, probability normalization of `bernoulliLaplacePosterior`, `0 ≤ postVar`, and active support extraction `{0}`.
- `intended_domain_witness_em_se_asymptotics` (`EMAndAsymptotics.lean`): explicit `N = 1, M = 2, ϱ = 2, c = 2` witness jointly verifying EM noise-variance and Laplace-rate optimality, state-evolution positivity, Proposition 1 complex Gaussian density, and exact tail probability `5 * exp (-4)`.
- `spectralEfficiency_benchmark` (`ClusteringDecoder.lean`): verifies `spectralEfficiency 96 100 8 100 = 12`.

## Verification

Every module builds cleanly with zero `sorry`s, passes the Lean linter suite and module-system checks, and depends solely on `[propext, Classical.choice, Quot.sound]`:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2202_08096'
lake exe axioms --module 'Papers.arxiv_2202_08096'
```
