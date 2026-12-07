# Contextual Ranking and Selection with Gaussian Processes

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sait Cakmak, Siyang Gao, and Enlu Zhou, *Contextual Ranking and Selection with Gaussian Processes* (`arXiv:2201.07782v1`).

## Source & Attribution

- **Title**: *Contextual Ranking and Selection with Gaussian Processes*
- **Author(s)**: Sait Cakmak, Siyang Gao, Enlu Zhou
- **Copyright**: Copyright © 2022 Sait Cakmak, Siyang Gao, Enlu Zhou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.07782 (`arXiv:2201.07782v1`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, policies, lemmas, theorems, corollaries, and appendix derivations in Sections 1–6 and Appendices A–B of `arXiv:2201.07782v1` are formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Contextual Ranking & Selection Model (Sections 1–3, Appendices A–B)**: contextual probability of correct selection (`PCS_E`, `PCS_M`) and false selection (`PFS_E`, `PFS_M`), contextual Jensen's inequality, the infinite product Gaussian observation space `ObsSpace` with `obsMeasure` and strong law of large numbers, squared exponential and Matérn `5/2` covariance kernels, and closed-form Gaussian process posterior mean and covariance updates including Sherman–Morrison rank-1 and multi-sample updates, sequential context-group decomposition, Woodbury equivalence, diagonal-prior closed forms, and uninformative-prior limits.
- **Large Deviations Rate Function & KKT Optimal Allocation (Section 4, Section 6.2, Appendix A)**: Fenchel–Legendre log-MGF limits for the GP posterior mean, the pairwise variational infimum, the common large-deviations rate function for `PFS_E` and `PFS_M`, and existence, uniqueness, global minimax optimality, and sequential compactness convergence for KKT static allocations.
- **Sequential Sampling Policies (Section 5, Appendix B)**: the GP-C-OCBA sampling policy (`gpCOcbaCounts`), its uninformative-prior specialization (`uninfGpCOcbaCounts`), equivalence of global and context-normalized empirical allocation branches, the Integrated Knowledge Gradient (`IKG`) policy with exact predictive expectation representation and nonnegativity, and trajectory measurability.
- **Consistency & Optimal Allocation Convergence (Section 6.1–6.2, Appendix B)**: strict posterior correlation bounds under positive-definite priors, necessary and sufficient posterior variance convergence to zero, unconditional almost-sure infinite sampling of every alternative-context pair by GP-C-OCBA, almost-sure posterior mean consistency and strong policy consistency, and almost-sure convergence of empirical sampling fractions to the KKT optimal static allocation under diagonal and uninformative priors.
- **Statement Discrepancies & Formal Counterexamples**: three discrepancies in `arXiv:2201.07782v1` (strict positive definiteness vs. pairwise correlation bounds in Section 6.1, sign direction in the Fenchel–Legendre variational infimum in Appendix A, and deterministic vs. adaptive sample-count conditioning in the exponential convergence-rate statement of Section 6.2) are documented with formal counterexamples and repaired theorems in [Formalization Notes](#formalization-notes).
- **Empirical Experiments Boundary**: Section 7 (`Numerical Experiments`, synthetic test functions and Covid-19 testing allocation simulations) reports empirical simulation benchmarks rather than mathematical theorems and is outside the scope of the formalization.

## Module Structure

- `Papers/arxiv_2201_07782.lean`: root umbrella importing all modules below.
- `Papers/arxiv_2201_07782/Model.lean`: problem formulation, contextual `PCS`/`PFS` objectives, Jensen's inequality, Gaussian observation space, covariance kernels, and GP posterior update formulas.
- `Papers/arxiv_2201_07782/Consistency.lean`: GP prior consistency, posterior correlation bounds, `3 × 3` correlation counterexamples, variance and mean consistency, and posterior Gaussian laws.
- `Papers/arxiv_2201_07782/OptimalAllocation.lean`: allocation simplices, contextual rate objective, Fenchel–Legendre variational infimum (with counterexample for `{x₁ ≥ x₂}`), KKT characterization, uniqueness, and minimax optimality.
- `Papers/arxiv_2201_07782/Policy.lean`: GP-C-OCBA and Integrated Knowledge Gradient (IKG) sequential policies and trajectory measurability.
- `Papers/arxiv_2201_07782/BandEvent.lean`: Kolmogorov's maximal inequality and full-measure separated Gaussian fluctuation bands.
- `Papers/arxiv_2201_07782/InfiniteSampling.lean`: unconditional infinite sampling and strong consistency of GP-C-OCBA and uninformative GP-C-OCBA.
- `Papers/arxiv_2201_07782/RateFunction.lean`: large-deviations rate functions for `PFS_E` and `PFS_M` and repaired non-adaptive optimal exponential convergence-rate theorems.
- `Papers/arxiv_2201_07782/AllocationConvergence.lean`: almost-sure KKT optimality and convergence of empirical sampling fractions to `optimalAllocation` under diagonal and uninformative priors.
- `Papers/arxiv_2201_07782/AdaptiveRateCounterexample.lean`: explicit `Fin 3 × Fin 2` counterexample refuting the optimal exponential convergence-rate claim for adaptive sequential GP-C-OCBA.

## Formalization Notes

This section records mathematical statement discrepancies identified in Sait Cakmak, Siyang Gao, and Enlu Zhou, *Contextual Ranking and Selection with Gaussian Processes* (`arXiv:2201.07782v1`), together with the formal counterexamples and repaired theorems proved in `Papers/arxiv_2201_07782/`.

### 1. Positive Definiteness vs. Pairwise Correlation Bounds (Section 6.1)

- **Source location**: Section 6.1, Assumption 6.1 and Lemma 6.2.
- **Discrepancy**: Item 4 of Assumption 6.1 states that `-1 < Corr_0(c, c'; k) < 1` for `c ≠ c'` is equivalent to `Σ_0(C, C; k)` being strictly positive definite, and Lemma 6.2 states that `-1 < Corr_0(c, c'; k) < 1` implies `-1 < Corr_n(c, c'; k) < 1` for all `n ≥ 0`. When `|C| ≥ 3`, strict pairwise correlation bounds `-1 < Corr_0(c, c'; k) < 1` for `c ≠ c'` neither imply positive definiteness of `Σ_0(C, C; k)` nor prevent `Corr_n(c, c'; k) → -1` (or singular updates).
- **Counterexamples & Repair (`Papers/arxiv_2201_07782/Consistency.lean`)**:
  - `ceCovPSD` (`3 × 3` positive semidefinite singular covariance matrix with unit diagonal and off-diagonal entries `-1/2`, so `Corr_0(c, c') = -1/2 ∈ (-1, 1)` for `c ≠ c'`): `ceCovPSD_corrMat_tendsto_neg_one` proves that after `m` repeated samples at context `0` with unit noise variance, the posterior correlation converges to `-1` as `m → ∞`.
  - `ceCovInv` (`3 × 3` symmetric invertible matrix with unit diagonal and off-diagonal entries `-2/3`, so `Corr_0(c, c') = -2/3 ∈ (-1, 1)` for `c ≠ c'`): `ceCovInv_obsPosteriorCov_corrMat_lt_neg_one` proves that after `1` sample at context `0` with unit noise variance, the posterior correlation satisfies `Corr < -1`.
  - **Repaired theorem**: `posteriorCov_corrMat_mem_Ioo` proves `-1 < Corr_n(c, c'; k) < 1` for all `n` and `c ≠ c'` under strict positive definiteness `(prior.cov₀ k).PosDef` (`IsConsistentGPPrior`).

### 2. Variational Infimum Domain in the Pairwise Rate Function (Appendix A)

- **Source location**: Appendix A, Proof of Lemma A.1.
- **Discrepancy**: The Fenchel–Legendre variational infimum for `G_{(k, c)}(p(\pi^*(c), c), p(k, c))` is written as
  $$\inf_{x_{\pi^*(c)} \geq x_k} \left[ p(\pi^*(c), c) I^t(x_{\pi^*(c)}; \pi^*(c), c) + p(k, c) I^t(x_k; k, c) \right].$$
  Because the true means satisfy `F(\pi^*(c), c) > F(k, c)` and `I^t(F(\cdot, c); \cdot, c) = 0`, the point `(F(\pi^*(c), c), F(k, c))` belongs to `{x_{\pi^*(c)} ≥ x_k}` with objective value `0`, so the infimum over `{x_{\pi^*(c)} ≥ x_k}` equals `0` rather than the positive large-deviations rate term.
- **Counterexample & Repair (`Papers/arxiv_2201_07782/OptimalAllocation.lean`)**:
  - `sInf_pairRateObjective_ge_eq_zero` proves that the infimum of `pairRateObjective` over `{x : ℝ × ℝ | x.2 ≤ x.1}` equals `0`.
  - **Repaired theorem**: `sInf_pairRateObjective_eq` proves that the infimum over the false-selection half-plane `{x : ℝ × ℝ | x.1 ≤ x.2}` equals `(F₁ - F₂)^2 / (2 * (σ₁ / p₁ + σ₂ / p₂))` (`rateTerm`), uniquely attained at `(pairRateHarmonicMean, pairRateHarmonicMean)`, matching Equation (1).

### 3. Exponential Convergence Rate Under Adaptive Sequential Allocation (Section 6.2)

- **Source location**: Section 6.2, Theorem 6.10.
- **Discrepancy**: Theorem 6.10 states that under an uninformative prior, the contextual probability of false selection `PFS^n_~` produced by the adaptive GP-C-OCBA policy decreases at the optimal exponential rate `\exp(-\eta^* n / 2)` in logarithmic equivalence (`\doteq`). Its proof applies the deterministic-sample Gaussian CDF identity `P(\mu_n(\pi^*(c), c) < \mu_n(k, c)) = \Phi(-\sqrt{\hat{\eta}_n(k, c) n})` to the random adaptive sample counts `N_n` produced by GP-C-OCBA. Starting from any fixed finite initial allocation `N_0 > 0`, an extreme negative initial draw on `(\pi^*(c), c)` causes GP-C-OCBA to misidentify the leader and withhold further samples from `(\pi^*(c), c)` over `t` steps with probability decaying strictly slower than `\exp(-\eta^* t / 2)`, even though `\hat{p}_n \to p^*` holds almost surely.
- **Counterexample & Repair (`Papers/arxiv_2201_07782/AdaptiveRateCounterexample.lean` & `RateFunction.lean`)**:
  - `counterexample_adaptive_uninfGpCOcba_rate` (together with `not_logEquiv_pfsWorstCase_uninfGpCOcba`, `not_logEquiv_pfsExpected_uninfGpCOcba`, and `not_logEquiv_pfs_uninfGpCOcba_totalBudget`) constructs an explicit `Fin 3 × Fin 2` instance (`ceRateF = ![200, 20, 0]`, `σ² = 1`, `N_0 = 1`, uniform context weights `1/2`) satisfying all standing hypotheses (`IsUniqueBest`, positive noise variances, positive initial counts, and almost-sure convergence `empFracGlobal → optimalAllocation`) where `\eta^* / 2 ≥ 1350` while both `pfsWorstCase` and `pfsExpected` exceed `\exp(-615 t)` for all sufficiently large `t`, refuting `LogEquiv` under both step-budget and total-budget indexing.
  - **Repaired theorems**: `logEquiv_pfsWorstCase_of_tendsto_optimalAllocation`, `logEquiv_pfsExpected_of_tendsto_optimalAllocation`, `logEquiv_pfsWorstCase_posteriorMean_of_tendsto_optimalAllocation`, `logEquiv_pfsExpected_posteriorMean_of_tendsto_optimalAllocation`, and `logEquiv_pfsWorstCase_floorSchedule_optimalAllocation` in `Papers/arxiv_2201_07782/RateFunction.lean` prove the optimal exponential convergence rate `\exp(-\eta^* n / 2)` for deterministic/non-adaptive sample-count schedules `N_n(k, c) / n \to p^*(k, c)`.

### 4. Technical Proof Note: Tied Sample Means in Lemma 6.4 (Section 6.1)

- **Source location**: Section 6.1, Lemma 6.4 and Appendix B.
- **Note**: The contradiction step in Appendix B for `K^{fin} ≠ ∅` assumes that one infinitely sampled alternative maximizes the sample mean throughout all sufficiently large iterations, which does not hold when two infinitely sampled alternatives share the same true mean (`F(k_1, c) = F(k_2, c)`). The statement of Lemma 6.4 (and Theorem 6.5 and Corollary 6.7) holds as stated without additional assumptions; `Papers/arxiv_2201_07782/BandEvent.lean` and `Papers/arxiv_2201_07782/InfiniteSampling.lean` prove it unconditionally via disjoint-block Gaussian fluctuation bands (`gpCOcbaGoodEvent`) and a staggered threshold hitting time.
