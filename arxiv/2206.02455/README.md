# Mean Estimation in High-Dimensional Binary Markov Gaussian Mixture Models (`arXiv:2206.02455v3`)

This Lean 4 formalization develops all sound definitions, estimators, upper and lower bounds, and minimax optimality theorems from *Mean Estimation in High-Dimensional Binary Markov Gaussian Mixture Models* (`arXiv:2206.02455v3`, `markov-estimation-neurips2022-camera-ready.tex`) by Yihan Zhang and Nir Weinberger, repairs four localized statement/proof gaps in Lemmas 10–11 and Theorems 1, 2, and 4 (logged in [Formalization Notes](#formalization-notes)), and formally **refutes** the compiled unknown-$\delta$ guarantee **Theorem 7** (Section 4) under all standing and local hypotheses (`Papers.arxiv_2206_02455.not_thm6_unknownFlipEstimator`, `Papers.arxiv_2206_02455.not_thm6_stepC_mismatch`, `Papers.arxiv_2206_02455.not_thm6_literal_stepB_threshold`) while proving its corrected mismatch bound and constant-flip recovery corollary (`Papers.arxiv_2206_02455.unknownFlipEstimatorWith_mismatch_highProb_le`, `Papers.arxiv_2206_02455.unknownFlipEstimator_highFlip_highProb_le`). All declarations reside strictly inside `namespace Papers.arxiv_2206_02455` and depend solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

## Formalization Notes

All formal counterexamples, disproofs, non-vacuity witnesses, and adjusted formulations below are verified in Lean 4 inside `namespace Papers.arxiv_2206_02455` using strictly standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Source locations and numbering refer to `markov-estimation-neurips2022-camera-ready.tex` (`arXiv:2206.02455v3`). Note that some Lean declaration names retain earlier sequential indices (`lem9`, `thm3`, `cor4`, `prop5`, `thm6`, etc.) corresponding to the compiled v3 results noted below.

---

### Summary Table

| Item | Compiled Claim (`markov-estimation-neurips2022-camera-ready.tex`) | Classification | Formal Refutation / Witness | Formal Repair / Positive Result |
| --- | --- | --- | --- | --- |
| 1 | Lemma 10 (Appendix B, concentration of empirical terms) | Repairable omitted hypothesis | `Papers.arxiv_2206_02455.not_lemma7_paperGoodEvent_small_dim` | `Papers.arxiv_2206_02455.one_sub_div_le_measureReal_empiricalGoodEvent` |
| 2 | Theorem 1 (Section 2, known-$\delta$ upper bound) | Repairable unbounded-norm / proof step gap | `Papers.arxiv_2206_02455.not_thm1_pcaEstimator_unbounded_norm` | `Papers.arxiv_2206_02455.thm1_pcaEstimator_expectation_general_le`, `thm1_pcaEstimator_expectation_le`, `thm1_pcaEstimator_highProb_le` |
| 3 | Theorem 2 (Section 2, known-$\delta$ impossibility lower bound) | Repairable proof-step divisibility & genie reduction gap | — (statement holds; strengthened to log-free bound) | `Papers.arxiv_2206_02455.klDiv_gaussianMarkovMeasure_le_doeblin`, `thm2_impossibility_lower_bound_logFree`, `thm2_impossibility_lower_bound` |
| 4 | Theorem 4 (Section 3, flip probability estimation error) | Repairable omitted $\delta \ge 1/n$ or bounded-mean hypothesis | `Papers.arxiv_2206_02455.not_thm3_tiny_pos_delta_unbounded_mean` | `Papers.arxiv_2206_02455.thm3_flip_estimation_error`, `thm3_flip_estimation_error_of_norm_le_two`, `thm3_flip_estimation_error_simplified` |
| 5 | Theorem 7 (Section 4, unknown-$\delta$ Algorithm 1 guarantee) | **Not valid as stated** literal Algorithm 1 guarantee (Step-C gain mismatch + Step-B `cB = 64` threshold) | `Papers.arxiv_2206_02455.not_thm6_stepC_mismatch`, `not_thm6_unknownFlipEstimator`, `not_thm6_literal_stepB_threshold` (`thm6_standing_hypotheses_nonempty`) | `Papers.arxiv_2206_02455.unknownFlipEstimatorWith_mismatch_highProb_le`, `unknownFlipEstimator_highFlip_highProb_le` |

---

### Detailed Findings

### Item 1 (Repairable): Small-Dimension Event Scaling in Lemma 10

- **Location**: Lemma 10 (Appendix B, concentration of empirical terms in `markov-estimation-neurips2022-camera-ready.tex`, `arXiv:2206.02455v3`).
- **Issue**: Lemma 10 states that the high-probability event $\mathcal{E}_{n,d,\delta,k}$ — whose cross and noise components `paperCrossEvent` and `paperNoiseEvent` bound the norms by $7\sqrt{d/n}$ and $4\sqrt{d/(kn)} + 4d/n$ — holds with probability at least $1 - 5/n$ assuming only $\delta \ge 1/n$ and $d \le n$. However, the proof silently invokes $d \ge 2\log(n)$ to absorb $\log(n)$ factors into $d$. For fixed small ambient dimension (such as $d = 1$) and large $n$, the $\sqrt{(\log n)/n}$ Gaussian norm tail is not bounded by $7\sqrt{d/n}$.
- **Formal Witness & Refutation**:
  - `Papers.arxiv_2206_02455.measureReal_paperGoodEvent_lt_small_dim` (`Papers/arxiv_2206_02455/KnownFlipUpper.lean`) constructs `(d, k, ℓ, δ) = (1, 1, 10^17, 1/8)` satisfying all stated hypotheses (`1 ≤ d ≤ n`, `1/n ≤ δ ≤ 1/2`, `8δk = 1`) where the probability of `paperGoodEvent` falls strictly below $1 - 5/n$.
  - `Papers.arxiv_2206_02455.not_lemma7_paperGoodEvent_small_dim` (`Papers/arxiv_2206_02455/KnownFlipUpper.lean`) provides a formal counterexample to the unguarded `paperGoodEvent` probability claim.
- **Formalization**: Keeping the explicit $\sqrt{\log n}$ and $\log n$ factors in `Papers.arxiv_2206_02455.empiricalGoodEvent` (`Papers/arxiv_2206_02455/KnownFlipUpperPrep.lean`) yields `Papers.arxiv_2206_02455.one_sub_div_le_measureReal_empiricalGoodEvent` (`Papers/arxiv_2206_02455/KnownFlipUpper.lean`) for all $1 \le d \le n$ without needing $d \ge 2\log n$, matching Lemma 11's $7\log(n)\psi$ bound (`signLoss_maxEigenvec_empBlockCov_le_of_empiricalGoodEvent`, `Papers/arxiv_2206_02455/KnownFlipUpper.lean`).

---

### Item 2 (Repairable): Unbounded-Signal Random-Gain Term in Theorem 1

- **Location**: Theorem 1 (Section 2, proof in Appendix B of `markov-estimation-neurips2022-camera-ready.tex`, `arXiv:2206.02455v3`). (Note also a minor subscript typo in the footnote to Theorem 1 writing $\|\theta\|_*$ for $\|\theta_*\|$.)
- **Issue**: Theorem 1 asserts an upper bound on $\mathbb{E}[\mathrm{loss}(\hat{\theta}_{\mathrm{cov}}, \theta_*)]$ for **every** $\theta_* \in \mathbb{R}^d$ without a linear-in-$\|\theta_*\|$ fluctuation term. In step `(b)` of the proof, the branch hypothesis $\|\theta_*\| \ge \beta(n,d,\delta)$ is inverted to upper bound $\|\theta_*\|^2 \le (\sqrt{d/n} + (\delta d/n)^{1/4})^2$, omitting the $20\sqrt{1/(64\delta n)}\|\theta_*\|$ fluctuation caused by random empirical block-sign gains $\frac{1}{\ell}\sum_{i=1}^\ell \overline{S}_i^2 - \xi_k$ whenever $k \ge 2$.
- **Formal Counterexample**: `Papers.arxiv_2206_02455.not_thm1_pcaEstimator_unbounded_norm` (`Papers/arxiv_2206_02455/KnownFlipUpperThm1.lean`) shows that for `(d, k, ℓ, δ) = (1, 2, 16, 1/16)` (`8δk = 1`, `1/n ≤ δ ≤ 1/2`), every universal constant `C` fails as `‖θ‖ → ∞`: the alternating sign pattern occurs with positive probability $(1/16)^{32}$, on which `blockSignGain = 0` and `pcaEstimator` scales as $O(1)$ while `thm1Rate` remains bounded by `2`, so the expected `signLoss` grows linearly in `‖θ‖`.
- **Formalization**:
  - `Papers.arxiv_2206_02455.thm1_pcaEstimator_expectation_general_le` (`Papers/arxiv_2206_02455/KnownFlipUpperThm1.lean`) proves the exact unconditional bound for all $\theta \in \mathbb{R}^d$ with the additional term $(5/2)\sqrt{1/(\delta n)}\|\theta\|$ when $\|\theta\| > \beta(n,d,\delta)$.
  - `Papers.arxiv_2206_02455.thm1_pcaEstimator_expectation_le` and `Papers.arxiv_2206_02455.thm1_pcaEstimator_highProb_le` (`Papers/arxiv_2206_02455/KnownFlipUpperThm1.lean`) establish the exact `thm1Rate` expectation and high-probability bounds whenever $\|\theta\| \le \sqrt{\delta d}$, which covers the entire low-separation regime $\|\theta\| \le \sqrt{\delta}$ for $d \ge 1$ and yields all minimax upper bounds (`localMinimaxRisk_le_lowDim`, `localMinimaxRisk_le_highDim`, `globalMinimaxRisk_le_betaRate`). For $k = 1$, `gainSecondMoment = 1` deterministically and no extra linear term appears (`integral_signLoss_pcaEstimator_one_le`, `Papers/arxiv_2206_02455/KnownFlipMinimax.lean`).

---

### Item 3 (Repairable): Genie Block Divisibility and Inter-Block Correlation in Theorem 2

- **Location**: Theorem 2 (Section 2, proof in Appendix B of `markov-estimation-neurips2022-camera-ready.tex`, `arXiv:2206.02455v3`).
- **Issue**: Appendix B divides $n$ into $\ell = n/k$ blocks assuming $k = \log(n)/\delta$ and $\ell$ are both integers, and assigns transition flip probability $(1 - \rho^k)/2$ between consecutive block averages (where adjacent boundary samples are separated by $1$ step rather than $k$, unless conditioned/regenerated).
- **Formal Resolution**: `Papers.arxiv_2206_02455.klDiv_gaussianMarkovMeasure_le_doeblin` (`Papers/arxiv_2206_02455/KnownFlipLowerThm2.lean`) avoids divisibility assumptions and adjacent-boundary coupling issues via an exact Doeblin regeneration decomposition of the Markov chain at rate $1 - 2\delta$. This directly yields the sharper log-free lower bound `Papers.arxiv_2206_02455.thm2_impossibility_lower_bound_logFree` as well as the stated Theorem 2 lower bounds `Papers.arxiv_2206_02455.thm2_impossibility_lower_bound` and `thm2_det_impossibility_lower_bound`.

---

### Item 4 (Repairable): Omitted $\delta \ge 1/n$ or Bounded-Mean Condition in Theorem 4

- **Location**: Theorem 4 (Section 3, proof in Appendix C of `markov-estimation-neurips2022-camera-ready.tex`, `arXiv:2206.02455v3`).
- **Issue**: The proof of Theorem 4 absorbs $\frac{8\log(2/\epsilon)}{3n}$ into $7\log(2/\epsilon)\sqrt{\delta/n}$ using the unstated hypothesis $\delta \ge 1/n$. When $0 < \delta < 1/n$ and $\|\theta_\sharp\|$ is large, a single flip event occurs with probability $\approx n\delta/2 \gg 8/n$, producing an error $\approx 1/n$ exceeding $16\log(n)\sqrt{\delta/n}$.
- **Formal Counterexample**: `Papers.arxiv_2206_02455.not_thm3_tiny_pos_delta_unbounded_mean` (`Papers/arxiv_2206_02455/FlipEstimation.lean`) constructs `m = 50000000` (`n = 2m = 10^8`), `d = 1`, `δ = 10^-14 < 1/n`, and `θ = θsharp = 10^17 • e₀`, proving that the literal error bound of Theorem 4 fails with probability exceeding $8/n$.
- **Formalization**:
  - `Papers.arxiv_2206_02455.thm3_flip_estimation_error` (`Papers/arxiv_2206_02455/FlipEstimation.lean`) proves Theorem 4's high-probability bound whenever $1/(2m) \le \delta \lor \delta = 0$ (and removes the $d \le n$ assumption).
  - `Papers.arxiv_2206_02455.thm3_flip_estimation_error_of_norm_le_two` and `Papers.arxiv_2206_02455.thm3_flip_estimation_error_simplified` (`Papers/arxiv_2206_02455/FlipEstimation.lean`) prove Theorem 4 unconditionally for **all** $\delta \in [0, 1]$ whenever $\|\theta_\sharp\| \le 2$ (covering all regimes needed by Algorithm 1 and Corollary 5).

---

### Item 5 (Not valid as stated Key Theorem): Falsity of Theorem 7 for Algorithm 1

- **Location**: Theorem 7 and Algorithm 1 (Section 4, proof in Appendix D of `markov-estimation-neurips2022-camera-ready.tex`, `arXiv:2206.02455v3`).
- **Nature of Refutation**: Under all standing and local hypotheses of Theorem 7 in the low-dimensional regime $d \le \frac{1}{64\lambda_\delta^2 \lambda_\theta^2 \log^2 n}\delta^4 n$, literal Algorithm 1 (`unknownFlipEstimator` / `unknownFlipEstimatorWith cB`) fails to achieve the piecewise upper bound of Theorem 7 for two independent structural reasons:
  1. **Step-C gain-normalization mismatch (`∀ cB : ℝ`)**: Step C of Algorithm 1 invokes `pcaEstimator` using the Step-B plug-in estimate $\hat{\delta}^{(B)}$ (`gainSecondMoment kC δB`) rather than the true $\delta$. In the proof in Appendix D, $\frac{1}{2}\delta \le \hat{\delta}^{(B)} \le 2\delta$ is used to bound the block-length variance $k_C \le k_*$, overlooking the systematic bias induced by normalizing $\lambda_{\max}(\hat{\Sigma}_{n,k_C}) - 1/k_C$ by $\xi_{k_C}(\hat{\delta}^{(B)})$ instead of $\xi_{k_C}(\delta)$. By `abs_gainSecondMoment_sub_ge_of_le`, $|\xi_{k_C}(\delta) - \xi_{k_C}(\hat{\delta}^{(B)})| \ge \frac{3}{8} k_C |\delta - \hat{\delta}^{(B)}|$, which shifts the estimated norm $\|\hat{\theta}^{(C)}\|$ by $\Omega(\|\theta_*\| k_C |\delta - \hat{\delta}^{(B)}|) = \Omega(\frac{1}{\delta\|\theta_*\|}\sqrt{\frac{d}{n}})$. Taking $d = 1$, $n = R^{16}$, $\delta = R^{-2}$, and $\|\theta_*\| = \sqrt{\delta} = R^{-1}$ yields $|\hat{\delta}^{(B)} - \delta| = \Omega(R^{-6})$ and estimation error $\Omega(R^{-5})$, strictly exceeding Theorem 7's claimed $O(\log n \cdot R^{-7})$ rate for **every** choice of Step-B stopping multiplier `cB : ℝ`, tuning constants `lamθ, lamδ ≥ 1`, sample-size threshold `N₀ : ℕ`, and rate constants `c₁, Cp ≥ 0`.
  2. **Premature stopping at Step B (`cB = 64`)**: Even ignoring Step C, the literal stopping threshold $\hat{\delta}^{(B)} \le 64 \lambda_\delta \lambda_\theta \frac{\log n}{\|\hat{\theta}^{(A)}\|^2}\sqrt{\frac{d}{n}}$ triggers too early inside the regime $t_{\mathrm{mid}} < \|\theta_*\| \le \sqrt{\delta}$ where $t_{\mathrm{mid}} = \sqrt{8\lambda_\delta\lambda_\theta\log n}\left(\frac{d}{\delta^2 n}\right)^{1/4}$: specifically, at $r = \frac{6}{5}\sqrt{8\lambda_\delta\lambda_\theta\log n}\,R^{-3}$ with $n = R^{16}, \delta = R^{-2}, d = 1$, the Step-A factor $\|\hat{\theta}^{(A)}\|^2 \approx \|\theta_*\|^2$ shrinks the denominator by enough that $2\delta$ remains below the `64`-scaled threshold, forcing Algorithm 1 to halt at Step B and return $\hat{\theta}^{(A)}$ with error $\Omega(\|\theta_*\|^{-1} n^{-1/2})$ rather than $O(\log n \cdot \|\theta_*\|^{-1}\sqrt{\delta/n})$. (In Appendix D, the proof asserts an inequality equivalent to $16 / \|\theta_*\|^2 \ge 2\delta$ in a direction that reverses whenever $\|\theta_*\|$ exceeds $\sqrt{8\lambda_\delta\lambda_\theta \log(n)\sqrt{d/n}/\delta}$ by a small constant factor.)
- **Formal Disproofs & Standing Non-Vacuity (Standard Lean Axioms Only)**:
  - `Papers.arxiv_2206_02455.thm6_standing_hypotheses_nonempty` (`Papers/arxiv_2206_02455/UnknownFlipDisproofPrep.lean`): proves joint satisfiability of all Theorem 7 standing hypotheses on genuine `EuclideanSpace ℝ (Fin 1)` models for any `λ_θ, λ_δ ≥ 1`.
  - `Papers.arxiv_2206_02455.not_thm6_stepC_mismatch` (`Papers/arxiv_2206_02455/UnknownFlipDisproof.lean`): refutes Theorem 7's low-dimensional bound for `unknownFlipEstimatorWith cB` uniformly over all `cB : ℝ`.
  - `Papers.arxiv_2206_02455.not_thm6_unknownFlipEstimator` (`Papers/arxiv_2206_02455/UnknownFlipDisproof.lean`): refutes Theorem 7's low-dimensional bound for literal Algorithm 1 (`unknownFlipEstimator`) uniformly over all `N₀ : ℕ`, `λ_θ, λ_δ ≥ 1`, and `c₁, C_p ≥ 0`.
  - `Papers.arxiv_2206_02455.not_thm6_literal_stepB_threshold` (`Papers/arxiv_2206_02455/UnknownFlipDisproof.lean`): refutes Theorem 7's low-dimensional bound in the intermediate regime $t_{\mathrm{mid}} < \|\theta_*\| \le \sqrt{\delta}$ via premature Step-B stopping for `cB = 64`.
- **Positive Results Formalized**:
  - `Papers.arxiv_2206_02455.unknownFlipEstimatorWith_mismatch_highProb_le` (`Papers/arxiv_2206_02455/UnknownFlipAlgorithm.lean`) proves the corrected high-probability upper bound making the Step-C gain-mismatch term, Step-C variance excess for $\|\theta_*\| > \sqrt{\delta d}$, and Step-B threshold transition terms explicit.
  - `Papers.arxiv_2206_02455.unknownFlipEstimator_highFlip_highProb_le` (`Papers/arxiv_2206_02455/UnknownFlipDisproof.lean`) proves that whenever $\delta$ is bounded away from zero ($1/32 \le \delta \le 1/2$), literal Algorithm 1 recovers Theorem 7's target rate up to $\sqrt{\lambda_\delta \lambda_\theta}$ and constant factors.
- **Downstream results not formalized (depend on refuted Theorem 7)**: None (no further formal definitions, lemmas, propositions, theorems, or corollaries appear after Theorem 7 in `markov-estimation-neurips2022-camera-ready.tex`; only Section 5 conclusion prose and numerical validation plots in the appendix follow).

## Source & Attribution

- **Title**: *Mean Estimation in High-Dimensional Binary Markov Gaussian Mixture Models*
- **Author(s)**: Yihan Zhang, Nir Weinberger
- **Copyright**: Copyright © 2022 Yihan Zhang, Nir Weinberger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.02455 (`arXiv:2206.02455`, pinned version `arXiv:2206.02455v3`); arXiv math.ST (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Refuted Key Results

Under all standing and local hypotheses of Theorem 7 (Section 4 of `markov-estimation-neurips2022-camera-ready.tex`, `arXiv:2206.02455v3`), the literal guarantee asserted for Algorithm 1 does not hold in the low-dimensional regime $d \le \frac{1}{64\lambda_\delta^2 \lambda_\theta^2 \log^2 n}\delta^4 n$. Formal standard-Lean-axioms refutations are verified in `Papers/arxiv_2206_02455/UnknownFlipDisproof.lean` (with standing-hypothesis non-vacuity witnessed in `Papers/arxiv_2206_02455/UnknownFlipDisproofPrep.lean` by `Papers.arxiv_2206_02455.thm6_standing_hypotheses_nonempty`, inhabiting `32 ≤ n`, `1 ≤ d`, `Even n`, `d ≤ n / max (4 * lamθ^2 * log^2 n) 16`, `1/n ≤ δ ≤ 1/2`, `d ≤ δ^4 * n / (64 * lamδ^2 * lamθ^2 * log^2 n)`, and `‖θ‖ = √δ` on genuine `EuclideanSpace ℝ (Fin 1)` models for every `lamθ, lamδ ≥ 1`) and detailed in [Formalization Notes](#formalization-notes):

- **Theorem 7 — Step-C gain-mismatch refutation (`∀ cB : ℝ`)**: `Papers.arxiv_2206_02455.not_thm6_stepC_mismatch` refutes Theorem 7's low-dimensional bound for `unknownFlipEstimatorWith cB` for every Step-B multiplier `cB : ℝ`, tuning parameters `lamθ, lamδ ≥ 1`, and constants `c₁, Cp ≥ 0`: plugging the mismatched estimate $\hat{\delta}^{(B)}$ into `gainSecondMoment kC δB` induces an estimation bias $\Omega(\|\theta_*\| k_C |\delta - \hat{\delta}^{(B)}|) = \Omega(\frac{1}{\delta\|\theta_*\|}\sqrt{\frac{d}{n}})$ exceeding the claimed bound at `d = 1`, `n = R^16`, `δ = R^-2`, `‖θ_*‖ = √δ = R^-1`.
- **Theorem 7 — Literal Algorithm 1 refutation (`cB = 64`)**: `Papers.arxiv_2206_02455.not_thm6_unknownFlipEstimator` refutes Theorem 7's low-dimensional bound for literal Algorithm 1 (`unknownFlipEstimator`) uniformly across all sample-size thresholds `N₀ : ℕ` and tuning constants `lamθ, lamδ ≥ 1`, `c₁, Cp ≥ 0`.
- **Theorem 7 — Premature Step-B stopping refutation (`cB = 64`)**: `Papers.arxiv_2206_02455.not_thm6_literal_stepB_threshold` proves that inside the intermediate regime $t_{\mathrm{mid}} < \|\theta_*\| \le \sqrt{\delta}$, literal Algorithm 1 halts at Step B with constant probability and returns $\hat{\theta}^{(A)}$ with error $\Omega(\|\theta_*\|^{-1} n^{-1/2})$ exceeding $O(\log n \cdot \|\theta_*\|^{-1}\sqrt{\delta/n})$.

In place of the refuted literal guarantee, `Papers.arxiv_2206_02455.unknownFlipEstimatorWith_mismatch_highProb_le` proves an honest high-probability upper bound explicitly tracking the Step-C gain-mismatch bias and Step-B threshold excess terms, and `Papers.arxiv_2206_02455.unknownFlipEstimator_highFlip_highProb_le` recovers Theorem 7's target rate up to $\sqrt{\lambda_\delta \lambda_\theta}$ factors whenever $1/32 \le \delta \le 1/2$.

Downstream results not formalized (depend on refuted Theorem 7): None (no further formal definitions, lemmas, propositions, theorems, or corollaries appear after Theorem 7 in `markov-estimation-neurips2022-camera-ready.tex`; only Section 5 conclusion prose and empirical validation plots in the appendix follow).

---

## Formalization Context

Four additional localized hypothesis/proof gaps in earlier sections are accompanied by concrete counterexamples and adjusted formulations (see [Formalization Notes](#formalization-notes) for full details):

1. **Lemma 10** (`Papers/arxiv_2206_02455/KnownFlipUpper.lean`): `not_lemma7_paperGoodEvent_small_dim` exhibits a `d = 1` counterexample to `paperGoodEvent` (whose proof omitted `d ≥ 2 log n`), paired with the corrected `empiricalGoodEvent` concentration bound (`one_sub_div_le_measureReal_empiricalGoodEvent`) holding for all `1 ≤ d ≤ n`.
2. **Theorem 1** (`Papers/arxiv_2206_02455/KnownFlipUpperThm1.lean`): `not_thm1_pcaEstimator_unbounded_norm` exhibits unbounded-`‖θ‖` failure of `pcaEstimator` when `k ≥ 2` (`(5/2) √(1/(δ n)) ‖θ‖` fluctuation), paired with the unconditional expectation bound `thm1_pcaEstimator_expectation_general_le` and the sharp `thm1Rate` upper bounds `thm1_pcaEstimator_expectation_le` and `thm1_pcaEstimator_highProb_le` for `‖θ‖ ≤ √(δ d)` (plus `k = 1` unconditionally).
3. **Theorem 2** (`Papers/arxiv_2206_02455/KnownFlipLowerThm2.lean`): Doeblin regeneration KL bound `klDiv_gaussianMarkovMeasure_le_doeblin` replaces Appendix B's `k ∣ n` divisibility assumption and yields both the log-free lower bound `thm2_impossibility_lower_bound_logFree` and the stated `1/√(log n)` rate `thm2_impossibility_lower_bound`.
4. **Theorem 4** (`Papers/arxiv_2206_02455/FlipEstimation.lean`): `not_thm3_tiny_pos_delta_unbounded_mean` refutes Theorem 4's literal bound when `0 < δ < 1/n` and `‖θ_♯‖` is unbounded, paired with repairs under `1/(2m) ≤ δ ∨ δ = 0` (`thm3_flip_estimation_error`) and unconditionally for `δ ∈ [0, 1]` when `‖θ_♯‖ ≤ 2` (`thm3_flip_estimation_error_of_norm_le_two`).

---

## Module Map

Root entry module: [`Papers/arxiv_2206_02455.lean`](Papers/arxiv_2206_02455/).

| Module | Paper Section / Result | Key Formalized Declarations (`Papers.arxiv_2206_02455`) |
| --- | --- | --- |
| [`Model.lean`](Papers/arxiv_2206_02455/Model.lean) | §1.1, §2 | `signVal`, `markovSignMeasure`, `gaussianMarkovMeasure`, `oneDimMarkovMeasure`, `signLoss`, `localMinimaxRisk`, `globalMinimaxRisk`, `betaRate` |
| [`Spectral.lean`](Papers/arxiv_2206_02455/Spectral.lean) | §2, §3; App. B (Lemma 9) | `blockSampleAvg`, `blockSignGain`, `gainSecondMoment`, `empBlockCov`, `popBlockCov`, `pcaEstimator`, `flipEstimator`, `variance_blockSignGain_sq_le`, `integral_one_sub_blockSignGain_sq_le` |
| [`KnownFlipUpperPrep.lean`](Papers/arxiv_2206_02455/KnownFlipUpperPrep.lean) | App. B (Lemma 10 moments) | `paperGoodEvent`, `empiricalGoodEvent`, `integral_abs_empGain_sub_le`, `integral_norm_empCross_le`, `integral_opNorm_empNoise_sub_le` |
| [`KnownFlipUpper.lean`](Papers/arxiv_2206_02455/KnownFlipUpper.lean) | App. B (Lemmas 10–11) | `one_sub_div_le_measureReal_empiricalGoodEvent`, `not_lemma7_paperGoodEvent_small_dim`, `psiRate`, `integral_abs_maxEigenval_empBlockCov_sub_le`, `integral_signLoss_maxEigenvec_empBlockCov_le`, `signLoss_maxEigenvec_empBlockCov_le_of_empiricalGoodEvent` |
| [`KnownFlipUpperThm1.lean`](Papers/arxiv_2206_02455/KnownFlipUpperThm1.lean) | §2 (Thm 1); App. B (Lemma 12) | `lem9_pcaEstimator_expectation_le`, `thm1Rate`, `thm1_pcaEstimator_expectation_general_le`, `thm1_pcaEstimator_expectation_le`, `thm1_pcaEstimator_highProb_le`, `not_thm1_pcaEstimator_unbounded_norm` |
| [`FlipRandomization.lean`](Papers/arxiv_2206_02455/FlipRandomization.lean) | §1.2, §2 (monotonicity & GLM) | `flipRandomizationKernel`, `localMinimaxRisk_mono_flip`, `globalMinimaxRisk_mono_flip`, `glm_localMinimaxRisk_le`, `globalMinimaxRisk_zero_le` |
| [`KnownFlipMinimax.lean`](Papers/arxiv_2206_02455/KnownFlipMinimax.lean) | §1.3, §2 (minimax upper bounds) | `integral_signLoss_pcaEstimator_one_le`, `localMinimaxRisk_le_lowDim`, `localMinimaxRisk_le_highDim`, `remark1_localMinimaxRisk_le_glm`, `globalMinimaxRisk_le_betaRate`, `globalMinimaxRisk_one_le_betaRate` |
| [`KnownFlipLowerPrep.lean`](Papers/arxiv_2206_02455/KnownFlipLowerPrep.lean) | App. B (Lemmas 13–16) | `lem10_markovTailProb_ratio_bounds`, `lem11_klDiv_le_pi_marginals_add_log`, `lem11_change_of_measure_klDiv`, `lem12_chiSqDiv_balancedGaussianMixture_le`, `lem13_projective_spherical_code` |
| [`KnownFlipLowerThm2.lean`](Papers/arxiv_2206_02455/KnownFlipLowerThm2.lean) | §2 (Thm 2); App. B | `klDiv_gaussianMarkovMeasure_le_doeblin`, `thm2LocalRate`, `thm2_impossibility_lower_bound_logFree`, `thm2_impossibility_lower_bound`, `thm2_det_impossibility_lower_bound` |
| [`FlipEstimation.lean`](Papers/arxiv_2206_02455/FlipEstimation.lean) | §3 (Thm 4 & Cor 5) | `thm3_flip_estimation_error`, `thm3_flip_estimation_error_of_norm_le_two`, `thm3_flip_estimation_error_simplified`, `not_thm3_tiny_pos_delta_unbounded_mean`, `cor4_flip_estimation_known_mean_oneDim`, `cor4_flip_estimation_known_mean` |
| [`FlipLowerBound.lean`](Papers/arxiv_2206_02455/FlipLowerBound.lean) | §3 (Prop 6); App. C (Lemma 17) | `lem14_tv_bound_flip_estimation`, `prop5_impossibility_flip_estimation`, `prop5_impossibility_flip_estimation_det` |
| [`SampleSplitting.lean`](Papers/arxiv_2206_02455/SampleSplitting.lean) | §4 (Algorithm 1 sample blocks) | `sampleBlockA`, `sampleBlockB`, `sampleBlockCRaw`, `sampleBlockC`, `threeStage_signInvariant_prob_mul_le`, `threeStage_signInvariant_prob_sub_le` |
| [`UnknownFlipAlgorithm.lean`](Papers/arxiv_2206_02455/UnknownFlipAlgorithm.lean) | §4 (Algorithm 1) & App. D | `stepCBlockLen`, `stepCBlockCount`, `stepCEstimatorRaw`, `unknownFlipEstimatorWith`, `unknownFlipEstimator`, `continuous_gainSecondMoment`, `unknownFlipEstimatorWith_mismatch_highProb_le` |
| [`UnknownFlipDisproofPrep.lean`](Papers/arxiv_2206_02455/UnknownFlipDisproofPrep.lean) | §4 (Thm 7 non-vacuity & 1D toolkit) | `thm6_standing_hypotheses_nonempty`, `unitVec1`, `oneDimYA`, `oneDimYB`, `oneDimCross`, `signPairAvg`, `θAfn1`, `δBfn1` |
| [`UnknownFlipDisproof.lean`](Papers/arxiv_2206_02455/UnknownFlipDisproof.lean) | §4 (Thm 7 recovery & disproofs) | `unknownFlipEstimator_highFlip_highProb_le`, `not_thm6_stepC_mismatch`, `not_thm6_unknownFlipEstimator`, `not_thm6_literal_stepB_threshold` |

---

## Figures and Numerical Validation Notes

`markov-estimation-neurips2022-camera-ready.tex` includes schematic figures illustrating the phase-transition rate regimes and the block-averaging PCA estimator (whose regime boundaries and estimator definitions are formalized in `Model.lean`, `Spectral.lean`, `KnownFlipMinimax.lean`, and `KnownFlipLowerThm2.lean`) as well as empirical simulation plots in the numerical validation appendix (omitted as numerical experiment plots).

---

## Verification

Every module in `Papers.arxiv_2206_02455` builds cleanly with zero `sorry`s and depends strictly on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
