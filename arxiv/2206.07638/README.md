# Formalization of `arXiv:2206.07638`

Formalization in Lean 4 of *"Asynchronous SGD Beats Minibatch SGD Under Arbitrary Delays"*
(`arXiv:2206.07638`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) strictly inside `namespace Papers.arxiv_2206_07638`.

## Source & Attribution

- **Title**: *Asynchronous SGD Beats Minibatch SGD Under Arbitrary Delays*
- **Author(s)**: Konstantin Mishchenko, Francis Bach, Mathieu Even, Blake Woodworth
- **Copyright**: Copyright © 2022 Konstantin Mishchenko, Francis Bach, Mathieu Even, Blake Woodworth (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.07638 (`arXiv:2206.07638`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized manuscript**: Read against `submission.tex`
  (camera-ready manuscript, `\usepackage[final]{neurips_2022}`) and `asy_sgd.tex` in the same
  source tarball (`main.tex` in that archive is an earlier incomplete draft).
- **General real Hilbert space `E`**: All algorithmic models and convergence theorems are stated
  for an arbitrary real Hilbert space `E` (`[NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]`) with no separability or
  finite-dimensionality assumptions, instantiated concretely in `QuadraticWitness.lean`,
  `StronglyConvexLower.lean`, `InitialDistanceCounterexample.lean`, and
  `HeterogeneousCounterexample.lean` on `EuclideanSpace ℝ (Fin 2)` equipped with
  `Measure.infinitePi`.
- **Three repaired source discrepancies**: Three typos in `submission.tex` (sign typo `-μ` in the strongly
  convex iterate weight on line 1039, missing expectation `𝔼[...]` on the left-hand side of
  Lemma 11 on line 1245, and linear `B` instead of `B^2` in `𝔼‖x_0 - x^*‖^2 ≤ B` on line 422)
  are documented in [Formalization Notes](#formalization-notes) with compiling counterexamples and sharp proved
  versions. Note also that `hetero_term_bound` proves Lemma 11 directly for the paper's
  `1 / (4 M L)` stepsize rule (with right-hand constants adjusted accordingly), while
  `hetero_term_bound_of_le` proves the sharper line-1271 bound when `γ_max ≤ 1 / (8 M L)`.

## Source-to-Module Mapping

| Source Reference (`submission.tex` / `asy_sgd.tex`) | Lean Module | Key Declarations (`Papers.arxiv_2206_07638`) |
| :--- | :--- | :--- |
| §1.2 (`\eqref{eq:async-vs-minibatch-T}`), §3 (line 353) | [LipschitzLosses.lean](Papers/arxiv_2206_07638/LipschitzLosses.lean) | `asyncSteps`, `minibatchSteps`, `minibatchSteps_mul_le_asyncSteps`, `harmonic_mean_worker_speedup` |
| §1.5, Alg. 1, App. B.2 Lemma 10 | [Defs.lean](Papers/arxiv_2206_07638/Defs.lean) | `extWorker`, `prevIter`, `nextIter`, `workerDelay`, `iterDelay`, `truncDelay`, `hatStepSize`, `sum_worker_delay_product_eq` |
| §2 (`\eqref{eq:def-xhat}`), Lemma 1, §5 | [VirtualIterates.lean](Papers/arxiv_2206_07638/VirtualIterates.lean) | `asyncSGDIter`, `virtualIter`, `asyncSGDIter_sub_virtualIter`, `heteroAsyncSGDIter`, `heteroVirtualIter`, `heteroAsyncSGDIter_sub_heteroVirtualIter` |
| §4 Assump. 1, §5 Assump. 2 | [Stochastic.lean](Papers/arxiv_2206_07638/Stochastic.lean) | `IsDelayIndependent`, `HasBoundedHeterogeneity`, `HeteroAsyncSGDModel`, `indepFun_integral_comp_eq`, `indepFun_evalIterOnSlots_pair_xi` |
| Conditional moments & `L²` integrability | [StochasticMoments.lean](Papers/arxiv_2206_07638/StochasticMoments.lean) | `HeteroAsyncSGDModel.x_memLp`, `xHat_memLp`, `integral_inner_g_eq`, `integral_norm_g_sq_le` |
| App. E Lemma 9 | [ResidualMoments.lean](Papers/arxiv_2206_07638/ResidualMoments.lean) | `expect_norm_heteroAsyncSGDIter_sub_virtualIter_sq_le` |
| Homogeneous model & App. B Lemma 2 | [AsyncModel.lean](Papers/arxiv_2206_07638/AsyncModel.lean) | `AsyncSGDModel`, `expect_norm_asyncSGDIter_sub_virtualIter_sq_le` |
| Non-degenerate intended-domain witness | [QuadraticWitness.lean](Papers/arxiv_2206_07638/QuadraticWitness.lean) | `quadObj`, `exists_quadratic_asyncSGD_witness` |
| §3 Theorem 1 & Theorem 2 | [LipschitzLosses.lean](Papers/arxiv_2206_07638/LipschitzLosses.lean) | `convex_lipschitz_suboptimality_le`, `smooth_lipschitz_avg_grad_sq_le` |
| §4 Theorem 3.1, App. D.1 Lemmas 3–4 | [SmoothConvex.lean](Papers/arxiv_2206_07638/SmoothConvex.lean) | `smoothConvexStepRule`, `convexWeightedAvg`, `smooth_convex_zeta_bound`, `smooth_convex_stepsize_lower_bound`, `smooth_convex_suboptimality_le` |
| Exponential weights & weighted Lemma 2 | [WeightedResidual.lean](Papers/arxiv_2206_07638/WeightedResidual.lean) | `hatWeight`, `stronglyConvexStepMax`, `stronglyConvexStepRule`, `AsyncSGDModel.integral_mul_norm_sub_virtualIter_sq_le` |
| App. D.2 Lemma 5 | [StronglyConvexDistance.lean](Papers/arxiv_2206_07638/StronglyConvexDistance.lean) | `strongly_convex_distance_term_le` |
| App. D.2 Lemma 6 & `-μ` counterexample | [StronglyConvexLower.lean](Papers/arxiv_2206_07638/StronglyConvexLower.lean) | `strongly_convex_gammaP_lower_bound`, `not_gammaP_lower_bound_of_neg_exp` |
| §4 Theorem 3.2 | [SmoothStronglyConvex.lean](Papers/arxiv_2206_07638/SmoothStronglyConvex.lean) | `stronglyConvexWeightedAvg`, `smooth_strongly_convex_suboptimality_le` |
| §4 Theorem 3 (, line 422) `B` vs. `B^2` counterexample | [InitialDistanceCounterexample.lean](Papers/arxiv_2206_07638/InitialDistanceCounterexample.lean) | `not_smooth_convex_suboptimality_of_linear_B`, `not_smooth_strongly_convex_suboptimality_of_linear_B` |
| Smooth virtual descent & categorical random output | [SmoothDescent.lean](Papers/arxiv_2206_07638/SmoothDescent.lean) | `weightedGradSq`, `randomWeightedOutput`, `HeteroAsyncSGDModel.expect_smooth_xHat_succ_sub_le`, `integral_randomWeightedOutput_grad_sq_eq` |
| §4 Theorem 3.3, App. D.3 Lemmas 7–8 | [SmoothNonConvex.lean](Papers/arxiv_2206_07638/SmoothNonConvex.lean) | `nonConvexStepRule`, `smooth_nonconvex_term_bound`, `smooth_nonconvex_stepsize_lower_bound`, `smooth_nonconvex_grad_sq_le`, `smooth_nonconvex_random_output_grad_sq_le` |
| §5 Theorem 4, App. E Lemma 11 | [Heterogeneous.lean](Papers/arxiv_2206_07638/Heterogeneous.lean) | `heteroStepRule`, `hetero_stepsize_lower_bound`, `hetero_term_bound`, `hetero_term_bound_of_le`, `hetero_nonconvex_grad_sq_le`, `hetero_nonconvex_random_output_grad_sq_le` |
| App. E Lemma 11 un-averaged counterexample | [HeterogeneousCounterexample.lean](Papers/arxiv_2206_07638/HeterogeneousCounterexample.lean) | `not_hetero_term_bound_deterministic` |
| Root export module | [../arxiv-2206.07638.lean](Papers/arxiv_2206_07638/) | Imports all 18 leaf modules above |

## Formalization Notes

Formalized against `submission.tex` (`arXiv:2206.07638`,
camera-ready manuscript, `\usepackage[final]{neurips_2022}`). The tarball also contains an earlier
draft `main.tex`; line numbers below refer to `submission.tex`.

### 1. Strongly Convex Iterate Weight Sign in Appendix D.2 (`submission.tex`, line 1039)

- **Source location**: `submission.tex`, Appendix D.2, line 1039, in the proof of Theorem 3.2
  (.).
- **Discrepancy**: Line 1039 prints the iterate weight as
  $\hat{P}_k \coloneqq \exp\bigl(-\mu \sum_{j=1}^k \hat{\gamma}_j\bigr)$ with a minus sign in the
  exponent, whereas lines 918, 927, and 998 of Appendix D.2 (and lines 1041 and 1045 immediately
  below, where $\hat{P}_k$ telescopes $(1 - \mu \hat{\gamma}_k)\hat{P}_k - \hat{P}_{k-1} \le 0$
  and grows exponentially with $k$) require the positive exponent
  $\hat{P}_k = \exp\bigl(r \sum_{j=1}^k \hat{\gamma}_j\bigr)$ (for $r = \mu/2$, or $r = \mu$ for
  $(1 - \mu \hat{\gamma}_k) \le \exp(-\mu \hat{\gamma}_k)$). In addition, moving from line 1030 to
  line 1035 replaces $-\mu \hat{\gamma}_k \|\mathbf{x}_k - \mathbf{x}^*\|^2$ by
  $(1 - \mu \hat{\gamma}_k) \|\hat{\mathbf{x}}_k - \mathbf{x}^*\|^2$ without the Young-inequality
  factor $1/2$ in $\|\mathbf{x}_k - \mathbf{x}^*\|^2$, whereas
  $\|\hat{\mathbf{x}}_k - \mathbf{x}^*\|^2 \le 2\|\mathbf{x}_k - \mathbf{x}^*\|^2 + 2\|\mathbf{x}_k - \hat{\mathbf{x}}_k\|^2$
  gives $-\frac{\mu}{2} \hat{\gamma}_k \|\hat{\mathbf{x}}_k - \mathbf{x}^*\|^2$ and therefore
  forces the positive exponent $r = \mu / 2$. With the negative exponent $-\mu$, $\hat{P}_k \le 1$,
  so Lemma 6 (, line 959) does not hold as stated.
- **Formal counterexample**: `Papers.arxiv_2206_07638.not_gammaP_lower_bound_of_neg_exp` in
  [StronglyConvexLower.lean](Papers/arxiv_2206_07638/StronglyConvexLower.lean) constructs an explicit non-degenerate
  `AsyncSGDModel` via `exists_quadratic_asyncSGD_witness` on `EuclideanSpace ℝ (Fin 2)` with
  $M = 2$, $L = \mu = 1$, $\sigma = 1$, $K = 200000$, and $B = e^{60}$, on which
  $\sum_{k=1}^K \hat{\gamma}_k \hat{P}_k^{(-)}$ is strictly smaller than the lower bound of
  Lemma 6 for every sample path $\omega$.
- **Repaired formalization**: `hatWeight` in [WeightedResidual.lean](Papers/arxiv_2206_07638/WeightedResidual.lean),
  `strongly_convex_distance_term_le` in [StronglyConvexDistance.lean](Papers/arxiv_2206_07638/StronglyConvexDistance.lean),
  `strongly_convex_gammaP_lower_bound` in [StronglyConvexLower.lean](Papers/arxiv_2206_07638/StronglyConvexLower.lean),
  and `smooth_strongly_convex_suboptimality_le` in [SmoothStronglyConvex.lean](Papers/arxiv_2206_07638/SmoothStronglyConvex.lean)
  use the positive-exponent weight `hatWeight r γHat k = Real.exp (r * ∑ j ∈ Finset.Icc 1 k, γHat j)`
  with $r = \mu / 2$, proving Lemma 5, Lemma 6, and Theorem 3.2 cleanly under standard Lean
  axioms.

### 2. Omitted Expectation on Left-Hand Side of Lemma 11 (`submission.tex`, line 1245)

- **Source location**: `submission.tex`, Appendix E, Lemma 11,
  line 1245.
- **Discrepancy**: Line 1245 omits the expectation $\mathbb{E}[\cdot]$ on the left-hand side of the
  displayed inequality:
  $$8L^2 \sum_{k=1}^K \hat{\gamma}_k \|\mathbf{x}_k - \hat{\mathbf{x}}_k\|^2 \le \mathbb{E}[\dots].$$
  In the proof on lines 1251–1270, the expectation is present on the left-hand side (`𝔼[8 L^2 ...]`),
  as needed because an individual sample path of unbiased bounded-variance noise can realize a
  large residual exceeding the expected bound on the right-hand side. (Line 1271 in the proof of
  Lemma 11 also temporarily invokes $\gamma_k \le 1/(8ML)$ while Theorem 4 on line 543 uses
  $1/(4ML)$; this difference only adjusts the numerical constants on the right-hand side of
  Lemma 11.)
- **Formal counterexample**: `Papers.arxiv_2206_07638.not_hetero_term_bound_deterministic` in
  [HeterogeneousCounterexample.lean](Papers/arxiv_2206_07638/HeterogeneousCounterexample.lean) constructs an explicit
  non-degenerate `HeteroAsyncSGDModel` on `EuclideanSpace ℝ (Fin 2)` with $M = K = 2$, $L = 1$,
  $\sigma = 1$, $\zeta = 1$, $\Delta = 1/2$, objective $F(x) = \|x\|^2 / 2$, and zero-mean
  unit-variance skewed noise taking value $+100$ with probability $1/10001$ and $-1/100$ with
  probability $10000/10001$, exhibiting a sample path $\omega_0$ where the un-averaged left-hand
  side strictly exceeds the expected upper bound of Lemma 11.
- **Repaired formalization**: `hetero_term_bound` and `hetero_term_bound_of_le` in
  [Heterogeneous.lean](Papers/arxiv_2206_07638/Heterogeneous.lean) restore the outer expectation `∫ ω, ... ∂P` on the
  left-hand side, proving Lemma 11 both for the paper's exact $1/(4ML)$ stepsize rule
  (`hetero_term_bound`) and in the sharper $1/(8ML)$ form (`hetero_term_bound_of_le`), and
  deducing Theorem 4 (`hetero_nonconvex_grad_sq_le` and
  `hetero_nonconvex_random_output_grad_sq_le`).

### 3. Initial Distance Variance Exponent in Theorem 3 (`submission.tex`, line 422)

- **Source location**: `submission.tex`, Section 4, Theorem 3,
  line 422.
- **Discrepancy**: Line 422 prints the initial-distance condition as
  $B \ge \mathbb{E}\|\mathbf{x}_0 - \mathbf{x}^*\|^2$, whereas Section 1.5 (line 209,
  $B \ge \|\mathbf{x}_0 - \mathbf{x}^*\|$) and the proofs of Lemma 3 and Theorem 3.1–3.2 in
  Appendix D.1–D.2 (lines 757, 864, 868, 882, 952, 1057) all use the squared bound
  $\mathbb{E}\|\mathbf{x}_0 - \mathbf{x}^*\|^2 \le B^2$. When $0 < B < 1$,
  $\mathbb{E}\|\mathbf{x}_0 - \mathbf{x}^*\|^2 = B$ satisfies the literal line-422 hypothesis while
  yielding initial suboptimality $\Theta(B)$, whereas the conclusions of Theorem 3.1 (line 428) and
  Theorem 3.2 (line 440) scale as $O(B^2)$ for small $B$.
- **Formal counterexamples**: `not_smooth_convex_suboptimality_of_linear_B` and
  `not_smooth_strongly_convex_suboptimality_of_linear_B` in
  [InitialDistanceCounterexample.lean](Papers/arxiv_2206_07638/InitialDistanceCounterexample.lean) construct explicit
  non-degenerate `AsyncSGDModel` instances on `EuclideanSpace ℝ (Fin 2)` with $F(x) = \|x\|^2 / 2$,
  $L = \mu = 1$, $M = 2$, $K \in \{2, 6\}$, $\mathbf{x}_0 = \sqrt{B}\,\mathbf{e}_0$
  ($\mathbb{E}\|\mathbf{x}_0 - \mathbf{x}^*\|^2 = B \le B$), and orthogonal Rademacher noise
  ($\sigma = B$ for Theorem 3.1, $\sigma = B^2$ for Theorem 3.2), showing that for arbitrary fixed
  constants $c_1$ (or $c_2$ and $c_3 > 0$), choosing sufficiently small $B \in (0, 1)$ violates the
  literal line-428 and line-440 bounds.
- **Repaired formalization**: `smooth_convex_zeta_bound` and `smooth_convex_suboptimality_le` in
  [SmoothConvex.lean](Papers/arxiv_2206_07638/SmoothConvex.lean) and `smooth_strongly_convex_suboptimality_le` in
  [SmoothStronglyConvex.lean](Papers/arxiv_2206_07638/SmoothStronglyConvex.lean) assume the squared initial-distance bound
  `∫ ω, ‖S.x₀ ω - xStar‖ ^ 2 ∂P ≤ B ^ 2` matching Appendix D.1–D.2.
