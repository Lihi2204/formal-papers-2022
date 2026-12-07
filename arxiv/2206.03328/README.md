# Formalization of *Concentration bounds for SSP Q-learning for average cost MDPs* (`arXiv:2206.03328v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, operators, lemmas, and theorems in Shaan Ul Haque and Vivek S. Borkar, *"Concentration bounds for SSP Q-learning for average cost MDPs"* (`arXiv:2206.03328v2`).

## Formalization Notes

- **Paper**: *Concentration bounds for SSP Q-learning for average cost MDPs*
- **Authors**: Shaan Ul Haque and Vivek S. Borkar
- **Source Version**: `arXiv:2206.03328v2` (`main.tex`, compiled lines 1–473)

All five items below concern mathematical statements or displayed formulas in the compiled source (`main.tex` lines 1–473). Each item is accompanied by a compiling counterexample on canonical carriers (`ProbabilityTheory.WeightedSupFun`, `Matrix.IsUnichain`, `MeasureTheory.IsMartingaleDifference`, `ProbabilityTheory.IsUnichainMDP`, and `Papers.arxiv_2206_03328.CoupledMarkovSA`) in `Papers/arxiv-2206.03328/Counterexamples.lean` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Curve-Restricted vs. Global Lipschitz Continuity of `f` in Theorem 1(b)

- **Compiled Location**: Section III, equation (8) (`main.tex` lines 198–201); Theorem 1(b) (`main.tex` lines 238–248); Section IV-B (`main.tex` line 414).
- **Note**: Section III (lines 198–201) assumes Lipschitz continuity of `f` only along the fixed-point curve `x^*(·)`:
  \[
    \lvert f(x^*(\lambda_1)) - f(x^*(\lambda_2)) \rvert \le L_4 \lVert x^*(\lambda_1) - x^*(\lambda_2) \rVert \qquad \forall\, \lambda_1, \lambda_2 \in \mathbb{R}.
  \]
  In the proof of Theorem 1(b) in Section IV-B (`main.tex` line 414), however, the tracking perturbation `\xi_m = f(x_m) - f(x^*(\lambda_m))` is bounded via `|\xi_m| \le L_4 \lVert x_m - x^*(\lambda_m) \rVert` at off-curve iterates `x_m`. Restricting the Lipschitz hypothesis to the one-dimensional image `x^*(\mathbb{R})` leaves `f` unconstrained off that curve (when `d \ge 2`), allowing `f(x_m)` to remain bounded away from `f(x^*(\lambda_m))` even as `x_m \to x^*(\lambda_m)`. Note that in the SSP Q-learning application (`f(Q) = \min_u Q(i_0, u)`, `main.tex` line 146), `f` is globally Lipschitz on the entire weighted supremum space (`abs_sspSlowDrift_sub_le` in `Papers/arxiv-2206.03328/SSPQlearning.lean`).
- **Counterexample**: `Papers.arxiv_2206_03328.counterexample_curve_only_f_lip` constructs a two-dimensional coupled system on `WeightedSupFun (Fin 2) (unitSupWeight (Fin 2))` satisfying curve-restricted Lipschitz continuity (`L_4 = 1`), `f(x^*(0)) = 0`, and constant negative slope `-1`, yet with `x_0 = (0, 1)` and `f(x) = x(0) + 10 \cdot \mathbf{1}_{x(1) \ne 0}`, the slow iterate satisfies `\lambda_n = 2` for all `n \ge 1`, giving a counterexample to Theorem 1(b) around `\beta = 0` for every choice of `(c_1, c_2, c_3, c_4, c_5, D, N')` with `c_4 > 0` and `D > 0`.
- **Formalization Repair**: `CoupledMarkovSA.hf_lip` (`Papers/arxiv-2206.03328/Model.lean`) states global Lipschitz continuity `\lvert f(x) - f(y) \rvert \le L_4 \lVert x - y \rVert` for all `x, y`.

---

### 2. Root Existence and Oriented Two-Sided Negative Slope Bounds for `\lambda \mapsto f(x^*(\lambda))`

- **Compiled Location**: Section III (`main.tex` line 193); Theorem 1(b) (`main.tex` lines 238–248); Section IV-B (`main.tex` lines 387–394).
- **Note**: Section III (`main.tex` line 193) assumes that `F` is concave, piecewise linear, and decreasing in `\lambda`, without introducing the target root `\beta \in [-g, g]` (`f(x^*(\beta)) = 0`) or assuming strictly negative two-sided slope bounds `0 < L_5 \le L_6` on `\lambda \mapsto f(x^*(\lambda))`. Section IV-B (`main.tex` lines 387–394) invokes both properties as consequences of piecewise-linear concavity and writes the unoriented display
  \[
    -L_6 (\lambda_1 - \lambda_2) \le f(x^*(\lambda_1)) - f(x^*(\lambda_2)) \le -L_5 (\lambda_1 - \lambda_2)
  \]
  without specifying `\lambda_1 \ge \lambda_2` (for `\lambda_1 < \lambda_2` with `L_5 < L_6`, multiplication by `\lambda_1 - \lambda_2 < 0` reverses the two inequalities). In the SSP Q-learning setting under a proper unichain MDP, all of these properties hold with `\beta` equal to the optimal average cost, `L_5 = 1`, and `L_6 = \max_d h_d(i_0)` (`sspVStar_optimalAverageCost_i₀` and `sspVStar_i₀_sub_bounds` in `Papers/arxiv-2206.03328/SSPBellman.lean`).
- **Counterexample**: `Papers.arxiv_2206_03328.not_forall_two_sided_slope_without_order`, `Papers.arxiv_2206_03328.counterexample_no_strict_negative_slope`, and `Papers.arxiv_2206_03328.counterexample_missing_root_and_slope` show (a) that the concave piecewise-linear strictly decreasing function `h(\lambda) = \min(-\lambda, -2\lambda)` satisfies the oriented bound for `\lambda_1 \ge \lambda_2` with `L_5 = 1, L_6 = 2` yet violates the unoriented two-sided display for every `0 < L_5 \le L_6`, and (b) that a coupled system with concave affine strictly decreasing `F(x, i, \lambda) = -\lambda` and globally Lipschitz `f(x) = 1` drives `\lambda_n = 2` eventually, giving a counterexample to Theorem 1(b) around every `\beta \in (-2, 2)`.
- **Formalization Repair**: `CoupledMarkovSA` (`Papers/arxiv-2206.03328/Model.lean`) includes `β`, `hβ_mem : β ∈ Set.Icc (-g) g`, `hf_root : f (xStar β) = 0`, `hL₅ : 0 < L₅`, `hL₅₆ : L₅ ≤ L₆`, and the oriented slope conditions `hf_slope_ge` (`β ≤ lam`) and `hf_slope_le` (`lam ≤ β`).

---

### 3. Essential Boundedness of `x_N` for Deterministic Constants in Theorems 1(a) and 2

- **Compiled Location**: Section III, Theorem 1(a) (`main.tex` lines 228–236); Section IV-A, Theorem 2 (`main.tex` lines 289–300).
- **Note**: Theorems 1(a) and 2 state that there exist finite deterministic constants `c_1, c_2, D > 0` (and `c_3 > 0`) and scalar threshold `C = e^{\kappa(d)(K_0(1 + \lVert x_N \rVert + K/(1 - \alpha)) + c_2)}`, depending on `\lVert x_N \rVert`, under which exponential concentration holds unconditionally across all `\delta > 0`. When the initial iterate `x_0` is an unbounded random vector so that `x_N` is not essentially bounded (`¬ MemLp (fastIter threshold) ∞ μ`), `\lVert x_N \rVert` is a non-bounded random variable rather than a finite scalar, and heavy tails of `\lVert x_N \rVert` can produce polynomial rather than sub-exponential deviation tails for `\lVert x_{N+1} - z_{N+1} \rVert` and `\lVert x_{N+1} - x^*(\lambda_{N+1}) \rVert`.
- **Counterexample**: `Papers.arxiv_2206_03328.counterexample_unbounded_xN_refutes_deterministic_constants` constructs a stochastic `CoupledMarkovSA` instance on a geometric-coin probability space satisfying all fields of `CoupledMarkovSA` with `¬ MemLp (sys.fastIter sys.threshold) ∞ sys.μ`, and proves that no deterministic scalar constants `(c_1, c_2, D, \text{norm\_det})` (or `(c_1, c_2, c_3, D, \text{norm\_det})`) with `D > 0` can satisfy the tail bounds of Theorem 2 or Theorem 1(a).
- **Formalization Repair**: `CoupledMarkovSA.normXThreshold` (`Papers/arxiv-2206.03328/Model.lean`) defines `\lVert x_N \rVert_{L^\infty(\mu)} := lpNorm (sys.fastIter sys.threshold) ∞ sys.μ`, and `chandak_th` (`MarkovConcentration.lean`) and `shaan_th` (`MainTheorem.lean`) assume `MemLp (sys.fastIter sys.threshold) ∞ sys.μ`, with unconditional corollaries `shaan_th_of_memLp_init` (for `L^\infty` initial data) and `shaan_th_of_const_init` (for deterministic initial data `(x_0, \lambda_0)`).

---

### 4. Lipschitz Constant `L_x` in Lemma 2 Under General Concave Decreasing `\lambda`-Dependence

- **Compiled Location**: Section IV-A, Lemma 2 and proof (`main.tex` lines 308–329).
- **Note**: Lemma 2 states `\lVert x^*(\lambda_{n+1}) - x^*(\lambda_n) \rVert \le L_x \lvert \lambda_{n+1} - \lambda_n \rvert`. Its proof (`main.tex` lines 318–329) substitutes `F(x^*(\lambda_n), i, \lambda_n) - F(x^*(\lambda_{n+1}), i, \lambda_{n+1}) = F(x^*(\lambda_n), i, \lambda_{n+1}) - F(x^*(\lambda_{n+1}), i, \lambda_{n+1}) + e_i (\lambda_{n+1} - \lambda_n)` (specific to unit affine shifts in `\lambda`) and concludes `L_x = \lVert \pi \rVert / (1 - \alpha)` (`\lVert \sum_i \pi(i) e_i \rVert / (1 - \alpha)`). Under Section III's general hypothesis that `F` is concave piecewise linear and decreasing in `\lambda`, the `\lambda`-Lipschitz constant `L_\lambda` of `F` need not be bounded by `1`.
- **Counterexample**: `Papers.arxiv_2206_03328.counterexample_lemma2_non_unit_shift` constructs a `CoupledMarkovSA` system with `0 < \alpha = 1/4 < 1` and concave affine strictly decreasing `F(x, i, \lambda) = -2\lambda`, for which `\lVert x^*(\lambda_1) - x^*(\lambda_0) \rVert` strictly exceeds `(\lVert \sum_i \pi_w(i) \mathbf{1} \rVert / (1 - \alpha)) \lvert \lambda_1 - \lambda_0 \rvert`.
- **Formalization Repair**: `CoupledMarkovSA` records `\lambda`-Lipschitz continuity `hF_lip_lam` with constant `L_lam`, and `MainTheorem.lean` proves both the general bound `norm_xStar_sub_le` / `norm_xStar_slowIter_succ_sub_le` with `L_x = L_lam / (1 - α)` and the affine unit-shift specialization `norm_xStar_sub_le_of_unit_shift` with `\lVert \sum_i \pi_w(i) e_i \rVert / (1 - \alpha)`.

---

### 5. Off-Visited Retention Term in the Rewritten Asynchronous SSP Drift `F^{i,u}`

- **Compiled Location**: Section II-B (`main.tex` lines 129–130, 137, 143–144) and Section III (fixed-point equation, `main.tex` line 189).
- **Note**: The asynchronous SSP Q-learning recursion (`main.tex` lines 129–130) updates only the visited state-action coordinate `(X_n, Z_n)` and leaves `Q_{n+1}(i, u) = Q_n(i, u)` whenever `(X_n, Z_n) \ne (i, u)`. When rewritten in stochastic-approximation form `Q_{n+1}(i, u) = Q_n(i, u) + a(n)[F^{i,u}(Q_n, (X_n, Z_n), \lambda_n) - Q_n(i, u) + M_{n+1}^{i,u}(Q_n)]` (`main.tex` line 137), the displayed formula at lines 143–144 writes
  \[
    F^{i,u}(Q_n, (X_n, Z_n), \lambda_n) = I\{X_n = i, Z_n = u\}\Big(k(i, u) + \sum_{j \ne i_0} p(j \mid i, u) \min_v Q_n(j, v) - \lambda_n\Big),
  \]
  omitting the off-visited retention term `(1 - I\{X_n = i, Z_n = u\}) Q_n(i, u)`. Without that term, line 137 yields `(1 - a(n)) Q_n(i, u)` instead of `Q_n(i, u)` on `(X_n, Z_n) \ne (i, u)`, and the stationary average `\sum_{i',u'} \pi(i', u') F^{i,u}(Q, (i', u'), \lambda)` has fixed point dependent on `\pi(i, u)`, incompatible with the fixed-point equation (`main.tex` line 189).
- **Counterexample**: `Papers.arxiv_2206_03328.counterexample_literal_line143_drift_mismatch` proves on a concrete two-state unichain MDP that omitting `(1 - I\{Y_n = (i, u)\}) Q_n(i, u)` both breaks recursion equivalence whenever `Y_n \ne (i, u)`, `a(n) \ne 0`, `Q_n(i, u) \ne 0`, and prevents any common fixed point `Q^*` across two positive stationary distributions.
- **Formalization Repair**: `sspAsyncDrift` (`Papers/arxiv-2206.03328/SSPQlearning.lean`) retains `Q(i, u)` on `y \ne (i, u)`, establishing exact step equivalence with lines 129–130 (`sspAsync_step_eq`), weighted sup-norm contraction (`norm_sum_smul_sspAsyncDrift_sub_le`), and `\pi`-independent fixed point `sspQStar` (`sum_smul_sspAsyncDrift_eq_self_iff`).

## Source & Attribution

- **Title**: *Concentration bounds for SSP Q-learning for average cost MDPs*
- **Author(s)**: Shaan Ul Haque, Vivek Borkar
- **Copyright**: Copyright © 2022 Shaan Ul Haque, Vivek Borkar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.03328 (`arXiv:2206.03328v2`); arXiv cs.LG (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled Coverage (`main.tex`, lines 1–473)**:
  - **Section II-A & II-B (`SSPBellman.lean`, `SSPQlearning.lean`)**: proper unichain average-cost MDPs (`IsProperUnichainMDP`), average-cost Bellman and Q-factor optimality equations (`IsAvgBellmanSol`, `IsAvgQFactorSol`), Tsitsiklis–Bertsekas hitting-time Lyapunov weights (`sspStateWeight`, `sspQWeight`), weighted supremum-norm contraction of the parameterized SSP value and Q-Bellman operators (`sspValueOp`, `sspQOp`), piecewise-linear concave decreasing dependence of `V_\lambda^*` (`sspVStar_eq_inf'`, `concaveOn_sspVStar_apply`, `antitone_sspVStar_apply`), two-sided negative slope bounds (`sspVStar_i₀_sub_bounds`), equivalence with average-cost optimality at `\lambda = \beta` (`sspVStar_i₀_eq_zero_iff`, `isAvgBellmanSol_sspVStar_optimalAverageCost`), coupled SSP value iteration (`sspCoupledVI`), and asynchronous SSP Q-learning contraction and martingale-difference decomposition (`sspAsyncDrift`, `norm_sum_smul_sspAsyncDrift_sub_le`, `sum_smul_sspAsyncDrift_eq_self_iff`, `sspAsyncMDS`).
  - **Section III & IV (`Model.lean`, `IterateBounds.lean`, `PoissonDecomposition.lean`, `PoissonTelescoping.lean`, `PoissonRemainder.lean`, `AzumaConcentration.lean`, `MarkovConcentration.lean`, `MainTheorem.lean`)**: coupled two-timescale Markovian stochastic approximation model (`CoupledMarkovSA`), filtration adaptedness, Cramer-rule local Lipschitz regularity of the stationary distribution (`exists_stationary_lipschitzOn_closedBall`), **Lemma 1** (`ae_norm_fastIter_le`, `ae_iSup_norm_fastIter_le`), Poisson equation decomposition and `O(a(n_0))` telescoping remainder (`poissonPotential_sub_sum_smul`, `sum_markov_noise_eq`, `ae_norm_poissonRem_le`), **Theorem 2** (`chandak_th`), **Lemma 2** (`norm_xStar_sub_le`, `norm_xStar_slowIter_succ_sub_le`, `norm_xStar_sub_le_of_unit_shift`), deterministic tracking (`norm_detIter_sub_xStar_le`), and **Theorem 1** (`shaan_th`, `shaan_th_part_a`, `shaan_th_part_b`, `shaan_th_of_memLp_init`, `shaan_th_of_const_init`).
  - **Section V-A (`SSPQlearning.lean`)**: synchronous and asynchronous relative value iteration (RVI) Q-learning (`rviQOp`, `rviAsyncUpdate`) and fixed-point characterization `Q(i_0, u_0) = \beta` (`rviQOp_fixedPoint_iff_isAvgQFactorSol`, `eq_optimalAverageCost_of_rviQOp_fixedPoint`, `exists_rviQOp_fixedPoint`).
  - **Statement Repairs & Non-Theorem Empirical Plots**: Five mathematical statement discrepancies in `arXiv:2206.03328v2` (such as requiring `MemLp (fastIter threshold) ∞ μ` for deterministic scalar concentration constants, global Lipschitz continuity of `f`, and oriented two-sided negative slope bounds around `\beta`) are documented with compiling counterexamples in `## Formalization Notes` and `Counterexamples.lean`. Section V-B (`main.tex` lines 464–469 and empirical plots `images/ex2.png`, `images/ex2_1.png`) reports numerical simulation observations and contains no mathematical claims.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv-2206.03328.lean` | Top-level public umbrella re-exporting all modules for `arXiv:2206.03328v2`. |
| `Papers/arxiv-2206.03328/Model.lean` | `CoupledMarkovSA` system, threshold `N`, iterates `(fastIter, slowIter, detIter)`, clocks `(fastClockSum, slowClockSum)`, `polyScale`, `kappa`, `supStepRatio`, and `normXThreshold`. |
| `Papers/arxiv-2206.03328/IterateBounds.lean` | Carathéodory measurability, adaptedness, dense universal a.s. bounds, **Lemma 1** (`ae_norm_fastIter_le`, `ae_iSup_norm_fastIter_le`), `memLp_top_fastIter`, and `condExp_M_comp_ae_eq_zero`. |
| `Papers/arxiv-2206.03328/PoissonDecomposition.lean` | Shifted-fundamental-matrix Poisson potential `poissonPotential`, Poisson equation identity, closed-ball Lipschitz estimates, stationary Lipschitzness, `markovMDS`, and `poissonRem`. |
| `Papers/arxiv-2206.03328/PoissonTelescoping.lean` | Continuity of `P` and `poissonPotential`, `ℱ_k`-measurability of `markovMDS`, Markov conditional expectation formula, and single-step telescoping identity. |
| `Papers/arxiv-2206.03328/PoissonRemainder.lean` | Summation-by-parts `O(a(n_0))` remainder bounds (`norm_poissonRem_le`, `ae_norm_poissonRem_le`) and martingale-difference property of `markovMDS`. |
| `Papers/arxiv-2206.03328/AzumaConcentration.lean` | `concTailBound`, Poisson-unrolled `fastIter - detIter` decomposition, simultaneous Gronwall contraction, and single-horizon vector-norm Azuma–Hoeffding tail bound. |
| `Papers/arxiv-2206.03328/MarkovConcentration.lean` | **Theorem 2** (`chandak_th`, `chandak_th_simultaneous_of_threshold_bound`, `chandak_th_of_memLp_init`). |
| `Papers/arxiv-2206.03328/MainTheorem.lean` | **Lemma 2** (`norm_xStar_sub_le`, `norm_xStar_slowIter_succ_sub_le`, `norm_xStar_sub_le_of_unit_shift`), deterministic tracking (`norm_detIter_sub_xStar_le`), and **Theorem 1** (`shaan_th`, `shaan_th_part_a`, `shaan_th_part_b`, `shaan_th_of_memLp_init`, `shaan_th_of_const_init`). |
| `Papers/arxiv-2206.03328/SSPBellman.lean` | `IsProperUnichainMDP`, `IsAvgQFactorSol`, Tsitsiklis–Bertsekas Lyapunov weights (`sspStateWeight`, `sspQWeight`), `sspValueOp` contraction, piecewise-linear concave `sspVStar`, slope bounds, and equivalence at `\lambda = \beta`. |
| `Papers/arxiv-2206.03328/SSPQlearning.lean` | Synchronous/asynchronous SSP Q-learning (`sspQOp`, `sspQStar`, `sspSlowDrift`, `sspAsyncDrift`, `sspAsyncMDS`) and synchronous/asynchronous RVI Q-learning (`rviQOp`, `rviAsyncUpdate`). |
| `Papers/arxiv-2206.03328/Counterexamples.lean` | Five genuine-carrier counterexamples corresponding to the statement notes in `## Formalization Notes`. |
| `Papers/arxiv-2206.03328/MDPWitness.lean` | Concrete non-degenerate two-state, two-action proper unichain MDP instantiating `SSPBellman` and `SSPQlearning`. |
| `Papers/arxiv-2206.03328/Witnesses.lean` | Infinite-horizon stochastic 2D `CoupledMarkovSA` (with state-varying `P_w`, random `M`, and `L₅ < L₆`) instantiating all main results jointly. |

## Shared Canonical Carriers

- `ProbabilityTheory.WeightedSupFun` and `MeasureTheory.IsPosWeight` (`PaperLib.Probability.Control.WeightedSupSpace`)
- `Matrix.IsUnichain` and `IsStochasticMatrix` (`PaperLib.Probability.MarkovChain.FundamentalMatrix`)
- `ProbabilityTheory.IsMDPTransitionKernel`, `ProbabilityTheory.IsUnichainMDP`, `ProbabilityTheory.IsAvgBellmanSol`, and `ProbabilityTheory.optimalAverageCost` (`PaperLib.Probability.Decision.MarkovDecisionProcess.UnichainAverageCost`)
- `ProbabilityTheory.stepClock`, `ProbabilityTheory.saDamping`, `ProbabilityTheory.saPolyScale`, `ProbabilityTheory.saKappa`, `ProbabilityTheory.shiftedFundMatrix`, `ProbabilityTheory.saFastIter`, `ProbabilityTheory.saSlowIter`, and `ProbabilityTheory.saDetIter` (`PaperLib.Probability.StochasticApproximation.{StepSize,DampingSchedule,TwoTimescaleIter}`)
- `MeasureTheory.IsMartingaleDifference` and `MeasureTheory.Submartingale.measureReal_sub_le_neg_le_exp` (`PaperLib.Probability.StochasticApproximation.MartingaleDifference`, `PaperLib.Probability.Martingale.Azuma`)
