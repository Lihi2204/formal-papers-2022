# Formalization of `arXiv:2210.03810v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Gradient-Type Methods For Decentralized Optimization Problems With Polyak-{\L}ojasiewicz Condition Over Time-Varying Networks* by Ilya Kuruzov, Mohammad Alkousa, Fedor Stonyakin, and Alexander Gasnikov.

## Source & Attribution

- **Title**: *Gradient-Type Methods For Decentralized Optimization Problems With Polyak-{\L}ojasiewicz Condition Over Time-Varying Networks*
- **Author(s)**: Ilya Kuruzov, Mohammad Alkousa, Fedor Stonyakin, Alexander Gasnikov
- **Copyright**: Copyright © 2022–2024 Ilya Kuruzov, Mohammad Alkousa, Fedor Stonyakin, Alexander Gasnikov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.03810 (`arXiv:2210.03810v2`); arXiv math.OC (2022, updated 2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized source version**: `arXiv:2210.03810v2` (`main.tex`).
- **Coverage and experimental boundary**: All compiled mathematical definitions, assumptions, algorithms, lemmas, theorems, and remarks in Sections 1–5 and Appendices A–E are formalized unconditionally under standard Lean axioms inside `namespace Papers.arxiv_2210_03810`, including repaired statements and compiling counterexamples for the source discrepancies documented in [Formalization Notes](#formalization-notes). The Section 5 numerical simulation plots (Figures 1–3: `loss_min_problem.pdf`, `normgrad_min_problem.pdf`, `loss_minmax.pdf`, `time_minmax.pdf`, `grad_x_minmax.pdf`, `grad_y_minmax.pdf` generated in Python 3.4) are empirical experiment outputs outside mathematical formalization, while the theoretical two-sided Polyak–Łojasiewicz and smoothness properties of the Section 5 soft-constrained Robust Least Squares objective are formally proved in `RobustLeastSquares.lean` and instantiated jointly in `Witnesses.lean` and `SaddlePointStoch.lean`.

## Module Map

All declarations live in `namespace Papers.arxiv_2210_03810` and are exported via `Papers/arxiv_2210_03810.lean`.

| Module | Source Coverage | Key Lean Declarations |
| :--- | :--- | :--- |
| `Defs.lean` | §1 (sum-type minimization problem, stacked objective `F(X)`, saddle-point problem), §2 (Assumptions 2.1–2.3) | `NodeVec`, `sumObj`, `sumGrad`, `stackedObj`, `stackedGrad`, `globalLip`, `localLip`, `IsLocalSmoothFamily`, `optSet`, `nearestOpt`, `infDist_optSet_sq_le`, `gradSteps`, `IsBlockSmooth`, `sumSaddle`, `sumGradX`, `sumGradY`, `stackedSaddle`, `stackedGradX`, `stackedGradY`, `IsLocalBlockSmoothFamily` |
| `Oracles.lean` | §2.1 (Definition 2.4, `(δ, σ²)`-biased gradient oracle), conditional expectation bridges | `IsDetBiasedOracle`, `IsBiasedGradOracle`, `oracleMean`, `integral_norm_condExp_sub_sq_add_noise_sq`, `IsBiasedGradOracle.integral_noise_sq_le` |
| `Consensus.lean` | §1 (consensus-constrained reformulation), §2.2 (Assumption 2.5 mixing matrices, Algorithm 1 consensus) | `NetSpace`, `netAvg`, `consensusLift`, `consensusProj`, `consensusSubspace`, `windowProd`, `IsMixingMatrixSeq`, `consensusRun`, `commSteps`, `IsTauConnectedGraphSeq`, `metropolisMatrix`, `isMixingMatrixSeq_metropolisMatrix`, `lazyPeriodicGraphFinThree`, `isMixingMatrixSeq_lazyPeriodicFinThree` |
| `MinimizationDet.lean` | §3 Algorithm 2, Theorem 3.1 | `commClock`, `dgdConsensus`, `inexact_pl_descent_iter_le`, `detConsensusBound`, `theorem_main_theorem_det`, `paperDetBoundD`, `erratum1_counterexample_k0`, `erratum1_counterexample_lip_on_consensus`, `erratum1_counterexample_nonsingleton_optSet` |
| `MinimizationStoch.lean` | §3 Lemma 3.2 (App. A), Lemma 3.3 (App. B), Theorem 3.4 (App. C), Remarks 1–2 | `stochDgdConsensus`, `lemma_est_noise`, `stoch_inexact_pl_descent_step_le`, `lemma_conv_stoch_pl`, `lemma_conv_stoch_pl_condExp`, `stochInexactSq`, `stochConsensusBound`, `theorem_main_theorem_stoch`, `stochDgdConsensus_small_stepsize`, `paperStochBoundD`, `erratum1_stoch_counterexample_k0` |
| `SaddleEnvelope.lean` | §1 (primal envelope problem `f(x) = max_y φ(x, y)`), §4 two-sided PL primal envelope theory | `primalEnvelope`, `IsTwoSidedPL`, `primalArgmax_infDist_le`, `primalEnvelopeGrad`, `hasFDerivAt_primalEnvelope`, `hasLipschitzGrad_primalEnvelope`, `isPolyakLojasiewicz_primalEnvelope`, `hasLipschitzGrad_primalEnvelope_sumSaddle`, `coupledQuadSaddle`, `not_hasLipschitzGrad_coupledQuadSaddle_unscaled` |
| `RobustLeastSquares.lean` | §5 soft-constrained Robust Least Squares two-sided PL geometry | `smallestPosEigenvalue`, `isPolyakLojasiewicz_quadForm`, `rlsLocalObj`, `rlsLocalGradX`, `rlsLocalGradY`, `isLocalBlockSmoothFamily_rlsLocalObj`, `rlsHessX`, `rlsHessY`, `isPolyakLojasiewicz_rlsObj_fst`, `isPolyakLojasiewicz_neg_rlsObj_snd`, `erratum4_counterexample_missing_inv_n`, `erratum4_counterexample_lam_vs_alpha` |
| `SaddlePointDet.lean` | §1 (distributed saddle-point reformulations), §4 Algorithm 3, Lemma 4.1, Theorem 4.2, Remarks 3–6 | `mgdaInnerDet`, `mgdaOuterClock`, `mgdaIterDet`, `mgdaFinalDualDet`, `saddleEnvelopeLip`, `detSaddleDeltaY`, `detSaddleDeltaX`, `detInnerGapBound`, `detInnerConsensusBound`, `detOuterConsensusBound`, `mgdaInnerDet_guarantee`, `theorem_main_theorem_sp_det`, `mgdaOuterGradCount`, `mgdaInnerGradCount`, `erratum3_counterexample_det_deltaX`, `erratum3_counterexample_initial_inner_gap`, `erratum3_counterexample_missing_final_inner_loop` |
| `SaddleNoise.lean` | §4 Lemma 4.3 (App. D), Lemma 4.4 (App. E), Remark 8 parameter bounds | `stochSaddleDeltaYSq`, `stochSaddleDeltaXSq`, `detSaddleDeltaY_sq_le_stochSaddleDeltaYSq`, `detSaddleDeltaX_sq_le_stochSaddleDeltaXSq`, `est_noise_saddle_Y_le`, `est_noise_saddle_X_le`, `paperStochSaddleBiasBound`, `paperStochSaddleNoiseBound`, `erratum3_counterexample_lemma_est_noise_X_bias`, `erratum3_counterexample_lemma_est_noise_X_noise` |
| `SaddleInnerStoch.lean` | §4 Algorithm 3 stochastic recurrence, independence & `L²` moments | `mgdaInnerStoch`, `mgdaIterStoch`, `mgdaFinalDualStoch`, `mgdaJointNoise`, `measurable_mgdaIterStoch`, `indepFun_mgdaInnerStoch_at`, `indepFun_mgdaOuterStoch`, `memLp_mgdaIterStoch`, `memLp_mgdaFinalDualStoch` |
| `SaddleInnerGuarantee.lean` | §4 stochastic MGDA inner-loop ascent, invariance, and uniform bounds | `stochInnerGapBound`, `stochInnerOptGradSqBound`, `stochInnerConsensusBound`, `stochOuterConsensusBound`, `stoch_inner_pl_step_le`, `mgdaInnerStoch_invariance_and_rate` |
| `SaddlePointStoch.lean` | §4 Theorem 4.5, Remarks 7–8, §5 stochastic joint witness | `stoch_outer_pl_step_and_displacement_le`, `integral_inner_gap_drift_le`, `mgdaIterStoch_invariance_and_rate`, `theorem_main_theorem_sp_stoch`, `stoch_outer_grad_count_eq_det`, `stoch_inner_grad_count_eq_det`, `stoch_total_clock_with_polish_eq_det`, `detInnerGapBound_le_stochInnerGapBound`, `detInnerGapBound_lt_stochInnerGapBound_of_pos`, `witness_main_theorem_sp_stoch` |
| `Witnesses.lean` | Joint non-vacuity witnesses on disconnected time-varying graphs, rank-deficient 3-node RLS, and product noise spaces | `rlsThreeA`, `rlsThreeB`, `rlsThreeY₀`, `fairCoinMeasure`, `coinMeasure`, `pertOracle`, `witness_main_theorem_det`, `witness_main_theorem_stoch`, `witness_main_theorem_sp_det` |

## Canonical Library Foundations Reused

The formalization builds directly on upstream `Mathlib`, `TauCeti`, and `PaperLib` carriers and theorems:
- `TauCeti.HasLipschitzGrad`, `TauCeti.IsPolyakLojasiewicz`, `TauCeti.Analysis.Matrix.Spectrum`
- `PaperLib.Optimization.FirstOrder.{ProximalGradient,Smoothness}`
- `PaperLib.Optimization.Minimax.{InexactDescent,DanskinEnvelope}`
- `PaperLib.LinearAlgebra.Matrix.ConsensusProjection`
- `PaperLib.LinearAlgebra.TimeVaryingStochastic.Basic`

## Formalization Notes

The following discrepancies were identified when formalizing the compiled source `main.tex` (`arXiv:2210.03810v2`; Section 2 numbers its theorem-like environments as Assumptions 2.1–2.3, Definition 2.4, and Assumption 2.5; Section 3 contains Theorem 3.1, Lemmas 3.2–3.3, Theorem 3.4, and Remarks 1–2; Section 4 contains Lemma 4.1, Theorem 4.2, Remarks 3–6, Lemmas 4.3–4.4, Theorem 4.5, and Remarks 7–8; and Section 5 contains Numerical experiments). Each item below is accompanied by a compiling Lean 4 counterexample on genuine mathematical carriers satisfying all standing assumptions of the paper, together with the repaired formal statement.

---

### 1. Consensus Disagreement Bound `D`, Stacked Lipschitz Constant, and `Lemma 4.1` (`D_{X,Y}` / `Δ_y²`)

**Source locations** (`arXiv:2210.03810v2`, `main.tex`):
- Section 3: definition of `D`, Theorem 3.1, Theorem 3.4, and Appendix C (proof of Theorem 3.4).
- Section 4: Lemma 4.1 (`D_{X,Y}` and `Δ_y²`).

**Discrepancies**:
1. **Omitted `k = 0` contraction term `(1 - μ / L_g)^0 = 1`**: In the definitions of `D` in Theorem 3.1, Theorem 3.4, Appendix C, and `D_{X,Y}` in Lemma 4.1, the initial suboptimality gap `F(X̄^0) - F*` (respectively `G_{x̄}(Ȳ^0) - G_{x̄}*`) inside `D` is multiplied by `(1 - μ / L_g)` (respectively `(1 - μ_y / L_{yy,g})`). However, step `k` runs from `k = 0`, where `(1 - μ / L_g)^k = (1 - μ / L_g)^0 = 1`. When `μ = L_g`, the factor `1 - μ / L_g` vanishes even though the step-`0` pre-consensus displacement depends directly on `F(X̄^0) - F*`.
2. **Global vs. local Lipschitz constant on stacked consensus gradients**: In Theorem 3.1, Theorem 3.4, Appendix C, and Lemma 4.1, `‖∇F(X̄^k) - ∇F(X̄*)‖` is bounded using `L_g = (1/n) ∑_{i=1}^n L_i` rather than `L_l = max_{1 ≤ i ≤ n} L_i`. Because `∇F(X) = (∇f_1(x_1), ..., ∇f_n(x_n))` applies distinct node maps across coordinates, its Lipschitz constant restricted to the consensus subspace `𝒞` remains `L_l`, not `L_g`. Furthermore, in Theorem 3.4 and Appendix C, the coefficient on `Δ²` reads `6(γ² + 1 / μ²)` instead of `6 γ² (1 + (L_l / μ)²) = 6(γ² + L_l² / (L_g² μ²))` when `γ = 1 / L_g`.
3. **Optimal gradient norm over non-singleton solution sets**: In Theorems 3.1 and 3.4 and Appendix C (and analogously in Lemma 4.1), `‖∇F(X̄*)‖` is treated as fixed while the quadratic-growth step selects `x*` as a point in `optSet` nearest to `x̄^k`, which need not coincide across iterations when the optimal set is non-singleton; a uniform bound `G_opt ≥ ‖∇F(X̄*)‖` over all `x* ∈ optSet` is needed.
4. **Lemma 4.1 `Δ_y²` typo and `D_{X,Y}` extraneous `n` factor**: Lemma 4.1 states `Δ_y² = δ + L_{yy,l} √δ'_y + L_{yx,l} √δ'_x` (missing the square on the right-hand side, whereas its proof computes `(δ + L_{yy,l} √δ'_y + L_{yx,l} √δ'_x)²`), and its `D_{X,Y}` formula includes an extraneous factor of `n` under the radical (`√(2n / μ_y ...)` when `G_{x̄}(Ȳ) - G_{x̄}*` is already the stacked sum over `n` nodes).

**Verified counterexamples and repairs**:
- `paperDetBoundD` and `erratum1_counterexample_k0` (`MinimizationDet.lean`): constructs a 2-node smooth PL instance (`L = ![3, 1]`, `L_g = 2`, `μ = 2`, `δ = 0`, `δ' = 1`, `ε = 5000`) with a lazy 2-node Metropolis chain where literal `D = 16`, `‖Z^1 - Π_𝒞 Z^1‖² = 5000`, and `‖X^N - Π_𝒞 X^N‖ > √δ'`.
- `erratum1_counterexample_lip_on_consensus` (`MinimizationDet.lean`): exhibits two points in `consensusSubspace 2 ℝ` with `L = ![3, 1]` satisfying `L_g ‖X_1 - X_0‖ < ‖∇F(X_1) - ∇F(X_0)‖`.
- `erratum1_counterexample_nonsingleton_optSet` (`MinimizationDet.lean`): constructs a 2-node smooth PL instance with a line of optima where `X_0 = consensusLift 2 (0, 100)` lies in `optSet` and `paperDetBoundD` evaluated at `(0, 0)` yields `D = 9` while `‖Z^1 - Π_𝒞 Z^1‖² = 20000` and `‖X^1 - Π_𝒞 X^1‖ > √δ'`.
- `paperStochBoundD` and `erratum1_stoch_counterexample_k0` (`MinimizationStoch.lean`): exhibits the stochastic analogue on `(Unit, Measure.dirac ())` (`D = 488`, `‖Z^1 - Π_𝒞 Z^1‖² = 500000`, `1 < 𝔼‖X^N - Π_𝒞 X^N‖²`).
- **Repairs**: `detConsensusBound` and `theorem_main_theorem_det` (`MinimizationDet.lean`); `stochConsensusBound` and `theorem_main_theorem_stoch` (`MinimizationStoch.lean`); `detSaddleDeltaY`, `detInnerConsensusBound`, and `mgdaInnerDet_guarantee` (`SaddlePointDet.lean`, reducing directly to `dgdConsensus_invariance_and_rate` without requiring `(y_minimizer)`).

---

### 2. Primal Envelope Smoothness Constant `L_x` (Section 4, Theorems 4.2 and 4.5)

**Source locations** (`arXiv:2210.03810v2`, `main.tex`):
- Section 4: Theorem 4.2 (proof and statement) and Theorem 4.5.
- Also note a display inversion in the two-sided PL inequalities of Section 4, which print `2 / μ_x` and `2 / μ_y` rather than `1 / (2 μ_x)` and `1 / (2 μ_y)` from Assumption 2.2.

**Discrepancy**:
The smoothness constant of the primal envelope `f(x) = max_y φ(x, y)` is stated as `L_x = L_{xx,g} + L_{xy,g} / μ_y`, omitting the cross-block factor `L_{yx,g}` from Lemma A.2 of Yang et al. (2020). Because `dist(y*(x_1), Y*(x_2)) ≤ (L_{yx,g} / μ_y) ‖x_1 - x_2‖`, the true gradient Lipschitz constant of `f` is `L_x = L_{xx,g} + L_{xy,g} * L_{yx,g} / μ_y`.

**Verified counterexamples and repairs**:
- `coupledQuadSaddle`, `not_hasLipschitzGrad_coupledQuadSaddle_unscaled`, and `not_hasLipschitzGrad_sumSaddle_coupledQuad_unscaled` (`SaddleEnvelope.lean`): on `φ(x, y) = (1/2) x² + 10 x y - (1/2) y²` (`L_{xx} = 1, L_{xy} = L_{yx} = 10, L_{yy} = 1, μ_x = μ_y = 1`), we have `f(x) = (101/2) x²` with exact gradient Lipschitz constant `101 > 11 = 1 + 10 / 1`.
- **Repairs**: `hasLipschitzGrad_primalEnvelope` and `hasLipschitzGrad_primalEnvelope_sumSaddle` (`SaddleEnvelope.lean`), `saddleEnvelopeLip` (`SaddlePointDet.lean`), and `IsTwoSidedPL` following Assumption 2.2 (`1 / (2 μ_x)`, `1 / (2 μ_y)`).

---

### 3. Saddle-Point Outer Error, Lemma 4.4 Bounds, Uniform `N_y`, Algorithm 3 Output, and Interpolation Hypotheses

**Source locations** (`arXiv:2210.03810v2`, `main.tex`):
- Section 4: Algorithm 3, Theorem 4.2, Remark 5, Lemma 4.4, Theorem 4.5, and Appendix E (proof of Lemma 4.4).

**Discrepancies**:
1. **Deterministic outer error `Δ_x` scaling**: In Theorem 4.2 (traceable to `√(ε̂_y / (2 μ_y))` in the QG step instead of `√(2 ε̂_y / μ_y)` from the QG condition, and to omitting `√n` when passing from `‖netAvg (gTil - ∇F)‖ ≤ Δ_x / √n` to `dist(ȳ, Y*(x̄))`), the `ε_y` and `Δ_y` terms in `Δ_x` lack a factor of `2 * √n` inside `√(2 n ε_y / μ_y) + Δ_y / μ_y`.
2. **Stochastic outer conditional bias and noise variance bounds in Lemma 4.4**:
   - In Lemma 4.4 and Appendix E, the bias bound omits a factor `n` on `2 ε_y / μ_y + Δ_y^2 / (μ_y^2 n)` inside `6 L_{xy}^2 ( ... ) / n`, because the inner suboptimality gap bounds `𝔼‖ȳ - Y*(x̄)‖²` in single-node coordinates whereas stacked network norms scale by `n`.
   - The conditional noise variance bound `𝔼‖𝔼[h_k | x̄^k] - h_k‖²` omits the conditional variance `6 L_{xy}^2 (2 n ε_y / μ_y + Δ_y^2 / μ_y^2) / n` arising because `Y^k` (and hence `∇_X Φ(X^k, Y^k)`) remains random given `x̄^k`. (Theorem 4.5 also writes `Δ²` instead of `Δ_x²` inside `D_X`, shares the Erratum 1 consensus-bound omissions in `D_X` and `D_Y`, and writes `𝔼‖·‖` in the final inequalities for bounds established in `L²`.)
3. **Non-uniform initial-gap formula for `N_y`**: Both Theorem 4.2 and Theorem 4.5 define `N_y` solely from the initial gap `G_{x̄}^* - G_{x̄}(X̄^0)` at `k = 0` (with `X̄^0` printed instead of `Ȳ^0`). When the initial dual point `ȳ^0` already maximizes `φ(x̄^0, ·)`, `N_y = 0`, so the inner loop performs zero steps after `X^1` moves.
4. **Missing final inner loop at `X^{N_x}` in Algorithm 3**: Returning `(X^{N_x}, Y^{N_x})` directly in Algorithm 3 outputs `Y^{N_x}` optimized for the previous outer iterate `X^{N_x - 1}` rather than `X^{N_x}`, failing the dual optimality guarantee at `x̄^{N_x}` whenever `N_y ≥ 1`.
5. **Dropped interpolation assumptions `(y_minimizer)` / `(x_minimizer)`**: Section 4 (Remark 5) assumes that `F` and `G_{x̄}` attain their global optima on the consensus subspaces `𝒞_x` and `𝒞_y`. The formalization proves `mgdaInnerDet_guarantee`, `theorem_main_theorem_sp_det`, `est_noise_saddle_X_le`, `mgdaInnerStoch_invariance_and_rate`, `mgdaIterStoch_invariance_and_rate`, and `theorem_main_theorem_sp_stoch` unconditionally **without** requiring `(y_minimizer)` or `(x_minimizer)`. Moreover, all five counterexamples below still satisfy `(x_minimizer)` and `(y_minimizer)`.

**Verified counterexamples and repairs**:
- `paperDetSaddleDeltaX` and `erratum3_counterexample_det_deltaX` (`SaddlePointDet.lean`): on `n = 2` (`coupledQuadSaddle`, `δ = δ'_x = δ'_y = 0`, `ε_y = 1 / 2`), exhibits consensus states with exact inner gap `1 / 2 = ε_y` and `‖netAvg (gTil) - ∇f(0)‖ = 10 > 5 / √2 = paperDetSaddleDeltaX ... / √2`.
- `paperStochSaddleBiasBound` and `erratum3_counterexample_lemma_est_noise_X_bias` (`SaddleNoise.lean`): on `n = 10` (`coupledQuadSaddle`, `(Unit, Measure.dirac ())`), all hypotheses of Lemma 4.4 hold while conditional bias² equals `100 > 60 = paperStochSaddleBiasBound`.
- `paperStochSaddleNoiseBound` and `erratum3_counterexample_lemma_est_noise_X_noise` (`SaddleNoise.lean`): on `n = 1` with `Ω = Bool` under uniform coin measure, all hypotheses of Lemma 4.4 hold while `P[h_0 | x̄^0] = 0` a.e. and conditional noise variance equals `100 > 0 = paperStochSaddleNoiseBound`.
- `erratum3_counterexample_initial_inner_gap` (`SaddlePointDet.lean`): on `n = 1` (`coupledQuadSaddle`), starting at exact dual maximizer `X_0 = (1), Y_0 = (10)` makes `gap_y0 = 0`, hence literal `N_y = 0` and dual gap `50 > 1 / 100` after one outer step.
- `erratum3_counterexample_missing_final_inner_loop` (`SaddlePointDet.lean`): on `n = 1` (`coupledQuadSaddle`), for **every** `N_y ≥ 1`, raw `(X^1, Y^1)` produces `(X^1, Y^1) = (0, 10)` with dual gap `50 > 1 / 100`.
- **Repairs**: `detSaddleDeltaX`, `detInnerGapBound`, `detInnerConsensusBound`, `detOuterConsensusBound`, `mgdaFinalDualDet`, `theorem_main_theorem_sp_det` (`SaddlePointDet.lean`); `stochSaddleDeltaXSq`, `est_noise_saddle_X_le` (`SaddleNoise.lean`); `mgdaFinalDualStoch` (`SaddleInnerStoch.lean`); `stochInnerGapBound`, `stochInnerConsensusBound`, `stochOuterConsensusBound` (`SaddleInnerGuarantee.lean`); `theorem_main_theorem_sp_stoch` (`SaddlePointStoch.lean`).

---

### 4. Robust Least Squares PL Hessian Matrices (Section 5)

**Source locations** (`arXiv:2210.03810v2`, `main.tex`, Section 5):
For the decentralized objective `φ(x, y) = (1/n) ∑_{i=1}^n (1/2 ‖A_i x - y_{i,0} - B_i y‖² - (α/2) ‖B_i y‖²)` with `α > 1`, Section 5 states that the PL constants `μ_x` and `μ_y` are the smallest nonzero eigenvalues of `A = ∑_{i=1}^n A_i^⊤ A_i` and `B = (λ - 1) ∑_{i=1}^n B_i^⊤ B_i`.

**Discrepancies**:
1. Because `φ` includes the `(1 / n)` averaging factor, the Hessians are `H_x = (1 / n) ∑_{i=1}^n A_i^⊤ A_i` and `H_y = ((α - 1) / n) ∑_{i=1}^n B_i^⊤ B_i`, missing the `1 / n` factor.
2. Section 5 prints `(λ - 1)` instead of `(α - 1)`, conflating the network mixing parameter `λ ∈ (0, 1)` (Assumption 2.5) with the RLS penalty parameter `α > 1`; with `λ ∈ (0, 1)`, `(λ - 1) ∑ B_i^⊤ B_i` is negative semidefinite.

**Verified counterexamples and repairs**:
- `erratum4_counterexample_missing_inv_n` (`RobustLeastSquares.lean`): for `n = 2`, `A_i = I_1`, `∑ A_i^⊤ A_i = 2 I_1` has smallest positive eigenvalue `2`, whereas `φ(·, 0)` has sharp PL constant `1` and fails `2`-PL.
- `erratum4_counterexample_lam_vs_alpha` (`RobustLeastSquares.lean`): for `n = 2`, `B_i = I_1`, `α = 3 > 1`, and `λ = 1 / 2 ∈ (0, 1)`, `(λ - 1) ∑ B_i^⊤ B_i = -I_1` has `-H_lit` positive definite (`¬ H_lit.PosSemidef`), while `rlsHessY B 3 = 2 I_1` gives the true dual PL constant `2`.
- **Repairs**: `rlsHessX`, `rlsHessY`, `isPolyakLojasiewicz_rlsObj_fst`, and `isPolyakLojasiewicz_neg_rlsObj_snd` (`RobustLeastSquares.lean`).
